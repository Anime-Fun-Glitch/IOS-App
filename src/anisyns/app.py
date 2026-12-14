import threading
import os
import socket
import traceback

import toga
from toga.style import Pack

# SIGPIPE: вбудований Python не ігнорує його сам, і запис у сокет, який закрив плеєр, мовчки вбиває застосунок (без звіту про збій)
try:
    import signal as _sg
    _sg.signal(_sg.SIGPIPE, _sg.SIG_IGN)
except Exception:
    pass
try:
    import ctypes as _ct
    _ct.CDLL(None).signal(13, _ct.c_void_p(1))
except Exception:
    pass


def _documents_dir(app):
    """Папка Documents застосунку (видна в додатку «Файли»); запасний варіант — службова папка Toga."""
    try:
        from rubicon.objc import ObjCClass
        urls = ObjCClass('NSFileManager').defaultManager.URLsForDirectory(9, inDomains=1)  # NSDocumentDirectory
        return str(urls[0].path)
    except Exception:
        try:
            return str(app.paths.data)
        except Exception:
            return os.path.expanduser('~/Documents')


def _free_port(start=8765):
    for p in range(start, start + 30):
        s = socket.socket()
        try:
            s.bind(('127.0.0.1', p))
            return p
        except OSError:
            continue
        finally:
            s.close()
    return start


def _hide_nav_bar(window):
    """Прибирає верхню панель із назвою вікна (UINavigationBar), щоб сторінка займала весь екран."""
    ok = False
    try:
        impl = window._impl
        roots = [getattr(impl, 'controller', None), getattr(impl.native, 'rootViewController', None)]
        for c in roots:
            if c is None:
                continue
            for t in (c, getattr(c, 'navigationController', None)):
                if t is None:
                    continue
                try:
                    t.setNavigationBarHidden(True, animated=False)
                    ok = True
                except Exception:
                    pass
    except Exception:
        pass
    return ok


def _audio_session():
    """Категорія «Playback»: звук і Picture-in-Picture працюють при вимкненому дзвінку й у фоні."""
    try:
        from rubicon.objc import ObjCClass
        from rubicon.objc.runtime import load_library
        load_library('AVFoundation')
        sess = ObjCClass('AVAudioSession').sharedInstance()
        sess.setCategory('AVAudioSessionCategoryPlayback', error=None)  # лише категорія; сесію не активуємо — інакше AirPods «перескакують» на цей телефон і ставлять паузу на іншому пристрої
    except Exception:
        pass


_WV = {}


_MAIN_KEEP = []


def _on_main(fn, loop=None):
    """Виконує fn у ГОЛОВНОМУ потоці iOS через libdispatch (не залежить від asyncio-циклу Toga). Повертає True, якщо заплановано."""
    try:
        import ctypes
        lib = ctypes.CDLL(None)
        q = ctypes.c_void_p.in_dll(lib, '_dispatch_main_q')
        CB = ctypes.CFUNCTYPE(None, ctypes.c_void_p)

        def _run(_ctx):
            try:
                fn()
            except Exception:
                traceback.print_exc()
            finally:
                try:
                    _MAIN_KEEP.remove(cb)
                except Exception:
                    pass
        cb = CB(_run)
        _MAIN_KEEP.append(cb)
        lib.dispatch_async_f.argtypes = [ctypes.c_void_p, ctypes.c_void_p, CB]
        lib.dispatch_async_f(ctypes.addressof(q), None, cb)
        return True
    except Exception:
        traceback.print_exc()
    if loop is not None:
        try:
            loop.call_soon_threadsafe(fn)
            return True
        except Exception:
            traceback.print_exc()
    return False



def _setup_native_info(anime_app):
    """Реальні дані iOS для «Пам'яті»: розмір програми й вільне місце так, як їх показують Налаштування."""
    try:
        from rubicon.objc import ObjCClass
        anime_app.APP_BUNDLE['path'] = str(ObjCClass('NSBundle').mainBundle.bundlePath)
    except Exception:
        pass

    def disk():
        from rubicon.objc import ObjCClass
        u = ObjCClass('NSURL').fileURLWithPath(str(anime_app.BASE_DIR))
        v = u.resourceValuesForKeys(['NSURLVolumeAvailableCapacityForImportantUsageKey', 'NSURLVolumeTotalCapacityKey'], error=None)
        free = v.objectForKey('NSURLVolumeAvailableCapacityForImportantUsageKey')
        total = v.objectForKey('NSURLVolumeTotalCapacityKey')
        return int(total.longLongValue), int(free.longLongValue)
    anime_app.DISK_PROVIDER['fn'] = disk

    def share(path):
        """Системне вікно «Поділитись» (Зберегти у Файли, AirDrop…) — виконується в головному потоці UI."""
        import asyncio

        def show():
            try:
                from rubicon.objc import ObjCClass
                url = ObjCClass('NSURL').fileURLWithPath(str(path))
                root = ObjCClass('UIApplication').sharedApplication.keyWindow.rootViewController
                top = root
                while top.presentedViewController is not None:
                    top = top.presentedViewController
                try:
                    # «Зберегти у Файли»: системний вибір папки на весь екран (модально) — не залежить від popover-вікна «Поділитись»,
                    # яке в режимі iPad/LiveContainer з'їжджало в куток
                    pk = ObjCClass('UIDocumentPickerViewController').alloc().initForExportingURLs([url], asCopy=True)
                    top.presentViewController(pk, animated=True, completion=None)
                    return
                except Exception:
                    traceback.print_exc()
                avc = ObjCClass('UIActivityViewController').alloc().initWithActivityItems([url], applicationActivities=None)
                pop = avc.popoverPresentationController
                if pop is not None:
                    # popover (регулярний розмір вікна, зокрема в LiveContainer): прив'язуємо до центру ВІКНА (координати екрана),
                    # а не до виду Toga, який може мати інший розмір/зсув; без стрілки, щоб вікно не з'їжджало в кут
                    win = ObjCClass('UIApplication').sharedApplication.keyWindow
                    try:
                        from rubicon.objc.types import CGPoint, CGRect, CGSize
                        wb = win.bounds
                        pop.sourceView = win
                        pop.sourceRect = CGRect(CGPoint(wb.size.width / 2, wb.size.height / 2), CGSize(1, 1))
                        pop.permittedArrowDirections = 0
                    except Exception:
                        traceback.print_exc()
                        pop.sourceView = win
                    try:
                        avc.preferredContentSize = CGSize(min(wb.size.width - 40, 420), min(wb.size.height - 120, 560))
                    except Exception:
                        pass
                top.presentViewController(avc, animated=True, completion=None)
            except Exception:
                traceback.print_exc()
        loop = getattr(anime_app, 'UI_LOOP', None)
        if loop is not None:
            loop.call_soon_threadsafe(show)
        else:
            show()
    anime_app.SHARE_PROVIDER['fn'] = share

    def web_browser(url, external=False):
        """Вбудований системний браузер (SFSafariViewController): назад/вперед, адреса, «Поділитись»/копіювати, «Відкрити в Safari» і кнопка «Закрити».
        Повертає {'ok': bool, 'err': str}: сторінка показує причину, якщо браузер не відкрився."""
        import ctypes
        import threading
        res = {'ok': False, 'err': ''}
        done = threading.Event()

        def show():
            try:
                from rubicon.objc import ObjCClass
                app = ObjCClass('UIApplication').sharedApplication
                u = ObjCClass('NSURL').URLWithString(str(url))
                if u is None:
                    raise ValueError('Невірне посилання')

                def ext_open():
                    app.openURL_options_completionHandler_(u, ObjCClass('NSDictionary').dictionary(), None)
                if external:  # одразу в Safari
                    ext_open()
                    res['ok'] = True
                    return
                try:
                    try:  # iOS: ctypes.util.find_library для фреймворків не працює, тому вантажимо за повним шляхом
                        ctypes.CDLL('/System/Library/Frameworks/SafariServices.framework/SafariServices')
                    except Exception:
                        from rubicon.objc.runtime import load_library
                        load_library('SafariServices')
                    win = app.keyWindow
                    if win is None:
                        ws = app.windows
                        win = ws[0] if len(ws) else None
                    top = win.rootViewController
                    while top.presentedViewController is not None:
                        top = top.presentedViewController
                    vc = ObjCClass('SFSafariViewController').alloc().initWithURL(u)
                    try:
                        vc.dismissButtonStyle = 1  # «Закрити» замість «Готово»
                    except Exception:
                        pass
                    top.presentViewController(vc, animated=True, completion=None)
                    res['ok'] = True
                except Exception as e1:  # вбудований браузер не відкрився — пробуємо Safari
                    traceback.print_exc()
                    res['err'] = 'SFSafari: ' + str(e1)[:120]
                    ext_open()
                    res['ok'] = True
            except Exception as e:
                traceback.print_exc()
                res['err'] = (res['err'] + ' | ' if res['err'] else '') + str(e)[:160]
            finally:
                done.set()
        if not _on_main(show, getattr(anime_app, 'UI_LOOP', None)):
            res['err'] = 'не вдалося запланувати на головний потік'
            done.set()
        if not done.wait(6) and not res['err']:
            res['err'] = 'головний потік не відповів'
        return res
    anime_app.BROWSER_PROVIDER['fn'] = web_browser

    def set_scrollbar(on):
        try:
            loop = getattr(anime_app, 'UI_LOOP', None)
            def _do():
                wv = _WV.get('wv')
                if wv is not None:
                    wv.scrollView.showsVerticalScrollIndicator = bool(on)
                    wv.scrollView.showsHorizontalScrollIndicator = bool(on)
            if loop is not None:
                loop.call_soon_threadsafe(_do)
            else:
                _do()
        except Exception:
            pass
    anime_app.SB_PROVIDER['fn'] = set_scrollbar

    def net():
        """Wi-Fi / мобільні дані / немає мережі — через SCNetworkReachability (так само, як це бачить iOS)."""
        import ctypes
        import ctypes.util
        import threading
        if not hasattr(net, '_lock'):
            net._lock = threading.Lock()
        with net._lock:
            return _net_locked(net)

    def _net_locked(net):
        import ctypes
        import ctypes.util
        lib = getattr(net, '_lib', None)
        if lib is None:
            lib = ctypes.CDLL(ctypes.util.find_library('SystemConfiguration') or '/System/Library/Frameworks/SystemConfiguration.framework/SystemConfiguration')
            lib.SCNetworkReachabilityCreateWithName.restype = ctypes.c_void_p
            lib.SCNetworkReachabilityCreateWithName.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
            lib.SCNetworkReachabilityGetFlags.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32)]
            lib.SCNetworkReachabilityGetFlags.restype = ctypes.c_bool
            net._lib = lib
            net._ref = lib.SCNetworkReachabilityCreateWithName(None, b'1.1.1.1')
        fl = ctypes.c_uint32(0)
        if not lib.SCNetworkReachabilityGetFlags(net._ref, ctypes.byref(fl)):
            return None
        f = fl.value
        if not (f & 0x2) or (f & 0x4):
            return 'offline'  # 0x2 = Reachable, 0x4 = ConnectionRequired (мережі фактично немає)
        return 'cell' if f & 0x40000 else 'wifi'  # 0x40000 = IsWWAN
    anime_app.NET_PROVIDER['fn'] = net

    def captured():
        from rubicon.objc import ObjCClass
        v = ObjCClass('UIScreen').mainScreen.isCaptured
        if callable(v):  # rubicon віддає селектор isCaptured як метод — без виклику bool() завжди True (хибна «трансляція»)
            v = v()
        return v is True or v == 1
    anime_app.SCREEN_PROVIDER['fn'] = captured


class _KeepAlive:
    """Тихе аудіо по колу: поки воно «грає», iOS не присипляє програму (з UIBackgroundModes=audio). Вмикаємо лише коли треба."""

    def __init__(self):
        self.player = None
        self.on = False
        self.mix = False  # сесію вже налаштовано на старті (_audio_session) — не чіпаємо її під час відео
        self.path = None

    def _wav(self):
        import struct
        import tempfile
        p = os.path.join(tempfile.gettempdir(), 'keepalive.wav')
        if not os.path.exists(p):
            n = 8000
            with open(p, 'wb') as f:
                f.write(b'RIFF' + struct.pack('<I', 36 + n * 2) + b'WAVEfmt ' + struct.pack('<IHHIIHH', 16, 1, 1, 8000, 16000, 2, 16))
                f.write(b'data' + struct.pack('<I', n * 2) + b'\x00' * (n * 2))
        return p

    def _category(self, mix, activate=True):
        """mix=True — «MixWithOthers»: така сесія не потрапляє в системну картку «Відтворюється» (екран блокування / Центр керування)."""
        if mix == self.mix:
            return
        self.mix = mix
        try:
            from rubicon.objc import ObjCClass
            sess = ObjCClass('AVAudioSession').sharedInstance()
            sess.setCategory('AVAudioSessionCategoryPlayback', withOptions=(1 if mix else 0), error=None)  # 1 = MixWithOthers
            if activate:
                sess.setActive(True, error=None)
        except Exception:
            pass

    def _clear_info(self):
        """Прибирає картку «Мої аніме» з екрана блокування (так само, як це робить YouTube, коли відео закрито)."""
        try:
            from rubicon.objc import ObjCClass
            from rubicon.objc.runtime import load_library
            load_library('MediaPlayer')
            c = ObjCClass('MPNowPlayingInfoCenter').defaultCenter
            c.nowPlayingInfo = None
            try:
                c.playbackState = 3  # MPNowPlayingPlaybackStateStopped
            except Exception:
                pass
        except Exception:
            pass

    def _release(self):
        """Звук нікому не потрібен: звільняємо аудіосесію й сповіщаємо інші застосунки (їхня музика може продовжитись)."""
        try:
            from rubicon.objc import ObjCClass
            ObjCClass('AVAudioSession').sharedInstance().setActive(False, withOptions=1, error=None)  # 1 = NotifyOthersOnDeactivation
        except Exception:
            pass

    def set(self, want, video_playing=False):
        """want — чи треба тримати програму; video_playing — відео саме тримає програму та показує елементи керування."""
        try:
            from rubicon.objc import ObjCClass
            if video_playing:
                # відео вже саме тримає програму; запуск «тихого» плеєра в момент старту відео перебиває його — не стартуємо.
                # Якщо тиха доріжка вже йде (змішана) — лишаємо її (тримає програму й на паузі/в PiP), але повертаємо звичайну категорію: на екрані блокування мають бути елементи керування.
                if self.mix:
                    self._category(False)
                return
            import time as _t
            if not self.on and _t.time() - getattr(self, 'cleared', 0) > 4:  # залишок системної картки після перегляду — прибираємо (не частіше раз на 4 с)
                self.cleared = _t.time()
                self._clear_info()
            if want:
                if self.player is None:
                    NSURL = ObjCClass('NSURL')
                    self.path = self._wav()
                    pl = ObjCClass('AVAudioPlayer').alloc().initWithContentsOfURL(NSURL.fileURLWithPath(self.path), error=None)
                    pl.numberOfLoops = -1
                    pl.volume = 1.0
                    pl.prepareToPlay()
                    self.player = pl
                if not self.mix:  # тиха «підтримка» без відео — лише змішувана сесія: без картки «Відтворюється»
                    was = self.on
                    if was:
                        self.player.stop()
                        self.on = False
                    self._category(True)
                if not self.on:
                    self.player.play()
                    self.on = True
                    self._clear_info()
                elif not bool(self.player.isPlaying):
                    self.player.play()  # iOS могла перервати (дзвінок тощо) — запускаємо знову
            elif self.on and self.player is not None:
                self.player.stop()
                self.on = False
                self._category(False, activate=False)
                self._clear_info()
                self._release()
        except Exception:
            pass


def _island(app_state):
    """Передає стан у Swift-міст Dynamic Island (якщо збірка з ним). Повертає рядок-статус або None."""
    try:
        from rubicon.objc import ObjCClass
        cls = ObjCClass('AnimeLive')
    except Exception:
        return None
    try:
        import json
        return str(cls.apply(json.dumps(app_state) if app_state else ''))
    except Exception:
        return None


def _pin(view, to, safe=False):
    """Прикріплює 4 краї view до країв to (або до їхньої безпечної зони)."""
    from rubicon.objc import ObjCClass
    NSLayoutConstraint = ObjCClass('NSLayoutConstraint')
    g = to.safeAreaLayoutGuide if safe else to
    NSLayoutConstraint.activateConstraints([
        view.topAnchor.constraintEqualToAnchor(g.topAnchor),
        view.bottomAnchor.constraintEqualToAnchor(g.bottomAnchor),
        view.leadingAnchor.constraintEqualToAnchor(g.leadingAnchor),
        view.trailingAnchor.constraintEqualToAnchor(g.trailingAnchor),
    ])


_SPY = {'t': 0.0, 'n': 0, 'ok': False}


def _install_touch_spy(win):
    """Нативний «шпигун» дотиків: бачить кожен дотик у вікні незалежно від WebKit. Нічого не розпізнає й не перехоплює —
    лише запам'ятовує час. Якщо iOS дотик бачить, а сторінка ні — WebView «оглух» (див. _inset_loop)."""
    try:
        import time
        from rubicon.objc import ObjCClass, objc_method
        UIGestureRecognizer = ObjCClass('UIGestureRecognizer')

        class AniTouchSpy(UIGestureRecognizer):
            @objc_method
            def touchesBegan_withEvent_(self, touches, event):
                try:
                    _SPY['t'] = time.time()
                    _SPY['n'] += 1
                except Exception:
                    pass

        spy = AniTouchSpy.alloc().initWithTarget(None, action=None)
        spy.cancelsTouchesInView = False
        spy.delaysTouchesBegan = False
        spy.delaysTouchesEnded = False
        win.addGestureRecognizer(spy)
        _WV['spy'] = spy
        _SPY['ok'] = True
    except Exception:
        traceback.print_exc()


def _hit_report(win, wv):
    """Що саме лежить під пальцем: ланцюжок класів в'ю + список вікон програми (для журналу «оглухлого» WebView)."""
    out = []
    try:
        from rubicon.objc import ObjCClass, CGPoint
        b = win.bounds
        pt = CGPoint(float(b.size.width) / 2, float(b.size.height) / 2)
        h = win.hitTest(pt, withEvent=None)
        chain = []
        for _ in range(8):
            if h is None:
                break
            chain.append(str(h.objc_class.name))
            h = h.superview
        out.append('hit=' + '>'.join(chain))
    except Exception as e:
        out.append('hit-err=%s' % e)
    try:
        from rubicon.objc import ObjCClass
        app = ObjCClass('UIApplication').sharedApplication
        scenes = app.connectedScenes.allObjects()
        for i in range(int(scenes.count)):
            sc = scenes.objectAtIndex(i)
            try:
                wins = sc.windows
                for j in range(int(wins.count)):
                    w = wins.objectAtIndex(j)
                    out.append('win=%s hidden=%s ui=%s lvl=%s' % (w.objc_class.name, bool(w.isHidden), bool(w.isUserInteractionEnabled), float(w.windowLevel)))
            except Exception:
                pass
    except Exception as e:
        out.append('win-err=%s' % e)
    return '; '.join(out)


def _style_wv(wv, dark):
    try:
        wv.backgroundColor = dark
        wv.opaque = True
        try:
            wv.underPageBackgroundColor = dark
        except Exception:
            pass
        sv = wv.scrollView
        sv.backgroundColor = dark
        sv.contentInsetAdjustmentBehavior = 2
        sv.showsVerticalScrollIndicator = False
        sv.showsHorizontalScrollIndicator = False
        sv.bounces = False
        sv.alwaysBounceVertical = False
        sv.pinchGestureRecognizer.enabled = False
        sv.minimumZoomScale = 1.0
        sv.maximumZoomScale = 1.0
    except Exception:
        pass


def _rebuild_webview(app, url):
    """Крайній засіб проти «мертвих» дотиків: новий WKWebView замість старого (серія перезавантажиться, зате дотики повернуться).
    Викликати лише з головного потоку."""
    from rubicon.objc import CGPoint, CGRect, CGSize, ObjCClass
    old = _WV.get('wv')
    child = getattr(app, '_native_child', None)
    if old is None or child is None:
        return None
    view = child.view
    dark = ObjCClass('UIColor').colorWithRed(0.051, green=0.055, blue=0.075, alpha=1.0)
    cfg = old.configuration
    new = ObjCClass('WKWebView').alloc().initWithFrame(CGRect(CGPoint(0, 0), CGSize(100, 100)), configuration=cfg)
    new.translatesAutoresizingMaskIntoConstraints = False
    _style_wv(new, dark)
    view.addSubview(new)
    _pin(new, view)
    try:
        new.navigationDelegate = _WV.get('nav')
    except Exception:
        pass
    try:
        old.navigationDelegate = None
        old.stopLoading()
        old.removeFromSuperview()
    except Exception:
        pass
    _WV['wv'] = new
    app._native_wv = new
    new.loadRequest(ObjCClass('NSURLRequest').requestWithURL(ObjCClass('NSURL').URLWithString(url)))
    view.setNeedsLayout()
    return new



def _native_webview(app, url):
    """Свій WKWebView на ВЕСЬ екран у власному UIViewController (щоб працювали системні вікна на кшталт списків вибору).
    Безпечні зони (виріз, Dynamic Island, індикатор «Home») передаємо сторінці як CSS-змінні — вона малює під ними
    напівпрозорі панелі з розмиттям."""
    from rubicon.objc import CGPoint, CGRect, CGSize, ObjCClass
    WKWebView = ObjCClass('WKWebView')
    WKWebViewConfiguration = ObjCClass('WKWebViewConfiguration')
    NSURL = ObjCClass('NSURL')
    NSURLRequest = ObjCClass('NSURLRequest')
    UIColor = ObjCClass('UIColor')
    UIViewController = ObjCClass('UIViewController')

    win = app.main_window._impl.native  # UIWindow
    _install_touch_spy(win)
    dark = UIColor.colorWithRed(0.051, green=0.055, blue=0.075, alpha=1.0)  # #0d0e13
    cfg = WKWebViewConfiguration.alloc().init()
    cfg.allowsInlineMediaPlayback = True
    cfg.mediaTypesRequiringUserActionForPlayback = 0
    try:
        cfg.allowsPictureInPictureMediaPlayback = True
    except Exception:
        pass
    try:  # відео НЕ йде окремим потоком на AirPlay-пристрій: при «Дзеркалення екрана» телефон лишається з програмою, а не чорним екраном
        cfg.allowsAirPlayForMediaPlayback = False
    except Exception:
        pass

    child = UIViewController.alloc().init()
    child.view.backgroundColor = dark
    child.view.translatesAutoresizingMaskIntoConstraints = False
    win.backgroundColor = dark

    root = win.rootViewController
    host = root
    try:  # якщо корінь — UINavigationController, чіпляємось до його поточного контролера
        tv = root.topViewController
        if tv is not None:
            host = tv
    except Exception:
        pass
    host.addChildViewController(child)
    host.view.addSubview(child.view)
    _pin(child.view, host.view)
    child.didMoveToParentViewController(host)

    wv = WKWebView.alloc().initWithFrame(CGRect(CGPoint(0, 0), CGSize(100, 100)), configuration=cfg)
    wv.translatesAutoresizingMaskIntoConstraints = False
    wv.backgroundColor = dark
    wv.opaque = True
    try:  # колір під сторінкою (при гумовому прокручуванні / поки вміст перемальовується) — темний, а не білий
        wv.underPageBackgroundColor = dark
    except Exception:
        pass
    wv.scrollView.backgroundColor = dark
    wv.scrollView.contentInsetAdjustmentBehavior = 2  # Never: відступи робить сторінка за даними нижче
    _WV['wv'] = wv
    try:  # біла смуга прокрутки справа — прихована (повертається в Функціях розробника)
        wv.scrollView.showsVerticalScrollIndicator = False
        wv.scrollView.showsHorizontalScrollIndicator = False
        wv.scrollView.bounces = False
        wv.scrollView.alwaysBounceVertical = False
    except Exception:
        pass
    try:  # без щипка-зуму: сторінка не має «роз'їжджатись»
        wv.scrollView.pinchGestureRecognizer.enabled = False
        wv.scrollView.minimumZoomScale = 1.0
        wv.scrollView.maximumZoomScale = 1.0
    except Exception:
        pass
    child.view.addSubview(wv)
    _pin(wv, child.view)  # на весь екран, під статус-баром та індикатором «Home»
    try:  # білий екран після фону: iOS може вбити процес сторінки (або сервер) — тоді перезавантажуємо сторінку
        from rubicon.objc import NSObject, objc_method
        _reload = lambda w: w.loadRequest(NSURLRequest.requestWithURL(NSURL.URLWithString(url)))

        class AniNavDelegate(NSObject):
            @objc_method
            def webViewWebContentProcessDidTerminate_(self, webView):
                try:
                    _reload(webView)
                except Exception:
                    pass

            @objc_method
            def webView_didFailProvisionalNavigation_withError_(self, webView, nav, err):
                try:
                    import threading
                    threading.Timer(1.5, lambda: _on_main(lambda: _reload(webView))).start()
                except Exception:
                    pass

        _WV['nav'] = AniNavDelegate.alloc().init()
        wv.navigationDelegate = _WV['nav']
    except Exception:
        pass
    wv.loadRequest(NSURLRequest.requestWithURL(NSURL.URLWithString(url)))
    app._native_child = child
    return wv, child.view


def _heal_touch(wv, view, rehost=False):
    """Лікування «мертвих» дотиків: (за потреби) заново вставити WebView у вікно, скинути всі розпізнавачі жестів, перемкнути взаємодію."""
    if rehost:
        try:
            wv.removeFromSuperview()
            view.addSubview(wv)
            _pin(wv, view)
            view.setNeedsLayout()
            view.layoutIfNeeded()
        except Exception:
            pass
    try:
        for host_ in (wv, wv.scrollView):
            grs = host_.gestureRecognizers
            if grs is not None:
                for gi in range(int(grs.count)):
                    gr = grs.objectAtIndex(gi)
                    gr.enabled = False
                    gr.enabled = True
    except Exception:
        pass
    try:
        wv.userInteractionEnabled = False
        wv.userInteractionEnabled = True
        wv.scrollView.panGestureRecognizer.enabled = False
        wv.scrollView.panGestureRecognizer.enabled = True
        wv.becomeFirstResponder()
        wv.setNeedsLayout()
    except Exception:
        pass


_SNAP = {'isl': None, 'srv_fixed': 0, 'main_ts': 0.0, 'sup_ts': 0.0, 'stalls': 0}


def _srv_watch(anime_app):
    """Перевірка/перезапуск локального сервера (сокет, може висіти секундами) — окремий потік, щоб не гальмувати решту."""
    import time
    while True:
        try:
            if not anime_app.server_alive():
                anime_app.restart_server()
                _SNAP['srv_fixed'] += 1
        except Exception:
            traceback.print_exc()
        time.sleep(1.2)


def _supervisor(anime_app, ka):
    """УСЕ, що може блокуватись (замки завантажень, мережа, аудіосесія), робимо ТУТ, а не в головному потоці iOS.
    Головний цикл (_inset_loop) лише читає готові значення зі _SNAP і не чекає нічого. Раніше він викликав server_alive()
    (сокет до 4,5 с), bg_needed()/island_state() (замок JOB_LOCK, який тримають потоки завантажень) та AVAudioSession.setActive:
    коли ці речі зависали після фону, зависав увесь інтерфейс (дотики, анімації-«афтерімідж», гіроскоп)."""
    import time
    while True:
        try:
            ka.set(anime_app.bg_needed(), anime_app.video_active())
        except Exception:
            pass
        try:
            _SNAP['isl'] = anime_app.island_state()
        except Exception:
            pass
        _SNAP['sup_ts'] = time.time()
        time.sleep(0.4)


def _main_probe(anime_app):
    """ОКРЕМИЙ потік (його нічого не блокує): раз на секунду ставить у чергу головного потоку крихітне завдання й дивиться, чи воно виконалось.
    Якщо головний потік мовчить >10 с — пише стеки всіх потоків у hang_trace.txt (видно, на чому саме він висить)."""
    import time
    import faulthandler
    _SNAP['main_ts'] = time.time()
    prev, quiet, logged = time.time(), 0.0, 0.0
    while True:
        try:
            now = time.time()
            if now - prev > 3:  # сам потік спав (процес заморожений iOS) — головному потоку 15 с на відповідь після пробудження
                quiet = now + 15
            prev = now
            if not _SNAP.get('probe'):
                _SNAP['probe'] = True

                def _stamp():
                    _SNAP['main_ts'] = time.time()
                    _SNAP['probe'] = False
                if not _on_main(_stamp):
                    _SNAP['probe'] = False
            age = now - _SNAP['main_ts']
            _SNAP['age_max'] = max(_SNAP.get('age_max', 0.0), age) if now > quiet else _SNAP.get('age_max', 0.0)
            anime_app.NATIVE_STATUS.update(main_age=round(age, 1), main_age_max=round(_SNAP.get('age_max', 0.0), 1), srv_fixed=_SNAP['srv_fixed'], stalls=_SNAP['stalls'])
            if now > quiet and age > 10 and now - logged > 60:
                logged = now
                _SNAP['stalls'] += 1
                with open(os.path.join(anime_app.BASE_DIR, 'hang_trace.txt'), 'a', encoding='utf8') as fh:
                    fh.write('\n=== ГОЛОВНИЙ ПОТІК НЕ ВІДПОВІДАВ %d с (%s) ===\n' % (age, time.strftime('%Y-%m-%d %H:%M:%S')))
                    fh.flush()
                    faulthandler.dump_traceback(file=fh, all_threads=True)
                threading.Thread(target=lambda: anime_app.dbg_log('err', 'Головний потік iOS не відповідав >10 с — стеки в hang_trace.txt', 'native'), daemon=True).start()
        except Exception:
            pass
        time.sleep(1)


async def _inset_loop(app, wv, view):
    """Фоновий цикл (раз на 0,4 с): safe-area → сторінка; раз на ~1,2 с перевіряє Python-сервер і піднімає, якщо iOS його зупинила;
    тримає програму активною (тихе аудіо), коли треба; оновлює Dynamic Island."""
    import asyncio
    import json
    from anisyns import anime_app
    last, tick, ka = None, 0, _KeepAlive()
    act_since, last_rl = 0.0, 0.0
    bg_since, heal_n, heal_big = 0.0, 0, False
    from rubicon.objc import ObjCClass as ObjCClass_
    NSURLRequest_, NSURL_ = ObjCClass_('NSURLRequest'), ObjCClass_('NSURL')
    isl_last, isl_t, isl_port = None, 0.0, None
    cap_last, cap_n = None, 0
    deaf_n, deaf_seen, deaf_t = 0, 0.0, 0.0
    srv_seen = 0
    _old = bool(os.environ.get('ANISYNS_TEST_OLD'))  # лише тест: відтворює стару поведінку (блокуючі виклики в головному потоці)
    try:
        import threading as _th
        _th.Thread(target=_supervisor, args=(anime_app, ka), daemon=True, name='supervisor').start()
        _th.Thread(target=_srv_watch, args=(anime_app,), daemon=True, name='srv-watch').start()
        _th.Thread(target=_main_probe, args=(anime_app,), daemon=True, name='main-probe').start()
    except Exception:
        traceback.print_exc()
    while True:
        try:
            wv = _WV.get('wv') or wv  # після _rebuild_webview працюємо з новим WKWebView
        except Exception:
            pass
        try:  # AirPlay / запис екрана: WebKit після зміни дисплея може «застигнути» або взяти хибний (широкий) розмір — будимо його
            cap = bool(anime_app.SCREEN_PROVIDER['fn']()) if anime_app.SCREEN_PROVIDER.get('fn') else False
            if cap != cap_last:
                if cap_last is not None:
                    cap_n = 6
                cap_last = cap
            if cap:  # якщо iOS «переселила» головне вікно на сцену зовнішнього екрана — повертаємо на екран телефону (лише читаємо, міняємо тільки при розбіжності)
                try:
                    from rubicon.objc import ObjCClass
                    w0 = app.main_window._impl.native
                    ws = w0.windowScene
                    if ws is not None and 'ExternalDisplay' in str(ws.session.role):
                        arr = ObjCClass('UIApplication').sharedApplication.connectedScenes.allObjects()
                        for i in range(int(arr.count)):
                            sc = arr.objectAtIndex(i)
                            if 'ExternalDisplay' not in str(sc.session.role):
                                w0.windowScene = sc
                                w0.hidden = False
                                cap_n = max(cap_n, 4)
                                break
                except Exception:
                    pass
            if cap_n > 0:
                cap_n -= 1
                view.setNeedsLayout()
                view.layoutIfNeeded()
                wv.setNeedsLayout()
                wv.layoutIfNeeded()
                wv.alpha = 0.99 if cap_n % 2 else 1.0
                wv.evaluateJavaScript("(function(){var d=document.documentElement;d.style.display='none';void d.offsetHeight;d.style.display='';window.dispatchEvent(new Event('resize'));})()", completionHandler=None)
                if cap_n == 0:
                    wv.alpha = 1.0
        except Exception:
            pass
        try:
            ins = view.safeAreaInsets
            cur = (round(float(ins.top)), round(float(ins.left)), round(float(ins.bottom)), round(float(ins.right)))
            tick += 1
            if ins.top is not None and float(ins.top) > 0:
                # Dynamic Island є лише в iPhone 14 Pro і новіших (верхній відступ ≥ 51 pt) і лише якщо в збірку додано Swift-міст
                if not getattr(_inset_loop, '_isl_checked', False) or float(ins.top) >= 51:
                    _inset_loop._isl_checked = True
                    if not hasattr(_inset_loop, '_bridge'):
                        try:
                            from rubicon.objc import ObjCClass as _OC
                            _OC('AnimeLive')
                            _inset_loop._bridge = True
                        except Exception:
                            _inset_loop._bridge = False
                    anime_app.ISLAND_OK['v'] = bool(_inset_loop._bridge and float(ins.top) >= 51)
            if cur != last or tick % 10 == 0:
                last = cur
                wv.evaluateJavaScript('window.__insets&&window.__insets(%d,%d,%d,%d)' % cur, completionHandler=None)
        except Exception:
            pass
        try:  # сторожа WebView: застосунок активний, а сторінка мовчить (її JS шле пульс кожні 3 с) — WebView завис (після PiP/фону/аудіо-переривання) і не реагує на дотики; перезавантажуємо
            import time as _tw
            nw = _tw.time()
            st_ = int(ObjCClass_('UIApplication').sharedApplication.applicationState)
            if st_ == 0:
                if not act_since:
                    act_since = nw
            else:
                act_since = 0
            if st_ != 0:
                if not bg_since:
                    bg_since = nw
            elif bg_since:  # повернулися з фону: після довгої паузи WebKit може лишити тачі «мертвими» — перезбираємо жести й просимо сторінку скинути стан
                away, bg_since = nw - bg_since, 0.0
                if away > 4:
                    heal_n = 5
                    heal_big = away > 90
            if heal_n > 0 and st_ == 0:
                heal_n -= 1
                try:
                    if heal_n == 4 or heal_n == 1:
                        _heal_touch(wv, view, rehost=(heal_n == 4 and heal_big))
                    wv.evaluateJavaScript('window.__resumeHeal&&window.__resumeHeal()', completionHandler=None)
                except Exception:
                    pass
            pt = anime_app.PULSE[0]
            if act_since and pt > 0 and nw - act_since > 12 and nw - max(pt, act_since) > 12 and nw - last_rl > 45:
                last_rl = nw
                act_since = nw
                wv.loadRequest(NSURLRequest_.requestWithURL(NSURL_.URLWithString('http://127.0.0.1:%d/' % int(anime_app.PORT))))
        except Exception:
            pass
        try:  # «оглухлий» WebView: iOS бачить дотик (шпигун), а сторінка про нього не знає — лікуємо по наростальній
            import time as _td
            nd = _td.time()
            ts_ = _SPY['t']
            if ts_ and ts_ != deaf_seen and nd - ts_ > 1.6:
                deaf_seen = ts_
                modal = False
                try:
                    for vc_ in (app.main_window._impl.native.rootViewController, getattr(app, '_native_child', None)):
                        if vc_ is not None and vc_.presentedViewController is not None:
                            modal = True
                except Exception:
                    pass
                st2 = int(ObjCClass_('UIApplication').sharedApplication.applicationState)
                alive = anime_app.PULSE[0] > 0 and nd - anime_app.PULSE[0] < 10
                if modal or st2 != 0 or not alive or anime_app.READY[0] <= 0:
                    pass
                elif anime_app.TOUCH_ACK[0] >= ts_ - 0.05:
                    deaf_n = 0
                else:
                    deaf_n += 1
                    deaf_t = nd
                    try:
                        _msg = 'дотик бачить iOS, а сторінка ні (%d): %s' % (deaf_n, _hit_report(app.main_window._impl.native, wv))
                        threading.Thread(target=lambda: anime_app.dbg_log('warn', _msg, 'native'), daemon=True).start()
                    except Exception:
                        pass
                    if deaf_n == 1:
                        _heal_touch(wv, view, rehost=False)
                    elif deaf_n == 2:
                        _heal_touch(wv, view, rehost=True)
                    else:
                        deaf_n = 0
                        threading.Thread(target=lambda: anime_app.dbg_log('warn', 'WebView оглух остаточно — створюю новий', 'native'), daemon=True).start()
                        nv = _rebuild_webview(app, 'http://127.0.0.1:%d/' % int(anime_app.PORT))
                        if nv is not None:
                            wv = nv
                    wv.evaluateJavaScript('window.__resumeHeal&&window.__resumeHeal()', completionHandler=None)
        except Exception:
            pass
        if _old:
            try:
                anime_app.server_alive()
                with anime_app.JOB_LOCK:  # так само блокувались bg_needed()/island_state() (беруть JOB_LOCK)
                    pass
            except Exception:
                pass
        try:
            if _SNAP['srv_fixed'] != srv_seen:  # наглядач (інший потік) перезапустив сервер — повідомляємо сторінку
                srv_seen = _SNAP['srv_fixed']
                wv.evaluateJavaScript('window.__srv&&window.__srv()', completionHandler=None)
        except Exception:
            pass
        try:
            if tick % 2 == 1:
                st = _SNAP['isl']
                key = json.dumps(st, sort_keys=True) if st is None else json.dumps({k: (round(v, 2) if isinstance(v, float) and k == 'progress' else v) for k, v in st.items()}, sort_keys=True)
                import time as _t
                if isl_port != anime_app.PORT:
                    isl_port = anime_app.PORT
                    try:
                        from rubicon.objc import ObjCClass
                        ObjCClass('AnimeLive').setPort(int(anime_app.PORT))
                    except Exception:
                        pass
                if key != isl_last or _t.time() - isl_t > 20:  # те саме перешлемо раз на 20 с: Activity могла не стартувати, поки програма була у фоні
                    isl_last, isl_t = key, _t.time()
                    _island(st)
        except Exception:
            pass
        await asyncio.sleep(0.4)


def _darken(window):
    """Темне тло вікна й усіх його корінних в'ю одразу: без білого спалаху між екраном запуску та сторінкою."""
    try:
        from rubicon.objc import ObjCClass
        c = ObjCClass('UIColor').colorWithRed(0.051, green=0.055, blue=0.075, alpha=1.0)
        impl = window._impl
        win = impl.native
        win.backgroundColor = c
        views = []
        for r in (getattr(win, 'rootViewController', None), getattr(impl, 'controller', None)):
            if r is None:
                continue
            views.append(r)
            for attr in ('topViewController', 'visibleViewController'):
                try:
                    v = getattr(r, attr)
                    if v is not None:
                        views.append(v)
                except Exception:
                    pass
        for r in views:
            try:
                r.view.backgroundColor = c
            except Exception:
                pass
    except Exception:
        pass


def _cover_add(window):
    """Темне «покривало» поверх усього вікна: ховає біле мерехтіння, поки WebKit запускає свій процес і малює першу сторінку."""
    try:
        from rubicon.objc import ObjCClass
        win = window._impl.native
        try:
            win.overrideUserInterfaceStyle = 2  # завжди темне оформлення системних елементів
        except Exception:
            pass
        c = ObjCClass('UIColor').colorWithRed(0.051, green=0.055, blue=0.075, alpha=1.0)
        v = ObjCClass('UIView').alloc().initWithFrame(win.bounds)
        v.backgroundColor = c
        v.autoresizingMask = 18  # на всю ширину й висоту
        v.userInteractionEnabled = False
        win.addSubview(v)
        return v
    except Exception:
        return None


def _boot_server(app_obj):
    """Важка частина запуску (імпорт великого модуля й старт сервера) — поза головним потоком, щоб екран не «замерзав»."""
    from anisyns import anime_app
    anime_app.BASE_DIR = os.path.join(_documents_dir(app_obj), 'AniSyns')
    anime_app.PORT = _free_port(8765)
    anime_app.start()
    return f'http://127.0.0.1:{anime_app.PORT}/'


class AnimeApp(toga.App):
    def startup(self):
        self.main_window = toga.MainWindow(title=self.formal_name)
        # одразу показуємо темне вікно (а не біле) — і лише потім вантажимо сервер
        self.main_window.content = toga.Box(style=Pack(flex=1, background_color='#0d0e13'))
        _darken(self.main_window)
        self.main_window.show()
        self._cover = _cover_add(self.main_window)
        _hide_nav_bar(self.main_window)
        _darken(self.main_window)
        try:
            self.add_background_task(self._boot)
        except Exception:
            import asyncio
            asyncio.ensure_future(self._boot(self))

    async def _boot(self, app=None, **kwargs):
        import asyncio
        loop = asyncio.get_event_loop()
        url = None
        err = None
        try:
            url = await loop.run_in_executor(None, _boot_server, self)
        except Exception:
            err = traceback.format_exc()
        if url is None:
            self.main_window.content = toga.MultilineTextInput(
                readonly=True, value='Не вдалося запустити:\n\n' + err, style=Pack(flex=1))
            try:
                if getattr(self, '_cover', None) is not None:
                    self._cover.removeFromSuperview()
            except Exception:
                pass
            return
        self._attach(url)

    def _attach(self, url):
        from anisyns import anime_app
        try:
            import asyncio
            anime_app.UI_LOOP = asyncio.get_event_loop()
            _setup_native_info(anime_app)
            anime_app.IOS_APP = True  # сторінка знає, що вона в iPhone-застосунку (меню, плеєр iOS, відступи)
            _audio_session()
            if anime_app.SETTINGS.get('plain_wv'):
                raise RuntimeError('plain_wv')  # режим діагностики: штатний WebView Toga без власних надбудов
            self._native_wv, view = _native_webview(self, url)
            wv = self._native_wv
            try:
                anime_app.NATIVE_STATUS.update(spy=bool(_SPY['ok']), airplay_media=bool(wv.configuration.allowsAirPlayForMediaPlayback))
            except Exception as e:
                anime_app.NATIVE_STATUS['err'] = str(e)

            try:  # дебаг-консоль (в т.ч. віддалена) може з Python перезапустити сторінку чи полікувати дотики, навіть коли JS завис
                _url = 'http://127.0.0.1:%d/'

                def _hk_reload():
                    from rubicon.objc import ObjCClass
                    _on_main(lambda: (_WV.get('wv') or wv).loadRequest(ObjCClass('NSURLRequest').requestWithURL(ObjCClass('NSURL').URLWithString(_url % int(anime_app.PORT)))))

                def _hk_heal():
                    _on_main(lambda: _heal_touch(_WV.get('wv') or wv, view, rehost=True))
                anime_app.NATIVE_HOOKS['reload'] = _hk_reload
                anime_app.NATIVE_HOOKS['heal'] = _hk_heal
            except Exception:
                pass

            async def _drop_cover(app, **kwargs):
                import asyncio, time
                t0 = time.time()
                # знімаємо покривало, щойно сторінка САМА повідомила, що намалювала перший кадр (тоді ж стартує анімація заставки)
                while anime_app.READY[0] < t0 and time.time() - t0 < 6:
                    await asyncio.sleep(0.03)
                try:
                    if getattr(self, '_cover', None) is not None:
                        self._cover.removeFromSuperview()
                        self._cover = None
                except Exception:
                    pass
            try:
                self.add_background_task(_drop_cover)
            except Exception:
                import asyncio
                asyncio.ensure_future(_drop_cover(self))

            async def _bg(app, **kwargs):
                await _inset_loop(app, wv, view)
            try:
                self.add_background_task(_bg)
            except Exception:
                import asyncio
                asyncio.ensure_future(_inset_loop(self, wv, view))
        except Exception:
            # запасний варіант: вбудований WebView Toga + розрахунок відступів у самій сторінці
            anime_app.IOS_APP = True
            self.webview = toga.WebView(url=url, style=Pack(flex=1))
            try:
                cfg = self.webview._impl.native.configuration
                cfg.allowsInlineMediaPlayback = True
                cfg.mediaTypesRequiringUserActionForPlayback = 0
            except Exception:
                pass
            self.main_window.content = self.webview
            try:
                if getattr(self, '_cover', None) is not None:
                    self._cover.removeFromSuperview()
            except Exception:
                pass


def main():
    return AnimeApp('AniSyns', 'com.watch.anisyns')
