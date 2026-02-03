# ======================================================
# IMPORTS
# ======================================================
import asyncio
import websockets
import json
import pyautogui
import time
import math
import threading
import http.server
import socketserver
import os
import ctypes

# Windows API for robust window control
try:
    import win32gui
    import win32con
    import win32api
except ImportError:
    print("❌ pywin32 not installed. Please run: pip install pywin32")
    exit()

# ======================================================
# ─────────── GLOBAL CONFIG ───────────
# ======================================================
SCREEN_W, SCREEN_H = pyautogui.size()
pyautogui.FAILSAFE = False
pyautogui.PAUSE = 0

# --- PINCH THRESHOLDS (Adjusted for Accuracy) ---
PINCH_PRESS_LEFT = 0.055  # Tighter threshold for click start
PINCH_RELEASE_LEFT = 0.075  # Release hysteresis

PINCH_PRESS_RIGHT = 0.060
PINCH_PRESS_DOUBLE = 0.060  # Thumb + Ring (Double Click)

# --- WINDOW CONTROL GESTURES ---
# Thumb + Pinky = Drag Window
PINCH_PRESS_PINKY = 0.055
PINCH_RELEASE_PINKY = 0.085

# Thumb + Pinky + Ring = CLOSE Window
PINCH_PRESS_CLOSE = 0.055

# --- MOUSE LOGIC CONFIG ---
EMA_ALPHA = 0.30  # Smoothing factor (Lower = Smoother/Slower)
DRAG_HOLD_TIME = 0.25  # Time to hold before click becomes a drag
CLICK_FREEZE_DIST = 40  # Pixels: How much hand can move before cursor unfreezes

# --- SCROLL CONFIG ---
SCROLL_SPEED = 5500.0
SCROLL_FRICTION = 0.85
SCROLL_DEADZONE = 0.003

# --- WINDOW CLOSE (ALL FINGERS PINCH HOLD) ---
CLOSE_HOLD_TIME = 2.0  # Seconds to hold before closing

# ======================================================
# ─────────── GEOMETRY HELPERS ───────────
# ======================================================
def lx(lm, i): return lm[i]["x"]


def ly(lm, i): return lm[i]["y"]


def lz(lm, i): return lm[i].get("z", 0.0)


def dist3(lm, a, b, z_weight=0.2):
    dx = lx(lm, a) - lx(lm, b)
    dy = ly(lm, a) - ly(lm, b)
    dz = (lz(lm, a) - lz(lm, b)) * z_weight
    return math.sqrt(dx * dx + dy * dy + dz * dz)


def finger_up(lm, tip, pip):
    return ly(lm, tip) < ly(lm, pip) - 0.01


def hand_present(lm):
    # Check distance between wrist (0) and middle finger mcp (9)
    # If too small, hand is likely lost or noise
    return dist3(lm, 0, 9) > 0.05


def palm_center(lm):
    # Average of wrist and finger bases for stability
    ids = [0, 5, 9, 13, 17]
    x = sum(lx(lm, i) for i in ids) / 5
    y = sum(ly(lm, i) for i in ids) / 5
    return x, y


# Non-linear mapping to reach corners easily
def remap_y(y):
    return y * y * (3 - 2 * y)


def map_palm_to_screen(raw_x, raw_y, neutral_x, neutral_y):
    SCALE = 1 / 3.0  # Sensitivity (Higher denominator = Lower sensitivity)

    # Normalize centered on neutral point
    nx = (raw_x - neutral_x) / SCALE + 0.5
    ny = (raw_y - neutral_y) / SCALE + 0.5

    # Clamp
    nx = min(max(nx, 0.0), 1.0)
    ny = min(max(ny, 0.0), 1.0)

    # Non-linear curve for Y axis (better ergonomics)
    ny = remap_y(ny)

    target_x = (1.0 - nx) * SCREEN_W
    target_y = ny * SCREEN_H
    return target_x, target_y


# ======================================================
# ─────────── WINDOW CONTROL FUNCTIONS ───────────
# ======================================================
def get_window_under_cursor(cx, cy):
    try:
        hwnd = win32gui.WindowFromPoint((cx, cy))
        while True:
            parent = win32gui.GetParent(hwnd)
            if parent == 0: break
            hwnd = parent
        return hwnd
    except:
        return None


def move_window(hwnd, x, y, w, h):
    try:
        win32gui.MoveWindow(hwnd, x, y, w, h, True)
    except:
        pass


def close_active_window(hwnd):
    try:
        # Send WM_CLOSE message
        win32gui.PostMessage(hwnd, win32con.WM_CLOSE, 0, 0)
        print("❌ Sent Close Request")
    except Exception as e:
        print(f"Error closing window: {e}")


def is_maximized(hwnd):
    try:
        placement = win32gui.GetWindowPlacement(hwnd)
        return placement[1] == win32con.SW_SHOWMAXIMIZED
    except:
        return False


# ======================================================
# ─────────── WEBSOCKET HANDLER ───────────
# ======================================================
async def handler(ws):
    # -- CURSOR STATE --
    global cursor_x, cursor_y
    cursor_x, cursor_y = SCREEN_W // 2, SCREEN_H // 2

    neutral_x, neutral_y = None, None
    calibration_count = 0

    # -- INTERACTION STATE --
    interaction_state = "IDLE"  # IDLE, PINCH_ARMED, DRAGGING, WINDOW_DRAG

    # Left Click / Drag Variables
    pinch_start_time = 0
    anchor_cursor_x, anchor_cursor_y = 0, 0  # For freezing cursor

    # Window Control Variables
    window_drag_active = False
    dragged_window_hwnd = None
    win_offset_x, win_offset_y = 0, 0
    win_start_rect = None

    # Scroll Variables
    prev_scroll_y = None
    scroll_accumulator = 0.0
    scroll_velocity = 0.0

    # Double Click / Close Logic
    last_close_time = 0
    last_click_time = 0
    prev_right_click = False

    close_gesture_start_time = 0
    close_gesture_active = False

    print("🟢 Connected: Ready for Gestures")

    try:
        async for msg in ws:
            data = json.loads(msg)
            lm = data.get("landmarks")

            if not lm or len(lm) < 21: continue
            if not hand_present(lm): continue

            # ----------------------------------------
            # 1. CURSOR MAPPING
            # ----------------------------------------
            raw_x, raw_y = palm_center(lm)

            # Auto-calibrate center on startup
            if neutral_x is None:
                neutral_x, neutral_y = raw_x, raw_y
            elif calibration_count < 20:
                neutral_x = neutral_x * 0.9 + raw_x * 0.1
                neutral_y = neutral_y * 0.9 + raw_y * 0.1
                calibration_count += 1

            target_x, target_y = map_palm_to_screen(raw_x, raw_y, neutral_x, neutral_y)

            # EMA Smoothing
            dist_move = math.hypot(target_x - cursor_x, target_y - cursor_y)
            alpha = EMA_ALPHA

            # Dynamic smoothing: Move fast if distance is large, slow if small
            if dist_move < 10:
                alpha = 0.05
            elif dist_move > 100:
                alpha = 0.6

            current_x = cursor_x + (target_x - cursor_x) * alpha
            current_y = cursor_y + (target_y - cursor_y) * alpha

            # ----------------------------------------
            # 2. CURSOR FREEZE LOGIC (For Accuracy)
            # ----------------------------------------
            # If we are in the "ARMED" state (just pinched), do NOT update cursor
            # unless the hand moves significantly. This prevents "pinch jitter".

            final_x, final_y = current_x, current_y

            if interaction_state == "PINCH_ARMED":
                dist_from_anchor = math.hypot(current_x - anchor_cursor_x, current_y - anchor_cursor_y)
                if dist_from_anchor < CLICK_FREEZE_DIST:
                    final_x, final_y = anchor_cursor_x, anchor_cursor_y
                else:
                    # User moved hand too much, break the freeze -> Start dragging immediately?
                    # For now, just let it update, but keep state ARMED until timer expires
                    pass

            cursor_x, cursor_y = final_x, final_y

            # Apply to OS (Cast to int)
            ix, iy = int(cursor_x), int(cursor_y)

            # Don't move mouse if we are just processing internal window logic to avoid fighting
            if not window_drag_active:
                pyautogui.moveTo(ix, iy, _pause=False)

            now = time.time()

            # ----------------------------------------
            # 3. GESTURE CALCULATIONS
            # ----------------------------------------
            d_thumb_index = dist3(lm, 4, 8)  # Left Click
            d_thumb_mid = dist3(lm, 4, 12)  # Right Click
            d_thumb_ring = dist3(lm, 4, 16)  # Double Click / Close Helper
            d_thumb_pinky = dist3(lm, 4, 20)  # Window Grab

            # ----------------------------------------
            # 4. WINDOW CLOSE LOGIC (ALL FINGERS HOLD)
            # ----------------------------------------

            d_thumb_index = dist3(lm, 4, 8)
            d_thumb_mid = dist3(lm, 4, 12)
            d_thumb_ring = dist3(lm, 4, 16)
            d_thumb_pinky = dist3(lm, 4, 20)

            ALL_FINGERS_TOUCH_THRESHOLD = 0.060

            all_fingers_touching = (
                    d_thumb_index < ALL_FINGERS_TOUCH_THRESHOLD and
                    d_thumb_mid < ALL_FINGERS_TOUCH_THRESHOLD and
                    d_thumb_ring < ALL_FINGERS_TOUCH_THRESHOLD and
                    d_thumb_pinky < ALL_FINGERS_TOUCH_THRESHOLD
            )

            if all_fingers_touching:
                if not close_gesture_active:
                    close_gesture_active = True
                    close_gesture_start_time = now

                elif now - close_gesture_start_time >= CLOSE_HOLD_TIME:
                    hwnd = get_window_under_cursor(ix, iy)
                    if hwnd:
                        close_active_window(hwnd)
                        print("❌ Window Closed (All Fingers Hold)")

                    # Reset after close
                    close_gesture_active = False
                    interaction_state = "IDLE"
                    window_drag_active = False

                continue  # Prevent other gestures while holding close

            else:
                close_gesture_active = False

            # ----------------------------------------
            # 5. WINDOW MOVE LOGIC
            # ----------------------------------------
            is_win_grab = d_thumb_pinky < PINCH_PRESS_PINKY
            is_win_release = d_thumb_pinky > PINCH_RELEASE_PINKY

            if is_win_grab and not window_drag_active and interaction_state == "IDLE":
                hwnd = get_window_under_cursor(ix, iy)
                if hwnd:
                    window_drag_active = True
                    dragged_window_hwnd = hwnd
                    interaction_state = "WINDOW_DRAG"

                    try:
                        rect = win32gui.GetWindowRect(hwnd)
                        win_start_w = rect[2] - rect[0]
                        win_start_h = rect[3] - rect[1]

                        if is_maximized(hwnd):
                            win32gui.ShowWindow(hwnd, win32con.SW_RESTORE)
                            rect = win32gui.GetWindowRect(hwnd)
                            win_start_w = rect[2] - rect[0]
                            win_start_h = rect[3] - rect[1]
                            win_offset_x = win_start_w // 2
                            win_offset_y = 10
                        else:
                            win_offset_x = ix - rect[0]
                            win_offset_y = iy - rect[1]
                        win_start_rect = (win_start_w, win_start_h)
                    except:
                        window_drag_active = False

            elif window_drag_active:
                if is_win_release:
                    # Snap to Maximize if at top of screen
                    if iy < 10 and dragged_window_hwnd:
                        win32gui.ShowWindow(dragged_window_hwnd, win32con.SW_MAXIMIZE)

                    window_drag_active = False
                    interaction_state = "IDLE"
                else:
                    # Move Window
                    try:
                        w, h = win_start_rect
                        move_window(dragged_window_hwnd, ix - win_offset_x, iy - win_offset_y, w, h)
                    except:
                        window_drag_active = False
                continue  # Stop here if managing windows

            # ----------------------------------------
            # 6. LEFT CLICK / DRAG (The Accurate Version)
            # ----------------------------------------
            is_pinch = d_thumb_index < PINCH_PRESS_LEFT
            is_release = d_thumb_index > PINCH_RELEASE_LEFT

            if interaction_state == "IDLE":
                if is_pinch:
                    # START PINCH
                    interaction_state = "PINCH_ARMED"
                    pinch_start_time = now
                    # Pin the cursor!
                    anchor_cursor_x, anchor_cursor_y = cursor_x, cursor_y

            elif interaction_state == "PINCH_ARMED":
                # Check hold duration
                if now - pinch_start_time > DRAG_HOLD_TIME:
                    # Held long enough -> Start Dragging
                    interaction_state = "DRAGGING"
                    pyautogui.mouseDown()
                    print("⬇️ Mouse Down (Drag)")
                elif is_release:
                    # Released quickly -> Click
                    pyautogui.click()
                    print("🖱️ Click")
                    interaction_state = "IDLE"

            elif interaction_state == "DRAGGING":
                if is_release:
                    pyautogui.mouseUp()
                    print("⬆️ Mouse Up")
                    interaction_state = "IDLE"

            # ----------------------------------------
            # 7. RIGHT CLICK (Thumb + Middle)
            # ----------------------------------------
            if d_thumb_mid < PINCH_PRESS_RIGHT:
                if not prev_right_click and interaction_state == "IDLE":
                    pyautogui.click(button='right')
                    print("🖱️ Right Click")
                    prev_right_click = True
            else:
                prev_right_click = False

            # ----------------------------------------
            # 8. ULTRA SMOOTH SCROLL (2 Fingers UP, 3 Fingers DOWN)
            # ----------------------------------------

            # 🚫 Disable scroll during click / drag / window move
            if interaction_state in ["PINCH_ARMED", "DRAGGING", "WINDOW_DRAG"]:
                prev_scroll_y = None
                scroll_velocity = 0
                scroll_accumulator = 0

            else:
                index_up = finger_up(lm, 8, 6)
                middle_up = finger_up(lm, 12, 10)
                ring_up = finger_up(lm, 16, 14)

                fingers_up_count = sum([index_up, middle_up, ring_up])

                scroll_mode = None

                # Two fingers = Scroll UP
                if fingers_up_count == 2 and index_up and middle_up:
                    scroll_mode = "UP"

                # Three fingers = Scroll DOWN
                elif fingers_up_count == 3:
                    scroll_mode = "DOWN"

                if scroll_mode:
                    curr_y = (ly(lm, 8) + ly(lm, 12)) / 2

                    if prev_scroll_y is not None:
                        delta = prev_scroll_y - curr_y

                        # 🧊 HARD DEADZONE (Ignore micro jitter)
                        if abs(delta) < 0.007:
                            delta = 0

                        if delta != 0:
                            target_speed = abs(delta) * SCROLL_SPEED

                            # Direction
                            if scroll_mode == "DOWN":
                                target_speed = -target_speed

                            # 🎯 SMOOTH ACCELERATION (LERP FILTER)
                            scroll_velocity = scroll_velocity * 0.75 + target_speed * 0.25
                        else:
                            # 🎯 Smooth deceleration to zero
                            scroll_velocity *= 0.55

                    prev_scroll_y = curr_y

                else:
                    # Gesture ended → smooth full stop
                    prev_scroll_y = None
                    scroll_velocity *= 0.35

                    if abs(scroll_velocity) < 1.5:
                        scroll_velocity = 0
                        scroll_accumulator = 0

            # APPLY SCROLL WITH MICRO-STEP SMOOTHING
            if abs(scroll_velocity) > 2:
                scroll_accumulator += scroll_velocity

                if abs(scroll_accumulator) >= 45:
                    clicks = int(scroll_accumulator / 45) * 45
                    pyautogui.scroll(int(clicks))
                    scroll_accumulator -= clicks


    except websockets.exceptions.ConnectionClosed:
        print("🔴 Client Disconnected")


# ======================================================
# ─────────── BACKGROUND SERVER ───────────
# ======================================================
import subprocess
import re

def free_ws_port(port=8766):
    try:
        output = subprocess.check_output(
            f'netstat -ano | findstr :{port}',
            shell=True,
            text=True
        )

        seen_pids = set()

        for line in output.strip().split("\n"):
            parts = re.split(r"\s+", line.strip())

            if len(parts) < 5:
                continue

            pid = parts[-1]

            # Skip invalid/system PIDs
            if not pid.isdigit() or pid == "0":
                continue

            if pid in seen_pids:
                continue  # Avoid double-kill spam

            seen_pids.add(pid)

            subprocess.run(f'taskkill /PID {pid} /F', shell=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            print(f"🧹 Freed port {port} (Killed PID {pid})")

    except subprocess.CalledProcessError:
        pass  # No process using the port

def start_http():
    PORT = 8000
    os.chdir(os.path.dirname(os.path.abspath(__file__)))

    class Handler(http.server.SimpleHTTPRequestHandler):
        def log_message(self, format, *args): pass

    class ReusableTCPServer(socketserver.TCPServer):
        allow_reuse_address = True

    with ReusableTCPServer(("", PORT), Handler) as httpd:
        print(f"🌐 HTTP serving at port {PORT}")
        httpd.serve_forever()



def start_ws_server():
    async def run():
        try:
            async with websockets.serve(
                handler,
                "localhost",
                8766,
                ping_interval=10,
                ping_timeout=30
            ):
                print("🟢 WebSocket listening on ws://localhost:8766")
                await asyncio.Future()
        except OSError:
            print("⚠️ Port 8766 already in use. Kill old Python processes and restart.")

    asyncio.run(run())

def open_chrome_window():
    import subprocess
    chrome = r"C:\Program Files\Google\Chrome\Application\chrome.exe"
    url = "http://localhost:8000/gesture.html"

    if not os.path.exists(chrome):
        print("⚠️ Chrome not found. Open http://localhost:8000/gesture.html manually.")
        return

    subprocess.Popen([
        chrome,
        f"--app={url}?v={time.time()}",

        # Window settings
        "--window-size=320,240",
        "--window-position=5,5",

        # 🔥 PREVENT BACKGROUND FREEZE
        "--disable-background-timer-throttling",
        "--disable-renderer-backgrounding",
        "--disable-backgrounding-occluded-windows",
        "--disable-features=CalculateNativeWinOcclusion",

        # 🔥 KEEP CAMERA + JS RUNNING
        "--autoplay-policy=no-user-gesture-required",
        "--disable-site-isolation-trials",
        "--disable-dev-shm-usage",
        "--disable-gpu-backgrounding",

        # 🔥 DISABLE CACHE SLEEP
        "--disk-cache-size=1",
        "--media-cache-size=1",

        # 🔥 FORCE HIGH PERFORMANCE
        "--high-dpi-support=1",
        "--force-device-scale-factor=1",

        # Optional: Prevent Chrome power saving
        "--disable-breakpad",
        "--no-first-run"
    ])
    time.sleep(2)

    def enum_handler(hwnd, windows):
        if win32gui.IsWindowVisible(hwnd):
            title = win32gui.GetWindowText(hwnd)
            if "localhost:8000" in title or "gesture.html" in title:
                windows.append(hwnd)

    windows = []
    win32gui.EnumWindows(enum_handler, windows)

    if windows:
        hwnd = windows[0]

        # Keep on top forever
        win32gui.SetWindowPos(
            hwnd,
            win32con.HWND_TOPMOST,
            0, 0, 0, 0,
            win32con.SWP_NOMOVE | win32con.SWP_NOSIZE
        )

        # Force it to stay active (prevents Chrome throttling)
        win32gui.ShowWindow(hwnd, win32con.SW_SHOW)
        win32gui.SetForegroundWindow(hwnd)

        print("🟢 Chrome gesture window forced ACTIVE & ALWAYS ON TOP")


# ======================================================
# ─────────── ENTRY POINT ───────────
# ======================================================
if __name__ == "__main__":
    is_admin = ctypes.windll.shell32.IsUserAnAdmin() != 0
    if not is_admin: print("⚠️ Warning: Not running as Admin. Window control might fail on some apps.")

    free_ws_port(8766)  # AUTO CLEAN PORT

    threading.Thread(target=start_http, daemon=True).start()
    threading.Thread(target=start_ws_server, daemon=True).start()

    open_chrome_window()

    print("\nControls:")
    print("  👉 Move:    Open Hand")
    print("  👉 Click:   Pinch Thumb + Index (Quickly)")
    print("  👉 Drag:    Pinch Thumb + Index (Hold)")
    print("  👉 R-Click: Pinch Thumb + Middle")
    print("  👉 Grab Win: Pinch Thumb + Pinky")

    print("  👉 Close Win: Pinch Thumb + Pinky + Ring")

    print("\nRunning... (Ctrl+C to stop)")

    try:
        while True: time.sleep(1)
    except KeyboardInterrupt:
        print("🛑 Stopped")