import tkinter as tk
from tkinter import ttk
import threading
import time
import math
import random
from enum import Enum

# ═══════════════════════════════════════════════════════════════
#  THEME CONSTANTS
# ═══════════════════════════════════════════════════════════════
BG          = "#0D1117"
PANEL_BG    = "#161B22"
TABLE_BG    = "#1C2128"
TABLE_RING  = "#388BFD"
TEXT        = "#E6EDF3"
MUTED       = "#8B949E"
ACCENT      = "#F78166"
BORDER      = "#30363D"

STATE_COLOR = {
    "THINKING": "#58A6FF",
    "HUNGRY":   "#E3B341",
    "EATING":   "#3FB950",
    "DEADLOCK": "#F85149",
}

FORK_FREE  = "#484F58"
FORK_TAKEN = "#F85149"


# ═══════════════════════════════════════════════════════════════
#  FORK — Shared Resource
# ═══════════════════════════════════════════════════════════════
class Fork:
    def __init__(self, fid: int):
        self.id    = fid
        self._lock = threading.Lock()
        self.owner = -1

    def try_acquire(self, phil_id: int, stop_evt: threading.Event) -> bool:
        while not stop_evt.is_set():
            if self._lock.acquire(timeout=0.08):
                self.owner = phil_id
                return True
        return False

    def release(self):
        self.owner = -1
        try:
            self._lock.release()
        except RuntimeError:
            pass


# ═══════════════════════════════════════════════════════════════
#  PHILOSOPHER — Thread
# ═══════════════════════════════════════════════════════════════
class Philosopher(threading.Thread):
    def __init__(self, pid, left_fork, right_fork,
                 state_cb, fork_cb, log_cb, speed_fn,
                 solution_mode: bool, n: int):
        super().__init__(daemon=True, name=f"P{pid+1}")
        self.pid          = pid
        self.left         = left_fork
        self.right        = right_fork
        self._state_cb    = state_cb
        self._fork_cb     = fork_cb
        self._log         = log_cb
        self._speed       = speed_fn
        self.solution     = solution_mode
        self.n            = n
        self._stop        = threading.Event()
        self.state        = "THINKING"
        self.eat_count    = 0

    def stop(self):
        self._stop.set()

    def _sleep(self, secs: float):
        end = time.time() + secs / max(self._speed(), 0.1)
        while time.time() < end and not self._stop.is_set():
            time.sleep(0.04)

    def _set_state(self, s: str):
        self.state = s
        self._state_cb(self.pid, s)

    def run(self):
        self._sleep(random.uniform(0.1, 1.0) * (self.pid + 1))
        while not self._stop.is_set():
            self._set_state("THINKING")
            self._sleep(random.uniform(1.2, 3.0))
            if self._stop.is_set(): break

            self._set_state("HUNGRY")
            self._log(f"P{self.pid+1} is HUNGRY 🍽", "hungry")

            acquired = (
                self._acquire_solution() if self.solution
                else self._acquire_naive()
            )
            if not acquired or self._stop.is_set():
                break

            self._set_state("EATING")
            self.eat_count += 1
            self._log(f"P{self.pid+1} is EATING ✅  (meal #{self.eat_count})", "eating")
            self._sleep(random.uniform(0.8, 1.8))
            if self._stop.is_set(): break

            self.left.release()
            self.right.release()
            self._fork_cb(self.left.id,  False, -1)
            self._fork_cb(self.right.id, False, -1)
            self._log(f"P{self.pid+1} finished — released F{self.left.id+1} & F{self.right.id+1}", "release")

    def _acquire_naive(self) -> bool:
        if not self.left.try_acquire(self.pid, self._stop):
            return False
        self._fork_cb(self.left.id, True, self.pid)
        self._log(f"P{self.pid+1} picked LEFT  fork F{self.left.id+1}", "info")
        self._sleep(0.25)

        if not self.right.try_acquire(self.pid, self._stop):
            self.left.release()
            self._fork_cb(self.left.id, False, -1)
            return False
        self._fork_cb(self.right.id, True, self.pid)
        self._log(f"P{self.pid+1} picked RIGHT fork F{self.right.id+1}", "info")
        return True

    def _acquire_solution(self) -> bool:
        if self.pid == self.n - 1:
            first, second = self.right, self.left
            fn, sn = "RIGHT", "LEFT "
        else:
            first, second = self.left, self.right
            fn, sn = "LEFT ", "RIGHT"

        if not first.try_acquire(self.pid, self._stop):
            return False
        self._fork_cb(first.id, True, self.pid)
        self._log(f"P{self.pid+1} [{fn}→{sn}] picked {fn} F{first.id+1}", "info")
        self._sleep(0.2)

        if not second.try_acquire(self.pid, self._stop):
            first.release()
            self._fork_cb(first.id, False, -1)
            return False
        self._fork_cb(second.id, True, self.pid)
        self._log(f"P{self.pid+1} [{fn}→{sn}] picked {sn} F{second.id+1}", "info")
        return True


# ═══════════════════════════════════════════════════════════════
#  MAIN APPLICATION
# ═══════════════════════════════════════════════════════════════
class DiningApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("Dining Philosophers — OS Animation")
        self.root.configure(bg=BG)
        self.root.geometry("1300x740")
        self.root.minsize(900, 600)

        self.philosophers: list[Philosopher] = []
        self.forks:        list[Fork]        = []
        self.running       = False
        self._deadlock_alerted = False

        self._c_ovals  : list[int] = []
        self._c_pnames : list[int] = []
        self._c_states : list[int] = []
        self._c_counts : list[int] = []
        self._c_flines : list[int] = []
        self._c_flbls  : list[int] = []
        self._c_arrows : list[int] = []
        self._fork_coords: list[tuple] = []

        self._build_ui()
        self.root.after(120, self._redraw)

    # ───────────────────────────────────────────────
    #  UI LAYOUT
    # ───────────────────────────────────────────────
    def _build_ui(self):
        header = tk.Frame(self.root, bg=BG, pady=0)
        header.pack(fill=tk.X, padx=16, pady=(12, 4))

        tk.Label(header, text="🍽  Dining Philosophers Problem",
                 font=("Helvetica", 22, "bold"), bg=BG, fg=ACCENT
                 ).pack(side=tk.LEFT)
        tk.Label(header, text="  ·  Operating Systems — Deadlock & Synchronization",
                 font=("Helvetica", 11), bg=BG, fg=MUTED
                 ).pack(side=tk.LEFT)

        tk.Frame(self.root, bg=BORDER, height=1).pack(fill=tk.X, padx=16)

        body = tk.Frame(self.root, bg=BG)
        body.pack(fill=tk.BOTH, expand=True, padx=16, pady=8)

        self.canvas = tk.Canvas(body, bg=BG, highlightthickness=0)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.canvas.bind("<Configure>", lambda e: self._redraw())

        panel = tk.Frame(body, bg=PANEL_BG, width=300)
        panel.pack(side=tk.RIGHT, fill=tk.Y, padx=(10, 0))
        panel.pack_propagate(False)
        self._build_panel(panel)

    def _build_panel(self, p):
        # ── Shared ttk style setup (clam theme respects bg/fg on all platforms) ──
        style = ttk.Style()
        style.theme_use("clam")

        # ── Combobox style (unchanged) ──
        style.configure("TCombobox",
                         fieldbackground="#21262D",
                         background="#388BFD",
                         foreground=TEXT,
                         arrowcolor=TEXT,
                         bordercolor=BORDER,
                         selectbackground="#21262D",
                         selectforeground=TEXT)
        style.map("TCombobox",
                  fieldbackground=[("readonly", "#21262D")],
                  background=[("readonly", "#388BFD")],
                  foreground=[("readonly", TEXT)])

        # ── FIX: Named button styles — clam theme honours these on macOS ──
        for name, bg_normal, bg_active in [
            ("Start.TButton", "#238636", "#2EA043"),
            ("Stop.TButton",  "#DA3633", "#E5534B"),
            ("Reset.TButton", "#1F6FEB", "#388BFD"),
        ]:
            style.configure(name,
                             background=bg_normal,
                             foreground="#FFFFFF",
                             font=("Helvetica", 11, "bold"),
                             bordercolor=bg_normal,
                             focuscolor=bg_normal,
                             padding=(8, 8),
                             relief="groove")
            style.map(name,
                      background=[("active",   bg_active),
                                   ("disabled", "#3A3A3A"),
                                   ("pressed",  bg_active)],
                      foreground=[("disabled", "#888888")])

        # ── Configuration ──
        self._section_header(p, "⚙  Configuration")
        cfg = tk.Frame(p, bg=PANEL_BG)
        cfg.pack(fill=tk.X, padx=12, pady=4)

        r = tk.Frame(cfg, bg=PANEL_BG)
        r.pack(fill=tk.X, pady=3)
        tk.Label(r, text="Philosophers (N):", bg=PANEL_BG, fg=TEXT,
                 font=("Helvetica", 10)).pack(side=tk.LEFT)
        self.n_var = tk.IntVar(value=5)
        tk.Spinbox(r, from_=3, to=8, textvariable=self.n_var, width=3,
                   bg="#21262D", fg=TEXT, buttonbackground="#388BFD",
                   font=("Helvetica", 11), relief=tk.FLAT,
                   command=lambda: not self.running and self._redraw()
                   ).pack(side=tk.RIGHT)

        r2 = tk.Frame(cfg, bg=PANEL_BG)
        r2.pack(fill=tk.X, pady=3)
        tk.Label(r2, text="Animation Speed:", bg=PANEL_BG, fg=TEXT,
                 font=("Helvetica", 10)).pack(side=tk.LEFT)
        self.speed_var = tk.DoubleVar(value=2.0)
        tk.Scale(r2, from_=0.5, to=8.0, resolution=0.5,
                 orient=tk.HORIZONTAL, variable=self.speed_var, length=110,
                 bg=PANEL_BG, fg=TEXT, troughcolor="#21262D",
                 highlightthickness=0, showvalue=True
                 ).pack(side=tk.RIGHT)

        r3 = tk.Frame(cfg, bg=PANEL_BG)
        r3.pack(fill=tk.X, pady=3)
        tk.Label(r3, text="Mode:", bg=PANEL_BG, fg=TEXT,
                 font=("Helvetica", 10)).pack(side=tk.LEFT)
        self.mode_var = tk.StringVar(value="Deadlock Prone")
        ttk.Combobox(r3, textvariable=self.mode_var, state="readonly",
                     values=["Deadlock Prone", "Deadlock-Free (Asymmetric)"],
                     width=22).pack(side=tk.RIGHT)

        # ── Controls ──
        self._section_header(p, "▶  Controls")
        btns = tk.Frame(p, bg=PANEL_BG)
        btns.pack(fill=tk.X, padx=12, pady=6)

        # FIX: ttk.Button with named styles — background colours work on macOS
        self.btn_start = ttk.Button(
            btns,
            text="▶  Start Simulation",
            style="Start.TButton",
            cursor="hand2",
            command=self._start
        )
        self.btn_start.pack(fill=tk.X, pady=3)

        self.btn_stop = ttk.Button(
            btns,
            text="⏹  Stop",
            style="Stop.TButton",
            cursor="hand2",
            command=self._stop_sim
        )
        self.btn_stop.state(["disabled"])
        self.btn_stop.pack(fill=tk.X, pady=3)

        self.btn_reset = ttk.Button(
            btns,
            text="↺  Reset Everything",
            style="Reset.TButton",
            cursor="hand2",
            command=self._reset
        )
        self.btn_reset.pack(fill=tk.X, pady=3)

        # ── Legend ──
        self._section_header(p, "🎨  State Legend")
        leg = tk.Frame(p, bg=PANEL_BG)
        leg.pack(fill=tk.X, padx=12, pady=4)
        for color, label in [
            (STATE_COLOR["THINKING"], "Thinking  — resting / not hungry"),
            (STATE_COLOR["HUNGRY"],   "Hungry    — waiting to eat"),
            (STATE_COLOR["EATING"],   "Eating    — holds both forks"),
            (STATE_COLOR["DEADLOCK"], "Deadlock  — circular wait!"),
            (FORK_TAKEN,              "Fork Taken — held by philosopher"),
            (FORK_FREE,               "Fork Free  — available to pick"),
        ]:
            row = tk.Frame(leg, bg=PANEL_BG)
            row.pack(fill=tk.X, pady=1)
            c = tk.Canvas(row, width=14, height=14, bg=PANEL_BG, highlightthickness=0)
            c.pack(side=tk.LEFT, padx=(0, 6))
            c.create_rectangle(2, 2, 12, 12, fill=color, outline="")
            tk.Label(row, text=label, bg=PANEL_BG, fg=MUTED,
                     font=("Courier", 9)).pack(side=tk.LEFT)

        # ── Status ──
        self._section_header(p, "📊  Status")
        self.status_var = tk.StringVar(value="⬜ Ready — press Start")
        self.status_lbl = tk.Label(p, textvariable=self.status_var,
                                    bg=PANEL_BG, fg=ACCENT,
                                    font=("Helvetica", 10, "bold"),
                                    wraplength=270, justify=tk.LEFT)
        self.status_lbl.pack(padx=12, pady=4, anchor=tk.W)

        self.algo_var = tk.StringVar(value="")
        tk.Label(p, textvariable=self.algo_var, bg=PANEL_BG, fg="#58A6FF",
                 font=("Helvetica", 8), wraplength=270, justify=tk.LEFT
                 ).pack(padx=12, anchor=tk.W)

        # ── Event Log ──
        self._section_header(p, "📋  Event Log")
        log_frame = tk.Frame(p, bg="#0D1117", bd=1, relief=tk.SUNKEN)
        log_frame.pack(fill=tk.BOTH, expand=True, padx=12, pady=(4, 10))

        sb = tk.Scrollbar(log_frame, bg="#21262D", troughcolor="#161B22")
        sb.pack(side=tk.RIGHT, fill=tk.Y)

        self.log_box = tk.Text(
            log_frame,
            bg="#0D1117", fg="#3FB950",
            font=("Courier", 10),
            relief=tk.FLAT,
            yscrollcommand=sb.set,
            wrap=tk.WORD,
            padx=6, pady=4,
            insertbackground=TEXT
        )
        self.log_box.pack(fill=tk.BOTH, expand=True)
        sb.config(command=self.log_box.yview)

        self.log_box.tag_config("hungry",   foreground="#E3B341")
        self.log_box.tag_config("eating",   foreground="#3FB950")
        self.log_box.tag_config("deadlock", foreground="#F85149")
        self.log_box.tag_config("release",  foreground="#8B949E")
        self.log_box.tag_config("info",     foreground="#58A6FF")
        self.log_box.tag_config("system",   foreground="#F78166")

    def _section_header(self, parent, title: str):
        tk.Label(parent, text=title, bg=PANEL_BG, fg=TEXT,
                 font=("Helvetica", 10, "bold")
                 ).pack(anchor=tk.W, padx=12, pady=(10, 1))
        tk.Frame(parent, bg=BORDER, height=1).pack(fill=tk.X, padx=12)

    # ───────────────────────────────────────────────
    #  CANVAS DRAWING
    # ───────────────────────────────────────────────
    def _geometry(self):
        w = max(self.canvas.winfo_width(),  200)
        h = max(self.canvas.winfo_height(), 200)
        cx, cy = w // 2, h // 2
        R = min(w, h) * 0.31
        return w, h, cx, cy, R

    def _redraw(self):
        self.canvas.delete("all")
        self._c_ovals.clear(); self._c_pnames.clear()
        self._c_states.clear(); self._c_counts.clear()
        self._c_flines.clear(); self._c_flbls.clear()
        self._c_arrows.clear(); self._fork_coords.clear()

        n = self.n_var.get()
        w, h, cx, cy, R = self._geometry()
        phil_r = max(20, min(30, int(120 / n)))

        for dr, clr in [(55, "#0D2137"), (35, "#0E2840"), (0, TABLE_BG)]:
            rr = R * 0.43 + dr
            self.canvas.create_oval(cx - rr, cy - rr, cx + rr, cy + rr,
                                     fill=TABLE_BG if dr == 0 else "",
                                     outline=TABLE_RING if dr == 0 else clr,
                                     width=2 if dr == 0 else 1)

        self.canvas.create_text(cx, cy - 10, text="Dining",
                                 fill="#2D333B", font=("Helvetica", 15, "bold"))
        self.canvas.create_text(cx, cy + 12, text="Table",
                                 fill="#2D333B", font=("Helvetica", 15, "bold"))

        for i in range(n):
            a = 2 * math.pi * i / n - math.pi / 2
            inner = R * 0.44
            outer = R * 0.60
            self.canvas.create_line(cx + inner * math.cos(a),
                                     cy + inner * math.sin(a),
                                     cx + outer * math.cos(a),
                                     cy + outer * math.sin(a),
                                     fill="#21262D", width=1, dash=(3, 5))

        fork_R = R * 0.74
        for i in range(n):
            angle = 2 * math.pi * (i + 0.5) / n - math.pi / 2
            fx = cx + fork_R * math.cos(angle)
            fy = cy + fork_R * math.sin(angle)
            self._fork_coords.append((fx, fy))

            perp = angle + math.pi / 2
            half = 14 + max(0, 4 - n)

            fline = self.canvas.create_line(
                fx + half * math.cos(perp), fy + half * math.sin(perp),
                fx - half * math.cos(perp), fy - half * math.sin(perp),
                fill=FORK_FREE, width=5, capstyle=tk.ROUND
            )
            self.canvas.create_oval(
                fx + half * math.cos(perp) - 4,
                fy + half * math.sin(perp) - 4,
                fx + half * math.cos(perp) + 4,
                fy + half * math.sin(perp) + 4,
                fill=FORK_FREE, outline=""
            )

            lx = cx + (fork_R + 18) * math.cos(angle)
            ly = cy + (fork_R + 18) * math.sin(angle)
            flbl = self.canvas.create_text(lx, ly, text=f"F{i+1}",
                                            fill=MUTED,
                                            font=("Helvetica", 8, "bold"))

            self._c_flines.append(fline)
            self._c_flbls.append(flbl)

        for i in range(n):
            angle = 2 * math.pi * i / n - math.pi / 2
            px = cx + R * math.cos(angle)
            py = cy + R * math.sin(angle)
            color = STATE_COLOR["THINKING"]

            self.canvas.create_oval(
                px - phil_r - 6, py - phil_r - 6,
                px + phil_r + 6, py + phil_r + 6,
                fill="", outline=color, width=1
            )

            oval = self.canvas.create_oval(
                px - phil_r, py - phil_r,
                px + phil_r, py + phil_r,
                fill=color, outline="#21262D", width=2
            )
            pname = self.canvas.create_text(px, py - 4,
                                             text=f"P{i+1}",
                                             fill="white",
                                             font=("Helvetica", 10, "bold"))

            pcount = self.canvas.create_text(px, py + 8,
                                              text="×0",
                                              fill="white",
                                              font=("Helvetica", 7))

            sx = cx + (R + phil_r + 24) * math.cos(angle)
            sy = cy + (R + phil_r + 24) * math.sin(angle)
            slbl = self.canvas.create_text(sx, sy, text="Thinking",
                                            fill=color,
                                            font=("Helvetica", 9, "bold"))

            self._c_ovals.append(oval)
            self._c_pnames.append(pname)
            self._c_counts.append(pcount)
            self._c_states.append(slbl)

        self.canvas.create_text(w // 2, 18,
                                  text=f"{'Deadlock-Free Mode' if self.mode_var.get() != 'Deadlock Prone' else 'Deadlock-Prone Mode'}  ·  N = {n} Philosophers",
                                  fill=MUTED, font=("Helvetica", 9))

    # ───────────────────────────────────────────────
    #  CALLBACKS
    # ───────────────────────────────────────────────
    def _state_cb(self, pid: int, state: str):
        self.root.after(0, lambda: self._ui_phil_state(pid, state))

    def _ui_phil_state(self, pid: int, state: str):
        if pid >= len(self._c_ovals): return
        color = STATE_COLOR.get(state, MUTED)
        outline = {"EATING": "#3FB950", "DEADLOCK": "#F85149",
                   "HUNGRY": "#E3B341", "THINKING": "#21262D"}.get(state, "#21262D")
        width   = 3 if state in ("EATING", "DEADLOCK") else 2
        self.canvas.itemconfig(self._c_ovals[pid],
                                fill=color, outline=outline, width=width)
        self.canvas.itemconfig(self._c_states[pid],
                                text=state.capitalize(), fill=color)
        p_list = [p for p in self.philosophers if p.pid == pid]
        if p_list and state == "EATING":
            self.canvas.itemconfig(self._c_counts[pid],
                                    text=f"×{p_list[0].eat_count}")

    def _fork_cb(self, fid: int, taken: bool, owner: int):
        self.root.after(0, lambda: self._ui_fork(fid, taken, owner))

    def _ui_fork(self, fid: int, taken: bool, owner: int):
        if fid >= len(self._c_flines): return
        color = FORK_TAKEN if taken else FORK_FREE
        self.canvas.itemconfig(self._c_flines[fid], fill=color,
                                width=7 if taken else 5)
        self.canvas.itemconfig(self._c_flbls[fid],
                                fill=FORK_TAKEN if taken else MUTED)

    def _log_cb(self, msg: str, tag: str = "info"):
        self.root.after(0, lambda: self._ui_log(msg, tag))

    def _ui_log(self, msg: str, tag: str):
        ts = time.strftime("%H:%M:%S")
        self.log_box.insert(tk.END, f"[{ts}] {msg}\n", tag)
        self.log_box.see(tk.END)

    # ───────────────────────────────────────────────
    #  SIMULATION CONTROL — FIX: use ttk state API
    # ───────────────────────────────────────────────
    def _start(self):
        if self.running: return
        n        = self.n_var.get()
        solution = (self.mode_var.get() == "Deadlock-Free (Asymmetric)")
        self._reset_threads()
        self._redraw()
        self.log_box.delete("1.0", tk.END)
        self.running            = True
        self._deadlock_alerted  = False
        mode_str = "Deadlock-Free (Asymmetric)" if solution else "Deadlock Prone"
        self.status_var.set(f"🟢 Running — {mode_str}")
        self.btn_start.state(["disabled"])
        self.btn_stop.state(["!disabled"])
        if solution:
            self.algo_var.set(
                "Solution: Last philosopher (P{}) picks RIGHT fork first "
                "→ breaks circular-wait condition.".format(n)
            )
        else:
            self.algo_var.set(
                "All philosophers pick LEFT fork first → circular-wait "
                "possible → Deadlock may occur!"
            )
        self._ui_log(f"▶ Started: {n} philosophers | {mode_str}", "system")
        if not solution:
            self._ui_log("⚠  Deadlock-prone mode: circular wait may form!", "deadlock")
        else:
            self._ui_log(f"✅ Solution active: P{n} picks RIGHT first!", "eating")
        self.forks = [Fork(i) for i in range(n)]
        for i in range(n):
            lf = self.forks[i]
            rf = self.forks[(i + 1) % n]
            ph = Philosopher(
                pid=i, left_fork=lf, right_fork=rf,
                state_cb=self._state_cb,
                fork_cb=self._fork_cb,
                log_cb=self._log_cb,
                speed_fn=lambda: self.speed_var.get(),
                solution_mode=solution, n=n
            )
            self.philosophers.append(ph)
            ph.start()
        if not solution:
            threading.Thread(target=self._deadlock_monitor,
                              daemon=True).start()

    def _stop_sim(self):
        self._reset_threads()
        self.running = False
        self.status_var.set("⏹ Stopped")
        self.btn_start.state(["!disabled"])
        self.btn_stop.state(["disabled"])
        self._ui_log("⏹ Simulation stopped.", "system")

    def _reset(self):
        self._reset_threads()
        self.running = False
        self.log_box.delete("1.0", tk.END)
        self.status_var.set("⬜ Ready — press Start")
        self.algo_var.set("")
        self.btn_start.state(["!disabled"])
        self.btn_stop.state(["disabled"])
        self._redraw()
        self._ui_log("↺ Reset complete. Press ▶ Start to begin.", "system")

    def _reset_threads(self):
        for ph in self.philosophers:
            ph.stop()
        self.philosophers.clear()
        self.forks.clear()
        self._deadlock_alerted = False

    # ───────────────────────────────────────────────
    #  DEADLOCK DETECTION
    # ───────────────────────────────────────────────
    def _deadlock_monitor(self):
        time.sleep(5.0)
        consecutive = 0
        while self.running and not self._deadlock_alerted:
            if len(self.philosophers) == 0:
                break
            alive_hungry = [
                ph for ph in self.philosophers
                if ph.is_alive() and ph.state == "HUNGRY"
            ]
            if len(alive_hungry) == len(self.philosophers):
                consecutive += 1
                if consecutive >= 4:
                    self._deadlock_alerted = True
                    self.root.after(0, self._show_deadlock)
                    break
            else:
                consecutive = 0
            time.sleep(0.6)

    def _show_deadlock(self):
        self.status_var.set("🔴 DEADLOCK DETECTED — Circular Wait!")
        self._ui_log("🔴 DEADLOCK! All philosophers waiting forever!", "deadlock")
        self._ui_log("   Reason: Each holds LEFT fork, waiting for RIGHT.", "deadlock")
        self._ui_log("   Fix: Use asymmetric ordering (Deadlock-Free mode).", "deadlock")
        n = len(self._c_ovals)
        for i in range(n):
            self.canvas.itemconfig(self._c_ovals[i],
                                    fill=STATE_COLOR["DEADLOCK"],
                                    outline="#F85149", width=4)
            self.canvas.itemconfig(self._c_states[i],
                                    text="DEADLOCK",
                                    fill=STATE_COLOR["DEADLOCK"])
        self._draw_deadlock_arrows()
        self._flash(8)

    def _draw_deadlock_arrows(self):
        for aid in self._c_arrows:
            self.canvas.delete(aid)
        self._c_arrows.clear()
        n = self.n_var.get()
        _, _, cx, cy, R = self._geometry()
        for i in range(n):
            phil_angle = 2 * math.pi * i / n - math.pi / 2
            px = cx + R * math.cos(phil_angle)
            py = cy + R * math.sin(phil_angle)
            fork_idx   = (i + 1) % n
            fx, fy     = self._fork_coords[fork_idx] if fork_idx < len(self._fork_coords) else (cx, cy)
            aid = self.canvas.create_line(px, py, fx, fy,
                                           fill="#F85149", width=2,
                                           arrow=tk.LAST,
                                           arrowshape=(8, 10, 4),
                                           dash=(5, 3))
            self._c_arrows.append(aid)
        t1 = self.canvas.create_text(cx, cy - 10,
                                      text="⚠ DEADLOCK",
                                      fill="#F85149",
                                      font=("Helvetica", 13, "bold"))
        t2 = self.canvas.create_text(cx, cy + 10,
                                      text="Circular Wait",
                                      fill="#F85149",
                                      font=("Helvetica", 10))
        self._c_arrows += [t1, t2]

    def _flash(self, times: int):
        if times <= 0 or not self._deadlock_alerted: return
        for oval in self._c_ovals:
            cur = self.canvas.itemcget(oval, "fill")
            new = "#F85149" if cur != "#F85149" else "#6B0000"
            self.canvas.itemconfig(oval, fill=new)
        self.root.after(300, lambda: self._flash(times - 1))


# ═══════════════════════════════════════════════════════════════
#  ENTRY POINT
# ═══════════════════════════════════════════════════════════════
if __name__ == "__main__":
    root = tk.Tk()
    app  = DiningApp(root)
    root.mainloop()