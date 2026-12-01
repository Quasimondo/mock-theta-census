"""Which probes are running right now, and for how long (reads inflight.log, written by run2.py).
Usage (in census2/, while or after run2.py runs):  python3 inflight.py   [--all  also list the last 15 finished]"""
import sys, time, os, datetime
if not os.path.exists("inflight.log"):
    sys.exit("no inflight.log here (run from census2/, with the run2.py that writes it)")
now = datetime.datetime.now()
running, finished = {}, []
for line in open("inflight.log"):
    parts = line.split()
    if len(parts) < 6: continue
    t, kind, name, hm, pid = parts[0], parts[1], parts[2], parts[3], parts[5]
    key = (name, hm, pid)
    if kind == "start": running[key] = t
    elif kind == "end":
        running.pop(key, None); finished.append(line.strip())
def age(t):
    s = datetime.datetime.combine(now.date(), datetime.datetime.strptime(t, "%H:%M:%S").time())
    d = (now - s).total_seconds()
    return d + 86400 if d < 0 else d
print(f"{len(running)} probe(s) running at {now:%H:%M:%S}:")
for (name, hm, pid), t in sorted(running.items(), key=lambda kv: kv[1]):
    a = age(t)
    alive = os.path.exists(f"/proc/{pid}") if os.path.isdir("/proc") else None
    note = "" if alive in (None, True) else "   (process gone: the run was stopped)"
    print(f"  {name} at {hm:6s} pid {pid:>7s}  started {t}, running {a/60:6.1f} min{note}")
if "--all" in sys.argv:
    print("last finished:"); [print("  " + l) for l in finished[-15:]]
