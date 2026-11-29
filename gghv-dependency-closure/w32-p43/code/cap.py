#!/usr/bin/env python3
# W32-P43 cap.py (fresh): run a command; every 1 s sum RssAnon+RssShmem over its own process tree;
# SIGKILL only that tree (explicit PIDs from its own tree) if above PRIV_CAP_KB. Prints peak.
import os, sys, time, subprocess, signal
cap = int(os.environ.get('PRIV_CAP_KB', str(20*1024*1024)))
t0 = time.time(); p = subprocess.Popen(sys.argv[1:]); peak = 0; killed = False
def tree(root):
    kids = {}
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                s = open('/proc/%s/stat' % d).read(); par = int(s.rsplit(')', 1)[1].split()[1]); kids.setdefault(par, []).append(int(d))
            except Exception: pass
    out, st = [], [root]
    while st:
        x = st.pop(); out.append(x); st.extend(kids.get(x, []))
    return out
def priv(pid):
    a = 0
    try:
        for l in open('/proc/%d/status' % pid):
            if l.startswith('RssAnon:') or l.startswith('RssShmem:'): a += int(l.split()[1])
    except Exception: pass
    return a
while p.poll() is None:
    ps = tree(p.pid); a = sum(priv(x) for x in ps); peak = max(peak, a)
    if a > cap:
        for x in reversed(ps):
            try: os.kill(x, signal.SIGKILL)
            except Exception: pass
        killed = True
    time.sleep(1)
rc = p.wait()
print('PEAK_PRIV_KB=%d WALL_S=%.1f CAP_KB=%d KILLED=%s' % (peak, time.time() - t0, cap, killed), flush=True)
sys.exit(137 if killed else rc)
