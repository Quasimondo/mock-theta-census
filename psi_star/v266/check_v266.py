"""Independent check of docs/addendum-v266.md (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from mountain_pass.py,
quadrant_test.py, quadrant_sector.py.
  1. Lemma P361 (iii): the descent directions at w_0 from V''(w_0) = -(1 + 2W_0)/(1 + W_0), against the table of v266.
  2. Observation M110 by another algorithm: the minimax level c* between the two ends, by adding grid cells in order of
     height with union-find until the ends are connected (v266: bisection with a flood fill). c* ~ 0 and the cell that
     connects them is at w_0. Grid step 0.025 (v266: 0.02 to 0.03), the same window and ends.
  3. Observation M111 at three a, both sides of the stated eps_max: connectivity of the two ends inside
     Q = {E_0 < 0} n {E_90 < 0} united with the disc |w - w_0| < 0.12, outside the wedge {Im w > pi, 0 < arg(w - i pi)
     < 90 + eps_max}, by connected-component labelling (scipy.ndimage.label, 8-neighbourhood).
"""
import time, math, numpy as np
from scipy.special import spence
from scipy import ndimage
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi
def W0of(a):
    z = np.exp(2j*PI*a); d = np.sqrt(1 + 4/z); r1 = (-1 + d)/2; r2 = (-1 - d)/2
    return r1 if r1.imag > 0 else r2
def V(w, a): return -w*w/2 - 2j*PI*(a - 1)*w + spence(1 + np.exp(w))       # Li_2(-e^w), principal, periodic in w
# ---------------------------------------------------------------- 1
tab = {0.03: (133.3, 178.3), 0.10: (129.3, 174.3), 0.20: (124.0, 169.0), 0.35: (118.9, 163.9), 0.50: (120.0, 165.0),
       0.65: (125.5, 170.5), 0.80: (130.3, 175.3), 0.90: (132.7, 177.7), 0.97: (134.3, 179.3)}
e1 = 0
for a, (lo, hi) in tab.items():
    W0 = W0of(a); V2 = -(1 + 2*W0)/(1 + W0)
    # 90 < arg(V'' s^2) < 180  <=>  arg s in ((90 - arg V'')/2, (180 - arg V'')/2)  (mod 180)
    lo_ = ((90 - math.degrees(np.angle(V2)))/2) % 180; hi_ = lo_ + 45
    e1 = max(e1, abs(lo_ - lo), abs(hi_ - hi))
    # direct: at a direction in the middle, E_0 < 0 and E_90 < 0 at small distance, at the opposite of the sector not
    w0 = np.log(W0); s = 1e-3*np.exp(1j*math.radians(lo_ + 22.5)); dV = V(w0 + s, a) - V(w0, a)
    assert (-dV.imag < 0) and (dV.real < 0), a
ok(e1 < 0.06, "1. Lemma P361 (iii): the 45-degree sectors of descent at w_0 agree with v266's table (max diff %.3f degrees); E_0, E_90 < 0 in the middle direction" % e1)
# ---------------------------------------------------------------- grid
h = 0.025
re = np.arange(-9, 9 + h/2, h); im = np.arange(-0.9*PI + h/2, 2.9*PI, h)
WW = re[None, :] + 1j*im[:, None]
def height(a, eps_deg, Vg, Vw0):
    e = math.radians(eps_deg); r = np.exp(-1j*e)
    H = (1j*r*(Vg - Vw0)).real
    above = WW.imag > PI
    H = H + np.where(above, 2*PI*np.maximum(0.0, (r*(WW - 1j*PI)).real), 0.0)
    return H
def minimax(H):
    ny, nx = H.shape; n = nx*ny
    parent = np.arange(n + 2); L, R = n, n + 1
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    def union(i, j):
        ri, rj = find(i), find(j)
        if ri != rj: parent[ri] = rj
    added = np.zeros(n, bool); order = np.argsort(H, axis=None)
    right_ok = np.abs(im) < 2
    for idx in order:
        y, x_ = divmod(int(idx), nx); added[idx] = True
        if x_ == 0: union(idx, L)
        if x_ == nx - 1 and right_ok[y]: union(idx, R)
        for dy in (-1, 0, 1):
            for dx in (-1, 0, 1):
                if dy == dx == 0: continue
                yy, xx = y + dy, x_ + dx
                if 0 <= yy < ny and 0 <= xx < nx and added[yy*nx + xx]: union(idx, yy*nx + xx)
        if find(L) == find(R): return H.flat[idx], WW.flat[idx]
# ---------------------------------------------------------------- 2
rows = []; good = True
for a in (0.1, 0.5, 0.9):
    W0 = W0of(a); w0 = np.log(W0); Vg = V(WW, a); Vw0 = V(np.array(w0), a)
    for eps in (0, 30, 60, 85):
        c, wc = minimax(height(a, eps, Vg, Vw0))
        rows.append((a, eps, c, abs(wc - w0))); good &= abs(c) < 2e-3 and abs(wc - w0) < 0.05
        print("   a = %.2f eps = %2d: c* = %+.5f at distance %.3f from w_0" % (a, eps, c, abs(wc - w0)), flush=True)
ok(good, "2. Observation M110 by union-find: c* ~ 0 (|c*| <= %.4f) and the ends connect at w_0, 12 cases up to 85 degrees" % max(abs(r[2]) for r in rows))
# ---------------------------------------------------------------- 3
def connected(a, eps_max):
    W0 = W0of(a); w0 = np.log(W0); Vg = V(WW, a); d = Vg - V(np.array(w0), a)
    Q = (-d.imag < 0) & (d.real < 0)
    Q |= np.abs(WW - w0) < 0.12
    ang = np.degrees(np.angle(WW - 1j*PI))
    Q &= ~((WW.imag > PI) & (ang > 0) & (ang < 90 + eps_max))
    lab, _ = ndimage.label(Q, structure=np.ones((3, 3)))
    left = set(lab[:, 0][lab[:, 0] > 0]); rcol = lab[:, -1][(np.abs(im) < 2)]
    return bool(left & set(rcol[rcol > 0]))
res = {}
for a, em in ((0.1, 25), (0.3, 65), (0.5, 85)):
    res[a] = (connected(a, em), connected(a, em + 5) if em < 85 else None)
    print("   a = %.2f: connected at eps_max = %d: %s; at %d: %s" % (a, em, res[a][0], em + 5, res[a][1]), flush=True)
ok(all(v[0] for v in res.values()) and res[0.1][1] is False and res[0.3][1] is False,
   "3. Observation M111: eps_max = 25 (a = 0.1), 65 (a = 0.3) confirmed on both sides, and 85 reached at a = 0.5")
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
