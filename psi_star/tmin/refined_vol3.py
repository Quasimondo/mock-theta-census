# T7 of docs/related-tmin.md: refined and SO(3) invariants of Vol3 = W(-6; -2, -2) (the Whitehead link with framing -6 on one component,
# -2 on the other and -2 on a meridian of the latter, i.e. the filling (-6, -3/2)), against the family.
#   Omega = Omega_0 + Omega_1 (even and odd colours).  Refined invariants: the surgery sum with a fixed parity on each component,
#   normalised by the full unknots; SO(3) invariant (r odd): all colours even, normalised by the even-colour unknots; it depends on q = A^4 only.
#   Family at a root of unity Q of odd order r, z^r = +-1: a_{n+r} = 2 z^r a_n, value S_r/(1 - 2 z^r) (the radial limit; checked in 3.).
import itertools
from math import gcd
import numpy as np
from mpmath import *
from wrt_lib import setup, wrt_whitehead
mp.dps = 30
np.seterr(all='ignore')
def ok(k, par): return par is None or (k % 2) == par          # k = colour index (dimension k + 1)
def unknot_par(r, j, sign, par):
    A, a, br, qi, Delta, mu = setup(r, j)
    return sum(Delta[n]**2*mu[n]**sign for n in range(r - 1) if ok(n, par))
def lap_par(r, j, f, par, hopf=None):
    A, a, br, qi, Delta, mu = setup(r, j); out = []; coef = []
    for n in range((r - 2)//2 + 1):
        s = mpc(0)
        for M in range(n + 1, r):
            if not ok(M - 1, par): continue
            p = mpc(1)
            for x in range(M - n, M + n + 1): p *= br[x]
            wgt = Delta[M - 1]*mu[M - 1]**f*(-1)**(M - 1)
            if hopf is not None: wgt *= hopf[M - 1]
            s += wgt*p
        out.append(s)
        fn = mpc(1); f2 = mpc(1)
        for i in range(1, n + 1): fn *= br[i]
        for i in range(1, 2*n + 2): f2 *= br[i]
        coef.append((-1)**n*A**(n*(n + 3))*fn/(f2*br[1]))
    return out, coef
def raw(r, j, fA, chainB, pars):
    A, a, br, qi, Delta, mu = setup(r, j)
    def chain_weight(fs, ps):
        if not fs: return [mpc(1)]*(r - 1)
        nxt = chain_weight(fs[1:], ps[1:])
        return [sum(Delta[k]*mu[k]**fs[0]*(-1)**k*qi((n + 1)*(k + 1))/qi(n + 1)*nxt[k] for k in range(r - 1) if ok(k, ps[0])) for n in range(r - 1)]
    LA, coef = lap_par(r, j, fA, pars[0])
    LB, _ = lap_par(r, j, chainB[0], pars[1], hopf=chain_weight(list(chainB[1:]), list(pars[2:])))
    return sum(c*x*y for c, x, y in zip(coef, LA, LB))
def signs(fA, chainB):
    k = len(chainB); Mx = np.zeros((k + 1, k + 1)); Mx[0, 0] = fA
    for i in range(k):
        Mx[i + 1, i + 1] = chainB[i]
        if i + 1 < k: Mx[i + 1, i + 2] = Mx[i + 2, i + 1] = 1
    ev = np.linalg.eigvalsh(Mx); return int(sum(ev > 0)), int(sum(ev < 0))
def refined(r, j, fA, chainB, pars):
    bp, bm = signs(fA, chainB)
    return raw(r, j, fA, chainB, pars)/(unknot_par(r, j, 1, None)**bp*unknot_par(r, j, -1, None)**bm)
def so3(r, j, fA, chainB):
    bp, bm = signs(fA, chainB)
    return raw(r, j, fA, chainB, (0,)*(1 + len(chainB)))/(unknot_par(r, j, 1, 0)**bp*unknot_par(r, j, -1, 0)**bm)
def Fsum(z, Q, N):
    s = mpc(0); poch = mpc(1)
    for n in range(N):
        s += z**n*Q**(n*(n + 1)//2)*poch; poch *= 1 + Q**(n + 1)
    return s
def Freg(z, Q, r): return Fsum(z, Q, r)/(1 - 2*z**r)          # Q of odd order r, z^r = +-1
S = np.arange(-16, 17)
def residuals(Tv, C, hs):       # T = a1 h^s1 + a2 h^s2 C with complex a1, a2, for all (s1, s2): relative residual
    P = hs[None, :]**S[:, None]; PC = P*C[None, :]; n = len(hs)
    a12 = np.conj(P) @ PC.T; a22 = np.sum(np.abs(C)**2)
    b1 = (np.conj(P) @ Tv)[:, None]*np.ones((1, len(S))); b2 = (np.conj(PC) @ Tv)[None, :]*np.ones((len(S), 1))
    det = n*a22 - a12*np.conj(a12); det[np.abs(det) < 1e-9] = np.nan
    al1 = (b1*a22 - a12*b2)/det; al2 = (n*b2 - np.conj(a12)*b1)/det
    res2 = np.sum(np.abs(Tv)**2) - np.real(np.conj(al1)*b1 + np.conj(al2)*b2)
    return np.nan_to_num(np.sqrt(np.abs(res2)/np.sum(np.abs(Tv)**2)), nan=9.0)
if __name__ == "__main__":
    VOL3 = (-6, (-2, -2)); V = im(polylog(2, exp(1j*pi/3)))
    print("1. Vol3, even r: the surgery sum by parities of the colours on (A, B, meridian of B); only the nonzero ones are listed")
    for r in (8, 10, 12, 14, 16):
        tot = mpc(0); row = []
        for pars in itertools.product((0, 1), repeat=3):
            v = refined(r, 1, *VOL3, pars); tot += v
            if abs(v) > 1e-20: row.append(f"{pars}: {nstr(chop(v), 10)}")
        print(f"   r = {r}: " + ";  ".join(row) + f";   sum - full invariant: {nstr(abs(tot - wrt_whitehead(r, 1, *VOL3)), 3)}", flush=True)
    print("2. the two refined invariants against the calibrated form  (q - 1)^h T = a1 A^s1 + a2 A^s2 F(z; zeta), zeta = +-A^e (e = +-2, +-4),")
    print("   z = +-A^k (|k| <= 8), |s1|, |s2| <= 16, the same (s1, s2) for all r of a set; smallest value of the largest relative residual")
    cands = [(e, k, sq, sz) for e in (2, -2, 4, -4) for sq in (1, -1) for k in range(-8, 9) for sz in (1, -1)]
    for RS in ((10, 14, 22), (8, 16, 20)):
        orb = {r: [j for j in range(1, 4*r) if gcd(j, 4*r) == 1] for r in RS}
        Aarr = {r: np.array([complex(exp(2j*pi*mpf(j)/(4*r))) for j in orb[r]]) for r in RS}
        fam = {}
        for r in RS:
            for c in cands:
                e, k, sq, sz = c; vals = []
                for j in orb[r]:
                    A = exp(2j*pi*mpf(j)/(4*r)); Q = sq*A**e
                    N = next((n for n in range(1, 8*r + 1) if abs(Q**n + 1) < 1e-15), None)      # (-Q;Q)_n = 0 from n = N on
                    if N is None: vals = None; break
                    vals.append(complex(Fsum(sz*A**k, Q, N)))
                fam[(r, c)] = None if vals is None else np.array(vals)
        for pars in ((0, 0, 0), (1, 0, 0)):
            Tr = {r: np.array([complex(refined(r, j, *VOL3, pars)) for j in orb[r]]) for r in RS}
            out = []
            for h in (0, 1):
                best = 9.0
                for c in cands:
                    if any(fam[(r, c)] is None for r in RS): continue
                    worst = None
                    for r in RS:
                        res = residuals(Tr[r]*(Aarr[r]**4 - 1)**h, fam[(r, c)], Aarr[r]); worst = res if worst is None else np.maximum(worst, res)
                    best = min(best, float(worst.min()))
                out.append(f"h = {h}: {best:.2f}")
            print(f"   r in {RS}, parities {pars}: " + ";  ".join(out), flush=True)
    print("3. odd r.  The regularised value against the radial limit of psi_1* = F(-1; q) at q = e^{4 pi i/r} e^{-eps}:")
    for r in (5, 7):
        q0 = exp(4j*pi/r); row = []
        for eps in (mpf(1)/200, mpf(1)/800, mpf(1)/3200):
            q = q0*exp(-eps); s = mpc(0); poch = mpc(1); n = 0
            while True:
                term = (-1)**n*q**(n*(n + 1)//2)*poch; s += term; poch *= 1 + q**(n + 1); n += 1
                if abs(term) < 1e-25 and n > 50: break
            row.append(f"eps = 1/{int(1/eps)}: {nstr(abs(s - Freg(-1, q0, r)), 3)}")
        print(f"   r = {r}: |radial - S_r/3|: " + ", ".join(row))
    print("   control of the SO(3) code: the Poincare sphere W(-1; -1), SO(3) against the full invariant at the same q (r = 5, 7, 9, 11):",
          nstr(max(abs(so3(r, 1, -1, (-1,)) - wrt_whitehead(r, 1, -1, (-1,))) for r in (5, 7, 9, 11)), 3))
    print("   SO(3) invariant of Vol3 and the family at q = e^{2 pi i j/r};  V/(4 pi) =", nstr(V/(4*pi), 6), ", V/(2 pi) =", nstr(V/(2*pi), 6))
    print("     r    SO(3), j = 1    log|psi_1*|, j = 1    SO(3), j = 2    log|SO(3)| - rV/(4 pi) - (3/2) log r    log|psi_1*|, j = 2")
    for r in (11, 21, 31, 41):
        w1 = so3(r, 1, *VOL3); w2 = so3(r, 2, *VOL3)
        print(f"    {r:3d}   {nstr(chop(w1), 8):>12s}   {nstr(log(abs(Freg(-1, exp(2j*pi/r), r))), 7):>12s}   {nstr(chop(w2), 9):>14s}   {nstr(log(abs(w2)) - r*V/(4*pi) - 1.5*log(r), 6):>10s}   {nstr(log(abs(Freg(-1, exp(4j*pi/r), r))), 7):>12s}", flush=True)
    print("   the family alone at the principal root, increments of log|.| per unit of the order:")
    prev = None
    for r in (21, 41, 61, 81):
        v1 = log(abs(Freg(-1, exp(2j*pi/r), r))); v0 = log(abs(Freg(-exp(2j*pi/r), exp(2j*pi/r), r)))
        if prev: print(f"     odd order {prev[0]} -> {r}: psi_1*: {nstr((v1 - prev[1])/(r - prev[0]), 5)}, psi_0*: {nstr((v0 - prev[2])/(r - prev[0]), 5)}")
        prev = (r, v1, v0)
    prev = None
    for X in (20, 40, 60, 80):
        q = exp(2j*pi/X); v1 = log(abs(Fsum(-1, q, X)))
        if prev: print(f"     even order {prev[0]} -> {X}: psi_1*: {nstr((v1 - prev[1])/(X - prev[0]), 5)}")
        prev = (X, v1)
    print("   the family near -1: log|F(z; Q)| at Q = -e^{2 pi i j/r} (order 2r, finite sums), z = -1 and z = -Q")
    for j in (1, 2):
        print(f"     j = {j}: " + ";  ".join(f"r = {r}: {nstr(log(abs(Fsum(-1, -exp(2j*pi*j/r), 2*r))), 5)}, {nstr(log(abs(Fsum(exp(2j*pi*j/r), -exp(2j*pi*j/r), 2*r))), 5)}" for r in (21, 41, 61, 81, 101)))
    print("4. SO(3)(Vol3) on Galois orbits, r = 11, 13, 17, 19, 23, against  a1 h^s1 + a2 h^s2 P F(z; Q),  h = q^(1/2) = q^((r+1)/2),")
    print("   Q = h^e (regularised) or -h^e (finite sum), e = +-1, +-2, +-4, z = +-h^k (|k| <= 8), P from a list, T or (q - 1) T; control: the Poincare sphere")
    RS = (11, 13, 17, 19, 23)
    pref = {"1": lambda h: 1 + 0*h, "1/(h-1/h)": lambda h: 1/(h - 1/h), "1/(q-1/q)": lambda h: 1/(h*h - 1/(h*h)), "1/((1-q)(1-1/q))": lambda h: 1/((1 - h*h)*(1 - 1/(h*h))), "(h-1/h)": lambda h: h - 1/h}
    hs = {r: np.array([complex(exp(2j*pi*mpf(j)*((r + 1)//2)/r)) for j in range(1, r)]) for r in RS}
    famo = {}
    for r in RS:
        for e in (1, -1, 2, -2, 4, -4):
            for sq in (1, -1):
                for sz in (1, -1):
                    for k in range(-8, 9):
                        vals = []
                        for h in hs[r]:
                            Q = sq*h**e; z = sz*h**k
                            vals.append(complex(Freg(z, Q, r)) if sq == 1 else complex(Fsum(z, Q, r)))
                        famo[(r, e, sq, sz, k)] = np.array(vals)
    for name, mf in (("Poincare sphere W(-1; -1)", (-1, (-1,))), ("Vol3", VOL3)):
        Tr = {r: np.array([complex(so3(r, j, *mf)) for j in range(1, r)]) for r in RS}
        best = (9.0, None)
        for hp in (0, 1):
            for key in [k[1:] for k in famo if k[0] == RS[0]]:
                for pn, pf in pref.items():
                    worst = None
                    for r in RS:
                        res = residuals(Tr[r]*(hs[r]**2 - 1)**hp, pf(hs[r])*famo[(r,) + key], hs[r]); worst = res if worst is None else np.maximum(worst, res)
                    if worst.min() < best[0]:
                        i, j = np.unravel_index(np.argmin(worst), worst.shape); best = (float(worst.min()), (hp, key, pn, int(S[i]), int(S[j])))
        (hp, (e, sq, sz, k), pn, s1, s2) = best[1]
        print(f"   {name}: smallest largest residual {best[0]:.1e}" + (f"  [(q - 1)^{hp} T, Q = {'-' if sq < 0 else ''}h^{e}, z = {'-' if sz < 0 else ''}h^{k}, P = {pn}, s1 = {s1}, s2 = {s2}]" if best[0] < 1e-5 else ""), flush=True)
