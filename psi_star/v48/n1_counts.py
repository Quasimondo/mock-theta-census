"""Addendum v48: OE(n) against the sum over roots of unity.
   Primary terms.  For zeta = e(p/N):  O(zeta e^(-w)) ~ sum_E e^(E/w) (c_0 + c_1 w + ...)  (roots.expansion) contributes
       Z_zeta(n) = zeta^(-n) sum_E sum_j c_j (E/n)^((j+1)/2) I_(j+1)(2 sqrt(E n)),
   Z_N(n) = sum over the primitive zeta of order N.  Rate: Z_N grows like exp(rho_N sqrt n), rho_N = pi/(sqrt 5 N) (N odd), 2 sqrt(Cl_2(pi/3))/N (N even).
   Dual terms.  At q = -1 the expansion is multiplied by O(-p), p = e^(-pi^2/w) (v48 section 6):  the term b_T p^T, b_T = (-1)^T OE(T), contributes
       D2_T(n) = b_T x [Z_2(n) with E replaced by E - pi^2 T],   rate Cl_2/(2 pi sqrt T).
   At q = +-i the first dual term (coefficient -+i, exponent shift pi^2/4; fitted in d1_dual.py) contributes D4_1(n), rate Cl_2/(4 pi).
   Output: for n = 40000, 40001 the remainder after each term, in the order of the rates; for other n a summary.
   The expansions are cached in layers.pkl (about 15 minutes to compute; delete the file to recompute).
Usage: python3 n1_counts.py [NMAX] [QMAX]      (defaults 40000, 30)"""
import sys, time, pickle, os
from math import gcd
from roots import *
from mpmath import besseli, sqrt, log10, nstr, clsin, pi as mpi, mpf, mpc, exp, fabs, log
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
QMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 30
mp.dps = 170
CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "layers.pkl")
def oe(N):
    OE = [0]*(N + 1); cur = [0]*(N + 1); cur[0] = 1; m = 0
    while True:
        for i, x in enumerate(cur):
            if x: OE[i] += x
        m += 1
        if m*(m + 1)//2 > N: return OE
        new = [0]*(N + 1)
        for i in range(N + 1 - m): new[i + m] = cur[i]
        for i in range(2*m, N + 1): new[i] += new[i - 2*m]
        cur = new
def order_for(N): return 78 if N == 1 else 92 if N == 2 else 40 if N <= 4 else 26 if N <= 8 else 14
def rate(N): return float(mpi/sqrt(5)/N) if N % 2 else float(2*sqrt(clsin(2, mpi/3))/N)
def layer(N):
    """list of (p, [(E, [c_j])]) in mpmath, for p < N/2 coprime to N (p = 0 for N = 1, p = 1 for N = 2)"""
    ctx.prec = 2800 if N <= 2 else 1100 if N <= 4 else 700
    out = []
    for p in ([0] if N == 1 else [1] if N == 2 else [p for p in range(1, (N + 1)//2) if gcd(p, N) == 1]):
        if N == 2:                                  # the two exponentials are complex conjugates of each other
            E, c = expansion(1, 2, order_for(2), sign=+1)[0]; Em = tomp(E, 180); cm = [tomp(x, 180) for x in c]
            out.append((p, [(Em, cm), (Em.conjugate(), [x.conjugate() for x in cm])]))
        else:
            out.append((p, [(tomp(E, 180), [tomp(x, 180) for x in c]) for E, c in expansion(p, N, order_for(N))]))
    return out
def layers(QMAX, verbose=True):
    lays = pickle.load(open(CACHE, "rb")) if os.path.exists(CACHE) else {}
    for N in range(1, QMAX + 1):
        if N not in lays:
            t0 = time.time(); lays[N] = layer(N)
            if verbose: print(f"   layer N = {N:2d}: {len(lays[N])} root(s) with p < N/2, order {order_for(N)}, {time.time() - t0:.0f} s", flush=True)
            pickle.dump(lays, open(CACHE, "wb"))
    return lays
def bes_sum(E, c, n):
    """sum_j c_j (E/n)^((j+1)/2) I_(j+1)(2 sqrt(E n)), truncated at the smallest term"""
    x = 2*sqrt(E*n); r = sqrt(E/n); pw = r; best = None; part = mpc(0)
    for j, cj in enumerate(c):
        term = cj*pw*besseli(j + 1, x); pw *= r
        if best is not None and abs(term) > best and j > 3: break
        best = abs(term); part += term
    return part
def Z(N, lay, n, shift=0, coef=None):
    """primary term (shift = 0) or a dual term: exponents E - shift, each root's sum multiplied by coef(p) (default 1)"""
    tot = mpf(0)
    for p, ex in lay:
        s = sum(bes_sum(E - shift, c, n) for E, c in ex)*exp(-2j*mpi*mpf(p)*n/N)
        if coef is not None: s *= coef(p)
        tot += s.real if N <= 2 else 2*s.real
    return tot
if __name__ == "__main__":
    t0 = time.time(); OE = oe(NMAX + 1); print(f"exact OE(n) for n <= {NMAX + 1} ({time.time() - t0:.0f} s);  OE({NMAX}) has {len(str(OE[NMAX]))} digits")
    lays = layers(QMAX)
    Cl = clsin(2, mpi/3); cut = rate(QMAX)
    terms = [(rate(N), f"Z_{N}", (lambda n, N=N: Z(N, lays[N], n))) for N in range(1, QMAX + 1)]
    T = 1
    while float(Cl/(2*mpi*sqrt(T))) >= cut:
        if OE[T]: terms.append((float(Cl/(2*mpi*sqrt(T))), f"D2_{T}", (lambda n, T=T: (-1)**T*OE[T]*Z(2, lays[2], n, shift=T*mpi**2))))
        T += 1
    if float(Cl/(4*mpi)) >= cut:
        terms.append((float(Cl/(4*mpi)), "D4_1", (lambda n: Z(4, lays[4], n, shift=mpi**2/4, coef=lambda p: mpc(0, -1)))))
    terms.sort(key=lambda t: -t[0])
    print(f"{len(terms)} terms with rate >= {cut:.4f}, in the order of their rates:")
    print("   " + "  ".join(f"{name}: {r:.4f}" for r, name, f in terms))
    def run(n):
        rem = mpf(OE[n]); rows = []
        for r, name, f in terms:
            v = f(n); rows.append((name, r, rem, v)); rem -= v
        return rows, rem
    for n in (NMAX, NMAX + 1):
        rows, rem = run(n)
        print(f"n = {n}: OE(n) has {len(str(OE[n]))} digits.  Columns: term, rate, log10 |remainder before the term|, log10 |term|, remainder/term - 1")
        for name, r, before, v in rows:
            print(f"   {name:>5s}  {r:.4f}  {float(log10(fabs(before))):8.3f}  {float(log10(fabs(v))):8.3f}   {nstr(before/v - 1, 3):>10s}")
        print(f"   after all terms: log10 |remainder| = {float(log10(fabs(rem))):.3f};  remainder/OE(n) = {nstr(fabs(rem)/OE[n], 3)}", flush=True)
    print("summary: log10 of OE(n) and of the remainder after (a) Z_1, (b) Z_1 + Z_2, (c) all Z_N with N <= QMAX, (d) all terms; and the remainder (d) itself")
    for n in [n for n in (200, 201, 500, 501, 1000, 1001, 2000, 2001, 6000, 6001, 12000, 12001, 20000, 20001) if n < NMAX]:
        rows, rem = run(n)
        d = {name: v for name, r, before, v in rows}
        a = OE[n] - d["Z_1"]; b = a - d["Z_2"]; c = OE[n] - sum(v for name, v in d.items() if name.startswith("Z_"))
        print(f"   n = {n:5d}: {float(log10(OE[n])):7.3f}   (a) {float(log10(fabs(a))):7.3f}  (b) {float(log10(fabs(b))):7.3f}  (c) {float(log10(fabs(c))):7.3f}  (d) {float(log10(fabs(rem))):7.3f}    remainder {nstr(rem, 5)}", flush=True)
