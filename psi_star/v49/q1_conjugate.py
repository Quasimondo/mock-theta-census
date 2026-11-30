"""Addendum v49: the terms beyond all orders at q = 1 and at a third root of unity (answer to F1 of stress test round 5).
   Notation: O(e^(-w)) ~ c0 e^(E/w) S(w), E = pi^2/20, c0 = sqrt(2/sqrt 5), S = 1 + d_1 w + ... (the primary term; v45, v48).
   (a) The series at the second saddle x = (3 + sqrt 5)/2 is the Galois conjugate S^sigma of S (sqrt 5 -> -sqrt 5: d_j -> (-1)^j d_j).
   (b) On rays near the imaginary axis, a least-squares fit of
           O(e^(-w))/(c0 e^(E/w)) = S(w) (1 + a_1 P + a_2 P^2 + ...) + kappa e^(-8 pi^2/(5w)) S^sigma(w) (b_0 + b_1 P + ...),   P = e^(-2 pi^2/w),
       kappa = +i for arg w < 0 and -i for arg w > 0, against the two series of Proposition K':
           A(P) = sum_k (-1)^k P^(k^2)/(P;P)_(2k) = 1 - P - P^2 - 2P^3 - P^4 - 2P^5 - P^6 - ...,
           B(P) = sum_k (-1)^k P^(k(k+2))/(P;P)_(2k+1) = 1 + P + P^2 + 0 + 0 - P^5 - 2P^6 - ...
   (c) zeta = e(1/3): D = O - (primary, truncated at its smallest term) against e^(E'/w) x (Galois conjugate of the closed-form series of v48), E' = -31 pi^2/180.
       Printed: k = D/(...), and k^2/(c0^2)^sigma, which tends to e(1/3).
   (d) The Bessel series of the primary term converges: ratio of consecutive terms -> E/S = -1/8.
Usage: python3 q1_conjugate.py"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v48"))
from roots import *
from mpmath import sqrt, pi as mpi, nstr, mpf, mpc, exp, cos, sin, matrix, qr_solve, besseli
ctx.prec = 1500; mp.dps = 60
K = 60
E, c = expansion(0, 1, K)[0]; E = tomp(E, 60); c = [tomp(x, 60) for x in c]
d = [x/c[0] for x in c]; ds = [x*(-1)**k for k, x in enumerate(d)]
# (a)
phi2 = (3 + arb(5).sqrt())/2
res = series(Fr(1, 2), Fr(1, 4), acb(0), [(acb(1), Fr(1))], acb(phi2), 40)
a = [mpc(1)] + [tomp(x, 60)*2**n for n, x in enumerate(res["a"], 1)]
exs = [mpc(1)]
for n in range(1, 41): exs.append(exs[-1]*(-mpf(1)/12)/n)
d2 = [sum(a[i]*exs[n - i] for i in range(n + 1)) for n in range(41)]
print("(a) series at the second saddle x = (3 + sqrt 5)/2 against (-1)^j d_j, j = 1..40: largest relative difference",
      nstr(max(abs(d2[j]/ds[j] - 1) for j in range(1, 41)), 3), ";  D = -Phi'' there:", nstr(tomp(res["D"], 20).real, 15), "(-sqrt5/2)")
print("    d_1..d_4 =", [nstr(d[j].real, 15) for j in range(1, 5)], ";  at the second saddle:", [nstr(d2[j].real, 15) for j in range(1, 5)])
def opt(coef, w):
    s = mpc(0); pw = mpc(1); best = None
    for x in coef:
        t = x*pw; pw *= w
        if best is not None and abs(t) > best: break
        best = abs(t); s += t
    return s
# (b)
NA = 7
def poch(P, n):
    r = mpf(1)
    for j in range(1, n + 1): r *= 1 - P**j
    return r
def exact_coeffs(kind, M=8):
    # power series coefficients of A or B up to P^(M-1), by integer arithmetic
    def inv_poch(n):
        s = [1] + [0]*(M - 1)
        for j in range(1, n + 1):
            for i in range(j, M): s[i] += s[i - j]
        return s
    out = [0]*M; k = 0
    while True:
        e = k*k if kind == "A" else k*(k + 2)
        if e >= M: return out
        s = inv_poch(2*k if kind == "A" else 2*k + 1)
        for i in range(M - e): out[e + i] += (-1)**k*s[i]
        k += 1
print("(b) exact series: A =", exact_coeffs("A"), ";  B =", exact_coeffs("B"))
for side in (-1, 1):
    pts = [rho*mpc(cos(side*th), sin(side*th)) for th in (1.555, 1.5591, 1.563, 1.5655) for rho in [mpf(1)/k for k in range(60, 101, 4)]]
    A = matrix(len(pts), 2*NA); b = matrix(len(pts), 1)
    for i, w in enumerate(pts):
        val, lost = direct_auto(0, 1, w, digits=45)
        S = opt(d, w); Ss = opt(ds, w); P = exp(-2*mpi**2/w); e2 = -side*1j*exp(-8*mpi**2/(5*w))
        b[i] = val/(c[0]*exp(E/w)) - S
        for k in range(1, NA + 1): A[i, k - 1] = S*P**k
        for k in range(NA): A[i, NA + k] = e2*Ss*P**k
    sc = [max(abs(A[i, j]) for i in range(len(pts))) for j in range(2*NA)]
    for j in range(2*NA):
        for i in range(len(pts)): A[i, j] /= sc[j]
    sol, resid = qr_solve(A, b)
    ea = exact_coeffs("A"); eb = exact_coeffs("B")
    print(f"    arg w {'>' if side > 0 else '<'} 0 (kappa = {'-i' if side > 0 else '+i'}), {len(pts)} points, |P| from {nstr(min(abs(exp(-2*mpi**2/w)) for w in pts), 2)} to {nstr(max(abs(exp(-2*mpi**2/w)) for w in pts), 2)}; residual {nstr(resid, 3)}")
    print("       a_1..a_7 - exact:", [nstr(abs(sol[j]/sc[j] - ea[j + 1]), 2) for j in range(NA)])
    print("       b_0..b_6 - exact:", [nstr(abs(sol[NA + j]/sc[NA + j] - eb[j]), 2) for j in range(NA)])
# (c)
ctx.prec = 1200
E3, c3 = expansion(1, 3, 44)[0]; E3 = tomp(E3, 60); c3 = [tomp(x, 60) for x in c3]
s3 = sqrt(3); s5 = sqrt(5); I = mpc(0, 1)
def forms(sg):
    c02 = mpf(3)/2 - sg*s5/10 + I*(s3/2 + sg*s3*s5/10)
    dd = [mpc(1), -sg*11*s5/40 - I*s3/20, mpf(4089)/3200 + sg*I*17*s3*s5/160, -sg*1137419*s5/384000 - I*195559*s3/192000, mpf(939698507)/20480000 + sg*I*5229373*s3*s5/1536000]
    return c02, dd
c02s, dsg = forms(-1)
Ep = -31*mpi**2/180
print("(c) zeta = e(1/3):  e(1/3) =", nstr(exp(2j*mpi/3), 10))
for th in (1.5, -1.5):
    for rho in (mpf(1)/200, mpf(1)/400, mpf(1)/800):
        w = rho*mpc(cos(th), sin(th))
        val, lost = direct_auto(1, 3, w, digits=50)
        D = val - exp(E3/w)*opt(c3, w)
        k = D/(exp(Ep/w)*sum(dsg[j]*w**j for j in range(5)))
        print(f"    arg w = {th:+.1f}, |w| = 1/{int(1/rho)}: |D/O| = {nstr(abs(D/val), 3)};  k = {nstr(k, 12)};  k^2/(c0^2)^sigma = {nstr(k*k/c02s, 12)}")
# (d)
print("(d) terms t_j = c_j (E/n)^((j+1)/2) I_(j+1)(2 sqrt(E n)) of the primary term at q = 1")
for n in (10, 500, 6000):
    x = 2*sqrt(E*n); r = sqrt(E/n)
    t = [c[j]*r**(j + 1)*besseli(j + 1, x) for j in range(61)]
    print(f"    n = {n}: 2 sqrt(E n) = {nstr(x.real, 6)};  |t_j| at j = 0, 20, 40, 60: {[nstr(abs(t[j]), 3) for j in (0, 20, 40, 60)]};  t_60/t_59 = {nstr((t[60]/t[59]).real, 6)}  (E/S = -1/8)")
