"""Addendum v121, the remark in section 6: G(e) = sum_s w_s F(e p^(-s)) with the sum over s outside.

  python3 spiral.py 5 0.03 1      (arg x in degrees, |t|, the sign e; about five minutes)

F = script F of v113, by its Taylor series (900 digits, because of the cancellation); H = script H of v114 (the theta
quotient), from its closed form at e and e/p and the homogeneous recurrence; P = F - H = F tilde of v114.
The table: for theta = s |t| cos(arg x), first an even s, then the next odd s: |t| log|P|, the distance of P from
(1 + p0)/(1 + p0 - y), |t| log|w_s P|, |t| log|w_s H|.  rho stands for |t|, G_P for the sum with P (which is G').
"""
import mpmath as mp, sys
mp.mp.dps = 900
Cl2 = mp.clsin(2, mp.pi/3); kap = mp.sqrt(2)/mp.mpf(3)**0.25
def qp(a, q, n=None):
    r = mp.mpc(1); x = a; k = 0
    while True:
        r *= (1 - x); x *= q; k += 1
        if n is not None:
            if k >= n: break
        elif abs(x) < mp.mpf(10)**(-90): break
    return r
def theta(x, q): return qp(x, q)*qp(q/x, q)
def run(epsdeg, rho, eps, thmax=13.0, dth=0.5, table=True):
    e = mp.mpf(epsdeg)*mp.pi/180
    t = rho*mp.exp(1j*(e - mp.pi/2))
    p0 = mp.exp(-t/2); p = -p0; q = p*p
    R = int(30/ mp.sqrt(rho*mp.sin(e))) + int(10/rho) + 50
    c = [mp.mpf(1)]
    for r in range(R): c.append(c[-1]*p**(2*r+2)/(1 - p**(2*r+3)))
    def F(y):
        s = mp.mpc(0)
        for r in range(R, -1, -1): s = s*y + c[r]
        return s
    Hf = lambda y: (1-p)*qp(q, q)*theta(-q*y, q)/(qp(p, q)*qp(-p/y, q))
    S = R
    w = [mp.mpc(1)]
    for s in range(1, S): w.append(w[-1]*p**s/(1 - p**(2*s)))
    Hs = [Hf(mp.mpc(eps)), Hf(eps/p)]
    for s in range(S-2): Hs.append((p + eps*p**(-s))*Hs[s])
    chk = max(abs(Hs[s]/Hf(eps*p**(-s)) - 1) for s in (2, 3, 10, 11) )
    T = {}; G = [mp.mpc(0), mp.mpc(0)]; GP = [mp.mpc(0), mp.mpc(0)]; TH = [mp.mpc(0), mp.mpc(0)]
    for s in range(S):
        y = eps*p**(-s); V = F(y); P = V - Hs[s]; T[s] = (y, V, P)
        G[s%2] += w[s]*V; GP[s%2] += w[s]*P; TH[s%2] += w[s]*Hs[s]
    L = lambda z: float(rho*mp.log(abs(z)))
    sg = -1
    A = kap/2*(1/(1 - mp.mpf(eps)/2*mp.exp(sg*1j*mp.pi/6)) + sg*1j/(1 + mp.mpf(eps)/2*mp.exp(sg*1j*mp.pi/6)))
    pred = A*mp.exp(sg*1j*Cl2/t)
    Gt, GPt, THt = sum(G), sum(GP), sum(TH)
    print(f"arg x = {epsdeg} deg, rho = {rho}, sign {eps:+d} (R = {R}; recursion of H against the closed form: {mp.nstr(chk,3)})")
    print(f"   rho log|G| = {L(Gt):.4f}, rho log|G_P| = {L(GPt):.4f}, rho log|theta part| = {L(THt):.4f} (even {L(TH[0]) if TH[0] != 0 else float('nan'):.4f}, odd {L(TH[1]):.4f}); Cl2 cos = {float(Cl2*mp.cos(e)):.4f}, (pi^2/12) sin = {float(mp.pi**2/12*mp.sin(e)):.4f}")
    print(f"   |G/pred - 1| = {mp.nstr(abs(Gt/pred-1),4)},  |G_P/pred - 1| = {mp.nstr(abs(GPt/pred-1),4)}")
    if not table: return
    for par in (0, 1):
        m = max((L(w[s]*T[s][2]), s) for s in T if s % 2 == par)
        print(f"   parity {par}: max rho log|w_s P_s| = {m[0]:.4f} at theta = {float(m[1]*rho*mp.cos(e)):.3f}")
    th = 0.0
    while th <= thmax:
        s0 = int(th/(rho*mp.cos(e)))//2*2
        row = f"   theta={th:5.2f}"
        for s in (s0, s0+1):
            y, V, P = T[s]; ad = (1+p0)/(1+p0-y)
            row += f" | rho log|P|={L(P):7.3f} |P/ad-1|={mp.nstr(abs(P/ad-1),2):>8} rho log|wP|={L(w[s]*P):7.3f} rho log|wH|={L(w[s]*Hs[s]) if Hs[s] != 0 else float('nan'):7.3f}"
        print(row); th += dth
a = sys.argv
run(float(a[1]), mp.mpf(a[2]), int(a[3]), table=(len(a) < 5))
