# Spot check of addenda v40-v43 (Claude Opus, own code).
# (1) v42 Theorem 32 (a) at random (zeta, y, x) with z = -zeta^2 y/q, and (b), (d).
# (2) v41/v40: A1 A3 + A2 B1 = 2 and the single-sum formula for mu_+ = A3 u - r B1 v, exactly as integer power series to r^150.
# (3) v43: the asymptotics of O(q) = G(1; q) at q = e^-eps (Jang's leading term and c1 = sqrt5/40) and at q = -e^-eps.
import mpmath as mp
mp.mp.dps = 30
E = mp.expjpi
def poch(a, q, n):
    r = mp.mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
print('(1) v42 Theorem 32')
for (ze, y, x) in ((mp.mpc(0.3, 0.2), mp.mpc(0.6, -0.5), mp.mpc(0.1, 0.25)), (mp.mpc(-0.7, 0.4), mp.mpc(-1.1, 0.3), mp.mpc(-0.2, 0.3))):
    q = E(2*x); q14 = lambda k: E(x*k/2)            # q^(k/4)
    z = -ze**2*y/q
    F = lambda zz: mp.fsum(zz**n*E(x*n*(n+1))*poch(y, q, n) for n in range(120))
    H = lambda s: mp.fsum(s**m*q14(m*m)/poch(q, q, m) for m in range(120))
    def Ty(s):
        tot = mp.mpc(0); Tn = mp.mpc(0); qm = mp.mpc(1)
        for n in range(160):
            Tn += (q/y)**n/qm; qm *= 1 - q**(n+1)
            tot += (s*y)**n*q14(n*(n-2))*Tn
        return tot
    zp = ze*q14(2)                                    # zeta' = zeta q^(1/2) replaces z by zq
    a = abs(F(z) - (H(-ze)*Ty(ze) + H(ze)*Ty(-ze))/2)
    # (d): T_y(zeta) - c T_y(zeta') = H(zeta'); c from the proof: c T_y(zeta') = sum_{n>=1} (zeta y)^n q^{n(n-2)/4} T_{n-1}
    cc = ze*y*q14(-1)
    d = abs(Ty(ze) - cc*Ty(zp) - H(zp))
    print(f'  zeta = {mp.nstr(ze,3)}, y = {mp.nstr(y,3)}, x = {mp.nstr(x,3)}: (a) {mp.nstr(a,2)} (|F| {mp.nstr(abs(F(z)),3)});  (d) with c = zeta y q^(-1/4): {mp.nstr(d,2)}')
print('(2) v40/v41, exact power series in r to r^150')
K = 151
def mul(A, B): return [sum(A[i]*B[k-i] for i in range(k+1)) for k in range(K)]
def inv_poch2(m):                                     # 1/(r^2; r^2)_m as a series
    s = [1] + [0]*(K-1)
    for j in range(1, m+1):
        g = [0]*K                                     # 1/(1 - r^{2j}) = sum r^{2jk}
        for k in range(0, K, 2*j): g[k] = 1
        s = mul(s, g)
    return s
inv = [inv_poch2(m) for m in range(18)]
eps, epsp = (1, 1, -1, -1), (1, -1, -1, 1)
def Aser(sig, sh):                                    # sum sig_m r^{m(m+sh)/2}/(r^2;r^2)_m
    t = [0]*K
    for m in range(18):
        e = m*(m+sh)//2
        if e >= K: break
        for k in range(K - e): t[k+e] += sig[m % 4]*inv[m][k]
    return t
A1, A3, B1, A2 = Aser(eps, 1), Aser(eps, 3), Aser(epsp, 1), Aser(epsp, 3)
lhs = [a + b for a, b in zip(mul(A1, A3), mul(A2, B1))]
print('  A1 A3 + A2 B1 = 2:', lhs[0] == 2 and all(v == 0 for v in lhs[1:]))
def uvser(sh):                                        # sum (-1)^n r^{n^2+sh n} (-r; r^2)_n
    t = [0]*K; pr = [1] + [0]*(K-1); n = 0
    while n*n + sh*n < K:
        e = n*n + sh*n
        for k in range(K - e): t[k+e] += (-1)**n*pr[k]
        f = [0]*K; f[0] = 1
        if 2*n+1 < K: f[2*n+1] = 1
        pr = mul(pr, f); n += 1
    return t
u, v = uvser(1), uvser(3); rv = [0] + v[:-1]
mu = [a - b for a, b in zip(mul(A3, u), mul(B1, rv))]
ss = [0]*K
for n in range(0, 20):
    e = n*(n+1)//2
    if e >= K: break
    Tn = [0]*K
    for m in range(n+1):
        for k in range(K - m): Tn[k+m] += (-1)**m*inv[m][k] if m < 18 else 0
    for k in range(K - e): ss[k+e] += epsp[n % 4]*Tn[k]
print('  mu_+ = sum eps\'_n r^{n(n+1)/2} T_n:', mu == ss, '   first coefficients of mu_+/(r^2;r^2)_inf: see v40')
print('(3) v43: O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m near q = 1 and q = -1')
Cl2 = mp.clsin(2, mp.pi/3)
def O(q, M=4000):
    s = mp.mpf(0); den = mp.mpf(1); qm = mp.mpf(1)
    for m in range(M):
        if m: den *= 1 - q**(2*m)
        t = q**(m*(m+1)//2)/den
        s += t
        if m > 50 and abs(t) < mp.mpf(10)**-35: break
    return s
vals = []
for e in (mp.mpf('0.04'), mp.mpf('0.02'), mp.mpf('0.01')):
    lead = mp.sqrt(2/mp.sqrt(5))*mp.exp(mp.pi**2/(20*e)); rat = O(mp.exp(-e))/lead
    vals.append((e, rat))
    osc = (2/mp.mpf(3)**0.25)*mp.cos(Cl2/(2*e) + mp.pi/4)
    print(f'  eps = {e}: O(e^-eps)/lead = {mp.nstr(rat,12)};  O(-e^-eps) = {mp.nstr(O(-mp.exp(-e)),8)}, predicted {mp.nstr(osc,8)}, difference/eps {mp.nstr((O(-mp.exp(-e)) - osc)/e,4)}')
(e1, r1), (e2, r2), (e3, r3) = vals
c1 = -(2*(r3 - 1)/e3 - (r2 - 1)/e2)                 # Richardson on (r - 1)/eps = -c1 + c2 eps (eps halved)
print(f'  c1 by Richardson = {mp.nstr(c1,8)};  sqrt5/40 = {mp.nstr(mp.sqrt(5)/40,8)}')
