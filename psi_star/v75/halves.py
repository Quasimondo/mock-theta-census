"""Addendum v75: the other halves. The pair u, v of the sign twist at the fixed point and its other halves; f_1*, f_0* below the axis.
   U(z) = sum_{n>=0} z^n r^(n(n+1)) (-r;r^2)_n,  u = U(-1), v = U(-r^2);  the bilateral sums  bil = (sum_{n in Z} at z = -1, at z = -r^2);
   other halves  uc = sum_k (-1)^k r^(2k^2+3k+1)/(-r;r^2)_(k+1),  vc = sum_k (-1)^k r^(2k^2+k-1)/(-r;r^2)_(k+1)   (w - wc = bil).
   (a) exact power series in r, order ORD:  Lemma P43:  bil = that (A1, -A2/r),  that = (r;r^2)(r^4;r^4)/(-r;r^2);  theta = sum eps'_n r^(n(n+1)/2) = (r;r^2)(r^4;r^4);
       identities (I), (II) of v2 in the form  (psi_1* - f_1*/2, F(-q) - f_0*/(2q)) = (theta_4/2) (R_1, -R_0/q);   the series f_1*°, f_0*° and the homogeneous vector below the axis
   (b) above the axis (20 digits, N and M of psi_star/v39/twist.py):  Theorem 70:  wc(r) = N + M wc(rt);  bil = M bil';  bil = f^(-2) D+
   (c) above the axis:  Lemma P44:  (f_1*/2, f_0*/(2q)) = Nc + Mc wc(-p),  (psi_1*, F(-q)) = Nc + Mc w(-p)   (Nc, Mc: the kernel and state integrals of the type y = -q at a = 1/2, 1/2 + x)
   (d) below the axis (22 digits; psi_star/v72/cusp1.py):  for G1 = (t/2) V- + ((W + E(Z) s^h)/2) V+:  Nc + Mc G1(-P) = (X + E(Z) sigma^h) U+ + Y U-,  E = 0, 1, Z
Usage: python3 halves.py [a b c d] [ORD]"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
args = [t for t in sys.argv[1:] if not t.isdigit()]; parts = args or ["a", "b", "c", "d"]
ORD = int([t for t in sys.argv[1:] if t.isdigit()][0]) if [t for t in sys.argv[1:] if t.isdigit()] else 300

def part_a(N):
    def mul(a, b):
        r = [0]*(N + 1)
        for i, u in enumerate(a):
            if u:
                for j in range(N + 1 - i):
                    if b[j]: r[i + j] += u*b[j]
        return r
    def inv(a):
        r = [0]*(N + 1); r[0] = 1
        for n in range(1, N + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1) if a[k])
        return r
    one = [1] + [0]*N
    def sh(a, e, c=1):
        r = [0]*(N + 1)
        for i in range(max(0, -e), N + 1 - e):
            if 0 <= i <= N and a[i]: r[i + e] = c*a[i]
        return r
    add = lambda *v: [sum(t) for t in zip(*v)]
    sc = lambda c, a: [c*u for u in a]
    def fac(e, s):
        f = one[:]
        if e <= N: f[e] += s
        return f
    def prod(e0, step, s):
        r = one[:]; e = e0
        while e <= N: r = mul(r, fac(e, s)); e += step
        return r
    EPS = (1, 1, -1, -1); EPSP = (1, -1, -1, 1)
    KM = 2
    while KM*KM <= N + 10: KM += 1
    # (-r;r^2)_n and its inverse, 1/(r^2;r^2)_m
    po = [one[:]]
    for n in range(1, 2*KM + 3): po.append(mul(po[-1], fac(2*n - 1, 1)))
    ipo = [inv(t) for t in po]
    i2 = [one[:]]
    for m in range(1, 2*KM + 3): i2.append(mul(i2[-1], inv(fac(2*m, -1))))
    u = add(*[sh(po[n], n*n + n, (-1)**n) for n in range(2*KM)]); v = add(*[sh(po[n], n*n + 3*n, (-1)**n) for n in range(2*KM)])
    uc = add(*[sh(ipo[k + 1], 2*k*k + 3*k + 1, (-1)**k) for k in range(KM)])
    rvc = add(*[sh(ipo[k + 1], 2*k*k + k, (-1)**k) for k in range(KM)])                      # r * vc
    A1 = add(*[sh(i2[m], m*(m + 1)//2, EPS[m % 4]) for m in range(2*KM + 2)]); A2 = add(*[sh(i2[m], m*(m + 3)//2, EPSP[m % 4]) for m in range(2*KM + 2)])
    theta = [0]*(N + 1); n = 0
    while n*(n + 1)//2 <= N: theta[n*(n + 1)//2] += EPSP[n % 4]; n += 1
    that = mul(theta, inv(prod(1, 2, 1)))
    print(f"(a) exact power series in r to order {N}")
    print("   theta = sum eps'_n r^(n(n+1)/2) = (r;r^2)(r^4;r^4):", theta == mul(prod(1, 2, -1), prod(4, 4, -1)))
    print("   Lemma P43: u - uc = that A1:", [a - b for a, b in zip(u, uc)] == mul(that, A1), ";  r (v - vc) = -that A2:", [a - b for a, b in zip(sh(v, 1), rvc)] == sc(-1, mul(that, A2)))
    print("       u  =", u[:12], "\n       uc =", uc[:12], "\n       r v  =", sh(v, 1)[:12], "\n       r vc =", rvc[:12])
    # identities (I), (II) in q (same arithmetic, variable q)
    mq = [one[:]]
    for n in range(1, 2*KM + 3): mq.append(mul(mq[-1], fac(n, 1)))
    imq = [inv(t) for t in mq]
    iq = [one[:]]
    for n in range(1, 2*KM + 3): iq.append(mul(iq[-1], inv(fac(n, -1))))
    psi1 = add(*[sh(mq[n], n*(n + 1)//2, (-1)**n) for n in range(2*KM)]); Fq = add(*[sh(mq[n], n*(n + 3)//2, (-1)**n) for n in range(2*KM)])
    f1 = add(*[sh(imq[n], n*n + n, (-1)**n) for n in range(KM + 1)]); f0 = add(*[sh(imq[n], n*n, (-1)**n) for n in range(KM + 1)])
    R1 = add(*[sh(iq[n], n*n + n, (-1)**n) for n in range(KM + 1)]); R0 = add(*[sh(iq[n], n*n, (-1)**n) for n in range(KM + 1)])
    th4 = [0]*(N + 1); n = 0
    while n*n <= N: th4[n*n] += (1 if n == 0 else 2)*(-1)**n; n += 1
    print("   (II): 2 psi_1* - f_1* = theta_4 R_1:", [2*a - b for a, b in zip(psi1, f1)] == mul(th4, R1), ";  (I): 2q F(-q) - f_0* = -theta_4 R_0:", [2*a - b for a, b in zip(sh(Fq, 1), f0)] == sc(-1, mul(th4, R0)))

def numerics():
    global mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, quad, I
    from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, quad
    I = mpc(0, 1)
def uvc(r):
    uc = vc = mpc(0); k = 0
    while abs(r)**(2*k*k + k - 1) > mpf(10)**(-mp.dps - 8) or k < 3:
        d = qp(-r, r*r, k + 1); uc += (-1)**k*r**(2*k*k + 3*k + 1)/d; vc += (-1)**k*r**(2*k*k + k - 1)/d; k += 1
    return matrix([uc, vc])
mx = lambda v: nstr(max(abs(t) for t in v), 3)

def part_b():
    sys.path.insert(0, os.path.join(here, "..", "v39"))
    import twist
    mp.dps = 20
    print("(b) above the axis: the law of the pair for the other halves (20 digits)")
    EPS = (1, 1, -1, -1); EPSP = (1, -1, -1, 1)
    for tau in (mpc("0.3", "0.9"), mpc("-0.4", "1.1"), mpc("0.8", "0.7")):
        r = exp(pi*I*tau); rt = exp(-pi*I/tau)
        N, M = twist.NM(tau)
        w, wt = twist.uv(r), twist.uv(rt); wc, wct = uvc(r), uvc(rt)
        e1 = mx(w - N - M*wt); e2 = mx(wc - N - M*wct)
        bil, bilt = w - wc, wt - wct
        e3 = mx(bil - M*bilt)
        def Dp(t, tt):
            A1 = twist.nahm(t, EPS, 1); A2 = twist.nahm(t, EPSP, 3)
            return exp(-pi*I*tt/12)*qp(t*t, t*t)*matrix([A1, -A2/t])
        f = exp(-pi*I*tau/24)*qp(-r, r*r); ft = exp(pi*I/(24*tau))*qp(-rt, rt*rt)
        e4 = mx(bil - Dp(r, tau)/f**2); e5 = nstr(abs(f - ft), 3)
        print(f"   tau = {nstr(tau, 3)}: w = N + M w' {e1};  wc = N + M wc' {e2};  bil = M bil' {e3};  bil = f^(-2) D+ {e4};  f(-1/tau) = f(tau) {e5}", flush=True)

def NcMc(x):
    """kernel and state integrals of the type y = -q at a = 1/2, 1/2 + x, normalised as in v72: Nc = (c_a J(a/b)), Mc rows (-c_a I((a-1)/b), c_a p I(a/b)), c_a = i Pf e^(-pi i a)"""
    sys.path.insert(0, os.path.join(here, "..", "v38"))
    from other import _phi, _pts
    from mpmath import arg
    b = sqrt(x); q = exp(2*pi*I*x); p = exp(-pi*I/x); Phi = _phi(x)
    d = min(mpf(2)/5, (pi/2 - abs(arg(b)))/2); e = exp(-I*d); pts = _pts(10 if d >= mpf(2)/5 else 16)
    def J(a, kernel=True):
        f = (lambda y: exp(-pi*I*y*y + 2*pi*(a/b)*y)/(Phi(y)*(1 + exp(2*pi*y/b)))) if kernel else (lambda y: exp(-pi*I*y*y + 2*pi*(a/b)*y)/Phi(y))
        return quad(lambda t: f(t*e)*e, pts)
    Pf = qp(-q, q)/(b*exp(2*pi*I*x/8)*qp(p, p*p))
    Nc = []; rows = []
    for a in (mpf(1)/2, mpf(1)/2 + x):
        c = I*Pf*exp(-pi*I*a)
        Nc.append(c*J(a)); rows.append([-c*J(a - 1, False), c*p*J(a, False)])
    return matrix(Nc), matrix(rows), q, p

def part_c():
    sys.path.insert(0, os.path.join(here, "..", "v39"))
    import twist
    mp.dps = 20
    print("(c) above the axis: the two halves of F at z = -1, -q through the same integrals (Lemma P44; 20 digits)")
    for x in (mpc("0.3", "0.8"), mpc("-0.2", "1.0")):
        Nc, Mc, q, p = NcMc(x)
        K = 60
        F1 = sum((-1)**n*q**(n*(n + 1)//2)*qp(-q, q, n) for n in range(K)); Fq = sum((-1)**n*q**(n*(n + 3)//2)*qp(-q, q, n) for n in range(K))
        f1 = sum((-1)**n*q**(n*n + n)/qp(-q, q, n) for n in range(K)); f0 = sum((-1)**n*q**(n*n)/qp(-q, q, n) for n in range(K))
        R1 = sum((-1)**n*q**(n*n + n)/qp(q, q, n) for n in range(K)); R0 = sum((-1)**n*q**(n*n)/qp(q, q, n) for n in range(K))
        th4 = sum((-1)**n*q**(n*n) for n in range(-K, K + 1))
        w = twist.uv(-p); wc = uvc(-p)
        e1 = mx(matrix([F1, Fq]) - Nc - Mc*w); e2 = mx(matrix([f1/2, f0/(2*q)]) - Nc - Mc*wc)
        e3 = mx(Mc*(w - wc) - th4/2*matrix([R1, -R0/q]))
        print(f"   x = {nstr(x, 3)}: (psi_1*, F(-q)) = Nc + Mc w(-p) {e1};  (f_1*/2, f_0*/(2q)) = Nc + Mc wc(-p) {e2};  Mc bil(-p) = (theta_4/2)(R_1, -R_0/q) {e3}", flush=True)

def part_d():
    sys.path.insert(0, os.path.join(here, "..", "v72"))
    import cusp1
    from cusp1 import Pt, Vp, Vm
    mp.dps = 22
    print("(d) below the axis: Nc + Mc G1(-P) = (X + E(Z) sigma^h) U+ + Y U-  for the solutions G1 with W1 = W + E(Z) s^h (22 digits)")
    for x in (mpc("0.3", "-0.6"), mpc("-0.4", "-0.7")):
        p = Pt(x); P = p.P; Q = p.Q; R = -P
        phiR = sum(R**(n*n) for n in range(-80, 81))
        sh_ = phiR*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
        Z = R/qp(-R, R*R)**24
        psiQ = sum(Q**(n*(n + 1)//2) for n in range(80)); sQ = sqrt(Q)
        sigh = -psiQ*(qp(-sQ, Q)**8 + qp(sQ, Q)**8)/(4*qp(-Q, Q)**4)
        R0 = sum((-1)**n*Q**(n*n)/qp(Q, Q, n) for n in range(60)); R1 = sum((-1)**n*Q**(n*n + n)/qp(Q, Q, n) for n in range(60))
        res = []
        for name, E in (("0", 0), ("1", 1), ("Z", Z)):
            G1 = p.t/2*Vm(R) + (p.W + E*sh_)/2*Vp(R)
            res.append(f"E = {name}: {mx(p.N + p.M*G1 - ((p.X + E*sigh)*p.Up + p.Y*p.Um))}")
        e2 = mx(p.Up - qp(-Q, Q)*matrix([R0, -Q*R1]))
        print(f"   x = {nstr(x, 3)}: " + "; ".join(res) + f";  U+ = (-Q;Q)(R_0(Q), -Q R_1(Q)) {e2};  Z(-P) + 2^(-12) Q^(-1) (-Q;Q)^(-24) = {nstr(abs(Z + 1/(4096*Q*qp(-Q, Q)**24)), 3)}", flush=True)

if __name__ == "__main__":
    if "a" in parts: part_a(ORD)
    if set(parts) & set("bcd"): numerics()
    if "b" in parts: part_b()
    if "c" in parts: part_c()
    if "d" in parts: part_d()
