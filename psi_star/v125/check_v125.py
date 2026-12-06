"""Independent check of addendum v125 (k = 3), Claude Opus 5.5, 6 Dec 2026. Own code from the text and from v101 §1 (the rules);
nothing from collapse3.py or rank.py. Exact; series in r = Q^(1/2), Laurent, with a fixed offset.
  1. Theorem 125: the coefficient of u_{-kappa} in R_{3,l} and R^(3)_{3,l}, collected from the double sum of the rule (all tuples
     n1 <= m, j), against h_kappa, h'_kappa of the theorem (with <.>, Z_l(r), zeta_l from their definitions), kappa <= 14, l = 1, 2, 3.
  2. The collapsed rules sum_kappa h u_{-kappa} against -N^-_{(7,7-2l)} and +N^-_{(1,7-2l)} (lattice values from the k = 1 cone sums).
  3. The middle components: rule(B5(3,l)) = sum h_kappa (u_{-kappa} + u_{1-kappa}), rule(B3(3,l)) = sum h_kappa (u_{2-kappa} + (1+Q) u_{1-kappa})
     against Observation M15: -N^-_{(alpha,beta)} + sum_{i=0}^{e} Q^{i(e-i)}, e = (beta - alpha)/2.
  4. The constant terms of the matrix Z (det = -1) and the identity <Z U> = Z_e U_e + Q Z_o U_o (by construction).
Controls: 1 with h_{2i} without <.> (both signs of r kept); 3 without the Laurent polynomial.
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq

SB = int(sys.argv[1]) if len(sys.argv) > 1 else 100     # order in r
OFF = 32                                                 # all Laurent series carry r^OFF
L = SB + OFF
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def rm(e): return fmpq_poly([0]*e + [1])
def tr(p, n=None):
    n = L if n is None else n; c = p.coeffs()[:n]; return fmpq_poly(c) if c else fmpq_poly(0)
def inv(p, n=None):
    n = L if n is None else n
    c = p.coeffs(); out = [fmpq(0)]*n; out[0] = 1/c[0]
    for m in range(1, n):
        acc = fmpq(0)
        for i in range(1, min(m, len(c) - 1) + 1):
            if c[i] != 0: acc += c[i]*out[m - i]
        out[m] = -acc/c[0]
    return fmpq_poly(out)
def poch(m, start, step, sign=1):                         # prod_{i<m} (1 - sign r^{start + step i})
    p = fmpq_poly([1])
    for i in range(m):
        if start + step*i < L: p = tr(p*(1 - sign*rm(start + step*i)))
    return p
IQ = {}
def iq(m):                                                # 1/(Q;Q)_m in r
    if m not in IQ: IQ[m] = inv(poch(m, 2, 2))
    return IQ[m]
GB = {}
def gb(n, k):                                             # Gaussian binomial in Q, as poly in r
    if k < 0 or k > n or n < 0: return fmpq_poly(0)
    if (n, k) not in GB:
        GB[(n, k)] = fmpq_poly([1]) if k in (0, n) else tr(gb(n - 1, k - 1) + rm(2*k)*gb(n - 1, k))
    return GB[(n, k)]
def sh(p, e):                                             # multiply by r^e, e may be negative (exactly divisible)
    if e >= 0: return tr(rm(e)*p)
    c = p.coeffs()
    assert all(x == 0 for x in c[:-e]), 'not divisible'
    return fmpq_poly(c[-e:]) if len(c) > -e else fmpq_poly(0)
def even(p): return fmpq_poly([c if i % 2 == 0 else 0 for i, c in enumerate(p.coeffs())])

# ---------- the coefficient series (definitions of v125)
def Zl(l):
    acc = fmpq_poly(0)
    for t in range(0, 30):
        if l == 1: e, m = 2*t*t, 2*t
        elif l == 2:
            if t == 0: continue
            e, m = 2*t*t - 2*t + 1, 2*t - 1
        else: e, m = 2*t*t + 2*t + 1, 2*t
        if e >= L: break
        acc += tr(rm(e)*poch(t, 1, 2, -1)*iq(m))           # (-r; Q)_t = prod (1 + r^{1+2i})
    return tr(acc)
def zetal(l):
    acc = fmpq_poly(0)
    for a in range(0, 30):
        if l == 1: e, m = 2*(a*a + a), 2*a + 1
        elif l == 2: e, m = 2*a*a, 2*a
        else: e, m = 2*(a*a + 2*a + 1), 2*a + 1
        if e >= L: break
        acc += tr(rm(e)*poch(a, 2, 2, -1)*iq(m))           # (-Q; Q)_a
    return tr(acc)
Z = {l: Zl(l) for l in (1, 2, 3)}; ZE = {l: zetal(l) for l in (1, 2, 3)}

# h with offset: returns r^OFF * h
def h(l, kap):
    chi = (1 if l > 1 else 0) + (1 if l > 2 else 0); sg = (-1)**chi
    i = kap//2
    if kap % 2 == 0:
        X = sh(Z[l]*poch(i, 1, 2, -1), i*i - 2*i + OFF)
        return tr(sg*even(X)*iq(2*i))
    return tr(-sg*sh(ZE[l]*poch(i, 2, 2, -1), i*(i - 1) + OFF)*iq(2*i + 1))
def hp(l, kap):
    chi = (1 if l > 1 else 0) + (1 if l > 2 else 0); sg = (-1)**chi
    if kap % 2 == 1:
        i = (kap - 1)//2
        X = sh(Z[l]*poch(i, 1, 2, -1), i*i - 4*i - 3 + OFF)
        return tr(-sg*even(X)*iq(2*i))
    i = kap//2
    if i < 1: return fmpq_poly(0)
    return tr(sg*sh(ZE[l]*poch(i - 1, 2, 2, -1), (i*i - 5*i) + OFF)*iq(2*i - 1))
def h_noavg(l, kap):                                     # control: without <.>
    chi = (1 if l > 1 else 0) + (1 if l > 2 else 0); i = kap//2
    return tr((-1)**chi*sh(Z[l]*poch(i, 1, 2, -1), i*i - 2*i + OFF)*iq(2*i))

# ---------- 1. the coefficients from the double sum (v101 §1, k = 3)
def coeffs_from_rule(l, b, KMAX):
    chi1 = 1 if l > 1 else 0; chi2 = 1 if l > 2 else 0
    H = {kap: fmpq_poly(0) for kap in range(0, KMAX + 1)}
    for m in range(0, 40):
        for n1 in range(0, m + 1):
            c1 = 2*n1 + chi1 - b; c = 2*n1 + 2*m + chi1 + chi2 - 2*b
            if c1 < 0 or c < 0: continue
            if b == 0: e0 = -(n1*n1 + n1) - (m*m + m) - (m - n1)*c1 + m*c
            else: e0 = -n1*n1 - m*m - (m - n1)*c1 + m*c
            pre = tr(gb(m - n1 + c1, c1)*iq(c))
            for j in range(0, c + 1):
                kap = c - j if b == 0 else c + 1 - j
                if kap > KMAX: continue
                ex = e0 + j*(j - 1)//2 + (1 - m)*j + (0 if b == 0 else j - c - 1)
                if 2*ex + OFF >= L: continue
                term = sh(pre*gb(c, j), 2*ex + OFF)*((-1)**j)*(1 if b == 0 else -1)
                H[kap] += tr(term)
    return {k_: tr(v) for k_, v in H.items()}
KM = 14
ok = True; okc = True
for l in (1, 2, 3):
    C1 = coeffs_from_rule(l, 0, KM); C3 = coeffs_from_rule(l, 1, KM)
    for kap in range(0, KM + 1):
        ok &= C1[kap] == h(l, kap)
        if kap >= 1: ok &= C3[kap] == hp(l, kap)
        else: ok &= C3[0] == 0
        if kap % 2 == 0 and kap >= 2: okc &= C1[kap] == h_noavg(l, kap)
report('1. Theorem 125: the coefficients of u_{-kappa} from the double sum = h_kappa, h\'_kappa, kappa <= %d, l = 1, 2, 3, below r^%d' % (KM, SB), ok)
report('1 control: without <.> it fails', not okc)

# ---------- lattice values (in r) and cone sums
def cone(p, pp, al, be, E):
    out = {}
    Ymax = int((4*p*pp*(E + 2))**0.5) + 4*pp + 10
    for nu in range(-Ymax//(2*pp) - 2, Ymax//(2*pp) + 3):
        Y = 2*pp*nu + be
        for n in range(-abs(Y)//(2*p) - 2, abs(Y)//(2*p) + 3):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            num = p*Y*Y - pp*X*X + pp*al*al - p*be*be
            assert num % (8*p*pp) == 0
            e = num//(8*p*pp)
            if e >= E: continue
            w = Fr(1, 2) if abs(X) == abs(Y) else Fr(1)
            out[e] = out.get(e, 0) + w*(-1)**((n + nu) % 2)
    return {e: v for e, v in out.items() if v}
def cpoly(d, shift=OFF):                                 # dict in Q -> poly in r with offset
    c = [fmpq(0)]*L
    for e, v in d.items():
        if 0 <= 2*e + shift < L: c[2*e + shift] += fmpq(v.numerator, v.denominator)
    return fmpq_poly(c)
u = {0: -cpoly(cone(5, 3, 3, 1, SB), 0), -1: -tr(rm(2)*cpoly(cone(5, 3, 1, 1, SB), 0))}
for kap in range(0, 2*SB):
    u[-kap - 2] = tr(rm(2*(kap + 2))*(u[-kap] - 1) + rm(2)*u[-kap - 1])
u[1] = tr(1 - u[0] + sh(u[-1], -2))                     # u_1 = 1 - u_0 + Q^{-1} u_{-1}
u[2] = tr(1 - sh(u[1], 2) + u[0])                       # u_2 = 1 - Q u_1 + u_0
def collapsed(hf, shiftfun, kmin=0):
    acc = fmpq_poly(0)
    for kap in range(kmin, SB + 30):
        hk = hf(kap)
        if hk == 0: continue
        acc += tr(hk*shiftfun(kap))
    return tr(acc)
ok = True; ok3 = True; okc = True
for l in (1, 2, 3):
    beta = 7 - 2*l
    R1 = collapsed(lambda k_: h(l, k_), lambda k_: u[-k_])
    R3 = collapsed(lambda k_: hp(l, k_), lambda k_: u[-k_], 1)
    cut = L - 4
    ok &= tr(R1, cut) == tr(-cpoly(cone(9, 7, 7, beta, SB)), cut) and tr(R3, cut) == tr(cpoly(cone(9, 7, 1, beta, SB)), cut)
    # middle components
    B5 = collapsed(lambda k_: h(l, k_), lambda k_: u[-k_] + u[1 - k_])
    B3 = collapsed(lambda k_: h(l, k_), lambda k_: u[2 - k_] + (1 + rm(2))*u[1 - k_])
    for al, R in ((5, B5), (3, B3)):
        e = (beta - al)//2
        pd = {}
        for i in range(0, e + 1): pd[i*(e - i)] = pd.get(i*(e - i), 0) + 1
        rhs = tr(-cpoly(cone(9, 7, al, beta, SB)) + cpoly({k: Fr(v) for k, v in pd.items()}))
        ok3 &= tr(R, cut) == tr(rhs, cut)
        if pd: okc &= tr(R, cut) != tr(-cpoly(cone(9, 7, al, beta, SB)), cut)
report('2. Theorem 125 collapsed: rule(F1(3,l)) = -N^-(7, 7-2l), rule(F3(3,l)) = +N^-(1, 7-2l), below r^%d' % (SB - 4), ok)
report('3. the middle components B5(3,l), B3(3,l) with shifted lattice values = Observation M15, l = 1, 2, 3, below r^%d' % (SB - 4), ok3)
report('3 control: without the Laurent polynomial it fails where there is one', okc)
ZEv = {l: fmpq_poly([c if i % 2 == 0 else 0 for i, c in enumerate(Z[l].coeffs())]) for l in (1, 2, 3)}
ZOd = {l: Z[l] - ZEv[l] for l in (1, 2, 3)}
c0 = [[ZEv[l].coeffs()[0] if ZEv[l] != 0 else 0, (ZOd[l].coeffs()[1] if len(ZOd[l].coeffs()) > 1 else 0), ZE[l].coeffs()[0]] for l in (1, 2, 3)]
d0 = (c0[0][0]*(c0[1][1]*c0[2][2] - c0[1][2]*c0[2][1]) - c0[0][1]*(c0[1][0]*c0[2][2] - c0[1][2]*c0[2][0]) + c0[0][2]*(c0[1][0]*c0[2][1] - c0[1][1]*c0[2][0]))
report('4. the constant terms of Z are %s, determinant %s' % ([[int(x) for x in row] for row in c0], d0), d0 == -1)
print('ALL OK' if ok_all else 'SOME FAILED')
