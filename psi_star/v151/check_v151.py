"""Independent check of addendum v151, Claude Opus 5.5, 6 Dec 2026. Own code from the text of v151 and the definitions of
v143 (X_L), v144 (C, the sums N_{r,rho}) and §0.2 of the BLR theorem document (cone sums); nothing from proof.py or kernel.py.
Series in s = Q^{1/2} (fmpq_poly), exact, truncated below s^SB; Laurent polynomials in Q as dicts.
  0. The definitions: Lemma P117 of v143, sum_L Q^{L^2/4} X_L(r,s)/(Q)_L = Q^{(r-s)^2/4} N^(k)(s,2r)/(Q)inf, k <= 4, so that my X and
     N are the ones of v143 (and the second sum of X_L is tested by it).
  1. Lemma P135 (i): Q^{(kappa^2-(rho-r)^2)/4} X_kappa(r,rho)(1/Q) = Y_kappa(r,rho), by substituting Q -> 1/Q in X; k <= 5,
     kappa <= 30, -1 <= r <= k+2; the bound (iv) on ord Y_kappa for kappa <= 60.
  2. Lemma P135 (ii): mu_{N,kappa} from Theta = (Q)inf (z^2)inf (z^-2)inf computed as a product (not the triple product);
     the expansion of z^N + z^-N, |N| <= 14.
  3. Lemma P135 (iii): sum_kappa Y_kappa mu_{N,kappa}/(Q)_kappa = coefficient of z^N in G_{r,rho}, k <= 5, |N| <= 14.
  4. Lemma P136 as an identity of Laurent series (coefficient of z^d, |d| <= 30), b_beta from its definition, k <= 7, all l.
  5. Theorem 146 end to end: lattice values from the k = 1 cone sums and the three-term relation, N_{r,rho} from the v144
     definition (with X at 1/Q directly, not Y), C from N^(k), against -Q^{(r-1)/2} times the cone sums of k; k <= 5, all r, l.
Controls: 3 with G built from theta_rho + theta_-rho; 4 with the sign (-1)^(l-rho) dropped; 5 with r and k+2-r exchanged.
"""
import sys
from fractions import Fraction as Fr
from flint import fmpq_poly, fmpq, fmpz_poly

SB = int(sys.argv[1]) if len(sys.argv) > 1 else 80        # order in s = Q^(1/2)
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 5
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

# ---------- Laurent polynomials in Q as dicts {int exponent: int}
def dadd(a, b, c=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + c*v
        if out[e] == 0: del out[e]
    return out
GB = {}
def gb(n, m):                                         # Gaussian binomial as dict
    if m < 0 or m > n or n < 0: return {}
    if (n, m) not in GB:
        if m == 0 or m == n: GB[(n, m)] = {0: 1}
        else:
            a = gb(n - 1, m - 1); b = {e + m: v for e, v in gb(n - 1, m).items()}
            GB[(n, m)] = dadd(a, b)
    return GB[(n, m)]
def gbm(n, m2):                                       # [n; m2/2], m2 may be odd -> 0
    if m2 % 2: return {}
    return gb(n, m2//2)
def X(k, L, r, s):                                    # finitized character, v143/v151 formula; dict with Fraction-free int exps
    out = {}
    J = L//(k + 1) + 3
    for j in range(-J, J + 1):
        e1 = j*(k*(k + 1)*j + (k + 1)*r - k*s)
        out = dadd(out, {e + e1: v for e, v in gbm(L, L - r + s - 2*(k + 1)*j).items()})
        e2 = (k*j + r)*((k + 1)*j + s)
        out = dadd(out, {e + e2: v for e, v in gbm(L, L - r - s - 2*(k + 1)*j).items()}, -1)
    return out
def Ypoly(k, kap, r, rho):
    out = {}
    J = kap//(k + 1) + 3
    for j in range(-J, J + 1):
        out = dadd(out, {e + (k + 1)*j*j - rho*j: v for e, v in gbm(kap, kap - r + rho - 2*(k + 1)*j).items()})
        out = dadd(out, {e + (k + 1)*j*j + rho*j: v for e, v in gbm(kap, kap - r - rho - 2*(k + 1)*j).items()}, -1)
    return out
def Nk(k, rho, sig, E):                               # numerator of M(k+1, 2k+1), dict, exponents < E
    out = {}
    for n in range(-60, 61):
        for e, c in ((n*((k + 1)*(2*k + 1)*n + (2*k + 1)*rho - (k + 1)*sig), 1), (((k + 1)*n + rho)*((2*k + 1)*n + sig), -1)):
            if e < E: out[e] = out.get(e, 0) + c
    return {e: v for e, v in out.items() if v}

# ---------- series in s
def smono(e): return fmpq_poly([0]*e + [1])
def tr(p, n=None):
    n = SB if n is None else n; c = p.coeffs()[:n]; return fmpq_poly(c) if c else fmpq_poly(0)
def inv(p, n=None):
    n = SB if n is None else n
    c = p.coeffs(); c0 = c[0]; out = [fmpq(0)]*n; out[0] = 1/c0
    for m in range(1, n):
        acc = fmpq(0)
        for i in range(1, min(m, len(c) - 1) + 1):
            if c[i] != 0: acc += c[i]*out[m - i]
        out[m] = -acc/c0
    return fmpq_poly(out)
def dQ(d, shift2=0, lim=None):                                   # dict in Q (half-integer allowed via Fraction) -> poly in s, times s^shift2
    c = {}
    for e, v in d.items():
        e2 = int(2*Fr(e)) + shift2
        assert e2 >= 0, (e, shift2)
        if e2 < (SB if lim is None else lim): c[e2] = c.get(e2, 0) + v
    return fmpq_poly([fmpq(Fr(c.get(i, 0)).numerator, Fr(c.get(i, 0)).denominator) for i in range(max(c) + 1)]) if c else fmpq_poly(0)
def Qp(m, lim=None):                                  # (Q;Q)_m in s, below s^lim
    lim = SB if lim is None else lim
    p = fmpq_poly([1])
    for i in range(1, m + 1):
        if 2*i < lim: p = tr(p*(1 - smono(2*i)), lim)
    return p
qinf = Qp(SB)
IQ = {}
def iq(m):
    if m not in IQ: IQ[m] = inv(Qp(m))
    return IQ[m]

# ---------- 0. Lemma P117 of v143 (consistency of X and N)
ok = True
for k in range(1, 5):
    for r in range(1, k + 1):
        for s_ in range(1, k + 2):
            lhs = fmpq_poly(0)
            for L in range(0, SB):
                if (L - r + s_) % 2 or L*L//2 > SB + 40: continue
                x = X(k, L, r, s_)
                if not x: continue
                mn = min(x)                                                  # can be negative
                sh = L*L//2 + 2*mn if L % 2 == 0 else None
                tot2 = {}
                for e, v in x.items():
                    e2 = Fr(L*L, 4) + e
                    tot2[e2] = tot2.get(e2, 0) + v
                lhs += tr(dQ({e - Fr((r - s_)**2, 4): v for e, v in tot2.items()})*iq(L))
            rhs = tr(dQ(Nk(k, s_, 2*r, SB))*iq(SB))
            ok &= tr(lhs) == rhs
report('0. Lemma P117 of v143 with my X_L and N^(k): k <= 4, all r, s, below s^%d' % SB, ok)

# ---------- 1. Lemma P135 (i), (iv)
ok = True; okb = True
for k in range(1, KMAX + 1):
    for r in range(-1, k + 3):
        for rho in range(1, k + 1):
            for kap in range(0, 31):
                x = X(k, kap, r, rho)
                inv_ = {}
                for e, v in x.items():                # Q -> 1/Q, times Q^{(kap^2-(rho-r)^2)/4}
                    e2 = Fr(kap*kap - (rho - r)**2, 4) - e
                    inv_[e2] = inv_.get(e2, 0) + v
                inv_ = {e: v for e, v in inv_.items() if v}
                y = {Fr(e): v for e, v in Ypoly(k, kap, r, rho).items()}
                ok &= inv_ == y
            for kap in range(0, 61):
                y = Ypoly(k, kap, r, rho)
                if y: okb &= min(y) >= Fr(kap - abs(r) - 5*k - 2, 2)
report('1. Lemma P135 (i): X~ at 1/Q times Q^((kappa^2-(rho-r)^2)/4) = Y, k <= %d, -1 <= r <= k+2, kappa <= 30' % KMAX, ok)
report('1. Lemma P135 (iv): ord Y_kappa >= (kappa - |r| - 5k - 2)/2, kappa <= 60', okb)

# ---------- Theta by the product, as dict z-exponent -> poly in s
ZR = 34
def theta_product():
    TH = {0: qinf}
    for i in range(0, SB//2 + 1):                     # (1 - Q^i z^2)(1 - Q^i z^-2), i >= 1; and (1 - z^-2)(1 - z^2)?? see below
        pass
    # Theta = (Q)inf (z^2;Q)inf (z^-2;Q)inf: factors (1 - Q^i z^2), (1 - Q^i z^-2) for i >= 0
    for i in range(0, SB//2 + 1):
        for sg in (2, -2):
            new = dict(TH)
            for d, p in TH.items():
                if abs(d + sg) <= ZR:
                    new[d + sg] = tr(new.get(d + sg, fmpq_poly(0)) - smono(2*i)*p)
            TH = new
    return TH
TH = theta_product()
def mu(N, kap):                                       # CT[Theta z^N H_kappa] = sum_m [kap; m] * Theta_{-(N + kap - 2m)}
    acc = fmpq_poly(0)
    for m in range(kap + 1):
        d = -(N + kap - 2*m)
        if d in TH: acc += tr(dQ(gb(kap, m))*TH[d])
    return tr(acc)
ok = True
for N in range(-14, 15):
    for t in range(-16, 17):
        acc = fmpq_poly(0)
        for kap in range(0, abs(N) + 1):
            g = gbm(kap, kap + t)
            if g: acc += tr(dQ(g)*mu(N, kap)*iq(kap))
        want = fmpq_poly([int(t == N) + int(t == -N)])
        ok &= tr(acc) == want
report('2. Lemma P135 (ii): z^N + z^-N = sum mu_{N,kappa} H_kappa/(Q)_kappa, |N| <= 14, Theta from the product, below s^%d' % SB, ok)

# ---------- 3. Lemma P135 (iii)
def G_coef(k, r, rho, N, sign=-1):                    # coefficient of z^N in (z^-r - z^r)(theta_rho + sign*theta_-rho), dict in Q
    out = {}
    for j in range(-40, 41):
        for rr, c in ((rho, 1), (-rho, sign)):
            e = (k + 1)*j*j - rr*j; dz = rr - 2*(k + 1)*j
            for zz, cc in ((-r, 1), (r, -1)):
                if dz + zz == N: out[e] = out.get(e, 0) + c*cc
    return {e: v for e, v in out.items() if v}
ok = True; okc = True
for k in range(1, KMAX + 1):
    for r in range(-1, k + 3):
        for rho in range(1, k + 1):
            for N in range(-14, 15):
                acc = fmpq_poly(0)
                for kap in range(0, abs(N) + 1):
                    y = Ypoly(k, kap, r, rho)
                    if y: acc += tr(dQ(y)*mu(N, kap)*iq(kap))
                g = G_coef(k, r, rho, N)
                ok &= tr(acc) == tr(dQ(g)) if not g or min(g) >= 0 else False
                okc &= tr(acc) == tr(dQ(G_coef(k, r, rho, N, +1))) if (G_coef(k, r, rho, N, +1) and min(G_coef(k, r, rho, N, +1)) >= 0) else True
report('3. Lemma P135 (iii), k <= %d, -1 <= r <= k+2, |N| <= 14, below s^%d' % (KMAX, SB), ok)
report('3 control: with theta_rho + theta_-rho it fails somewhere', not okc)

# ---------- 4. Lemma P136 (sparse, Fraction exponents)
def b_beta(P, beta, m):
    l = (P - beta)//2
    if (m + 1) % P not in (l % P, (-l) % P): return None
    return ((-1)**((m//P) % 2), Fr(m*(m + 2), 2*P) + Fr((P - 2)**2 - beta**2, 8*P))
E4 = 40
ok = True; okc = True
for k in range(1, 8):
    P = 2*k + 1
    for l in range(1, k + 1):
        beta = P - 2*l
        for sgnflag in (True, False):
            for d in range(-30, 31):
                lhs = {}
                for rho in range(1, k + 1):
                    sg = (-1)**((l - rho) % 2) if sgnflag else 1
                    c0 = Fr((l - rho)**2 + l - 1, 2)
                    nk = Nk(k, rho, 2*l, E4 + 10)
                    for j in range(-30, 31):
                        for rr, c in ((rho, 1), (-rho, -1)):
                            if rr - 2*(k + 1)*j != d: continue
                            e0 = (k + 1)*j*j - rr*j
                            for e, v in nk.items():
                                ee = c0 + e0 + e
                                if ee < E4: lhs[ee] = lhs.get(ee, 0) + sg*c*v
                lhs = {e: v for e, v in lhs.items() if v}
                rhs = {}                                         # -z^-1 J B: coefficient of z^d: sum_{n - M = d}, M = m + 1
                for m in range(-200, 200):
                    bb = b_beta(P, beta, m)
                    if bb is None: continue
                    n = d + m + 1
                    ee = Fr(n*n, 2) + bb[1]
                    if ee < E4: rhs[ee] = rhs.get(ee, 0) - (-1)**(n % 2)*bb[0]
                rhs = {e: v for e, v in rhs.items() if v}
                if sgnflag: ok &= lhs == rhs
                else: okc &= lhs == rhs
report('4. Lemma P136 coefficient by coefficient, k <= 7, all l, |d| <= 30, below Q^%d' % E4, ok)
report('4 control: without (-1)^(l-rho) it fails', not okc)

# ---------- cone sums
def cone(p, pp, al, be, E):
    out = {}
    Ymax = int((4*p*pp*(E + 2))**0.5) + 4*pp + 10
    for nu in range(-Ymax//(2*pp) - 2, Ymax//(2*pp) + 3):
        Y = 2*pp*nu + be
        for n in range(-abs(Y)//(2*p) - 2, abs(Y)//(2*p) + 3):
            X_ = 2*p*n + al
            if abs(X_) > abs(Y): continue
            num = p*Y*Y - pp*X_*X_ + pp*al*al - p*be*be
            assert num % (8*p*pp) == 0
            e = num//(8*p*pp)
            if e >= E: continue
            w = Fr(1, 2) if abs(X_) == abs(Y) else 1
            out[e] = out.get(e, 0) + w*(-1)**((n + nu) % 2)
    return {e: v for e, v in out.items() if v}

# ---------- 5. Theorem 146
QB = SB//2 + 2
S2 = 2*SB + 8                                          # internal precision for the shifted products
u = {0: -dQ(cone(5, 3, 3, 1, S2//2 + 2), lim=S2), -1: -tr(smono(2)*dQ(cone(5, 3, 1, 1, S2//2 + 2), lim=S2), S2)}
KAP = SB + 4
for kap in range(0, KAP):
    u[-kap - 2] = tr(smono(2*(kap + 2))*(u[-kap] - 1) + smono(2)*u[-kap - 1], S2)
def order(pp):
    c = pp.coeffs(); nz = [i for i, x in enumerate(c) if x != 0]; return nz[0] if nz else 10**9
report('5a. Lemma P119 (a) of v145 as used: ord u_{-kappa} >= kappa (in Q), kappa <= %d' % (KAP - 1),
       all(order(u[-kap]) >= 2*kap or order(u[-kap]) >= S2 for kap in range(0, KAP)))
def frak_N(k, r, rho):
    acc = fmpq_poly(0)
    for kap in range(0, KAP):
        if (kap - rho - r) % 2: continue
        x = X(k, kap, r, rho)
        if not x: continue
        d = {}
        for e, v in x.items():                       # X at 1/Q times Q^{(kap^2 - 2kap - (rho-r)^2)/4}
            e2 = Fr(kap*kap - 2*kap - (rho - r)**2, 4) - e
            d[e2] = d.get(e2, 0) + v
        d = {e: v for e, v in d.items() if v}
        mn = min(d)
        # u_{-kap} has order >= kap in Q (2 kap in s); combine shift to keep exponents >= 0
        sh = int(-2*mn) if mn < 0 else 0
        if 2*kap - sh >= SB + 10: continue
        assert sh <= SB + 8
        p = dQ({e + Fr(sh, 2): v for e, v in d.items()}, lim=SB + sh)
        term = tr(tr(p*u[-kap], SB + sh)*inv(Qp(kap, SB + sh), SB + sh), SB + sh)
        c = term.coeffs()
        assert all(c[i] == 0 for i in range(min(sh, len(c)))), 'negative order'
        acc += fmpq_poly(c[sh:]) if len(c) > sh else fmpq_poly(0)
    return tr(acc)
ok = True; okc = True; cnt = 0
for k in range(1, KMAX + 1):
    P = 2*k + 1; p = 2*k + 3
    FN = {(r, rho): frak_N(k, r, rho) for r in range(1, k + 2) for rho in range(1, k + 1)}
    for l in range(1, k + 1):
        beta = P - 2*l
        Cl = {rho: tr(dQ({e + Fr((l - rho)**2 + l - 1, 2): (-1)**((l - rho) % 2)*v for e, v in Nk(k, rho, 2*l, QB + 5).items()})*iq(SB))
              for rho in range(1, k + 1)}
        for r in range(1, k + 2):
            lhs = tr(sum((tr(Cl[rho]*FN[(r, rho)]) for rho in range(1, k + 1)), fmpq_poly(0)))
            al = p - 2*r
            rhs = tr(-smono(r - 1)*dQ(cone(p, P, al, beta, QB)))
            ok &= lhs == rhs; cnt += 1
            ral = p - 2*(k + 2 - r)
            if ral != al: okc &= lhs != tr(-smono(r - 1)*dQ(cone(p, P, ral, beta, QB)))
report('5. Theorem 146: sum_rho C_{l,rho} N_{r,rho} = -Q^{(r-1)/2} N^-_{(2k+3-2r, 2k+1-2l)}, k <= %d, %d identities, below s^%d' % (KMAX, cnt, SB), ok)
report('5 control: with alpha of the mirrored row it fails', okc)
print('ALL OK' if ok_all else 'SOME FAILED')
