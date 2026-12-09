"""Further check of addendum v85 (Claude Opus, 9 Dec 2026): Theorem 86 (a)-(c), which needs no integrals. Own code from the text
(Hi, t_n, Tt from the notation; as in my check_v85.py). 60 digits at Q = 0.3 + 0.2i and -0.25 + 0.35i, with one fixed branch
r4 = Q^(1/4) for all fractional powers.
(a) the coefficients of zeta^m, m <= 16, of 1/2[Hi(-z)T°(z) + Hi(z)T°(-z)] (T° = (Q;Q)_inf Theta - Tt, Theta formal) against
    those of sum (-z)^n Q^(-n(n+1)) (Q;Q)_n with z = -zeta^2 (odd m: 0); computed from the coefficient lists, exactly up to rounding.
(b) both identities at two zeta; the formal identity Theta(zeta) - c Theta(zeta') = 1 coefficientwise.
(c) Theta_r on Lambda = {+-zeta0 Q^(j/2)} from arbitrary values at +-zeta0 by the relation, and the equation of G at q = 1/Q for
    several points of Lambda; the lattice rule Theta_r(+-1) = -+1/2 Q^(1/4) and G^(-1) = -[...] as printed."""
from mpmath import mp, mpc, mpf, fsum, nstr
mp.dps = 60
ok = True
def rep(name, err, scale, tol=mpf(10)**-30):
    global ok
    good = err <= tol*max(1, scale); ok &= good
    print(f'{name}: {nstr(err, 3)}  (size {nstr(scale, 3)})  {"ok" if good else "FAIL"}')
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-50) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
for Q in (mpc('0.3', '0.2'), mpc('-0.25', '0.35')):
    print(f'Q = {nstr(Q, 3)}')
    r4 = Q**mpf(0.25); Qi = qp(Q, Q)
    NH = 90
    hi = [(-1)**n*r4**(n*n + 2*n)/qp(Q, Q, n) for n in range(NH)]          # Hi(zeta) = sum hi[n] zeta^n... with (-zeta)^n: coefficient (-1)^n
    t = [fsum((-1)**j*Q**(j*(j + 1)//2)/qp(Q, Q, j) for j in range(n + 1, n + 90)) for n in range(40)]
    tt = [r4**(-(n*n + 2*n))*t[n] for n in range(40)]                         # Tt coefficients
    th = [r4**(-(n*n + 2*n)) for n in range(40)]                              # Theta coefficients
    To = [Qi*th[n] - tt[n] for n in range(40)]
    Hi = lambda z: fsum(hi[n]*z**n for n in range(NH))
    Tt = lambda z: fsum(tt[n]*z**n for n in range(40))
    # (a): coefficient of zeta^m of 1/2[Hi(-zeta)T°(zeta) + Hi(zeta)T°(-zeta)] = sum_{a+b=m} hi[a] To[b] ((-1)^a + (-1)^b)/2
    err = mpf(0)
    for m in range(0, 17):
        c = fsum(hi[a]*To[m - a]*((-1)**a + (-1)**(m - a))/2 for a in range(m + 1))
        if m % 2: target = 0
        else:
            n = m//2; target = Q**(-n*(n + 1))*qp(Q, Q, n)                  # (-z)^n = zeta^(2n)
        err = max(err, abs(c - target)/max(1, abs(target)))
    rep('Theorem 86 (a): coefficients of zeta^m, m <= 16 (relative)', err, 1)
    # (b)
    for zeta in (mpc('0.7', '0.3'), mpc('-1.1', '0.45')):
        zp = zeta/r4**2; c = zeta*r4**-3
        rep(f'Theorem 86 (b), zeta = {nstr(zeta, 2)}: Hi(z)Hi(-z\') + Hi(z\')Hi(-z) = 2', abs(Hi(zeta)*Hi(-zp) + Hi(zp)*Hi(-zeta) - 2), 1)
        rep(f'Theorem 86 (b), zeta = {nstr(zeta, 2)}: Tt(z) - c Tt(z\') = (Q;Q)_inf - Hi(z\')', abs(Tt(zeta) - c*Tt(zp) - Qi + Hi(zp)), abs(Tt(zeta)))
    # formal Theta(zeta) - c Theta(zeta') = 1: coefficient of zeta^m is th[m] - r4^-3 * th[m-1] * r4^(-2(m-1))
    err = max(abs(th[m] - (r4**-3*th[m - 1]*r4**(-2*(m - 1)) if m else 0) - (1 if m == 0 else 0))/abs(th[m]) for m in range(30))
    rep('Theorem 86 (b): Theta(zeta) - c Theta(zeta\') = 1 formally (coefficients, m < 30, relative)', err, 1)
    # (c): Lambda = {+-zeta0 * r^j}, r = Q^(1/2); Theta_r(zeta) - c(zeta) Theta_r(zeta Q^(-1/2)) = 1
    r2 = r4**2
    for zeta0, start in ((mpc('0.8', '-0.6'), (mpc('0.37', '1.2'), mpc('-2.1', '0.4'))), (mpc(1), (-r4/2, r4/2))):
        Th = {}
        for sg, v in ((1, start[0]), (-1, start[1])):
            Th[(sg, 0)] = v
            for j in range(0, 12):                         # forward: Th(zeta r^-(j+1)) = (Th(zeta r^-j) - 1)/c(zeta r^-j)
                z = sg*zeta0*r2**(-j); Th[(sg, j + 1)] = (Th[(sg, j)] - 1)/(z*r4**-3)
            for j in range(0, -12, -1):                    # backward: Th(zeta r^-(j-1)) = 1 + c(zeta r^-(j-1)) Th(zeta r^-j)
                z = sg*zeta0*r2**(-(j - 1)); Th[(sg, j - 1)] = 1 + z*r4**-3*Th[(sg, j)]
        Tth = lambda sg, j: Qi*Th[(sg, j)] - Tt(sg*zeta0*r2**(-j))
        def G(j):                                           # z = -zeta^2 with zeta = zeta0 r^-j, so z = -zeta0^2 Q^-j
            zeta = zeta0*r2**(-j)
            return (Hi(-zeta)*Tth(1, j) + Hi(zeta)*Tth(-1, j))/2
        errs = []
        for j in range(-5, 6):
            z = -(zeta0*r2**(-j))**2
            errs.append(abs(G(j) - 1 - (z/Q)*G(j + 1) + (z/Q**2)*G(j + 2))/max(1, abs(G(j))))
        rep(f'Theorem 86 (c), zeta0 = {nstr(zeta0, 2)}: the equation of G at q = 1/Q on Lambda, 11 points (relative)', max(errs), 1, mpf(10)**-25)
        if zeta0 == 1:
            # G^(-1) as printed in the rule
            bnd = fsum(Q**(k*k)/qp(Q, Q, 2*k - 1) for k in range(1, 40))
            printed = -(Hi(-1)*Tt(1) + Hi(1)*Tt(-1))/2 - Qi*bnd/2
            rep('the rule on the lattice: G^(-1) with Theta_r(+-1) = -+Q^(1/4)/2 as printed', abs(G(0) - printed), abs(printed))
            rep('  and the middle form -1/4 Q^(1/4)(Q;Q)_inf [Hi(-1) - Hi(1)] = -1/2 (Q;Q)_inf sum Q^(k^2)/(Q)_(2k-1)', abs(-r4*Qi*(Hi(-1) - Hi(1))/4 + Qi*bnd/2), 1)
print('ALL OK' if ok else 'SOME FAILED')
