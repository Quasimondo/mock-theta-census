"""Independent spot check of v48 (Claude Opus, 30 Nov 2026). Own code: direct summation of
O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m at q = zeta*e^{-w}, high precision; nothing from roots.py.
(a) N = 3: O(e(1/3)e^{-w}) e^{-pi^2/(180 w)} against c0(1 + c1/c0 w + ... + c4/c0 w^4) with v48's closed forms (c0^2 given).
(b) N = 6: the vanishing constant at e(1/6): on arg w = +0.6 the sum is w e^{iCl2/(18w)} (c1 + c2 w + c3 w^2),
    c1 = e^{i pi/4} 3^{1/12}; on arg w = -0.6 it is e^{-iCl2/(18w)} c0 (1 + ...), c0 = e^{i pi/4} 3^{-1/12}.
(c) N = 4: the two constants i(3(2+sqrt3))^{-1/4}, (3(2-sqrt3))^{-1/4} on the two rays."""
import mpmath as mp
def O(q, prec_digits):
    with mp.workdps(prec_digits):
        q = mp.mpc(q); s = mp.mpc(0); t = mp.mpc(1); m = 0; q2 = q*q; big = mp.mpf(0)
        while True:
            s += t; big = max(big, abs(t))
            m += 1
            t = t*q**m/(1 - q2**m)
            if abs(t) < mp.mpf(10)**(-prec_digits) * max(big, 1) and m > 10: break
        return +s, big
def run(zeta, w, dps=60):
    q = zeta*mp.exp(-w)
    _, big = O(q, 30)                                 # first pass: size of the largest term
    loss = int(mp.log10(big)) + 5 if big > 1 else 5
    val, _ = O(q, dps + loss)
    return val
mp.mp.dps = 60
Cl2 = mp.clsin(2, mp.pi/3)
s3, s5, s15 = mp.sqrt(3), mp.sqrt(5), mp.sqrt(15)
print('(a) N = 3, zeta = e(1/3), E = pi^2/180')
c0sq = mp.mpf(3)/2 - s5/10 + 1j*(s3/2 + s15/10)
r = [1, -11*s5/40 - 1j*s3/20, mp.mpf(4089)/3200 + 17j*s15/160,
     -1137419*s5/384000 - 195559j*s3/192000, mp.mpf(939698507)/20480000 + 5229373j*s15/1536000]
print('    |c0|^2 =', mp.nstr(abs(c0sq), 15), ' 4/sqrt5 =', mp.nstr(4/s5, 15))
z3 = mp.exp(2j*mp.pi/3)
for argw in (0, 0.6, -0.6, 1.2):
    for absw in (mp.mpf(1)/200, mp.mpf(1)/400):
        w = absw*mp.exp(1j*argw)
        v = run(z3, w)*mp.exp(-mp.pi**2/(180*w))
        ser = sum(r[k]*w**k for k in range(5))
        ratio2 = (v/ser)**2/c0sq - 1                  # squares: no branch of c0 needed
        print(f'    arg w = {argw:+.1f}, |w| = 1/{int(1/absw)}: (O e^(-E/w)/series)^2/c0^2 - 1 = {mp.nstr(abs(ratio2), 3)}  (|w|^5 = {mp.nstr(absw**5, 2)})')
print('(b) N = 6, zeta = e(1/6)')
z6 = mp.exp(2j*mp.pi/6); e4 = mp.exp(1j*mp.pi/4)
c1p = e4*mp.mpf(3)**(mp.mpf(1)/12); c0m = e4*mp.mpf(3)**(-mp.mpf(1)/12)
for absw in (mp.mpf(1)/200, mp.mpf(1)/400, mp.mpf(1)/800):
    w = absw*mp.exp(0.6j)
    v = run(z6, w)
    lead = w*mp.exp(1j*Cl2/(18*w))*c1p*(1 - 439j*s3/72*w - mp.mpf(642881)/3456*w**2)
    other = mp.exp(-1j*Cl2/(18*w))*c0m*(1 - 5j*s3/72*w + mp.mpf(101)/128*w**2)
    w2 = absw*mp.exp(-0.6j)
    v2 = run(z6, w2)
    lead2 = mp.exp(-1j*Cl2/(18*w2))*c0m*(1 - 5j*s3/72*w2 + mp.mpf(101)/128*w2**2)
    print(f'    |w| = 1/{int(1/absw)}: arg +0.6: |O| = {mp.nstr(abs(v), 6)}, |O - (w c1 e^(+) + c0 e^(-))|/|O| = {mp.nstr(abs(v - lead - other)/abs(v), 3)};'
          f'  arg -0.6: |O| = {mp.nstr(abs(v2), 6)}, rel. error = {mp.nstr(abs(v2 - lead2)/abs(v2), 3)}')
print('(c) N = 4, zeta = i: constants of e^(+iCl2/(8w)) and e^(-iCl2/(8w))')
Cp = 1j*(3*(2 + s3))**(-mp.mpf(1)/4); Cm = (3*(2 - s3))**(-mp.mpf(1)/4)
for argw, E, C, c1 in ((0.6, 1j*Cl2/8, Cp, -(mp.mpf(1)/3 + 77*s3/216)*1j), (-0.6, -1j*Cl2/8, Cm, -(mp.mpf(1)/3 - 77*s3/216)*1j)):
    for absw in (mp.mpf(1)/400, mp.mpf(1)/800):
        w = absw*mp.exp(1j*argw)
        v = run(1j, w)*mp.exp(-E/w)
        print(f'    arg w = {argw:+.1f}, |w| = 1/{int(1/absw)}: O e^(-E/w)/(C(1 + c1 w)) - 1 = {mp.nstr(abs(v/(C*(1 + c1*w)) - 1), 3)}  (|w|^2 = {mp.nstr(absw**2, 2)})')
