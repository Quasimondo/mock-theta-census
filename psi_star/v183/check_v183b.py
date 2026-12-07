"""Independent check of the later remark 2 of §3 of addendum v183 (commit 346916e, the case m082(1,3)), Claude Opus 5.5, 8 Dec 2026.
  K1: the field of the saddle with the volume 1.393402 (discriminant 272), taken from my own solver of check_v183.py (the class is found
  again here); K2: the field of the tetrahedron shapes of m082(1,3) of discriminant -1156 (algdep, my own code).
  Checks: both quartic with Galois group D4, their quadratic subfields Q(i) and Q(sqrt 17), the same Galois closure (the splitting fields
  have the same polredabs), zeta_K1(2)/zeta_Q(i)(2) = zeta_K2(2)/zeta_Q(sqrt17)(2) to 30 digits (0.784807005...), vol(m082(1,3)) =
  3 B(K2) and = 2 x 1.393402 to 25 digits.
"""
import warnings, io, contextlib
warnings.filterwarnings('ignore')
src = open('check_v183.py').read(); src = src[:src.index("report('2. M60")]
with contextlib.redirect_stdout(io.StringIO()): exec(src)          # my own saddle solver and fields (part 2 of check_v183.py)
import snappy
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
cand = [(v, f) for L in vols.values() for v, f in L if abs(v - mpf('1.393402')) < 1e-6]
K1 = pari(cand[0][1][0]); V = cand[0][0]
print(f'    K1 = {K1}, discriminant {pari.nfdisc(K1)}, volume {mp.nstr(V, 30)}')
M = snappy.ManifoldHP('m082(1,3)'); vol = mpf(str(M.volume()))
pari.set_real_precision(55)
K2 = None
for z in M.tetrahedra_shapes('rect'):
    zp = pari(f'{str(z.real())[:58]} + I*({str(z.imag())[:58]})')
    for g in pari.factor(pari.algdep(zp, 8))[0]:
        if abs(complex(pari.subst(g, X, zp))) < 1e-40 and pari.poldegree(g) == 4:
            r = pari.polredabs(g)
            if int(pari.nfdisc(r)) == -1156: K2 = r
pari.set_real_precision(130)
print(f'    K2 = {K2}, discriminant {pari.nfdisc(K2)}')
ok = int(pari.nfdisc(K1)) == 272 and K2 is not None
gal = [str(pari.polgalois(K)) for K in (K1, K2)]
ok &= all('D(4)' in g for g in gal)
def quad_sub(K):
    subs = pari.nfsubfields(K, 2); return [int(pari.nfdisc(s[0])) for s in subs]
qs = (quad_sub(K1), quad_sub(K2)); ok &= qs[0] == [-4] and qs[1] == [17]
def closure(K):
    return pari.polredabs(pari.nfsplitting(K))
ok &= str(closure(K1)) == str(closure(K2))
z = lambda pol: mpf(str(pari(f'lfun(lfuncreate({pol}), 2)')).replace(' E', 'e'))
r1 = z(K1)/z('x^2+1'); r2 = z(K2)/z('x^2-17'.replace('-17', ' - 17'))
B2 = mpf(1156)**1.5*z(K2)/(4*mpi**2)**3
print(f'    Galois groups {gal}; quadratic subfields {qs}; zeta quotients {mp.nstr(r1, 32)}, {mp.nstr(r2, 32)}; vol(m082(1,3))/B(K2) = {mp.nstr(vol/B2, 30)}, vol/V = {mp.nstr(vol/V, 30)}')
ok &= abs(r1 - r2) < mpf(10)**-30 and abs(r1 - mpf('0.784807005')) < 1e-9 and abs(vol/B2 - 3) < mpf(10)**-25 and abs(vol/V - 2) < mpf(10)**-25
report('5. v183 §3 remark 2: K1 (disc 272, Q(i)) and K2 (disc -1156, Q(sqrt 17)) are D4 quartics with the same Galois closure; zeta_K1/zeta_Q(i) = zeta_K2/zeta_Q(sqrt 17) at s = 2 to 30 digits (0.784807005...); vol(m082(1,3)) = 3 B(K2) = 2 x 1.393402 to 25 digits', ok)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
