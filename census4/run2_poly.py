"""Census 4, Run 2: saddle polynomial P(w; z) = (1 - w)(1 + w)^2 - z w^2 of the seventh-order families
(same for F0, F1, F2; derivation in run2_q1.py), its discriminant in z, the field at special z, and whether
Im V at the selected saddle is a Bloch-Wigner volume D(shape)."""
import sympy as sp, mpmath as mp, json, os
from fractions import Fraction
from run2_q1 import saddles
mp.mp.dps = 30
w, z = sp.symbols('w z')
P = sp.expand((1 - w)*(1 + w)**2 - z*w**2)
print('P(w;z) =', P)
disc = sp.factor(sp.discriminant(P, w)); print('disc_w P =', disc)
print('z = 1:', sp.factor(P.subs(z, 1)), '| disc', sp.factor(sp.discriminant(P.subs(z, 1), w)))
for zz, name in ((-1, 'z=-1'), (sp.I, 'z=i'), (sp.Rational(-1, 2) + sp.sqrt(3)*sp.I/2, 'z=omega')):
    Pz = sp.expand(P.subs(z, zz)); print(name, ':', sp.factor(Pz, extension=[sp.I, sp.sqrt(3)]) )
def D(x): return mp.im(mp.polylog(2, x)) + mp.arg(1 - x)*mp.log(abs(x))
print('\na | admissible saddle with largest Re V: Re V/4pi^2, Im V | best |D(shape)| among w-shapes')
for a in (Fraction(0), Fraction(1, 12), Fraction(1, 6), Fraction(1, 4), Fraction(1, 3), Fraction(1, 2)):
    S = [s for s in saddles(a) if s['reu'] > 0]   # admissible: |w| < 1
    if not S: print(a, 'no admissible saddle'); continue
    s = max(S, key=lambda s: s['V'].real); W = mp.mpc(s['w'])
    cands = {'w': W, '-w': -W, 'w^2': W*W, '-1/w': -1/W, '1/(1+w)': 1/(1+W), 'w/(1+w)': W/(1+W), '(1+w)/2': (1+W)/2, '1-w': 1-W, '1-w^2': 1-W*W}
    vals = {k: abs(D(v)) for k, v in cands.items()}
    best = min(vals.items(), key=lambda kv: abs(kv[1] - abs(s['V'].imag)))
    print(f"{str(a):5s} | Re V/4pi^2 = {float(s['V'].real/(4*mp.pi**2)):.7f}  Im V = {s['V'].imag:+.10f} | {best[0]}: {mp.nstr(best[1], 11)}")
