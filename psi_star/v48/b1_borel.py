"""Addendum v48: large-order behaviour of the series (resurgence checks).
   For a series  e^(E/w)(c_0 + c_1 w + ...)  whose partner saddle has exponent E' and series c_0' + c_1' w + ...:
       c_j  ~  (+-1/(2 pi i)) sum_k c_k' Gamma(j - k)/S^(j - k),     S = E - E',
   so  c_j S^j/(c_0 Gamma(j)) -> K = +-c_0'/(2 pi i c_0)  when c_0' != 0.
   (1) q = 1:  S = -2 pi^2/5: the partner is the second solution x = (3 + sqrt 5)/2 of (1 - x)^2 = x on two conjugate sheets, K = 2/(2 pi) = 1/pi.
   (2) q = -1: partner = the other exponential, S = +- i Cl_2, |K| = 1/(2 pi).
   (3) q = i:  for each exponential the partner is the saddle of the same residue class that is NOT present in the expansion (x0 = e^(+-5 pi i/6)).
   (4) q = e(1/6): the E_- series has partner constant c_0' = 0, so  c_j/c_0 ~ K1 Gamma(j-1)/S^(j-1) with K1 = (1/(2 pi i)) c_1'/c_0.
   The limits are taken by Richardson extrapolation in 1/j.
Usage: python3 b1_borel.py"""
from roots import *
from mpmath import gamma, pi as mpi, nstr, mpf, mpc, clsin, sqrt
mp.dps = 60
Cl = clsin(2, mpi/3); I = mpc(0, 1)
def rich(seq, js, order=8):
    vals = list(seq)
    for k in range(1, order + 1):
        vals = [(vals[i + 1]*js[i + k] - vals[i]*js[i])/(js[i + k] - js[i]) for i in range(len(vals) - 1)]
    return vals[-1]
def limit(c, S, shift=0, lo=None):
    J = len(c) - 1; lo = lo or (J - 28)
    js = list(range(lo, J + 1)); seq = [(c[j]/c[0])*S**(j - shift)/gamma(j - shift) for j in js]
    return rich(seq, js), seq[-1]
ctx.prec = 2000
E, c = expansion(0, 1, 70)[0]; c = [tomp(x, 60) for x in c]
L_, last = limit(c, -2*mpi**2/5)
print(f"(1) q = 1, S = -2 pi^2/5:  c_j S^j/(c_0 Gamma(j)) at j = 70: {nstr(last.real, 12)};  limit {nstr(L_.real, 16)};  1/pi = {nstr(1/mpi, 16)};  ratio - 1 = {nstr(L_.real*mpi - 1, 3)}")
ex = expansion(1, 2, 46, sign=+1); E, c = ex[0]; c = [tomp(x, 60) for x in c]
L_, last = limit(c, I*Cl, lo=22)
print(f"(2) q = -1, the series with E = +i Cl_2/2 (partner: the other exponential, c_0'/c_0 = -i), S = i Cl_2:  limit {nstr(L_, 14)};  predicted +-1/(2 pi) = +-{nstr(1/(2*mpi), 14)};  |ratio| - 1 = {nstr(abs(L_)*2*mpi - 1, 3)}")
ctx.prec = 1200
cs = candidates(1, 4, 40)
pr = [x for x in cs if abs(cmath.phase(complex(x["x0"]))) < cmath.pi/4]; ab = [x for x in cs if abs(cmath.phase(complex(x["x0"]))) > cmath.pi/4]
for x in pr:
    par = [y for y in ab if y["r"] == x["r"]][0]
    Ex = tomp(x["E"], 60); Ep = tomp(par["E"], 60); K = tomp(par["C"], 60)/tomp(x["C"], 60)/(2*mpi*I)
    c = [tomp(v, 60) for v in x["d"]]
    L_, last = limit(c, Ex - Ep, lo=18)
    print(f"(3) q = i, residue r = {x['r']}, E = {nstr(Ex.imag, 8)} i, partner (absent) x0 = {complex(par['x0']):.4f}, S = {nstr((Ex - Ep).imag, 8)} i:  limit {nstr(L_, 12)};  predicted +-{nstr(K, 12)};  |limit/K| - 1 = {nstr(abs(L_/K) - 1, 3)}")
ex = expansion(1, 6, 34)
(Ep_, cp), (Em_, cm) = ex                       # E_+ (c_0 = 0), E_-
cp = [tomp(v, 60) for v in cp]; cm = [tomp(v, 60) for v in cm]; Ep = tomp(Ep_, 60); Em = tomp(Em_, 60)
L_, last = limit(cm, Em - Ep, shift=1, lo=14)
K1 = cp[1]/cm[0]/(2*mpi*I)
print(f"(4) q = e(1/6), the series with E = -i Cl_2/18 (partner constant c_0' = 0):  c_j S^(j-1)/(c_0 Gamma(j-1)) -> {nstr(L_, 12)};  predicted +-{nstr(K1, 12)};  |ratio| - 1 = {nstr(abs(L_/K1) - 1, 3)}")
J = len(cp) - 1; js = list(range(14, J + 1)); S = Ep - Em
L_ = rich([cp[j]*S**j/gamma(j) for j in js], js); K = cm[0]/(2*mpi*I)
print(f"    the series with E = +i Cl_2/18, e^(E/w)(c_1 w + c_2 w^2 + ...) (partner constant c_0' != 0):  c_j S^j/Gamma(j) -> {nstr(L_, 12)};  predicted +-c_0'/(2 pi i) = +-{nstr(K, 12)};  |ratio| - 1 = {nstr(abs(L_/K) - 1, 3)}")
