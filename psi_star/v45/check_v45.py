# Spot check of addendum v45 (Claude Opus, own code). (1) the first coefficients of the two expansions, fitted from the series summed
# directly at 50 digits; (2) OE(n) - M(n) = (-1)^n W(n) at n = 1600, 1601 with my own exact OE(n) and the exact coefficients of v45 to order 8.
import mpmath as mp
from fractions import Fraction as Fr
mp.mp.dps = 50
def G(s, q, M=6000):
    s = mp.mpc(s)                                     # not a Python complex: 1j**m in double precision ruins the cancellation
    t = mp.mpc(1); tot = mp.mpc(0); den = mp.mpf(1)
    for m in range(M):
        if m: den *= 1 - q**(2*m)
        t = s**m*q**(m*(m+1)//2)/den; tot += t
        if m > 30 and abs(t) < mp.mpf(10)**(-mp.mp.dps - 5): break
    return tot
Cl2 = mp.clsin(2, mp.pi/3)
print('(1) fitted coefficients (polynomial fit of the bracket in eps on eps = 1/40 .. 1/120)')
es = [mp.mpf(1)/k for k in range(40, 121, 10)]
bO = [G(1, mp.exp(-e))/(mp.sqrt(2/mp.sqrt(5))*mp.exp(mp.pi**2/(20*e))) for e in es]
mp.mp.dps = 130                                       # G(i) is O(1) but its terms reach e^{pi^2/(20 eps)}: about 26 digits cancel at eps = 1/120
Cl2 = mp.clsin(2, mp.pi/3); es = [mp.mpf(1)/k for k in range(40, 121, 10)]
bG = [G(1j, mp.exp(-e), 20000)/(mp.sqrt(2/mp.sqrt(3))*mp.expj(Cl2/(2*e))) for e in es]
def fit(vals, deg=8):
    A = mp.matrix([[e**j for j in range(deg + 1)] for e in es]); c = mp.lu_solve(A.T*A, A.T*mp.matrix(vals)); return c
cO, cG = fit(bO), fit(bG)
print(f'  O:    const {mp.nstr(cO[0],12)}, eps {mp.nstr(cO[1],12)} (-sqrt5/40 = {mp.nstr(-mp.sqrt(5)/40,12)}), eps^2 {mp.nstr(cO[2],10)} (69/3200 = {mp.nstr(mp.mpf(69)/3200,10)})')
print(f'  G(i): const {mp.nstr(cG[0],12)}, eps {mp.nstr(cG[1],12)} (-17 sqrt3/216 i = {mp.nstr(-17*mp.sqrt(3)/216,12)} i), eps^2 {mp.nstr(cG[2],10)} (-4321/31104 = {mp.nstr(-mp.mpf(4321)/31104,10)})')
mp.mp.dps = 50
print('(2) OE(n) - M(n) against (-1)^n W(n), coefficients of v45 to order 8')
Nmax = 1610
f = [0]*(Nmax + 1); f[0] = 1; OE = [0]*(Nmax + 1); m = 0
while m*(m+1)//2 <= Nmax:
    if m:
        for n in range(2*m, Nmax + 1): f[n] += f[n - 2*m]
    e = m*(m+1)//2
    for n in range(Nmax + 1 - e): OE[n + e] += f[n]
    m += 1
s5, s3 = mp.sqrt(5), mp.sqrt(3)
al = [1, -s5/40, mp.mpf(69)/3200, -1669*s5/384000, mp.mpf(155187)/20480000, -42126361*s5/12288000000, mp.mpf(9602784703)/983040000000,
      -5501862406909*s5/825753600000000, mp.mpf(2334397873693307)/88080384000000000]
i3 = 1j*s3
be = [1, -17*i3/216, -mp.mpf(4321)/31104, 16874869*i3/100776960, mp.mpf(25218124997)/29023764480, -87375818709047*i3/43883931893760,
      -mp.mpf(1618073659810121219)/94789292890521600, 1196923209050283433141*i3/20474487264352665600, mp.mpf(1179506969830500283442963)/1684757809181019340800]
A0, A1 = mp.pi**2/20, 1j*Cl2/2
M = lambda n: mp.sqrt(2/s5)*sum(a*(A0/n)**((j + 1)/mp.mpf(2))*mp.besseli(j + 1, 2*mp.sqrt(A0*n)) for j, a in enumerate(al))
W = lambda n: mp.re((1 + 1j)*mp.sqrt(2/s3)*sum(b*(A1/n)**((j + 1)/mp.mpf(2))*mp.besseli(j + 1, 2*mp.sqrt(A1*n)) for j, b in enumerate(be)))
for n in (800, 1600, 1601):
    r = (OE[n] - M(n))/((-1)**n*W(n))
    print(f'  n = {n}: (OE - M)/((-1)^n W) - 1 = {mp.nstr(r - 1, 4)};  W/M = {mp.nstr(W(n)/M(n), 3)}')
