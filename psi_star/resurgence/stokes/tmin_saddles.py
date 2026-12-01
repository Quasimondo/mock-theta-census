"""Saddle data of the state integral I(u) = int_L e^{-pi i y^2 + 2 pi u y}/Phi_b(y) dy of Theorem I at u = s/(2b), s = +-1.
In z = 2 pi b y: V(z) = z^2/2 + i pi s z - Li_2(-e^z), C_n = -B_{2n}(1/2)/(2n)! Li_{2-2n}(-e^z); saddles e^z = e^{+-2 pi i/3}."""
import sys
from saddle import series
from flint import acb, arb, ctx
ctx.prec = 600
pi = arb.pi(); I = acb(0, 1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for s in (1, -1):
    for lab, z0 in (('W = e^{+2pi i/3}', -I*pi*s - I*pi/3), ('W = e^{-2pi i/3}', -I*pi*s + I*pi/3)):
        V0, V1, A, a = series(z0, [(-1, 0)], [z0*z0/2 + I*pi*s*z0, z0 + I*pi*s, acb(1)/2], N, prec=600)
        print(f's = {s:+d}, {lab}: z0 = {complex(z0.mid()):.6f}, V0 = {complex(V0.mid()):.10f}, |V1| = {abs(complex(V1.mid())):.0e}, A = {complex(A.mid()):.6f}')
        print('   a_k:', [f'{complex(x.mid()):.6g}' for x in a[:6]])
print('pi^2/3 =', float(pi.mid())**2/3, ' Cl2(pi/3) = 1.0149416064')
