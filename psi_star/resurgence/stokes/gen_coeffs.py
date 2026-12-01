"""Compute and store a_0..a_N at a saddle: python3 gen_coeffs.py {tmin|41} N prec"""
import sys, json
from saddle import series
from flint import acb, arb, ctx
which, N, prec = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
ctx.prec = prec
pi = arb.pi(); I = acb(0, 1)
which, N, prec = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
if which == 'tmin':
    z0 = -I*pi - I*pi/3; V0, V1, A, a = series(z0, [(-1, 0)], [z0*z0/2 + I*pi*z0, z0 + I*pi, acb(1)/2], N, prec=prec)
else:
    z0 = -2*I*pi/3; V0, V1, A, a = series(z0, [(2, 0)], [z0*z0/2, z0, acb(1)/2], N, prec=prec)
out = {'V0': [V0.real.mid().str(60, radius=False), V0.imag.mid().str(60, radius=False)],
       'A': [A.real.mid().str(60, radius=False), A.imag.mid().str(60, radius=False)],
       'a': [[x.real.mid().str(320, radius=False), x.imag.mid().str(320, radius=False), x.rad().str(3)] for x in a]}
json.dump(out, open(f'coeffs_{which}_{N}.json', 'w'))
print(which, N, prec, "max relative radius:", max(float((x.rad()/abs(x)).mid()) for x in a[1:]))
