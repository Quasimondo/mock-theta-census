"""convergence of the straight-segment quadrature of Y (Lemma P5 (ii)) with the number of pieces, x = 2 - 0.1i, 0.5 - 0.05i"""
import sys
from core6 import *
import p5
mp.mp.dps = 15
for x in [mp.mpc(0.5, -0.05), mp.mpc(2, -0.1)]:
    M = p5.M_kernel(x)
    tp = -1 / x
    E = cut_termwise(ThetaAB, tp)
    for n in (16, 128, 512):
        Y = Y_seg_n(tp, n)
        print("x = %s, %4d pieces: |M - 2 kappa c0 S (E - Y)|/|M| = %s" % (mp.nstr(x, 3), n, mp.nstr(mnorm(M - 2 * kappa() * c0x(x) * Smat() * (E - Y)) / mnorm(M), 3)))
        sys.stdout.flush()
