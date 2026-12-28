"""Check F, numerical control of step 2: growth of the duals of the zero-volume classes C and A at q = e^{2 pi i/N}.
Fit log|f(e^{2 pi i/N})| = cN + beta log N + gamma at N = 201, 401, 801 (exact odd-order values, psi_star/v159/rootval.py,
as runC_sample.py) and compare 2 pi c with the largest volume of volfilter (edge saddles included).  Numerical.
Run:  nice -n 19 python census5/checkF_growth.py"""
import os, sys, math
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'psi_star', 'v159')); sys.path.insert(0, HERE)
from rootval import value
from volfilter import volfilter
CASES = [  # (label, (a, b, c, d, e, s1, s2, f1, f2)); d = a, e = c (mod 2) so that rootval applies
    ('dual of C, (d,e)=(0,1)', (2, 1, 1, 0, 1, 1, -1, '(-q)', '1/(-q)')),
    ('dual of C, (d,e)=(2,1)', (2, 1, 1, 2, 1, 1, -1, '(-q)', '1/(-q)')),
    ('dual of C, transposed, (d,e)=(1,0)', (1, 1, 2, 1, 0, -1, 1, '1/(-q)', '(-q)')),
    ('C itself (control, no volume), (d,e)=(1,0)', (1, 1, 2, 1, 0, 1, 1, '(-q)', '1/(-q)')),
    ('dual of A = transposed B, (d,e)=(0,1)', (2, 1, 1, 0, 1, 1, 1, '1/(-q)', '1/(-q)')),
    ('dual of B = transposed A, (d,e)=(0,1)', (2, -1, 1, 0, 1, 1, -1, '1/(-q)', '1/(-q)')),
]
def job(case):
    lab, par = case; Ns = [201, 401, 801]
    L = [float(abs(value(par, N, 1)).log()) for N in Ns]
    A = np.array([[N, math.log(N), 1.0] for N in Ns]); c, beta, g = np.linalg.solve(A, np.array(L))
    return lab, par, volfilter(par)['vmax'], 2*math.pi*c, beta, L
if __name__ == '__main__':
    with Pool(6) as p:
        for lab, par, vmax, fit, beta, L in p.map(job, CASES):
            print('%-44s %s  largest volume %.6f  fit 2 pi c = %.6f  beta = %.3f  log|f| at N=801: %.2f' % (lab, par, vmax, fit, beta, L[-1]))
