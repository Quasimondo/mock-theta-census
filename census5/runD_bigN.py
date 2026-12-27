"""Run D follow-up: refit the growth at larger N (about 1601, 2401, 3201, N = 1 mod M) for chosen (slice, z)."""
import json, os, sys, math, time
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from rootval_z import value_z
from runD import PARS
def Ns(M, targets):
    step = M if M % 2 == 0 else 2*M
    return [((t - 1 + step - 1)//step)*step + 1 for t in targets]
def job(arg):
    name, sl, k, M = arg; t0 = time.time(); z = (k, M); one = (0, 1)
    z1, z2 = {'(z,1)': (z, one), '(1,z)': (one, z), '(z,z)': (z, z)}[sl]
    NN = Ns(M, (1601, 2401, 3201)); L = [float(abs(value_z(PARS[name], N, 1, z1, z2)).log()) for N in NN]
    A = np.array([[N, math.log(N), 1.0] for N in NN]); c, beta, g = np.linalg.solve(A, np.array(L))
    # two-point slopes too (no log term), as a check of the fit
    return dict(slice=sl, z='%d/%d' % (k, M), Ns=NN, fit=2*math.pi*c, beta=beta,
                slope=[2*math.pi*(L[i+1] - L[i])/(NN[i+1] - NN[i]) for i in range(2)], sec=time.time() - t0)
if __name__ == '__main__':
    name = sys.argv[1]; jobs = [(name, s.split(':')[0], *map(int, s.split(':')[1].split('/'))) for s in sys.argv[2:]]
    with Pool(len(jobs), initializer=os.nice, initargs=(19,)) as pool: rows = pool.map(job, jobs)
    for r in rows: print(json.dumps(r), flush=True)
