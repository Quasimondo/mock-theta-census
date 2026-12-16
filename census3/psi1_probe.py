import sys, json
sys.argv = ['x']; sys.path.insert(0, '.')
import os; os.chdir('.')
from multiprocessing import Pool
import zfam
jobs = [("F[0/1]", h, 15) for h in (1, 2, 4, 7)] + [("F[0/1]", h, 25) for h in (1, 2)] + [("F[0/1]", h, 35) for h in (1, 3)]
with Pool(2, initializer=zfam.init_worker) as p:
    for r in p.imap_unordered(zfam.work, jobs):
        print(json.dumps(r), flush=True)
