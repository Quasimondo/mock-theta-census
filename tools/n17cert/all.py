import pickle, time, sys
from sympy import factorint, n_order
from gen import make, chk
from multiprocessing import Pool

def generic(r, l):
    return r == 1 or (r == 3 and l >= 5) or (r == 5 and l != 29) or (r == 7 and l not in (2, 338687))

def work(rl):
    r, l = rl
    C = make(r, l)
    if C is None: return rl, None
    assert chk(C), rl
    return rl, C

if __name__ == '__main__':
    gen_entries = set(); need = {}
    for h in range(3, 10000, 2):
        fac = factorint(h)
        opts = sorted((h // l**a, l) for l, a in fac.items())
        g = [o for o in opts if generic(*o)]
        if g:
            gen_entries.add(g[0]); continue
        opts.sort(key=lambda rl: ((rl[0] - 1) // 2) * n_order(rl[1], rl[0]))
        need[h] = opts
    first = sorted(set(o[0] for o in need.values()))
    print(len(gen_entries), "generic entries;", len(need), "h need certs;", len(first), "first-choice pairs")
    t0 = time.time()
    with Pool(8) as p:
        res = dict(p.map(work, first, chunksize=4))
    print("time", time.time() - t0)
    bad = [rl for rl, C in res.items() if C is None]
    print("failed pairs:", bad)
    certs = {rl: C for rl, C in res.items() if C is not None}
    # fallbacks
    for h, opts in need.items():
        if opts[0] in certs: continue
        for o in opts[1:]:
            if o not in certs:
                rl, C = work(o)
                if C is not None: certs[o] = C
            if o in certs: break
        else:
            print("NO CERT for", h)
    pickle.dump(dict(certs=certs, gen=sorted(gen_entries), need=need), open('certs.pkl', 'wb'))
    print(len(certs), "certs")
