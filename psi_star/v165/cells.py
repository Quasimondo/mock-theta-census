"""Addendum v165, Remark 1 to Theorem 156: the census cells at the roots of odd order.

Reads ../../census2 (cands2.json, results/report2.json, results/stage{A,B,C}.jsonl) and writes nothing.
For every function of the rank-2 census with two factors 1/(-q) and no coupling factor: the form is
positive definite, and every probed cell at a root of odd order is Q (bounded).  The cells of
report2.json are in the order of the sorted keys (h, m) of the stages A-C (census2/report2.py).
"""
import json, os, collections, time
t0 = time.time()
C2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "census2")
cands = {x["id"]: x for x in json.load(open(os.path.join(C2, "cands2.json")))}
rep = json.load(open(os.path.join(C2, "results", "report2.json")))
keys = collections.defaultdict(set)
for st in "ABC":
    for l in open(os.path.join(C2, "results", f"stage{st}.jsonl")):
        x = json.loads(l)
        keys[int(x["name"][1:])].add((x["h"], x["m"]))
cnt, per_order, per_class, nf, ok = collections.Counter(), collections.Counter(), collections.Counter(), 0, True
for cls, v in rep.items():
    for e in v:
        x = cands[e["id"]]
        if not (x["f1"] == "1/(-q)" and x["f2"] == "1/(-q)" and not x["cp"]):
            continue
        ok &= x["a"] > 0 and x["a"] * x["c"] - x["b"] ** 2 > 0
        ks = sorted(keys[e["id"]])
        ok &= len(ks) == len(e["cells"])
        nf += 1
        per_class[cls] += 1
        for (h, m), ch in zip(ks, e["cells"]):
            cnt[("odd" if m % 2 else "even", ch)] += 1
            if m % 2:
                per_order[m] += 1
print("functions with two factors 1/(-q), no coupling factor:", nf, dict(per_class))
print("all forms positive definite, cells matched to roots:", ok)
print("cells by parity of the order and type:", dict(sorted(cnt.items())))
print("cells at odd order, by order:", dict(sorted(per_order.items())))
odd = {ch for (p, ch) in cnt if p == "odd"}
ok &= odd == {"Q"} and nf == 300
print(f"every cell at a root of odd order is Q: {odd == {'Q'}}")
print(f"all checks passed: {ok} [{time.time()-t0:.0f} s]")
