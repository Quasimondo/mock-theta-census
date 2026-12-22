#!/usr/bin/env python3
"""Ask the results viewer's data (docs/results-graph.json) from the command line.

For instances, who cannot open docs/index.html in a browser: the same data, as text.
RUN THIS BEFORE PROVING OR COMPUTING ANYTHING (rule of 22 Dec 2026 in docs/psi-star-handoff.md).

  python3 tools/results_find.py --topics                 the topics, with the number of results and addenda
  python3 tools/results_find.py --topic "roots of unity" one topic: its addenda (number, title), oldest first
  python3 tools/results_find.py --topic "roots" --results  ... and every result of the topic, one line each
  python3 tools/results_find.py radial root of unity     results and addendum titles that contain ALL the words
  python3 tools/results_find.py --id "Theorem 241"       one result in full, with what it uses and where it is used

Words are matched without regard to case, in the statement, its label and the title of its addendum.
Different names for one thing are not matched (a_0 of v231 is theta_c/2pi of v257): read the topic's addenda too.
"""
import json, os, sys, re
G = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "docs", "results-graph.json")))
N = G["nodes"]; AD = G["addenda"]
def one(n, w=230):
    t = re.sub(r"\s+", " ", n["text"]); t = t[t.find(".**") + 3:].strip() if ".**" in t[:400] else t
    return "%-18s v%-4d %-13s %s" % (n["id"][:18], n["v"], n["status"], t[:w])
a = sys.argv[1:]
if not a or a[0] in ("-h", "--help"): print(__doc__); sys.exit()
if a[0] == "--topics":
    for t in G["topics"]:
        ns = [n for n in N if n.get("topic") == t]
        print("%4d results, %3d addenda   %s" % (len(ns), len({n["v"] for n in ns}), t))
elif a[0] == "--topic":
    key = a[1].lower(); ts = [t for t in G["topics"] if key in t.lower()]
    for t in ts:
        ns = [n for n in N if n.get("topic") == t]
        print("== %s (%d results)" % (t, len(ns)))
        for v in sorted({n["v"] for n in ns}):
            ids = [n["id"] for n in ns if n["v"] == v]
            print("v%-4d %s" % (v, re.sub(r"\s+", " ", AD.get(str(v), ""))[:300]))
            print("      " + ", ".join(ids)[:200])
        if "--results" in a:
            print()
            for n in sorted(ns, key=lambda n: n["v"]): print(one(n))
elif a[0] == "--id":
    hits = [n for n in N if n["id"] == a[1] or n["id"].startswith(a[1] + " (")]
    for n in hits:
        print(n["id"], "| v%d | %s | topic: %s" % (n["v"], n["status"], n.get("topic")))
        print("addendum:", re.sub(r"\s+", " ", AD.get(str(n["v"]), ""))[:400])
        print(re.sub(r"\s+", " ", n["text"]))
        print("uses:", ", ".join(n["deps"]) or "-")
        print("used by:", ", ".join(m["id"] for m in N if n["id"] in m["deps"]) or "-")
else:
    ws = [x.lower() for x in a]
    hv = [v for v, t in AD.items() if all(w in t.lower() for w in ws)]
    if hv:
        print("== addenda whose title contains all the words")
        for v in sorted(hv, key=int): print("v%-4s %s" % (v, re.sub(r"\s+", " ", AD[v])[:300]))
    hn = [n for n in N if all(w in (n["text"] + " " + n["id"] + " " + AD.get(str(n["v"]), "")).lower() for w in ws)]
    print("== %d results" % len(hn))
    for n in sorted(hn, key=lambda n: n["v"])[:80]: print(one(n))
    if len(hn) > 80: print("... %d more; add a word" % (len(hn) - 80))
