"""Search Semantic Scholar for papers near this project.

Run it on your own machine (the agent's shell cannot reach the API):

    python tools/literature_search.py                 # writes literature_candidates.md
    python tools/literature_search.py --key YOUR_KEY  # optional API key, higher rate limit

Two sources, combined:
  1. Recommendations seeded with our anchor papers (positive) and with papers we read
     and found unrelated (negative), one query per topic group, so that the BLR part
     and the z-family do not drown each other.
  2. Papers that cite an anchor ("forward citations"); usually the more precise source.
Each candidate gets a score: how many anchors it cites or was recommended from, plus
keyword hits in title and abstract. Papers already in docs/library.md (matched by arXiv
id or by title) are listed separately at the end, so the list shows what is new.

Needs only `requests`. Anchors are given by title and resolved with the title-match
endpoint, so no ids need to be looked up by hand; unresolved titles are reported.
"""
import argparse, json, re, sys, time
from pathlib import Path
import requests

API = "https://api.semanticscholar.org"
FIELDS = "title,authors,year,abstract,citationCount,url,externalIds,venue"

# Topic groups: anchors (positive seeds) per group.
GROUPS = {
    "BLR Maass forms and q -> 1/q": [
        "On some special families of q-hypergeometric Maass forms",            # Bringmann-Lovejoy-Rolen
        "Mock Maass theta functions",                                           # Zwegers 2012
        "Renormalization and quantum modular forms, part I: Maass wave forms",  # Li-Ngo-Rhoades
        "Renormalization and quantum modular forms, part II: Mock theta functions",
        "q-identities for Maass waveforms",                                     # Cohen 1988
        "Partitions and indefinite quadratic forms",                            # Andrews-Dyson-Hickerson
        "On a relation between certain q-hypergeometric series and Maass waveforms",  # Krauel-Rolen-Woodbury
        "Bailey pairs and indefinite quadratic forms",                          # Lovejoy 2014
        "Torus knots and quantum modular forms",                                # Hikami-Lovejoy
    ],
    "fifth order mock theta, state integrals, quantum modularity": [
        "Partial theta functions and mock modular forms as q-hypergeometric series",  # Bringmann-Folsom-Rhoades
        "Quantum modular forms",                                                # Zagier 2010
        "Knots, perturbative series and quantum modularity",                    # Garoufalidis-Zagier
        "Resurgence of Chern-Simons theory at the trivial flat connection",     # Garoufalidis-Gu-Marino-Wheeler
        "Ramanujan's radial limits",                                            # Folsom-Ono-Rhoades
    ],
    # Added 7 Dec 2026 for v178-v183: sums that agree at roots of unity (the mirror of v182),
    # and saddles as elements of the Bloch group with hyperbolic volumes (v183).
    # Titles from memory; the script reports those it cannot resolve.
    "Nahm sums, Bloch groups, volumes, mirror pairs": [
        "The dilogarithm function",                                             # Zagier 2007
        "Asymptotics of Nahm sums at roots of unity",                           # Garoufalidis-Zagier
        "Bloch groups, algebraic K-theory, units, and Nahm's Conjecture",       # Calegari-Garoufalidis-Zagier
        "Nahm's conjecture: asymptotic computations and counterexamples",       # Vlasenko-Zwegers
        "The Habiro ring of a number field",                                    # Garoufalidis-Scholze-Wheeler-Zagier
        "Cyclotomic completions of polynomial rings",                           # Habiro 2004
        "Vassiliev invariants and a strange identity related to the Dedekind eta-function",  # Zagier 2001
        "Unimodal sequences and \"strange\" functions: a family of quantum modular forms",   # Bringmann-Folsom-Rhoades
        "Unimodal sequences and quantum and mock modular forms",                # Bryson-Ono-Pitman-Rhoades
        "Real quadratic double sums",                                           # Lovejoy-Osburn
        "Quantum modular forms from real-quadratic double sums",                # Bringmann-Nazaroglu
        "Bloch invariants of hyperbolic 3-manifolds",                           # Neumann-Yang
        "Volumes of hyperbolic three-manifolds",                                # Neumann-Zagier
    ],
}
# Read and found unrelated (negative seeds), shared by all groups.
NEGATIVE = [
    "Vector Valued Katok-Sarnak Formulas",
    "New families of mock theta functions and partial fraction decomposition",
    "Three-parameter mock theta functions",
    "Some new mock theta functions",
]
KEYWORDS = {
    3: ["maass", "q-hypergeometric", "quantum modular", "indefinite theta", "bailey pair",
        "negative coefficients", "q -> 1/q", "q → 1/q", "q^{-1}", "renormaliz", "habiro",
        "state integral", "faddeev", "quantum dilogarithm", "false theta", "partial theta",
        "sigma*", "andrews-dyson-hickerson", "cohen",
        "nahm sum", "bloch group", "bloch invariant", "strange identity", "hyperbolic volume",
        "rogers dilogarithm", "bloch-wigner", "weeks manifold", "meyerhoff"],
    1: ["mock theta", "mock modular", "radial limit", "resurgen", "borel", "nahm",
        "torus knot", "colored jones", "kontsevich", "zwegers", "appell", "hecke-type",
        "rogers-ramanujan", "fifth order", "fifth-order", "minimal model", "virasoro character"],
}


class S2:
    def __init__(self, key=None):
        self.s = requests.Session()
        if key:
            self.s.headers["x-api-key"] = key
        self.wait = 1.1 if not key else 0.15

    def call(self, method, path, **kw):
        for attempt in range(8):
            time.sleep(self.wait)
            r = self.s.request(method, API + path, timeout=40, **kw)
            if r.status_code == 429 or r.status_code >= 500:
                time.sleep(2 ** attempt)
                continue
            if r.status_code == 404:
                return None
            r.raise_for_status()
            return r.json()
        print(f"  giving up on {path}", file=sys.stderr)
        return None

    def match(self, title):
        d = self.call("GET", "/graph/v1/paper/search/match", params={"query": title, "fields": "title,year,externalIds"})
        if d and d.get("data"):
            return d["data"][0]
        return None

    def recommend(self, pos, neg, limit=100):
        d = self.call("POST", "/recommendations/v1/papers/", params={"limit": limit, "fields": FIELDS},
                      json={"positivePaperIds": pos, "negativePaperIds": neg})
        return (d or {}).get("recommendedPapers", [])

    def citations(self, pid, limit=1000):
        out, off = [], 0
        while off < limit:
            d = self.call("GET", f"/graph/v1/paper/{pid}/citations",
                          params={"fields": FIELDS, "limit": 100, "offset": off})
            if not d:
                break
            out += [c["citingPaper"] for c in d.get("data", []) if c.get("citingPaper", {}).get("paperId")]
            if "next" not in d:
                break
            off = d["next"]
        return out


def library_index(path):
    text = Path(path).read_text(encoding="utf-8") if Path(path).exists() else ""
    ids = set(re.findall(r"arXiv:\s*(\d{4}\.\d{4,5})", text))
    titles = {t.strip().lower() for t in re.findall(r"\*([^*]{12,200})\*", text)}
    return ids, titles


def norm(t):
    return re.sub(r"[^a-z0-9]+", " ", (t or "").lower()).strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--key", default=None, help="Semantic Scholar API key (optional)")
    ap.add_argument("--library", default="docs/library.md")
    ap.add_argument("--out", default="literature_candidates.md")
    ap.add_argument("--min-score", type=int, default=2)
    ap.add_argument("--cache", default="literature_cache.json",
                    help="raw results are stored here; with --rerank they are read back")
    ap.add_argument("--rerank", action="store_true",
                    help="no network: re-score and rewrite the list from the cache (after editing keywords or the threshold)")
    a = ap.parse_args()
    if a.rerank:
        c = json.load(open(a.cache, encoding="utf-8"))
        anchors, neg, unresolved = c["anchors"], c["neg"], c["unresolved"]
        cand = {pid: {"p": v["p"], "via": set(v["via"])} for pid, v in c["cand"].items()}
        return write(a, anchors, neg, unresolved, cand)
    s2 = S2(a.key)

    print("resolving anchors ...")
    anchors, unresolved = {}, []
    for g, titles in GROUPS.items():
        for t in titles:
            m = s2.match(t)
            if m:
                anchors[m["paperId"]] = (g, m["title"], m.get("year"))
                print(f"  [{g[:12]}] {m['title']} ({m.get('year')})")
            else:
                unresolved.append(t)
    neg = []
    for t in NEGATIVE:
        m = s2.match(t)
        if m:
            neg.append(m["paperId"])
        else:
            unresolved.append(t)

    cand = {}  # paperId -> dict(paper, via=set())
    def add(p, via):
        pid = p.get("paperId")
        if not pid or pid in anchors or pid in neg:
            return
        c = cand.setdefault(pid, {"p": p, "via": set()})
        c["via"].add(via)

    print("recommendations ...")
    for g in GROUPS:
        pos = [pid for pid, (gg, _, _) in anchors.items() if gg == g]
        for p in s2.recommend(pos, neg):
            add(p, f"rec: {g}")
    print("forward citations ...")
    for pid, (g, title, _) in anchors.items():
        cites = s2.citations(pid)
        print(f"  {len(cites):4d} cite {title[:60]}")
        for p in cites:
            add(p, f"cites: {title[:50]}")

    json.dump({"anchors": anchors, "neg": neg, "unresolved": unresolved,
               "cand": {pid: {"p": c["p"], "via": sorted(c["via"])} for pid, c in cand.items()}},
              open(a.cache, "w", encoding="utf-8"))
    write(a, anchors, neg, unresolved, cand)


def write(a, anchors, neg, unresolved, cand):
    lib_ids, lib_titles = library_index(a.library)
    rows, known = [], []
    for pid, c in cand.items():
        p = c["p"]
        text = norm((p.get("title") or "") + " " + (p.get("abstract") or ""))
        kw = sum(w for w, words in KEYWORDS.items() for k in words if norm(k) and norm(k) in text)
        score = 2 * len(c["via"]) + kw
        arx = (p.get("externalIds") or {}).get("ArXiv")
        in_lib = (arx in lib_ids) or norm(p.get("title")) in {norm(t) for t in lib_titles}
        (known if in_lib else rows).append((score, p, sorted(c["via"]), arx))
    rows.sort(key=lambda r: (-r[0], -(r[1].get("year") or 0)))

    def fmt(score, p, via, arx):
        au = ", ".join(x["name"] for x in (p.get("authors") or [])[:4])
        link = f"arXiv:{arx}" if arx else (p.get("url") or "")
        ab = (p.get("abstract") or "").replace("\n", " ")
        return (f"- **{p.get('title')}** — {au} ({p.get('year')}), {link}; score {score}, "
                f"cited by {p.get('citationCount')}\n  - via: {'; '.join(via)}\n"
                + (f"  - {ab[:400]}{'…' if len(ab) > 400 else ''}\n" if ab else ""))

    with open(a.out, "w", encoding="utf-8") as f:
        f.write("# Literature candidates (Semantic Scholar)\n\n")
        f.write(f"{len(anchors)} anchors, {len(neg)} negative seeds, {len(cand)} candidates; "
                f"score = 2 × (number of anchors/groups it comes from) + keyword weight.\n\n")
        if unresolved:
            f.write("Unresolved titles: " + "; ".join(unresolved) + "\n\n")
        f.write(f"## New (score ≥ {a.min_score})\n\n")
        for r in rows:
            if r[0] >= a.min_score:
                f.write(fmt(*r))
        f.write("\n## Already in docs/library.md\n\n")
        for r in sorted(known, key=lambda r: -r[0]):
            f.write(fmt(*r))
    print(f"wrote {a.out} ({sum(1 for r in rows if r[0] >= a.min_score)} new above the threshold)")


if __name__ == "__main__":
    main()
