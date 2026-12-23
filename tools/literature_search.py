"""Search Semantic Scholar for papers near this project.

Run it on your own machine (the agent's shell cannot reach the API):

    python tools/literature_search.py                 # writes literature_candidates.md
    python tools/literature_search.py --key YOUR_KEY  # optional API key, higher rate limit
    (or set $S2_API_KEY, or put the key in ~/.config/semantic-scholar/key; never in the repo)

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

Single requests (instead of the full run; see psi_star/literature/requests.md):

    python tools/literature_search.py --search "mock theta q -> 1/q" --out r.md     # keyword search
    python tools/literature_search.py --lookup "Mock Maass theta functions" --out r.md  # one paper
    python tools/literature_search.py --cites "Mock Maass theta functions" --out r.md   # who cites it
    python tools/literature_search.py --refs "Mock Maass theta functions" --out r.md    # its references

Each option may be repeated; titles may also be arXiv ids (arXiv:1603.01783) or
Semantic Scholar paper ids. Papers already in docs/library.md are marked.
"""
import argparse, json, re, sys, time
from pathlib import Path
import requests

API = "https://api.semanticscholar.org"
CREDIT = ("Data from Semantic Scholar (https://www.semanticscholar.org); R. Kinney et al., "
          "*The Semantic Scholar Open Data Platform*, arXiv:2301.10140 (2023).")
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


def find_key(key=None):
    """The API key: --key, else $S2_API_KEY, else the file ~/.config/semantic-scholar/key."""
    import os
    if key:
        return key
    if os.environ.get("S2_API_KEY"):
        return os.environ["S2_API_KEY"].strip()
    f = Path.home() / ".config" / "semantic-scholar" / "key"
    return f.read_text().strip() if f.exists() else None


def log(msg):
    """One timestamped line on stderr, flushed at once (a killed run keeps its log)."""
    print(f"{time.strftime('%H:%M:%S')} {msg}", file=sys.stderr, flush=True)


class S2:
    def __init__(self, key=None, trace=None, wait=1.1, backoff=5.0):
        key = find_key(key)
        # one CSV line per HTTP attempt (time, endpoint, attempt, status, seconds, rate headers),
        # to study when and why requests fail
        self.trace = open(trace, "a", encoding="utf-8") if trace else None
        if self.trace and self.trace.tell() == 0:
            self.trace.write("time,method,endpoint,attempt,status,seconds,headers\n")
        self.s = requests.Session()
        if key:
            self.s.headers["x-api-key"] = key
        # with a key: 1 request per second across all endpoints (the approval of 9 Dec 2026)
        # after a refusal: backoff, 2 backoff, 4 backoff, ... seconds, at most 300
        # Semantic Scholar's terms for the key: below 1 request per second, key in the x-api-key
        # header. The wait is slept before every attempt (retries included), after the previous
        # answer, so 1.1 s keeps every interval above 1 s; a smaller --wait is not allowed with a key.
        if key and wait < 1.1:
            sys.exit(f"ERROR: --wait {wait} is below 1.1 s; with the API key Semantic Scholar allows "
                     "less than 1 request per second.")
        self.wait, self.backoff = wait, backoff
        self.stats = {"requests": 0, "ok": 0, "not found": 0, "retried": 0, "gave up": 0}
        self.status = {}  # HTTP status or exception name -> count of failed attempts
        self.truncated = []  # result lists that stopped at their limit
        log(f"API key: {'yes' if key else 'no'}; wait {self.wait} s between requests, "
            f"{self.backoff} s (doubling, at most 300 s) after a refusal")

    def call(self, method, path, **kw):
        what = f"{method} {path}"
        q = (kw.get("params") or {}).get("query")
        if q:
            what += f" [{q[:60]}]"
        self.stats["requests"] += 1
        for attempt in range(8):
            time.sleep(self.wait)
            t0 = time.time()
            try:
                r = self.s.request(method, API + path, timeout=40, **kw)
            except requests.RequestException as e:
                self._trace(t0, method, path, attempt, type(e).__name__, None)
                err = type(e).__name__
                self.status[err] = self.status.get(err, 0) + 1
                log(f"ERROR {what}: {err}: {str(e)[:200]}; attempt {attempt + 1}/8, "
                    f"retry in {self.pause(attempt):.0f} s")
                time.sleep(self.pause(attempt))
                continue
            code = r.status_code
            self._trace(t0, method, path, attempt, code, r)
            if code == 200:
                self.stats["ok"] += 1
                if attempt:
                    self.stats["retried"] += 1
                    log(f"ok {what} after {attempt + 1} attempts")
                return r.json()
            if code == 404:
                self.stats["not found"] += 1
                log(f"not found (404) {what}")
                return None
            self.status[code] = self.status.get(code, 0) + 1
            body = r.text.replace("\n", " ")[:200]
            if code == 429 or code >= 500:
                log(f"ERROR {what}: HTTP {code}: {body}; attempt {attempt + 1}/8, "
                    f"retry in {self.pause(attempt):.0f} s")
                time.sleep(self.pause(attempt))
                continue
            log(f"ERROR {what}: HTTP {code}: {body}; not retried")
            self.stats["gave up"] += 1
            return None
        self.stats["gave up"] += 1
        log(f"GAVE UP {what} after 8 attempts")
        return None

    def pause(self, attempt):
        return min(300.0, self.backoff * 2 ** attempt)

    def _trace(self, t0, method, path, attempt, status, r):
        if not self.trace:
            return
        ep = re.sub(r"/[0-9a-f]{40}/", "/ID/", re.sub(r"/ARXIV:[^/]+", "/ID", path))
        hdr = ""
        if r is not None:
            hdr = ";".join(f"{k}={v}" for k, v in r.headers.items()
                           if "rate" in k.lower() or "retry" in k.lower() or "limit" in k.lower())
        self.trace.write(f"{time.strftime('%H:%M:%S', time.localtime(t0))},{method},{ep},"
                         f"{attempt + 1},{status},{time.time() - t0:.2f},{hdr}\n")
        self.trace.flush()

    def summary(self):
        log("summary: " + ", ".join(f"{k} {v}" for k, v in self.stats.items())
            + "; failed attempts by cause: "
            + (", ".join(f"{k}: {v}" for k, v in sorted(self.status.items(), key=str)) or "none"))

    def anchor(self, t):
        """An anchor: by its arXiv id if the text carries one ("arXiv:2410.20973", alone or after
        the title), else by title."""
        m = re.search(r"arXiv:\s*(\d{4}\.\d{4,5})", t, re.I)
        if m:
            d = self.call("GET", f"/graph/v1/paper/ARXIV:{m.group(1)}",
                          params={"fields": "title,year,externalIds"})
            if d and d.get("paperId"):
                log(f"anchor by arXiv id: [{t[:60]}] -> [{(d.get('title') or '')[:60]}] ({d.get('year')})")
                return d
            log(f"arXiv id not found: [{t[:60]}]" + ("; trying the title" if t.strip()[:6].lower() != "arxiv:" else ""))
            title = re.sub(r"[\s(\[;,]*arXiv:\s*\d{4}\.\d{4,5}[)\]]*", "", t, flags=re.I).strip()
            return self.match(title) if title else None
        return self.match(t)

    def match(self, title):
        """The paper with this title. The match endpoint returns the closest title, which may be
        another paper: accept it only if the titles agree (similarity ≥ 0.9 after normalising),
        else look through the search results; otherwise unresolved."""
        from difflib import SequenceMatcher
        sim = lambda t: SequenceMatcher(None, norm(title), norm(t or "")).ratio()
        d = self.call("GET", "/graph/v1/paper/search/match", params={"query": title, "fields": "title,year,externalIds"})
        if d and d.get("data"):
            m = d["data"][0]
            if sim(m.get("title")) >= 0.9:
                return m
            log(f"MISMATCH: [{title[:60]}] matched [{(m.get('title') or '')[:60]}] "
                f"(similarity {sim(m.get('title')):.2f}); trying the search")
        else:
            log(f"empty: no title match for [{title[:60]}]; trying the search")
        res = self.search(title, limit=20)
        best = max(res, key=lambda p: sim(p.get("title")), default=None)
        if best and sim(best.get("title")) >= 0.9:
            log(f"resolved by search: [{title[:60]}] -> [{best.get('title')[:60]}] ({best.get('year')})")
            return best
        # last: the bulk search for the exact phrase (it found Zagier's "Quantum modular forms",
        # which neither the match nor the relevance search returned); of several papers with
        # this title, the most cited, and the log names the others
        d = self.call("GET", "/graph/v1/paper/search/bulk",
                      params={"query": f'"{title}"', "fields": "title,year,externalIds,authors,citationCount"})
        hits = [p for p in (d or {}).get("data") or [] if sim(p.get("title")) >= 0.9]
        if hits:
            hits.sort(key=lambda p: -(p.get("citationCount") or 0))
            b = hits[0]
            who = lambda p: f"{', '.join(x['name'] for x in (p.get('authors') or [])[:2])} ({p.get('year')})"
            log(f"resolved by bulk search: [{title[:60]}] -> {who(b)}, cited by {b.get('citationCount')}"
                + (f"; other papers with this title: {'; '.join(who(p) for p in hits[1:5])}"
                   if len(hits) > 1 else ""))
            return b
        log(f"UNRESOLVED: [{title[:60]}]" + (f"; best search hit [{(best.get('title') or '')[:60]}]"
                                             f" (similarity {sim(best.get('title')):.2f})" if best else ""))
        return None

    def recommend(self, pos, neg, limit=100):
        d = self.call("POST", "/recommendations/v1/papers/", params={"limit": limit, "fields": FIELDS},
                      json={"positivePaperIds": pos, "negativePaperIds": neg})
        res = (d or {}).get("recommendedPapers", [])
        if len(res) >= limit:
            log(f"TRUNCATED: recommendations stop at the limit of {limit}")
            self.truncated.append(f"recommendations for {len(pos)} seeds (limit {limit})")
        if d is not None and not res:
            log(f"empty: no recommendations for {len(pos)} positive, {len(neg)} negative seeds")
        return res

    def search(self, query, limit=50):
        d = self.call("GET", "/graph/v1/paper/search",
                      params={"query": query, "fields": FIELDS, "limit": limit})
        res = (d or {}).get("data", [])
        if d is not None and not res:
            log(f"empty: search [{query[:60]}] returned no papers")
        return res

    def paper(self, ident):
        """A paper by Semantic Scholar id, `arXiv:...` id, or title."""
        if re.fullmatch(r"[0-9a-f]{40}", ident) or ident.lower().startswith("arxiv:"):
            pid = "ARXIV:" + ident[6:] if ident.lower().startswith("arxiv:") else ident
            return self.call("GET", f"/graph/v1/paper/{pid}", params={"fields": FIELDS + ",openAccessPdf,journal,publicationDate"})
        m = self.match(ident)
        if not m:
            return None
        return self.call("GET", f"/graph/v1/paper/{m['paperId']}",
                         params={"fields": FIELDS + ",openAccessPdf,journal,publicationDate"})

    def references(self, pid, limit=1000):
        path_kind = "references"
        out, off = [], 0
        while off < limit:
            d = self.call("GET", f"/graph/v1/paper/{pid}/references",
                          params={"fields": FIELDS, "limit": 100, "offset": off})
            if not d:
                break
            out += [c["citedPaper"] for c in d.get("data", []) if (c.get("citedPaper") or {}).get("paperId")]
            if "next" not in d:
                break
            off = d["next"]
        if not out:
            log(f"empty: no papers in {path_kind} of {pid}")
        if len(out) >= limit:
            log(f"TRUNCATED: {path_kind} of {pid} stop at the limit of {limit}")
            self.truncated.append(f"{path_kind} of {pid} (limit {limit})")
        return out

    def citations(self, pid, limit=1000):
        path_kind = "citations"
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
        if not out:
            log(f"empty: no papers in {path_kind} of {pid}")
        if len(out) >= limit:
            log(f"TRUNCATED: {path_kind} of {pid} stop at the limit of {limit}")
            self.truncated.append(f"{path_kind} of {pid} (limit {limit})")
        return out


def library_index(path):
    text = Path(path).read_text(encoding="utf-8") if Path(path).exists() else ""
    ids = set(re.findall(r"arXiv:\s*(\d{4}\.\d{4,5})", text))
    titles = {t.strip().lower() for t in re.findall(r"\*([^*]{12,200})\*", text)}
    return ids, titles


def seen_index(out=None, exclude=()):
    """Earlier result lists in psi_star/literature (candidates-*.md, triage-*.md, but not the
    file being written): label -> (Semantic Scholar ids, arXiv ids, normalised titles)."""
    idx = {}
    for f in sorted(Path("psi_star/literature").glob("*.md")):
        if not (f.name.startswith("candidates-") or f.name.startswith("triage-")):
            continue
        if out and Path(out).resolve() == f.resolve():
            continue
        if any(f.match(g) for g in exclude):
            continue
        text = f.read_text(encoding="utf-8")
        ids = set(re.findall(r"semanticscholar\.org/paper/([0-9a-f]{40})", text))
        arx = set(re.findall(r"arXiv:\s*(\d{4}\.\d{4,5})", text))
        titles = {norm(t) for t in re.findall(r"\*\*([^*]{12,300})\*\*", text)}
        titles |= {norm(t) for t in re.findall(r"(?<!\*)\*([^*]{12,300})\*(?!\*)", text)}
        idx[f.stem] = (ids, arx, titles)
    return idx


def seen_labels(p, idx):
    arx = (p.get("externalIds") or {}).get("ArXiv")
    t = norm(p.get("title"))
    return [lab for lab, (ids, ax, ts) in idx.items()
            if p.get("paperId") in ids or (arx and arx in ax) or (t and t in ts)]


def norm(t):
    return re.sub(r"[^a-z0-9]+", " ", (t or "").lower()).strip()


def merge_caches(out, ins):
    cs = [json.load(open(f, encoding="utf-8")) for f in ins]
    m = {"anchors": {}, "neg": [], "cand": {}, "truncated": [], "gave_up": 0}
    for c in cs:
        m["anchors"].update(c["anchors"])
        m["neg"] = sorted(set(m["neg"]) | set(c.get("neg") or []))
        m["truncated"] += [t for t in c.get("truncated", []) if t not in m["truncated"]]
        for pid, v in c["cand"].items():
            e = m["cand"].setdefault(pid, {"p": v["p"], "via": []})
            e["via"] = sorted(set(e["via"]) | set(v["via"]))
    m["unresolved"] = sorted(set.intersection(*[set(c["unresolved"]) for c in cs]))
    json.dump(m, open(out, "w", encoding="utf-8"))
    log(f"merged {len(ins)} caches into {out}: {len(m['anchors'])} anchors, "
        f"{len(m['cand'])} candidates, unresolved: {m['unresolved'] or 'none'}")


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
    ap.add_argument("--spec", default=None,
                    help="JSON file of one request: groups (name -> anchor titles), negative, keywords "
                         "(weight -> words), collect (both|cites|recs), since (year)")
    ap.add_argument("--no-seen", action="append", default=[],
                    help="earlier lists to leave out of the 'already in' comparison (glob, e.g. "
                         "'candidates-2026-12-09*' when a list of that day is rerun)")
    ap.add_argument("--search", action="append", default=[], help="keyword search (repeatable)")
    ap.add_argument("--lookup", action="append", default=[], help="one paper by title or id (repeatable)")
    ap.add_argument("--cites", action="append", default=[], help="papers citing this one (repeatable)")
    ap.add_argument("--refs", action="append", default=[], help="references of this paper (repeatable)")
    ap.add_argument("--wait", type=float, default=1.1,
                    help="seconds between requests (a key allows 1 per second; default 1.1)")
    ap.add_argument("--backoff", type=float, default=5.0,
                    help="seconds before the first retry after a refusal, doubling, at most 300 "
                         "(default 5: eight attempts span about 10 minutes)")
    ap.add_argument("--no-key", action="store_true",
                    help="run without an API key on purpose (otherwise a missing key stops the run)")
    ap.add_argument("--merge", nargs="+", metavar="CACHE",
                    help="merge these caches of earlier runs into --cache (candidates and anchors "
                         "of all, unresolved only if unresolved in each), then rerank: what one run "
                         "lost to refusals another may supply")
    a = ap.parse_args()
    # A missing key must not pass silently (23 Dec 2026: two runs went out anonymously and were
    # refused, and nobody noticed until afterwards). Stop, unless --no-key says it is intended.
    a.key_used = None if (a.rerank or a.merge) else bool(find_key(a.key))  # None: no requests
    if not a.key_used and not (a.rerank or a.merge) and not a.no_key:
        sys.exit("ERROR: no Semantic Scholar API key found (--key, $S2_API_KEY, "
                 "~/.config/semantic-scholar/key). Put the key there, or rerun with --no-key "
                 "to search anonymously on purpose (expect many HTTP 429 refusals).")
    if a.merge:
        merge_caches(a.cache, a.merge)
        a.rerank = True
    sys.stdout.reconfigure(line_buffering=True)
    import signal
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))  # killed: still log the summary
    if a.search or a.lookup or a.cites or a.refs:
        return requests_mode(a)
    global GROUPS, NEGATIVE, KEYWORDS
    a.collect, a.since, a.since_recs = "both", None, None
    if a.spec:
        sp = json.load(open(a.spec, encoding="utf-8"))
        GROUPS = sp["groups"]
        NEGATIVE = sp.get("negative", [])
        if "keywords" in sp:
            KEYWORDS = {int(w): words for w, words in sp["keywords"].items()}
        a.collect, a.since = sp.get("collect", "both"), sp.get("since")
        a.since_recs = sp.get("since_recs")
        print(f"spec {a.spec}: {sum(len(t) for t in GROUPS.values())} anchors, collect {a.collect}"
              + (f", since {a.since}" if a.since else ""))
    if a.rerank:
        c = json.load(open(a.cache, encoding="utf-8"))
        anchors, neg, unresolved = c["anchors"], c["neg"], c["unresolved"]
        cand = {pid: {"p": v["p"], "via": set(v["via"])} for pid, v in c["cand"].items()}
        a.truncated, a.gave_up = c.get("truncated", []), c.get("gave_up", 0)
        return write(a, anchors, neg, unresolved, cand)
    s2 = S2(a.key, trace=a.cache + ".trace.csv", wait=a.wait, backoff=a.backoff)
    import atexit
    atexit.register(s2.summary)

    print("resolving anchors ...")
    anchors, unresolved = {}, []
    for g, titles in GROUPS.items():
        for t in titles:
            m = s2.anchor(t)
            if m:
                anchors[m["paperId"]] = (g, m["title"], m.get("year"))
                print(f"  [{g[:12]}] {m['title']} ({m.get('year')})")
            else:
                unresolved.append(t)
    neg = []
    for t in NEGATIVE:
        m = s2.anchor(t)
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
    for g in (GROUPS if a.collect in ("both", "recs") else []):
        pos = [pid for pid, (gg, _, _) in anchors.items() if gg == g]
        for p in s2.recommend(pos, neg):
            add(p, f"rec: {g}")
    print("forward citations ...")
    for pid, (g, title, _) in (anchors.items() if a.collect in ("both", "cites") else []):
        cites = s2.citations(pid)
        print(f"  {len(cites):4d} cite {title[:60]}")
        for p in cites:
            add(p, f"cites: {title[:50]}")

    json.dump({"truncated": s2.truncated, "gave_up": s2.stats["gave up"],
               "anchors": anchors, "neg": neg, "unresolved": unresolved,
               "cand": {pid: {"p": c["p"], "via": sorted(c["via"])} for pid, c in cand.items()}},
              open(a.cache, "w", encoding="utf-8"))
    a.truncated, a.gave_up = s2.truncated, s2.stats["gave up"]
    write(a, anchors, neg, unresolved, cand)


def write(a, anchors, neg, unresolved, cand):
    lib_ids, lib_titles = library_index(a.library)
    idx = seen_index(a.out, a.no_seen)
    rows, known, early = [], [], 0
    since = getattr(a, "since", None)
    since_recs = getattr(a, "since_recs", None)
    early_recs = 0
    for pid, c in cand.items():
        p = c["p"]
        if since and (p.get("year") or 0) < since:
            early += 1
            continue
        if since_recs and all(v.startswith("rec:") for v in c["via"]) \
                and (p.get("year") or 0) < since_recs:
            early_recs += 1
            continue
        raw = ((p.get("title") or "") + " " + (p.get("abstract") or "")).lower()
        text = norm(raw)
        # a keyword hits if it occurs literally (so "√3", "σ(−q)" work) or, when its normal form
        # keeps at least 4 characters, in the normalised text (not "3" or "q" alone)
        hit = lambda k: k.lower() in raw or (len(norm(k)) >= 4 and norm(k) in text)
        kw = sum(w for w, words in KEYWORDS.items() for k in words if hit(k))
        score = 2 * len(c["via"]) + kw
        arx = (p.get("externalIds") or {}).get("ArXiv")
        in_lib = (arx in lib_ids) or norm(p.get("title")) in {norm(t) for t in lib_titles}
        seen = seen_labels(p, idx)
        (known if in_lib else rows).append((score, p, sorted(c["via"]), arx, seen))
    rows.sort(key=lambda r: (-r[0], -(r[1].get("year") or 0)))

    def fmt(score, p, via, arx, seen):
        au = ", ".join(x["name"] for x in (p.get("authors") or [])[:4])
        link = f"arXiv:{arx}" if arx else (p.get("url") or "")
        ab = (p.get("abstract") or "").replace("\n", " ")
        return (f"- **{p.get('title')}** — {au} ({p.get('year')}), {link}; score {score}, "
                f"cited by {p.get('citationCount')}"
                + (f"; **already in {', '.join(seen)}**" if seen else "")
                + f"\n  - via: {'; '.join(via)}\n"
                + (f"  - {ab[:400]}{'…' if len(ab) > 400 else ''}\n" if ab else ""))

    with open(a.out, "w", encoding="utf-8") as f:
        f.write("# Literature candidates (Semantic Scholar)\n\n")
        f.write(CREDIT + "\n\n")
        if getattr(a, "key_used", None) is False:
            f.write("**Run WITHOUT an API key** (--no-key): anonymous rate limit, refusals likely.\n\n")
        f.write(f"{len(anchors)} anchors, {len(neg)} negative seeds, {len(cand)} candidates; "
                f"score = 2 × (number of anchors/groups it comes from) + keyword weight.\n\n")
        if unresolved:
            f.write("Unresolved titles: " + "; ".join(unresolved) + "\n\n")
        if getattr(a, "gave_up", 0):
            f.write(f"**Incomplete:** {a.gave_up} request(s) given up after eight attempts (see the log).\n\n")
        if getattr(a, "truncated", None):
            f.write("**Cut at a limit** (more papers exist): " + "; ".join(a.truncated) + "\n\n")
        n_seen = sum(1 for r in rows if r[4])
        if idx:
            f.write(f"Earlier lists compared: {', '.join(idx)}; {n_seen} of the new candidates are "
                    f"already in one of them (marked).\n\n")
        if since_recs:
            f.write(f"Recommendations only from {since_recs} on: {early_recs} earlier ones (or without a "
                    f"year) left out; forward citations of all years.\n\n")
        if since:
            f.write(f"Only papers from {since} on: {early} earlier candidates (or without a year) "
                    f"are left out.\n\n")
        above = sum(1 for r in rows if r[0] >= a.min_score)
        below = len(rows) - above
        hist = {}
        for r in rows:
            hist[r[0]] = hist.get(r[0], 0) + 1
        f.write(f"New candidates: {len(rows)}, of them {above} with score ≥ {a.min_score} (listed) "
                f"and {below} below (not listed; `--rerank --min-score N` lists them from the "
                f"cache without new requests). Already in the library: {len(known)}.\n\n"
                "Scores of the new candidates (score: count): "
                + ", ".join(f"{k}: {v}" for k, v in sorted(hist.items(), reverse=True)) + "\n\n")
        f.write(f"## New (score ≥ {a.min_score})\n\n")
        for r in rows:
            if r[0] >= a.min_score:
                f.write(fmt(*r))
        f.write("\n## Already in docs/library.md\n\n")
        for r in sorted(known, key=lambda r: -r[0]):
            f.write(fmt(*r))
    above = sum(1 for r in rows if r[0] >= a.min_score)
    print(f"wrote {a.out}: {len(cand)} candidates, {len(rows)} new, {above} of them with score "
          f">= {a.min_score} (listed), {len(rows) - above} below (not listed), {len(known)} in the library")


def requests_mode(a):
    """Single requests: write one markdown section per request, no scoring."""
    s2 = S2(a.key, trace=a.out + ".trace.csv", wait=a.wait, backoff=a.backoff)
    import atexit
    atexit.register(s2.summary)
    lib_ids, lib_titles = library_index(a.library)
    lib_norm = {norm(t) for t in lib_titles}
    idx = seen_index(a.out, a.no_seen)

    def fmt(p):
        au = ", ".join(x["name"] for x in (p.get("authors") or [])[:4])
        arx = (p.get("externalIds") or {}).get("ArXiv")
        link = f"arXiv:{arx}" if arx else (p.get("url") or "")
        mark = " **[in library]**" if (arx in lib_ids or norm(p.get("title")) in lib_norm) else ""
        seen = seen_labels(p, idx)
        mark += f" **[already in {', '.join(seen)}]**" if seen else ""
        ab = (p.get("abstract") or "").replace("\n", " ")
        oa = (p.get("openAccessPdf") or {}).get("url")
        oa = f"; open-access PDF: {oa}" if oa else ("; no open-access PDF known" if "openAccessPdf" in p else "")
        j = p.get("journal") or {}
        if "journal" in p:
            jr = ", ".join(str(x) for x in (j.get("name"), j.get("volume"), j.get("pages")) if x)
            oa += f"; journal: {jr}" if jr else "; no journal reference known"
            doi = (p.get("externalIds") or {}).get("DOI")
            oa += f" (DOI {doi})" if doi else ""
        return (f"- **{p.get('title')}** — {au} ({p.get('year')}), {link}; cited by "
                f"{p.get('citationCount')}{mark}{oa}\n"
                + (f"  - {ab[:400]}{'…' if len(ab) > 400 else ''}\n" if ab else ""))

    out = ["# Semantic Scholar requests\n", CREDIT + "\n"]
    if not a.key_used:
        out.append("\n**Run WITHOUT an API key** (--no-key): anonymous rate limit, refusals likely.\n")
    for q in a.search:
        res = s2.search(q)
        out.append(f"\n## Search: {q} ({len(res)} results)\n\n" + "".join(fmt(p) for p in res))
    for kind, items in (("Lookup", a.lookup), ("Cited by", a.cites), ("References of", a.refs)):
        for t in items:
            p = s2.paper(t)
            if not p:
                out.append(f"\n## {kind}: {t}\n\nNot found.\n")
                continue
            if kind == "Lookup":
                out.append(f"\n## Lookup: {t}\n\n" + fmt(p))
                continue
            res = s2.citations(p["paperId"]) if kind == "Cited by" else s2.references(p["paperId"])
            res.sort(key=lambda r: -(r.get("year") or 0))
            out.append(f"\n## {kind}: {p.get('title')} ({p.get('year')}), {len(res)} papers\n\n"
                       + "".join(fmt(r) for r in res))
    with open(a.out, "w", encoding="utf-8") as f:
        f.write("".join(out))
    print(f"wrote {a.out}")


if __name__ == "__main__":
    main()
