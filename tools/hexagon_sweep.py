"""Search Hexagon (hexagonmath.org) for new papers near the project and list those the repository does not mention yet.

Uses the public JSON API (GET /api/v1/works, no key). The search is literal: a phrase (at most 50 bytes) must occur in the
identifier, title, abstract or contributor names; nothing is ranked, so an unlisted paper is not proof of absence.
Read-only: prints a list, writes nothing unless --json is given. Standard library only.

Usage (from anywhere inside the repository):
  python3 tools/hexagon_sweep.py --since 2026-12-20           papers published on or after that day
  python3 tools/hexagon_sweep.py --since 2026-12-20 --abstracts
  python3 tools/hexagon_sweep.py --phrase "mock theta" --phrase Maass      own phrases instead of the list below
  python3 tools/hexagon_sweep.py --json tmp/hexagon.json      also save the raw records
"Core" phrases are specific to the project; "wide" ones match many unrelated papers. Papers with a core hit come first.
Exit code 1 if any phrase could not be searched completely. Last full search: 22 Dec 2026, covering 20–22 Dec (docs/library.md)."""
import argparse, concurrent.futures as cf, json, re, subprocess, sys, time, urllib.parse, urllib.request
from pathlib import Path

API = "https://hexagonmath.org/api/v1/works"
ROOT = Path(__file__).resolve().parent.parent
CORE = ["mock theta", "mock modular", "Maass", "Rogers-Ramanujan", "Rogers–Ramanujan", "Appell", "Hecke-type", "indefinite theta",
        "false theta", "partial theta", "quantum modular", "Nahm", "q-series", "q-hypergeometric", "Bailey pair",
        "odd-even partition", "radial limit", "state integral", "resurgen", "Habiro", "Kashaev", "Hurwitz class",
        "eta quotient", "Zwegers", "q-difference", "Tschakaloff", "irrationality exponent"]
WIDE = ["Ramanujan", "partition", "theta function", "root of unity", "roots of unity", "Borel", "dilogarithm", "figure-eight",
        "irrationality", "Padé", "class number", "unimodal", "circle method", "Andrews", "sigma(q)", "Euler's product",
        "pentagonal", "cyclotomic"]


def search(phrase, max_pages=40):
    """All records for one phrase, and an error text (None if complete)."""
    works, cursor = [], None
    for _ in range(max_pages):
        args = {"limit": 50, "q": phrase, **({"cursor": cursor} if cursor else {})}
        request = urllib.request.Request(f"{API}?{urllib.parse.urlencode(args)}", headers={"User-Agent": "mock-theta-research/1.0"})
        for attempt in range(4):
            try:
                with urllib.request.urlopen(request, timeout=30) as answer:
                    data = json.load(answer)
                break
            except (OSError, ValueError) as e:
                error = e
                if attempt < 3:
                    time.sleep(3 * (attempt + 1))
        else:
            return works, f"failed: {error}"
        works += data["works"]
        cursor = data["page"].get("next_cursor")
        if not cursor:
            return works, None
    return works, f"cut off after {max_pages} pages"


def known_ids():
    """Identifiers of the form YYMM.NNNNN in tracked files (arXiv ids included; they can coincide with Hexagon's only by chance)."""
    r = subprocess.run(["git", "grep", "-ohE", r"hexagon:[0-9]{4}\.[0-9]{5}|\b26[0-9]{2}\.[0-9]{5}"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode not in (0, 1):
        sys.exit(f"git grep failed: {r.stderr.strip()}")
    return set(re.findall(r"[0-9]{4}\.[0-9]{5}", r.stdout))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--since", default="", metavar="YYYY-MM-DD", help="only papers published on or after this day")
    ap.add_argument("--phrase", action="append", help="search this phrase instead of the built-in list (repeatable)")
    ap.add_argument("--abstracts", action="store_true", help="print abstracts of papers with a core hit")
    ap.add_argument("--json", metavar="FILE", help="save all records found, with the phrases that matched")
    a = ap.parse_args()
    if a.since and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", a.since):
        ap.error("--since needs YYYY-MM-DD")
    core = a.phrase or CORE
    phrases = a.phrase or CORE + WIDE
    for p in phrases:
        if len(p.encode()) > 50:
            ap.error(f"phrase longer than 50 bytes: {p}")
    found, problems = {}, 0
    with cf.ThreadPoolExecutor(3) as pool:
        for p, (works, error) in zip(phrases, pool.map(search, phrases)):
            if error:
                problems += 1
                print(f"INCOMPLETE  {p!r}: {error}")
            for w in works:
                found.setdefault(w["identifier"], {**w, "hits": []})["hits"].append(p)
    if a.json:
        Path(a.json).write_text(json.dumps(found, ensure_ascii=False, indent=1), encoding="utf-8")
    known = known_ids()
    recent = [w for w in found.values() if (w["publishedAt"] or "9999") >= a.since]   # no date: show rather than hide
    new = [w for w in recent if w["identifier"] not in known]
    print(f"{len(phrases)} phrases, {len(found)} papers, {len(recent)} in the period, {len(recent) - len(new)} of these already mentioned in the repository\n")
    is_core = lambda w: any(h in core for h in w["hits"])
    for title, group in (("Core phrases", [w for w in new if is_core(w)]), ("Wide phrases only", [w for w in new if not is_core(w)])):
        print(f"== {title}: {len(group)}")
        for w in sorted(group, key=lambda w: (-len(w["hits"]), w["identifier"])):
            print(f"{w['identifier']}  {(w['publishedAt'] or 'no date')[:10]}  {w['subject']}  {' '.join(w['title'].split())}  [{', '.join(w['hits'])}]"
                  f"  (authorship: {w['authorshipMode']}; human understanding: {w['humanUnderstanding']})")
            if a.abstracts and is_core(w):
                print(f"    {' '.join((w['abstract'] or 'no abstract').split())}\n")
        print()
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
