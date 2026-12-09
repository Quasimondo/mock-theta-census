"""Lean badges for the generated documents (Claude Opus, 9 Dec 2026).

Reads two files and decides nothing itself:
  lean/lean-status.json   written by the Lean instance (lean/tools/lean_status.py): which results are formalised, in which
                          parts, with status from #print axioms;
  docs/lean-review.md     written by the second instance: whether the Lean statement is the addendum's, and under which proviso.
A badge says "proved" or "in part: (parts)", links the Lean declaration and the review entry, and repeats a "given ..." proviso
from the review verdict. A result without a review entry is marked "not yet reviewed".
Used by status_table.py and the assemble*.py scripts."""
import json, os, re
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
STATUS = os.path.join(ROOT, "lean", "lean-status.json")
REVIEW = os.path.join(ROOT, "docs", "lean-review.md")

def _slug(heading):                                   # GitHub's anchor for a markdown heading
    s = heading.strip().lower()
    s = "".join(ch for ch in s if ch.isalnum() or ch in " -_")
    return s.replace(" ", "-")

def _reviews():
    out = {}
    if not os.path.exists(REVIEW): return out
    text = open(REVIEW, encoding="utf-8").read()
    for block in re.split(r"\n(?=## v\d+ )", text):
        m = re.match(r"## (v(\d+) (Theorem|Lemma|Proposition|Corollary|Observation) (\S+))\s*\n", block)
        if not m: continue
        verdict = re.search(r"- \*\*Verdict:\*\* (.*)", block)
        v = verdict.group(1).strip() if verdict else ""
        g = re.search(r"\bgiven ([^.;]*)", v)
        key = (int(m.group(2)), m.group(3), m.group(4))
        out[key] = dict(anchor=_slug(m.group(1)), verdict=v,
                        mismatch=v.lower().startswith("mismatch"), proviso=("given " + g.group(1).strip()) if g else "")
    return out

def load():
    """(v, kind, label) -> info about the formalisation, or {} if lean-status.json is missing."""
    if not os.path.exists(STATUS): return {}
    data = json.load(open(STATUS, encoding="utf-8"))
    rev = _reviews(); out = {}
    for r in data.get("results", []):
        key = (r["v"], r["kind"], r["label"])
        decls = r.get("decls", [])
        main = next((d for d in decls if d.get("part") is None), decls[0] if decls else None)
        out[key] = dict(status=r["status"], parts=r.get("parts", {}), file=main["file"] if main else "",
                        line=main.get("line") if main else None, review=rev.get(key))
    return out

def badge(info, prefix="../"):
    """One markdown cell. prefix: the path from the document to the repository root ('../' for docs/)."""
    if not info: return "—"
    if info["status"] == "proved": what = "Lean: proved"
    else:
        parts = [p for p, st in info["parts"].items() if st == "proved"]
        what = "Lean: in part (" + "; ".join(parts) + ")" if parts else "Lean: in part"
    links = []
    if info["file"]:
        links.append("[file](%s%s%s)" % (prefix, info["file"], "#L%d" % info["line"] if info["line"] else ""))
    rv = info["review"]
    if rv:
        links.append("[review](%sdocs/lean-review.md#%s)" % (prefix, rv["anchor"]))
        if rv["mismatch"]: what += ", **review: mismatch**"
        elif rv["proviso"]: what += ", " + rv["proviso"]
    else:
        what += ", not yet reviewed"
    return what + (" (" + "; ".join(links) + ")" if links else "")

def summary(lean):
    n = len(lean); p = sum(1 for i in lean.values() if i["status"] == "proved")
    nr = sum(1 for i in lean.values() if not i["review"])
    return n, p, n - p, nr

def section(lean, keys, prefix="../"):
    """A short section listing the formalised results among `keys` ((v, kind, label) present in the document)."""
    found = [k for k in sorted(lean, key=lambda k: (k[0], k[1], k[2])) if k in keys]
    s = ["## Formalised in Lean\n",
         "Generated from `lean/lean-status.json` (written by the Lean instance; status from `#print axioms`) and the verdicts of "
         "`docs/lean-review.md` (the second instance's comparison of each Lean statement with the addendum). \"In part\" lists the "
         "parts that are formalised; \"given …\" repeats a proviso of the review: the formal statement then holds given that input, "
         "which is not formalised. The text below is the addenda's and is not changed.\n"]
    if not found:
        s.append("None of the results in this document is formalised yet.\n"); return "\n".join(s) + "\n"
    s.append("| result | addendum | Lean |"); s.append("|---|---|---|")
    for k in found: s.append("| %s %s | v%d | %s |" % (k[1], k[2], k[0], badge(lean[k], prefix)))
    return "\n".join(s) + "\n\n"

def with_section(parts, prefix="../"):
    """parts[0] is the hand-written overview; the rest are blocks taken from the addenda. Returns the parts with a section
    'Formalised in Lean' after the overview, listing the formalised results whose header occurs in a block of their own
    addendum (a block is marked '*From `docs/addendum-vN.md`')."""
    lean = load()
    body = "\n".join(parts[1:])
    blocks = re.split(r"(?=\*From `docs/addendum-v\d+\.md`)", body)
    present = set()
    for k in lean:
        v, kind, label = k
        pat = re.compile(r"\*\*%s %s(?![\w′])" % (kind, re.escape(label)))
        if any(b.startswith("*From `docs/addendum-v%d.md`" % v) and pat.search(b) for b in blocks): present.add(k)
    return [parts[0], section(lean, present, prefix)] + list(parts[1:])
