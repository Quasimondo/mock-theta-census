#!/usr/bin/env python3
"""Generates docs/status-table-v1.md from the addenda: every statement header with its label, its declared inputs,
later statements that refer to it, and the check status of its addendum.

  python3 psi_star/theorems/status_table.py            writes the table
  python3 psi_star/theorems/status_table.py --check    exits 1 if the table is not up to date

The addenda are the only source. Nothing is typed in by hand here except the wording of the page.
Run it after every new addendum and after every note added to an old one (like assemble.py, assemble_zfamily.py and assemble_blr.py).
"""
import re, glob, os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean_marks
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
D = os.path.join(ROOT, "docs")
OUT = os.path.join(D, "status-table-v1.md")
KINDS = ("Theorem", "Lemma", "Proposition", "Observation", "Corollary")
HEAD = re.compile(r"\*\*((?:%s))\s+([^\s(*.:,;]+)\s*(\((?:[ivx]+|[a-z])\))?\s*(?:\(((?:[^*])*?)\))?\s*\.?\*\*" % "|".join(KINDS))
STATUS_WORDS = ("proved", "verified", "numerical", "classical", "literature", "derivation", "inference", "from memory", "conjecture", "observed", "exact to", "measured")

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean_badges
LEAN = lean_badges.load()
def vnum(path): return int(re.search(r"addendum-v(\d+)\.md$", path).group(1))
def classify(label):
    if label is None: return "no label in the header"
    l = label.lower().replace("not proved", "").replace("nobody else has checked", "")
    if "proved in part" in l or "partly proved" in l: return "proved in part"
    if "proved" in l and "given" in l: return "proved, given"
    if "proved" in l: return "proved"
    if "derivation" in l: return "derivation"
    if "verified" in l or "numerical" in l or "observed" in l or "exact to" in l or "measured" in l: return "numerical"
    if "classical" in l or "literature" in l or "from memory" in l: return "classical / literature"
    if "inference" in l or "conjecture" in l: return "inference"
    return "no label in the header"
RANK = {"proved, given": 6, "proved": 5, "proved in part": 4, "derivation": 3, "numerical": 2, "classical / literature": 2, "inference": 1, "no label in the header": 0}

def cell(t): return t.replace("|", "\\|").replace("\n", " ")
def short(t, n=230): return t if len(t) <= n else t[:n - 1].rstrip() + "…"

# ---------------------------------------------------------------- read
files = sorted(glob.glob(os.path.join(D, "addendum-v*.md")), key=vnum)
consolidated = {"ψ*": open(os.path.join(D, "psi-star-theorems-v1.md"), encoding="utf-8").read(),
                "family": open(os.path.join(D, "zfamily-theorems-v1.md"), encoding="utf-8").read(),
                "BLR": open(os.path.join(D, "blr-components-theorems-v1.md"), encoding="utf-8").read()}
add = {}                 # v -> info
items = {}               # (v, kind, name) -> dict
where = collections.defaultdict(list)   # (kind, name) -> [v, ...]
for f in files:
    v = vnum(f); s = open(f, encoding="utf-8").read(); lines = s.split("\n")
    k = next((i for i, l in enumerate(lines) if l.startswith("Labels") or l.startswith("Notation") or l.startswith("---") or l.startswith("## ")), len(lines))
    top = lines[1:k]; paras = [p for p in "\n".join(top).split("\n\n") if p.strip()]
    info = dict(title=lines[0].lstrip("# ").strip(),
                check=[p for p in paras if p.startswith("**Independent check")],
                notyet=any(p.strip().startswith("Not yet checked") for p in paras),
                later=[p for p in paras if p.startswith("**Later remark")],
                corr=[p for p in paras if p.startswith("**Correction")],
                stress=[p for p in paras if p.startswith("**Stress test")],
                other=[p for p in paras if p.startswith("**Literature check") or p.startswith("**Check")],
                docs=[n for n, t in consolidated.items() if ("[v%d §" % v) in t or ("addendum-v%d.md`" % v) in t])
    info["notes"] = "\n\n".join(info["later"] + info["corr"] + info["stress"])
    add[v] = info
    for m in HEAD.finditer(s):
        kind, name, part, label = m.group(1), m.group(2), m.group(3), m.group(4)
        if label is not None and part: label = part + " " + label
        if label is not None and not any(w in label.lower() for w in STATUS_WORDS): descr, label = label, None
        else: descr = None
        key = (v, kind, name)
        it = items.setdefault(key, dict(v=v, kind=kind, name=name, label=None, descr=None, n=0))
        it["n"] += 1
        if descr and not it["descr"]: it["descr"] = descr
        if label is not None:
            if it["label"] is None or (RANK[classify(label)], len(label)) > (RANK[classify(it["label"])], len(it["label"])): it["label"] = label
        if v not in where[(kind, name)]: where[(kind, name)].append(v)
LEAN = lean_marks.load()
for key, it in items.items(): it["lean"] = LEAN.get(key)
for key in LEAN:
    if key not in items: print("warning: Lean result %s %s (v%d) has no statement header in an addendum" % (key[1], key[2], key[0]), file=sys.stderr)
texts = {vnum(f): open(f, encoding="utf-8").read() for f in files}
PART = re.compile(r"\((?P<p>[ivx]+|[a-z])\)\s*\**\s*\(\**(?P<l>[^()]*?(?:proved|verified|derivation|classical)[^()]*(?:\([^()]*\)[^()]*)*?)\**[.)]")
for key in sorted(items):
    it = items[key]; it["basis"] = "header"
    if it["label"] is not None: continue
    t = texts[it["v"]]
    segs = []
    for m in HEAD.finditer(t):
        if m.group(1) == it["kind"] and m.group(2) == it["name"]:
            nxt = HEAD.search(t, m.end()); segs.append(t[m.end():nxt.start() if nxt else len(t)])
    # (1) labels of the parts inside the statement: "(i) (proved) ...", "(a) (proved, given Theorem 68) ..."
    parts = []
    for seg in segs:
        head = re.split(r"\*Proof|\nProof\.", seg)[0]
        for m in PART.finditer(head):
            if m.group("p") not in [p for p, _ in parts]: parts.append((m.group("p"), m.group("l").strip(" *;")))
        if parts: break
    if parts:
        it["label"] = "; ".join("(%s) %s" % pl for pl in parts); it["basis"] = "parts"; continue
    # (2) a proof follows the statement, or a section "Proof of ..." exists
    if any(re.search(r"\bProof\b|∎", seg) for seg in segs) or re.search(r"^#+ .*Proof of %s %s\b" % (it["kind"], re.escape(it["name"])), t, re.M):
        it["label"] = "proved"; it["basis"] = "proof"; continue
    # (3) a bold mention of a statement of an earlier addendum, not a new statement
    if any(v < it["v"] for v in where[(it["kind"], it["name"])]): it["basis"] = "mention"
for key in [k for k, it in items.items() if it["basis"] == "mention"]:
    del items[key]; where[(key[1], key[2])].remove(key[0])
for it in items.values():
    it["cls"] = classify(it["label"])
    # a label that begins with "superseded" puts the statement in a class of its own in this table;
    # "cls" keeps the status that follows in the label (tools/results_graph.py reads "cls" and may read "superseded")
    it["superseded"] = bool(it["label"]) and it["label"].lower().lstrip().startswith("superseded")
    it["shown"] = "superseded" if it["superseded"] else it["cls"]
# ---------------------------------------------------------------- declared inputs
NAME = r"(?:[A-Z]{1,2}\d+|\d+[′']?|[A-Z][′']?\d?)(?![A-Za-z])(?:\s*\([a-z]+\))?"
REF = re.compile(r"(Theorem|Lemma|Proposition|Observation)s?\s+(" + NAME + r"(?:\s*(?:,|and|–)\s*" + NAME + r")*)(?:\s+of\s+v(\d+))?")
def split_names(txt):
    out = []
    for part in re.split(r"\s*(?:,|\band\b)\s*", txt):
        part = re.sub(r"\s*\([a-z]+\)", "", part).strip()
        if not part: continue
        m = re.fullmatch(r"([A-Za-z]{0,2})(\d+)([′']?)–([A-Za-z]{0,2})(\d+)([′']?)", part)
        if m and m.group(1) == m.group(4) and int(m.group(5)) - int(m.group(2)) < 40:
            out += ["%s%d" % (m.group(1), i) for i in range(int(m.group(2)), int(m.group(5)) + 1)]
        elif part: out.append(part)
    return out
def resolve(kind, name, v_here, v_of):
    cands = where.get((kind, name), [])
    if v_of is not None and v_of in cands: return v_of
    earlier = [c for c in cands if c <= v_here]
    if kind == "Theorem" and name.isdigit():           # the numbered theorems are numbered once for the whole project
        return min(cands) if cands else None
    return max(earlier) if earlier else None
for key, it in items.items():
    it["given"] = []; it["given_txt"] = ""
    if it["label"] and "given" in it["label"].lower():
        txt = it["label"][it["label"].lower().index("given") + 5:]
        it["given_txt"] = txt.strip(" ,;:")
        for m in REF.finditer(txt):
            kind = m.group(1); v_of = int(m.group(3)) if m.group(3) else None
            for name in split_names(m.group(2)):
                src = resolve(kind, name, it["v"], v_of)
                ref = (src, kind, name)
                if src is not None and ref in items and ref != key and ref not in it["given"]: it["given"].append(ref)
# transitive dependents
users = collections.defaultdict(set)
for key, it in items.items():
    for g in it["given"]: users[g].add(key)
def closure(start, graph):
    seen = set(); stack = [start]
    while stack:
        for nx in graph.get(stack.pop(), ()):
            if nx not in seen: seen.add(nx); stack.append(nx)
    return seen
given_graph = {k: it["given"] for k, it in items.items()}
# later statements that name an item in their header ("Observation M7 of v89; proved")
later_refs = collections.defaultdict(list)
for key, it in items.items():
    for txt in (it["label"], it["descr"]):
        if not txt: continue
        for m in REF.finditer(txt.split("given")[0] if "given" in txt else txt):
            v_of = int(m.group(3)) if m.group(3) else None
            for name in split_names(m.group(2)):
                src = resolve(m.group(1), name, it["v"], v_of)
                ref = (src, m.group(1), name)
                if src is not None and ref in items and src < it["v"] and key not in later_refs[ref]: later_refs[ref].append(key)
def nm(key): return "%s %s (v%d)" % (key[1], key[2], key[0])
def mentioned_in_notes(it):
    notes = add[it["v"]]["notes"]
    return bool(re.search(r"%ss?\s+(?:[A-Za-z0-9′', –]|and)*\b%s\b" % (it["kind"], re.escape(it["name"])), notes)) if notes else False

# ---------------------------------------------------------------- write
def check_text(v):
    a = add[v]; parts = []
    if a["check"]:
        m = re.search(r"`(psi_star/[^`]*?check[^`]*?)`", a["check"][0]); spot = "spot check" in a["check"][0][:700] or "a spot check" in a["check"][0]
        parts.append("check note" + (" (spot check)" if spot else "") + (", `%s`" % m.group(1) if m else ""))
    elif a["notyet"]: parts.append("**not yet checked**")
    else: parts.append("no check note")
    if a["check"] and a["notyet"]: parts.append("(also carries a 'not yet checked' line)")
    if a["stress"]: parts.append("stress-test note" + ("s" if len(a["stress"]) > 1 else ""))
    if a["corr"]: parts.append("%d correction%s" % (len(a["corr"]), "" if len(a["corr"]) == 1 else "s"))
    if a["later"]: parts.append("%d later remark%s" % (len(a["later"]), "" if len(a["later"]) == 1 else "s"))
    return "; ".join(parts)
def row(it, with_v=True):
    key = (it["v"], it["kind"], it["name"])
    note = {"header": "", "parts": " [labels of the parts, from the statement]", "proof": " [no label in the header; a proof follows the statement]"}.get(it["basis"], "")
    lab = ((it["descr"] + ": " if it["descr"] and it["basis"] != "header" else "") + it["label"] + note) if it["label"] else ("— (" + it["descr"] + ")" if it["descr"] else "—")
    giv = ", ".join(nm(g) for g in it["given"])
    lat = [nm(k) for k in later_refs.get(key, [])]
    if mentioned_in_notes(it): lat.append("a note at the top of v%d" % it["v"])
<<<<<<< Updated upstream
    cols = (["%s %s" % (it["kind"], it["name"])] + (["v%d" % it["v"]] if with_v else []) + [it["shown"], cell(short(lab)), cell(giv), cell("; ".join(lat)),
            lean_badges.badge(LEAN.get(key), "../").replace("|", "\\|")])
=======
    cols = (["%s %s" % (it["kind"], it["name"])] + (["v%d" % it["v"]] if with_v else []) + [it["shown"], cell(short(lab)), cell(giv), cell("; ".join(lat)), lean_marks.cell(it["lean"])])
>>>>>>> Stashed changes
    return "| " + " | ".join(cols) + " |"
o = []
last = max(add)
o.append("# Status table (v1)\n")
o.append("Generated by `psi_star/theorems/status_table.py` from the addenda `docs/addendum-v2.md` … `docs/addendum-v%d.md`. Do not edit; edit the addenda and run the script. `--check` tells whether this file is up to date.\n" % last)
<<<<<<< Updated upstream
o.append("**What it shows.** Every statement that an addendum introduces with a bold header (**Theorem**, **Lemma**, **Proposition**, **Corollary**, **Observation**): its label as written in the header, the earlier statements its label names after the word \"given\", later statements whose header names it, the check status of its addendum, and whether it is formalised in Lean.\n")
o.append("**The column Lean.** Read from `lean/lean-status.json` (written by the Lean instance; the status comes from `#print axioms`, so \"proved\" means no `sorry` and only the standard axioms) and from the verdicts in `docs/lean-review.md` (the second instance's comparison of the Lean statement with the addendum's). \"In part\" lists the formalised parts; \"given …\" repeats a proviso of the review: the formal statement holds given that input, which is not formalised; \"not yet reviewed\" means the comparison has not been made. The links go to the Lean declaration and to the review entry.\n")
=======
o.append("**What it shows.** Every statement that an addendum introduces with a bold header (**Theorem**, **Lemma**, **Proposition**, **Corollary**, **Observation**): its label as written in the header, the earlier statements its label names after the word \"given\", later statements whose header names it, the check status of its addendum, and whether it is formalised in Lean (the last column, from `lean/lean-status.json`; run this script again after a Lean commit). " + lean_marks.EXPLAIN + "\n")
>>>>>>> Stashed changes
o.append("**What it does not show.**\n"
         "- A label is the author's. \"Proved\" means that a complete argument is written in the addendum. All arguments were written by an AI model; the checks by the second model are numerical. No statement has been verified by a mathematician.\n"
         "- \"Given\" lists only what the label declares. A proof labelled \"proved\" without \"given\" may still use earlier statements in its text.\n"
         "- The status is the one in the header of the addendum that introduces the statement. Since 4 Dec 2026 the header of a statement that a later addendum proved says so itself (\"verified here; proved, given Theorem …\"), and the theorem that proves it is listed among its inputs. For other later changes (an input that is no longer needed, a correction) the last column points to the note; read that before quoting a status.\n"
         "- A statement whose label begins with the word \"superseded\" is listed in the class of that name, whatever status follows in its label: a later statement reaches its conclusion in a better way, and the label says which. It is kept for the record and should not be quoted.\n"
         "- Where the bold header gives a title only (mostly in v12–v29), the label column says how the status was read: from the labels of the parts (i), (ii), … inside the statement, or from the fact that a proof follows the statement; the \"Labels\" line of those addenda defines \"proved\" as \"a complete argument is written here\". \"No label in the header\" is left where neither applies.\n"
         "- The early addenda (v2–v11) state most results as numbered identities without such headers; they are not listed. The consolidated documents `psi-star-theorems-v1.md` and `zfamily-theorems-v1.md` have them.\n")
# 1 counts
o.append("## 1. Counts\n")
cnt = collections.Counter((it["kind"], it["shown"]) for it in items.values())
classes = ["proved", "proved, given", "proved in part", "derivation", "numerical", "classical / literature", "inference", "superseded", "no label in the header"]
o.append("| | " + " | ".join(classes) + " | all |"); o.append("|---|" + "---|" * (len(classes) + 1))
for kind in KINDS:
    o.append("| %s | " % kind + " | ".join(str(cnt[(kind, c)]) for c in classes) + " | %d |" % sum(cnt[(kind, c)] for c in classes))
o.append("| all | " + " | ".join(str(sum(cnt[(k, c)] for k in KINDS)) for c in classes) + " | %d |\n" % len(items))
nl, npr, npart, nrev = lean_badges.summary(LEAN)
o.append("Formalised in Lean: %d statements, %d of them completely and %d in part%s (column Lean below; `lean/lean-status.json`, `docs/lean-review.md`).\n" % (nl, npr, npart, (", %d not yet reviewed" % nrev) if nrev else ""))
nocheck = [v for v in sorted(add) if not add[v]["check"]]
both = [v for v in sorted(add) if add[v]["check"] and add[v]["notyet"]]
lean_items = [it for it in items.values() if it["lean"]]
o.append("Formalised in Lean (`lean/lean-status.json`): %d statements, %d of them proved as a whole, %d in part.\n" % (
    len(lean_items), sum(it["lean"]["status"] == "proved" for it in lean_items), sum(it["lean"]["status"] != "proved" for it in lean_items)))
o.append("Addenda: %d. With an independent check note: %d. Without: %s.%s\n" % (len(add), len(add) - len(nocheck), ", ".join("v%d" % v for v in nocheck) or "none",
         (" Carrying both a check note and a 'not yet checked' line: " + ", ".join("v%d" % v for v in both) + ".") if both else ""))
# 2 most used
o.append("## 2. The statements most others are declared to rest on\n")
o.append("Counted through the declared inputs, transitively. This is the order in which a reader who wants to check the foundations might start.\n")
dep = {k: closure(k, users) for k in items}
top = sorted(items, key=lambda k: (-len(dep[k]), k))[:30]
o.append("| statement | status | used by (transitively) | its own declared inputs |"); o.append("|---|---|---|---|")
for k in top:
    if not dep[k]: break
    o.append("| %s | %s | %d | %s |" % (nm(k), items[k]["shown"], len(dep[k]), cell(", ".join(nm(g) for g in items[k]["given"]) or "—")))
o.append("")
# 3 numbered theorems
o.append("## 3. The numbered theorems\n")
o.append("| statement | addendum | status | label in the header | declared inputs | later | Lean |"); o.append("|---|---|---|---|---|---|---|")
num = sorted((it for it in items.values() if it["kind"] == "Theorem" and it["name"].isdigit()), key=lambda it: (int(it["name"]), it["v"]))
seen = set()
for it in num:
    if it["name"] in seen: continue      # a numbered theorem restated in a later addendum: the first statement counts
    seen.add(it["name"]); o.append(row(it))
o.append("")
missing = [n for n in range(1, max(int(x) for x in seen) + 1) if str(n) not in seen]
if missing: o.append("Numbers without a bold header in any addendum: %s.\n" % ", ".join(str(n) for n in missing))
# 4 by addendum
o.append("## 4. All statements, by addendum\n")
for v in sorted(add):
    its = [it for it in items.values() if it["v"] == v]
    a = add[v]
    o.append("### v%d. %s\n" % (v, re.sub(r"^Mock theta search:\s*", "", a["title"])))
    o.append("Check: %s. In the consolidated documents: %s.\n" % (check_text(v), ", ".join(a["docs"]) or "no"))
    if not its: o.append("No statement headers.\n"); continue
    o.append("| statement | status | label in the header | declared inputs | later | Lean |"); o.append("|---|---|---|---|---|---|")
    order = {k: i for i, k in enumerate(KINDS)}
    def skey(it):
        m = re.match(r"([A-Za-z]*)(\d*)", it["name"]); return (order[it["kind"]], m.group(1), int(m.group(2)) if m.group(2) else -1, it["name"])
    for it in sorted(its, key=skey): o.append(row(it, with_v=False))
    o.append("")
text = "\n".join(o).rstrip() + "\n"
if "--check" in sys.argv:
    cur = open(OUT, encoding="utf-8").read() if os.path.exists(OUT) else ""
    print("docs/status-table-v1.md is " + ("up to date" if cur == text else "NOT up to date")); sys.exit(0 if cur == text else 1)
open(OUT, "w", encoding="utf-8").write(text)
print("%d characters; %d statements from %d addenda written to docs/status-table-v1.md" % (len(text), len(items), len(add)))
