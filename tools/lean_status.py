#!/usr/bin/env python3
"""Generates lean/lean-status.json: which results of the addenda are formalised in Lean, and whether Lean accepts the proofs.

  python3 lean/tools/lean_status.py            builds the Lean project, checks the axioms, writes the file
  python3 lean/tools/lean_status.py --check    exits 1 if the file is not up to date (also builds and checks)

Run from the repository root. Needs elan (`lake` on PATH or in ~/.elan/bin).

How a result is marked. A Lean declaration that formalises a result carries a tag on its own line in its docstring:

  [formalises: v42 Theorem 32]          the whole statement
  [formalises: v42 Theorem 32 (a)]      one part of it

"vN" is the addendum that states the result; kind and label are as in the bold header there. A declaration may carry
several tags. Nothing else is read: the status comes from Lean, not from the tag. For every tagged declaration the
script runs `#print axioms`; it is "proved" if Lean reports only the standard axioms (propext, Classical.choice,
Quot.sound), "sorry" if the proof depends on `sorry` anywhere underneath, and "other axioms" otherwise.

Per result, `status` is
  "proved"   a declaration tagged with the whole statement is proved;
  "proved"   or: every part that the statement in the addendum lists, (a), (b), ... or (i), (ii), ...,
             has a proved declaration tagged with exactly that part (`parts_stated` lists them; a tag
             with a qualified part such as "b, for ν" does not count as the whole part);
  "partial"  only parts are tagged, and at least one of them is proved (`parts` says which);
  "stated"   tagged declarations exist, but none is proved (statements with `sorry`).

A formal proof can be narrower or broader than the statement in the addendum (e.g. formal power series in place of
complex |q| < 1). `scope` gives the first paragraph of the docstring of each declaration, and the Lean file says more.

`id` is the id of the result in docs/results-graph.json (tools/results_graph.py): "Kind Label", or "Kind Label (vN)"
where a label is declared in more than one addendum. It is resolved from that file if it exists, else built the same way.
"""
import json, os, re, subprocess, sys, glob, shutil

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
LEAN = os.path.join(ROOT, "lean")
OUT = os.path.join(LEAN, "lean-status.json")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TAG = re.compile(r"\[formalises:\s*v(\d+)\s+(Theorem|Lemma|Proposition|Corollary|Observation|Conjecture)\s+([^\s\]()]+)\s*(?:\(((?:[^()\n]|\([^()\n]*\))+)\))?\s*\]")
TAG_START = re.compile(r"\[formalises:")
DOC_DECL = re.compile(r"/--(.*?)-/\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([^\s(:{\[]+)", re.S)

def lake():
    exe = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
    if not os.path.exists(exe): sys.exit("lake not found: install elan")
    return exe

def namespaces(text):
    """(position, namespace) for every `namespace`/`end` line, to qualify declaration names."""
    marks, stack = [], []
    for m in re.finditer(r"^(namespace|end)\s+([A-Za-z0-9_.']+)\s*$", text, re.M):
        if m.group(1) == "namespace": stack.append(m.group(2))
        elif stack and stack[-1] == m.group(2): stack.pop()
        marks.append((m.start(), ".".join(stack)))
    return marks

def ns_at(marks, pos):
    cur = ""
    for p, ns in marks:
        if p > pos: break
        cur = ns
    return cur

def collect():
    decls = []
    for path in sorted(glob.glob(os.path.join(LEAN, "MockTheta", "**", "*.lean"), recursive=True)):
        text = open(path, encoding="utf-8").read(); marks = namespaces(text)
        for m in DOC_DECL.finditer(text):
            doc, name = m.group(1), m.group(3)
            tags = TAG.findall(doc)
            if len(tags) != len(TAG_START.findall(doc)):
                line = text.count("\n", 0, m.start(2)) + 1
                sys.exit(f"{os.path.relpath(path, ROOT)}:{line}: a [formalises: ...] tag does not parse"
                         " (part names may nest parentheses one level deep)")
            if not tags: continue
            ns = ns_at(marks, m.start())
            full = f"{ns}.{name}" if ns else name
            scope = re.split(r"\n\s*\n", doc.strip())[0]
            scope = re.sub(r"\s+", " ", scope).strip()
            decls.append(dict(name=full, file=os.path.relpath(path, ROOT), line=text.count("\n", 0, m.start(2)) + 1,
                              scope=scope, tags=[dict(v=int(v), kind=k, label=l, part=(pt or None)) for v, k, l, pt in tags]))
    return decls

def axioms(decls):
    if not decls: return {}
    lk = lake()
    r = subprocess.run([lk, "build"], cwd=LEAN, capture_output=True, text=True)
    if r.returncode != 0: sys.exit("lake build failed:\n" + r.stdout[-3000:] + r.stderr[-3000:])
    probe = os.path.join(LEAN, ".lake", "lean_status_probe.lean")
    with open(probe, "w", encoding="utf-8") as f:
        f.write("import MockTheta\n" + "".join(f"#print axioms {d['name']}\n" for d in decls))
    r = subprocess.run([lk, "env", "lean", probe], cwd=LEAN, capture_output=True, text=True)
    out = r.stdout + r.stderr
    res = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        res[m.group(1)] = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        res[m.group(1)] = []
    missing = [d["name"] for d in decls if d["name"] not in res]
    if missing: sys.exit("no axiom report for " + ", ".join(missing) + ":\n" + out[-3000:])
    return res

def verdict(ax):
    if "sorryAx" in ax: return "sorry"
    return "proved" if set(ax) <= STANDARD else "other axioms"

KINDS = "Theorem|Lemma|Proposition|Corollary|Observation|Conjecture"
PART_MARK = re.compile(r"(?:^|\n|\*\*|[.;:])[ \t]*(?:[-*][ \t]+)?\(([a-h]|[ivx]+)\)\s")
STATEMENT_END = re.compile(r"^\s*(\*Proof|\*\*(" + KINDS + r")\s|---|#)")

def stated_parts(v, kind, label):
    """The top-level parts (a), (b), ... (else (i), (ii), ...) of the statement in docs/addendum-vN.md, in order:
    markers at the start of a line, right after the bold header, or after '.', ';' or ':'; the statement ends
    at '*Proof', the next result, '---' or a heading. None if the addendum or the header is not found."""
    path = os.path.join(ROOT, "docs", f"addendum-v{v}.md")
    if not os.path.exists(path): return None
    lines = open(path, encoding="utf-8").read().split("\n")
    hdr = re.compile(r"^\s*\*\*" + re.escape(kind) + r"\s+" + re.escape(label) + r"(?=[\s.:(*])")
    start = next((i for i, l in enumerate(lines) if hdr.match(l)), None)
    if start is None: return None
    block = [lines[start]]
    for l in lines[start + 1:]:
        if STATEMENT_END.match(l): break
        block.append(l)
    found = PART_MARK.findall("\n".join(block))
    letters = [f for f in found if re.fullmatch("[a-h]", f)]
    parts = letters or [f for f in found if re.fullmatch("[ivx]+", f)]
    return list(dict.fromkeys(parts))

def viewer_ids():
    path = os.path.join(ROOT, "docs", "results-graph.json")
    try: nodes = json.load(open(path, encoding="utf-8"))["nodes"]
    except (OSError, ValueError, KeyError): return None
    idx = {}
    for n in nodes:
        for v in [n["v"]] + n.get("also", []): idx.setdefault((n["kind"], n["label"], v), n["id"])
    return idx

def primary_v(rid, items):
    """The addendum of the graph node `rid`: its own `v`, read from results-graph.json."""
    path = os.path.join(ROOT, "docs", "results-graph.json")
    try:
        for n in json.load(open(path, encoding="utf-8"))["nodes"]:
            if n["id"] == rid: return n["v"]
    except (OSError, ValueError, KeyError): pass
    return min(i["v"] for i in items)

def main():
    decls = collect(); ax = axioms(decls); ids = viewer_ids()
    results = {}
    for d in decls:
        d["axioms"] = ax[d["name"]]; d["status"] = verdict(d["axioms"])
        for t in d["tags"]:
            key = (t["v"], t["kind"], t["label"])
            r = results.setdefault(key, dict(v=t["v"], kind=t["kind"], label=t["label"], whole=[], parts={}, decls=[]))
            entry = dict(name=d["name"], part=t["part"], status=d["status"], file=d["file"], line=d["line"], scope=d["scope"])
            if d["status"] != "proved": entry["axioms"] = d["axioms"]
            r["decls"].append(entry)
            if t["part"] is None: r["whole"].append(d["status"])
            else: r["parts"][t["part"]] = "proved" if d["status"] == "proved" or r["parts"].get(t["part"]) == "proved" else d["status"]
    out = []
    for key in sorted(results):
        r = results[key]
        stated = None
        if "proved" in r["whole"]: st = "proved"
        elif "proved" in r["parts"].values():
            stated = stated_parts(r["v"], r["kind"], r["label"])
            st = "proved" if stated and all(r["parts"].get(x) == "proved" for x in stated) else "partial"
        else: st = "stated"
        rid = ids.get((r["kind"], r["label"], r["v"])) if ids is not None else None
        if rid is None: rid = f"{r['kind']} {r['label']}"; unresolved = True
        else: unresolved = False
        item = dict(id=rid, v=r["v"], kind=r["kind"], label=r["label"], status=st, parts=dict(sorted(r["parts"].items())), decls=r["decls"])
        if stated: item["parts_stated"] = stated
        if unresolved: item["id_unresolved"] = True
        out.append(item)
    # A graph node can list later addenda under "also" (the same label restated); if two
    # tagged results then share the node's id, keep it for the node's own addendum and give
    # the others "Kind Label (vN)", as for labels declared in more than one addendum.
    by_id = {}
    for item in out: by_id.setdefault(item["id"], []).append(item)
    for rid, items in by_id.items():
        if len(items) > 1:
            for item in items:
                if item["v"] != primary_v(rid, items):
                    item["id"] = f"{item['kind']} {item['label']} (v{item['v']})"
    toolchain = open(os.path.join(LEAN, "lean-toolchain")).read().strip()
    doc = dict(about="Results of the addenda formalised in Lean; generated by lean/tools/lean_status.py from the tags "
                     "[formalises: vN Kind Label (part)] in lean/MockTheta, with the status checked by #print axioms. Do not edit.",
               toolchain=toolchain, standard_axioms=sorted(STANDARD), results=out)
    text = json.dumps(doc, ensure_ascii=False, indent=1) + "\n"
    if "--check" in sys.argv:
        cur = open(OUT, encoding="utf-8").read() if os.path.exists(OUT) else ""
        if cur != text: print("lean/lean-status.json is out of date: run python3 lean/tools/lean_status.py"); sys.exit(1)
        print("lean/lean-status.json is up to date"); return
    open(OUT, "w", encoding="utf-8").write(text)
    from collections import Counter
    print(len(out), "results,", len(decls), "tagged declarations:", dict(Counter(r["status"] for r in out)))
    for r in out:
        if r.get("id_unresolved"): print("  not in docs/results-graph.json:", r["id"], "(v%d)" % r["v"])

if __name__ == "__main__":
    main()
