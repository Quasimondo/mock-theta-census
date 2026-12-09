"""The Lean status of the results of the addenda, read from lean/lean-status.json (written by
lean/tools/lean_status.py from the tags [formalises: vN Kind Label (part)] in lean/MockTheta).

Used by status_table.py and assemble_blr.py, so that docs/status-table-v1.md and
docs/blr-components-theorems-v1.md show the same Lean status. Nothing is typed in by hand here.
"""
import json, os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..", "..")
JSON = os.path.join(ROOT, "lean", "lean-status.json")


def load():
    """(v, kind, label) -> the record of lean-status.json; {} if the file is missing."""
    if not os.path.exists(JSON):
        return {}
    data = json.load(open(JSON, encoding="utf-8"))
    return {(r["v"], r["kind"], r["label"]): r for r in data["results"]}


def _link(decl, text):
    # the documents are in docs/, the Lean files in lean/MockTheta/
    return "[%s](../%s#L%d)" % (text, decl["file"], decl["line"])


def cell(rec):
    """A short Markdown cell: 'proved' or 'partial: (a), (b)', linked to the Lean declaration."""
    if rec is None:
        return "—"
    decls = rec["decls"]
    whole = [d for d in decls if not d.get("part")]
    first = (whole or decls)[0]
    if rec["status"] == "proved":
        return _link(first, "proved")
    parts = ", ".join("(%s)" % p for p in rec.get("parts", {}))
    return _link(first, "partial") + (": " + parts if parts else "")


def files(rec):
    """The Lean files of a record, without repetition, as `File.lean`."""
    out = []
    for d in rec["decls"]:
        f = "`%s`" % os.path.basename(d["file"])
        if f not in out:
            out.append(f)
    return ", ".join(out)


EXPLAIN = ("\"Proved\" in the Lean column means that every part of the statement is covered by Lean "
           "declarations tagged with it, and that `#print axioms` shows only the standard axioms; "
           "\"partial\" lists the parts so covered. The Lean statement has its own scope (the ring, "
           "the hypotheses, what is not formalised), which the docstring of the declaration and "
           "`lean/PLAN.md` give: read it before quoting the status. The column is read from "
           "`lean/lean-status.json`; it was not checked by a mathematician either.")
