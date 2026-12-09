# Source of `docs/psi-star-theorems-v1.md`

- `overview.md`: the hand-written part (title, status, §0: results, map of the proof, what is quoted, where a referee should look first, concordance).
- `assemble.py`: appends to it the proofs from `docs/addendum-v2.md`, `-v3`, `-v4`, `-v12`, `-v14` … `-v17`, `-v19` … `-v21`, in logical order, text unchanged; inherited headings are demoted and prefixed with their source ("[v12 §4.1] …").

To change the consolidated document, edit `overview.md` or the addenda and run `python3 psi_star/theorems/assemble.py`; do not edit the file in `docs/` by hand. `python3 psi_star/theorems/assemble.py --check` tells whether the file in `docs/` is current.

# Source of `docs/blr-components-theorems-v1.md`

- `overview_blr.md`: the hand-written part (title, status, §0: the results in one notation, the chain of dependencies, where a referee should look first, what is open, concordance).
- `assemble_blr.py`: appends to it the proofs from `docs/addendum-v101.md` (§1), `-v103` (§1) and `-v104` … `-v122`, `-v125`, `-v128` and `-v131` … `-v158`, in logical order, text unchanged, in eight parts.

Edit `overview_blr.md` or the addenda and run `python3 psi_star/theorems/assemble_blr.py`; `--check` tells whether the file in `docs/` is current. A new result on this topic needs a line in §0.2 and §0.8 of the overview as well as a block in the script.

# Source of `docs/census2-classes-theorems-v1.md`

- `overview_classes.md`: the hand-written part (title, status, §0: the results in one notation, the 24 functions at a glance, what is used from outside, where a reader should look first, what is open, concordance).
- `assemble_classes.py`: appends to it the proofs from `docs/addendum-v159.md` … `-v163`, `-v165` … `-v172` and `-v175`, in logical order, text unchanged, in nine parts.

Edit `overview_classes.md` or the addenda and run `python3 psi_star/theorems/assemble_classes.py`; `--check` tells whether the file in `docs/` is current. A new result on this topic needs a line in §0.2 and §0.6 of the overview as well as a block in the script.

# The Lean badges

- `lean_badges.py`: reads `lean/lean-status.json` (written by the Lean instance with `lean/tools/lean_status.py`) and the verdicts of `docs/lean-review.md`, and decides nothing itself. `status_table.py` uses it for the Lean column of `docs/status-table-v1.md`; `assemble.py`, `assemble_blr.py`, `assemble_zfamily.py` and `assemble_classes.py` use it for the section "Formalised in Lean" after the overview. A badge says "proved" or "in part (parts)", repeats a "given …" proviso of the review, says "not yet reviewed" where there is no review entry, and links the Lean declaration and the review.
- Run all five scripts again after a Lean commit that changes the tags and after a change of `docs/lean-review.md`; their `--check` reports the documents as out of date until then.
