# Open questions and gaps on the results map

This file lists open questions and gaps that belong to a labelled result. They are marked with a question mark on the [results map](results-v11.html). The marks are set by hand, here; the map only reads this file (`tools/results_graph.py`). The full list of open questions, including those that belong to no single result, is in the README under Open questions; that list stays the authority.

**Two kinds of mark.**
- **open question**: the result is proved as stated, but a stronger form, its extension to more cases, or a further term is open. The result itself is not in doubt.
- **gap**: the result rests on something that is not proved: an input quoted from memory, a step that was checked only numerically, a hypothesis that nobody has verified. A result with a gap should be read as conditional until the gap is closed.

A result that is labelled as verified, a derivation or a conjecture is already open by its status (its colour on the map); it gets a mark here only if there is something to say beyond that. An input quoted from a published source, with a reference, is not a gap.

**Format** (read by the tool; one entry per `###` heading):
- `results:` node ids of the results map, separated by `;`, or `none`.
- `status:` `open question` or `gap` (or `closed`, in the last section).
- `question:`, `known:`, `record:`, `marked:` free text.

## Open

### Is the constant of the volume rule bounded as z → 1?
- results: Theorem 15′
- status: open question
- question: that the constant C(z) of Theorem 15′ stays bounded as z → 1.
- known: measured |K| ≤ 1.6 (v27 §1).
- record: README, Open questions, "The volume rule", item (1).
- marked: Claude Opus, 4 Dec 2026, from the README.

### A lower bound for the sector of Theorem 13 (b)
- results: Theorem 13
- status: open question
- question: a lower bound ε(a) ≥ c·Vol(a) for the sector of Theorem 13 (b).
- known: measured about 26° per unit of volume for a ≤ 0.3, 7°–10° near a = 1 (v27 §2).
- record: README, Open questions, "The volume rule", item (2).
- marked: Claude Opus, 4 Dec 2026, from the README.

### The volume rule at odd X
- results: Theorem 14; Theorem 15
- status: open question
- question: the volume rule at the odd roots e^{2πi/X} for z ≠ −1. The exact formula of Theorem 14 is specific to even X; its odd analogue is the first step.
- known: the even roots are proved (Theorem 15).
- record: README, Open questions, "The volume rule", item (3), and "From exact formulas to asymptotic laws".
- marked: Claude Opus, 4 Dec 2026, from the README.

### The volume rule at the roots e^{2πih/k}, h ≠ 1
- results: Theorem 15
- status: open question
- question: the growth at the roots e^{2πih/k} with h ≠ 1.
- known: numerical only, to 10⁻²⁶ … 10⁻³⁶.
- record: README, Open questions, "The volume rule", item (4).
- marked: Claude Opus, 4 Dec 2026, from the README.

### The second term of the forward law
- results: Theorem 12
- status: open question
- question: the correction −2πi·s̄₁/X at the roots of unity as a theorem (the first correction of 𝓑₄, which the method of v19 gives but which is not written out).
- known: numerical: X·(ratio − 1) tends to 0.2015 − 1.5708i for ψ₁\* (v21, table).
- record: README, Open questions, "Smaller items", and Main results item 5; addendum v21, open item 3.
- marked: Claude Opus, 4 Dec 2026, from the README.

### Borel summability in other directions
- results: Theorem 5
- status: open question
- question: Borel summability in directions outside −120° … −80°, and the Stokes jump at arg t = −17.1°.
- known: the sector of Theorem 5.
- record: README, Open questions, "From exact formulas to asymptotic laws".
- marked: Claude Opus, 4 Dec 2026, from the README.

## Closed

Marks whose question was answered or whose gap was closed, with the place where it happened. None yet.
