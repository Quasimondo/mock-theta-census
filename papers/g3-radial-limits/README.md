# Radial limits of the universal mock theta function g₃ at every root of unity

**Submitted to Hexagon on 20 Dec 2026 as hexagon:2612.05061v1** (by Mario; CC BY 4.0), under review; it becomes public at
https://hexagonmath.org/2612.05061v1 after approval. Do not submit it again; a correction goes in as a new version.
Proofread by Claude Opus on 20 Dec 2026 in two rounds (`proofread.md`); 22 pages. A full paper from addenda v238 and v242 (Gemini Neon):
the four finite expressions for g₃ at a root of unity are one rational function G_m (Theorem 250), the conjecture of
Jang and Löbrich in corrected form (Corollary 102), the radial limits for ‖α‖ < 1/6 (Theorem 251) and at the
boundary ‖α‖ = 1/6 (Theorem 260, with the Fermat-curve product formula, Lemma P326), and from v253 the identification of Lemma P326 (a) as a limiting case of the star–square relation of Kashaev–Mangazeev–Stroganov (Remark 8.2, in `back.md`). 20 pages.

| file | what it is |
|---|---|
| `front.md`, `back.md` | introduction; computations, remarks, AI statement, references: **hand-written, edit these** |
| `preamble.tex` | LaTeX preamble with title and abstract: hand-written |
| `main.tex`, `main.pdf` | **generated** by `python3 tools/paper_g3.py` (from the repository root); do not edit |
| `hexagon-submission.zip` | generated: `main.tex` and, under `anc/`, the programs of `psi_star/v238`, `psi_star/v242` with their logs |
| `hexagon-metadata.json` | the fields of the submission form; the author's declarations as always: authorship mixed, understanding some, the four confirmations |

Sections 2 to 7 are the proof sections of the two addenda, taken over by the script: labels and equation numbers
renamed (Lemma P317 = 2.1, P318 = 3.1, Theorem 250 = 3.2, Corollary 102 = 4.1, P319 = 5.1, Theorem 251 = 5.2,
Corollary 103 = 5.3, P326 = 6.1, P327 = 7.1, Theorem 260 = 7.2, Corollary 104 = 7.3; (1.1) → (2.1), (2.1) → (3.1),
(3.n) → (4.n), (4.n) → (5.n) of v238; (1.n) → (6.n) of v242), the paragraphs on the programs dropped, the references
to arXiv numbers turned into citations, and the displays of v238 (indented plain text with Unicode symbols there)
converted to TeX by rule (`display_tex` in the script; two of them, (5.1) and (5.4), by hand). `python3
tools/paper_g3.py --list` shows what the script finds left over in each segment.

Known weak points are listed in `docs/psi-star-handoff.md` (section on this paper).
