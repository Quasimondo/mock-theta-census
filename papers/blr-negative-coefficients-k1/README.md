# The negative coefficients of two q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen (k = 1)

**Submitted to Hexagon on 20 Dec 2026 as hexagon:2612.04997v1** (by Mario; CC BY 4.0), under review; it becomes public at
https://hexagonmath.org/2612.04997v1 after approval. Do not submit it again; a correction goes in as a new version.

A full paper with proofs: q-hypergeometric expressions for the negative coefficients of
the Maass forms of F₁(1, 1; q) and F₃(1, 1; q) (Theorem 103 / Theorem 213 of the repository), proved by formal
power series alone. 17 pages.

| file | what it is |
|---|---|
| `main.tex` | the TeX source, **written by hand** (not generated): edit it directly |
| `main.pdf` | compiled here for reading |
| `anc/` | `verify_paper.py` (20 checks from the definitions, 5 seconds, no packages) with its log; `v149_proof.py`, `v149_check.py`, `v201_first.py` with their logs (copies from `psi_star/v149`, `psi_star/v201`) |
| `hexagon-submission.zip` | what is uploaded: `main.tex` and `anc/` |
| `hexagon-metadata.json` | the fields of the submission form; the author's declarations are set as for the first paper (Mario, 20 Dec 2026) |

The proofs are those of addenda v148 (Lemma P123), v149 (Lemmas P126–P130, Theorem 144), v195 (Lemma P207),
v200 (Lemmas P214, P215) and v201 (Lemmas P216–P218, Theorems 212, 213), rewritten in LaTeX and in one
notation (A_j, Ω for A′_j, Ω′; g_∞, h_∞ for the limits G, H; M_i for G_i; φ, ψ for φ_L, ψ_L). Written out
anew: the proof of Lemma 3.1 (iii) (in v195 it is "as in Lemma P204"), Lemma 3.2 (the single sums with the
Rogers–Szegő polynomials), Remark 9.1. The concordance of labels is in Section 10 of the paper.

After a change of `main.tex`: compile twice with pdflatex, copy the PDF here, and rebuild the ZIP
(`main.tex` and every file of `anc/`, with `main.tex` at the top level).

Added after the proofreading (20 Dec, evening): Theorem 1.6 (radial limits) with Lemma 8.1 and its proof at the end of Section 8, Remark 9.4 rewritten, checks 19 and 20; this part was proofread in a second round (same file). Proofread by Claude Opus on 20 Dec 2026 (brief in `docs/psi-star-handoff.md`, "BRIEF FOR OPUS"): findings and the one change (Remark 9.4, question (4) removed) in `proofread.md`.
