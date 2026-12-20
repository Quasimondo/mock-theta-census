# Irrationality exponents: the full paper (for Hexagon)

**Published on Hexagon on 20 Dec 2026 as hexagon:2612.04450v1: https://hexagonmath.org/2612.04450v1** (submitted by Mario
on 19 Dec 2026 through the web form; CC BY 4.0). Do not submit it again; a correction goes in as a new version.

The full paper with proofs on the results of addenda v239, v240, v243: Euler's product, the seven third-order
mock theta functions, σ\*, Ψ₃, W₂ and L at q = ±1/b. 36 pages.

| file | what it is |
|---|---|
| `main.pdf` | the paper, compiled here for reading |
| `main.tex` | the TeX source, **generated** by `tools/paper_irrationality.py`: do not edit it by hand |
| `front.md`, `back.md` | the hand-written parts: introduction; computations, remarks, the statement on AI tools, references |
| `hexagon-submission.zip` | what is uploaded: `main.tex` and `anc/` (the programs of `psi_star/v239`, `v240`, `v243` and their logs) |
| `hexagon-metadata.json` | the fields of the submission form, with the author's declarations (set by Mario, 19 Dec 2026) |

Sections 2 to 5 are the proof sections of the three addenda (each found by its first words, up to the next `## ` heading) and converted mechanically:
the labels are renumbered (Lemma P320 → Lemma 2.1, …; the table `LABELS` in the script), references to the
repository are removed (table `EDITS`), and displays that are too wide are broken automatically. A correction
of a proof is made in the addendum and the paper is rebuilt:

    python3 tools/paper_irrationality.py

The conversion was proofread by Claude Opus on 19 Dec 2026 (brief in `docs/psi-star-handoff.md`, "BRIEF FOR OPUS"); the findings, the changes made after them and the second reading are in `proofread.md`. To submit: either the web form (upload the ZIP, copy the fields from the JSON file), or
`tools/hexagon_submit.py` (works up to the preview since 20 Dec 2026; it stops before the commit). The short announcement of the same results is
`docs/draft-irrationality-exponents-v1.md`.
