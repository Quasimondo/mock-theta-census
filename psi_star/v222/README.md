# v222: the Borel transform at q = -1 on the disc of the radius 0.48

Script for `docs/addendum-v222.md`.

    python3 radius.py        # about 10 seconds; python-flint, mpmath, numpy (imports the engine of ../v214)

Parts:

- A (certified, ball arithmetic): Lemma P281. A1: |f| >= 0.482 on the boundary of G' = [-1.54, 0.75] x [-1.4, 1.2] (48 900 points of spacing 2e-4, Lipschitz constant 6) and the winding number 2. A2: pi |uhat| + |f(u)| >= 0.5 on the part of G' near the branch point.
- B (arithmetic): the bound |f'| <= 4.66 < 6 on G', as in the proof.
- C (numerical): |beta_j| 0.48^j / j! for j <= 60; the boundary values for other rectangles; the term of the cut of Theorem 231 of v218 with the new radius.

`run_log.txt` is the complete output (6 checks, "all checks passed: True").
- `check_v222.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v222.txt`.
