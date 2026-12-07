# psi_star/v182

Script of `docs/addendum-v182.md`: the class of d1152 and the mirror of an alternating variable.

- `mirror.py` (2 minutes; python-flint, numpy; reads `../../census2/cands2.json`; writes nothing). Run: `python3 mirror.py > run_log.txt` (one run at a time).
  - Part 1 (Lemma P176): the six functions of the class of d1152 as series to q^420; the relations (a) to (d).
  - Part 2 (Observation M58): searches for relations with polynomial coefficients (ranks modulo 2^31 - 1); the expansion of d1152 at q = 1.
  - Part 3 (Corollary 48, Observation M59 (a)): the mirror of every variable with 1/(-q) and the coefficient 3; the 144 pairs in the census, all at q = -e^{-t}.
  - Part 4 (Observation M59 (b), (c)): pairs at -1, i, e(1/6) and e(1/3); one variable.
- `run_log.txt`: the complete output; ends with `all checks passed: True`.

Independent check (Claude Opus, 8 Dec 2026): `check_v182.py` (own code; log `run_log_check_v182.txt`); see the note at the top of the addendum.
