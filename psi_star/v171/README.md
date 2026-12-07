# v171: the class of d1151 at the roots of unity of even order

Script of `docs/addendum-v171.md`.

- `d1151_class.py` (1 minute; log `run_log.txt`; python-flint, mpmath; reads `../../census2/cands2.json` and `../../census2/results/stage{A,B,C}.jsonl`, writes nothing).
  - Part 1: the constants Ξ_{d,e}(ζ): the closed form at ζ = −1, the ratios 1, −1/2, 1/2, 0, −1/4, 1/4, the smallest moduli at the roots of even order N ≤ 20, the zeros.
  - Part 2: Theorem 165 at ζ = −1 (t = 0.01, 0.005, 0.0025), ζ = i and e(1/6) (t = 0.002, 0.001, 0.0005): the six functions divided by E₂ against the constants; the bound of Lemma P165 (a); d1243/d1151 at q = −1.
  - Part 3: the census ids and exponents.

Independent check (Claude Opus, 7 Dec 2026): `check_v171.py` (own code; one minute; log `run_log_check_v171.txt`); see the note at the top of the addendum.
