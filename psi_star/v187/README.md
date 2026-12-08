# psi_star/v187

Script of `docs/addendum-v187.md`: the values of d437, d457, d477, d497 at every root of unity as sums over the negative indices of the single sum of v186, and the terms of rate 0.

- `roots.py` (about one minute; python-flint, mpmath; reads `../../census2/cands2.json`, imports `../v184/partner.py`; writes nothing). Run: `python3 roots.py > run_log.txt`.
  - Part 1: Lemma P183 (the sequences a_m and V_e^{(m)} at negative indices; their periods at roots of odd order; the product (−ζ; ζ)_{M−1} at even order).
  - Part 2: Theorem 193 against the exact values at 96 roots of odd order (N = 1, …, 99), in three forms; the finite analogue of Lemma P182.
  - Part 3: Theorem 194 against the exact values at 84 roots of even order (N = 2, …, 100); Δ_{−e} = −Δ_e; the size of Δ against φ.
  - Part 4: Observation M72: Δ at e(−1/N) up to N = 6402; the radial limit of the false theta function at seven roots of even order.
  - Part 5: Observation M73: the power series of the leading term (26 coefficients fitted at N = 1001, …, 3501, 120 digits), and the terms of rate 0 at N = 97, …, 239 (odd) and 96, …, 238 (even), separated by their frequencies in N modulo 48.
  - Part 6: Observation M74: the growth of the coefficients against the two terms of rate 0.
- `run_log.txt`: ends with `all checks passed: True` (33 checks).

Independent check (Claude Opus, 8 Dec 2026): `check_v187.py` (own code; log `run_log_check_v187.txt`); see the note at the top of the addendum.
