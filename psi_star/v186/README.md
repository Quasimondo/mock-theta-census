# psi_star/v186

Script of `docs/addendum-v186.md`: the classical objects inside d437 and its three companions.

- `falsetheta.py` (10 seconds; python-flint, mpmath; reads `../../census2/cands2.json`, imports `../v184/partner.py`; writes nothing). Run: `python3 falsetheta.py > run_log.txt`.
  - Part 1 (power series to q^159): the false theta function Ψ and its character modulo 6; Lemma P182 for n ≤ 8; Theorem 192 for d437, d457, d477, d497; the coefficients of V₋₁ and its decomposition.
  - Part 2: the values at the roots of odd order against the formula of Observation M70 (four functions, N = 7, 15, 41, 99); the radial limits of Ψ and V₋₁ at e(−1/7) by direct summation.
  - Part 3: the sizes of the two limits at e(−1/N) up to N = 1605; the term of rate 0 of v185 against 4Ψ°V° for d437 and d457.
- `run_log.txt`: ends with `all checks passed: True` (14 checks).

Independent check (Claude Opus, 8 Dec 2026): `check_v186.py` (own code; log `run_log_check_v186.txt`); see the note at the top of the addendum.
