# psi_star/v185

Script of `docs/addendum-v185.md`: the open questions of v184.

- `onefunction.py` (1.5 minutes; python-flint, mpmath; reads `../../census2/cands2.json`, imports `../v184/partner.py`; writes nothing). Run: `python3 onefunction.py > run_log.txt`.
  - Part 1: Lemma P179 for all 48 saddles of the 12 classes (the indices, the exponent and the constant of the mirrored saddle).
  - Part 2: Lemma P180: the sum over the negative quadrant against the terminating partner sum, 147 cases; one formula for both parities of p.
  - Part 3: Observation M67: the partner series of d3711 in the disc at q = ηe^{−t} for η = 1, e(1/3), e(1/5), e(2/5) (odd order, t down to 0.000625) and η = −1, i, e(1/6) (even order); d4201 at η = 1.
  - Part 4: Observation M68: the partner at e(−1/N), N up to 641: rate and power.
  - Part 5: Observation M69: the term of d437 of rate 0 and power N^{3/2}; the exponent iπ/3; the same for d457 and for d681; Lemma P181 as power series to q^100.
- `run_log.txt`: ends with `all checks passed: True` (22 checks).

Independent check (Claude Opus, 8 Dec 2026): `check_v185.py` (own code; log `run_log_check_v185.txt`); see the note at the top of the addendum.
