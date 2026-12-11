# psi_star/v188

Scripts of `docs/addendum-v188.md`: the growth of the coefficients for d3711.

- `fastphi.py` (a few seconds; python-flint; imports `../v184/partner.py`): the limit value of a census function at e(h/N) by one discrete Fourier transform of length N, in ball arithmetic. Run alone, it checks the transform against the direct double sum of v184 (three functions, four roots).
- `data.py` (2.5 minutes; python-flint): the 242 values of d3711 at e(−1/N), N = 1200, 1201, 1230, 1231, …, 4800, 4801, with 200 digits; writes `values_d3711_large.json`; log `data_log.txt`.
- `growth.py` (about 2.5 minutes; python-flint, mpmath, numpy; reads `values_d3711_large.json` and `../../census2/cands2.json`; writes nothing). Run: `python3 growth.py > run_log.txt`.
  - Part 1: both power series (leading term, edge term) by one linear fit of the 242 values, twice (70 + 56 and 70 + 32 coefficients); the constants against v184.
  - Part 2: Observation M75: the leading series against the saddles of volume 0 (quotient test, amplitude 2G_σ, the candidates that are not seen).
  - Part 3: Observation M76: the edge series against the leading series (constant −1).
  - Part 4: Observation M77: the terms of rate 0 at N = 90, …, 230 against the four closed forms (two golden saddles, the saddles of volume 0, the real root of the Weeks cubic); the relation with the constant C of v182.
- `run_log.txt`: ends with `all checks passed: True` (16 checks).
- `values_d3711_large.json`: the output of `data.py` (106 kB).

Independent check (Claude Opus, 8 Dec 2026): `check_v188.py` (own code; log `run_log_check_v188.txt`); see the note at the top of the addendum.

Stress test round 22 (Gemini Neon (high), 11 Dec 2026): `stress_v22_neon.py` (standalone script covering all 68 results across `v176`–`v188`, 785.2 s; log `run_log_stress_v22_neon.txt`; report `docs/psi-star-stress-test-v22_neon.md`).
