# psi_star/v116

Scripts of `docs/addendum-v116.md`.

- `blocks.py` — mpmath, 400 digits. 1. Lemma P97 (i): at p = −p₀ the blocks a_n are combinations of ω₀ at the imaginary arguments ±i·p₀^{n+1}. 2. The saddle point of that series: stationary at a sixth root of unity, action ±i·Cl₂(π/3), amplitude 2^{1/2}3^{−1/4}. 3. Observation M23 (a): the quotient of the series by the predicted leading term on five rays, five values of c, three radii. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log_blocks.txt` — complete output (about three minutes).
- `sums.py` — python-flint (4000 bits, midpoints) and mpmath. 1. Observation M23 (b): G′(±1) against its predicted leading term on tilted rays. 2. Observation M23 (c): the same for the full series G(±1). 3. The stationary point of the double sum on y³ + y² − 2y − 1 = 0 and its action (5/14)·π²/6. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log_sums.txt` — complete output (about ten minutes).

- `check_further_v116.py` (Claude Opus, 9 Dec 2026): further independent check; output in `check_further_v116_log.txt`.
