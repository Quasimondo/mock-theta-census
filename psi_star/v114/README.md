# psi_star/v114

Script of `docs/addendum-v114.md`.

- `second.py` — python-flint, exact power series in p = Q^{1/2} to p²⁰⁰. 1. The second solution ℱ̃ of the recurrence of v113 (a power series in 1/y) satisfies the recurrence. 2. Its values −(1 − p)ν(p), −(1 − p)(φ(p) − 1). 3. Lemma P95: ℱ − ℱ̃ is a theta quotient, at y = ±1, ±1/p; the identities for ν(p) + ν(−p) and φ(p) + 2ψ(p). 4. G(ε) = α·ℋ(ε) + β·ℋ(ε/p) + G′(ε). 5. Coefficients of the new remainders G′(±1). The last line is `all hold` or `FAILURE`.
- `run_log.txt` — complete output (about a minute).
- `tried.py` — the two negative attempts of the later remark at the top of the addendum: the coefficients of G′(±1) modulo 2 and 7497 eta products (none sparse); a linear search in 220 series built from the products of v113 and the seven third order mock theta functions (G′(±1) not in the span; positive control found).
- `run_log_tried.txt` — complete output (seconds).
- `screen.py` — item 4 of the later remark: G′(±1) times about 19,000 eta products, looking for bounded coefficients (none); the multiplier (p²; p²)³/((p; p)(p⁴; p⁴)) removes almost all of the growth.
- `run_log_screen.txt` — complete output (half a minute).
