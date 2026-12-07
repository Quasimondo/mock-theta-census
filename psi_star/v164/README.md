# v164: Theorem 154 near q = −1

Script of `docs/addendum-v164.md` (Observation M42).

- `minus1.py` (5 seconds; log `run_log.txt`; python-flint, numpy): at q = −e^{−t}, t from 0.4 to 0.003, in real ball arithmetic: 𝔉_B(1, 0) from its double sum, σ from the formula of Andrews, Dyson and Hickerson, the product (q; q²)∞, the remainder of Theorem 154 from its definition, and the fifth-order f₀. It prints the identity of Theorem 154 as a check, the exponents, and the ratio 𝔉_B(1, 0)/f₀ with its extrapolation to t = 0.

Independent check (Claude Opus, 7 Dec 2026): one script for v163 and v164, `../v163/check_v163_164.py` (log `../v163/run_log_check_v163_164.txt`); see the note at the top of the addendum.
