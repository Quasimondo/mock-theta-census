# Scripts of addendum v44 (the number of odd-even partitions: second term of the main term, oscillating parity term)

Python 3 with mpmath. Run from inside this folder. `run_log.txt` is the output of `python3 o1_coeffs.py` followed by `python3 r1_roots.py` (a few seconds in total).

- `o1_coeffs.py`: OE(n) exactly (integers) up to n = 6100.
  - a: OE(n) against Jang's leading term, the first Bessel term, and the two-term main term M(n); the ratio W(n)/M(n).
  - b: T(n) = Σ_j (−1)^j C(24, j) OE(n + j) against (−1)ⁿ Σ_j C(24, j) W(n + j) with one and two terms of W, n = 200 … 6000; the same differences of M.
- `r1_roots.py`: ε·log|𝒪(ζ e^{−ε})| at ε = 1/32, 1/64, 1/128 for roots of unity ζ of order 1 … 12, 80 digits.

Changed on 4 Dec 2026: `o1_coeffs.py` uses κ = 17√3/216, the closed form of v45, in place of the value extrapolated in v43 (which was wrong in the fifth digit), and `run_log.txt` is regenerated. Part b changes in the two-term prediction from the sixth digit on; nothing else changes. `check_v44.py` and its log, by the second instance, are from before this change.
