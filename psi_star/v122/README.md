# psi_star/v122

Scripts of `docs/addendum-v122.md`.

- `prove_v121_inequalities.py` — written by another model (ChatGPT), passed on by Mario Klingemann, unchanged. The certificate for the inequalities (I), (I′) of v121 §4: enclosures of g₁, g₂ at grid nodes with `mpmath.iv` (40 digits), bounds on the cells from D(u) ≤ −log(su) + su/2, an adaptive grid (steps 0.01 and 0.002 for (I), 0.005 and 0.001 for (I′)), the region outside the grids by estimates. Needs a long double with 64-bit mantissa.
- `run_log.txt` — its output (16 seconds): 0.81671763, 0.26495286, 1.51159922 against 0.82, 0.27, 1.6.
- `check_certificate.py` — my check with other code: the enclosures against the dilogarithm of mpmath and against quadrature, the elementary inequalities, the cell bounds against the function at random points of random cells, the certified bounds against the largest values on fine grids. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log_check.txt` — its output (five minutes).

A first version of the check compared quadrature up to the node as a floating point number (0.4 as a double) with the enclosure at the rational 2/5 and reported one value outside, by 2·10⁻¹⁷. The node must be passed as a rational.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v121/check_v121_127.py` (one script for v121–v127; 70 seconds; log `psi_star/v121/run_log_check_v121_127.txt`); see the note at the top of the addendum.
