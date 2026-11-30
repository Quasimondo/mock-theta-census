# Stress test, round 5: addendum v48 (𝒪 at every root of unity, the sum over roots of unity, the dual terms)

Brief: `docs/psi-star-stress-test-brief-v5.md`. Report: `docs/psi-star-stress-test-v5.md`.

All code is new. Nothing from `psi_star/v48/` produces a number under test. `roots.py` is not imported. v48's `layers.pkl` is
read in one place only, `rounding.py`, for the comparison the brief allows (its 34 terms at N ≤ 30, which my fits do not
reach), and there it is first compared coefficient by coefficient with my own fits. `propk.py` uses my own round-4 quadrature
(`psi_star/stress4/core4.py`).

| file | block | what |
|---|---|---|
| `core5.py` | – | direct summation of 𝒪(q) (and of the partial sums over m ≡ r mod L) with the precision set iteratively from the measured loss (log₁₀ of the largest term over the sum); growth fits; interpolation at Chebyshev nodes on rays (`rayfit`) |
| `extra.py` | P1 | odd N (and q = 1): the difference between the direct sum and the optimally truncated primary series near the imaginary axis; its exponent by local logarithmic derivatives, and its coefficient |
| `sel_rule.py` | P1 | (a) growth scan with a free exponent, 38 classes of roots (N ≤ 12, 14, 16, 18, 20), 11 rays up to arg w = ±1.5; (b) the partial sums by residue for N = 4, 8, 12, 16 (54 sums), both sides; (c) the same expansion on every ray (coefficients fitted on each ray against arg w = 1.2); (d) the small-B cases again at smaller \|w\| |
| `dual.py` | P2, P5 | the dual factor in the w-plane at N = 2, 4, 6, 8: on rays arg w = ±1.555 … ±1.5655 the dual nome is far larger than the truncation error of the primary series; d₁ … d₉ by least squares against v48's pattern 𝒪(ζ̄·e^{−4π²/(N²w)}); a scan of the direction |
| `borelpade.py` | P2 | the test as the brief poses it: Borel–Padé resummation at real w ∈ [0.3, 2], lateral sums, the dependence on the Padé order and on the side of the contour |
| `propk.py` | P2 | Proposition K with the state integrals by quadrature at 11 x (\|p\| up to 0.84, Re x down to −3.5, \|q\| up to 0.78); the determinant; the real-q form |
| `closed.py` | P4 | closed forms at N = 3, 4, 6 (degree 60, 200 digits, two fits); leading constants for every class of N even ≤ 22 and N = 30 (zeros?); the elementary symmetric functions of (√5/2)\|c₀\|² for N odd ≤ 21 |
| `count.py` | P3 | own layers (N ≤ 12, dual terms at N = 2, 4) and exact OE(n); remainder/term − 1 in the order of the rates at n = 2000 … 12 001; writes `own_layers.pkl` |
| `rounding.py` | P3 | v48's 34 terms (from `layers.pkl`) against exact OE(n) at 431 values of n ≤ 6001 (all n in 1000 … 1100, 300 random n with seed 5, a grid), and at n = 40 000, 40 001; first a coefficient-by-coefficient comparison of `layers.pkl` with `own_layers.pkl` |
| `borel.py` | P5 | Stokes constants at q = 1, −1, i from own coefficients (two fits each; only agreed coefficients used) |

Run: `bash run_all.sh` (the order is in the script). `rounding.py` needs `psi_star/v48/layers.pkl`, from
`python3 n1_counts.py 6001 30` in `psi_star/v48` (about 20 minutes; the file is not in the repository). `extra.py` is the
block behind finding F1 (the odd-N exponential near the imaginary axis). `run_log.txt` is the concatenation of the `out_*.txt` files.

Numerical notes (three of my own errors, caught here and fixed, are worth knowing):
- **The loss must be measured at sufficient precision.** A first version of `O_direct` measured log₁₀(max term/|sum|) at
  30 extra digits; where the true loss is larger the sum at that precision is noise, the loss is underestimated, and the
  partial sums by residue showed a spurious floor at 10⁻⁷⁵. The loss is now measured iteratively until the precision
  exceeds it.
- **Exponents at the working precision.** Cl₂ computed once at 15 digits and then used at 60 or 200 digits puts an error
  of 10⁻¹⁶/|w| into e^{E/w}; in `dual.py` this showed as a residual 2·10⁻⁸·|p| that looked like a w-dependent dual
  coefficient. Every exponent is now evaluated inside the working precision.
- **Claimed values at the working precision**, likewise (closed forms built at 15 digits cap every comparison at 10⁻¹⁶).
