# psi_star/v210

Script of `docs/addendum-v210.md`: the arc integral M\*(n) of the odd-even partitions at q = 1 replaced by the Bessel series.

- `borel.py` — 7 checks, about 35 seconds; numpy, mpmath, python-flint.
  - A: Lemma P238 (the remainder of log 1/(z; Q)_∞ as a Laplace integral) at three pairs (z, τ).
  - B: Lemma P242: g₁(τ)·(2πτ)^{1/2}e^{−τ/8}e^{−A₀/τ} against the integrals over the piece of the path of steepest descent, at six τ with |σ| up to 3; the differences are between 0.02 and 0.08 times e^{−σ₁·Re(1/τ)}.
  - C: the certified inequalities of Lemmas P240 and P241 (ball arithmetic of python-flint at grid points; the Lipschitz constants are proved in the addendum). C1: |f| > 0.27 on the boundary of the rectangle G and the winding number is 2. C2: |f| + π|u| > 0.26 on the box near u = 0. C3: the point u₁, and (|Φ| + Re Φ)/2 ≤ 0.2445 on the horizontal line from u₁.
  - D: the exponents in the proof of Theorem 221.
- `run_log.txt` — the complete output; ends with "all checks passed: True".
- `check_v210.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v210.txt`.
