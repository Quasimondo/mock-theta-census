# Scripts of addendum v40 (the scalar of the sign twist: the series σ and the scalar law)

Python 3; `sig.py` needs no external module, `f1_scalar.py` needs mpmath and the folder `../v39`. Run from inside this folder. `run_log.txt` is the output of `python3 sig.py` followed by `python3 f1_scalar.py` (under a second, then about 2 minutes at 20 digits).

- `sig.py [order]` (default 200): exact integer power series.
  - the identity A₁·A₃ + A₂·B₁ = 2;
  - σ = (A₃·u − r·B₁·v)/(r²;r²)∞ and its numerator μ;
  - the single-sum formula μ = Σ ε′ₙ r^{n(n+1)/2} Σ_{m≤n} (−r)^m/(r²;r²)_m, and the tail in μ = ϑ/(−r;r²)∞ − tail;
  - the Euler-product exponents of σ and μ;
  - μ times and divided by simple infinite products: number of zero coefficients and largest coefficient.
- `f1_scalar.py [digits]`: at three τ above the axis: the covector ℓ (ℓ·D₊ = 1, ℓ·E = ℓ, ℓ·M = ℓ′), E·D₋ = −D₋, w = ½(N + M·N′) + g·D₊, the scalar law g = g′ + n, n′ = −n, f = g − ½n against the f of v39, and the behaviour of g and n under τ → τ + 2.
