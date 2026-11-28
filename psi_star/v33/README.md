# Scripts of addendum v33 (the cocycle on all of Γ₀(2), the natural boundary, the Taylor series at 0)

Python 3 with mpmath and numpy. Run from inside this folder. `run_log.txt` is the output of `python3 g1_group.py` followed by `python3 f1_trivial.py` (about 15 minutes).

- `g1_group.py [a b c d e]`
  - a: Theorem 24 (i) for Im x > 0: Ω_g along the Euclid word (state integrals, double precision) against 𝐉⁻¹Λ_g⁻¹𝐉(g·), for six elements g and two points each.
  - b: Theorem 24 (ii): Ω_g at real points of the domain cx + d > 0 by the formula, and the series at x₀ + iε for ε = 0.04, 0.02, 0.01; a circle around −0.5 for g = (3 2; 4 3).
  - c: Lemma B: the trace of A(z)·A(zq)⋯A(zq^{k−1}) and the trace of the product of the dual-shift matrices at x = +h/k and at x = −h/k, each at two values of a.
  - d: Proposition T at a = 0.3 + 0.4i: the trivial series of F as truncated power series in x, the Taylor coefficients of Ω_γ at 0 from 48 points on |x| = 0.15, and the two identities at orders 0 to 5.
  - e: the left factors Λ: for the words E₂E₂ and E₂⁴ (E₂ = γT⁻¹) at 30 digits; the Euclid word against a word in T, γ, −1 for two elements.
- `f1_trivial.py [K]`: the coefficients c_k(z) of the trivial series as rational functions of z, exact; c_k(−1) against the perturbative series of ψ₁\* of v3.
- `words.py`: the Euclid word of g ∈ Γ₀(2), c > 0 (Lemma W), its points and the chain of linear forms.
- `cocy.py`: Ω_g and Λ_g along the word; for Im x > 0 and Re x < 0.1 the matrix 𝐒 is taken from the series of Theorem 20, otherwise from the integrals.
- `smat.py`: 𝐒, 𝐒ᶜ in double precision and the three formulas for Ω_γ (from v32).
- `frames.py`, `npint.py`, `lowint.py`, `fad.py`, `common.py`, `a1_formula.py`: from v30, unchanged.
