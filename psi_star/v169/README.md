# v169: the monodromy of the fifth-order recurrence at roots of even order; the fourth class without saddle volume

Script of `docs/addendum-v169.md`.

- `schur_c.py` (30 seconds; log `run_log.txt`; python-flint, mpmath; reads `../../census2/cands2.json` and `../../census2/results/stageA.jsonl`, writes nothing).
  - Part 1: the monodromy matrix in exact arithmetic in ℚ(ζ_N)(√5) for all 173 primitive roots of even order N ≤ 40: determinant, trace, the modulus of Λ₂/Λ₀, the reversal relation, the triangular shape for 5 | N; the eigenvector and the phases in floats.
  - Part 2: the class (1, 1, 2; (−q)_m, 1/(−q)_n) as power series below q¹²⁰, against the census coefficients of d262, d290, d319, d349, d379, d407.
  - Part 3: Corollary 36: the six functions divided by E at ζ = −1, i, e(1/6) against the constants (Φ(e) by its recurrence downwards).
  - Part 4: Theorem 163: q = e^{−t}: the bounds for the terms of ψ_d, 𝔉_C/ψ_d against 2φ/√5, the census exponent 1/240.

Independent check (Claude Opus, 7 Dec 2026): `check_v169.py` (own code; 41 seconds; log `run_log_check_v169.txt`), including the comparison with Schur's theorem; see the note at the top of the addendum.
