# Stress test, round 15d (brief `docs/psi-star-stress-test-brief-v15d.md`)

Own code only; nothing from `psi_star/v101` … `v108`, `v128`. Reused: my rounds 13d (Laurent polynomials), 14b (the lattice sums with Lemma P79's weights, H_n of BLR (1.1)). Requirements: Python 3, python-flint, sympy, numpy, mpmath. Seed 1502.

| script | what |
|---|---|
| `m15.py a [NA NB ks]` | Observation M15: rule(A_α), rule(B_α) (my own implementation of the rule of v101 with the factors φ_α, ψ_m, which are solved from their definitions) against ±𝒩⁻ ± the Laurent polynomials; 2u_j from Theorem 94 (b) and the three-term recurrence. Run: k = 2, 3 to Q³⁰⁰ and k = 4 to Q¹⁰⁰ (`m15.py a 300 100`, about 45 min), and k = 2 to Q⁶⁰⁰ (`m15.py a 600 10 2`); control: the cone of β − 2 |
| `m15.py b` | Theorem 113 (i), (ii) and Corollary 9: A_α, B_α from their definitions against the Hecke double sums and against ∓𝒩⁺ ∓ the Laurent polynomials, k = 2, 3, all α, to q³⁰⁰ |
| `bp31.py` | Lemma 3.1 of Bringmann–Lovejoy–Rolen (both Bailey pairs), 234 exact identities, k = 2, 3, 4, n ≤ 12 |
| `t110.py` | Kronecker's identity at six random points; Theorem 110 (a): the contour integral against the double sums, and the residues |
| `run_log.txt` | the complete output of the runs above |
