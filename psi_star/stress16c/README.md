# Stress test round 16c (own code)

Brief: `docs/psi-star-stress-test-brief-v16c.md`. Report: `docs/psi-star-stress-test-v16c.md`.
Nothing from `psi_star/v101` … `v108`, `v125`, `v128`, `v131` … `v142` is imported or copied. Reused own code:
`stress15d/m15.py` (chains of the rule, φ_α, ψ_m, 2u_j, negative cone sums, round 15d's rule as the reference),
`stress13d/lp.py`, `stress13d/t133.py` (the sequences of Theorems 131 (b), 132 (b)), `stress14b/cor6.py`.

| script | what | time |
|---|---|---|
| `m15b.py check` | the regrouped rule against round 15d's rule_series at Q⁶⁰ (k = 2, 3 all components; k = 4, ℓ = 1) | 8 min (the old rule) |
| `m15b.py k3` | Observation M15, k = 3, all 24 identities to Q⁶⁰⁰ | 5 min |
| `m15b.py k4` | Observation M15, k = 4, all 40 identities to Q²⁰⁰ | 1 min |
| `m15b.py k4big`, `k5` | beyond the brief: k = 4 to Q⁴⁰⁰ (40), k = 5 to Q¹⁵⁰ (60) | 3.5 min, 1.3 min |
| `m15b.py ctrl` | control: k = 3, ℓ = 1, α = 5, B with the cone of β − 2 | 1 min |
| `p2.py` | Theorem 129 to Q⁵⁰⁰; Lemma P82 (κ ≤ 100); Theorem 130 to Q³⁰⁰ with controls; v142 §6 to Q²⁰⁰ with a control | 1 min |
| `p3.py` | one new test each for Theorems 112, 114, 115, 118 and Lemma P88 | 10 s |

The speed-up of M15: the terms of the rule are summed over the chains and j into S_κ (the coefficient of u_{−κ} without the
factor φ_α or ψ_m) once per (k, ℓ, family), with [c; j] built row by row by Pascal's rule and truncated; the monomials of φ_α,
ψ_m then only shift indices. Same sum as round 15d, other order; checked against it at Q⁶⁰.

`run_all.sh` runs everything; `run_log.txt` is the concatenated output.
