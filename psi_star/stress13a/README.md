# Stress test, round 13a (brief `docs/psi-star-stress-test-brief-v13a.md`)

Own code only. Nothing from `psi_star/v101`–`v108` (including the check scripts `check_v104_106.py`, `check_v108.py`) is imported or
read for numbers. All scripts here are new; nothing from earlier rounds is needed. Requirements: Python 3, python-flint, mpmath, sympy.
Random matrices use the fixed seed 20261205.

| script | what |
|---|---|
| `val13.py a` | exponents c of all terms (exact fractions); lattices, duals, levels; μ = [PSL₂(ℤ) : Γ(N)] by counting (N ≤ 8) and by the formula; the bound for N = 840; Jacobi symbols of the source check |
| `val13.py b [L]` | the twelve identities of Theorems 116, 117 exactly (fmpz_poly) to Q^{L−1}, L = 18600 and 40000; controls f(a) → f(a+2) |
| `val13.py c` | Theorem 112 and Corollary 8 with a_κ, b_κ, and M14 from them, exactly to Q²⁰⁰⁰ |
| `val13.py d [dps]` | (S): θ_{L+γ}(Aτ) = (cτ + d)θ_{L+γ}(τ) for random A ∈ Γ(840), controls Γ(420) ∖ Γ(840), Γ₀(840) ∖ Γ(840); 40 and 60 digits |
| `col13.py a` | Theorems 111, 114: the coefficient of each u_{−κ}, κ ≤ 40, in the rule of v101, exactly to Q⁴⁰⁰; control: the other ℓ |
| `col13.py b, c, d` | Lemma P83 to Q³⁰⁰⁰; Lemmas P87, P88 (N, κ ≤ 200, j < 100); Theorem 118 to Q³⁰⁰⁰; Theorem 115 to Q²⁰⁰⁰ |
| `m16.py a, b` | Theorem 119 (Observation M16) at six points from the definition of m; controls; the transformation formulas of η and ϑ_a |
| `run_all.sh` | runs everything into `logs/` and writes `run_log.txt` |
