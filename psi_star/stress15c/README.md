# Stress test, round 15c (brief `docs/psi-star-stress-test-brief-v15c.md`)

Own code only; nothing from `psi_star/v104`, `v125`, `v131` … `v142`. Reused: my rounds 13d, 14c modules (Laurent polynomials, K, J, K°, J°, the sequences of Theorems 131–134, truncated series). Requirements: Python 3, python-flint, mpmath. Seed 1501 for the random arguments. `./run_all.sh` writes `run_log.txt` (about 1 minute).

| script | what |
|---|---|
| `t142.py a` | Lemma P114 (a)–(f) for L ≤ 30, r, s ∈ −8 … 12 (6836 values), exactly |
| `t142.py b` | Theorem 137 (a), (b), (d) for m, n ≤ 20, exactly, from the sequences of Theorems 131–134; controls |
| `t142.py c` | the Durfee rectangle identity (d = −6 … 6) and Lemma P115 (144 pairs r, s ∈ −3 … 8) to Q²⁵⁰ |
| `t142.py d` | the Macdonald identity of type C_n in the determinant form (n = 1 … 4, five random arguments); the general statement det(Q^{−ρℓ}N^{(k)}(ρ, 2ℓ)) for k = 1 … 7 at two Q; control |
| `t142.py e` | Corollary 18 for i, m ≤ 12 from the double sums |
| `t125.py` | Theorem 125: ζ_ℓ against the products of M26 (b) to Q²⁰⁰; the coefficients of u_{−κ} in rule(F₁(3, ℓ)) and rule(F₃(3, ℓ)) from v101 against h_κ, h′_κ, to Q³⁰⁰, ℓ = 1, 2, 3 |
| `p108.py` | Lemma P108 (the six sums of v135) exactly for a = −6 … 6 to Q²⁰⁰ |
