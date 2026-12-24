# Stress test 26b: the Bringmann–Lovejoy–Rolen block (v101–v103, v128, v251, v271)

Brief: `docs/psi-star-stress-test-brief-v26b.md`. Report: `docs/psi-star-stress-test-v26b.md`.
Own code throughout: nothing from `psi_star/v94` … `v141`, `v154`, `v251`, `v271` (including their check scripts) and
nothing from `psi_star/stress25b` or any earlier stress folder.

| file | what |
|---|---|
| `laurent.py` | Laurent polynomials in q over ℤ (fmpz_poly with a valuation), (q^s; q^s)_n, Gaussian binomials |
| `p1_thm278.py` | v251 Theorem 278 for F₁, F₃, F₂, F₄, k ≤ 4 (M ≤ 6) and k = 5 (M ≤ 4), with the truncated lattice values 2u^{(L)}_{−κ} (v154 Corollary 29) and 2V^{(L)}_{−κ} built from their definitions; Theorems 276 (1), 277 (1) on the way; controls with the wrong factor 2 |
| `p1_v271.py` | v271 Lemma P366 ((1.3) of BLR against a direct count of Gordon-type partitions), Lemma P367, Corollary 138 |
| `p1_v271b.py` | v271 Observations M112 (Bressoud paths), M113 (paths in a strip; X of v143) and Lemma P368 |
| `p1_M11.py` | Observations M11 (k = 2, 3) and M13 (k = 4, 5): the rule of v101 against the negative cone sums; M12 exactly in ℤ. Arguments: N for k = 2, 3; N for k = 4, 5; number of primes; `noM12` |
| `p1_M14.py` | Observation M14 (k = 2), the split A\*, B\* against the theta series of modulus 35 |
| `p2_v128.py` | v128 Lemma P104 (closed forms of φ_α, ψ_m) against their definitions, j, m ≤ 30 |

The M11/M13 computations are modulo primes near 2⁶²: the coefficients exceed 64 bits. They use a working precision of N plus
the largest negative Q-shift of a term, because a factor Q^{−d} times a series known to Q^{N′} is known only to Q^{N′−d}.
`run_all.sh` reruns everything (about 2 hours on two cores, most of it `p1_M11.py`). `run_log.txt` was assembled from the
individual runs with the arguments listed there.
