# Stress test 26d: the old ψ* chapter (readings of Theorems 64, 77 (a); v98 Corollary 5; v128 Lemma P104)

Brief: `docs/psi-star-stress-test-brief-v26d.md`. Report: `docs/psi-star-stress-test-v26d.md`.
Own code: nothing from `psi_star/v73` … `v130`, `stress13*` … `stress16*`, `stress24e`. `p2_v128.py` and `laurent.py`
are my own code of round 26b (`psi_star/stress26b`, not on the forbidden list), copied and extended.

| file | what |
|---|---|
| `p1_thm64.py` | v73 Theorem 64: every step that does not need the state integrals (Lemma W, the matrices of Step 2, Step 3, Step 4, the exponents of Steps 1, 2, 5), at three x below the axis |
| `p1_thm77.py` | v79 Theorem 77 (a) step by step (theta identities, the formal equation, the Borel transform, the operator 𝓛, the functional equation, the poles); `b`: Theorem 77 (b) at two new directions |
| `p1_cor5.py` | v98 Corollary 5 (a) exactly (k ≤ 10) and (b) with the L-values as lattice sums over the two cones (k = 1 … 5) |
| `p2_v128.py` | v128 Lemma P104 for j, m ≤ 40 |

`run_all.sh` reruns everything; `run_log.txt` was assembled from the individual runs.
