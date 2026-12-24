# Stress test round 24e

Brief: `docs/psi-star-stress-test-brief-v24e.md`. Report: `docs/psi-star-stress-test-v24e.md`.

Own code only, written from the texts of v102, v118, v120, v121, v123, v124, v126 and v127. Nothing is imported from `psi_star/v94` … `v141`, `psi_star/v209` or an earlier stress round. mpmath only (30–40 digits); no random numbers.

| script | block | time |
|---|---|---|
| `p1_audit.py` | the constants changed by the audits v123, v124, v126, v127, both the corrected values and the old ones; Theorem 124 numerically from the double sum G(ε) on the ray arg x = arctan ½ | ~1 min |
| `p1_readings.py` | small checks made while reading Theorems 122, 123 and Lemma P102 (ii): concavity of g, the constants of Step 6 of Theorem 123, the combined bound on L″ | seconds |
| `p1_thm110.py` | v102 Theorem 110: (a) the integral against u_j from Lemma P80 at two radii, and the residues; (b) the two displayed identities; (c) for k = 2, ℓ = 1, 2, the kernel integral against the multiple sum R_{2,ℓ} of v101 | ~25 min |

`./run_all.sh` runs all three and writes `run_log.txt`.
