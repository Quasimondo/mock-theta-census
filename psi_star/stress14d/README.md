# Stress test, round 14d (brief `docs/psi-star-stress-test-brief-v14d.md`)

Own code only; nothing from `psi_star/v12`, `v30`, `v51`, `v52`, `v72` … `v74`, `v79`, `v83`, `v129`, `v130`. Requirements: Python 3, mpmath. No random sampling. `./run_all.sh` writes `run_log.txt` (about 30 s).

| script | what |
|---|---|
| `p106.py` | Lemma P106 (v130): M₂, M₄, M₆; the remainder r_N(u, ε) of the Euler–Maclaurin expansion of log(−Pe^u; P²)∞ against its bound, N = 2, 4, 6, ε = 0.5, 0.1, 0.02, on a grid of 460 points u ∈ [−80, 80] plus 0, ±10⁻³, ±200 |
