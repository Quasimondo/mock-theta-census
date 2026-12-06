# Stress test, round 15e (brief `docs/psi-star-stress-test-brief-v15e.md`)

Own code only; nothing from `psi_star/v12`, `v30`, `v51`, `v52`, `v72` … `v74`, `v79`, `v83`, `v129`, `v130`. Requirements: Python 3, mpmath. Seed 1503. `./run_all.sh` writes `run_log.txt` (about 15 minutes).

| script | what |
|---|---|
| `t129.py` | a: Φ_b by its product formula on both sides of the axis against Faddeev's integral, six random points; b: the functional equation; c: the residues of the kernel integrand at y_k = ib(k + ½), k = −4 … 4, by small circles and by Lemma P105, at six x (two near the axis from above, two from below, two with \|x\| > 3; 60 digits); d: the growth of Proposition Q (iv) |
| `w74.py` | Theorem 69 (b) of v74: W(−e^{−ε}) from its definition (v71), residues r_K(ε) against b₁ … b₅, ε = 0.2 … 0.0125 |
