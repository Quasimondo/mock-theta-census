# Stress test round 16d (own code)

Brief: `docs/psi-star-stress-test-brief-v16d.md`. Report: `docs/psi-star-stress-test-v16d.md`.
Nothing from `psi_star/v12`, `v30`, `v35`, `v51`, `v52`, `v72` … `v74`, `v79`, `v83`, `v129`, `v130` is imported or copied.
Reused own code: round 6 (`stress6/core6.py`: ĝ, g^{AB}, the period integrals, P_quad, Lemma P3, E_vert), round 6b
(`stress6b/thm3738.py`: my Theorem 38), round 10 (`stress10/thm33.py`: N by route T), round 14a (`core14a.py`: Φ_b),
round 15e (`w74.py`: W), round 16a (`k1.py`, `t91.py`, `t93.py`, copied).

| script | what |
|---|---|
| `thm33d.py re im dps dps2` | Theorem 33: N (route T, Theorem 38) at two precisions against P (P_quad and Lemma P3) |
| `p5d.py re im dps pieces…` | Lemma P5 (ii): M by Theorem 38 with c₀ = 0 (two precisions) against 2κc₀𝒮[E − Y](−1/x); Y with 1 − λ = s²; control: the first sheet |
| `trig.py` | 𝔱 on the radius: 𝔱(−e^{−ε}) against (√2/(5^{1/4}ϕ))e^{−π²/(20ε)}, W·𝔱 against 2/√5, ε = 0.1 … 0.003125, with the rate |
| `b1.py` | (B1) of v12 at two new points above the axis, with the functional equation behind it |
| `p50.py` | Lemma P50 of v83 at two new x: 𝒦[n_P] = κ₀n_Q with κ₀ = (P;P²)∞/(2x(−Q;Q)∞) |

`run_all.sh` runs everything; `run_log.txt` is the concatenated output.
