# psi_star/v86

Numerical checks for `docs/addendum-v86.md`: the member y = q of the family on the other side for general z (the divergent theta series summed by Appell–Lerch sums in a direction), the three distinguished solutions and how the modular group permutes them, the law of the member through the integrals above and below the axis, radial limits at general z, and the point z = 1.

Requires: Python 3 with mpmath. Part 3 uses `psi_star/v35` (the kernel and state integrals above the axis by quadrature); part 4 uses `psi_star/v55/k1_below.py`, `psi_star/v56/y1_below.py` and `psi_star/v38` (the integrals below the axis, Theorems 37, 38). The two groups have modules of the same name, so part 3 runs in a process of its own (`law_q.py up`).

| file | content | time |
|---|---|---|
| `law_q.py` | (1) Theorem 87: the three properties of m, parts (a), (b), (c), the equation of Ĝ_d at general z, the lattice values. (2) Observation M5: x → x + 1 on the three solutions. (3) The law above the axis at three points (20 digits; five-point difference quotient in c₀). (4) Observation M4: the law below the axis, 1 → 1, 2 → 3, 3 → 2, with controls, at ten points. (5) Observation M6: Q → 1 at four z (360 digits). (6) The size of 𝒢(±1; q) on circles. | 7 min |
| `law_q.py long` | additionally Q → −1 at two z for the three solutions (500 digits) | 20 min more |
| `run_log.txt` | complete output of the short run | |
| `run_log_long.txt` | the session run for Q → −1 (same class `Side`; the direction sets were C₂, C₁ and one further symmetric mean) | |
- `check_v86.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v86.txt`. Uses `../v88/check_lib_v88.py`.
