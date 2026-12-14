# psi_star/v80: script of `docs/addendum-v80.md`

The other side defined by the integrals at all lattice points z = −qᵏ against F° = ½(f_{Q^{1/2}} + f_{−Q^{1/2}}) of v79.

Requirements: Python 3, mpmath; imports `psi_star/v72/cusp1.py` and `psi_star/v55/k1_below.py`.

| script | what it does | run time |
|---|---|---|
| `lattice_points.py` | x = 0.3 − 0.6i and −0.4 − 0.7i, k = −3 … 4: c_aJ(a/b) − c_aI((a−1)/b)G₁(−P) + c_aP⁻¹I(a/b)G₂(−P) at a = ½ + kx (J, I by Theorem 37, 22 digits; G the canonical solution of the pair) against −(−1)ᵏQ^{k(k+1)/2}Ψ̂_k/(2(−Q;Q)∞) (from the definitions, 260 digits). | 16 s |

`run_log.txt` is the complete output.
- `check_v80.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v80.txt`. Uses `../v88/check_lib_v88.py`.
