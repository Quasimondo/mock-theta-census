# psi_star/v53: scripts of `docs/addendum-v53.md`

The other side of χ₀, χ₁, F₀, F₁, f₀, f₁ (with v51, v52: of all ten fifth-order functions), and the Mordell term M as a period integral at 4x.

Requirements: Python 3, mpmath. Uses `../v38/other.py` (Faddeev's dilogarithm below the axis, the characters, the series of φ and ψ).

| script | what it does | run time |
|---|---|---|
| `x1_chi.py [a b c d e]` | (a) the S-law of h(w) = J₀g^{AB}(2w); (b) Lemma P6, M(x) = 2κJ₀Π(4x): above the axis with M from the q-series of ψ and φ, below with M from the kernel integrals; (c) the law of (χ₁, χ₀ − 2) from the q-series against the period integral of h; (d) below the axis, the unique solution of the continued law against −(3/2)(Θ_B, Θ_A)(2u); (e) f₁, f₀ below the axis through lines 1, 3 of Theorem 16 with the kernel integrals. 22 digits. | 3 min |

`run_log.txt` is the complete output of `python3 x1_chi.py`.

Numerical note: for a point below the axis the ray of the period integral is turned to three quarters of arg(−τ′), so that it passes to the right of the branch point and stays away from the real axis.

- `check_further_v53.py` (Claude Opus, 9 Dec 2026): further check, see the dated line under the check note of the addendum; output in `run_log_check_further_v53.txt`.
