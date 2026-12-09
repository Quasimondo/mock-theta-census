# psi_star/v54: scripts of `docs/addendum-v54.md`

The principle of v53 at order 3 (Ramanujan's f and ω), where the outside of the disc is also known from a q-series; and the two different outsides of χ₀, χ₁ at order 5.

Requirements: Python 3, mpmath. No other script of the repository is used.

| script | what it does | run time |
|---|---|---|
| `t1_third.py [a b c d e]` | (a) the S-law of the theta vector h₃; (b) the third-order law (W3) from the q-series of f, ω against the period integral, four τ; (c) below the axis, the unique solution of the continued law against (2Q^{1/24}ψ(Q), …), three τ; (d) exact power series to q¹⁵⁰: f⋆ = f, and f⋆(1/q) = 2ψ(q); (e) exact power series to q¹⁵⁰: χ₀(1/q) = 2 − A(q), χ₁(1/q) = −q·B(q). 22 digits in (a)–(c). | 3 min |

`run_log.txt` is the complete output of `python3 t1_third.py`.

- `check_further_v54.py` (Claude Opus, 9 Dec 2026): further check, see the dated line under the check note of the addendum; output in `run_log_check_further_v54.txt`.
