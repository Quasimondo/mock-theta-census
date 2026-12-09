# psi_star/v69: script of `docs/addendum-v69.md`

The law of (φ₀, φ₁) on the theta group (Theorem 28 of v36): all solutions of its shape (Theorem 57) and the one of slowest growth (Theorem 58).

Requirements: Python 3, mpmath.

| script | what it does | run time |
|---|---|---|
| `pair_law.py` | 30 digits: the Rogers–Ramanujan S-law and Wronskian; the homogeneous law for v⁽⁰⁾, v⁽¹⁾, u, Z·ũ at three τ; the determinant formula; the leading coefficients at τ = 9i; the coordinates of u and ũ at the cusp 1 at three w (Lemma P30); the bound of Theorem 58 (a) at four ϱ; the homogeneous law for three combinations E₁(Z)u + E₂(Z)Zũ; a reference value of the remainder N(τ) of Theorem 28. | 1 s |

`run_log.txt` is the complete output.

- `check_further_v67_69.py` (Claude Opus, 9 Dec 2026): further check of Lemmas P26, P27 (v67), Corollary J (v68), Lemmas P29 (b), P30 (v69); output in `run_log_check_further_v67_69.txt`.
