# psi_star/v72: script of `docs/addendum-v72.md`

The sign twist at the cusp 1: the law of ψ₁\*, ψ₀\* continued below the real axis, with the solution G of the pair (u, v) at R = −P; the closed form of the result (Observation S3), the two frames (Observation E), the scalar laws and the freedom (Theorem 63).

Requirements: Python 3, mpmath. The script imports the class `Below` of `psi_star/v55/k1_below.py` (which uses `psi_star/v38/other.py`) and, for part g, `BelowY` of `psi_star/v56/y1_below.py`.

| script | what it does | run time |
|---|---|---|
| `cusp1.py [a b c d e f g h]` | 22 digits. (a) Ψ(x + 1) = Ψ(x). (b) the Fourier coefficients of Ψ against the exact power series of X·U₊ + Y·U₋ to Q¹⁶. (c) Observations S3 and E and the scalar laws at three x. (d) the law of 𝔪 at the cusp (Proposition L) at three τ. (e) Theorem 63 (b). (f) ½κ₊s^h(−P) = σ^h(Q). (g) the cocycle ℳ(x+1) − ℳ(x)M(σ) on the two directions. (h) W(−e^{−ε}) against its leading term, 40 digits. | 12 min |

`run_log.txt` is the complete output of `python3 cusp1.py`.
