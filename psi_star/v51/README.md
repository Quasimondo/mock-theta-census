# psi_star/v51: scripts of `docs/addendum-v51.md`

The kernel integrals N(τ) of the pair (φ₀, φ₁) (Theorem 28, v36; continued below the real axis in v38) are the period integral of a weight-3/2 theta pair ĝ = (g₁, −g₇). This makes Observation F1 of v38 a theorem and identifies the shadow of (φ₀, φ₁).

Requirements: Python 3, mpmath, sympy. Uses `../v38/other.py` (kernel integrals `Nvec`, the characters, the false theta series).

| script | what it does | run time |
|---|---|---|
| `s1_shadow.py [a b c d]` | The statements, tested as wholes (22 digits): (a) the S-law of ĝ; (b) N from the kernel integrals against the period integral at ten (τ, ray) pairs in both half-planes; (c) above the axis, from the series of φ₀, φ₁ alone: Φ̃ − R transforms like a modular form; (d) below the axis: the false theta pair is the Eichler integral of ĝ, and its period function is 2P. | 2.5 min |
| `s2_proof.py [z f s l]` | The steps of the proof of Theorem 33, each on its own (25 digits): (z) Lemma P2 (Mordell integral = period integral of a unary theta series), five (σ, c); (f) the three finite identities (F0), (FA), (FB), exactly in ℚ(e^{2πi/240}); (s) the two halves of the Mordell form of N against the two pieces of the contour 0 → −1 → i∞; (l) Corollary C. | 2 min |

`run_log.txt` is the complete output of `python3 s1_shadow.py` and `python3 s2_proof.py`.

Numerical notes.
- The n = 1 term of ĝ decays only like e^{−π·Im z/120}, so the integrals run to Im z = 20000.
- Near the cusps the theta series are evaluated through their transformation laws (0: the S-law; −1: the shift and then Poisson summation with the finite Fourier transform of the twisted coefficients).
- For Im τ < 0 the ray of the period integral must pass to the right of −τ; the script turns the ray and uses the principal root of s + τ/ray.

- `check_further_v51.py` (Claude Opus, 9 Dec 2026): further independent check; output in `check_further_v51_log.txt`.
