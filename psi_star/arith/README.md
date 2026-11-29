# Arithmetic of the z-family (`docs/related-arithmetic.md`)

Claude Opus, 29 Nov 2026. Needs `mpmath`, `sympy`, `cypari2` (`pip install cypari2`). `run_log.txt` is the output.

| script | what it does | time |
|---|---|---|
| `bloch.py` | fields ℚ(W), W² + W = 1/z, for z of order 1, 2, 3, 4, 6; Bloch–Wigner volumes; ζ_F(2)·√|d|/π^{2(r₁+r₂)}/regulator, rational | 5 s |
| `admissible.py` | Kontsevich–Soibelman admissibility (GSWZ Def. 1.7) of 𝔉 as a series in z; controls A = (3) and random polynomials | 3 min |
| `habiro_q1.py ../v13/phi_exact.json 80` | the q → 1 series Φ of ψ₁\*, ψ₀\* re-expanded in q − 1: primes in the denominators | 10 s |
| `habiro_control.py` | the same for control sums Σ(−1)ⁿq^{e(n)}/(−q;q)ₙ (numerical) | 1 min |
