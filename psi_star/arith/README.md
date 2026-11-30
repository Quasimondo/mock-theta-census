# Arithmetic of the z-family (`docs/related-arithmetic.md`)

Claude Opus, 29 Nov 2026. Needs `mpmath`, `sympy`, `cypari2` (`pip install cypari2`). `run_log.txt` is the output.

| script | what it does | time |
|---|---|---|
| `bloch.py` | fields ℚ(W), W² + W = 1/z, for z of order 1, 2, 3, 4, 6; Bloch–Wigner volumes; ζ_F(2)·√|d|/π^{2(r₁+r₂)}/regulator, rational | 5 s |
| `admissible.py` | Kontsevich–Soibelman admissibility (GSWZ Def. 1.7) of 𝔉 as a series in z; controls A = (3) and random polynomials | 3 min |
| `habiro_q1.py ../v13/phi_exact.json 80` | the q → 1 series Φ of ψ₁\*, ψ₀\* re-expanded in q − 1: primes in the denominators | 10 s |
| `habiro_control.py` | the same for control sums Σ(−1)ⁿq^{e(n)}/(−q;q)ₙ (numerical) | 1 min |
| `congruences.py 6000 120` | scan a(Mn + r) = 0 mod ℓᵏ (M ≤ 120, ℓ ≤ 13) for OE, ψ₀, ψ₁, φ₀, φ₁, the sign twists, f₀, f₁; control p(n); output `congruences_log.txt` | 4 s |
| `mod4.py 30000 200` | the mod-4 pattern for ψ₀, ψ₁, f₀, f₁ and the twists, all primes 7 ≤ p < 200; output `mod4_log.txt` | 1 min |
| `outside.py` | the odd-even series G(z; ·), v₁, P, R at \|q\| > 1 against their values at 1/q (Bringmann–Folsom–Rhoades question); output `outside_log.txt` | 1 min |
