# Stress test, round 4: addenda v34–v45 (Parts 10–13)

Brief: `docs/psi-star-stress-test-brief-v4.md`. Report: `docs/psi-star-stress-test-v4.md`.

All code here is new. Nothing is imported from `psi_star/v*/` or from the `check_*.py` scripts. `core4.py` imports
`psi_star/stress3/core3.py` (round 3, own code) for a few helpers: fractional powers, the factor c(x), the H series, C_T.

| file | block | what |
|---|---|---|
| `core4.py` | – | lines off the origin (heights h(s) = Im(s·e^{iδ}), admissible windows, the choice of line, the cone test for Σ(x)); the trapezoid rule on such lines with Φ_b by products (at b, or at 1/b below the axis, kernel kept in b), automatic guard digits; the series 𝔉(z, y; q) and its tails (also k < 0); the points P = (a, c₀, x) and S, Tⁿ; the frame 𝐉(P), 𝐒_y(P) (strip k chosen automatically, with the tᵢ continuation), R, K, Δ_y, W, 𝐀_lat, ρ, S̃ |
| `y_block.py` | Y′ | v35 §1: the sector against an exhaustive line search (angles up to 10⁻¹⁵ from both ends); the height identity; Lemma L (ii); Theorem Y′ for k = 0 approaching the sector from outside; the tails k = 1, 2, 3, −1, −2; Proposition M at the poles y = q^{m+1} |
| `s_block.py` | 26/27 | v34 Theorem 26 (S-law), the T-law, S², (ST)³ exactly (sympy), S² on the frames, the lattice-shift lemma; v35 Theorem 27 at y = −q, Re x < 0, inside the sector, near the poles (also at 35 digits), the exponent identity (sympy), δ_y and 1/k |
| `t28.py` | 28 | v36 Theorem 28: N from the series, from kernel integrals J(·; −1) and from Mordell integrals; the period relation; D₁𝒮D𝒮D₁ = e^{−πi/4}𝒮 exactly in ℚ(ζ₂₄₀) |
| `w2_block.py` | W2/29 | v37 Lemma W2 exactly (C ≤ 300); Theorem 29 (i) along long words, near the axis at 30 digits; Ω_ĝ = Ω_γ·M; det Ω_ĝ at x = −¼ (decay and winding number) |
| `c30_block.py` | C/30 | v37 Lemma C on both half-planes; Theorem 30 (i) on products whose words are not concatenations; the matrix Y below the axis and the hypotheses of Lemma U |
| `x_block.py` | X | v38 Proposition X (c·c′ = ±1, no homogeneous solution below); the false theta pair below the axis with my own continuation of N (Φ_b = Φ_{1/b}, not v38's unitarity route); ψ₀, ψ₁; the level-60 sine matrix and the 128 sign patterns |
| `h_block.py` | H | v39–v41: the law and E on both half-planes; Proposition H; D₊, V(R), Proposition S (iii); Theorem 31 exactly (Gaussian integers to r⁶⁰⁰); Proposition G′; power-series solutions below the axis |
| `p2.py` | P2 | v42 Theorem 32 exactly as series in (q^{1/4}, ζ, y) (formal in ζ and y, so also \|y\| > 1), with a negative control; (R), (T), (B) at 30 digits; Dixit–Kumar (arXiv:2411.06412): (1.1) = (R), their Theorem 1.1 for s ≤ 5, (1.4) and (1.7) exactly; the classical points and the half identities exactly to t⁶⁰⁰; v35 §2 (U(1/r) = φ₀, rU(r) = φ₁ exactly; the frame law at κ = 0; the (φ₀, φ₁) law; continuity of W across the positive axis); v40 σ exactly to r⁴⁰⁰⁰, Euler exponents, growth constants, 2401 eta quotients |
| `p3.py` | P3 | v43 Proposition J (k = −1 … 3, generic x and q = e^{−ε}); v45 coefficients by polynomial interpolation at Chebyshev nodes (not Euler–Maclaurin), exact identification, field pattern, Borel singularities; OE(n) exactly to 11 999, OE − M = (−1)ⁿW, the remainder and the contributions of q = ±i and q = e^{±2πi/3}; radial and off-radius growth at roots of unity |
| `run_all.sh`, `merge_log.py` | | run everything (two streams), collect `run_log.txt` |

Fixed seeds: `random.seed` in every script that samples.

Numerical notes.

- **Fractional powers** are always exponentials: q^α = e^{2πixα}, p^α = e^{−πiα/x}. One instance of the brief's warning happened here: in P3 (a), `p**(n²/2 + …)` with a principal power gave a wrong sign for even k and odd n, and with it an apparent failure of Proposition J by 0.2–1.0 at x = ±0.7 + 0.3i. With p^α = e^{−πiα/x} it holds to 10⁻²⁶.
- **Lines near the sector boundary** are extremely thin windows in δ (they sit at the ends of the angle interval). The line search therefore includes angles 10⁻² … 10⁻¹⁵ from both ends. Very close to the boundary (normal distance ≲ 0.03) the admissible line is so flat that the quadrature needs more than 1.5·10⁵ nodes; such points are reported as `RuntimeError` (a limit of the method).
- **Below the axis** Φ_b is the product at 1/b (Φ_b = Φ_{1/b}), with the kernel kept in b.
- **Cancellation** in G(i; e^{−ε}) and in O(ζe^{−ε}) is handled by setting the working precision to π²/(20ε·ln 10) + 40 digits or more (820 digits for the fits of G(i) at ε = 1/2000).

Run: `bash run_all.sh` (about 40 minutes of CPU time, about 20 minutes on two cores).

How `run_log.txt` was produced: the `out_*.txt` files come from the scripts as they are now, each run as a whole, then `merge_log.py`.
