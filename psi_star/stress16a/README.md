# Stress test round 16a (own code)

Brief: `docs/psi-star-stress-test-brief-v16a.md`. Report: `docs/psi-star-stress-test-v16a.md`.
Nothing from `psi_star/v85` … `v102` is imported or copied. Reused own code: `stress15d/m15.py` (the chains of v101 §1),
`stress13d/lp.py` (Gaussian binomials). Fixed inputs, no random numbers.

| script | what | precision | time |
|---|---|---|---|
| `k1.py` | the objects of v89 at one base: j, θ₁, λ, φ̂_E, K, R_μ, K₁, 𝒢̃_μ, 𝒰_μ, n, S_B, L_E | — | — |
| `t90.py a` | Theorem 90 (a): Laurent coefficients at E = −1 by a circle in ε (second method: K by the product thetas), L₋₁R = 0 | 30 digits | 10 min |
| `t90.py b c d` | Theorem 90 (b)–(d) with numerical derivatives (mp.diff): the equations, 𝒢̃_μ = 𝒢̃_{1/μ}, the difference law, μ∂_μR closed form. The control in b (+½ → −½) is not a control (it adds R_μ, and L₋₁R_μ = 0); see t90e. The pole test in c is not valid with mp.diff; see t90e | 22 digits | 15 min each |
| `t90e.py` | Theorem 90 (b)–(d) again with z∂_z, μ∂_μ from the sums (second method); the poles on the spiral and the lattice; control without λ(−μz)R_μ | 30 digits | 30 min |
| `t91.py i` | Theorem 91 (a)–(c) and Lemma P63 at x = XS[i] below the axis: I, J₀ on an admissible line, ℬ₀′(½) under the integral; control: the wrong pairing | 20 digits | 15 min per x |
| `lam_jacobi.py` | the Jacobi step of the proof of Theorem 91 and the E₂ law used in (c) | 30 digits | 5 s |
| `t93.py` | Theorem 93 at two points (a, c₀, x): D = 0, the residues at α = 0 by a circle, 𝒦_y[n_P] = κ_y n_Q, L_E Φ_y[g] = 1, periods of D | 20 digits | 10 min |
| `ser.py`, `t95.py` | Theorems 95, 96 as exact series (to Q³⁰⁰; (i) to Q¹⁰⁰), Lemma P69 (sympy and lattice) | exact | 5 min |
| `t107.py` | Theorem 107: lattice values (double sums of Theorem 94 (b)) at ζe^{−s}, ζ = 1, −1, i, k = −1..2, against the formal series of 𝒢(−q^{−k}; q) to s⁸ | 50+ digits | 25 min |
| `t110c.py` | Theorem 110 (b), (c): the rule of v101 against the kernel form (contour integrals), k = 2, 3, F₁ and F₃, three Q | 30 digits (rule: adaptive) | 20 min |
| `cor5.py` | Corollary 5 (a): D_j⁺(−k), k ≤ 8, two exact methods | exact | 1 s |

`run_all.sh` runs everything; `run_log.txt` is the concatenated output.
