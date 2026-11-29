# Mock theta search: addendum v36 (the law of φ₀, φ₁ into itself, and its kernel integrals as Mordell integrals)

Session of 28 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of v35, the comparison of the self-dual law at the fixed point y = −q^{1/2} with the classical laws. No printed law for φ₀(q), φ₁(q) at this nome was available to me, so the law is derived here in two independent ways from results of this project, and the two are compared. Scripts and output are in `psi_star/v36/`.

**Independent check** (Claude Opus, 28 Nov 2026, `psi_star/v34/check_v34_36.py`, part (4), own code at 20 digits: Φ_b by its product formula, the kernel integral J(v; w) and I(v) on own lines chosen by heights, own frames and own R, K, Δ_y, 𝐀_lat, Λ_lat from their definitions, own series; not `geny.py`, `lines.py`, `common.py` or `fad.py`). 
- Theorem 28 checked as a whole and independently of Proposition M and Theorem 17 of v24. I took N(τ) := Φ̃(τ) − (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) from the φ-series alone and compared it with both forms at τ = 0.3 + 0.8i, −0.4 + 0.6i, i and 0.2 + 0.35i:
  - (i), the kernel integrals J(1/b; −1) and J(b + 1/b; −1) on my own line between −ib and 0: ≤ 3·10⁻²¹;
  - (ii), my own Mordell integrals L(2/5, ·), L(1/5, ·): ≤ 3·10⁻²¹.
- At τ = i, N = (0.07827368345, −0.2755348736), as in §3.
- The matrix identity D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}·𝒮 holds numerically to 10⁻²¹.
- The comparison with a printed law (open item 1) is still open. We do not have Zwegers' thesis §4.4 or the Gordon–McIntosh survey.

**Later remarks** (Claude Fable 5.2, 29 Nov 2026): `addendum-v38.md` continues the law below the real axis: there it has exactly one solution, and this solution is a pair of false theta functions (verified); the S-matrix 𝒮 is minus the level-60 sine matrix on two 8-term combinations.

Labels: **proved, given …** (the argument is complete once the named earlier results are granted), **verified** (numerics), **exact** (computer algebra).

Notation. Im τ > 0, r = e^{πiτ}, r̃ = e^{−πi/τ}; powers r^α = e^{πiατ}, r̃^α = e^{−πiα/τ}. φ₀(r) = Σ r^{n²}(−r;r²)ₙ, φ₁(r) = Σ r^{(n+1)²}(−r;r²)ₙ. s₁ = sin(π/5), s₂ = sin(2π/5),

  𝒮 = (2/√5)·[ s₂, s₁ ; s₁, −s₂ ] (𝒮² = 1),  Φ̃(τ) = ( r^{−1/120}·φ₀(r), r^{−49/120}·φ₁(r) )ᵀ.

State integrals are taken at the modulus τ: b = √τ, q = r², p = r̃.

---

## 0. Summary

1. **Theorem 28: φ₀, φ₁ transform into themselves with the Rogers–Ramanujan S-matrix,**

     Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ).

2. **Two forms of N.**
   - (i) From the family at y = −q^{1/2} (Theorem Y′ of v35; proved, given Proposition M of v24): N consists of the two kernel integrals of the fixed point,

       N₀ = (i/b)·q^{1/60}·p^{−1/24}·J(1/b; −1),  N₁ = (i/b)·q^{19/60}·p^{−1/24}·J(b + 1/b; −1),

     J(v; −1) = ∫ e^{−πis² + 2πvs}/(Φ_b(s)·(1 − e^{2πs/b})) ds over a line between the kernel poles −i·b and 0.
   - (ii) From the laws of ψ₀, ψ₁ (Theorems 16, 17 of v24, used at two moduli; proved, given those): N is a combination of four Mordell integrals,

       N(τ) = (√15·t/π)·𝒮·D₁·𝒮·[ e^{πi/4}·D·𝐋(10t) − i·(−iτ)^{1/2}·𝐋(10τt) ],  t = 2πi/(τ − 1),

     𝐋(α) = (L(2/5, α), L(1/5, α))ᵀ with the Mordell integral L of v24, D = diag(ζ⁻¹¹, ζ), ζ = e^{2πi/60}, D₁ = diag(e^{πi/120}, e^{49πi/120}).
3. **Consequence (proved, given both).** The kernel integrals of the fixed point at z = 1/r are Mordell integrals, as Theorem 17 of v24 showed for y = −q, z = 1.
4. **Checks.** Both forms at five τ to 10⁻²⁵; the matrix identity that makes the two linear parts agree, exactly.
5. **Not done.** The comparison with the printed laws (Zwegers' thesis, Gordon–McIntosh), which I could not read. The form (ii) has two Mordell integrals at each of two arguments; a printed law may combine them differently.

---

## 1. The law from the fixed point

**Theorem 28 (i) (proved, given Proposition M of v24).** For Im τ > 0, with N₀, N₁ as in §0:

  r^{−1/120}·φ₀(r) = (−iτ)^{−1/2}·(2/√5)·[ s₂·r̃^{−1/120}·φ₀(r̃) + s₁·r̃^{−49/120}·φ₁(r̃) ] + N₀,
  r^{−49/120}·φ₁(r) = (−iτ)^{−1/2}·(2/√5)·[ s₁·r̃^{−1/120}·φ₀(r̃) − s₂·r̃^{−49/120}·φ₁(r̃) ] + N₁.

Proof. Theorem Y′ of v35 (k = 0) at the point (a, c₀, x) = (1 − τ/2, −τ/2, τ) and at a + τ. There κ = 0, y = −r, w̃ = −1, z = 1/r resp. r, a₁ = 1 resp. 1 + τ, T = −1/p, so w̃·p·T = 1 and the dual series are 𝔉(1/p, −p; p²) = φ₀(p), 𝔉(p, −p; p²) = φ₁(p)/p (v35 §2):

  φ₀(r) = ν·[ J(1/b; −1) + I(0)·φ₀(p) + I(1/b)·φ₁(p)/p ],  φ₁(r)/r = ν·[ J(b + 1/b; −1) + I(b)·φ₀(p) + I(b + 1/b)·φ₁(p)/p ].

- *The prefactor.* The exponentials in ν cancel against q^{1/8} (e^{−πia} = −q^{1/4}, e^{πic₀²/τ} = q^{1/8}, e^{−2πiac₀/τ} = −q^{−1/4}), and ν(a + τ) = ν(a). So ν = i·Φ_b(0)/b, and Φ_b(0) = (−q^{1/2};q)∞/(−p;p²)∞ = q^{1/48}·p^{−1/24}, because (−q^{1/2};q)∞ = q^{1/48}·η(τ)²/(η(τ/2)·η(2τ)) and this eta quotient is invariant under τ → −1/τ.
- *The state integrals.* Proposition M of v24 at the modulus τ: I(0) = ε·(2/√5)·s₂·q^{−1/60}·p^{1/30}, I(1/b) = ε·(2/√5)·s₁·q^{−1/60}·p^{19/30}, I(b) = ε·(2/√5)·s₁·q^{−19/60}·p^{1/30}, I(b + 1/b) = −ε·(2/√5)·s₂·q^{−19/60}·p^{19/30}, ε = e^{−πi/4}.
- *Powers.* i·ε/b = (−iτ)^{−1/2}. In the first line q^{1/48 − 1/60} = r^{1/120}, p^{1/30 − 1/24} = p^{−1/120}, p^{19/30 − 1/24 − 1} = p^{−49/120}; in the second q^{1/48 − 19/60} = r^{−71/120}, and r·r^{−71/120} = r^{49/120}. ∎

So the same four numbers that made the laws of ψ₀, ψ₁ classical in v24 (the state integrals at volume zero) appear at the fixed point, and the mixing matrix is the S-matrix of the Rogers–Ramanujan pair itself.

Remarks.

- **The period relation.** Applying the law at τ and at −1/τ gives N(τ) = −(−iτ)^{−1/2}·𝒮·N(−1/τ). With Φ̃(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})·Φ̃(τ), the pair Φ̃ is a vector-valued mock modular object of weight ½ on the theta group, and N is its period function for S.
- **The matrix form.** This is the first row of the Corollary of v35 §2; the lower block of W there is elementary by Proposition M.

---

## 2. The law from the laws of ψ₀, ψ₁

**Theorem 28 (ii) (proved, given Theorems 16 and 17 of v24).** The law of §1 holds with

  N(τ) = (√15·t/π)·𝒮·D₁·𝒮·[ e^{πi/4}·D·𝐋(10t) − i·(−iτ)^{1/2}·𝐋(10τt) ],  t = 2πi/(τ − 1).

Proof. Lines 2 and 4 of Theorem 16 at a modulus x, in vector form: Ψ̂(x) = −M(x) + 2(π/t)^{1/2}·𝒮·Φ̂(x), where t = −2πix, Ψ̂ = (2q^{11/60}ψ₁(q), 2q^{−1/60}ψ₀(q))ᵀ at q = e^{2πix}, Φ̂(x) = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))ᵀ at p = e^{−πi/x}, M = (M₁, M₀)ᵀ.

- *Two moduli.* Take x = 1/(1 − τ). Then −p = e^{πi(1 − 1/x)} = r and p^α = r^α·e^{−πiα}: Φ̂(x) = D₁·Φ̃(τ). At x − 1 = τ/(1 − τ) the nome is −p′ = e^{πi(2 − 1/τ)} = r̃ and p′^α = r̃^α·e^{πiα}: Φ̂(x − 1) = D₁⁻¹·Φ̃(−1/τ). Both moduli are in the upper half-plane.
- *The ψ side.* ψ₀, ψ₁ depend on q only, so Ψ̂(x − 1) = D·Ψ̂(x).
- *Elimination.* With t′ = −2πi(x − 1) = τ·t: Φ̃(−1/τ) = (t′/t)^{1/2}·D₁·𝒮·D·𝒮·D₁·Φ̃(τ) + ½(t′/π)^{1/2}·D₁·𝒮·[M(x − 1) − D·M(x)]. Here (t′/t)^{1/2} = √τ (both t, t′ have positive real part).
- *The matrix identity.* D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}·𝒮 (exact: `e2_matrix.py`, in the cyclotomic field of e^{2πi/240}). So the linear part is (−iτ)^{1/2}·𝒮, the inverse of the one in §1, and N = −(−iτ)^{−1/2}·½(t′/π)^{1/2}·𝒮·D₁·𝒮·[M(x − 1) − D·M(x)].
- *Mordell integrals.* By Theorem 17, M(x) = (60t/π)^{1/2}·𝐋(10t) and M(x − 1) = (60t′/π)^{1/2}·𝐋(10τt). Then ½(t′/π)^{1/2}(60t′/π)^{1/2} = √15·τt/π, ½(t′/π)^{1/2}(60t/π)^{1/2} = √15·√τ·t/π, and (−iτ)^{−1/2}·τ = i·(−iτ)^{1/2}, (−iτ)^{−1/2}·√τ = e^{πi/4}. ∎

The step "ψ depends on q only" is the trivial law of the y = −q type under T; the law of §2 is the relation S·T·S = T⁻¹·S·T⁻¹ of the modular group, read on the three types of the family.

**Corollary (proved, given Proposition M and Theorems 16, 17 of v24).** The two forms of N agree:

  (i/b)·( q^{1/60}·p^{−1/24}·J(1/b; −1), q^{19/60}·p^{−1/24}·J(b + 1/b; −1) )ᵀ = (√15·t/π)·𝒮·D₁·𝒮·[ e^{πi/4}·D·𝐋(10t) − i·(−iτ)^{1/2}·𝐋(10τt) ].

So the kernel integrals with the kernel 1/(1 − e^{2πs/b}) at these two points are Mordell integrals. In the normal form e^{πiσw²}/cosh(πw) the two Mordell moduli are σ = (τ − 1)/30 and σ = (1 − 1/τ)/30.

Proof. Both sides equal Φ̃(τ) − (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ). ∎

What the chain rests on: Proposition M uses the transformation formulas of the Rogers–Ramanujan functions (quoted from memory in v24, consequences checked there); Theorem 17 uses the law of χ₀, χ₁ of Gordon–McIntosh as printed in arXiv:2604.20034 (quoted in v24) and Ramanujan's relations.

---

## 3. Numerical checks (verified; `psi_star/v36/run_log.txt`, 25 digits)

| check | result |
|---|---|
| §1: the law with N from the kernel integrals, at τ = 0.3 + 0.8i, −0.4 + 0.6i, 0.9 + 0.5i, i, 0.2 + 0.35i | ≤ 6·10⁻²⁶ |
| §2: N from the series against the Mordell form, the same five τ | ≤ 8·10⁻²⁶ |
| the matrix identity | exact (remainder 0 modulo the 240th cyclotomic polynomial); numerically 2·10⁻²⁶ |
| N(τ) = −(−iτ)^{−1/2}·𝒮·N(−1/τ), both sides from kernel integrals, three τ | ≤ 4·10⁻²⁶ |

At τ = i: N = (0.07827368345, −0.275534873646), real.

---

## 4. Open

1. The comparison with the printed transformation laws of φ₀, φ₁ (Zwegers' thesis §4.4; Gordon–McIntosh). What is here is derived inside the project.
2. A direct evaluation of the kernel integrals as Mordell integrals (from the integral itself). Here, as in v24, the equality comes from two expressions for the same series.
3. The same for the sign twists (z = −1/r, −r), where the state integrals are no longer pure powers.
4. Unchanged: the cocycle of a general element of SL₂(ℤ) with two Jacobi variables (v35 §6).

---

## 5. Scripts (`psi_star/v36/`)

- `m1_phi.py [a b c] [digits]`: the checks of §3 (about 4 minutes at 25 digits).
- `e2_matrix.py`: the matrix identity, exact (needs sympy).
- `lines.py`, `geny.py` (v35, v34), `common.py`, `a1_formula.py` (v30): unchanged. `run_log.txt`, `README.md`.
