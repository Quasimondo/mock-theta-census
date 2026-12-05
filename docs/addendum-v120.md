# Mock theta search: addendum v120 (the growing block: Theorem 123, by the functional equation of Φ_b, which turns the integral with the other parity into the integral of v118 with a Fermi kernel, and Laplace's method at the second saddle point; both blocks of the kernel series now have proved asymptotics; each of ω₀(±1), ω₀(±p) is not of modular growth at p = −1; step (R1) of v116 is complete)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann asked to try the contour between the rows of poles for the growing block (v118 §6 item 1). The idea leads to the proof, in a simpler form than a contour between the rows: a shift of the variable by 2πi turns the integral of Theorem 120 with odd parameter into the integrand of v118 times the kernel 1/(1 + ξ²), and the part of the contour where the kernel is 1 can be moved through the second saddle point of v118, the one with the action π²/12 − i·Cl₂.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v120/check_v115_120.py`, one script for v115–v120, own code from the text; nothing from the scripts there). Corollary 13 (iii) for n = 0, −1 at ε = 0.3 (60 digits, |x| = 0.0045 … 0.012, fit A/|t| + B·log|t| + C): A = 0.96939 and 0.96976 for log|ω₀(p^{n+1})| against Cl₂(π/3)·cos ε = 0.96961; the ratio ω₀(p^{n+1})/ω₀(−p^{n+1}) is (1 − si)/(1 + si) to 10⁻³⁰ at the smallest |t|. Not checked: Theorem 123 itself (Laplace's method on the integral of Theorem 120, read only in outline), the constants κ and e^{iπ(n+1)/6}.

**Correction** (4 Dec 2026, `docs/addendum-v123.md`; after an audit by another model). In Step 5 of the proof of Theorem 123 the chords give the constant 3 ln 2/(16π) = 0.04137, which had been rounded upwards where a lower bound is needed; the text now has 0.0413 and the computation. The constant taken from Step 5 of Theorem 122 is 0.3374 (see the correction in v118). In Step 6 the bound for χ on the right part of the line, which said "as before", is written out: there ξ² is large, not small. The statement of Theorem 123, the final constant 0.04 of Step 5 and the rest of the proof are unchanged. The script `growing.py` tests the Clausen inequality on a grid with the constant of the text (changed with it and rerun on 4 Dec 2026). The earlier wording is in the git history of this file.

Labels: **proved, given …** (complete once the named results are granted; nobody else has checked it), **verified** (numerics), **interpretation**.

Notation of v118: Im x > 0, ε = arg x, τ = tan ε, t = −2πix, 1/t = i·e^{−iε}/|t|, b = √x, Q = e^{−t}, Q̃ = e^{−4π²/t}; A_c = W(i·Q^c), B_c = W(−i·Q^c); Ẽ, Õ the even and odd parts of ω(·; Q̃); Ỹ_c = −i·e^{2πic}·Q̃^{1/4}; M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c); κ = 2^{1/2}3^{−1/4}; Cl₂ = Cl₂(π/3); Φ_b, Λ = log Φ_b; V(v) = −v²/4 − Li₂(−e^{v}); H_τ = −Im V + τ·Re V; E₀(v) = Φ_b(v)·e^{−v²/(4t)}·e^{cv}, the integrand of Theorem 122 in the variable there called w. New: N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c); ξ(v)² = e^{−2πi(v+iπ)/t}; χ = 1/(1 + ξ²); v_± = ±2πi/3.

---

## 0. Summary

1. **The growing block (Theorem 123; proved, given Theorem 120 of v110, Lemmas Φ, S, F of v16, Lemmas B and L of v19; §1).** For fixed real c and x → 0 with 0 < arg x ≤ arctan ½, uniformly in arg x: N_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|)). Its modulus is κ·exp(+Cl₂·cos ε/|t|).
2. **Both blocks (Corollary 13; proved, given Theorems 122, 123; (iii) given the Lemma of v28; §2).** On every ray arg x = ε with 0 < ε ≤ arctan ½, for fixed real c and every integer n:
   - (i) W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|));
   - (ii) W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) + i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)·(1 + O(|t|));
   - (iii) at p = −e^{−t/2}: ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·(1 + O(|t|)) with s = (−1)^{n+1}. So each of the functions p ↦ ω₀(p^{n+1}), ω₀(−p^{n+1}) lacks modular growth at p = −1, and is not a modular form, a mock modular form, a false theta function or a finite sum of products of such. For n = −1, 0 these are ω₀(±1) and ω₀(±p).
3. **What this settles.** Observation M23 (a) of v116, as corrected in v118, is a theorem on these rays, for both blocks. Step (R1) of v116 §4 is complete. Corollary 12 of v118 is sharpened from "not all four" to "none of the four".
4. **What is still open for Corollary 11 of v115:** only step (R2), the passage from the single blocks to the infinite sums G′(±1) and S_±. Done in v121 on the ray arg x = arctan ½ (Theorem 124), which is enough for Corollary 11 (Lemma P101, Corollary 14 there).

---

## 1. Theorem 123

**Theorem 123 (proved, given Theorem 120 of v110, Lemmas Φ, S, F of v16 and Lemmas B, L of v19).** Let c be real. For x → 0 with 0 < arg x ≤ arctan ½, uniformly in arg x,

  N_c = W(−i·Q^c)·Ẽ(Q̃^{1/2}Ỹ_c) + W(i·Q^c)·Õ(Q̃^{1/2}Ỹ_c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|)).

Proof.

*Step 1: Theorem 120 with u = (ct + iπ)/(2πb).* Then 2πub = ct + iπ, so Y = −i·Q^{c+1/4}, and 2πu/b = −2πic + 2π²/t, so Ỹ = Q̃^{1/2}Ỹ_c; the bracket of Theorem 120 is ω(Y)·Ẽ + ω(−Y)·Õ = N_c. The prefactor is that of Lemma P99 (ii) times e^{−iπ/2−π²/t}, since 2πiuc_b = −(ct + iπ)(1 + b⁻²)/2. So ∫ F dy = −i·e^{iπc − 11π²/(12t) − t(1/48+c/2)}·N_c. In the variable w = 2πby the integrand is (2πb)⁻¹·Φ_b(w)·e^{−w²/(4t)}·e^{iπw/t}·e^{cw} dw.

*Step 2: the shift.* Put w = v + 2πi. By the functional equation of Lemma Φ, Φ_b(v + 2πi) = Φ_b(v)/(1 + ϖ⁻¹e^{v/x}), and ϖ⁻¹e^{v/x} = e^{2π²/t}·e^{−2πiv/t} = ξ(v)². The exponents add up to −v²/(4t) − π²/t + cv + 2πic. So

  ∫ F dy = (2πb)⁻¹·e^{2πic − π²/t}·∫ E₀(v)·χ(v) dv.

The singularities of E₀χ are the poles of Φ_b, in {Re v < 0, Im v > π}, and the poles of χ at v = −iπ − t(m + ½), m ≥ 0, which lie above the line Im v = −π (for m < 0 the zeros of Φ_b cancel those of 1 + ξ²). |ξ|² = exp(−2π(Re v·cos ε + (Im v + π)·sin ε)/|t|).

*Step 3: the contour.* Let R₁ = 1/τ ≥ 2 and Λ the line Im v = −π from −∞ to R₁ − iπ, followed by the half-line Re v = R₁ upwards. In the variable w this is the line Im w = π and a vertical half-line; all poles are above it, and it is equivalent to a contour of Theorem 120 as in Step 3 of Theorem 122 (vertex at w = iπ). Split Λ at v = −iπ into Λ_L and Λ_R. On Λ_L write χ = 1 − ξ²/(1 + ξ²). Then ∫_Λ E₀χ = T₁ + T₂ + T₃ with

  T₁ = ∫_{Λ_L} E₀ dv,  T₂ = −∫_{Λ_L} E₀·ξ²/(1 + ξ²) dv,  T₃ = ∫_{Λ_R} E₀/(1 + ξ²) dv.

E₀ has no singularity in the closed strip |Im v| ≤ π and decays for Re v → −∞ there (|e^{−v²/(4t)}| does, since τ > 0). So by Cauchy's theorem T₁ = ∫_{L″} E₀ dv, where L″ is the line Im v = 2π/3 from −∞ to v₊, followed by the imaginary axis from v₊ down to −iπ.

*Step 4: bounds for Φ_b.* (a) Lemma S with ε₁ = π/6: Φ_b = exp(−Li₂(−e^{v})/t)·(1 + O(|t|)) for |Im v| ≤ 5π/6, every Re v. (b) On the closed strip |Im v| ≤ π, every Re v: |Φ_b(v)| ≤ C·|exp(−Li₂(−e^{v})/t)|. This is Lemma B (i) of v19 at −v, the inversion relation of Φ_b and Li₂(−e^{v}) + Li₂(−e^{−v}) = −π²/6 − v²/2. (c) For Re v ≥ 2, Im v ≥ 0: Step 4 (b) of Theorem 122. So |E₀| ≤ C·e^{C|v|}·|e^{V/t}| on L″, Λ_L and Λ_R, and E₀ = e^{cv}·e^{V/t}·(1 + O(|t|)) on L″ outside the last piece −π ≤ Im v ≤ −5π/6 of the axis.

*Step 5: T₁ by Laplace's method.* V′(v₋) = 0, V(v₋) = π²/9 − Li₂(e^{iπ/3}) = π²/12 − i·Cl₂, V″(v₋) = −i√3/2, H_τ(v₋) = Cl₂ + τπ²/12. On the imaginary axis, for −π ≤ η ≤ π: Li₂(−e^{iη}) = Li₂(e^{i(η+π)}) = −π²/12 + η²/4 + i·Cl₂(η + π), so V(iη) = π²/12 − i·Cl₂(π + η) and H_τ(iη) − H_τ(v₋) = Cl₂(π + η) − Cl₂(π/3). The derivative of Cl₂(θ) is −f(θ), f(θ) = ln(2 sin(θ/2)), concave on (0, 2π) with f(π/3) = f(5π/3) = 0, f(π) = ln 2, f′(π/3) = √3/2. Above its chords, f ≥ (3 ln 2/2π)(θ − π/3) on [π/3, π] and f ≥ 0 on [π, 5π/3]; below its tangent, f ≤ (√3/2)(θ − π/3) on (0, π/3]. Hence Cl₂(θ) − Cl₂(π/3) ≤ −0.0413·(θ − π/3)² on [0, 5π/3] (the chord on [π/3, π] gives ∫ f ≥ (3 ln 2/4π)(θ − π/3)² there, hence ∫_{π/3}^{θ} f ≥ (π/3)·ln 2 on [π, 5π/3], which is (3 ln 2/16π)(θ − π/3)² at the right end, and 3 ln 2/(16π) = 0.04137; the tangent gives the constant √3/4 on [0, π/3]). On the line Im v = 2π/3, r ≤ 0: H_τ ≤ H_τ(v₊) − 0.3374·min(r², |r|) by Step 5 of Theorem 122, and H_τ(v₊) = H_τ(v₋) − 2Cl₂. Together H_τ − H_τ(v₋) ≤ −0.04·min(ℓ², ℓ) on L″, ℓ the length of L″ between v₋ and v. Lemma L on L″, with the straight piece on the axis, direction d = −i, and the amplitude e^{cv} as in Step 6 of Theorem 122: T₁ = e^{cv₋}·(2πt/(−V″(v₋)))^{1/2}·e^{V(v₋)/t}·(1 + O(|t|)), the root whose quotient by −i has positive real part. 2πt/(−V″(v₋)) = −(8π²/√3)·x, so the root is −2πiκ·b:

  T₁ = −2πiκ·b·e^{−2πic/3}·exp((π²/12 − i·Cl₂)/t)·(1 + O(|t|)).

*Step 6: T₂ and T₃ are exponentially smaller.* On Λ_L, v = −iπ − s with s ≥ 0: Li₂(−e^{v}) = Li₂(e^{−s}) is real, V = π²/4 − s²/4 − Li₂(e^{−s}) − iπs/2, so H_τ = πs/2 + τ·(π²/4 − s²/4 − Li₂(e^{−s})) ≤ πs/2 + 1.81·τ (the bracket has its maximum, 1.81, where e^{−s/2} is the golden ratio minus 1). ξ² = exp(−2πs·e^{−iε}/|t|) has modulus e^{−2πs·cos ε/|t|}, and |1 + ξ²| ≥ 1 − e^{−π} wherever Re ξ² < 0, because then s ≥ |t|/(4 sin ε) and the modulus is at most e^{−(π/2)cot ε} ≤ e^{−π}. So the integrand of T₂ is at most C·e^{C s}·exp(cos ε·(1.81τ − (3π/2)s)/|t|), and 1.81τ ≤ H_τ(v₋) − 0.52 for τ ≤ ½. On the first piece of Λ_R, v = −iπ + s, 0 ≤ s ≤ R₁: by the continuation of V, V = (s² − π²)/4 − iπs/2 + π²/6 + Li₂(e^{−s}), H_τ = πs/2 + τ·(s²/4 − π²/12 + Li₂(e^{−s})) ≤ πs/2 + s/4 + τπ²/12, since τs ≤ 1; and |χ| ≤ 1.05·e^{−2πs·cos ε/|t|}: here ξ² = exp(2πs·e^{−iε}/|t|) is large, of modulus e^{2πs·cos ε/|t|}; where Re ξ² ≥ 0, |1 + ξ²| ≥ |ξ²|, and where Re ξ² < 0, s ≥ |t|/(4 sin ε), so |ξ²| ≥ e^{(π/2)cot ε} ≥ e^{π} and |1 + ξ²| ≥ (1 − e^{−π})·|ξ²|. So the exponent is at most cos ε·(τπ²/12 − 4.46·s)/|t|. On the vertical piece, v = R₁ + iη, η ≥ −π: |χ| ≤ 2·exp(−2π(R₁·cos ε + (η + π)·sin ε)/|t|), and the derivative of cos ε·H_τ − 2π(η + π)·sin ε in η is cos ε·(−Re V′ − τ·(Im V′ + 2π)) ≤ −0.85·cos ε, because Re V′ ≥ 0.85 and Im V′ ≥ −π/2 − arcsin(e^{−2}) (Step 5 of Theorem 122). So T₂, T₃ = O(exp(cos ε·(H_τ(v₋) − 0.52)/|t|)), which is O(e^{−0.46/|t|}) times |T₁|.

*Step 7.* N_c = i·e^{−iπc + 11π²/(12t) + t(1/48+c/2)}·(2πb)⁻¹·e^{2πic − π²/t}·(T₁ + T₂ + T₃) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|)). ∎

Remarks.

- **The kernel (interpretation).** χ = 1/(1 + e^{−2πi(v+iπ)/t}) is the kernel of the integrals J of v11, v12, of the type of the tanh kernel of Garoufalidis, Gu, Mariño and Wheeler quoted there. It equals 1 to the left of the line through −iπ in the direction of t and vanishes to the right of it, up to exponentially small terms. The integral with odd parameter is the integral of v118 cut off along that line, and what remains passes through the higher of the two saddle points. So the two blocks are the two saddle points of one function V, both on the imaginary axis, where Im V is a Clausen function with its maximum and minimum at v_∓ (the remark at the end of v19 §5 for the function V of ψ₁\*).
- **A contour between the rows** was the idea of v118 §6. In the variable v it is the right-hand part of a loop around the poles of χ; the loop itself is the series of B_c. The decomposition χ = 1 − ξ²/(1 + ξ²) on the left replaces it.

---

## 2. Corollary 13

**Corollary 13 (proved, given Theorems 122, 123; (iii) also given the Lemma of v28).** Let 0 < ε ≤ arctan ½ be fixed, x → 0 on the ray arg x = ε, c real and n an integer. Then (i), (ii), (iii) of §0 hold. The errors are uniform for ε₁ ≤ ε ≤ arctan ½, for every ε₁ > 0.

Proof. With Ỹ = Ỹ_c: M_c = A_c·Ẽ(Ỹ) + B_c·Õ(Ỹ) and N_c = B_c·Ẽ(Q̃^{1/2}Ỹ) + A_c·Õ(Q̃^{1/2}Ỹ). On the ray |Q̃| = exp(−4π²·sin ε/|t|) → 0, and Ẽ(Ỹ) = 1 + O(|Q̃|^{3/2}), Õ(Ỹ) = −i·e^{2πic}·Q̃^{1/2}·(1 + O(|Q̃|)), Ẽ(Q̃^{1/2}Ỹ) = 1 + O(|Q̃|^{5/2}), Õ(Q̃^{1/2}Ỹ) = O(|Q̃|). The determinant of the system is 1 + O(|Q̃|^{3/2}) (in fact exactly 1, by Lemma P102 (iv) of v121). Solving: B_c = N_c·(1 + O(|Q̃|^{3/2})) + M_c·O(|Q̃|), and |M_c| is exponentially smaller than |N_c| by Theorems 122, 123; this is (i). A_c = M_c·(1 + O(|Q̃|^{3/2})) − N_c·Õ(Ỹ)·(1 + O(|Q̃|^{3/2})), which is (ii). (iii): by the formula in the proof of Corollary 12 (ii), ω₀(±p^{n+1}) = ½·[(1 ± si)·A_n + (1 ∓ si)·B_n] with A_n, B_n at c = (n + 1)/2; by (i), (ii), |A_n/B_n| ≤ exp(−2Cl₂·cos ε/|t|)·(1 + o(1)) + 2|Q̃|^{1/2}, which is exponentially small. So |ω₀(±p^{n+1})| = 2^{−1/2}·κ·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)) on every such ray, and modular growth at p = −1 would bound it by C·|x|^{−B}·exp(4πD·sin ε/|t|) with one D (proof of Corollary 12 (iii)); for tan ε < Cl₂/(4πD) this is a contradiction. ∎

Remarks.

- **The decaying block has two terms** of different origin: the saddle point v₊ and the growing block times the first odd term of the dual series. They are equal in size at tan ε = Cl₂/π² (ε = 5.87°), as found in v118 §4.
- **Uniformity up to the real axis fails for the single blocks,** as it must: for ε → 0 at fixed |t|, |Q̃| → 1. The combinations M_c, N_c are uniform.
- **In the notation of v116** (p = −e^{−t′}, T = 2t′ = t, α = π/2 − ε): this is Observation M23 (a) for 1.107 ≤ |α| < π/2, with the correction of v118 for the decaying block.

---

## 3. What remains

Corollary 11 of v115, for G′(±1) and S_±. The sums are G(ε) = Σ_r ε^r·c_r·a_{−r−1} and G′(ε) = (1 − p)·Σ_n (−ε)^{n+1}pⁿ(p; p²)_n·a_n, and a_n = ω₀(p^{n+1}) is now known for each fixed n. Missing is step (R2) of v116: control of the terms with |n| of the order of 1/|t|. Two things would do it: Theorem 123 uniformly in c up to that order (then the saddle point moves with c·t), or a bound for the sum of the remaining terms. By Observation M24 of v119 the split of Lemma P98 into U, V is not the way. For G the first terms form a convergent geometric series, which makes S_± the easier case. Carried out in v121 on the ray arg x = arctan ½ (Theorem 124), and that ray is enough for Corollary 11 of v115 (Lemma P101, Corollary 14 there).

---

## 4. Numerics

`psi_star/v120/growing.py`, complete log. The identity of Steps 1 to 3, (2πb)⁻¹·e^{2πic−π²/t}·(T₁ + T₂ + T₃) against prefactor times N_c, with the three pieces by quadrature over the contours of the proof: agreement to 27 to 30 digits at three points (ε = 20°, 25°, 15°; |t| = 0.5, 0.6, 0.3); there |T₂/T₁|, |T₃/T₁| are 0.001 to 0.011. The inequalities of Steps 5 and 6 on grids. Theorem 123 at ε = 3°, 5°, 10°, 20°, 26° and |t| = 0.08, 0.04, 0.02, c = 0, ½: |N_c/(κe^{iπc/3}e^{−i·Cl₂/t}) − 1| is 0.0014 (c = 0) and 0.0022 (c = ½) at |t| = 0.02, halving with |t|. Corollary 13 (ii) at ε = 3°, 5°, 10°: 0.23 per cent at |t| = 0.02.

---

## 5. Open

1. Step (R2): §3. Done in v121 on the ray arg x = arctan ½ (Theorem 124); that ray is enough for Corollary 11 of v115 (Lemma P101, Corollary 14).
2. The range of arg x (τ ≤ ½ is used; the lemmas of v16 reach 60°), and the radial directions, where both saddle points have the same height.
3. The other cusps of even order (v115 measured the same law at k = 4, 6).

---

## 6. Scripts

`psi_star/v120/growing.py`, log `run_log.txt`.
