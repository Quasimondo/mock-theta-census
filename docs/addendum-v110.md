# Mock theta search: addendum v110 (Observation M17 of v109 proved; the same integral with the off-lattice solutions of k = 1 inserted equals the rule term plus an explicit correction, for each of the three solutions: no direction gives the rule alone)

Session of 3 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a second note by another model on the route to (†) of `addendum-v108.md`. Its proposal for step 2 of v109 §3: do not select one off-lattice continuation of the lattice values of k = 1 beforehand; insert the family of v89, v90 into the integral of Observation M17 and let the contour decide, with the hope that the homogeneous correction vanishes or is the remainder. Its caution: prove the contour estimate of M17 first. Both are done here. The estimate holds (Theorem 120). With one of the three solutions of v86 inserted the integral exists and is computed exactly (Theorem 121): it is the rule term plus a sum over the poles of the solution. That sum is not zero for any of the three, it is of the size of the rule term, and it changes with the contour. So the contour does not select a continuation that gives the rule; what one gets is an exact formula with an explicit correction. (†) is not proved.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v111/check_v109_111.py`, own code from the text; nothing from `family.py` or `factor.py`). The inversion relation of Φ_b at six points (two x, one with Re x < 0) to 10⁻²⁵; the residue formula of Φ_b at four poles; **Theorem 120** by quadrature of F along C(0; θ₁, θ₂) with my own Φ_b, against the closed form, at two new points (x, u) = (0.7 + 0.6i, 0.1 − 0.2i) and (−0.5 + 0.8i, −0.25 + 0.05i): differences 2·10⁻³³ and 8·10⁻²¹ (the second limited by the quadrature; with +O·Õ it fails); Lemma P90 (i) at 300 random (v, q), least ratio 3.8; F on the shifted lattices (§3), (a, c) = (½, 0) and (0, ½), against F evaluated directly, to 10⁻³⁰. The proofs of Lemma P90 (ii) and of Theorem 120 (the choice of radii avoiding P, the comparison of the contours) were read. Not checked here: Lemma P91, Theorem 121, Observation M18 and the residues of G_k, which need the solutions of v86 (Theorem 121 at two points and Lemma P91 were tested in stress round 15b, Lemma P90 and Theorem 120 in round 14a). A slip of my own: the first run evaluated Q^{3/2} as a principal power of Q instead of e(3x/2), and §3 seemed to fail by 10⁻³; corrected, it holds.

Labels: **proved**, **proved, given …**, **verified** (numerically, to the stated precision), **derivation**, **classical (from memory)**.

Notation. Im x > 0, b = √x with β = arg b ∈ (0, π/2), Q = e(x) = e^{2πib²}, Q̃ = e(−1/x), c_b = i(b + 1/b)/2. Λ = i(bℤ + b⁻¹ℤ), a lattice in ℂ since b² ∉ ℝ; Λ₊ = i(bℤ_{≥0} + b⁻¹ℤ_{≥0}); for y ∈ ℂ the real coordinates μ(y), ν(y) are defined by y − c_b = i(μb + ν/b). N(y) = (−Q^{1/2}e^{2πby}; Q)∞, D(y) = (−Q̃^{1/2}e^{2πy/b}; Q̃)∞, Φ_b = N/D (Faddeev's quantum dilogarithm, as in v109), with simple poles on P = c_b + Λ₊. F(y) = Φ_b(y)·e^{−πiy²/2+2πiuy}, u ∈ ℂ. ω(Y; q) = Σ_{s≥0} q^{s²/4}Y^s/(q)_s with even and odd parts E, O (v104, v109). Contours: C(y₀; θ₁, θ₂) comes in along the ray y₀ + e^{iθ₁}ℝ₊ and leaves along y₀ + e^{iθ₂}ℝ₊; Γ(δ₁, δ₂) = C(y₀; π/2 + β, π/2 − β) with y₀ = c_b − i(δ₁b + δ₂/b), the boundary of the cone y₀ + i(bℝ₊ + b⁻¹ℝ₊). From v86: the three solutions Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} of u(z) = 1 + (z/Q)u(z/Q) − (z/Q²)u(z/Q²), built from Hi and the Appell–Lerch sums Θ_d. u_j = Ĝ(−Qʲ) the lattice values of k = 1 (v101), Λ[x^κ] = u_{−κ} the functional of v105 (not the lattice Λ; it occurs only in the form Λ[·]).

---

## 0. Summary

1. **Lemma P90 (proved; its second part given the inversion relation of Φ_b, classical).** (i) A lower bound for |(v; q)∞| away from its zeros. (ii) For ψ ≤ arg y ≤ π − ψ: |F(y)| ≤ C·ρ⁻²·exp(−c₁|y|² + c₂|y|) with ρ = min(1, dist(y, P)) and c₁ = (π/2)·min(sin 2ψ, sin 2β, tan β).
2. **Theorem 120 (Observation M17 of v109; proved, given the inversion relation of Φ_b).** For every u ∈ ℂ, and for the contours C(y₀; θ₁, θ₂) with π/2 + β < θ₁ < π, 0 < θ₂ < π/2 − β and all poles above, and Γ(δ₁, δ₂) with 0 < δ₁, δ₂ ≤ ½:

     ∫ F(y) dy = 2πi·Σ_P Res = −ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[E·Ẽ + E·Õ + O·Ẽ − O·Õ],

   E, O at Y = i·Q^{1/4}e^{−2πub} and the nome Q, Ẽ, Õ at Ỹ = −i·Q̃^{1/4}e^{−2πu/b} and the nome Q̃. The range of the angle in v109 is corrected: φ < π/2 − β, not φ < π/4.
3. **The solutions of k = 1 in the plane of y (Lemma P91; proved, given Theorem 87 of v86).** G_k(y) = Ĝ^{(k)}(z(y)) with z(y) = −e^{−2πb(y − c_b)} has the period i/b, takes the value u_{−m} at c_b + i(mb + n/b), and has at most simple poles, on c_b + ω_k + Λ with the three half periods ω₁ = i(b + 1/b)/2, ω₂ = ib/2, ω₃ = i/(2b). So the three solutions of v86 are the three half periods of the lattice of poles of Φ_b; b ↔ 1/b exchanges the second and third, as the law does (M4 of v86).
4. **Theorem 121 (proved, given Theorem 87 of v86 and the inversion relation).** For k = 1, 2, 3 and 0 < δ₁, δ₂ < ½:

     ∫_{Γ(δ₁,δ₂)} F(y)·G_k(y) dy = ℛ(u) + 𝒞_k(u),

     ℛ(u) = −ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[𝔈·Ẽ + 𝔈·Õ + 𝔒·Ẽ − 𝔒·Õ],  𝔈 = Λ[E(Yx)],  𝔒 = Λ[O(Yx)],
     𝒞_k(u) = 2πi·Σ_{p ∈ c_b + ω_k + Λ₊} F(p)·Res_{y=p} G_k.

   ℛ is the right side of Theorem 120 with the rule applied to its first factor: 𝔈 = Σ_{m even} Q^{m²/4}Y^m u_{−m}/(Q)_m, 𝔒 the same over odd m. At Y = Q^{−1/2}, Q⁻¹ these are the sums 𝔲_±, 𝔴_±, 𝔳_± of k = 2, up to powers of Q.
5. **The correction (derivation; verified to 10⁻³⁰).** The residues of the three solutions are values of ω: for G₂ at c_b + i((m + ½)b + n/b), with t = m + 1,

     Res G₂ = (Q)∞·Q^{t(t+1)/4}·ω(Q^{3/4−t/2}; Q)/(2πb·j(−1; Q^{1/2})).

   F factorises on the shifted lattice, and 𝒞_k is again a pairing of two series in Q with two series in Q̃ by signs. For k = 2:

     (C₂)  𝒞₂(u) = c·Σ_{t≥1} [Q^{t²/2+t/4}·(i·e^{−2πub})^t·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1}]·𝔇_{(−1)^t},  𝔇_± = Σ_{n≥0} Q̃^{n(n+1)/4}·(±e^{−2πu/b})ⁿ/(−Q̃; Q̃)_n,

   with c = i·(Q)∞(Q^{3/2}; Q)∞·Q̃^{−1/16}e^{−πu/b}/(2b·j(−1; Q^{1/2})·(−Q̃; Q̃)∞).
6. **Verified** (`family.py`, 30 digits): for two pairs (x, u) and all three k the integral, ℛ and 𝒞_k satisfy Theorem 121 to 5·10⁻³² or better, and 𝒞_k is not small: |𝒞_k|/|ℛ| = 0.41, 0.67, 0.27 (k = 1, 2, 3) at the first pair and 1.2, 5.6, 0.31 at the second. With δ₁ = δ₂ = ¾, outside the theorem, the same holds to 3·10⁻³¹ when the sum runs over all poles of G_k inside the cone (**Observation M18**); there |𝒞_k|/|ℛ| = 61, 29, 2.4. One direction d alone does not take the lattice values (differences 0.002 to 0.07 at z = −1, −1/Q, −1/Q²); the mean over d and 1/d does.
7. **What this says about the proposal (§4).** The integral with the true off-lattice solutions is a well-defined object, and its value is the rule term plus a correction. No choice among the three removes the correction, and moving the contour past a row of poles changes it. A second evaluation through the law of v89 would therefore give the transformation of ℛ + 𝒞_k, and (†) would in addition need the transformation of 𝒞_k. (On the dual side its series are classical at the special points, tenth order mock theta functions and false theta functions, but no transformation law follows: v111; corrected 4 Dec 2026.) The route is not closed, but it has gained an unknown and lost its attraction.

---

## 1. The estimate and Theorem 120

**The inversion relation (classical, from memory; verified to 10⁻³⁰ at four points).** Φ_b(y)·Φ_b(−y) = Φ_b(0)²·e^{πiy²}.

**Lemma P90 (proved; its second part given the inversion relation of Φ_b).**

- (i) Let 0 < |q| < 1, v ∈ ℂ and δ = min(1, inf_{n≥0} |1 − vqⁿ|). Then |(v; q)∞| ≥ δ²·|q|^{1/2}·(|q|; |q|)∞²·exp((log⁺|v|)²/(2·log(1/|q|))).
- (ii) Let 0 < ψ < π/2. There are constants C, c₂ depending on x, u, ψ such that for all y with ψ ≤ arg y ≤ π − ψ and ρ = min(1, dist(y, P)) > 0: |F(y)| ≤ C·ρ⁻²·exp(−c₁|y|² + c₂|y|), c₁ = (π/2)·min(sin 2ψ, sin 2β, tan β).

*Proof.* (i) If |v| < 1: |(v; q)∞| ≥ |1 − v|·Π_{n≥1}(1 − |q|ⁿ) ≥ δ·(|q|; |q|)∞, and log⁺|v| = 0. If |v| ≥ 1 write |v| = |q|^{−ν−t} with an integer ν ≥ 0 and 0 ≤ t < 1. For n ≤ ν − 1: |1 − vqⁿ| = |vqⁿ|·|1 − (vqⁿ)⁻¹| with |(vqⁿ)⁻¹| ≤ |q|^{ν−n}, so the product of these factors is at least |v|^ν|q|^{ν(ν−1)/2}·(|q|; |q|)∞ = |q|^{−ν²/2−νt−ν/2}·(|q|; |q|)∞ ≥ |q|^{1/2}·|q|^{−(ν+t)²/2}·(|q|; |q|)∞ (the exponents satisfy −ν²/2 − νt − ν/2 ≤ ½ − (ν + t)²/2, because −ν/2 ≤ ½ − t²/2). The factors n = ν and n = ν + 1 are at least δ each. For n ≥ ν + 2: |vqⁿ| ≤ |q|^{n−ν−1}, and the product is at least (|q|; |q|)∞. Finally |q|^{−(ν+t)²/2} = exp((log|v|)²/(2 log(1/|q|))).

(ii) Write θ = arg y. |e^{2πiuy}| ≤ e^{2π|u||y|} and |e^{−πiy²/2}| = exp((π/2)|y|² sin 2θ). Re(by) = |b||y|cos(θ + β), Re(y/b) = |y|cos(θ − β)/|b|. Three regions.

(a) ψ ≤ θ ≤ π/2 − β. Then Re(by) ≥ 0 and Re(y/b) ≥ 0. By the inversion relation Φ_b(y) = Φ_b(0)²e^{πiy²}·D(−y)/N(−y), with |D(−y)| ≤ (−|Q̃|^{1/2}; |Q̃|)∞ and |N(−y)| ≥ (|Q|^{1/2}; |Q|)∞. So |F(y)| ≤ C·exp(−(π/2)|y|² sin 2θ + 2π|u||y|), and sin 2θ ≥ min(sin 2ψ, sin 2β).

(c) π/2 + β ≤ θ ≤ π − ψ. Then Re(by) ≤ 0 and Re(y/b) ≤ 0, so |N(y)| ≤ (−|Q|^{1/2}; |Q|)∞ and |D(y)| ≥ (|Q̃|^{1/2}; |Q̃|)∞, and |F(y)| ≤ C·exp((π/2)|y|² sin 2θ + 2π|u||y|) with sin 2θ ≤ −min(sin 2ψ, sin 2β).

(b) π/2 − β ≤ θ ≤ π/2 + β, the closed cone i(bℝ₊ + b⁻¹ℝ₊). Then Re(by) ≤ 0, so |N(y)| ≤ (−|Q|^{1/2}; |Q|)∞, and Re(y/b) ≥ 0. Apply (i) to D(y) = (w̃; Q̃)∞, w̃ = −Q̃^{1/2}e^{2πy/b}. With log(1/|Q̃|) = 2π sin 2β/|b|² and log|w̃| = 2π|y|cos(θ − β)/|b| − π sin 2β/|b|²: (log⁺|w̃|)² ≥ (2π|y|cos(θ − β)/|b|)² − 4π²|y| sin 2β/|b|³ (if log|w̃| ≥ 0 expand the square and drop the last term; otherwise the right side is negative). So

  1/|D(y)| ≤ δ⁻²·C·exp(−π|y|² cos²(θ − β)/sin 2β + π|y|/|b|).

With θ = π/2 + t, |t| ≤ β: cos²(θ − β)/sin 2β − ½ sin 2θ = sin²(β − t)/sin 2β + ½ sin 2t = (1 − cos 2β·cos 2t)/(2 sin 2β) ≥ ½·min(tan β, sin 2β): for β ≤ π/4, cos 2β ≥ 0 and cos 2t ≤ 1 give at least (1 − cos 2β)/(2 sin 2β) = ½ tan β; for β ≥ π/4, cos 2β ≤ 0 and cos 2t ≥ cos 2β (because |2t| ≤ 2β < π) give at least (1 − cos² 2β)/(2 sin 2β) = ½ sin 2β. So |F(y)| ≤ C·δ⁻²·exp(−(π/2)·min(tan β, sin 2β)·|y|² + (π/|b| + 2π|u|)|y|). It remains to bound δ = min(1, inf_n |1 − w̃Q̃ⁿ|) below by a multiple of ρ. The n-th factor is 1 − e^ξ with ξ = (2π/b)(y − y\*) for any of its zeros y\* ∈ c_b + i·n/b + ibℤ, so dist(ξ, 2πiℤ) = (2π/|b|)·dist(y, c_b + i·n/b + ibℤ). The zeros with m ≥ 0 lie in P. Those with m ≤ −1 have Re(b·y\*) = −(m + ½)·Im(b²) ≥ ½ Im(b²), while Re(by) ≤ 0; so they are at distance at least ρ₀ = Im(b²)/(2|b|) from y. And |e^ξ − 1| ≥ c₀·min(1, dist(ξ, 2πiℤ)) for an absolute constant c₀ > 0 (for |Re ξ| ≥ 1 it is at least 1 − e⁻¹; otherwise reduce Im ξ to [−π, π] and use that (e^ξ − 1)/ξ has no zero on that compact rectangle). Hence δ ≥ c·ρ. ∎

**Theorem 120 (proved, given the inversion relation of Φ_b).** The statement of §0 item 2.

*Proof.* *The residues.* D vanishes where −Q̃^{n+1/2}e^{2πy/b} = 1 for some n ≥ 0; since e^{2πc_b/b} = −Q̃^{−1/2}, these are the points c_b + i(mb + n/b), m ∈ ℤ. There N(y) = (Q^{m+1}; Q)∞, which is 0 for m ≤ −1 and (Q)∞/(Q)_m for m ≥ 0. The derivative of the vanishing factor is −2π/b, and the other factors of D give Π_{j≠n}(1 − Q̃^{j−n}) = (−1)ⁿQ̃^{−n(n+1)/2}(Q̃)_n(Q̃)∞. So the poles of Φ_b are simple, on P, with

  Res_{y=c_b+i(mb+n/b)} Φ_b = −(b/2π)·((Q)∞/(Q̃)∞)·(−1)ⁿQ̃^{n(n+1)/2}/((Q)_m(Q̃)_n).

At such a point e^{−πiy²/2} = e^{−πic_b²/2}·Q^{m²/4+m/4}·Q̃^{−n²/4−n/4}·i^{m+n}·(−1)^{mn} and e^{2πiuy} = e^{2πiuc_b}·e^{−2πubm}·e^{−2πun/b}. The terms are bounded by C·|Q|^{m²/4}|Q̃|^{n²/4}·R₁^m R₂ⁿ, so the double sum of residues converges absolutely, and it is the product of the series of ω(Y; Q) and ω(Ỹ; Q̃) with the sign (−1)^{mn}, which is the bracket of the statement (v109 §2).

*The contour Γ(δ₁, δ₂), 0 < δ₁, δ₂ ≤ ½.* Then y₀ lies in the closed cone i(bℝ₊ + b⁻¹ℝ₊), so the cone K = y₀ + i(bℝ₊ + b⁻¹ℝ₊) lies in region (b) of the lemma, it contains P in its interior, and its boundary has a positive distance from P. By (ii) the integral over Γ converges absolutely. The lattice Λ has covolume sin 2β, so for R ≥ 1 at most c₃R points p ∈ P have R − 1 ≤ |p − y₀| ≤ R + 2. The radii r ∈ [R, R + 1] with ||p − y₀| − r| < 1/(4c₃R) for some p form a set of measure at most ½; so there is r = r(R) ∈ [R, R + 1] such that the arc A_R = K ∩ {|y − y₀| = r} has distance at least 1/(4c₃R) from P. By (ii), |F| ≤ C·R²·e^{−c₁(R−|y₀|)²+c₂(R+1+|y₀|)} on A_R, and the integral over A_R tends to 0. The residue theorem on K ∩ {|y − y₀| < r(R)} (Γ has K on its left) and R → ∞ give ∫_Γ F = 2πi·Σ_P Res.

*The contours C(y₀; θ₁, θ₂).* Choose δ₁ = δ₂ = δ so small that the apex of Γ(δ, δ) lies in the open sector above C (possible, since c_b ∈ P does). Between C and Γ there is no pole; on the arcs |y| = R between them (ii) applies with ψ = min(θ₂, π − θ₁) and ρ bounded below, since these arcs stay outside K. So the two integrals are equal. ∎

*Remarks.*

1. The cone contour Γ is the natural one for what follows: its two rays run along the two directions of the lattice, between the rows of poles.
2. The decay in the cone comes only from 1/D, whose size away from its zeros is that of a theta function; the constant ½ tan β is what is left after the factor e^{−πiy²/2}, and it tends to 0 as x approaches the positive real axis.

---

## 2. The solutions of k = 1 in the plane of y; Theorem 121

Let z(y) = −e^{−2πb(y − c_b)}, so that z(c_b + i(μb + ν/b)) = −Q^{−μ}e^{−2πiν}, and G_k(y) = Ĝ^{(k)}(z(y)).

**Lemma P91 (proved, given Theorem 87 of v86).** For k = 1, 2, 3:

- (i) G_k is meromorphic, G_k(y + i/b) = G_k(y), and G_k(y) = 1 + (z(y)/Q)·G_k(y + ib) − (z(y)/Q²)·G_k(y + 2ib).
- (ii) Its poles are at most simple and lie in P_k = c_b + ω_k + Λ, ω₁ = i(b + 1/b)/2, ω₂ = ib/2, ω₃ = i/(2b).
- (iii) G_k(c_b + i(mb + n/b)) = u_{−m} for all m, n ∈ ℤ.
- (iv) |G_k(y)| ≤ C·3^{|μ(y)|}/d(y), d(y) = min(1, dist(y, P_k)).

*Proof.* (i) z(y + i/b) = z(y) and z(y + ib) = z(y)/Q; the equation is Theorem 87 (a). (ii) By v86 §1 Remark 2 the poles of Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} lie on z ∈ Q^{ℤ+1/2}, −Q^{ℤ+1/2}, Q^ℤ. With z = −Q^{−μ}e^{−2πiν} = −e(−x(μ + ν/x)) these are μ + ν/x ∈ (ℤ + ½) + (ℤ + ½)/x, (ℤ + ½) + ℤ/x, ℤ + (ℤ + ½)/x. They are simple in z because the Appell–Lerch sums have simple poles and Hi, Tt are entire; and dz/dy ≠ 0. (iii) z = −Q^{−m} there, and on the lattice the three solutions take the values u_j (v86 §0 item 2, by Theorem 87 (b); the definition of u_j in v101). (iv) d is invariant under Λ. On the compact set −2 ≤ μ ≤ 2, 0 ≤ ν ≤ 1 there are finitely many poles, all simple, so |G_k| ≤ C₀/d there, and by periodicity on the strip −2 ≤ μ ≤ 2. Let a_j = sup{d(y)|G_k(y)| : j ≤ μ(y) < j + 1}. For μ(y) ≥ 0 the equation gives G_k(y + 2ib) = (Q²/z)(1 − G_k(y)) + Q·G_k(y + ib) with |Q²/z| = |Q|^{2+μ} ≤ 1, so a_{j+2} ≤ 1 + a_j + a_{j+1} for j ≥ 0. For μ(y) ≤ −2: |z/Q²| = |Q|^{−μ−2} ≤ 1 and a_j ≤ 1 + a_{j+1} + a_{j+2} for j ≤ −3. Hence a_j ≤ (C₀ + 1)·3^{|j|}. ∎

**Theorem 121 (proved, given Theorem 87 of v86 and the inversion relation of Φ_b).** The statement of §0 item 4; the integral and both sums converge absolutely.

*Proof.* Inside K = y₀ + i(bℝ₊ + b⁻¹ℝ₊), with 0 < δ₁, δ₂ < ½, the poles of F·G_k are the points of P (simple; G_k is finite there by (iii)) and the points of P_k with μ > −δ₁ and ν > −δ₂, which are exactly c_b + ω_k + Λ₊ since the coordinates of ω_k are 0 or ½; there F is holomorphic. No pole lies on Γ. By Lemma P90 (ii) and Lemma P91 (iv), |F·G_k| ≤ C·ρ⁻²·d⁻¹·exp(−c₁|y|² + c₂′|y|) in K, because |μ(y)| ≤ c|y| + c′. The argument of Theorem 120 goes through with radii that avoid P ∪ P_k. The residues at P are those of F times u_{−m}, which gives ℛ(u) by the computation in the proof of Theorem 120 with u_{−m} inserted in the sum over m; the series converge absolutely since |u_{−m}| ≤ C·3^m (by (iv); in fact u_{−m} = O(Q^m)). At p ∈ c_b + ω_k + Λ₊ the residue is F(p)·Res G_k, with |Res G_k| ≤ C·3^{|μ(p)|} by (iv) on a small circle and |F(p)| ≤ C·e^{−c₁|p|²+c₂|p|} by Lemma P90 (ii) (ρ is bounded below on these points). ∎

**Observation M18 (verified to 3·10⁻³¹ at one pair (x, u); not proved).** For δ₁ = δ₂ = ¾ the same formula holds with 𝒞_k the sum over all points of P_k inside the cone, that is with one more row or column or both: the coordinates run over μ ≥ −½, ν ≥ −½. (The proof would need Lemma P90 (ii) on a strip outside region (b); not written.)

*Remarks.*

1. **Three half periods.** By (ii) the three solutions of v86 correspond to the three nonzero half periods of the lattice Λ of the poles of Φ_b. The exchange b ↔ 1/b fixes ω₁ and exchanges ω₂ and ω₃; this is the permutation of Observation M4 of v86 (Theorem 91 of v89). The fourth class, ω = 0, is the lattice itself (the directions ±Q^{1/4} of v86 §1 Remark 1, whose sums have poles on the lattice).
2. **One direction.** A sum Ĝ_d in one direction d has its poles on one shifted lattice too, but it does not take the lattice values: at z = −1, −1/Q, −1/Q² it differs from u₀, u₋₁, u₋₂ by 0.065, 0.036, 0.0016 for d = 0.4 + 0.9i, x = 0.9 + 0.5i, while the mean over d and 1/d agrees to 10⁻³¹ (`factor.py`; this is Theorem 87 (b)). So a direction that varies with y, as the note suggests, is not available in the form of the sums Ĝ_d: only the means over d and 1/d interpolate the lattice values, and their poles lie on two shifted lattices unless d² ≡ d⁻² (the three solutions). For the regularised sums 𝒰_μ of v89 in a general direction I have not checked the lattice values here; v111 does (Observation M20 there, see open item 2).
3. **The integral is not the rule.** By (iii) every G_k interpolates the lattice values, and by Theorem 120 the kernel F picks out the weights of ω. But the periodicity that makes G_k a function of z forces poles on a full shifted lattice, and those inside the cone contribute.

---

## 3. The residues and the shape of the correction

**The residues of the sums in one direction (derivation; verified to 10⁻²⁶ against contour integrals around 15 poles).** With B = Q^{1/2} and Ĝ_d = ½[Hi(−ζ)𝒯̂_d(ζ) + Hi(ζ)𝒯̂_d(−ζ)], z = −ζ² (v86): the term r of the Appell–Lerch sum Θ_d(ζ) = m(−ζQ^{−1/4}, B, d) has its pole at ζ = −Q^{1/4}B^{1−r}/d. With t = r − 1 this gives, at z = −Q^{1/2−t}/d² (t ∈ ℤ),

  Res_z Ĝ_d = −(Q)∞·Q^{1/2}·(−1)^t·B^{t(t−3)/2}·d^{t−1}·Hi(Q^{1/4}B^{−t}/d)/j(d; B).

Hi(ζ) = Σ_n (−ζ)ⁿQ^{(n²+2n)/4}/(Q)_n = ω(−ζQ^{1/2}; Q). So **the function Hi of v85, v86 is the kernel function ω of k = 2** (it is the function H(ζ) = Σ ζⁿq^{n²/4}/(q)ₙ of Theorem 32 of v42, as v85 notes for Hi; v104 to v109 did not make the connection with ω), the three solutions of k = 1 are ½[ω(ζQ^{1/2})𝒯̂(ζ) + ω(−ζQ^{1/2})𝒯̂(−ζ)], and their residues are values of ω times theta constants. For d = −1 (k = 2), at y = c_b + i((m + ½)b + n/b), t = m + 1, and with dz/dy = −2πbz: the formula of §0 item 5 (**verified to 10⁻³¹**, `factor.py`).

**F on the shifted lattices (proved; a computation).** For p = c_b + i((m + a)b + (n + c)/b) with a, c ∈ {0, ½}, put M = m + a + ½, N′ = n + c + ½, ε_a = e^{2πia}, ε_c = e^{2πic}. Then e^{2πbp} = −ε_c·Q^{m+a+1/2}, e^{2πp/b} = −ε_a·Q̃^{−n−c−1/2}, p = i(Mb + N′/b), and

  F(p) = Q^{M²/4}·e^{πiMN′}·Q̃^{−N′²/4}·e^{−2πu(bM+N′/b)}·(ε_c·Q^{m+a+1}; Q)∞/(ε_a·Q̃^{−n−c}; Q̃)∞.

The two Pochhammer symbols are a function of m times a function of n (for a = ½, c = 0: (Q^{3/2}; Q)∞/(Q^{3/2}; Q)_m and Q̃^{n(n+1)/2}/(2(−Q̃; Q̃)∞(−Q̃; Q̃)_n)). The residue of G_k depends on m only. So 𝒞_k is a sum of products (function of m)·(function of n)·e^{πiMN′}, and the last factor is a sign depending on the parities, as in M17. For k = 2 this is (C₂) of §0 item 5 (**verified to 10⁻³¹** against the sum over the lattice).

*Remarks.*

1. Compared with ℛ: the series in Q of ℛ are Λ of the even and odd parts of ω, with weights Q^{m²/4}Y^m/(Q)_m on the lattice values u_{−m}. The series in Q of 𝒞₂ have the weights Q^{t²/2+t/4}(iY₀)^t/(Q^{3/2}; Q)_{t−1} on the values ω(Q^{3/4−t/2}), which grow like Q^{−t²/4}: double sums in Q without the lattice values. The series in Q̃ are not parts of ω: they have (−Q̃; Q̃)_n in the denominator. At the special values of u they are tenth order mock theta functions and false theta functions (v111, Lemma P93 and Observation M19; corrected 4 Dec 2026).
2. I have not found a relation between 𝒞_k and the remainders 𝒞\* of k = 2 (the two share only the letter).

---

## 4. What this says about the proposal

1. **The estimate.** Done: Theorem 120. Nothing is lost at infinity, without and with the family.
2. **"Let the contour select the continuation."** Each of the three solutions can be inserted, and the integral is then computed exactly. In no case is it the rule term alone: at x = 0.9 + 0.5i, u = 0.2 + 0.1i, |ℛ| = 0.0072 and |𝒞₁|, |𝒞₂|, |𝒞₃| = 0.0030, 0.0048, 0.0019; at x = 0.3 + 0.8i, u = −0.15 + 0.25i, |ℛ| = 0.0078 and |𝒞_k| = 0.0091, 0.043, 0.0025. The correction is not a multiple of one homogeneous solution: it is a sum over a quadrant of poles, and another admissible contour changes it by rows or columns of that sum (Observation M18: with Γ(¾, ¾) the corrections at the first point are 0.44, 0.21, 0.017). So the contour does not fix a regularisation that yields the rule; the hope of the note's item 5 (the correction vanishes or is the remainder) is not met in this form.
3. **A direction that varies with y.** Not available for the sums of v86 (§2 Remark 2).
4. **What the second evaluation would give.** Inserting the law of the three solutions (Theorem 91 of v89; S fixes the first and exchanges the other two) under the integral is still possible, and by the symmetry b ↔ 1/b of F it would relate ℛ + 𝒞₁ to its dual, and ℛ + 𝒞₂ to the dual of ℛ + 𝒞₃. To reach (†) one then needs the transformation of 𝒞_k as well. So the route now requires the modular behaviour of the series of §3 in exchange for that of the six remainders. (v111 identifies their dual side at the special points; 𝒞_k is then a mixed object, mock times something plus false times something, and no transformation law follows; corrected 4 Dec 2026.) I see no gain.
5. **What is gained.** M17 is a theorem. The off-lattice solutions of k = 1 and the kernel of k = 2 are built from the same function ω (§3). And there is an exact formula for the one integral in which both nomes, the kernel of k = 2 and a true solution of the equation of k = 1 occur together. Whether a kernel with zeros on the poles of G_k can replace F is the natural next question: Φ_b(y)/Φ_b(y − ω_k) has them, but no Gaussian factor is left, and its weights are not those of ω. Not examined.

My assessment: this route should not be pursued further without a new idea. (†) remains the one missing statement for k = 2, as in `docs/blr-components-theorems-v1.md` §0.5.

---

## 5. Numerics

`psi_star/v110/`, mpmath at 30 digits. x = 0.9 + 0.5i (β = 0.254) with u = 0.2 + 0.1i, and x = 0.3 + 0.8i (β = 0.606) with u = −0.15 + 0.25i.

| script, part | statement | result |
|---|---|---|
| `family.py` 1 | the inversion relation of Φ_b at four points | relative error 2·10⁻³⁰ |
| 2 | Lemma P90 (i) at 400 random (v, q) | least ratio of the two sides 3.8 (≥ 1 required) |
| 3 | Theorem 120: Γ(¼, ¼) and rays at π/7, 6π/7 against the residues and the closed form | 2·10⁻³¹ or better, \|Z\| = 0.27 and 2.1 |
| 4 | the three solutions at z = −Q^{−m}, m ≤ 8, against u_{−m}; the equation off the lattice | 5·10⁻³²; 10⁻²⁹ |
| 5 | the residues of G_k: formula of §3 against contour integrals, k = 1, 2, 3, five m | relative 3·10⁻²⁷ |
| 6 | Theorem 121: k = 1, 2, 3; two pairs (x, u) with Γ(¼, ¼) | integral − ℛ − 𝒞_k: 5·10⁻³² or better, with \|ℛ\| = 0.0072, 0.0078 and \|𝒞_k\| from 0.0019 to 0.043 |
| 6 | Observation M18: Γ(¾, ¾), first pair | 3·10⁻³¹, with \|𝒞_k\| = 0.44, 0.21, 0.017 |
| `factor.py` 1 | one direction on the lattice; the mean over d, 1/d | differences 0.002 to 0.07; 6·10⁻³² |
| 2, 3 | the residue of G₂ in closed form; (C₂) against the sum over the lattice | 6·10⁻³²; 3·10⁻³² |

In `family.py` the lattice values come from the double sum of v92 (u₀), the cone sum of k = 1 (u₋₁) and the three-term relation; the solutions are evaluated from the formulas of v86 for |Q|^{1/2} ≤ |z| < |Q|^{−1/2} and continued by the equation in its stable direction. The residues in part 6 are the closed formula, checked in part 5.

---

## 6. Open

1. (†) of v108.
2. The lattice values of the regularised sums 𝒰_μ of v89 in a general direction. Done in v111 (Observation M20 there): a regularised sum in a general direction misses the lattice values, the average over μ and Q/μ takes them.
3. Theorem 121 for general δ₁, δ₂ (Observation M18).
4. Whether 𝒞_k has a meaning: a transformation under b ↔ 1/b, or a relation to known series.
5. A kernel with zeros on the poles of G_k (§4 item 5).
6. Independent check of this addendum and of v109.

---

## 7. Scripts

`psi_star/v110/`: `family.py` (log `run_log.txt`; 21 minutes), `factor.py` (log `run_log_factor.txt`; seconds); `README.md`.
