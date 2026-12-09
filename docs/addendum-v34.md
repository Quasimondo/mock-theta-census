# Mock theta search: addendum v34 (the second Jacobi variable: 𝔉(z, y; q) for general y, and the full modular group)

Session of 28 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of v33, the formula of the type of Theorem Z for 𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)ₙ with a free second argument y. Scripts and output are in `psi_star/v34/`.

**Independent check** (Claude Opus, 28 Nov 2026, `psi_star/v34/check_v34_36.py`, own code at 20 digits: Φ_b by its product formula, the kernel integral J(v; w) and I(v) on own lines chosen by heights, own frames and own R, K, Δ_y, 𝐀_lat, Λ_lat from their definitions, own series; not `geny.py`, `lines.py`, `common.py` or `fad.py`). 
- Theorem Y at three points with c₀ ≠ 0, one of them with Re x < 0, and at κ = 0: ≤ 5·10⁻²¹.
- Theorem 26 (S) at four points: ≤ 1.3·10⁻¹⁹. The dual point is Z̃ = −T, Ỹ = w̃p, nome p², to 10⁻²¹.
- (T) to 3·10⁻²¹.
- S² gives (z, y) → (1/z, q/y), and (S∘T)³ gives (z, y) → (1/z, 1/y) with x unchanged.
- Proposition I is checked as Theorem 27 of v35; see the note there.
- The proofs were read, not re-derived.

*Results named for the map (Claude Opus, 9 Dec 2026, from the note above; nothing new was checked):* Proposition E′ was read with the proofs.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics), **derivation** (a computation whose steps are not all justified).

Notation of v12, v30: Im x > 0, b = √x, β = arg b, q = e^{2πix}, p = e^{−πi/x}; I(u) is the kernel-free state integral, H(·; r) the rank-one Nahm sum. F(z) = 𝔉(z, −q; q) and 𝒲(T) = 𝔉(−T, p; p²) are the two series of v18.

---

## 0. Summary

1. **Theorem Y (proved): the exact formula for general y.** Write z = e^{2πia} and y = −q·e^{2πic₀}. Then

     𝔉(z, y; q) = ν · [ J(a₁/b; w̃) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃·p·T·I(a₁/b)·𝔉(−p²T, w̃p; p²) ],

   with a₁ = a − c₀, w̃ = e^{2πic₀/x}, T = e^{πi(2a−1)/x}, the kernel integral J(v; w) = ∫ e^{−πis² + 2πvs}/(Φ_b(s)·(1 + e^{2πs/b}/w)) ds, and an elementary factor ν times the Faddeev dilogarithm Φ_b(iκ/b), κ = c₀ + x/2. For c₀ = 0 this is Theorem Z.
2. **The dual series is the same function.** The series on the right are 𝔉 again, at the dual point: z ↦ −T, y ↦ w̃p, q ↦ p². In the variables z = −e^{2πia₀}, y = −q^{1/2}·e^{2πiκ} the map is linear:

     S: (a₀, κ, x) ↦ (a₀/x, κ/x, −1/x).

   The three functions of v30 §4 are three points of one family: y = −q (κ = x/2), y = q^{1/2} (κ = ½), y = −q^{1/2} (κ = 0). The homogeneous solutions are the Nahm sum H in the difference variable a₁ = a − c₀, the same for all y.
3. **Theorem 26 (proved): one frame, the full group.** There is one 3 × 3 frame 𝐉(P) of q-series, P = (a, c₀, x), with

     𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹,  𝐉(T·P) = C_T·𝐉(P),

   Λ_S elementary, C_T constant, and W(P) a matrix of state integrals. S and T generate SL₂(ℤ) on x; on (a₀, κ) they generate SL₂(ℤ) together with the lattice shifts (y → yq), which act on the frame by rational matrices. S² is the reflection (z, y) → (1/z, q/y). So the restriction to Γ₀(2) in v30 to v33 was an effect of fixing y = −q.
4. **Continuation in x (proved).** W is holomorphic in (a, c₀, x) wherever the line of integration passes between the kernel poles, for x in the cut plane ℂ \ (−∞, 0]. In particular for y = −q^θ with a fixed ½ < θ < 3/2 it is holomorphic on the whole cut plane.
5. **The inverse matrix (derivation, verified).** W(Q)⁻¹ = 𝐀_lat(Q)·conj W(ρ·S̃·Q), with a rational matrix 𝐀_lat, the reflection ρ and the dual point S̃Q. So the inverse of the matrix of state integrals consists, up to elementary factors, of the reflected state integrals at the dual modulus. This answers the question of v30 §8 item 3 for general y; at y = −q itself the reflected dual point is on the boundary of the admissible set for lines through 0 (§4). Proposition I is proved in v35 (Theorem 27).
6. **Not done.** The cocycle for general elements and its domains in this setting; the continuation in c₀ beyond the admissible set (done in v35 with parallel lines: the matrix of state integrals is meromorphic in all (a, κ)); which classical q-series occur at special y.

---

## 1. Theorem Y

**Variables.** A point is P = (a, c₀, x). Put

  z = e^{2πia}, y = −q·e^{2πic₀}, a₁ = a − c₀, w̃ = e^{2πic₀/x}, T = e^{πi(2a−1)/x}, κ = c₀ + x/2.

**The kernel integral.** For a line L = e^{−iδ₀}·ℝ with 0 < δ₀ < π/2 − |β|,

  J(v; w) = ∫_L e^{−πis² + 2πvs} / (Φ_b(s)·(1 + e^{2πs/b}/w)) ds.

For w = 1 this is J(v) of v12. With w = w̃ the kernel has its poles at s_k = i·c₀/b + i·b·(k + ½), k ∈ ℤ. The line is called **admissible** for (c₀, x) if it passes between s₋₁ and s₀:

  (Adm) |Re(c₀·e^{i(δ₀−β)})| < ½·|x|·cos(β + δ₀).

Then the poles with k ≥ 0 are above L and those with k < 0 below. J(v; w̃) does not depend on the admissible line (two admissible lines have no kernel pole between them, and no pole of 1/Φ_b, as in Proposition E of v30). For fixed x the set of admissible c₀ is a union of strips through 0, hence connected. The condition (Adm) comes from integrating over lines through 0 only. v35 removes it: with parallel lines the formula holds for every κ outside one sector, and the matrix of state integrals is meromorphic in all (a, κ) (Theorem Y′, Proposition M there).

**The factor.**

  ν(a) = i·Φ_b(iκ/b)·e^{−πia}·e^{πic₀²/x − 2πiac₀/x} / (b·q^{1/8}),  Φ_b(iκ/b) = (y;q)∞/(p·w̃; p²)∞.

For c₀ = 0: Φ_b(ib/2) = (−q;q)∞/(p;p²)∞ and ν = i·P·e^{−πia}.

**Theorem Y (proved).** Let Im x > 0, a ∈ ℂ, and c₀ admissible. Then

  𝔉(z, y; q) = ν(a)·[ J(a₁/b; w̃) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃·p·T·I(a₁/b)·𝔉(−p²T, w̃p; p²) ].

Proof. Put v = a₁/b, w = w̃, X = e^{2πs/b}.

- *Residues.* At s_k: X/w = −1, so the kernel has residue −b/(2π). By the product formula, Φ_b(s_k) = (y·qᵏ; q)∞/(p·w̃; p²)∞, because e^{2πb·s_k} = e^{2πic₀}·q^{k+½} = −y·q^{k−½} and e^{2πs_k/b} = −w̃. Further e^{−πis_k² + 2πv·s_k} = e^{−πic₀²/x + 2πiac₀/x}·e^{πia}·q^{1/8}·zᵏ·q^{k(k+1)/2}. Hence 2πi·Σ_{k≥0} Res = 𝔉(z, y; q)/ν(a).
- *The upper route.* For c₀ near 0 the proof of (A↑) in v12 §2 applies with the kernel 1/(1 + X/w): the contour is moved to the right of the line of kernel poles, where 1/(1 + X/w) = Σ_{j≥1} (−1)^{j−1}·wʲ·X^{−j}. This gives

    J(v; w) = 𝔉(z, y; q)/ν(a) − G(w),  G(w) := Σ_{j≥1} (−w)ʲ·I(v − j/b).
- *The sum G.* Put I_m = I(v + m/b) and T₁ = p·e^{2πiv/b}. By (B1) of v12, I_{m−1} = T₁·p^{−2m}·(I_m + I_{m+1}/p). Inserting this for m = −j gives G(w) = −w·I₋₁ + w²·T₁·p·I₀ + w·T₁·(wp − 1)·G(wp²). G is an entire function of w (the I(v − j/b) decay like a Gaussian in j, Theorem C), so iteration converges and

    G(w) = −w·I₋₁·Σ_k (−wT₁)ᵏ·p^{k²+k}·(wp;p²)_k + w²·p·T₁·I₀·Σ_k (−wT₁p²)ᵏ·p^{k²+k}·(wp;p²)_k.

  The two sums are 𝔉(−wT₁, wp; p²) and 𝔉(−wT₁p², wp; p²), and for v = a₁/b, w = w̃ one has w·T₁ = T.
- *Continuation.* Both sides are meromorphic in c₀ on the connected set of admissible c₀. In that set ν has no zero, and poles only at c₀ = n + ½, n ≥ 0 (see the remark below); there the bracket vanishes, and the formula holds as a limit. ∎

Remarks.

- **The dual arguments.** The dual series are 𝔉(Z̃, Ỹ; p²) with Z̃ = −T and Ỹ = w̃·p, and 𝔉(Z̃·p², Ỹ; p²). Neither Z̃ nor Ỹ mixes a and c₀: Z̃ = −e^{2πi(a−½)/x}, Ỹ = p·e^{2πic₀/x}.
- **The homogeneous terms** I(a₁/b), I((a₁−1)/b) are those of v12 at a₁ = a − c₀: by Theorem C they are bilinear in H(±e^{πia₁}; q) and H(·; p²). On the q-side the Nahm sum depends on z/y only: e^{2πia₁} = −zq/y.
- **Where the formula lives.** The admissible set contains all κ = t·x with 0 < t < 1 (y = −q^{t+½}) and a neighbourhood of these. Outside it the kernel integral over a line through 0 has to be continued in w across the line, which adds residues; this was not worked out here. v35 uses parallel lines instead (Theorem Y′ there).
- **Zeros and poles of ν (proved).** Φ_b(iκ/b) has its poles at κ = (m + ½)·x + n + ½ (there y = q^{m+1}) and its zeros at κ = −(m + ½)·x − n − ½ (there y = q^{−m}, where the series 𝔉 is a polynomial in z), m, n ≥ 0. Inserting c₀ = κ − x/2 into (Adm): no zero is admissible, and a pole only for m = 0, that is c₀ = n + ½, y = q.

---

## 2. One frame and the full group

**The frame.** With ζ₁ = e^{πia₁} and μ = e^{−2πic₀}·q^{−3/4}/ζ₁:

  𝐉(P) = [ 1, 𝔉(z, y; q), 𝔉(zq, y; q) ; 0, H(ζ₁), μ·H(ζ₁q^{1/2}) ; 0, H(−ζ₁), −μ·H(−ζ₁q^{1/2}) ].

For c₀ = 0 this is the q-frame of v30. The first row satisfies 𝔉(z) = 1 + zq·𝔉(zq) − zqy·𝔉(zq²), the equation L_y of the family; the other two rows, multiplied by a Gaussian, are its homogeneous solutions.

**The matrix of state integrals.**

  𝐒_y(P) = [ 1, 𝒥(a), 𝒥(a+x) ; 0, 𝒾₀(a), 𝒾₀(a+x) ; 0, 𝒾₁(a), 𝒾₁(a+x) ],  𝒥(a) = ν(a)·J(a₁/b; w̃), 𝒾₀(a) = ν(a)·I(a₁/b), 𝒾₁(a) = ν(a)·I((a₁−1)/b).

**The action.** S·P := ((a − ½)/x + ½, (c₀ + ½)/x + ½, −1/x) and T·P := (a, c₀, x + 1). In terms of the functions: S sends (z, y, q) to (−T, w̃p, p²), and T leaves z, y, q unchanged. In the variables a₀ = a − ½, κ = c₀ + x/2, that is z = −e^{2πia₀}, y = −q^{1/2}·e^{2πiκ}:

  S: (a₀, κ, x) ↦ (a₀/x, κ/x, −1/x),  T: (a₀, κ, x) ↦ (a₀, κ + ½, x + 1).

**Elementary matrices.** With ζ̃₁ = e^{πia₁/x}:

  R = [ 1, 0, 0 ; 0, 0, −w̃ ; 0, w̃pT, 0 ],  K = [ 1, 0, 0 ; 0, k, −k ; 0, k, k ] with k = −1/(2·w̃·p^{1/2}·ζ̃₁),  Δ_y = diag(1, δ_y, δ_y) with δ_y = ν(a)·c·e^{−πia₁²/(2x)},

c the constant of Theorem C. Put W(P) := R(P)·𝐒_y(P).

**Theorem 26 (proved).** For Im x > 0, a ∈ ℂ, c₀ admissible:

- (S) K(P)·𝐉(S·P)·R(P)·𝐒_y(P) = Δ_y(P)·𝐉(P), that is 𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹ with Λ_S = K⁻¹·Δ_y;
- (T) 𝐉(T·P) = C_T·𝐉(P), with the constant matrix C_T of Theorem 21;
- det 𝐒_y ≠ 0.

Proof. (S) *Rows 2, 3 of 𝐒_y.* 𝒾₀(a) = [ν(a)/(i·P·e^{−πia₁})]·𝒾₀^{v30}(a₁), and ν(a + x)/ν(a) = q^{−1/2}·e^{−2πic₀}. So the lower block of 𝐒_y is [ν(a)/(iPe^{−πia₁})]·B(a₁)·diag(1, e^{−2πic₀}), B the block of v30. By Theorem 20 at a₁ it equals δ_y·M̃(a₁) times the lower block of 𝐉(P) (the factor e^{−2πic₀} is the one in μ).

*Row 1.* Theorem Y at a and at a + x (T and w̃ do not change): (1, 𝒥(a), 𝒥(a+x)) = (1, 𝔉(z), 𝔉(zq)) + w̃·𝔉₁·(row 3) − w̃pT·𝔉₂·(row 2), with 𝔉₁ = 𝔉(−T, w̃p; p²), 𝔉₂ = 𝔉(−p²T, w̃p; p²).

*Together,* as in Theorem 20: 𝐉̃_y·𝐒_y = Δ_y·𝐉(P) with 𝐉̃_y = [ 1, w̃pT·𝔉₂, −w̃·𝔉₁ ; 0, M̃(a₁)⁻¹ ].

*The dual frame is the frame at S·P.* At S·P the nome is p² (with (p²)^{1/4} = p^{1/2}), the first row is (1, 𝔉₁, 𝔉₂), the Nahm variable is ζ̃₁p (because the a₁ of S·P is (a₁ − 1)/x), and μ becomes μ̃ = −p^{−3/2}/(w̃ζ̃₁). Multiplying 𝐉(S·P) by R from the right gives the first row of 𝐉̃_y and the rows (0, ±μ̃w̃pT·H̃(±ζ̃₁p²), −w̃·H̃(±ζ̃₁p)); half their difference and half their sum are (0, μ̃w̃pT·H̃_e(ζ̃₁p²), −w̃·H̃_o(ζ̃₁p)) and the same with e, o exchanged. Since μ̃·p·T = −p^{1/2}·ζ̃₁, these are −w̃p^{1/2}ζ̃₁ times the rows of M̃(a₁)⁻¹ (v30 §2.1). This is K·𝐉(S·P)·R = 𝐉̃_y.

(T) As in Theorem 21: y = −q·e^{2πic₀} does not change, and the factors i^{m²} act on H and on q^{−3/4} as there. The determinant is δ_y² times those of 𝐉 and 𝐉̃_y⁻¹, which are monomials. ∎

**Corollary (the group; proved).**

- S² is the reflection: S²·P = (1 − a, −c₀ − x, x), that is (z, y) ↦ (1/z, q/y); S⁴ = 1.
- (S∘T)³ = S²∘τ, where τ is the lattice shift κ ↦ κ + 1 + x, that is y ↦ yq.
- So S and T act on x as SL₂(ℤ), and the relation (S∘T)³ = S² of that group holds on (a₀, κ) only up to a shift of κ by the lattice ℤ + ℤx. Shifts of κ by 1 do not change y. The shift y → yq acts on the first row of the frame by a rational matrix, because 𝔉(z, yq; q) = (𝔉(z/q, y; q) − 1)/(z(1 − y)); the shift z → zq acts by the companion matrix of L_y.
- The three "types" of v30 §4 are the points κ = x/2 (y = −q), κ = ½ (y = q^{1/2}), κ = 0 (y = −q^{1/2}) of one family: S exchanges the first and the second (κ = x/2 ↦ ½, and ½ ↦ 1/(2x), which is the first type for the nome p²), T exchanges the second and the third (κ and κ + 1 give the same y) and fixes the first, and S fixes the third.

Proof. Direct computation with the two maps. For the contiguity: (yq;q)ₙ = (y;q)ₙ₊₁/(1 − y). ∎

Remarks.

- **What changes against v30 to v33.** There the dual frame was a different function, and only elements of Γ₀(2) led back to the q-frame. Here every element of SL₂(ℤ) relates the frame to itself at another point, with a cocycle built from W and the rational shift matrices. The results of v30 to v33 are the case c₀ = 0.
- **The most symmetric point** is κ = 0, y = −q^{1/2}, fixed by S. It lies on the boundary of the admissible set for lines through 0 (a kernel pole on the line), so the plain formula over such a line does not apply there. v35 removes (Adm) by using parallel lines.

---

## 3. Continuation in x

**Proposition E′ (proved).** J(v; w̃) is holomorphic in (v, c₀, x) on the set of all x ∈ ℂ \ (−∞, 0] and c₀ for which some line is admissible. Hence W(P) is meromorphic in (a, c₀, x) there, with poles only at the poles of Φ_b(iκ/b).

Proof. As Proposition E of v30: Lemma E bounds 1/Φ_b on the line locally uniformly, and 1/(1 + e^{2πs/b}/w̃) is bounded on an admissible line locally uniformly in (c₀, x). ∎

**Corollary (proved).** Let 0 < t < 1 and y = −q^{t+½} (that is c₀ = (t − ½)·x, κ = t·x). Then every line is admissible for every x in the cut plane, and the three integrals in W(P) are holomorphic in x on ℂ \ (−∞, 0] for fixed a. W(P) itself is holomorphic there for t ≤ ½; for t > ½ the factor Φ_b(iκ/b) has poles at the real points x = (2n + 1)/(2t − 1), n ≥ 0, where y = q. The dual second argument is Ỹ = −p·e^{2πit}, of modulus |p|.

Proof. Re(c₀·e^{i(δ₀−β)}) = (t − ½)·|x|·cos(β + δ₀). The poles: κ = (m + ½)·x + n + ½ with κ = t·x and x not negative forces m = 0. ∎

So the continuation of the matrix of state integrals across the positive real axis, which v30 proved for y = −q, holds for the family y = −q^θ, ½ < θ < 3/2 (up to the poles named), and locally in c₀ in general.

---

## 4. The inverse matrix

Let ρ(a, c₀, x) = (−ā, −c̄₀, −x̄). The coefficients of all series in 𝐉 are real, so 𝐉(P) = conj 𝐉(ρP). Let S̃·Q = ((a − ½)/x + ½, (c₀ + ½)/x − ½, −1/x) (the point S·Q with c₀ lowered by 1, which does not change y), and

  𝐀_lat(Q) = [ 1, q/y, (q/y)² ; 0, 1 − q/y, −(q/y − 1)·q/y ; 0, (q/y − 1)·zq, (q/y − 1)·(zq²/y − 1) ],

the matrix of the lattice shift (z, y) → (zq, y/q): (1, 𝔉(zq, y/q), 𝔉(zq², y/q)) = (1, 𝔉(z, y), 𝔉(zq, y))·𝐀_lat (proved: 𝔉(zq, y/q) = 1 + zq²·(1 − y/q)·𝔉(zq², y), and L_y).

**Proposition I (a derivation here, verified, see §5; proved in v35: Theorem 27 there).** Let Im x > 0, and let Q and ρ·S̃·Q both be admissible. Then

  conj W(ρ·S̃·Q) · W(Q) · 𝐀_lat(Q) = 1,  that is  W(Q)⁻¹ = 𝐀_lat(Q)·conj W(ρ·S̃·Q).

Derivation. Theorem 26 (S) at Q, and its complex conjugate at ρ·S̃·Q, give 𝐉(Q⁺) = L·𝐉(Q)·W(Q)⁻¹·[conj W(ρS̃Q)]⁻¹ with Q⁺ = (a + x − 1, c₀ − x, x) and an elementary matrix L of block form (the point ρ·S·ρ·S̃·Q is Q⁺). The frame at Q⁺ is the frame at Q after the lattice shift: its first row is the first row of 𝐉(Q)·𝐀_lat, and its lower rows are combinations of the lower rows of 𝐉(Q)·𝐀_lat, by the equation of H; so 𝐉(Q⁺) = Λ_lat·𝐉(Q)·𝐀_lat with an elementary Λ_lat of block form. The claim is equivalent to L = Λ_lat. I did not write out the lower rows of this identity; they are an identity between elementary functions. Numerically the product is the identity at three points.

What it says. The entries of W(Q)⁻¹ (in particular the Casoratians of the kernel integral with the kernel-free integrals, divided by the determinant) are single state integrals: the complex conjugates of the state integrals at the reflected dual point, whose modulus is conj(1/x), times rational factors. For y = −q itself the reflected dual point lies on the boundary of the admissible set for lines through 0, so with such lines the statement for the matrix 𝐒 of v30 needs the continuation of J(v; w) in w. v35 removes (Adm) and proves Proposition I (Theorem 27 there).

---

## 5. Numerical checks (verified; `psi_star/v34/h1_geny.py`, `run_log.txt`)

| check | result |
|---|---|
| Theorem Y at six points (c₀ = 0; four with \|c₀\| ≤ 0.15, one of them with Re x < 0; y = q^{1/2} at x = 1.2 + 0.5i), 25 digits | ≤ 6·10⁻²⁶ |
| Theorem 26 (S): max\|K·𝐉(S·P)·R·𝐒_y − Δ_y·𝐉(P)\|, four points | ≤ 5·10⁻²⁴ |
| the dual point: Z̃ = −T, Ỹ = w̃p | ≤ 3·10⁻²⁵ |
| Theorem 26 (T), two points | ≤ 5·10⁻²⁵ |
| the lattice shift, first row of 𝐉(Q⁺) = first row of 𝐉(Q)·𝐀_lat | ≤ 3·10⁻²⁶ |
| S²: (z, y) → (1/z, q/y); (S∘T)³: (z, y) → (1/z, 1/y) | ≤ 4·10⁻²⁵ |
| Proposition I at three points: max\|conj W(ρS̃Q)·W(Q)·𝐀_lat − 1\| (entries of W up to 8·10⁴, 2·10³, 4·10⁵) | 5·10⁻¹⁷, 3·10⁻²⁰, 8·10⁻¹⁴ |
| Proposition E′: first row of 𝐒_y for c₀ = 0.04 + 0.02i in double precision against 20-digit quadrature | ≤ 2·10⁻¹⁴ |
| the same: negative Fourier modes on circles around x₀ = 0.5 and 1 | ≤ 2·10⁻¹⁵ |
| y = −q^{1.3}: negative Fourier modes on circles around 0.5 (radius 0.3) and 0.25 (radius 0.15) | ≤ 6·10⁻¹⁴ |

A numerical remark. The angle of the line has to be chosen for each point: admissibility wants a small angle at some points, the Gaussian decay a large one. `geny.py` takes the largest of 0.4, 0.35, …, 0.1 that is admissible with a clear margin.

---

## 6. Open

1. The cocycle Ω_g for general g ∈ SL₂(ℤ) in this setting, with the lattice shifts, and its domain. The Euclidean argument of v33 should apply (every S at a positive modulus), but the admissible sets along the word have to be controlled.
2. The continuation of J(v; w) in w beyond the admissible set (residues of the crossed kernel poles), in particular at the symmetric point y = −q^{1/2} and at the reflected dual point of y = −q. Done in v35 (Theorem Y′, Proposition M there): with parallel lines the formula holds for every κ outside one sector, and the matrix of state integrals is meromorphic in all (a, κ).
3. A written proof of Proposition I (the identity L = Λ_lat). Done in v35 (Theorem 27).
4. Which classical q-series are values of 𝔉(z, y; q). The poles of Φ_b(iκ/b) are at y = q, q², …; these points, and y = q^{1/2}, −q^{1/2}, deserve a look.
5. The natural boundary and the Taylor series at 0 (v33) for general y.

---

## 7. Scripts (`psi_star/v34/`)

- `h1_geny.py [a b c d e]`: the checks of §5 (about 8 minutes).
- `geny.py`: 𝔉, the kernel integral J(v; w), the class `Pt` of a point with its dual point, the frame, 𝐒_y, R, K, Δ_y, and the choice of the line.
- `npint.py`, `fad.py`, `common.py`, `a1_formula.py`: from v30, unchanged. `run_log.txt`, `README.md`.
