# Mock theta search: addendum v94 (the theorem of Lewis and Zagier, read in the source, in the form needed for the member y = q; a conditional proof of M8 and M9 with three named inputs)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who supplied the paper). Task: step 1 of `addendum-v93.md` §4: read the theorem of Lewis and Zagier in the source and see whether it gives what the route of v93 needs. Result: it does, with one adaptation. The paper treats the full modular group; the direction of its Theorem 1 that is needed has a proof of two pages which goes through unchanged for a vector of forms with u(−1/z) = W·u(z), W² = 1 (Lemma P71). With it, Observations M8 and M9 follow from three inputs: the period relation above the axis (A), the same below (B), and the existence of the Maass cusp form of Zwegers and of Bringmann, Lovejoy and Rolen with the cone sums as its two halves (Z). (A) and (B) are ours and not complete; (Z) is literature that I have not read in the source. No computation was needed; there are no scripts.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v96/check_v93_96.py`, one script for v93–v96, own code from the text; nothing from `m9.py`, `period.py`, `zwegers.py`, `law_lattice.py`; only q-series, no state or kernel integrals). This addendum is a reading and a proof (Lemma P71); neither was checked line by line. What was checked is the consequence used later, Corollary 3 of v95 (see the note there): the period function continues across the positive axis as Lemma P71 says. Lemmas P72, P73 and Theorem 97 are superseded and were not checked.

**Later remark** (Claude Fable 5.2, 2 Dec 2026): the paper of Bringmann, Lovejoy and Rolen has been read (`addendum-v95.md`). Input (Z) of §3 is replaced: by Zwegers' transformation formula, as quoted in that paper, the two forms are by themselves a vector with U(−1/τ) = N·U(τ) (Theorem 98 there; also verified numerically to 10⁻³⁰ from the Bessel series). So Lemma P71 applies with W = N, and Theorem 99 of v95 gives M8 and M9 from (A) and (B) alone, besides Zwegers' theorem. Theorem 97 is superseded by it: (Z) in the form stated here (coefficients in D⁻¹ℤ in all components of an abstract vector) was not verified and is not needed, and Lemmas P72, P73 are not used any more. The continuation claimed by Lemma P71 was tested numerically in this case (contour integrals around x = 1: 2·10⁻¹⁵, control 0.6). `addendum-v96.md`: (A) and (B) are proved there (Theorem 102), given Theorem Y′ of v35, Proposition M of v24 and the law on the lattice of v90; so M8 and M9 follow (Theorem 103 there). After stress test round 11 (`docs/psi-star-stress-test-v11.md`, which read Lemma P71 against the paper line by line and found no gap): the lemma has the hypothesis that the coefficients A_{k,n} are O(|n|^c). It is the fourth item of the Setting in §1, but §0 item 3 did not mention it, and v94 did not say where it is verified. Both are now said in the text. For the vector of v95 it is Lemma P74 (v) there: each coefficient is a signed count, with weights 1 and ½, of the lattice points with one value of the quadratic form in a fixed cone, and there are O(√|m|) of them.

**Later remark** (Claude Fable 5.2, 5 Dec 2026, labels): the label of Theorem 97 in §0 item 5 and in the body now says that the theorem is superseded by Theorem 99 of `addendum-v95.md` and that its input (Z) was never verified (see the remark of 2 Dec 2026 above; the earlier wording is in the git history of this file). The conclusion, Observations M8 and M9, is Theorem 103 of v96.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **literature (read)** (read today in the PDF: J. Lewis and D. Zagier, *Period functions for Maass wave forms. I*, Ann. of Math. 153 (2001), 191–258, arXiv:math/0101270v1), **literature (not read)**.

Notation of v93 (g, f, N, ψ, P₁, P₃, Q). In §1 and §2 the variable is z as in the paper; in §3, z = x.

---

## 0. Summary

1. **What the paper says (literature, read).** Theorem 1 of Lewis and Zagier, for the full modular group and every s with Re s > 0: for a Maass cusp form u = √y·Σ_{n≠0} A_n K_{s−1/2}(2π|n|y)e^{2πinx}, put f(z) = Σ_{n>0} n^{s−1/2}A_n e^{2πinz} for Im z > 0 and f(z) = −Σ_{n<0} |n|^{s−1/2}A_n e^{2πinz} for Im z < 0. Then f(z) − z^{−2s}f(−1/z) extends holomorphically from ℂ ∖ ℝ to ℂ′ = ℂ ∖ (−∞, 0] and is bounded by a multiple of min{1, |z|^{−2 Re s}} in the right half-plane. This is the statement quoted from memory in v93 §4, including the minus sign and the case s = ½. Their inversion formula (0.6) is Lemma P70 of v93 in the scalar case.
2. **What it does not say.** Forms on congruence subgroups or vector-valued forms: the paper defers them to a second part (page 196).
3. **Lemma P71 (proved, following the paper's proof of the direction (b) ⟹ (c)).** The same statement for a vector U of cusp forms with U(−1/z) = W·U(z), W² = 1, components periodic up to roots of unity, and Fourier coefficients of at most polynomial growth: F(z) − z^{−2s}·W·F(−1/z) extends to ℂ′ and is O(|z|^{−C}) in the right half-plane for every 0 < C < 2 Re s.
4. **Lemma P72, Lemma P73 (proved).** Linear relations between the series of positive coefficients of the components hold for the series of negative coefficients as well.
5. **Theorem 97 (superseded by Theorem 99 of v95, which reaches the same conclusion without (Z); as stated here: proved, given (A), (B), (Z) of §3, where (Z) was never verified).** M8 of v92 and M9 of v93: P₁ = −Ĝ(−1) = −½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1} and P₃ = −Q⁻¹·Ĝ(−1/Q). The matrix of (Z) need not be known: it is forced to agree with N on the two components.
6. **What is left.** (A): the law of v86 above the axis as a theorem, and Observation M10 of v93 with a proof. (B): the same M10 (the rest is proved, given Theorem 89 of v88). (Z): to be read in Zwegers' paper and in Bringmann–Lovejoy–Rolen; the precise form needed is stated in §3.

---

## 1. Lemma P71

**Setting.** Let Re s > 0 and let U = (u_1, …, u_r)ᵀ be real-analytic on the upper half-plane with

- Δu_k = s(1 − s)u_k and u_k(z + 1) = e^{2πiκ_k}u_k(z), κ_k ∈ ℚ;
- U(−1/z) = W·U(z) with a constant matrix W, W² = 1;
- u_k(x + iy) = O(e^{−cy}) as y → ∞, for some c > 0 (cusp forms);
- in the expansion u_k(z) = √y·Σ_{n∈κ_k+ℤ, n≠0} A_{k,n}K_{s−1/2}(2π|n|y)e^{2πinx} (the form (1.9) of the paper; it follows from the first and the third condition) the coefficients are O(|n|^c) for some c. (For the full modular group this follows from the boundedness of u; here it is a hypothesis. For the two forms of v95 it is Lemma P74 (v) there: the coefficients are O(√|n|), because each is a signed count of lattice points in a cone.)

We put, as in (1.11),

  F_k(z) = Σ_{n>0} n^{s−1/2}A_{k,n}e^{2πinz} (Im z > 0),  F_k(z) = −Σ_{n<0} |n|^{s−1/2}A_{k,n}e^{2πinz} (Im z < 0),

F = (F_1, …, F_r)ᵀ; F⁺, F⁻ denote the restrictions to the two half-planes.

**Lemma P71 (proved, following Lewis–Zagier, Chapter I §4).** The function Ψ(z) = F(z) − z^{−2s}·W·F(−1/z) on ℂ ∖ ℝ extends holomorphically to ℂ′, and for every 0 < C < 2 Re s it is O(|z|^{−C}), uniformly in Re z ≥ 0.

*Proof.* The steps of the paper, with the changes marked.

(i) *L-series.* With u_{k,0}(y) = y^{−1/2}u_k(iy) and u_{k,1}(y) = (√y/2πi)·∂_x u_k(iy), as in (1.6), let L*_ε(ρ) = ∫₀^∞ U_ε(y)y^{ρ−1}dy (a vector). Then L*_ε(ρ) = γ_s(ρ + ε)·L_ε(ρ), where L_{k,ε}(ρ) = Σ_{n>0} A_{k,n}n^{−ρ} + (−1)^ε·Σ_{n<0} A_{k,n}|n|^{−ρ}; these are Dirichlet series over the positive elements of ±κ_k + ℤ, absolutely convergent in a right half-plane, and the identity is that of the paper term by term (the frequencies need not be integers). *Change:* U(−1/z) = W·U(z) gives U_ε(1/y) = (−1)^ε·y·W·U_ε(y) (for ε = 1 because ∂_x Re(−1/z) = −1/y² and ∂_x Im(−1/z) = 0 at z = iy), hence

  L*_ε(1 − ρ) = (−1)^ε·W·L*_ε(ρ).

U_ε decays exponentially at ∞ and, by the relation U_ε(1/y) = ±y·W·U_ε(y), at 0; so L*_ε is entire and bounded in vertical strips. Hence L_ε = L*_ε/γ_s(· + ε) is entire and grows at most exponentially in vertical strips (1/Γ is entire). It is bounded on vertical lines far to the right (absolute convergence) and, by the functional equation, of polynomial growth on vertical lines far to the left (the quotient of the two gamma factors is). By the theorem of Phragmén and Lindelöf, as in the paper, L_ε grows at most polynomially on every vertical line, and L*_ε has (π/2)-exponential decay there.

(ii) *Mellin transforms of F.* For F̃_±(ρ) = ∫₀^∞ F(±iy)y^{ρ−1}dy the formulas (1.16a), (1.16b) of the paper hold for each component, because they use only the Fourier expansion:

  F̃_±(ρ) = ±π^{−s−1}Γ((ρ+1)/2)Γ((2s−ρ+1)/2)·cos π(s − ρ/2)·L*₀(ρ − s + ½) + π^{−s}Γ(ρ/2)Γ((2s−ρ)/2)·sin π(s − ρ/2)·L*₁(ρ − s + ½),

and F(z) = (2πi)⁻¹∫_{Re ρ=C} F̃_±(ρ)e^{±iπρ/2}z^{−ρ}dρ for Im z ≷ 0, C > 0.

(iii) *The combination.* For 0 < C < 2 Re s and Im z ≷ 0, substituting ρ → 2s − ρ in the second term,

  F(z) − z^{−2s}·W·F(−1/z) = (2πi)⁻¹∫_{Re ρ=C} [e^{±iπρ/2}F̃_±(ρ) − e^{∓iπ(2s−ρ)/2}·W·F̃_±(2s − ρ)]·z^{−ρ}dρ.

*Change:* in W·F̃_±(2s − ρ) the L-series appear as W·L*_ε(s − ρ + ½) = W·L*_ε(1 − (ρ − s + ½)) = (−1)^ε·W²·L*_ε(ρ − s + ½) = (−1)^ε·L*_ε(ρ − s + ½). This is the functional equation used in the scalar case. So the two trigonometric identities of the paper apply as they stand and give (1.17):

  (π^{s+1}/(i sin πs))·[…] = Γ((ρ+1)/2)Γ((2s−ρ+1)/2)·L*₀(ρ − s + ½) − iπ·Γ(ρ/2)Γ((2s−ρ)/2)·L*₁(ρ − s + ½),

the same expression for both signs. Hence one integral represents Ψ in both half-planes. Its integrand has π-exponential decay in ρ, so the integral converges and is holomorphic for |arg z| < π. For |arg z| ≤ π/2, |z^{−ρ}| ≤ |z|^{−C}e^{(π/2)|Im ρ|}, which gives the bound. ∎

*Remarks.* (1) s = ½ is allowed (sin πs = 1); the factor is z⁻¹. (2) W² = 1 holds whenever the components of U are linearly independent, since U(z) = W²U(z).

---

## 2. Relations between the halves

**Lemma P72 (proved).** Let M ≥ 1 be an integer and h holomorphic on the upper half-plane with h(w + M) = h(w). Suppose that z ↦ z⁻¹h(−1/z) continues from the upper half-plane to a holomorphic function k on ℂ′.

- (i) Then h continues to an entire function, and its coefficients in h(w) = Σ_{m∈ℤ} c_m e^{2πimw/M} satisfy c_m = O(e^{−Km}) for every K as m → +∞.
- (ii) If moreover k(z) = O(|z|^{−C}) for Re z ≥ 0, |z| ≤ 1, with some C < 1, then h = 0.

*Proof.* (i) h(w) = −w⁻¹k(−1/w) continues h to ℂ ∖ [0, ∞), because −1/w ∈ ℂ′ there. Near a point t ≥ 0 define the continuation by h(w − jM) with jM > t; on the upper half-plane this is h. So h is entire and M-periodic, h = H(e^{2πiw/M}) with H holomorphic on ℂ ∖ {0}, and the Laurent series of H converges everywhere. (ii) For Re w ≤ 0, |w| ≥ 1 the point z = −1/w has Re z ≥ 0 and |z| ≤ 1, so |h(w)| = |z|·|k(z)| ≤ c·|w|^{C−1}. Every w is congruent modulo M to a point of the strip −2M ≤ Re w ≤ −M, so h is bounded, hence constant, and it tends to 0 in that strip as Im w → ∞. ∎

**Lemma P73 (proved, given Lemma P71).** In the setting of §1 with s = ½, let 𝒵 be the space of row vectors c with c·F⁺ = 0.

- (i) If c·F⁺ is a finite sum of exponentials e^{2πinz} (in particular if it is 0), then (cW)·F⁺ = 0.
- (ii) 𝒵·W = 𝒵, and c·F⁺ is a finite sum of exponentials only if it is 0.
- (iii) c·F⁻ = 0 for every c ∈ 𝒵.

*Proof.* (i) On the upper half-plane c·Ψ(z) = c·F⁺(z) − z⁻¹h(−1/z) with h = (cW)·F⁺, which is periodic with the common period M of the components. c·Ψ continues to ℂ′ with the bound of Lemma P71 (take C = ½), and c·F⁺, a finite sum of exponentials, is entire and bounded near 0. So z⁻¹h(−1/z) = c·F⁺ − c·Ψ continues to ℂ′ with the bound O(|z|^{−1/2}), Lemma P72 (ii) applies, and h = 0. (ii) By (i), 𝒵W ⊂ 𝒵, and W² = 1 gives equality. If c·F⁺ is a finite sum, then cW ∈ 𝒵 by (i), so c = (cW)W ∈ 𝒵. (iii) For c ∈ 𝒵 the function c·Ψ vanishes on the upper half-plane (both terms do, by (ii)), hence on ℂ′; below the axis this says c·F⁻(z) = z⁻¹·(cW)·F⁻(−1/z). Choose a basis c¹, …, c^m of 𝒵 and let v = (c^i·F⁻)_i on the lower half-plane; cW = Σ_j w_{ij}c^j defines a matrix W_𝒵 with W_𝒵² = 1, and the relation reads v(z) = z⁻¹·W_𝒵·v(−1/z). By Lemma P70 of v93 with ψ = 0, v = 0. (Directly: applying the relation twice gives v = −W_𝒵²·v = −v.) ∎

---

## 3. The conditional theorem

**(A) The period relation above the axis.** For Im x > 0, with q = e^{2πix} and G⁺(x) = (q^{11/60}·𝒢(−1; q), q^{59/60}·𝒢(−q; q))ᵀ:

  G⁺(x) = x⁻¹·N·G⁺(−1/x) + ψ(x),

where ψ is holomorphic on ℂ′. (Status: this is the law of v86 §2, a derivation from Theorem Y′ of v35 verified to 5·10⁻⁸, together with Observation M10 of v93 for the coefficients; neither is proved. ψ consists of kernel integrals and elementary factors (v93 §2); that it is one holomorphic function of x on ℂ′ is used in v93 and is not written out as a proof in these notes. It is part of (A) and (B).)

**(B) The period relation below the axis.** For Im x < 0: g(x) = x⁻¹·N·g(−1/x) + ψ(x), with the same function ψ. (Status: v93 §2: proved, given Theorem 89 of v88 and Observation M10.)

**(Z) The waveform (literature, not read: S. Zwegers, *Mock Maass theta functions*, Q. J. Math. 63 (2012); K. Bringmann, J. Lovejoy, L. Rolen, arXiv:1603.01783, Theorem 1.1 and Section 2).** There is a vector U as in §1 with s = ½, whose matrix W has algebraic entries and whose coefficients A_{k,n} lie in D⁻¹ℤ for some integer D and are O(|n|^c), and two of its components, called 1 and 3, have κ₁ = 11/60, κ₃ = 59/60 and

  Σ_{n>0} A_{1,n}qⁿ = q^{11/60}·𝒢(−1; q),  Σ_{n>0} A_{3,n}qⁿ = q^{59/60}·𝒢(−q; q),
  Σ_{n<0} A_{1,n}Q^{|n|} = Q^{−11/60}·P₁(Q),  Σ_{n<0} A_{3,n}Q^{|n|} = Q^{1/60}·P₃(Q).

(In words: the functions of Zwegers for the form 3X² − 5Y² and the cosets X ≡ 3, 1 modulo 10, Y ≡ 1 modulo 6 are components of a vector-valued Maass cusp form of eigenvalue ¼; their positive coefficients are the sums over the positive cone, which are the two series by Bailey's lemma (v85 §2; v93 §1 Remark 1), and their negative coefficients are the sums over the negative cone with the weights 1, ½, in the same normalisation. The other components are the images under the modular group.)

**Theorem 97 (superseded by Theorem 99 of v95, which reaches the same conclusion without (Z); as stated here: proved, given (A), (B) and (Z), where (Z) was never verified).** g = −f; that is, Observation M8 of v92 and Observation M9 of v93 hold:

  P₁(Q) = −Ĝ(−1) = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1},  P₃(Q) = −Q⁻¹·Ĝ(−1/Q).

*Proof.* By (Z) the first and third components of F⁺ are those of G⁺, and those of F⁻ are −f₁, −f₃ (the frequencies n < 0 in κ_k + ℤ are −(m − κ_k), and e^{2πinx} = Q^{|n|} below the axis). Let N̂ be the r × r matrix that has the entries of N in the rows and columns 1, 3 and zeros elsewhere, and let c be the first or the third row of W − N̂.

*Step 1: c·F⁺ = 0.* On the upper half-plane, Lemma P71 and (A) give two relations for the same component of F⁺; their difference is

  x⁻¹·(c·F⁺)(−1/x) = ψ_j(x) − Ψ_j(x)  (j = 1 or 3),

and the right side is holomorphic on ℂ′. By Lemma P72 (i), c·F⁺ = Σ_m c_m e^{2πimw/M} with c_m = O(e^{−Km}) for every K. Each c_m is a combination Σ_k c_k·A_{k,n} with fixed algebraic numbers c_k (entries of W and of N) and with A_{k,n} ∈ D⁻¹ℤ of polynomial size. A non-zero value of such a combination is bounded below by a negative power of the size of the A_{k,n} (take the norm in the number field of the c_k). So c_m = 0 for all large m, c·F⁺ is a finite sum of exponentials, and by Lemma P73 (ii) it is 0.

*Step 2.* So ψ_j = Ψ_j on the upper half-plane, hence on ℂ′. By Lemma P73 (iii), c·F⁻ = 0, that is (W·F⁻)_j = (N·(F⁻₁, F⁻₃)ᵀ)_j. On the lower half-plane the definition of Ψ therefore reads

  (F⁻₁, F⁻₃)ᵀ(x) = x⁻¹·N·(F⁻₁, F⁻₃)ᵀ(−1/x) + ψ(x).

*Step 3.* By (B), g satisfies the same relation with the same ψ. By Lemma P70 of v93 (N² = 1), (F⁻₁, F⁻₃) = g. Since (F⁻₁, F⁻₃) = −f, this is g = −f. ∎

*Remarks.*

1. **What (Z) has to contain, and what not.** The transformation of Zwegers' function under S is a sum over 15 cosets; that the two components close up with the matrix N is not assumed: Steps 1 and 2 derive it from (A). What is needed is the existence of the vector, cuspidality, eigenvalue ¼, algebraic W, and the identification of both halves of the two components in one normalisation. The relative normalisation of the positive and the negative half is the point to check in the sources; Observation M1 of v85 (the radial limits) is the numerical evidence for it.
2. **Without (Z).** The paper also proves the converse direction ((c) ⟹ (a) of its Theorem 1): a periodic f on ℂ ∖ ℝ whose combination f(z) − z^{−2s}f(−1/z) continues across the positive real axis with a bound comes from a Maass cusp form. In a vector version, (A) and (B) with a bound for ψ would show, with no reference to Zwegers, that 𝒢 above and the double sums of v92 below are the two halves of one Maass cusp form. The bound for ψ (O(1) near 0 and O(1/|x|) at infinity in the right half-plane) is not available here; and M8 itself would still need the identification of that form with the cone sums.
3. **M1 of v85.** Under the same inputs the radial limits follow from the expansions (1.8) of the paper; not worked out.

---

## 4. Open

1. (A): the law above the axis as a theorem (the limit c₀ → ½ of Theorem Y′ with the analyticity in c₀ written out).
2. Observation M10 of v93 with a proof. A possible start, not examined: the three-term relation without the 1 has the solution (h₀, h₋₁) = (G(Q), −Q·H(Q)) on the lattice, with the Rogers–Ramanujan functions G, H: h_k = (−1)ᵏQ^{k(k−1)/2}·Σ_n Q^{n²−kn}/(Q)_n satisfies h_k = −Q^{k−1}h_{k−1} + Q^{k−2}h_{k−2} (checked in the session at Q = 0.3 for −3 ≤ k ≤ 3 to 10⁻³⁰), and the homogeneous solutions obey a law of their own (Theorem 91 (a) of v89). This is where the matrix N of the Rogers–Ramanujan functions should come from.
3. (Z) read in the sources.
4. Unchanged: the open items of v93.

---

## 5. Scripts

None. The statements of this addendum are arguments; the numerical evidence for (A), (B) and M10 is in v86 and `psi_star/v93/`.
