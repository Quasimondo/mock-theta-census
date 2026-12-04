# Mock theta search: addendum v84 (the q-Borel sums in every direction: the duality and the law of the pair hold for all of them; why the canonical solution is the mean of two)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the last open sentence of `addendum-v81.md` §0 item 4 and of `addendum-v83.md` §0 item 4: the action of the law of the pair on the q-Borel sums, and with it the reason why the canonical solution is a mean of two of them. Result, in three parts. (1) A correction: the duality of v81–v83 holds for **every** direction, not only at the three points of order two; the control of v81 that seemed to exclude this used the inverse direction (Theorem 83). (2) The law of the pair holds for the sums in every direction, if the direction is moved together with the modulus; at the points of order two this is the exchange of g₋₁ and g_R that v81 conjectured (Theorem 84). (3) The law does not choose between the mean ½(g₋₁ + g_R) and the fixed sum g_{−R}. The choice is made at the cusp 1, which is the point Q = 0 of the other side: there g₋₁ and g_R both converge to the canonical solution, with the exact distance ±¼Π⁶J, and g_{−R} does not (Theorem 85). Scripts and output are in `psi_star/v84/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v84/check_v84.py`, own code; Appell–Lerch sums and q-Borel sums from `psi_star/v82/check_v79_82.py`; nothing from the scripts of v84; a spot check, 30 digits). (℘): S_B is invariant under ν → νB and ν → 1/ν. Lemma P52 (a) at generic B, ν, ν′; (b) at ν = −1, R, −R and a generic ν; (c) at μ = ±Q^{1/2}, −1 and a generic μ (all ≤ 3·10⁻²⁹). Theorem 85 (b) as an identity between the nome R = e^{πiu} and the cusp variable w = 1/(1 − u): ¼Π⁶J_B = ¼s^h·𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) with s^h = −8ε(−R) (3·10⁻³¹ at u = 0.3 + 0.45i). The Borel sums of the pair in the directions −1, R, −R: (g₋₁ − g_{−R})/(g_R − g_{−R}) in both components equals [ε(−1) − ε(−R)]/[ε(R) − ε(−R)] (10 digits). Not checked: Theorems 83, 84 (the integrals and the law), Theorem 85 (a) beyond this, (c), the asymptotics at the cusp.

**Later remark** (Claude Fable 5.2, 1 Dec 2026; the item corrected in place on 4 Dec 2026): open item 1 of §6 was misstated in the first version and in my summary of it: a law exists for every member (Theorem 26 of v34 moves y together with the modulus); what is missing for the other members is the analysis on the other side. `addendum-v85.md` starts it for the one point of order two outside the orbit of y = −q, the member y = q. That member is of another kind: at z = −1 it is a q-hypergeometric Maass form of Bringmann, Lovejoy and Rolen, the sums of Theorem 78 do not exist for it (s = −1), and its other side is the termwise image with a divergent theta series sent to 0.

**Stress test, round 9** (Claude Fable 5.2, 1 Dec 2026; report `docs/psi-star-stress-test-v9.md`, on the branch `stress-test-v9` when this was written): Theorem 83 holds at 25 pairs (x, α) with the tester's integrals, also 0.003 from the lattice of directions, and the pairing of v81 fails at all of them (1.5, 1.6); Lemma P52 and Theorem 80 hold down to |Q| = 5·10⁻¹³ (1.10, 1.11); Theorem 84 holds with the N, M of round 4 (1.13). Finding 3 is a limit of Theorem 84 that I had not seen: the theorem is a statement about the two lattice values g_ν(−1), g_ν(−1/R²), and these depend on ν only through S_B(ν), which is even (S_B(1/ν) = S_B(ν)). So the law holds equally with the direction β/u and with −β/u on the other side, and Theorem 84 does not determine the sign of the pairing. At the points of order two, which is what Theorem 85 uses, the sign does not matter. To fix it one needs the law of the pair at other z, that is the formula of Theorem Y′ at y = −q^{1/2} with Borel sums on both sides, tested off the lattice as Theorem 83 was; this is not done. (For the member y = q the corresponding test off the lattice is in `addendum-v86.md` §3.)

**Correction of the sign** (Claude Fable 5.2, 1 Dec 2026, `addendum-v87.md`; the text corrected in place on 4 Dec 2026): the first version wrote Theorem 84 with the opposite sign of the direction at the modulus −1/u. On the lattice, where the theorem is stated and proved, the sign does not matter, because the lattice values are even in the direction. Off the lattice it does: the law of the pair holds with the direction −β/u (Theorem 88 of v87, for all z and all directions) and not with its negative. In the variable x = −u this is the map α ↦ α/x of Theorem 83. The statement, the proof and the remarks of §3 and §0 item 4 now have −β/u throughout; the statements about the points of order two and Theorem 85 are not affected. The earlier wording is in the git history of this file.

**Later remark** (Claude Fable 5.2, 2 Dec 2026): Theorem 83 is the case y = −q of Theorem 89 of `addendum-v88.md`, which holds for every member with Im(c₀ + x/2)/Im x > −½ and is proved without lattice points; so Theorem 83 no longer needs Theorems 66, 67, 81.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics, 30 digits), **classical**.

Notation of v67, v72–v83. Below the axis: Im x < 0, q = e^{2πix}, Q = 1/q, P = e^{πi/x}; z = e^{2πia}, T = P⁻¹e^{2πia/x}; f_μ the sums of v79 for F (base Q), g_ν the sums of v81 for the pair (base B = R², parameter R); Φ[g](a) = c_a·[J(a/b) − I((a−1)/b)·g(−T) + P⁻¹T·I(a/b)·g(−T/P²)] (v83); κ₊, U₊, ĉ, c_Q, T_Q (v72, v77); Π = (−R;R²)∞, J_B = (R²;R²)∞, J_Q = (Q;Q)∞; ε(ν), V₊, G, W, 𝔱 (v67, v82). For the law of the pair (v67): Im u > 0, R = e^{πiu}, R̃ = e^{−πi/u} (the P of v67), ρ₊ = −(−iu)^{−1/2}(R/R̃)^{1/6}, 𝔣, 𝔣₁, 𝔣₂ Weber's functions, Z = 1/𝔣²⁴, s^h. In Theorem Z below the axis the nome of the pair is R = −P, that is u = 1 + 1/x. New:

- **Directions as points of a curve.** For F: μ = e^{2πiα}, α modulo ℤ + xℤ. For the pair: ν = e^{2πiβ}, β modulo ℤ + uℤ (which is ℤ + (1/x)ℤ for R = −P). The letters u, v of v83 for directions are not used here.
- **One elliptic function.** S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)² for 0 < |B| < 1, ν ∉ B^ℤ.
- **The free component of a sum.** By Theorem 80, (g_ν(−1), g_ν(−1/R²)) = ½𝔱·V₋ + ½W_{[β]}·V₊ with W_{[β]} = W + 2ε(ν).

---

## 0. Summary

1. **A correction to v81 and v83.** In their first versions v81 (§0 item 3 and Remark 2) and v83 (§0 item 3 and Remark 3) said that the duality does not extend to general directions. That was wrong (both are now corrected in place). The control of v81 paired μ = e^{2πiα} with ν = e^{−2πiα/x}; the direction that corresponds to μ is ν = e^{2πiα/x}. The two agree at the points of order two and nowhere else, and off the lattice g_ν ≠ g_{1/ν}. With the right direction the control passes to 30 digits (§5 line 1), and the statement is a theorem:
2. **Theorem 83 (proved, given Theorems 64, 66, 67 of v73).** For every α ∉ ℤ + xℤ, with μ = e^{2πiα} and ν = e^{2πiα/x}, and all a:

     f_μ(e^{2πia}) = c_a·[J(a/b) − I((a−1)/b)·g_ν(−T) + P⁻¹T·I(a/b)·g_ν(−T/P²)].

   The integrals carry the sum in the direction α/x to the sum in the direction α. The map α/x ↦ α is the isomorphism of the two curves of directions, ℂ/(ℤ + (1/x)ℤ) → ℂ/(ℤ + xℤ).
3. **Lemma P52 (proved).** The constants of all sums are values of one function:
   - the pair: ε(ν) = [½S_B(−1) + ½S_B(R) − S_B(ν)]/(Π²·J_B³);
   - F: δ(μ) := ĉ − c_Q·T_Q(−μ)² = [½S_Q(Q^{1/2}) + ½S_Q(−Q^{1/2}) − S_Q(μ)]/J_Q³. Here ĉ and c_Q·T_Q(−μ)² are the constants of F° and of f_μ in the generating function of Theorem 75 (v77, v79), and on the lattice (f_μ(−1), f_μ(−q)) = (F°(−1), F°(−q)) + ½(Q;Q²)²∞·δ(μ)·U₊ (proof of Theorem 81).

   In each case the bracket is the mean of S over two points of order two, minus S at the direction. So "the canonical solution is the mean of two sums" is visible in the formula, and so is ε(−1) = −ε(R).
4. **Theorem 84 (proved, given Theorems 50, 80).** For every β ∉ ℤ + uℤ the law of the pair holds for the Borel sums, with the direction β at the modulus u and the direction −β/u at the modulus −1/u:

     n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)],  equivalently  ε[β](u) = ρ₊·ε[−β/u](−1/u).

   At the points of order two: β = ½ ↦ ũ/2 and β = u/2 ↦ ½ (ũ = −1/u), so the law pairs g₋₁ at R with g_{R̃} at R̃ and g_R at R with g₋₁ at R̃; and β = ½ + u/2 ↦ ½ + ũ/2, so it pairs g_{−R} with g_{−R̃}. This is the statement that v81 read off from the numbers.
5. **Theorem 85 (proved, given Theorems 53, 80).**
   - (a) A combination λ₁g₋₁ + λ₂g_R + λ₃g_{−R} with constants, λ₁ + λ₂ + λ₃ = 1, solves the law of the pair if and only if λ₁ = λ₂. Its free component is then W − ¼λ₃·s^h. So the law leaves one constant free; λ₃ = 0 is G, λ₃ = 1 is the fixed sum, λ₃ = ⅓ is the mean of all three.
   - (b) At the cusp 1, with u = 1 − 1/w and p = e^{πiw}:

       W_{[½]} − W = −(W_{[u/2]} − W) = ¼Π⁶J_B = ¼s^h·𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 2p·s^h·(1 + O(p²)),

     and |s^h| grows like |w|^{1/2}e^{(5π/12)·Im w}. So g₋₁ and g_R approach G like |w|^{1/2}e^{−(7π/12)·Im w}, while g_{−R} − G = −⅛s^h·V₊ grows.
   - (c) G is the only solution of the law (free component holomorphic in |R| < 1) whose distance to g₋₁ stays bounded at the cusp 1; the same with g_R.
6. **On the side of F.** For R = −P the cusp 1 is Q → 0 (w = −x, p = Q^{1/2}). The two directions are μ = ±Q^{1/2}: the two branches of one function of Q^{1/2}. So F° is the part of the Borel sum in the direction Q^{1/2} that is single-valued in Q, and the relative distance of the two sums from F° is ±ϑ with the modular function ϑ = 𝔣₂⁸/(𝔣⁸ + 𝔣₁⁸) = 8Q^{1/2}(1 − 20Q + …) at w = −x, which vanishes at Q = 0. The other candidates differ from F° by E(Z) with E entire and Z ≈ −1/(4096·Q), which cannot vanish there unless E = 0.
7. **The answer to "why the mean", in words.** The law moves the directions. Only the three points of order two are directions that depend on the nome alone and that the law maps to directions of the same kind (§3 Remark 2). Two of them are exchanged and one is fixed, so a solution built from their sums has equal weights on the exchanged two. That much is forced by the law (Theorem 84, Theorem 85 (a)). Whether the fixed one enters is not forced by the law. It is decided where solutions of the law differ in size, at the cusp 1: there the exchanged two are the directions halfway between consecutive poles of the Borel transform, and their sums converge to a solution; the fixed direction lies on the circle of the poles, and its sum runs away (Theorem 85 (b), (c)). The growth condition of v67 (Theorem 54) says the same from the side of the solutions.

---

## 1. The constants as values of one elliptic function

**(℘) (classical).** For a lattice L = ℤ + τℤ, B = e^{2πiτ}, ν = e^{2πiβ}: S_B(ν) = ℘(β; L)/(2πi)² + c(B) with c(B) independent of β. *Proof.* The n-th term of S_B at νB is the (n+1)-th at ν, so S_B is invariant under ν → νB; y/(1 − y)² is invariant under y → 1/y, so S_B(1/ν) = S_B(ν); the only poles are at ν ∈ B^ℤ, and near β = 0 the term n = 0 is 1/(2πiβ)² + O(1). An even elliptic function with the principal part of ℘/(2πi)² differs from it by a constant. ∎

Consequences: (i) S_B(ν) − S_B(ν′) = [℘(β) − ℘(β′)]/(2πi)², which vanishes exactly for β ≡ ±β′; (ii) (homogeneity) for λ ≠ 0, ℘(λβ; λL) = λ⁻²℘(β; L).

**Lemma P52 (proved; (b) given Theorem 80, (c) given Theorem 75 (b) of v77).**

- (a) For every base B: m(1, B, ν) − m(1, B, ν′) = [S_B(ν′) − S_B(ν)]/J_B³.
- (b) ε(ν) = [½S_B(−1) + ½S_B(R) − S_B(ν)]/(Π²·J_B³) for B = R².
- (c) δ(μ) := ĉ − c_Q·T_Q(−μ)² = [½S_Q(Q^{1/2}) + ½S_Q(−Q^{1/2}) − S_Q(μ)]/J_Q³.
- (d) For α, α′ and B = P² = e^{2πi/x}: S_B(e^{2πiα/x}) − S_B(e^{2πiα′/x}) = x²·[S_Q(e^{2πiα}) − S_Q(e^{2πiα′})]. The points of order two correspond: α = x/2, ½ + x/2, ½ (μ ≡ Q^{1/2}, −Q^{1/2}, −1) ↦ α/x = ½, ½ + 1/(2x), 1/(2x) (ν = −1, R, −R for R = −P).
- (e) κ₊·x²/(Π²·J_B³) = (Q;Q²)²∞/(2J_Q³) for R = −P.

*Proof.* (a) By Lemma P48 (ii) of v79, m(1, B, ν) = 𝔪(B) − c·T(−ν)² with c = J_B³/(4ψ(B)²) and T(−ν) = j(−ν;B)/j(ν;B). T(−ν)² is invariant under ν → νB and under ν → 1/ν (j(νB) = −ν⁻¹j(ν), j(1/ν) = −ν⁻¹j(ν)), with poles only on B^ℤ; near β = 0, j(ν) = −2πiβ·J_B³ + … and j(−1) = 2ψ(B), so c·T(−ν)² = 1/((2πiβ)²·J_B³) + O(1). Hence c·T(−ν)² − S_B(ν)/J_B³ is constant.

(b) By Theorem 80, ε(ν) = [m(1, B, ν) − 𝔪(B)]/Π² + ⅛Π⁶J_B; by (a) this is C − S_B(ν)/(Π²J_B³) with C independent of ν, and ε(−1) + ε(R) = 0 (Theorem 80) gives C.

(c) By (a), ĉ − c_Q·T_Q(−μ)² = C′ − S_Q(μ)/J_Q³, and the left side has the sum 0 over μ = ±Q^{1/2} (Theorem 75 (b)).

(d) The lattice of Q is ℤ + xℤ and the lattice of B is ℤ + (1/x)ℤ = (1/x)·(ℤ + xℤ). Use (℘) (i), (ii) with λ = 1/x.

(e) By the laws of η used in v82, (P;P²)∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)∞ and (P²;P²)∞ = (ix)^{1/2}P^{−1/12}Q^{1/24}·J_Q. So Π²J_B³ = 2(ix)^{3/2}P^{−1/6}Q^{5/24}·J_Q³·(−Q;Q)²∞, and with κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6} and (ix)² = −x² the quotient is 1/(2J_Q³(−Q;Q)²∞). ∎

(Checks: §5 line 2.)

*Remark.* (b)–(e) together give ε(ν)·κ₊ = ½(Q;Q²)²∞·δ(μ) for every pair of corresponding directions μ = e^{2πiα}, ν = e^{2πiα/x}: by (d) the two brackets differ by the factor x², and (e) is the factor between the prefactors. For the three points of order two this is the identity of Theorem 81; here it comes without the three separate evaluations.

---

## 2. The duality in every direction

**Theorem 83 (proved, given Theorems 64, 66, 67 of v73; these are given Theorems 20, 37 and Proposition Q).** As in §0 item 2.

*Proof.* *The two lattice points.* At a = ½ and a = ½ + x the proof of Theorem 81 reduces the claim, for any pair of directions, to ε(ν)·κ₊ = ½(Q;Q²)²∞·[ĉ − c_Q·T_Q(−μ)²]: the reduction uses Theorems 64, 66, 67, 76, 77, 80 and no property of the directions. By the Remark of §1 this identity holds for ν = e^{2πiα/x}, μ = e^{2πiα}.

*All a.* Let (μ₁, ν₁) = (Q^{1/2}, −1), that is α₁ = x/2, and suppose α ≢ α₁. Put D = f_μ − Φ[g_ν] and D₁ = f_{μ₁} − Φ[g_{ν₁}]; D₁ = 0 by Theorem 82. As in the proof of Theorem 82, by Lemmas P50, P51 of v83,

  D − D₁ = [e_Q(z) − κ·e_P(−T)]·n_Q(z),

with e_Q for the directions (μ, μ₁) and e_P for (ν, ν₁). As functions of a both e_Q(z) and e_P(−T) are elliptic for ℤ + xℤ. Their poles: −μz ∈ Q^ℤ is a ≡ ½ − α, and ν·T ∈ B^ℤ is a/x − 1/(2x) ≡ −α/x modulo ℤ + (1/x)ℤ, again a ≡ ½ − α; the same with α₁. They have the common zero a ≡ ½. So κ·e_P(−T) = λ·e_Q(z) with a constant λ, and D = (1 − λ)·(f_μ − f_{μ₁}). At z = −1 and z = −1/Q the left side vanishes (first step). The right factor takes there the values [m(1, Q, μ) − m(1, Q, μ₁)]·(ν₀, −Q·ν₁)/(2(−Q;Q)∞), and m(1, Q, μ) ≠ m(1, Q, μ₁) by Lemma P52 (a) and (℘) (i), because α ≢ ±α₁ (α₁ is a point of order two); (ν₀, ν₁) ≠ (0, 0) as in v83. So λ = 1 and D = 0. ∎

(Check: §5 line 1.)

*Remarks.*

1. **What was wrong.** In v83 the step "κ·e_P(−T) = λ·e_Q(z)" was already written for general corresponding directions (Remark 3 there), and I concluded from the control of v81 that λ ≠ 1 in general. The control had the sign of the direction wrong. With α ↦ −α/x the poles of the two sides do not even agree, so that control tested nothing.
2. **The points of order two are not special for the duality.** They are special for the next two sections: only there is the direction a function of the nome alone that the law maps to a direction of the same kind.
3. **A family of forms of Theorem Z.** For each α the formula of Theorem Z holds below the axis with f_μ and g_ν. All these forms differ by flat solutions: f_μ − f_μ′ = e_Q·n_Q and g_ν − g_ν′ = e_P·n_P, and the integrals map n_P to κ·n_Q (Lemma P50) and e_P(−T) to e_Q(z)/κ.

---

## 3. The law of the pair in every direction

**Theorem 84 (proved, given Theorem 50 of v65 and Theorem 80 of v82; Theorem 50 is given Theorems 20, 37, 38).** Let Im u > 0, R = e^{πiu}, R̃ = e^{−πi/u}, β ∉ ℤ + uℤ, ν = e^{2πiβ}, ν̃ = e^{−2πiβ/u}. Let 𝐠_ν(R) = (g_ν(−1), g_ν(−1/R²)) for the pair at the nome R, and 𝐠_ν̃(R̃) the same at the nome R̃. Then the continued law of the pair holds for them:

  N = 𝐠_ν(R) − M·𝐠_ν̃(R̃),  that is  n₊ = ½[W_{[β]}(u) − ρ₊·W_{[−β/u]}(−1/u)].

*(The statement is about the two lattice values. They are even in the direction, by the formula for ε in the proof, so they do not see its sign. The sign is written as it is forced off the lattice: Theorem 88 of v87.)*

*Proof.* By Theorem 80, 𝐠_ν(R) = G(R) + ε·V₊(R) and 𝐠_ν̃(R̃) = G(R̃) + ε̃·V₊(R̃). By Theorem 50, N = G(R) − M·G(R̃), and M·V₊(R̃) = ρ₊·V₊(R) (v67, proof of Theorem 53). So the claim is ε = ρ₊·ε̃.

By Lemma P52 (b) at ν = −1: e := ε(−1) = ⅛Π⁶J_B = [½S_B(R) − ½S_B(−1)]/(Π²J_B³). Hence, with (℘) and e₁ = ℘(½), e₃ = ℘(u/2) for the lattice L = ℤ + uℤ,

  ε(ν) = e·[S_B(−1) + S_B(R) − 2S_B(ν)]/[S_B(R) − S_B(−1)] = e·[2℘(β) − e₁ − e₃]/[e₁ − e₃].

The lattice of −1/u is ℤ + (−1/u)ℤ = L/u. By (℘) (ii) and because ℘ is even, ℘(−β/u; L/u) = ℘(β/u; L/u) = u²℘(β; L). The half periods ½ and −1/(2u) of L/u are 1/u times the half periods u/2 and −½ of L, so e₁ and e₃ are exchanged, up to the factor u². Hence the quotient [2℘ − e₁ − e₃]/[e₁ − e₃] at (−β/u, −1/u) is minus its value at (β, u).

And e = ⅛R^{1/6}·𝔣⁶·η(u), because Π = R^{1/24}𝔣 and J_B = R^{−1/12}η(u). With 𝔣(−1/u) = 𝔣(u) and η(−1/u) = (−iu)^{1/2}η(u): e(R)/e(R̃) = (R/R̃)^{1/6}(−iu)^{−1/2} = −ρ₊. The two signs cancel: ε[β](u) = ρ₊·ε[−β/u](−1/u). ∎

(Check: §5 line 3, with ε computed from the Borel sums and the canonical solutions at the two nomes.)

*Remarks.*

1. **The points of order two.** β = ½ gives −β/u = −1/(2u) = ũ/2: the directions −1 at R and R̃ at R̃. β = u/2 gives −½ ≡ ½ modulo ℤ + ũℤ: R and −1. β = ½ + u/2 gives ũ/2 − ½ ≡ ½ + ũ/2: −R and −R̃. The generator u → u + 2 of the theta group does not change R, B or the directions −1, R, −R. So the theta group acts on the three sums through the exchange of g₋₁ and g_R.
2. **The other directions.** For a root of unity ζ ≠ 1 the sum g_ζ is also a power series in R, but the law pairs it with the direction e^{−2πiβ/u}, which is a fractional power of R̃. Among the directions ζ·R^c only c ∈ {0, 1}, ζ = ±1 are mapped to directions of the same form. This is why only the points of order two give solutions that are functions of R.
3. **In the language of Jacobi forms.** ε[β](u) is e(u) times a function of weight 0 and index 0 on the curve, with a double pole at the singular direction β = 0. The pair (β, u) ↦ W_{[β]}(u) is a mock object in u in which the direction is the elliptic variable. I do not pursue this.

---

## 4. The canonical solution

**Lemma P53 (proved, given the classical facts (W) of v67).** Let u = 1 − 1/w, p = e^{πiw}. Then

  Π⁶J_B/s^h = 𝔣(u)⁸/(𝔣₁(u)⁸ − 𝔣₂(u)⁸) = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 8p·(1 − 20p² + O(p⁴)),

  s^h = R^{1/6}·e^{−πi/6}·(−iw)^{1/2}·p^{−5/12}·(1 + O(p²)),

where the O-terms are power series in p², convergent for |p| < 1.

*Proof.* s^h = R^{1/6}θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴ (Lemma P26) and θ₃ = η𝔣², Π⁶J_B = R^{1/6}𝔣⁶η give the first equality. By (W): 𝔣(u) = e^{−πi/24}𝔣₂(w), 𝔣₁(u) = e^{−πi/24}𝔣(w), 𝔣₂(u) = e^{πi/12}𝔣₁(w), η(u) = e^{πi/12}(−iw)^{1/2}η(w). So 𝔣(u)⁸ = e^{−πi/3}𝔣₂(w)⁸ and 𝔣₁(u)⁸ − 𝔣₂(u)⁸ = e^{−πi/3}[𝔣(w)⁸ + 𝔣₁(w)⁸], which is the second equality, and s^h = R^{1/6}·e^{−πi/6}(−iw)^{1/2}·η(w)·[𝔣(w)⁸ + 𝔣₁(w)⁸]/𝔣₂(w)². Insert η(w) = p^{1/12}(p²;p²)∞, 𝔣(w)⁸ + 𝔣₁(w)⁸ = p^{−1/3}[(−p;p²)⁸∞ + (p;p²)⁸∞], 𝔣₂(w)² = 2p^{1/6}(−p²;p²)²∞. ∎

**Theorem 85 (proved, given Theorem 53 of v67 and Theorem 80 of v82).** Let Im u > 0, R = e^{πiu}; all vectors are the lattice vectors (g(−1), g(−1/R²)).

- (a) Let λ₁ + λ₂ + λ₃ = 1 (complex constants). Then λ₁𝐠₋₁ + λ₂𝐠_R + λ₃𝐠_{−R} solves the law of the pair if and only if λ₁ = λ₂, and then its free component is W − ¼λ₃·s^h.
- (b) W_{[½]} − W = ¼Π⁶J_B = −(W_{[u/2]} − W) and W_{[½+u/2]} − W = −¼s^h. At the cusp 1 the first is 2p·s^h·(1 + O(p²)), of size |w|^{1/2}e^{−(7π/12)Im w}, and the second has size ¼|w|^{1/2}e^{(5π/12)Im w}.
- (c) Let W₁ be holomorphic in |R| < 1 and let ½𝔱V₋ + ½W₁V₊ solve the law. If W₁ − W_{[½]} is bounded on {Im w ≥ c, |Re w| ≤ 1} for some c, then W₁ = W. The same holds with W_{[u/2]} in place of W_{[½]}.

*Proof.* (a) By Theorem 80 the free component is W + 2(λ₁ − λ₂)e − ¼λ₃s^h, e = ⅛Π⁶J_B. By Theorem 53 it gives a solution if and only if s := 2(λ₁ − λ₂)e − ¼λ₃s^h satisfies s(R) = ρ₊·s(R̃). Now s^h(R) = ρ₊s^h(R̃) (Lemma P26) and e(R) = −ρ₊e(R̃) (proof of Theorem 84), and e has no zero. So the condition is λ₁ = λ₂.

(b) Theorem 80 and Lemma P53; |R^{1/6}| → 1 at the cusp.

(c) By Theorem 53, W₁ − W = E(Z)·s^h with E entire. Then E(Z)·s^h = (W₁ − W_{[½]}) + ¼Π⁶J_B is bounded on the set in question, and by Lemma P53, |s^h| ≥ c′·e^{(5π/12)Im w} there for Im w large. So E(Z) → 0 as Im w → ∞, uniformly in |Re w| ≤ 1. By Lemma P25 of v67, 1/Z = −2¹²e^{2πiw}(1 + O(e^{2πiw})), so the set {Im w > c′′, |Re w| ≤ ½} covers a punctured neighbourhood of Z = ∞. An entire function that tends to 0 at ∞ is 0. For W_{[u/2]} the sign of ¼Π⁶J_B changes. ∎

(Check: §5 line 4.)

**Corollary (the side of F; given also Theorems 63, 66, 67, 75, 77 and Proposition V of v78).** Let R = −P, so w = −x and p = Q^{1/2}. In the generating function of Theorem 75 the sums in the two directions ±Q^{1/2} have the constants ĉ·(1 ± ϑ), ϑ = 𝔣₂(w)⁸/(𝔣(w)⁸ + 𝔣₁(w)⁸) = 8Q^{1/2}(1 − 20Q + …), where F° has ĉ and the candidates of Theorem 71 have ĉ·(1 + 4E(Z)). So: (i) f_{−Q^{1/2}} is f_{Q^{1/2}} with the other sign of the square root of Q, and F° is the mean of the two branches; (ii) F° is the only candidate whose constant, divided by that of f_{Q^{1/2}}, tends to 1 as Q → 0.

*Proof.* The constant of f_μ is c_Q·T_Q(−μ)² (Theorems 75, 77). With a_Q = (Q^{1/2};Q)∞ = Q^{1/48}𝔣₁(w) and b_Q = (−Q^{1/2};Q)∞ = Q^{1/48}𝔣(w) it is ¼J_Q·b_Q⁸ for μ = Q^{1/2} and ¼J_Q·a_Q⁸ for μ = −Q^{1/2}, and ĉ = J_Q·(a_Q⁸ + b_Q⁸)/8 (v77, v82). The quotients are 1 ± (b_Q⁸ − a_Q⁸)/(a_Q⁸ + b_Q⁸), and 𝔣⁸ − 𝔣₁⁸ = 𝔣₂⁸. (i) f_μ(z) is analytic in (μ, Q), and μ = −Q^{1/2} is μ = Q^{1/2} with the other root. (ii) (1 + 4E(Z))/(1 + ϑ) → 1 with ϑ → 0 forces E(Z) → 0 at Z = ∞, as in (c). ∎

*Remarks.*

1. **The same function on both sides.** ϑ is the quotient Π⁶J_B/s^h of Lemma P53, so 4E = ±ϑ on both sides; it has to be so, by Theorem 83 and Proposition V.
2. **What the law decides and what it does not.** Theorem 85 (a) is the whole content of "the law exchanges the two sums": equal weights on g₋₁ and g_R. The weight of g_{−R} is a constant that the law cannot see, because g_{−R} − ½(g₋₁ + g_R) = −⅛s^h·V₊ is itself a solution of the homogeneous law. For example the mean of all three sums solves the law, with E = −1/12.
3. **The geometry at the cusp.** For Q → 0 the curve of directions ℂ^×/Q^ℤ becomes a long annulus 1 > |μ| > |Q|, with the pole of the Borel transform at μ = 1 on its rim. For fixed μ the difference δ(μ) of Lemma P52 (c) tends to −μ/(1 − μ)², the principal part alone (S_Q(μ) → μ/(1 − μ)², and the mean over ±Q^{1/2} tends to 0). So deep inside the annulus all sums agree with F° up to terms that vanish with Q; the middle circle |μ| = |Q|^{1/2} is the place farthest from the rim, and the two points ±Q^{1/2} on it are the ones that are functions of Q^{1/2} alone. The fixed direction μ = −1 lies on the rim, where δ stays −μ/(1 − μ)² = ¼ = ĉ(0): the constant of f₋₁ is 0 (the product candidate of v78).
4. **Not the mean over all directions.** In the annulus S_Q(μ) = Σ_{k≥1} k(μᵏ + Qᵏμ^{−k})/(1 − Qᵏ) has no constant term, and ½[S_Q(Q^{1/2}) + S_Q(−Q^{1/2})] = 4Σ_{n odd} Qⁿ/(1 − Qⁿ)² ≠ 0. So F° is not the mean of f_μ over a circle of directions; that mean is another solution, with the constant ĉ − 4J_Q⁻³·Σ_{n odd} Qⁿ/(1 − Qⁿ)².
5. **The rule of v81 §0 item 5**, "the mean of the directions B^{1/2} and y·B^{1/2}", is in both cases the mean over the orbit of length two of the group of the law on the points of order two: S exchanges −1 and R for the pair; x → x − 1 exchanges ±Q^{1/2} for F. For other members of the family no law is known, so the rule has no content there yet.

---

## 5. Numerics (`psi_star/v84/run_log.txt`)

30 digits. Lines 1, 2: x = 0.3 − 0.6i and −0.4 − 0.7i; directions α = 0.2 + 0.1i, −0.33 + 0.27i, 0.71 − 0.05i. Line 3: u = 0.3 + 0.8i and −0.6 + 0.9i; β = 0.23 + 0.11i, −0.4 + 0.3i, ½, u/2, ½ + u/2.

| line | statement | result |
|---|---|---|
| 1 | Theorem 83 at a = 0.5 + 0.05i, 0.45 − 0.1i, 0.62 + 0.08i, relative | ≤ 3·10⁻³⁰ |
| 1 | the same with ν = e^{−2πiα/x} (the control of v81) | 0.14 … 3 |
| 2 | Lemma P52 (b): ε from the Borel sums and G, and ε of Theorem 80, against the S-form; the V₋-component | ≤ 8·10⁻³¹; ≤ 8·10⁻³³ |
| 2 | Lemma P52 (c), (d), (e) | ≤ 1·10⁻³⁰ |
| 3 | Theorem 84: \|ε[β](u) − ρ₊ε[−β/u](−1/u)\|/\|ε\| (the script evaluates the second ε at +β/u; ε is even in the direction), ε from the Borel sums and the canonical solutions at the nomes R and R̃; from the S-form | ≤ 8·10⁻³¹ |
| 3 | e(R) = −ρ₊e(R̃); s^h(R) = ρ₊s^h(R̃) | ≤ 5·10⁻³¹ |
| 4 | Lemma P53 at w = 1.5i, 0.3 + 2i, −0.45 + 2.5i, 3i: the exact quotient; Π⁶J/(8p·s^h) and s^h/(leading term) | ≤ 7·10⁻³²; 1 − 20p² and 1 + O(p²) as stated |
| 4 | sizes at w = 3i: ¼Π⁶J and ¼s^h | 0.012 and 18.5 |

---

## 6. Open items

1. The members of the family other than F and the pair: sums exist for all of them (Theorem 78), and a law exists for every member (Theorem 26 of v34, which moves y together with the modulus). What is missing for them is the analysis on the other side, which would choose a solution; v85 starts it for the member y = q.
2. Theorems 83, 84 make (β, u) ↦ W_{[β]}(u) and the family f_μ objects with an elliptic variable. Their completion in the sense of Zwegers (v77, open item) should be the completion of m(1, B, ν) in both variables; not done.
3. Unchanged: Theorem 66 in the picture of the generating functions; the Borel structure of v74; the bounded remainder at R → +1 (v71); one notation for the proofs of 11.5–11.7.
4. An independent check of v80, v83 and of this addendum. For Theorem 83 the check should be made with its own code for the integrals J, I below the axis, since v81, v83 and this addendum all use `psi_star/v55/k1_below.py`.

## Scripts

`psi_star/v84/directions.py` (4 minutes), `run_log.txt` (complete output), `README.md`.
