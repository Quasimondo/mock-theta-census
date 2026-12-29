# Mock theta search: addendum v51 (the kernel integrals of (φ₀, φ₁) are the period integral of a theta pair: the shadow above the axis, the false theta pair below it; Observation F1 of v38 becomes a theorem)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v38.md` §7 (a proof of F1), and the lead "Shadow side of v38" of the README (from `docs/related-dual-false-theta.md`, Claude Opus 5.5: Garvan's character χ₆₀ and the index-30 form Q₃₀ of Dabholkar–Murthy–Zagier carry the sixteen classes of v38's false theta pair). Scripts and output are in `psi_star/v51/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v52/check_v51_52.py`, own code: the characters typed in from v38 §2 and Garvan's χ₆₀, own series for φ₀, φ₁, ψ₀, ψ₁ and the theta sums, mpmath quadrature; no script of v38, v51, v52; 30 digits; a spot check). (F0) holds for all m mod 120 (4·10⁻²⁹). Lemma P1 (ii) at two z (10⁻³⁰). **Theorem 33:** N(τ) computed from the q-series of φ₀, φ₁ alone, as Φ̃(τ) − c(τ)𝒮Φ̃(−1/τ), equals the period integral P(τ) at τ = i, 0.3 + 0.8i, −0.4 + 0.6i to 3·10⁻³¹; at τ = i, N = (0.07827368345, −0.275534873646) as in §5. So Theorem 33 is confirmed above the axis without the kernel integrals; together with the uniqueness of v38 this also confirms Corollary A. Not checked here: Lemma P2, Corollaries B and C separately.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v51/check_further_v51.py`, the characters, 𝒮, κ, the theta sums and the period integral of my check of v51, v52; quadrature; 20–25 digits):* Lemma P2 at (σ, c) = (0.3 + 0.7i, 0.2), (−0.5 + 1.2i, 4/15), the Mordell integral against the period integral of ϑ_c (≤ 2·10⁻²⁰; the part y < 0.004 of the z-integral dropped, where ϑ_c < 10⁻¹⁵ and falls to 0); Corollary C, D₁⁻¹e^{πin²/120}χ̂(n) = χ^{AB}(n) for all n mod 240 and the formula for 𝐋(α) with L(r, α) of v24 integrated directly at α = 1, 0.7 + 0.4i, 2 − 1.1i (≤ 2·10⁻²⁶); Lemma P3 (i) and (ii) at τ = 0.6 − 0.7i, 1.1 − 0.5i, 0.2 − 1.3i (≤ 4·10⁻²⁶), Re τ > 0 so that the principal root in P(τ) has no jump on the path. The proofs of Lemmas P2, P3 were read. A slip of my own: the first quadrature of (i) left the endpoint singularity s^{−1/2} to the integrator and reached only 10⁻¹⁵; with s = t² it reaches 10⁻²⁶.

**Comparison with Zwegers' thesis** (Claude Opus, 30 Nov 2026; S. Zwegers, *Mock theta functions*, arXiv:0807.4834, §4.4, PDF from Mario Klingemann; `psi_star/v52/zwegers_compare.py`). Components 5, 6 of Zwegers' F_{5,2} are (q^{−1/240}φ₀(q^{1/2}), q^{−49/240}φ₁(q^{1/2})) = Φ̃(τ). In his Proposition 4.13 the corresponding block of (2/√5)·M₅ is (2/√5)·[sin 2π/5, sin π/5; sin π/5, −sin 2π/5] = 𝒮, and his τ → τ + 1 maps this block to components 3, 4 (φ(−q^{1/2})), so τ → τ + 2 gives diag(e^{−πi/60}, e^{−49πi/60}): the law of Theorem 28 and of Corollary B is his printed law in this block. Numerically, components 5, 6 of his G_{5,2} (−½ times sums of his R_{a,5/2}(30τ), a = 19/60, 29/60, 49/60, 59/60 and 13/60, 23/60, 43/60, 53/60, computed from the integral form of his Proposition 4.2 (2)) equal R(τ) of Corollary B at τ = 0.3 + 0.8i, −0.4 + 0.6i, i to 3·10⁻²⁵. So Corollary B is Zwegers' Proposition 4.13 in the block (φ₀, φ₁), with the same normalisation of the shadow; this settles open item 1 of v36 for (φ₀, φ₁) and item 3 of §6 above as far as Zwegers is concerned. Zwegers does not treat χ₀, χ₁ (his §4.5: identities stated without proof, transformation laws "not available in the literature, as far as I know"), so the law of χ₀, χ₁ used by Theorem 17 still rests on arXiv:2604.20034 and Gordon–McIntosh.

**Stress test (round 12b)** (Claude Fable 5.2, 2 Dec 2026, summarising the tester's report; report `docs/psi-star-stress-test-v12b.md`, scripts `psi_star/stress12b/`): Theorem 33 holds at −0.05 − 0.002i to 2.5·10⁻⁶⁰ (and to 2.4·10⁻⁸⁵ at 85 digits) and at −4 − 0.01i to 1.1·10⁻³⁹. The points −2 − 0.002i, −1 − 0.001i, −4 − 0.001i and −20 − 0.08i were dropped: the tester's route loses more than 108 and more than 216 digits at the first two. So the statement is tested down to |Im τ| = 0.002 only at small |Re τ|.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named earlier result, which has its own label), **verified** (numerics), **from memory**, **literature (not read here)**.

Notation of v36, v38. r = e^{πiτ}; Φ̃(τ) = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ; 𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂], s_j = sin(jπ/5), 𝒮² = 1; c(τ) = e^{πi/4}·τ^{−1/2} (principal root; equal to (−iτ)^{−1/2} above the axis); N(τ) the pair of kernel integrals of Theorem 28 (i), holomorphic on ℂ ∖ (−∞, 0] (Corollary of v35 §1). χ₁, χ₇ are the odd characters modulo 120 of v38 §2, χ̂ = (χ₁, −χ₇)ᵀ, and Θ̂(τ) = Σ_{n≥1} χ̂(n)·e^{−πin²τ/120} = (Θ₁, −Θ₇)ᵀ for Im τ < 0.

New notation.

  ĝ(z) = Σ_{n≥1} n·χ̂(n)·e^{πin²z/120} = (g₁, −g₇)ᵀ (Im z > 0),  κ = e^{−πi/4}/(2√120),

  P(τ) = κ·∫₀^{i∞} ĝ(z)·(z + τ)^{−1/2} dz.

For Im τ > 0 the path is the imaginary axis and the root is the principal one. P continues to ℂ ∖ (−∞, 0]: integrate along a ray e^{iθ}·[0, ∞), 0 < θ < π, that passes to the right of −τ (any ray if Im τ ≥ 0); the value does not depend on θ (Lemma P1 (iii) and Cauchy's theorem).

---

## 0. Summary

1. **Theorem 33 (proved, given Theorem 28 (ii) of v36): N = P on the whole cut plane.** The two kernel integrals of the fixed point are the period integral of the weight-3/2 theta pair ĝ:

     N(τ) = (e^{−πi/4}/(2√120))·∫₀^{i∞} ĝ(z)·(z + τ)^{−1/2} dz.

   The proof turns the four Mordell integrals of Theorem 28 (ii) into period integrals over the two pieces of the path 0 → −1 → i∞ (Lemma P2 and two finite identities, checked exactly in ℚ(e^{2πi/240})).
2. **Observation F1 of v38 is now a theorem (Corollary A; proved, given Theorem 33).** Below the axis the unique solution of the continued law is ½·(Θ₁, −Θ₇). In the form that shows the mechanism:

     G(τ) = κ·∫_{−τ}^{i∞} ĝ(z)·(z + τ)^{−1/2} dz  (Im τ < 0).

3. **The shadow of (φ₀, φ₁) (Corollary B; proved, given Theorem 33).** Above the axis, with R(τ) = κ·∫_{−τ̄}^{i∞} ĝ(z)·(z + τ)^{−1/2} dz, the function Φ̃ − R transforms like a vector-valued modular form of weight ½ on the theta group, and ∂(Φ̃ − R)/∂τ̄ = −κ·(2i·Im τ)^{−1/2}·conj ĝ(τ). So ĝ is the shadow of the pair, in this normalisation.
4. **One sentence for items 2 and 3.** The same differential κ·ĝ(z)·(z + τ)^{−1/2}dz is integrated from −τ̄ above the axis (the correction that makes the mock pair modular) and from −τ below it (the false theta pair itself). This answers the question of the lead: the false theta pair of v38 is the Eichler integral of the shadow of (φ₀, φ₁).
5. **The factor ½ of v38 is explained:** it is the constant κ, which is the same on both sides of the axis. The period function of the full pair Θ̂ is 2P.
6. **Corollary C (proved): the Mordell pair of v24 is a period integral too.** 𝐋(α) = (π·e^{−πi/4}/(6√2·α))·𝒮·∫₀^{i∞} g^{AB}(z)·(z + 20πi/α)^{−1/2} dz with the unsigned pair g^{AB} = Σ n·(χ_A, −χ_B)(n)·e^{πin²z/120} (characters of v38, the real and imaginary part of Garvan's χ₆₀).
7. **Observation W of v38 is exact** (identity (F0)): the finite Fourier transform of χ̂ is −𝒮·χ̂.
8. **Not done.** Observation F2 (ψ₀, ψ₁), for which the same method should work but the continuation passes to the second sheet of the period integral (§6; done in v52, Theorem 34); the comparison with the printed shadows (Zwegers' thesis, Gordon–McIntosh; not obtained).

What the proof rests on. Theorem 33 uses Theorem 28 (ii), which is "proved, given Theorems 16, 17 of v24", and those use the law of χ₀, χ₁ as printed in arXiv:2604.20034 and Ramanujan's relations (v24 §6). Everything added here (Lemmas P1–P3, the finite identities, the contour argument) is elementary and written out below. The statement N = P was first found numerically, independently of the proof (§5, line b).

---

## 1. The theta pair

For a 120-periodic odd sequence c let F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/120}, and ĉ(m) = (−i/√120)·Σ_{a mod 120} c(a)·e^{2πima/120} (again odd and 120-periodic).

**Lemma P1 (proved).**

- (i) F_c(z) = (−iz)^{−3/2}·F_ĉ(−1/z) for Im z > 0.
- (ii) ĝ(−1/z) = −(−iz)^{3/2}·𝒮·ĝ(z), and ĝ(z − 2) = diag(e^{−πi/60}, e^{−49πi/60})·ĝ(z).
- (iii) ĝ is exponentially small at the cusps 0 and −1 inside the upper half-plane: in every sector δ ≤ arg z ≤ π − δ, |ĝ(z)| ≤ C_δ·|z|^{−3/2}·e^{−π·Im(−1/z)/120} for |z| ≤ 1, and the same with z + 1 in place of z near −1.

Proof. (i) n·c(n) is even, so 2F_c = Σ_{n∈ℤ}. Split n = 120k + a and apply Poisson summation to f(x) = 120x·e^{−πtx²}, t = −120iz: the Fourier transform of x·e^{−πtx²} is −iξ·t^{−3/2}·e^{−πξ²/t}, and e^{−πm²/t} = e^{πim²(−1/z)/120}. Then 2F_c(z) = 120·(120)^{−3/2}·(−iz)^{−3/2}·Σ_m m·e^{πim²(−1/z)/120}·(−i)·Σ_a c(a)e^{2πima/120} = (−iz)^{−3/2}·2F_ĉ(−1/z).

(ii) The identity

  (F0)  (−i/√120)·Σ_{a mod 120} χ̂(a)·e^{2πima/120} = −𝒮·χ̂(m)  for all m

holds exactly (`s2_proof.py f`: both sides in ℚ(w), w = e^{2πi/240}, difference reduced to 0 modulo the 240th cyclotomic polynomial, for all m modulo 120). With (i): ĝ(z) = −(−iz)^{−3/2}·𝒮·ĝ(−1/z); replace z by −1/z. The shift: n² ≡ 1 (mod 120) on the support of χ₁ and n² ≡ 49 on that of χ₇.

(iii) The series F_ĉ has no constant term, so (i) gives the bound at 0. At −1: ĝ(z − 1) = F_c(z) with c(n) = χ̂(n)·e^{−πin²/120}, which is odd and 120-periodic, and (i) applies again. ∎

(F0) says that √(2/60)·Σ_{a=1}^{59} sin(πma/60)·χ̂(a) = −𝒮·χ̂(m): this is Observation W of v38 (the level-60 sine matrix is −𝒮 on the two combinations), now exact.

---

## 2. A Mordell integral is a period integral

For |c| < ½ let ϑ_c(z) = Σ_{n≥0} (−1)ⁿ·(n + ½)·cos(2πc(n + ½))·e^{πi(n+½)²z}.

**Lemma P2 (proved).** For Im σ > 0 and |c| < ½:

  ∫_ℝ e^{πiσw²}·cosh(2πcw)/cosh(πw) dw = 2e^{−πi/4}·∫₀^{i∞} ϑ_c(z)·(z + σ)^{−1/2} dz.

This is Zwegers' theorem for the Mordell integral: the case a = 0, b = c of Theorem 1.16 (2), p. 18 of his thesis (arXiv:0807.4834), where g_{1/2, c+1/2} = 2i·ϑ_c (read from the page image by the research session, 29 Dec 2026, request L25; the proof was written out here before the thesis was at hand).

Proof. Write a = n + ½.

- *Partial fractions.* cosh(2πcw)/cosh(πw) = (2/π)·Σ_{n≥0} (−1)ⁿ·a·cos(2πca)/(w² + a²). (Residue theorem for f(ζ)/(ζ − w) on the squares with corners ±N ± iN: on the vertical sides f = O(e^{(2|c|−1)πN}), on the horizontal sides |f(x ± iN)| ≤ cosh(2πcx)/cosh(πx), which is integrable; the residues of f at ±ia are ±(−1)ⁿcos(2πca)/(πi).)
- *The partial sums are bounded on ℝ, uniformly.* The sums Σ_{n≤M} (−1)ⁿcos(2πca) are bounded by 1/cos(πc), and a ↦ a/(w² + a²) is unimodal on [½, ∞) with supremum ≤ 2; Abel summation gives a bound independent of M and w. Since e^{πiσw²} is integrable, the sum can be taken out of the w-integral.
- *One term.* For z on the imaginary axis ∫_ℝ e^{πi(z+σ)w²}dw = e^{πi/4}·(z + σ)^{−1/2}. Multiply by e^{πia²z} and integrate over z; the double integral converges absolutely, and ∫₀^{i∞} e^{πi(a²+w²)z}dz = i/(π(a² + w²)). So ∫_ℝ e^{πiσw²}/(w² + a²) dw = π·e^{−πi/4}·∫₀^{i∞} e^{πia²z}·(z + σ)^{−1/2} dz.
- *The sum goes into the z-integral.* On z = iy, y ≥ 1, the series converges absolutely with a bound C·e^{−πy/4}. For 0 < y ≤ 1 the partial sums of ϑ_c(iy) are bounded by C·y^{−1/2} (Abel summation with a·e^{−πa²y}, whose supremum is (2πey)^{−1/2}), and y^{−1/2}·|iy + σ|^{−1/2} is integrable. ∎

The Mordell integral of v24 in this form. L(r, α) = ∫₀^∞ e^{−3αx²/2}·[cosh((3r − 2)αx) + cosh((3r − 1)αx)]/cosh(3αx/2) dx. With w = 3αx/(2π) and σ = 2πi/(3α) (Im σ > 0 exactly when Re α > 0):

  L(r, α) = (2π/(3α))·e^{−πi/4}·∫₀^{i∞} [ϑ_{c₁} + ϑ_{c₂}](z)·(z + σ)^{−1/2} dz,  (c₁, c₂) = (4/15, 1/15) for r = 2/5, (7/15, 2/15) for r = 1/5.

In the variable z′ = 30z: ϑ_{k/15}(z′/30) = ½·Σ_{n odd ≥ 1} n·ε_k(n)·e^{πin²z′/120} with ε_k(n) = (−1)^{(n−1)/2}·cos(πkn/15). Put v(n) = (ε₄ + ε₁, ε₇ + ε₂)ᵀ(n) and 𝐯(z) = Σ_{n odd ≥ 1} n·v(n)·e^{πin²z/120}. Then

  (2.1)  𝐋(α) = (π/(3α))·e^{−πi/4}·30^{−1/2}·∫₀^{i∞} 𝐯(z)·(z + 20πi/α)^{−1/2} dz.

**Two finite identities (exact; `s2_proof.py f`, all odd n < 240, in ℚ(e^{2πi/240})).** With D, D₁ of Theorem 28 (ii):

  (FA)  𝒮·D₁·𝒮·D·v(n)·e^{πin²/120} = (√15/2)·e^{−πi/4}·χ̂(n),

  (FB)  D₁·𝒮·v(n)·e^{−πin²/120} = (√15/2)·χ̂(n).

So 𝒮D₁𝒮D·𝐯(z) = (√15/2)·e^{−πi/4}·ĝ(z − 1) and 𝒮D₁𝒮·𝐯(z) = (√15/2)·𝒮·ĝ(z + 1).

**Corollary C (proved).** D₁⁻¹·e^{πin²/120}·χ̂(n) = (χ_A, −χ_B)ᵀ(n) =: χ^{AB}(n), so (FB) reads v(n) = (√15/2)·𝒮·χ^{AB}(n), and (2.1) becomes

  𝐋(α) = (π·e^{−πi/4}/(6√2·α))·𝒮·∫₀^{i∞} g^{AB}(z)·(z + 20πi/α)^{−1/2} dz,  g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)·e^{πin²z/120},  Re α > 0.

Verified at three α to 10⁻²⁵ (§5, line l). So the two Mordell integrals of Theorem 17 are 𝒮 times the period integral of the unsigned theta pair, whose characters are the real and imaginary part of Garvan's χ₆₀.

---

## 3. The theorem

**Theorem 33 (proved, given Theorem 28 (ii) of v36 and the holomorphy of N on the cut plane, v35).** N(τ) = P(τ) for all τ in ℂ ∖ (−∞, 0].

Proof. Let Im τ > 0 and t = 2πi/(τ − 1); then Re t > 0 and Re(τt) > 0. Theorem 28 (ii): N = A + B with

  A = (√15·t/π)·e^{πi/4}·𝒮D₁𝒮D·𝐋(10t),  B = −(√15·t/π)·i·(−iτ)^{1/2}·𝒮D₁𝒮·𝐋(10τt).

- *The first half.* By (2.1) with α = 10t (20πi/α = τ − 1) and (FA): A = (√15/(30√30))·(√15/2)·e^{−πi/4}·∫₀^{i∞} ĝ(z − 1)·(z + τ − 1)^{−1/2} dz. The constant is e^{−πi/4}/(4√30) = κ. With u = z − 1:

    A = κ·∫_{−1}^{−1+i∞} ĝ(u)·(u + τ)^{−1/2} du.

- *The second half.* By (2.1) with α = 10τt (20πi/α = 1 − 1/τ) and (FB): B = −i·(−iτ)^{1/2}·τ^{−1}·κ·𝒮·∫_{1}^{1+i∞} ĝ(u′)·(u′ − 1/τ)^{−1/2} du′. Substitute u′ = −1/u; u runs over the half circle C: u = −1/(1 + iy) from −1 to 0. There
  - ĝ(u′) = −(−iu)^{3/2}·𝒮·ĝ(u) = −e^{−3πi/4}·u^{3/2}·𝒮·ĝ(u) (Lemma P1 (ii));
  - u′ − 1/τ = −(u + τ)/(uτ) lies in the upper half-plane, as does u + τ, and arg(−1/(uτ)) = π − arg u − arg τ ∈ (−π, π); the two arguments add up to a number in (−π, 2π) that is congruent to one in (0, π), hence equal to it. So (u′ − 1/τ)^{−1/2} = −i·u^{1/2}·τ^{1/2}·(u + τ)^{−1/2};
  - du′ = u^{−2}du.

  The product is e^{−πi/4}·τ^{1/2}·𝒮·ĝ(u)·(u + τ)^{−1/2}du, and with (−iτ)^{1/2} = e^{−πi/4}τ^{1/2} and 𝒮² = 1:

    B = −i·e^{−πi/2}·κ·∫_{C, −1→0} ĝ(u)·(u + τ)^{−1/2} du = κ·∫_{C, 0→−1} ĝ(u)·(u + τ)^{−1/2} du.

- *The contour.* A + B is κ times the integral of ĝ(u)(u + τ)^{−1/2} along C from 0 to −1 and then up the line Re u = −1. The integrand is holomorphic on the upper half-plane (−τ lies below the axis), exponentially small at the cusps 0 and −1 (Lemma P1 (iii); both paths at each cusp are perpendicular to the real axis) and O(e^{−π·Im u/120}) at i∞. By Cauchy's theorem the path can be moved to the imaginary axis: A + B = P(τ).
- *Continuation.* N and P are holomorphic on ℂ ∖ (−∞, 0] and agree on the upper half-plane. ∎

The two halves were also compared numerically with the two pieces of the contour, separately (§5, line s).

---

## 4. Consequences

**Lemma P3 (proved).** For Im τ < 0:

- (i) ½·Θ̂(τ) = κ·∫_{−τ}^{−τ+i∞} ĝ(z)·(z + τ)^{−1/2} dz;
- (ii) Θ̂(τ) − c(τ)·𝒮·Θ̂(−1/τ) = 2P(τ).

Proof. (i) Termwise, with z = −τ + is: ∫ e^{πin²z/120}(z + τ)^{−1/2}dz = e^{−πin²τ/120}·e^{πi/4}·√120/n, and κ·n·e^{πi/4}·√120/n = ½. The sum of the absolute values converges because Im τ < 0.

(ii) Both sides are holomorphic on the lower half-plane, so it is enough to take τ = −iy, y > 0. Then −τ = iy, c(τ) = i·y^{−1/2}, −1/τ = −i/y.
- P(−iy): the path runs up the imaginary axis, passing iy on the right. Below iy, at z = iv, the principal root is (z + τ)^{−1/2} = e^{πi/4}(y − v)^{−1/2}; above iy the integral is ½Θ̂(τ) by (i). So P(−iy) = ½Θ̂(−iy) + κ·e^{3πi/4}·X, X = ∫₀^y ĝ(iv)·(y − v)^{−1/2} dv.
- ½Θ̂(−i/y) = κ·∫_{i/y}^{i∞} ĝ(z)·(z − i/y)^{−1/2} dz by (i). Put z = i/v, v from y to 0: ĝ(i/v) = −v^{3/2}·𝒮·ĝ(iv), (z − i/y)^{−1/2} = e^{−πi/4}(vy)^{1/2}(y − v)^{−1/2}, dz = −i·v^{−2}dv. So ½Θ̂(−i/y) = −i·κ·e^{−πi/4}·y^{1/2}·𝒮·X, and c(τ)·𝒮·½Θ̂(−1/τ) = κ·e^{−πi/4}·X = −κ·e^{3πi/4}·X.
- Hence ½Θ̂(τ) − c(τ)𝒮·½Θ̂(−1/τ) = ½Θ̂(τ) + κe^{3πi/4}X = P(τ). ∎

That q^{1/120}A(q) and q^{49/120}B(q) are Eichler integrals of weight-3/2 theta functions, modular of weight ½ up to smooth functions at the rationals, is Lawrence–Zagier, Asian J. Math. 3 (1999), §4, pp. 101–104 (read from the page images by the research session, 29 Dec 2026, L25; their names are Θ̃₊, Θ̃₋, there is no function called B). The lemma is this statement in the lower half-plane for the twisted pair.

**Corollary A (Observation F1 of v38; proved, given Theorem 33).** For Im τ < 0 the unique solution of the continued law G(τ) = c(τ)·𝒮·G(−1/τ) + N(τ) is

  G(τ) = ½·(Θ₁, −Θ₇)(τ) = κ·∫_{−τ}^{i∞} ĝ(z)·(z + τ)^{−1/2} dz.

So the other side of φ₀(r) is ½·A(−1/r) and that of φ₁(r) is −½·B(−1/r), as observed in v38.

Proof. By Lemma P3 (ii) and Theorem 33, ½Θ̂ satisfies the law. By Proposition X (iii) of v38 the solution is unique. ∎

**Corollary B (the completion; proved, given Theorem 33).** For Im τ > 0 let R(τ) = κ·∫_{−τ̄}^{i∞} ĝ(z)·(z + τ)^{−1/2} dz and Ĥ = Φ̃ − R. Then

- Ĥ(τ) = (−iτ)^{−1/2}·𝒮·Ĥ(−1/τ) and Ĥ(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})·Ĥ(τ);
- ∂Ĥ/∂τ̄ = −κ·(2i·Im τ)^{−1/2}·conj ĝ(τ).

So (φ₀, φ₁), in the form Φ̃, is a vector-valued mock modular form of weight ½ on the group generated by τ → −1/τ and τ → τ + 2, with shadow proportional to ĝ = (g₁, −g₇).

Proof. In R(−1/τ) = κ·∫_{1/τ̄}^{i∞} ĝ(z)(z − 1/τ)^{−1/2}dz substitute z = −1/u; u runs from −τ̄ to 0 inside the upper half-plane. The three factors are those of the second half in §3 (the argument about the root used only that u, τ and z − 1/τ are in the upper half-plane). So c(τ)·𝒮·R(−1/τ) = κ·∫_{−τ̄}^{0} ĝ(u)(u + τ)^{−1/2}du and R(τ) − c(τ)𝒮R(−1/τ) = κ·∫₀^{i∞} = P(τ) = N(τ) = Φ̃(τ) − c(τ)𝒮Φ̃(−1/τ). The shift: Φ̃(τ + 2) has this multiplier (v36), and R(τ + 2) = κ·∫_{−τ̄}^{i∞} ĝ(z − 2)(z + τ)^{−1/2}dz with Lemma P1 (ii). The derivative: only the lower limit depends on τ̄, and ĝ(−τ̄) = conj ĝ(τ) because χ̂ is real. ∎

Remarks.

- **The picture.** N is one holomorphic function on the cut plane, the integral of κ·ĝ(z)(z + τ)^{−1/2}dz from 0 to i∞. Above the axis it is the obstruction to modularity of the mock pair, and the correction term R is the integral of the same differential from −τ̄. Below the axis the point −τ is in the upper half-plane, the integral from −τ converges, and it is the solution. So v38's "mock above, false below" is: non-holomorphic Eichler integral above, holomorphic Eichler integral below, of one theta pair.
- **The factor ½.** v38 had no explanation for the ½ in G = ½Θ̂. It is the constant κ: with the normalisation in which the period integral equals N, the Eichler integral from −τ is ½Θ̂ (Lemma P3 (i)). Equivalently, the period function of Θ̂ is 2P, because the two terms of Θ̂ − c𝒮Θ̂∘(−1/τ) contribute equally.
- **The literature.** That the shadows of the fifth-order functions f₀, f₁, F₀, F₁, ψ₀, ψ₁, φ₀, φ₁ are unary theta series of weight 3/2 is Zwegers' theorem (thesis, Propositions 4.10 and 4.13 with Proposition 4.2; read from the page images 29 Dec 2026, L25). χ₀, χ₁ are not treated in the thesis (§4.5, p. 83). The other instance's notes report that (2 − χ₀, χ₁) are the theta coefficients of the index-30 form Q₃₀ of Dabholkar–Murthy–Zagier with the unsigned classes χ_A, χ_B. Here the pair is (φ₀, φ₁) in the variable r = e^{πiτ}, and the characters are χ_A, χ_B twisted by (−1)^{(n²−1)/120}, (−1)^{(n²−49)/120}, which is the shift τ → τ + 1 (Corollary C shows the untwisted pair behind the Mordell integrals). I did not compare normalisations with either source.
- **Garvan's indefinite series.** The lead asked whether ½(Θ₁, −Θ₇) is the false theta function "attached to the b-part" of Garvan's Hecke–Rogers series. What is shown here is the statement in terms of shadows. The link to the b-part of the indefinite series was not examined.

---

## 5. Numerics (`psi_star/v51/run_log.txt`)

| line | check | result |
|---|---|---|
| s1 a | ĝ(−1/z) + (−iz)^{3/2}𝒮ĝ(z) at four z | ≤ 4·10⁻²² |
| s1 b | N(τ) from the kernel integrals (`v38/other.py`) against P(τ), ten (τ, ray) pairs: τ = i (two rays), 0.9 + 0.3i, −0.4 + 0.8i, 1.4 + 0.2i, 0.6 − 0.7i (two rays), −0.3 − 0.9i, 2.3 − 0.8i, 0.2 − 0.4i | ≤ 9·10⁻²¹ |
| s1 c | from the series of φ₀, φ₁ alone: Φ̃(τ) − c𝒮Φ̃(−1/τ) against R(τ) − c𝒮R(−1/τ), τ = 0.3 + 0.8i, −0.4 + 0.6i, i, 0.2 + 0.35i | ≤ 4·10⁻²³ |
| s1 d | below the axis: ½Θ̂ against the Eichler integral; Θ̂ − c𝒮Θ̂∘(−1/τ) against 2P; three τ | ≤ 7·10⁻²³ |
| s2 z | Lemma P2 at five (σ, c), c = 4/15, 7/15, 1/15, 2/15, −1/3 | ≤ 2·10⁻²⁶ |
| s2 f | (F0) for all m mod 120; (FA), (FB) for the 120 odd n < 240 | exact (remainder 0 modulo the 240th cyclotomic polynomial) |
| s2 s | the two halves A, B of the Mordell form against the two pieces of the contour, τ = 0.3 + 0.8i, −0.4 + 0.6i, 0.9 + 0.5i | ≤ 3·10⁻²⁶ |
| s2 l | Corollary C at α = 3 + i, 0.8 − 2.5i, 12 | ≤ 2·10⁻²⁵ |

Line s1 b is independent of the proof: it uses the kernel integrals, not the Mordell form. At τ = i: N = P = (0.07827368345, −0.275534873646).

---

## 6. Open

1. **Observation F2 (ψ₀, ψ₁).** By Corollary C the Mordell term M(x) of Theorem 16 is 𝒮 times the period integral of g^{AB} at the point −1/x. For x below the axis the continuation across the positive real axis takes −1/x across the negative real axis, that is, across the cut of the period integral: the continued M is the period integral on its second sheet (the root changes sign on the part of the path from 0 to 1/x). With Lemma P3 for g^{AB} and the law of g^{AB} under z → −1/z, which by Lemma P1 (i) leads to the argument −4/z (the characters have period 60), this should give F2 with its nome Q². Not carried out here. Done in v52 (Theorem 34 there).
2. **The other side for general z** (v38 §7 item 2), now with the question sharpened: is 𝒥(a) below the axis the Eichler-type integral of a Jacobi theta function in a?
3. **Normalisations against the literature:** Zwegers' thesis (Propositions 4.10, 4.13) and Gordon–McIntosh for the shadows; Dabholkar–Murthy–Zagier §9.5 for Q₃₀; Garvan's b-part.
4. **Theorem 28 (ii) without the quoted law.** Theorem 33 inherits the dependence of Theorem 17 on the printed law of χ₀, χ₁. A direct evaluation of the kernel integral as a period integral (a Fourier transform in which 1/Φ_b supplies the factor 5, v24 §3) would remove it.
5. Unchanged: the open items of v38 §7 (3–5), v49 and v50.

---

## 7. Scripts (`psi_star/v51/`)

- `s1_shadow.py [a b c d]`: the statements as wholes (S-law of ĝ; N against P in both half-planes; the completion above the axis from the series alone; the Eichler integral and the period function of the false theta pair below). 2.5 minutes.
- `s2_proof.py [z f s l]`: the steps of the proof (Lemma P2; the finite identities exactly; the two halves of the Mordell form against the two pieces of the contour; Corollary C). 2 minutes.
- `run_log.txt`: the complete output of both. `README.md`: requirements and numerical notes.
