# Mock theta search: addendum v90 (the proof of Observation M7: the solutions of v86 in terms of the regularised sums; M4 and M5 of v86 are theorems)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the proof of Observation M7 of `addendum-v89.md`. Done (Theorem 92). The proof does not compute the connection between the solutions at z = 0 and z = ∞ in general. It uses the direction as a second variable: the difference D of the two sides solves the equation without the 1 in z and is an elliptic function of d, and a function with these two properties and poles only where the spiral of the direction passes through z is 0 (Lemma P66). What remains is to show that D has no other poles. In the direction this needs one connection formula, at the single direction μ = Q^{1/2}, and that one is a comparison of Laurent coefficients which reduces to Euler's product (Lemma P65). So Observations M4 and M5 of v86 are theorems, M4 given Theorem 89 of v88. Scripts and output are in `psi_star/v90/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v90/check_v89_90.py`, own code from the text; q-Borel sums as in my v82 check, Hi and Tt as in my v85 check; nothing from `limit_q.py`, `flat_q.py` or the scripts of v90; a spot check, 30 digits at B = Q = 0.3 + 0.25i, z = 0.7 − 0.4i, generic directions). Theorem 92 (M7) at three d, Ĝ_d from Hi, Tt and Θ_d = m(−ζQ^{−1/4}, Q^{1/2}, d) against 𝒰_μ + τ(d)R_μ with μ = d²Q^{1/2} (≤ 2.4·10⁻²⁹, and 4·10⁻³⁰ at a second z); Lemma P65, the connection formula at μ = Q^{1/2} (1.9·10⁻³⁰). Not checked: Lemma P66 and the proof itself; the consequences for M4 go through Theorem 91 (integrals).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v90/check_further_v89_90.py`, own code from the text; no integrals):* Lemma P64, R_μ as the bilateral series Ψ, at two (μ, z) (≤ 5·10⁻³¹); Lemma P66, the proof read and its recursion c_k = (w/(rQ))·r^{k+2}(rᵏ − 1)·c_{k+2} and the growth of |c_{k+2}/c_k| recomputed symbolically from the equation in d, with the period R_{Qμ} = R_μ that the reduction uses (7·10⁻³²).

Labels: **proved**, **proved, given …**, **classical** (quoted from memory, checked numerically here), **verified** (numerics, 30 digits).

Notation of v85, v86 and v89, at the base Q (the B of v89 is Q here): J = (Q;Q)∞, j(t) = j(t; Q), θ₁(x) = j(−x), λ(t) = t·(d/dt) log j(t; Q), L₋₁u = u − (z/Q)σu + (z/Q²)σ²u with (σu)(z) = u(z/Q), the flat solution n, the parts R_μ and K₁ of the sums at E = −1, and 𝒰_μ = K₁ − (z∂_z + λ(−μz) − λ(μ) + ½)·R_μ. From v86: z = −ζ², Hi(ζ) = Σ_{n≥0} (−ζ)ⁿQ^{(n²+2n)/4}/(Q;Q)ₙ, Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d), and Ĝ_d = ½[Hi(−ζ)𝒯̂_d(ζ) + Hi(ζ)𝒯̂_d(−ζ)] with 𝒯̂_d = J·Θ_d − Tt. New: r = Q^{1/2}, j_r(t) = j(t; r), J_r = (r;r)∞, λ_r(t) = t·(d/dt) log j(t; r); and the bilateral series

  Ψ(μ, w) = Σ_{m∈ℤ} (μ;Q)_m·Q^{m(m+1)/2}·wᵐ,  (μ;Q)_m = (μ;Q)∞/(μQᵐ;Q)∞,

which converges for all w ≠ 0 and μ ∉ Q^ℤ.

---

## 0. Summary

1. **Theorem 92 (Observation M7 of v89; proved).** For every d with d ∉ r^ℤ and μ = d²·r ∉ Q^ℤ, and all z:

     Ĝ_d(z) = 𝒰_μ(z) + τ(d)·R_μ(z),  τ(d) = λ_r(d) − ½ − λ(μ).

   Equivalently Ĝ_d = K₁ − (z∂_z + λ(−μz) − λ_r(d) + 1)·R_μ.
2. **Consequences.**
   - **M5 of v86 (proved).** The three solutions of v86 are Ĝ^{(k)} = 𝒰_{μ_k} with μ₁ = −Q^{1/2}, μ₂ = Q^{1/2}, μ₃ = −1; x → x + 1 exchanges the first two and fixes the third.
   - **M4 of v86 (proved, given Theorem 89 of v88).** By Theorem 91 (b) of v89.
   - **The lattice (proved, given Theorem 89).** The values Ĝ(−Qᵏ) of v85, the common values of the three Ĝ^{(k)} there, satisfy the law of the integrals (the rows a = ½, ½ + x of M4).
   - **A connection formula in every direction (proved).** [λ_r(d) − λ_r(−d)]·R_μ = Ĝ_d − Ĝ_{−d} = ½J·[Hi(−ζ)h(ζ) + Hi(ζ)h(−ζ)] with h = Θ_d − Θ_{−d}, a quotient of theta functions.
3. **The method (Lemma P66; proved).** Let D(d, z) be holomorphic on the set of all (d, z) with d, z ≠ 0 and d²rz ∉ −Q^ℤ, with D(rd, z) = D(d, z) and L₋₁D = 0 in z. Then D = 0. On a curve d²rz = −w the two properties give a second-order equation in d alone, for a function holomorphic on d ≠ 0, and its Laurent coefficients vanish one after the other. No residue on the spiral has to be computed.
4. **The one connection formula that is needed (Lemma P65; proved).**

     R_{Q^{1/2}}(z) = ½J·[Hi(−ζ)/j_r(−ζQ^{−1/4}) + Hi(ζ)/j_r(ζQ^{−1/4})].

   After multiplication by the denominators both sides are Laurent series in ζ². The coefficients are equal by Euler's product and (r;r)∞ = (r;r²)∞(r²;r²)∞.
5. **Not done.** The questions of v89 §6 items 2, 3: which solution is the other side off the lattice, and M1 to M3 of v85.

---

## 1. Two lemmas on R_μ

**Lemma P64 (R_μ as a bilateral series; proved).** R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ;Q)∞).

*Proof.* By v89 §1 Remark 1, R_μ(z) = −z⁻¹Σ_n 1/((μQ^{−n−1};Q)∞·θ₁(μQ^{−n}z)). θ₁(x/Q) = (x/Q)θ₁(x) gives θ₁(μQ^{−n}z) = (μz)ⁿQ^{−n(n+1)/2}θ₁(μz), and 1/(μQ^{−n−1};Q)∞ = (μ;Q)_{−n−1}/(μ;Q)∞. Put m = −n − 1. ∎

For m < 0, (μ;Q)_m = (−1)ᵐμᵐQ^{m(m−1)/2}/(Q/μ;Q)_{−m}; so the terms of Ψ with m → −∞ are of size |Q|^{m²}, and the series converges for all w ≠ 0.

**Lemma P65 (the connection at μ = Q^{1/2}; proved).** As in §0 item 4.

*Proof.* j_r(x)·j_r(−x) = j(x²; Q)·J_r²/J, and j(Q·t) = −t⁻¹j(t). With x = ζQ^{−1/4}: j_r(ζQ^{−1/4})·j_r(−ζQ^{−1/4}) = j(ζ²/r)·J_r²/J, and θ₁(rz) = j(rζ²) = −(r/ζ²)·j(ζ²/r). So by Lemma P64 the claim is

  ζ²·Ψ(r, −rζ²)/(r;Q)∞ = (J²/J_r²)·½[Hi(−ζ)·j_r(ζQ^{−1/4}) + Hi(ζ)·j_r(−ζQ^{−1/4})].  (1)

The right side is J²/J_r² times the even part of Hi(−ζ)·j_r(ζQ^{−1/4}). Hi(−ζ) = Σ_{n≥0} ζⁿr^{(n²+2n)/2}/(Q;Q)ₙ is entire, and j_r(ζQ^{−1/4}) = Σ_{k∈ℤ} (−1)ᵏr^{k(k−2)/2}ζᵏ. The coefficient of ζ^{2M} in the product is

  Σ_{n≥0} (−1)ⁿ·r^{(n−M+1)² + M² − 1}/(Q;Q)ₙ = r^{M²−1}·r^{k²}·(r^{1−2k}; r²)∞,  k = M − 1,

by Euler's Σ_n (−1)ⁿq^{n(n−1)/2}xⁿ/(q;q)ₙ = (x;q)∞ with q = r². The coefficient of ζ^{2M} on the left of (1) is the term m = k: (−1)ᵏr^{M²−1}/(r^{2k+1}; r²)∞. So (1) is

  (−1)ᵏ/(r^{2k+1}; r²)∞ = (J²/J_r²)·r^{k²}·(r^{1−2k}; r²)∞  for all k ∈ ℤ.

For k ≥ 0, (r^{1−2k}; r²)∞ = (−1)ᵏr^{−k²}(r;r²)_k(r;r²)∞ and 1/(r^{2k+1}; r²)∞ = (r;r²)_k/(r;r²)∞. For k = −p < 0 the left side is r^{p²}/((r;r²)_p(r;r²)∞) and the right side is (J²/J_r²)·r^{p²}(r;r²)∞/(r;r²)_p. In both cases the identity is J_r = J·(r;r²)∞. ∎

(Checks: §4 lines 2, 3.)

---

## 2. The lemma in two variables

**Lemma P66 (proved).** As in §0 item 3.

*Proof.* Fix w ∉ Q^ℤ, w ≠ 0, and put D̃(d) = D(d, −w/(rd²)). The curve z = −w/(rd²) does not meet the excluded set, so D̃ is holomorphic on d ≠ 0. By the period in d, D̃(rd) = D(rd, −w/(r·r²d²)) = D(d, z/Q) and D̃(r²d) = D(d, z/Q²). So L₋₁D = 0 is

  d²·D̃(d) = −(w/(rQ))·D̃(rd) + (w/(rQ²))·D̃(r²d).

For D̃ = Σ_{k∈ℤ} c_k dᵏ this is c_k = (w/(rQ))·r^{k+2}(rᵏ − 1)·c_{k+2}.

- k = 0: c₀ = 0.
- If c_k ≠ 0 for some k ≥ 1, then c_{k+2j} ≠ 0 for all j ≥ 0 and |c_{k+2}/c_k| = |Q|/(|w|·|r|^{k+1}·|rᵏ − 1|) → ∞, so the series diverges for every d. So c_k = 0 for k ≥ 1.
- c₋₁ is a multiple of c₁ and c₋₂ of c₀, and so on downwards. So c_k = 0 for k < 0.

So D̃ = 0 for every such w, and these curves cover the domain of D. ∎

---

## 3. The theorem

**Two classical facts.**

- (pf) Σ_{n∈ℤ} (−1)ⁿq^{n(n+1)/2}/(1 − qⁿx) = (q;q)³∞/j(x; q).
- (res) As a function of d, m(x, q, d) is meromorphic on d ≠ 0 with m(x, q, qd) = m(x, q, d), and has simple poles at d ∈ q^ℤ and at xd ∈ q^ℤ. Its residue at d = 1 is 1/j(x; q): the prefactor 1/j(d; q) has the residue −1/(q;q)³∞ there, and Σ_n (−1)ⁿq^{n(n−1)/2}/(1 − q^{n−1}x) = −(q;q)³∞/j(x; q) by (pf).

(Check: §4 line 1.)

**Theorem 92 (proved).** As in §0 item 1.

*Proof.* Let D(d, z) = Ĝ_d(z) − K₁(z; μ) + (z∂_z + λ(−μz) − λ_r(d) + 1)·R_μ(z) with μ = d²r. Since λ(μ) − ½ + τ(d) = λ_r(d) − 1, the claim is D = 0. I check the three conditions of Lemma P66.

*The equation.* L₋₁Ĝ_d = 1 (Theorem 87 (a) of v86), and L₋₁[K₁ − (z∂_z + λ(−μz))R_μ] = 1, L₋₁R_μ = 0 (Theorem 90 of v89). So L₋₁D = 0.

*The period.* Ĝ_{rd} = Ĝ_d by (m3) of v86. Under d → rd, μ → Qμ; R_μ and K₁ do not change, and λ(−Qμz) − λ_r(rd) = λ(−μz) − λ_r(d) by (λ1) at both bases. So D(rd, z) = D(d, z).

*The poles.* D is meromorphic in (d, z). Its polar set is contained in three sets:

- 𝓛: μz ∈ −Q^ℤ. Here θ₁(μz) = 0 (the poles of R_μ, K₁ in z), λ(−μz) has its poles, and Θ_d(±ζ) has the poles ∓ζQ^{−1/4}d ∈ r^ℤ, which is ζ²d² ∈ Q^{ℤ+1/2}, the same set. This is the set that Lemma P66 allows.
- d ∈ r^ℤ. By the period it is enough to look at d = 1, where μ = Q^{1/2}. R_μ and K₁ are regular there. By (res), Ĝ_d has a simple pole with the residue ½J·[Hi(−ζ)/j_r(−ζQ^{−1/4}) + Hi(ζ)/j_r(ζQ^{−1/4})]. The term −λ_r(d)·R_μ has a simple pole with the residue −R_{Q^{1/2}}(z). By Lemma P65 the two cancel.
- μ ∈ Q^ℤ. It is enough to look at μ = 1, that is d = ±r^{−1/2}; Ĝ_d is regular there. By Lemma P51 (ii), K(z; μ, E) − K(z; μ′, E) = 𝔢(z; μ, μ′)·ρ(−E/z)/j(−z) (v89, proof of Theorem 90 (c)), and 𝔢 has a simple pole at μ = 1 with the residue −μ′j(1/μ′)/j(μ′) = 1. So R_μ and K₁ have simple poles at μ = 1 with the residues n/J and (z∂_z + λ(−z))n/J. And λ_r(±r^{−1/2}) = 1 (from (λ1), (λ2) at the base r), so (λ_r(d) − 1)·R_μ is regular. The residue of D in μ is −(z∂_z + λ(−z))n/J + (z∂_z + λ(−z))n/J = 0.

So D is holomorphic outside 𝓛, and Lemma P66 gives D = 0. ∎

*Remarks.*

1. **Where the direction enters.** The proof never computes a residue on the spiral of the direction, where both sides have their poles in z and where a comparison would need the values of Hi at the poles. Those residues agree as a consequence.
2. **The form K₁ − (z∂_z + λ(−μz) − λ_r(d) + 1)R_μ** shows what the direction d of v86 is: a square root of the direction μ of the sum (up to the factor r), and it enters only through the constant λ_r(d) in the q-logarithm. The two square roots ±d give the two solutions Ĝ_{±d} on the same spiral.
3. **The same method for other statements.** Lemma P66 is a statement about any family of solutions that is elliptic in the direction. It might shorten the step of Theorems 82, 83, 89 that compares two directions; not tried here. v91 tries it: the method works for the family (Lemma P67, Theorem 93 there) and gives a second proof of the comparison of directions in Theorem 89, with the constant of the image of the flat solution as an input; it does not remove Theorem 64.

(Checks: §4 lines 4, 5, and v89 §5 line 5 for the theorem itself.)

**Corollaries.**

- *M5 and the three sets (proved).* As in v89 §4: τ(1/d) = −τ(d), and for the sets C₁, C₂, C₃ the means are 𝒰_μ at μ = −Q^{1/2}, Q^{1/2}, −1. 𝒰_μ depends on z, μ and Q only; under x → x + 1, Q^{1/2} changes sign.
- *M4 (proved, given Theorem 89 of v88).* Theorem 91 (b) of v89 at the three points of order two.
- *The connection formula (proved).* Subtract the theorem at d and −d: the direction μ is the same, and τ(d) − τ(−d) = λ_r(d) − λ_r(−d). The difference Θ_d − Θ_{−d} is a theta quotient by Lemma P51 (i).

---

## 4. Numerics (`psi_star/v90/run_log.txt`)

x = 0.3 − 0.6i and −0.4 − 0.7i (Q = e^{−2πix}); z = 0.7 − 0.4i, 1.07 + 0.73i; 30 digits.

| line | statement | result |
|---|---|---|
| 1 | (pf) at the base r, x = 0.6 + 0.35i; (res), the residue as a quotient with step 10⁻¹² | 4·10⁻³¹; 5·10⁻¹² |
| 2 | Lemma P64 at α = 0.2 + 0.1i, −0.33 + 0.27i | ≤ 10⁻³¹ |
| 3 | Lemma P65 | ≤ 10⁻³¹ |
| 4 | (μ − 1)R_μ → n/J and (μ − 1)K₁ → (z∂_z + λ(−z))n/J at μ = 1 + 10⁻¹⁰ | 3·10⁻¹¹; 2·10⁻¹² |
| 5 | D at d = 0.4 + 0.9i, −1.3 + 0.2i (z∂_zR_μ by a difference quotient) | ≤ 7·10⁻²⁵ |
| 5 | D(rd) − D(d) | ≤ 8·10⁻²⁵ |
| 5 | \|D\| at d = 1 + 10⁻⁶, 1 + 10⁻⁸, where \|Ĝ_d\| is 8·10⁶ at the second point | ≤ 4·10⁻²¹, ≤ 2·10⁻¹⁷ |
| 5 | \|D\| at d = r^{−1/2}(1 + 10⁻⁶), r^{−1/2}(1 + 10⁻⁸), where \|K₁\| is 8·10⁵ at the second point | ≤ 5·10⁻¹⁹, ≤ 6·10⁻¹⁷ |
| 6 | the connection formula at the two d of line 5 | ≤ 1.1·10⁻³⁰ |

The theorem itself without a difference quotient is v89 §5 line 5 (≤ 1.5·10⁻³¹ at three d, ≤ 5·10⁻³¹ for the three sets).

---

## 5. Open items

1. The other side of 𝒢(z; q) off the lattice (v89 §6 item 2), and M1, M2, M3 of v85.
2. Lemma P66 for the family: a proof of the comparison of two directions in Theorem 89 by this lemma (Remark 3). Done in v91 (Lemma P67, Theorem 93 there), with the constant of the image of the flat solution as an input; so it does not remove Theorem 64.
3. An independent check of Lemmas P64 to P66 and of the three pole computations.

## Scripts

`psi_star/v90/connection.py` (2 minutes), `run_log.txt`, `README.md`.
