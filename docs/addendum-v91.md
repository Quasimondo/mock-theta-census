# Mock theta search: addendum v91 (the direction as a second variable for the whole family: a second proof of the main step of Theorem 89, the constant κ_y in closed form, and why Theorem 64 is still needed)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the idea noted in `addendum-v90.md` §3 Remark 3 and §5 item 2: use the lemma in two variables for the comparison of directions in Theorems 82, 83, 89. Result: it works, with one qualification. The difference D of the two sides of Theorem 89 is elliptic in the direction, and the two-variable lemma reduces the theorem to the vanishing of one residue of D, at the directions on the spiral Q^ℤ. That residue vanishes exactly when the integrals carry the flat solution of the dual member to the flat solution of the member with a definite constant (Lemma P67, Theorem 93). So the three-direction argument and Lemma P60 of v88 are not needed; in exchange the constant is an input and not an output. The hope of v88 §6 item 4, to remove the last use of the lattice points (Theorem 64), is not fulfilled, and §2 shows why the residue cannot be argued away. As a consequence of Theorem 89 the constant has a closed form simpler than the one in v88. Script and output are in `psi_star/v91/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v91/check_v91.py`, own code from the text; nothing from `two_variables.py`; a spot check of the parts without integrals, 30 digits). §3: κ₀ = (P;P²)∞/(2x·(−Q;Q)∞) against the constant of Lemma P50 of v83, x·κ₊·(−Q;Q)∞·J_Q³/(Π·J_B³) with κ₊ from Theorem 64, at four x with Im x < 0 (principal branches; relative ≤ 6·10⁻³¹), and the two laws of η quoted there (≤ 2·10⁻³¹); Lemma P67, the recursion for the Laurent coefficients read off from the equation (1.7·10⁻³⁰). Not checked: Theorem 93, Proposition W and §4 lines 1–3, which need the integrals.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v91/check_further_v91.py`, own code from the text; no integrals; 40 digits):* Proposition W at two (Q, E, C) with |E| = 1.7, 1.43: the two basis sequences of the recursion decay at both ends (end terms ≤ 2·10⁻⁶²), the combination with Σ r_k = 0 gives a nonzero U with L_E·U ≤ 8·10⁻⁴¹ at two z, and for a basis sequence L_E·U = −(1 + E)·Σ r_k (≤ 7·10⁻⁴¹). Also the residues of the sums at μ = 1 that the proof in §1 uses, n/(−s;B)∞ at two (B, s) (≤ 10⁻¹⁹, the step). Theorem 93 itself is still not checked (its residue formula contains the integrals).

Labels: **proved**, **proved, given …**, **verified** (numerics, 25 digits).

Notation of v88: a point (a, c₀, x) with Im x < 0, Q, P, E, w̃, z = e^{2πia}, T; the member (Q, E) with its sums f_μ and flat solution n_Q; the dual member (P², −w̃P) with g_ν, n_P; ν_y, j₀, i₀, i₁, Φ_y, 𝒦_y, L_E; μ = e^{2πiα}, ν = e^{2πiα/x}. Conditions as in Theorem 89: κ̂ > −½ and y ∉ {q, q², …}, so that −E ∉ Q^ℤ.

---

## 0. Summary

1. **Lemma P67 (two variables, for the family; proved).** Let D(α, a) be meromorphic on ℂ², with poles only on the set α + a ∈ ½ + ℤ + xℤ; elliptic in α for the lattice ℤ + xℤ; of period 1 in a; and with L_E·D = 0 in a, for some E with −E ∉ Q^ℤ. Then D = 0.
2. **Theorem 93 (proved, given Lemmas P56, P57 of v88).** Let D = f_μ(z) − Φ_y[g_ν](a). Then D satisfies all conditions of Lemma P67 except that it may have simple poles on α ∈ ℤ + xℤ, with

     Res_{α=0} D = (2πi)⁻¹·[n_Q(z)/(−E;Q)∞ − x·𝒦_y[n_P](a)/(w̃P;P²)∞].

   So Theorem 89 holds if and only if 𝒦_y[n_P] = κ_y·n_Q with κ_y = (w̃P;P²)∞/(x·(−E;Q)∞).
3. **Consequences.**
   - **The constant (proved, given Theorem 89).** κ_y = (w̃P;P²)∞/(x·(−E;Q)∞). At y = −q: κ₀ = (P;P²)∞/(2x·(−Q;Q)∞). This agrees with the form in Lemma P59 of v88 and with the constant of Lemma P50 of v83 (by the laws of η; §3).
   - **A second proof of the main step of Theorem 89 (proved, given the same as Theorem 89).** Lemma P59 with the value of κ₊ from Theorem 64 gives the constant; then Theorem 93 gives D = 0. Steps 2 to 4 of the proof in v88 (two directions, three directions, Lemma P60) are replaced by Lemma P67.
4. **What does not work.** The first proof needs only that 𝒦_y[n_P] is a multiple of n_Q and finds the constant; this one needs the constant. Neither removes Theorem 64. And the pole at α ∈ ℤ + xℤ cannot be dropped from Lemma P67 for free: for |E| > 1 the equation L_E·u = 0 has, for every spiral C·Q^ℤ, a nonzero solution with simple poles on that spiral only (§2).

---

## 1. The lemma and the theorem

**Lemma P67 (proved).** As in §0 item 1.

*Proof.* Fix c ∉ ½ + ℤ + xℤ and put D̃(α) = D(α, c − α). The line a = c − α does not meet the polar set, so D̃ is entire. D̃(α + 1) = D(α + 1, c − α − 1) = D̃(α), so D̃ is a holomorphic function of μ = e^{2πiα} on μ ≠ 0. D̃(α − x) = D(α − x, c − α + x) = D(α, a + x) with a = c − α, and α − x is μQ. With z = C/μ, C = e^{2πic}, the equation L_E·D = 0 is

  μ·D̃(μ) = (C/Q)·D̃(Qμ) + (EC/Q²)·D̃(Q²μ).

For D̃ = Σ_k c_kμᵏ: c_{k−1} = C·Q^{k−1}(1 + E·Q^{k−1})·c_k, and no factor vanishes. If c_k ≠ 0 for some k, then c_{k−j} ≠ 0 for all j ≥ 0 and |c_{k−1}/c_k| → ∞ as k → −∞, so Σ_{k<0} c_kμᵏ diverges for every μ. So D̃ = 0 for every such c. ∎

**Theorem 93 (proved, given Lemmas P56, P57 of v88).** As in §0 item 2.

*Proof.* *Elliptic in α.* f_μ does not change under μ → Qμ, and g_ν does not change under ν → P²ν. α → α + 1 fixes μ and multiplies ν by P²; α → α + x multiplies μ by 1/Q and fixes ν.

*Period and equation in a.* Theorem 78 and Lemma P57 (c), as in step 1 of the proof of Theorem 89.

*Poles.* j₀, i₀, i₁ are entire in a. f_μ(z) has poles where −μz ∈ Q^ℤ and where μ ∈ Q^ℤ; g_ν(−T), g_ν(−T/P²) where νT ∈ P^{2ℤ} and where ν ∈ P^{2ℤ}. These are α + a ∈ ½ + ℤ + xℤ and α ∈ ℤ + xℤ.

*The residue.* By Lemma P51 (ii) of v83 for (Q, E), f_μ − f_μ′ = 𝔢(z; μ, μ′)·n_Q(z)/(−E;Q)∞ with the 𝔢 of v89, which has a simple pole at μ = 1 with the residue 1 (v90, proof of Theorem 92). So f_μ has a simple pole at μ = 1 with the residue n_Q(z)/(−E;Q)∞, and μ − 1 = 2πiα + …. In the same way g_ν(w) has a simple pole at ν = 1 with the residue n_P(w)/(w̃P;P²)∞, and ν − 1 = 2πiα/x + …. This gives the formula. If the residue vanishes, D is regular on α ∈ ℤ + xℤ (by the periods), and Lemma P67 gives D = 0. Conversely D = 0 has no residue. ∎

(Checks: §4 lines 1, 2.)

---

## 2. Solutions with poles on one spiral

Why not prove that the residue of D vanishes by the same kind of argument? On the line a = c − α the function D̃ of the proof of Lemma P67 is then a solution of L_E·u = 0 in the variable C/μ with simple poles on the one spiral C·Q^ℤ, and one would need that such a solution is 0. That is false in general.

**Proposition W (proved).** Let 0 < |Q| < 1, |E| > 1, −E ∉ Q^ℤ, C ≠ 0, and z_k = C·Qᵏ. The sequences (r_k) with r_k = z_k·(r_{k−1} + E·r_{k−2}) form a space of dimension 2, and Σ_k |r_k| < ∞ for each of them. For every such sequence with Σ_k r_k = 0, U(z) = Σ_k r_k/(z − z_k) is a solution of L_E·U = 0 with simple poles on C·Q^ℤ only. There is a nonzero one.

*Proof.* For k → +∞, z_k → 0 and the r_k decay faster than geometrically. For k → −∞, r_{k−2} = (r_k/z_k − r_{k−1})/E with 1/z_k → 0, so |r_{k−2}| ≤ (|r_{k−1}| + |r_k/z_k|)/|E| and the r_k are bounded by a geometric sequence of ratio near 1/|E| < 1. So the sum converges absolutely, and U is meromorphic on z ≠ 0. (z/Q)·U(z/Q) = Σ_k r_{k−1}·z/(z − z_k) = Σ_k r_{k−1}·[1 + z_k/(z − z_k)], and the same with Q², r_{k−2}. So

  L_E·U = Σ_k [r_k − z_k(r_{k−1} + E·r_{k−2})]/(z − z_k) − (1 + E)·Σ_k r_k = −(1 + E)·Σ_k r_k.

The condition Σ r_k = 0 is one linear condition on a space of dimension 2. ∎

(Check: §4 line 3.) So the sums of Theorem 78 are not determined by their equation and their poles alone, and the residue of D at the singular directions carries real information: it is the statement that the integrals map the flat solution to the flat solution, which in v83 and v88 comes from the lattice points (Theorem 64).

---

## 3. The constant

**Corollary (proved, given Theorem 89).** 𝒦_y[n_P] = κ_y·n_Q with κ_y = (w̃P;P²)∞/(x·(−E;Q)∞).

*Proof.* Theorem 89 says D = 0; take the residue at α = 0 (Theorem 93). ∎

*Comparison with v88 and v83.* Lemma P59 of v88 has κ_y = κ₀·(Pw̃;P²)∞(−1;Q)∞/((P;P²)∞(−E;Q)∞), so the corollary is κ₀ = (P;P²)∞/(2x·(−Q;Q)∞). Lemma P50 of v83 has κ₀ = x·κ₊·(−Q;Q)∞·J_Q³/((P;P²)∞·J_{P²}³) with κ₊ = −(ix)^{−1/2}·Q^{5/24}·P^{−1/6} (Theorem 64). The two agree if κ₊·2x²·J_{Q²}²·J_Q = J_P²·J_{P²}, which follows from η(−1/τ) = (−iτ)^{1/2}η(τ) at τ = −x and τ = −2x (J_{P²} = P^{−1/12}(ix)^{1/2}Q^{1/24}J_Q and J_P = P^{−1/24}(2ix)^{1/2}Q^{1/12}J_{Q²}). So the second proof of §0 item 3 is complete with the constants of v73 and v83. (Check: §4 line 2.)

*Remark.* In the first proof this value was the identity λ = 1 of theta functions, obtained at the end. Here it is where the proof starts. The two proofs use the same facts about the integrals; they differ in which of the two statements, the theorem or the constant, is derived from the other.

---

## 4. Numerics (`psi_star/v91/run_log.txt`)

x = 0.3 − 0.6i, −0.4 − 0.7i; c₀ = 0.13 + 0.1i, −0.21 + 0.05i, 0, −x/2; a = 0.37 + 0.1i, 0.6 − 0.05i; 25 digits.

| line | statement | result |
|---|---|---|
| 1 | (μ − 1)·f_μ(z) → n_Q(z)/(−E;Q)∞ at μ = 1 + 10⁻¹⁰ | ≤ 2·10⁻¹⁰ (the step) |
| 2 | 𝒦_y[n_P]/n_Q against (w̃P;P²)∞/(x(−E;Q)∞), relative | ≤ 2·10⁻²⁵ |
| 2 | κ₀ against the constant of Lemma P50 | ≤ 3·10⁻²⁶ |
| 3 | Proposition W at Q = 0.25 + 0.2i, E = 1.4 + 0.9i, C = 0.8 − 0.5i: L_E·U at two z (U of size 9 and 0.05); Σ r_k | ≤ 3·10⁻²⁴; 7·10⁻²⁶ |

---

## 5. Open items

1. A proof that 𝒦_y[n_P] is a multiple of n_Q without the lattice points (v88 §6 item 4) is still missing. By §2 it cannot come from the equation and the poles alone; it needs the growth of the state integral along a + xℤ, which is what Theorem 64 uses.
2. Proposition W for |E| ≤ 1.
3. An independent check.

## Scripts

`psi_star/v91/two_variables.py` (1 minute), `run_log.txt`, `README.md`.
