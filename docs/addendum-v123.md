# Mock theta search: addendum v123 (an audit by another model of the proofs of Theorems 122 and 123 and of Lemma P102: two constants had been rounded the wrong way and are corrected; one bound is written out; the statements are unchanged)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a note by another model (ChatGPT), which had read the proofs of Theorem 122 (v118) and Theorem 123 (v120) against v16, v19 and v110 and followed them into Lemma P102 (v121). It reports no gap, two constants rounded upwards where a lower bound is needed, one bound in Theorem 123 without its reason, and a remark on the contour in Theorem 122. I checked the four points. Three are right and are corrected in the text of the three addenda. The fourth rests on a misreading; the sentence it concerns is now more explicit.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v121/check_v121_127.py`, one script for v121 to v127, own code from the texts; nothing from the scripts of v121–v127 or of ChatGPT; 70 seconds). The four points were read against v118, v120, v121. Recomputed: g(1) = arctan(√3·tanh ½) = 0.6749911 > 0.6749; 0.2237²/(4·0.3374) = 0.0370789 ≤ 0.0371; 3 ln 2/(16π) = 0.0413692 ≥ 0.0413; (1 − e^{−π})⁻¹ = 1.045166. No new statements.

Labels: **verified** (numerics); the corrections themselves are elementary and written out below.

Notation of v118, v120, v121.

---

## 0. Summary

1. **Theorem 122, Step 5 (correct; fixed).** g(1) = arctan(√3·tanh ½) = 0.674991. The proof used it as a lower bound, with a value rounded upwards. The three constants derived from it are now 0.3374, 0.2124, 0.0874, each one unit lower in the last decimal than before.
2. **Theorem 123, Step 5 (correct; fixed).** The chords give 3 ln 2/(16π) = 0.04137, which the proof had rounded upwards. The text now has 0.0413. The final constant 0.04 of that step is not affected.
3. **Theorem 123, Step 6 (correct; written out).** The bound |χ| ≤ 1.05·e^{−2πs·cos ε/|t|} on the right part of the line Im v = −π was given with the words "as before", but there ξ² is large, while before it was small. The reason is two lines (§1).
4. **Theorem 122, Step 3 (not an error).** The note reads the proof as claiming that the right half-plane is at distance at least 1 from the poles. The claim is about the arcs at infinity, which lie in Re w ≥ 1/τ ≥ 2. The sentence now says so.
5. **Lemma P102 (ii) (stands).** With 0.3374 the bound 0.0371 still holds (0.2237²/(4·0.3374) = 0.03708), as the note says. The certificate of v122 does not use these constants.
6. **The inequalities as first printed are true.** On grids the bound for ∫₀^r g and the Clausen inequality hold also with the constants of the first version, one unit higher in the last decimal; the true constants are far larger (∫₀¹ g = 0.3789; 0.1157 at the right end). What was wrong was the derivation, by 4·10⁻⁷ and 3·10⁻⁵.

---

## 1. The corrections

*Theorem 122, Step 5.* g(r) = arctan(√3·tanh(r/2)) is increasing and concave on [0, ∞), g(0) = 0, g(1) > 0.6749. For 0 ≤ r ≤ 1, g(s) ≥ g(1)·s, so ∫₀^r g ≥ 0.33745·r² ≥ 0.3374·r². For r ≥ 1, ∫₀^r g ≥ 0.33745 + 0.6749·(r − 1) = 0.6749·r − 0.33745 ≥ 0.3374·r. With τ ≤ ½: for 0 ≤ r ≤ 1, H_τ − H_τ(w\*) ≤ −0.3374·r² + τr²/4 ≤ −0.2124·r²; for 1 ≤ r ≤ R₁, where τr ≤ 1, H_τ − H_τ(w\*) ≤ −0.6749·r + 0.3375 + r/4 ≤ −0.0874·r. So (L1) of Lemma L holds with 0.0874.

*Theorem 123, Step 5.* On [π/3, π], f ≥ (3 ln 2/2π)(θ − π/3), so ∫_{π/3}^{θ} f ≥ (3 ln 2/4π)(θ − π/3)². On [π, 5π/3], f ≥ 0, so ∫_{π/3}^{θ} f ≥ (3 ln 2/4π)(2π/3)² = (π/3)·ln 2, and (θ − π/3)² ≤ (4π/3)² there; the quotient is 3 ln 2/(16π) = 0.041369. On [0, π/3] the tangent gives √3/4. So Cl₂(θ) − Cl₂(π/3) ≤ −0.0413·(θ − π/3)² on [0, 5π/3]. The step then uses 0.04.

*Theorem 123, Step 6.* On v = −iπ + s, s ≥ 0: ξ² = exp(2πs·e^{−iε}/|t|), of modulus e^{2πs·cos ε/|t|} ≥ 1 and argument −2πs·sin ε/|t|. Where Re ξ² ≥ 0: |1 + ξ²| ≥ |ξ²|. Where Re ξ² < 0: the argument has passed π/2, so s ≥ |t|/(4·sin ε), |ξ²| ≥ e^{(π/2)·cot ε} ≥ e^{π}, and |1 + ξ²| ≥ (1 − e^{−π})·|ξ²|. So |χ| ≤ (1 − e^{−π})⁻¹·e^{−2πs·cos ε/|t|}, and (1 − e^{−π})⁻¹ = 1.0452.

*Theorem 122, Step 3.* The closed curve consists of the ray from w\* at the angle θ, the right half of Γ_h, Γ_v, and an arc at infinity from the ray to Γ_v. Every point of that arc has Re w ≥ R₁ = 1/τ ≥ 2, and the poles have Re w < 0; in the plane of y = w/(2πb) the distance is at least 1/(π|b|), which is at least 1 for small x. This is what Lemma P90 (ii) of v110 needs. The uniformity of the asymptotics in arg x comes from the estimates on Γ in Steps 4, 5, as the note says, and not from this distance.

*Lemma P102 (ii).* 0.2237·|r| − 0.3374·r² ≤ 0.2237²/(4·0.3374) = 0.03708 ≤ 0.0371, and for |r| ≥ 1, 0.2237·|r| − 0.3374·|r| = −0.1137·|r|. On the axis the bound is used in the form H_τ − H_τ(v₋) ≤ −0.0413·ℓ².

---

## 2. Numerics

`psi_star/v123/constants.py`, log. g(1) = 0.674991133; g″ < 0 on (0, 12]; ∫₀^r g − 0.3374·min(r², r) > 0 on (0, 12]. 3 ln 2/(16π) = 0.0413692; the Clausen expression with 0.0413 is ≤ 0 on [0, 5π/3]. The same two tests with the constants of the first version (one unit higher in the last decimal) pass as well. The maximum of 0.2237·r − 0.3374·r² is 0.0370789. The supremum of |χ|·e^{2πs·cos ε/|t|} on the right part of the line, at four angles and three values of |t|, is 1.0076, below 1.0452.

---

## 3. What the audit did not cover, by its own account

Theorem 120 of v110 and the lemmas of v16 and v19 that Theorems 122, 123 are built on. Those have check notes by the second instance (v16, v19) or a spot check (v110), not a line-by-line reading.

---

## 4. Scripts

`psi_star/v123/constants.py`, log `run_log.txt`.
