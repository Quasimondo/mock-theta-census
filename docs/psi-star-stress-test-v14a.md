# Stress test, round 14a: the foundations of "not mock modular" (v109–v120)

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v14a.md`.

Scripts: `psi_star/stress14a/` (README, complete output in `run_log.txt`, constants in `constants.md`). Own code throughout: nothing from `psi_star/v109` … `v127`, including the check scripts. Φ_b, ω, the blocks and the closed form of Theorem 120 are written anew from the text. Exact constants use python-flint arb at 200 bits; everything else uses mpmath.

**Done:** Priority 1 in full.
**Done in part:** Priority 2 (Lemma P99 (i)–(iii)).
**Not done:** Lemmas P95 and P96, Theorem 121, Lemma P91, Lemmas P92 and P93 (Priority 2), and Priority 3.

## Summary

**Nothing is violated, and the readings of Theorems 122 and 123 found no gap.** One sign slip appears in a formula that nothing downstream uses. Every constant is on the safe side; three are tight but still on it.

- **Theorem 120 holds to 10⁻²⁸ … 10⁻³¹ at six new points.**
  - The points include arg x = 1° and 1.7°, |u| = 4, arg x = 80°, |x| = 1.2 and |x| = 0.05.
  - The integral was taken over V-shaped contours C(y₀; θ₁, θ₂), whose distance from the nearest pole is 0.07 to 0.29.
  - On Γ(δ₁, δ₂), the boundary of the cone of poles, it holds to 10⁻³⁰ at two points; one of them passes within 0.05 of a pole.
  - At arg x = 1°, Γ(¼, ¼) passes within 0.003 of a pole. Its Gaussian decay rate is only 0.014, which would need R ≈ 960, so this case was not integrated (could not test).
  - Control: the bracket with Y → −Y differs by 0.003 to 500 (relative), except at |u| = 4, where it differs by only 10⁻⁸ because O is tiny there. Even that is 10²¹ times the agreement.
  - The inversion relation of Φ_b holds to 10⁻²⁷.
- **Theorems 122, 123: the error is O(|t|), uniformly in arg x, and its constant depends on c.**
  - |M_c/formula − 1|/|t| and |N_c/formula − 1|/|t| are flat in |t| from 0.4 to 0.05 and nearly identical at 0.3°, 1°, 10° and 26.5°.
  - At |t| = 0.05 the constant is 0.07 (c = 0), 0.25 (c = 0.7), 0.54 (c = −1) and 2.2–2.4 (c = 2). This fits roughly c²/2 + 0.07.
  - Maximum over fixed c, from |t| = 0.1 to 0.05: 2.46 → 2.36 at 0.3°, 2.45 → 2.36 at 1°, 2.41 → 2.34 at 10°, 2.33 → 2.30 at 26.5°. Bounded.
  - **At c = −0.2/|t| the asymptotics do not hold, and none is claimed.** The relative error is 0.57–0.59 at |t| = 0.05, where c = −4. The theorems are for fixed c.
  - **What v121 actually uses at that end holds.** Lemma P102 (ii) claims only bounds that are uniform in c, and on 13 values of c between −0.2/|t| and 0:
    - sup |N_c|·e^{−Cl₂ cos ε/|t|} = 1.082, 1.078, 1.076 at |t| = 0.1, 0.05, 0.025, at all four angles (κ = 1.0746);
    - sup |M_c|·|t|^{1/2}·e^{(Cl₂ − 0.0371) cos ε/|t|} is between 0.10 and 0.30, and decreasing.
  - **Control (the pitfall of §3):** the decaying block A₀ alone against the formula is off by 5·10¹⁶ at 0.3° and 4·10¹⁴ at 1°, but agrees to 0.003 at 10° and 26.5°. This is the correction of v118 §4.
- **Corollary 13 holds, with the same c-dependence.**
  - (iii) at n = −1, 0: |ratio − 1| = 0.003–0.006 at |t| = 0.05 at 1°, 10° and 26.5°, halving with |t|. The factor ½(1 ∓ si) is confirmed.
  - At n = 3 (c = 2): |r|/|t| = 2.15, 2.21, 2.24 at |t| = 0.05, 0.025, 0.0125.
  - At n = 10 (c = 5.5): |r|/|t| = 11.6, 14.1, 15.6. The ratio is still rising slowly towards about c²/2 = 15.1, so it is O(|t|) only with a large constant. At |t| = 0.05 the error is still 0.58.
  - (i) and (ii) hold to 0.006 at |t| = 0.05.
  - Corollary 12: max(|B₀|, |B₁|)·κ·e^{−Cl₂ cos ε/|t|} = 1.13 → 1.15, tending to κ² = 1.155 and always above 1, as claimed.
- **Lemma P90 holds.**
  - (i): over 2688 pairs (q, v), including v within 10⁻³ of a zero, the smallest ratio of the two sides is 5.2.
  - (ii): h(R) = log|F| + c₁R² + 2 log ρ grows at most linearly along 14 rays. In the cone and outside it, its increments are constant (+0.85 per unit at θ = ψ) or decreasing.
  - Region (b): δ/ρ ≥ 2.6.
- **Lemma P99 (Priority 2):**
  - (i) holds to 10⁻⁶⁰ (relative) at 15 values of (p, Y), with |ω₀| up to 10¹⁶;
  - (iii) holds to 5·10⁻⁴⁸;
  - the prefactor of (ii), and that of Theorem 123 Step 1, hold to 10⁻³⁰.

## Table

### Priority 1

| Item | Test | Label |
|---|---|---|
| Theorem 120 | six (x, u) on C contours; two on Γ; control | **holds** (10⁻²⁸ or better) |
| Theorem 120 on Γ at arg x = 1° | decay rate 0.014, distance 0.003 | **could not test** (the C contours at 1° hold) |
| Lemma P90 (i) | 2688 (q, v) | **holds** (min ratio 5.2) |
| Lemma P90 (ii) | 14 rays, two x; δ/ρ in region (b) | **holds** |
| Theorems 122, 123 | 5 c × 4 angles × 4 \|t\|; O(\|t\|) constant | **holds**, uniform in arg x; the constant grows like c²/2 |
| c = −0.2/\|t\| | asymptotics (not claimed); Lemma P102 (ii) bounds | asymptotics fail as expected; **bounds hold** |
| Corollary 13 (i)–(iii) | n = −1, 0, 3, 10; three angles | **holds** (n = 10 with constant ≈ 15) |
| Corollary 12 | max(\|B₀\|, \|B₁\|) | **holds** (→ κ²) |
| Constants (25 rows) | arb, 200 bits | **holds**: none on the wrong side; three tight |

### Priority 2 (part)

| Item | Test | Label |
|---|---|---|
| Lemma P99 (i) | 15 complex (p, Y) | **holds** (10⁻⁶⁰) |
| Lemma P99 (ii) prefactor, (iii) | 3 x × 3 n | **holds** |
| Lemmas P95, P96, Theorem 121, P91–P93 | — | **could not test** (not reached) |

## Readings

**Theorem 122 (v118, with v123). Read line by line. Holds.**
- Step 1: I rederived the location of the poles, iπ(2n + 1) − t(m + ½), with Re < 0 and Im > π, and checked it numerically.
- Step 2: V′(w\*) = 0, V(w\*) = π²/12 + i·Cl₂ and V″(w\*) = i√3/2, by hand and numerically.
- Step 3: the contour is admissible (θ₁ = π − β > π/2 + β because β < π/4). The ray from w\* to the right has Re w ≥ 0, where there are no poles. The sentence of v123 about the arcs at infinity is correct.
- Step 4 (b): the reduction to Lemma F by N steps of the functional equation, the bound e^{−1.5} (needs |x| ≤ ¼; margin 1.536) and 0.77^N ≥ e^{−1−Im w} are all correct.
- Step 5: g is concave because g′ = (√3/2)(1 − u²)/(1 + 3u²) with u = tanh(r/2), which decreases in u. The three constants follow exactly as v123 writes them; two are tight, see Constants.
- Step 6: Lemma L with the amplitude e^{cw}. The linear term is odd and drops out; the error stays O(|t|) for fixed c. The root is the principal one; I checked numerically that it is 2πκb.
- It leans on Lemmas S, F, L (v16, v19), which I did not re-read.
- **Uniformity in c is not claimed and does not hold.** The measured constant is about c²/2, consistent with the term c²·(w − w\*)² of e^{c(w−w\*)} entering at second order.

**Theorem 123 (v120, with v123). Read line by line. Holds.**
- Step 1: u = (ct + iπ)/(2πb) gives Y = −iQ^{c+1/4} and Ỹ = Q̃^{1/2}Ỹ_c; the prefactor is right (checked to 10⁻³⁰).
- Step 2: the functional equation in the form used is right (checked to 10⁻³⁰), and so is the location of the poles of χ.
- **Sign slip (harmless):** Step 2 writes |ξ|² = exp(−2π(Re v·cos ε + (Im v + π)·sin ε)/|t|). The correct sign is +. Numerically |ξ²| equals exp(+…) to all digits and differs from exp(−…) by factors up to 10¹³. Steps 3 and 6 and the Remark use the correct behaviour (χ → 1 on the left, χ → 0 on the right), so nothing depends on the slip.
- Step 3: Cauchy's theorem in the strip |Im v| ≤ π is legitimate (E₀ decays because τ > 0).
- Step 4: Lemma S at ε₁ = π/6 covers the saddle v₋ = −2πi/3. Below Im v = −5π/6 only the bound (b) is used, which is enough there.
- Step 5: the Clausen bound with 0.0413 holds. I confirmed the combined constant 0.04 on L″ (it needs 2Cl₂ ≥ 0.04·4π/3 + …; margin 1.86). The direction d = −i and the root −2πiκb are right.
- Step 6: on Λ_L the bracket has maximum exactly 11π²/60 = 1.80943 ≤ 1.81. The margin of "1.81τ ≤ H_τ(v₋) − 0.52" at τ = ½ is 0.0012, positive but thin; with 11π²/60 in place of 1.81 it would be 0.0015. The bounds on Λ_R, 4.46, 1.05 and 0.85 are right. The use of the continued V on Im v = −π (a branch cut of the principal Li₂) is the limit from inside the strip, and is consistent.
- Step 7: the constants combine to κ·e^{iπc/3}·exp(−i·Cl₂/t).

**Lemma P90 (v110, with v124). Read line by line. Holds.**
- (i): the exponent inequality −ν/2 ≤ ½ − t²/2 is right, and the three ranges of n are right.
- (ii): regions (a) and (c) are right. In region (b) I rederived the square-expansion bound, and v124's correction (½·min(tan β, sin 2β)) is right. The step δ ≥ c·ρ is sound; numerically δ/ρ ≥ 2.6.

**Theorem 120 (v110). Read (residues and the two contour arguments); not every estimate redone.** The residue formula and the factorisation into ω(Y; Q)·ω(Ỹ; Q̃) with the sign (−1)^{mn} are confirmed by the agreement to 10⁻³⁰. It leans on the inversion relation, which I verified numerically (10⁻²⁷) but did not derive.

**Corollaries 12 and 13 (v118, v120). Read line by line. Hold.** The solution of the 2 × 2 system and the expansions of Ẽ, Õ near Q̃ = 0 are right. In (iii) the errors are not uniform in n, which the statement does not claim.

## Constants

The table is `psi_star/stress14a/constants.md` (25 rows, ball arithmetic, 200 bits). **None is on the wrong side.** Three are tight but on the safe side:
- 0.2124 = 0.3374 − ½·¼ exactly;
- 0.0874 = 0.6749 − ¼ − 0.3375 exactly (the bound is an equality at r = 1);
- −0.1137 = 0.2237 − 0.3374.

The thinnest margins elsewhere:
- 1.81τ ≤ H_τ(v₋) − 0.52 at τ = ½ (0.0012);
- 1.81 ≥ 11π²/60 = 1.80943;
- 0.2237 ≥ 0.2/cos(arctan ½) = 0.22361;
- 0.0371 ≥ 0.037079;
- 1.5 ≤ 1.5356 (Theorem 122 Step 4 (b)).

## Findings, by how much depends on them

1. Theorems 120, 122, 123, Corollaries 12, 13 and Lemma P90 hold as stated. Uniformity in arg x is confirmed down to 0.3°.
2. The O(|t|) constant of Theorems 122 and 123 grows like c²/2. Nothing claims otherwise, and Lemma P102 (ii) correctly uses only uniform bounds near c = −0.2/|t|, which hold.
3. Sign slip in v120 Step 2 (|ξ|²). Cosmetic; nothing uses it.
4. Two constants are exact equalities rather than strict bounds (0.2124, 0.0874). The proofs need only ≤, so this is fine.

## Not tested

- Priority 2: Lemmas P95 (i)–(iv), P96, Theorem 121, Lemma P91, the correction of v110 §0 item 5, Lemmas P92 and P93.
- Priority 3: Observations M19–M22, M25.
- Theorem 120 on Γ(δ₁, δ₂) at arg x = 1°.
