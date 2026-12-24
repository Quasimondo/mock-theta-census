# Stress test, round 24e: the audits of Theorems 122–124 (v118–v127), and v102 Theorem 110

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–24d. It had not seen the scripts of v100–v141 or v209. Brief: `docs/psi-star-stress-test-brief-v24e.md`. Scripts: `psi_star/stress24e/` (README there). Output: `psi_star/stress24e/run_log.txt`. Branch: `stress-test-v24e`.

**Own code.** Nothing from `psi_star/v94` … `v141` or `psi_star/v209` was imported, copied or opened, and that includes the check scripts. No code from earlier stress rounds was reused. Everything is plain mpmath at 30–40 digits.

**Scope.** This is a low-priority brief, and the rule "if time runs short, report what you did of Priority 1 and stop" applies. What was done:
- the readings of Theorems 122–124 with the four audits;
- the audited constants, old and new;
- Theorem 124 numerically;
- v102 Theorem 110.

v209 (Theorem 220, Corollary 72 (b), Observation M84) is the Priority 1 item **not done**. Priorities 2 and 3 were not started. See "Not tested".

## Summary

- **Nothing is violated.** Every corrected constant of v123, v124, v126 and v127 holds, in the direction in which it is used.
- **The audits themselves hold up.** Each constant the audits called wrong really was wrong as a bound:
  - g(1) = 0.674991 < 0.6750 (v123).
  - 3 ln 2/(16π) = 0.041369 < 0.0414 (v123).
  - The old bound of Lemma P90 (ii) fails at β = t = π/3, where A = 0.4330 but ½tan β = 0.8660 (v124).
  - −λ₇₀ = 0.831379 > 0.831 (v124).
  - λ₀ = 0.1909830 < 0.191, where the form minus 0.191 reaches −1.7·10⁻⁵ (v126).
  - The second tail exponent of v122 is −6.6184, which is above the printed bound −6.62 (v127).
- **Two of those were slips in the derivation only, with the stated inequality still true:**
  - The Clausen inequality Cl₂(θ) − Cl₂(π/3) ≤ −c·(θ − π/3)² on [0, 5π/3] still holds with c = 0.0414: its maximum is 0 (attained only at θ = π/3). Only the chord argument gives no more than 0.04137.
  - The bound ∫₀^r g ≥ 0.3375·min(r², r) is also true. The infimum of the ratio is 0.3789, at r = 1.
- **Theorem 124 numerically.** I computed G(±1) from the double sum on the ray arg x = arctan ½, against 𝔄_ε·exp(−i·Cl₂/t).
  - Relative errors for ε = +1: 0.0894, 0.0442, 0.0217 at |t| = 0.2, 0.1, 0.05.
  - Relative errors for ε = −1: 0.1388, 0.0678, 0.0330.
  - These equal the text to every digit printed, and they halve with |t|. That is O(|t|), stronger than the o(1) the theorem proves.
  - 𝔄₊ = 0.856848 − 0.713678i and 𝔄₋ = 0.0140416 − 0.729891i, as in the text.
- **Readings.** I read Theorems 122 and 123 (v118, v120 as corrected), Lemma P102 (ii) and Theorem 124 (v121, with the repairs of v126 and v127) line by line. **No gap found.**
  - Every numerical inequality in them was recomputed (table rows 1–4 and 9).
  - One margin is thin but holds. In Step 6 of Theorem 123, 1.81τ ≤ H_τ(v₋) − 0.52 at τ = ½ has margin 0.0012.
  - What each step leans on is listed under Readings.
- **v102 Theorem 110 holds.**
  - (a): the integral equals u_j (from Lemma P80) to 10⁻³⁹ at two radii, two nomes and j = −4 … 4. The residues at Q^{n+1} are as stated, to 10⁻⁴⁰.
  - (b): both displayed identities hold to 10⁻³⁷.
  - (c), for k = 2, ℓ = 1, 2: the kernel integral equals the multiple sum R_{2,ℓ} of v101 to 5·10⁻²⁵ or better with 10 terms of R. The remaining difference is the truncation of R.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v123: constants of Thm 122 Step 5, Thm 123 Step 5, Lemma P102 (ii) | g(1), inf ∫g/min(r², r), 3 ln 2/(16π), the Clausen inequality with 0.0414, 0.2237²/(4·0.3374) ≤ 0.0371, (1 − e^{−π})⁻¹ | **holds**. The old 0.6750 and 0.0414 are not lower bounds for what they bound; the Clausen inequality itself is true with 0.0414 |
| 2 | v124: Lemma P90 (ii), Lemma Φ, Thm 6 of v19, Prop 1 (iv) of v15 | A(π/3, π/3) against both bounds; min of A − ½min(tan β, sin 2β); −λ₇₀; (π/2)cos 50° − 0.832 sin 50° > 0.372; the four Cl₂ brackets as an exact fraction | **holds**. The old bound fails at β = t = π/3. The fraction 414173156523019011/353923048141062400 equals mine exactly |
| 3 | v126: Thm 124 Step 3 | λ₀ exact against 0.191; E = π²/(3s) − γ·12.5² = 0.683697 < 0.684 | **holds**. 0.191 is not a lower bound |
| 4 | v127, v121: Thm 124 Step 5, Cor 14 | T*, T, Li₂(e^{−6s}); the four tail exponents; 0.90779, 0.7357, 0.8093, 0.3679, 2.942; 0.27 + 0.3678 < 0.64; 1.6 − 2.9425 < 0 | **holds**. v122's −6.62 is not a bound (−6.6184); −6.61 and −6.79 (with T*) are |
| 5 | Theorem 124 | G(±1) from the double sum against 𝔄_ε·exp(−i·Cl₂/t), \|t\| = 0.2, 0.1, 0.05 | **holds**: errors as in the text, O(\|t\|) |
| 6 | Theorems 122, 123, 124, Lemma P102 (ii) | reading | **holds**: no gap (see Readings) |
| 7 | v102 Theorem 110 (a) | integral against u_j at r = 0.45, 0.7; residues n = 0 … 3; difference of two radii = residue at t = Q | **holds** (10⁻³⁹) |
| 8 | v102 Theorem 110 (b) | both identities, c ≤ 3, all admissible m | **holds** (10⁻³⁷) |
| 9 | v102 Theorem 110 (c), k = 2 | kernel integral against R_{2,ℓ} of v101, ℓ = 1, 2, two nomes | **holds** (10 terms of R: 3·10⁻³⁰ and 3·10⁻³⁶ at the smaller nome, 5·10⁻²⁵ and 7·10⁻³⁰ at the larger) |
| 10 | v209 Thm 220, Cor 72 (b), M84 | — | **could not test** (not done in this session) |

## Details

**Rows 1–4** (`p1_audit.py`). Each constant was computed from its definition at 30 digits, and compared with the bound in the direction the proof uses it.

- *v123.*
  - The infimum over 0 < r ≤ 12 of ∫₀^r g / min(r², r) is 0.378945, attained at r = 1, where it equals ∫₀¹ g. The concavity argument of Step 5 gives only g(1)/2 = 0.3375. The proof needs 0.3374 and keeps it; the true constant has room.
  - For the Clausen function, max over [0, 5π/3] of Cl₂(θ) − Cl₂(π/3) + 0.0414·(θ − π/3)² = 0.
- *v124.* The minimum over 0 < β < π/2, |t| ≤ β of A − ½min(tan β, sin 2β) is −2.6·10⁻⁴¹, so it is 0 with equality on the boundary: the corrected bound is sharp. The other checks:
  - (π/2)cos 60° − ln 2·sin 60° = 0.185115 ≥ 0.185;
  - 0.866·1.1702 − 0.8225 = 0.1909 > 0.19.
- *v126/v127.*
  - Exponents with T*: −7.903142 and −6.799687.
  - Exponents with T: −7.721808 and −6.618353.
  - Cl₂·cos ε₁ = 0.90779137.
  - (π²/6)s = 0.73563688, (11π²/60)s = 0.80920057, (π²/12)s = 0.36781844, (2π²/3)s = 2.9425475.

**Row 5** (`p1_audit.py`). G(ε) = Σ_{r,s} ε^r c_r w_s p^{−rs} at p = −e^{−t/2}, with t = |t|·(sin ε₁ − i·cos ε₁), was summed directly at 60 digits: r < 14/|t| + 20 (where |c_r| is below e^{−40/|t|}), and each inner sum over s until its terms fell below 10⁻⁴⁵ relative to the partial sum.
- 𝔄_ε is (κ/2)·Σ_r (ε/2)^r·(1 − (−1)^r·i)·e^{−iπr/6}.
- The relative error |G/(𝔄_ε e^{−iCl₂/t}) − 1| is 0.0894, 0.0442, 0.0217 (ε = +1) and 0.1388, 0.0678, 0.0330 (ε = −1).
- These are the text's values, and the earlier independent check gave the same numbers.
- G′ was not recomputed.

**Rows 7–9** (`p1_thm110.py`). Nomes Q = 0.25 + 0.15i and Q = −0.3 + 0.2i. Setup:
- θ(x) = (x; Q)∞(Q/x; Q)∞.
- u_j is computed from the double sum of Lemma P80, with 1/(Q)_n = 0 for n < 0. The three-term relation u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2} of v101 holds on these values to 10⁻³⁹, which checks my u_j against a second definition.
- Circle integrals use the trapezoid rule with 512 nodes.

Results:
- (a) |∮Φ_j − u_j| ≤ 6.8·10⁻³⁹ for j = −4 … 4 at r = 0.45 and r = 0.7. Two more checks:
  - Integral at r = 0.45 minus integral at r = 0.6|Q|: this is the residue at t = Q, and it is 1.000… as the formula gives for n = 0.
  - Residues at Q^{n+1}, n = 0 … 3, j = −2, 0, 3, by small circles: relative error ≤ 2.6·10⁻⁴⁰.
- (b) Both displayed identities hold, with L evaluated through Lemma P81 as an integral:
  - 0 ≤ m ≤ c ≤ 3: errors ≤ 2.6·10⁻³⁹;
  - 0 ≤ m ≤ c + 1, c ≤ 3: errors ≤ 1.8·10⁻³⁷.
- (c) R_{2,ℓ} = Σ_m Q^{m²+(χ−1)m}·(1/(Q)_c)·Σ_j (−1)^j[c; j]Q^{j(j−1)/2+(1−m)j}u_{j−c}, with c = 2m + χ and χ = ℓ − 1 (v101 §1). It is compared with −½(Q)∞³·(1/2πi)∮θ(t²)/θ(t)²·𝒦_{2,ℓ}(t) dt.
  - With 7 terms of R the difference was 5·10⁻¹³ at the larger nome.
  - With 9 and 11 terms R is stable to 18 digits.
  - The final run uses 10 terms: differences 2.7·10⁻³⁰ and 3.5·10⁻³⁶ (ℓ = 1, 2) at the smaller nome, 5.4·10⁻²⁵ and 7.3·10⁻³⁰ at the larger. They shrink with the number of terms, so they are the truncation of R.

## Readings

**Theorem 122 (v118, with v123).** Leans on:
- Theorem 120 of v110 (the integral representation and its admissible contours);
- Lemma P99 (ii);
- Lemmas Φ, S, F of v16 and Lemma L of v19, all used as given and not re-read here;
- Lemma P90 (ii) of v110 (arcs at infinity; corrected in v124, now in Lean).

The steps:
- *Step 1.* The change of variable w = 2πby is routine. The pole set {Re w < 0, Im w > π} follows from −t = |t|e^{i(π/2+ε)}.
- *Step 2.* V′(w*) = 0. V(w*) = π²/12 + i·Cl₂ (recomputed to 12 digits). V″ = i√3/2.
- *Step 3.* β = ε/2 < π/4 holds on the whole range.
- *Step 4 (b).* The factor (0.77)^N comes from 1 − e^{−1.5} = 0.777. It uses |x| ≤ ¼, and πτ ≤ π/2 for τ ≤ ½.
- *Step 5.*
  - Im V′ on the line is arctan(√3 tanh(r/2)): recomputed, 4·10⁻¹⁶ on [−10, 10].
  - g is concave on [0, ∞): g″ < 0 on a grid of (0, 20].
  - g(1) > 0.6749 is the v123 correction.
  - The constants 0.2124 = 0.3374 − 1/8 and 0.0874 = 0.6749 − ¼ − 0.3375 are exact. The second uses ∫₀^r g ≥ g(1)(r − ½).
  - On Γ_v: Re V′ ≥ 1 + ln(1 − e^{−2}) = 0.8546 > 0.85, and Im V′ ≥ π/3 − arcsin e^{−2} = 0.911 > 0. The sign convention d/dη H = −Re V′ − τ·Im V′ was rederived.
  - The combination −0.0874·min(ℓ², ℓ) along Γ follows.
- *Step 6.* Lemma L with an amplitude e^{cw} independent of t is fine for fixed c. Uniformity in c is not claimed, and is not needed for the asymptotics. The bounds that Theorem 124 needs uniformly in c come from Lemma P102 (ii), which redoes Steps 4–5 with |e^{cw}| and does not use Lemma L.

**Theorem 123 (v120, with v123).** Leans on the same, plus Lemma B of v19.
- *Step 2.* The shift by 2πi uses the functional equation of Lemma Φ. The pole set of χ was checked as stated.
- *Step 3.* The contour move from Λ_L to L″ uses decay of e^{−v²/(4t)} as Re v → −∞ for τ > 0.
- *Step 5.*
  - The axis formula V(iη) = π²/12 − i·Cl₂(π + η) means that H_τ on the axis has no τ-part, since Re V is constant there.
  - The chord and tangent bounds for f = ln(2 sin(θ/2)) give 0.0413 (= 3 ln 2/(16π) rounded down, the v123 correction).
  - I checked the combined bound H_τ − H_τ(v₋) ≤ −0.04·min(ℓ², ℓ) on all of L″ on a grid: the axis from v₋ down to −iπ and up to v₊, then the line Im v = 2π/3 with the drop 2Cl₂. Its maximum is 0, at v₋.
- *Step 6.*
  - The bracket π²/4 − s²/4 − Li₂(e^{−s}) has maximum 1.809427 ≤ 1.81, at e^{−s/2} = golden ratio − 1, as stated.
  - 1.81τ ≤ H_τ(v₋) − 0.52 for τ ≤ ½ holds with margin 0.0012 at τ = ½. This is the thinnest margin in the chain, but it is a margin.
  - On Λ_R: π/2 + ¼ − 2π = −4.4624 < −4.46. Then 0.52·cos ε ≥ 0.4651 gives the factor e^{−0.46/|t|}. And 1/(1 − e^{−π}) = 1.0452 ≤ 1.05.
- *Step 7* is the bookkeeping of prefactors. I read it but did not recompute it.

**Lemma P102 (ii) (v121).** |c| ≤ 0.2/|t| implies |c| ≤ 0.2237·cos ε/|t| on 0 < ε ≤ arctan ½, since 0.2·√5/2 = 0.22361 ≤ 0.2237. Also max_r (0.2237|r| − 0.3374r²) = 0.037079 ≤ 0.0371 (v123). The exponent 1.81τ − (3π/2 − 0.2237)s in T₂ is still decreasing in s. With c = −r/2, r ≤ 0.4/|t| gives |c| ≤ 0.2/|t|, as used. The step "Ẽ, Õ at arguments of modulus |Q̃|^{1/4}, |Q̃|^{3/4} are bounded" was taken as stated.

**Theorem 124 (v121, with v126, v127).** Leans on:
- Corollary 13 (iii) of v120 (Step 1);
- Lemma P102 (i), (ii) (Steps 2, 3, 5);
- Lemma P95 (iii), (iv) of v114 (Step 5);
- the inequalities (I), (I′) = Lemma P103 of v122 (Steps 3, 5). These were certified in ball arithmetic in round 13b and not re-certified here.

The steps:
- *Step 1.* c_r → 2^{−r}. The tail of 𝔄_ε is at most √2κ·2^{−R} ≤ 2κ·2^{−R}.
- *Step 2.* It needs the uniform bound of Lemma P102 (ii) on 0 ≤ r ≤ 0.4/ρ. This is the step that ties Theorem 124 to the contours of Theorems 122 and 123. The bound is uniform because the constants of Lemma S and of Steps 4–5 there do not depend on c.
- *Step 3* (v126). λ₀ is exact. The count of lattice points on r² + s² = n is ≤ √n + 1. The sum outside the disc is of size ρ⁻²e^{E/ρ} with E = 0.683697 < 0.684. This is not bounded, but it is o(Z), because 0.82 and 0.684 are both < 0.9077 < Cl₂·cos ε₁.
- *Step 4* follows.
- *Step 5* (v127).
  - The bound |g_i(a) − g_i(∞)| ≤ Li₂(e^{−sa}) uses |Li₂(w)| ≤ Li₂(|w|) and the closed forms g₁ − g₁(∞) = −Re[Li₂(e^{−az})/z] (|z| = 1).
  - g₁(∞) − g₂(∞) = (π²/4)s. The factor ρ^{−C} is now in the text.
  - The final combination works because α₋ multiplies ℋ(−1) = 0 and the other three exponents are below 0.9077:
    - α₊ times ℋ(1), and β₋ times ℋ(−1/p): 0.27 + 0.3678 = 0.6378 < 0.64;
    - β₊ times ℋ(1/p): 1.6 − 2.9425 < 0.

**Corollary 14** follows from Theorem 124, 𝔄_± ≠ 0, Lemma P101 and the Lemma of v28. The scope remark of v126 (depth one only) is right.

## Not tested

- **v209 (Priority 1): Theorem 220, Corollary 72 (b), Observation M84 (a), (b).** These need the full family of 6k(k + 1) functions built from their definitions, for k up to 8 for the non-vanishing. That was not attempted in this session. The independent check in v209 is the only test so far.
- **v102 Theorem 110 (c), the M11 side.** (c) says: Observation M11 for k = 2 is equivalent to "the kernel integral −½(Q)∞³∮θ(t²)/θ(t)²·𝒦_{2,ℓ} equals −Q^{Q(a)}N_a^− for (α, β) = (5, 5 − 2ℓ)". I tested the identity that makes it an equivalence (integral = R_{2,ℓ}). I did not compute N_a^− from the cone, so M11 itself was not retested here. The independent check of v103 did that, exactly to Q¹⁵⁰. The residue statement of (c) (the n-th term of F₁(2, ℓ; 1/Q)) was not tested.
- **Theorem 124 for G′(±1).** Not recomputed.
- **The lemmas used as given:**
  - Lemmas Φ, S, F, B of v16/v19 and Lemma L of v19;
  - Theorem 120 of v110;
  - Lemma P95 of v114;
  - Lemma P101;
  - Corollary 13 of v120;
  - the certificate of Lemma P103 (v122).
- **Priority 2 (M17, M21, M23, M24, M27) and Priority 3.** Not started.
