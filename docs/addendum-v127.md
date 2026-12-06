# Mock theta search: addendum v127 (a fourth note by another model, on v126: two corrections in the tail of Step 5 of the proof of Theorem 124; the statements are unchanged)

Session of 4 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a further note by another model (ChatGPT), which had checked `docs/addendum-v126.md` against the corrected v121 and against v122 to v124. It confirms the repaired Step 3 and the tail argument of Step 5, and reports two points in how Step 5 is applied. I checked both; both are right. They are corrected in the text of v121, v122 and v126.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v121/check_v121_127.py`, one script for v121 to v127, own code from the texts; nothing from the scripts of v121–v127 or of ChatGPT; 70 seconds). Recomputed: Li₂(e^{−6s}) = 0.0695430 ≤ T\* = 0.0733512 ≤ T = 0.1640184; the exponents −7.7218081, −6.6183527 (with T) and −7.9031422, −6.7996869 (with T\*), each below the bound stated; the factor ρ^{−C} is now in the text of v121 Step 5. No new statements.

Labels: **proved** (the corrected lines are written out below), **verified** (numerics).

Notation of v122: s = sin ε₁ = 1/√5, z = (1 − 2i)/√5; g₁, g₂ and J₁(a) = −(s/2)a² − g₁(a) + g₁(2a), J₂(a) = −(s/2)a² − g₂(a) + g₁(2a); ρ = |t|.

---

## 0. Summary

1. **A rounding in Lemma P103 (e) of v122 (correct; fixed).** The second of the two tail exponents is −18s + (π²/4)s + 2T = −6.6183…. The text of v122 gave it rounded downwards in the second decimal and stated that value as an upper bound. v126, written this evening, took the number from there without recomputing it. The text now has −6.6183 < −6.61. The script of v122 and its log print the exponent with twelve decimals and were right; Lemma P103 itself, which states the bounds 0.27 and 1.6 for J₁, J₂, is unchanged.
2. **A sharper constant (the note's proposal; adopted).** The script bounds |g_i(a) − g_i(∞)| for a ≥ 6 by T = e^{−6s}/(s(1 − e^{−6s})) = 0.16402. Since |g_i(a) − g_i(∞)| ≤ Li₂(e^{−sa}) and Li₂(x) ≤ x/(1 − x), the smaller T\* = e^{−6s}/(1 − e^{−6s}) = 0.07335 is enough. With it the two exponents are −7.9031 < −7.90 and −6.7996 < −6.79.
3. **The factor ρ^{−C} (correct; fixed).** The terms of the sums over l are bounded by ρ^{−C}·exp(J_i(lρ)/ρ), where the factor comes from Lemma P102 (i). In the tail that I wrote out in v121 and v126 this factor was left out. The tail is at most ρ^{−C}·e^{−6.79/ρ}, which is what the step needs.
4. **Confirmed by the note:** Step 3 as corrected (the eigenvalue, the count of lattice points, the exponent 0.683697… < 0.684), the certificate of v122, the corrections of v123 and v124, and the scope remark for Corollary 14.

---

## 1. The corrected lines

For 0 < x < 1, Li₂(x) = Σ_{n≥1} xⁿ/n² ≤ Σ_{n≥1} xⁿ = x/(1 − x). By the closed forms of v121 (proof of Lemma P102 (i)), g₁(a) − g₁(∞) = −Re[Li₂(e^{−az})/z] and g₂(a) − g₂(∞) = −Re[Li₂(−e^{−az})/z], with |z| = 1 and |e^{−az}| = e^{−sa}. So for a ≥ 6 both differences are at most Li₂(e^{−6s}) ≤ T\* in modulus, and with g₁(∞) − g₂(∞) = (π²/4)s:

  J₁(a) ≤ −(s/2)a² + 2T\*,   J₂(a) ≤ −(s/2)a² + (π²/4)s + 2T\*   (a ≥ 6).

The terms of the sums over l in Step 5 are at most ρ^{−C}·exp(J_i(lρ)/ρ). With c = sρ/2, L = ⌈6/ρ⌉ and Σ_{l≥L} e^{−cl²} ≤ e^{−cL²}/(1 − e^{−2cL}) ≤ e^{−18s/ρ}/(1 − e^{−6s}):

  Σ_{l≥L} |term_l| ≤ C·ρ^{−C}·exp((−18s + 2T\*)/ρ),  resp.  C·ρ^{−C}·exp((−18s + (π²/4)s + 2T\*)/ρ),

with the exponents −7.90314… and −6.79968….

---

## 2. Numerics

`psi_star/v127/step5.py`, log `run_log.txt` (a few seconds, 30 digits). Li₂(e^{−6s}) = 0.0695430 ≤ T\* = 0.0733512 ≤ T = 0.1640184. The exponents: −7.7218080 and −6.6183527 with T; −7.9031422 and −6.7996869 with T\*. On 6 ≤ a ≤ 40 with step 1/100: the largest value of −g₁(a) + g₁(2a) is 0.0645 (bound 2T\* = 0.1467), that of −g₂(a) + g₁(2a) is 1.1212 (bound 1.2502); the largest values of J₁, J₂ there are −7.985 and −7.016.

---

## 3. A remark on how this slip happened

The rule to round down for lower bounds and up for upper bounds is in the handoff file since v123. The number corrected here was written into v122 before that, with a negative value rounded as if it were positive. But v126 was written after the rule, and I copied the number from v122 into a new bound without recomputing it. The rule now has a second sentence: a constant taken from another addendum into an inequality is recomputed where it is used.

---

## 4. Scripts

`psi_star/v127/step5.py`, log `run_log.txt`.
