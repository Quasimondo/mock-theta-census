# Mock theta search: addendum v126 (a third audit by another model, of v121 to v124: one step in the proof of Theorem 124 repaired; the statements are unchanged)

Session of 4 Dec 2026, evening (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a third note by another model (ChatGPT), which had read v121 to v124 from the repository, with attention to Theorem 124 and Corollary 14. It reports one gap, in Step 3 of the proof of Theorem 124, with a repair, and finds the certificate of v122 and the corrections of v123, v124 in order. I checked the gap: the note is right in both of its parts, and its repair is the right one. Step 3 is corrected in the text of v121. I also wrote out the tail in Step 5, which had the same kind of omission, and added a remark on the scope of Corollary 14, which the note raises.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v121/check_v121_127.py`, one script for v121 to v127, own code from the texts; nothing from the scripts of v121–v127 or of ChatGPT; 70 seconds). The corrected Step 3 and Step 5 were read. Recomputed: λ₀ = (3 − √5)/4 is a root of x² − (3/2)x + ¼; E = π²/(3s) − γ·12.5² = 0.6836972 < 0.684; T\* = 0.0733512 and the tail exponents −7.9031 < −7.90 and −6.7997 < −6.79. Corollary 14's scope remark (depth one) is right: the Lemma of v28 gives modular growth for depth one only. No new statements.

Labels: **proved** (the corrected step is written out below), **verified** (numerics).

Notation of v121: the ray arg x = ε₁ = arctan ½, s = sin ε₁ = 1/√5, ρ = |t|, a = rρ, b = sρ for the indices r, s of the double sum, Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b), Z = exp(Cl₂·cos ε₁/ρ).

---

## 0. Summary

1. **The eigenvalue (correct; fixed).** Step 3 bounded the quadratic form a² − ab + b²/2 below by a constant times a² + b². The constant in the text was the smaller eigenvalue rounded upwards in the third decimal, so it was not a lower bound. The eigenvalue is λ₀ = (3 − √5)/4 = 0.190983…; the text now has it exactly. Lemma P103 (d) of v122 and the script of v121 already used the exact value.
2. **The pairs outside the square (correct; fixed).** The text said that the sum over the pairs (r, s) outside a disc is bounded. That does not follow, and it is false: the sum is of the size ρ⁻¹·e^{0.6837/ρ}. What the step needs is that it is small against Z, which has the rate Cl₂·cos ε₁ > 0.9077, and that holds. The corrected step is in §1.
3. **Step 5 (my addition).** The inequalities (I′) bound the exponents of the sums over l; the sums have infinitely many terms, and the text did not say why the terms beyond a = 6 add up to something small. Two lines, in §1.
4. **The scope of Corollary 14 (the note's remark).** The corollary excludes the classes for which the Lemma of v28 gives modular growth. For mock modular forms that is depth one. A remark after the proof now says that forms of higher depth are not covered.
5. **Found in order by the note:** Lemmas P101 and P102, the certificate of Lemma P103, the three corrections of v123, the four corrections of v124, and the conclusion of Corollary 14 from the three exponents 0.7357 and 0.8093 against 0.9077, with 𝔄_± ≠ 0.

---

## 1. The corrected steps

*Step 3 of the proof of Theorem 124.* By Lemma P102 (i), g₁, g₂ ≤ π²/(6s), and a² − ab + b²/2 ≥ λ₀·(a² + b²) with λ₀ = (3 − √5)/4, the smaller root of x² − (3/2)x + ¼. So Λ(a, b) ≤ π²/(3s) − γ·(a² + b²) with γ = λ₀s/2 = 0.042705…. The pairs with r > 0.4/ρ are split.

- a ≤ 12.51 and b ≤ 12.51: at most C/ρ² pairs, each term at most ρ^{−C}·e^{0.82/ρ} by the inequality (I) (Lemma P103).
- a > 12.51 or b > 12.51: then n = r² + s² > T := 12.5²/ρ². The number of pairs of non-negative integers with r² + s² = n is at most √n + 1. With c = γρ ≤ 1 and n = ⌊T⌋ + 1 + k:

    Σ_{n>T} (√n + 1)·e^{−cn} ≤ e^{−cT}·Σ_{k≥0} (√(T+1) + √k + 2)·e^{−ck} ≤ e^{−cT}·(2(√(T+1) + 2)/c + C·c^{−3/2}) ≤ C·ρ⁻²·e^{−γ·12.5²/ρ}.

  So the sum of exp(Λ/ρ) over these pairs is at most C·ρ⁻²·exp(E/ρ) with E = π²/(3s) − γ·12.5² = 0.683697… < 0.684.

Together with the factor ρ^{−C} of Lemma P102 (i): |Σ_{r>0.4/ρ}| ≤ ρ^{−C}·(e^{0.82/ρ} + e^{0.684/ρ}) = o(Z).

*Step 5.* For a ≥ 6, |g_i(a) − g_i(∞)| ≤ Li₂(e^{−sa}) ≤ T\* := e^{−6s}/(1 − e^{−6s}) = 0.07336, because Li₂(x) ≤ x/(1 − x). So −(s/2)a² − g₁(a) + g₁(2a) ≤ −(s/2)a² + 2T\* and −(s/2)a² − g₂(a) + g₁(2a) ≤ −(s/2)a² + (π²/4)s + 2T\*. With c = sρ/2, L = ⌈6/ρ⌉ and l² ≥ L² + 2L(l − L): Σ_{l≥L} e^{−cl²} ≤ e^{−cL²}/(1 − e^{−2cL}) ≤ e^{−18s/ρ}/(1 − e^{−6s}). Each term carries the factor ρ^{−C} of Lemma P102 (i). So the terms with a ≥ 6 add up to at most ρ^{−C}·exp((−18s + 2T\*)/ρ), resp. ρ^{−C}·exp((−18s + (π²/4)s + 2T\*)/ρ), and the exponents are −7.9031 < −7.90 and −6.7996 < −6.79. The at most C/ρ terms with a ≤ 6 are bounded by (I′).

---

## 2. Numerics

`psi_star/v126/tail.py`, log `run_log.txt` (a few seconds, 40 digits).

| part | statement | result |
|---|---|---|
| 1 | λ₀ is a root of x² − (3/2)x + ¼; the form minus λ₀ on 20 000 directions of the unit circle | ≥ 0, smallest value 7·10⁻¹⁰ |
| 1 | the same with λ₀ rounded up to three decimals | −1.7·10⁻⁵ at the smallest: not a lower bound, as the note says |
| 2 | E = π²/(3s) − γ·12.5² | 0.683697173 |
| 3 | number of (r, s) ≥ 0 with r² + s² = n, n ≤ 40 000 | never above √n + 1 (largest 16) |
| 4 | the sum over the pairs outside the disc, ρ = 1/5, 1/10, 1/20, 1/40 | e^{E/ρ} times 90, 187, 376, 750: of the size ρ⁻¹e^{E/ρ} (ρ times the factor: 18.0, 18.7, 18.8, 18.8; (π/4)/γ = 18.4), not bounded, within the proved bound |
| 5 | the tail of Step 5 at ρ = 1/5, 1/20, 1/80 | 1.0695, 1.0724, 1.0731, below 1/(1 − e^{−6s}) = 1.0734 |

---

## 3. Where the chain under Corollary 14 stands now

Read by a third model, with corrections that leave every statement as it was: Lemmas P101, P102, Theorem 124, Corollary 14 (this addendum); Theorems 122, 123 (v123); Lemma P90, Theorem 120 and the lemmas of v16, v19, v15 underneath (v124). Certified by interval arithmetic: the inequalities (I), (I′) (v122). Still used as classical and not re-derived: the theta transformation behind the product form of Φ_b, the theorem of Phragmén and Lindelöf, the Lemma of v28. The second instance has spot-checked v110, v118, v120 numerically and has not checked v121 to v126.

A pattern worth recording: of the errors that the three audits found in my proofs, four are constants rounded in the wrong direction (v123: two; v124: one; here: one). The rule in the handoff file (round down for lower bounds, up for upper bounds, and say which) was written after the first audit; the texts audited here were written before it.

---

## 4. Scripts

`psi_star/v126/tail.py`, log `run_log.txt`.
