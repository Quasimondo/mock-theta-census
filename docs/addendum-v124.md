# Mock theta search: addendum v124 (a second audit by another model, of the results underneath Theorems 122, 123: a missing case in the proof of Lemma P90 (ii) of v110, the indentation in a Fourier integral of v16, two reasons supplied in v19, a rounding in v15; all statements unchanged)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a second note by another model (ChatGPT), which went further down the chain than the audit of v123: Lemma P90 and Theorem 120 of v110, Lemmas Φ, S, F, D of v16, Lemmas B, L and Theorems 6, 7 of v19, and the descent estimates of v12, v14, v15. It reports four points. I checked all four; all four are right. They are corrected in the text of the four addenda.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v121/check_v121_127.py`, one script for v121 to v127, own code from the texts; nothing from the scripts of v121–v127 or of ChatGPT; 70 seconds). The four corrections were read and recomputed: A_β(t) ≥ ½·min(tan β, sin 2β) on a grid of 89 × 41 points, and the old bound ½ tan β fails for β > π/4, as the note says; −λ_{70°} = 0.8313795 < 0.832; (π/2)cos 50° − 0.832·sin 50° = 0.372339 > 0.372; (π/2)cos 60° − ln 2·sin 60° = 0.185115 ≥ 0.185; the four brackets of Cl₂(π/3) as the exact fraction stated, > 1.1702. Lemma Φ (i) of v16 (the half residue) was read, not recomputed. No new statements.

Labels: **verified** (numerics); the corrections are elementary and written out below.

Notation of the addenda concerned.

---

## 0. Summary

1. **Lemma P90 (ii) of v110, region (b) (an error in the proof; fixed).** The proof bounded A_β(t) = (1 − cos 2β·cos 2t)/(2 sin 2β) below by ½ tan β for all 0 < β < π/2 and |t| ≤ β. That holds for β ≤ π/4 only; at β = t = π/3, A = √3/4 and ½ tan β = √3/2. The right bound is ½·min(tan β, sin 2β). The constant c₁ = (π/2)·min(sin 2ψ, sin 2β, tan β) in the statement already has this minimum, so Lemma P90 and Theorem 120 stand as stated. In every use so far β = (arg x)/2 < π/4, where the proof was right.
2. **Lemma Φ (i) of v16 (the reason given was incomplete; fixed).** The contour ℝ + i0 passes above the pole at 0. So ∫_{ℝ+i0} e^{−iuσ}/sinh(πσ) dσ is the principal value −i·tanh(u/2) plus the half residue, −i·(1 + tanh(u/2)). The proof quoted the principal value alone, with which the derivatives would not agree. The Fourier integral ∫_{ℝ+i0} e^{−iuσ}/(2σ·sinh πσ) dσ = −log(1 + e^{u}) is right.
3. **Theorem 6 of v19, §5 (two reasons supplied).** Im Li₂(re^{iθ}) ≥ 0 for 0 < r < 1, 0 ≤ θ ≤ π; and Cl₂ − π²/12 > 0.19 without a decimal value of Cl₂.
4. **Proposition 1 (iv) of v15 (a rounding; fixed).** −λ_{70°} = 0.83138 had been rounded downwards where an upper bound is needed. With 0.832 the local bound is 0.372, one unit lower in the last decimal than before. The conclusion κ ≥ 0.185 comes from the other region.
5. **What the note found in order:** the lower bound for q-products and the distance from the poles in Lemma P90, the residue computation of Theorem 120, Lemmas S, F, D of v16, Lemmas B, L and the contours of Theorems 6, 7 of v19, the window expansion of v14.
6. **What it did not cover, by its own account:** the theta transformation behind the product form of Φ_b is used as classical, and the normalisations of eta and theta functions in v6 were not re-derived.

---

## 1. The corrections

*Lemma P90 (ii), region (b).* With θ = π/2 + t, |t| ≤ β, the exponent of the bound is −π|y|²·A_β(t), A_β(t) = (1 − cos 2β·cos 2t)/(2 sin 2β). If β ≤ π/4 then cos 2β ≥ 0, and cos 2t ≤ 1 gives A_β(t) ≥ (1 − cos 2β)/(2 sin 2β) = ½ tan β. If β ≥ π/4 then cos 2β ≤ 0, and cos 2t ≥ cos 2β (because |2t| ≤ 2β < π) gives A_β(t) ≥ (1 − cos² 2β)/(2 sin 2β) = ½ sin 2β. In both cases A_β(t) ≥ ½·min(tan β, sin 2β), and |F(y)| ≤ C·δ⁻²·exp(−(π/2)·min(tan β, sin 2β)·|y|² + (π/|b| + 2π|u|)|y|) in region (b). Together with regions (a), (c) this is the stated c₁.

*Lemma Φ (i).* For real u, ∫ sin(uσ)/sinh(πσ) dσ = tanh(u/2), so the principal value of ∫ e^{−iuσ}/sinh(πσ) dσ is −i·tanh(u/2). The residue of the integrand at 0 is 1/π, and passing above the pole subtracts πi times it. Hence ∫_{ℝ+i0} e^{−iuσ}/sinh(πσ) dσ = −i·(1 + tanh(u/2)), for |Im u| < π by continuation. The derivative in u of ∫_{ℝ+i0} e^{−iuσ}/(2σ·sinh πσ) dσ is −(i/2) times this, which is −½(1 + tanh(u/2)) = −e^{u}/(1 + e^{u}), the derivative of −log(1 + e^{u}). Both sides vanish for Re u → −∞.

*Theorem 6, §5.* (a) Let D_r(θ) = Im Li₂(re^{iθ}). Then D_r(0) = D_r(π) = 0 and D_r′(θ) = −log|1 − re^{iθ}|, which is positive for cos θ > r/2 and negative for cos θ < r/2. So D_r increases and then decreases on [0, π], and is ≥ 0 there. (b) Cl₂(π/3) = (√3/2)·Σ_{k≥0} [1/(6k+1)² + 1/(6k+2)² − 1/(6k+4)² − 1/(6k+5)²], every bracket positive. The first four brackets sum to 414173156523019011/353923048141062400 > 1.1702. With √3/2 > 0.866 and π²/12 < 0.8225: Cl₂ − π²/12 > 0.866·1.1702 − 0.8225 > 0.1908. For τ ≤ 0.2, H_τ(w₀) = Cl₂ − τ·5π²/12 ≥ Cl₂ − π²/12.

*Proposition 1 (iv).* −λ_{70°} = −log(1 − e^{−(π/2)·cot 70°}) = 0.83138 < 0.832, and (π/2)·cos 50° − 0.832·sin 50° = 0.37234 > 0.372. The other region gives (π/2)·cos 60° − ln 2·sin 60° = 0.18512 ≥ 0.185.

---

## 2. Numerics

`psi_star/v124/constants.py`, log. A_β(t) − ½ tan β is negative on the grid for β > π/4 (down to −64 near β = π/2) and ≥ 0 for β ≤ π/4; A_β(t) − ½·min(tan β, sin 2β) ≥ 0 on the whole grid. On the line Im σ = 0.3, at four values of u, two of them complex: the first Fourier integral equals −i·(1 + tanh(u/2)) and the second −log(1 + e^{u}) to 10⁻³¹; against −i·tanh(u/2) alone the first differs by exactly 1 in modulus. Im Li₂(re^{iθ}) ≥ 0 on a grid. The fraction of the four brackets, exactly. −λ_{70°} = 0.831379472.

---

## 3. Where the chain under Corollary 14 stands

Read by a third model, with corrections that leave every statement as it was: Theorems 122, 123, Lemma P102 (v123); Lemma P90, Theorem 120, Lemmas Φ, S, F, D, B, L, Theorems 6, 7, Proposition 1 (this addendum). Certified by interval arithmetic: the two inequalities (v122). Not re-derived by anyone outside this session: the classical inputs (the inversion relation of Φ_b from the theta transformation, the Phragmén–Lindelöf theorem, the growth lemma of v28). The second instance has spot-checked v110, v118, v120 numerically and has not checked v121 to v124.

---

## 4. Scripts

`psi_star/v124/constants.py`, log `run_log.txt`.
