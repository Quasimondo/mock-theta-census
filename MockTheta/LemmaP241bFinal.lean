module

public import MockTheta.P241.Cells
import Mathlib.Tactic

/-!
# v210, Lemma P241 (b)

For the function `u = uL` of Lemma P240: `H(u₁ + x) ≤ 0.2445` for `x ≥ 0` from the cells of
`MockTheta/P241/Cells.lean` (`Re(u₁ + x) ≤ 3`) and `Hf_far` beyond; the bound for
`Re(u₁ + x) ≥ 8` from `far_bound`.
-/

@[expose] public section

open Complex Real

namespace MockTheta.V210

open Ball

lemma u1_im_bounds (x : ℝ) : 0.432 ≤ (uL s1 + x).im ∧ (uL s1 + x).im ≤ 0.4321 := by
  have hu := u1_enc
  have him := (abs_im_le_norm _).trans hu
  have hcim : cB.c.im = (7970543417752819398 : ℝ) / S := by simp [cB, B.c]
  rw [sub_im, hcim] at him
  simp only [add_im, ofReal_im, add_zero]
  have h1 : (7970543417752819398 : ℝ) / S - (r1I : ℝ) / S ≥ 0.432 := by norm_num [S, r1I]
  have h2 : (7970543417752819398 : ℝ) / S + (r1I : ℝ) / S ≤ 0.4321 := by norm_num [S, r1I]
  constructor <;> linarith [abs_le.1 him]

theorem hyp241b_uL : Hyp241b uL where
  H_le _ hx := scanAll_spec P241.scan_ok hx
  far x _ _ _ ht hσ hre := far_bound hre (u1_im_bounds x).1 (u1_im_bounds x).2 ht hσ

/-- **Lemma P241 (b)** of v210, for the function `u` of Lemma P240, with
`|u₁ − (0.53995962 + 0.43208402i)| < 10⁻⁸`.

[formalises: v210 Lemma P241 (b)]

Scope: `u = uL` is the function constructed for Lemma P240 (`lemmaP240`, `hyp240_uL`),
`u₁ = u(𝗌₁)`, `𝗌₁ = (2σ₁)^{1/2}`; `H(u₁ + x) ≤ 0.2445` for all `x ≥ 0`, and
`Re(Φ(u₁ + x)/τ) ≤ −(Re(u₁ + x))²/(64t)` for `Re(u₁ + x) ≥ 8`, `τ = t(1 + iσ)`, `t > 0`,
`|σ| ≤ λ` (the fields of `Hyp241b`). The proof is not that of the addendum: `u₁` is enclosed in a
disc of radius `2⁻³⁹` from `f(u₁) = ¼` and a Lipschitz bound for `f′`, `H` is checked in ball
arithmetic (kernel) on 1201 cells for `Re(u₁ + x) ≤ 3`, and beyond from
`|Li₂(z)| ≤ |z| + |z|²/(4(1 − |z|))`. That `u₁` lies on the path of steepest descent is not
formalised. -/
theorem lemmaP241_b :
    Hyp241b uL ∧ ‖uL s1 - (0.53995962 + 0.43208402 * I)‖ < 1e-8 := by
  refine ⟨hyp241b_uL, ?_⟩
  have hu := u1_enc
  have e : uL s1 - (0.53995962 + 0.43208402 * I) = (uL s1 - cB.c) +
      (cB.c - (0.53995962 + 0.43208402 * I)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  have h2 : ‖cB.c - (0.53995962 + 0.43208402 * I)‖ ≤
      |(9960496919329168203 : ℝ) / S - 0.53995962| +
        |(7970543417752819398 : ℝ) / S - 0.43208402| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp [cB, B.c]
  have h3 : (r1I : ℝ) / S + (|(9960496919329168203 : ℝ) / S - 0.53995962| +
      |(7970543417752819398 : ℝ) / S - 0.43208402|) < 1e-8 := by
    rw [abs_of_neg (by norm_num [S]), abs_of_pos (by norm_num [S])]
    norm_num [S, r1I]
  linarith

end MockTheta.V210
