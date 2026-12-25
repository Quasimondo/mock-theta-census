module

public import MockTheta.N76RBall
import Mathlib.Tactic

/-!
# v270 Lemma P365: the kernel-checked certificate

`n76_r_box` on the eight boxes `(152 + k)/160 ≤ a ≤ (153 + k)/160` of width `1/160` covering
`[0.95, 1]` (bisection in `s` adaptive), evaluated by the kernel (`decide +kernel`), one theorem
per box; `n76_r_good_all`: the checks of the certificate hold at every `a ∈ [0.95, 1]`.
-/

@[expose] public section

namespace MockTheta.N76

open QSeries.Ball

set_option maxRecDepth 100000 in
/-- Box 1 of 8. -/
theorem n76_r_cert1 : n76_r_box 5 8 (152 * S / 160) (153 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 2 of 8. -/
theorem n76_r_cert2 : n76_r_box 5 8 (153 * S / 160) (154 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 3 of 8. -/
theorem n76_r_cert3 : n76_r_box 5 8 (154 * S / 160) (155 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 4 of 8. -/
theorem n76_r_cert4 : n76_r_box 5 8 (155 * S / 160) (156 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 5 of 8. -/
theorem n76_r_cert5 : n76_r_box 5 8 (156 * S / 160) (157 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 6 of 8. -/
theorem n76_r_cert6 : n76_r_box 5 8 (157 * S / 160) (158 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 7 of 8. -/
theorem n76_r_cert7 : n76_r_box 5 8 (158 * S / 160) (159 * S / 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Box 8 of 8. -/
theorem n76_r_cert8 : n76_r_box 5 8 (159 * S / 160) (160 * S / 160) = true := by
  decide +kernel

lemma n76_r_join {P : ℝ → Prop} {x y z : ℤ}
    (h1 : ∀ a : ℝ, (x : ℝ) ≤ a * S → a * S ≤ y → P a)
    (h2 : ∀ a : ℝ, (y : ℝ) ≤ a * S → a * S ≤ z → P a) :
    ∀ a : ℝ, (x : ℝ) ≤ a * S → a * S ≤ z → P a := fun a hx hz ↦ by
  rcases le_total (a * S) (y : ℝ) with h | h
  · exact h1 a hx h
  · exact h2 a h hz

/-- The checks of the certificate at every `a ∈ [0.95, 1]`. -/
theorem n76_r_good_all {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) : n76_r_good a := by
  have hS := S_pos
  have key : ∀ a : ℝ, ((152 * S / 160 : ℤ) : ℝ) ≤ a * S → a * S ≤ ((160 * S / 160 : ℤ) : ℝ) →
      n76_r_good a :=
    n76_r_join (n76_r_join (n76_r_join (n76_r_join (n76_r_join (n76_r_join (n76_r_join
      (fun _ ↦ n76_r_box_spec n76_r_cert1) (fun _ ↦ n76_r_box_spec n76_r_cert2))
      (fun _ ↦ n76_r_box_spec n76_r_cert3)) (fun _ ↦ n76_r_box_spec n76_r_cert4))
      (fun _ ↦ n76_r_box_spec n76_r_cert5)) (fun _ ↦ n76_r_box_spec n76_r_cert6))
      (fun _ ↦ n76_r_box_spec n76_r_cert7)) (fun _ ↦ n76_r_box_spec n76_r_cert8)
  refine key a ?_ ?_
  · obtain ⟨f1, -⟩ := fdiv_bounds (152 * S) 160 (by norm_num)
    push_cast at f1 ⊢
    nlinarith
  · have e : (160 * S / 160 : ℤ) = S := by
      rw [mul_comm]; exact Int.mul_ediv_cancel _ (by norm_num)
    rw [e]
    nlinarith

end MockTheta.N76
