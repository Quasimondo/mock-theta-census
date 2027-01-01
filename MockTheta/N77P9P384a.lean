module

public import MockTheta.N77P9CBT1
public import MockTheta.N77P9CBT2
public import MockTheta.N77P9CBT3
public import MockTheta.N77P9CBT4
public import MockTheta.N77P9CBT5
public import MockTheta.N77P9CBT6
public import MockTheta.N77P9CBT7
public import MockTheta.N46P342
import Mathlib.Tactic

/-!
# v279 Lemma P384 at `60°`: the roots of `h` and the growing saddle for `a ≥ 0.14`

Notation of `N77P9CB`: `u(x)`, `v(x)`, `W(x)`, `h(x, λ)`, `f(x, λ)`.

* `n77_p9_h1`, `n77_p9_hd1`: `h(x, 1) ≥ 1/2` and `∂_λh(x, 1) = 4x + 3u − v/√3 ≥ 1/2`
  (the sum-of-squares step of the text);
* `n77_p9_key`: for `0 < x ≤ 2559575/2²⁰` (`≈ 2.441`) and `0 < λ ≤ 1`: `h(x, λ) > 0` or
  `f(x, λ) ≤ −1/200` (the seven certificates for `x ≥ 1/2`, `λ ≥ 1/6`; `h > 0` by `3u ≥ v/√3` for
  `x ≤ 1/2` and by `3u − v/√3 > −6` for `λ < 1/6`);
* `n77_p9_W_eq`: `W₀(a) = W(|W₀(a)|²)`, and `|W₀(a)|² ≤ 2559575/2²⁰` for `0.14 ≤ a < 1`
  (`n77_p9_x_le`: a ball of `W₀(0.14)` and `r₀` decreasing).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N52 QSeries.Ball QSeries.Ball.CBall

/-! ### Algebra on the Cassini oval -/

lemma n77_p9_ux {x : ℝ} (hx : 0 < x) : 2 * n77_p9_u x * x = 1 - x - x ^ 2 := by
  simp only [n77_p9_u]; field_simp

lemma n77_p9_x_pos {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) : 0 < x := by
  nlinarith [sq_nonneg (n77_p9_u x)]

lemma n77_p9_v_sq {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) : n77_p9_v x ^ 2 = x - n77_p9_u x ^ 2 :=
  Real.sq_sqrt hq.le

/-- `v/√3 ≤ y` from `x − u² ≤ 3y²`, `y ≥ 0`. -/
lemma n77_p9_v_le {x y : ℝ} (hy : 0 ≤ y) (h : x - n77_p9_u x ^ 2 ≤ 3 * y ^ 2) :
    n77_p9_v x / Real.sqrt 3 ≤ y := by
  have hs : 0 < Real.sqrt 3 := by positivity
  rw [div_le_iff₀ hs, n77_p9_v]
  calc Real.sqrt (x - n77_p9_u x ^ 2) ≤ Real.sqrt (3 * y ^ 2) := Real.sqrt_le_sqrt h
    _ = y * Real.sqrt 3 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hy]; ring

/-- `h(x, 1) ≥ 1/2`. -/
lemma n77_p9_h1 {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) : 1 / 2 ≤ n77_p9_h x 1 := by
  have hx := n77_p9_x_pos hq
  have hux := n77_p9_ux hx
  set u := n77_p9_u x
  have hy : 0 ≤ 2 * x + 3 * u + 1 / 2 := by
    have : 0 < (2 * x + 3 * u + 1 / 2) * (2 * x) := by nlinarith [sq_nonneg (x - 1)]
    exact (pos_of_mul_pos_left this (by linarith)).le
  have hv := n77_p9_v_le hy (by
    have : x ^ 2 * (x - u ^ 2) ≤ x ^ 2 * (3 * (2 * x + 3 * u + 1 / 2) ^ 2) := by
      have e1 : x ^ 2 * (x - u ^ 2) = x ^ 3 - (u * x) ^ 2 := by ring
      have e2 : x ^ 2 * (3 * (2 * x + 3 * u + 1 / 2) ^ 2) =
          3 * (2 * x ^ 2 + 3 * (u * x) + x / 2) ^ 2 := by ring
      rw [e1, e2, show u * x = (1 - x - x ^ 2) / 2 by linarith]
      nlinarith [sq_nonneg (x ^ 2 - 2 * x), sq_nonneg (x - 1), sq_nonneg (x ^ 2 - x - 1)]
    exact le_of_mul_le_mul_left this (by positivity))
  simp only [n77_p9_h]; linarith

/-- `∂_λh(x, 1) = 4x + 3u − v/√3 ≥ 1/2`. -/
lemma n77_p9_hd1 {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) :
    1 / 2 ≤ 4 * x + (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3) := by
  have hx := n77_p9_x_pos hq
  have hux := n77_p9_ux hx
  set u := n77_p9_u x
  have hy : 0 ≤ 4 * x + 3 * u - 1 / 2 := by
    have : 0 < (4 * x + 3 * u - 1 / 2) * (2 * x) := by nlinarith [sq_nonneg (x - 1)]
    exact (pos_of_mul_pos_left this (by linarith)).le
  have hv := n77_p9_v_le hy (by
    have : x ^ 2 * (x - u ^ 2) ≤ x ^ 2 * (3 * (4 * x + 3 * u - 1 / 2) ^ 2) := by
      have e1 : x ^ 2 * (x - u ^ 2) = x ^ 3 - (u * x) ^ 2 := by ring
      have e2 : x ^ 2 * (3 * (4 * x + 3 * u - 1 / 2) ^ 2) =
          3 * (4 * x ^ 2 + 3 * (u * x) - x / 2) ^ 2 := by ring
      rw [e1, e2, show u * x = (1 - x - x ^ 2) / 2 by linarith]
      nlinarith [sq_nonneg (x ^ 2 - 2 * x), sq_nonneg (x - 1), sq_nonneg (x ^ 2 - x - 1)]
    exact le_of_mul_le_mul_left this (by positivity))
  linarith

/-- `3u − v/√3 ≥ 0` for `x ≤ 1/2`. -/
lemma n77_p9_B_nonneg {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hx2 : x ≤ 1 / 2) :
    0 ≤ 3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3 := by
  have hx := n77_p9_x_pos hq
  have hux := n77_p9_ux hx
  set u := n77_p9_u x
  have hu : 0 ≤ u := by
    have : 0 ≤ u * (2 * x) := by nlinarith
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have hv := n77_p9_v_le (y := 3 * u) (by positivity) (by
    have : x ^ 2 * (x - u ^ 2) ≤ x ^ 2 * (3 * (3 * u) ^ 2) := by
      have e1 : x ^ 2 * (x - u ^ 2) = x ^ 3 - (u * x) ^ 2 := by ring
      have e2 : x ^ 2 * (3 * (3 * u) ^ 2) = 27 * (u * x) ^ 2 := by ring
      rw [e1, e2, show u * x = (1 - x - x ^ 2) / 2 by linarith]
      nlinarith
    exact le_of_mul_le_mul_left this (by positivity))
  linarith

/-- `3u − v/√3 > −6` for `x ≤ 5/2`. -/
lemma n77_p9_B_gt {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hx2 : x ≤ 5 / 2) :
    -6 < 3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3 := by
  have hx := n77_p9_x_pos hq
  have hux := n77_p9_ux hx
  set u := n77_p9_u x
  have hu : -(31 / 20) ≤ u := by
    have : -(31 / 20) * (2 * x) ≤ u * (2 * x) := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hv := n77_p9_v_le (x := x) (y := 1) (by norm_num) (by nlinarith [sq_nonneg u])
  linarith

/-- `|4x + 3u − v/√3| ≤ 16` for `x ≤ 5/2`. -/
lemma n77_p9_hd1_le {x : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hx2 : x ≤ 5 / 2) :
    4 * x + (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3) ≤ 16 := by
  have hx := n77_p9_x_pos hq
  have hux := n77_p9_ux hx
  set u := n77_p9_u x
  have hu : u ≤ 2 := by nlinarith [sq_nonneg u]
  have hv0 : 0 ≤ n77_p9_v x / Real.sqrt 3 := by unfold n77_p9_v; positivity
  linarith

/-! ### The key fact -/

/-- The root box of the seven certificates. -/
lemma n77_p9_cert {x l : ℝ} (hx1 : (524288 : ℝ) / 1048576 ≤ x) (hx2 : x ≤ 2559575 / 1048576)
    (hl1 : (174762 : ℝ) / 1048576 ≤ l) (hl2 : l ≤ 1) (hq : 0 < x - n77_p9_u x ^ 2) :
    0 < n77_p9_h x l ∨ n77_p9_f x l ≤ -(1 / 200) := by
  have hD : (n77_p9_cb_D : ℝ) = 1048576 := by norm_num [n77_p9_cb_D]
  have hl1' : ((174762 : ℤ) : ℝ) / n77_p9_cb_D ≤ l := by rw [hD]; push_cast; linarith
  have hl2' : l ≤ ((1048576 : ℤ) : ℝ) / n77_p9_cb_D := by rw [hD]; push_cast; linarith
  have c : ∀ {n cs : ℕ} (a b : ℤ), (n77_p9_cb_tchk 40 n cs a b 174762 1048576).isSome = true →
      (a : ℝ) / 1048576 ≤ x → x ≤ (b : ℝ) / 1048576 →
      0 < n77_p9_h x l ∨ n77_p9_f x l ≤ -(1 / 200) := fun a b h h1 h2 ↦
    n77_p9_cb_tree_sound h (by rw [hD]; exact h1) (by rw [hD]; exact h2) hl1' hl2' hq
  rcases le_total x (2241561 / 1048576) with h1 | h1
  · exact c 524288 2241561 n77_p9_cb_tree1
        (by push_cast; linarith [hx1]) (by push_cast; linarith [h1])
  rcases le_total x (2432369 / 1048576) with h2 | h2
  · exact c 2241561 2432369 n77_p9_cb_tree2
        (by push_cast; linarith [h1]) (by push_cast; linarith [h2])
  rcases le_total x (2495972 / 1048576) with h3 | h3
  · exact c 2432369 2495972 n77_p9_cb_tree3
        (by push_cast; linarith [h2]) (by push_cast; linarith [h3])
  rcases le_total x (2527773 / 1048576) with h4 | h4
  · exact c 2495972 2527773 n77_p9_cb_tree4
        (by push_cast; linarith [h3]) (by push_cast; linarith [h4])
  rcases le_total x (2543674 / 1048576) with h5 | h5
  · exact c 2527773 2543674 n77_p9_cb_tree5
        (by push_cast; linarith [h4]) (by push_cast; linarith [h5])
  rcases le_total x (2551624 / 1048576) with h6 | h6
  · exact c 2543674 2551624 n77_p9_cb_tree6
        (by push_cast; linarith [h5]) (by push_cast; linarith [h6])
  · exact c 2551624 2559575 n77_p9_cb_tree7
        (by push_cast; linarith [h6]) (by push_cast; linarith [hx2])

/-- **The key fact**: for `0 < λ ≤ 1` and `x ≤ 2559575/2²⁰`, `h(x, λ) > 0` or
`f(x, λ) ≤ −1/200`. -/
theorem n77_p9_key {x l : ℝ} (hq : 0 < x - n77_p9_u x ^ 2) (hx2 : x ≤ 2559575 / 1048576)
    (hl0 : 0 < l) (hl1 : l ≤ 1) : 0 < n77_p9_h x l ∨ n77_p9_f x l ≤ -(1 / 200) := by
  have hx := n77_p9_x_pos hq
  rcases le_total x (1 / 2) with h1 | h1
  · left
    have := n77_p9_B_nonneg hq h1
    simp only [n77_p9_h]
    have : 0 ≤ (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3) * l := by positivity
    nlinarith [sq_nonneg l]
  rcases le_total l (174762 / 1048576) with h2 | h2
  · left
    have hB := n77_p9_B_gt hq (by linarith)
    simp only [n77_p9_h]
    have : 0 < 1 + (3 * n77_p9_u x - n77_p9_v x / Real.sqrt 3) * l := by nlinarith
    nlinarith [sq_nonneg l]
  · exact n77_p9_cert (by linarith) hx2 h2 hl1 hq

end MockTheta.N77
