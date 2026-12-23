module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Real estimates for the boundary radial limit (v242 §3)

* Taylor bounds of order 2 and 3 for real functions on an interval;
* `ρ(w) = 1 − e^{−w} + e^{−2w}`: `|ρ(w) − e^{−w+w²}| ≤ 16w³`, `ρ(w) ≤ e^{−w/2}` on `[0, 1/4]`;
* `‖Π(1 + aᵣ) − 1 − Σ aᵣ‖ ≤ x² eˣ` with `x = Σ ‖aᵣ‖`;
* Gaussian sums: `Σ_s (s√T)^k e^{−s²T/4} ≤ e^{(k+2)²}(1 + 1/√T)`,
  `Σ_s sT e^{−s²T/2} → 1` and `Σ_s s³T² e^{−s²T/2} → 2` as `T → 0⁺`.
-/

@[expose] public section

open Finset Filter Topology Set

noncomputable section

namespace MockTheta.G3

/-! ### Taylor bounds -/

theorem g3_taylor_quad {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    |f b - f a - f' a * (b - a)| ≤ M * (b - a) ^ 2 := by
  have h1 : ∀ x ∈ Icc a b, ‖f' x - f' a‖ ≤ M * (x - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx ↦ (hf' x hx).hasDerivWithinAt)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hM x (Ico_subset_Icc_self hx))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun x ↦ f x - f' a * x)
    (f' := fun x ↦ f' x - f' a) (C := M * (b - a))
    (fun x hx ↦ ((hf x hx).sub ((hasDerivAt_id x).const_mul (f' a))).hasDerivWithinAt.congr_deriv
      (by simp))
    (fun x hx ↦ (h1 x (Ico_subset_Icc_self hx)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hM0)) b ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs] at h2
  calc _ = |f b - f' a * b - (f a - f' a * a)| := by ring_nf
    _ ≤ _ := h2
    _ = _ := by ring

theorem g3_taylor_cubic {f f' f'' f''' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc a b, HasDerivAt f'' (f''' x) x) (hM : ∀ x ∈ Icc a b, |f''' x| ≤ M) :
    |f b - f a - f' a * (b - a) - f'' a / 2 * (b - a) ^ 2| ≤ M * (b - a) ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab⟩)
  have h1 : ∀ x ∈ Icc a b, |f' x - f' a - f'' a * (x - a)| ≤ M * (b - a) ^ 2 := fun x hx ↦ by
    have := g3_taylor_quad hx.1 (fun y hy ↦ hf' y ⟨hy.1, hy.2.trans hx.2⟩)
      (fun y hy ↦ hf'' y ⟨hy.1, hy.2.trans hx.2⟩) (fun y hy ↦ hM y ⟨hy.1, hy.2.trans hx.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    have : 0 ≤ x - a := by linarith [hx.1]
    nlinarith [hx.2]
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x ↦ f x - f' a * x - f'' a / 2 * (x - a) ^ 2)
    (f' := fun x ↦ f' x - f' a - f'' a * (x - a)) (C := M * (b - a) ^ 2)
    (fun x hx ↦ by
      have := ((hf x hx).sub ((hasDerivAt_id x).const_mul (f' a))).sub
        ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (f'' a / 2))
      refine this.hasDerivWithinAt.congr_deriv ?_
      simp; ring)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact h1 x (Ico_subset_Icc_self hx)) b ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs] at h2
  calc _ = |f b - f' a * b - f'' a / 2 * (b - a) ^ 2 - (f a - f' a * a - f'' a / 2 * (a - a) ^ 2)|
        := by ring_nf
    _ ≤ _ := h2
    _ = _ := by ring

/-! ### `ρ(w) = 1 − e^{−w} + e^{−2w}` -/

/-- `ρ(w) = 1 − e^{−w} + e^{−2w}`, the value of `P_r` at `t = 0` on the boundary. -/
def g3_rhoB (w : ℝ) : ℝ := 1 - Real.exp (-w) + Real.exp (-(2 * w))

lemma g3_rhoB_expand {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |g3_rhoB w - Real.exp (-w + w ^ 2)| ≤ 16 * w ^ 3 := by
  set d : ℝ → ℝ := fun x ↦ g3_rhoB x - Real.exp (-x + x ^ 2)
  set E : ℝ → ℝ := fun x ↦ Real.exp (-x + x ^ 2)
  have hE : ∀ x, HasDerivAt E ((2 * x - 1) * E x) x := fun x ↦ by
    have := ((hasDerivAt_neg x).add (hasDerivAt_pow 2 x)).exp
    convert this using 1; simp [E]; ring
  have hd1 : ∀ x, HasDerivAt d (Real.exp (-x) - 2 * Real.exp (-(2 * x)) -
      (2 * x - 1) * E x) x := fun x ↦ by
    have h1 := (hasDerivAt_neg x).exp
    have h2 := ((hasDerivAt_id x).const_mul 2).neg.exp
    have := ((h1.neg.const_add 1).add h2).sub (hE x)
    exact this.congr_deriv (by simp; ring)
  have hd2 : ∀ x, HasDerivAt (fun x ↦ Real.exp (-x) - 2 * Real.exp (-(2 * x)) -
      (2 * x - 1) * E x) (-Real.exp (-x) + 4 * Real.exp (-(2 * x)) -
        ((2 * x - 1) ^ 2 + 2) * E x) x := fun x ↦ by
    have h1 := (hasDerivAt_neg x).exp
    have h2 := ((hasDerivAt_id x).const_mul 2).neg.exp
    have h3 := (((hasDerivAt_id x).const_mul 2).sub_const 1).mul (hE x)
    have := (h1.sub (h2.const_mul 2)).sub h3
    exact this.congr_deriv (by simp; ring)
  have hd3 : ∀ x, HasDerivAt (fun x ↦ -Real.exp (-x) + 4 * Real.exp (-(2 * x)) -
      ((2 * x - 1) ^ 2 + 2) * E x) (Real.exp (-x) - 8 * Real.exp (-(2 * x)) -
        ((2 * x - 1) ^ 3 + 6 * (2 * x - 1)) * E x) x := fun x ↦ by
    have h1 := (hasDerivAt_neg x).exp
    have h2 := ((hasDerivAt_id x).const_mul 2).neg.exp
    have h3 := (((((hasDerivAt_id x).const_mul 2).sub_const 1).pow 2).add_const 2).mul (hE x)
    have := (h1.neg.add (h2.const_mul 4)).sub h3
    exact this.congr_deriv (by simp; ring)
  have hb : ∀ x ∈ Icc (0 : ℝ) w, |Real.exp (-x) - 8 * Real.exp (-(2 * x)) -
      ((2 * x - 1) ^ 3 + 6 * (2 * x - 1)) * E x| ≤ 16 := fun x hx ↦ by
    have hx0 := hx.1
    have hx1 : x ≤ 1 := hx.2.trans hw1
    have e1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 : Real.exp (-(2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e3 : E x ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have p1 := Real.exp_pos (-x)
    have p2 := Real.exp_pos (-(2 * x))
    have p3 : 0 < E x := Real.exp_pos _
    have hc : |(2 * x - 1) ^ 3 + 6 * (2 * x - 1)| ≤ 7 := by
      have hu : |2 * x - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      calc _ ≤ |(2 * x - 1) ^ 3| + |6 * (2 * x - 1)| := abs_add_le _ _
        _ = |2 * x - 1| ^ 3 + 6 * |2 * x - 1| := by rw [abs_pow, abs_mul]; norm_num
        _ ≤ 1 + 6 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg _) hu
        _ = 7 := by norm_num
    have hc' := abs_le.1 hc
    set c := (2 * x - 1) ^ 3 + 6 * (2 * x - 1)
    have q1 := mul_nonneg (show 0 ≤ 7 - c by linarith) p3.le
    have q2 := mul_nonneg (show 0 ≤ 7 + c by linarith) p3.le
    rw [abs_le]; constructor <;> nlinarith
  have := g3_taylor_cubic hw0 (fun x _ ↦ hd1 x) (fun x _ ↦ hd2 x) (fun x _ ↦ hd3 x) hb
  simp only [d, E, g3_rhoB] at this
  norm_num at this
  simpa [d, g3_rhoB] using this

lemma g3_exp_neg_le_quad {w : ℝ} (hw : 0 ≤ w) : Real.exp (-w) ≤ 1 - w + w ^ 2 := by
  have := g3_taylor_quad (f := fun x ↦ Real.exp (-x)) (f' := fun x ↦ -Real.exp (-x))
    (f'' := fun x ↦ Real.exp (-x)) (M := 1) hw
    (fun x _ ↦ by have := (hasDerivAt_neg x).exp; exact this.congr_deriv (by simp))
    (fun x _ ↦ by have := (hasDerivAt_neg x).exp.neg; exact this.congr_deriv (by simp))
    (fun x hx ↦ by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith [hx.1]))
  simp at this
  linarith [(abs_le.1 this).2]

lemma g3_rhoB_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) : g3_rhoB w ≤ Real.exp (-(w / 2)) := by
  have h1 := g3_exp_neg_le_quad hw0
  have h2 := Real.add_one_le_exp (-w)
  have h3 := Real.add_one_le_exp (-(w / 2))
  have hy : Real.exp (-(2 * w)) = Real.exp (-w) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [g3_rhoB, hy]
  have hy0 := Real.exp_pos (-w)
  have hy1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - Real.exp (-w) by linarith)]

lemma g3_rhoB_ge {w : ℝ} (hw0 : 0 ≤ w) : Real.exp (-w) ≤ g3_rhoB w ∧ 3 / 4 ≤ g3_rhoB w := by
  have hy : Real.exp (-(2 * w)) = Real.exp (-w) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [g3_rhoB, hy]
  have hy1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor <;> nlinarith [sq_nonneg (Real.exp (-w) - 1 / 2)]

/-! ### Products near `1` -/

lemma g3_exp_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) : Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos x
  -- `eˣ − 1 ≤ x eˣ` and `eˣ − 1 − x ≤ x (eˣ − 1)`
  have a1 : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith
  have a2 : Real.exp x - 1 - x ≤ x * (Real.exp x - 1) := by nlinarith
  nlinarith

theorem g3_prod_expand {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∏ i ∈ s, (1 + a i) - 1 - ∑ i ∈ s, a i‖ ≤
      Real.exp (∑ i ∈ s, ‖a i‖) - 1 - ∑ i ∈ s, ‖a i‖ ∧
    ‖∏ i ∈ s, (1 + a i) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖a i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, sum_insert hj]
    set p := ∏ i ∈ s, (1 + a i)
    set x := ∑ i ∈ s, ‖a i‖
    set y := ‖a j‖
    have hx : 0 ≤ x := sum_nonneg fun _ _ ↦ norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hex : Real.exp (y + x) = Real.exp x * Real.exp y := by rw [add_comm, Real.exp_add]
    have hey := Real.add_one_le_exp y
    have hex1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have hey2 : Real.exp y - 1 - y ≥ 0 := by linarith
    obtain ⟨i1, i2⟩ := ih
    constructor
    · have e : (1 + a j) * p - 1 - (a j + ∑ i ∈ s, a i) =
          (p - 1 - ∑ i ∈ s, a i) + (p - 1) * a j := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hex]
      nlinarith [mul_le_mul_of_nonneg_right i2 hy, mul_nonneg (by linarith : (0 : ℝ) ≤
        Real.exp x) hey2]
    · have e : (1 + a j) * p - 1 = (p - 1) * (1 + a j) + a j := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hex]
      have : ‖1 + a j‖ ≤ 1 + y := by
        refine (norm_add_le _ _).trans ?_; simp [y]
      nlinarith [mul_le_mul i2 this (norm_nonneg _) (by linarith)]

theorem g3_prod_expand' {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∏ i ∈ s, (1 + a i) - 1 - ∑ i ∈ s, a i‖ ≤
      (∑ i ∈ s, ‖a i‖) ^ 2 * Real.exp (∑ i ∈ s, ‖a i‖) :=
  (g3_prod_expand s a).1.trans (g3_exp_sub_one_sub_le (sum_nonneg fun _ _ ↦ norm_nonneg _))

/-! ### Gaussian sums -/

lemma g3_inv_sq_sum {u : ℝ} (hu : 0 < u) :
    Summable (fun s : ℕ ↦ 1 / (1 + s * u) ^ 2) ∧ ∑' s : ℕ, 1 / (1 + s * u) ^ 2 ≤ 1 + 1 / u := by
  have hpart : ∀ N : ℕ, ∑ s ∈ range (N + 1), 1 / (1 + s * u) ^ 2 ≤
      1 + 1 / u * (1 - 1 / (1 + N * u)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have h1 : 0 < 1 + N * u := by positivity
      have h2 : 0 < 1 + (N + 1 : ℕ) * u := by positivity
      have key : 1 / (1 + (N + 1 : ℕ) * u) ^ 2 ≤
          1 / u * (1 / (1 + N * u) - 1 / (1 + (N + 1 : ℕ) * u)) := by
        rw [show 1 / u * (1 / (1 + N * u) - 1 / (1 + (N + 1 : ℕ) * u)) =
            1 / ((1 + N * u) * (1 + (N + 1 : ℕ) * u)) by field_simp; push_cast; ring]
        apply one_div_le_one_div_of_le (by positivity)
        rw [sq]; gcongr; push_cast; linarith
      calc _ ≤ 1 + 1 / u * (1 - 1 / (1 + N * u)) +
            1 / u * (1 / (1 + N * u) - 1 / (1 + (N + 1 : ℕ) * u)) := add_le_add ih key
        _ = _ := by ring
  have hle : ∀ N : ℕ, ∑ s ∈ range N, 1 / (1 + s * u) ^ 2 ≤ 1 + 1 / u := by
    intro N
    rcases N with _ | N
    · simp only [Finset.range_zero, sum_empty]; positivity
    · refine (hpart N).trans ?_
      have : 0 ≤ 1 / (1 + N * u) := by positivity
      have : 0 < 1 / u := by positivity
      nlinarith
  have h0 : ∀ s : ℕ, 0 ≤ 1 / (1 + s * u) ^ 2 := fun s ↦ by positivity
  exact ⟨summable_of_sum_range_le h0 hle, Real.tsum_le_of_sum_range_le h0 hle⟩

lemma g3_poly_exp_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-(x ^ 2 / 4)) ≤ Real.exp ((k + 2) ^ 2) * (1 / (1 + x) ^ 2) := by
  have h1 : x ^ k * (1 + x) ^ 2 ≤ (1 + x) ^ (k + 2) := by
    rw [pow_add]; gcongr; linarith
  have h2 : (1 + x) ^ (k + 2) ≤ Real.exp ((k + 2) * x) := by
    calc (1 + x) ^ (k + 2) ≤ Real.exp x ^ (k + 2) := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h3 : (k + 2) * x - x ^ 2 / 4 ≤ (k + 2) ^ 2 := by nlinarith [sq_nonneg (x / 2 - (k + 2))]
  have hp : 0 < (1 + x) ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ hp]
  calc x ^ k * Real.exp (-(x ^ 2 / 4)) * (1 + x) ^ 2 =
        x ^ k * (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 4)) := by ring
    _ ≤ Real.exp ((k + 2) * x) * Real.exp (-(x ^ 2 / 4)) := by gcongr; exact h1.trans h2
    _ = Real.exp ((k + 2) * x - x ^ 2 / 4) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 h3

/-- The Gaussian moments: `Σ_s (s√T)^k e^{−s²T/4} ≤ e^{(k+2)²} (1 + 1/√T)`. -/
lemma g3_gauss_moment {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Summable (fun s : ℕ ↦ (s * √T) ^ k * Real.exp (-(s ^ 2 * T / 4))) ∧
      ∑' s : ℕ, (s * √T) ^ k * Real.exp (-(s ^ 2 * T / 4)) ≤
        Real.exp ((k + 2) ^ 2) * (1 + 1 / √T) := by
  have hu := Real.sqrt_pos.2 hT
  obtain ⟨hs, hle⟩ := g3_inv_sq_sum hu
  have hb : ∀ s : ℕ, (s * √T) ^ k * Real.exp (-(s ^ 2 * T / 4)) ≤
      Real.exp ((k + 2) ^ 2) * (1 / (1 + s * √T) ^ 2) := fun s ↦ by
    have := g3_poly_exp_le (x := s * √T) (by positivity) k
    rwa [show ((s : ℝ) * √T) ^ 2 = s ^ 2 * T by rw [mul_pow, Real.sq_sqrt hT.le]] at this
  have h0 : ∀ s : ℕ, 0 ≤ (s * √T) ^ k * Real.exp (-(s ^ 2 * T / 4)) := fun s ↦ by positivity
  have hs' := hs.mul_left (Real.exp ((k + 2) ^ 2))
  refine ⟨hs'.of_nonneg_of_le h0 hb, ?_⟩
  calc _ ≤ ∑' s : ℕ, Real.exp ((k + 2) ^ 2) * (1 / (1 + s * √T) ^ 2) :=
        (hs'.of_nonneg_of_le h0 hb).tsum_le_tsum hb hs'
    _ = _ := tsum_mul_left
    _ ≤ _ := by gcongr

/-- An error sum of size `O(T^{1/2})`. -/
lemma g3_gauss_err {T K : ℝ} (hT : 0 < T) (c : ℕ → ℝ)
    (hc : ∀ s : ℕ, |c s| ≤ K * T * (Real.exp (-(s ^ 2 * T / 4)) *
      (1 + (s * √T) ^ 2 + (s * √T) ^ 4))) :
    Summable c ∧ |∑' s, c s| ≤ K * T * (3 * Real.exp 36 * (1 + 1 / √T)) := by
  obtain ⟨s0, b0⟩ := g3_gauss_moment hT 0
  obtain ⟨s2, b2⟩ := g3_gauss_moment hT 2
  obtain ⟨s4, b4⟩ := g3_gauss_moment hT 4
  have hsum : Summable (fun s : ℕ ↦ Real.exp (-(s ^ 2 * T / 4)) *
      (1 + (s * √T) ^ 2 + (s * √T) ^ 4)) := by
    have := (s0.add s2).add s4
    refine this.congr fun s ↦ ?_
    simp only [pow_zero, one_mul]; ring
  have hK : 0 ≤ K * T := by
    have := (abs_nonneg _).trans (hc 0)
    have hp : 0 < Real.exp (-((0 : ℕ) ^ 2 * T / 4)) * (1 + ((0 : ℕ) * √T) ^ 2 +
      ((0 : ℕ) * √T) ^ 4) := by positivity
    exact nonneg_of_mul_nonneg_left this hp
  have hmaj := hsum.mul_left (K * T)
  have hcs : Summable c := Summable.of_norm_bounded hmaj (fun s ↦
    (Real.norm_eq_abs _).le.trans (hc s))
  refine ⟨hcs, ?_⟩
  have e4 : Real.exp ((0 : ℕ) + 2 : ℝ) ^ 2 ≤ Real.exp 36 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by norm_num)
  calc |∑' s, c s| = ‖∑' s, c s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' s : ℕ, K * T * (Real.exp (-(s ^ 2 * T / 4)) * (1 + (s * √T) ^ 2 +
          (s * √T) ^ 4)) :=
        tsum_of_norm_bounded hmaj.hasSum (fun s ↦ (Real.norm_eq_abs _).le.trans (hc s))
    _ = K * T * (∑' s : ℕ, (s * √T) ^ 0 * Real.exp (-(s ^ 2 * T / 4)) + ∑' s : ℕ, (s * √T) ^ 2 *
          Real.exp (-(s ^ 2 * T / 4)) + ∑' s : ℕ, (s * √T) ^ 4 *
          Real.exp (-(s ^ 2 * T / 4))) := by
        rw [tsum_mul_left, ← s0.tsum_add s2, ← (s0.add s2).tsum_add s4]
        congr 1; exact tsum_congr fun s ↦ by ring
    _ ≤ K * T * (Real.exp 36 * (1 + 1 / √T) + Real.exp 36 * (1 + 1 / √T) +
          Real.exp 36 * (1 + 1 / √T)) := by
        have hp : 0 ≤ 1 + 1 / √T := by positivity
        have c0 : Real.exp (((0 : ℕ) + 2 : ℝ) ^ 2) ≤ Real.exp 36 :=
          Real.exp_le_exp.2 (by norm_num)
        have c2 : Real.exp (((2 : ℕ) + 2 : ℝ) ^ 2) ≤ Real.exp 36 :=
          Real.exp_le_exp.2 (by norm_num)
        have c4 : Real.exp (((4 : ℕ) + 2 : ℝ) ^ 2) ≤ Real.exp 36 :=
          Real.exp_le_exp.2 (by norm_num)
        gcongr
        · exact b0.trans (mul_le_mul_of_nonneg_right c0 hp)
        · exact b2.trans (mul_le_mul_of_nonneg_right c2 hp)
        · exact b4.trans (mul_le_mul_of_nonneg_right c4 hp)
    _ = _ := by ring

lemma g3_err_tendsto {f : ℝ → ℝ} {L C : ℝ}
    (h : ∀ T : ℝ, 0 < T → T ≤ 1 → |f T - L| ≤ C * (T + √T)) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have hlim : Tendsto (fun T : ℝ ↦ C * (T + √T)) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_id.add Real.continuous_sqrt).tendsto 0).const_mul C
    simpa using this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with T hT
  rw [Real.norm_eq_abs]; exact h T hT.1 hT.2

/-- `e^{−x} = 1 − x + ξ` with `0 ≤ ξ ≤ x²` for `x ≥ 0`. -/
lemma g3_exp_neg_xi {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧ Real.exp (-x) - 1 + x ≤ x ^ 2 := by
  have := Real.add_one_le_exp (-x)
  have := g3_exp_neg_le_quad hx
  constructor <;> linarith

lemma g3_gauss_tendsto0 {T : ℝ} (hT : 0 < T) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (N * √T) ^ k * Real.exp (-(N ^ 2 * T / 4))) atTop (𝓝 0) :=
  (g3_gauss_moment hT k).1.tendsto_atTop_zero

/-- **`Σ_s sT e^{−s²T/2} → 1`** as `T → 0⁺`. -/
theorem g3_gauss_one :
    Tendsto (fun T : ℝ ↦ ∑' s : ℕ, s * T * Real.exp (-(s ^ 2 * T / 2))) (𝓝[>] 0) (𝓝 1) := by
  refine g3_err_tendsto (C := 3 * Real.exp 36 * 2) fun T hT hT1 ↦ ?_
  set a : ℕ → ℝ := fun s ↦ Real.exp (-(s ^ 2 * T / 2))
  have ha : ∀ s : ℕ, a (s + 1) = a s * Real.exp (-((2 * s + 1) * T / 2)) := fun s ↦ by
    simp only [a]; rw [← Real.exp_add]; push_cast; ring_nf
  have haq : ∀ s : ℕ, a s ≤ Real.exp (-(s ^ 2 * T / 4)) := fun s ↦
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (s : ℝ)])
  set err : ℕ → ℝ := fun s ↦ s * T * a s - (a s - a (s + 1))
  have herr : ∀ s : ℕ, |err s| ≤ 2 * T * (Real.exp (-(s ^ 2 * T / 4)) *
      (1 + (s * √T) ^ 2 + (s * √T) ^ 4)) := fun s ↦ by
    have hx : 0 ≤ (2 * s + 1) * T / 2 := by positivity
    obtain ⟨x1, x2⟩ := g3_exp_neg_xi hx
    have e : err s = a s * ((Real.exp (-((2 * s + 1) * T / 2)) - 1 + (2 * s + 1) * T / 2) -
        T / 2) := by simp only [err]; rw [ha]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsT : (s * √T) ^ 2 = s ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]
    have hb : |(Real.exp (-((2 * s + 1) * T / 2)) - 1 + (2 * s + 1) * T / 2) - T / 2| ≤
        T * (1 + 2 * (s * √T) ^ 2) := by
      rw [hsT, abs_le]; constructor
      · nlinarith
      · have : ((2 * s + 1) * T / 2) ^ 2 ≤ T / 2 + 2 * (s ^ 2 * T) * T := by
          nlinarith [sq_nonneg ((s : ℝ) - 1 / 2), mul_le_mul_of_nonneg_left hT1 hT.le]
        nlinarith
    have h4 : 0 ≤ (s * √T) ^ 4 := by positivity
    have h2 : 0 ≤ (s * √T) ^ 2 := by positivity
    calc a s * |_| ≤ Real.exp (-(s ^ 2 * T / 4)) * (T * (1 + 2 * (s * √T) ^ 2)) :=
          mul_le_mul (haq s) hb (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
          have := Real.exp_pos (-(s ^ 2 * T / 4))
          nlinarith [mul_nonneg this.le (mul_nonneg hT.le h4)]
  obtain ⟨hes, heb⟩ := g3_gauss_err hT err herr
  -- the telescoping part
  have htel : ∀ N, ∑ s ∈ range N, (a s - a (s + 1)) = 1 - a N := fun N ↦ by
    rw [sum_range_sub' a N]; simp [a]
  have haN : Tendsto (fun N : ℕ ↦ a N) atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ (Real.exp_pos _).le) (fun N ↦ haq N) ?_
    simpa using g3_gauss_tendsto0 hT 0
  obtain ⟨hgs, -⟩ := g3_gauss_moment hT 2
  have hg : Summable (fun s : ℕ ↦ s * T * a s) := by
    obtain ⟨h1, -⟩ := g3_gauss_moment hT 1
    refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) (h1.mul_left √T)
    rw [show (s : ℝ) * T = √T * (s * √T) by
      rw [← mul_assoc, mul_comm √T, mul_assoc, Real.mul_self_sqrt hT.le]]
    rw [pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (haq s) (by positivity))
      (Real.sqrt_nonneg _)
  have htels : Summable (fun s ↦ a s - a (s + 1)) := (hg.sub hes).congr fun s ↦ by
    simp only [err]; ring
  have hsum1 : ∑' s, (a s - a (s + 1)) = 1 := by
    refine (htels.hasSum_iff_tendsto_nat.2 ?_).tsum_eq
    simp only [htel]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub haN
  have e : ∑' s : ℕ, s * T * a s - 1 = ∑' s, err s := by
    rw [← hsum1, ← hg.tsum_sub htels]
  rw [e]
  refine heb.trans (le_of_eq ?_)
  have hu := Real.sqrt_pos.2 hT
  have hsT : T / √T = √T := by
    rw [div_eq_iff hu.ne']; exact (Real.mul_self_sqrt hT.le).symm
  calc 2 * T * (3 * Real.exp 36 * (1 + 1 / √T)) = 3 * Real.exp 36 * 2 * (T + T / √T) := by ring
    _ = _ := by rw [hsT]

/-- **`Σ_s s³T² e^{−s²T/2} → 2`** as `T → 0⁺`. -/
theorem g3_gauss_two :
    Tendsto (fun T : ℝ ↦ ∑' s : ℕ, s ^ 3 * T ^ 2 * Real.exp (-(s ^ 2 * T / 2))) (𝓝[>] 0)
      (𝓝 2) := by
  refine g3_err_tendsto (C := 3 * Real.exp 36 * 13) fun T hT hT1 ↦ ?_
  set a : ℕ → ℝ := fun s ↦ Real.exp (-(s ^ 2 * T / 2))
  set b : ℕ → ℝ := fun s ↦ (s ^ 2 * T + 2) * a s
  have ha : ∀ s : ℕ, a (s + 1) = a s * Real.exp (-((2 * s + 1) * T / 2)) := fun s ↦ by
    simp only [a]; rw [← Real.exp_add]; push_cast; ring_nf
  have haq : ∀ s : ℕ, a s ≤ Real.exp (-(s ^ 2 * T / 4)) := fun s ↦
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (s : ℝ)])
  set err : ℕ → ℝ := fun s ↦ s ^ 3 * T ^ 2 * a s - (b s - b (s + 1))
  have herr : ∀ s : ℕ, |err s| ≤ 13 * T * (Real.exp (-(s ^ 2 * T / 4)) *
      (1 + (s * √T) ^ 2 + (s * √T) ^ 4)) := fun s ↦ by
    have hx : 0 ≤ (2 * s + 1) * T / 2 := by positivity
    obtain ⟨x1, x2⟩ := g3_exp_neg_xi hx
    set ξ := Real.exp (-((2 * s + 1) * T / 2)) - 1 + (2 * s + 1) * T / 2
    have e : err s = a s * (-(T ^ 2 * (5 * s ^ 2 + 4 * s + 1) / 2) +
        ((s + 1) ^ 2 * T + 2) * ξ) := by
      simp only [err, b, ξ]; rw [ha]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsT2 : (s * √T) ^ 2 = s ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT.le]
    have hsT4 : (s * √T) ^ 4 = (s ^ 2 * T) ^ 2 := by rw [← hsT2]; ring
    set σ := (s : ℝ) ^ 2 * T
    have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
    have hσ : 0 ≤ σ := by positivity
    have hP : T ^ 2 * (5 * s ^ 2 + 4 * s + 1) / 2 ≤ (7 * σ + 3) * T / 2 := by
      have : T ^ 2 ≤ T := by nlinarith
      nlinarith [sq_nonneg ((s : ℝ) - 1), mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 3 by
        norm_num), sq_nonneg T]
    have hx2 : ((2 * s + 1) * T / 2) ^ 2 ≤ (2 * σ + 1 / 2) * T := by
      have : T ^ 2 ≤ T := by nlinarith
      nlinarith [sq_nonneg ((s : ℝ) - 1 / 2), sq_nonneg (2 * (s : ℝ) - 1)]
    have hR : (s + 1) ^ 2 * T + 2 ≤ 2 * σ + 4 := by nlinarith [sq_nonneg ((s : ℝ) - 1)]
    have hR0 : 0 ≤ ((s : ℝ) + 1) ^ 2 * T + 2 := by positivity
    have hb : |-(T ^ 2 * (5 * s ^ 2 + 4 * s + 1) / 2) + ((s + 1) ^ 2 * T + 2) * ξ| ≤
        13 * T * (1 + σ + σ ^ 2) := by
      have hP0 : 0 ≤ T ^ 2 * (5 * s ^ 2 + 4 * s + 1) / 2 := by positivity
      have hRξ : (((s : ℝ) + 1) ^ 2 * T + 2) * ξ ≤ (2 * σ + 4) * ((2 * σ + 1 / 2) * T) :=
        mul_le_mul hR (x2.trans hx2) x1 (by positivity)
      have hRξ0 : 0 ≤ (((s : ℝ) + 1) ^ 2 * T + 2) * ξ := mul_nonneg hR0 x1
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hσ hT.le, mul_nonneg (mul_nonneg hσ hσ)
        hT.le]
    rw [hsT2, hsT4]
    calc a s * |_| ≤ Real.exp (-(s ^ 2 * T / 4)) * (13 * T * (1 + σ + σ ^ 2)) :=
          mul_le_mul (haq s) hb (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨hes, heb⟩ := g3_gauss_err hT err herr
  have htel : ∀ N, ∑ s ∈ range N, (b s - b (s + 1)) = 2 - b N := fun N ↦ by
    rw [sum_range_sub' b N]; simp [b, a]
  have hbN : Tendsto (fun N : ℕ ↦ b N) atTop (𝓝 0) := by
    have h0 := g3_gauss_tendsto0 hT 0
    have h2 := g3_gauss_tendsto0 hT 2
    have hsum := h2.add (h0.const_mul 2)
    simp only [pow_zero, one_mul, mul_zero, add_zero] at hsum
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hsum
    simp only [b]
    rw [show ((N : ℝ) * √T) ^ 2 = N ^ 2 * T by rw [mul_pow, Real.sq_sqrt hT.le]]
    have := haq N
    have : 0 ≤ (N : ℝ) ^ 2 * T := by positivity
    nlinarith
  have hg : Summable (fun s : ℕ ↦ s ^ 3 * T ^ 2 * a s) := by
    obtain ⟨h3, -⟩ := g3_gauss_moment hT 3
    refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_) (h3.mul_left √T)
    have e : (s : ℝ) ^ 3 * T ^ 2 = √T * (s * √T) ^ 3 := by
      have h := Real.sq_sqrt hT.le
      calc (s : ℝ) ^ 3 * T ^ 2 = s ^ 3 * (√T ^ 2) ^ 2 := by rw [h]
        _ = _ := by ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (haq s) (by positivity))
      (Real.sqrt_nonneg _)
  have htels : Summable (fun s ↦ b s - b (s + 1)) := (hg.sub hes).congr fun s ↦ by
    simp only [err]; ring
  have hsum2 : ∑' s, (b s - b (s + 1)) = 2 := by
    refine (htels.hasSum_iff_tendsto_nat.2 ?_).tsum_eq
    simp only [htel]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hbN
  have e : ∑' s : ℕ, s ^ 3 * T ^ 2 * a s - 2 = ∑' s, err s := by
    rw [← hsum2, ← hg.tsum_sub htels]
  rw [e]
  refine heb.trans (le_of_eq ?_)
  have hu := Real.sqrt_pos.2 hT
  have hsT : T / √T = √T := by
    rw [div_eq_iff hu.ne']; exact (Real.mul_self_sqrt hT.le).symm
  calc 13 * T * (3 * Real.exp 36 * (1 + 1 / √T)) = 3 * Real.exp 36 * 13 * (T + T / √T) := by
        ring
    _ = _ := by rw [hsT]

/-- The tail of a Gaussian moment:
`Σ_{s ≥ N} (s√T)^k e^{−s²T/2} ≤ e^{−N²T/4} e^{(k+2)²}(1 + 1/√T)`. -/
lemma g3_gauss_tail {T : ℝ} (hT : 0 < T) (k N : ℕ) :
    Summable (fun s : ℕ ↦ ((s + N : ℕ) * √T) ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2))) ∧
    ∑' s : ℕ, ((s + N : ℕ) * √T) ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) ≤
      Real.exp (-(N ^ 2 * T / 4)) * (Real.exp ((k + 2) ^ 2) * (1 + 1 / √T)) := by
  obtain ⟨hs, hb⟩ := g3_gauss_moment hT k
  have hs' := (summable_nat_add_iff N).2 hs
  have hle : ∀ s : ℕ, ((s + N : ℕ) * √T) ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) ≤
      Real.exp (-(N ^ 2 * T / 4)) *
        (((s + N : ℕ) * √T) ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 4))) := fun s ↦ by
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    push_cast
    nlinarith [sq_nonneg ((s : ℝ)), mul_nonneg (s.cast_nonneg : (0 : ℝ) ≤ s) (N.cast_nonneg :
      (0 : ℝ) ≤ N)]
  have h0 : ∀ s : ℕ, 0 ≤ ((s + N : ℕ) * √T) ^ k * Real.exp (-((s + N : ℕ) ^ 2 * T / 2)) :=
    fun s ↦ by positivity
  have hs'' := hs'.mul_left (Real.exp (-(N ^ 2 * T / 4)))
  refine ⟨hs''.of_nonneg_of_le h0 hle, ?_⟩
  calc _ ≤ _ := (hs''.of_nonneg_of_le h0 hle).tsum_le_tsum hle hs''
    _ = Real.exp (-(N ^ 2 * T / 4)) * ∑' s : ℕ, ((s + N : ℕ) * √T) ^ k *
          Real.exp (-((s + N : ℕ) ^ 2 * T / 4)) := tsum_mul_left
    _ ≤ _ := by
        gcongr
        refine le_trans ?_ hb
        have := hs.sum_add_tsum_nat_add N
        have hpos : 0 ≤ ∑ i ∈ range N, (i * √T) ^ k * Real.exp (-(i ^ 2 * T / 4)) :=
          sum_nonneg fun i _ ↦ by positivity
        rw [← this]
        simp only [Nat.cast_add] at *
        linarith

/-- The weight `1 + σ² + σ⁴ + σ⁶`. -/
def g3_w (x : ℝ) : ℝ := 1 + x ^ 2 + x ^ 4 + x ^ 6

lemma g3_w_pos (x : ℝ) : 0 < g3_w x := by unfold g3_w; positivity

lemma g3_w_ge_one (x : ℝ) : 1 ≤ g3_w x := by
  unfold g3_w
  have := pow_two_nonneg x
  have := pow_two_nonneg (x ^ 2)
  have := pow_two_nonneg (x ^ 3)
  nlinarith

/-- An error sum of size `O(T^{1/2})`, with the weight `g3_w`. -/
lemma g3_gauss_err6 {T K : ℝ} (hT : 0 < T) (c : ℕ → ℝ)
    (hc : ∀ s : ℕ, |c s| ≤ K * T * (Real.exp (-(s ^ 2 * T / 4)) * g3_w (s * √T))) :
    Summable c ∧ |∑' s, c s| ≤ K * T * (4 * Real.exp 64 * (1 + 1 / √T)) := by
  obtain ⟨s0, b0⟩ := g3_gauss_moment hT 0
  obtain ⟨s2, b2⟩ := g3_gauss_moment hT 2
  obtain ⟨s4, b4⟩ := g3_gauss_moment hT 4
  obtain ⟨s6, b6⟩ := g3_gauss_moment hT 6
  have hsum : Summable (fun s : ℕ ↦ Real.exp (-(s ^ 2 * T / 4)) * g3_w (s * √T)) := by
    have := ((s0.add s2).add s4).add s6
    refine this.congr fun s ↦ ?_
    simp only [pow_zero, one_mul, g3_w]; ring
  have hK : 0 ≤ K * T := by
    have := (abs_nonneg _).trans (hc 0)
    have hp : 0 < Real.exp (-((0 : ℕ) ^ 2 * T / 4)) * g3_w ((0 : ℕ) * √T) :=
      mul_pos (Real.exp_pos _) (g3_w_pos _)
    exact nonneg_of_mul_nonneg_left this hp
  have hmaj := hsum.mul_left (K * T)
  have hcs : Summable c := Summable.of_norm_bounded hmaj (fun s ↦
    (Real.norm_eq_abs _).le.trans (hc s))
  refine ⟨hcs, ?_⟩
  have hp : 0 ≤ 1 + 1 / √T := by positivity
  have cc : ∀ k : ℕ, k ≤ 6 → Real.exp (((k : ℕ) + 2 : ℝ) ^ 2) * (1 + 1 / √T) ≤
      Real.exp 64 * (1 + 1 / √T) := fun k hk ↦ by
    gcongr
    have : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc |∑' s, c s| = ‖∑' s, c s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' s : ℕ, K * T * (Real.exp (-(s ^ 2 * T / 4)) * g3_w (s * √T)) :=
        tsum_of_norm_bounded hmaj.hasSum (fun s ↦ (Real.norm_eq_abs _).le.trans (hc s))
    _ = K * T * (∑' s : ℕ, (s * √T) ^ 0 * Real.exp (-(s ^ 2 * T / 4)) + ∑' s : ℕ, (s * √T) ^ 2 *
          Real.exp (-(s ^ 2 * T / 4)) + ∑' s : ℕ, (s * √T) ^ 4 *
          Real.exp (-(s ^ 2 * T / 4)) + ∑' s : ℕ, (s * √T) ^ 6 *
          Real.exp (-(s ^ 2 * T / 4))) := by
        rw [tsum_mul_left, ← s0.tsum_add s2, ← (s0.add s2).tsum_add s4,
          ← ((s0.add s2).add s4).tsum_add s6]
        congr 1; exact tsum_congr fun s ↦ by simp only [g3_w]; ring
    _ ≤ K * T * (Real.exp 64 * (1 + 1 / √T) + Real.exp 64 * (1 + 1 / √T) +
          Real.exp 64 * (1 + 1 / √T) + Real.exp 64 * (1 + 1 / √T)) := by
        gcongr
        · exact b0.trans (cc 0 (by norm_num))
        · exact b2.trans (cc 2 (by norm_num))
        · exact b4.trans (cc 4 (by norm_num))
        · exact b6.trans (cc 6 (by norm_num))
    _ = _ := by ring

/-! ### Power sums -/

lemma g3_sum_sq (s : ℕ) : ∑ r ∈ range s, (r : ℝ) ^ 2 = s ^ 3 / 3 - s ^ 2 / 2 + s / 6 := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, ih]; push_cast; ring

lemma g3_sum_pow_le (s k : ℕ) : ∑ r ∈ range s, (r : ℝ) ^ k ≤ (s : ℝ) ^ (k + 1) := by
  calc ∑ r ∈ range s, (r : ℝ) ^ k ≤ ∑ _r ∈ range s, (s : ℝ) ^ k := by
        gcongr with r hr; exact_mod_cast (mem_range.1 hr).le
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end MockTheta.G3
