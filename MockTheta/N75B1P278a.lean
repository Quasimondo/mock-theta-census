module

public import MockTheta.N69FP275
import Mathlib.Tactic

/-!
# v221 Lemma P278 (a): `E⁺(Y; σ) ≤ 0.02`

The method of `MockTheta/N69FP275A.lean` (Lemma P275 (a) of v220) with a sharper window, in place
of the cell certificate of the text. With `Φ(T) = (|σ|/2)E⁺(2T/|σ|; σ)` and
`Φ′(t) = g(t) = −¼log(4sinh²(t/|σ|) + 4cos²t)`, the bound of `N69FP275A.lean`,
`E⁺ ≤ (2/|σ|)·max(0, V/4 − π/(2(|σ| + 1)))`, is `≤ 0.02` for `|σ| ≤ 8` and `|σ| ≥ 17`.

For `8 ≤ |σ| ≤ 17` the window around `t = π/2 + kπ` has the half width `X = 1/4`, and in it
`4sinh²(t/|σ|) + 4cos²t ≥ 4a² + 4b²x²` (`x = t − π/2 − kπ`, `a ≤ (π/2 − X)/|σ|`, `b = 95/96` from
`sin x ≥ x − x³/6`); the integral of `−¼log(4a² + 4b²x²)` is elementary (`n75_b1_F`, with an
`arctan`). So `Φ ≤ max(0, V/4 − ½Cl₂(1/2) + 2F(1/4))` (`n75_b1_Phi_le`); the right side is
bounded with `arctan w ≤ w − w³/3 + w⁵/5`, `log(1 + r) ≥ 2r/(2 + r)` on nine intervals
`[n, n + 1]` of `|σ|` with `a = 1.3207/(n + 1)`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.N69

/-! ### The antiderivative in the window -/

/-- `F(x) = −¼[x·log(4a² + 4b²x²) − 2x + (2a/b)·arctan(bx/a)]`, `b = 95/96`. -/
def n75_b1_F (a x : ℝ) : ℝ :=
  -(x * Real.log (4 * a ^ 2 + 4 * (95 / 96) ^ 2 * x ^ 2) - 2 * x +
    2 * a / (95 / 96) * Real.arctan (95 / 96 * x / a)) / 4

lemma n75_b1_hasDerivAt_F {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (n75_b1_F a) (-Real.log (4 * a ^ 2 + 4 * (95 / 96) ^ 2 * x ^ 2) / 4) x := by
  have hp : 0 < 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * y ^ 2)
      (4 * (95 / 96) ^ 2 * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (4 * (95 / 96 : ℝ) ^ 2)).const_add (4 * a ^ 2)
    convert this using 1; push_cast; ring
  have h2 := (hasDerivAt_id' x).mul (h1.log hp.ne')
  have h3 : HasDerivAt (fun y : ℝ ↦ 95 / 96 * y / a) (95 / 96 / a) x := by
    have := ((hasDerivAt_id' x).const_mul (95 / 96 : ℝ)).div_const a
    convert this using 1; ring
  have h4 := (h3.arctan).const_mul (2 * a / (95 / 96))
  have h5 := ((h2.sub ((hasDerivAt_id' x).const_mul 2)).add h4).neg.div_const 4
  refine h5.congr_deriv ?_
  field_simp
  ring

lemma n75_b1_F_neg (a x : ℝ) : n75_b1_F a (-x) = -n75_b1_F a x := by
  unfold n75_b1_F
  rw [neg_sq, show 95 / 96 * -x / a = -(95 / 96 * x / a) by ring, Real.arctan_neg]
  ring

/-- `F` increases on `[−¼, ¼]` when `4a² + 4b²/16 ≤ 1`. -/
lemma n75_b1_F_mono {a : ℝ} (ha : 0 < a) (ha1 : 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (1 / 4) ^ 2 ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) : n75_b1_F a x ≤ n75_b1_F a (1 / 4) := by
  have hm : MonotoneOn (n75_b1_F a) (Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ ↦ (n75_b1_hasDerivAt_F ha y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (n75_b1_hasDerivAt_F ha y).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro y hy
    rw [(n75_b1_hasDerivAt_F ha y).deriv]
    have hy2 : y ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith [hy.1, hy.2]
    have : Real.log (4 * a ^ 2 + 4 * (95 / 96) ^ 2 * y ^ 2) ≤ 0 :=
      Real.log_nonpos (by positivity) (by nlinarith)
    linarith
  exact hm hx ⟨by norm_num, le_rfl⟩ hx.2

/-! ### The pieces of a period -/

/-- `sin x ≥ (95/96)·x` for `0 ≤ x ≤ 1/4`. -/
lemma n75_b1_sin_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) : 95 / 96 * x ≤ Real.sin x := by
  have := Real.sin_ge_sub_cube h0
  nlinarith [mul_nonneg h0 (mul_nonneg h0 h0)]

/-- In the window: `g(s + kπ) ≤ −¼log(4a² + 4b²(s − π/2)²)`. -/
lemma n75_b1_g_window {σ a : ℝ} (hσ : σ ≠ 0) (ha : 0 < a) (haσ : a * |σ| ≤ π / 2 - 1 / 4)
    (k : ℕ) {s : ℝ} (hs : s ∈ Icc (π / 2 - 1 / 4) (π / 2 + 1 / 4)) :
    n69_f_g σ (s + k * π) ≤ -Real.log (4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (s - π / 2) ^ 2) / 4 := by
  have hσ0 : 0 < |σ| := abs_pos.2 hσ
  have hk : (0 : ℝ) ≤ k * π := by positivity
  have h1 : a ≤ Real.sinh ((s + k * π) / |σ|) := by
    have e1 : a ≤ (s + k * π) / |σ| := by
      rw [le_div_iff₀ hσ0]; linarith [hs.1]
    exact e1.trans (Real.self_le_sinh_iff.2
      (div_nonneg (by linarith [hs.1, Real.pi_gt_three]) (abs_nonneg _)))
  have h1' : a ^ 2 ≤ Real.sinh ((s + k * π) / |σ|) ^ 2 := pow_le_pow_left₀ ha.le h1 2
  have h2 : (95 / 96) ^ 2 * (s - π / 2) ^ 2 ≤ Real.cos (s + k * π) ^ 2 := by
    rw [← sq_abs (Real.cos (s + k * π)), n69_f_abs_cos_add, sq_abs]
    have e : Real.cos s = -Real.sin (s - π / 2) := by
      rw [show s = (s - π / 2) + π / 2 by ring, Real.cos_add_pi_div_two]; ring_nf
    rw [e, neg_sq]
    rcases le_total 0 (s - π / 2) with h | h
    · have := n75_b1_sin_ge h (by linarith [hs.2])
      nlinarith [mul_nonneg h h]
    · have := n75_b1_sin_ge (x := -(s - π / 2)) (by linarith) (by linarith [hs.1])
      rw [Real.sin_neg] at this
      nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 h)]
  unfold n69_f_g
  have hl := Real.log_le_log (by positivity : 0 < 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (s - π / 2) ^ 2)
    (by nlinarith : 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (s - π / 2) ^ 2 ≤
      4 * Real.sinh ((s + k * π) / |σ|) ^ 2 + 4 * Real.cos (s + k * π) ^ 2)
  linarith

/-- First part of a period: `Φ(s + kπ) − ¼Cl₂(2s + π)` decreases on `[0, π/2 − ¼]`. -/
lemma n75_b1_piece1 {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    ∀ s ∈ Icc 0 (π / 2 - 1 / 4),
      n69_f_Phi σ (s + k * π) - Cl2 (2 * s + π) / 4 ≤
        n69_f_Phi σ (0 + k * π) - Cl2 (2 * 0 + π) / 4 := by
  have hk : (0 : ℝ) ≤ k * π := by positivity
  refine n69_f_anti (f' := fun s ↦ n69_f_g σ (s + k * π) -
    (-Real.log (2 * Real.sin ((2 * s + π) / 2)) * 2) / 4) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ ((continuous_Cl2.comp (by fun_prop)).continuousOn.div_const _)
    intro x hx
    exact ((n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const _)).continuousAt.continuousWithinAt
  · intro x hx
    have h1 : 0 < 2 * x + π := by linarith [hx.1, Real.pi_pos]
    have h2 : 2 * x + π < 2 * π := by linarith [hx.2]
    have hP := (n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const (k * π))
    have hC := (hasDerivAt_Cl2 h1 h2).comp x (((hasDerivAt_id' x).const_mul 2).add_const π)
    exact (hP.sub (hC.div_const 4)).congr_deriv (by ring)
  · intro x hx
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have hcs : Real.sin ((2 * x + π) / 2) = Real.cos x := by
      rw [show (2 * x + π) / 2 = x + π / 2 by ring, Real.sin_add_pi_div_two]
    have hg := n69_f_g_le_cos σ (t := x + k * π)
      (by rw [← abs_ne_zero, n69_f_abs_cos_add, abs_of_pos hc]; exact hc.ne')
    rw [n69_f_abs_cos_add, abs_of_pos hc] at hg
    rw [hcs]
    linarith

/-- The window: `Φ(s + kπ) − F(s − π/2)` decreases on `[π/2 − ¼, π/2 + ¼]`. -/
lemma n75_b1_piece2 {σ a : ℝ} (hσ : σ ≠ 0) (ha : 0 < a) (haσ : a * |σ| ≤ π / 2 - 1 / 4)
    (k : ℕ) :
    ∀ s ∈ Icc (π / 2 - 1 / 4) (π / 2 + 1 / 4),
      n69_f_Phi σ (s + k * π) - n75_b1_F a (s - π / 2) ≤
        n69_f_Phi σ ((π / 2 - 1 / 4) + k * π) - n75_b1_F a ((π / 2 - 1 / 4) - π / 2) := by
  have hk : (0 : ℝ) ≤ k * π := by positivity
  have hp := Real.pi_gt_three
  refine n69_f_anti (f' := fun s ↦ n69_f_g σ (s + k * π) -
    -Real.log (4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (s - π / 2) ^ 2) / 4) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ fun x _ ↦
      ((n75_b1_hasDerivAt_F ha _).continuousAt.comp
        (continuous_sub_right _).continuousAt).continuousWithinAt
    intro x hx
    exact ((n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const _)).continuousAt.continuousWithinAt
  · intro x hx
    have hP := (n69_f_hasDerivAt_Phi hσ (by linarith [hx.1])).comp x
      ((hasDerivAt_id' x).add_const (k * π))
    have hF := (n75_b1_hasDerivAt_F ha (x - π / 2)).comp x ((hasDerivAt_id' x).sub_const (π / 2))
    exact (hP.sub hF).congr_deriv (by simp)
  · intro x hx
    have := n75_b1_g_window hσ ha haσ k (s := x) ⟨hx.1.le, hx.2.le⟩
    linarith

/-- Last part of a period: `Φ(s + kπ) − ¼Cl₂(2s − π)` decreases on `[π/2 + ¼, π]`. -/
lemma n75_b1_piece3 {σ : ℝ} (hσ : σ ≠ 0) (k : ℕ) :
    ∀ s ∈ Icc (π / 2 + 1 / 4) π,
      n69_f_Phi σ (s + k * π) - Cl2 (2 * s - π) / 4 ≤
        n69_f_Phi σ ((π / 2 + 1 / 4) + k * π) - Cl2 (2 * (π / 2 + 1 / 4) - π) / 4 := by
  have hk : (0 : ℝ) ≤ k * π := by positivity
  refine n69_f_anti (f' := fun s ↦ n69_f_g σ (s + k * π) -
    (-Real.log (2 * Real.sin ((2 * s - π) / 2)) * 2) / 4) ?_ ?_ ?_
  · refine ContinuousOn.sub ?_ ((continuous_Cl2.comp (by fun_prop)).continuousOn.div_const _)
    intro x hx
    exact ((n69_f_hasDerivAt_Phi hσ (by linarith [hx.1, Real.pi_pos])).comp x
      ((hasDerivAt_id' x).add_const _)).continuousAt.continuousWithinAt
  · intro x hx
    have h1 : 0 < 2 * x - π := by linarith [hx.1]
    have h2 : 2 * x - π < 2 * π := by linarith [hx.2, Real.pi_pos]
    have hP := (n69_f_hasDerivAt_Phi hσ (by linarith [hx.1, Real.pi_pos])).comp x
      ((hasDerivAt_id' x).add_const (k * π))
    have hC := (hasDerivAt_Cl2 h1 h2).comp x (((hasDerivAt_id' x).const_mul 2).sub_const π)
    exact (hP.sub (hC.div_const 4)).congr_deriv (by ring)
  · intro x hx
    have hc : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
    have hcs : Real.sin ((2 * x - π) / 2) = |Real.cos x| := by
      rw [show (2 * x - π) / 2 = x - π / 2 by ring, Real.sin_sub_pi_div_two, abs_of_neg hc]
    have hg := n69_f_g_le_cos σ (t := x + k * π)
      (by rw [← abs_ne_zero, n69_f_abs_cos_add, abs_of_neg hc]; linarith)
    rw [n69_f_abs_cos_add] at hg
    rw [hcs]
    linarith

/-- One period, with the window of half width `¼`. -/
lemma n75_b1_period {σ a : ℝ} (hσ : σ ≠ 0) (ha : 0 < a) (haσ : a * |σ| ≤ π / 2 - 1 / 4)
    (ha1 : 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (1 / 4) ^ 2 ≤ 1)
    (hW0 : 2 * n75_b1_F a (1 / 4) ≤ Cl2 (1 / 2) / 2) (k : ℕ) :
    (∀ s ∈ Icc 0 π, n69_f_Phi σ (s + k * π) - n69_f_Phi σ (k * π) ≤
      max 0 (Cl2 (π / 3) / 4 - Cl2 (1 / 2) / 2 + 2 * n75_b1_F a (1 / 4))) ∧
    n69_f_Phi σ (π + k * π) - n69_f_Phi σ (k * π) ≤ 0 := by
  have hp := Real.pi_gt_three
  set W := 2 * n75_b1_F a (1 / 4) with hW
  have P1 := n75_b1_piece1 hσ k
  have P2 := n75_b1_piece2 hσ ha haσ k
  have P3 := n75_b1_piece3 hσ k
  have hz : (0 : ℝ) + k * π = k * π := by ring
  have hC0 : Cl2 (2 * 0 + π) = 0 := by simp [Cl2_pi]
  have hFm : n75_b1_F a ((π / 2 - 1 / 4) - π / 2) = -n75_b1_F a (1 / 4) := by
    rw [show (π / 2 - 1 / 4) - π / 2 = -(1 / 4) by ring, n75_b1_F_neg]
  have hA : n69_f_Phi σ ((π / 2 - 1 / 4) + k * π) - n69_f_Phi σ (k * π) ≤ -Cl2 (1 / 2) / 4 := by
    have := P1 (π / 2 - 1 / 4) ⟨by linarith, le_refl _⟩
    rw [show 2 * (π / 2 - 1 / 4) + π = 2 * π - 1 / 2 by ring, n69_f_Cl2_refl, hC0, hz] at this
    linarith
  have hwin : ∀ s ∈ Icc (π / 2 - 1 / 4) (π / 2 + 1 / 4),
      n69_f_Phi σ (s + k * π) - n69_f_Phi σ (k * π) ≤ -Cl2 (1 / 2) / 4 + W := by
    intro s hs
    have h1 := P2 s hs
    have h2 := n75_b1_F_mono ha ha1 (x := s - π / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hFm] at h1
    simp only [hW]; linarith
  have hB : n69_f_Phi σ ((π / 2 + 1 / 4) + k * π) - n69_f_Phi σ (k * π) ≤
      -Cl2 (1 / 2) / 4 + W := hwin _ ⟨by linarith, le_refl _⟩
  have hC12 : 0 ≤ Cl2 (1 / 2) := (Cl2_Icc (by norm_num) (by linarith)).1
  have hC3 : Cl2 (1 / 2) ≤ Cl2 (π / 3) := n69_f_Cl2_le _
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rcases le_or_gt s (π / 2 - 1 / 4) with h1 | h1
    · have := P1 s ⟨hs.1, h1⟩
      rw [hC0, hz] at this
      have := n69_f_Cl2_nonpos (x := 2 * s + π) (by linarith [hs.1]) (by linarith)
      exact le_max_of_le_left (by linarith)
    rcases le_or_gt s (π / 2 + 1 / 4) with h2 | h2
    · have := hwin s ⟨h1.le, h2⟩
      exact le_max_of_le_right (by linarith)
    · have := P3 s ⟨h2.le, hs.2⟩
      rw [show 2 * (π / 2 + 1 / 4) - π = 1 / 2 by ring] at this
      have := n69_f_Cl2_le (2 * s - π)
      exact le_max_of_le_right (by linarith)
  · have := P3 π ⟨by linarith, le_refl _⟩
    rw [show 2 * (π / 2 + 1 / 4) - π = 1 / 2 by ring, show 2 * π - π = π by ring, Cl2_pi] at this
    linarith

lemma n75_b1_Phi_le {σ a : ℝ} (hσ : σ ≠ 0) (ha : 0 < a) (haσ : a * |σ| ≤ π / 2 - 1 / 4)
    (ha1 : 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (1 / 4) ^ 2 ≤ 1)
    (hW0 : 2 * n75_b1_F a (1 / 4) ≤ Cl2 (1 / 2) / 2) {T : ℝ} (hT : 0 ≤ T) :
    n69_f_Phi σ T ≤ max 0 (Cl2 (π / 3) / 4 - Cl2 (1 / 2) / 2 + 2 * n75_b1_F a (1 / 4)) := by
  have hp := Real.pi_pos
  have hmul : ∀ k : ℕ, n69_f_Phi σ (k * π) ≤ 0 := by
    intro k
    induction k with
    | zero => simp [n69_f_Phi_zero]
    | succ k ih =>
      have h := (n75_b1_period hσ ha haσ ha1 hW0 k).2
      have e : ((k + 1 : ℕ) : ℝ) * π = π + k * π := by push_cast; ring
      rw [e]; linarith
  set k := ⌊T / π⌋₊
  have h1 : (k : ℝ) * π ≤ T := by
    have := Nat.floor_le (div_nonneg hT hp.le)
    rwa [le_div_iff₀ hp] at this
  have h2 : T < (k + 1) * π := by
    have := Nat.lt_floor_add_one (T / π)
    rwa [div_lt_iff₀ hp] at this
  have hs := (n75_b1_period hσ ha haσ ha1 hW0 k).1 (T - k * π) ⟨by linarith, by linarith⟩
  rw [sub_add_cancel] at hs
  linarith [hmul k]

/-! ### Numbers -/

lemma n75_b1_arctan_le {w : ℝ} (hw : 0 ≤ w) : Real.arctan w ≤ w - w ^ 3 / 3 + w ^ 5 / 5 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x ↦ x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x)
      (1 - x ^ 2 + x ^ 4 - 1 / (1 + x ^ 2)) x := by
    intro x
    have := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 5 x).div_const 5)).sub (Real.hasDerivAt_arctan x)
    convert this using 1; push_cast; ring
  have hm : MonotoneOn (fun x ↦ x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    rw [(hd x).deriv]
    have h1 : 0 < 1 + x ^ 2 := by positivity
    have e : 1 - x ^ 2 + x ^ 4 - 1 / (1 + x ^ 2) = x ^ 6 / (1 + x ^ 2) := by
      field_simp; ring
    rw [e]; positivity
  have := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hw hw
  simp at this
  linarith

/-- `2F(a, ¼) ≤ ¼(log 2 + 1/95) − ¼·r/(2 + r) + ¼ − (a/b)(π/2 − w + w³/3 − w⁵/5)`,
`r = (a/(b/4))²`, `w = a/(b/4)`. -/
lemma n75_b1_F_le {a : ℝ} (ha : 0 < a) :
    2 * n75_b1_F a (1 / 4) ≤ (1 / 4) * (Real.log 2 + 1 / 95) -
      (1 / 4) * ((a / (95 / 96 / 4)) ^ 2 / (2 + (a / (95 / 96 / 4)) ^ 2)) + 1 / 4 -
      a / (95 / 96) * (π / 2 - a / (95 / 96 / 4) + (a / (95 / 96 / 4)) ^ 3 / 3 -
        (a / (95 / 96 / 4)) ^ 5 / 5) := by
  set w := a / (95 / 96 / 4) with hwdef
  have hw : 0 < w := by positivity
  have hlog : Real.log (4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (1 / 4) ^ 2) ≥
      -(Real.log 2 + 1 / 95) * 2 + 2 * w ^ 2 / (2 + w ^ 2) := by
    have e : 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (1 / 4) ^ 2 = (95 / 192) ^ 2 * (1 + w ^ 2) := by
      simp only [hwdef]; field_simp; ring
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log (95 / 192) ≥ -(Real.log 2 + 1 / 95) := by
      rw [show (95 / 192 : ℝ) = (95 / 96) / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 95 / 96 by norm_num)
      norm_num at this ⊢; linarith
    have h2 := n69_f_log_ge (u := 1 + w ^ 2) (by nlinarith)
    have e2 : 2 * (1 + w ^ 2 - 1) / (1 + w ^ 2 + 1) = 2 * w ^ 2 / (2 + w ^ 2) := by ring_nf
    push_cast; linarith
  have harc : Real.arctan (95 / 96 * (1 / 4) / a) ≥ π / 2 - (w - w ^ 3 / 3 + w ^ 5 / 5) := by
    have hz : 95 / 96 * (1 / 4) / a = w⁻¹ := by simp only [hwdef]; field_simp
    rw [hz, Real.arctan_inv_of_pos hw]
    linarith [n75_b1_arctan_le hw.le]
  unfold n75_b1_F
  have hab : 0 < 2 * a / (95 / 96) := by positivity
  have h3 := mul_le_mul_of_nonneg_left harc hab.le
  have e3 : 2 * w ^ 2 / (2 + w ^ 2) = 2 * (w ^ 2 / (2 + w ^ 2)) := by ring
  rw [e3] at hlog
  nlinarith

/-- **Lemma P278 (a)**, for every real `σ`: `E⁺(Y; σ) ≤ 0.02` for `Y ≥ 0`. -/
theorem n75_b1_Ep_le {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) : n69_f_Ep Y σ ≤ 0.02 := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · linarith [n69_f_Ep_zero_le hY]
  have ha : 0 < |σ| := abs_pos.2 hσ
  have e : n69_f_Phi σ (Y * |σ| / 2) = |σ| / 2 * n69_f_Ep Y σ := by
    rw [n69_f_Phi, n69_f_Ep_eq hY, show 2 * (Y * |σ| / 2) / |σ| = Y by field_simp]
  suffices hM : n69_f_Phi σ (Y * |σ| / 2) ≤ 0.01 * |σ| by
    rw [e] at hM
    have : |σ| / 2 * n69_f_Ep Y σ ≤ |σ| / 2 * 0.02 := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hT : 0 ≤ Y * |σ| / 2 := by positivity
  have hC : Cl2 (π / 3) ≤ 1.01496 := V210.Vcl_eq ▸ V210.Vcl_le'
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  by_cases hout : |σ| ≤ 8 ∨ 17 ≤ |σ|
  · refine (n69_f_Phi_le hσ hT).trans (max_le (by positivity) ?_)
    rw [n69_f_del, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ |σ| + 1)
    rcases hout with h | h
    · nlinarith [sq_nonneg (|σ| - 8)]
    · nlinarith [sq_nonneg (|σ| - 17)]
  push Not at hout
  -- the middle: `n ≤ |σ| ≤ n + 1`, `n = 8, …, 16`
  have hCl : 0.84657 / 2 ≤ Cl2 (1 / 2) / 2 := by
    have := n69_f_Cl2_ge (x := 1 / 2) (by norm_num) (by linarith)
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one] at this
    have := Real.log_two_gt_d9
    linarith
  have hl2 := Real.log_two_lt_d9
  have key : ∀ n : ℕ, (n : ℝ) ≤ |σ| → |σ| ≤ n + 1 → 8 ≤ n → n ≤ 16 →
      n69_f_Phi σ (Y * |σ| / 2) ≤ 0.01 * |σ| := by
    intro n h1 h2 h8 h16
    set a : ℝ := 1.3207 / (n + 1) with hadef
    have hn : (9 : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : 9 ≤ n + 1)
    have ha0 : 0 < a := by positivity
    have haσ : a * |σ| ≤ π / 2 - 1 / 4 := by
      rw [hadef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have ha9 : a ≤ 1.3207 / 9 := by
      rw [hadef]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
    have ha1 : 4 * a ^ 2 + 4 * (95 / 96) ^ 2 * (1 / 4) ^ 2 ≤ 1 := by nlinarith
    have hF := n75_b1_F_le ha0
    have hnum : (1 / 4) * (0.6931471808 + 1 / 95) -
        (1 / 4) * ((a / (95 / 96 / 4)) ^ 2 / (2 + (a / (95 / 96 / 4)) ^ 2)) + 1 / 4 -
        a / (95 / 96) * (3.141592 / 2 - a / (95 / 96 / 4) + (a / (95 / 96 / 4)) ^ 3 / 3 -
          (a / (95 / 96 / 4)) ^ 5 / 5) ≤ 0.01 * n + 0.84657 / 2 - 0.25374 := by
      interval_cases n <;> simp only [hadef] <;> norm_num
    have hpos : 0 ≤ a / (95 / 96) := by positivity
    have hW : 2 * n75_b1_F a (1 / 4) ≤ 0.01 * n + 0.84657 / 2 - 0.25374 := by
      have := mul_le_mul_of_nonneg_left (show 3.141592 / 2 ≤ π / 2 by linarith) hpos
      nlinarith
    have hW0 : 2 * n75_b1_F a (1 / 4) ≤ Cl2 (1 / 2) / 2 := by
      have : (n : ℝ) ≤ 16 := by exact_mod_cast h16
      linarith
    refine (n75_b1_Phi_le hσ ha0 haσ ha1 hW0 hT).trans (max_le (by positivity) ?_)
    linarith
  obtain ⟨h8, h17⟩ := hout
  set n := ⌊|σ|⌋₊
  have hn1 : (n : ℝ) ≤ |σ| := Nat.floor_le ha.le
  have hn2 : |σ| < n + 1 := Nat.lt_floor_add_one _
  have hn8 : 8 ≤ n := Nat.le_floor (by exact_mod_cast h8.le)
  have hn16 : n ≤ 16 := by
    have : (n : ℝ) < 17 := lt_of_le_of_lt hn1 h17
    exact_mod_cast (show n < 17 by exact_mod_cast this) |> Nat.lt_succ_iff.1
  exact key n hn1 hn2.le hn8 hn16

/-- **Lemma P278 (a)** of v221: `E⁺(Y; σ) ≤ 0.02` for all `Y ≥ 0` and `|σ| ≤ 70`.

Scope: `E⁺(Y; σ)` by the first form of v220 (`N69.n69_f_Ep`, series `V210.Li2`); the bound holds
for every real `σ` (`n75_b1_Ep_le`). Instead of the cell certificate of the text the proof is the
analytic one of `MockTheta/N69FP275A.lean` for `|σ| ≤ 8` and `|σ| ≥ 17`, and for `8 ≤ |σ| ≤ 17`
the same with a sharper window around `π/2` (elementary antiderivative, nine intervals of `|σ|`
checked by `norm_num`). Nothing of the statement is left out.
[formalises: v221 Lemma P278 (a)] -/
theorem n75_b1_P278a {Y σ : ℝ} (hY : 0 ≤ Y) (_hσ : |σ| ≤ 70) : n69_f_Ep Y σ ≤ 0.02 :=
  n75_b1_Ep_le hY σ

end MockTheta.N75
