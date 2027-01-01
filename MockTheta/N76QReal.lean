module

public import MockTheta.N76QBall
public import MockTheta.MinusMorseY
import Mathlib.Tactic

/-!
# v229 Lemma P296: the real points of `G′` and the branches of the two lifts

* `n76_q_real`: for real `x ∈ [−1.54, 0.75]`, `x ≠ x₀`: `Im(e^{−iψ₀}f(x)) < 0`, so `f(x)` is not
  a positive multiple of `ω` (fact (i) of v225: `0 < arg f(x) < 51° < ψ₀`). Near `x₀`
  (`|x − x₀| ≤ 0.7`, `n76_q_near`) from `f(x₀ + h) = h²·f″(x₀)·w(h)/2` with `|w(h) − 1| ≤ 0.2283`
  (`V211.norm_two_Qf_sub`); on the rest from a chain of real intervals in ball arithmetic.
* `n76_q_lift_im`: the lift `y ↦ u(yε)` lies in `Im u > 0` for `0 < y ≤ r₀` and in `Im u < 0` for
  `−r₀ ≤ y < 0`: it is not real off `y = 0` (a real point would have `f = y²ω/2`), it leaves
  `x₀` in the direction `c⁻¹ε = (2/√3)^{1/2}e^{i(ψ₀/2 − π/12)}`, and the intermediate value
  theorem does the rest.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 QSeries.Ball
  QSeries.Ball.CBall

/-! ### Chains of intervals -/

/-- A chain of intervals `[a, b₁], [b₁, b₂], …` (scaled by `D`), each with its data. -/
def n76_q_chain {α : Type} (ok : ℤ → ℤ → α → Bool) : ℤ → List (ℤ × α) → Bool
  | _, [] => true
  | a, (b, d) :: t => decide (a ≤ b) && ok a b d && n76_q_chain ok b t

/-- The right end of a chain. -/
def n76_q_last {α : Type} : ℤ → List (ℤ × α) → ℤ
  | a, [] => a
  | _, (b, _) :: t => n76_q_last b t

lemma n76_q_chain_sound {α : Type} {ok : ℤ → ℤ → α → Bool} {P : ℝ → Prop} {D : ℤ}
    (hok : ∀ a b d, ok a b d = true → ∀ x : ℝ, (a : ℝ) / D ≤ x → x ≤ (b : ℝ) / D → P x) :
    ∀ (L : List (ℤ × α)) (a b : ℤ) (d : α), n76_q_chain ok a ((b, d) :: L) = true →
    ∀ x : ℝ, (a : ℝ) / D ≤ x → x ≤ (n76_q_last a ((b, d) :: L) : ℝ) / D → P x
  | [], a, b, d, h, x, h1, h2 => by
    simp only [n76_q_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact hok a b d h.1.2 x h1 (by simpa [n76_q_last] using h2)
  | (c, e) :: t, a, b, d, h, x, h1, h2 => by
    simp only [n76_q_chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hbox⟩, hc, ht⟩ := h
    rcases le_or_gt x ((b : ℝ) / D) with hx | hx
    · exact hok a b d hbox x h1 hx
    · refine n76_q_chain_sound hok t b c e ?_ x hx.le (by simpa [n76_q_last] using h2)
      simp only [n76_q_chain, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc, ht⟩

lemma n76_q_chain_sound' {α : Type} {ok : ℤ → ℤ → α → Bool} {P : ℝ → Prop} {D : ℤ}
    (hok : ∀ a b d, ok a b d = true → ∀ x : ℝ, (a : ℝ) / D ≤ x → x ≤ (b : ℝ) / D → P x)
    {L : List (ℤ × α)} (hL : L ≠ []) {a : ℤ} (h : n76_q_chain ok a L = true) {x : ℝ}
    (h1 : (a : ℝ) / D ≤ x) (h2 : x ≤ (n76_q_last a L : ℝ) / D) : P x := by
  match L, hL with
  | (b, d) :: t, _ => exact n76_q_chain_sound hok t a b d h x h1 h2

/-! ### The real axis away from `x₀` -/

/-- `Im(e^{−iψ₀}f) < 0` on the real interval `[A/D, B/D]` (`N` terms of the series). -/
def n76_q_realOK (D : ℤ) (A B : ℤ) (N : ℕ) : Bool :=
  match n76_q_fcB (n52_cb_ivB A B D) 0 N with
  | some F => decide ((mulH n76_q_omcB F).im + (mulH n76_q_omcB F).rad < 0)
  | none => false

lemma n76_q_realOK_sound {D : ℤ} (hD : 0 < D) {A B : ℤ} {N : ℕ}
    (h : n76_q_realOK D A B N = true) (x : ℝ) (h1 : (A : ℝ) / D ≤ x) (h2 : x ≤ (B : ℝ) / D) :
    (cexp (-((n76_nl_psi : ℂ) * I)) * n76_o_fc x).im < 0 := by
  unfold n76_q_realOK at h
  split at h
  · next F hF =>
    have hm := mem_mulH n76_q_mem_omc (n76_q_mem_fcB (n52_cb_mem_ivB hD h1 h2) hF)
    have hi := n76_q_im_le hm
    simp only [decide_eq_true_eq] at h
    have hS := S_pos
    have : (((mulH n76_q_omcB F).im + (mulH n76_q_omcB F).rad : ℤ) : ℝ) < 0 := by
      exact_mod_cast h
    exact hi.trans_lt (div_neg_of_neg_of_pos this hS)
  · cases h

/-- The scale `2²⁰` of the real intervals. -/
def n76_q_DR : ℤ := 1048576

/-- The intervals of `[−1.54, −1.2235]`. -/
def n76_q_LR1 : List (ℤ × ℕ) := [
    (-1582040, 100), (-1549272, 100), (-1516504, 100), (-1483736, 100), (-1450968, 100),
    (-1418200, 100), (-1385432, 100), (-1352664, 100), (-1319896, 100), (-1301414, 100),
    (-1282932, 100)]

/-- The intervals of `[0.1764, 0.75]`. -/
def n76_q_LR2 : List (ℤ × ℕ) := [
    (201352, 100), (217736, 100), (234120, 100), (250504, 100), (266888, 100), (283272, 100),
    (299656, 100), (316040, 100), (332424, 100), (348808, 100), (365192, 100), (381576, 100),
    (397960, 100), (414344, 100), (430728, 100), (447112, 100), (463496, 100), (479880, 100),
    (496264, 100), (512648, 100), (529032, 100), (545416, 100), (561800, 100), (578184, 100),
    (594568, 100), (610952, 100), (627336, 100), (643720, 100), (660104, 100), (676488, 100),
    (692872, 100), (709256, 100), (725640, 100), (742024, 100), (758408, 100), (772420, 100),
    (786432, 100)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_q_certR1 : n76_q_chain (n76_q_realOK n76_q_DR) (-1614808) n76_q_LR1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_q_certR2 : n76_q_chain (n76_q_realOK n76_q_DR) 184968 n76_q_LR2 = true := by
  decide +kernel

lemma n76_q_lastR1 : n76_q_last (-1614808) n76_q_LR1 = -1282932 := by decide +kernel

lemma n76_q_lastR2 : n76_q_last 184968 n76_q_LR2 = 786432 := by decide +kernel

/-- `Im(e^{−iψ₀}f(x)) < 0` for real `x` in `[−1.54, −1.2235]` and `[0.1764, 0.75]`. -/
lemma n76_q_far {x : ℝ} (h : (-1.54 ≤ x ∧ x ≤ -1.2235) ∨ (0.1764 ≤ x ∧ x ≤ 0.75)) :
    (cexp (-((n76_nl_psi : ℂ) * I)) * n76_o_fc x).im < 0 := by
  have hD : (0 : ℤ) < n76_q_DR := by norm_num [n76_q_DR]
  have hDr : ((n76_q_DR : ℤ) : ℝ) = 1048576 := by norm_num [n76_q_DR]
  have sound := fun {A B : ℤ} {N : ℕ} (hh : n76_q_realOK n76_q_DR A B N = true) ↦
    n76_q_realOK_sound hD hh
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc := n76_q_chain_sound' (P := fun x ↦ (cexp (-((n76_nl_psi : ℂ) * I)) *
      n76_o_fc x).im < 0) (fun a b d hh ↦ sound hh) (L := n76_q_LR1) (by simp [n76_q_LR1])
      n76_q_certR1 (x := x)
    rw [n76_q_lastR1, hDr] at hc
    exact hc (by push_cast; linarith) (by push_cast; linarith)
  · have hc := n76_q_chain_sound' (P := fun x ↦ (cexp (-((n76_nl_psi : ℂ) * I)) *
      n76_o_fc x).im < 0) (fun a b d hh ↦ sound hh) (L := n76_q_LR2) (by simp [n76_q_LR2])
      n76_q_certR2 (x := x)
    rw [n76_q_lastR2, hDr] at hc
    exact hc (by push_cast; linarith) (by push_cast; linarith)

/-! ### The real axis near `x₀` -/

lemma n76_q_sqrt3 : (1.732 : ℝ) ≤ √3 ∧ √3 ≤ 1.7321 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

lemma n76_q_cs_bounds : 0.3713 ≤ Real.cos n76_nl_psi ∧ Real.cos n76_nl_psi ≤ 0.3714 ∧
    0.9284 ≤ Real.sin n76_nl_psi ∧ Real.sin n76_nl_psi ≤ 0.9285 := by
  rw [n76_q_cos_psi, n76_q_sin_psi]
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩,
    Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- Near `x₀`: `Im(e^{−iψ₀}f(x)) < 0` for real `0 < |x − x₀| ≤ 0.7`. -/
lemma n76_q_near {x : ℝ} (hx : |x + π / 6| ≤ 0.7) (hne : x + π / 6 ≠ 0) :
    (cexp (-((n76_nl_psi : ℂ) * I)) * n71_fi x).im < 0 := by
  set h : ℝ := x + π / 6
  have hx0 : (x : ℂ) = n71_b_x0 + (h : ℂ) := by
    simp only [n71_b_x0, h]; push_cast; ring
  have hn : ‖(h : ℂ)‖ ≤ 0.7 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hF0 : V211.F2 0 ≠ 0 := by rw [← V211.cc_sq]; exact pow_ne_zero 2 V211.cc_ne
  have hw := V211.norm_two_Qf_sub hn
  set w := 2 * V211.Qf (h : ℂ) / V211.F2 0
  have hfi : n71_fi x = ((h ^ 2 / 2 : ℝ) : ℂ) * (V211.F2 0 * w) := by
    rw [hx0, n71_b_fi_x0, V211.psiF_eq]
    simp only [w]; field_simp; push_cast; ring
  set a := cexp (-((n76_nl_psi : ℂ) * I)) * V211.F2 0
  have ea : cexp (-((n76_nl_psi : ℂ) * I)) * n71_fi x = ((h ^ 2 / 2 : ℝ) : ℂ) * (a * w) := by
    rw [hfi]; simp only [a]; ring
  have hpos : 0 < h ^ 2 / 2 := by positivity
  rw [ea, im_ofReal_mul]
  refine mul_neg_of_pos_of_neg hpos ?_
  -- `Im(a·w) = Im a + Im(a(w − 1)) < 0`
  have e2 : a * w = a + a * (w - 1) := by ring
  have hem : cexp (-((n76_nl_psi : ℂ) * I)) =
      (Real.cos n76_nl_psi : ℂ) - (Real.sin n76_nl_psi : ℂ) * I := by
    rw [show -((n76_nl_psi : ℂ) * I) = ((-n76_nl_psi : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  have hima : a.im = (√3 * Real.cos n76_nl_psi - 3 * Real.sin n76_nl_psi) / 4 := by
    simp only [a]; rw [hem, V211.F2_zero]
    simp [Complex.mul_im, Complex.div_ofNat_im, Complex.div_ofNat_re, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re]
    ring
  have hna : ‖a‖ ≤ 1.2 := by
    simp only [a]
    have hn1 : ‖cexp (-((n76_nl_psi : ℂ) * I))‖ = 1 := by
      rw [show -((n76_nl_psi : ℂ) * I) = ((-n76_nl_psi : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_exp_ofReal_mul_I _
    rw [norm_mul, hn1, one_mul, V211.F2_zero, norm_div, Complex.norm_ofNat]
    have h3 := norm_add_le (3 : ℂ) ((√3 : ℝ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Complex.norm_ofNat] at h3
    obtain ⟨s1, s2⟩ := n76_q_sqrt3
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hb : |(a * (w - 1)).im| ≤ 1.2 * 0.2283 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul hna hw (norm_nonneg _) (by norm_num)
  obtain ⟨s1, s2⟩ := n76_q_sqrt3
  obtain ⟨c1, c2, d1, d2⟩ := n76_q_cs_bounds
  rw [e2, add_im, hima]
  have := (abs_le.1 hb).2
  nlinarith

/-- **Fact (i) of v225** at `ψ₀`: for real `x ∈ [−1.54, 0.75]`, `x ≠ x₀`, `Im(e^{−iψ₀}f(x)) < 0`. -/
theorem n76_q_real {x : ℝ} (h1 : -1.54 ≤ x) (h2 : x ≤ 0.75) (hne : x ≠ -(π / 6)) :
    (cexp (-((n76_nl_psi : ℂ) * I)) * n71_fi x).im < 0 := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  by_cases hn : |x + π / 6| ≤ 0.7
  · exact n76_q_near hn (fun h ↦ hne (by linarith))
  · have hW : (x : ℂ) + π / 2 ∈ n76_W := by
      simp only [n76_W, mem_ofPred_eq, add_re, ofReal_re, div_ofNat_re, abs_lt]
      constructor <;> linarith
    rw [← n76_o_fc_eq hW]
    refine n76_q_far ?_
    rw [abs_le, not_and_or] at hn
    rcases hn with hn | hn
    · left; constructor <;> linarith
    · right; constructor <;> linarith

end MockTheta.N76
