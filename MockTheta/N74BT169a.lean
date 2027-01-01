module

public import MockTheta.N74BT168
public import QSeries.Analytic.ConvexMidpoint
import Mathlib.Tactic

/-!
# v174 Theorem 169, part 1: `k_c`, `v_c` and the maximiser of `H_odd`

`k_c(V) = −cV²/2 + B(V)`, `v_c > 0` with `c·v_c = log(1 + e^{−v_c})` (so `k_c′(v_c) = 0`),
`k_c(v_c) − (c + 1)(V − v_c)²/2 ≤ k_c(V) ≤ k_c(v_c) − c(V − v_c)²/2`, and for the factors
`F₁ = 1/(−q)_m`, `F₂ = (−q)_n`: `H_odd(U, V) = −Q(U, V) − B(U) + B(V)` has the only maximiser
`(0, v_c)` on the quadrant, with a quantitative gap away from `V = v_c`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `k_c(V) = −cV²/2 + B(V)`. -/
def n74_b_kc (c : ℤ) (V : ℝ) : ℝ := -((c : ℝ) * V ^ 2) / 2 + n74_b_B V

lemma n74_b_g_le_log2 {V : ℝ} (hV : 0 ≤ V) : n55c_g 1 V ≤ Real.log 2 := by
  rw [n55c_g_one]
  exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hV)])

lemma n74_b_g_zero : n55c_g 1 0 = Real.log 2 := by rw [n55c_g_one]; norm_num

lemma n74_b_g_cont : Continuous (fun V : ℝ ↦ n55c_g 1 V) := by
  have : (fun V : ℝ ↦ n55c_g 1 V) = fun V ↦ Real.log (1 + Real.exp (-V)) :=
    funext n55c_g_one
  rw [this]
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
    fun V ↦ (by positivity : (0 : ℝ) < 1 + Real.exp (-V)).ne'

lemma n74_b_vc_exists {c : ℤ} (hc : 0 < c) : ∃ V : ℝ, 0 < V ∧ (c : ℝ) * V = n55c_g 1 V := by
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set b := Real.log 2 / c
  have hb : 0 < b := by positivity
  have hcont : ContinuousOn (fun V : ℝ ↦ (c : ℝ) * V - n55c_g 1 V) (Set.Icc 0 b) :=
    ((continuous_const.mul continuous_id).sub n74_b_g_cont).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc ((c : ℝ) * 0 - n55c_g 1 0) ((c : ℝ) * b - n55c_g 1 b) := by
    constructor
    · rw [n74_b_g_zero]; linarith
    · have : (c : ℝ) * b = Real.log 2 := by simp only [b]; field_simp
      rw [this]; linarith [n74_b_g_le_log2 hb.le]
  obtain ⟨V, hV, hV0⟩ := intermediate_value_Icc hb.le hcont h0
  refine ⟨V, lt_of_le_of_ne hV.1 ?_, by simpa [sub_eq_zero] using hV0⟩
  rintro rfl
  simp only [mul_zero, zero_sub, n74_b_g_zero, neg_eq_zero] at hV0
  linarith

/-- `v_c`: the positive zero of `k_c′(V) = −cV + log(1 + e^{−V})`. -/
def n74_b_vc (c : ℤ) : ℝ := by
  classical
  exact if h : ∃ V : ℝ, 0 < V ∧ (c : ℝ) * V = n55c_g 1 V then Classical.choose h else 1

lemma n74_b_vc_spec {c : ℤ} (hc : 0 < c) :
    0 < n74_b_vc c ∧ (c : ℝ) * n74_b_vc c = n55c_g 1 (n74_b_vc c) := by
  have h := n74_b_vc_exists hc
  rw [n74_b_vc, dif_pos h]
  exact Classical.choose_spec h

lemma n74_b_hasDerivAt_kc (c : ℤ) (V : ℝ) :
    HasDerivAt (n74_b_kc c) (-((c : ℝ) * V) + n55c_g 1 V) V := by
  have h1 := ((hasDerivAt_pow 2 V).const_mul (c : ℝ)).neg.div_const 2
  have h2 := n74_b_hasDerivAt_B V
  rw [← n55c_g_one] at h2
  convert h1.add h2 using 1
  · ext x; simp [n74_b_kc, neg_div]
  · push_cast; ring

/-- `k_c(V) ≤ k_c(v_c) − c(V − v_c)²/2`. -/
lemma n74_b_kc_le {c : ℤ} (hc : 0 < c) (V : ℝ) :
    n74_b_kc c V ≤ n74_b_kc c (n74_b_vc c) - c * (V - n74_b_vc c) ^ 2 / 2 := by
  obtain ⟨-, hv⟩ := n74_b_vc_spec hc
  set v := n74_b_vc c
  set φ : ℝ → ℝ := fun x ↦ n74_b_kc c x + c * (x - v) ^ 2 / 2
  have hd : ∀ x, HasDerivAt φ (n55c_g 1 x - n55c_g 1 v) x := by
    intro x
    have h := (n74_b_hasDerivAt_kc c x).add
      ((((hasDerivAt_id' x).sub_const v).pow 2).const_mul (c : ℝ) |>.div_const 2)
    refine h.congr_deriv ?_
    rw [← hv]; push_cast; ring
  have key : φ V ≤ φ v := by
    rcases le_total V v with h | h
    · exact le_of_hasDerivAt_nonneg h (fun x _ ↦ hd x)
        fun x hx ↦ sub_nonneg.2 (n55c_g_anti hx.2)
    · have := le_of_hasDerivAt_nonneg (f := fun x ↦ -φ x) h (fun x _ ↦ (hd x).neg)
        fun x hx ↦ by linarith [n55c_g_anti hx.1]
      linarith
  simp only [φ, sub_self] at key
  linarith

lemma n74_b_g_add_mono {x y : ℝ} (h : x ≤ y) : n55c_g 1 x + x ≤ n55c_g 1 y + y := by
  have e : ∀ z : ℝ, n55c_g 1 z + z = Real.log (1 + Real.exp z) := by
    intro z
    rw [n55c_g_one, ← Real.log_exp z, ← Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_exp, add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
  rw [e, e]
  exact Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 h])

/-- `k_c(V) ≥ k_c(v_c) − (c + 1)(V − v_c)²/2`. -/
lemma n74_b_kc_ge {c : ℤ} (hc : 0 < c) (V : ℝ) :
    n74_b_kc c (n74_b_vc c) - (c + 1) * (V - n74_b_vc c) ^ 2 / 2 ≤ n74_b_kc c V := by
  obtain ⟨-, hv⟩ := n74_b_vc_spec hc
  set v := n74_b_vc c
  set φ : ℝ → ℝ := fun x ↦ n74_b_kc c x + (c + 1) * (x - v) ^ 2 / 2
  have hd : ∀ x, HasDerivAt φ ((n55c_g 1 x + x) - (n55c_g 1 v + v)) x := by
    intro x
    have h := (n74_b_hasDerivAt_kc c x).add
      ((((hasDerivAt_id' x).sub_const v).pow 2).const_mul ((c : ℝ) + 1) |>.div_const 2)
    refine h.congr_deriv ?_
    rw [← hv]; push_cast; ring
  have key : φ v ≤ φ V := by
    rcases le_total V v with h | h
    · have := le_of_hasDerivAt_nonneg (f := fun x ↦ -φ x) h (fun x _ ↦ (hd x).neg)
        fun x hx ↦ by linarith [n74_b_g_add_mono hx.2]
      linarith
    · exact le_of_hasDerivAt_nonneg h (fun x _ ↦ hd x)
        fun x hx ↦ sub_nonneg.2 (n74_b_g_add_mono hx.1)
  simp only [φ, sub_self] at key
  linarith

lemma n74_b_kc_zero (c : ℤ) : n74_b_kc c 0 = 0 := by simp [n74_b_kc, n74_b_B_zero]

lemma n74_b_kc_vc_nonneg {c : ℤ} (hc : 0 < c) : 0 ≤ n74_b_kc c (n74_b_vc c) := by
  have := n74_b_kc_le hc 0
  rw [n74_b_kc_zero] at this
  have : 0 ≤ (c : ℝ) * (0 - n74_b_vc c) ^ 2 / 2 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    positivity
  linarith

/-- `B(U) ≥ U·log 2 − U²/4` for `U ≥ 0`. -/
lemma n74_b_B_ge2 {U : ℝ} (hU : 0 ≤ U) : U * Real.log 2 - U ^ 2 / 4 ≤ n74_b_B U := by
  set φ : ℝ → ℝ := fun x ↦ n74_b_B x - x * Real.log 2 + x ^ 2 / 4
  have hd : ∀ x, HasDerivAt φ (Real.log (1 + Real.exp (-x)) - Real.log 2 + x / 2) x := by
    intro x
    have h := ((n74_b_hasDerivAt_B x).sub ((hasDerivAt_id' x).mul_const (Real.log 2))).add
      ((hasDerivAt_pow 2 x).div_const 4)
    refine h.congr_deriv ?_
    push_cast; ring
  have hpos : ∀ x : ℝ, 0 ≤ Real.log (1 + Real.exp (-x)) - Real.log 2 + x / 2 := by
    intro x
    have h1 : Real.log 2 - x / 2 = Real.log (2 * Real.exp (-x / 2)) := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
    have h2 : 2 * Real.exp (-x / 2) ≤ 1 + Real.exp (-x) := by
      have e : Real.exp (-x) = Real.exp (-x / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e]; nlinarith [sq_nonneg (Real.exp (-x / 2) - 1)]
    have := Real.log_le_log (by positivity) h2
    linarith
  have := le_of_hasDerivAt_nonneg hU (fun x _ ↦ hd x) fun x _ ↦ hpos x
  simp only [φ, n74_b_B_zero] at this
  linarith

/-- `H_odd` for `F₁ = 1/(−q)_m`, `F₂ = (−q)_n`. -/
lemma n74_b_H1_eq (a b c : ℤ) (U V : ℝ) :
    n74_b_H 1 a b c 1 (-1) U V =
      -((a : ℝ) * U ^ 2) / 2 - b * U * V - n74_b_B U + n74_b_kc c V := by
  simp only [n74_b_H, n74_b_w, n74_b_Q, n74_b_kc, Nat.not_even_one, if_false]
  push_cast; ring

/-- The hypothesis of Theorem 169 on `b`. -/
def n74_b_hyp169 (a b c : ℤ) : Prop :=
  0 ≤ b ∨ (b < 0 ∧ (b : ℝ) ^ 2 ≤ ((a : ℝ) - 1 / 2) * c ∧ |(b : ℝ)| * n74_b_vc c < Real.log 2)

/-- The main bound: `H_odd(U, V) ≤ k_c(v_c) − D·U` (`b < 0`) or
`≤ k_c(v_c) − c(V − v_c)²/2 − aU²/2` (`b ≥ 0`), with the quadratic remainder for `b < 0`. -/
lemma n74_b_H1_le_neg {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b < 0)
    (hab : (b : ℝ) ^ 2 ≤ ((a : ℝ) - 1 / 2) * c) {U V : ℝ} (hU : 0 ≤ U) :
    n74_b_H 1 a b c 1 (-1) U V ≤ n74_b_kc c (n74_b_vc c) -
      (Real.log 2 - |(b : ℝ)| * n74_b_vc c) * U +
      (|(b : ℝ)| * U * (V - n74_b_vc c) - ((a : ℝ) - 1 / 2) * U ^ 2 / 2 -
        c * (V - n74_b_vc c) ^ 2 / 2) := by
  rw [n74_b_H1_eq]
  have h1 := n74_b_B_ge2 hU
  have h2 := n74_b_kc_le hc V
  have hb' : |(b : ℝ)| = -b := abs_of_neg (by exact_mod_cast hb)
  rw [hb']
  nlinarith

lemma n74_b_quad_nonpos {A b c x y : ℝ} (hA : 0 < A) (hab : b ^ 2 ≤ A * c) :
    |b| * x * y - A * x ^ 2 / 2 - c * y ^ 2 / 2 ≤ 0 := by
  have hc : 0 ≤ c := by
    by_contra h; push_neg at h; nlinarith [sq_nonneg b]
  have key : 0 ≤ A * (A * x ^ 2 - 2 * |b| * x * y + c * y ^ 2) := by
    have : A * (A * x ^ 2 - 2 * |b| * x * y + c * y ^ 2) =
        (A * x - |b| * y) ^ 2 + (A * c - |b| ^ 2) * y ^ 2 := by ring
    rw [this, sq_abs]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have : 0 ≤ A * x ^ 2 - 2 * |b| * x * y + c * y ^ 2 := by
    by_contra h'; push_neg at h'
    linarith [mul_neg_of_pos_of_neg hA h']
  linarith

lemma n74_b_H1_le_pos {a b c : ℤ} (hc : 0 < c) (hb : 0 ≤ b) {U V : ℝ} (hU : 0 ≤ U)
    (hV : 0 ≤ V) :
    n74_b_H 1 a b c 1 (-1) U V ≤
      n74_b_kc c (n74_b_vc c) - c * (V - n74_b_vc c) ^ 2 / 2 - (a : ℝ) * U ^ 2 / 2 := by
  rw [n74_b_H1_eq]
  have h1 := n74_b_B_nonneg hU
  have h2 := n74_b_kc_le hc V
  have : 0 ≤ (b : ℝ) * U * V := by have : (0 : ℝ) ≤ b := by exact_mod_cast hb
                                   positivity
  linarith

lemma n74_b_H1_zero (a b c : ℤ) (V : ℝ) : n74_b_H 1 a b c 1 (-1) 0 V = n74_b_kc c V := by
  rw [n74_b_H1_eq, n74_b_B_zero]; ring

/-- `(0, v_c)` is the only maximiser of `H_odd` on the quadrant. -/
lemma n74_b_H1_lt {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hh : n74_b_hyp169 a b c) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hne : (U, V) ≠ (0, n74_b_vc c)) :
    n74_b_H 1 a b c 1 (-1) U V < n74_b_kc c (n74_b_vc c) := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  rcases eq_or_lt_of_le hU with rfl | hU'
  · rw [n74_b_H1_zero]
    have hV' : V ≠ n74_b_vc c := fun h ↦ hne (by rw [h])
    have := n74_b_kc_le hc V
    have : 0 < (c : ℝ) * (V - n74_b_vc c) ^ 2 / 2 := by
      have : 0 < (V - n74_b_vc c) ^ 2 := by positivity [sub_ne_zero.2 hV']
      positivity
    linarith
  · rcases hh with hb | ⟨hb, hab, hlog⟩
    · have := n74_b_H1_le_pos (a := a) hc hb hU hV
      have : 0 < (a : ℝ) * U ^ 2 / 2 := by positivity
      have : 0 ≤ (c : ℝ) * (V - n74_b_vc c) ^ 2 / 2 := by positivity
      linarith
    · have h1 := n74_b_H1_le_neg ha hc hb hab hU (V := V)
      have hA : (0 : ℝ) < (a : ℝ) - 1 / 2 := by
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      have h2 := n74_b_quad_nonpos (x := U) (y := V - n74_b_vc c) hA hab
      have : 0 < (Real.log 2 - |(b : ℝ)| * n74_b_vc c) * U := mul_pos (by linarith) hU'
      have e : |(b : ℝ)| * U * (V - n74_b_vc c) = |(b : ℝ)| * U * (V - n74_b_vc c) := rfl
      linarith

/-- The gap away from `V = v_c`: for `0 < ε ≤ 1` there is `γ > 0` with `H_odd ≤ k_c(v_c) − γ`
where `|V − v_c| ≥ ε`. -/
lemma n74_b_H1_gap {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hh : n74_b_hyp169 a b c) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → ε ≤ |V - n74_b_vc c| →
      n74_b_H 1 a b c 1 (-1) U V ≤ n74_b_kc c (n74_b_vc c) - γ := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  rcases hh with hb | ⟨hb, hab, hlog⟩
  · refine ⟨c * ε ^ 2 / 2, by positivity, fun U V hU hV hy ↦ ?_⟩
    have := n74_b_H1_le_pos (a := a) hc hb hU hV
    have h2 : ε ^ 2 ≤ (V - n74_b_vc c) ^ 2 := by
      rw [← sq_abs (V - n74_b_vc c)]; exact pow_le_pow_left₀ hε.le hy 2
    have : 0 ≤ (a : ℝ) * U ^ 2 / 2 := by positivity
    nlinarith
  · set D := Real.log 2 - |(b : ℝ)| * n74_b_vc c
    have hD : 0 < D := by simp only [D]; linarith
    have hbabs : 0 < |(b : ℝ)| := abs_pos.2 (by exact_mod_cast hb.ne)
    set μ := (c : ℝ) / (4 * |(b : ℝ)|)
    have hμ : 0 < μ := by positivity
    have hA : (0 : ℝ) < (a : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    refine ⟨min (D * μ * ε) (c * ε ^ 2 / 4), lt_min (by positivity) (by positivity),
      fun U V hU hV hy ↦ ?_⟩
    have h1 := n74_b_H1_le_neg ha hc hb hab hU (V := V)
    set y := V - n74_b_vc c
    rcases le_or_gt (μ * ε) U with hUe | hUe
    · have h2 := n74_b_quad_nonpos (x := U) (y := y) hA hab
      have : D * (μ * ε) ≤ D * U := mul_le_mul_of_nonneg_left hUe hD.le
      have := min_le_left (D * μ * ε) (c * ε ^ 2 / 4)
      nlinarith
    · have hy2 : ε ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; exact pow_le_pow_left₀ hε.le hy 2
      have h3 : |(b : ℝ)| * U * y ≤ |(b : ℝ)| * μ * y ^ 2 := by
        have : |(b : ℝ)| * U * y ≤ |(b : ℝ)| * U * |y| :=
          mul_le_mul_of_nonneg_left (le_abs_self y) (by positivity)
        have h4 : U * |y| ≤ μ * ε * |y| := mul_le_mul_of_nonneg_right hUe.le (abs_nonneg y)
        have h5 : μ * ε * |y| ≤ μ * y ^ 2 := by
          rw [← sq_abs y, sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hμ.le) (abs_nonneg y)
        nlinarith
      have hbμ : |(b : ℝ)| * μ = c / 4 := by simp only [μ]; field_simp
      have : (0 : ℝ) ≤ ((a : ℝ) - 1 / 2) * U ^ 2 / 2 := by positivity
      have := min_le_right (D * μ * ε) (c * ε ^ 2 / 4)
      have : 0 ≤ D * U := mul_nonneg hD.le hU
      nlinarith

/-- `max H_odd = k_c(v_c)`. -/
lemma n74_b_Hmax1 {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hh : n74_b_hyp169 a b c) :
    n74_b_Hmax 1 a b c 1 (-1) = n74_b_kc c (n74_b_vc c) := by
  refine IsGreatest.csSup_eq ⟨⟨0, Set.mem_Ici.2 le_rfl, n74_b_vc c,
    Set.mem_Ici.2 (n74_b_vc_spec hc).1.le, n74_b_H1_zero a b c _⟩, ?_⟩
  rintro x ⟨U, hU, V, hV, rfl⟩
  by_cases h : (U, V) = (0, n74_b_vc c)
  · simp only [Prod.mk.injEq] at h
    rw [h.1, h.2, n74_b_H1_zero]
  · exact (n74_b_H1_lt ha hc hh hU hV h).le

end MockTheta.N74
