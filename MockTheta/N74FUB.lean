module

public import MockTheta.N74FPhi
public import MockTheta.N49B
import Mathlib.Tactic

/-!
# Upper bounds for `Φ_b` on the closed strip (Step 4 of v120 Theorem 123)

Notation of v118/v120: `x ≠ 0`, `|x| ≤ ¼`, `|x| ≤ 2·Re x`, `t = −2πix`,
`Λ(w) = fadInt x w (1/2)`, so that `Φ_b(w/(2πb)) = e^{Λ(w)}` on the strip.

* `n74_f_inversion_closed`: the inversion relation `e^{−Λ(w)}e^{−Λ(−w)} = e^{−2Λ(0)}e^{−w²/(2t)}`
  of `MockTheta.N49.n49_inversion`, extended by continuity to the closed strip `|Im w| ≤ π`;
* `n74_f_fadS`: Lemma S of v16 with `K = 2` in the form
  `|Λ(w) + Li₂(−e^w)/t| ≤ (C + C'·|L₀(w)|)|t|`;
* `n74_f_fad_zero`: `|Λ(0) − π²/(12t)| ≤ C|t|`;
* `n74_f_UB_left`, `n74_f_UB_right`: Step 4 (b) of v120, `|e^{Λ(v)}| ≤ C·|e^{−Li₂(−e^v)/t}|` on
  `Re v ≤ 0` and `|e^{Λ(v)}| ≤ C·|e^{(v²/2 + π²/6 + Li₂(−e^{−v}))/t}|` on `Re v ≥ 0`, both on the
  closed strip `|Im v| ≤ π` (Lemma B (i) of v19 at `−v` and the inversion relation).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N49 MockTheta.N47 MockTheta.Z9 MockTheta.N63

variable {x : ℂ}

/-- The inversion relation on the closed strip. -/
theorem n74_f_inversion_closed (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) {w : ℂ}
    (hw : |w.im| ≤ π) :
    cexp (-fadInt x w (1 / 2)) * cexp (-fadInt x (-w) (1 / 2)) =
      cexp (-fadInt x 0 (1 / 2)) ^ 2 * cexp (-(w ^ 2 / (2 * (-2 * π * I * x)))) := by
  have hpi := Real.pi_pos
  set D : Set ℂ := {v | |v.im| < π * (1 + x.re)}
  have hdiff := differentiableOn_fadInt_v (c := 1 / 2) (by norm_num) (by norm_num) hx hcx
  have hT : {v : ℂ | |v.im| ≤ π} ⊆ D := fun v hv ↦ by
    simp only [D, mem_setOf_eq] at hv ⊢; nlinarith
  have hneg : ∀ v ∈ {v : ℂ | |v.im| ≤ π}, -v ∈ D := fun v hv ↦ by
    simp only [D, mem_setOf_eq, neg_im, abs_neg] at hv ⊢; nlinarith
  have hc1 : ContinuousOn (fun v ↦ fadInt x v (1 / 2)) {v : ℂ | |v.im| ≤ π} :=
    (hdiff.mono hT).continuousOn
  have hc2 : ContinuousOn (fun v ↦ fadInt x (-v) (1 / 2)) {v : ℂ | |v.im| ≤ π} :=
    hdiff.continuousOn.comp continuous_neg.continuousOn hneg
  have hEq : EqOn (fun v ↦ cexp (-fadInt x v (1 / 2)) * cexp (-fadInt x (-v) (1 / 2)))
      (fun v ↦ cexp (-fadInt x 0 (1 / 2)) ^ 2 * cexp (-(v ^ 2 / (2 * (-2 * π * I * x)))))
      {v : ℂ | |v.im| ≤ π} := by
    refine Set.EqOn.of_subset_closure (s := {v : ℂ | |v.im| < π})
      (fun v hv ↦ n49_inversion hx hcx hv) ?_ ?_
      (fun v (hv : |v.im| < π) ↦ (le_of_lt hv : |v.im| ≤ π)) ?_
    · exact (hc1.neg.cexp).mul (hc2.neg.cexp)
    · exact continuousOn_const.mul (by fun_prop)
    · have e1 : {v : ℂ | |v.im| < π} = im ⁻¹' Ioo (-π) π := by
        ext v; simp [abs_lt]
      have e2 : {v : ℂ | |v.im| ≤ π} = im ⁻¹' Icc (-π) π := by
        ext v; simp [abs_le]
      rw [e1, e2, closure_preimage_im, closure_Ioo (by linarith)]
  exact hEq hw

/-- Lemma S of v16 with `K = 2`: `|Λ(w) + Li₂(−e^w)/t| ≤ (C + |B₂(½)/2|·|L₀(w)|)·|t|` for
`|Im w| ≤ π − ε`. -/
theorem n74_f_fadS {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 →
    |arg x| ≤ π / 3 → ∀ w : ℂ, |w.im| ≤ π - ε →
    ‖fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)‖ ≤
      (C + ‖n63_b_coef 1‖ * ‖n63_f_L0 w‖) * ‖-2 * π * I * x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₀, hC₀, hS⟩ := n63_f_lemmaS (K := 2) le_rfl hε
  refine ⟨C₀ * (π / 2) ^ 2, by positivity, fun x hx0 hx4 harg w hw ↦ ?_⟩
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := by
    rw [ht]; simp [abs_of_pos hpi]
  have ht2 : ‖t‖ ≤ π / 2 := by rw [htn]; nlinarith
  have h := hS x hx0 hx4 harg w hw
  have hc0 : n63_b_coef 0 = 1 := by simp [n63_b_coef]
  have hSe : n63_f_S 2 t w = Li2c (-cexp w) / t + n63_b_coef 1 * t * n63_f_L0 w := by
    simp only [n63_f_S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0,
      n63_f_Li_zero, mul_zero, pow_zero, one_mul]
    rw [show (1 : ℕ) = 0 + 1 from rfl, n63_f_Li_succ]
    simp only [mul_zero, iteratedDeriv_zero, zero_add]
    have ht0 : t ≠ 0 := by rw [ht]; simp [hx0, Real.pi_ne_zero]
    field_simp
    ring
  rw [hSe] at h
  have e : fadInt x w (1 / 2) + Li2c (-cexp w) / t =
      -(-fadInt x w (1 / 2) - (Li2c (-cexp w) / t + n63_b_coef 1 * t * n63_f_L0 w)) -
        n63_b_coef 1 * t * n63_f_L0 w := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul]
  have h3 : ‖t‖ ^ (2 * 2 - 1) ≤ (π / 2) ^ 2 * ‖t‖ := by
    rw [show 2 * 2 - 1 = 2 + 1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht2 2) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left h3 hC₀.le
  nlinarith [norm_nonneg t, norm_nonneg (n63_b_coef 1), norm_nonneg (n63_f_L0 w)]

lemma n74_f_Li2c_neg_one : Li2c (-1) = -((π : ℂ) ^ 2 / 12) := by
  rw [n49_Li2c_eq_Li2_disc (by simp), show (-1 : ℂ) = cexp ((π : ℝ) * I) by
    rw [Complex.exp_pi_mul_I], Li2_exp, Cl2_pi, Cc2_eq Real.pi_pos.le (by linarith [Real.pi_pos])]
  push_cast
  ring

/-- `|Λ(0) − π²/(12t)| ≤ C|t|`. -/
theorem n74_f_fad_zero : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
    ‖fadInt x 0 (1 / 2) - (π : ℂ) ^ 2 / (12 * (-2 * π * I * x))‖ ≤ C * ‖-2 * π * I * x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, h⟩ := n74_f_fadS (ε := π) hpi
  refine ⟨C + ‖n63_b_coef 1‖ * (1 / 2), by positivity, fun x hx0 hx4 harg ↦ ?_⟩
  have h0 := h x hx0 hx4 harg 0 (by simp)
  have hL : ‖n63_f_L0 0‖ = 1 / 2 := by
    rw [n63_f_L0, Complex.exp_zero]; norm_num
  rw [hL, Complex.exp_zero, n74_f_Li2c_neg_one] at h0
  have hx0' : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have e : fadInt x 0 (1 / 2) - (π : ℂ) ^ 2 / (12 * (-2 * π * I * x)) =
      fadInt x 0 (1 / 2) + -((π : ℂ) ^ 2 / 12) / (-2 * π * I * x) := by
    field_simp; ring
  rw [e]
  exact h0

/-- `|e^{2Λ(0)}| ≤ C·|e^{π²/(6t)}|`. -/
theorem n74_f_exp_fad_zero : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 →
    |arg x| ≤ π / 3 →
    ‖cexp (-fadInt x 0 (1 / 2)) ^ 2‖⁻¹ ≤ C * ‖cexp ((π : ℂ) ^ 2 / 6 / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, h⟩ := n74_f_fad_zero
  refine ⟨Real.exp (2 * C * (π / 2)), by positivity, fun x hx0 hx4 harg ↦ ?_⟩
  have h0 := h x hx0 hx4 harg
  have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by simp [abs_of_pos hpi]
  have ht2 : ‖-2 * π * I * x‖ ≤ π / 2 := by rw [htn]; nlinarith
  rw [← norm_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  have e : -((2 : ℕ) * -fadInt x 0 (1 / 2)) = (π : ℂ) ^ 2 / 6 / (-2 * π * I * x) +
      2 * (fadInt x 0 (1 / 2) - (π : ℂ) ^ 2 / (12 * (-2 * π * I * x))) := by
    have hx0' : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
    push_cast; field_simp; ring
  rw [e]
  refine (n49_norm_exp_le_of rfl (M := 2 * C * (π / 2)) ?_).trans_eq (by ring)
  rw [norm_mul, Complex.norm_two]
  nlinarith [norm_nonneg (-2 * π * I * x)]

/-- **Step 4 (b) of v120, left half**: `|e^{Λ(v)}| ≤ C·|e^{−Li₂(−e^v)/t}|` for `Re v ≤ 0`,
`|Im v| ≤ π`. -/
theorem n74_f_UB_left : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
    ∀ v : ℂ, v.re ≤ 0 → |v.im| ≤ π →
    ‖cexp (fadInt x v (1 / 2))‖ ≤ C * ‖cexp (-(Li2c (-cexp v)) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, h⟩ := n74_f_exp_fad_zero
  refine ⟨Real.exp (63 * π) * C, by positivity, fun x hx0 hx4 harg v hre him ↦ ?_⟩
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by rw [ht]; simp [hx0, Real.pi_ne_zero]
  have hinv := n74_f_inversion_closed hxr hcx him
  have hB := n49_B_right hx0 hx4 hcone (w := -v) (by simp; linarith) (by simpa using him)
  have hE0 : cexp (-fadInt x 0 (1 / 2)) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have e : cexp (fadInt x v (1 / 2)) = cexp (-fadInt x (-v) (1 / 2)) *
      (cexp (-fadInt x 0 (1 / 2)) ^ 2)⁻¹ * cexp (v ^ 2 / (2 * t)) := by
    rw [show cexp (fadInt x v (1 / 2)) = (cexp (-fadInt x v (1 / 2)))⁻¹ by
        rw [Complex.exp_neg, inv_inv],
      show cexp (v ^ 2 / (2 * t)) = (cexp (-(v ^ 2 / (2 * t))))⁻¹ by
        rw [Complex.exp_neg, inv_inv]]
    have hA := Complex.exp_ne_zero (-fadInt x v (1 / 2))
    have hX := Complex.exp_ne_zero (-(v ^ 2 / (2 * t)))
    field_simp
    linear_combination -hinv
  have hdisc : ‖-cexp v‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [e, norm_mul, norm_mul]
  have h0 := h x hx0 hx4 harg
  rw [norm_inv]
  calc ‖cexp (-fadInt x (-v) (1 / 2))‖ * ‖cexp (-fadInt x 0 (1 / 2)) ^ 2‖⁻¹ *
        ‖cexp (v ^ 2 / (2 * t))‖
      ≤ (Real.exp (63 * π) * ‖cexp (n49_G (-v) / t)‖) *
          (C * ‖cexp ((π : ℂ) ^ 2 / 6 / t)‖) * ‖cexp (v ^ 2 / (2 * t))‖ := by gcongr
    _ = Real.exp (63 * π) * C * ‖cexp (n49_G (-v) / t + (π : ℂ) ^ 2 / 6 / t +
          v ^ 2 / (2 * t))‖ := by
        rw [Complex.exp_add, Complex.exp_add, norm_mul, norm_mul]; ring
    _ = _ := by
        congr 3
        rw [n49_G, neg_neg, ← n49_Li2c_eq_Li2_disc hdisc]
        field_simp
        ring

/-- **Step 4 (b) of v120, right half**: `|e^{Λ(v)}| ≤ C·|e^{(v²/2 + π²/6 + Li₂(−e^{−v}))/t}|` for
`Re v ≥ 0`, `|Im v| ≤ π`. -/
theorem n74_f_UB_right : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
    ∀ v : ℂ, 0 ≤ v.re → |v.im| ≤ π →
    ‖cexp (fadInt x v (1 / 2))‖ ≤
      C * ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, h⟩ := n74_f_exp_fad_zero
  refine ⟨Real.exp (21 * π) * C, by positivity, fun x hx0 hx4 harg v hre him ↦ ?_⟩
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by rw [ht]; simp [hx0, Real.pi_ne_zero]
  have hinv := n74_f_inversion_closed hxr hcx him
  have hB := n49_B_left hx0 hx4 hcone (w := -v) (by simp; linarith) (by simpa using him)
  have hE0 : cexp (-fadInt x 0 (1 / 2)) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have e : cexp (fadInt x v (1 / 2)) = cexp (-fadInt x (-v) (1 / 2)) *
      (cexp (-fadInt x 0 (1 / 2)) ^ 2)⁻¹ * cexp (v ^ 2 / (2 * t)) := by
    rw [show cexp (fadInt x v (1 / 2)) = (cexp (-fadInt x v (1 / 2)))⁻¹ by
        rw [Complex.exp_neg, inv_inv],
      show cexp (v ^ 2 / (2 * t)) = (cexp (-(v ^ 2 / (2 * t))))⁻¹ by
        rw [Complex.exp_neg, inv_inv]]
    have hA := Complex.exp_ne_zero (-fadInt x v (1 / 2))
    have hX := Complex.exp_ne_zero (-(v ^ 2 / (2 * t)))
    field_simp
    linear_combination -hinv
  rw [e, norm_mul, norm_mul]
  have h0 := h x hx0 hx4 harg
  rw [norm_inv]
  calc ‖cexp (-fadInt x (-v) (1 / 2))‖ * ‖cexp (-fadInt x 0 (1 / 2)) ^ 2‖⁻¹ *
        ‖cexp (v ^ 2 / (2 * t))‖
      ≤ (Real.exp (21 * π) * ‖cexp (Li2c (-cexp (-v)) / t)‖) *
          (C * ‖cexp ((π : ℂ) ^ 2 / 6 / t)‖) * ‖cexp (v ^ 2 / (2 * t))‖ := by gcongr
    _ = Real.exp (21 * π) * C * ‖cexp (Li2c (-cexp (-v)) / t + (π : ℂ) ^ 2 / 6 / t +
          v ^ 2 / (2 * t))‖ := by
        rw [Complex.exp_add, Complex.exp_add, norm_mul, norm_mul]; ring
    _ = _ := by
        congr 3
        field_simp
        ring

end MockTheta.N74
