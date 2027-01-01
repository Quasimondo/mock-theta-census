module

public import QSeries.Modular.Gamma0TwoVanish
import Mathlib.Tactic

/-!
# A weight-½ relation on `Γ₀(2)` with too many zeros at the cusp `0`

Let `D`, `K` be holomorphic on the unit disc and `κ ≠ 0`, and suppose that for every `x` with
`Im x < 0`

  `D(e^{−2πix}) = κ·x^{−1/2}·e^{3πi/(8x)}·K(e^{πi/x})`

(any branch of `x^{−1/2}` with `(x^{−1/2})² = x^{−1}`; we use the principal one). Then `D = K = 0`
on the disc (`eq_zero_of_halfWeight_cusp`).

Proof: `G(τ) = e^{12πiτ}K(e^{2πiτ})¹⁶` is holomorphic on `ℍ`, `1`-periodic, and by the relation
at `x = 1/(2τ)` equals `κ^{−16}(2τ)^{−8}D(e^{−πi/τ})¹⁶`, which is invariant in weight `8` under
`τ ↦ τ/(1 − 2τ)`; it is `O(e^{−12π Im τ})` at `∞` and `τ^{−8}G(−1/τ)` is bounded. Since
`3·8 < 12·6`, `G = 0` by `eq_zero_of_gamma0Two` (the valence bound for `Γ₀(2)`).

Source: addendum v292 of the mock theta census, §4 ("Ψ = 0"): the function `Ψ` is a power
series in `Q` and `x^{−1/2}P^{3/8}` times a power series in `P`, so its 16th power is a form of
weight 8 on `Γ₀(2)` vanishing to order 6 at the cusp `0`.
-/

@[expose] public section

open Complex Set Filter Metric Topology
open scoped Real

noncomputable section

namespace QSeries.Modular

lemma halfWeight_norm_exp_two (τ : ℂ) : ‖cexp (2 * π * I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

lemma halfWeight_norm_exp_one (τ : ℂ) : ‖cexp (π * I * τ)‖ = Real.exp (-(π * τ.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

/-- A function continuous on the closed ball of radius `e^{−π}` is bounded there. -/
lemma halfWeight_bound_small_ball {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    ∃ M : ℝ, ∀ q : ℂ, ‖q‖ ≤ Real.exp (-π) → ‖F q‖ ≤ M := by
  have hr : Real.exp (-π) < 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; linarith [Real.pi_pos]
  have hsub : closedBall (0 : ℂ) (Real.exp (-π)) ⊆ ball 0 1 := closedBall_subset_ball hr
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-π))).exists_bound_of_continuousOn
    (hF.continuousOn.mono hsub)
  exact ⟨M, fun q hq ↦ hM q (by simpa using hq)⟩

/-- **Vanishing.** If `D(e^{−2πix}) = κ·x^{−1/2}·e^{3πi/(8x)}·K(e^{πi/x})` for all `Im x < 0`, with
`D`, `K` holomorphic on the unit disc and `κ ≠ 0`, then `D = K = 0` on the disc. -/
theorem eq_zero_of_halfWeight_cusp {D K : ℂ → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hD : DifferentiableOn ℂ D (ball 0 1)) (hK : DifferentiableOn ℂ K (ball 0 1))
    (hrel : ∀ x : ℂ, x.im < 0 → D (cexp (-(2 * π * I * x))) =
      κ * x ^ (-(1 / 2) : ℂ) * cexp (3 * π * I / (8 * x)) * K (cexp (π * I / x))) :
    ∀ q : ℂ, ‖q‖ < 1 → K q = 0 ∧ D q = 0 := by
  set G : ℂ → ℂ := fun τ ↦ cexp (12 * π * I * τ) * K (cexp (2 * π * I * τ)) ^ 16 with hGdef
  have hball : ∀ τ : ℂ, 0 < τ.im → cexp (2 * π * I * τ) ∈ ball (0 : ℂ) 1 := fun τ hτ ↦ by
    rw [mem_ball_zero_iff, halfWeight_norm_exp_two, ← Real.exp_zero, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  -- the relation in the variable `τ = 1/(2x)`
  have hGeq : ∀ τ : ℂ, 0 < τ.im →
      G τ = D (cexp (-(π * I / τ))) ^ 16 / (κ ^ 16 * (2 * τ) ^ 8) := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    have hx : (1 / (2 * τ)).im < 0 := by
      rw [one_div, Complex.inv_im, neg_div]
      have : 0 < Complex.normSq (2 * τ) := Complex.normSq_pos.2 (by simpa using hτ0)
      have h2 : (2 * τ).im = 2 * τ.im := by simp
      rw [h2, neg_lt_zero]; positivity
    have h := hrel _ hx
    have e1 : -(2 * π * I * (1 / (2 * τ))) = -(π * I / τ) := by field_simp
    have e2 : π * I / (1 / (2 * τ)) = 2 * π * I * τ := by field_simp
    have e3 : 3 * π * I / (8 * (1 / (2 * τ))) = 3 * π * I * τ / 4 := by field_simp; ring
    rw [e1, e2, e3] at h
    have hp : ((1 / (2 * τ)) ^ (-(1 / 2) : ℂ)) ^ 16 = (2 * τ) ^ 8 := by
      rw [← Complex.cpow_nat_mul, show ((16 : ℕ) : ℂ) * (-(1 / 2)) = ((-8 : ℤ) : ℂ) by
        push_cast; ring, Complex.cpow_intCast, one_div, inv_zpow', neg_neg]
      norm_cast
    have hc : cexp (3 * π * I * τ / 4) ^ 16 = cexp (12 * π * I * τ) := by
      rw [← Complex.exp_nat_mul]; ring_nf
    have h16 := congrArg (· ^ 16) h
    simp only [mul_pow, hp, hc] at h16
    have h8 : (2 * τ) ^ 8 ≠ 0 := pow_ne_zero _ (by simpa using hτ0)
    rw [h16, hGdef]
    field_simp
  -- the hypotheses of the valence bound
  have hdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := by
    refine (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
      |>.differentiableOn.mul ?_
    refine DifferentiableOn.pow ?_ 16
    refine hK.comp (Complex.differentiable_exp.comp
      (differentiable_const _ |>.mul differentiable_id)).differentiableOn ?_
    exact fun τ hτ ↦ hball τ hτ
  have hT : ∀ τ : ℂ, 0 < τ.im → G (τ + 1) = G τ := by
    intro τ _
    have a1 : cexp (12 * π * I * (τ + 1)) = cexp (12 * π * I * τ) := by
      rw [show 12 * π * I * (τ + 1) = 12 * π * I * τ + ((6 : ℕ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have a2 : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
      rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    simp only [hGdef, a1, a2]
  have hU : ∀ τ : ℂ, 0 < τ.im → G (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ 8 * G τ := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    have h12 : 1 - 2 * τ ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have him : 0 < (τ / (1 - 2 * τ)).im := by
      rw [Complex.div_im]
      have hn : 0 < Complex.normSq (1 - 2 * τ) := Complex.normSq_pos.2 h12
      have : (τ / (1 - 2 * τ)).im = τ.im / Complex.normSq (1 - 2 * τ) := by
        rw [Complex.div_im]; simp; ring
      rw [← Complex.div_im, this]; positivity
    rw [hGeq _ him, hGeq _ hτ]
    have e : cexp (-(π * I / (τ / (1 - 2 * τ)))) = cexp (-(π * I / τ)) := by
      rw [show -(π * I / (τ / (1 - 2 * τ))) = -(π * I / τ) + 2 * π * I by field_simp; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [e]
    field_simp
  obtain ⟨MK, hMK⟩ := halfWeight_bound_small_ball hK
  obtain ⟨MD, hMD⟩ := halfWeight_bound_small_ball hD
  have hdec : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im →
      ‖G τ‖ ≤ C * Real.exp (-(2 * π * 6 * τ.im)) := by
    refine ⟨|MK| ^ 16, 1, fun τ hτ ↦ ?_⟩
    have hq : ‖cexp (2 * π * I * τ)‖ ≤ Real.exp (-π) := by
      rw [halfWeight_norm_exp_two]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hb := (hMK _ hq).trans (le_abs_self MK)
    simp only [hGdef, norm_mul, norm_pow]
    have h12 : ‖cexp (12 * π * I * τ)‖ = Real.exp (-(2 * π * 6 * τ.im)) := by
      rw [Complex.norm_exp]; congr 1; simp only [mul_re, re_ofNat, ofReal_re, im_ofNat,
        ofReal_im, mul_zero, sub_zero, I_re, mul_im, zero_mul, add_zero, I_im, mul_one, sub_self,
        zero_sub, neg_inj, mul_eq_mul_right_iff]; left; ring
    rw [h12, mul_comm]
    gcongr
  have hS : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im → ‖g2vS 8 G τ‖ ≤ C := by
    refine ⟨|MD| ^ 16 / (‖κ‖ ^ 16 * 2 ^ 8), 1, fun τ hτ ↦ ?_⟩
    have hτ' : 0 < τ.im := by linarith
    have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ'
    have him : 0 < (-1 / τ).im := by
      rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hτ' (Complex.normSq_pos.2 hτ0)
    have e : g2vS 8 G τ = D (cexp (π * I * τ)) ^ 16 / (κ ^ 16 * 2 ^ 8) := by
      rw [g2vS, hGeq _ him, show -(π * I / (-1 / τ)) = π * I * τ by field_simp]
      field_simp
    rw [e, norm_div, norm_mul, norm_pow, norm_pow, norm_pow]
    have hq : ‖cexp (π * I * τ)‖ ≤ Real.exp (-π) := by
      rw [halfWeight_norm_exp_one]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hb := (hMD _ hq).trans (le_abs_self MD)
    have hκ' : 0 < ‖κ‖ := norm_pos_iff.2 hκ
    gcongr
    norm_num
  have hG0 := eq_zero_of_gamma0Two (k := 8) (by decide) hdiff hT hU hdec hS (by norm_num)
  -- `K = 0` on the punctured disc, then at `0` by continuity
  have hKp : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → K q = 0 := by
    intro q hq0 hq1
    set τ := Complex.log q / (2 * π * I)
    have hτq : cexp (2 * π * I * τ) = q := by
      rw [show 2 * π * I * τ = Complex.log q by simp only [τ]; field_simp, Complex.exp_log hq0]
    have hτ : 0 < τ.im := by
      have : τ.im = -Real.log ‖q‖ / (2 * π) := by
        simp only [τ, Complex.div_im, Complex.log_re, Complex.log_im]
        simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
        field_simp
      rw [this]
      have := Real.log_neg (norm_pos_iff.2 hq0) hq1
      have := Real.pi_pos
      apply div_pos <;> linarith
    have h := hG0 τ hτ
    simp only [hGdef, hτq, mul_eq_zero, Complex.exp_ne_zero, false_or, pow_eq_zero_iff,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h
    exact h
  have hzero : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
      (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → F q = 0) → ∀ q : ℂ, ‖q‖ < 1 → F q = 0 := by
    intro F hF hp q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · have hc : ContinuousAt F 0 := (hF.continuousOn.continuousAt (ball_mem_nhds 0 one_pos))
      have ht : Tendsto (fun n : ℕ ↦ (1 / ((n : ℂ) + 2))) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
        have h2 := this.comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun n ↦ ?_
        simp only [Function.comp_apply]; push_cast; ring_nf
      have hl := hc.tendsto.comp ht
      have hv : ∀ n : ℕ, F (1 / ((n : ℂ) + 2)) = 0 := fun n ↦ by
        apply hp
        · simp only [one_div, ne_eq, inv_eq_zero]; exact_mod_cast (by positivity : (n : ℝ) + 2 ≠ 0)
        · rw [norm_div, norm_one]
          have : ‖(n : ℂ) + 2‖ = n + 2 := by
            rw [show (n : ℂ) + 2 = ((n + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          rw [this, div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      simp only [Function.comp_def, hv] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
    · exact hp q hq0 hq
  have hK0 := hzero K hK hKp
  have hDp : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → D q = 0 := by
    intro q hq0 hq1
    set x := -(Complex.log q / (2 * π * I))
    have hxq : cexp (-(2 * π * I * x)) = q := by
      rw [show -(2 * π * I * x) = Complex.log q by simp only [x]; field_simp, Complex.exp_log hq0]
    have hx : x.im < 0 := by
      have : x.im = Real.log ‖q‖ / (2 * π) := by
        simp only [x, Complex.neg_im, Complex.div_im, Complex.log_re, Complex.log_im]
        simp [Complex.normSq, Complex.mul_re, Complex.mul_im]
        field_simp
      rw [this]
      have := Real.log_neg (norm_pos_iff.2 hq0) hq1
      exact div_neg_of_neg_of_pos this (by positivity)
    have h := hrel x hx
    have hP : ‖cexp (π * I / x)‖ < 1 := by
      have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
      rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]
      have : (π * I / x).re = π * x.im / Complex.normSq x := by
        simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
      rw [this]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (Complex.normSq_pos.2 hx0)
    rw [hK0 _ hP, mul_zero, hxq] at h
    exact h
  exact fun q hq ↦ ⟨hK0 q hq, hzero D hD hDp q hq⟩

end QSeries.Modular
