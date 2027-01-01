module

public import MockTheta.BlrRadialThm275
public import MockTheta.N60FLemmaP74
public import QSeries.Analytic.FormalToAnalytic
import Mathlib.Tactic

/-!
# The cone sums `P₁`, `P₃` of v85, v93 as values of the formal cone sums

The analytic cone sums `n60f_P1`, `n60f_P3` (`Q = e(w)`, `Im w > 0`) are the values at
`s = e(w/2)` of the formal cone sums `𝒩⁻_{(3,1)}`, `𝒩⁻_{(1,1)}` in `ℂ[[s]]` (`MockTheta.ZS.Nminus`,
`Q = s²`); with `MockTheta.BlrRadial.bld_hasSum_cone` they are `bld_P1an (e(w))` and
`bld_P3an (e(w))`, that is `−½G₁(1; Q)` and `½(1 − G₃(1; Q))` (`n73f_P1_G1`, `n73f_P3_G3`).
-/

@[expose] public section

open Complex Finset Filter Topology PowerSeries
open scoped Real QTheory PowerSeries.DiscreteTopology

noncomputable section

namespace MockTheta.N73

open MockTheta.ZS MockTheta.BlrRadial MockTheta.N60 QSeries.Analytic

/-- The coefficient of the term of `𝒩⁻_{(α₀,1)}` at `p = (ν, n′)`. -/
def n73f_cc (α₀ : ℤ) (p : ℤ × ℤ) : ℂ :=
  if |10 * p.2 + α₀| ≤ |6 * p.1 + 1| then
    (if |10 * p.2 + α₀| < |6 * p.1 + 1| then 1 else 2⁻¹) * ((p.1 + p.2).negOnePow : ℂ)
  else 0

lemma n73f_coneT_eq (α₀ : ℤ) (p : ℤ × ℤ) :
    coneT (K := ℂ) α₀ 1 p = C (n73f_cc α₀ p) * X ^ (coneE α₀ 1 p.1 p.2).toNat := by
  unfold coneT n73f_cc
  split_ifs <;> simp [map_mul]

lemma n73f_coeff_coneT (α₀ : ℤ) (p : ℤ × ℤ) (m : ℕ) :
    coeff m (coneT (K := ℂ) α₀ 1 p) =
      if (coneE α₀ 1 p.1 p.2).toNat = m then n73f_cc α₀ p else 0 := by
  rw [n73f_coneT_eq, coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The exponent bound in the cone: `60e + 2 ≥ X² + Y²`. -/
lemma n73f_coneE_ge {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) (p : ℤ × ℤ)
    (h : |10 * p.2 + α₀| ≤ |6 * p.1 + 1|) :
    (10 * p.2 + α₀) ^ 2 + (6 * p.1 + 1) ^ 2 ≤ 60 * coneE α₀ 1 p.1 p.2 + 2 := by
  have e := coneE_eq α₀ 1 p.1 p.2
  have hs : (10 * p.2 + α₀) ^ 2 ≤ (6 * p.1 + 1) ^ 2 := sq_le_sq.2 h
  rcases hα with rfl | rfl <;> nlinarith

lemma n73f_abs_le_sq (z : ℤ) : |z| ≤ z ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have : 1 ≤ |z| := Int.one_le_abs hz
    rw [← sq_abs]; nlinarith

lemma n73f_coneE_ge_lin {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) (p : ℤ × ℤ)
    (h : |10 * p.2 + α₀| ≤ |6 * p.1 + 1|) :
    |p.1| + |p.2| - 1 ≤ 10 * coneE α₀ 1 p.1 p.2 := by
  have h1 := n73f_coneE_ge hα p h
  have hX := n73f_abs_le_sq (10 * p.2 + α₀)
  have hY := n73f_abs_le_sq (6 * p.1 + 1)
  have a1 : 10 * |p.2| - 3 ≤ |10 * p.2 + α₀| := by
    have := abs_sub_abs_le_abs_sub (10 * p.2) (-α₀)
    rw [abs_mul, sub_neg_eq_add, abs_neg] at this
    rcases hα with rfl | rfl <;> norm_num at this ⊢ <;> linarith
  have a2 : 6 * |p.1| - 1 ≤ |6 * p.1 + 1| := by
    have := abs_sub_abs_le_abs_sub (6 * p.1) (-1)
    rw [abs_mul, sub_neg_eq_add, abs_neg] at this
    norm_num at this ⊢; linarith
  have : 0 ≤ |p.1| := abs_nonneg _
  have : 0 ≤ |p.2| := abs_nonneg _
  linarith

lemma n73f_summable_coneT {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) :
    Summable (coneT (K := ℂ) α₀ 1) := by
  set n : ℤ × ℤ → ℕ := fun q ↦ ((|q.1| + |q.2| - 1) / 10).toNat
  refine summable_of_dvd' (n := n) ?_ fun q ↦ ?_
  · refine tendsto_atTop.2 fun N ↦ ?_
    set B : ℤ := 10 * N + 11
    have hfin : {q : ℤ × ℤ | ¬ N ≤ n q}.Finite := by
      refine ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset fun q hq ↦ ?_
      simp only [Set.mem_ofPred_eq, not_le, n] at hq
      have h1 := abs_nonneg q.1
      have h2 := abs_nonneg q.2
      have : |q.1| + |q.2| - 1 < 10 * ((N : ℤ) + 1) := by omega
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        [linarith [neg_abs_le q.1]; linarith [le_abs_self q.1];
          linarith [neg_abs_le q.2]; linarith [le_abs_self q.2]]
    exact hfin.eventually_cofinite_notMem.mono fun q hq ↦ by simpa using hq
  · rw [n73f_coneT_eq]
    by_cases h : |10 * q.2 + α₀| ≤ |6 * q.1 + 1|
    · refine Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
      have := n73f_coneE_ge_lin hα q h
      simp only [n]
      omega
    · simp [n73f_cc, h]

lemma n73f_hasSum_coeff_Nminus {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) (m : ℕ) :
    HasSum (fun q : ℤ × ℤ ↦ coeff m (coneT (K := ℂ) α₀ 1 q)) (coeff m (Nminus (K := ℂ) α₀ 1)) := by
  have h := (n73f_summable_coneT hα).hasSum
  rw [HasSum, PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h
  have hm := h m
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [hm] with S hS
  rw [Nminus, ← hS, map_sum]

/-- `(−1)^m = (−1)^{|m|}`. -/
lemma n73f_neg_one_zpow (m : ℤ) : (-1 : ℂ) ^ m = (-1) ^ m.natAbs := by
  rcases m with n | n
  · simp
  · rw [zpow_negSucc, Int.natAbs_negSucc, ← inv_pow, inv_neg, inv_one]

/-- The term of the cone sum, as a function of `w` (`Q = e(w)`, `s = e(w/2)`). -/
lemma n73f_cone_term {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) (w : ℂ) (q : ℤ × ℤ) :
    n73f_cc α₀ q * cexp (π * I * w) ^ (coneE α₀ 1 q.1 q.2).toNat =
      (V209.half3 |(10 * q.2 + α₀ : ℝ)| |(6 * q.1 + 1 : ℝ)| : ℂ) * (-1 : ℂ) ^ (q.2 + q.1) *
        cexp (2 * π * I * w * (((3 * q.1 ^ 2 + q.1) - (5 * q.2 ^ 2 + α₀ * q.2) : ℝ) / 2)) := by
  have cX : |(10 * q.2 + α₀ : ℝ)| = ((|10 * q.2 + α₀| : ℤ) : ℝ) := by push_cast; rfl
  have cY : |(6 * q.1 + 1 : ℝ)| = ((|6 * q.1 + 1| : ℤ) : ℝ) := by push_cast; rfl
  unfold n73f_cc V209.half3
  rw [cX, cY]
  simp only [Int.cast_lt, Int.cast_inj]
  by_cases h : |10 * q.2 + α₀| ≤ |6 * q.1 + 1|
  · have he := n73f_coneE_ge hα q h
    have he0 : 0 ≤ coneE α₀ 1 q.1 q.2 := by nlinarith [sq_nonneg (10 * q.2 + α₀)]
    have hexp : cexp (π * I * w) ^ (coneE α₀ 1 q.1 q.2).toNat =
        cexp (2 * π * I * w * (((3 * q.1 ^ 2 + q.1) - (5 * q.2 ^ 2 + α₀ * q.2) : ℝ) / 2)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have : (((coneE α₀ 1 q.1 q.2).toNat : ℕ) : ℂ) = ((coneE α₀ 1 q.1 q.2 : ℤ) : ℂ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg he0]
      rw [this, coneE]; push_cast; ring
    have hsign : ((q.1 + q.2).negOnePow : ℂ) = (-1 : ℂ) ^ (q.2 + q.1) := by
      rw [Int.coe_negOnePow, n73f_neg_one_zpow, add_comm]
    rw [ite_eq_left h, hexp, hsign]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | (push_cast; ring)
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | (push_cast; ring)

/-- The absolute convergence of the cone sum at `s = e(w/2)`, `Im w > 0`. -/
lemma n73f_summable_cone_norm {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) {w : ℂ} (hw : 0 < w.im) :
    Summable fun q : ℤ × ℤ ↦ ‖n73f_cc α₀ q‖ * ‖cexp (π * I * w)‖ ^ (coneE α₀ 1 q.1 q.2).toNat := by
  have hn : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have hg := (MockTheta.ZwegersS.summable_gauss2 (δ := w.im / 60) (by positivity)
    (s₁ := 6) (s₂ := 10) (by norm_num) (by norm_num) 1 α₀).mul_left
      (Real.exp (π * w.im / 30))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hg
  have hu : ‖((q.1 + q.2).negOnePow : ℂ)‖ = 1 := by
    rw [Int.coe_negOnePow, norm_pow, norm_neg, norm_one, one_pow]
  unfold n73f_cc
  split_ifs with h h'
  · rw [norm_mul, norm_one, one_mul, hu, one_mul, hn, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have he := n73f_coneE_ge hα q h
    have he0 : 0 ≤ coneE α₀ 1 q.1 q.2 := by nlinarith [sq_nonneg (10 * q.2 + α₀)]
    have : (((coneE α₀ 1 q.1 q.2).toNat : ℕ) : ℝ) = ((coneE α₀ 1 q.1 q.2 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg he0]
    rw [this]
    have he' : ((10 * q.2 + α₀ : ℤ) : ℝ) ^ 2 + ((6 * q.1 + 1 : ℤ) : ℝ) ^ 2 ≤
        60 * (coneE α₀ 1 q.1 q.2 : ℝ) + 2 := by exact_mod_cast he
    push_cast at he'
    have hpi : 0 < π * w.im := by positivity
    nlinarith
  · rw [norm_mul, hn, ← Real.exp_nat_mul]
    rw [hu, norm_inv, Complex.norm_ofNat, mul_one]
    calc 2⁻¹ * Real.exp (↑(coneE α₀ 1 q.1 q.2).toNat * -(π * w.im)) ≤
          Real.exp (↑(coneE α₀ 1 q.1 q.2).toNat * -(π * w.im)) := by
          have := Real.exp_pos (↑(coneE α₀ 1 q.1 q.2).toNat * -(π * w.im)); linarith
      _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have he := n73f_coneE_ge hα q h
        have he0 : 0 ≤ coneE α₀ 1 q.1 q.2 := by nlinarith [sq_nonneg (10 * q.2 + α₀)]
        have : (((coneE α₀ 1 q.1 q.2).toNat : ℕ) : ℝ) = ((coneE α₀ 1 q.1 q.2 : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg he0]
        rw [this]
        have he' : ((10 * q.2 + α₀ : ℤ) : ℝ) ^ 2 + ((6 * q.1 + 1 : ℤ) : ℝ) ^ 2 ≤
            60 * (coneE α₀ 1 q.1 q.2 : ℝ) + 2 := by exact_mod_cast he
        push_cast at he'
        have hpi : 0 < π * w.im := by positivity
        nlinarith
  · simp only [norm_zero, zero_mul]; positivity

/-- **The formal cone sum evaluates to the analytic one**: for `Im w > 0` and `s = e(w/2)`,
`Σ_m [s^m]𝒩⁻_{(α₀,1)}·s^m = Σ_{(ν,n′)} c·s^{e(ν,n′)}`. -/
lemma n73f_hasSum_cone {α₀ : ℤ} (hα : α₀ = 1 ∨ α₀ = 3) {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun m : ℕ ↦ coeff m (Nminus (K := ℂ) α₀ 1) * cexp (π * I * w) ^ m)
      (∑' q : ℤ × ℤ, n73f_cc α₀ q * cexp (π * I * w) ^ (coneE α₀ 1 q.1 q.2).toNat) := by
  set p : ℤ × ℤ → Polynomial ℂ := fun q ↦
    Polynomial.monomial (coneE α₀ 1 q.1 q.2).toNat (n73f_cc α₀ q)
  have hf : ∀ m, HasSum (fun q ↦ (p q).coeff m) (PowerSeries.coeff m (Nminus (K := ℂ) α₀ 1)) := by
    intro m
    refine (n73f_hasSum_coeff_Nminus hα m).congr_fun fun q ↦ ?_
    rw [n73f_coeff_coneT]
    exact Polynomial.coeff_monomial_apply
  have hs : Summable fun x : (ℤ × ℤ) × ℕ ↦ ‖(p x.1).coeff x.2‖ * ‖cexp (π * I * w)‖ ^ x.2 := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun q ↦ summable_of_ne_finset_zero (s := {(coneE α₀ 1 q.1 q.2).toNat})
      fun m hm ↦ ?_, ?_⟩
    · simp only [Finset.mem_singleton] at hm
      simp [p, Ne.symm hm]
    · refine (n73f_summable_cone_norm hα hw).congr fun q ↦ ?_
      rw [tsum_eq_single (coneE α₀ 1 q.1 q.2).toNat fun m hm ↦ by
        simp [p, Ne.symm hm]]
      simp [p]
  have h := (hasSum_coeff_mul_pow hf hs).1
  convert h using 1
  refine tsum_congr fun q ↦ ?_
  simp [p, Polynomial.eval_monomial]

/-- **`P₁ = −½G₁(1; Q)`** (via the formal cone sum and `bld_hasSum_cone`), for `Im w > 0`. -/
theorem n73f_P1_G1 {w : ℂ} (hw : 0 < w.im) :
    n60f_P1 w = bld_P1an (cexp (2 * π * I * w)) := by
  have hs : ‖cexp (π * I * w) ^ 2‖ < 1 := by
    rw [← Complex.exp_nat_mul, Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [Nat.cast_ofNat, mul_re, re_ofNat, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, zero_mul, mul_im, add_zero, zero_sub, mul_neg, im_ofNat, zero_add,
      sub_zero, Left.neg_neg_iff, Nat.ofNat_pos, mul_pos_iff_of_pos_left]
    positivity
  have h1 := (bld_hasSum_cone hs).1
  have h2 := n73f_hasSum_cone (Or.inr rfl) hw
  have e2 : cexp (π * I * w) ^ 2 = cexp (2 * π * I * w) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e2] at h1
  rw [h1.unique h2, n60f_P1]
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n73f_cone_term (Or.inr rfl) w]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  push_cast; ring_nf

/-- **`P₃ = ½(1 − G₃(1; Q))`**, for `Im w > 0`. -/
theorem n73f_P3_G3 {w : ℂ} (hw : 0 < w.im) :
    n60f_P3 w = bld_P3an (cexp (2 * π * I * w)) := by
  have hs : ‖cexp (π * I * w) ^ 2‖ < 1 := by
    rw [← Complex.exp_nat_mul, Complex.norm_exp, ← Real.exp_zero]
    refine Real.exp_lt_exp.2 ?_
    simp only [Nat.cast_ofNat, mul_re, re_ofNat, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, zero_mul, mul_im, add_zero, zero_sub, mul_neg, im_ofNat, zero_add,
      sub_zero, Left.neg_neg_iff, Nat.ofNat_pos, mul_pos_iff_of_pos_left]
    positivity
  have h1 := (bld_hasSum_cone hs).2
  have h2 := n73f_hasSum_cone (Or.inl rfl) hw
  have e2 : cexp (π * I * w) ^ 2 = cexp (2 * π * I * w) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e2] at h1
  rw [h1.unique h2, n60f_P3]
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n73f_cone_term (Or.inl rfl) w]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  push_cast; ring_nf

end MockTheta.N73
