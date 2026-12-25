module

public import QSeries.ClassNumber.LambdaHatLimit
import Mathlib.Tactic

/-!
# The S-law `Ψ̂(−1/τ) = τ²Ψ̂(τ)` of the completed `|a − b|`-series

* `tendsto_psiEpsTerm`: `φ_ε(a, b)q^{ab} → L(a, b)q^{ab}` for `b ≠ 0` (`y = √v(b/ε − εa) → ±∞`);
* `tendsto_tsum_offLine`: dominated convergence off the isotropic line (`norm_psiEpsTerm_le`);
* `tsum_offLine_limTerm`: `Σ_{b≠0} L q^{ab} = Σ_{b≠0} T q^{ab}` (antisymmetry `dCoef_swap`);
* `tendsto_line`: `Σ_a [φ_ε(a, 0) − T(a, 0)] → −1/12 − 1/(4πv)`;
* `tendsto_psiEps`: **`Ψ̂_ε(τ) → Ψ̂(τ)`** as `ε → 0⁺`;
* `psiHat_S`: **`Ψ̂(−1/τ) = τ²Ψ̂(τ)`**, from `psiEps_S`.
-/

@[expose] public section

noncomputable section

open Complex Real Filter Topology QSeries.Indefinite QSeries.IndefTwo

namespace QSeries.ClassNumber

/-! ### Pointwise limits off the isotropic line -/

lemma tendsto_mul_nhdsGT (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * c) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun ε : ℝ ↦ ε * c) (𝓝 0) (𝓝 (0 * c)) := tendsto_id.mul_const _
  rw [zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma tendsto_erfE_Y {v : ℝ} (hv : 0 < v) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Tendsto (fun ε : ℝ ↦ erfE (√v * ((b : ℝ) / ε - ε * a))) (𝓝[>] 0)
      (𝓝 (Real.sign (b : ℝ))) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h2 := (tendsto_mul_nhdsGT (a : ℝ)).neg
  rw [neg_zero] at h2
  rcases lt_or_gt_of_ne hb with h | h
  · have hb' : (b : ℝ) < 0 := by exact_mod_cast h
    have h1 : Tendsto (fun ε : ℝ ↦ (b : ℝ) * ε⁻¹) (𝓝[>] 0) atBot :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hb'
    have h3 := (h1.atBot_add h2).const_mul_atBot hs
    rw [Real.sign_of_neg hb']
    refine (tendsto_erfE_atBot.comp h3).congr fun ε ↦ ?_
    simp [div_eq_mul_inv, sub_eq_add_neg]
  · have hb' : (0 : ℝ) < b := by exact_mod_cast h
    have h1 : Tendsto (fun ε : ℝ ↦ (b : ℝ) * ε⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hb'
    have h3 := (h1.atTop_add h2).const_mul_atTop hs
    rw [Real.sign_of_pos hb']
    refine (tendsto_erfE_atTop.comp h3).congr fun ε ↦ ?_
    simp [div_eq_mul_inv, sub_eq_add_neg]

lemma tendsto_gauss_Y {v : ℝ} (hv : 0 < v) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (1 + ε ^ 2) / (4 * π * ε * √v) *
      rexp (-π * (√v * ((b : ℝ) / ε - ε * a)) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hpv : 0 < π * v := mul_pos pi_pos hv
  set C := rexp (2 * π * v * ((a : ℝ) * b)) / (4 * π * √v) / (π * v)
  have hup : Tendsto (fun ε : ℝ ↦ C * ((1 + ε ^ 2) * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ ↦ C * ((1 + ε ^ 2) * ε) := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hM := M_ge_inv hε a b hb
    have e : -π * (√v * ((b : ℝ) / ε - ε * a)) ^ 2 =
        -(π * v) * (ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2) + 2 * π * v * ((a : ℝ) * b) := by
      rw [mul_pow, Real.sq_sqrt hv.le]
      have := sq_add_two_mul hε.ne' (a : ℝ) b
      nlinarith
    rw [e, Real.exp_add]
    have h1 : rexp (-(π * v) * (ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2)) ≤
        rexp (-(π * v / ε ^ 2)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hM hpv.le
      have : π * v * (1 / ε ^ 2) = π * v / ε ^ 2 := by ring
      linarith
    have h2 := inv_mul_exp_le hε hpv
    calc (1 + ε ^ 2) / (4 * π * ε * √v) *
          (rexp (-(π * v) * (ε ^ 2 * (a : ℝ) ^ 2 + (b : ℝ) ^ 2 / ε ^ 2)) *
            rexp (2 * π * v * ((a : ℝ) * b)))
        ≤ (1 + ε ^ 2) / (4 * π * ε * √v) * (rexp (-(π * v / ε ^ 2)) *
            rexp (2 * π * v * ((a : ℝ) * b))) := by gcongr
      _ = (1 + ε ^ 2) * rexp (2 * π * v * ((a : ℝ) * b)) / (4 * π * √v) *
            (1 / ε * rexp (-(π * v / ε ^ 2))) := by field_simp
      _ ≤ (1 + ε ^ 2) * rexp (2 * π * v * ((a : ℝ) * b)) / (4 * π * √v) * (ε / (π * v)) := by
          gcongr
      _ = C * ((1 + ε ^ 2) * ε) := by simp only [C]; field_simp

/-- `φ_ε(a, b)q^{ab} → L(a, b)q^{ab}` as `ε → 0⁺`, for `b ≠ 0`. -/
theorem tendsto_psiEpsTerm (τ : ℂ) (hτ : 0 < τ.im) {p : ℤ × ℤ} (hb : p.2 ≠ 0) :
    Tendsto (fun ε ↦ psiEpsTerm ε τ p) (𝓝[>] 0) (𝓝 (limTerm τ p)) := by
  have hE := tendsto_erfE_Y hτ p.1 hb
  have hG := tendsto_gauss_Y hτ p.1 hb
  have hc : Tendsto (fun ε ↦ psiEpsCoef ε τ.im p.1 p.2) (𝓝[>] 0)
      (𝓝 (limCoef τ.im p.1 p.2)) := by
    have := ((((tendsto_const_nhds (x := erfE (√τ.im * ((p.1 : ℝ) - p.2)))).add hE).const_mul
      ((p.1 : ℝ) - p.2)).div_const 2).add
      (tendsto_const_nhds (x := rexp (-π * τ.im * ((p.1 : ℝ) - p.2) ^ 2) / (2 * π * √τ.im)))
      |>.sub hG
    rw [sub_zero] at this
    exact this
  exact ((continuous_ofReal.tendsto _).comp hc).mul_const _

/-! ### Dominated convergence off the isotropic line -/

lemma norm_limTerm_le (τ : ℂ) (hτ : 0 < τ.im) {p : ℤ × ℤ} (hb : p.2 ≠ 0) :
    ‖limTerm τ p‖ ≤ boundK τ.im * gaugeAB (π * τ.im / 4) p := by
  refine le_of_tendsto (tendsto_norm.comp (tendsto_psiEpsTerm τ hτ hb)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact norm_psiEpsTerm_le hε.1 hε.2.le τ hτ hb

lemma summable_offLine_limTerm (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (offLine.indicator (limTerm τ)) := by
  refine Summable.of_norm_bounded ((summable_gaugeAB (κ := π * τ.im / 4) (by positivity)).mul_left
    (boundK τ.im)) fun p ↦ ?_
  by_cases hp : p ∈ offLine
  · rw [Set.indicator_of_mem hp]; exact norm_limTerm_le τ hτ hp
  · rw [Set.indicator_of_notMem hp, norm_zero]
    have : 0 ≤ boundK τ.im := by simp only [boundK]; positivity
    exact mul_nonneg this (by simp only [gaugeAB]; positivity)

/-- **Dominated convergence off the isotropic line.** -/
theorem tendsto_tsum_offLine (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun ε ↦ ∑' p, offLine.indicator (psiEpsTerm ε τ) p) (𝓝[>] 0)
      (𝓝 (∑' p, offLine.indicator (limTerm τ) p)) := by
  refine tendsto_tsum_of_dominated_convergence
    ((summable_gaugeAB (κ := π * τ.im / 4) (by positivity)).mul_left
    (boundK τ.im)) (fun p ↦ ?_) ?_
  · by_cases hp : p ∈ offLine
    · simp only [Set.indicator_of_mem hp]; exact tendsto_psiEpsTerm τ hτ hp
    · simp only [Set.indicator_of_notMem hp]; exact tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε p
    by_cases hp : p ∈ offLine
    · rw [Set.indicator_of_mem hp]; exact norm_psiEpsTerm_le hε.1 hε.2.le τ hτ hp
    · rw [Set.indicator_of_notMem hp, norm_zero]
      have : 0 ≤ boundK τ.im := by simp only [boundK]; positivity
      exact mul_nonneg this (by simp only [gaugeAB]; positivity)

/-! ### Antisymmetry -/

/-- `D(a, b) = [b ≠ 0]·(½(a − b)sgn b + ½|a − b|·[ab ≤ 0])`, the difference `L − T` off the line. -/
def dCoef (a b : ℤ) : ℝ :=
  if b = 0 then 0 else
    ((a : ℝ) - b) * Real.sign (b : ℝ) / 2 + (if a * b ≤ 0 then |(a : ℝ) - b| / 2 else 0)

lemma limCoef_sub_psiCoef (v : ℝ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    limCoef v a b - psiCoef v a b = dCoef a b := by
  rw [limCoef, psiCoef, dCoef, ite_eq_right_of_eq_false _ _ (eq_false hb)]
  split_ifs <;> ring

/-- `D(b, a) = −D(a, b)`. -/
theorem dCoef_swap (a b : ℤ) : dCoef b a = -dCoef a b := by
  unfold dCoef
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · have h1 : (a : ℝ) < 0 := by exact_mod_cast ha
    have h2 : (b : ℝ) < 0 := by exact_mod_cast hb
    have : ¬ a * b ≤ 0 := not_le.2 (Int.mul_pos_of_neg_of_neg ha hb)
    have : ¬ b * a ≤ 0 := not_le.2 (Int.mul_pos_of_neg_of_neg hb ha)
    simp [ha.ne, hb.ne, Real.sign_of_neg h1, Real.sign_of_neg h2, *]; ring
  · have h1 : (a : ℝ) < 0 := by exact_mod_cast ha
    simp [ha.ne, Real.sign_of_neg h1, abs_of_neg h1]; ring
  · have h1 : (a : ℝ) < 0 := by exact_mod_cast ha
    have h2 : (0 : ℝ) < b := by exact_mod_cast hb
    have : a * b ≤ 0 := (Int.mul_neg_of_neg_of_pos ha hb).le
    have : b * a ≤ 0 := (Int.mul_neg_of_pos_of_neg hb ha).le
    simp [ha.ne, hb.ne', Real.sign_of_neg h1, Real.sign_of_pos h2, *,
      abs_of_neg (by linarith : (a : ℝ) - b < 0), abs_of_pos (by linarith : (b : ℝ) - a > 0)]
    ring
  · have h2 : (b : ℝ) < 0 := by exact_mod_cast hb
    simp [hb.ne, Real.sign_of_neg h2, abs_of_neg h2]; ring
  · simp
  · have h2 : (0 : ℝ) < b := by exact_mod_cast hb
    simp [hb.ne', Real.sign_of_pos h2, abs_of_pos h2]; ring
  · have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (b : ℝ) < 0 := by exact_mod_cast hb
    have : a * b ≤ 0 := (Int.mul_neg_of_pos_of_neg ha hb).le
    have : b * a ≤ 0 := (Int.mul_neg_of_neg_of_pos hb ha).le
    simp [ha.ne', hb.ne, Real.sign_of_pos h1, Real.sign_of_neg h2, *,
      abs_of_pos (by linarith : (a : ℝ) - b > 0), abs_of_neg (by linarith : (b : ℝ) - a < 0)]
    ring
  · have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    simp [ha.ne', Real.sign_of_pos h1, abs_of_pos h1]; ring
  · have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (0 : ℝ) < b := by exact_mod_cast hb
    have : ¬ a * b ≤ 0 := not_le.2 (Int.mul_pos ha hb)
    have : ¬ b * a ≤ 0 := not_le.2 (Int.mul_pos hb ha)
    simp [ha.ne', hb.ne', Real.sign_of_pos h1, Real.sign_of_pos h2, *]; ring

lemma qab_swap (τ : ℂ) (p : ℤ × ℤ) : qab τ p.swap = qab τ p := by
  simp only [qab, Prod.fst_swap, Prod.snd_swap, mul_comm p.2 p.1]

lemma offLine_sub_eq (τ : ℂ) (p : ℤ × ℤ) :
    offLine.indicator (limTerm τ) p - offLine.indicator (psiTerm τ) p =
      (dCoef p.1 p.2 : ℂ) * qab τ p := by
  by_cases hp : p ∈ offLine
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, limTerm, psiTerm, ← sub_mul,
      ← ofReal_sub, limCoef_sub_psiCoef _ _ hp]
  · have hp' : p.2 = 0 := by simpa [offLine] using hp
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, dCoef,
      ite_eq_left_of_eq_true _ _ (eq_true hp')]
    simp

/-- **Antisymmetry**: `Σ_{b≠0} L(a, b) q^{ab} = Σ_{b≠0} T(a, b) q^{ab}`. -/
theorem tsum_offLine_limTerm (τ : ℂ) (hτ : 0 < τ.im) :
    ∑' p, offLine.indicator (limTerm τ) p = ∑' p, offLine.indicator (psiTerm τ) p := by
  set D : ℤ × ℤ → ℂ := fun p ↦ (dCoef p.1 p.2 : ℂ) * qab τ p
  have hD : ∑' p, D p = 0 := by
    have h1 : ∑' p, D (Equiv.prodComm ℤ ℤ p) = ∑' p, D p := (Equiv.prodComm ℤ ℤ).tsum_eq D
    have h2 : ∀ p, D (Equiv.prodComm ℤ ℤ p) = -D p := fun p ↦ by
      simp only [D, Equiv.prodComm_apply]
      rw [qab_swap, Prod.fst_swap, Prod.snd_swap, dCoef_swap]
      push_cast; ring
    simp only [h2, tsum_neg] at h1
    have : (2 : ℂ) * ∑' p, D p = 0 := by linear_combination -h1
    simpa using this
  have hs1 := summable_offLine_limTerm τ hτ
  have hs2 := (summable_norm_psiTerm τ hτ).of_norm.indicator offLine
  have := hs1.tsum_sub hs2
  rw [← sub_eq_zero, ← this, ← hD]
  exact tsum_congr fun p ↦ offLine_sub_eq τ p

/-! ### The isotropic line -/

lemma qab_line (τ : ℂ) (a : ℤ) : qab τ (a, 0) = 1 := by
  simp [qab]

lemma line_coef {ε v : ℝ} (hε : 0 < ε) (hv : 0 < v) (a : ℤ) :
    psiEpsCoef ε v a 0 - psiCoef v a 0 = isoTerm (ε * √v) a / 2 +
      (1 - ε ^ 2) / (4 * π * (ε * √v)) * rexp (-π * (ε * √v) ^ 2 * (a : ℝ) ^ 2) := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have e1 : erfE (√v * (((0 : ℤ) : ℝ) / ε - ε * a)) = -erfE ((ε * √v) * a) := by
    rw [← erfE_neg]; congr 1; push_cast; ring
  have e2 : rexp (-π * (√v * (((0 : ℤ) : ℝ) / ε - ε * a)) ^ 2) =
      rexp (-π * (ε * √v) ^ 2 * (a : ℝ) ^ 2) := by
    congr 1; push_cast; ring
  have e3 : (a : ℝ) * erfE ((ε * √v) * a) = |(a : ℝ)| * erfE ((ε * √v) * |(a : ℝ)|) :=
    mul_erfE_eq_abs _ _
  rw [psiEpsCoef, psiCoef, isoTerm, e1, e2, ite_eq_left_of_eq_true _ _ (eq_true (by simp))]
  have e4 : (a : ℝ) * (erfE (√v * ((a : ℝ) - ((0 : ℤ) : ℝ))) + -erfE (ε * √v * a)) / 2 =
      (a : ℝ) * erfE (√v * ((a : ℝ) - ((0 : ℤ) : ℝ))) / 2 - |(a : ℝ)| *
        erfE ((ε * √v) * |(a : ℝ)|) / 2 := by rw [← e3]; ring
  simp only [Int.cast_zero, sub_zero] at e4 ⊢
  rw [e4]
  field_simp
  ring

/-- The line sum in closed form, `s = ε√v`. -/
lemma tsum_line_eq {ε : ℝ} (hε : 0 < ε) (τ : ℂ) (hτ : 0 < τ.im) :
    ∑' a : ℤ, psiEpsTerm ε τ (a, 0) - ∑' a : ℤ, psiTerm τ (a, 0) =
      (((∑' a, isoTerm (ε * √τ.im) a + 1 / (2 * π * (ε * √τ.im) ^ 2)) / 2 +
        (1 - ε ^ 2) / (4 * π) * ((∑' a : ℤ, rexp (-π * (ε * √τ.im) ^ 2 * (a : ℝ) ^ 2) -
          1 / (ε * √τ.im)) / (ε * √τ.im)) - 1 / (4 * π * τ.im) : ℝ) : ℂ) := by
  set v := τ.im
  have hs : 0 < ε * √v := mul_pos hε (Real.sqrt_pos.2 hτ)
  have hinj : Function.Injective fun a : ℤ ↦ (a, (0 : ℤ)) := fun x y h ↦ by simpa using h
  have s1 : Summable fun a : ℤ ↦ psiEpsTerm ε τ (a, 0) :=
    (summable_psiEpsTerm hε τ hτ).comp_injective hinj
  have s2 : Summable fun a : ℤ ↦ psiTerm τ (a, 0) :=
    (summable_norm_psiTerm τ hτ).of_norm.comp_injective hinj
  rw [← s1.tsum_sub s2]
  have e : ∀ a : ℤ, psiEpsTerm ε τ (a, 0) - psiTerm τ (a, 0) =
      ((isoTerm (ε * √v) a / 2 + (1 - ε ^ 2) / (4 * π * (ε * √v)) *
        rexp (-π * (ε * √v) ^ 2 * (a : ℝ) ^ 2) : ℝ) : ℂ) := fun a ↦ by
    rw [psiEpsTerm, psiTerm, qab_line, mul_one, mul_one, ← ofReal_sub, line_coef hε hτ]
  simp only [e]
  rw [← ofReal_tsum]
  congr 1
  have t1 := summable_isoTerm hs
  have t2 := summable_exp_int_sq (c := π * (ε * √v) ^ 2) (by positivity)
  have t2' : Summable fun a : ℤ ↦ rexp (-π * (ε * √v) ^ 2 * (a : ℝ) ^ 2) :=
    t2.congr fun a ↦ by ring_nf
  rw [(t1.div_const 2).tsum_add (t2'.mul_left _), tsum_div_const, tsum_mul_left]
  have hv2 : √v ^ 2 = v := Real.sq_sqrt hτ.le
  generalize ∑' a, isoTerm (ε * √v) a = S1
  generalize ∑' a : ℤ, rexp (-π * (ε * √v) ^ 2 * (a : ℝ) ^ 2) = S2
  field_simp
  linear_combination (4 * ε ^ 2) * hv2

lemma tendsto_mul_sqrt_nhdsGT {v : ℝ} (hv : 0 < v) :
    Tendsto (fun ε : ℝ ↦ ε * √v) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_mul_nhdsGT _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact mul_pos hε (Real.sqrt_pos.2 hv)

/-- **The isotropic line**: `Σ_a [φ_ε(a, 0) − T(a, 0)] → −1/12 − 1/(4πv)` as `ε → 0⁺`. -/
theorem tendsto_line (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun ε ↦ ∑' a : ℤ, psiEpsTerm ε τ (a, 0) - ∑' a : ℤ, psiTerm τ (a, 0)) (𝓝[>] 0)
      (𝓝 (((-1 / 12 - 1 / (4 * π * τ.im)) : ℝ) : ℂ)) := by
  have hs := tendsto_mul_sqrt_nhdsGT hτ
  have h1 := tendsto_tsum_isoTerm.comp hs
  have h2 := tendsto_theta_sub.comp hs
  have h3 : Tendsto (fun ε : ℝ ↦ (1 - ε ^ 2) / (4 * π)) (𝓝[>] 0) (𝓝 ((1 - 0 ^ 2) / (4 * π))) := by
    have : Continuous fun ε : ℝ ↦ (1 - ε ^ 2) / (4 * π) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ((h1.div_const 2).add (h3.mul h2)).sub_const (1 / (4 * π * τ.im))
  have h' := (continuous_ofReal.tendsto _).comp h
  have hval : (-1 / 6 / 2 + (1 - 0 ^ 2) / (4 * π) * 0 - 1 / (4 * π * τ.im) : ℝ) =
      -1 / 12 - 1 / (4 * π * τ.im) := by ring
  rw [hval] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [tsum_line_eq hε τ hτ]
  rfl

/-! ### The limit and the S-law -/

/-- **`Ψ̂_ε → Ψ̂`** as `ε → 0⁺`. -/
theorem tendsto_psiEps (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun ε ↦ psiEps ε τ) (𝓝[>] 0) (𝓝 (psiHat τ)) := by
  have h := ((tendsto_tsum_offLine τ hτ).add (tendsto_line τ hτ)).add_const
    (∑' a : ℤ, psiTerm τ (a, 0))
  have hval : ∑' p, offLine.indicator (limTerm τ) p +
      (((-1 / 12 - 1 / (4 * π * τ.im)) : ℝ) : ℂ) + ∑' a : ℤ, psiTerm τ (a, 0) = psiHat τ := by
    rw [tsum_offLine_limTerm τ hτ, psiHat,
      tsum_eq_offLine_add (summable_norm_psiTerm τ hτ).of_norm]
    push_cast; ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [psiEps, tsum_eq_offLine_add (summable_psiEpsTerm hε τ hτ)]
  ring

/-- **The S-law of the completed `|a − b|`-series**: `Ψ̂(−1/τ) = τ²Ψ̂(τ)` for `τ ∈ ℍ`. -/
theorem psiHat_S (τ : ℂ) (hτ : 0 < τ.im) : psiHat (-1 / τ) = τ ^ 2 * psiHat τ := by
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; positivity
  refine tendsto_nhds_unique (tendsto_psiEps (-1 / τ) hτ') ?_
  refine ((tendsto_psiEps τ hτ).const_mul (τ ^ 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (psiEps_S hε τ hτ).symm

end QSeries.ClassNumber
