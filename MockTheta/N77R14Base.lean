module

public import MockTheta.N77R14Const
public import MockTheta.N77R12Near
public import MockTheta.N77R13Grow
public import MockTheta.N77R13Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# v281 Lemma P391: elementary bounds for the contour pieces

On the sector `|arg t| ≤ 45°`: `Re t ≥ (7/10)|t|` (`n77_r14_re_ge`),
`|e^X| ≥ exp(0.34/(k²|t|))` for `X = π²/(20k²t)` (`n77_r14_eX_ge`), and the absorption
`exp(β/(k²|t|)) ≤ C|t|²|e^X|` for `β < 0.34` (`n77_r14_absorb`). Near `z = 0`, for
`|2k²tz| ≤ ε ≤ min(ck/4, 1/(1000k³))`: `|F_r(z)| ≤ (2/c)^k|(q; q)_∞|exp(0.14/(k²|t|))`
(`n77_r14_nearB`, from `n77_r12_near`). Away from `0`: `|Λ_r(W)| ≤ M` on the cone
(`n77_r14_Lam_bound`). Also the kernel on the segment `Re z = 1/2` (`n77_r14_ker_vert`), shifts of
`∫_{(0,∞)}` (`n77_r14_Ioi_shift`) and the product of square roots (`n77_r14_cpow_mul`).
-/

open Complex Finset Set Filter Topology MeasureTheory QSeries.Modular QSeries.Analytic
open MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

lemma n77_r14_re_ge {t : ℂ} (ht : n77_r10_Sec t) : 7 / 10 * ‖t‖ ≤ t.re := by
  have hre := n77_r10_Sec_re ht
  have hi := ht.2
  have h2 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him : t.im ^ 2 ≤ t.re ^ 2 := by nlinarith [abs_nonneg t.im, sq_abs t.im]
  exact (sq_le_sq₀ (by positivity) hre.le).1 (by nlinarith)

lemma n77_r14_X_re (k : ℕ) (t : ℂ) :
    (n77_r10_X k t).re = π ^ 2 * t.re / (20 * k ^ 2 * ‖t‖ ^ 2) := by
  have e : n77_r10_X k t = ((π ^ 2 / (20 * k ^ 2) : ℝ) : ℂ) * t⁻¹ := by
    rw [n77_r10_X]; simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
  rw [e, re_ofReal_mul, inv_re, Complex.normSq_eq_norm_sq]; ring

/-- `|e^X| ≥ exp(0.34/(k²|t|))` on the sector. -/
lemma n77_r14_eX_ge {k : ℕ} (hk : k ≠ 0) {t : ℂ} (ht : n77_r10_Sec t) :
    Real.exp (0.34 / (k ^ 2 * ‖t‖)) ≤ ‖cexp (n77_r10_X k t)‖ := by
  rw [Complex.norm_exp, n77_r14_X_re]
  apply Real.exp_le_exp.2
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hre := n77_r14_re_ge ht
  have hpi := Real.pi_gt_d2
  have hp2 : 9.85 ≤ π ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 6.8 * ‖t‖ ≤ π ^ 2 * t.re := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ k ^ 2 * ‖t‖)
  nlinarith

/-- `e^{−a/T} ≤ 2T²/a²`. -/
lemma n77_r14_exp_neg_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    Real.exp (-(a / T)) ≤ 2 / a ^ 2 * T ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a / T by positivity)
  have h2 : (a / T) ^ 2 / 2 ≤ Real.exp (a / T) := by
    have : 0 ≤ a / T := by positivity
    linarith
  calc Real.exp (-(a / T)) = (Real.exp (a / T))⁻¹ := Real.exp_neg _
    _ ≤ ((a / T) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 2 / a ^ 2 * T ^ 2 := by field_simp

/-- **Absorption**: `exp(β/(k²|t|)) ≤ (2k⁴/(0.34 − β)²)|t|²|e^X|` for `β < 0.34`. -/
lemma n77_r14_absorb {k : ℕ} (hk : k ≠ 0) {t : ℂ} (ht : n77_r10_Sec t) {β : ℝ} (hβ : β < 0.34) :
    Real.exp (β / (k ^ 2 * ‖t‖)) ≤
      2 * k ^ 4 / (0.34 - β) ^ 2 * ‖t‖ ^ 2 * ‖cexp (n77_r10_X k t)‖ := by
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hb : 0 < 0.34 - β := by linarith
  have h1 := n77_r14_eX_ge hk ht
  have h2 := n77_r14_exp_neg_le (a := (0.34 - β) / k ^ 2) (by positivity) hT
  have e : Real.exp (β / (k ^ 2 * ‖t‖)) =
      Real.exp (0.34 / (k ^ 2 * ‖t‖)) * Real.exp (-((0.34 - β) / k ^ 2 / ‖t‖)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e2 : 2 / ((0.34 - β) / k ^ 2) ^ 2 * ‖t‖ ^ 2 = 2 * k ^ 4 / (0.34 - β) ^ 2 * ‖t‖ ^ 2 := by
    field_simp
  rw [e2] at h2
  rw [e]
  calc _ ≤ ‖cexp (n77_r10_X k t)‖ * (2 * k ^ 4 / (0.34 - β) ^ 2 * ‖t‖ ^ 2) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)
    _ = _ := by ring

/-- `|log z| ≤ −log δ + 1 + π` for `δ ≤ |z| ≤ 2`, `δ ≤ 1`. -/
lemma n77_r14_norm_log_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : δ ≤ ‖z‖)
    (h2 : ‖z‖ ≤ 2) : ‖Complex.log z‖ ≤ -Real.log δ + 1 + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  have ha := Complex.abs_arg_le_pi z
  have hl : |Real.log ‖z‖| ≤ -Real.log δ + 1 := by
    rw [abs_le]; constructor
    · have := Real.log_le_log hδ h1; linarith
    · have := Real.log_le_log (by linarith) h2
      have hl2 := Real.log_two_lt_d9
      have hδl : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
      linarith
  linarith

/-- `|Λ_r(W)| ≤ M` on the cone `Re W ≥ (3/10)|W|`, `|W| ≥ ε`. -/
lemma n77_r14_Lam_bound {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℕ, r < k → ∀ W : ℂ, 3 / 10 * ‖W‖ ≤ W.re →
      ε ≤ ‖W‖ → ‖n77_r13_Lam h k r W‖ ≤ M := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨δ, hδ, hδ1, hgap⟩ := n77_r12_num_gap hk hc hε
  set L := -Real.log δ + 1 + π with hLdef
  have hL : 0 ≤ L := by
    have := Real.log_nonpos hδ.le hδ1; have := Real.pi_pos; linarith
  set B0 := ∑ j ∈ range (k - 1),
    ‖(1 / 2 - n77_r12_cw k j) * Complex.log (1 - n77_r12_eta h k ^ (j + 1))‖ with hB0
  have hB0n : 0 ≤ B0 := sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨k * L + B0 + k * L, by positivity, fun r hr W hW hWε ↦ ?_⟩
  have hx : ‖cexp (-(W / k))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re,
      show (W / k) = ((1 / k : ℝ) : ℂ) * W by push_cast; ring, re_ofReal_mul]
    have : 0 ≤ W.re := le_trans (by positivity) hW
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    nlinarith
  have hfac : ∀ j < k,
      ‖Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1))‖ ≤ L := by
    intro j hj
    have hg := hgap 1 ⟨one_ne_zero, by simp⟩ W hW hWε j hj 0 le_rfl
    simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hg
    refine n77_r14_norm_log_le hδ hδ1 hg ((norm_sub_le _ _).trans ?_)
    rw [norm_one, norm_mul, norm_pow, n77_r12_norm_eta, one_pow, mul_one]
    linarith
  have hcw : ∀ j < k, ‖(1 / 2 - n77_r12_cw k j)‖ ≤ 1 := by
    intro j hj
    have e : (1 / 2 - n77_r12_cw k j) = ((1 / 2 - ((j + 1 : ℕ) : ℝ) / k : ℝ) : ℂ) := by
      rw [n77_r12_cw]; push_cast; ring
    have h1 : ((j + 1 : ℕ) : ℝ) / k ≤ 1 := by
      rw [div_le_one hkr]; exact_mod_cast hj
    have h0 : 0 ≤ ((j + 1 : ℕ) : ℝ) / k := by positivity
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hs1 : ‖∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) *
      Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1))‖ ≤ k * L := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range k, L := sum_le_sum fun j hj ↦ by
          rw [norm_mul]
          have := hcw j (mem_range.1 hj); have := hfac j (mem_range.1 hj)
          nlinarith [norm_nonneg (1 / 2 - n77_r12_cw k j)]
      _ = k * L := by rw [sum_const, card_range, nsmul_eq_mul]
  have hs3 : ‖∑ i ∈ range r, Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (i + 1))‖ ≤
      k * L := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range r, L := sum_le_sum fun j hj ↦ hfac j (by
          have := mem_range.1 hj; omega)
      _ = r * L := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ k * L := by gcongr
  rw [n77_r13_Lam]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hs1 (norm_sum_le _ _))) hs3)

/-- **Near `z = 0`**: `|F_r(z)| ≤ (2/c)^k|(q; q)_∞|exp(0.14/(k²|t|))` for `|2k²tz| ≤ ε`. -/
theorem n77_r14_nearB {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ c > 0, c ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ c * k / 4 → ε ≤ 1 / (1000 * k ^ 3) →
      ∀ t : ℂ, n77_r10_Sec t → ‖t‖ ≤ c / (8 * k) → ∀ n r : ℕ, r < k → ∀ z : ℂ,
        0 ≤ (t * z).re → ‖z‖ ≤ ε / (2 * k ^ 2 * ‖t‖) →
        ‖n77_r12_F h k n r t z‖ ≤ (2 / c) ^ k *
          ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
          Real.exp (0.14 / (k ^ 2 * ‖t‖)) := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hkr : (0 : ℝ) < k := by linarith
  obtain ⟨c, hc0, hc1, hnear⟩ := n77_r12_near hk hc
  refine ⟨c, hc0, hc1, fun ε hε hεc hεk t ht htc n r hr z hz hzε ↦ ?_⟩
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have htre := n77_r10_Sec_re ht
  have hre := n77_r14_re_ge ht
  have hz' : ‖z‖ * (2 * k ^ 2 * ‖t‖) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hzε
  have hv : ‖2 * k * t * z‖ = 2 * k * ‖t‖ * ‖z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two]
  have hvk : ‖2 * k * t * z‖ ≤ ε / k := by
    rw [hv, le_div_iff₀ hkr]; nlinarith
  have hsmall : ‖2 * k * t * z‖ + 2 * k * ‖t‖ ≤ c / 2 := by
    have h1 : ε / k ≤ c / 4 := by rw [div_le_iff₀ hkr]; linarith
    have h2 : 2 * k * ‖t‖ ≤ c / 4 := by
      rw [le_div_iff₀ (by positivity)] at htc; nlinarith
    linarith
  refine (hnear t htre n r hr z hz hsmall).trans ?_
  gcongr
  -- the exponent
  have hε1 : ε ≤ 1 / 1000 := hεk.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_le_pow_left₀ (by norm_num)
      hk1 3])
  have hsq : Real.sqrt ‖2 * k * t * z‖ ≤ 1 / (31 * k ^ 2) := by
    have h1 : ‖2 * k * t * z‖ ≤ (1 / (31 * k ^ 2)) ^ 2 := by
      refine hvk.trans ?_
      rw [div_le_iff₀ hkr]
      calc ε ≤ 1 / (1000 * k ^ 3) := hεk
        _ ≤ (1 / (31 * k ^ 2)) ^ 2 * k := by
          rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hkr 4, pow_pos hkr 5]
    calc Real.sqrt ‖2 * k * t * z‖ ≤ Real.sqrt ((1 / (31 * k ^ 2)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / (31 * k ^ 2) := Real.sqrt_sq (by positivity)
  have ht1 : 3 * Real.sqrt ‖2 * k * t * z‖ / t.re ≤ 30 / 217 / (k ^ 2 * ‖t‖) := by
    calc 3 * Real.sqrt ‖2 * k * t * z‖ / t.re ≤ 3 * (1 / (31 * k ^ 2)) / (7 / 10 * ‖t‖) := by
          gcongr
      _ = 30 / 217 / (k ^ 2 * ‖t‖) := by field_simp; ring
  have ht2 : ‖t‖ * k ^ 2 * ‖z‖ ^ 2 / 2 ≤ ε ^ 2 / 8 / (k ^ 2 * ‖t‖) := by
    rw [le_div_iff₀ (by positivity)]
    have : (‖z‖ * (2 * k ^ 2 * ‖t‖)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hz' 2
    nlinarith
  have hfin : 30 / 217 / (k ^ 2 * ‖t‖) + ε ^ 2 / 8 / (k ^ 2 * ‖t‖) ≤ 0.14 / (k ^ 2 * ‖t‖) := by
    rw [← add_div]
    gcongr
    have : ε ^ 2 ≤ (1 / 1000) ^ 2 := pow_le_pow_left₀ hε.le hε1 2
    norm_num at this ⊢; linarith
  linarith

/-- The kernel on `Re z = 1/2`: `|K(½ + iy)| ≤ 1`, `|K(½ + iy) + 1| ≤ 1`. -/
lemma n77_r14_ker_vert (y : ℝ) :
    ‖sumKer (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ 1 ∧ ‖sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1‖ ≤ 1 := by
  have he : cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) + y * I)) =
      ((-Real.exp (-(2 * π * y)) : ℝ) : ℂ) := by
    have : 2 * π * I * (((1 / 2 : ℝ) : ℂ) + y * I) = π * I + ((-(2 * π * y) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← ofReal_exp]; push_cast; ring
  set e := Real.exp (-(2 * π * y))
  have hep : 0 < e := Real.exp_pos _
  have hK : sumKer (((1 / 2 : ℝ) : ℂ) + y * I) = ((-(1 / (1 + e)) : ℝ) : ℂ) := by
    rw [sumKer, he, ← ofReal_one, ← ofReal_sub, ← ofReal_inv]
    congr 1
    rw [show -e - 1 = -(1 + e) by ring, inv_neg, one_div]
  have h1 : 1 / (1 + e) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h0 : 0 < 1 / (1 + e) := by positivity
  rw [hK]
  constructor
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h0]; exact h1
  · rw [← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- `∫_{(0,∞)} f(a + r) dr = ∫_{(a,∞)} f`. -/
lemma n77_r14_Ioi_shift (f : ℝ → ℂ) (a : ℝ) :
    ∫ r in Ioi (0 : ℝ), f (a + r) = ∫ x in Ioi a, f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x ↦ (Ioi a).indicator f x) a]
  congr 1; funext r
  simp only [Set.indicator, Set.mem_Ioi]
  by_cases hr : 0 < r
  · have h2 : a < a + r := by linarith
    simp [hr, h2, add_comm]
  · have h1 : ¬ a < r + a := fun h ↦ hr (by linarith)
    simp [hr, h1]

/-- `(at)^{1/2}(bt)^{1/2} = (ab)^{1/2}t` for `a, b > 0`, `t ≠ 0`. -/
lemma n77_r14_cpow_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℂ} (ht : t ≠ 0) :
    ((a : ℂ) * t) ^ (1 / 2 : ℂ) * ((b : ℂ) * t) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (a * b) : ℝ) : ℂ) * t := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast ha.ne') ht),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hb.ne') ht),
    ← Complex.exp_add, Complex.log_ofReal_mul ha ht, Complex.log_ofReal_mul hb ht,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ha hb), Real.log_mul ha.ne' hb.ne',
    ofReal_exp]
  conv_rhs => rw [← Complex.exp_log ht, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `∫ e^{−b(u − c)²} du = (π/b)^{1/2}`, integrable. -/
lemma n77_r14_gauss {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (-b * (u - c) ^ 2)) ∧
      ∫ u : ℝ, Real.exp (-b * (u - c) ^ 2) = Real.sqrt (π / b) := by
  refine ⟨(integrable_exp_neg_mul_sq hb).comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun u ↦ Real.exp (-b * u ^ 2)) c, integral_gaussian]

/-- `√x ≤ x + 1`. -/
lemma n77_r14_sqrt_le {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

end MockTheta.N77
