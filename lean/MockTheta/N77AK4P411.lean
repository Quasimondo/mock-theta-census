module

public import MockTheta.N77AK4P410
public import MockTheta.N77AK4LValues
public import QSeries.Analytic.BinomialRemainder
import Mathlib.Tactic

/-!
# v289 Lemma P411 (2): the explicit Gevrey-1 bound

For real `x > 0` and `J ≥ 2`,
`|H_{W₂}(x) − f̂_J(πi/x)| ≤ √2·J!(12/(πx))^J(12/π²)(L_{|T|}(J+1) + 12(J+1)/(πx)·L_{|T|}(J+2))`
(`n77_ak4_gevrey`); for `J = 2K` this is the bound `B_K(x)` of the text (`n77_ak4_P411_two`).
Proof as in the text: the integral of `n77_ak4_Hint` with the alternating binomial remainders
of `(1 + w)^{−1/2}`, `(1 + w)^{−3/2}` (`QSeries.Analytic.abs_binRem_le`), the remainder
integrals bounded termwise by the `K₀` moments (`QSeries.Analytic.integral_rpow_besselKZero`);
the coefficients are identified with `f̂_m(πi)^m` by uniqueness of the expansion at `x = ∞`
(Lemma P411 (1), `n77_ak3_P411_one`), not by a ray deformation.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Finset
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- **Termwise bound**:
`∫₀^∞ t^{2K+1}|Σ_n c_n K₀(π|n|t/12)| dt ≤ 4^K K!²(12/π)^{2K+2}Σ|c_n|/|n|^{2K+2}`
when `c_0 = 0` and the right side converges. -/
theorem n77_ak4_termwise (c : ℤ → ℂ) (hc0 : c 0 = 0) (K : ℕ)
    (hs : Summable fun n : ℤ ↦ ‖c n‖ / |(n : ℝ)| ^ (2 * K + 2)) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * K + 1) *
        ‖∑' n : ℤ, c n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖ ≤
      4 ^ K * (K ! : ℝ) ^ 2 * (12 / π) ^ (2 * K + 2) *
        ∑' n : ℤ, ‖c n‖ / |(n : ℝ)| ^ (2 * K + 2) := by
  set F : ℤ → ℝ → ℝ := fun n t ↦ ‖c n‖ * (t ^ (2 * K + 1) * besselKZero (π * |(n : ℝ)| / 12 * t))
  set v : ℤ → ℝ := fun n ↦ 4 ^ K * (K ! : ℝ) ^ 2 * (12 / π) ^ (2 * K + 2) *
    (‖c n‖ / |(n : ℝ)| ^ (2 * K + 2))
  have hF : ∀ n, IntegrableOn (F n) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), F n t = v n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, v, hc0]
    have ha : 0 < π * |(n : ℝ)| / 12 := by
      have : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
      positivity
    refine ⟨(integrableOn_rpow_besselKZero ha K).const_mul _, ?_⟩
    simp only [F, v]
    rw [integral_const_mul, integral_rpow_besselKZero ha K]
    have : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    rw [div_pow, div_pow, mul_pow]
    field_simp
  have hF0 : ∀ n t, 0 < t → 0 ≤ F n t := fun n t ht ↦ by
    have := besselKZero_nonneg (π * |(n : ℝ)| / 12 * t)
    positivity
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ by positivity
  have hvs : Summable v := hs.mul_left _
  have hle : ∀ t : ℝ, 0 < t → ENNReal.ofReal ‖t ^ (2 * K + 1) *
      ‖∑' n : ℤ, c n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖‖ ≤
        ∑' n, ENNReal.ofReal (F n t) := by
    intro t ht
    rw [Real.norm_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
      ofReal_norm_eq_enorm]
    calc ENNReal.ofReal (t ^ (2 * K + 1)) *
          ‖∑' n : ℤ, c n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖ₑ
        ≤ ENNReal.ofReal (t ^ (2 * K + 1)) *
          ∑' n : ℤ, ‖c n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖ₑ := by
          gcongr; exact eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ENNReal.ofReal (F n t) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          rw [← ofReal_norm_eq_enorm, norm_mul, norm_besselK_zero, ← ENNReal.ofReal_mul
            (by positivity)]
          congr 1
          simp only [F]
          rw [show π * |(n : ℝ)| * t / 12 = π * |(n : ℝ)| / 12 * t by ring]
          ring
  have hmeas : ∀ n, AEMeasurable (fun t ↦ ENNReal.ofReal (F n t)) (volume.restrict (Ioi 0)) :=
    fun n ↦ (hF n).1.aemeasurable.ennreal_ofReal
  calc _ ≤ ‖∫ t in Ioi (0 : ℝ), t ^ (2 * K + 1) *
        ‖∑' n : ℤ, c n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖‖ := le_abs_self _
    _ ≤ ENNReal.toReal (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖t ^ (2 * K + 1) *
        ‖∑' n : ℤ, c n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖‖) :=
          norm_integral_le_lintegral_norm _
    _ ≤ ENNReal.toReal (∑' n, ENNReal.ofReal (v n)) := by
        refine ENNReal.toReal_mono ?_ ?_
        · rw [← ENNReal.ofReal_tsum_of_nonneg hv0 hvs]; exact ENNReal.ofReal_ne_top
        calc _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∑' n, ENNReal.ofReal (F n t) :=
              setLIntegral_mono' measurableSet_Ioi fun t ht ↦ hle t ht
          _ = ∑' n, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F n t) := lintegral_tsum hmeas
          _ = _ := by
              refine tsum_congr fun n ↦ ?_
              rw [← (hF n).2, ofReal_integral_eq_lintegral_ofReal (hF n).1
                ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
                  fun t ht ↦ hF0 n t ht))]
    _ = ∑' n, v n := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hv0 hvs, ENNReal.toReal_ofReal
          (tsum_nonneg hv0)]
    _ = _ := tsum_mul_left

/-- **One Taylor expansion with remainder**: `∫(1 + (t/x)²)^{−a}P(t)dt` equals
`Σ_{k<K}(−1)^k binR a k x^{−2k}∫t^{2k}P(t)dt` up to `binR a K·x^{−2K}∫t^{2K}|P(t)|dt`. -/
theorem n77_ak4_expand {a : ℝ} (ha : 0 < a) (K : ℕ) {x : ℝ} (hx : 0 < x) {P : ℝ → ℂ}
    (hP : ∀ m : ℕ, IntegrableOn (fun t ↦ ((t ^ m : ℝ) : ℂ) * P t) (Ioi 0)) :
    ‖(∫ t in Ioi (0 : ℝ), (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) * P t) -
        ∑ k ∈ range K, (((-1) ^ k * binR a k * (x ^ (2 * k))⁻¹ : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), ((t ^ (2 * k) : ℝ) : ℂ) * P t‖ ≤
      binR a K * (x ^ (2 * K))⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (2 * K) * ‖P t‖ := by
  have hP0 : IntegrableOn P (Ioi 0) := by simpa using hP 0
  have hkc : Continuous fun t : ℝ ↦ (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) :=
    continuous_ofReal.comp ((by fun_prop : Continuous fun t : ℝ ↦ 1 + (t / x) ^ 2).rpow_const
      fun t ↦ Or.inl (by positivity))
  have hk : IntegrableOn (fun t ↦ (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) * P t) (Ioi 0) := by
    refine hP0.norm.mono' (hkc.aestronglyMeasurable.mul hP0.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (t / x)]) (by linarith))
  have hs : IntegrableOn (fun t ↦ ∑ k ∈ range K, (((-1) ^ k * binR a k * (x ^ (2 * k))⁻¹ : ℝ) : ℂ) *
      (((t ^ (2 * k) : ℝ) : ℂ) * P t)) (Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ (hP (2 * k)).const_mul _
  have key : ∀ t : ℝ, (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) * P t -
      ∑ k ∈ range K, (((-1) ^ k * binR a k * (x ^ (2 * k))⁻¹ : ℝ) : ℂ) *
        (((t ^ (2 * k) : ℝ) : ℂ) * P t) = ((binRem a K ((t / x) ^ 2) : ℝ) : ℂ) * P t := by
    intro t
    rw [binRem]
    push_cast
    rw [sub_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [div_pow, ← pow_mul]
    field_simp
  have e : (∫ t in Ioi (0 : ℝ), (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) * P t) -
      ∑ k ∈ range K, (((-1) ^ k * binR a k * (x ^ (2 * k))⁻¹ : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), ((t ^ (2 * k) : ℝ) : ℂ) * P t =
      ∫ t in Ioi (0 : ℝ), ((binRem a K ((t / x) ^ 2) : ℝ) : ℂ) * P t := by
    rw [← integral_congr_ae (Eventually.of_forall key), integral_sub hk hs,
      integral_finsetSum _ fun k _ ↦ (hP (2 * k)).const_mul _]
    simp_rw [integral_const_mul]
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((show IntegrableOn _ _ _ from (hP (2 * K)).norm.const_mul
    (binR a K * (x ^ (2 * K))⁻¹)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
  · simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (le_of_lt ht) _)]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb := abs_binRem_le K ha (sq_nonneg (t / x))
    calc |binRem a K ((t / x) ^ 2)| * ‖P t‖ ≤ binR a K * ((t / x) ^ 2) ^ K * ‖P t‖ := by gcongr
      _ = _ := by simp only [div_pow, ← pow_mul]; field_simp

/-- `P(t) = √t·u_x(it)/i`. -/
def n77_ak4_P (t : ℝ) : ℂ := ((√t : ℝ) : ℂ) * n77_ak2_ux t

/-- `Q(t) = √t·u(it)`. -/
def n77_ak4_Q (t : ℝ) : ℂ := ((√t : ℝ) : ℂ) * n77_ak2_u t

lemma n77_ak4_P_eq {t : ℝ} (ht : 0 < t) :
    n77_ak4_P t = ((π / 12 * t : ℝ) : ℂ) * n77_ak2_B t := by
  have hs : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by
    rw [← ofReal_mul, Real.mul_self_sqrt ht.le]
  simp only [n77_ak4_P, n77_ak2_ux]
  push_cast
  linear_combination (π / 12 * n77_ak2_B t) * hs

lemma n77_ak4_Q_eq {t : ℝ} (ht : 0 < t) : n77_ak4_Q t = (t : ℂ) * n77_ak2_A t := by
  have hs : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by
    rw [← ofReal_mul, Real.mul_self_sqrt ht.le]
  simp only [n77_ak4_Q, n77_ak2_u]
  linear_combination (n77_ak2_A t) * hs

lemma n77_ak4_P_phi {t : ℝ} (ht : 0 < t) :
    n77_ak4_P t = 2 * π * maassPhi1 n77_ak2_DD 0 0 ((√2 * t : ℝ) : ℂ) := by
  rw [n77_ak4_P_eq ht, n77_ak2_phi1]
  have hs : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  simp only [Fin.isValue, if_true, one_mul]
  rw [show √2 * t / √2 = t by field_simp]
  push_cast
  field_simp
  ring

lemma n77_ak4_Q_phi {t : ℝ} (ht : 0 < t) :
    n77_ak4_Q t = (t : ℂ) * maassPhi0 n77_ak2_DD 0 0 ((√2 * t : ℝ) : ℂ) := by
  rw [n77_ak4_Q_eq ht, n77_ak2_phi0]
  have hs : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [show √2 * t / √2 = t by field_simp]

lemma n77_ak4_mellin1 (h : n77_ak2_Cohen) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ m : ℝ) : ℂ) * maassPhi1 n77_ak2_DD 0 0 ((√2 * t : ℝ) : ℂ))
      (Ioi 0) := by
  have h1 := mellinConvergent_maassPhi1 (n77_ak2_maassFE h) 0 ((m + 1 : ℕ) : ℂ)
  rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num] at h1
  have h2 := (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ maassPhi1 n77_ak2_DD 0 0 (t : ℂ))
    (Real.sqrt_pos.2 two_pos)).2 h1
  refine IntegrableOn.congr_fun h2 (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [cpow_nat_sub_one]

lemma n77_ak4_mellin0 (h : n77_ak2_Cohen) (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ m : ℝ) : ℂ) * maassPhi0 n77_ak2_DD 0 0 ((√2 * t : ℝ) : ℂ))
      (Ioi 0) := by
  have h1 := mellinConvergent_maassPhi0 (n77_ak2_maassFE h) 0 ((m + 1 : ℕ) : ℂ)
  rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num] at h1
  have h2 := (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ maassPhi0 n77_ak2_DD 0 0 (t : ℂ))
    (Real.sqrt_pos.2 two_pos)).2 h1
  refine IntegrableOn.congr_fun h2 (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [cpow_nat_sub_one]

lemma n77_ak4_intP (h : n77_ak2_Cohen) (m : ℕ) :
    IntegrableOn (fun t ↦ ((t ^ m : ℝ) : ℂ) * n77_ak4_P t) (Ioi 0) := by
  refine (show IntegrableOn _ _ _ from (n77_ak4_mellin1 h m).const_mul (2 * π : ℂ)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  rw [n77_ak4_P_phi ht]; ring

lemma n77_ak4_intQ (h : n77_ak2_Cohen) (m : ℕ) :
    IntegrableOn (fun t ↦ ((t ^ m : ℝ) : ℂ) * n77_ak4_Q t) (Ioi 0) := by
  refine (n77_ak4_mellin0 h (m + 1)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [n77_ak4_Q_phi ht]; push_cast; ring

lemma n77_ak4_LT_eq (j : ℕ) (n : ℤ) :
    ‖(n : ℂ) * n77_ak2_T n‖ / |(n : ℝ)| ^ (j + 1) = |(N75.n75_q_T n : ℝ)| / |(n : ℝ)| ^ j := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [N75.n75_q_T]
  have : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [norm_mul, n77_ak2_norm_T, Complex.norm_intCast, pow_succ]
  field_simp

/-- `∫₀^∞ t^{2K}|P(t)| dt ≤ (π/12)4^K K!²(12/π)^{2K+2}L_{|T|}(2K+1)` for `K ≥ 1`. -/
lemma n77_ak4_boundP {K : ℕ} (hK : 1 ≤ K) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * K) * ‖n77_ak4_P t‖ ≤
      π / 12 * (4 ^ K * (K ! : ℝ) ^ 2 * (12 / π) ^ (2 * K + 2) * n77_ae1_LT (2 * K + 1)) := by
  have e : ∫ t in Ioi (0 : ℝ), t ^ (2 * K) * ‖n77_ak4_P t‖ = π / 12 * ∫ t in Ioi (0 : ℝ),
      t ^ (2 * K + 1) * ‖∑' n : ℤ, ((n : ℂ) * n77_ak2_T n) *
        besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [n77_ak4_P_eq ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (by have := Real.pi_pos; have : 0 < t := ht; positivity)]
    simp only [n77_ak2_B]
    ring
  have hs : Summable fun n : ℤ ↦ ‖(n : ℂ) * n77_ak2_T n‖ / |(n : ℝ)| ^ (2 * K + 2) := by
    simp_rw [show 2 * K + 2 = 2 * K + 1 + 1 by ring, n77_ak4_LT_eq]
    exact n77_ak2_LT_summable (by omega)
  have ht := n77_ak4_termwise (fun n ↦ (n : ℂ) * n77_ak2_T n) (by simp) K hs
  have hL : ∑' n : ℤ, ‖(n : ℂ) * n77_ak2_T n‖ / |(n : ℝ)| ^ (2 * K + 2) =
      n77_ae1_LT (2 * K + 1) := by
    simp_rw [show 2 * K + 2 = 2 * K + 1 + 1 by ring, n77_ak4_LT_eq]; rfl
  rw [e, ← hL]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- `∫₀^∞ t^{2K}|Q(t)| dt ≤ 4^K K!²(12/π)^{2K+2}L_{|T|}(2K+2)` for `K ≥ 1`. -/
lemma n77_ak4_boundQ {K : ℕ} (hK : 1 ≤ K) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * K) * ‖n77_ak4_Q t‖ ≤
      4 ^ K * (K ! : ℝ) ^ 2 * (12 / π) ^ (2 * K + 2) * n77_ae1_LT (2 * K + 2) := by
  have e : ∫ t in Ioi (0 : ℝ), t ^ (2 * K) * ‖n77_ak4_Q t‖ = ∫ t in Ioi (0 : ℝ),
      t ^ (2 * K + 1) * ‖∑' n : ℤ, n77_ak2_T n * besselK 0 ((π * |(n : ℝ)| * t / 12 : ℝ) : ℂ)‖ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [n77_ak4_Q_eq ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
    simp only [n77_ak2_A]
    ring
  have hs : Summable fun n : ℤ ↦ ‖n77_ak2_T n‖ / |(n : ℝ)| ^ (2 * K + 2) := by
    simp_rw [n77_ak2_norm_T]
    exact n77_ak2_LT_summable (by omega)
  have ht := n77_ak4_termwise n77_ak2_T (by simp [n77_ak2_T, n77_ak2_T_zero]) K hs
  have hL : ∑' n : ℤ, ‖n77_ak2_T n‖ / |(n : ℝ)| ^ (2 * K + 2) = n77_ae1_LT (2 * K + 2) := by
    simp_rw [n77_ak2_norm_T]; rfl
  rw [e, ← hL]
  exact ht

lemma n77_ak4_intK {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) {P : ℝ → ℂ}
    (hP0 : IntegrableOn P (Ioi 0)) :
    IntegrableOn (fun t ↦ (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) * P t) (Ioi 0) := by
  have hkc : Continuous fun t : ℝ ↦ (((1 + (t / x) ^ 2) ^ (-a) : ℝ) : ℂ) :=
    continuous_ofReal.comp ((by fun_prop : Continuous fun t : ℝ ↦ 1 + (t / x) ^ 2).rpow_const
      fun t ↦ Or.inl (by positivity))
  refine hP0.norm.mono' (hkc.aestronglyMeasurable.mul hP0.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (t / x)]) (by linarith))

lemma n77_ak4_rpow_split {x : ℝ} (hx : 0 < x) (t a : ℝ) :
    (x ^ 2 + t ^ 2) ^ (-a) = x ^ (-(2 * a)) * (1 + (t / x) ^ 2) ^ (-a) := by
  rw [show x ^ 2 + t ^ 2 = x ^ 2 * (1 + (t / x) ^ 2) by field_simp, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 2; push_cast; ring

lemma n77_ak4_cpow_real {x t : ℝ} (b : ℝ) :
    ((x : ℂ) ^ 2 + (t : ℂ) ^ 2) ^ (-(b : ℂ)) = (((x ^ 2 + t ^ 2) ^ (-b) : ℝ) : ℂ) := by
  rw [ofReal_cpow (by positivity)]; push_cast; rfl

/-- `H_{W₂}(x)` on the positive axis in terms of the two kernels `(1 + (t/x)²)^{−1/2}`,
`(1 + (t/x)²)^{−3/2}`. -/
lemma n77_ak4_Hint_real (h : n77_ak2_Cohen) {x : ℝ} (hx : 0 < x) :
    n77_ak4_Hint (x : ℂ) = (√2 / π : ℂ) * ((∫ t in Ioi (0 : ℝ),
        (((1 + (t / x) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * n77_ak4_P t) -
      I * (x : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        (((1 + (t / x) ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * n77_ak4_Q t) := by
  have hP0 : IntegrableOn n77_ak4_P (Ioi 0) := by simpa using n77_ak4_intP h 0
  have hQ0 : IntegrableOn n77_ak4_Q (Ioi 0) := by simpa using n77_ak4_intQ h 0
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [← integral_const_mul, ← integral_sub (n77_ak4_intK (by norm_num) hx hP0)
    ((n77_ak4_intK (by norm_num) hx hQ0).const_mul _), ← integral_const_mul, n77_ak4_Hint,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [n77_ak4_P, n77_ak4_Q]
  rw [show (-(1 / 2 : ℂ)) = -((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    show (-(3 / 2 : ℂ)) = -((3 / 2 : ℝ) : ℂ) by push_cast; rfl, n77_ak4_cpow_real,
    n77_ak4_cpow_real, n77_ak4_rpow_split hx, n77_ak4_rpow_split hx]
  have e1 : x ^ (-(2 * (1 / 2 : ℝ))) = x⁻¹ := by norm_num [Real.rpow_neg_one]
  have e3 : x ^ (-(2 * (3 / 2 : ℝ))) = (x ^ 3)⁻¹ := by
    rw [show -(2 * (3 / 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_natCast]
  rw [e1, e3]
  push_cast
  field_simp

/-- `M_P(k) = ∫₀^∞ t^{2k}P(t) dt`. -/
def n77_ak4_MP (k : ℕ) : ℂ := ∫ t in Ioi (0 : ℝ), ((t ^ (2 * k) : ℝ) : ℂ) * n77_ak4_P t

/-- `M_Q(k) = ∫₀^∞ t^{2k}Q(t) dt`. -/
def n77_ak4_MQ (k : ℕ) : ℂ := ∫ t in Ioi (0 : ℝ), ((t ^ (2 * k) : ℝ) : ℂ) * n77_ak4_Q t

/-- The even coefficients `A_{2k} = (√2/π)(−1/2 choose k)M_P(k)`. -/
def n77_ak4_dE (k : ℕ) : ℂ :=
  (√2 / π : ℂ) * (((-1) ^ k * binR (1 / 2) k : ℝ) : ℂ) * n77_ak4_MP k

/-- The odd coefficients `iA_{2k+1} = −i(√2/π)(−3/2 choose k)M_Q(k)`. -/
def n77_ak4_dO (k : ℕ) : ℂ :=
  -I * (√2 / π : ℂ) * (((-1) ^ k * binR (3 / 2) k : ℝ) : ℂ) * n77_ak4_MQ k

/-- The `e`-th term `√2·e!(12/(πx))^e(12/π²)L_{|T|}(e+1)` of the bound. -/
def n77_ak4_term (e : ℕ) (x : ℝ) : ℝ :=
  √2 * (e ! : ℝ) * (12 / (π * x)) ^ e * (12 / π ^ 2) * n77_ae1_LT (e + 1)

/-- **The expansion of `H_{W₂}(x)` with explicit remainder** for `K₁, K₃ ≥ 1`. -/
theorem n77_ak4_expansion (h : n77_ak2_Cohen) {x : ℝ} (hx : 0 < x) {K₁ K₃ : ℕ} (h1 : 1 ≤ K₁)
    (h3 : 1 ≤ K₃) :
    ‖n77_ak4_Hint (x : ℂ) - (∑ k ∈ range K₁, n77_ak4_dE k * ((x : ℂ) ^ (2 * k))⁻¹ +
        ∑ k ∈ range K₃, n77_ak4_dO k * ((x : ℂ) ^ (2 * k + 1))⁻¹)‖ ≤
      n77_ak4_term (2 * K₁) x + n77_ak4_term (2 * K₃ + 1) x := by
  have eP := n77_ak4_expand (a := 1 / 2) (by norm_num) K₁ hx (n77_ak4_intP h)
  have eQ := n77_ak4_expand (a := 3 / 2) (by norm_num) K₃ hx (n77_ak4_intQ h)
  set I1 := ∫ t in Ioi (0 : ℝ), (((1 + (t / x) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * n77_ak4_P t
  set I3 := ∫ t in Ioi (0 : ℝ), (((1 + (t / x) ^ 2) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * n77_ak4_Q t
  set S1 := ∑ k ∈ range K₁, (((-1) ^ k * binR (1 / 2) k * (x ^ (2 * k))⁻¹ : ℝ) : ℂ) *
    ∫ t in Ioi (0 : ℝ), ((t ^ (2 * k) : ℝ) : ℂ) * n77_ak4_P t
  set S3 := ∑ k ∈ range K₃, (((-1) ^ k * binR (3 / 2) k * (x ^ (2 * k))⁻¹ : ℝ) : ℂ) *
    ∫ t in Ioi (0 : ℝ), ((t ^ (2 * k) : ℝ) : ℂ) * n77_ak4_Q t
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hE : ∑ k ∈ range K₁, n77_ak4_dE k * ((x : ℂ) ^ (2 * k))⁻¹ = (√2 / π : ℂ) * S1 := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [n77_ak4_dE, n77_ak4_MP]
    push_cast; ring
  have hO : ∑ k ∈ range K₃, n77_ak4_dO k * ((x : ℂ) ^ (2 * k + 1))⁻¹ =
      -I * (√2 / π : ℂ) * (x : ℂ)⁻¹ * S3 := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [n77_ak4_dO, n77_ak4_MQ]
    push_cast; rw [pow_succ]; field_simp
  have hsq : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hn1 : ‖(√2 / π : ℂ)‖ = √2 / π := by
    rw [show (√2 / π : ℂ) = ((√2 / π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hn3 : ‖-I * (√2 / π : ℂ) * (x : ℂ)⁻¹‖ = √2 / π * x⁻¹ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hn1, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hx.le]
  rw [n77_ak4_Hint_real h hx, hE, hO]
  have e : (√2 / π : ℂ) * (I1 - I * (x : ℂ)⁻¹ * I3) -
      ((√2 / π : ℂ) * S1 + -I * (√2 / π : ℂ) * (x : ℂ)⁻¹ * S3) =
      (√2 / π : ℂ) * (I1 - S1) + -I * (√2 / π : ℂ) * (x : ℂ)⁻¹ * (I3 - S3) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, hn1]
    calc √2 / π * ‖I1 - S1‖ ≤ √2 / π * (binR (1 / 2) K₁ * (x ^ (2 * K₁))⁻¹ *
          (π / 12 * (4 ^ K₁ * (K₁ ! : ℝ) ^ 2 * (12 / π) ^ (2 * K₁ + 2) *
            n77_ae1_LT (2 * K₁ + 1)))) := by
          refine mul_le_mul_of_nonneg_left (eP.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (n77_ak4_boundP h1)
            (mul_nonneg (binR_nonneg (by norm_num) _) (by positivity))
      _ = _ := by
          rw [n77_ak4_term, binR_half]
          simp only [div_pow, mul_pow, inv_pow]
          field_simp
          ring
  · rw [norm_mul, hn3]
    calc √2 / π * x⁻¹ * ‖I3 - S3‖ ≤ √2 / π * x⁻¹ * (binR (3 / 2) K₃ * (x ^ (2 * K₃))⁻¹ *
          (4 ^ K₃ * (K₃ ! : ℝ) ^ 2 * (12 / π) ^ (2 * K₃ + 2) * n77_ae1_LT (2 * K₃ + 2))) := by
          refine mul_le_mul_of_nonneg_left (eQ.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (n77_ak4_boundQ h3)
            (mul_nonneg (binR_nonneg (by norm_num) _) (by positivity))
      _ = _ := by
          rw [n77_ak4_term, binR_three_half, show 2 * K₃ + 1 + 1 = 2 * K₃ + 2 by ring]
          simp only [div_pow, mul_pow, inv_pow]
          field_simp
          ring

lemma n77_ak4_sum_split (f : ℕ → ℂ) (i : ℕ) :
    ∑ m ∈ range (2 * i), f m = ∑ k ∈ range i, f (2 * k) + ∑ k ∈ range i, f (2 * k + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

lemma n77_ak4_LT_nonneg (s : ℕ) : 0 ≤ n77_ae1_LT s :=
  tsum_nonneg fun n ↦ by positivity

lemma n77_ak4_term_inv (e : ℕ) {s : ℝ} (hs : 0 < s) :
    n77_ak4_term e (1 / s) = n77_ak4_term e 1 * s ^ e := by
  simp only [n77_ak4_term, div_pow, mul_pow, inv_pow]
  field_simp

lemma n77_ak4_term_nonneg (e : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ n77_ak4_term e x := by
  have := n77_ak4_LT_nonneg (e + 1)
  simp only [n77_ak4_term]; positivity

/-- The expansion with `K₁ = K₃ = i` in the variable `s = 1/x`. -/
lemma n77_ak4_expansion_inv (h : n77_ak2_Cohen) {i : ℕ} (hi : 1 ≤ i) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) :
    ‖n77_ak4_Hint ((1 / s : ℝ) : ℂ) - ∑ m ∈ range (2 * i),
        (if m % 2 = 0 then n77_ak4_dE (m / 2) else n77_ak4_dO (m / 2)) * (1 * (s : ℂ)) ^ m‖ ≤
      (n77_ak4_term (2 * i) 1 + n77_ak4_term (2 * i + 1) 1) * s ^ (2 * i) := by
  have hx : (0 : ℝ) < 1 / s := by positivity
  have hb := n77_ak4_expansion h hx hi hi
  have e : ∑ m ∈ range (2 * i), (if m % 2 = 0 then n77_ak4_dE (m / 2) else
      n77_ak4_dO (m / 2)) * (1 * (s : ℂ)) ^ m =
      ∑ k ∈ range i, n77_ak4_dE k * (((1 / s : ℝ) : ℂ) ^ (2 * k))⁻¹ +
        ∑ k ∈ range i, n77_ak4_dO k * (((1 / s : ℝ) : ℂ) ^ (2 * k + 1))⁻¹ := by
    rw [n77_ak4_sum_split]
    congr 1
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [if_pos (by omega), show 2 * k / 2 = k by omega]
      push_cast; rw [one_div, inv_pow, inv_inv, one_mul]
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
      push_cast; rw [one_div, inv_pow, inv_inv, one_mul]
  rw [e]
  refine hb.trans ?_
  rw [n77_ak4_term_inv _ hs, n77_ak4_term_inv _ hs, add_mul]
  have h1 := n77_ak4_term_nonneg (2 * i + 1) one_pos
  have h2 : s ^ (2 * i + 1) ≤ s ^ (2 * i) := pow_le_pow_of_le_one hs.le hs1 (by omega)
  gcongr

/-- **The moments are the coefficients of `f̂`**: `A_{2k} = f̂_{2k}(πi)^{2k}`,
`iA_{2k+1} = f̂_{2k+1}(πi)^{2k+1}` (uniqueness of the expansion at `x = ∞`). -/
theorem n77_ak4_coeff (h : n77_ak2_Cohen) (k : ℕ) :
    n77_ak4_dE k = n77_ae1_fc (2 * k) * (π * I) ^ (2 * k) ∧
      n77_ak4_dO k = n77_ae1_fc (2 * k + 1) * (π * I) ^ (2 * k + 1) := by
  obtain ⟨M, hM⟩ := (n77_ak3_P411_one h).2 π Real.pi_pos (2 * (k + 1))
  have key := apu_coeff_eq (F := fun s : ℝ ↦ n77_ak4_Hint ((1 / s : ℝ) : ℂ))
    (d := fun m ↦ if m % 2 = 0 then n77_ak4_dE (m / 2) else n77_ak4_dO (m / 2))
    (e := fun m ↦ n77_ae1_fc m * (π * I) ^ m) (L := 2 * (k + 1)) (L' := 2 * (k + 1))
    (n := 2 * (k + 1)) le_rfl le_rfl one_ne_zero (x₁ := 1) (x₁' := 1) one_pos one_pos
    (fun s hs hs1 ↦ n77_ak4_expansion_inv h (by omega) hs hs1) (C' := M) ?_
  · refine ⟨?_, ?_⟩
    · have := key (2 * k) (by omega)
      simp only [show 2 * k % 2 = 0 by omega, if_true, show 2 * k / 2 = k by omega] at this
      exact this
    · have := key (2 * k + 1) (by omega)
      simp only [show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, if_false,
        show (2 * k + 1) / 2 = k by omega] at this
      exact this
  · intro s hs hs1
    have hx : (0 : ℝ) < 1 / s := by positivity
    have hmem : ((1 / s : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hx
    have hn : ‖((1 / s : ℝ) : ℂ)‖ = 1 / s := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
    have harg : |arg ((1 / s : ℝ) : ℂ)| ≤ π - π := by
      rw [arg_ofReal_of_nonneg hx.le]; simp
    have hb := hM _ hmem harg (by rw [hn, le_div_iff₀ hs]; linarith)
    rw [← n77_ak4_Hint_eq h (by simpa using hx), hn] at hb
    have e : n77_ae1_fHat (2 * (k + 1)) (π * I / ((1 / s : ℝ) : ℂ)) =
        ∑ m ∈ range (2 * (k + 1)), n77_ae1_fc m * (π * I) ^ m * (1 * (s : ℂ)) ^ m := by
      unfold n77_ae1_fHat
      refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc, ← mul_pow]
      congr 2
      push_cast; field_simp
    rw [e] at hb
    refine hb.trans (le_of_eq ?_)
    rw [one_div, inv_pow, div_inv_eq_mul]

/-- **The Gevrey-1 bound for every truncation `J ≥ 2`**:
`|H_{W₂}(x) − f̂_J(πi/x)| ≤ √2J!(12/(πx))^J(12/π²)L_{|T|}(J+1)
+ √2(J+1)!(12/(πx))^{J+1}(12/π²)L_{|T|}(J+2)`. -/
theorem n77_ak4_gevrey_terms (h : n77_ak2_Cohen) {J : ℕ} (hJ : 2 ≤ J) {x : ℝ} (hx : 0 < x) :
    ‖n77_ak4_Hint (x : ℂ) - n77_ae1_fHat J (π * I / (x : ℂ))‖ ≤
      n77_ak4_term J x + n77_ak4_term (J + 1) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hE : ∀ k, n77_ae1_fc (2 * k) * (π * I / (x : ℂ)) ^ (2 * k) =
      n77_ak4_dE k * ((x : ℂ) ^ (2 * k))⁻¹ := fun k ↦ by
    rw [(n77_ak4_coeff h k).1, div_pow]; field_simp
  have hO : ∀ k, n77_ae1_fc (2 * k + 1) * (π * I / (x : ℂ)) ^ (2 * k + 1) =
      n77_ak4_dO k * ((x : ℂ) ^ (2 * k + 1))⁻¹ := fun k ↦ by
    rw [(n77_ak4_coeff h k).2, div_pow]; field_simp
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' J
  · have hi : 1 ≤ i := by omega
    have e : n77_ae1_fHat (2 * i) (π * I / (x : ℂ)) =
        ∑ k ∈ range i, n77_ak4_dE k * ((x : ℂ) ^ (2 * k))⁻¹ +
          ∑ k ∈ range i, n77_ak4_dO k * ((x : ℂ) ^ (2 * k + 1))⁻¹ := by
      rw [n77_ae1_fHat, n77_ak4_sum_split]; simp_rw [hE, hO]
    rw [e]
    exact n77_ak4_expansion h hx hi hi
  · have hi : 1 ≤ i := by omega
    have e : n77_ae1_fHat (2 * i + 1) (π * I / (x : ℂ)) =
        ∑ k ∈ range (i + 1), n77_ak4_dE k * ((x : ℂ) ^ (2 * k))⁻¹ +
          ∑ k ∈ range i, n77_ak4_dO k * ((x : ℂ) ^ (2 * k + 1))⁻¹ := by
      rw [n77_ae1_fHat, sum_range_succ, n77_ak4_sum_split, sum_range_succ]; simp_rw [hE, hO]
      ring
    rw [e, add_comm (n77_ak4_term (2 * i + 1) x), show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
    exact n77_ak4_expansion h hx (by omega) hi

/-- `√2J!(12/(πx))^J(12/π²)(L_{|T|}(J+1) + 12(J+1)/(πx)·L_{|T|}(J+2))`, the bound of the text
with `2K` replaced by `J`. -/
def n77_ak4_BJ (J : ℕ) (x : ℝ) : ℝ :=
  √2 * (J ! : ℝ) * (12 / (π * x)) ^ J * (12 / π ^ 2) *
    (n77_ae1_LT (J + 1) + 12 * (J + 1) / (π * x) * n77_ae1_LT (J + 2))

lemma n77_ak4_BJ_eq (J : ℕ) {x : ℝ} (hx : 0 < x) :
    n77_ak4_term J x + n77_ak4_term (J + 1) x = n77_ak4_BJ J x := by
  simp only [n77_ak4_term, n77_ak4_BJ, Nat.factorial_succ, div_pow, mul_pow, inv_pow]
  push_cast
  field_simp
  ring

lemma n77_ak4_B_eq (K : ℕ) (x : ℝ) : n77_ae1_B K x = n77_ak4_BJ (2 * K) x := by
  simp only [n77_ae1_B, n77_ak4_BJ]
  push_cast
  ring_nf

/-- **Lemma P411 (2)** (given Cohen's symmetry): for every real `x > 0` and every `K ≥ 1`,
`|H_{W₂}(x) − f̂_{2K}(πi/x)| ≤ B_K(x) =
√2(2K)!(12/(πx))^{2K}(12/π²)(L_{|T|}(2K+1) + 12(2K+1)/(πx)·L_{|T|}(2K+2))`;
for the odd truncation `J = 2K + 1` the same bound holds with `2K` replaced by `J`.

Scope: `H_{W₂}` is the text's integral `n77_ak4_Hint` (equal to `n77_ak2_HW` on `Re z > 0`,
`n77_ak4_Hint_eq`); Cohen's symmetry enters on the imaginary axis (`n77_ak2_Cohen`); `f̂_J` is
`n77_ae1_fHat`, `B_K` is `n77_ae1_B`. The odd-`J` sentence of the text is read as the bound
`n77_ak4_BJ (2K+1)` (the even formula with `J` for `2K`); the moments are identified through
Lemma P411 (1), not by the ray deformation of the text.
[formalises: v289 Lemma P411 (2, given Cohen 1988 symmetry)] -/
theorem n77_ak4_P411_two (h : n77_ak2_Cohen) :
    (∀ K : ℕ, 1 ≤ K → ∀ x : ℝ, 0 < x →
      ‖n77_ak4_Hint (x : ℂ) - n77_ae1_fHat (2 * K) (π * I / (x : ℂ))‖ ≤ n77_ae1_B K x) ∧
    ∀ K : ℕ, 1 ≤ K → ∀ x : ℝ, 0 < x →
      ‖n77_ak4_Hint (x : ℂ) - n77_ae1_fHat (2 * K + 1) (π * I / (x : ℂ))‖ ≤
        n77_ak4_BJ (2 * K + 1) x := by
  refine ⟨fun K hK x hx ↦ ?_, fun K hK x hx ↦ ?_⟩
  · rw [n77_ak4_B_eq, ← n77_ak4_BJ_eq _ hx]
    exact n77_ak4_gevrey_terms h (by omega) hx
  · rw [← n77_ak4_BJ_eq _ hx]
    exact n77_ak4_gevrey_terms h (by omega) hx

/-- **Lemma P411** (given Cohen's symmetry), parts (1)–(3): analytic continuation and the
expansion `H_{W₂}(z) ~ f̂(πi/z)`, the explicit Gevrey-1 bound, and the critical `L`-values
with the large-order law of `f̂_m`.

Scope: as in the parts `n77_ak3_P411_one`, `n77_ak4_P411_two`, `n77_ak4_P411_three`.
[formalises: v289 Lemma P411 (given Cohen 1988 symmetry)] -/
theorem n77_ak4_P411 (h : n77_ak2_Cohen) :
    (DifferentiableOn ℂ (n77_ak2_HW h) slitPlane ∧ ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ M : ℝ,
      ∀ z ∈ slitPlane, |arg z| ≤ π - δ → 1 / 2 ≤ ‖z‖ →
        ‖n77_ak2_HW h z - n77_ae1_fHat N (π * I / z)‖ ≤ M / ‖z‖ ^ N) ∧
    ((∀ K : ℕ, 1 ≤ K → ∀ x : ℝ, 0 < x →
      ‖n77_ak4_Hint (x : ℂ) - n77_ae1_fHat (2 * K) (π * I / (x : ℂ))‖ ≤ n77_ae1_B K x) ∧
    ∀ K : ℕ, 1 ≤ K → ∀ x : ℝ, 0 < x →
      ‖n77_ak4_Hint (x : ℂ) - n77_ae1_fHat (2 * K + 1) (π * I / (x : ℂ))‖ ≤
        n77_ak4_BJ (2 * K + 1) x) ∧
    ((∀ k : ℕ, n77_ak4_Lodd ((2 * k + 1 : ℕ) : ℂ) =
        (π : ℂ) ^ (4 * k + 2) / (√2 * 12 ^ (2 * k + 1) * ((2 * k) ! : ℂ)) * n77_ae1_fc (2 * k) ∧
      n77_ak4_Leven ((2 * k + 2 : ℕ) : ℂ) = -((π : ℂ) ^ (4 * k + 4) /
        (√2 * 12 ^ (2 * k + 2) * ((2 * k + 1) ! : ℂ))) * n77_ae1_fc (2 * k + 1)) ∧
    ∀ m : ℕ, 2 ≤ m →
      ‖n77_ae1_fc m - n77_ak4_M m‖ ≤ 529 * n77_ae1_LT 3 / 23 ^ m * ‖n77_ak4_M m‖) :=
  ⟨n77_ak3_P411_one h, n77_ak4_P411_two h, n77_ak4_P411_three h⟩

/-- **The hypothesis of Theorem 337 from Cohen's symmetry**: `n77_ae1_Hyp` (Lemmas P410 (3)
and P411 (2) with `H_{W₂}` eliminated) holds given `n77_ak2_Cohen`. -/
theorem n77_ak4_Hyp (h : n77_ak2_Cohen) : n77_ae1_Hyp := by
  intro K hK x hx
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hc : ((x : ℚ) : ℂ) = (((x : ℚ) : ℝ) : ℂ) := by push_cast; rfl
  rw [n77_ak4_P410_three h x hx, hc]
  exact (n77_ak4_P411_two h).1 K hK x hxr

end MockTheta.N77
