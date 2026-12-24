module

public import MockTheta.N76MWatson
public import MockTheta.N76MDJ
public import QSeries.Analytic.ParamTaylorCoeff
public import QSeries.Analytic.IdentityPreconnected
public import QSeries.Analytic.AsymptoticPolyUnique
public import QSeries.Analytic.TaylorCoeffZero
import Mathlib.Tactic

/-!
# The Taylor coefficients of `E(û, s)` in `s` (Lemma P238 Remark 1, Lemma P298 (a) of v230)

`E = Σ_{k≥1} ρ̂^{∗k}/k!` is the Borel transform of `e^{L} − 1`,
`L(τ) = Σ_{k≥1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!`. Stated with the derivatives
`ε_{n+1}(û) = ∂ₛⁿE(û, 0)` (`n76_mEps`, `ε₀ = 1`) and the factor `e^{τ/8}` of the recipe:
`Σ_{i≤k} (1/8)^{k−i}/(k−i)!·ε_i(û) = e_k(q(e^{iû}))` (`eRec (qf ·) k`) for every `û ∉ 2πℤ`
(`n76_m_borel`).

For `Im û > 0` both sides are the coefficients of the expansion at `τ = t → 0⁺` of
`e^{t/8}(1 + ∫₀^∞e^{−s/t}E(û, s) ds)`: on one side by Watson's lemma, on the other by
`1 + ∫ = exp(∫e^{−s/t}ρ̂)` (Lemma P239 of v210) and Lemma P191 of v190. Both sides are holomorphic
in `û` on `ℂ ∖ 2πℤ` (the Taylor coefficients of `E` by `differentiableOn_taylorCoeff_param`), a
connected open set, so the identity theorem gives the rest.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.V190

/-! ### `e^{t/8}` times a polynomial, uniformly in the coefficients -/

/-- `|e^{t/8}Σ_{i<J}c_it^i − Σ_{k<J}(Σ_{i≤k}c_i(1/8)^{k−i}/(k−i)!)t^k| ≤ (Σ_{i<J}2|c_i|)t^J`. -/
lemma n76_m_exp8_mul (c : ℕ → ℂ) (J : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, c i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1),
          c i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)) * (t : ℂ) ^ k‖ ≤
      (∑ i ∈ Finset.range J, 2 * ‖c i‖) * t ^ J := by
  have hr := sum_reindex c (t : ℂ) J
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hiJ : i < J := Finset.mem_range.1 hi
  have e : cexp ((t : ℂ) / 8) * (c i * (t : ℂ) ^ i) -
      c i * (t : ℂ) ^ i * ∑ m ∈ Finset.range (J - i), ((t : ℂ) / 8) ^ m / m.factorial =
      c i * (t : ℂ) ^ i * (cexp (((t / 8 : ℝ)) : ℂ) -
        ∑ m ∈ Finset.range (J - i), (((t / 8 : ℝ)) : ℂ) ^ m / m.factorial) := by
    push_cast; ring
  rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h8 := exp_tail_le (x := t / 8) (by positivity) (by linarith) (N := J - i) (by omega)
  have hp : (t / 8) ^ (J - i) ≤ t ^ (J - i) := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc ‖c i‖ * t ^ i * ‖cexp (((t / 8 : ℝ)) : ℂ) -
        ∑ m ∈ Finset.range (J - i), (((t / 8 : ℝ)) : ℂ) ^ m / m.factorial‖
      ≤ ‖c i‖ * t ^ i * (2 * t ^ (J - i)) := by gcongr; exact h8.trans (by linarith)
    _ = 2 * ‖c i‖ * t ^ J := by
        rw [← Nat.add_sub_cancel' hiJ.le, pow_add, Nat.add_sub_cancel_left]; ring

/-! ### The set `2πℤ` -/

lemma n76_m_mem_S2pi_iff (v : ℂ) : v ∈ S2pi ↔ cexp (I * v) = 1 := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ I_ne_zero ?_⟩
    simp only
    rw [hk]; ring

lemma n76_m_isClosed_S2pi : IsClosed S2pi := by
  have : S2pi = (fun v : ℂ ↦ cexp (I * v)) ⁻¹' {1} := by
    ext v; rw [n76_m_mem_S2pi_iff]; rfl
  rw [this]; exact isClosed_singleton.preimage (by fun_prop)

lemma n76_m_S2pi_ne : S2pi.Nonempty := ⟨0, 0, by simp⟩

lemma n76_m_isOpen_compl : IsOpen S2piᶜ := n76_m_isClosed_S2pi.isOpen_compl

lemma n76_m_isPreconnected_compl : IsPreconnected S2piᶜ := by
  have hc : S2pi.Countable := Set.countable_range _
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  exact (hc.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected

lemma n76_m_infDist_pos {v : ℂ} (hv : v ∉ S2pi) : 0 < infDist v S2pi :=
  (n76_m_isClosed_S2pi.notMem_iff_infDist_pos n76_m_S2pi_ne).1 hv

lemma n76_m_omega_zero {v : ℂ} (hv : v ∉ S2pi) : ((v, 0) : ℂ × ℂ) ∈ Omega := by
  change ‖(0 : ℂ)‖ < π * infDist v S2pi
  rw [norm_zero]; exact mul_pos Real.pi_pos (n76_m_infDist_pos hv)

lemma n76_m_notMem_of_im {v : ℂ} (hv : v.im ≠ 0) : v ∉ S2pi := by
  rintro ⟨k, hk⟩
  apply hv; rw [← hk]; simp

/-! ### The coefficients `ε_n` -/

/-- `∂ₛⁿE(û, 0)`. -/
def n76_mE (v : ℂ) (n : ℕ) : ℂ := iteratedDeriv n (fun s ↦ Econv (v, s)) 0

/-- `ε₀ = 1`, `ε_{n+1} = ∂ₛⁿE(û, 0)`: the coefficients of `1 + ∫₀^∞e^{−s/t}E ds ≈ Σ ε_kt^k`. -/
def n76_mEps (v : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => n76_mE v n

/-- `Σ_{i≤k} (1/8)^{k−i}/(k−i)!·ε_i`. -/
def n76_mConv (v : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), n76_mEps v i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)

lemma n76_m_sum_eps (v : ℂ) (N : ℕ) (t : ℂ) :
    1 + ∑ n ∈ Finset.range N, n76_mE v n * t ^ (n + 1) =
      ∑ k ∈ Finset.range (N + 1), n76_mEps v k * t ^ k := by
  rw [Finset.sum_range_succ']
  simp [n76_mEps, add_comm]

/-- `E(û, ·)` is holomorphic on `|s| ≤ R` when `R < π·dist(û, 2πℤ)`. -/
lemma n76_m_Econv_diff {v : ℂ} {R : ℝ} (hR : R < π * infDist v S2pi) :
    DifferentiableOn ℂ (fun s ↦ Econv (v, s)) (closedBall 0 R) :=
  Econv_differentiableOn.comp (f := fun s : ℂ ↦ ((v, s) : ℂ × ℂ)) (by fun_prop) fun s hs ↦ by
    change ‖s‖ < π * infDist v S2pi
    rw [mem_closedBall_zero_iff] at hs; linarith

/-! ### Watson's lemma for `∫₀^∞ e^{−s/t}E(û, s) ds`, `Im û > 0` -/

lemma n76_m_seg_real (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    n76_mSeg f t r = ∫ s in (0 : ℝ)..r, cexp (-(s : ℂ) / t) * f s := by
  rw [n76_mSeg]
  have h := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ cexp (-(s : ℂ) / t) * f s) hr.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have e : (∫ x in (0 : ℝ)..1, cexp (-((r : ℂ) * x) / t) * f (r * x)) =
      ∫ x in (0 : ℝ)..1, cexp (-((r * x : ℝ) : ℂ) / t) * f ((r * x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; push_cast; rfl
  rw [e, h, Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one,
    one_mul]

lemma n76_m_lapE_watson {v : ℂ} (hv : 0 < v.im) (N : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖LapE t v - ∑ n ∈ Finset.range N, n76_mE v n * (t : ℂ) ^ (n + 1)‖ ≤ C * t ^ (N + 1) := by
  have hz := norm_exp_Iu_lt hv
  have hd := n76_m_infDist_pos (n76_m_notMem_of_im hv.ne')
  set r := π * infDist v S2pi / 4 with hr_def
  have hr : 0 < r := by positivity
  have hf := n76_m_Econv_diff (v := v) (R := 2 * r) (by rw [hr_def]; nlinarith [Real.pi_pos])
  clear_value r
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) (2 * r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono sphere_subset_closedBall)
  obtain ⟨C₁, hC₁⟩ := n76_m_seg_watson (B := B) (by positivity : 0 < 2 * r) hr N
  set c := cz (cexp (I * v))
  have hc0 : 0 ≤ c := cz_nonneg hz
  refine ⟨C₁ + c * Real.exp (2 * c) * 2 * ((N + 1).factorial * (1 / (r / 2)) ^ (N + 1)),
    fun t ht ht1 ↦ ?_⟩
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hI := integrableOn_lapE hv hτ
  have hsplit : LapE t v = n76_mSeg (fun s ↦ Econv (v, s)) t r +
      ∫ s in Ioi r, cexp (-(s : ℂ) / t) * Econv (v, (s : ℂ)) := by
    rw [n76_m_seg_real _ hr, LapE, ← Ioc_union_Ioi_eq_Ioi hr.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hr.le)),
      intervalIntegral.integral_of_le hr.le]
  have h1 := hC₁ _ hf hB (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; linarith)
    (by simp) t ht ht1
  -- the tail
  have htail : ‖∫ s in Ioi r, cexp (-(s : ℂ) / t) * Econv (v, (s : ℂ))‖ ≤
      c * Real.exp (2 * c) * 2 * ((N + 1).factorial * (1 / (r / 2)) ^ (N + 1)) * t ^ (N + 1) := by
    have hk : -(1 / (2 * t)) < 0 := by
      have : 0 < 1 / (2 * t) := by positivity
      linarith
    have hgi : IntegrableOn (fun s : ℝ ↦ c * Real.exp (2 * c * t) *
        Real.exp (-(1 / (2 * t)) * s)) (Ioi r) :=
      (integrableOn_exp_mul_Ioi hk r).const_mul _
    have hpt : ∀ s ∈ Ioi r, ‖cexp (-(s : ℂ) / t) * Econv (v, (s : ℂ))‖ ≤
        c * Real.exp (2 * c * t) * Real.exp (-(1 / (2 * t)) * s) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hr.le.trans (le_of_lt hs)
      rw [norm_mul, norm_cexp_neg_div]
      have hE := norm_Econv_real_le hz s
      rw [abs_of_nonneg hs0] at hE
      have h2 := two_sqrt_le hc0 hs0 (by positivity : 0 < 1 / (2 * t))
      have hre : (1 / (t : ℂ)).re = 1 / t := by
        rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
      rw [hre]
      calc Real.exp (-(1 / t) * s) * ‖Econv (v, (s : ℂ))‖
          ≤ Real.exp (-(1 / t) * s) * (c * Real.exp (2 * √(c * s))) := by gcongr
        _ ≤ Real.exp (-(1 / t) * s) * (c * Real.exp (1 / (2 * t) * s + c / (1 / (2 * t)))) := by
            gcongr
        _ = c * Real.exp (2 * c * t) * Real.exp (-(1 / (2 * t)) * s) := by
            rw [show c / (1 / (2 * t)) = 2 * c * t by field_simp]
            rw [mul_left_comm, ← Real.exp_add, mul_assoc c, mul_comm (Real.exp (2 * c * t)),
              ← Real.exp_add]
            congr 2; field_simp; ring
    refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ hpt))).trans ?_
    rw [integral_const_mul, integral_exp_mul_Ioi hk]
    have he := exp_neg_div_le (by positivity : 0 < r / 2) ht (N + 1)
    have e1 : -Real.exp (-(1 / (2 * t)) * r) / -(1 / (2 * t)) =
        2 * t * Real.exp (-((r / 2) / t)) := by
      field_simp
    rw [e1]
    have hct : Real.exp (2 * c * t) ≤ Real.exp (2 * c) := Real.exp_le_exp.2 (by nlinarith)
    have htN : t * t ^ (N + 1) ≤ t ^ (N + 1) := by
      calc t * t ^ (N + 1) ≤ 1 * t ^ (N + 1) := by gcongr
        _ = t ^ (N + 1) := one_mul _
    calc c * Real.exp (2 * c * t) * (2 * t * Real.exp (-((r / 2) / t)))
        ≤ c * Real.exp (2 * c) * (2 * t * ((N + 1).factorial * (t / (r / 2)) ^ (N + 1))) := by
          gcongr
      _ = c * Real.exp (2 * c) * 2 * ((N + 1).factorial * (1 / (r / 2)) ^ (N + 1)) *
            (t * t ^ (N + 1)) := by field_simp; rw [div_pow, div_pow, mul_pow]; field_simp
      _ ≤ _ := by gcongr
  rw [hsplit, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  have h1' : ‖n76_mSeg (fun s ↦ Econv (v, s)) t r -
      ∑ n ∈ Finset.range N, n76_mE v n * (t : ℂ) ^ (n + 1)‖ ≤ C₁ * t ^ (N + 1) := h1
  linarith

/-! ### The other expansion: `e^{t/8}(1 + ∫) = exp(Σ q_m(z)t^m + R)`, `Im û > 0` -/

lemma n76_m_rhs {v : ℂ} (hv : 0 < v.im) (K : ℕ) :
    ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      ‖cexp ((t : ℂ) / 8) * (1 + LapE t v) - ∑ n ∈ Finset.range (2 * K + 2),
        eRec (qf (cexp (I * v))) n * (t : ℂ) ^ n‖ ≤ C * t ^ (2 * K + 2) := by
  set z := cexp (I * v)
  have hz : ‖z‖ < 1 := norm_exp_Iu_lt hv
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have hz1' : (0 : ℝ) < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  set f : ℂ → ℂ := fun τ ↦ cexp (QK (K + 1) z τ)
  have hf : Differentiable ℂ f := by simp only [f, QK]; fun_prop
  obtain ⟨B₂, hB₂⟩ := (isCompact_sphere (0 : ℂ) 2).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  set ρ := CP191 (K + 2) / ‖1 - z‖ ^ (2 * (K + 2) - 1)
  have hρ : 0 ≤ ρ := by
    have : 0 ≤ CP191 (K + 2) := by unfold CP191 EN; positivity
    positivity
  refine ⟨2 * B₁ * ρ + 2 * B₂, min 1 (1 / (ρ + 1)), lt_min one_pos (by positivity),
    fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
  have htρ : t ≤ 1 / (ρ + 1) := htt.trans (min_le_right _ _)
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hSec : (t : ℂ) ∈ V189.Sec := ⟨hτ, by simp; positivity⟩
  -- `1 + ∫ = exp(∫e^{−s/t}ρ̂)`
  have hξ : 0 < (1 / (t : ℂ)).re := inv_re_pos hτ |>.trans_eq (by simp)
  have hL : 1 + LapE t v = cexp (lapR v (1 / t)) := by
    have h := laplace_Econv hz hξ
    have e : LapE t v = ∫ x in Ioi (0 : ℝ), cexp (-(1 / (t : ℂ)) * x) * Econv (v, (x : ℂ)) := by
      rw [LapE]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      congr 1; ring_nf
    rw [e, h]; ring
  have hR : lapR v (1 / t) = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * (t : ℂ)) ^ (2 * j + 1) * Lneg (2 * j) z + RK (K + 2) z t := by
    have h1 := V210.logPoch_eq hz hτ
    have h2 := (lemmaP191 (K := K + 2) (by omega) hSec).1 z hz
    rw [show K + 2 - 1 = K + 1 by omega] at h2
    have e : lapR v (1 / t) = ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / t) * rhoHat z s := by
      rw [lapR]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [convR_zero]; congr 1; congr 1; ring
    rw [e]
    linear_combination h2 - h1
  have hexp : cexp ((t : ℂ) / 8) * (1 + LapE t v) = f t * cexp (RK (K + 2) z t) := by
    rw [hL, hR, ← Complex.exp_add, ← Complex.exp_add]
    rw [QK_eq]; congr 1; ring
  have hRK : ‖RK (K + 2) z t‖ ≤ ρ * t ^ (2 * K + 3) := by
    have h := (lemmaP191 (K := K + 2) (by omega) hSec).2.2.1 z hz.le hz1
    rw [show 2 * (K + 2) - 1 = 2 * K + 3 by omega, Complex.norm_real,
      Real.norm_of_nonneg ht.le] at h
    simp only [ρ]; rw [show 2 * (K + 2) - 1 = 2 * K + 3 by omega]
    calc ‖RK (K + 2) z t‖ ≤ CP191 (K + 2) * t ^ (2 * K + 3) / ‖1 - z‖ ^ (2 * K + 3) := h
      _ = _ := by ring
  have htp : t ^ (2 * K + 3) ≤ t ^ (2 * K + 2) := pow_le_pow_of_le_one ht.le ht1 (by omega)
  have htp1 : t ^ (2 * K + 3) ≤ t := by
    calc t ^ (2 * K + 3) = t * t ^ (2 * K + 2) := by ring
      _ ≤ t * 1 := by gcongr; exact pow_le_one₀ ht.le ht1
      _ = t := mul_one t
  have hRK1 : ‖RK (K + 2) z t‖ ≤ 1 := by
    have : ρ * t ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at htρ; nlinarith
    calc ‖RK (K + 2) z t‖ ≤ ρ * t ^ (2 * K + 3) := hRK
      _ ≤ ρ * t := by gcongr
      _ ≤ 1 := this
  have hft : ‖f t‖ ≤ B₁ := hB₁ _ (by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht1)
  have htay := taylor_unif hf (fun w hw ↦ hB₂ w (by simpa using hw)) (2 * K + 2) (τ := (t : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht1)
  have hsum : ∑ n ∈ Finset.range (2 * K + 2), iteratedDeriv n f 0 / n.factorial * (t : ℂ) ^ n =
      ∑ n ∈ Finset.range (2 * K + 2), eRec (qf z) n * (t : ℂ) ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n < 2 * (K + 1) := by have := Finset.mem_range.1 hn; omega
    have hf0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp only [f]; rw [iteratedDeriv_expQK (K + 1) z hn']; field_simp
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg ht.le] at htay
  rw [hexp]
  have e : f t * cexp (RK (K + 2) z t) - ∑ n ∈ Finset.range (2 * K + 2),
      eRec (qf z) n * (t : ℂ) ^ n = f t * (cexp (RK (K + 2) z t) - 1) +
        (f t - ∑ n ∈ Finset.range (2 * K + 2), eRec (qf z) n * (t : ℂ) ^ n) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h3 := Complex.norm_exp_sub_one_le hRK1
  have hB10 : 0 ≤ B₁ := (norm_nonneg _).trans hft
  calc ‖f t‖ * ‖cexp (RK (K + 2) z t) - 1‖ +
        ‖f t - ∑ n ∈ Finset.range (2 * K + 2), eRec (qf z) n * (t : ℂ) ^ n‖
      ≤ B₁ * (2 * (ρ * t ^ (2 * K + 2))) + 2 * B₂ * t ^ (2 * K + 2) := by
        gcongr
        calc ‖cexp (RK (K + 2) z t) - 1‖ ≤ 2 * ‖RK (K + 2) z t‖ := h3
          _ ≤ 2 * (ρ * t ^ (2 * K + 2)) := by gcongr; exact hRK.trans (by gcongr)
    _ = (2 * B₁ * ρ + 2 * B₂) * t ^ (2 * K + 2) := by ring

/-- The identity for `Im û > 0`, by uniqueness of the expansion at `t → 0⁺`. -/
lemma n76_m_borel_UH {v : ℂ} (hv : 0 < v.im) (k : ℕ) :
    n76_mConv v k = eRec (qf (cexp (I * v))) k := by
  obtain ⟨C, hC⟩ := n76_m_lapE_watson hv k
  obtain ⟨C', t₁, ht₁, hC'⟩ := n76_m_rhs hv k
  set S := ∑ i ∈ Finset.range (k + 1), 2 * ‖n76_mEps v i‖
  have hlhs : ∀ x : ℝ, 0 < x → x ≤ 1 →
      ‖cexp ((x : ℂ) / 8) * (1 + LapE x v) - ∑ j ∈ Finset.range (k + 1),
        n76_mConv v j * (1 * (x : ℂ)) ^ j‖ ≤ (3 * C + S) * x ^ (k + 1) := by
    intro x hx hx1
    simp only [one_mul]
    have h1 := hC x hx hx1
    have h2 := n76_m_exp8_mul (n76_mEps v) (k + 1) hx hx1
    have hs := n76_m_sum_eps v k (x : ℂ)
    have he : ‖cexp ((x : ℂ) / 8)‖ ≤ 3 := by
      rw [show (x : ℂ) / 8 = ((x / 8 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
      calc Real.exp (x / 8) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        _ ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        _ ≤ 3 := by norm_num
    have e : cexp ((x : ℂ) / 8) * (1 + LapE x v) - ∑ j ∈ Finset.range (k + 1),
        n76_mConv v j * (x : ℂ) ^ j = cexp ((x : ℂ) / 8) * (LapE x v -
          ∑ n ∈ Finset.range k, n76_mE v n * (x : ℂ) ^ (n + 1)) +
        (cexp ((x : ℂ) / 8) * (∑ i ∈ Finset.range (k + 1), n76_mEps v i * (x : ℂ) ^ i) -
          ∑ j ∈ Finset.range (k + 1), n76_mConv v j * (x : ℂ) ^ j) := by
      rw [← hs]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans h1
      nlinarith [pow_pos hx (k + 1)]
    calc ‖cexp ((x : ℂ) / 8)‖ * ‖LapE x v -
          ∑ n ∈ Finset.range k, n76_mE v n * (x : ℂ) ^ (n + 1)‖ +
        ‖cexp ((x : ℂ) / 8) * (∑ i ∈ Finset.range (k + 1), n76_mEps v i * (x : ℂ) ^ i) -
          ∑ j ∈ Finset.range (k + 1), n76_mConv v j * (x : ℂ) ^ j‖
        ≤ 3 * (C * x ^ (k + 1)) + S * x ^ (k + 1) := by
          gcongr
          exact h2
      _ = (3 * C + S) * x ^ (k + 1) := by ring
  have hC'0 : 0 ≤ C' := by
    have := (norm_nonneg _).trans (hC' t₁ ht₁ le_rfl)
    nlinarith [pow_pos ht₁ (2 * k + 2)]
  have hrhs : ∀ x : ℝ, 0 < x → x ≤ min 1 t₁ →
      ‖cexp ((x : ℂ) / 8) * (1 + LapE x v) - ∑ j ∈ Finset.range (2 * k + 2),
        eRec (qf (cexp (I * v))) j * (1 * (x : ℂ)) ^ j‖ ≤ C' * x ^ (k + 1) := by
    intro x hx hx1
    simp only [one_mul]
    refine (hC' x hx (hx1.trans (min_le_right _ _))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le (hx1.trans (min_le_left _ _))
      (by omega)) hC'0
  have h := QSeries.Analytic.apu_coeff_eq (F := fun x : ℝ ↦ cexp ((x : ℂ) / 8) * (1 + LapE x v))
    (le_refl (k + 1)) (by omega : k + 1 ≤ 2 * k + 2) one_ne_zero one_pos (lt_min one_pos ht₁)
    hlhs hrhs
  exact h k (Nat.lt_succ_self k)

/-! ### All `û ∉ 2πℤ`: the identity theorem -/

lemma n76_m_mE_eq (v : ℂ) (n : ℕ) : n76_mE v n =
    n.factorial * QSeries.Analytic.taylorCoeff (fun s ↦ Econv (v, s)) n := by
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [QSeries.Analytic.taylorCoeff, n76_mE]; field_simp

lemma n76_m_diff_mE (n : ℕ) : DifferentiableOn ℂ (fun v ↦ n76_mE v n) S2piᶜ := by
  have h := QSeries.Analytic.differentiableOn_taylorCoeff_param (f := fun a x ↦ Econv (a, x))
    isOpen_Omega Econv_differentiableOn (U := S2piᶜ) (fun a ha ↦ n76_m_omega_zero ha) n
  simp_rw [n76_m_mE_eq]
  exact h.const_mul _

lemma n76_m_diff_conv (k : ℕ) : DifferentiableOn ℂ (fun v ↦ n76_mConv v k) S2piᶜ := by
  unfold n76_mConv
  refine DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.mul ?_ (differentiableOn_const _)
  rcases i with _ | n
  · exact differentiableOn_const _
  · exact n76_m_diff_mE n

lemma n76_m_diff_qf (m : ℕ) {v : ℂ} (hv : v ∉ S2pi) :
    DifferentiableAt ℂ (fun y ↦ qf (cexp (I * y)) m) v := by
  have hne : 1 - cexp (I * v) ≠ 0 := fun h ↦ hv ((n76_m_mem_S2pi_iff v).2 (by
    linear_combination -h))
  unfold qf Lneg
  split_ifs <;> fun_prop (disch := exact hne)

lemma n76_m_diff_eRec (k : ℕ) :
    DifferentiableOn ℂ (fun v ↦ eRec (qf (cexp (I * v))) k) S2piᶜ := fun v hv ↦
  (differentiableAt_eRec (q := fun y m ↦ qf (cexp (I * y)) m) (fun m ↦ n76_m_diff_qf m hv)
    k).differentiableWithinAt

/-- **The Taylor coefficients of `E` in `s`** (Lemma P238 Remark 1 of v210 with the convolution
of Lemma P298 (a) of v230): for `û ∉ 2πℤ`, `Σ_{i≤k} ε_i(û)(1/8)^{k−i}/(k−i)! = e_k(q(e^{iû}))`,
where `Σ_k e_k(q)τ^k = exp(Σ_m q_mτ^m)` and `q_m(z)` are the coefficients of
`τ/8 + Σ_{k≥1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!`. -/
theorem n76_m_borel {v : ℂ} (hv : v ∉ S2pi) (k : ℕ) :
    n76_mConv v k = eRec (qf (cexp (I * v))) k := by
  have hI : I ∉ S2pi := n76_m_notMem_of_im (by simp)
  have hloc : (fun v ↦ n76_mConv v k) =ᶠ[𝓝 I] fun v ↦ eRec (qf (cexp (I * v))) k := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show (0 : ℝ) < I.im by simp)] with w hw
    exact n76_m_borel_UH hw k
  exact (QSeries.Analytic.eventuallyEq_of_isPreconnected n76_m_isOpen_compl subset_rfl
    n76_m_isPreconnected_compl (n76_m_diff_conv k) (n76_m_diff_eRec k) hI hv hloc).eq_of_nhds

end MockTheta.N76
