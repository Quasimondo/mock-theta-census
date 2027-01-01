module

public import MockTheta.N77AB3SecI
public import MockTheta.N71ZT231
import Mathlib.Tactic

/-!
# The sector at `q = −1` for `g(n)` (v285 Theorem 329): pointwise bounds

On `τ = t(1 + iσ)`, `t = t_n`, `J = J(n)`, with `S_J(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j`:
* `n77_ab3_Rm_mid`: `|g_i(τ) − S_J(τ)|e^{nt} ≤ Ct^{−k}e^{0.1265/t}` for `0 ≤ σ ≤ 8` (Lemma P271 (b)
  of v218 for `σ ≥ 0.4`, Lemma P250 of v212 for `σ ≤ 0.4`; the bound `hRm` of the proof of
  `N71.n71_f_D3_mid`, without the factor `θ₃`);
* `n77_ab3_seg_sum`: the segment against a finite sum of Bessel terms, the arc bounded by the
  maximum of the sum on the circle.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.Z7 MockTheta.N71

/-- `|g_i(τ) − S_J(τ)|e^{nt} ≤ Ct^{−k}e^{0.1265/t}` for `0 ≤ σ ≤ 8`. -/
lemma n77_ab3_Rm_mid : ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → n71_f_t n ≤ ε₀ →
    ∀ σ : ℝ, 0 ≤ σ → σ ≤ 8 →
      ‖gc I (n71_tau (n71_f_t n) σ) - ((√(2 / √3) : ℝ) : ℂ) *
          cexp (V211.A1 / n71_tau (n71_f_t n) σ) *
          ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n71_tau (n71_f_t n) σ ^ j‖ *
        Real.exp (n * n71_f_t n) ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n) := by
  obtain ⟨t₁, ht₁, C₁, k₁, hC₁⟩ := n71_z_P271b
  obtain ⟨B, hρ, hs1, t₂, κ₀, C₂, ht₂, hκ₀, hH⟩ := n71_h_H250
  set Cr := |C₁| * (1 + 80 * Real.exp 3) + |C₂| * (1 + 36 * Real.exp 3)
  refine ⟨Cr, k₁ + 5, min (min t₁ t₂) 0.004, by positivity, fun n hn htn σ hσ0 hσ8 ↦ ?_⟩
  set t := n71_f_t n
  set J := n71_f_J n
  have ht1 : t ≤ t₁ := htn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht4 : t ≤ 0.004 := htn.trans (min_le_right _ _)
  have hc := n71_f_cut_of hn ht4
  have ht := hc.pos
  have h1t := hc.one_le_inv
  have hJ1 := hc.one_le_J
  set Rm := gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (V211.A1 / n71_tau t σ) *
    ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j
  rcases le_total 0.4 σ with h4 | h4
  · have hR := hC₁ t σ J ht ht1 h4 hσ8 hJ1
    have hK1 := n71_f_K1 hc h4 hσ8
    have hb : 0 ≤ Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) +
        J * n71_MJ J ‖n71_tau t σ‖ σ := by
      have := n71_f_MJ_nonneg (J := J) (r := ‖n71_tau t σ‖) (σ := σ)
        (by rw [n71_f_norm_tau ht]; positivity) (by linarith [n71_f_gam_pos σ])
      positivity
    have hR' : ‖Rm‖ ≤ |C₁| * (1 / t) ^ k₁ * (‖cexp (V211.A1 / n71_tau t σ)‖ *
        (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ)) := by
      refine hR.trans ?_
      rw [div_eq_mul_one_div C₁, ← one_div_pow, mul_assoc]
      gcongr; exact le_abs_self C₁
    calc ‖Rm‖ * Real.exp (n * t) ≤ |C₁| * (1 / t) ^ k₁ * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (n * t) * (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) +
            J * n71_MJ J ‖n71_tau t σ‖ σ)) := by
          have := mul_le_mul_of_nonneg_right hR' (Real.exp_pos (n * t)).le
          refine this.trans (le_of_eq ?_); ring
      _ ≤ |C₁| * (1 / t) ^ k₁ * ((1 + 80 * Real.exp 3) * (1 / t) ^ 3 *
          Real.exp (0.1265 / t)) := by gcongr
      _ = |C₁| * (1 + 80 * Real.exp 3) * (1 / t) ^ (k₁ + 3) * Real.exp (0.1265 / t) := by
          ring
      _ ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (0.1265 / t) := by
          gcongr
          · simp only [Cr]; have : 0 ≤ |C₂| * (1 + 36 * Real.exp 3) := by positivity
            linarith
          · omega
  · have hσ15 : σ ≤ √15 := le_trans h4 (by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    have hR := hH t σ J ht ht2 hσ0 hσ15 hJ1
    have hK2 := n71_f_K2 hc B hρ hs1 hκ₀ hσ0 h4
    have hb : 0 ≤ Real.exp (-(κ₀ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
        J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re := by
      have := B.MJ_nonneg (J := J) (κ := (1 / ((t : ℂ) * (1 + σ * I))).re)
        (by rw [re_inv_tau ht]; positivity)
      positivity
    rw [show ((t : ℂ) * (1 + σ * I)) = n71_tau t σ from rfl] at hb
    have hR' : ‖Rm‖ ≤ |C₂| * (1 / t) ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
        (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) + J * B.MJ J (1 / n71_tau t σ).re)) := by
      refine hR.trans ?_
      rw [div_eq_mul_one_div C₂, ← one_div_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂)
        (by positivity)) (mul_nonneg (norm_nonneg _) hb)
    calc ‖Rm‖ * Real.exp (n * t) ≤ |C₂| * (1 / t) ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (n * t) * (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) +
            J * B.MJ J (1 / n71_tau t σ).re)) := by
          have := mul_le_mul_of_nonneg_right hR' (Real.exp_pos (n * t)).le
          refine this.trans (le_of_eq ?_); ring
      _ ≤ |C₂| * (1 / t) ^ 2 * ((1 + 36 * Real.exp 3) * (1 / t) ^ 3 *
          Real.exp (0.1265 / t)) := by gcongr
      _ = |C₂| * (1 + 36 * Real.exp 3) * (1 / t) ^ 5 * Real.exp (0.1265 / t) := by ring
      _ ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (0.1265 / t) := by
          gcongr
          · simp only [Cr]; have : 0 ≤ |C₁| * (1 + 80 * Real.exp 3) := by positivity
            linarith
          · omega

/-- **The segment against a finite sum of Bessel terms**: with `R = t(1 + μ²)^{1/2}` and
`|Σ_j c_je^{A/z+nz}z^j| ≤ M` on the arc `|z| = R`, `Re z ≤ t`:
`|(t/2π)∫_{−μ}^{μ}Σ_j c_je^{A/τ+nτ}τ^j dσ − Σ_j c_j𝔅_j(A, n)| ≤ RM`. -/
theorem n77_ab3_seg_sum (A : ℂ) (n : ℝ) (J : ℕ) (c : ℕ → ℂ) {t μ M : ℝ} (ht : 0 < t)
    (hμ : 0 ≤ μ) (hμ80 : μ ^ 2 ≤ 80)
    (hF : ∀ z : ℂ, ‖z‖ = t * √(1 + μ ^ 2) → z.re ≤ t →
      ‖∑ j ∈ Finset.range J, c j * bI A n j z‖ ≤ M) :
    ‖((t / (2 * π) : ℝ) : ℂ) * (∫ σ in (-μ)..μ,
        ∑ j ∈ Finset.range J, c j * bI A n j ((t : ℂ) * (1 + σ * I))) -
        ∑ j ∈ Finset.range J, c j * z7_bess A n j‖ ≤ t * √(1 + μ ^ 2) * M := by
  set R := t * √(1 + μ ^ 2)
  have hs1 : 1 ≤ √(1 + μ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have hR : 0 < R := by positivity
  have hR9 : R ≤ 9 * t := by
    have : √(1 + μ ^ 2) ≤ 9 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    simp only [R]; nlinarith
  set x : ℝ := 1 / √(1 + μ ^ 2)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one (by positivity)]; exact hs1
  set θ₀ := Real.arccos x
  have hc0 : R * Real.cos θ₀ = t := by
    rw [Real.cos_arccos (by linarith) hx1]; simp only [R, x]; field_simp
  have hs0 : R * Real.sin θ₀ = μ * t := by
    rw [Real.sin_arccos]
    have hsq : 1 - x ^ 2 = (μ / √(1 + μ ^ 2)) ^ 2 := by
      simp only [x]; rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [hsq, Real.sqrt_sq (by positivity)]; simp only [R]; field_simp
  have h0 : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hπ : θ₀ ≤ π := Real.arccos_le_pi _
  set f : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range J, c j * bI A n j z
  have hd : DifferentiableOn ℂ f {0}ᶜ := by
    intro z hz
    exact (DifferentiableOn.fun_sum fun j _ ↦
      (differentiableOn_Bj_integrand A n j).const_mul (c j)) z hz
  have hsplit := n77_ab3_circle_split (f := f) ht hR hR9 hc0 hs0 h0 hπ
    (hd.mono fun z hz h ↦ by rw [Set.mem_singleton_iff] at h; rw [h] at hz; simp at hz)
    (hd.continuousOn.mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith)
  have hB : (∮ z in C(0, R), f z) = 2 * π * I * ∑ j ∈ Finset.range J, c j * z7_bess A n j := by
    have hcb : ∀ j, Continuous fun θ : ℝ ↦ bI A n j (circleMap 0 R θ) := fun j ↦
      (differentiableOn_Bj_integrand A n j).continuousOn.comp_continuous
        (continuous_circleMap 0 R) fun θ h ↦ by
          rw [Set.mem_singleton_iff] at h
          have := congrArg norm h
          rw [norm_circleMap_zero, abs_of_pos hR, norm_zero] at this; linarith
    have hterm : ∀ j, (∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap 0 R) θ • (c j * bI A n j (circleMap 0 R θ))) =
          c j * (2 * π * I * z7_bess A n j) := fun j ↦ by
      have e : (fun θ ↦ deriv (circleMap 0 R) θ • (c j * bI A n j (circleMap 0 R θ))) =
          fun θ ↦ c j * (deriv (circleMap 0 R) θ • bI A n j (circleMap 0 R θ)) := by
        funext θ; simp only [smul_eq_mul]; ring
      rw [e, intervalIntegral.integral_const_mul]
      congr 1
      rw [← z7_Bj_eq_bess, ← Bj_radius A n j hR, circleIntegral]
      rfl
    simp only [f, circleIntegral, Finset.smul_sum]
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ ?_), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hterm]; ring
    · refine Continuous.intervalIntegrable ?_ _ _
      simp only [deriv_circleMap, smul_eq_mul]
      exact ((continuous_circleMap 0 R).mul continuous_const).mul
        (continuous_const.mul (hcb j))
  set S := ∫ σ in (-μ)..μ, f ((t : ℂ) * (1 + σ * I))
  set Arc := ∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * f (circleMap 0 R θ)
  have hS : (∫ σ in (-μ)..μ, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) =
      S * ((t : ℂ) * I) := intervalIntegral.integral_mul_const _ _
  rw [hS, hB] at hsplit
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have he : ((t / (2 * π) : ℝ) : ℂ) * S - ∑ j ∈ Finset.range J, c j * z7_bess A n j =
      -((2 * π * I)⁻¹ * Arc) := by
    have hz : ∑ j ∈ Finset.range J, c j * z7_bess A n j =
        (2 * π * I)⁻¹ * (S * ((t : ℂ) * I) + Arc) := by
      rw [← hsplit]; field_simp
    rw [hz]; push_cast; field_simp; ring
  have harc : ‖Arc‖ ≤ R * M * |2 * π - θ₀ - θ₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [uIoc_of_le (by linarith)] at hθ
    have hθ' : θ ∈ Icc θ₀ (2 * π - θ₀) := ⟨hθ.1.le, hθ.2⟩
    have hnc : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, hnc]
    refine mul_le_mul_of_nonneg_left (hF _ hnc ?_) hR.le
    have hre : (circleMap 0 R θ).re = R * Real.cos θ := by
      rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]; ring
    rw [hre, ← hc0]
    exact mul_le_mul_of_nonneg_left (cos_le_of_mem_arc h0 hθ') hR.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF ((t : ℂ) * (1 + μ * I)) (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
      show (1 : ℂ) + μ * I = ((1 : ℝ) : ℂ) + μ * I by simp, Complex.norm_add_mul_I, one_pow])
    (by simp))
  rw [he, norm_neg, norm_mul, norm_two_pi_I_inv]
  have hl : |2 * π - θ₀ - θ₀| ≤ 2 * π := by
    rw [abs_le]; constructor <;> linarith
  calc (2 * π)⁻¹ * ‖Arc‖ ≤ (2 * π)⁻¹ * (R * M * (2 * π)) := by
        gcongr; exact harc.trans (by gcongr)
    _ = R * M := by field_simp

end MockTheta.N77
