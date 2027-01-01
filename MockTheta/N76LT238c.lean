module

public import MockTheta.N76LT238b
public import MockTheta.N76ICor92d
public import QSeries.Analytic.ExpMulTrunc
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v228 Theorem 238 (b)–(d): the expansion of `K₊ + i·K₋` and of `K₊` to all orders

Setting of `MockTheta.N76LT238a`, `MockTheta.N76LT238b`.

* `n76_lw_tail`: the part `|λ| ≥ 1/4` of the integral of Theorem 238 (a) is `O(e^{−a/|τ|})`
  (Lemma P293);
* `n76_lw_exist`: `e^{−iV/(2τ)}(K₊ + i·K₋) = Σ_{j<J} γ′_jτ^j + O(|τ|^J)` on `𝒰` with numbers
  `γ′_j` (Lemma P295 via `n76_lv_local`, `e^{τ/8}` by `QSeries.Analytic.emt_exp_mul`);
* `n76_lw_ident`: on the ray `τ = t(1 + i)` (`arg τ = π/4`; the text uses `π/6`) Lemma P267 (b)
  of v217 with `K₊ = G(i; q)/e₁ + (o₂/e₁)K₋` (Corollary 92 (a)) and Theorem 237 (b) give
  `γ′_j = (2/√3)^{1/2}β_j` (`QSeries.Analytic.apu_coeff_eq`);
* `n76_T238b`, `n76_T238c`, `n76_T238d`, `n76_T238`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N71
  QSeries.Analytic

/-- `e^{−a/ρ} ≤ n!·ρⁿ/aⁿ`. -/
lemma n76_lw_expsmall {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (n : ℕ) :
    Real.exp (-(a / ρ)) ≤ n.factorial / a ^ n * ρ ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := a / ρ) (by positivity) n
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  calc (1 : ℝ) = (n.factorial / a ^ n * ρ ^ n) * (a ^ n / (n.factorial * ρ ^ n)) := by
        field_simp
    _ ≤ (n.factorial / a ^ n * ρ ^ n) * Real.exp (a / ρ) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith

/-! ### The tail -/

/-- The integrand of Theorem 238 (a) is continuous and bounded by `C·e^{−h_φ(λ)/ρ}`. -/
lemma n76_lw_F_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      Continuous (n76_lu_F (ρ * cexp (φ * I))) ∧ ∀ l : ℝ,
        ‖n76_lu_F (ρ * cexp (φ * I)) l‖ ≤ C * Real.exp (-(0.05 * min (l ^ 2) |l| / ρ)) := by
  have hpi := Real.pi_pos
  obtain ⟨-, CA, hCA0, hCA⟩ := n76_T238a
  refine ⟨CA * (1 + CA), by positivity, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ⟨?_, fun l ↦ ?_⟩⟩
  · set τ : ℂ := ρ * cexp (φ * I)
    have h292 := n76_jb_P292b hρ (by positivity : (0 : ℝ) < π / 12) hφ1 hφ2
    have hline : Continuous (fun l : ℝ ↦ (-(π / 6 : ℂ) + l * n76_gp_eth + π / 2)) := by
      unfold n76_gp_eth; fun_prop
    have hcB : Continuous (fun l : ℝ ↦ n48_fB τ (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2)) :=
      h292.1.continuousOn.comp_continuous hline n76_lu_mem_S
    have hcS : Continuous (fun l : ℝ ↦ n76_sq (-(π / 6) + l * n76_gp_eth + π / 2)) :=
      n76_sq_diff.continuousOn.comp_continuous hline n76_lu_mem_S
    have hcf : Continuous n76_gp_f :=
      continuous_iff_continuousAt.2 fun l ↦ (n76_gp_hasDerivAt_f l).continuousAt
    unfold n76_lu_F
    exact (((by unfold n76_gp_eth; fun_prop : Continuous fun l : ℝ ↦
      cexp (I * (-(π / 6) + l * n76_gp_eth) / 2)).mul hcS).mul hcB).mul
      ((hcf.neg.div_const _).cexp)
  · obtain ⟨hA, hB⟩ := hCA ρ φ hρ hρ2 hφ1 hφ2 l
    have hBn : ‖n48_fB (ρ * cexp (φ * I)) (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2)‖ ≤
        1 + CA := by
      have := norm_sub_norm_le (n48_fB (ρ * cexp (φ * I)) (π / 12)
        (-(π / 6) + l * n76_gp_eth + π / 2)) 1
      rw [norm_one] at this
      have : CA * ρ ≤ CA := by nlinarith
      linarith
    have hE : ‖cexp (-n76_gp_f l / (ρ * cexp (φ * I)))‖ ≤
        Real.exp (-(0.05 * min (l ^ 2) |l| / ρ)) := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 ?_
      have e1 : (-n76_gp_f l / (ρ * cexp (φ * I))).re = -(n76_gp_h φ l / ρ) := by
        rw [n76_gp_h, show -n76_gp_f l / (ρ * cexp (φ * I)) =
          ((-1 / ρ : ℝ) : ℂ) * (cexp (-(φ * I)) * n76_gp_f l) by
          rw [Complex.exp_neg]; push_cast; field_simp, re_ofReal_mul]; ring
      rw [e1, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (n76_gp_P293 hφ1 hφ2.le l) hρ.le
    unfold n76_lu_F
    rw [norm_mul, norm_mul]
    calc ‖cexp (I * (-(π / 6) + l * n76_gp_eth) / 2) *
          n76_sq (-(π / 6) + l * n76_gp_eth + π / 2)‖ *
          ‖n48_fB (ρ * cexp (φ * I)) (π / 12) (-(π / 6) + l * n76_gp_eth + π / 2)‖ *
          ‖cexp (-n76_gp_f l / (ρ * cexp (φ * I)))‖
        ≤ CA * (1 + CA) * Real.exp (-(0.05 * min (l ^ 2) |l| / ρ)) := by gcongr

/-- **The tail**: `|∫_ℝ − ∫_{−1/4}^{1/4}| ≤ C·e^{−a/ρ}` on `𝒰`. -/
theorem n76_lw_tail : ∃ C a : ℝ, 0 < a ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
    Integrable (n76_lu_F (ρ * cexp (φ * I))) ∧
    ‖(∫ l, n76_lu_F (ρ * cexp (φ * I)) l) -
      ∫ l in (-(1 / 4 : ℝ))..(1 / 4), n76_lu_F (ρ * cexp (φ * I)) l‖ ≤
      C * Real.exp (-(a / ρ)) := by
  obtain ⟨C, hC0, hC⟩ := n76_lw_F_bound
  set I₀ := ∫ l : ℝ, Real.exp (-(0.0125 * |l|))
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨C * I₀, 1 / 640, by norm_num, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨hcont, hb⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  set F := n76_lu_F (ρ * cexp (φ * I))
  have hint : Integrable F := by
    refine integrable_of_bound_exp_abs hcont (C := C) (κ := 0.05 / ρ) (R₀ := 1) (by positivity)
      fun l hl ↦ (hb l).trans ?_
    have h1 : min (l ^ 2) |l| = |l| := min_eq_right (by rw [← sq_abs]; nlinarith)
    rw [h1]
    gcongr
    rw [div_mul_eq_mul_div]
  refine ⟨hint, ?_⟩
  set S := Ioc (-(1 / 4 : ℝ)) (1 / 4)
  have hsplit := integral_add_compl (s := S) measurableSet_Ioc hint
  rw [intervalIntegral.integral_of_le (by norm_num), ← hsplit, add_sub_cancel_left]
  set G : ℝ → ℝ := fun l ↦ C * Real.exp (-(1 / 640 / ρ)) * Real.exp (-(0.0125 * |l|))
  have hG : Integrable G := (integrable_exp_neg_mul_abs (by norm_num)).const_mul _
  have hbound : ∀ l ∈ Sᶜ, ‖F l‖ ≤ G l := by
    intro l hl
    simp only [S, mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hl
    have hl4 : 1 / 4 ≤ |l| := by
      rcases hl with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    refine (hb l).trans ?_
    simp only [G]
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have h1 : |l| / 4 ≤ min (l ^ 2) |l| := le_min (by rw [← sq_abs]; nlinarith) (by linarith)
    have h2 : 2 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
    have h3 : 0.05 * min (l ^ 2) |l| / ρ ≥ 0.0125 * |l| / ρ := by
      rw [ge_iff_le]; exact div_le_div_of_nonneg_right (by linarith) hρ.le
    have h4 : 0.0125 * |l| / ρ = 0.00625 * |l| * (1 / ρ) + 0.00625 * |l| * (1 / ρ) := by ring
    have h5 : 0.00625 * |l| * (1 / ρ) ≥ 1 / 640 / ρ := by
      rw [ge_iff_le, div_eq_mul_one_div (1 / 640)]; gcongr; linarith
    have h6 : 0.00625 * |l| * (1 / ρ) ≥ 0.0125 * |l| := by
      rw [ge_iff_le]; nlinarith [abs_nonneg l]
    linarith
  calc ‖∫ l in Sᶜ, F l‖ ≤ ∫ l in Sᶜ, G l :=
        norm_integral_le_of_norm_le hG.integrableOn
          ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall hbound))
    _ ≤ ∫ l, G l := setIntegral_le_integral hG (Eventually.of_forall fun l ↦ by positivity)
    _ = C * I₀ * Real.exp (-(1 / 640 / ρ)) := by
        simp only [G]; rw [integral_const_mul]; ring

/-! ### Existence of an expansion -/

lemma n76_lw_EE (τ : ℂ) : cexp (I * Vcl / (2 * τ)) * cexp (-(I * Vcl) / (2 * τ)) = 1 :=
  n76_iv_Ep_Em (τ := τ)

/-- **An expansion exists**: `e^{−iV/(2τ)}(K₊ + i·K₋) = Σ_{j<J} γ′_jτ^j + O(|τ|^J)` on `𝒰`. -/
theorem n76_lw_exist (J : ℕ) (hJ : 1 ≤ J) :
    ∃ c' : ℕ → ℂ, ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ‖(n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I))) *
          cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
        ∑ j ∈ Finset.range J, c' j * (ρ * cexp (φ * I)) ^ j‖ ≤ C * ρ ^ J := by
  have hpi := Real.pi_pos
  obtain ⟨γ, CL, hL⟩ := n76_lv_local J hJ
  obtain ⟨CT, a, ha, hT⟩ := n76_lw_tail
  set d : ℕ → ℂ := fun j ↦ n76_lv_D0 * n76_gp_eth * γ j
  obtain ⟨Ce, hCe0, hCe⟩ := emt_exp_mul J d (l := 1 / 8) (by norm_num)
  set K₁ := Real.exp (1 / 16) * ‖n76_lv_D0‖ * |CL|
  set K₂ := Real.exp (1 / 16) * |CT| * ((J + 1).factorial / a ^ (J + 1))
  refine ⟨fun j ↦ ∑ i ∈ Finset.range (j + 1), (1 / 8 : ℂ) ^ i / (i.factorial : ℂ) * d (j - i),
    Ce + K₁ + K₂, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hnτ : ‖τ‖ = ρ := n76_gc_norm_tau hρ hτ
  obtain ⟨r, hr, hrb⟩ := hL ρ φ hρ hρ2 hφ1 hφ2
  obtain ⟨-, hTb⟩ := hT ρ φ hρ hρ2 hφ1 hφ2
  set T := (∫ l, n76_lu_F τ l) - ∫ l in (-(1 / 4 : ℝ))..(1 / 4), n76_lu_F τ l
  have hK := ((n76_T238a).1 ρ φ hρ hρ2 hφ1 hφ2).2
  rw [← hτ] at hK
  have hE := n76_lw_EE τ
  have hcp := n76_lv_cpow hρ hφ1 hφ2
  rw [← hτ] at hcp
  have key : (n76_Kp τ + I * n76_Km τ) * cexp (-(I * Vcl) / (2 * τ)) =
      cexp (1 / 8 * τ) * ∑ j ∈ Finset.range J, d j * τ ^ j +
        cexp (τ / 8) * n76_lv_D0 * n76_gp_eth * r + n76_cz0 τ * n76_gp_eth * T := by
    rw [hK, show (∫ l, n76_lu_F τ l) =
      (∫ l in (-(1 / 4 : ℝ))..(1 / 4), n76_lu_F τ l) + T by simp only [T]; ring, hr]
    have e1 : n76_cz0 τ * cexp (I * Vcl / (2 * τ)) * n76_gp_eth *
        ((2 * π * τ / n76_lv_beta) ^ (1 / 2 : ℂ) * (∑ j ∈ Finset.range J, γ j * τ ^ j + r) + T) *
        cexp (-(I * Vcl) / (2 * τ)) =
        (cexp (I * Vcl / (2 * τ)) * cexp (-(I * Vcl) / (2 * τ))) *
          ((n76_cz0 τ * (2 * π * τ / n76_lv_beta) ^ (1 / 2 : ℂ)) * n76_gp_eth *
            (∑ j ∈ Finset.range J, γ j * τ ^ j + r) + n76_cz0 τ * n76_gp_eth * T) := by ring
    rw [e1, hE, hcp, one_mul, show cexp (1 / 8 * τ) = cexp (τ / 8) by ring_nf]
    simp only [d, Finset.mul_sum]
    rw [show ∑ i ∈ Finset.range J, cexp (τ / 8) * (n76_lv_D0 * n76_gp_eth * γ i * τ ^ i) =
      cexp (τ / 8) * n76_lv_D0 * n76_gp_eth * ∑ i ∈ Finset.range J, γ i * τ ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    ring
  rw [key]
  have h1 := hCe τ (by rw [hnτ]; linarith)
  have hexp : ‖cexp (τ / 8)‖ ≤ Real.exp (1 / 16) := by
    rw [norm_exp]; refine Real.exp_le_exp.2 ?_
    have := re_le_norm (τ / 8)
    rw [norm_div, hnτ, show ‖(8 : ℂ)‖ = 8 by norm_num] at this; linarith
  have h2 : ‖cexp (τ / 8) * n76_lv_D0 * n76_gp_eth * r‖ ≤ K₁ * ρ ^ J := by
    rw [norm_mul, norm_mul, norm_mul, n76_lv_norm_eth, mul_one]
    calc ‖cexp (τ / 8)‖ * ‖n76_lv_D0‖ * ‖r‖ ≤ Real.exp (1 / 16) * ‖n76_lv_D0‖ * (|CL| * ρ ^ J) := by
          gcongr; exact hrb.trans (by rw [hnτ]; gcongr; exact le_abs_self _)
      _ = K₁ * ρ ^ J := by simp only [K₁]; ring
  have h3 : ‖n76_cz0 τ * n76_gp_eth * T‖ ≤ K₂ * ρ ^ J := by
    rw [norm_mul, norm_mul, n76_lv_norm_eth, mul_one]
    have hc0 := n76_gt_norm_c0 (φ := φ) hρ hρ2
    rw [← hτ] at hc0
    have hsq : ρ ≤ Real.sqrt (2 * π * ρ) := by
      rw [Real.le_sqrt hρ.le (by positivity)]; nlinarith [Real.pi_gt_three]
    have hs : (Real.sqrt (2 * π * ρ))⁻¹ ≤ 1 / ρ := by
      rw [one_div]; exact inv_anti₀ hρ hsq
    have he := n76_lw_expsmall ha hρ (J + 1)
    have hT' : ‖T‖ ≤ |CT| * ((J + 1).factorial / a ^ (J + 1) * ρ ^ (J + 1)) :=
      hTb.trans (mul_le_mul (le_abs_self _) he (Real.exp_pos _).le (abs_nonneg _))
    calc ‖n76_cz0 τ‖ * ‖T‖ ≤ (1 / ρ * Real.exp (1 / 16)) *
          (|CT| * ((J + 1).factorial / a ^ (J + 1) * ρ ^ (J + 1))) := by
          gcongr; exact hc0.trans (by gcongr)
      _ = K₂ * ρ ^ J := by simp only [K₂]; rw [pow_succ]; field_simp; ring
  calc ‖cexp (1 / 8 * τ) * ∑ j ∈ Finset.range J, d j * τ ^ j +
        cexp (τ / 8) * n76_lv_D0 * n76_gp_eth * r + n76_cz0 τ * n76_gp_eth * T -
        ∑ j ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1),
          (1 / 8 : ℂ) ^ i / (i.factorial : ℂ) * d (j - i)) * τ ^ j‖
      = ‖(cexp (1 / 8 * τ) * ∑ j ∈ Finset.range J, d j * τ ^ j -
          ∑ j ∈ Finset.range J, (∑ i ∈ Finset.range (j + 1),
            (1 / 8 : ℂ) ^ i / (i.factorial : ℂ) * d (j - i)) * τ ^ j) +
          cexp (τ / 8) * n76_lv_D0 * n76_gp_eth * r + n76_cz0 τ * n76_gp_eth * T‖ := by
        congr 1; ring
    _ ≤ Ce * ρ ^ J + K₁ * ρ ^ J + K₂ * ρ ^ J := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ h2)) h3)
        rw [← hnτ]; exact h1
    _ = (Ce + K₁ + K₂) * ρ ^ J := by ring

/-! ### Identification of the coefficients -/

lemma n76_lw_tau1 (t : ℝ) :
    n71_tau t 1 = ((t * Real.sqrt 2 : ℝ) : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I) := by
  rw [n71_tau, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  push_cast
  linear_combination (-(t * (1 + I)) / 2 : ℂ) * h2

lemma n76_lw_tau1b (t : ℝ) : n71_tau t 1 = (1 + I) * t := by
  rw [n71_tau]; push_cast; ring

/-- **The coefficients**: an expansion as in `n76_lw_exist` has `γ′_j = (2/√3)^{1/2}β_j`. -/
theorem n76_lw_ident (J : ℕ) (c' : ℕ → ℂ) (C : ℝ)
    (h : ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ‖(n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I))) *
          cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) -
        ∑ j ∈ Finset.range J, c' j * (ρ * cexp (φ * I)) ^ j‖ ≤ C * ρ ^ J) :
    ∀ j < J, c' j = ((√(2 / √3) : ℝ) : ℂ) * V190.bP j := by
  have hpi := Real.pi_pos
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2' : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨C₁, hC₁⟩ := n71_a_P267b1 1 J
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  set c := √(2 / √3) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  set SB := ∑ j ∈ Finset.range J, ‖V190.bP j‖
  set Kp := 3 * (c * (SB + |C₁|)) * (J.factorial / (π ^ 2 / 2) ^ J)
  set Km := (0.39 / (41 / 50) + 1) * |Cb| * (J.factorial / (Vcl / 2) ^ J)
  set F : ℝ → ℂ := fun t ↦ (n76_Kp (n71_tau t 1) + I * n76_Km (n71_tau t 1)) *
    cexp (-(I * Vcl) / (2 * n71_tau t 1))
  have hray : ∀ t : ℝ, 0 < t → t ≤ 1 / 20 →
      ‖F t - ∑ j ∈ Finset.range J, c' j * ((1 + I) * t) ^ j‖ ≤ (C * Real.sqrt 2 ^ J) * t ^ J := by
    intro t ht ht20
    have hρ : 0 < t * Real.sqrt 2 := by positivity
    have hρ2 : t * Real.sqrt 2 ≤ 1 / 2 := by nlinarith
    have h1 := h (t * Real.sqrt 2) (π / 4) hρ hρ2 (by linarith) (by linarith)
    rw [← n76_lw_tau1, n76_lw_tau1b] at h1
    simp only [F]
    rw [n76_lw_tau1b]
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  have hray2 : ∀ t : ℝ, 0 < t → t ≤ 1 / 20 →
      ‖F t - ∑ j ∈ Finset.range J, ((c : ℂ) * V190.bP j) * ((1 + I) * t) ^ j‖ ≤
        (Kp + Km + c * |C₁| * Real.sqrt 2 ^ J) * t ^ J := by
    intro t ht ht20
    set τ := n71_tau t 1 with hτ
    have hτr : 0 < τ.re := by rw [hτ, n76_iv_tau_re]; exact ht
    have hnτ : ‖τ‖ = t * Real.sqrt 2 := by
      rw [hτ, (n76_iv_norm_tau ht 1).2]; norm_num
    have hτ1 : ‖τ‖ ≤ 1 := by rw [hnτ]; nlinarith
    obtain ⟨ε₁, hε₁, hg⟩ := hC₁ t 1 ht ht20 (by
      rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]; nlinarith) (by norm_num) le_rfl
    rw [← hτ] at hε₁ hg
    obtain ⟨-, hp, -, he1, hinv, -, -⟩ := n76_iv_setup ht (σ := 1) (by nlinarith)
    rw [← hτ] at hp he1 hinv
    obtain ⟨-, -, ho2, -⟩ := n76_iv_bounds hτr hp
    have he0 : n76_e1 τ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he1; norm_num at he1
    have hKp := ((n76_C92a_exact hτr).1 he0).2.2
    set E := cexp (I * Vcl / (2 * τ))
    set E' := cexp (-(I * Vcl) / (2 * τ))
    have hEE : E * E' = 1 := n76_lw_EE τ
    -- the norms on the ray
    have hE' : ‖E'‖ = Real.exp (-(Vcl / (4 * t))) := by
      simp only [E']
      rw [show -(I * Vcl) / (2 * τ) = I * ((-Vcl : ℝ) : ℂ) / (2 * n71_tau t 1) by
        rw [hτ]; push_cast; ring, n76_iv_norm_E ht]
      congr 1; ring
    have hKm : ‖n76_Km τ‖ ≤ |Cb| * Real.exp (-(Vcl / (4 * t))) := by
      have := hCb (t * Real.sqrt 2) (π / 4) (by positivity) (by nlinarith) (by linarith)
        (by linarith)
      rw [← n76_lw_tau1, ← hτ, Real.sin_pi_div_four] at this
      refine this.trans ?_
      have e : Vcl * (Real.sqrt 2 / 2) / (2 * (t * Real.sqrt 2)) = Vcl / (4 * t) := by
        field_simp; ring
      rw [e]; gcongr; exact le_abs_self _
    have hpn : ‖n76_p τ‖ ≤ J.factorial / (π ^ 2 / 2) ^ J * t ^ J := by
      rw [hτ, n76_iv_norm_p_tau ht, show π ^ 2 / (t * (1 + 1 ^ 2)) = π ^ 2 / 2 / t by ring]
      exact n76_lw_expsmall (by positivity) ht J
    have hVn : Real.exp (-(Vcl / (4 * t))) * Real.exp (-(Vcl / (4 * t))) ≤
        J.factorial / (Vcl / 2) ^ J * t ^ J := by
      rw [← Real.exp_add, show -(Vcl / (4 * t)) + -(Vcl / (4 * t)) = -(Vcl / 2 / t) by
        field_simp; ring]
      exact n76_lw_expsmall (by positivity) ht J
    -- `E'·g_i`
    have hEg : E' * gc I τ = (c : ℂ) * (∑ j ∈ Finset.range J, V190.bP j * τ ^ j + ε₁) := by
      rw [hg, ← mul_assoc, mul_comm E' E, hEE, one_mul]
    have hsum : ‖∑ j ∈ Finset.range J, V190.bP j * τ ^ j‖ ≤ SB := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hτ1)
    have hε₁' : ‖ε₁‖ ≤ |C₁| := by
      refine hε₁.trans ?_
      calc C₁ * ‖τ‖ ^ J ≤ |C₁| * ‖τ‖ ^ J := by gcongr; exact le_abs_self _
        _ ≤ |C₁| * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hτ1
        _ = |C₁| := mul_one _
    have hEgn : ‖E' * gc I τ‖ ≤ c * (SB + |C₁|) := by
      rw [hEg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      gcongr; exact (norm_add_le _ _).trans (add_le_add hsum hε₁')
    -- the decomposition
    have hdec : F t - ∑ j ∈ Finset.range J, ((c : ℂ) * V190.bP j) * ((1 + I) * t) ^ j =
        (E' * gc I τ) * (1 / n76_e1 τ - 1) + (n76_o2 τ / n76_e1 τ + I) * (E' * n76_Km τ) +
          (c : ℂ) * ε₁ := by
      have e2 : ∑ j ∈ Finset.range J, ((c : ℂ) * V190.bP j) * ((1 + I) * t) ^ j =
          (c : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j := by
        rw [Finset.mul_sum, hτ, n76_lw_tau1b]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have e3 : (c : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j = E' * gc I τ - c * ε₁ := by
        rw [hEg]; ring
      show (n76_Kp τ + I * n76_Km τ) * E' - _ = _
      rw [e2, e3, hKp]
      ring
    rw [hdec]
    have hq : ‖n76_o2 τ / n76_e1 τ + I‖ ≤ 0.39 / (41 / 50) + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_I, norm_div]
      gcongr
    have hEK : ‖E' * n76_Km τ‖ ≤ |Cb| * (J.factorial / (Vcl / 2) ^ J * t ^ J) := by
      rw [norm_mul, hE']
      calc Real.exp (-(Vcl / (4 * t))) * ‖n76_Km τ‖
          ≤ Real.exp (-(Vcl / (4 * t))) * (|Cb| * Real.exp (-(Vcl / (4 * t)))) := by gcongr
        _ = |Cb| * (Real.exp (-(Vcl / (4 * t))) * Real.exp (-(Vcl / (4 * t)))) := by ring
        _ ≤ _ := by gcongr
    have hcε : ‖(c : ℂ) * ε₁‖ ≤ c * |C₁| * Real.sqrt 2 ^ J * t ^ J := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
      calc c * ‖ε₁‖ ≤ c * (|C₁| * ‖τ‖ ^ J) := by
            gcongr; exact hε₁.trans (by gcongr; exact le_abs_self _)
        _ = _ := by rw [hnτ, mul_pow]; ring
    calc ‖(E' * gc I τ) * (1 / n76_e1 τ - 1) + (n76_o2 τ / n76_e1 τ + I) * (E' * n76_Km τ) +
          (c : ℂ) * ε₁‖
        ≤ c * (SB + |C₁|) * (3 * (J.factorial / (π ^ 2 / 2) ^ J * t ^ J)) +
          (0.39 / (41 / 50) + 1) * (|Cb| * (J.factorial / (Vcl / 2) ^ J * t ^ J)) +
          c * |C₁| * Real.sqrt 2 ^ J * t ^ J := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) hcε)
          · rw [norm_mul]; gcongr; exact hinv.trans (by gcongr)
          · rw [norm_mul]; gcongr
      _ = (Kp + Km + c * |C₁| * Real.sqrt 2 ^ J) * t ^ J := by simp only [Kp, Km]; ring
  exact apu_coeff_eq (F := F) le_rfl le_rfl (u := 1 + I)
    (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 20) hray hray2

/-! ### The theorem -/

/-- **Theorem 238 (b)** of v228: for every `J ≥ 1` there is `C_J` with: for `τ ∈ 𝒰`,
`K₊ + i·K₋ = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + ε)`, `|ε| ≤ C_J|τ|^J`.

Scope: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`; `β_j = V190.bP j` (the coefficients of
Lemma P267 (b) of v217, `n71_a_P267b1`), `K₊ = n76_Kp`, `K₋ = n76_Km`, `V = Vcl`. The
coefficients are identified on the ray `arg τ = π/4` instead of the text's `π/6` (any ray in `𝒰`
does).

[formalises: v228 Theorem 238 (b)] -/
theorem n76_T238b (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ ε : ℂ, ‖ε‖ ≤ C * ρ ^ J ∧
        n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I)) =
          ((√(2 / √3) : ℝ) : ℂ) * cexp (I * Vcl / (2 * (ρ * cexp (φ * I)))) *
            (∑ j ∈ Finset.range J, V190.bP j * (ρ * cexp (φ * I)) ^ j + ε) := by
  obtain ⟨c', C, hC⟩ := n76_lw_exist J hJ
  have hid := n76_lw_ident J c' C hC
  set c := √(2 / √3)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  refine ⟨C / c, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have h := hC ρ φ hρ hρ2 hφ1 hφ2
  rw [← hτ] at h
  have hs : ∑ j ∈ Finset.range J, c' j * τ ^ j =
      (c : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hid j (Finset.mem_range.1 hj)]; ring
  rw [hs] at h
  set X := (n76_Kp τ + I * n76_Km τ) * cexp (-(I * Vcl) / (2 * τ))
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  refine ⟨X / c - ∑ j ∈ Finset.range J, V190.bP j * τ ^ j, ?_, ?_⟩
  · rw [show X / c - ∑ j ∈ Finset.range J, V190.bP j * τ ^ j =
      (X - (c : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j) / c by field_simp, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hc.le,
      show C / c * ρ ^ J = (C * ρ ^ J) / c by ring]
    exact div_le_div_of_nonneg_right h hc.le
  · have hEE := n76_lw_EE τ
    have hX : (c : ℂ) * (X / c) = X := by field_simp
    rw [add_sub_cancel, mul_assoc, mul_comm (cexp _) (X / c), ← mul_assoc, hX]
    simp only [X]
    linear_combination (-(n76_Kp τ + I * n76_Km τ)) * hEE

/-- **Theorem 238 (c)** of v228: for every `J ≥ 1` there is `C_J` with: for `τ ∈ 𝒰`,
`K₊ = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + ε′)`, `|ε′| ≤ C_J|τ|^J`.

Scope: as in `n76_T238b`; `|K₋e^{−iV/(2τ)}| ≤ Ce^{−V sin φ/|τ|}` from Theorem 237 (b).

[formalises: v228 Theorem 238 (c)] -/
theorem n76_T238c (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ ε : ℂ, ‖ε‖ ≤ C * ρ ^ J ∧
        n76_Kp (ρ * cexp (φ * I)) =
          ((√(2 / √3) : ℝ) : ℂ) * cexp (I * Vcl / (2 * (ρ * cexp (φ * I)))) *
            (∑ j ∈ Finset.range J, V190.bP j * (ρ * cexp (φ * I)) ^ j + ε) := by
  have hpi := Real.pi_pos
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have hs12 := n76_lp_sin12
  obtain ⟨C, hC⟩ := n76_T238b J hJ
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  set c := √(2 / √3)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  set a := Vcl * Real.sin (π / 12)
  have ha : 0 < a := by positivity
  refine ⟨C + |Cb| / c * (J.factorial / a ^ J), fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  obtain ⟨ε, hε, hK⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  rw [← hτ] at hK
  set E' := cexp (-(I * Vcl) / (2 * τ))
  have hEE := n76_lw_EE τ
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  refine ⟨ε - I * n76_Km τ * E' / c, ?_, ?_⟩
  · have hE' : ‖E'‖ = Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := n76_gt_norm_V hρ
    have hKm := hCb ρ φ hρ hρ2 hφ1 hφ2
    rw [← hτ] at hKm
    have hsin : Real.sin (π / 12) ≤ Real.sin φ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ2.le hφ1
    have h1 : ‖I * n76_Km τ * E' / c‖ ≤ |Cb| / c * (J.factorial / a ^ J * ρ ^ J) := by
      rw [norm_div, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hc.le, hE']
      rw [div_le_iff₀ hc]
      calc ‖n76_Km τ‖ * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))
          ≤ (|Cb| * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) *
            Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
            gcongr; exact hKm.trans (by gcongr; exact le_abs_self _)
        _ = |Cb| * Real.exp (-(Vcl * Real.sin φ / ρ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
        _ ≤ |Cb| * Real.exp (-(a / ρ)) := by gcongr; exact mul_le_mul_of_nonneg_left hsin hV.le
        _ ≤ |Cb| * (J.factorial / a ^ J * ρ ^ J) := by
            gcongr; exact n76_lw_expsmall ha hρ J
        _ = |Cb| / c * (J.factorial / a ^ J * ρ ^ J) * c := by field_simp
    calc ‖ε - I * n76_Km τ * E' / c‖ ≤ ‖ε‖ + ‖I * n76_Km τ * E' / c‖ := norm_sub_le _ _
      _ ≤ C * ρ ^ J + |Cb| / c * (J.factorial / a ^ J * ρ ^ J) := add_le_add hε h1
      _ = _ := by ring
  · have hX : (c : ℂ) * (I * n76_Km τ * E' / c) = I * n76_Km τ * E' := by field_simp
    linear_combination hK + cexp (I * Vcl / (2 * τ)) * hX + (I * n76_Km τ) * hEE

lemma n76_lw_e2_conj (τ : ℂ) : starRingEnd ℂ (n76_e2 (starRingEnd ℂ τ)) = n76_e2 τ := by
  rw [n76_e2, n76_e2, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h
  · rw [n76_iu_dt_conj, h.neg_one_pow, one_mul]
  · simp

lemma n76_lw_o2_conj (τ : ℂ) : starRingEnd ℂ (n76_o2 (starRingEnd ℂ τ)) = -n76_o2 τ := by
  rw [n76_o2, n76_o2, Complex.conj_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h
  · simp
  · rw [n76_iu_dt_conj, (Nat.not_even_iff_odd.1 h).neg_one_pow]; ring

/-- `conj K₊(τ̄) = e₂(p)G(−i; q) − o₂(p)G(i; q) = J₋₁(τ)`. -/
lemma n76_lw_Jm1_conj (τ : ℂ) :
    starRingEnd ℂ (n76_Kp (starRingEnd ℂ τ)) = n76_e2 τ * gc (-I) τ - n76_o2 τ * gc I τ := by
  have h1 : starRingEnd ℂ (gc I (starRingEnd ℂ τ)) = gc (-I) τ := by
    rw [← gc_conj, Complex.conj_conj, Complex.conj_I]
  have h2 : starRingEnd ℂ (gc (-I) (starRingEnd ℂ τ)) = gc I τ := by
    rw [← gc_conj, Complex.conj_conj, map_neg, Complex.conj_I, neg_neg]
  rw [n76_Kp, map_add, map_mul, map_mul, h1, h2, n76_lw_e2_conj, n76_lw_o2_conj]
  ring

/-- **Theorem 238 (d)** of v228 (the lower directions): for every `J ≥ 1` there is `C_J` with: for
`τ = ρe^{−iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`,
`J₋₁(τ) = e₂(p)G(−i; q) − o₂(p)G(i; q) = (2/√3)^{1/2}e^{−iV/(2τ)}(Σ_{j<J} conj(β_j)τ^j + ε)`,
`|ε| ≤ C_J|τ|^J`.

Scope: `G(c; q) = gc c τ`, `e₂ = n76_e2`, `o₂ = n76_o2`; `O(|τ|^J)` made explicit; the proof is
the conjugation of (c), as in the text.

[formalises: v228 Theorem 238 (d)] -/
theorem n76_T238d (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ ε : ℂ, ‖ε‖ ≤ C * ρ ^ J ∧
        n76_e2 (ρ * cexp (-(φ * I))) * gc (-I) (ρ * cexp (-(φ * I))) -
          n76_o2 (ρ * cexp (-(φ * I))) * gc I (ρ * cexp (-(φ * I))) =
          ((√(2 / √3) : ℝ) : ℂ) * cexp (-(I * Vcl) / (2 * (ρ * cexp (-(φ * I))))) *
            (∑ j ∈ Finset.range J, starRingEnd ℂ (V190.bP j) * (ρ * cexp (-(φ * I))) ^ j + ε) := by
  obtain ⟨C, hC⟩ := n76_T238c J hJ
  refine ⟨C, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨ε, hε, hK⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  have hc : starRingEnd ℂ (ρ * cexp (-(φ * I))) = ρ * cexp (φ * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  refine ⟨starRingEnd ℂ ε, by rw [Complex.norm_conj]; exact hε, ?_⟩
  rw [← n76_lw_Jm1_conj, hc, hK, map_mul, map_mul, map_add, Complex.conj_ofReal,
    ← Complex.exp_conj, map_sum]
  congr 2
  · rw [← hc]
    simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, ← hc, Complex.conj_conj]

/-- **Theorem 238** of v228 (all parts), for `τ ∈ 𝒰`: (a) the integral over `𝔏` with the bounds
for `𝔞` and `𝔅_θ`; (b) the expansion of `K₊ + i·K₋`; (c) that of `K₊`; (d) the lower directions.

Scope: as in `n76_T238a`, `n76_T238b`, `n76_T238c`, `n76_T238d`.

[formalises: v228 Theorem 238] -/
theorem n76_T238 :
    type_of% n76_T238a ∧ (∀ J : ℕ, ∀ hJ : 1 ≤ J, type_of% (n76_T238b J hJ)) ∧
    (∀ J : ℕ, ∀ hJ : 1 ≤ J, type_of% (n76_T238c J hJ)) ∧
    (∀ J : ℕ, ∀ hJ : 1 ≤ J, type_of% (n76_T238d J hJ)) :=
  ⟨n76_T238a, n76_T238b, n76_T238c, n76_T238d⟩

end MockTheta.N76
