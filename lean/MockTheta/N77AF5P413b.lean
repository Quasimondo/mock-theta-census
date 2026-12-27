module

public import MockTheta.N77AF5P413a
public import MockTheta.N76LC93
public import MockTheta.N76IP289a
public import MockTheta.N77AF1P412d
import Mathlib.Tactic

/-!
# v290 Lemma P413 (2): the coefficients are `β_j`, resp. `conj β_j`

* `n77_af5_ray_p`: along `arg τ = φ ∈ [π/12, π/2)`, `F₊ = Σ_{j<J}β_jτ^j + O(|τ|^J)`
  (`I₊ = K₊ + iK₋` there, `v228` Theorem 238 (b)).
* `n77_af5_ray_m`: along `arg τ = −φ`, `φ ∈ [π/12, π/2)`, `F₋ = Σ_{j<J}conj β_jτ^j + O(|τ|^J)`:
  `K₋ = (o₁e₂ + e₁o₂)J₁ + (o₁² + e₁²)J₋₁` (Lemma P412 (4)), `J₋₁ ~ conj β` (`v228`
  Theorem 238 (d)), `|J₁| ≤ Ce^{−V sin φ/(2|τ|)}` (`v228` Theorem 237 (b)),
  `|o₁² + e₁² − 1| ≤ 33|p|`.
* `n77_af5_P413_two`: a Gevrey expansion of `F₊` on a sector containing a direction in
  `[π/12, π/2)` has coefficients `β_j`; one of `F₋` on a sector containing a direction in
  `(−π/2, −π/12]` has coefficients `conj β_j`; `β₀ = 1`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N69 MockTheta.N76

lemma n77_af5_norm_X {ρ φ : ℝ} (hρ : 0 < ρ) :
    ‖cexp (-(I * Vcl) / (2 * (ρ * cexp (-(φ * I)))))‖ =
      Real.exp (Vcl * Real.sin φ / (2 * ρ)) := by
  have h := n76_gt_norm_V (φ := -φ) hρ
  rw [show ((-φ : ℝ) : ℂ) * I = -(φ * I) by push_cast; ring, Real.sin_neg] at h
  rw [h]; congr 1; ring

lemma n77_af5_re_pi {ρ φ : ℝ} (hρ : 0 < ρ) :
    ((π : ℂ) ^ 2 / (ρ * cexp (-(φ * I)))).re = π ^ 2 * Real.cos φ / ρ := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [show (π : ℂ) ^ 2 / (ρ * cexp (-(φ * I))) = ((π ^ 2 / ρ : ℝ) : ℂ) * cexp (φ * I) by
    rw [Complex.exp_neg]; push_cast; field_simp, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

lemma n77_af5_alg {Fm Km A B J1 Jm c X S ε : ℂ} (hc : c ≠ 0) (hX : X ≠ 0)
    (hF : Fm = Km / (c * X)) (hK : Km = A * J1 + B * Jm) (hJ : Jm = c * X * (S + ε)) :
    Fm - S = A * J1 / (c * X) + (B - 1) * (S + ε) + ε := by
  subst hF hK hJ
  field_simp
  ring

lemma n77_af5_alg_p {Fp K c X S ε : ℂ} (hc : c ≠ 0) (hX : X ≠ 0)
    (hF : Fp = K / (c * X)) (hK : K = c * X * (S + ε)) : Fp - S = ε := by
  subst hF hK
  field_simp
  ring

/-- `F₊` along a ray in `[π/12, π/2)`. -/
theorem n77_af5_ray_p {φ : ℝ} (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 2 →
      ‖n77_af3_Fp (ρ * cexp (φ * I)) -
        ∑ j ∈ Finset.range J, V190.bP j * (cexp (φ * I) * ρ) ^ j‖ ≤ C * ρ ^ J := by
  obtain ⟨C, hC⟩ := n76_T238b J hJ
  refine ⟨C, fun ρ hρ hρ2 ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  have hs : ∑ j ∈ Finset.range J, V190.bP j * (cexp (φ * I) * ρ) ^ j =
      ∑ j ∈ Finset.range J, V190.bP j * (ρ * cexp (φ * I)) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (cexp (φ * I)) (ρ : ℂ)]
  rw [hs, n77_af5_alg_p (Fp := n77_af3_Fp (ρ * cexp (φ * I))) n77_af3_c_ne
    (Complex.exp_ne_zero _) rfl
    ((n77_af2_Ip_eq_K hρ hρ2 hφ1 hφ2).trans h)]
  exact hε

set_option maxHeartbeats 1000000 in
/-- `F₋` along a ray in `(−π/2, −π/12]`. -/
theorem n77_af5_ray_m {φ : ℝ} (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ x₁ →
      ‖n77_af3_Fm (ρ * cexp (-(φ * I))) - ∑ j ∈ Finset.range J,
        starRingEnd ℂ (V190.bP j) * (cexp (-(φ * I)) * ρ) ^ j‖ ≤ C * ρ ^ J := by
  have hpi := Real.pi_pos
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos V210.Vcl_ge
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨Cd, hCd⟩ := n76_T238d J hJ
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  set c : ℝ := √(2 / √3) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  set L : ℝ := Real.exp ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) ^ 2) / (1 - 1 / 2) with hL
  have hL0 : 0 ≤ L := by positivity
  set a := Vcl * Real.sin φ with ha
  set b := π ^ 2 * Real.cos φ with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  set Sb := ∑ j ∈ Finset.range J, ‖V190.bP j‖ with hSb
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  refine ⟨2 * L ^ 2 * |Cb| / c * (J.factorial / a ^ J) +
    33 * (J.factorial / b ^ J) * (Sb + |Cd|) + |Cd|, min (1 / 2) b, by positivity,
    fun ρ hρ hρx ↦ ?_⟩
  have hρ2 : ρ ≤ 1 / 2 := hρx.trans (min_le_left _ _)
  have hρb : ρ ≤ b := hρx.trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := by linarith
  simp only [mul_comm (cexp (-(φ * I))) (ρ : ℂ)]
  set τ : ℂ := ρ * cexp (-(φ * I)) with hτ
  have hτr : 0 < τ.re := by
    rw [hτ, re_ofReal_mul, show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact mul_pos hρ hcos
  -- the size of `p`
  have hpn : ‖n76_p τ‖ = Real.exp (-(b / ρ)) := by
    rw [n76_iv_norm_p_eq, hτ, n77_af5_re_pi hρ]
  have hp1 : ‖n76_p τ‖ ≤ 1 := by
    rw [hpn, Real.exp_le_one_iff, neg_nonpos]; positivity
  have hp2 : ‖n76_p τ‖ ≤ 1 / 2 := by
    rw [hpn]
    refine le_trans (Real.exp_le_exp.2 ?_) Real.exp_neg_one_lt_half.le
    rw [neg_le_neg_iff]; exact (one_le_div hρ).2 hρb
  have hp0 := norm_nonneg (n76_p τ)
  obtain ⟨he1, ho1, he2, ho2⟩ := n76_lx_bounds hτr (by norm_num : (1 / 2 : ℝ) < 1) hp2
  try rw [← hL] at he1 ho1 he2 ho2
  obtain ⟨he1s, -, -, he1p, -, ho1p⟩ := n76_iv_bounds hτr hp2
  have hdt : ‖n76_dt 0 τ 1‖ ≤ 3 * ‖n76_p τ‖ := by
    have h := n76_norm_dt_le hτr 0 1
    rw [pow_one, ← n76_iv_norm_p_eq] at h
    have hq := n76_iv_norm_p2 hp2
    have hq0 := norm_nonneg (n76_p2 τ)
    have h1 : ‖n76_p2 τ‖ / (1 - ‖n76_p2 τ‖) ^ 2 ≤ 1 := by
      rw [div_le_one (by nlinarith)]; nlinarith
    have h2 : Real.exp (‖n76_p2 τ‖ / (1 - ‖n76_p2 τ‖) ^ 2) ≤ 3 :=
      (Real.exp_le_exp.2 h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact h.trans (mul_le_mul_of_nonneg_right h2 hp0)
  have ho1' : ‖n76_o1 τ‖ ≤ 5 * ‖n76_p τ‖ := by
    have h6 : ‖n76_p τ‖ ^ 6 ≤ ‖n76_p τ‖ := by
      calc ‖n76_p τ‖ ^ 6 ≤ ‖n76_p τ‖ ^ 1 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
        _ = _ := pow_one _
    have := norm_le_norm_add_norm_sub' (n76_o1 τ) (n76_dt 0 τ 1)
    have := norm_sub_rev (n76_o1 τ) (n76_dt 0 τ 1)
    nlinarith
  have he1' : ‖n76_e1 τ - 1‖ ≤ 2 * ‖n76_p τ‖ := by
    have h3 : ‖n76_p τ‖ ^ 3 ≤ ‖n76_p τ‖ := by
      calc ‖n76_p τ‖ ^ 3 ≤ ‖n76_p τ‖ ^ 1 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
        _ = _ := pow_one _
    nlinarith
  have hB : ‖n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1‖ ≤ 33 * ‖n76_p τ‖ := by
    rw [show n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1 =
      n76_o1 τ * n76_o1 τ + (n76_e1 τ - 1) * ((n76_e1 τ - 1) + 2) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h2 : ‖(n76_e1 τ - 1) + 2‖ ≤ ‖n76_e1 τ - 1‖ + 2 :=
      (norm_add_le _ _).trans (by norm_num)
    have hn1 := norm_nonneg (n76_o1 τ)
    have hn2 := norm_nonneg (n76_e1 τ - 1)
    calc ‖n76_o1 τ‖ * ‖n76_o1 τ‖ + ‖n76_e1 τ - 1‖ * ‖(n76_e1 τ - 1) + 2‖
        ≤ (5 * ‖n76_p τ‖) * (5 * ‖n76_p τ‖) + (2 * ‖n76_p τ‖) * (2 * ‖n76_p τ‖ + 2) := by
          gcongr; linarith
      _ ≤ 33 * ‖n76_p τ‖ := by nlinarith
  have hA : ‖n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ‖ ≤ 2 * L ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul ho1 he2 (norm_nonneg _) hL0
    have := mul_le_mul he1 ho2 (norm_nonneg _) hL0
    rw [sq]; linarith
  -- the three pieces
  obtain ⟨ε, hε, hd⟩ := hCd ρ φ hρ hρ2 hφ1 hφ2
  try rw [← hτ] at hd
  set X := cexp (-(I * Vcl) / (2 * τ)) with hXd
  set S := ∑ j ∈ Finset.range J, starRingEnd ℂ (V190.bP j) * τ ^ j with hS
  have hJm : n77_af1_Jm1 τ = (c : ℂ) * X * (S + ε) := by
    rw [n77_af1_Jm1, ← hd]; ring
  have hKm := (n77_af1_P412_four hτr).2.2.2
  have hconj : starRingEnd ℂ τ = ρ * cexp (φ * I) := by
    rw [hτ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hJ1 : ‖n77_af1_J1 τ‖ ≤ |Cb| * Real.exp (-(a / (2 * ρ))) := by
    rw [n77_af1_J1_conj, Complex.norm_conj, hconj]
    exact (hCb ρ φ hρ hρ2 hφ1 hφ2).trans (by gcongr; exact le_abs_self _)
  have hIm : n77_af2_Im τ = n76_Km τ := ((n77_af2_P412_three).2.2.2.2 τ hτr).2.1
  have hXn : ‖X‖ = Real.exp (a / (2 * ρ)) := n77_af5_norm_X hρ
  have hX : X ≠ 0 := Complex.exp_ne_zero _
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have e : n77_af3_Fm τ - S = (n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ) * n77_af1_J1 τ /
      ((c : ℂ) * X) + (n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1) * (S + ε) + ε := by
    refine n77_af5_alg hc' hX ?_ hKm hJm
    rw [n77_af3_Fm, hIm]
    rfl
  have hSn : ‖S‖ ≤ Sb := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_conj, norm_pow, hτ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ.le hρ1)
  have hρJ : ρ ^ J ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hεn : ‖ε‖ ≤ |Cd| * ρ ^ J := hε.trans (by gcongr; exact le_abs_self _)
  have hεn1 : ‖ε‖ ≤ |Cd| := hεn.trans (mul_le_of_le_one_right (abs_nonneg _) hρJ)
  have t1 : ‖(n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ) * n77_af1_J1 τ / ((c : ℂ) * X)‖ ≤
      2 * L ^ 2 * |Cb| / c * (J.factorial / a ^ J) * ρ ^ J := by
    rw [norm_div, norm_mul, norm_mul, hXn, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have hexp : Real.exp (-(a / (2 * ρ))) / Real.exp (a / (2 * ρ)) = Real.exp (-(a / ρ)) := by
      rw [← Real.exp_sub]; congr 1; field_simp; ring
    have hsm := n76_lw_expsmall ha0 hρ J
    calc ‖n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ‖ * ‖n77_af1_J1 τ‖ /
          (c * Real.exp (a / (2 * ρ)))
        ≤ (2 * L ^ 2) * (|Cb| * Real.exp (-(a / (2 * ρ)))) / (c * Real.exp (a / (2 * ρ))) := by
          gcongr
      _ = 2 * L ^ 2 * |Cb| / c * (Real.exp (-(a / (2 * ρ))) / Real.exp (a / (2 * ρ))) := by
          field_simp
      _ ≤ 2 * L ^ 2 * |Cb| / c * (J.factorial / a ^ J * ρ ^ J) := by rw [hexp]; gcongr
      _ = _ := by ring
  have t2 : ‖(n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1) * (S + ε)‖ ≤
      33 * (J.factorial / b ^ J) * (Sb + |Cd|) * ρ ^ J := by
    rw [norm_mul]
    have hsm := n76_lw_expsmall hb0 hρ J
    have hSe : ‖S + ε‖ ≤ Sb + |Cd| := (norm_add_le _ _).trans (add_le_add hSn hεn1)
    have hB' : ‖n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1‖ ≤ 33 * (J.factorial / b ^ J * ρ ^ J) :=
      hB.trans (by rw [hpn]; exact mul_le_mul_of_nonneg_left hsm (by norm_num))
    calc ‖n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1‖ * ‖S + ε‖
        ≤ (33 * (J.factorial / b ^ J * ρ ^ J)) * (Sb + |Cd|) :=
          mul_le_mul hB' hSe (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [e]
  have n1 := norm_add_le ((n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ) * n77_af1_J1 τ /
      ((c : ℂ) * X) + (n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1) * (S + ε)) ε
  have n2 := norm_add_le ((n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ) * n77_af1_J1 τ /
      ((c : ℂ) * X)) ((n76_o1 τ ^ 2 + n76_e1 τ ^ 2 - 1) * (S + ε))
  have e2 : (2 * L ^ 2 * |Cb| / c * (J.factorial / a ^ J) +
      33 * (J.factorial / b ^ J) * (Sb + |Cd|) + |Cd|) * ρ ^ J =
      2 * L ^ 2 * |Cb| / c * (J.factorial / a ^ J) * ρ ^ J +
      33 * (J.factorial / b ^ J) * (Sb + |Cd|) * ρ ^ J + |Cd| * ρ ^ J := by ring
  rw [e2]
  linarith

/-- The coefficients of a Gevrey expansion of `F₊` on a sector containing a direction in
`[π/12, π/2)` are the `β_j`. -/
theorem n77_af5_coef_p {φ₁ φ₂ φ : ℝ} {γ : ℕ → ℂ} (h : n77_af3_Gev φ₁ φ₂ n77_af3_Fp γ)
    (hφ : φ ∈ Icc φ₁ φ₂) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) : γ = V190.bP := by
  have hpi := Real.pi_pos
  funext k
  obtain ⟨C, hC⟩ := n77_af5_Gev_ray h hφ (by linarith) (by linarith) (k + 1) (by omega)
  obtain ⟨C', hC'⟩ := n77_af5_ray_p hφ1 hφ2 (k + 1) (by omega)
  exact QSeries.Analytic.apu_coeff_eq (F := fun x : ℝ ↦ n77_af3_Fp (x * cexp (φ * I))) le_rfl
    le_rfl (Complex.exp_ne_zero _) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) hC hC' k (by omega)

/-- The coefficients of a Gevrey expansion of `F₋` on a sector containing a direction in
`(−π/2, −π/12]` are the `conj β_j`. -/
theorem n77_af5_coef_m {φ₁ φ₂ ψ : ℝ} {γ : ℕ → ℂ} (h : n77_af3_Gev φ₁ φ₂ n77_af3_Fm γ)
    (hψ : ψ ∈ Icc φ₁ φ₂) (hψ1 : -(π / 2) < ψ) (hψ2 : ψ ≤ -(π / 12)) :
    γ = starRingEnd ℂ ∘ V190.bP := by
  have hpi := Real.pi_pos
  funext k
  obtain ⟨C, hC⟩ := n77_af5_Gev_ray h hψ hψ1 (by linarith) (k + 1) (by omega)
  obtain ⟨C', x₁, hx₁, hC'⟩ := n77_af5_ray_m (φ := -ψ) (by linarith) (by linarith) (k + 1)
    (by omega)
  have e : -(((-ψ : ℝ) : ℂ) * I) = (ψ : ℂ) * I := by push_cast; ring
  rw [e] at hC'
  exact QSeries.Analytic.apu_coeff_eq (F := fun x : ℝ ↦ n77_af3_Fm (x * cexp (ψ * I))) le_rfl
    le_rfl (Complex.exp_ne_zero _) (by norm_num : (0 : ℝ) < 1 / 2) hx₁ hC hC' k (by omega)

/-- **Lemma P413 (2)** of v290: if a sector `[φ₁, φ₂]` on which `F₊ = I₊/((2/√3)^{1/2}e^{iV/(2τ)})`
has uniform Gevrey-1 bounds with coefficients `γ_j` contains a direction in `[π/12, π/2)`, then
`γ_j = β_j` for all `j`; if a sector on which `F₋ = I₋/((2/√3)^{1/2}e^{−iV/(2τ)})` has such
bounds contains a direction in `(−π/2, −π/12]`, then `γ_j = conj β_j`; and `β₀ = 1`.

Scope: `β_j = V190.bP j`; Gevrey bounds `n77_af3_Gev` (they come from Lemma P413 (1),
`n77_af5_P413_one`). For `σ = +` the text asks for an overlap with the closed interval
`[π/12, π/2]`; here the direction must lie in `[π/12, π/2)` (the range of `v228` Theorem 238 (b)).
For `σ = −` the text asks that the patch family cover `±30°` and compares `K₊` with `J₁`; here one
direction in `(−π/2, −π/12]` is enough: along it `K₋ = (o₁e₂ + e₁o₂)J₁ + (o₁² + e₁²)J₋₁`
(Lemma P412 (4)) with `J₋₁ ~ conj β` (`v228` Theorem 238 (d)) and the other terms beyond all
orders. Other patches get the same coefficients through overlaps (`n77_af5_P413_one`, third part).

[formalises: v290 Lemma P413 (2)] -/
theorem n77_af5_P413_two :
    (∀ (φ₁ φ₂ φ : ℝ) (γ : ℕ → ℂ), n77_af3_Gev φ₁ φ₂ n77_af3_Fp γ → φ ∈ Icc φ₁ φ₂ →
      π / 12 ≤ φ → φ < π / 2 → γ = V190.bP) ∧
    (∀ (φ₁ φ₂ ψ : ℝ) (γ : ℕ → ℂ), n77_af3_Gev φ₁ φ₂ n77_af3_Fm γ → ψ ∈ Icc φ₁ φ₂ →
      -(π / 2) < ψ → ψ ≤ -(π / 12) → γ = starRingEnd ℂ ∘ V190.bP) ∧
    V190.bP 0 = 1 :=
  ⟨fun _ _ _ _ h hφ h1 h2 ↦ n77_af5_coef_p h hφ h1 h2,
    fun _ _ _ _ h hψ h1 h2 ↦ n77_af5_coef_m h hψ h1 h2, V190.bP_zero⟩

end MockTheta.N77
