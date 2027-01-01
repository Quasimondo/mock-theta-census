module

public import MockTheta.N76OSetup
import Mathlib.Tactic

/-!
# v229 Lemma P297, step 3: the two rays `Γ₊ = P₊ + ωℝ₊` and `Γ₋ = P₋ − ωℝ₊`

Setting: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `ψ₀ ≤ φ < π/2`, `𝗄 = cos(φ − ψ₀)/ρ`. The rays are parallel to
`e^{iψ₀}ℝ`, so their points keep the distances of `P̂_±` from the two lines (Lemma P296 (a) at
`y = ±r₀`): they lie in `S^{ψ₀}`, the line condition of Lemma P268 (c) holds with `ℓ₀ = 0.004`,
and `𝔐 = n76_Mt τ` is the product of Lemma P292 (b) with `θ = ψ₀` there (`n76_o_MG`). With
`|e^{iu/2}(1 − z)^{−1/2}| ≤ C` (`n76_amp_le`), `|𝔅_{ψ₀} − 1| ≤ C` (Lemma P292 (c), `a = 𝗄 ≥ 1.85`)
and Lemma P296 (c) (`Re(e^{−iφ}f(u)) ≥ γ₀cos(φ − ψ₀) + 0.01r`):

`|𝔐(u)| ≤ C·|e^{iV/(2τ)}|·e^{−γ₀𝗄}·e^{−0.01r/ρ}` on `Γ_±` (`n76_o_ray_pt`), so
`|∫_{Γ_±} 𝔐| ≤ 100·C·ρ·|e^{iV/(2τ)}|·e^{−γ₀𝗄}` (`n76_o_ray`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189
  MockTheta.N71 MockTheta.N75

/-- The base point `B ∈ {P₊, P₋}` with the distances of Lemma P296 (a). -/
lemma n76_o_base (hP : n76_o_P296h) :
    (0.004 ≤ n76_o_d (n76_o_Pp + π / 2) ∧
      0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pp + π / 2)) ∧
    (0.004 ≤ n76_o_d (n76_o_Pm + π / 2) ∧
      0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pm + π / 2)) := by
  have h0 := n76_o_r0_pos
  exact ⟨hP.1 _ ⟨by linarith, le_rfl⟩, hP.1 _ ⟨le_rfl, by linarith⟩⟩

/-- The pointwise bound on a ray `B + sω`. -/
lemma n76_o_ray_pt_gen {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : n76_nl_psi ≤ φ)
    (hφ2 : φ < π / 2) {B : ℂ} (hB1 : 0.004 ≤ n76_o_d (B + π / 2))
    (hB2 : 0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (B + π / 2)) {s r : ℝ} (hr : 0 ≤ r)
    (hc : 0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (B + s * n76_nl_om) - n76_o_v0)).re) :
    ‖n76_Mt (ρ * cexp (φ * I)) (B + s * n76_nl_om)‖ ≤
      n48_fm 0.004 ^ (-1 / 2 : ℝ) * (1 + 2 * n48_fcl 0.004 / 1.85 *
        Real.exp (2 * n48_fcl 0.004 / 1.85)) *
      ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ * Real.exp (-(0.39 * n76_nl_k ρ φ)) *
        Real.exp (-(0.01 / ρ * r)) := by
  have hpi := Real.pi_pos
  have hs := n76_o_sin_pos
  set τ : ℂ := ρ * cexp (φ * I) with hτdef
  set u := B + s * n76_nl_om
  have hd : n76_o_d (u + π / 2) = n76_o_d (B + π / 2) := by
    rw [show u + π / 2 = (B + π / 2) + s * n76_nl_om by simp only [u]; ring, n76_o_d_add_om]
  have hl1 : 0.004 ≤ n76_o_d (u + π / 2) := hd ▸ hB1
  have hl2 : 0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (u + π / 2) := hd ▸ hB2
  have hline : n48_fLine 0.004 n76_nl_psi (u + π / 2) :=
    n76_o_line hs (by norm_num) hl1 (by simp only [n76_o_d] at hl2; linarith)
  have hS : u + π / 2 ∈ n76_Sphi n76_nl_psi :=
    n76_o_mem_S hs (by simp only [n76_o_d] at hl1; linarith)
      (by simp only [n76_o_d] at hl2; linarith)
  rw [n76_o_MG hρ hφ1 hφ2 _ hS, n76_o_G]
  -- the amplitude
  have hA : ‖cexp (I * u / 2) * n76_sq (u + π / 2)‖ ≤ n48_fm 0.004 ^ (-1 / 2 : ℝ) := by
    have h := n76_amp_le (ℓ := 0.004) (w := u + π / 2) (by norm_num) fun k ↦ by
      have := hline 0 k; simpa using this
    rwa [show I * (u + π / 2 - π / 2) / 2 = I * u / 2 by ring] at h
  -- `𝔅_{ψ₀}`
  obtain ⟨hk1, -⟩ := n76_o_k_bounds hρ hρ2 hφ1 hφ2.le
  have hae : (cexp ((n76_nl_psi : ℂ) * I) / τ).re = n76_nl_k ρ φ := by
    rw [n76_re_exp_div hρ, n76_nl_k]
  have hc0 : 0 ≤ n48_fcl 0.004 := (n48_fP268_c (by norm_num : (0 : ℝ) < 0.004)).1
  have hBb : ‖n48_fB τ n76_nl_psi (u + π / 2)‖ ≤
      1 + 2 * n48_fcl 0.004 / 1.85 * Real.exp (2 * n48_fcl 0.004 / 1.85) := by
    have h := (n76_P292c (by norm_num) (by rw [hae]; linarith) hline).2
    rw [hae] at h
    have h2 : 2 * n48_fcl 0.004 / n76_nl_k ρ φ ≤ 2 * n48_fcl 0.004 / 1.85 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hk1
    have h3 : 2 * n48_fcl 0.004 / n76_nl_k ρ φ * Real.exp (2 * n48_fcl 0.004 / n76_nl_k ρ φ) ≤
        2 * n48_fcl 0.004 / 1.85 * Real.exp (2 * n48_fcl 0.004 / 1.85) :=
      mul_le_mul h2 (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (by positivity)
    have := norm_sub_norm_le (n48_fB τ n76_nl_psi (u + π / 2)) 1
    rw [norm_one] at this
    linarith
  -- the exponential
  have hE : ‖cexp (n76_gp_Phi u / τ)‖ ≤ ‖cexp (I * Vcl / (2 * τ))‖ *
      (Real.exp (-(0.39 * n76_nl_k ρ φ)) * Real.exp (-(0.01 / ρ * r))) := by
    have e1 : n76_gp_Phi u / τ = I * Vcl / (2 * τ) + -(n76_o_fc u / τ) := by
      rw [n76_o_fc, V211.A1]; ring
    rw [e1, Complex.exp_add, norm_mul]
    gcongr
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e2 : -(n76_o_fc u / τ) = -(((1 / ρ : ℝ) : ℂ) * (cexp (-(φ * I)) * n76_o_fc u)) := by
      rw [hτdef, Complex.exp_neg]; push_cast; field_simp
    have e3 : (cexp (-(φ * I)) * n76_o_v0).re = 0.39 * Real.cos (φ - n76_nl_psi) := by
      rw [n76_o_v0, n76_nl_om, ← mul_assoc, mul_comm _ (0.39 : ℂ), mul_assoc, ← Complex.exp_add,
        show -(↑φ * I) + ↑n76_nl_psi * I = ((n76_nl_psi - φ : ℝ) : ℂ) * I by push_cast; ring,
        show (0.39 : ℂ) = ((0.39 : ℝ) : ℂ) by norm_num, re_ofReal_mul, exp_ofReal_mul_I_re,
        ← Real.cos_neg, neg_sub]
    have e4 : (cexp (-(φ * I)) * n76_o_fc u).re =
        (cexp (-(φ * I)) * (n76_o_fc u - n76_o_v0)).re + 0.39 * Real.cos (φ - n76_nl_psi) := by
      rw [← e3, ← add_re]; ring_nf
    rw [e2, neg_re, re_ofReal_mul, e4]
    have hk : 0.39 * n76_nl_k ρ φ = 0.39 * Real.cos (φ - n76_nl_psi) / ρ := by
      rw [n76_nl_k]; ring
    rw [hk]
    have : 0.01 * r / ρ ≤ (cexp (-(φ * I)) * (n76_o_fc u - n76_o_v0)).re / ρ :=
      div_le_div_of_nonneg_right hc hρ.le
    have e5 : 1 / ρ * ((cexp (-(φ * I)) * (n76_o_fc u - n76_o_v0)).re +
        0.39 * Real.cos (φ - n76_nl_psi)) = (cexp (-(φ * I)) * (n76_o_fc u - n76_o_v0)).re / ρ +
        0.39 * Real.cos (φ - n76_nl_psi) / ρ := by ring
    rw [e5]
    have e6 : 0.01 / ρ * r = 0.01 * r / ρ := by ring
    rw [e6]; linarith
  have hm0 : 0 ≤ n48_fm 0.004 ^ (-1 / 2 : ℝ) :=
    Real.rpow_nonneg (n48_fm_pos (by norm_num : (0 : ℝ) < 0.004)).le _
  have hb0 : 0 ≤ 1 + 2 * n48_fcl 0.004 / 1.85 * Real.exp (2 * n48_fcl 0.004 / 1.85) := by
    positivity
  calc ‖cexp (I * u / 2) * n76_sq (u + π / 2) * n48_fB τ n76_nl_psi (u + π / 2) *
        cexp (n76_gp_Phi u / τ)‖
      = ‖cexp (I * u / 2) * n76_sq (u + π / 2)‖ * ‖n48_fB τ n76_nl_psi (u + π / 2)‖ *
        ‖cexp (n76_gp_Phi u / τ)‖ := by rw [norm_mul, norm_mul]
    _ ≤ n48_fm 0.004 ^ (-1 / 2 : ℝ) * (1 + 2 * n48_fcl 0.004 / 1.85 *
          Real.exp (2 * n48_fcl 0.004 / 1.85)) * (‖cexp (I * Vcl / (2 * τ))‖ *
          (Real.exp (-(0.39 * n76_nl_k ρ φ)) * Real.exp (-(0.01 / ρ * r)))) := by
        gcongr
    _ = _ := by ring

/-- `n76_Mt τ` is holomorphic on the rays. -/
lemma n76_o_ray_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : n76_nl_psi ≤ φ) (hφ2 : φ < π / 2) {B : ℂ}
    (hB2 : 0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (B + π / 2)) (s : ℝ) :
    DifferentiableAt ℂ (n76_Mt (ρ * cexp (φ * I))) (B + s * n76_nl_om) := by
  have hs := n76_o_sin_pos
  refine n76_o_Mt_diff hρ hφ1 hφ2 ?_
  rw [show B + s * n76_nl_om + π / 2 = (B + π / 2) + s * n76_nl_om by ring, n76_o_A_eq hs,
    div_lt_iff₀ hs]
  have := n76_o_d_add_om (B + π / 2) s
  simp only [n76_o_d] at this hB2 ⊢
  linarith

/-- **Step 3 of the proof of Lemma P297**: the bounds on `Γ_±` and for the two ray integrals
`∫_{Γ₊} 𝔐 = ∫₀^∞ 𝔐(P₊ + rω)ω dr`, `∫₀^∞ 𝔐(P₋ − rω)(−ω) dr`. -/
theorem n76_o_ray (hP : n76_o_P296h) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ → φ < π / 2 →
      (∀ r : ℝ, 0 ≤ r → ‖n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om)‖ ≤
        C * ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ * Real.exp (-(0.39 * n76_nl_k ρ φ)) *
          Real.exp (-(0.01 / ρ * r))) ∧
      (∀ r : ℝ, 0 ≤ r → ‖n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om))‖ ≤
        C * ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ * Real.exp (-(0.39 * n76_nl_k ρ φ)) *
          Real.exp (-(0.01 / ρ * r))) ∧
      IntegrableOn (fun r : ℝ ↦ n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om) *
        n76_nl_om) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om)) *
        (-n76_nl_om)) (Ioi 0) ∧
      ‖∫ r in Ioi (0 : ℝ), n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om) * n76_nl_om‖ ≤
        100 * C * ρ * ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ *
          Real.exp (-(0.39 * n76_nl_k ρ φ)) ∧
      ‖∫ r in Ioi (0 : ℝ), n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om)) *
          (-n76_nl_om)‖ ≤
        100 * C * ρ * ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ *
          Real.exp (-(0.39 * n76_nl_k ρ φ)) := by
  obtain ⟨⟨hp1, hp2⟩, ⟨hm1, hm2⟩⟩ := n76_o_base hP
  set C := n48_fm 0.004 ^ (-1 / 2 : ℝ) * (1 + 2 * n48_fcl 0.004 / 1.85 *
    Real.exp (2 * n48_fcl 0.004 / 1.85))
  have hm0 : 0 ≤ n48_fm 0.004 ^ (-1 / 2 : ℝ) :=
    Real.rpow_nonneg (n48_fm_pos (by norm_num : (0 : ℝ) < 0.004)).le _
  have hc0 : 0 ≤ n48_fcl 0.004 := (n48_fP268_c (by norm_num : (0 : ℝ) < 0.004)).1
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set K := C * ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ * Real.exp (-(0.39 * n76_nl_k ρ φ))
  have hK : 0 ≤ K := by positivity
  have hφ2' : φ ∈ Icc n76_nl_psi (π / 2) := ⟨hφ1, hφ2.le⟩
  have bp : ∀ r : ℝ, 0 ≤ r → ‖n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om)‖ ≤
      K * Real.exp (-(0.01 / ρ * r)) := fun r hr ↦
    n76_o_ray_pt_gen hρ hρ2 hφ1 hφ2 hp1 hp2 hr ((hP.2.2 r hr φ hφ2').1)
  have bm : ∀ r : ℝ, 0 ≤ r → ‖n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om))‖ ≤
      K * Real.exp (-(0.01 / ρ * r)) := fun r hr ↦ by
    rw [show n76_o_Pm + (r : ℂ) * (-n76_nl_om) = n76_o_Pm + ((-r : ℝ) : ℂ) * n76_nl_om by
      push_cast; ring]
    refine n76_o_ray_pt_gen hρ hρ2 hφ1 hφ2 hm1 hm2 hr ?_
    have := (hP.2.2 r hr φ hφ2').2
    rwa [show n76_o_Pm - (r : ℂ) * n76_nl_om = n76_o_Pm + ((-r : ℝ) : ℂ) * n76_nl_om by
      push_cast; ring] at this
  have hκ : 0 < 0.01 / ρ := by positivity
  have ip : IntegrableOn (fun r : ℝ ↦ n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om) *
      n76_nl_om) (Ioi 0) :=
    QSeries.Analytic.integrableOn_ray_of_bound_exp
      (fun r _ ↦ (n76_o_ray_diff hρ hφ1 hφ2 hp2 r).continuousAt) hκ (r₀ := 0) bp
  have im : IntegrableOn (fun r : ℝ ↦ n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om)) *
      (-n76_nl_om)) (Ioi 0) := by
    refine QSeries.Analytic.integrableOn_ray_of_bound_exp (fun r _ ↦ ?_) hκ (r₀ := 0) bm
    rw [show n76_o_Pm + (r : ℂ) * (-n76_nl_om) = n76_o_Pm + ((-r : ℝ) : ℂ) * n76_nl_om by
      push_cast; ring]
    exact (n76_o_ray_diff hρ hφ1 hφ2 hm2 (-r)).continuousAt
  have hint : ∫ r in Ioi (0 : ℝ), K * Real.exp (-(0.01 / ρ) * r) = 100 * K * ρ := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp; ring
  have hgi : IntegrableOn (fun r : ℝ ↦ K * Real.exp (-(0.01 / ρ) * r)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hκ).const_mul K
  have norm_om : ‖n76_nl_om‖ = 1 := n76_nl_norm_om
  refine ⟨bp, bm, ip, im, ?_, ?_⟩
  · refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun r (hr : 0 < r) ↦ ?_))).trans (le_of_eq (by rw [hint]; ring))
    rw [norm_mul, norm_om, mul_one, neg_mul]; exact bp r hr.le
  · refine (norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun r (hr : 0 < r) ↦ ?_))).trans (le_of_eq (by rw [hint]; ring))
    rw [norm_mul, norm_neg, norm_om, mul_one, neg_mul]; exact bm r hr.le

end MockTheta.N76
