module

public import MockTheta.N77Q14BL
public import MockTheta.N77Q13Gen
import Mathlib.Tactic

/-!
# The remainder on a contour with a one-bend left half (v280 Lemma P386 (2)(b), (c))

`n77_q14_rem_bentL`: `|∫_{Γ_γ} H_a·D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}` when the right
half of `Γ_{γ_R}` carries `|H_a| ≤ Ce^{−κ|s|}` and the one-bend left contour `L₁ ∪ L₂` carries the
descent inequalities (`n77_q14_BHL`).  The left half of `Γ_γ` is turned to the ray
`−ue^{i(α₂−ε)}` (`n77_q11_IV_hom_D`) and translated to `L₂` across the swept region
(`integral_ray_translate`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- The swept region in `s`: `s = −Ae^{i(α₂−ε)} − (B r_c/|t|)e^{i(α₁−ε)}` has
`w = −B r_cE(α₁) − |t|AE(α₂)`. -/
lemma n77_q14_spt {x : ℂ} (hx0 : x ≠ 0) (α1 α2 rc A B : ℝ) :
    2 * π * x * ((A : ℂ) * -n77_q12_E (α2 - arg x) +
      ((B * (rc / ‖n62_s_t x‖) : ℝ) : ℂ) * -n77_q12_E (α1 - arg x)) =
      ((-(B * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-(‖n62_s_t x‖ * A) : ℝ) : ℂ) * n77_q12_E α2 := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hn : (‖n62_s_t x‖ : ℂ) ≠ 0 := by exact_mod_cast htn.ne'
  have e1 := n77_q12_E_mul (arg x) (α1 - arg x)
  have e2 := n77_q12_E_mul (arg x) (α2 - arg x)
  rw [show arg x + (α1 - arg x) = α1 by ring] at e1
  rw [show arg x + (α2 - arg x) = α2 by ring] at e2
  rw [n77_q12_two_pi_x, ← e1, ← e2]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 800000 in
-- a long contour argument in one declaration
/-- **The remainder on a contour with a one-bend left half** (v280 Lemma P386 (2)(b), (c)): the
left half of `Γ_δ` is turned to `−ue^{i(α₂−ε)}` and translated to `L₂: w = −r_cE(α₁) − uE(α₂)`;
on `L₁ ∪ L₂` the integrand obeys `|H_a| ≤ K_B e^{−κ|w|/|t|}` (from the descent inequalities in
`n77_q14_BHL`, v15 Lemmas 1′, 2′ and the kernel bound), so
`|∫_{Γ_δ} H_a D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}` when the right ray carries
`|H_a| ≤ Ce^{−κ|s|}`.
Scope: `Im x > 0` with `|x| ≤ 1/800`, `Im x ≥ |x|/4` (`n77_q14_Xh`), `μ = 1/20`; the text's
condition that `W_L` avoids the poles is proved (`n77_q14_dist`, distance `π cos α₁`) and replaced
by `d ≤ π cos α₁ − c₁`; the cone conditions are the hypotheses `μ sin α_i ≤ cos α_i`.
[formalises: v280 Lemma P386 (2b and 2c where sin ε ≥ 1/4)] -/
theorem n77_q14_rem_bentL {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {x : ℂ}
    {a κ α1 α2 rc : ℝ} (hB : n77_q14_BHL x a κ α1 α2 rc n77_q10_A) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ n77_q10_E) {δ δR : ℝ} (h1 : 0 < δ)
    (h2 : |arg x / 2 - δ| ≤ n77_q10_A) (h3 : |arg x / 2 + δ| ≤ n77_q10_A) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ n77_q10_A) (hR3 : |arg x / 2 + δR| ≤ n77_q10_A)
    (hψ1 : α2 < arg x / 2) (hψ2 : |α2| ≤ n77_q10_A) (hψ3 : |arg x - α2| ≤ n77_q10_A) {C : ℝ}
    (hκ : 0 < κ)
    (hHR : ∀ r : ℝ, 0 < r →
      ‖n77_m9_H x a (r * n62_s_eg x δR)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos n77_q10_A - c₁) (hdX : d ≤ π * Real.cos α1 - c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2) :
    ‖∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      (2 * C / κ + 4 * n77_q14_KB n77_q10_A / κ) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  have hg := hB.1
  obtain ⟨hx, g0, g12, g1, hrc, -, -, -, hsin, -, -⟩ := id hB.1
  have hx0 := hx.1
  have hpi := Real.pi_gt_three
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hθc := n77_q14_GL_cos hg
  have hKB := n77_q14_KB_pos hθc
  set ν := Real.log 2 - n77_m9_L d * c₁ with hν
  set KB := n77_q14_KB n77_q10_A with hKBdef
  set T := ‖n62_s_t x‖ with hT
  -- the rays
  have hL1 : 0 < arg x / 2 - α2 := by linarith
  have hL2 : |arg x / 2 - (arg x / 2 - α2)| ≤ n77_q10_A := by
    rw [show arg x / 2 - (arg x / 2 - α2) = α2 by ring]; exact hψ2
  have hL3 : |arg x / 2 + (arg x / 2 - α2)| ≤ n77_q10_A := by
    rw [show arg x / 2 + (arg x / 2 - α2) = arg x - α2 by ring]; exact hψ3
  rw [← n77_q11_IV_hom_D n77_q10_par hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a
    hd0 hd1 hN hdc, n77_q10_IV, n77_q12_eg_psi]
  set f : ℂ → ℂ := fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N
    with hf
  set vs := -n77_q12_E (α2 - arg x) with hvs
  set e1 := -n77_q12_E (α1 - arg x) with he1
  set p : ℂ := ((1 * (rc / T) : ℝ) : ℂ) * e1 with hp
  have hspt := n77_q14_spt hx0 α1 α2 rc
  have hvsn : ‖vs‖ = 1 := by rw [hvs, norm_neg, n77_q12_E_norm]
  have he1n : ‖e1‖ = 1 := by rw [he1, norm_neg, n77_q12_E_norm]
  -- the right half
  have hRb := n77_q11_half_rem hx0 (a := a) hκ (n77_m9_norm_eg x δR)
    (fun r hr ↦ by
      have := hHR r hr
      rwa [abs_of_pos hr] at this)
    hd0 hd1 hN hLc
    (fun r _ j hj s hs m ↦ hdc.trans (n77_q10_seg_dist n77_q10_par.2.1 hR2 hN r hj hs m))
  simp only [zero_add] at hRb
  -- holomorphy on the swept region
  have hd : ∀ A : ℝ, 0 ≤ A → ∀ c ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (0 + A * vs + c * p) := by
    intro A hA c hc
    have e : (0 : ℂ) + A * vs + c * p = (A : ℂ) * vs + ((c * (rc / T) : ℝ) : ℂ) * e1 := by
      rw [hp]; push_cast; ring
    rw [e]
    exact n77_q14_f_diff hg hd0 hd1 hN hdX hc.1 (by positivity) (hspt A c) a
  -- the far side
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    set U := n77_q14_Uth a rc κ (Real.sin (2 * α2 - arg x) / 2) with hU
    have hpn : ‖p‖ = rc / T := by
      rw [hp, norm_mul, he1n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hb : ∀ R : ℝ, U / T ≤ R →
        ‖segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)‖ ≤
          KB * Real.exp (-ν * N) * Real.exp (-R) * (rc / T) := by
      intro R hR
      have hu : U ≤ T * R := by rwa [div_le_iff₀' htn] at hR
      set u := T * R with hu_def
      obtain ⟨hu0, hu3⟩ := n77_q14_U_props (ε := arg x) (α2 := α2) (a := a) hsin hrc.le
        hκ.le hu
      have hR0 : 0 ≤ R := by
        exact (pos_of_mul_pos_right hu0 htn.le).le
      refine (norm_segInt_le (B := KB * Real.exp (-ν * N) * Real.exp (-R)) fun τ hτ ↦ ?_).trans
        (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + ((τ * (rc / T) : ℝ) : ℂ) * e1 := by rw [hp]; push_cast; ring
        rw [e]
        have h := n77_q14_f_far hg (a := a) hd0 hd1 hN hdX hLc hτ.1 hτ.2
          hu0.le (hspt R τ)
        refine h.trans ?_
        rw [mul_assoc, mul_assoc KB]
        refine mul_le_mul_of_nonneg_left ?_ hKB.le
        rw [show -ν * N = -(ν * N) by ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        rw [div_le_iff₀ htn]
        have : -R * T = -u := by rw [hu_def]; ring
        rw [this]
        have := n77_q14_U_props (ε := arg x) (α2 := α2) (a := a) hsin hrc.le hκ.le hu
        exact this.2
      · rw [show (0 : ℂ) + R * vs + (1 : ℝ) * p - (0 + R * vs) = p by push_cast; ring, hpn]
    refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨U / T, hb⟩) ?_
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (KB * Real.exp (-ν * N))
    have := this.mul_const (rc / T)
    simpa using this
  -- integrability
  have hi0 : IntegrableOn (fun r : ℝ ↦ f (0 + r * vs) * vs) (Ioi 0) := by
    have hG : ∀ δ' : ℝ, 0 < δ' → |arg x / 2 - δ'| ≤ n77_q10_A → |arg x / 2 + δ'| ≤ n77_q10_A →
        ∀ r : ℝ, DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N)
          ((r : ℂ) * n62_s_eg x δ') ∧ ‖n43_D (n62_s_t x) (I * n62_s_t x *
            ((r : ℂ) * n62_s_eg x δ')) N‖ ≤ Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
              Real.exp (n77_m9_L d * c₁ * |r|) := fun δ' _ hα _ r ↦
      n77_q11_DN_ray n77_q10_par.2.1 hx0 hd0 hd1 hN hdc hα r
    obtain ⟨i, -⟩ := n77_q11_rotate_any_mul n77_q10_par hC0 hΦ hx0 hxs hε hL1 hL1 hL2 hL2 hL3 hL3
      a hG (-1) (Or.inr rfl)
    simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, n77_q12_eg_psi] at i
    exact i
  -- the integrand on `L₂`
  have hray : ∀ r : ℝ, 0 ≤ r → ‖f (0 + (1 : ℝ) * p + r * vs) * vs‖ ≤
      KB * Real.exp (-(ν * N)) * Real.exp (-(κ / 2 * r)) := by
    intro r hr
    have e : (0 : ℂ) + (1 : ℝ) * p + r * vs = (r : ℂ) * vs + ((1 * (rc / T) : ℝ) : ℂ) * e1 := by
      rw [hp]; push_cast; ring
    rw [e, norm_mul, hvsn, mul_one]
    have h := n77_q14_f_bd hB hd0 hd1 hN hdX hLc zero_le_one le_rfl (by positivity)
      (Or.inr rfl) (hspt r 1)
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : r ≤ (1 * rc + T * r) / T := by
      rw [le_div_iff₀ htn]; nlinarith
    nlinarith
  have hi1 : IntegrableOn (fun r : ℝ ↦ f (0 + (1 : ℝ) * p + r * vs) * vs) (Ioi 0) := by
    have hint : IntegrableOn (fun r : ℝ ↦ KB * Real.exp (-(ν * N)) * Real.exp (-(κ / 2) * r))
        (Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
    refine Integrable.mono' hint ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun r hr ↦ by
        rw [neg_mul]; exact hray r (le_of_lt hr)))
    refine ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_Ioi
    have hda := hd r (le_of_lt hr) 1 ⟨zero_le_one, le_rfl⟩
    have e : (0 : ℂ) + r * vs + ((1 : ℝ) : ℂ) * p = 0 + (1 : ℝ) * p + r * vs := by ring
    rw [e] at hda
    refine ContinuousAt.continuousWithinAt ?_
    exact ((hda.continuousAt.comp (f := fun r : ℝ ↦ 0 + (1 : ℝ) * p + r * vs)
      (by fun_prop)).mul continuousAt_const)
  have htr := integral_ray_translate (f := f) (y₀ := 0) (v := vs) (w := p) (h := 1) zero_le_one
    hd hfar hi0 hi1
  simp only [zero_add] at htr
  -- the segment `L₁`
  have hseg : ‖segInt f 0 ((1 : ℝ) * p)‖ ≤ KB * Real.exp (-(ν * N)) / (κ / 2) := by
    have e : ((1 : ℝ) : ℂ) * p = 0 + ((rc / T : ℝ) : ℂ) * e1 := by rw [hp]; push_cast; ring
    rw [e, segInt_add_mul]
    refine n77_q12_icc_le (by positivity) (by linarith) (by positivity) fun σ hσ ↦ ?_
    have e2 : (0 : ℂ) + σ * e1 = ((0 : ℝ) : ℂ) * vs + ((σ * T / rc * (rc / T) : ℝ) : ℂ) * e1 := by
      have : σ * T / rc * (rc / T) = σ := by field_simp
      rw [this]; push_cast; ring
    rw [e2, norm_mul, he1n, mul_one]
    have hc0 : 0 ≤ σ * T / rc := by have := hσ.1; positivity
    have hc1 : σ * T / rc ≤ 1 := by
      rw [div_le_one hrc]; have := hσ.2; rw [le_div_iff₀ htn] at this; linarith
    have h := n77_q14_f_bd hB hd0 hd1 hN hdX hLc hc0 hc1 le_rfl (Or.inl rfl)
      (s := ((0 : ℝ) : ℂ) * vs + ((σ * T / rc * (rc / T) : ℝ) : ℂ) * e1)
      (by rw [hspt 0 (σ * T / rc), mul_zero, neg_zero])
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [← hT, add_zero]
    field_simp
  -- assemble
  rw [htr]
  have hL := n77_q11_ioi_le (A := KB * Real.exp (-(ν * N))) (b := κ / 2) (by linarith)
    (g := fun r : ℝ ↦ f ((1 : ℝ) * p + r * vs) * vs) fun r hr ↦ by
      have := hray r hr.le; simpa using this
  have hRb' : ‖∫ r in Ioi (0 : ℝ), f (r * n62_s_eg x δR) * n62_s_eg x δR‖ ≤
      2 * C / κ * Real.exp (-(ν * N)) := hRb
  change ‖(∫ r in Ioi (0 : ℝ), f (r * n62_s_eg x δR) * n62_s_eg x δR) -
    (segInt f 0 ((1 : ℝ) * p) + ∫ r in Ioi (0 : ℝ), f ((1 : ℝ) * p + r * vs) * vs)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  refine (add_le_add hRb' (add_le_add hseg hL)).trans (le_of_eq ?_)
  field_simp; ring

end MockTheta.N77
