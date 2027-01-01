module

public import MockTheta.N77Q12RemB
import Mathlib.Tactic

/-!
# The remainder on a contour with a one-bend right half (v280 Lemma P386 (3)(b))

`n77_q12_rem_bent`: `|∫_{Γ_γ} H̃_a·D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}` when the left half
of `Γ_{γ_L}` carries `|H̃_a| ≤ Ce^{−κ|s|}` and the one-bend right contour `R₁ ∪ R₂` carries the
descent inequalities (`n77_q12_BH`).  The right half of `Γ_γ` is turned to the ray `ue^{iψ}`
(`n77_q11_IV_hom_D`) and translated to `R₂` across the swept region (`integral_ray_translate`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- The swept region in `s`: `s = Ae^{i(ψ−ε)} + (B r_c/|t|)e^{−iγ₀}` has
`w = B r_c e^{iθ₁} + |t|Ae^{iψ}`. -/
lemma n77_q12_spt {x : ℂ} (hx0 : x ≠ 0) (ψ γ0 rc A B : ℝ) :
    2 * π * x * ((A : ℂ) * n77_q12_E (ψ - arg x) +
      ((B * (rc / ‖n62_s_t x‖) : ℝ) : ℂ) * n77_q12_E (-γ0)) =
      ((B * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) +
        ((‖n62_s_t x‖ * A : ℝ) : ℂ) * n77_q12_E ψ := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  rw [n77_q12_wpt]
  congr 3
  field_simp

/-- A threshold beyond which the far estimates hold. -/
def n77_q12_U (ψ a rc κ X0 K1 q : ℝ) : ℝ :=
  (rc + X0) / Real.cos ψ + 2 * (1 + K1) * rc / (K1 * Real.cos ψ) +
    ((2 * rc + 2 * π * |a|) + κ / 2 + 1 + |rc ^ 2 + 2 * π * |a| * rc + π ^ 2 / 4 + κ / 2 * rc|) /
      (-q) + 1


/-- The far estimates hold beyond `U`. -/
lemma n77_q12_U_props {ε ψ a rc κ X0 K1 : ℝ} (hc : 0 < Real.cos ψ) (hK1 : 0 < K1)
    (hq : Real.sin (2 * ψ - ε) < 0) (hrc : 0 ≤ rc) (hX0 : 0 < X0) (hκ : 0 < κ) {u : ℝ}
    (hu : n77_q12_U ψ a rc κ X0 K1 (Real.sin (2 * ψ - ε)) ≤ u) :
    0 < u ∧ rc + X0 ≤ u * Real.cos ψ ∧ 2 * (1 + K1) * rc ≤ K1 * (u * Real.cos ψ) ∧
      n77_q12_Q ε ψ a rc κ u ≤ -u := by
  have hpi := Real.pi_pos
  set q := Real.sin (2 * ψ - ε)
  have hq0 : 0 < -q := by linarith
  set B1 := (2 * rc + 2 * π * |a|) + κ / 2
  set B0 := rc ^ 2 + 2 * π * |a| * rc + π ^ 2 / 4 + κ / 2 * rc
  have hB1 : 0 ≤ (rc + X0) / Real.cos ψ := by positivity
  have hB2 : 0 ≤ 2 * (1 + K1) * rc / (K1 * Real.cos ψ) := by positivity
  have hB3 : 0 ≤ (B1 + 1 + |B0|) / (-q) := by positivity
  have hUe : n77_q12_U ψ a rc κ X0 K1 q = (rc + X0) / Real.cos ψ +
      2 * (1 + K1) * rc / (K1 * Real.cos ψ) + (B1 + 1 + |B0|) / (-q) + 1 := rfl
  rw [hUe] at hu
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have : (rc + X0) / Real.cos ψ ≤ u := by linarith
    rwa [div_le_iff₀ hc] at this
  · have : 2 * (1 + K1) * rc / (K1 * Real.cos ψ) ≤ u := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  · have h4 : (B1 + 1 + |B0|) / (-q) ≤ u := by linarith
    rw [div_le_iff₀ hq0] at h4
    have h5 : 1 ≤ u := by linarith
    have h6 : q * u ^ 2 ≤ -((B1 + 1 + |B0|) * u) := by
      have : (B1 + 1 + |B0|) * u ≤ u * (-q) * u := by nlinarith
      nlinarith
    have h7 : B0 ≤ |B0| * u := by
      have := le_abs_self B0; have := abs_nonneg B0; nlinarith
    have e : n77_q12_Q ε ψ a rc κ u = q * u ^ 2 + B1 * u + B0 := by
      unfold n77_q12_Q; simp only [q, B1, B0]; ring
    rw [e]; nlinarith

set_option maxHeartbeats 800000 in
-- the proof assembles many bounds in one declaration
/-- Scope: the homotopy and the integrand bound of the one-bend right contour, in the form used
for Borel summability.  For `ε = arg x ≤ 0`, the straight-contour remainder
`∫_{Γ_δ} H̃_a(s)D_N(w) ds` equals the integral over `Γ_{γ_L} ∪ R₁ ∪ R₂`
(`R₁ : w = ρe^{i(ε−γ₀)}`, `0 ≤ ρ ≤ r_c`; `R₂ : w = w_c + ue^{iψ_R}`): the right half is turned to
the ray `ue^{iψ_R}` and translated across the swept region, on which `H̃_a·D_N` is holomorphic
(`dist ≥ X₀` from `iπ(2ℤ + 1)`).  On `R₁ ∪ R₂` the uniform `Φ_b` bound with `G` on the strip and
`G₊` beyond `u_c` gives `|H̃_a(s)| ≤ K_B e^{−κ|w|/|t|}` from the descent inequalities in
`n77_q12_BH`, so `|∫_{Γ_δ} H̃_a D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}` when the left ray
carries `|H̃_a| ≤ Ce^{−κ|s|}`.  The hypotheses of (3) are replaced by the geometric conditions of
`n77_q12_BRg` (`Re w ≥ X₀` where `Im w < −(π − ½)`).
[formalises: v280 Lemma P386 (3b and 3c)] -/
theorem n77_q12_rem_bent {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {x : ℂ}
    {a κ γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm)
    (hX : n77_q12_XS x X0 K1) (hxs : ‖x‖ ≤ x0) {δ δL : ℝ} (h1 : 0 < δ)
    (h2 : |arg x / 2 - δ| ≤ n77_q10_A) (h3 : |arg x / 2 + δ| ≤ n77_q10_A) (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ n77_q10_A) (hL3 : |arg x / 2 + δL| ≤ n77_q10_A)
    (hψ1 : ψ < arg x / 2) (hψ2 : |ψ| ≤ n77_q10_A) (hψ3 : |arg x - ψ| ≤ n77_q10_A) {C : ℝ}
    (hκ : 0 < κ)
    (hHL : ∀ r : ℝ, r ≤ 0 →
      ‖n77_m9_H x (a + 1) (r * n62_s_eg x δL)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos n77_q10_A - c₁) (hdX : d ≤ X0 - c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2) :
    ‖∫ r : ℝ, n77_m9_H x (a + 1) (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      (2 * C / κ + 4 * n77_q12_KB rc uc θm / κ) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  obtain ⟨hg, hγ, hψ, hθ, hs1, hs2, hs3, hK1, hK1a, hK1b, -, -, -⟩ := id hB
  obtain ⟨hx0, hx4, harg, hneg, hxK⟩ := id hX
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := id hg
  have hpi := Real.pi_gt_three
  have hε : |arg x| ≤ n77_q10_E := by
    have : π / 3 ≤ n77_q10_E := by unfold n77_q10_E n77_q10_hd; push_cast; nlinarith
    linarith
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_nonneg γ0).trans hγ], hθ⟩
  have hKB := (n77_q12_KB_pos (rc := rc) (uc := uc) hθc)
  set ν := Real.log 2 - n77_m9_L d * c₁ with hν
  set KB := n77_q12_KB rc uc θm with hKBdef
  set T := ‖n62_s_t x‖ with hT
  -- the rays
  have hR1 : 0 < arg x / 2 - ψ := by linarith
  have hR2 : |arg x / 2 - (arg x / 2 - ψ)| ≤ n77_q10_A := by
    rw [show arg x / 2 - (arg x / 2 - ψ) = ψ by ring]; exact hψ2
  have hR3 : |arg x / 2 + (arg x / 2 - ψ)| ≤ n77_q10_A := by
    rw [show arg x / 2 + (arg x / 2 - ψ) = arg x - ψ by ring]; exact hψ3
  rw [← n77_q11_IV_hom_D n77_q10_par hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 (a + 1)
    hd0 hd1 hN hdc, n77_q10_IV, n77_q12_eg_psi]
  set f : ℂ → ℂ := fun s ↦ n77_m9_H x (a + 1) s * n43_D (n62_s_t x) (I * n62_s_t x * s) N
    with hf
  set vs := n77_q12_E (ψ - arg x) with hvs
  set e1 := n77_q12_E (-γ0) with he1
  set p : ℂ := ((1 * (rc / T) : ℝ) : ℂ) * e1 with hp
  have hspt := n77_q12_spt hx0 ψ γ0 rc
  -- the left half
  have hneg' : ‖-n62_s_eg x δL‖ = 1 := by rw [norm_neg, n77_m9_norm_eg]
  have hLb := n77_q11_half_rem hx0 (a := a + 1) hκ hneg'
    (fun r hr ↦ by
      have := hHL (-r) (by linarith)
      rw [abs_neg, abs_of_pos hr] at this
      rwa [show ((r : ℂ) * -n62_s_eg x δL) = ((-r : ℝ) : ℂ) * n62_s_eg x δL by push_cast; ring])
    hd0 hd1 hN hLc
    (fun r _ j hj s hs m ↦ by
      rw [show ((r : ℂ) * -n62_s_eg x δL) = ((-r : ℝ) : ℂ) * n62_s_eg x δL by push_cast; ring]
      exact hdc.trans (n77_q10_seg_dist n77_q10_par.2.1 hL2 hN (-r) hj hs m))
  simp only [zero_add] at hLb
  -- holomorphy on the swept region
  have hd : ∀ A : ℝ, 0 ≤ A → ∀ c ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (0 + A * vs + c * p) := by
    intro A hA c hc
    have e : (0 : ℂ) + A * vs + c * p = (A : ℂ) * vs + ((c * (rc / T) : ℝ) : ℂ) * e1 := by
      rw [hp]; push_cast; ring
    rw [e]
    exact n77_q12_f_diff hB hX hd0 hd1 hN hdX hc.1 hc.2 (by positivity) (hspt A c)
  -- the far side
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    set q := Real.sin (2 * ψ - arg x) with hq
    set U := n77_q12_U ψ a rc κ X0 K1 q with hU
    have hpn : ‖p‖ = rc / T := by
      rw [hp, norm_mul, he1, n77_q12_E_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hb : ∀ R : ℝ, U / T ≤ R →
        ‖segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)‖ ≤
          KB * Real.exp (-ν * N) * Real.exp (-R) * (rc / T) := by
      intro R hR
      have hu : U ≤ T * R := by rwa [div_le_iff₀' htn] at hR
      set u := T * R with hu_def
      obtain ⟨hu0, hu1, hu2, hu3⟩ := n77_q12_U_props (ε := arg x) (a := a) g3 hK1 hs3 g4.le g6
        hκ hu
      refine (norm_segInt_le (B := KB * Real.exp (-ν * N) * Real.exp (-R)) fun τ hτ ↦ ?_).trans
        (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + ((τ * (rc / T) : ℝ) : ℂ) * e1 := by rw [hp]; push_cast; ring
        rw [e]
        have h := n77_q12_f_far hB hX hd0 hd1 hN hdX hLc hτ.1 hτ.2 hu0 hu1 hu2 (hspt R τ)
        refine h.trans ?_
        rw [mul_assoc, mul_assoc KB]
        refine mul_le_mul_of_nonneg_left ?_ hKB.le
        rw [show -ν * N = -(ν * N) by ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        rw [div_le_iff₀ htn]
        have : -R * T = -u := by rw [hu_def]; ring
        rw [this]; exact hu3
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
    obtain ⟨i, -⟩ := n77_q11_rotate_any_mul n77_q10_par hC0 hΦ hx0 hxs hε hR1 hR1 hR2 hR2 hR3 hR3
      (a + 1) hG 1 (Or.inl rfl)
    simp only [ofReal_one, one_mul, n77_q12_eg_psi] at i
    exact i
  -- the integrand on `R₂`
  have hray : ∀ r : ℝ, 0 ≤ r → ‖f (0 + (1 : ℝ) * p + r * vs) * vs‖ ≤
      KB * Real.exp (-(ν * N)) * Real.exp (-(κ / 2 * r)) := by
    intro r hr
    have e : (0 : ℂ) + (1 : ℝ) * p + r * vs = (r : ℂ) * vs + ((1 * (rc / T) : ℝ) : ℂ) * e1 := by
      rw [hp]; push_cast; ring
    rw [e, norm_mul, hvs, n77_q12_E_norm, mul_one]
    have h := n77_q12_f_bd hB hX hd0 hd1 hN hdX hLc zero_le_one le_rfl (by positivity)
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
  -- the segment `R₁`
  have hseg : ‖segInt f 0 ((1 : ℝ) * p)‖ ≤ KB * Real.exp (-(ν * N)) / (κ / 2) := by
    have e : ((1 : ℝ) : ℂ) * p = 0 + ((rc / T : ℝ) : ℂ) * e1 := by rw [hp]; push_cast; ring
    rw [e, segInt_add_mul]
    refine n77_q12_icc_le (by positivity) (by linarith) (by positivity) fun σ hσ ↦ ?_
    have e2 : (0 : ℂ) + σ * e1 = ((0 : ℝ) : ℂ) * vs + ((σ * T / rc * (rc / T) : ℝ) : ℂ) * e1 := by
      have : σ * T / rc * (rc / T) = σ := by field_simp
      rw [this]; push_cast; ring
    rw [e2, norm_mul, he1, n77_q12_E_norm, mul_one]
    have hc0 : 0 ≤ σ * T / rc := by have := hσ.1; positivity
    have hc1 : σ * T / rc ≤ 1 := by
      rw [div_le_one g4]; have := hσ.2; rw [le_div_iff₀ htn] at this; linarith
    have h := n77_q12_f_bd hB hX hd0 hd1 hN hdX hLc hc0 hc1 le_rfl (Or.inl rfl)
      (s := ((0 : ℝ) : ℂ) * vs + ((σ * T / rc * (rc / T) : ℝ) : ℂ) * e1)
      (by rw [hspt 0 (σ * T / rc), mul_zero])
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [← hT, add_zero]
    field_simp
  -- assemble
  rw [htr]
  have hR := n77_q11_ioi_le (A := KB * Real.exp (-(ν * N))) (b := κ / 2) (by linarith)
    (g := fun r : ℝ ↦ f ((1 : ℝ) * p + r * vs) * vs) fun r hr ↦ by
      have := hray r hr.le; simpa using this
  have hLb' : ‖∫ r in Ioi (0 : ℝ), f (r * -n62_s_eg x δL) * -n62_s_eg x δL‖ ≤
      2 * C / κ * Real.exp (-(ν * N)) := hLb
  calc _ ≤ ‖segInt f 0 ((1 : ℝ) * p)‖ + ‖∫ r in Ioi (0 : ℝ), f ((1 : ℝ) * p + r * vs) * vs‖ +
        ‖∫ r in Ioi (0 : ℝ), f (r * -n62_s_eg x δL) * -n62_s_eg x δL‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ KB * Real.exp (-(ν * N)) / (κ / 2) + KB * Real.exp (-(ν * N)) / (κ / 2) +
        2 * C / κ * Real.exp (-(ν * N)) := by gcongr
    _ = _ := by field_simp; ring

end MockTheta.N77
