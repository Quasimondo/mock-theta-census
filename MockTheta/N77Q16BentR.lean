module

public import MockTheta.N77Q16BentL
public import MockTheta.N77Q12RemC
public import MockTheta.N77Q13Bent
import Mathlib.Tactic

/-!
# The remainder `∫ H_{a+1}·E·D_N` on a contour with a one-bend right half (`ψ₀*`)

The copy of `n77_q12_rem_bent` for the integrand `H_{a+1}·E`, `E(s) = e^{its}`: on the swept
region `|E| ≤ e^{|w|}`, so the decay `κ/2` on `R₁ ∪ R₂` becomes `κ/4` for `|t| ≤ κ/4`, and the far
exponent `Q(κ)` becomes `Q(κ + 2)` for `|t| ≤ 1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62

lemma n77_q16_lin_normR {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (θ1 θ2 : ℝ) :
    ‖((p : ℝ) : ℂ) * n77_q12_E θ1 + ((q : ℝ) : ℂ) * n77_q12_E θ2‖ ≤ p + q := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq]
  ring

/-- `H_{a+1}·E·D_N` is holomorphic on the swept region. -/
theorem n77_q16_fR_diff {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdX : d ≤ X0 - c₁) {c u : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    DifferentiableAt ℂ (fun s ↦ n77_m9_H x (a + 1) s * (cexp (I * n62_s_t x * s) *
      n43_D (n62_s_t x) (I * n62_s_t x * s) N)) s := by
  have h := (n77_q12_f_diff hB hX hd0 hd1 hN hdX hc0 hc1 hu hs).mul
    (DifferentiableAt.cexp (f := fun s : ℂ ↦ I * n62_s_t x * s) (by fun_prop))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  simp only [Pi.mul_apply]; ring

/-- The integrand on `R₁ ∪ R₂`: `|H_{a+1}·E·D_N| ≤ K_B e^{−νN}e^{−(κ/4)|w|/|t|}`. -/
theorem n77_q16_fR_bd {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ X0 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) (ht : ‖n62_s_t x‖ ≤ κ / 4) {c u : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (hcu : u = 0 ∨ c = 1) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    ‖n77_m9_H x (a + 1) s * (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)‖
      ≤ n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 4 * ((c * rc + u) / ‖n62_s_t x‖))) := by
  have hf := n77_q12_f_bd hB hX hd0 hd1 hN hdX hLc hc0 hc1 hu hcu hs
  have hrc := hB.1.2.2.2.1
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hX.1)
  have hE := n77_q16_E_le (x := x) (s := s) (M := c * rc + u)
    (by rw [hs]; exact n77_q16_lin_normR hcr hu _ _)
  set q := (c * rc + u) / ‖n62_s_t x‖
  have hq : c * rc + u = ‖n62_s_t x‖ * q := by simp only [q]; field_simp
  have hq0 : 0 ≤ q := by positivity
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_nonneg γ0).trans hB.2.1, Real.pi_pos], hB.2.2.2.1⟩
  have hKB := (n77_q12_KB_pos (rc := rc) (uc := uc) hθc).le
  calc _ = ‖n77_m9_H x (a + 1) s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ *
        ‖cexp (I * n62_s_t x * s)‖ := by rw [← norm_mul]; ring_nf
    _ ≤ n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 2 * q)) * Real.exp (c * rc + u) :=
        mul_le_mul hf hE (norm_nonneg _) (by positivity)
    _ = n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 2 * q) + ‖n62_s_t x‖ * q) := by
        rw [hq, mul_assoc _ (Real.exp _), ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        nlinarith

/-- `H_{a+1}·E·D_N` on the far part of the swept region (`|t| ≤ 1`). -/
theorem n77_q16_fR_far {x : ℂ} {a κ γ0 ψ rc uc X0 K1 θm : ℝ}
    (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm) (hX : n77_q12_XS x X0 K1) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ X0 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) (ht : ‖n62_s_t x‖ ≤ 1) {c u : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : 0 < u) (hu1 : rc + X0 ≤ u * Real.cos ψ) (hu2 : 2 * (1 + K1) * rc ≤ K1 * (u * Real.cos ψ))
    {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    ‖n77_m9_H x (a + 1) s * (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)‖
      ≤ n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q12_Q (arg x) ψ a rc (κ + 2) u / ‖n62_s_t x‖) := by
  have hf := n77_q12_f_far hB hX hd0 hd1 hN hdX hLc hc0 hc1 hu hu1 hu2 hs
  have hrc := hB.1.2.2.2.1
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcr1 : c * rc ≤ rc := by have := mul_le_mul_of_nonneg_right hc1 hrc.le; linarith
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hX.1)
  have hE := n77_q16_E_le (x := x) (s := s) (M := rc + u)
    (by rw [hs]; exact (n77_q16_lin_normR hcr hu.le _ _).trans (by linarith))
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_nonneg γ0).trans hB.2.1, Real.pi_pos], hB.2.2.2.1⟩
  have hKB := (n77_q12_KB_pos (rc := rc) (uc := uc) hθc).le
  have hQ : n77_q12_Q (arg x) ψ a rc (κ + 2) u = n77_q12_Q (arg x) ψ a rc κ u + (rc + u) := by
    unfold n77_q12_Q; ring
  have hru : rc + u ≤ (rc + u) / ‖n62_s_t x‖ := by
    rw [le_div_iff₀ htn]; nlinarith
  calc _ = ‖n77_m9_H x (a + 1) s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ *
        ‖cexp (I * n62_s_t x * s)‖ := by rw [← norm_mul]; ring_nf
    _ ≤ n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q12_Q (arg x) ψ a rc κ u / ‖n62_s_t x‖) * Real.exp (rc + u) :=
        mul_le_mul hf hE (norm_nonneg _) (by positivity)
    _ = n77_q12_KB rc uc θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q12_Q (arg x) ψ a rc κ u / ‖n62_s_t x‖ + (rc + u)) := by
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        rw [hQ, add_div]; linarith

set_option maxHeartbeats 800000 in
-- a long contour argument in one declaration
/-- **The remainder of `H_{a+1}·E` on a contour with a one-bend right half**: as
`n77_q12_rem_bent`, for `|t| ≤ κ/4`, `|t| ≤ 1`, `L(d)c₁ ≤ κ/4`:
`|∫_{Γ_δ} H_{a+1}·E·D_N| ≤ (4C/κ + 8K_B/κ)e^{−(log 2 − L(d)c₁)N}`. -/
theorem n77_q16_rem_bentR {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {x : ℂ}
    {a κ γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q12_BH x a κ γ0 ψ rc uc X0 K1 θm)
    (hX : n77_q12_XS x X0 K1) (hxs : ‖x‖ ≤ x0) {δ δL : ℝ} (h1 : 0 < δ)
    (h2 : |arg x / 2 - δ| ≤ n77_q10_A) (h3 : |arg x / 2 + δ| ≤ n77_q10_A) (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ n77_q10_A) (hL3 : |arg x / 2 + δL| ≤ n77_q10_A)
    (hψ1 : ψ < arg x / 2) (hψ2 : |ψ| ≤ n77_q10_A) (hψ3 : |arg x - ψ| ≤ n77_q10_A) {C : ℝ}
    (hκ : 0 < κ) (ht : ‖n62_s_t x‖ ≤ κ / 4) (ht1 : ‖n62_s_t x‖ ≤ 1)
    (hHL : ∀ r : ℝ, r ≤ 0 →
      ‖n77_m9_H x (a + 1) (r * n62_s_eg x δL)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos n77_q10_A - c₁) (hdX : d ≤ X0 - c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2 / 2) :
    ‖∫ r : ℝ, n77_m9_H x (a + 1) (r * n62_s_eg x δ) *
        cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      (4 * C / κ + 8 * n77_q12_KB rc uc θm / κ) *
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
  have hLc2 : n77_m9_L d * c₁ ≤ κ / 2 := by linarith
  have htk2 : ‖n62_s_t x‖ ≤ κ / 2 := by linarith
  set ν := Real.log 2 - n77_m9_L d * c₁ with hν
  set KB := n77_q12_KB rc uc θm with hKBdef
  set T := ‖n62_s_t x‖ with hT
  -- the rays
  have hR1 : 0 < arg x / 2 - ψ := by linarith
  have hR2 : |arg x / 2 - (arg x / 2 - ψ)| ≤ n77_q10_A := by
    rw [show arg x / 2 - (arg x / 2 - ψ) = ψ by ring]; exact hψ2
  have hR3 : |arg x / 2 + (arg x / 2 - ψ)| ≤ n77_q10_A := by
    rw [show arg x / 2 + (arg x / 2 - ψ) = arg x - ψ by ring]; exact hψ3
  rw [← n77_q16_IV_hom n77_q10_par hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 (a + 1)
    hd0 hd1 hN hdc, n77_q10_IV, n77_q12_eg_psi]
  set f : ℂ → ℂ := fun s ↦ n77_m9_H x (a + 1) s * (cexp (I * n62_s_t x * s) *
    n43_D (n62_s_t x) (I * n62_s_t x * s) N) with hf
  set vs := n77_q12_E (ψ - arg x) with hvs
  set e1 := n77_q12_E (-γ0) with he1
  set p : ℂ := ((1 * (rc / T) : ℝ) : ℂ) * e1 with hp
  have hspt := n77_q12_spt hx0 ψ γ0 rc
  -- the left half
  have hneg' : ‖-n62_s_eg x δL‖ = 1 := by rw [norm_neg, n77_m9_norm_eg]
  have hLb := n77_q16_half_rem hx0
    (h := fun s ↦ n77_m9_H x (a + 1) s * cexp (I * n62_s_t x * s)) (half_pos hκ) hneg'
    (fun r hr ↦ by
      have := n77_q16_HE (n77_m9_norm_eg x δL) (hHL (-r) (by linarith)) htk2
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
    exact n77_q16_fR_diff hB hX hd0 hd1 hN hdX hc.1 hc.2 (by positivity) (hspt A c)
  -- the far side
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    set q := Real.sin (2 * ψ - arg x) with hq
    set U := n77_q12_U ψ a rc (κ + 2) X0 K1 q with hU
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
        (by linarith) hu
      refine (norm_segInt_le (B := KB * Real.exp (-ν * N) * Real.exp (-R)) fun τ hτ ↦ ?_).trans
        (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + ((τ * (rc / T) : ℝ) : ℂ) * e1 := by rw [hp]; push_cast; ring
        rw [e]
        have h := n77_q16_fR_far hB hX hd0 hd1 hN hdX hLc2 ht1 hτ.1 hτ.2 hu0 hu1 hu2
          (hspt R τ)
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
        ∀ r : ℝ, DifferentiableAt ℂ (fun s ↦ cexp (I * n62_s_t x * s) *
          n43_D (n62_s_t x) (I * n62_s_t x * s) N) ((r : ℂ) * n62_s_eg x δ') ∧
          ‖cexp (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ')) * n43_D (n62_s_t x) (I * n62_s_t x *
            ((r : ℂ) * n62_s_eg x δ')) N‖ ≤ Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
              Real.exp ((n77_m9_L d * c₁ + ‖n62_s_t x‖) * |r|) := fun δ' _ hα _ r ↦
      n77_q16_EDN_ray n77_q10_par.2.1 hx0 hd0 hd1 hN hdc hα r
    obtain ⟨i, -⟩ := n77_q11_rotate_any_mul n77_q10_par hC0 hΦ hx0 hxs hε hR1 hR1 hR2 hR2 hR3 hR3
      (a + 1) hG 1 (Or.inl rfl)
    simp only [ofReal_one, one_mul, n77_q12_eg_psi] at i
    exact i
  -- the integrand on `R₂`
  have hray : ∀ r : ℝ, 0 ≤ r → ‖f (0 + (1 : ℝ) * p + r * vs) * vs‖ ≤
      KB * Real.exp (-(ν * N)) * Real.exp (-(κ / 4 * r)) := by
    intro r hr
    have e : (0 : ℂ) + (1 : ℝ) * p + r * vs = (r : ℂ) * vs + ((1 * (rc / T) : ℝ) : ℂ) * e1 := by
      rw [hp]; push_cast; ring
    rw [e, norm_mul, hvs, n77_q12_E_norm, mul_one]
    have h := n77_q16_fR_bd hB hX hd0 hd1 hN hdX hLc2 ht zero_le_one le_rfl (by positivity)
      (Or.inr rfl) (hspt r 1)
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : r ≤ (1 * rc + T * r) / T := by
      rw [le_div_iff₀ htn]; nlinarith
    nlinarith
  have hi1 : IntegrableOn (fun r : ℝ ↦ f (0 + (1 : ℝ) * p + r * vs) * vs) (Ioi 0) := by
    have hint : IntegrableOn (fun r : ℝ ↦ KB * Real.exp (-(ν * N)) * Real.exp (-(κ / 4) * r))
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
  have hseg : ‖segInt f 0 ((1 : ℝ) * p)‖ ≤ KB * Real.exp (-(ν * N)) / (κ / 4) := by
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
    have h := n77_q16_fR_bd hB hX hd0 hd1 hN hdX hLc2 ht hc0 hc1 le_rfl (Or.inl rfl)
      (s := ((0 : ℝ) : ℂ) * vs + ((σ * T / rc * (rc / T) : ℝ) : ℂ) * e1)
      (by rw [hspt 0 (σ * T / rc), mul_zero])
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [← hT, add_zero]
    field_simp
  -- assemble
  rw [htr]
  have hR := n77_q11_ioi_le (A := KB * Real.exp (-(ν * N))) (b := κ / 4) (by linarith)
    (g := fun r : ℝ ↦ f ((1 : ℝ) * p + r * vs) * vs) fun r hr ↦ by
      have := hray r hr.le; simpa using this
  have e3 : ∀ v : ℂ, n77_m9_H x (a + 1) v * cexp (I * n62_s_t x * v) *
      n43_D (n62_s_t x) (I * n62_s_t x * v) N = f v := fun v ↦ by simp only [hf]; ring
  simp_rw [e3] at hLb
  have hLb' : ‖∫ r in Ioi (0 : ℝ), f (r * -n62_s_eg x δL) * -n62_s_eg x δL‖ ≤
      2 * C / (κ / 2) * Real.exp (-(ν * N)) := hLb
  calc _ ≤ ‖segInt f 0 ((1 : ℝ) * p)‖ + ‖∫ r in Ioi (0 : ℝ), f ((1 : ℝ) * p + r * vs) * vs‖ +
        ‖∫ r in Ioi (0 : ℝ), f (r * -n62_s_eg x δL) * -n62_s_eg x δL‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ KB * Real.exp (-(ν * N)) / (κ / 4) + KB * Real.exp (-(ν * N)) / (κ / 4) +
        2 * C / (κ / 2) * Real.exp (-(ν * N)) := by gcongr
    _ = _ := by field_simp; ring

set_option maxHeartbeats 800000 in
-- many angle inequalities in one declaration
/-- **The remainder bound for `H_{a+1}·E` from a left straight half-block and a one-bend right
contour** (`κ` the decay of the certified blocks, `κ/2` that of `H_{a+1}·E`). -/
theorem n77_q16_sec_bent {a : ℝ} {κ : ℝ} (hκ : 0 < κ) {γL e0L e1L c0L : ℝ}
    (hL : n77_q9_LRay γL e0L e1L c0L κ) {γ0 rc ψ uc e0B e1B a0 : ℝ}
    (hB : n77_q9_BentR γ0 rc ψ uc e0B e1B a0 κ) {e0 e1 : ℝ}
    (hSc : c0L ≤ a + 1 ∧ a ≤ a0) (he0L : e0L ≤ e0) (he1L : e1 ≤ e1L)
    (he0B : e0B ≤ e0) (he1B : e1 ≤ e1B) (he0 : -60 ≤ e0) (he1 : e1 ≤ 0)
    (hL1 : e1 < 2 * γL) (hL2 : -88 ≤ e0 - γL) (hL3 : e1 - γL ≤ 88) (hL4 : -88 ≤ γL)
    (hL5 : γL ≤ 88) (hb1 : 0 < γ0) (hb2 : γ0 ≤ 88) (hb3 : 90 ≤ γ0 - e0) (hb4 : -45 ≤ ψ)
    (hb5 : 2 * ψ < e0) (hrc : 0 < rc) (huc : 0 ≤ uc) (hb6 : 0 ≤ 1 + uc * ψ / 180)
    (hG8 : rc + 1 / 2 ≤ 157 / 50 * (1 + uc * ψ / 180))
    (hG9 : 1 / 10 ≤ rc * (-((γ0 - e0 - 90) * (63 / 20) / 180)) +
      uc * (1 - (ψ * (63 / 20) / 180) ^ 2 / 2)) :
    n77_q16_SR (a + 1) (κ / 2) (e0 * π / 180) (e1 * π / 180) := by
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ2
  set C := C0 * n77_m9_cK n77_q10_A
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩
  have hK0 : 0 < n77_m9_cK n77_q10_A := n77_m9_cK_pos hAc
  have hKB := n77_q12_KB_pos (rc := rc) (uc := uc) hAc
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  refine ⟨4 * C / κ + 8 * n77_q12_KB rc uc n77_q10_A / κ,
    min (min (n77_m9_c1 (1 / 20) (κ / 2) / 4) (min (2 * π * x0) (2 * π / 640)))
      (min (κ / 4) 1),
    by positivity, lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) one_pos),
    fun x hx ht h1 h2 δ hδ hδ1 hδ2 ↦ ?_⟩
  obtain ⟨hxs, hx640, hN, -⟩ := n77_q13_small hκ2 hx (ht.trans (min_le_left _ _))
  have htk : ‖n62_s_t x‖ ≤ κ / 4 := (ht.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht1 : ‖n62_s_t x‖ ≤ 1 := (ht.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hcL, haB⟩ := hSc
  set ε := arg x with hεdef
  set ψr := ψ * π / 180 with hψr
  set γr := γ0 * π / 180 with hγr
  -- angle facts
  have m0 := n77_q13_mono he0; have m1 := n77_q13_mono he1
  have m2 := n77_q13_mono hb2; have m3 := n77_q13_smono hb1
  have m4 := n77_q13_mono hb4; have m5 := n77_q13_smono hb5
  have m6 := n77_q13_mono hb3
  have m7 := n77_q13_mono he0L; have m8 := n77_q13_mono he1L
  have m9 := n77_q13_mono he0B; have m10 := n77_q13_mono he1B
  simp only [zero_mul, zero_div] at m1 m3
  have e2 : (2 * ψ) * π / 180 = 2 * ψr := by rw [hψr]; ring
  rw [e2] at m5
  have e3 : (γ0 - e0) * π / 180 = γr - e0 * π / 180 := by rw [hγr]; ring
  rw [e3] at m6
  have h90 : (90 : ℝ) * π / 180 = π / 2 := by ring
  rw [h90] at m6
  have hε : |ε| ≤ n77_q10_E := by rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hε3 : |ε| ≤ π / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsψ : Real.sin ψr < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hcψ : 2 / 3 ≤ Real.cos ψr := n77_q13_cos45 hb4 (by linarith)
  have hsψ1 : -Real.sin ψr ≤ 1 := by linarith [Real.neg_one_le_sin ψr]
  -- G8 and G9
  have g8 : -(π - 1 / 2) ≤ rc * Real.sin (ε - γr) + uc * Real.sin ψr := by
    have s1 : -1 ≤ Real.sin (ε - γr) := Real.neg_one_le_sin _
    have s2 : ψr ≤ Real.sin ψr := by
      have := Real.sin_le (x := -ψr) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have k1 : -rc ≤ rc * Real.sin (ε - γr) := by
      have := mul_le_mul_of_nonneg_left s1 hrc.le; linarith
    have k2 : uc * ψr ≤ uc * Real.sin ψr := mul_le_mul_of_nonneg_left s2 huc
    have k3 : rc + 1 / 2 ≤ π * (1 + uc * ψ / 180) := by
      have h157 : (157 / 50 : ℝ) ≤ π := by norm_num at hp1 ⊢; linarith
      have := mul_le_mul_of_nonneg_right h157 hb6; linarith
    have k4 : π * (1 + uc * ψ / 180) = π + uc * ψr := by rw [hψr]; ring
    linarith
  have g9 : 1 / 10 ≤ rc * Real.cos (ε - γr) + uc * Real.cos ψr := by
    -- `cos(ε − γ₀) ≥ cos(e₀ − γ₀) = −sin(γ₀ − e₀ − 90°) ≥ −(γ₀ − e₀ − 90°)`
    have c1 : Real.cos (γr - e0 * π / 180) ≤ Real.cos (ε - γr) := by
      rw [← Real.cos_neg (ε - γr), neg_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have c2 : -(γr - e0 * π / 180 - π / 2) ≤ Real.cos (γr - e0 * π / 180) := by
      have : Real.cos (γr - e0 * π / 180) = -Real.sin (γr - e0 * π / 180 - π / 2) := by
        rw [Real.sin_sub_pi_div_two]; ring
      rw [this]
      linarith [Real.sin_le (x := γr - e0 * π / 180 - π / 2) (by linarith)]
    have c3 : 1 - ψr ^ 2 / 2 ≤ Real.cos ψr := Real.one_sub_sq_div_two_le_cos
    have q0 : 0 ≤ γ0 - e0 - 90 := by linarith
    have q1 : -((γ0 - e0 - 90) * (63 / 20) / 180) ≤ -(γr - e0 * π / 180 - π / 2) := by
      have : γr - e0 * π / 180 - π / 2 = (γ0 - e0 - 90) * π / 180 := by rw [hγr]; ring
      rw [this]
      have h63 : π ≤ 63 / 20 := by norm_num at hp2 ⊢; linarith
      have := mul_le_mul_of_nonneg_left h63 q0
      linarith
    have q2 : ψr ^ 2 ≤ (ψ * (63 / 20) / 180) ^ 2 := by
      have hψ0 : ψ ≤ 0 := by linarith
      have h63 : π ≤ 63 / 20 := by norm_num at hp2 ⊢; linarith
      have u1 : ψ * (63 / 20) ≤ ψ * π := mul_le_mul_of_nonpos_left h63 hψ0
      have u2 : ψ * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hψ0 hpi.le
      have := sq_le_sq' (a := ψr) (b := -(ψ * (63 / 20) / 180)) (by rw [hψr]; linarith)
        (by rw [hψr]; linarith)
      rwa [neg_sq] at this
    have q3 : rc * (-((γ0 - e0 - 90) * (63 / 20) / 180)) ≤ rc * Real.cos (ε - γr) := by
      apply mul_le_mul_of_nonneg_left _ hrc.le; linarith
    have q4 : uc * (1 - (ψ * (63 / 20) / 180) ^ 2 / 2) ≤ uc * Real.cos ψr := by
      apply mul_le_mul_of_nonneg_left _ huc; linarith
    linarith
  have hπc := mul_le_mul_of_nonneg_left hcψ (by linarith : (0 : ℝ) ≤ π - 1 / 2)
  have hsc1 : 1 / 10 * -Real.sin ψr ≤ (π - 1 / 2) * Real.cos ψr := by linarith
  have hsc2 : 2 * -Real.sin ψr ≤ 30 * Real.cos ψr := by linarith
  have hBH : n77_q12_BH x a κ γr ψr rc uc (1 / 10) 30 n77_q10_A := by
    obtain ⟨d1, d2, d3⟩ := hB a ε haB (by linarith) (by linarith)
    refine ⟨⟨Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith), hsψ,
      by linarith, hrc, huc, by norm_num, by norm_num, g8, g9, hsc1⟩,
      by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩,
      by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩, n77_q10_A_lt,
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith), by norm_num,
      by linarith, hsc2, d1, ?_, ?_⟩
    · intro u hu hu'; exact d2 u hu hu'
    · intro u hu; exact d3 u hu
  have hX : n77_q12_XS x (1 / 10) 30 :=
    ⟨hx, by linarith, hε3, by linarith, by norm_num; linarith⟩
  -- the left ray
  have hδL : 0 < γL * π / 180 - ε / 2 := by
    have := n77_q13_smono hL1; rw [show (2 * γL) * π / 180 = 2 * (γL * π / 180) by ring] at this
    linarith
  have l2 := n77_q13_mono hL2; have l3 := n77_q13_mono hL3
  have l4 := n77_q13_mono hL4; have l5 := n77_q13_mono hL5
  have e4 : (e0 - γL) * π / 180 = e0 * π / 180 - γL * π / 180 := by ring
  have e5 : (e1 - γL) * π / 180 = e1 * π / 180 - γL * π / 180 := by ring
  rw [e4] at l2; rw [e5] at l3
  have hαL : |ε - γL * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hγL : |γL * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hHL : ∀ r : ℝ, r ≤ 0 →
      ‖n77_m9_H x (a + 1) (r * n62_s_eg x (γL * π / 180 - ε / 2))‖ ≤
        C * Real.exp (-(κ * |r|)) := fun r hr ↦
    n77_q13_HL hC0 hΦ hL hcL hx hxs (by linarith) (by linarith) hε hδL hαL hγL hr
  have hdc : (1 / 20 : ℝ) ≤ π * Real.cos n77_q10_A - n77_m9_c1 (1 / 20) (κ / 2) := by
    have := n77_q10_cos88; linarith
  have h := n77_q16_rem_bentR hC0 hΦ hBH hX hxs hδ hδ1 hδ2 hδL
    (by rwa [show ε / 2 - (γL * π / 180 - ε / 2) = ε - γL * π / 180 by ring])
    (by rwa [show ε / 2 + (γL * π / 180 - ε / 2) = γL * π / 180 by ring])
    (by linarith) (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩) hκ htk ht1 hHL
    (d := 1 / 20) (by norm_num) (by norm_num) hN hdc (by linarith) hLc
  exact h

end MockTheta.N77
