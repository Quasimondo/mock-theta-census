module

public import MockTheta.N77Q16Rem
public import MockTheta.N77Q14BLR
import Mathlib.Tactic

/-!
# The remainder `∫ H_a·E·D_N` on a contour with a one-bend left half (`ψ₀*`)

The copy of `n77_q14_rem_bentL` for the integrand `H_a·E`, `E(s) = e^{its} = e^{w}`
(`w = 2πxs = its`): on the swept region `|E| ≤ e^{|w|}`, so the bound `K_Be^{−νN}e^{−(κ/2)|w|/|t|}`
on `L₁ ∪ L₂` becomes `K_Be^{−νN}e^{−(κ/4)|w|/|t|}` for `|t| ≤ κ/4`, and the far exponent `Q(κ)`
becomes `Q(κ + 2)` for `|t| ≤ 1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- `its = 2πxs`. -/
lemma n77_q16_its (x s : ℂ) : I * n62_s_t x * s = 2 * π * x * s := by
  unfold n62_s_t; ring_nf; rw [I_sq]; ring

/-- `|e^{its}| ≤ e^{M}` when `|2πxs| ≤ M`. -/
lemma n77_q16_E_le {x s : ℂ} {M : ℝ} (h : ‖2 * π * x * s‖ ≤ M) :
    ‖cexp (I * n62_s_t x * s)‖ ≤ Real.exp M := by
  rw [n77_q16_its]; exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 h)

lemma n77_q16_lin_norm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (θ1 θ2 : ℝ) :
    ‖((-p : ℝ) : ℂ) * n77_q12_E θ1 + ((-q : ℝ) : ℂ) * n77_q12_E θ2‖ ≤ p + q := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg, abs_of_nonneg hp, abs_of_nonneg hq]
  ring

/-- `H_a·E·D_N` is holomorphic on the swept region. -/
theorem n77_q16_fL_diff {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q14_GL x α1 α2 rc θm) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ π * Real.cos α1 - c₁) {c u : ℝ} (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (a : ℝ) :
    DifferentiableAt ℂ (fun s ↦ n77_m9_H x a s * (cexp (I * n62_s_t x * s) *
      n43_D (n62_s_t x) (I * n62_s_t x * s) N)) s := by
  have h := (n77_q14_f_diff hg hd0 hd1 hN hdX hc0 hu hs a).mul
    (DifferentiableAt.cexp (f := fun s : ℂ ↦ I * n62_s_t x * s) (by fun_prop))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  simp only [Pi.mul_apply]; ring

/-- The integrand on `L₁ ∪ L₂`: `|H_a·E·D_N| ≤ K_B e^{−νN}e^{−(κ/4)|w|/|t|}` for `|t| ≤ κ/4`. -/
theorem n77_q16_fL_bd {x : ℂ} {a κ α1 α2 rc θm : ℝ} (hB : n77_q14_BHL x a κ α1 α2 rc θm) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ π * Real.cos α1 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2)
    (ht : ‖n62_s_t x‖ ≤ κ / 4) {c u : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hu : 0 ≤ u) (hcu : u = 0 ∨ c = 1) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    ‖n77_m9_H x a s * (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)‖ ≤
      n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 4 * ((c * rc + u) / ‖n62_s_t x‖))) := by
  have hf := n77_q14_f_bd hB hd0 hd1 hN hdX hLc hc0 hc1 hu hcu hs
  have hrc := hB.1.2.2.2.2.1
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hB.1.1.1)
  have hE := n77_q16_E_le (x := x) (s := s) (M := c * rc + u)
    (by rw [hs]; exact n77_q16_lin_norm hcr hu _ _)
  set q := (c * rc + u) / ‖n62_s_t x‖
  have hq : c * rc + u = ‖n62_s_t x‖ * q := by simp only [q]; field_simp
  have hq0 : 0 ≤ q := by positivity
  have hKB := (n77_q14_KB_pos (n77_q14_GL_cos hB.1)).le
  calc _ = ‖n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ *
        ‖cexp (I * n62_s_t x * s)‖ := by rw [← norm_mul]; ring_nf
    _ ≤ n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 2 * q)) * Real.exp (c * rc + u) :=
        mul_le_mul hf hE (norm_nonneg _) (by positivity)
    _ = n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 2 * q) + ‖n62_s_t x‖ * q) := by
        rw [hq, mul_assoc _ (Real.exp _), ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        nlinarith

/-- `H_a·E·D_N` on the far part of the swept region (`|t| ≤ 1`). -/
theorem n77_q16_fL_far {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q14_GL x α1 α2 rc θm) {a κ d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ π * Real.cos α1 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) (ht : ‖n62_s_t x‖ ≤ 1)
    {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    ‖n77_m9_H x a s * (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)‖ ≤
      n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q14_Q (arg x) α2 a rc (κ + 2) u / ‖n62_s_t x‖) := by
  have hf := n77_q14_f_far hg (a := a) hd0 hd1 hN hdX hLc hc0 hc1 hu hs
  have hrc := hg.2.2.2.2.1
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcr1 : c * rc ≤ rc := by have := mul_le_mul_of_nonneg_right hc1 hrc.le; linarith
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hg.1.1)
  have hE := n77_q16_E_le (x := x) (s := s) (M := rc + u)
    (by rw [hs]; exact (n77_q16_lin_norm hcr hu _ _).trans (by linarith))
  have hKB := (n77_q14_KB_pos (n77_q14_GL_cos hg)).le
  have hQ : n77_q14_Q (arg x) α2 a rc (κ + 2) u = n77_q14_Q (arg x) α2 a rc κ u + (rc + u) := by
    unfold n77_q14_Q; ring
  have hru : rc + u ≤ (rc + u) / ‖n62_s_t x‖ := by
    rw [le_div_iff₀ htn]; nlinarith
  calc _ = ‖n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ *
        ‖cexp (I * n62_s_t x * s)‖ := by rw [← norm_mul]; ring_nf
    _ ≤ n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q14_Q (arg x) α2 a rc κ u / ‖n62_s_t x‖) * Real.exp (rc + u) :=
        mul_le_mul hf hE (norm_nonneg _) (by positivity)
    _ = n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q14_Q (arg x) α2 a rc κ u / ‖n62_s_t x‖ + (rc + u)) := by
        rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        rw [hQ, add_div]; linarith

set_option maxHeartbeats 800000 in
-- a long contour argument in one declaration
/-- **The remainder of `H_a·E` on a contour with a one-bend left half**: as
`n77_q14_rem_bentL`, for `|t| ≤ κ/4`, `L(d)c₁ ≤ κ/4`:
`|∫_{Γ_δ} H_a·E·D_N| ≤ (4C/κ + 8K_B/κ)e^{−(log 2 − L(d)c₁)N}`. -/
theorem n77_q16_rem_bentL {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {x : ℂ}
    {a κ α1 α2 rc : ℝ} (hB : n77_q14_BHL x a κ α1 α2 rc n77_q10_A) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ n77_q10_E) {δ δR : ℝ} (h1 : 0 < δ)
    (h2 : |arg x / 2 - δ| ≤ n77_q10_A) (h3 : |arg x / 2 + δ| ≤ n77_q10_A) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ n77_q10_A) (hR3 : |arg x / 2 + δR| ≤ n77_q10_A)
    (hψ1 : α2 < arg x / 2) (hψ2 : |α2| ≤ n77_q10_A) (hψ3 : |arg x - α2| ≤ n77_q10_A) {C : ℝ}
    (hκ : 0 < κ) (ht : ‖n62_s_t x‖ ≤ κ / 4) (ht1 : ‖n62_s_t x‖ ≤ 1)
    (hHR : ∀ r : ℝ, 0 < r →
      ‖n77_m9_H x a (r * n62_s_eg x δR)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos n77_q10_A - c₁) (hdX : d ≤ π * Real.cos α1 - c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2 / 2) :
    ‖∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      (4 * C / κ + 8 * n77_q14_KB n77_q10_A / κ) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  have hg := hB.1
  obtain ⟨hx, g0, g12, g1, hrc, -, -, -, hsin, -, -⟩ := id hB.1
  have hx0 := hx.1
  have hpi := Real.pi_gt_three
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hθc := n77_q14_GL_cos hg
  have hKB := n77_q14_KB_pos hθc
  have hLc2 : n77_m9_L d * c₁ ≤ κ / 2 := by linarith
  have htk2 : ‖n62_s_t x‖ ≤ κ / 2 := by linarith
  set ν := Real.log 2 - n77_m9_L d * c₁ with hν
  set KB := n77_q14_KB n77_q10_A with hKBdef
  set T := ‖n62_s_t x‖ with hT
  -- the rays
  have hL1 : 0 < arg x / 2 - α2 := by linarith
  have hL2 : |arg x / 2 - (arg x / 2 - α2)| ≤ n77_q10_A := by
    rw [show arg x / 2 - (arg x / 2 - α2) = α2 by ring]; exact hψ2
  have hL3 : |arg x / 2 + (arg x / 2 - α2)| ≤ n77_q10_A := by
    rw [show arg x / 2 + (arg x / 2 - α2) = arg x - α2 by ring]; exact hψ3
  rw [← n77_q16_IV_hom n77_q10_par hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a
    hd0 hd1 hN hdc, n77_q10_IV, n77_q12_eg_psi]
  set f : ℂ → ℂ := fun s ↦ n77_m9_H x a s * (cexp (I * n62_s_t x * s) *
    n43_D (n62_s_t x) (I * n62_s_t x * s) N) with hf
  set vs := -n77_q12_E (α2 - arg x) with hvs
  set e1 := -n77_q12_E (α1 - arg x) with he1
  set p : ℂ := ((1 * (rc / T) : ℝ) : ℂ) * e1 with hp
  have hspt := n77_q14_spt hx0 α1 α2 rc
  have hvsn : ‖vs‖ = 1 := by rw [hvs, norm_neg, n77_q12_E_norm]
  have he1n : ‖e1‖ = 1 := by rw [he1, norm_neg, n77_q12_E_norm]
  -- the right half
  have hRb := n77_q16_half_rem hx0 (h := fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s))
    (half_pos hκ) (n77_m9_norm_eg x δR)
    (fun r hr ↦ by
      have := n77_q16_HE (n77_m9_norm_eg x δR) (hHR r hr) htk2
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
    exact n77_q16_fL_diff hg hd0 hd1 hN hdX hc.1 (by positivity) (hspt A c) a
  -- the far side
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    set U := n77_q14_Uth a rc (κ + 2) (Real.sin (2 * α2 - arg x) / 2) with hU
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
        (by linarith) hu
      refine (norm_segInt_le (B := KB * Real.exp (-ν * N) * Real.exp (-R)) fun τ hτ ↦ ?_).trans
        (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + ((τ * (rc / T) : ℝ) : ℂ) * e1 := by rw [hp]; push_cast; ring
        rw [e]
        have h := n77_q16_fL_far hg (a := a) hd0 hd1 hN hdX hLc2 ht1 hτ.1 hτ.2
          hu0.le (hspt R τ)
        refine h.trans ?_
        rw [mul_assoc, mul_assoc KB]
        refine mul_le_mul_of_nonneg_left ?_ hKB.le
        rw [show -ν * N = -(ν * N) by ring]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        rw [div_le_iff₀ htn]
        have : -R * T = -u := by rw [hu_def]; ring
        rw [this]
        exact hu3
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
    obtain ⟨i, -⟩ := n77_q11_rotate_any_mul n77_q10_par hC0 hΦ hx0 hxs hε hL1 hL1 hL2 hL2 hL3 hL3
      a hG (-1) (Or.inr rfl)
    simp only [ofReal_neg, ofReal_one, neg_mul, one_mul, n77_q12_eg_psi] at i
    exact i
  -- the integrand on `L₂`
  have hray : ∀ r : ℝ, 0 ≤ r → ‖f (0 + (1 : ℝ) * p + r * vs) * vs‖ ≤
      KB * Real.exp (-(ν * N)) * Real.exp (-(κ / 4 * r)) := by
    intro r hr
    have e : (0 : ℂ) + (1 : ℝ) * p + r * vs = (r : ℂ) * vs + ((1 * (rc / T) : ℝ) : ℂ) * e1 := by
      rw [hp]; push_cast; ring
    rw [e, norm_mul, hvsn, mul_one]
    have h := n77_q16_fL_bd hB hd0 hd1 hN hdX hLc2 ht zero_le_one le_rfl (by positivity)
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
  -- the segment `L₁`
  have hseg : ‖segInt f 0 ((1 : ℝ) * p)‖ ≤ KB * Real.exp (-(ν * N)) / (κ / 4) := by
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
    have h := n77_q16_fL_bd hB hd0 hd1 hN hdX hLc2 ht hc0 hc1 le_rfl (Or.inl rfl)
      (s := ((0 : ℝ) : ℂ) * vs + ((σ * T / rc * (rc / T) : ℝ) : ℂ) * e1)
      (by rw [hspt 0 (σ * T / rc), mul_zero, neg_zero])
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [← hT, add_zero]
    field_simp
  -- assemble
  have e3 : ∀ v : ℂ, n77_m9_H x a v * cexp (I * n62_s_t x * v) *
      n43_D (n62_s_t x) (I * n62_s_t x * v) N = f v := fun v ↦ by simp only [hf]; ring
  simp_rw [e3] at hRb
  rw [htr]
  have hL := n77_q11_ioi_le (A := KB * Real.exp (-(ν * N))) (b := κ / 4) (by linarith)
    (g := fun r : ℝ ↦ f ((1 : ℝ) * p + r * vs) * vs) fun r hr ↦ by
      have := hray r hr.le; simpa using this
  have hRb' : ‖∫ r in Ioi (0 : ℝ), f (r * n62_s_eg x δR) * n62_s_eg x δR‖ ≤
      2 * C / (κ / 2) * Real.exp (-(ν * N)) := hRb
  change ‖(∫ r in Ioi (0 : ℝ), f (r * n62_s_eg x δR) * n62_s_eg x δR) -
    (segInt f 0 ((1 : ℝ) * p) + ∫ r in Ioi (0 : ℝ), f ((1 : ℝ) * p + r * vs) * vs)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  refine (add_le_add hRb' (add_le_add hseg hL)).trans (le_of_eq ?_)
  field_simp; ring

end MockTheta.N77
