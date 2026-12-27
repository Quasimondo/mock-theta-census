module

public import MockTheta.N77Q18L
public import MockTheta.N77Q12RemC
public import MockTheta.N77Q16BentR
import Mathlib.Tactic

/-!
# v280 Lemma P386 (3): the one-bend right contour, homotopy without descent hypotheses

Notation of `MockTheta.N77Q12BR`: `t = −2πix`, `ε = arg x`, `w = 2πxs = its`, `E(θ) = e^{iθ}`,
`θ₁ = ε − γ₀`, `R₁: w = ρE(θ₁)` (`0 ≤ ρ ≤ r_c`), `R₂: w = r_cE(θ₁) + uE(ψ)` (`u ≥ 0`), the swept
region `W = {c r_cE(θ₁) + uE(ψ) : c ∈ [0, 1], u ≥ 0}`.

`n77_q12_rem_bent` needed the descent inequalities of Lemma P387 (`n77_q12_BH`).  Here only the
geometry is used (`n77_q19_BG`):

* `n77_q19_Hdiff`, `n77_q19_Hfar`, `n77_q19_Hright`: holomorphy of `H̃_a = H_{a+1}` on `W`, its
  bound on the far part of `W`, and the `G₊` bound off the strip;
* `n77_q19_transR`: translating the ray `uE(ψ)` to `R₁ ∪ R₂` for an integrand holomorphic on `W`
  with decay on its far part;
* `n77_q19_homG`: the homotopy `∫_{Γ_{γ_L} ∪ R₁ ∪ R₂} H̃_aG = ∫_{Γ_{γ_L, ε − ψ}} H̃_aG` for every
  `G` holomorphic on `W` with `|G| ≤ Be^{M(cr_c + u)/|t|}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62
  MockTheta.N66 MockTheta.N69

/-- The geometric hypotheses of the one-bend right contour (the part of `n77_q12_BH` without the
descent inequalities). -/
def n77_q19_BG (x : ℂ) (γ0 ψ rc uc X0 K1 θm : ℝ) : Prop :=
  n77_q12_BRg (arg x - γ0) ψ rc uc X0 ∧ |γ0| ≤ θm ∧ |ψ - arg x| ≤ θm ∧ θm < π / 2 ∧
    Real.sin (arg x / 2 - γ0) < 0 ∧ Real.sin (ψ - arg x / 2) < 0 ∧
    Real.sin (2 * ψ - arg x) < 0 ∧ 0 < K1 ∧ π - 1 / 2 ≤ K1 * X0 ∧
    2 * (-Real.sin ψ) ≤ K1 * Real.cos ψ

lemma n77_q19_BG_cos {x : ℂ} {γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q19_BG x γ0 ψ rc uc X0 K1 θm) :
    0 < Real.cos θm :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg γ0).trans hB.2.1, Real.pi_pos], hB.2.2.2.1⟩

/-- **`H̃_a` is holomorphic on the swept region.** -/
theorem n77_q19_Hdiff {x : ℂ} {γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q19_BG x γ0 ψ rc uc X0 K1 θm)
    (hX : n77_q12_XS x X0 K1) (a : ℝ) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    DifferentiableAt ℂ (n77_m9_H x (a + 1)) s := by
  have hθc := n77_q19_BG_cos hB
  obtain ⟨hg, hγ, hψ, hθ, -⟩ := hB
  obtain ⟨hsl, hxr, hxim⟩ := n77_q12_x_slit hX
  have hx0 := hX.1
  have hpi := Real.pi_gt_three
  have hG := n77_q12_good_W hg hc0 hc1 hu
  rw [← hs] at hG
  have hgood : n29_good x (z9_b x * s) := n77_q12_good hx0 hxr hxim (by
    rcases hG.2 with h | h
    · left; linarith
    · right; linarith [hg.2.2.2.2.2.1])
  have hcone := n77_q12_cone_s hx0 (mul_nonneg hc0 hg.2.2.2.1.le) hu hγ hψ hθ.le hs
  have hre : s.re ≠ 0 ∨ s = 0 := by
    rcases eq_or_ne s 0 with h | h
    · exact Or.inr h
    · left; have := norm_pos_iff.2 h; nlinarith
  exact n77_q12_H_diff hsl hgood hre (a + 1)

/-- **The `G₊` bound for `H̃_a`** at a point of the swept region with `Re w ≥ X₀` and
`−Im w ≤ K₁ Re w`: the exponent is `ψ_R(ε, a, w)`. -/
theorem n77_q19_Hright {x : ℂ} {γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q19_BG x γ0 ψ rc uc X0 K1 θm)
    (hX : n77_q12_XS x X0 K1) (a : ℝ) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ)
    (hre : X0 ≤ (2 * π * x * s).re) (hK : -(2 * π * x * s).im ≤ K1 * (2 * π * x * s).re) :
    ‖n77_m9_H x (a + 1) s‖ ≤ 2 * Real.exp (1 + 63 * π) * n77_m9_cK θm *
      Real.exp (n77_q9_psiR (arg x) a (2 * π * x * s) / ‖n62_s_t x‖) := by
  have hθc := n77_q19_BG_cos hB
  obtain ⟨hg, hγ, hψ, hθ, hs1, hs2, hs3, hK1, hK1a, hK1b⟩ := hB
  obtain ⟨hx0, hx4, harg, hneg, hxK⟩ := hX
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := id hg
  have hpi := Real.pi_gt_three
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 g4.le
  have hG := n77_q12_good_W hg hc0 hc1 hu
  rw [← hs] at hG
  have hY : (2 * π * x * s).im ≤ 0 := hG.1
  have hw0 : 0 < (2 * π * x * s).re := lt_of_lt_of_le g6 hre
  have harw : arg (2 * π * x * s) < arg x / 2 := by
    have hφ : |arg x / 2| ≤ π / 2 := by
      have := abs_le.1 harg
      exact abs_le.2 ⟨by linarith only [this.1, hpi], by linarith only [this.2, hpi]⟩
    refine n77_q12_arg_lt hw0 hφ ?_
    rw [hs, n77_q12_rot_im, show arg x - γ0 - arg x / 2 = arg x / 2 - γ0 by ring]
    have h1 := mul_nonpos_of_nonneg_of_nonpos hcr hs1.le
    have h2 := mul_nonpos_of_nonneg_of_nonpos hu hs2.le
    rcases eq_or_lt_of_le hu with hu0 | hu0
    · rcases eq_or_lt_of_le hcr with hc' | hc'
      · exfalso
        rw [hs, n77_q12_lin_re, ← hu0, ← hc'] at hw0
        simp at hw0
      · have := mul_neg_of_pos_of_neg hc' hs1; linarith
    · have := mul_neg_of_pos_of_neg hu0 hs2; linarith
  have hcone := n77_q12_cone_s hx0 hcr hu hγ hψ hθ.le hs
  have hH := n77_q12_H_right (x := x) (s := s) (X0 := X0) (K1 := K1) (θm := θm) hx0 hx4 harg
    hneg g6 hK1.le hxK hθc hcone hre hY hK harw a
  refine hH.trans (le_of_eq ?_)
  congr 3
  unfold n77_q9_psiR
  rw [n77_q12_GR_eq hw0.le]

set_option maxHeartbeats 400000 in
-- the far estimate combines several bounds in one declaration
/-- **`H̃_a` on the far part of the swept region.** -/
theorem n77_q19_Hfar {x : ℂ} {γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q19_BG x γ0 ψ rc uc X0 K1 θm)
    (hX : n77_q12_XS x X0 K1) (a : ℝ) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : 0 < u) (hu1 : rc + X0 ≤ u * Real.cos ψ)
    (hu2 : 2 * (1 + K1) * rc ≤ K1 * (u * Real.cos ψ)) {s : ℂ}
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ) :
    ‖n77_m9_H x (a + 1) s‖ ≤ 2 * Real.exp (1 + 63 * π) * n77_m9_cK θm *
      Real.exp ((Real.sin (2 * ψ - arg x) * u ^ 2 + (2 * rc + 2 * π * |a|) * u + rc ^ 2 +
        2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖) := by
  have hθc := n77_q19_BG_cos hB
  obtain ⟨hg, hγ, hψ, hθ, hs1, hs2, hs3, hK1, hK1a, hK1b⟩ := hB
  obtain ⟨hx0, hx4, harg, hneg, hxK⟩ := hX
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := id hg
  have hpi := Real.pi_gt_three
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 g4.le
  have hcr1 : c * rc ≤ rc := by
    have := mul_le_mul_of_nonneg_right hc1 g4.le; linarith
  have hc1' := Real.neg_one_le_cos (arg x - γ0)
  have hcs1 : -rc ≤ c * rc * Real.cos (arg x - γ0) := by
    have := mul_nonneg hcr (by linarith : 0 ≤ Real.cos (arg x - γ0) + 1); linarith
  have hre : X0 ≤ (2 * π * x * s).re := by rw [hs, n77_q12_lin_re]; linarith
  have hK' : -(2 * π * x * s).im ≤ K1 * (2 * π * x * s).re := by
    rw [hs, n77_q12_lin_im, n77_q12_lin_re]
    have hss2 : -rc ≤ c * rc * Real.sin (arg x - γ0) := by
      have := mul_nonneg hcr (by linarith [Real.neg_one_le_sin (arg x - γ0)] :
        0 ≤ Real.sin (arg x - γ0) + 1); linarith
    have p1 := mul_le_mul_of_nonneg_left hK1b hu.le
    have p2 := mul_le_mul_of_nonneg_left hcs1 hK1.le
    linarith
  have hH := n77_q19_Hright ⟨hg, hγ, hψ, hθ, hs1, hs2, hs3, hK1, hK1a, hK1b⟩
    ⟨hx0, hx4, harg, hneg, hxK⟩ a hc0 hc1 hu.le hs hre hK'
  have hw0 : ‖((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0)‖ ≤ rc := by
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_of_nonneg hcr]; linarith
  have hfar := n77_q12_far (ε := arg x) (ψ := ψ) (a := a) hu.le hw0 (by rw [← hs]; linarith)
  rw [← hs] at hfar
  refine hH.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right ?_ htn.le)) (by have := n77_m9_cK_pos hθc; positivity))
  unfold n77_q9_psiR
  rw [← n77_q12_GR_eq (by linarith)]
  exact hfar

/-! ### Translating the ray `uE(ψ)` to `R₁ ∪ R₂` -/

/-- The direction `v_s = E(ψ − ε)` of `R₂` in the `s`-plane. -/
abbrev n77_q19_vs (x : ℂ) (ψ : ℝ) : ℂ := n77_q12_E (ψ - arg x)

/-- The corner `p = (r_c/|t|)E(−γ₀)` of `R₁ ∪ R₂` in the `s`-plane (`w = r_cE(θ₁)`). -/
abbrev n77_q19_p (x : ℂ) (γ0 rc : ℝ) : ℂ := ((rc / ‖n62_s_t x‖ : ℝ) : ℂ) * n77_q12_E (-γ0)

/-- The integral over `Γ_{γ_L} ∪ R₁ ∪ R₂`: the integral over `R₁ ∪ R₂` minus the outward integral
over the left half of `Γ_{δ_L}` (the orientation of `n77_q10_IV`). -/
def n77_q19_IBR (f : ℂ → ℂ) (x : ℂ) (γ0 ψ rc δL : ℝ) : ℂ :=
  (segInt f 0 (n77_q19_p x γ0 rc) +
    ∫ r in Ioi (0 : ℝ), f (n77_q19_p x γ0 rc + r * n77_q19_vs x ψ) * n77_q19_vs x ψ) -
  ∫ r in Ioi (0 : ℝ), f (r * (-n62_s_eg x δL)) * (-n62_s_eg x δL)

/-- **Translating the ray `uE(ψ)` to `R₁ ∪ R₂`** for an integrand holomorphic on the swept region
with `|f| ≤ Ke^{−u/|t|}` for `u ≥ U`. -/
theorem n77_q19_transR {x : ℂ} (hx0 : x ≠ 0) {γ0 ψ rc : ℝ} (hrc : 0 < rc) {f : ℂ → ℂ}
    {K U : ℝ}
    (hW : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ →
      DifferentiableAt ℂ f s ∧ (U ≤ u → ‖f s‖ ≤ K * Real.exp (-u / ‖n62_s_t x‖))) :
    IntegrableOn (fun r : ℝ ↦ f (r * n77_q19_vs x ψ) * n77_q19_vs x ψ) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ ↦ f (n77_q19_p x γ0 rc + r * n77_q19_vs x ψ) * n77_q19_vs x ψ)
      (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), f (r * n77_q19_vs x ψ) * n77_q19_vs x ψ =
      segInt f 0 (n77_q19_p x γ0 rc) +
        ∫ r in Ioi (0 : ℝ), f (n77_q19_p x γ0 rc + r * n77_q19_vs x ψ) * n77_q19_vs x ψ := by
  have hpi := Real.pi_pos
  have hspt := n77_q12_spt hx0 ψ γ0 rc
  set T := ‖n62_s_t x‖ with hT
  have htn : 0 < T := norm_pos_iff.2 (n62_s_t_ne hx0)
  set vs := n77_q19_vs x ψ with hvs
  set p := n77_q19_p x γ0 rc with hp
  have hvsn : ‖vs‖ = 1 := by rw [hvs, n77_q12_E_norm]
  have hpn : ‖p‖ = rc / T := by
    rw [hp, norm_mul, n77_q12_E_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_one]
  have hWp : ∀ A c : ℝ, 0 ≤ A → 0 ≤ c → c ≤ 1 →
      DifferentiableAt ℂ f ((A : ℂ) * vs + (c : ℂ) * p) ∧
        (U / T ≤ A → ‖f ((A : ℂ) * vs + (c : ℂ) * p)‖ ≤ K * Real.exp (-A)) := by
    intro A c hA hc0 hc1
    have e : (A : ℂ) * vs + (c : ℂ) * p =
        (A : ℂ) * n77_q12_E (ψ - arg x) + ((c * (rc / T) : ℝ) : ℂ) * n77_q12_E (-γ0) := by
      simp only [hvs, hp, n77_q19_vs, n77_q19_p]; push_cast; ring
    rw [e]
    obtain ⟨h1, h2⟩ := hW c (T * A) hc0 hc1 (by positivity) _ (hspt A c)
    refine ⟨h1, fun hA' ↦ (h2 (by rwa [div_le_iff₀' htn] at hA')).trans (le_of_eq ?_)⟩
    congr 2; field_simp
  have hd : ∀ A : ℝ, 0 ≤ A → ∀ c ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (0 + A * vs + c * p) := by
    intro A hA c hc
    rw [zero_add]; exact (hWp A c hA hc.1 hc.2).1
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    have hb : ∀ R : ℝ, max (U / T) 0 ≤ R →
        ‖segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)‖ ≤ K * Real.exp (-R) * (rc / T) := by
      intro R hR
      have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
      refine (norm_segInt_le (B := K * Real.exp (-R)) fun τ hτ ↦ ?_).trans (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + (τ : ℂ) * p := by push_cast; ring
        rw [e]
        exact (hWp R τ hR0 hτ.1 hτ.2).2 ((le_max_left _ _).trans hR)
      · rw [show (0 : ℂ) + R * vs + (1 : ℝ) * p - (0 + R * vs) = p by push_cast; ring, hpn]
    refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨max (U / T) 0, hb⟩) ?_
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
    have := this.mul_const (rc / T)
    simpa using this
  have hi0 : IntegrableOn (fun r : ℝ ↦ f (r * vs) * vs) (Ioi 0) := by
    refine n77_q18_ioi_int (A := K) (R0 := max (U / T) 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h := (hWp r 0 hr le_rfl zero_le_one).1
      simp only [ofReal_zero, zero_mul, add_zero] at h
      exact (h.continuousAt.comp (f := fun r : ℝ ↦ (r : ℂ) * vs) (by fun_prop)).mul
        continuousAt_const
    · have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
      have h := (hWp r 0 hr0 le_rfl zero_le_one).2 ((le_max_left _ _).trans hr)
      simp only [ofReal_zero, zero_mul, add_zero] at h
      rw [norm_mul, hvsn, mul_one]
      exact h
  have e1 : ∀ r : ℝ, p + (r : ℂ) * vs = (r : ℂ) * vs + ((1 : ℝ) : ℂ) * p := fun r ↦ by
    push_cast; ring
  have hi1 : IntegrableOn (fun r : ℝ ↦ f (p + r * vs) * vs) (Ioi 0) := by
    refine n77_q18_ioi_int (A := K) (R0 := max (U / T) 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h := (hWp r 1 hr zero_le_one le_rfl).1
      rw [← e1] at h
      exact (h.continuousAt.comp (f := fun r : ℝ ↦ p + (r : ℂ) * vs) (by fun_prop)).mul
        continuousAt_const
    · have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
      have h := (hWp r 1 hr0 zero_le_one le_rfl).2 ((le_max_left _ _).trans hr)
      rw [← e1] at h
      rw [norm_mul, hvsn, mul_one]
      exact h
  have htr := integral_ray_translate (f := f) (y₀ := 0) (v := vs) (w := p) (h := 1) zero_le_one
    hd hfar (by simpa using hi0) (by simpa using hi1)
  simp only [zero_add, ofReal_one, one_mul] at htr
  exact ⟨hi0, hi1, htr⟩

/-- **The homotopy of (3)(b) for `H̃_a·G`**: for `G` holomorphic on the swept region with
`|G| ≤ Be^{M(cr_c + u)/|t|}`, `∫_{Γ_{γ_L} ∪ R₁ ∪ R₂} H̃_aG = ∫_{Γ_{γ_L, ε − ψ}} H̃_aG`. -/
theorem n77_q19_homG {x : ℂ} {γ0 ψ rc uc X0 K1 θm : ℝ} (hB : n77_q19_BG x γ0 ψ rc uc X0 K1 θm)
    (hX : n77_q12_XS x X0 K1) (a : ℝ) {G : ℂ → ℂ} {B M : ℝ} (hB0 : 0 ≤ B) (hM : 0 ≤ M)
    (hG : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ →
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖))
    (δL : ℝ) :
    n77_q19_IBR (fun s ↦ n77_m9_H x (a + 1) s * G s) x γ0 ψ rc δL =
      n77_q10_IV (fun s ↦ n77_m9_H x (a + 1) s * G s) x δL (arg x / 2 - ψ) := by
  have hθc := n77_q19_BG_cos hB
  have hB' := hB
  obtain ⟨hg, -, -, -, -, -, hs3, hK1, -⟩ := hB'
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := id hg
  have hx0 := hX.1
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  set KR := 2 * Real.exp (1 + 63 * π) * n77_m9_cK θm with hKR
  have hKR0 : 0 ≤ KR := by have := n77_m9_cK_pos hθc; positivity
  have hκ : 0 < 2 * M + 2 := by linarith
  have hW : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ →
      DifferentiableAt ℂ (fun s ↦ n77_m9_H x (a + 1) s * G s) s ∧
        (n77_q12_U ψ a rc (2 * M + 2) X0 K1 (Real.sin (2 * ψ - arg x)) ≤ u →
          ‖n77_m9_H x (a + 1) s * G s‖ ≤ KR * B * Real.exp (-u / ‖n62_s_t x‖)) := by
    intro c u hc0 hc1 hu s hs
    obtain ⟨hGd, hGb⟩ := hG c u hc0 hc1 hu s hs
    refine ⟨(n77_q19_Hdiff hB hX a hc0 hc1 hu hs).mul hGd, fun hU ↦ ?_⟩
    obtain ⟨hu0, hu1, hu2, hu3⟩ := n77_q12_U_props (ε := arg x) (a := a) g3 hK1 hs3 g4.le g6
      hκ hU
    have hH := n77_q19_Hfar hB hX a hc0 hc1 hu0 hu1 hu2 hs
    rw [norm_mul]
    calc _ ≤ (KR * Real.exp ((Real.sin (2 * ψ - arg x) * u ^ 2 + (2 * rc + 2 * π * |a|) * u +
          rc ^ 2 + 2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖)) *
          (B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖)) :=
          mul_le_mul hH hGb (norm_nonneg _) (by positivity)
      _ ≤ _ := by
          rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (div_le_div_of_nonneg_right ?_ htn.le)) (mul_nonneg hKR0 hB0)
          unfold n77_q12_Q at hu3
          have hcr1 : c * rc ≤ rc := by
            have := mul_le_mul_of_nonneg_right hc1 g4.le; linarith
          nlinarith
  have h := (n77_q19_transR hx0 g4 hW).2.2
  rw [n77_q19_IBR, n77_q10_IV, n77_q12_eg_psi, ← h]

end MockTheta.N77
