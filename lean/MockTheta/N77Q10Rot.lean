module

public import MockTheta.N77M9Holo
import Mathlib.Tactic

/-!
# Turning admissible contours with general constants (for v280 Lemmas P386, P387)

Copies of `MockTheta.N77M9Rot` / `MockTheta.N77M9Holo` with the bounds `|α| ≤ 84°`, `|γ| ≤ 83°`,
`|ε| ≤ 150°` replaced by general `α_max, γ_max < 90°`, `ε_max < 180°` (`n77_q10_Par`):

* `n77_q10_hd`: half degrees; `n77_q10_PhiProp`: v276 Lemma P377 (2) with these constants;
* `n77_q10_H_gauss`: the Gaussian bound on admissible contours;
* `n77_q10_rotate`, `n77_q10_rotate_any`: all admissible contours give the same integral of `H_a`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39
  MockTheta.N49 MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- `k` half degrees, `kπ/360`. -/
def n77_q10_hd (k : ℤ) : ℝ := k * π / 360

lemma n77_q10_hd_le {u v : ℤ} (h : u ≤ v) : n77_q10_hd u ≤ n77_q10_hd v := by
  unfold n77_q10_hd
  have : (u : ℝ) ≤ v := by exact_mod_cast h
  have := Real.pi_pos
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

lemma n77_q10_hd_lt {u v : ℤ} (h : u < v) : n77_q10_hd u < n77_q10_hd v := by
  unfold n77_q10_hd
  have : (u : ℝ) < v := by exact_mod_cast h
  have := Real.pi_pos
  apply div_lt_div_of_pos_right _ (by norm_num); nlinarith

lemma n77_q10_hd_add (u v : ℤ) : n77_q10_hd (u + v) = n77_q10_hd u + n77_q10_hd v := by
  unfold n77_q10_hd; push_cast; ring

lemma n77_q10_hd_sub (u v : ℤ) : n77_q10_hd (u - v) = n77_q10_hd u - n77_q10_hd v := by
  unfold n77_q10_hd; push_cast; ring

lemma n77_q10_hd_neg (u : ℤ) : n77_q10_hd (-u) = -n77_q10_hd u := by
  unfold n77_q10_hd; push_cast; ring

lemma n77_q10_hd_zero : n77_q10_hd 0 = 0 := by simp [n77_q10_hd]

lemma n77_q10_hd_360 : n77_q10_hd 360 = π := by unfold n77_q10_hd; push_cast; ring

lemma n77_q10_hd_180 : n77_q10_hd 180 = π / 2 := by unfold n77_q10_hd; push_cast; ring

lemma n77_q10_hd_deg (k : ℤ) : n77_q10_hd (2 * k) = n77_m9_deg k := by
  unfold n77_q10_hd n77_m9_deg; push_cast; ring

/-- The constants: `0 < α_max, γ_max < π/2`, `0 < ε_max < π`. -/
def n77_q10_Par (αm γm εm : ℝ) : Prop :=
  0 < αm ∧ αm < π / 2 ∧ 0 < γm ∧ γm < π / 2 ∧ 0 < εm ∧ εm < π

/-- v276 Lemma P377 (2) with the constants `α_max, γ_max, ε_max`. -/
def n77_q10_PhiProp (αm γm εm C0 x0 : ℝ) : Prop :=
  ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
    ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm →
      ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C0 * Real.exp ((cexp (-((arg x - π / 2 : ℝ) : ℂ) * I) *
        n77_m9_Gs x δ r).re / ‖n62_s_t x‖)

lemma n77_q10_PhiProp_ex {αm γm εm : ℝ} (hP : n77_q10_Par αm γm εm) :
    ∃ C0 x0 : ℝ, 0 < C0 ∧ 0 < x0 ∧ n77_q10_PhiProp αm γm εm C0 x0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hP
  exact n77_m9_lemP377_two h1 h2 h3 h4 h5 h6

/-- **The Gaussian bound on any admissible contour** with `|α| ≤ 84°`, `|γ| ≤ 83°`,
`|ε| ≤ 150°`: `|H_a(r e^{−iγ})| ≤ C_Φ c_K(83°)·e^{A/(π|x|)}·e^{−π|x| sin 2δ·r² + 2πc_max|r|}`. -/
theorem n77_q10_H_gauss {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ : ℝ} (hδ : 0 < δ)
    (hα : |arg x / 2 - δ| ≤ αm) (hγ : |arg x / 2 + δ| ≤ γm) (a r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) *
        Real.exp (-(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r|) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨h84p, h84, h83p, h83, -, -⟩ := hP
  have hadm : n49_adm (arg x / 2) δ := by
    refine ⟨hδ, ?_⟩
    have a1 := abs_le.1 hα; have a2 := abs_le.1 hγ
    rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hcos : 0 < Real.cos (arg x / 2 + δ) := (n49_cos_pos hadm).2
  have hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤
      C0 * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re) := fun r ↦ by
    have := hΦ x hx0 hxs hε δ hδ hα hγ r
    rw [n62_s_re_div_t hx0, show 2 * (arg x / 2) = arg x by ring]
    rwa [n62_s_norm_t] at this
  set φ : ℝ → ℝ := fun ρ ↦ 2 * n77_m9_Ac αm - ρ ^ 2 / 2 * Real.sin (2 * δ) +
    2 * π * n77_m9_cm a * ρ with hφ
  have hb := n77_m9_H_of_gen (φ := φ) hx0 hcos hC0.le hPhi
    (fun ρ hρ ↦ (n77_m9_EL_gauss hadm hρ h84p h84 hα a).trans (by
      simp only [hφ]; have := le_max_left |a| |1 - a|; unfold n77_m9_cm
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * π * ρ)
      linarith))
    (fun ρ hρ ↦ (n77_m9_ER_gauss hadm hρ h84p h84 hα (1 - a)).trans (by
      simp only [hφ]; have := le_max_right |a| |1 - a|; unfold n77_m9_cm
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * π * ρ)
      linarith)) r
  refine hb.trans ?_
  have hK : n77_m9_cK (arg x / 2 + δ) ≤ n77_m9_cK γm := by
    refine n77_m9_cK_le (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83⟩) ?_
    rw [← Real.cos_abs (arg x / 2 + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hγ
  have e : φ (2 * π * ‖x‖ * |r|) / (2 * π * ‖x‖) =
      n77_m9_Ac αm / (π * ‖x‖) +
        (-(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r|) := by
    have h2 : (2 * π * ‖x‖ * |r|) ^ 2 = (2 * π * ‖x‖) ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
    simp only [hφ, h2]
    field_simp
    ring
  rw [e, Real.exp_add, ← mul_assoc]
  have := n77_m9_cK_pos hcos
  gcongr

/-- **Turning the contour**: for `x ≠ 0`, `|x| ≤ x₀`, `|ε| ≤ 150°` and admissible
`δ₁ ≤ δ₂ ≤ δ₁ + 80°` with `|α_i| ≤ 84°`, `|γ_i| ≤ 83°`, the integrals of `H_a` over `Γ_{γ₁}` and
`Γ_{γ₂}` converge absolutely and agree. -/
theorem n77_q10_rotate {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) (hΔ : δ₂ - δ₁ ≤ n77_m9_deg 80)
    (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) :
    Integrable (fun r : ℝ ↦ n77_m9_H x a (r * n62_s_eg x δ₁) * n62_s_eg x δ₁) ∧
    Integrable (fun r : ℝ ↦ n77_m9_H x a (r * n62_s_eg x δ₂) * n62_s_eg x δ₂) ∧
    ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₁) * n62_s_eg x δ₁ =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₂) * n62_s_eg x δ₂ := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨h84p, h84, h83p, h83, -, h150⟩ := id hP
  have h80 : n77_m9_deg 80 < π / 2 := by
    have := n77_m9_deg_lt (show (80 : ℤ) < 90 by norm_num); rwa [n77_m9_deg_90] at this
  have h167 : γm + αm < π := by linarith
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hc80 : 0 < Real.cos (n77_m9_deg 80) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(n77_m9_deg_pos (show (0 : ℤ) < 80 by norm_num) (by norm_num)).1], h80⟩
  -- every intermediate `δ` is admissible and obeys the bounds
  have hmid : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
      |arg x / 2 - δ| ≤ αm ∧ |arg x / 2 + δ| ≤ γm ∧
      min (Real.sin (2 * δ₁)) (Real.sin (2 * δ₂)) ≤ Real.sin (2 * δ) := by
    intro δ hd1 hd2
    have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
    have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
    refine ⟨by linarith, ?_, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    · rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · exact n77_m9_sin_ge_min (by linarith) (by linarith) (by linarith) (by linarith)
  set smin := min (Real.sin (2 * δ₁)) (Real.sin (2 * δ₂))
  have hsmin : 0 < smin := by
    have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
    have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
    exact lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  set q := π * ‖x‖ * smin
  have hq : 0 < q := by positivity
  set L := 2 * π * n77_m9_cm a
  set K := C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) *
    Real.exp ((L + 1) ^ 2 / (4 * q))
  have hK83 := n77_m9_cK_pos (γ := γm) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83⟩)
  -- the bound on an intermediate ray
  have hray : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → ∀ r : ℝ,
      ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤ K * Real.exp (-|r|) := by
    intro δ hd1 hd2 r
    obtain ⟨hδ, -, hα, hγ, hs⟩ := hmid δ hd1 hd2
    refine (n77_q10_H_gauss hP hC0 hΦ hx0 hxs hε hδ hα hγ a r).trans ?_
    have h1 : -(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r| ≤
        -q * r ^ 2 + L * |r| := by
      have : q ≤ π * ‖x‖ * Real.sin (2 * δ) := by
        have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ π * ‖x‖); linarith
      nlinarith [sq_nonneg r]
    have h2 := n77_m9_gauss_lin (L := L) (r := r) hq
    have h3 := Real.exp_le_exp.2 (h1.trans h2)
    rw [sub_eq_add_neg, Real.exp_add (_ / _)] at h3
    calc _ ≤ C0 * n77_m9_cK γm *
          Real.exp (n77_m9_Ac αm / (π * ‖x‖)) *
          (Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hdiff : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ a' : ℝ, 0 ≤ a' → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ (n77_m9_H x a)
        (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂)) ∧
      ‖n77_m9_H x a (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂))‖ ≤
        K * Real.exp (-(Real.cos (n77_m9_deg 80) * (a' + c))) := by
    intro ε hε a' ha c hc
    obtain ⟨γ', ρ', hg1, hg2, hρ', he⟩ := n77_m9_sector_pt (γ₁ := arg x / 2 + δ₁)
      (γ₂ := arg x / 2 + δ₂) (by linarith) (by linarith) ha hc
    set δ := γ' - arg x / 2
    have hd1 : δ₁ ≤ δ := by simp only [δ]; linarith
    have hd2 : δ ≤ δ₂ := by simp only [δ]; linarith
    obtain ⟨hδ, hδ', -, -, -⟩ := hmid δ hd1 hd2
    have hpt : (0 : ℂ) + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂) =
        ((ε * ρ' : ℝ) : ℂ) * n62_s_eg x δ := by
      rw [n77_m9_eg_eq, n77_m9_eg_eq, n77_m9_eg_eq,
        show arg x / 2 + δ = γ' by simp only [δ]; ring]
      have := congrArg (fun w ↦ (ε : ℂ) * w) he
      push_cast at this ⊢
      linear_combination this
    rw [hpt]
    refine ⟨n77_m9_H_diffAt hslit hδ hδ' a _, (hray δ hd1 hd2 _).trans ?_⟩
    have hK0 : 0 ≤ K := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
    have hcos : (a' + c) * Real.cos (n77_m9_deg 80) ≤ (a' + c) *
        Real.cos (arg x / 2 + δ₂ - (arg x / 2 + δ₁)) := by
      refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith) (by linarith)) (by linarith)
    rcases hε with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
  have rot : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        (ε * n62_s_eg x δ₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
          (ε * n62_s_eg x δ₂) := fun ε hε ↦
    ray_rotate_of_sector_bound_exp (fun a' ha c hc ↦ (hdiff ε hε a' ha c hc).1) hc80
      (C := K) (R₀ := 0) fun a' c ha hc _ ↦ (hdiff ε hε a' ha c hc).2
  obtain ⟨iδ1, iθ1, e1⟩ := rot 1 (Or.inl rfl)
  obtain ⟨iδ2, iθ2, e2⟩ := rot (-1) (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at iδ1 iθ1 e1 iδ2 iθ2 e2
  have Lδ := n63_e_line_integrable iδ1 iδ2
  have Lθ := n63_e_line_integrable iθ1 iθ2
  have sδ := integral_line_eq_rays Lδ
  have sθ := integral_line_eq_rays Lθ
  simp only [zero_add] at Lδ Lθ sδ sθ e1 e2
  refine ⟨Lδ, Lθ, ?_⟩
  rw [sδ, sθ, e1, e2]

/-- **Turning each half of the contour** separately (the rays `ε = ±1`), as in
`n77_q10_rotate`. -/
theorem n77_q10_rotate_half {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) (hΔ : δ₂ - δ₁ ≤ n77_m9_deg 80)
    (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) :
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        (ε * n62_s_eg x δ₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
          (ε * n62_s_eg x δ₂) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨h84p, h84, h83p, h83, -, h150⟩ := id hP
  have h80 : n77_m9_deg 80 < π / 2 := by
    have := n77_m9_deg_lt (show (80 : ℤ) < 90 by norm_num); rwa [n77_m9_deg_90] at this
  have h167 : γm + αm < π := by linarith
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hc80 : 0 < Real.cos (n77_m9_deg 80) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(n77_m9_deg_pos (show (0 : ℤ) < 80 by norm_num) (by norm_num)).1], h80⟩
  -- every intermediate `δ` is admissible and obeys the bounds
  have hmid : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
      |arg x / 2 - δ| ≤ αm ∧ |arg x / 2 + δ| ≤ γm ∧
      min (Real.sin (2 * δ₁)) (Real.sin (2 * δ₂)) ≤ Real.sin (2 * δ) := by
    intro δ hd1 hd2
    have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
    have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
    refine ⟨by linarith, ?_, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    · rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    · exact n77_m9_sin_ge_min (by linarith) (by linarith) (by linarith) (by linarith)
  set smin := min (Real.sin (2 * δ₁)) (Real.sin (2 * δ₂))
  have hsmin : 0 < smin := by
    have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
    have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
    exact lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  set q := π * ‖x‖ * smin
  have hq : 0 < q := by positivity
  set L := 2 * π * n77_m9_cm a
  set K := C0 * n77_m9_cK γm * Real.exp (n77_m9_Ac αm / (π * ‖x‖)) *
    Real.exp ((L + 1) ^ 2 / (4 * q))
  have hK83 := n77_m9_cK_pos (γ := γm) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83⟩)
  -- the bound on an intermediate ray
  have hray : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → ∀ r : ℝ,
      ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤ K * Real.exp (-|r|) := by
    intro δ hd1 hd2 r
    obtain ⟨hδ, -, hα, hγ, hs⟩ := hmid δ hd1 hd2
    refine (n77_q10_H_gauss hP hC0 hΦ hx0 hxs hε hδ hα hγ a r).trans ?_
    have h1 : -(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r| ≤
        -q * r ^ 2 + L * |r| := by
      have : q ≤ π * ‖x‖ * Real.sin (2 * δ) := by
        have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ π * ‖x‖); linarith
      nlinarith [sq_nonneg r]
    have h2 := n77_m9_gauss_lin (L := L) (r := r) hq
    have h3 := Real.exp_le_exp.2 (h1.trans h2)
    rw [sub_eq_add_neg, Real.exp_add (_ / _)] at h3
    calc _ ≤ C0 * n77_m9_cK γm *
          Real.exp (n77_m9_Ac αm / (π * ‖x‖)) *
          (Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hdiff : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ a' : ℝ, 0 ≤ a' → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ (n77_m9_H x a)
        (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂)) ∧
      ‖n77_m9_H x a (0 + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂))‖ ≤
        K * Real.exp (-(Real.cos (n77_m9_deg 80) * (a' + c))) := by
    intro ε hε a' ha c hc
    obtain ⟨γ', ρ', hg1, hg2, hρ', he⟩ := n77_m9_sector_pt (γ₁ := arg x / 2 + δ₁)
      (γ₂ := arg x / 2 + δ₂) (by linarith) (by linarith) ha hc
    set δ := γ' - arg x / 2
    have hd1 : δ₁ ≤ δ := by simp only [δ]; linarith
    have hd2 : δ ≤ δ₂ := by simp only [δ]; linarith
    obtain ⟨hδ, hδ', -, -, -⟩ := hmid δ hd1 hd2
    have hpt : (0 : ℂ) + a' * (ε * n62_s_eg x δ₁) + c * (ε * n62_s_eg x δ₂) =
        ((ε * ρ' : ℝ) : ℂ) * n62_s_eg x δ := by
      rw [n77_m9_eg_eq, n77_m9_eg_eq, n77_m9_eg_eq,
        show arg x / 2 + δ = γ' by simp only [δ]; ring]
      have := congrArg (fun w ↦ (ε : ℂ) * w) he
      push_cast at this ⊢
      linear_combination this
    rw [hpt]
    refine ⟨n77_m9_H_diffAt hslit hδ hδ' a _, (hray δ hd1 hd2 _).trans ?_⟩
    have hK0 : 0 ≤ K := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
    have hcos : (a' + c) * Real.cos (n77_m9_deg 80) ≤ (a' + c) *
        Real.cos (arg x / 2 + δ₂ - (arg x / 2 + δ₁)) := by
      refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith) (by linarith)) (by linarith)
    rcases hε with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [neg_one_mul, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
  have rot : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        (ε * n62_s_eg x δ₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
          (ε * n62_s_eg x δ₂) := fun ε hε ↦
    ray_rotate_of_sector_bound_exp (fun a' ha c hc ↦ (hdiff ε hε a' ha c hc).1) hc80
      (C := K) (R₀ := 0) fun a' c ha hc _ ↦ (hdiff ε hε a' ha c hc).2
  exact rot

/-- **Turning each half**, any two admissible contours. -/
theorem n77_q10_rotate_half_any {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm)
    (hC0 : 0 < C0) (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h2 : 0 < δ₂)
    (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) (ε : ℝ)
    (hε1 : ε = 1 ∨ ε = -1) :
    IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        (ε * n62_s_eg x δ₂) := by
  have key : ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ ≤ d₂ → |arg x / 2 - d₁| ≤ αm →
      |arg x / 2 - d₂| ≤ αm → |arg x / 2 + d₁| ≤ γm → |arg x / 2 + d₂| ≤ γm →
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x d₁)) *
        (ε * n62_s_eg x d₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x d₂)) *
        (ε * n62_s_eg x d₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x d₁)) * (ε * n62_s_eg x d₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x d₂)) *
          (ε * n62_s_eg x d₂) := by
    intro d₁ d₂ hd1 h12 a1 a2 b1 b2
    have A1 := abs_le.1 a1; have A2 := abs_le.1 a2
    have B1 := abs_le.1 b1; have B2 := abs_le.1 b2
    have h80 : γm + γm ≤ 3 * n77_m9_deg 80 := by
      have := hP.2.2.2.1; unfold n77_m9_deg; have := Real.pi_pos; push_cast; nlinarith
    set e := (d₂ - d₁) / 3
    have he : e ≤ n77_m9_deg 80 := by simp only [e]; linarith
    have he0 : 0 ≤ e := by simp only [e]; linarith
    have mid : ∀ d : ℝ, d₁ ≤ d → d ≤ d₂ → 0 < d ∧ |arg x / 2 - d| ≤ αm ∧
        |arg x / 2 + d| ≤ γm := fun d h h' ↦
      ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨m1, m1a, m1b⟩ := mid (d₁ + e) (by linarith) (by simp only [e]; linarith)
    obtain ⟨m2, m2a, m2b⟩ := mid (d₁ + 2 * e) (by linarith) (by simp only [e]; linarith)
    obtain ⟨i1, -, s1⟩ := n77_q10_rotate_half hP hC0 hΦ hx0 hxs hε hd1
      (by linarith : d₁ ≤ d₁ + e) (by linarith) a1 m1a b1 m1b a ε hε1
    obtain ⟨-, -, s2⟩ := n77_q10_rotate_half hP hC0 hΦ hx0 hxs hε m1
      (by linarith : d₁ + e ≤ d₁ + 2 * e) (by linarith) m1a m2a m1b m2b a ε hε1
    obtain ⟨-, i3, s3⟩ := n77_q10_rotate_half hP hC0 hΦ hx0 hxs hε m2
      (by simp only [e]; linarith : d₁ + 2 * e ≤ d₂) (by simp only [e]; linarith) m2a a2 m2b b2
      a ε hε1
    exact ⟨i1, i3, by rw [s1, s2, s3]⟩
  rcases le_total δ₁ δ₂ with h | h
  · obtain ⟨i1, -, s⟩ := key δ₁ δ₂ h1 h hα1 hα2 hγ1 hγ2
    exact ⟨i1, s⟩
  · obtain ⟨-, i1, s⟩ := key δ₂ δ₁ h2 h hα2 hα1 hγ2 hγ1
    exact ⟨i1, s.symm⟩

/-- **Turning the contour**, any two admissible contours with `|α_i| ≤ α_max`, `|γ_i| ≤ γ_max`. -/
theorem n77_q10_rotate_any {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h2 : 0 < δ₂)
    (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) :
    ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₁) * n62_s_eg x δ₁ =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₂) * n62_s_eg x δ₂ := by
  have key : ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ ≤ d₂ → |arg x / 2 - d₁| ≤ αm →
      |arg x / 2 - d₂| ≤ αm → |arg x / 2 + d₁| ≤ γm →
      |arg x / 2 + d₂| ≤ γm →
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x d₁) * n62_s_eg x d₁ =
        ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x d₂) * n62_s_eg x d₂ := by
    intro d₁ d₂ hd1 h12 a1 a2 b1 b2
    have A1 := abs_le.1 a1; have A2 := abs_le.1 a2
    have B1 := abs_le.1 b1; have B2 := abs_le.1 b2
    have h80 : γm + γm ≤ 3 * n77_m9_deg 80 := by
      have := hP.2.2.2.1; unfold n77_m9_deg; have := Real.pi_pos; push_cast; nlinarith
    set e := (d₂ - d₁) / 3
    have he : e ≤ n77_m9_deg 80 := by simp only [e]; linarith
    have he0 : 0 ≤ e := by simp only [e]; linarith
    have mid : ∀ d : ℝ, d₁ ≤ d → d ≤ d₂ → 0 < d ∧ |arg x / 2 - d| ≤ αm ∧
        |arg x / 2 + d| ≤ γm := fun d h h' ↦
      ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨m1, m1a, m1b⟩ := mid (d₁ + e) (by linarith) (by simp only [e]; linarith)
    obtain ⟨m2, m2a, m2b⟩ := mid (d₁ + 2 * e) (by linarith) (by simp only [e]; linarith)
    have s1 := (n77_q10_rotate hP hC0 hΦ hx0 hxs hε hd1 (by linarith : d₁ ≤ d₁ + e)
      (by linarith) a1 m1a b1 m1b a).2.2
    have s2 := (n77_q10_rotate hP hC0 hΦ hx0 hxs hε m1 (by linarith : d₁ + e ≤ d₁ + 2 * e)
      (by linarith) m1a m2a m1b m2b a).2.2
    have s3 := (n77_q10_rotate hP hC0 hΦ hx0 hxs hε m2 (by simp only [e]; linarith :
      d₁ + 2 * e ≤ d₂) (by simp only [e]; linarith) m2a a2 m2b b2 a).2.2
    rw [s1, s2, s3]
  rcases le_total δ₁ δ₂ with h | h
  · exact key δ₁ δ₂ h1 h hα1 hα2 hγ1 hγ2
  · exact (key δ₂ δ₁ h2 h hα2 hα1 hγ2 hγ1).symm

end MockTheta.N77
