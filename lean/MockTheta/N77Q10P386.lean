module

public import MockTheta.N77Q10Rot
public import MockTheta.N63ELine
import Mathlib.Tactic

/-!
# v280 Lemma P386 (1)(b): the bounds on decoupled V-shaped contours

The V-shaped contour `Γ_{γ_L, γ_R}` is the left half (`r ≤ 0`) of `Γ_{γ_L}` followed by the right
half (`r ≥ 0`) of `Γ_{γ_R}` (`s = r e^{−iγ}`, `γ = arg x/2 + δ`, `α = arg x/2 − δ`).

* `n77_q10_H_of_gen2`: `MockTheta.N77M9Rot.n77_m9_H_of_gen` with separate exponent bounds on the
  two halves;
* `n77_q10_P386_oneb`: Lemma P386 (1)(b).
-/

@[expose] public section

open Complex Set MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N63

/-- **The integrand bound from separate exponent bounds** `φ_L` (left half, `r ≤ 0`) and `φ_R`
(right half, `r > 0`). -/
theorem n77_q10_H_of_gen2 {x : ℂ} {δ a C : ℝ} {φL φR : ℝ → ℝ} (hx0 : x ≠ 0)
    (hγ : 0 < Real.cos (arg x / 2 + δ)) (hC : 0 ≤ C)
    (hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re))
    (hL : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL (arg x / 2) δ ρ a ≤ φL ρ)
    (hR : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER (arg x / 2) δ ρ (1 - a) ≤ φR ρ) (r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C * n77_m9_cK (arg x / 2 + δ) * Real.exp ((if r ≤ 0 then φL else φR)
        (2 * π * ‖x‖ * |r|) / (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set γ := arg x / 2 + δ with hγdef
  have hK := n77_m9_kernel hγ r
  have heg : n62_s_eg x δ = cexp (-(γ * I)) := rfl
  set s : ℂ := (r : ℂ) * cexp (-(γ * I)) with hs
  have hsre : s.re = r * Real.cos γ := (n77_m9_seg_re_im r γ).1
  have hE : ‖cexp (2 * π * a * s)‖ = Real.exp (2 * π * a * (r * Real.cos γ)) := by
    rw [Complex.norm_exp]; congr 1
    rw [show (2 * π * a * s : ℂ) = ((2 * π * a : ℝ) : ℂ) * s by push_cast; ring, re_ofReal_mul,
      hsre]
  have hI : ‖I * cexp (-(π * I * a))‖ = 1 := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_exp]
    simp
  have hsplit := n77_m9_H_split x a δ r
  rw [heg] at hsplit
  rw [heg, hsplit, norm_mul, norm_mul, norm_mul, hI, one_mul, hE]
  set ρ := 2 * π * ‖x‖ * |r| with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hre := n62_s_re_div_t hx0 (n77_m9_Gs x δ r)
  have key : (n77_m9_Gs x δ r / n62_s_t x).re + 2 * π * a * (r * Real.cos γ) -
      2 * π * max (r * Real.cos γ) 0 ≤ (if r ≤ 0 then φL else φR) ρ / (2 * π * ‖x‖) := by
    obtain ⟨hwL, hwR⟩ := n77_m9_w_halves x δ r
    rw [hre]
    rcases le_or_gt r 0 with hr | hr
    · rw [if_pos hr]
      have hG : n77_m9_Gs x δ r = n49_GL (n49_wL ρ (arg x / 2 - δ)) := by
        rw [n77_m9_Gs, if_pos hr]; exact congrArg n49_GL (hwL hr)
      have h1 := hL ρ hρ
      unfold n77_m9_EL n49_psi at h1
      rw [hG, max_eq_right (by nlinarith), mul_zero, sub_zero]
      have hρ' : ρ = 2 * π * ‖x‖ * (-r) := by rw [hρdef, abs_of_nonpos hr]
      have e : 2 * π * a * (r * Real.cos γ) =
          -(2 * π * a * ρ * Real.cos (arg x / 2 + δ)) / (2 * π * ‖x‖) := by
        rw [hρ', ← hγdef]; field_simp; try ring
      rw [e, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [if_neg (not_le.2 hr)]
      have hG : n77_m9_Gs x δ r = n49_GR (n49_wR ρ (arg x / 2 - δ)) := by
        rw [n77_m9_Gs, if_neg (not_le.2 hr)]; exact congrArg n49_GR (hwR hr.le)
      have h1 := hR ρ hρ
      unfold n77_m9_ER n49_psi at h1
      rw [hG, max_eq_left (by have := hγ; positivity)]
      have hρ' : ρ = 2 * π * ‖x‖ * r := by rw [hρdef, abs_of_pos hr]
      have e : 2 * π * a * (r * Real.cos γ) - 2 * π * (r * Real.cos γ) =
          -(2 * π * (1 - a) * ρ * Real.cos (arg x / 2 + δ)) / (2 * π * ‖x‖) := by
        rw [hρ', ← hγdef]; field_simp; try ring
      rw [add_sub_assoc, e, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hK0 := n77_m9_cK_pos hγ
  calc ‖n77_m9_PhiS x δ r‖ * Real.exp (2 * π * a * (r * Real.cos γ)) *
        ‖(1 + cexp (2 * π * s))⁻¹‖
      ≤ (C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re)) *
          Real.exp (2 * π * a * (r * Real.cos γ)) *
          (n77_m9_cK γ * Real.exp (-(2 * π * max (r * Real.cos γ) 0))) := by
        have := hPhi r
        gcongr <;> first | positivity | assumption
    _ = C * n77_m9_cK γ * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re +
          2 * π * a * (r * Real.cos γ) - 2 * π * max (r * Real.cos γ) 0) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr


/-- The left and right exponents at `ρ = |t||r|` give the bound on each half of a contour. -/
lemma n77_q10_halves {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δ : ℝ} (hδ : 0 < δ) (hα : |arg x / 2 - δ| ≤ αm)
    (hγ : |arg x / 2 + δ| ≤ γm) (a r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C0 * n77_m9_cK γm * Real.exp ((if r ≤ 0 then n77_m9_EL (arg x / 2) δ (‖n62_s_t x‖ * |r|) a
        else n77_m9_ER (arg x / 2) δ (‖n62_s_t x‖ * |r|) (1 - a)) / ‖n62_s_t x‖) := by
  obtain ⟨h84p, h84, h83p, h83, -, -⟩ := hP
  have hpi := Real.pi_pos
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
  have hb := n77_q10_H_of_gen2 (φL := fun ρ ↦ n77_m9_EL (arg x / 2) δ ρ a)
    (φR := fun ρ ↦ n77_m9_ER (arg x / 2) δ ρ (1 - a)) hx0 hcos hC0.le hPhi
    (fun ρ _ ↦ le_rfl) (fun ρ _ ↦ le_rfl) r
  have hK : n77_m9_cK (arg x / 2 + δ) ≤ n77_m9_cK γm := by
    refine n77_m9_cK_le (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83⟩) ?_
    rw [← Real.cos_abs (arg x / 2 + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hγ
  rw [n62_s_norm_t]
  refine hb.trans ?_
  have := n77_m9_cK_pos hcos
  split_ifs <;> gcongr

/-- The segments `[0, ω_j]`, `ω_j = w + t(j − ½)`, `1 ≤ j ≤ N`, `N|t| ≤ c₁`, for `w = its` on
the line `Γ_γ`, stay at distance `≥ π cos α_max − c₁` from `iπ(2ℤ + 1)`. -/
lemma n77_q10_seg_dist {αm : ℝ} (hαm : αm < π / 2) {x : ℂ} {δ : ℝ}
    (hα : |arg x / 2 - δ| ≤ αm) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁) (r : ℝ) {j : ℕ}
    (hj : j < N) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (m : ℤ) :
    π * Real.cos αm - c₁ ≤ ‖(σ : ℂ) * (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
      n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hwL, hwR⟩ := n77_m9_w_halves x δ r
  obtain ⟨ρ', hw⟩ : ∃ ρ' : ℝ, I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) =
      (ρ' : ℂ) * cexp ((arg x / 2 - δ : ℝ) * I) := by
    rcases le_total r 0 with hr | hr
    · exact ⟨-(2 * π * ‖x‖ * |r|), by rw [hwL hr, n49_wL]; push_cast; ring⟩
    · exact ⟨2 * π * ‖x‖ * |r|, by rw [hwR hr, n49_wR]⟩
  have hz : ‖(σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))‖ ≤ c₁ := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hσ.1,
      show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_of_nonneg (by positivity)]
    have hjN : (j : ℝ) + 1 / 2 ≤ N := by
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      linarith
    have h0 := norm_nonneg (n62_s_t x)
    have h1 : ‖n62_s_t x‖ * ((j : ℝ) + 1 / 2) ≤ c₁ := by nlinarith
    nlinarith [hσ.2, mul_nonneg h0 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1 / 2)]
  have hd := n43_dist_line (α := arg x / 2 - δ) (ρ := σ * ρ') m
    ((σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2)))
  have hc : Real.cos αm ≤ |Real.cos (arg x / 2 - δ)| :=
    (n77_m9_cos_ge hα (by linarith)).trans (le_abs_self _)
  rw [hw, show (σ : ℂ) * ((ρ' : ℂ) * cexp ((arg x / 2 - δ : ℝ) * I) +
    n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) = ((σ * ρ' : ℝ) : ℂ) * cexp ((arg x / 2 - δ : ℝ) * I) +
    (σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) by push_cast; ring]
  nlinarith

/-- **v280 Lemma P386 (1)(b)**: for `0 < α_max, γ_max < 90°` and `0 < ε_max < 180°` there are
`C_U, x₀ > 0` such that for `0 < |x| ≤ x₀` (`|t| = 2π|x|`), `|arg x| ≤ ε_max`, every V-shaped
contour `Γ_{γ_L, γ_R}` with `|α_{L,R}| ≤ α_max`, `|γ_{L,R}| ≤ γ_max`, `α < γ` on both halves, and
every real `a`: `|H_a(s)| ≤ C_U e^{ψ⁻(|w|)/|t|}` on the left ray, `≤ C_U e^{ψ⁺(|w|)/|t|}` on the
right ray, with `(c₊, c₋) = (1 − a, a)`, and the same for `H̃_a` with `(c₊, c₋) = (−a, 1 + a)`;
moreover every segment `[0, ω_j]`, `ω_j = w + t(j − ½)`, `1 ≤ j ≤ N`, `N|t| ≤ c₁`, stays at
distance `≥ π cos α_max − c₁` from `iπ(2ℤ + 1)`.
Scope: `ψ^∓` are `n77_m9_EL`, `n77_m9_ER` (v15 Proposition 1's exponent, equal to the text's
`ψ^∓`) at `ρ = |w| = |t||r|`, the rays `s = r e^{−iγ}` (`r ≤ 0` resp. `r ≥ 0`) with
`γ = arg x/2 + δ`, `δ > 0`; the segment is `σω_j`, `σ ∈ [0, 1]`, for `w` on either ray.
[formalises: v280 Lemma P386 (1b)] -/
theorem n77_q10_P386_oneb {αm γm εm : ℝ} (hP : n77_q10_Par αm γm εm) :
    ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
      ∀ δL δR : ℝ, 0 < δL → |arg x / 2 - δL| ≤ αm → |arg x / 2 + δL| ≤ γm →
      0 < δR → |arg x / 2 - δR| ≤ αm → |arg x / 2 + δR| ≤ γm → ∀ a : ℝ,
      (∀ r : ℝ, r ≤ 0 → ‖n77_m9_H x a (r * n62_s_eg x δL)‖ ≤
        C * Real.exp (n77_m9_EL (arg x / 2) δL (‖n62_s_t x‖ * |r|) a / ‖n62_s_t x‖)) ∧
      (∀ r : ℝ, 0 < r → ‖n77_m9_H x a (r * n62_s_eg x δR)‖ ≤
        C * Real.exp (n77_m9_ER (arg x / 2) δR (‖n62_s_t x‖ * |r|) (1 - a) / ‖n62_s_t x‖)) ∧
      (∀ r : ℝ, r ≤ 0 → ‖n77_m9_Ht x a (r * n62_s_eg x δL)‖ ≤
        C * Real.exp (n77_m9_EL (arg x / 2) δL (‖n62_s_t x‖ * |r|) (1 + a) / ‖n62_s_t x‖)) ∧
      (∀ r : ℝ, 0 < r → ‖n77_m9_Ht x a (r * n62_s_eg x δR)‖ ≤
        C * Real.exp (n77_m9_ER (arg x / 2) δR (‖n62_s_t x‖ * |r|) (-a) / ‖n62_s_t x‖)) ∧
      (∀ (N : ℕ) (c₁ : ℝ), N * ‖n62_s_t x‖ ≤ c₁ → ∀ δ ∈ ({δL, δR} : Set ℝ), ∀ r : ℝ,
        ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ,
        π * Real.cos αm - c₁ ≤ ‖(σ : ℂ) * (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
          n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex hP
  have hpi := Real.pi_pos
  have hK := n77_m9_cK_pos (γ := γm) (Real.cos_pos_of_mem_Ioo ⟨by linarith [hP.2.2.1],
    hP.2.2.2.1⟩)
  refine ⟨C0 * n77_m9_cK γm, x0, by positivity, hx0,
    fun x hx hxs hε δL δR hL1 hL2 hL3 hR1 hR2 hR3 a ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_,
      fun r hr ↦ ?_, fun r hr ↦ ?_, fun N c₁ hN δ hδ r j hj σ hσ m ↦ ?_⟩⟩
  · have := n77_q10_halves hP hC0 hΦ hx hxs hε hL1 hL2 hL3 a r
    rwa [if_pos hr] at this
  · have := n77_q10_halves hP hC0 hΦ hx hxs hε hR1 hR2 hR3 a r
    rwa [if_neg (not_le.2 hr)] at this
  · have := n77_q10_halves hP hC0 hΦ hx hxs hε hL1 hL2 hL3 (a + 1) r
    rw [if_pos hr] at this
    rw [n77_m9_Ht_eq, add_comm 1 a]; exact this
  · have := n77_q10_halves hP hC0 hΦ hx hxs hε hR1 hR2 hR3 (a + 1) r
    rw [if_neg (not_le.2 hr), show 1 - (a + 1) = -a by ring] at this
    rwa [n77_m9_Ht_eq]
  · rcases hδ with rfl | rfl
    · exact n77_q10_seg_dist hP.2.1 hL2 hN r hj hσ m
    · exact n77_q10_seg_dist hP.2.1 hR2 hN r hj hσ m

/-- The integral over the V-shaped contour `Γ_{γ_L, γ_R}` (left half of `Γ_{γ_L}`, right half
of `Γ_{γ_R}`): `∫₀^∞ G(re^{−iγ_R})e^{−iγ_R} dr + ∫₀^∞ G(−re^{−iγ_L})e^{−iγ_L} dr`. -/
def n77_q10_IV (G : ℂ → ℂ) (x : ℂ) (δL δR : ℝ) : ℂ :=
  (∫ r in Ioi (0 : ℝ), G (r * n62_s_eg x δR) * n62_s_eg x δR) -
    ∫ r in Ioi (0 : ℝ), G (r * (-n62_s_eg x δL)) * (-n62_s_eg x δL)

lemma n77_q10_IV_hom {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (a : ℝ) :
    n77_q10_IV (n77_m9_H x a) x δL δR =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ := by
  obtain ⟨-, eR⟩ := n77_q10_rotate_half_any hP hC0 hΦ hx0 hxs hε hR1 h1 hR2 h2 hR3 h3 a 1
    (Or.inl rfl)
  obtain ⟨-, eL⟩ := n77_q10_rotate_half_any hP hC0 hΦ hx0 hxs hε hL1 h1 hL2 h2 hL3 h3 a (-1)
    (Or.inr rfl)
  obtain ⟨i1, -⟩ := n77_q10_rotate_half_any hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a 1
    (Or.inl rfl)
  obtain ⟨i2, -⟩ := n77_q10_rotate_half_any hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a (-1)
    (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at eR eL i1 i2
  have Lδ := n63_e_line_integrable i1 i2
  have sδ := integral_line_eq_rays Lδ
  simp only [zero_add] at sδ eR eL
  rw [sδ, n77_q10_IV, eR, eL]

/-- **v280 Lemma P386 (1)(a), the homotopy**: for `0 < α_max, γ_max < 90°`, `0 < ε_max < 180°`
there is `x₀ > 0` such that for `0 < |x| ≤ x₀`, `|arg x| ≤ ε_max`, every V-shaped contour
`Γ_{γ_L, γ_R}` and every straight contour `Γ_γ` with `|α| ≤ α_max`, `|γ| ≤ γ_max`, `α < γ`
(on both halves), `∫_{Γ_{γ_L, γ_R}} H_a = ∫_{Γ_γ} H_a` and `∫_{Γ_{γ_L, γ_R}} H̃_a = ∫_{Γ_γ} H̃_a`
for every real `a`.
Scope: the V-integral is `n77_q10_IV` (two half-ray integrals); `x₀` is that of Lemma P377 (2);
the shift identity of (1)(a) on V-shaped contours and the `ψ₀*` integrands are not covered.
[formalises: v280 Lemma P386 (1a, the homotopy)] -/
theorem n77_q10_P386_onea_hom {αm γm εm : ℝ} (hP : n77_q10_Par αm γm εm) :
    ∃ x0 : ℝ, 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
      ∀ δL δR δ : ℝ, 0 < δL → |arg x / 2 - δL| ≤ αm → |arg x / 2 + δL| ≤ γm →
      0 < δR → |arg x / 2 - δR| ≤ αm → |arg x / 2 + δR| ≤ γm →
      0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm → ∀ a : ℝ,
      n77_q10_IV (n77_m9_H x a) x δL δR =
        ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ ∧
      n77_q10_IV (n77_m9_Ht x a) x δL δR =
        ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) * n62_s_eg x δ := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex hP
  refine ⟨x0, hx0, fun x hx hxs hε δL δR δ hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a ↦
    ⟨n77_q10_IV_hom hP hC0 hΦ hx hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a, ?_⟩⟩
  have e : n77_m9_Ht x a = n77_m9_H x (a + 1) := funext fun s ↦ n77_m9_Ht_eq x a s
  rw [e]
  exact n77_q10_IV_hom hP hC0 hΦ hx hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 (a + 1)

end MockTheta.N77
