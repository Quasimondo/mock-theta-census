module

public import MockTheta.N77M9Gauss
public import MockTheta.N77M9PatchG
public import MockTheta.N39Adm
public import MockTheta.N39Phi
public import MockTheta.N63ELine
public import QSeries.Analytic.RaySectorExp
public import QSeries.Analytic.LineStrip
import Mathlib.Tactic

/-!
# Turning the contour `Γ_γ` (v276 Lemma P377 (3): independence of the block)

For fixed `x ≠ 0` with `|x| ≤ x₀` (Lemma P377 (2)) and `|ε| ≤ 150°`, any two admissible contours
`Γ_{γ₁}`, `Γ_{γ₂}` with `|α_i| ≤ 84°`, `|γ_i| ≤ 83°` and `0 ≤ γ₂ − γ₁ ≤ 80°` give the same
integral of `H_a` (`n77_m9_rotate`). On every intermediate contour the exponent of `|H_a|` is
`≤ 2A − (ρ²/2)sin 2δ + 2π max(|a|, |1 − a|)ρ` (`MockTheta.N77M9Gauss`), so `H_a` decays like a
Gaussian on the sector between the two rays, and the rays can be turned
(`QSeries.Analytic.ray_rotate_of_sector_bound_exp`).

* `n77_m9_good_slit`: `n29_good x (r e^{−iδ})` on the cut plane for admissible `δ`;
* `n77_m9_H_diffAt`: `H_a` is holomorphic in `s` on admissible rays;
* `n77_m9_H_of_gen`: the integrand bound from a general bound on the exponents;
* `n77_m9_H_gauss`: the Gaussian bound on any admissible contour;
* `n77_m9_sector_pt`: a point of the sector between two rays lies on an intermediate ray.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39
  MockTheta.N49 MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- `n29_good` on the lines `e^{−iδ}ℝ` for `x` in the cut plane and admissible `δ`. -/
lemma n77_m9_good_slit {x : ℂ} (hx : x ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (r : ℝ) : n29_good x (r * cexp (-(δ * I))) := by
  refine n39_good_of_ht hx hδ hδ' ?_
  obtain ⟨hA, hB⟩ := n33_m_ht_pos (n33_b_ne hx) hδ hδ'
  have e0 : n28_ht δ (r * cexp (-(δ * I))) = 0 := by
    unfold n28_ht
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    simp
  have e1 : n28_ht δ (-n34_l_cb x) =
      -(n28_ht δ (I * z9_b x) + n28_ht δ (I / z9_b x)) / 2 := by
    unfold n28_ht n34_l_cb
    rw [show -(I * (z9_b x + 1 / z9_b x) / 2) * cexp (δ * I) =
      -(I * z9_b x * cexp (δ * I) + I / z9_b x * cexp (δ * I)) / 2 by ring]
    simp [Complex.div_ofNat_im]
  rw [e0, e1]; linarith

lemma n77_m9_eg_eq (x : ℂ) (δ : ℝ) :
    n62_s_eg x δ = cexp (-(((arg x / 2 + δ : ℝ) : ℂ) * I)) := by
  simp [n62_s_eg, n62_s_gam]

/-- `H_a` is holomorphic in `s` at the points of an admissible ray. -/
lemma n77_m9_H_diffAt {x : ℂ} (hx : x ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (a r : ℝ) :
    DifferentiableAt ℂ (n77_m9_H x a) ((r : ℂ) * n62_s_eg x δ) := by
  have hx0 := slitPlane_ne_zero hx
  have hab := n54_s_arg_b hx0
  have hcγ : 0 < Real.cos (arg x / 2 + δ) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [neg_abs_le (arg x / 2)], by linarith [le_abs_self (arg x / 2)]⟩
  have hg : n29_good x (z9_b x * ((r : ℂ) * n62_s_eg x δ)) := by
    rw [show z9_b x * ((r : ℂ) * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring,
      n77_m9_b_eg hx0, ← mul_assoc, ← ofReal_mul]
    exact n77_m9_good_slit hx hδ (by rw [hab]; exact hδ') _
  have hP := (n39_iPhi_diff hx hg).comp ((r : ℂ) * n62_s_eg x δ)
    (f := fun s : ℂ ↦ (x, z9_b x * s)) (by fun_prop)
  have hne : 1 + cexp (2 * π * ((r : ℂ) * n62_s_eg x δ)) ≠ 0 := by
    refine n63_e_one_add_exp_ne ?_
    rcases eq_or_ne r 0 with h | h
    · right; rw [h]; simp
    · left
      rw [show (2 * π * ((r : ℂ) * n62_s_eg x δ)) = ((2 * π * r : ℝ) : ℂ) * n62_s_eg x δ by
        push_cast; ring, re_ofReal_mul, n77_m9_eg_eq,
        show -(((arg x / 2 + δ : ℝ) : ℂ) * I) = ((-(arg x / 2 + δ) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have := Real.pi_pos
      exact mul_ne_zero (by positivity) hcγ.ne'
  unfold n77_m9_H
  exact (((by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ I * n62_s_C0 x * cexp (-(π * I * a)) *
    cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s)) _).mul hP).div (by fun_prop) hne)

/-- **The integrand bound from a bound `φ` on the exponents**: if `|C₀e^{ts²/2}/Φ_b(bs)| ≤
C·e^{Re(G(w)/t)}` on `Γ_γ` and `E_L(a), E_R(1 − a) ≤ φ(ρ)`, then
`|H_a(r e^{−iγ})| ≤ C c_K·e^{φ(ρ)/(2π|x|)}`, `ρ = 2π|x||r|`. -/
theorem n77_m9_H_of_gen {x : ℂ} {δ a C : ℝ} {φ : ℝ → ℝ} (hx0 : x ≠ 0)
    (hγ : 0 < Real.cos (arg x / 2 + δ)) (hC : 0 ≤ C)
    (hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re))
    (hL : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL (arg x / 2) δ ρ a ≤ φ ρ)
    (hR : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER (arg x / 2) δ ρ (1 - a) ≤ φ ρ) (r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C * n77_m9_cK (arg x / 2 + δ) * Real.exp (φ (2 * π * ‖x‖ * |r|) / (2 * π * ‖x‖)) := by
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
      2 * π * max (r * Real.cos γ) 0 ≤ φ ρ / (2 * π * ‖x‖) := by
    obtain ⟨hwL, hwR⟩ := n77_m9_w_halves x δ r
    rw [hre]
    rcases le_or_gt r 0 with hr | hr
    · have hG : n77_m9_Gs x δ r = n49_GL (n49_wL ρ (arg x / 2 - δ)) := by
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
    · have hG : n77_m9_Gs x δ r = n49_GR (n49_wR ρ (arg x / 2 - δ)) := by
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

/-- The cap `c_max = max(|a|, |1 − a|)`. -/
def n77_m9_cm (a : ℝ) : ℝ := max |a| |1 - a|

/-- **The Gaussian bound on any admissible contour** with `|α| ≤ 84°`, `|γ| ≤ 83°`,
`|ε| ≤ 150°`: `|H_a(r e^{−iγ})| ≤ C_Φ c_K(83°)·e^{A/(π|x|)}·e^{−π|x| sin 2δ·r² + 2πc_max|r|}`. -/
theorem n77_m9_H_gauss {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ n77_m9_deg 150) {δ : ℝ} (hδ : 0 < δ)
    (hα : |arg x / 2 - δ| ≤ n77_m9_deg 84) (hγ : |arg x / 2 + δ| ≤ n77_m9_deg 83) (a r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C0 * n77_m9_cK (n77_m9_deg 83) * Real.exp (n77_m9_Ac (n77_m9_deg 84) / (π * ‖x‖)) *
        Real.exp (-(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r|) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h84 := n77_m9_deg84
  have h84p := (n77_m9_deg_pos (show (0 : ℤ) < 84 by norm_num) (by norm_num)).1
  have h83 : n77_m9_deg 83 < n77_m9_deg 84 := n77_m9_deg_lt (by norm_num)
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
  set φ : ℝ → ℝ := fun ρ ↦ 2 * n77_m9_Ac (n77_m9_deg 84) - ρ ^ 2 / 2 * Real.sin (2 * δ) +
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
  have hK : n77_m9_cK (arg x / 2 + δ) ≤ n77_m9_cK (n77_m9_deg 83) := by
    have h83p := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
    refine n77_m9_cK_le (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83p.2⟩) ?_
    rw [← Real.cos_abs (arg x / 2 + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hγ
  have e : φ (2 * π * ‖x‖ * |r|) / (2 * π * ‖x‖) =
      n77_m9_Ac (n77_m9_deg 84) / (π * ‖x‖) +
        (-(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r|) := by
    have h2 : (2 * π * ‖x‖ * |r|) ^ 2 = (2 * π * ‖x‖) ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
    simp only [hφ, h2]
    field_simp
    ring
  rw [e, Real.exp_add, ← mul_assoc]
  have := n77_m9_cK_pos hcos
  gcongr

/-- A point of the sector between `e^{−iγ₁}ℝ₊` and `e^{−iγ₂}ℝ₊` (`0 ≤ γ₂ − γ₁ ≤ π/2`) lies on an
intermediate ray: `a e^{−iγ₁} + c e^{−iγ₂} = ρ′e^{−iγ′}`, `γ′ ∈ [γ₁, γ₂]`,
`ρ′ ≥ (a + c) cos(γ₂ − γ₁)`. -/
lemma n77_m9_sector_pt {γ₁ γ₂ a c : ℝ} (h12 : γ₁ ≤ γ₂) (hΔ : γ₂ - γ₁ ≤ π / 2) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : ∃ γ' ρ' : ℝ, γ₁ ≤ γ' ∧ γ' ≤ γ₂ ∧ (a + c) * Real.cos (γ₂ - γ₁) ≤ ρ' ∧
      (a : ℂ) * cexp (-(γ₁ * I)) + (c : ℂ) * cexp (-(γ₂ * I)) = (ρ' : ℂ) * cexp (-(γ' * I)) := by
  have hpi := Real.pi_pos
  set Δ := γ₂ - γ₁ with hΔdef
  have hcΔ : 0 ≤ Real.cos Δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hΔ⟩
  have hsΔ : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  set z : ℂ := a + c * cexp (-(Δ * I)) with hz
  have ez : cexp (-(Δ * I)) = ((Real.cos Δ : ℝ) : ℂ) - ((Real.sin Δ : ℝ) : ℂ) * I := by
    rw [show -((Δ : ℂ) * I) = ((-Δ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hzre : z.re = a + c * Real.cos Δ := by
    rw [hz, ez]; simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hzim : z.im = -(c * Real.sin Δ) := by
    rw [hz, ez]; simp only [add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hre0 : 0 ≤ z.re := by rw [hzre]; positivity
  have hzn : c ≤ ‖z‖ := by
    have e0 : z * cexp (Δ * I) = (a : ℂ) * cexp (Δ * I) + c := by
      rw [hz, add_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have e : ‖z‖ = ‖(a : ℂ) * cexp (Δ * I) + c‖ := by
      rw [← e0, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [e]
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; simp only [ofReal_re]
    nlinarith
  refine ⟨γ₁ - arg z, ‖z‖, ?_, ?_, ?_, ?_⟩
  · have : arg z ≤ 0 := by
      rw [Complex.arg_of_re_nonneg hre0, Real.arcsin_nonpos, hzim]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (norm_nonneg _)
    linarith
  · have : -Δ ≤ arg z := by
      rcases eq_or_ne z 0 with h0 | h0
      · rw [h0, Complex.arg_zero]; linarith
      rw [Complex.arg_of_re_nonneg hre0]
      have hzp : 0 < ‖z‖ := norm_pos_iff.2 h0
      have : -Real.sin Δ ≤ z.im / ‖z‖ := by
        rw [le_div_iff₀ hzp, hzim]; nlinarith
      calc -Δ = Real.arcsin (-Real.sin Δ) := by
            rw [Real.arcsin_neg, Real.arcsin_sin (by linarith) hΔ]
        _ ≤ _ := Real.arcsin_le_arcsin this
    linarith
  · calc (a + c) * Real.cos Δ ≤ a + c * Real.cos Δ := by
          have := Real.cos_le_one Δ; nlinarith
      _ = z.re := hzre.symm
      _ ≤ ‖z‖ := Complex.re_le_norm z
  · have hzp := Complex.norm_mul_exp_arg_mul_I z
    calc (a : ℂ) * cexp (-(γ₁ * I)) + (c : ℂ) * cexp (-(γ₂ * I)) = z * cexp (-(γ₁ * I)) := by
          rw [hz, add_mul, mul_assoc, ← Complex.exp_add, hΔdef]; push_cast; ring_nf
      _ = _ := by
          conv_lhs => rw [← hzp]
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- `−q r² + L|r| ≤ (L + 1)²/(4q) − |r|`. -/
lemma n77_m9_gauss_lin {q L r : ℝ} (hq : 0 < q) :
    -q * r ^ 2 + L * |r| ≤ (L + 1) ^ 2 / (4 * q) - |r| := by
  rw [← sq_abs r]
  have : 0 ≤ (2 * q * |r| - (L + 1)) ^ 2 / (4 * q) := by positivity
  have e : (2 * q * |r| - (L + 1)) ^ 2 / (4 * q) =
      q * |r| ^ 2 - (L + 1) * |r| + (L + 1) ^ 2 / (4 * q) := by field_simp; ring
  linarith

/-- **Turning the contour**: for `x ≠ 0`, `|x| ≤ x₀`, `|ε| ≤ 150°` and admissible
`δ₁ ≤ δ₂ ≤ δ₁ + 80°` with `|α_i| ≤ 84°`, `|γ_i| ≤ 83°`, the integrals of `H_a` over `Γ_{γ₁}` and
`Γ_{γ₂}` converge absolutely and agree. -/
theorem n77_m9_rotate {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ n77_m9_deg 150) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) (hΔ : δ₂ - δ₁ ≤ n77_m9_deg 80)
    (hα1 : |arg x / 2 - δ₁| ≤ n77_m9_deg 84) (hα2 : |arg x / 2 - δ₂| ≤ n77_m9_deg 84)
    (hγ1 : |arg x / 2 + δ₁| ≤ n77_m9_deg 83) (hγ2 : |arg x / 2 + δ₂| ≤ n77_m9_deg 83) (a : ℝ) :
    Integrable (fun r : ℝ ↦ n77_m9_H x a (r * n62_s_eg x δ₁) * n62_s_eg x δ₁) ∧
    Integrable (fun r : ℝ ↦ n77_m9_H x a (r * n62_s_eg x δ₂) * n62_s_eg x δ₂) ∧
    ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₁) * n62_s_eg x δ₁ =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₂) * n62_s_eg x δ₂ := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h84 := n77_m9_deg84
  have h83 : n77_m9_deg 83 < n77_m9_deg 84 := n77_m9_deg_lt (by norm_num)
  have h80 : n77_m9_deg 80 < π / 2 := by
    have := n77_m9_deg_lt (show (80 : ℤ) < 90 by norm_num); rwa [n77_m9_deg_90] at this
  have h150 : n77_m9_deg 150 < π := by
    have := n77_m9_deg_lt (show (150 : ℤ) < 180 by norm_num); rwa [n77_m9_deg_180] at this
  have h167 : n77_m9_deg 83 + n77_m9_deg 84 < π := by
    rw [← n77_m9_deg_add, ← n77_m9_deg_180]; exact n77_m9_deg_lt (by norm_num)
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hc80 : 0 < Real.cos (n77_m9_deg 80) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(n77_m9_deg_pos (show (0 : ℤ) < 80 by norm_num) (by norm_num)).1], h80⟩
  -- every intermediate `δ` is admissible and obeys the bounds
  have hmid : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
      |arg x / 2 - δ| ≤ n77_m9_deg 84 ∧ |arg x / 2 + δ| ≤ n77_m9_deg 83 ∧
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
  set K := C0 * n77_m9_cK (n77_m9_deg 83) * Real.exp (n77_m9_Ac (n77_m9_deg 84) / (π * ‖x‖)) *
    Real.exp ((L + 1) ^ 2 / (4 * q))
  have hK83 := n77_m9_cK_pos (γ := n77_m9_deg 83) (Real.cos_pos_of_mem_Ioo ⟨by
    linarith [(n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)).1], by linarith⟩)
  -- the bound on an intermediate ray
  have hray : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → ∀ r : ℝ,
      ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤ K * Real.exp (-|r|) := by
    intro δ hd1 hd2 r
    obtain ⟨hδ, -, hα, hγ, hs⟩ := hmid δ hd1 hd2
    refine (n77_m9_H_gauss hC0 hΦ hx0 hxs hε hδ hα hγ a r).trans ?_
    have h1 : -(π * ‖x‖ * Real.sin (2 * δ)) * r ^ 2 + 2 * π * n77_m9_cm a * |r| ≤
        -q * r ^ 2 + L * |r| := by
      have : q ≤ π * ‖x‖ * Real.sin (2 * δ) := by
        have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ π * ‖x‖); linarith
      nlinarith [sq_nonneg r]
    have h2 := n77_m9_gauss_lin (L := L) (r := r) hq
    have h3 := Real.exp_le_exp.2 (h1.trans h2)
    rw [sub_eq_add_neg, Real.exp_add (_ / _)] at h3
    calc _ ≤ C0 * n77_m9_cK (n77_m9_deg 83) *
          Real.exp (n77_m9_Ac (n77_m9_deg 84) / (π * ‖x‖)) *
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

end MockTheta.N77
