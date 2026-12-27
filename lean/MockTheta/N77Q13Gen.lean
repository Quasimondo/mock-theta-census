module

public import MockTheta.N77Q12RemC
public import MockTheta.N77Q10Sec
import Mathlib.Tactic

/-!
# Gevrey bounds on patches with one-bend right halves (for v280 Theorem 316 (2), (1))

The patch function of a `J − I` patch is `n77_q10_Fp P (a + 1)` for a list `P` of straight
symmetric blocks (holomorphy, real values, independence of the block need no descent); the Gevrey
bound on each block comes from a bound of the remainder `∫_{Γ_δ} H_{c(a)}·D_N` that holds for
every admissible straight `Γ_δ` at the point `x` (`n77_q13_SecRem`):

* `n77_q13_H_descL`, `n77_q13_H_descR`: the half-ray versions of `n77_m9_H_of_desc`;
* `n77_q13_HL`, `n77_q13_HR`: `|H_c(re^{−iγ})| ≤ C e^{−κ|r|}` on a straight left (right)
  half-block `n77_q9_LRay` (`n77_q9_RRay`);
* `n77_q13_SecRem`, `n77_q13_SecRem_union`: the remainder bound on an `arg x`-range;
* `n77_q13_sec_V`: the remainder bound from a left and a right straight half-block
  (`n77_q11_rem_V`);
* `n77_q13_sec_bent`: the remainder bound from a left straight half-block and a one-bend right
  contour `n77_q9_BentR` (`n77_q12_rem_bent`), under explicit numerical conditions;
* `n77_q13_T307_of`: Theorem 307 (3) on the blocks of `P` from the remainder bound.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N43 MockTheta.N49 MockTheta.N62
  MockTheta.N69

/-- **Half of `n77_m9_H_of_desc`**, left half `r ≤ 0`. -/
theorem n77_q13_H_descL {x : ℂ} {δ a κ C : ℝ} (hx0 : x ≠ 0)
    (hγ : 0 < Real.cos (arg x / 2 + δ)) (hC : 0 ≤ C)
    (hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re))
    (hL : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL (arg x / 2) δ ρ a ≤ -(κ * ρ)) {r : ℝ} (hr : r ≤ 0) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C * n77_m9_cK (arg x / 2 + δ) * Real.exp (-(κ * |r|)) := by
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
      2 * π * max (r * Real.cos γ) 0 ≤ -(κ * |r|) := by
    obtain ⟨hwL, -⟩ := n77_m9_w_halves x δ r
    rw [hre]
    have hG : n77_m9_Gs x δ r = n49_GL (n49_wL ρ (arg x / 2 - δ)) := by
      rw [n77_m9_Gs, if_pos hr]; exact congrArg n49_GL (hwL hr)
    have h1 := hL ρ hρ
    unfold n77_m9_EL n49_psi at h1
    rw [hG, max_eq_right (by nlinarith), mul_zero, sub_zero]
    rw [abs_of_nonpos hr] at hρdef
    have e : 2 * π * a * (r * Real.cos γ) =
        -(2 * π * a * ρ * Real.cos (arg x / 2 + δ)) / (2 * π * ‖x‖) := by
      rw [hρdef, ← hγdef]; field_simp
    rw [e, ← add_div, div_le_iff₀ (by positivity)]
    have e2 : -(κ * |r|) * (2 * π * ‖x‖) = -(κ * ρ) := by rw [hρdef, abs_of_nonpos hr]; ring
    rw [e2]
    linarith
  have hK0 := n77_m9_cK_pos hγ
  calc ‖n77_m9_PhiS x δ r‖ * Real.exp (2 * π * a * (r * Real.cos γ)) *
        ‖(1 + cexp (2 * π * s))⁻¹‖
      ≤ (C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re)) *
          Real.exp (2 * π * a * (r * Real.cos γ)) *
          (n77_m9_cK γ * Real.exp (-(2 * π * max (r * Real.cos γ) 0))) := by
        have := hPhi r
        gcongr
    _ = C * n77_m9_cK γ * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re +
          2 * π * a * (r * Real.cos γ) - 2 * π * max (r * Real.cos γ) 0) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- **Half of `n77_m9_H_of_desc`**, right half `r > 0`. -/
theorem n77_q13_H_descR {x : ℂ} {δ a κ C : ℝ} (hx0 : x ≠ 0)
    (hγ : 0 < Real.cos (arg x / 2 + δ)) (hC : 0 ≤ C)
    (hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re))
    (hR : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER (arg x / 2) δ ρ (1 - a) ≤ -(κ * ρ)) {r : ℝ} (hr : 0 < r) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x δ)‖ ≤
      C * n77_m9_cK (arg x / 2 + δ) * Real.exp (-(κ * |r|)) := by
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
      2 * π * max (r * Real.cos γ) 0 ≤ -(κ * |r|) := by
    obtain ⟨-, hwR⟩ := n77_m9_w_halves x δ r
    rw [hre]
    have hG : n77_m9_Gs x δ r = n49_GR (n49_wR ρ (arg x / 2 - δ)) := by
      rw [n77_m9_Gs, if_neg (not_le.2 hr)]; exact congrArg n49_GR (hwR hr.le)
    have h1 := hR ρ hρ
    unfold n77_m9_ER n49_psi at h1
    rw [hG, max_eq_left (by have := hγ; positivity)]
    rw [abs_of_pos hr] at hρdef
    have e : 2 * π * a * (r * Real.cos γ) - 2 * π * (r * Real.cos γ) =
        -(2 * π * (1 - a) * ρ * Real.cos (arg x / 2 + δ)) / (2 * π * ‖x‖) := by
      rw [hρdef, ← hγdef]; field_simp; ring
    rw [add_sub_assoc, e, ← add_div, div_le_iff₀ (by positivity)]
    have e2 : -(κ * |r|) * (2 * π * ‖x‖) = -(κ * ρ) := by rw [hρdef, abs_of_pos hr]; ring
    rw [e2]
    linarith
  have hK0 := n77_m9_cK_pos hγ
  calc ‖n77_m9_PhiS x δ r‖ * Real.exp (2 * π * a * (r * Real.cos γ)) *
        ‖(1 + cexp (2 * π * s))⁻¹‖
      ≤ (C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re)) *
          Real.exp (2 * π * a * (r * Real.cos γ)) *
          (n77_m9_cK γ * Real.exp (-(2 * π * max (r * Real.cos γ) 0))) := by
        have := hPhi r
        gcongr
    _ = C * n77_m9_cK γ * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re +
          2 * π * a * (r * Real.cos γ) - 2 * π * max (r * Real.cos γ) 0) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- The `Φ_b` bound in the form of `n77_m9_H_of_desc`, and `c_K(γ) ≤ c_K(88°)`. -/
lemma n77_q13_phi {C0 x0 : ℝ} (hΦ : n77_q10_Phi C0 x0) {x : ℂ} (hx0 : x ≠ 0)
    (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ n77_q10_E) {δ : ℝ} (hδ : 0 < δ)
    (hα : |arg x / 2 - δ| ≤ n77_q10_A) (hγ : |arg x / 2 + δ| ≤ n77_q10_A) :
    (∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤
      C0 * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re)) ∧
    0 < Real.cos (arg x / 2 + δ) ∧ n77_m9_cK (arg x / 2 + δ) ≤ n77_m9_cK n77_q10_A := by
  have h84 := n77_q10_A_lt
  have hpi := Real.pi_pos
  have hA0 := n77_q10_par.1
  refine ⟨fun r ↦ ?_, Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 hγ).1],
    by linarith [(abs_le.1 hγ).2]⟩, ?_⟩
  · have := hΦ x hx0 hxs hε δ hδ hα hγ r
    rw [n62_s_re_div_t hx0, show 2 * (arg x / 2) = arg x by ring]
    rwa [n62_s_norm_t] at this
  · refine n77_m9_cK_le (Real.cos_pos_of_mem_Ioo ⟨by linarith, h84⟩) ?_
    rw [← Real.cos_abs (arg x / 2 + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hγ

/-- **The left half-block bound**: on a straight left half-block `n77_q9_LRay γ e₀ e₁ c₀ κ`,
`|H_c(re^{−iγ})| ≤ C₀c_K(88°)e^{−κ|r|}` for `r ≤ 0`, `c ≥ c₀`. -/
theorem n77_q13_HL {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {γ e0 e1 c0 κ : ℝ}
    (hL : n77_q9_LRay γ e0 e1 c0 κ) {c : ℝ} (hc : c0 ≤ c) {x : ℂ} (hx0 : x ≠ 0)
    (hxs : ‖x‖ ≤ x0) (he0 : e0 * π / 180 ≤ arg x) (he1 : arg x ≤ e1 * π / 180)
    (hε : |arg x| ≤ n77_q10_E) (hδ : 0 < γ * π / 180 - arg x / 2)
    (hα : |arg x - γ * π / 180| ≤ n77_q10_A) (hγ : |γ * π / 180| ≤ n77_q10_A) {r : ℝ}
    (hr : r ≤ 0) :
    ‖n77_m9_H x c (r * n62_s_eg x (γ * π / 180 - arg x / 2))‖ ≤
      C0 * n77_m9_cK n77_q10_A * Real.exp (-(κ * |r|)) := by
  have e1 : arg x / 2 - (γ * π / 180 - arg x / 2) = arg x - γ * π / 180 := by ring
  have e2 : arg x / 2 + (γ * π / 180 - arg x / 2) = γ * π / 180 := by ring
  obtain ⟨hPhi, hcos, hK⟩ := n77_q13_phi hΦ hx0 hxs hε hδ (by rw [e1]; exact hα)
    (by rw [e2]; exact hγ)
  have h := n77_q13_H_descL hx0 hcos hC0.le hPhi
    (fun ρ hρ ↦ hL c (arg x) ρ hc he0 he1 hρ) hr
  refine h.trans ?_
  gcongr

/-- **The right half-block bound**: on a straight right half-block `n77_q9_RRay γ e₀ e₁ c₀ κ`,
`|H_c(re^{−iγ})| ≤ C₀c_K(88°)e^{−κ|r|}` for `r > 0`, `1 − c ≥ c₀`. -/
theorem n77_q13_HR {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {γ e0 e1 c0 κ : ℝ}
    (hR : n77_q9_RRay γ e0 e1 c0 κ) {c : ℝ} (hc : c0 ≤ 1 - c) {x : ℂ} (hx0 : x ≠ 0)
    (hxs : ‖x‖ ≤ x0) (he0 : e0 * π / 180 ≤ arg x) (he1 : arg x ≤ e1 * π / 180)
    (hε : |arg x| ≤ n77_q10_E) (hδ : 0 < γ * π / 180 - arg x / 2)
    (hα : |arg x - γ * π / 180| ≤ n77_q10_A) (hγ : |γ * π / 180| ≤ n77_q10_A) {r : ℝ}
    (hr : 0 < r) :
    ‖n77_m9_H x c (r * n62_s_eg x (γ * π / 180 - arg x / 2))‖ ≤
      C0 * n77_m9_cK n77_q10_A * Real.exp (-(κ * |r|)) := by
  have e1 : arg x / 2 - (γ * π / 180 - arg x / 2) = arg x - γ * π / 180 := by ring
  have e2 : arg x / 2 + (γ * π / 180 - arg x / 2) = γ * π / 180 := by ring
  obtain ⟨hPhi, hcos, hK⟩ := n77_q13_phi hΦ hx0 hxs hε hδ (by rw [e1]; exact hα)
    (by rw [e2]; exact hγ)
  have h := n77_q13_H_descR hx0 hcos hC0.le hPhi
    (fun ρ hρ ↦ hR (1 - c) (arg x) ρ hc he0 he1 hρ) hr
  refine h.trans ?_
  gcongr

/-! ### The remainder bound on an `arg x`-range -/

/-- The exponent `ν = log 2 − L(1/20)c₁` and `N = ⌊c₁/|t|⌋` with `c₁ = n77_m9_c1 (1/20) κ`. -/
abbrev n77_q13_N (κ : ℝ) (x : ℂ) : ℕ := ⌊n77_m9_c1 (1 / 20) κ / ‖n62_s_t x‖⌋₊

/-- **The remainder bound on the range `e₁ ≤ arg x ≤ e₂`** (radians): for `a ∈ S`, small
`x`, and every admissible straight `Γ_δ` in the box `|α|, |γ| ≤ 88°`,
`|∫_{Γ_δ} H_{c(a)}·D_N| ≤ E·e^{−(log 2 − L(1/20)c₁)N}`, `N = ⌊c₁/|t|⌋`. -/
def n77_q13_SecRem (S : Set ℝ) (c : ℝ → ℝ) (κ e1 e2 : ℝ) : Prop :=
  ∃ E t₀ : ℝ, 0 ≤ E ∧ 0 < t₀ ∧ ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t₀ → e1 ≤ arg x →
    arg x ≤ e2 → ∀ δ : ℝ, 0 < δ → |arg x / 2 - δ| ≤ n77_q10_A → |arg x / 2 + δ| ≤ n77_q10_A →
      ‖∫ r : ℝ, n77_m9_H x (c a) (r * n62_s_eg x δ) * n43_D (n62_s_t x)
          (I * n62_s_t x * (r * n62_s_eg x δ)) (n77_q13_N κ x) * n62_s_eg x δ‖ ≤
        E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * n77_m9_c1 (1 / 20) κ) *
          n77_q13_N κ x))

/-- **Union of two overlapping ranges.** -/
theorem n77_q13_SecRem_union {S : Set ℝ} {c : ℝ → ℝ} {κ e1 e2 e2' e3 : ℝ}
    (h1 : n77_q13_SecRem S c κ e1 e2) (h2 : n77_q13_SecRem S c κ e2' e3) (he : e2' ≤ e2) :
    n77_q13_SecRem S c κ e1 e3 := by
  obtain ⟨E1, t1, hE1, ht1, h1⟩ := h1
  obtain ⟨E2, t2, hE2, ht2, h2⟩ := h2
  refine ⟨max E1 E2, min t1 t2, le_max_of_le_left hE1, lt_min ht1 ht2,
    fun a ha x hx ht ha1 ha3 δ hδ hδ1 hδ2 ↦ ?_⟩
  rcases le_total (arg x) e2 with h | h
  · exact (h1 a ha x hx (ht.trans (min_le_left _ _)) ha1 h δ hδ hδ1 hδ2).trans
      (by gcongr; exact le_max_left _ _)
  · exact (h2 a ha x hx (ht.trans (min_le_right _ _)) (he.trans h) ha3 δ hδ hδ1 hδ2).trans
      (by gcongr; exact le_max_right _ _)

/-- Restriction to a smaller parameter set. -/
lemma n77_q13_SecRem_mono {S S' : Set ℝ} {c : ℝ → ℝ} {κ e1 e2 : ℝ} (hS : S' ⊆ S)
    (h : n77_q13_SecRem S c κ e1 e2) : n77_q13_SecRem S' c κ e1 e2 := by
  obtain ⟨E, t₀, hE, ht₀, h⟩ := h
  exact ⟨E, t₀, hE, ht₀, fun a ha ↦ h a (hS ha)⟩

/-- Smallness consequences of `|t| ≤ min(c₁/4, min(2πx₀, 2π/640))`. -/
lemma n77_q13_small {κ x0 : ℝ} (hκ : 0 < κ) {x : ℂ} (hx0 : x ≠ 0)
    (ht : ‖n62_s_t x‖ ≤ min (n77_m9_c1 (1 / 20) κ / 4) (min (2 * π * x0) (2 * π / 640))) :
    ‖x‖ ≤ x0 ∧ ‖x‖ ≤ 1 / 640 ∧
      (n77_q13_N κ x : ℝ) * ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ ∧
      0 < ‖n62_s_t x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, -, -, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; have := norm_pos_iff.2 hx0; positivity
  have h1 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [htn] at h1 h2
  refine ⟨le_of_mul_le_mul_left h1 (by positivity), ?_, ?_, htp⟩
  · have : 2 * π * ‖x‖ ≤ 2 * π * (1 / 640) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  · have := Nat.floor_le (a := n77_m9_c1 (1 / 20) κ / ‖n62_s_t x‖) (by positivity)
    rwa [le_div_iff₀ htp] at this

/-- **The remainder bound from a left and a right straight half-block** on `[e₀°, e₁°]`. -/
theorem n77_q13_sec_V {S : Set ℝ} {c : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {γL e0L e1L c0L γR e0R e1R c0R : ℝ} (hL : n77_q9_LRay γL e0L e1L c0L κ)
    (hR : n77_q9_RRay γR e0R e1R c0R κ) {e0 e1 : ℝ} (hSc : ∀ a ∈ S, c0L ≤ c a ∧ c0R ≤ 1 - c a)
    (he0L : e0L ≤ e0) (he1L : e1 ≤ e1L) (he0R : e0R ≤ e0) (he1R : e1 ≤ e1R)
    (he0 : -170 ≤ e0) (he1 : e1 ≤ 170)
    (hL1 : e1 < 2 * γL) (hL2 : -88 ≤ e0 - γL) (hL3 : e1 - γL ≤ 88) (hL4 : -88 ≤ γL)
    (hL5 : γL ≤ 88)
    (hR1 : e1 < 2 * γR) (hR2 : -88 ≤ e0 - γR) (hR3 : e1 - γR ≤ 88) (hR4 : -88 ≤ γR)
    (hR5 : γR ≤ 88) :
    n77_q13_SecRem S c κ (e0 * π / 180) (e1 * π / 180) := by
  have hpi := Real.pi_pos
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set C := C0 * n77_m9_cK n77_q10_A
  have hK0 : 0 < n77_m9_cK n77_q10_A := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩)
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  refine ⟨4 * C / κ, min (n77_m9_c1 (1 / 20) κ / 4) (min (2 * π * x0) (2 * π / 640)),
    by positivity, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun a ha x hx ht h1 h2 δ hδ hδ1 hδ2 ↦ ?_⟩
  obtain ⟨hxs, -, hN, -⟩ := n77_q13_small hκ hx ht
  obtain ⟨hcL, hcR⟩ := hSc a ha
  have mono : ∀ u v : ℝ, u ≤ v → u * π / 180 ≤ v * π / 180 := fun u v h ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hpi.le) (by norm_num)
  have smono : ∀ u v : ℝ, u < v → u * π / 180 < v * π / 180 := fun u v h ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hpi) (by norm_num)
  have hε : |arg x| ≤ n77_q10_E := by
    have := mono _ _ he0; have := mono _ _ he1
    rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have aux : ∀ γ : ℝ, e1 < 2 * γ → -88 ≤ e0 - γ → e1 - γ ≤ 88 → -88 ≤ γ → γ ≤ 88 →
      0 < γ * π / 180 - arg x / 2 ∧ |arg x / 2 - (γ * π / 180 - arg x / 2)| ≤ n77_q10_A ∧
        |arg x / 2 + (γ * π / 180 - arg x / 2)| ≤ n77_q10_A ∧
        |arg x - γ * π / 180| ≤ n77_q10_A ∧ |γ * π / 180| ≤ n77_q10_A := by
    intro γ g1 g2 g3 g4 g5
    have := smono _ _ g1; have := mono _ _ g2; have := mono _ _ g3; have := mono _ _ g4
    have := mono _ _ g5
    have k1 : |arg x - γ * π / 180| ≤ n77_q10_A := by
      rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |γ * π / 180| ≤ n77_q10_A := by
      rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨by linarith, ?_, ?_, k1, k2⟩
    · rwa [show arg x / 2 - (γ * π / 180 - arg x / 2) = arg x - γ * π / 180 by ring]
    · rwa [show arg x / 2 + (γ * π / 180 - arg x / 2) = γ * π / 180 by ring]
  obtain ⟨l1, l2, l3, l4, l5⟩ := aux γL hL1 hL2 hL3 hL4 hL5
  obtain ⟨r1, r2, r3, r4, r5⟩ := aux γR hR1 hR2 hR3 hR4 hR5
  have m1 := mono _ _ he0L; have m2 := mono _ _ he1L; have m3 := mono _ _ he0R
  have m4 := mono _ _ he1R
  have hdc : (1 / 20 : ℝ) ≤ π * Real.cos n77_q10_A - n77_m9_c1 (1 / 20) κ := by
    have := n77_q10_cos88; linarith
  have h := n77_q11_rem_V n77_q10_par hC0 hΦ hx hxs hε l1 l2 l3 r1 r2 r3 hδ hδ1 hδ2 (c a) hκ
    (C := C)
    (fun r hr ↦ n77_q13_HL hC0 hΦ hL hcL hx hxs (by linarith) (by linarith) hε l1 l4 l5 hr)
    (fun r hr ↦ n77_q13_HR hC0 hΦ hR hcR hx hxs (by linarith) (by linarith) hε r1 r4 r5 hr)
    (d := 1 / 20) (by norm_num) (by norm_num) hN hdc hLc
  exact h

/-- `e^{2πi(a+1)} = e^{2πia}`. -/
lemma n77_q13_exp_succ (a : ℝ) :
    cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
  rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **Theorem 307 (3) on the blocks from the remainder bound.** -/
theorem n77_q13_T307_of {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {S : Set ℝ}
    {c : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) {e1 e2 : ℝ} (hR : n77_q13_SecRem S c κ e1 e2)
    (hP : ∀ b ∈ P, e1 ≤ n77_q10_hd (b.1 + b.2.1) ∧ n77_q10_hd (b.1 + b.2.2) ≤ e2)
    (hc : ∀ a ∈ S, cexp (2 * π * I * (c a : ℂ)) = cexp (2 * π * I * a)) :
    n77_q10_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S := by
  have hpi := Real.pi_pos
  obtain ⟨E, tR, hE, htR, hR⟩ := hR
  obtain ⟨hc0, -, -, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  refine ⟨(2 * E) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2), 10 / n77_m9_c1 (1 / 20) κ,
    min (n77_m9_c1 (1 / 20) κ / 4) (min tR (π / 2)), by positivity, by positivity,
    lt_min (by positivity) (lt_min htR (by positivity)),
    fun a ha g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_q10_blk_contour (hok _ hb) hx h1 h2
  obtain ⟨-, -, hα2, hγ2, -⟩ := n77_q10_blk_geom (hok _ hb) h1 h2
  have ht0 := ht
  rw [n62_s_norm_t] at ht
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ / 4 := ht0.trans (min_le_left _ _)
  obtain ⟨hb1, hb2⟩ := hP _ hb
  simp only [n77_q10_hd_add] at hb1 hb2
  have hrem := hR a ha x hx (ht0.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by linarith) (by linarith) _ hδ hα2 hγ2
  have := n77_q11_gev_of_rem hκ hE (c a) hsl hx4 hδ hδ' hα ht' hrem K
  rw [hc a ha] at this
  exact this

end MockTheta.N77
