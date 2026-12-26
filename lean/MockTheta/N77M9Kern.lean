module

public import MockTheta.N77M9P377b
public import MockTheta.N77M9P375
public import MockTheta.N77M9Desc
import Mathlib.Tactic

/-!
# From the descent inequality to `|H_a(s)| ≤ C_U e^{−κ|s|}` (v276 Lemma P377 (3))

* `n77_m9_kernel`: the kernel bound of the proof of Lemma P377 (3): on `s = r·e^{−iγ}`,
  `cos γ > 0`, `|1/(1 + e^{2πs})| ≤ c_K·e^{−2π max(r cos γ, 0)}` with
  `c_K = (1 − e^{−(π/2)cos γ})^{−1}` (a variant of the text's `c_K` that needs no `cot γ`);
* `n77_m9_EL`, `n77_m9_ER`: the exponents `ψ + πρ cos γ − 2πcρ cos γ` on the two halves;
* `n77_m9_H_of_desc`: Lemma P377 (2), the kernel bound and the descent inequalities
  `E_L(a) ≤ −κρ`, `E_R(1 − a) ≤ −κρ` give `|H_a(r·e^{−iγ})| ≤ C_Φ c_K·e^{−κ|r|}`
  (for `H̃_a = H_{a+1}`, `MockTheta.N77M9P375.n77_m9_Ht_eq`, the constants are `1 + a`, `−a`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N62

/-- `|1 + e^z| ≥ 1 − e^{−L}` if `Re z ≤ 0` and (`|Im z| ≤ π/2` or `Re z ≤ −L`), `L ≥ 0`. -/
lemma n77_m9_kexp_ge {z : ℂ} {L : ℝ} (hL : 0 ≤ L) (hz : z.re ≤ 0)
    (h : |z.im| ≤ π / 2 ∨ z.re ≤ -L) : 1 - Real.exp (-L) ≤ ‖1 + cexp z‖ := by
  rcases h with h | h
  · have hc : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le z.im],
      by linarith [le_abs_self z.im]⟩
    have hre : (1 + cexp z).re = 1 + Real.exp z.re * Real.cos z.im := by
      simp [Complex.exp_re]
    have := Complex.re_le_norm (1 + cexp z)
    have : 0 ≤ Real.exp z.re * Real.cos z.im := mul_nonneg (Real.exp_pos _).le hc
    have : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
    linarith
  · have h1 := norm_sub_norm_le (1 : ℂ) (-cexp z)
    rw [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp] at h1
    have := Real.exp_le_exp.2 h
    linarith

lemma n77_m9_seg_re_im (r γ : ℝ) : ((r : ℂ) * cexp (-(γ * I))).re = r * Real.cos γ ∧
    ((r : ℂ) * cexp (-(γ * I))).im = -(r * Real.sin γ) := by
  rw [show -((γ : ℂ) * I) = ((-γ : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul, im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  exact ⟨rfl, by ring⟩

/-- `c_K = (1 − e^{−(π/2)cos γ})^{−1}`. -/
def n77_m9_cK (γ : ℝ) : ℝ := (1 - Real.exp (-(π / 2 * Real.cos γ)))⁻¹

lemma n77_m9_cK_pos {γ : ℝ} (hγ : 0 < Real.cos γ) : 0 < n77_m9_cK γ := by
  unfold n77_m9_cK
  have : Real.exp (-(π / 2 * Real.cos γ)) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  exact inv_pos.2 (by linarith)

/-- **The kernel bound**: `|1/(1 + e^{2πs})| ≤ c_K·e^{−2π max(r cos γ, 0)}` on `s = r e^{−iγ}`. -/
theorem n77_m9_kernel {γ : ℝ} (hγ : 0 < Real.cos γ) (r : ℝ) :
    ‖(1 + cexp (2 * π * ((r : ℂ) * cexp (-(γ * I)))))⁻¹‖ ≤
      n77_m9_cK γ * Real.exp (-(2 * π * max (r * Real.cos γ) 0)) := by
  have hpi := Real.pi_pos
  set z : ℂ := 2 * π * ((r : ℂ) * cexp (-(γ * I))) with hz
  obtain ⟨hre0, him0⟩ := n77_m9_seg_re_im r γ
  have hzre : z.re = 2 * π * (r * Real.cos γ) := by
    rw [hz, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, hre0]
  have hzim : z.im = -(2 * π * (r * Real.sin γ)) := by
    rw [hz, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, im_ofReal_mul, him0]; ring
  set L := π / 2 * Real.cos γ with hLdef
  have hL : 0 ≤ L := by positivity
  have hk : 0 < 1 - Real.exp (-L) := by
    have : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by rw [hLdef]; nlinarith)
    linarith
  -- the dichotomy: `|Im z| ≤ π/2` or `|Re z| ≥ L`
  have hdich : |z.im| ≤ π / 2 ∨ L ≤ |z.re| := by
    by_cases h : |z.im| ≤ π / 2
    · exact Or.inl h
    · right
      push_neg at h
      rw [hzim, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hpi] at h
      have hs := Real.abs_sin_le_one γ
      have hr : 1 / 4 < |r| := by
        by_contra hc; push_neg at hc
        have : |r| * |Real.sin γ| ≤ 1 / 4 := by
          calc |r| * |Real.sin γ| ≤ 1 / 4 * 1 :=
                mul_le_mul hc hs (abs_nonneg _) (by norm_num)
            _ = 1 / 4 := by ring
        nlinarith
      rw [hzre, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hpi, abs_of_pos hγ, hLdef]
      nlinarith
  have hK := n77_m9_cK_pos hγ
  rw [norm_inv]
  rcases le_total (r * Real.cos γ) 0 with hr | hr
  · rw [max_eq_right hr, mul_zero, neg_zero, Real.exp_zero, mul_one, n77_m9_cK]
    have hz0 : z.re ≤ 0 := by rw [hzre]; nlinarith
    have hge := n77_m9_kexp_ge hL hz0 (by
      rcases hdich with h | h
      · exact Or.inl h
      · right; rw [abs_of_nonpos hz0] at h; linarith)
    exact inv_anti₀ hk hge
  · rw [max_eq_left hr]
    have hz0 : (-z).re ≤ 0 := by rw [neg_re, hzre]; nlinarith
    have hge := n77_m9_kexp_ge hL hz0 (by
      rcases hdich with h | h
      · left; rwa [neg_im, abs_neg]
      · right; rw [abs_of_nonneg (by rw [hzre]; positivity)] at h; rw [neg_re]; linarith)
    have e : ‖1 + cexp z‖ = Real.exp z.re * ‖1 + cexp (-z)‖ := by
      rw [← Complex.norm_exp, ← norm_mul, mul_add, mul_one, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, add_comm]
    rw [e, hzre, mul_inv, n77_m9_cK, ← Real.exp_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hk hge) (Real.exp_pos _).le

/-- The left exponent `E_L = ψ + πρ cos γ − 2πcρ cos γ` (`ψ` of v15 Proposition 1). -/
def n77_m9_EL (β δ ρ c : ℝ) : ℝ :=
  n49_psi β δ ρ (n49_GL (n49_wL ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
    2 * π * c * ρ * Real.cos (β + δ)

/-- The right exponent `E_R = ψ + πρ cos γ − 2πcρ cos γ`. -/
def n77_m9_ER (β δ ρ c : ℝ) : ℝ :=
  n49_psi β δ ρ (n49_GR (n49_wR ρ (β - δ))) + π * ρ * Real.cos (β + δ) -
    2 * π * c * ρ * Real.cos (β + δ)

/-- The factorisation `H_a(s) = i e^{−πia}·C₀e^{ts²/2}(1/Φ_b)(bs)·e^{2πas}·(1 + e^{2πs})^{−1}`. -/
lemma n77_m9_H_split (x : ℂ) (a δ r : ℝ) :
    n77_m9_H x a ((r : ℂ) * n62_s_eg x δ) = I * cexp (-(π * I * a)) * n77_m9_PhiS x δ r *
      cexp (2 * π * a * ((r : ℂ) * n62_s_eg x δ)) *
        (1 + cexp (2 * π * ((r : ℂ) * n62_s_eg x δ)))⁻¹ := by
  unfold n77_m9_H n77_m9_PhiS
  rw [Complex.exp_add]
  ring

/-- **The integrand bound from the descent inequalities**: if `|C₀e^{ts²/2}/Φ_b(bs)| ≤
C·e^{Re(G(w)/t)}` on `Γ_γ` and `E_L(a) ≤ −κρ`, `E_R(1 − a) ≤ −κρ` for all `ρ ≥ 0`, then
`|H_a(r e^{−iγ})| ≤ C c_K·e^{−κ|r|}`. -/
theorem n77_m9_H_of_desc {x : ℂ} {δ a κ C : ℝ} (hx0 : x ≠ 0)
    (hγ : 0 < Real.cos (arg x / 2 + δ)) (hC : 0 ≤ C)
    (hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤ C * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re))
    (hL : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL (arg x / 2) δ ρ a ≤ -(κ * ρ))
    (hR : ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER (arg x / 2) δ ρ (1 - a) ≤ -(κ * ρ)) (r : ℝ) :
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
  -- the exponent
  set ρ := 2 * π * ‖x‖ * |r| with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hre := n62_s_re_div_t hx0 (n77_m9_Gs x δ r)
  have key : (n77_m9_Gs x δ r / n62_s_t x).re + 2 * π * a * (r * Real.cos γ) -
      2 * π * max (r * Real.cos γ) 0 ≤ -(κ * |r|) := by
    obtain ⟨hwL, hwR⟩ := n77_m9_w_halves x δ r
    rw [hre]
    rcases le_or_gt r 0 with hr | hr
    · have hG : n77_m9_Gs x δ r = n49_GL (n49_wL ρ (arg x / 2 - δ)) := by
        rw [n77_m9_Gs, if_pos hr]; exact congrArg n49_GL (hwL hr)
      have h1 := hL ρ hρ
      unfold n77_m9_EL n49_psi at h1
      rw [hG, max_eq_right (by nlinarith), mul_zero, sub_zero]
      rw [abs_of_nonpos hr] at hρdef
      have e : 2 * π * a * (r * Real.cos γ) =
          -(2 * π * a * ρ * Real.cos (arg x / 2 + δ)) / (2 * π * ‖x‖) := by
        rw [hρdef, ← hγdef]; field_simp; try ring
      rw [e, ← add_div, div_le_iff₀ (by positivity)]
      have e2 : -(κ * |r|) * (2 * π * ‖x‖) = -(κ * ρ) := by rw [hρdef, abs_of_nonpos hr]; ring
      rw [e2]
      linarith
    · have hG : n77_m9_Gs x δ r = n49_GR (n49_wR ρ (arg x / 2 - δ)) := by
        rw [n77_m9_Gs, if_neg (not_le.2 hr)]; exact congrArg n49_GR (hwR hr.le)
      have h1 := hR ρ hρ
      unfold n77_m9_ER n49_psi at h1
      rw [hG, max_eq_left (by have := hγ; positivity)]
      rw [abs_of_pos hr] at hρdef
      have e : 2 * π * a * (r * Real.cos γ) - 2 * π * (r * Real.cos γ) =
          -(2 * π * (1 - a) * ρ * Real.cos (arg x / 2 + δ)) / (2 * π * ‖x‖) := by
        rw [hρdef, ← hγdef]; field_simp; try ring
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
        gcongr <;> first | positivity | assumption
    _ = C * n77_m9_cK γ * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re +
          2 * π * a * (r * Real.cos γ) - 2 * π * max (r * Real.cos γ) 0) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr

end MockTheta.N77
