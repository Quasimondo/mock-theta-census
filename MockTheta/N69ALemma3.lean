module

public import MockTheta.N67AThm
import Mathlib.Tactic

/-!
# v15 Lemma 3′ (uniform bound), with the intermediate bound `C·e^{ψ(ρ)/|t|}`

Notation of `MockTheta.N67AThm` and `MockTheta.N62SBound`: `x = b²`, `t = −2πix`, `β = arg x/2`,
`δ = 10°`, `α = β − δ`, `γ = β + δ`, the contour `s = r·e^{−iγ}`, `w = i·t·s = 2πxs`,
`ρ = |t||r| = 2π|x||r|`, so `w = −ρe^{iα}` (`r ≤ 0`) or `w = ρe^{iα}` (`r ≥ 0`); `G = n49_GL`
(left), `n49_GR` (right) and `ψ(ρ) = Re(e^{−iθ}G(w)) − πρ·cos γ` (`N49.n49_psi`), `θ = 2β − 90°`.

* `n69_a_psi`: `ψ(ρ)` at the point `r` of the contour;
* `n69_a_expo_eq`: `ψ(ρ)/|t| = Re(G/t) − π|r|·cos γ`;
* `n69_a_lemma3`: **Lemma 3′**, `|H| ≤ C·e^{ψ(ρ)/|t|} ≤ C·e^{−0.185|s|}` on the whole contour,
  uniformly on `𝕊`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N69

open scoped Real
open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N62 MockTheta.N66
  MockTheta.N67

/-- `ψ(ρ)` at the point `s = r·e^{−iγ}` of the contour (`ρ = 2π|x||r|`, `δ = 10°`): with `G_L`
on the left half `r ≤ 0` and `G_R` on the right half `r > 0`. -/
def n69_a_psi (x : ℂ) (r : ℝ) : ℝ :=
  if r ≤ 0 then
    n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|)
      (n49_GL (n49_wL (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18)))
  else
    n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|)
      (n49_GR (n49_wR (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18)))

/-- `ψ(ρ)/|t| = Re(G/t) − π|r|·cos γ` at `ρ = |t||r|`. -/
lemma n69_a_expo_eq {x : ℂ} (hx0 : x ≠ 0) (r : ℝ) (G : ℂ) :
    n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|) G / ‖n62_s_t x‖ =
      (G / n62_s_t x).re - π * |r| * Real.cos (n62_s_gam x (π / 18)) := by
  have hm : 0 < 2 * π * ‖x‖ := by have := norm_pos_iff.2 hx0; positivity
  rw [n62_s_re_div_t hx0, n62_s_norm_t, n49_psi, n62_s_gam]
  field_simp

/-- The assembly: `|A·k| ≤ K·c·e^{ψ/|t|}` from `|A| ≤ K·e^{Re(G/t)}` and
`|k| ≤ c·e^{−π|r|cos γ}`. -/
lemma n69_a_core {x : ℂ} (hx0 : x ≠ 0) {r K c : ℝ} {A k G : ℂ}
    (hA : ‖A‖ ≤ K * Real.exp ((G / n62_s_t x).re))
    (hk : ‖k‖ ≤ c * Real.exp (-(π * |r| * Real.cos (n62_s_gam x (π / 18))))) :
    ‖A * k‖ ≤ K * c * Real.exp (n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|) G /
      ‖n62_s_t x‖) := by
  have hK : 0 ≤ K := by
    by_contra h; push Not at h
    have := (norm_nonneg A).trans hA
    nlinarith [Real.exp_pos ((G / n62_s_t x).re)]
  rw [n69_a_expo_eq hx0, norm_mul, sub_eq_add_neg, Real.exp_add]
  calc ‖A‖ * ‖k‖ ≤ (K * Real.exp ((G / n62_s_t x).re)) *
        (c * Real.exp (-(π * |r| * Real.cos (n62_s_gam x (π / 18))))) := by gcongr
    _ = _ := by ring

/-- The point `w = 2πxs` on the two halves. -/
lemma n69_a_w_halves (x : ℂ) (r : ℝ) :
    (r ≤ 0 → 2 * π * x * ((r : ℂ) * cexp (-(n62_s_gam x (π / 18) * I))) =
      n49_wL (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18)) ∧
    (0 ≤ r → 2 * π * x * ((r : ℂ) * cexp (-(n62_s_gam x (π / 18) * I))) =
      n49_wR (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18)) := by
  have hw := n62_s_w_eq x (π / 18) r
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [hw, n49_wL, abs_of_nonpos hr]; push_cast; ring
  · rw [hw, n49_wR, abs_of_nonneg hr]

/-- The cone `|arg x| ≤ 60°`: `|H| ≤ C·e^{ψ/|t|}`. -/
lemma n69_a_bound_cone {x : ℂ} (hx : x ∈ n62_s_cone) (r : ℝ) :
    ‖n67_a_H x (r * cexp (-(n62_s_gam x (π / 18) * I)))‖ ≤
      (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π)) * Real.exp 1 *
        Real.exp (n69_a_psi x r / ‖n62_s_t x‖) := by
  obtain ⟨hx0, -, harg⟩ := id hx
  have hx400 := n62_s_cone_small hx
  have hx4 : ‖x‖ ≤ 1 / 4 := hx400.trans (by norm_num)
  have hxr := n49_D_re_pos hx0 harg
  have ha := abs_le.1 harg
  have hpi := Real.pi_pos
  have e := n67_a_H_eq (n62_s_cone_adm hx).1 r
  rw [n62_s_eg] at e
  rw [e]
  set γ := n62_s_gam x (π / 18) with hγdef
  set s : ℂ := (r : ℂ) * cexp (-(γ * I))
  set K₁ := 2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π)
  have hγ : |γ| ≤ π / 4 := by
    simp only [hγdef, n62_s_gam]; rw [abs_le]; constructor <;> linarith
  set w := 2 * π * x * s with hwdef
  have hH : n62_s_H x s = (n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
      n62_s_Psi x (w / (2 * π * z9_b x))) * (2 * Complex.cosh (π * s))⁻¹ := by
    rw [n62_s_H, n62_s_gauss hx0, n62_s_bs hxr, div_eq_mul_inv]
  have hk := n62_s_kernel hγ r
  rw [hH]
  have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
  obtain ⟨hL, hR⟩ := n69_a_w_halves x r
  rcases le_or_gt r 0 with hr | hr
  · have hwL := hL hr
    rw [← hγdef] at hwL
    have h := n62_s_left hx0 hx4 harg hρ
    simp only at h
    rw [← hwL] at h
    have h' : ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
        n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤ K₁ * Real.exp ((n49_GL w / n62_s_t x).re) := by
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have h1 : Real.exp (1 + 21 * π) ≤ Real.exp (1 + 63 * π) := Real.exp_le_exp.2 (by linarith)
      have h2 : 0 ≤ 1 + 10 * Real.exp 10 := by positivity
      nlinarith [Real.exp_pos (1 + 21 * π)]
    have := n69_a_core hx0 h' hk
    simp only [n69_a_psi, hr, ↓reduceIte]; rwa [← hwL]
  · have hwR := hR hr.le
    rw [← hγdef] at hwR
    have h := n62_s_right hx0 hx400 harg hρ
    simp only at h
    rw [← hwR] at h
    have h' : ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
        n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤ K₁ * Real.exp ((n49_GR w / n62_s_t x).re) := by
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have h2 : 1 ≤ 1 + 10 * Real.exp 10 := by linarith [Real.exp_pos 10]
      nlinarith [Real.exp_pos (1 + 63 * π)]
    have := n69_a_core hx0 h' hk
    simp only [n69_a_psi, not_le.2 hr, ↓reduceIte]; rwa [← hwR]

/-- The wedge `n67_a_W`: `|H| ≤ C·e^{ψ/|t|}`. -/
lemma n69_a_bound_W {x : ℂ} (hx : x ∈ n67_a_W) (r : ℝ) :
    ‖n67_a_H x (r * cexp (-(n62_s_gam x (π / 18) * I)))‖ ≤
      n67_a_K * (n66_c (1 / 2))⁻¹ * Real.exp (n69_a_psi x r / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  have hx0 := hx.1
  set γ := n62_s_gam x (π / 18) with hγdef
  set s : ℂ := (r : ℂ) * cexp (-(γ * I))
  have hγ : 1 / 2 ≤ Real.cos γ := n67_a_W_cos_gam hx
  set w := 2 * π * x * s with hwdef
  have hH : n67_a_H x s = (n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
      n34_e_iPhi x (w / (2 * π * z9_b x))) * (2 * Complex.cosh (π * s))⁻¹ := by
    have hbs : z9_b x * s = 2 * π * x * s / (2 * π * z9_b x) := by
      have hb := n67_a_W_b hx
      have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
      have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      calc z9_b x * s = 2 * π * z9_b x ^ 2 * s / (2 * π * z9_b x) := by field_simp
        _ = _ := by rw [hb2]
    rw [n67_a_H, n62_s_gauss hx0, hbs, div_eq_mul_inv]
  have hk := n66_kernel hγ r
  rw [hH]
  have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
  obtain ⟨hL, hR⟩ := n69_a_w_halves x r
  rcases le_or_gt r 0 with hr | hr
  · have hwL := hL hr
    rw [← hγdef] at hwL
    have h := n67_a_left hx hρ
    simp only at h
    rw [← hwL] at h
    have := n69_a_core hx0 h hk
    simp only [n69_a_psi, hr, ↓reduceIte]; rwa [← hwL]
  · have hwR := hR hr.le
    rw [← hγdef] at hwR
    have h := n67_a_right hx hρ
    simp only at h
    rw [← hwR] at h
    have := n69_a_core hx0 h hk
    simp only [n69_a_psi, not_le.2 hr, ↓reduceIte]; rwa [← hwR]

/-- Proposition 1 (iii), (iv) on `𝕊`: `ψ(ρ)/|t| ≤ −0.185|r|`. -/
lemma n69_a_psi_le {x : ℂ} (hx : x ∈ n67_a_S) (r : ℝ) :
    n69_a_psi x r / ‖n62_s_t x‖ ≤ -(37 / 200 * |r|) := by
  have hx0 := hx.1
  have hm : 0 < ‖n62_s_t x‖ := by rw [n62_s_norm_t]; have := norm_pos_iff.2 hx0; positivity
  have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by have := Real.pi_pos; positivity
  have key : n69_a_psi x r ≤ -(37 / 200 * (2 * π * ‖x‖ * |r|)) := by
    rcases n67_a_S_split hx with h | h
    · have := n62_s_psi_le h.2.2 hρ
      unfold n69_a_psi; split_ifs
      exacts [this.1, this.2]
    · have := n67_a_psi_le h hρ
      unfold n69_a_psi; split_ifs
      exacts [this.1, this.2]
  rw [div_le_iff₀ hm, n62_s_norm_t]
  linarith

/-- **v15 Lemma 3′ (uniform bound)**: there is `C > 0` such that for all `x ∈ 𝕊` and every point
`s = r·e^{−iγ}` of the contour, `|H(s)| ≤ C·e^{ψ(ρ)/|t|} ≤ C·e^{−0.185|s|}`, `ρ = |t||s|`.

Scope: the setting is `𝕊 = n67_a_S` (`0 < |t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`), `δ = 10°`, `1/Φ_b`
by the product formulas off the real `x`-axis and Faddeev's integral on it (`n34_e_iPhi`); this
contains the text's sector, which leaves out the wedge `|arg t + 90°| < ε` (there the bound
`e^{Re(G/t)}` comes from v16 §4, `N62.n62_s_left`, `N62.n62_s_right`), and `κ = 0.185`.
[formalises: v15 Lemma 3′] -/
theorem n69_a_lemma3 : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ n67_a_S, ∀ r : ℝ,
    ‖n67_a_H x (r * cexp (-(n62_s_gam x (π / 18) * I)))‖ ≤
        C * Real.exp (n69_a_psi x r / ‖n62_s_t x‖) ∧
      C * Real.exp (n69_a_psi x r / ‖n62_s_t x‖) ≤ C * Real.exp (-(37 / 200 * |r|)) := by
  set C₁ := (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π)) * Real.exp 1
  set C₂ := n67_a_K * (n66_c (1 / 2))⁻¹
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := mul_pos (Real.exp_pos _) (inv_pos.2 (n66_c_pos (by norm_num)))
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx r ↦ ⟨?_, ?_⟩⟩
  · have hE := (Real.exp_pos (n69_a_psi x r / ‖n62_s_t x‖)).le
    rcases n67_a_S_split hx with h | h
    · exact (n69_a_bound_cone h r).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
    · exact (n69_a_bound_W h r).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (n69_a_psi_le hx r))
      (lt_max_of_lt_left hC₁).le

end MockTheta.N69
