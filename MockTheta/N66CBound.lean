module

public import MockTheta.N66BWedge
import Mathlib.Tactic

/-!
# v15 Lemma 3′ on the wedge `30° ≤ |arg x| < 90°`, and the uniform bound on `Re x > 0`

Notation of `MockTheta.N62SBound` and `MockTheta.N66BWedge`: `t = −2πix`, `β = arg x/2`,
`δ = 10°`, `α = β − δ`, `γ = β + δ`; `w = −ρe^{iα}` (left half), `w = ρe^{iα}` (right half);
`G = N49.n49_GL`, `N49.n49_GR`.

* `n66_left`, `n66_right`: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}` on the wedge
  `n66_W`, `K = e^{7 + 3B₀}` (product formulas `n66_Psi_form`, on the right half with the
  inversion relation);
* `n66_kernel`: `|1/(2cosh πs)| ≤ c_{1/2}⁻¹·e^{−π|r|cos γ}` for `cos γ ≥ ½`;
* `n66_bound_W`: `|H(r·e^{−iγ})| ≤ C_W·e^{−0.185|r|}` on the wedge;
* `n66_S`: the set `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½` (contains the discs
  `Re(1/x) > M`, `M ≥ 200π`); `n66_UB`: the uniform bound `n62_s_UB n66_S (π/18) C 0.185`
  (the cone `|arg x| ≤ 60°` by v16 §4, `N62.n62_s_cone_UB`, the rest by the wedge).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N66

open MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N54 MockTheta.N62 MockTheta.V189

/-- The constant `e^{7 + 3B₀}` of the bounds on the two halves. -/
def n66_K : ℝ := Real.exp (7 + 3 * n66_B0)

lemma n66_B0_nonneg : 0 ≤ n66_B0 := div_nonneg (by norm_num) (n66_c_pos (by norm_num)).le

lemma n66_W_t_div {x : ℂ} (hx : x ∈ n66_W) : ‖n62_s_t x / 24‖ ≤ 1 :=
  n62_s_norm_t_div ((n66_W_small hx).trans (by norm_num))

lemma n66_Li2_eq {v : ℂ} (hv : v.re ≤ 0) : Li2c (-cexp v) = V210.Li2 (-cexp v) := by
  refine n49_Li2c_eq_Li2_disc ?_
  rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hv

lemma n66_wL_re_nonpos {x : ℂ} (hx : x ∈ n66_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (n49_wL ρ (arg x / 2 - π / 18)).re ≤ 0 := by
  rw [n49_wL_re]; have := n66_cos_alpha hx; nlinarith

/-- **The left half on the wedge**: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`,
`w = −ρe^{iα}`, `G = n49_GL`. -/
theorem n66_left {x : ℂ} (hx : x ∈ n66_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wL ρ (arg x / 2 - π / 18)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      n66_K * Real.exp ((n49_GL w / n62_s_t x).re) := by
  intro w
  obtain ⟨E, D, hE, -, hD2, hPsi⟩ := n66_Psi_form hx hρ
  have ht := n62_s_t_ne hx.1
  have hL := n66_Li2_eq (n66_wL_re_nonpos hx hρ)
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))
      = cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 + E)) * (D / ((√2 : ℝ) : ℂ)) := by
    rw [hPsi, n62_s_C0, hL]
    have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
        (V210.Li2 (-cexp w) / n62_s_t x + E) = n49_GL w / n62_s_t x + (n62_s_t x / 24 + E) := by
      simp only [n49_GL]; field_simp; ring
    rw [← he]
    simp only [Complex.exp_add]
    ring
  rw [hkey, norm_mul]
  have hb := n49_norm_exp_le_of (a := n49_GL w / n62_s_t x + (n62_s_t x / 24 + E))
    (b := n49_GL w / n62_s_t x) (E := n62_s_t x / 24 + E) rfl (M := 1 + n66_B0)
    ((norm_add_le _ _).trans (by linarith [n66_W_t_div hx]))
  rw [Complex.norm_exp (n49_GL w / n62_s_t x)] at hb
  have hs : ‖D / ((√2 : ℝ) : ℂ)‖ ≤ Real.exp 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact (div_le_self (norm_nonneg _) this).trans hD2
  have hB := n66_B0_nonneg
  calc ‖cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 + E))‖ * ‖D / ((√2 : ℝ) : ℂ)‖
      ≤ (Real.exp (1 + n66_B0) * Real.exp ((n49_GL w / n62_s_t x).re)) * Real.exp 2 := by
        gcongr
    _ = Real.exp (3 + n66_B0) * Real.exp ((n49_GL w / n62_s_t x).re) := by
        rw [mul_comm _ (Real.exp 2), ← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        gcongr
        exact Real.exp_le_exp.2 (by linarith)

/-- The point `w/(2πb)` for `w = ρe^{iα}` lies on the line `e^{−iδ}ℝ`, `δ = 10°`. -/
lemma n66_y_line {x : ℂ} (hx : x ∈ n66_W) (ρ : ℝ) :
    n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x) =
      ((ρ / (2 * π * ‖z9_b x‖) : ℝ) : ℂ) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := by
  have hb : z9_b x ≠ 0 := n66_W_b hx
  have hbn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
  have hbe := Complex.norm_mul_exp_arg_mul_I (z9_b x)
  rw [n54_s_arg_b hx.1] at hbe
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have he : cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I) =
      cexp (((arg x / 2 : ℝ) : ℂ) * I) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [n49_wR, he]
  conv_lhs => rw [← hbe]
  have := Complex.exp_ne_zero (((arg x / 2 : ℝ) : ℂ) * I)
  push_cast
  field_simp

/-- **The right half on the wedge**: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`,
`w = ρe^{iα}`, `G = n49_GR` (inversion relation on the line `e^{−iδ}ℝ`). -/
theorem n66_right {x : ℂ} (hx : x ∈ n66_W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wR ρ (arg x / 2 - π / 18)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      n66_K * Real.exp ((n49_GR w / n62_s_t x).re) := by
  intro w
  have hpi := Real.pi_pos
  have hxr := n66_W_re hx
  have hcx := hx.2.2.2.1
  have hb := n66_W_b hx
  have hb2 := n29_b_sq hxr
  have ha := abs_lt.1 (n66_W_arg hx)
  set b := z9_b x with hbdef
  set y := w / (2 * π * b) with hydef
  set v := n49_wL ρ (arg x / 2 - π / 18) with hvdef
  have hwv : w = -v := by simp only [w, v, n49_wR, n49_wL]; ring
  have hy := n66_y_line hx ρ
  rw [← hbdef] at hy
  have hinv := n29_Psi_inversion hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx
    (δ := π / 18) (by positivity) (by
      rw [← hbdef, n54_s_arg_b hx.1, abs_div, abs_two]
      have h := abs_lt.2 ha; linarith) (ρ / (2 * π * ‖b‖))
  rw [← hy] at hinv
  -- the factors at `−y = v/(2πb)` and at `0`
  obtain ⟨E₁, D₁, hE₁, hD₁, -, hP1⟩ := n66_Psi_form hx hρ
  obtain ⟨E₀, D₀, hE₀, -, hD₀, hP0⟩ := n66_Psi_form hx (le_refl (0 : ℝ))
  have hv0 : n49_wL 0 (arg x / 2 - π / 18) = 0 := by simp [n49_wL]
  rw [hv0, zero_div, Complex.exp_zero] at hP0
  have hmy : -y = v / (2 * π * b) := by rw [hydef, hwv]; ring
  rw [← hbdef, ← hmy] at hP1
  have hD₁0 : D₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hD₁; linarith [Real.exp_pos (-2)]
  have hQ : n29_Psi x (1 / 2) (-y) ≠ 0 := by
    change n62_s_Psi x (-y) ≠ 0
    rw [hP1]; exact mul_ne_zero (Complex.exp_ne_zero _) hD₁0
  have hPsiy : n62_s_Psi x y = n62_s_Psi x 0 ^ 2 * cexp (-(π * I * y ^ 2)) /
      n62_s_Psi x (-y) := by
    change n29_Psi x (1 / 2) y * n29_Psi x (1 / 2) (-y) =
      n29_Psi x (1 / 2) 0 ^ 2 * cexp (-(π * I * y ^ 2)) at hinv
    change n29_Psi x (1 / 2) y = n29_Psi x (1 / 2) 0 ^ 2 * cexp (-(π * I * y ^ 2)) /
      n29_Psi x (1 / 2) (-y)
    rw [eq_div_iff hQ, hinv]
  have hy2 : π * I * y ^ 2 = w ^ 2 / (2 * n62_s_t x) := by
    rw [hydef, n62_s_t, ← hb2]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have ht := n62_s_t_ne hx.1
  have hL1 := n66_Li2_eq (n66_wL_re_nonpos hx hρ)
  have hL0 : Li2c (-1) = -((π : ℂ) ^ 2 / 12) := by
    have := n66_Li2_eq (v := 0) le_rfl
    rw [Complex.exp_zero] at this; rw [this, MockTheta.Z8.z8_Li2_neg_one]
  rw [← hvdef] at hL1
  have hvw : -cexp v = -cexp (-w) := by rw [hwv, neg_neg]
  set Er := n62_s_t x / 24 + 2 * E₀ - E₁
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x y =
      cexp (n49_GR w / n62_s_t x + Er) * (D₀ ^ 2 / (((√2 : ℝ) : ℂ) * D₁)) := by
    rw [hPsiy, hy2, hP1, hP0, n62_s_C0, hL1, hL0, hvw]
    have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hsplit : cexp ((π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24) *
        cexp (-(w ^ 2 / (2 * n62_s_t x))) * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
        cexp (-((π : ℂ) ^ 2 / 12) / n62_s_t x + E₀) *
        cexp (-((π : ℂ) ^ 2 / 12) / n62_s_t x + E₀) /
        cexp (V210.Li2 (-cexp (-w)) / n62_s_t x + E₁) = cexp (n49_GR w / n62_s_t x + Er) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_sub]
      congr 1
      simp only [Er, n49_GR]; field_simp; ring
    rw [← hsplit]
    have h1 := Complex.exp_ne_zero (V210.Li2 (-cexp (-w)) / n62_s_t x + E₁)
    generalize cexp ((π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24) = X1 at *
    generalize cexp (-(w ^ 2 / (2 * n62_s_t x))) = X2 at *
    generalize cexp (-((π : ℂ) ^ 2 / 12) / n62_s_t x + E₀) = X3 at *
    generalize cexp (V210.Li2 (-cexp (-w)) / n62_s_t x + E₁) = X4 at *
    field_simp
  rw [hkey, norm_mul]
  have hB := n66_B0_nonneg
  have hEr : ‖Er‖ ≤ 1 + 3 * n66_B0 := by
    have h1 := norm_sub_le (n62_s_t x / 24 + 2 * E₀) E₁
    have h2 := norm_add_le (n62_s_t x / 24) (2 * E₀)
    rw [norm_mul, Complex.norm_ofNat] at h2
    linarith [n66_W_t_div hx]
  have hb' := n49_norm_exp_le_of (a := n49_GR w / n62_s_t x + Er) (b := n49_GR w / n62_s_t x)
    (E := Er) rfl hEr
  rw [Complex.norm_exp (n49_GR w / n62_s_t x)] at hb'
  have hs : ‖D₀ ^ 2 / (((√2 : ℝ) : ℂ) * D₁)‖ ≤ Real.exp 6 := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have h1 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    have hD1p : 0 < ‖D₁‖ := lt_of_lt_of_le (Real.exp_pos _) hD₁
    rw [div_le_iff₀ (by positivity)]
    have e6 : Real.exp 6 = Real.exp 2 ^ 2 * Real.exp 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have k1 : ‖D₀‖ ^ 2 ≤ Real.exp 2 ^ 2 := by gcongr
    have k2 : 1 ≤ Real.exp 2 * ‖D₁‖ := by
      have : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 2]
    have k3 : 1 ≤ √2 * (Real.exp 2 * ‖D₁‖) := by nlinarith
    rw [e6]
    nlinarith [Real.exp_pos 2, sq_nonneg (Real.exp 2), sq_nonneg ‖D₀‖]
  calc ‖cexp (n49_GR w / n62_s_t x + Er)‖ * ‖D₀ ^ 2 / (((√2 : ℝ) : ℂ) * D₁)‖
      ≤ (Real.exp (1 + 3 * n66_B0) * Real.exp ((n49_GR w / n62_s_t x).re)) * Real.exp 6 := by
        gcongr
    _ = n66_K * Real.exp ((n49_GR w / n62_s_t x).re) := by
        rw [n66_K, show (7 : ℝ) + 3 * n66_B0 = (1 + 3 * n66_B0) + 6 by ring,
          Real.exp_add (1 + 3 * n66_B0) 6]; ring

/-! ### The kernel and the descent -/

/-- **The kernel bound** for `cos γ ≥ ½`: `|1/(2cosh πs)| ≤ c_{1/2}⁻¹·e^{−π|r|cos γ}`,
`s = r·e^{−iγ}`. -/
theorem n66_kernel {γ : ℝ} (hγ : 1 / 2 ≤ Real.cos γ) (r : ℝ) :
    ‖(2 * Complex.cosh (π * ((r : ℂ) * cexp (-(γ * I)))))⁻¹‖ ≤
      (n66_c (1 / 2))⁻¹ * Real.exp (-(π * |r| * Real.cos γ)) := by
  have hpi := Real.pi_pos
  rw [n62_s_pis]
  set z : ℂ := ((π * r * Real.cos γ : ℝ) : ℂ) + ((-(π * r * Real.sin γ) : ℝ) : ℂ) * I
  have hre : z.re = π * r * Real.cos γ := by
    simp only [z, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have him : z.im = -(π * r * Real.sin γ) := by
    simp only [z, add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have habs : |z.re| = π * |r| * Real.cos γ := by
    rw [hre, abs_mul, abs_mul, abs_of_pos hpi, abs_of_nonneg (show 0 ≤ Real.cos γ by linarith)]
  have h := norm_inv_two_cosh_le_of_sector (z := z) (μ := 1 / 2) (by norm_num) (by
    rw [habs, him, abs_neg, abs_mul, abs_mul, abs_of_pos hpi]
    have hs := Real.abs_sin_le_one γ
    have : 0 ≤ π * |r| := by positivity
    nlinarith)
  rwa [habs] at h

/-- Proposition 1 (iii), (iv) of v15 for `|arg x| < 90°`: `ψ(ρ) ≤ −0.185ρ` on both halves. -/
lemma n66_psi_le {x : ℂ} (harg : |arg x| < π / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n49_psi (arg x / 2) (π / 18) ρ (n49_GL (n49_wL ρ (arg x / 2 - π / 18))) ≤
      -(37 / 200 * ρ) ∧
    n49_psi (arg x / 2) (π / 18) ρ (n49_GR (n49_wR ρ (arg x / 2 - π / 18))) ≤
      -(37 / 200 * ρ) := by
  have hpi := Real.pi_pos
  have ha := abs_lt.1 harg
  have hadm : n49_adm (arg x / 2) (π / 18) := by
    refine ⟨by positivity, ?_⟩
    rw [abs_div, abs_two]; linarith
  have hκ := n49_prop1_iv (β := arg x / 2) (by linarith) (by linarith)
  norm_num at hκ
  have hs : 0 ≤ Real.sin (2 * (π / 18)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hκ hρ
  have h2 : 0 ≤ ρ ^ 2 * Real.sin (2 * (π / 18)) := by positivity
  constructor
  · have := n49_prop1_iii_left hadm hρ; nlinarith
  · have := n49_prop1_iii_right hadm hρ; nlinarith

/-- The constant of the wedge bound. -/
def n66_CW : ℝ := (n66_c (1 / 2))⁻¹ * n66_K

/-- **The uniform bound on the wedge** (v15 Lemma 3′ there): for `x ∈ n66_W` and every real `r`,
`|H(r·e^{−iγ})| ≤ C_W·e^{−0.185|r|}`, `γ = arg x/2 + 10°`. -/
theorem n66_bound_W {x : ℂ} (hx : x ∈ n66_W) (r : ℝ) :
    ‖n62_s_H x (r * cexp (-(n62_s_gam x (π / 18) * I)))‖ ≤
      n66_CW * Real.exp (-(37 / 200 * |r|)) := by
  have hpi := Real.pi_pos
  have hx0 := hx.1
  have hxr := n66_W_re hx
  have harg := n66_W_arg hx
  set γ := n62_s_gam x (π / 18) with hγdef
  set s : ℂ := (r : ℂ) * cexp (-(γ * I))
  have hK : 0 ≤ n66_K := (Real.exp_pos _).le
  have hγ : 1 / 2 ≤ Real.cos γ := n66_cos_gam hx
  set w := 2 * π * x * s with hwdef
  have hw := n62_s_w_eq x (π / 18) r
  rw [← hγdef, ← hwdef] at hw
  have hH : n62_s_H x s = (n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
      n62_s_Psi x (w / (2 * π * z9_b x))) * (2 * Complex.cosh (π * s))⁻¹ := by
    rw [n62_s_H, n62_s_gauss hx0, n62_s_bs hxr, div_eq_mul_inv]
  obtain ⟨G, hG, hψ⟩ : ∃ G : ℂ,
      ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
        n66_K * Real.exp ((G / n62_s_t x).re) ∧
      n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|) G ≤
        -(37 / 200 * (2 * π * ‖x‖ * |r|)) := by
    have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
    rcases le_total r 0 with hr | hr
    · have hwL : w = n49_wL (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18) := by
        rw [hw, n49_wL, abs_of_nonpos hr]; push_cast; ring
      refine ⟨n49_GL w, ?_, by rw [hwL]; exact (n66_psi_le harg hρ).1⟩
      have h := n66_left hx hρ
      rwa [← hwL] at h
    · have hwR : w = n49_wR (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18) := by
        rw [hw, n49_wR, abs_of_nonneg hr]
      refine ⟨n49_GR w, ?_, by rw [hwR]; exact (n66_psi_le harg hρ).2⟩
      have h := n66_right hx hρ
      rwa [← hwR] at h
  have hk := n66_kernel hγ r
  have he := n62_s_expo hx0 hψ
  rw [← hγdef] at he
  rw [hH, norm_mul]
  calc _ ≤ (n66_K * Real.exp ((G / n62_s_t x).re)) *
        ((n66_c (1 / 2))⁻¹ * Real.exp (-(π * |r| * Real.cos γ))) := by gcongr
    _ = n66_CW * Real.exp ((G / n62_s_t x).re - π * |r| * Real.cos γ) := by
        rw [n66_CW, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by
        have : 0 ≤ n66_CW := mul_nonneg (inv_nonneg.2 (n66_c_pos (by norm_num)).le) hK
        gcongr

/-! ### The half-plane -/

/-- The set `0 < |x| ≤ 1/(200π)`, `Re x > 0`, `Re(1/x) > ½`: the part of the half-plane
`−180° < arg t < 0°`, `|t| ≤ 0.01`, where `Ψ` is Faddeev's continuation at `c = ½`. -/
def n66_S : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ 1 / (200 * π) ∧ 0 < x.re ∧ (1 / 2 : ℝ) < (x⁻¹).re}

/-- The constant of the uniform bound on `n66_S`. -/
def n66_CU : ℝ := max (Real.exp 1 * (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π))) n66_CW

lemma n66_S_split {x : ℂ} (hx : x ∈ n66_S) : x ∈ n62_s_cone ∨ x ∈ n66_W := by
  obtain ⟨hx0, hxn, hre, hinv⟩ := hx
  by_cases h : |arg x| ≤ π / 3
  · exact Or.inl ⟨hx0, hxn, h⟩
  · right
    refine ⟨hx0, hxn, hre, hinv, ?_⟩
    have harg : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    have hpi := Real.pi_pos
    push Not at h
    have ha := abs_lt.1 harg
    have hs : 1 / 2 ≤ |Real.sin (arg x)| := by
      rcases le_total 0 (arg x) with h0 | h0
      · rw [abs_of_nonneg h0] at h
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := arg x)
          (by linarith) ha.2.le (by linarith)
        rw [Real.sin_pi_div_six] at this
        exact this.trans (le_abs_self _)
      · rw [abs_of_nonpos h0] at h
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := arg x) (y := -(π / 6))
          ha.1.le (by linarith) (by linarith)
        rw [Real.sin_neg, Real.sin_pi_div_six] at this
        rw [abs_of_neg (by linarith)]; linarith
    have him : |x.im| = ‖x‖ * |Real.sin (arg x)| := by
      rw [← Complex.norm_mul_sin_arg, abs_mul, abs_norm]
    rw [him]; nlinarith [norm_nonneg x]

/-- **The uniform bound on `Re x > 0`**: `|H(r·e^{−iγ})| ≤ C_U·e^{−0.185|r|}` for all `x ∈ n66_S`,
`r ∈ ℝ`, `γ = arg x/2 + 10°`. -/
theorem n66_UB : n62_s_UB n66_S (π / 18) n66_CU (37 / 200) := by
  intro x hx r
  rcases n66_S_split hx with h | h
  · exact (n62_s_cone_UB x h r).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (n66_bound_W h r).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

lemma n66_S_adm {x : ℂ} (hx : x ∈ n66_S) : n62_s_adm x (π / 18) ∧ ‖n62_s_t x‖ ≤ 1 / 100 := by
  obtain ⟨hx0, hxn, hre, hinv⟩ := hx
  have hpi := Real.pi_pos
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have h400 : ‖x‖ ≤ 1 / 400 := by
    have hpi3 := Real.pi_gt_three
    refine hxn.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨⟨hre, hinv, by linarith, by positivity, ?_, ?_⟩, ?_⟩
  · have h1 : |arg x| < π / 2 := abs_lt.2 harg
    have : |arg x / 2| < π / 4 := by rw [abs_div, abs_two]; linarith
    linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [n62_s_norm_t]
    calc 2 * π * ‖x‖ ≤ 2 * π * (1 / (200 * π)) := by gcongr
      _ = 1 / 100 := by field_simp; ring

end MockTheta.N66
