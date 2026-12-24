module

public import MockTheta.N62SDefs
public import MockTheta.N49B
public import MockTheta.N49D
public import MockTheta.N49Prop1
public import MockTheta.N54SShift
public import QSeries.Analytic.CoshSectorBound
import Mathlib.Tactic

/-!
# v16 §4: the uniform bound for `H` on the contour

Notation of `MockTheta.N62SDefs` and v16 §1–§4: `x = b²`, `t = −2πix`, `β = arg x/2`,
`δ = 10°`, `α = β − δ`, `γ = β + δ`; the contour is `s = r·e^{−iγ}` (`r ∈ ℝ`), `w = i·t·s =
2πxs = 2π|x|·r·e^{iα}`, so `w = −ρe^{iα}` on the left half (`r ≤ 0`) and `w = ρe^{iα}` on the
right half, `ρ = |t||r|`; `e^{ts²/2} = e^{−w²/(2t)}`, `bs = w/(2πb)`. `G = N49.n49_GL` (left),
`N49.n49_GR` (right), `ψ = N49.n49_psi`.

* `n62_s_left`: left half, `0 < |x| ≤ ¼`, `|arg x| ≤ 60°`:
  `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ e^{1 + 21π}(1 + 10e^{10})·e^{Re(G(w)/t)}` (Lemma D, Lemma F at
  `w − 2πiN`);
* `n62_s_right`: right half, `0 < |x| ≤ 1/400`, `|arg x| ≤ 60°`: the same with constant
  `2e^{1 + 63π}` (inversion relation on the line `e^{−iδ}ℝ`, Lemma D at `−w` with
  `|P_N − 1| ≤ ½`, Lemma F at `−w − 2πiN` and at `0`);
* `n62_s_kernel`: for `|γ| ≤ 45°`, `|1/(2cosh πs)| ≤ e·e^{−π|r|cos γ}`;
* `n62_s_re_div_t`: `Re(G/t) = Re(e^{−iθ}G)/|t|`, `θ = 2β − π/2`;
* `n62_s_psi_le`: Proposition 1 (iii), (iv) of v15: `ψ(ρ) ≤ −0.185ρ` on both halves;
* `n62_s_bound`: `|H(r·e^{−iγ})| ≤ K·e^{−0.185|r|}` for `0 < |x| ≤ 1/400`, `|arg x| ≤ 60°`,
  `K = 2e(1 + 10e^{10})e^{1 + 63π}`;
* `n62_s_uniform`: the uniform bound `n62_s_UB` on `{0 < |x| ≤ x₀, |arg x| ≤ 60°}`, `δ = 10°`,
  `κ = 0.185` (v16 §4, replacing Lemma 3′ of v15), with `x₀ = 1/400`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N54 QSeries.Analytic

lemma n62_s_t_ne {x : ℂ} (hx0 : x ≠ 0) : n62_s_t x ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  simp [n62_s_t, hx0, hpi, I_ne_zero]

lemma n62_s_norm_t_div {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) : ‖n62_s_t x / 24‖ ≤ 1 := by
  rw [n62_s_t, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have := Real.pi_lt_d2
  have : (24 : ℝ) = ‖(24 : ℂ)‖ := by simp
  rw [← this]
  nlinarith [norm_nonneg x]

/-- The left half: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`, `w = −ρe^{iα}`,
`G = n49_GL`, `K = e^{1 + 21π}·(1 + 10e^{10})`. -/
theorem n62_s_left {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wL ρ (arg x / 2 - π / 18)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      Real.exp (1 + 21 * π) * (1 + 10 * Real.exp 10) *
        Real.exp ((n49_GL w / n62_s_t x).re) := by
  intro w
  have hpi := Real.pi_pos
  obtain ⟨C, c, _, _, hD⟩ := n49_D_lemmaD
  have hPsi := (hD x hx0 hx harg ρ hρ).1
  have hP := n49_D_P_sub_one_le hx0 hx harg hρ
  simp only at hPsi hP
  have hwdef : -(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I) = w := rfl
  rw [hwdef] at hPsi hP
  set N := n29_N w
  set w' := w - 2 * π * I * N
  set P := n29_P x w N
  have hre : w'.re = w.re := by simp [w']
  have hwre : w.re ≤ 0 := by
    have hc : 0 < Real.cos (arg x / 2 - π / 18) := by
      apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [(abs_le.1 harg).1, (abs_le.1 harg).2]
    simp only [w]; rw [n49_wL_re]; nlinarith
  have him : |w'.im| ≤ π := by
    have := n29_N_spec w
    simp only [w', n29_im_shift]
    rw [abs_le]; constructor <;> linarith
  have hF := n49_lemmaF hx0 hx harg (w := w') (by rw [hre]; exact hwre) him
  rw [n29_cexp_shift] at hF
  set E := fadInt x w' (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)
  have hE : ‖E‖ ≤ 21 * π := by
    have : Real.exp (w'.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hre]; linarith)
    nlinarith
  have hPn : ‖P‖ ≤ 1 + 10 * Real.exp 10 := by
    have h1 : Real.exp (-(π / 40) / ‖x‖) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _))
    have h2 : ‖P‖ ≤ ‖P - 1‖ + 1 := by
      have := norm_add_le (P - 1) 1; simpa using this
    have h3 : 0 ≤ 10 * Real.exp 10 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    linarith
  have ht := n62_s_t_ne hx0
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))
      = cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 - E)) * (P / ((√2 : ℝ) : ℂ)) := by
    have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
        -fadInt x w' (1 / 2) = n49_GL w / n62_s_t x + (n62_s_t x / 24 - E) := by
      simp only [E, n49_GL]
      rw [show (-2 * π * I * x : ℂ) = n62_s_t x from rfl]
      field_simp
      ring
    rw [n62_s_Psi, hPsi, n62_s_C0, ← he]
    simp only [Complex.exp_add]
    ring
  rw [hkey, norm_mul]
  have hb := n49_norm_exp_le_of (a := n49_GL w / n62_s_t x + (n62_s_t x / 24 - E))
    (b := n49_GL w / n62_s_t x) (E := n62_s_t x / 24 - E) rfl (M := 1 + 21 * π)
    ((norm_sub_le _ _).trans (by linarith [n62_s_norm_t_div hx]))
  rw [Complex.norm_exp (n49_GL w / n62_s_t x)] at hb
  have hs : ‖P / ((√2 : ℝ) : ℂ)‖ ≤ 1 + 10 * Real.exp 10 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact (div_le_self (norm_nonneg _) this).trans hPn
  calc ‖cexp (n49_GL w / n62_s_t x + (n62_s_t x / 24 - E))‖ * ‖P / ((√2 : ℝ) : ℂ)‖
      ≤ (Real.exp (1 + 21 * π) * Real.exp ((n49_GL w / n62_s_t x).re)) *
          (1 + 10 * Real.exp 10) := by gcongr
    _ = _ := by ring

/-- For `0 < |x| ≤ 1/400`, Lemma D's product satisfies `|P_N − 1| ≤ 1/2`. -/
lemma n62_s_P_half {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 400) :
    10 * Real.exp 10 * Real.exp (-(π / 40) / ‖x‖) ≤ 1 / 2 := by
  have hn := norm_pos_iff.2 hx0
  have hpi := Real.pi_gt_three
  have h1 : -(π / 40) / ‖x‖ ≤ -30 := by
    rw [div_le_iff₀ hn]; nlinarith
  have h2 : Real.exp 10 * Real.exp (-30) = Real.exp (-20) := by
    rw [← Real.exp_add]; norm_num
  have h3 : 21 ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have h4 : Real.exp (-20) * Real.exp 20 = 1 := by rw [← Real.exp_add]; norm_num
  have h5 := Real.exp_le_exp.2 h1
  have h6 : 0 < Real.exp 10 := Real.exp_pos _
  have h7 : 0 < Real.exp (-20) := Real.exp_pos _
  nlinarith

/-- The point `y = w/(2πb)` for `w = ρe^{iα}`, `α = arg x/2 − 10°`, lies on the line
`e^{−iδ}ℝ`, `δ = 10°`: `y = (ρ/(2π|b|))·e^{−iδ}`. -/
lemma n62_s_y_line {x : ℂ} (hx0 : x ≠ 0) (harg : |arg x| ≤ π / 3) (ρ : ℝ) :
    n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x) =
      ((ρ / (2 * π * ‖z9_b x‖) : ℝ) : ℂ) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := by
  have hb : z9_b x ≠ 0 := n29_b_ne (n49_D_re_pos hx0 harg)
  have hbn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
  have hbe := Complex.norm_mul_exp_arg_mul_I (z9_b x)
  rw [n54_s_arg_b hx0] at hbe
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have he : cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I) =
      cexp (((arg x / 2 : ℝ) : ℂ) * I) * cexp (-(((π / 18 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [n49_wR, he]
  conv_lhs => rw [← hbe]
  have := Complex.exp_ne_zero (((arg x / 2 : ℝ) : ℂ) * I)
  push_cast
  field_simp

/-- The right half: `|C₀·e^{−w²/(2t)}·Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`, `w = ρe^{iα}`,
`G = n49_GR`, `K = 2e^{1 + 63π}`, for `0 < |x| ≤ 1/400`, `|arg x| ≤ 60°` (inversion relation,
Lemma D at `−w` and Lemma F at `−w − 2πiN` and at `0`). -/
theorem n62_s_right {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 400) (harg : |arg x| ≤ π / 3)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := n49_wR ρ (arg x / 2 - π / 18)
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      2 * Real.exp (1 + 63 * π) * Real.exp ((n49_GR w / n62_s_t x).re) := by
  intro w
  have hpi := Real.pi_pos
  have hx4 : ‖x‖ ≤ 1 / 4 := hx.trans (by norm_num)
  have hxr := n49_D_re_pos hx0 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 (n49_cone_of_arg harg)
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set b := z9_b x with hbdef
  set y := w / (2 * π * b) with hydef
  have hy := n62_s_y_line hx0 harg ρ
  rw [← hbdef] at hy
  -- the inversion relation on the line `e^{−iδ}ℝ`
  have hinv := n29_Psi_inversion hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx
    (δ := π / 18) (by positivity) (by
      rw [← hbdef, n54_s_arg_b hx0, abs_div, abs_two]
      linarith) (ρ / (2 * π * ‖b‖))
  rw [← hy] at hinv
  -- Lemma D at `−w`
  obtain ⟨C, c, _, _, hD⟩ := n49_D_lemmaD
  have hPsi := (hD x hx0 hx4 harg ρ hρ).1
  have hP := n49_D_P_sub_one_le hx0 hx4 harg hρ
  simp only at hPsi hP
  have hwdef : -(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I) = -w := by
    simp only [w, n49_wR]; ring
  rw [hwdef, ← hbdef] at hPsi
  rw [hwdef] at hP
  have hmy : -y = -w / (2 * π * b) := by rw [hydef, neg_div]
  rw [← hmy] at hPsi
  set N := n29_N (-w)
  set w' := -w - 2 * π * I * N
  set P := n29_P x (-w) N
  have hP2 : ‖P - 1‖ ≤ 1 / 2 := hP.trans (n62_s_P_half hx0 hx)
  have hPn : 1 / 2 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - P)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, norm_zero] at hPn; linarith
  -- Lemma F at `w' = −w − 2πiN` and at `0`
  have hwre : (-w).re ≤ 0 := by
    have hc : 0 < Real.cos (arg x / 2 - π / 18) := by
      apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [(abs_le.1 harg).1, (abs_le.1 harg).2]
    rw [← hwdef, ← n49_wL, n49_wL_re]; nlinarith
  have hre : w'.re = (-w).re := by simp [w']
  have him : |w'.im| ≤ π := by
    have := n29_N_spec (-w)
    simp only [w', n29_im_shift]
    rw [abs_le]; constructor <;> linarith
  have hF := n49_lemmaF hx0 hx4 harg (w := w') (by rw [hre]; exact hwre) him
  rw [n29_cexp_shift] at hF
  set E1 := fadInt x w' (1 / 2) + V210.Li2 (-cexp (-w)) / (-2 * π * I * x)
  have hE1 : ‖E1‖ ≤ 21 * π := by
    have : Real.exp (w'.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hre]; linarith)
    nlinarith
  have hF0 : ‖fadInt x 0 (1 / 2) + V210.Li2 (-cexp 0) / (-2 * π * I * x)‖ ≤
      21 * π * Real.exp ((0 : ℂ).re / 2) := n49_lemmaF hx0 hx4 harg (by simp) (by simp; linarith)
  rw [zero_re, zero_div, Real.exp_zero, mul_one] at hF0
  set E0 := fadInt x 0 (1 / 2) + V210.Li2 (-cexp 0) / (-2 * π * I * x)
  have hPsi0 : n29_Psi x (1 / 2) 0 = cexp (-fadInt x 0 (1 / 2)) := by
    have h := n49_Psi_strip hxr (w := 0) (by simp; linarith)
    rwa [zero_div] at h
  rw [hPsi0, hPsi] at hinv
  -- `Ψ(y)` from the inversion relation
  have hQ : cexp (-fadInt x w' (1 / 2)) * P ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hP0
  have hPsiy : n62_s_Psi x y = cexp (-fadInt x 0 (1 / 2)) ^ 2 * cexp (-(π * I * y ^ 2)) /
      (cexp (-fadInt x w' (1 / 2)) * P) := by
    rw [n62_s_Psi, eq_div_iff hQ, hinv]
  have hy2 : π * I * y ^ 2 = w ^ 2 / (2 * n62_s_t x) := by
    rw [hydef, n62_s_t, ← hb2]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have ht := n62_s_t_ne hx0
  have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
      (-fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2)) + -(w ^ 2 / (2 * n62_s_t x)) -
      -fadInt x w' (1 / 2) = n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1) := by
    simp only [E0, E1, n49_GR, Complex.exp_zero, MockTheta.Z8.z8_Li2_neg_one]
    rw [show (-2 * π * I * x : ℂ) = n62_s_t x from rfl]
    field_simp
    ring
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x y =
      cexp (n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1)) *
        (1 / (((√2 : ℝ) : ℂ) * P)) := by
    rw [hPsiy, hy2, n62_s_C0, ← he]
    simp only [Complex.exp_add, Complex.exp_sub, pow_two]
    have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    field_simp
  rw [hkey, norm_mul]
  have hb' := n49_norm_exp_le_of (a := n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1))
    (b := n49_GR w / n62_s_t x) (E := n62_s_t x / 24 - 2 * E0 + E1) rfl (M := 1 + 63 * π) (by
      have h1 := norm_add_le (n62_s_t x / 24 - 2 * E0) E1
      have h2 := norm_sub_le (n62_s_t x / 24) (2 * E0)
      rw [norm_mul, Complex.norm_ofNat] at h2
      linarith [n62_s_norm_t_div hx4])
  rw [Complex.norm_exp (n49_GR w / n62_s_t x)] at hb'
  have hs : ‖1 / (((√2 : ℝ) : ℂ) * P)‖ ≤ 2 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 two_pos), div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    nlinarith
  calc ‖cexp (n49_GR w / n62_s_t x + (n62_s_t x / 24 - 2 * E0 + E1))‖ *
        ‖1 / (((√2 : ℝ) : ℂ) * P)‖
      ≤ (Real.exp (1 + 63 * π) * Real.exp ((n49_GR w / n62_s_t x).re)) * 2 := by gcongr
    _ = _ := by ring

/-! ### The contour `s = r·e^{−iγ}` -/

/-- On the contour, `w = 2πxs = i·t·s = 2π|x|·r·e^{iα}`, `α = arg x/2 − δ`. -/
lemma n62_s_w_eq (x : ℂ) (δ r : ℝ) :
    2 * π * x * ((r : ℂ) * cexp (-(n62_s_gam x δ * I))) =
      ((2 * π * ‖x‖ * r : ℝ) : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) := by
  have h1 : 2 * π * x * ((r : ℂ) * cexp (-(n62_s_gam x δ * I))) =
      2 * π * ((‖x‖ : ℂ) * cexp (arg x * I)) * ((r : ℂ) * cexp (-(n62_s_gam x δ * I))) := by
    rw [Complex.norm_mul_exp_arg_mul_I]
  have h2 : cexp (arg x * I) * cexp (-(n62_s_gam x δ * I)) =
      cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; simp only [n62_s_gam]; push_cast; ring
  rw [h1, ← h2]; push_cast; ring

/-- `i·t·s = 2πxs`. -/
lemma n62_s_its (x s : ℂ) : I * n62_s_t x * s = 2 * π * x * s := by
  rw [n62_s_t]; ring_nf; rw [I_sq]; ring

/-- `e^{ts²/2} = e^{−w²/(2t)}` with `w = 2πxs`. -/
lemma n62_s_gauss {x : ℂ} (hx0 : x ≠ 0) (s : ℂ) :
    n62_s_t x * s ^ 2 / 2 = -((2 * π * x * s) ^ 2 / (2 * n62_s_t x)) := by
  have ht := n62_s_t_ne hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  rw [n62_s_t]; ring_nf; rw [I_sq]; ring

/-- `bs = w/(2πb)` with `w = 2πxs`. -/
lemma n62_s_bs {x : ℂ} (hx : 0 < x.re) (s : ℂ) :
    z9_b x * s = 2 * π * x * s / (2 * π * z9_b x) := by
  have hb := n29_b_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  calc z9_b x * s = 2 * π * z9_b x ^ 2 * s / (2 * π * z9_b x) := by field_simp
    _ = _ := by rw [n29_b_sq hx]

/-- `π·s = π r cos γ − i·π r sin γ` on the contour. -/
lemma n62_s_pis (r γ : ℝ) :
    (π : ℂ) * ((r : ℂ) * cexp (-(γ * I))) =
      ((π * r * Real.cos γ : ℝ) : ℂ) + ((-(π * r * Real.sin γ) : ℝ) : ℂ) * I := by
  rw [show -((γ : ℂ) * I) = ((-γ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- `|sin γ| ≤ cos γ` for `|γ| ≤ π/4`. -/
lemma n62_s_abs_sin_le_cos {γ : ℝ} (h : |γ| ≤ π / 4) : |Real.sin γ| ≤ Real.cos γ := by
  have hpi := Real.pi_pos
  have h0 := abs_nonneg γ
  rw [← Real.cos_abs γ]
  have hs : |Real.sin γ| = Real.sin |γ| := by
    rcases abs_choice γ with e | e
    · rw [e]; exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [e ▸ h0])
        (by linarith))
    · rw [e, ← abs_neg, ← Real.sin_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [e ▸ h0])
        (by linarith))
  rw [hs]
  calc Real.sin |γ| ≤ Real.sin (π / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h
    _ = Real.cos (π / 4) := by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    _ ≤ Real.cos |γ| := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h

/-- **The kernel bound** on the contour: for `|γ| ≤ π/4`,
`|1/(2cosh πs)| ≤ e·e^{−π|r|cos γ}`, `s = r·e^{−iγ}`. -/
theorem n62_s_kernel {γ : ℝ} (hγ : |γ| ≤ π / 4) (r : ℝ) :
    ‖(2 * Complex.cosh (π * ((r : ℂ) * cexp (-(γ * I)))))⁻¹‖ ≤
      Real.exp 1 * Real.exp (-(π * |r| * Real.cos γ)) := by
  have hc : 0 ≤ Real.cos γ := (abs_nonneg _).trans (n62_s_abs_sin_le_cos hγ)
  have hpi := Real.pi_pos
  rw [n62_s_pis]
  set z : ℂ := ((π * r * Real.cos γ : ℝ) : ℂ) + ((-(π * r * Real.sin γ) : ℝ) : ℂ) * I
  have hre : z.re = π * r * Real.cos γ := by
    simp only [z, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have him : z.im = -(π * r * Real.sin γ) := by
    simp only [z, add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have habs : |z.re| = π * |r| * Real.cos γ := by
    rw [hre, abs_mul, abs_mul, abs_of_pos hpi, abs_of_nonneg hc]
  have h := norm_inv_two_cosh_le (z := z) (by
    rw [habs, him, abs_neg, abs_mul, abs_mul, abs_of_pos hpi]
    exact mul_le_mul_of_nonneg_left (n62_s_abs_sin_le_cos hγ) (by positivity))
  rwa [habs] at h

/-- `t·e^{−iθ} = 2π|x|` with `θ = 2β − π/2`, `β = arg x/2`; so `Re(G/t) = Re(e^{−iθ}G)/|t|`. -/
lemma n62_s_re_div_t {x : ℂ} (hx0 : x ≠ 0) (G : ℂ) :
    (G / n62_s_t x).re =
      (cexp (-((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I) * G).re / (2 * π * ‖x‖) := by
  have ht := n62_s_t_ne hx0
  have hrot : n62_s_t x * cexp (-((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I) =
      ((2 * π * ‖x‖ : ℝ) : ℂ) := by
    have e1 : cexp (-((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I) =
        cexp (-(arg x * I)) * cexp ((π / 2 : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp ((π / 2 : ℝ) * I) = I := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    have e3 : x * cexp (-(arg x * I)) = ‖x‖ := by
      have hn := Complex.norm_mul_exp_arg_mul_I x
      calc x * cexp (-(arg x * I)) = (‖x‖ * cexp (arg x * I)) * cexp (-(arg x * I)) := by
            rw [hn]
        _ = ‖x‖ := by
              rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [e1, e2, n62_s_t]
    push_cast
    linear_combination (-2 * π * I * I) * e3 + (-2 * π * (‖x‖ : ℂ)) * I_sq
  have hE := Complex.exp_ne_zero (-((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I)
  rw [show G / n62_s_t x = cexp (-((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I) * G /
      ((2 * π * ‖x‖ : ℝ) : ℂ) by rw [← hrot]; field_simp, Complex.div_ofReal_re]

/-! ### Descent and the uniform bound -/

/-- Proposition 1 (iii)+(iv) of v15 in the form used here: for `|arg x| ≤ 60°`, `β = arg x/2`,
`δ = 10°`, on both halves `ψ(ρ) ≤ −0.185·ρ`. -/
lemma n62_s_psi_le {x : ℂ} (harg : |arg x| ≤ π / 3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n49_psi (arg x / 2) (π / 18) ρ (n49_GL (n49_wL ρ (arg x / 2 - π / 18))) ≤
      -(37 / 200 * ρ) ∧
    n49_psi (arg x / 2) (π / 18) ρ (n49_GR (n49_wR ρ (arg x / 2 - π / 18))) ≤
      -(37 / 200 * ρ) := by
  have hpi := Real.pi_pos
  have ha := abs_le.1 harg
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

/-- The exponent: if `ψ(ρ) ≤ −κρ` at `ρ = |t||r|`, then `Re(G/t) − π|r|cos γ ≤ −κ|r|`. -/
lemma n62_s_expo {x : ℂ} (hx0 : x ≠ 0) {r κ : ℝ} {G : ℂ}
    (hψ : n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|) G ≤ -(κ * (2 * π * ‖x‖ * |r|))) :
    (G / n62_s_t x).re - π * |r| * Real.cos (n62_s_gam x (π / 18)) ≤ -(κ * |r|) := by
  have hm : 0 < 2 * π * ‖x‖ := by have := norm_pos_iff.2 hx0; positivity
  rw [n62_s_re_div_t hx0]
  unfold n49_psi at hψ
  simp only [n62_s_gam]
  set A := (cexp (-((2 * (arg x / 2) - π / 2 : ℝ) : ℂ) * I) * G).re
  have : A / (2 * π * ‖x‖) ≤ π * |r| * Real.cos (arg x / 2 + π / 18) - κ * |r| := by
    rw [div_le_iff₀ hm]; linarith
  linarith

/-- **The uniform bound at a fixed `x`**: for `0 < |x| ≤ 1/400`, `|arg x| ≤ 60°` and every real
`r`, `|H(r·e^{−iγ})| ≤ K·e^{−0.185|r|}` with `γ = arg x/2 + 10°` and the absolute constant
`K = 2e·(1 + 10e^{10})·e^{1 + 63π}`. -/
theorem n62_s_bound {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 400) (harg : |arg x| ≤ π / 3)
    (r : ℝ) :
    ‖n62_s_H x (r * cexp (-(n62_s_gam x (π / 18) * I)))‖ ≤
      Real.exp 1 * (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π)) *
        Real.exp (-(37 / 200 * |r|)) := by
  have hpi := Real.pi_pos
  have hx4 : ‖x‖ ≤ 1 / 4 := hx.trans (by norm_num)
  have hxr := n49_D_re_pos hx0 harg
  have ha := abs_le.1 harg
  set γ := n62_s_gam x (π / 18) with hγdef
  set s : ℂ := (r : ℂ) * cexp (-(γ * I))
  set K₁ := 2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hγ : |γ| ≤ π / 4 := by
    simp only [hγdef, n62_s_gam]; rw [abs_le]; constructor <;> linarith
  set w := 2 * π * x * s with hwdef
  have hw := n62_s_w_eq x (π / 18) r
  rw [← hγdef, ← hwdef] at hw
  have hH : n62_s_H x s = (n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
      n62_s_Psi x (w / (2 * π * z9_b x))) * (2 * Complex.cosh (π * s))⁻¹ := by
    rw [n62_s_H, n62_s_gauss hx0, n62_s_bs hxr, div_eq_mul_inv]
  -- the bound for `C₀·e^{ts²/2}·Ψ(bs)` and the descent, on both halves
  obtain ⟨G, hG, hψ⟩ : ∃ G : ℂ,
      ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
        K₁ * Real.exp ((G / n62_s_t x).re) ∧
      n49_psi (arg x / 2) (π / 18) (2 * π * ‖x‖ * |r|) G ≤
        -(37 / 200 * (2 * π * ‖x‖ * |r|)) := by
    rcases le_total r 0 with hr | hr
    · have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
      have hwL : w = n49_wL (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18) := by
        rw [hw, n49_wL, abs_of_nonpos hr]; push_cast; ring
      refine ⟨n49_GL w, ?_, by rw [hwL]; exact (n62_s_psi_le harg hρ).1⟩
      have h := n62_s_left hx0 hx4 harg hρ
      rw [← hwL] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have h1 : Real.exp (1 + 21 * π) ≤ Real.exp (1 + 63 * π) := Real.exp_le_exp.2 (by linarith)
      have h2 : 0 ≤ 1 + 10 * Real.exp 10 := by positivity
      nlinarith [Real.exp_pos (1 + 21 * π)]
    · have hρ : 0 ≤ 2 * π * ‖x‖ * |r| := by positivity
      have hwR : w = n49_wR (2 * π * ‖x‖ * |r|) (arg x / 2 - π / 18) := by
        rw [hw, n49_wR, abs_of_nonneg hr]
      refine ⟨n49_GR w, ?_, by rw [hwR]; exact (n62_s_psi_le harg hρ).2⟩
      have h := n62_s_right hx0 hx harg hρ
      rw [← hwR] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have h2 : 1 ≤ 1 + 10 * Real.exp 10 := by linarith [Real.exp_pos 10]
      nlinarith [Real.exp_pos (1 + 63 * π)]
  have hk := n62_s_kernel hγ r
  have he := n62_s_expo hx0 hψ
  rw [← hγdef] at he
  rw [hH, norm_mul]
  calc _ ≤ (K₁ * Real.exp ((G / n62_s_t x).re)) *
        (Real.exp 1 * Real.exp (-(π * |r| * Real.cos γ))) := by gcongr
    _ = Real.exp 1 * K₁ * Real.exp ((G / n62_s_t x).re - π * |r| * Real.cos γ) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- **The uniform bound** of v16 §4 (replacing Lemma 3′ of v15): there are `x₀ > 0` and `C > 0`
such that `|H(r·e^{−iγ})| ≤ C·e^{−0.185|r|}` for all real `r`, `γ = arg x/2 + 10°`, uniformly for
`0 < |x| ≤ x₀`, `|arg x| ≤ 60°`. Here `x₀ = 1/400`, `C = 2e·(1 + 10e^{10})·e^{1 + 63π}`. -/
theorem n62_s_uniform : ∃ x₀ : ℝ, 0 < x₀ ∧ ∃ C : ℝ, 0 < C ∧
    n62_s_UB {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ x₀ ∧ |arg x| ≤ π / 3} (π / 18) C (37 / 200) := by
  refine ⟨1 / 400, by norm_num, Real.exp 1 * (2 * (1 + 10 * Real.exp 10) *
    Real.exp (1 + 63 * π)), by positivity, ?_⟩
  rintro x ⟨hx0, hx, harg⟩ r
  exact n62_s_bound hx0 hx harg r

end MockTheta.N62
