module

public import MockTheta.N77M9PhiC
public import MockTheta.N49F
import Mathlib.Tactic

/-!
# v280 Lemma P386 (3)(c): `1/Φ_b` off the straight rays

Notation of `MockTheta.N77M9PhiC`: `x = b²`, `t = −2πix`, `w = 2πby`. For `|arg x| ≤ 60°`:

* `n77_q11_PhiL`: in the strip `|Im w| ≤ π − η` (any `Re w ≤ M`),
  `|C₀e^{−w²/(2t)}Ψ(w/(2πb))| ≤ K·e^{Re(G(w)/t)}`, `G = −w²/2 + Li₂(−e^w) + π²/12` with the
  principal `Li₂ = Li2c` (v16 Lemma F, first step of Lemma S, no dual factors);
* `n77_q11_P_sub_one`: the dual product `P_N(−w)` of Lemma D is `1 + O(¼)` for `Re w ≥ X₀`,
  `−Re w·K₁ ≤ Im w ≤ 0`, `arg x ≤ 0` (the cancellation of `y_r sin|ε|` in the proof of (3)(c));
* `n77_q11_PhiR`: there `|C₀e^{−w²/(2t)}Ψ(w/(2πb))| ≤ K·e^{Re(G₊(w)/t)}` (inversion relation).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N54 MockTheta.N62

/-- `G(w) = −w²/2 + Li₂(−e^w) + π²/12` with the principal dilogarithm on `ℂ`. -/
def n77_q11_GLc (w : ℂ) : ℂ := -w ^ 2 / 2 + Li2c (-cexp w) + (π : ℂ) ^ 2 / 12

/-- **The left form in the strip** `|Im w| ≤ π − η`, any `Re w ≤ M`. -/
theorem n77_q11_PhiL {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    {η M : ℝ} (hη : 0 < η) {w : ℂ} (hw : |w.im| ≤ π - η) (hwM : w.re ≤ M) :
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      Real.exp (1 + 42 * π * Real.exp (M / 2) / η) *
        Real.exp ((n77_q11_GLc w / n62_s_t x).re) := by
  have hpi := Real.pi_pos
  have hxr := n49_D_re_pos hx0 harg
  have hPsi := n49_Psi_strip hxr (w := w) (by linarith)
  have hF := n49_fad_small hx0 hx4 (n49_cone_of_arg harg) hη hw
  set E := fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)
  have hE : ‖E‖ ≤ 42 * π * Real.exp (M / 2) / η := by
    refine hF.trans ?_
    have h1 : Real.exp (w.re / 2) ≤ Real.exp (M / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : ‖x‖ * Real.exp (w.re / 2) ≤ 1 * Real.exp (M / 2) :=
      mul_le_mul (by linarith) h1 (Real.exp_pos _).le zero_le_one
    rw [div_le_div_iff_of_pos_right hη]
    nlinarith
  have ht := n62_s_t_ne hx0
  have hkey : n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) *
      n62_s_Psi x (w / (2 * π * z9_b x)) =
      cexp (n77_q11_GLc w / n62_s_t x + (n62_s_t x / 24 - E)) * (1 / ((√2 : ℝ) : ℂ)) := by
    have he : (π : ℂ) ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 + -(w ^ 2 / (2 * n62_s_t x)) +
        -fadInt x w (1 / 2) = n77_q11_GLc w / n62_s_t x + (n62_s_t x / 24 - E) := by
      simp only [E, n77_q11_GLc]
      rw [show (-2 * π * I * x : ℂ) = n62_s_t x from rfl]
      field_simp
      ring
    rw [n62_s_Psi, hPsi, n62_s_C0, ← he]
    simp only [Complex.exp_add]
    ring
  rw [hkey, norm_mul]
  have hb := n49_norm_exp_le_of (a := n77_q11_GLc w / n62_s_t x + (n62_s_t x / 24 - E))
    (b := n77_q11_GLc w / n62_s_t x) (E := n62_s_t x / 24 - E) rfl
    (M := 1 + 42 * π * Real.exp (M / 2) / η)
    ((norm_sub_le _ _).trans (by linarith [n62_s_norm_t_div hx4]))
  rw [Complex.norm_exp (n77_q11_GLc w / n62_s_t x)] at hb
  have hs : ‖1 / ((√2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 two_pos)]
    have : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    exact div_le_one_of_le₀ this (by positivity)
  calc _ ≤ (Real.exp (1 + 42 * π * Real.exp (M / 2) / η) *
        Real.exp ((n77_q11_GLc w / n62_s_t x).re)) * 1 :=
        mul_le_mul hb hs (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The dual product of Lemma D at `−w`** for `Re w ≥ X₀`, `0 ≤ −Im w ≤ K₁ Re w`, `Im x ≤ 0`,
`|x| ≤ 2 Re x` and `16(K₁ + 1/X₀)|x| ≤ 1`: `|P_N(−w) − 1| ≤ ¼`. -/
theorem n77_q11_P_sub_one {x : ℂ} (hx0 : x ≠ 0) (hcone : ‖x‖ ≤ 2 * x.re) (him : x.im ≤ 0)
    {X0 K1 : ℝ} (hX0 : 0 < X0) (hK1 : 0 ≤ K1) (hxs : 16 * (K1 + 1 / X0) * ‖x‖ ≤ 1) {w : ℂ}
    (hX : X0 ≤ w.re) (hY : w.im ≤ 0) (hK : -w.im ≤ K1 * w.re) :
    ‖n29_P x (-w) (n29_N (-w)) - 1‖ ≤ 1 / 4 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hspec := n29_N_spec (-w)
  set N := n29_N (-w) with hNdef
  rw [neg_im] at hspec
  set X := w.re
  set Y := -w.im
  have hY0 : 0 ≤ Y := by simp only [Y]; linarith
  have hN0 : 0 ≤ N := by
    have : (-1 : ℝ) < N := by nlinarith [hspec.2]
    have : (-1 : ℤ) < N := by exact_mod_cast this
    omega
  set n := N.toNat with hndef
  have hnN : (n : ℝ) = N := by
    rw [hndef]; exact_mod_cast Int.toNat_of_nonneg hN0
  have hnY : 2 * π * n ≤ Y + π := by rw [hnN]; linarith [hspec.1]
  set q := Real.exp (-(X / (2 * ‖x‖))) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hfac : ∀ j < n, ‖cexp ((-w - 2 * π * I * ((j : ℤ) : ℂ) - π * I) / x)‖ ≤ q := by
    intro j hj
    rw [Complex.norm_exp, hqdef]
    refine Real.exp_le_exp.2 ?_
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hzim : 0 ≤ Y - π * (2 * j + 1) := by nlinarith
    rw [Complex.div_re]
    have hre : (-w - 2 * π * I * ((j : ℤ) : ℂ) - π * I).re = -X := by simp [X]
    have him' : (-w - 2 * π * I * ((j : ℤ) : ℂ) - π * I).im = Y - π * (2 * j + 1) := by
      simp [Y]; ring
    rw [hre, him', Complex.normSq_eq_norm_sq]
    have h1 : (Y - π * (2 * j + 1)) * x.im / ‖x‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hzim him) (by positivity)
    have hX0' : 0 ≤ X := by simp only [X]; linarith
    have h2 : -X * x.re / ‖x‖ ^ 2 ≤ -(X / (2 * ‖x‖)) := by
      rw [div_le_iff₀ (by positivity)]
      have : X * ‖x‖ ≤ X * (2 * x.re) := mul_le_mul_of_nonneg_left hcone hX0'
      have e : -(X / (2 * ‖x‖)) * ‖x‖ ^ 2 = -(X * ‖x‖) / 2 := by field_simp
      rw [e]; nlinarith
    linarith
  have hP : n29_P x (-w) N = ∏ k ∈ Finset.range n, (1 + cexp ((-w - 2 * π * I * ((k : ℤ) : ℂ) -
      π * I) / x)) := by
    rw [n29_P, if_pos hN0]; rfl
  -- `n·q ≤ 1/8`
  have hy : (n : ℝ) * q ≤ 1 / 8 := by
    set y := X / (2 * ‖x‖) with hydef
    have hy0 : 0 < y := by
      have : 0 < X := by simp only [X]; linarith
      positivity
    have hye : y * Real.exp (-y) ≤ 1 := by
      have := Real.add_one_le_exp y
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hqe : Real.exp (-y) ≤ 1 / y := by
      rw [le_div_iff₀ hy0]; linarith
    have hXq : X * q ≤ 2 * ‖x‖ := by
      have e : X = y * (2 * ‖x‖) := by rw [hydef]; field_simp
      rw [e]; nlinarith [Real.exp_pos (-y), norm_nonneg x]
    have hq1 : q ≤ 2 * ‖x‖ / X0 := by
      refine hqe.trans ?_
      rw [hydef, one_div_div, div_le_div_iff₀ (by simp only [X]; linarith) hX0]
      nlinarith
    have hn' : (n : ℝ) ≤ K1 * X + 1 := by
      have h1 : 2 * π * (n : ℝ) ≤ K1 * X + π := by simp only [Y] at hnY hK; linarith
      have hKX : 0 ≤ K1 * X := mul_nonneg hK1 (by simp only [X]; linarith)
      nlinarith
    calc (n : ℝ) * q ≤ (K1 * X + 1) * q := mul_le_mul_of_nonneg_right hn' hq0
      _ = K1 * (X * q) + q := by ring
      _ ≤ K1 * (2 * ‖x‖) + 2 * ‖x‖ / X0 := add_le_add (mul_le_mul_of_nonneg_left hXq hK1) hq1
      _ = 2 * (K1 + 1 / X0) * ‖x‖ := by ring
      _ ≤ 1 / 8 := by nlinarith
  rw [hP]
  calc ‖∏ k ∈ Finset.range n, (1 + cexp ((-w - 2 * π * I * ((k : ℤ) : ℂ) - π * I) / x)) - 1‖
      ≤ (1 + q) ^ n - 1 := n49_D_prod_sub_one _ hq0 n hfac
    _ ≤ n * q * Real.exp (n * q) := n49_D_pow_sub_one hq0 n
    _ ≤ 1 / 8 * Real.exp (1 / 8) := by gcongr
    _ ≤ 1 / 4 := by
        have : Real.exp (1 / 8) ≤ 2 := by
          have h1 := Real.add_one_le_exp (-(1 / 8) : ℝ)
          have h2 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 8 : ℝ)]
        linarith

/-- **The right form off the rays** (`Re w ≥ X₀`, `0 ≤ −Im w ≤ K₁ Re w`, `arg w < arg x/2`,
`−60° ≤ arg x ≤ 0`): `|C₀e^{−w²/(2t)}Ψ(w/(2πb))| ≤ 2e^{1 + 63π}·e^{Re(G₊(w)/t)}`. -/
theorem n77_q11_PhiR {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hneg : arg x ≤ 0) {X0 K1 : ℝ} (hX0 : 0 < X0) (hK1 : 0 ≤ K1)
    (hxs : 16 * (K1 + 1 / X0) * ‖x‖ ≤ 1) {w : ℂ} (hX : X0 ≤ w.re) (hY : w.im ≤ 0)
    (hK : -w.im ≤ K1 * w.re) (harw : arg w < arg x / 2) :
    ‖n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n62_s_Psi x (w / (2 * π * z9_b x))‖ ≤
      2 * Real.exp (1 + 63 * π) * Real.exp ((n49_GR w / n62_s_t x).re) := by
  have hpi := Real.pi_pos
  have hxr := n49_D_re_pos hx0 harg
  have hcone := n49_cone_of_arg harg
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hxim : x.im ≤ 0 := by
    have := Complex.arg_nonneg_iff (z := x)
    by_contra h; push_neg at h
    have h0 : 0 ≤ arg x := this.2 h.le
    have : arg x = 0 := le_antisymm hneg h0
    rw [Complex.arg_eq_zero_iff] at this
    rw [show x.im = 0 by linarith [this.1, h]] at h
    exact lt_irrefl _ h
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set b := z9_b x with hbdef
  set y := w / (2 * π * b) with hydef
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hX; simp at hX; linarith
  -- `y` on the line `e^{−iδ}ℝ`
  set δ := arg x / 2 - arg w
  set r := ‖w‖ / (2 * π * ‖b‖)
  have hy : y = (r : ℂ) * cexp (-((δ : ℂ) * I)) := by
    have hwe := Complex.norm_mul_exp_arg_mul_I w
    have hbe := Complex.norm_mul_exp_arg_mul_I b
    rw [hbdef, n54_s_arg_b hx0, ← hbdef] at hbe
    have hbn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hb).ne'
    have he : cexp (-((δ : ℂ) * I)) * cexp (((arg x / 2 : ℝ) : ℂ) * I) =
        cexp ((arg w : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; simp only [δ]; push_cast; ring
    rw [hydef]
    conv_lhs => rw [← hwe, ← hbe]
    have := Complex.exp_ne_zero (((arg x / 2 : ℝ) : ℂ) * I)
    rw [← he]
    simp only [r]
    push_cast
    field_simp
  have hδ0 : 0 < δ := by simp only [δ]; linarith
  have hargw : -(π / 2) < arg w := by
    have := (Complex.abs_arg_lt_pi_div_two_iff (z := w)).2 (Or.inl (by linarith))
    exact (abs_lt.1 this).1
  have hδ' : δ < π / 2 - |arg b| := by
    rw [hbdef, n54_s_arg_b hx0, abs_of_nonpos (by linarith)]
    simp only [δ]; linarith
  have hinv := n29_Psi_inversion hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx
    (δ := δ) hδ0 hδ' r
  rw [← hy] at hinv
  -- Lemma D at `−w`
  have hPsi := n77_m9_C_Psi (x := x) (-w) hb
  have hP := n77_q11_P_sub_one hx0 hcone hxim hX0 hK1 hxs hX hY hK
  rw [← hbdef] at hPsi
  have hmy : -y = -w / (2 * π * b) := by rw [hydef, neg_div]
  rw [← hmy] at hPsi
  set N := n29_N (-w)
  set w' := -w - 2 * π * I * N
  set P := n29_P x (-w) N
  have hPn : 1 / 2 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - P)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, norm_zero] at hPn; linarith
  -- Lemma F at `w' = −w − 2πiN` and at `0`
  have hwre : (-w).re ≤ 0 := by simp; linarith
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
  have hQ : cexp (-fadInt x w' (1 / 2)) * P ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hP0
  have hPsiy : n62_s_Psi x y = cexp (-fadInt x 0 (1 / 2)) ^ 2 * cexp (-(π * I * y ^ 2)) /
      (cexp (-fadInt x w' (1 / 2)) * P) := by
    rw [n62_s_Psi, eq_div_iff hQ, hinv]
  have hy2 : π * I * y ^ 2 = w ^ 2 / (2 * n62_s_t x) := by
    rw [hydef, n62_s_t, ← hb2]
    field_simp
    ring_nf
    rw [I_sq]
    try ring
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

end MockTheta.N77
