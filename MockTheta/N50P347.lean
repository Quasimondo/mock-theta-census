module

public import MockTheta.N50P348
public import MockTheta.Z8U
import Mathlib.Tactic

/-!
# v257 Lemma P347 (c) and (d): the saddle `u₊` and the height `σ`

Continues `N45P347.lean` (parts (a), (b) and of (c) the equation and `|Y₊| ≥ 1`), with the action
`S_θ = n50_p348_S` of `N50P348.lean` (the dilogarithm `V189.Li2c` on `ℂ ∖ [1, ∞)`; it agrees with
`N45.n45_S` for `Re u ≥ 0`). For `0 ≤ θ ≤ π`, `h = e^{iθ/2}`, `s = (4 + h²)^{1/2}`,
`M = (h + s)/2`, `Y₊ = hM` and `u₊ = ½·Log Y₊ = r* + iv*`:

* `n50_p347_arg`: `arg M ∈ [0, θ/2]`, so `θ/2 ≤ Arg Y₊ ≤ θ`; and `Arg Y₊ ≤ 2π/3` (from
  `|Y₊ + 1| = |Y₊|² ≥ |Y₊|`, i.e. `Re Y₊ ≥ −½`), so `v* ≤ π/3`, which is stronger than the
  `v* < 1.16` of the addendum;
* `n50_p347_S1_up`: `S_θ′(u₊) = 0`, and `n50_p347_S2_up`: `S_θ″(u₊) = −2(Y₊ + 2)/(Y₊ + 1)`;
* `n50_p347_max`: `ρ_{v*}(r) ≤ ρ_{v*}(r*)` for `r ≥ 0`;
* `n50_p347_sigma_deriv`: `σ′(θ) = −v*(θ)`; `σ(0) = π²/120` (from `U(log φ) = π²/60` of
  `Z8U.lean`), `σ(π) = −π²/6`, and the zero `θ_c`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N50

open MockTheta.V189 MockTheta.N45 MockTheta.Z8

/-! ### Arguments -/

lemma n50_p347_arg_nonpos {z : ℂ} (hre : 0 ≤ z.re) (him : z.im ≤ 0) : arg z ≤ 0 := by
  rw [arg_of_re_nonneg hre]
  exact Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg him (norm_nonneg _))

lemma n50_p347_arg_exp {φ : ℝ} (h1 : -π < φ) (h2 : φ ≤ π) : arg (cexp (φ * I)) = φ := by
  rw [Complex.exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h1, h2⟩

lemma n50_p347_h_re (θ : ℝ) : (n45_h θ).re = Real.cos (θ / 2) := by
  rw [n45_h, show (θ : ℂ) / 2 * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma n50_p347_h_im (θ : ℝ) : (n45_h θ).im = Real.sin (θ / 2) := by
  rw [n45_h, show (θ : ℂ) / 2 * I = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- `M = (h + s)/2`. -/
def n50_p347_M (θ : ℝ) : ℂ := (n45_h θ + n45_s θ) / 2

lemma n50_p347_Yp_eq (θ : ℝ) : n45_Yp θ = n45_h θ * n50_p347_M θ := by
  rw [n45_Yp, n50_p347_M]; ring

/-- The facts about `s = (4 + e^{iθ})^{1/2}` for `0 ≤ θ ≤ π`: `Re s > 0`, `Im s ≥ 0` and
`Im(h̄s) ≤ 0` (i.e. `arg s ≤ θ/2`). -/
lemma n50_p347_s {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    0 < (n45_s θ).re ∧ 0 ≤ (n45_s θ).im ∧ (starRingEnd ℂ (n45_h θ) * n45_s θ).im ≤ 0 := by
  set w := 4 + n45_h θ ^ 2 with hw
  have hwre : w.re = 4 + Real.cos θ := n45_w_re θ
  have hwim : w.im = Real.sin θ := n45_w_im θ
  have hc := Real.neg_one_le_cos θ
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hwre; simp at hwre; linarith
  obtain ⟨hre, him⟩ := n45_sqrt_re_im w hw0
  have hsθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  set α := arg w with hα
  have hα0 : 0 ≤ α := arg_nonneg_iff.2 (by rw [hwim]; exact hsθ)
  have hα1 : α ≤ π / 2 := arg_le_pi_div_two_iff.2 (Or.inl (by rw [hwre]; linarith))
  have hαθ : α ≤ θ := by
    rcases le_or_gt (π / 2) θ with hθ | hθ
    · linarith
    -- `arg(e^{−iθ}w) = α − θ ≤ 0`
    have he : arg (cexp ((-θ : ℝ) * I)) = -θ :=
      n50_p347_arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hz : cexp ((-θ : ℝ) * I) * w = 4 * cexp ((-θ : ℝ) * I) + 1 := by
      rw [hw, n45_h_sq, mul_add, ← Complex.exp_add,
        show ((-θ : ℝ) : ℂ) * I + θ * I = 0 by push_cast; ring, Complex.exp_zero]; ring
    have hzre : (cexp ((-θ : ℝ) * I) * w).re = 4 * Real.cos θ + 1 := by
      rw [hz]
      simp only [add_re, mul_re, one_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, re_ofNat, im_ofNat]
      ring
    have hzim : (cexp ((-θ : ℝ) * I) * w).im = -(4 * Real.sin θ) := by
      rw [hz]
      simp only [add_im, mul_im, one_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, re_ofNat, im_ofNat]
      ring
    have hcθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ.le⟩
    have hm := arg_mul (Complex.exp_ne_zero _) hw0 (by
      rw [he]; constructor <;> linarith [Real.pi_pos])
    have := n50_p347_arg_nonpos (z := cexp ((-θ : ℝ) * I) * w) (by rw [hzre]; linarith)
      (by rw [hzim]; linarith)
    rw [hm, he] at this
    linarith
  have hE := Real.exp_pos (Real.log ‖w‖ / 2)
  have hc2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs2 : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  refine ⟨by rw [n45_s, hre]; positivity, by rw [n45_s, him]; positivity, ?_⟩
  rw [mul_im, conj_re, conj_im, n50_p347_h_re, n50_p347_h_im, n45_s, hre, him]
  have key : Real.sin (α / 2 - θ / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub] at key
  nlinarith [mul_nonneg hE.le (by linarith : (0 : ℝ) ≤ -(Real.sin (α / 2) * Real.cos (θ / 2) -
    Real.cos (α / 2) * Real.sin (θ / 2)))]

/-- **The argument of `Y₊`.** For `0 ≤ θ ≤ π`: `Y₊ ≠ 0`, `θ/2 ≤ Arg Y₊ ≤ θ`, `Arg Y₊ ≤ 2π/3`,
and `Re Y₊ ≥ −½`. -/
theorem n50_p347_arg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    n45_Yp θ ≠ 0 ∧ θ / 2 ≤ arg (n45_Yp θ) ∧ arg (n45_Yp θ) ≤ θ ∧
      arg (n45_Yp θ) ≤ 2 * π / 3 ∧ -1 / 2 ≤ (n45_Yp θ).re := by
  obtain ⟨hsre, hsim, hcs⟩ := n50_p347_s h0 hπ
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  have hc2 : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hs2 : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  set M := n50_p347_M θ with hM
  have hMre : 0 < M.re := by
    rw [hM, n50_p347_M]; simp only [div_ofNat_re, add_re, n50_p347_h_re]; linarith
  have hMim : 0 ≤ M.im := by
    rw [hM, n50_p347_M]; simp only [div_ofNat_im, add_im, n50_p347_h_im]; linarith
  have hM0 : M ≠ 0 := fun h ↦ by rw [h] at hMre; simp at hMre
  have hh0 : n45_h θ ≠ 0 := Complex.exp_ne_zero _
  have hhh : starRingEnd ℂ (n45_h θ) * n45_h θ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, n45_norm_h]; simp
  have hcM : starRingEnd ℂ (n45_h θ) * M = (1 + starRingEnd ℂ (n45_h θ) * n45_s θ) / 2 := by
    rw [hM, n50_p347_M, mul_div_assoc', mul_add, hhh]
  have hcMre : 0 ≤ (starRingEnd ℂ (n45_h θ) * M).re := by
    rw [hcM]; simp only [div_ofNat_re, add_re, one_re]
    linarith [n45_re_conj_h_mul_s θ hθ]
  have hcMim : (starRingEnd ℂ (n45_h θ) * M).im ≤ 0 := by
    rw [hcM]; simp only [div_ofNat_im, add_im, one_im]; linarith
  have hargM0 : 0 ≤ arg M := arg_nonneg_iff.2 hMim
  have hargM1 : arg M ≤ π / 2 := arg_le_pi_div_two_iff.2 (Or.inl hMre.le)
  have hah : arg (n45_h θ) = θ / 2 := by
    rw [n45_h, show (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) by push_cast; ring]
    exact n50_p347_arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hach : arg (starRingEnd ℂ (n45_h θ)) = -(θ / 2) := by
    have : starRingEnd ℂ (n45_h θ) = cexp (((-(θ / 2)) : ℝ) * I) := by
      rw [n45_h, ← Complex.exp_conj]; congr 1
      rw [map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]; push_cast; ring
    rw [this]
    exact n50_p347_arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hm1 := arg_mul ((map_ne_zero _).2 hh0) hM0 (by
    rw [hach]; constructor <;> linarith [Real.pi_pos])
  have hargM2 : arg M ≤ θ / 2 := by
    have := n50_p347_arg_nonpos hcMre hcMim
    rw [hm1, hach] at this; linarith
  have hY := n50_p347_Yp_eq θ
  have hm2 := arg_mul hh0 hM0 (by rw [hah]; constructor <;> linarith [Real.pi_pos])
  have hY0 : n45_Yp θ ≠ 0 := by rw [hY]; exact mul_ne_zero hh0 hM0
  have hargY : arg (n45_Yp θ) = θ / 2 + arg M := by rw [hY, hm2, hah]
  -- `Re Y₊ ≥ −½` from `|Y₊ + 1| = |Y₊|²`
  have hn1 := n45_one_le_norm_Yp θ hθ
  have hnY : ‖n45_Yp θ + 1‖ = ‖n45_Yp θ‖ ^ 2 := by
    have := congrArg norm (n45_Yp_sq θ)
    rw [norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at this
    exact this.symm
  have hre : -1 / 2 ≤ (n45_Yp θ).re := by
    have e1 : ‖n45_Yp θ + 1‖ ^ 2 = ‖n45_Yp θ‖ ^ 2 + 2 * (n45_Yp θ).re + 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]; ring
    rw [hnY] at e1
    have h2 : 1 ≤ ‖n45_Yp θ‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by positivity : (0 : ℝ) ≤ ‖n45_Yp θ‖ ^ 2)]
  refine ⟨hY0, by rw [hargY]; linarith, by rw [hargY]; linarith, ?_, hre⟩
  -- `cos(Arg Y₊) = Re Y₊/|Y₊| ≥ −½`
  by_contra hn
  rw [not_le] at hn
  have hcos : Real.cos (arg (n45_Yp θ)) < Real.cos (2 * π / 3) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (arg_le_pi _) hn
  rw [Complex.cos_arg hY0, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three] at hcos
  have hpos : 0 < ‖n45_Yp θ‖ := by linarith
  rw [div_lt_iff₀ hpos] at hcos
  nlinarith

/-! ### `S_θ′`, `S_θ″` and the saddle -/

/-- `S_θ′(u) = −2u + iθ + Log(1 + e^{−2u})`. -/
def n50_p347_S1 (θ : ℝ) (u : ℂ) : ℂ := -2 * u + I * θ + Complex.log (1 + cexp (-2 * u))

/-- `S_θ′ = n50_p347_S1` wherever `1 + e^{−2u}` is in the slit plane. -/
theorem n50_p347_hasDerivAt_S (θ : ℝ) {u : ℂ} (hu : 1 + cexp (-2 * u) ∈ slitPlane) :
    HasDerivAt (n50_p348_S θ) (n50_p347_S1 θ u) u := by
  have hmem : -cexp (-2 * u) ∈ Uslit := by
    change 1 - -cexp (-2 * u) ∈ slitPlane; rwa [sub_neg_eq_add]
  have hz0 : -cexp (-2 * u) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hdz : HasDerivAt (fun w : ℂ ↦ -cexp (-2 * w)) (2 * cexp (-2 * u)) u := by
    have h := ((hasDerivAt_id u).const_mul (-2 : ℂ)).cexp.neg
    simp only [id, mul_one] at h
    convert h using 1; ring
  have hLi := (hasDerivAt_Li2c hmem).comp u hdz
  have h1 : HasDerivAt (fun w : ℂ ↦ -w ^ 2 + I * θ * w) (-(2 * u) + I * θ) u := by
    have := ((hasDerivAt_pow 2 u).neg).add ((hasDerivAt_id u).const_mul (I * θ))
    convert this using 1
    · funext w; simp
    · simp
  have h2 := (hLi.add_const ((π ^ 2 / 12 : ℝ) : ℂ)).div_const 2
  convert h1.add h2 using 1
  · funext w; simp only [n50_p348_S, Function.comp, Pi.add_apply]
  · rw [fL_eq hz0, n50_p347_S1, sub_neg_eq_add]
    field_simp

/-- `S_θ″(u) = −2 − 2/(e^{2u} + 1)`. -/
theorem n50_p347_hasDerivAt_S1 (θ : ℝ) {u : ℂ} (hu : 1 + cexp (-2 * u) ∈ slitPlane) :
    HasDerivAt (n50_p347_S1 θ) (-2 - 2 / (cexp (2 * u) + 1)) u := by
  have hd : HasDerivAt (fun w : ℂ ↦ 1 + cexp (-2 * w)) (cexp (-2 * u) * (-2)) u := by
    have := (((hasDerivAt_id u).const_mul (-2 : ℂ)).cexp).const_add 1
    simpa using this
  have hl := hd.clog hu
  have := (((hasDerivAt_id u).const_mul (-2 : ℂ)).add_const (I * θ)).add hl
  convert this using 1
  · funext w; simp [n50_p347_S1]
  · have h0 : 1 + cexp (-2 * u) ≠ 0 := slitPlane_ne_zero hu
    have he : cexp (2 * u) * cexp (-2 * u) = 1 := by rw [← Complex.exp_add]; simp
    have h1 : cexp (2 * u) + 1 = cexp (2 * u) * (1 + cexp (-2 * u)) := by
      linear_combination -he
    have h2 : cexp (2 * u) + 1 ≠ 0 := by
      rw [h1]; exact mul_ne_zero (Complex.exp_ne_zero _) h0
    have h3 : 2 / (cexp (2 * u) + 1) = cexp (-2 * u) * 2 / (1 + cexp (-2 * u)) := by
      rw [h1, div_eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) h0) h0]
      linear_combination (-2 * (1 + cexp (-2 * u))) * he
    rw [h3]; ring

/-- `u₊(θ) = ½·Log Y₊(θ)`. -/
def n50_p347_up (θ : ℝ) : ℂ := Complex.log (n45_Yp θ) / 2

lemma n50_p347_up_re (θ : ℝ) : (n50_p347_up θ).re = Real.log ‖n45_Yp θ‖ / 2 := by
  simp [n50_p347_up, Complex.log_re]

lemma n50_p347_up_im (θ : ℝ) : (n50_p347_up θ).im = arg (n45_Yp θ) / 2 := by
  simp [n50_p347_up, Complex.log_im]

/-- `1 + e^{−2u₊} = Y₊e^{−iθ} = exp(Log Y₊ − iθ)`, in the slit plane, with logarithm
`Log Y₊ − iθ`. -/
lemma n50_p347_one_add {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    1 + cexp (-2 * n50_p347_up θ) ∈ slitPlane ∧
      Complex.log (1 + cexp (-2 * n50_p347_up θ)) = Complex.log (n45_Yp θ) - θ * I := by
  obtain ⟨hY0, ha1, ha2, -, -⟩ := n50_p347_arg h0 hπ
  have hY := n45_Yp_sq θ
  have he0 : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hee : cexp (θ * I) * cexp (-(θ * I)) = 1 := by rw [← Complex.exp_add]; simp
  have e1 : 1 + cexp (-2 * n50_p347_up θ) = cexp (Complex.log (n45_Yp θ) - θ * I) := by
    rw [Complex.exp_sub, Complex.exp_log hY0, n50_p347_up,
      show -2 * (Complex.log (n45_Yp θ) / 2) = -Complex.log (n45_Yp θ) by ring,
      Complex.exp_neg, Complex.exp_log hY0]
    field_simp
    linear_combination -hY
  have him : (Complex.log (n45_Yp θ) - θ * I).im = arg (n45_Yp θ) - θ := by
    simp [Complex.log_im]
  have hl : Complex.log (cexp (Complex.log (n45_Yp θ) - θ * I)) =
      Complex.log (n45_Yp θ) - θ * I :=
    Complex.log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])
  refine ⟨?_, by rw [e1, hl]⟩
  rw [e1, mem_slitPlane_iff_arg]
  refine ⟨fun h ↦ ?_, Complex.exp_ne_zero _⟩
  have := congrArg Complex.im hl
  rw [Complex.log_im, h, him] at this
  linarith [Real.pi_pos]

/-- `S_θ′(u₊) = 0`. -/
theorem n50_p347_S1_up {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    n50_p347_S1 θ (n50_p347_up θ) = 0 := by
  rw [n50_p347_S1, (n50_p347_one_add h0 hπ).2, n50_p347_up]; ring

/-- `S_θ″(u₊) = −2(Y₊ + 2)/(Y₊ + 1)`. -/
theorem n50_p347_S2_up {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    HasDerivAt (n50_p347_S1 θ) (-2 * (n45_Yp θ + 2) / (n45_Yp θ + 1)) (n50_p347_up θ) := by
  obtain ⟨hY0, -, -, -, hre⟩ := n50_p347_arg h0 hπ
  have h1 : n45_Yp θ + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have he : cexp (2 * n50_p347_up θ) = n45_Yp θ := by
    rw [n50_p347_up, show 2 * (Complex.log (n45_Yp θ) / 2) = Complex.log (n45_Yp θ) by ring,
      Complex.exp_log hY0]
  convert n50_p347_hasDerivAt_S1 θ (n50_p347_one_add h0 hπ).1 using 1
  rw [he]; field_simp; ring

/-! ### The line through the saddle -/

/-- `ρ_v(r) = Re S_θ(r + iv)` with the dilogarithm `Li2c`. -/
def n50_p347_rho (θ v r : ℝ) : ℝ := (n50_p348_S θ (r + v * I)).re

lemma n50_p347_slit_line {v r : ℝ} (hv : |v| ≤ 1.25) (hr : 0 ≤ r) :
    1 + cexp (-2 * ((r : ℂ) + v * I)) ∈ slitPlane := by
  left
  have hc := n45_cos_two_v_ge hv
  have e : (1 + cexp (-2 * ((r : ℂ) + v * I))).re = 1 + Real.exp (-2 * r) * Real.cos (2 * v) := by
    rw [show -2 * ((r : ℂ) + v * I) = ((-2 * r : ℝ) : ℂ) + ((-(2 * v)) : ℝ) * I by
      push_cast; ring, add_re, Complex.exp_re]
    simp [Real.cos_neg]
  rw [e]
  have h1 : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-2 * r)
  nlinarith

lemma n50_p347_g_eq (θ v r : ℝ) : n45_g v r = (n50_p347_S1 θ (r + v * I)).re := by
  have hn := n45_normSq_one_add_exp r v
  unfold n45_g
  rw [← hn, Real.log_pow, n50_p347_S1, add_re, add_re, Complex.log_re]
  simp

/-- **(b)** with `r ≥ 0`: `ρ_v′(r) = g_v(r)` for `|v| ≤ 1.25` and `r ≥ 0`. -/
theorem n50_p347_hasDerivAt_rho (θ : ℝ) {v r : ℝ} (hv : |v| ≤ 1.25) (hr : 0 ≤ r) :
    HasDerivAt (n50_p347_rho θ v) (n45_g v r) r := by
  have h2 : HasDerivAt (fun w : ℂ ↦ n50_p348_S θ (w + v * I)) (n50_p347_S1 θ (r + v * I))
      (r : ℂ) :=
    HasDerivAt.comp_add_const (r : ℂ) (v * I) (n50_p347_hasDerivAt_S θ (n50_p347_slit_line hv hr))
  rw [n50_p347_g_eq θ]
  exact h2.real_of_complex

lemma n50_p347_up_bounds {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    0 ≤ (n50_p347_up θ).re ∧ θ / 4 ≤ (n50_p347_up θ).im ∧ (n50_p347_up θ).im ≤ θ / 2 ∧
      (n50_p347_up θ).im ≤ π / 3 := by
  obtain ⟨-, ha1, ha2, ha3, -⟩ := n50_p347_arg h0 hπ
  have hn1 := n45_one_le_norm_Yp θ (abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩)
  rw [n50_p347_up_re, n50_p347_up_im]
  exact ⟨by have := Real.log_nonneg hn1; linarith, by linarith, by linarith, by linarith⟩

/-- **The maximum on the line** `Im u = v*`: `ρ_{v*}(r) ≤ ρ_{v*}(r*)` for `r ≥ 0`. -/
theorem n50_p347_max {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) {r : ℝ} (hr : 0 ≤ r) :
    n50_p347_rho θ (n50_p347_up θ).im r ≤ n50_p347_rho θ (n50_p347_up θ).im (n50_p347_up θ).re
    := by
  obtain ⟨hr0, hv0, -, hv3⟩ := n50_p347_up_bounds h0 hπ
  set v := (n50_p347_up θ).im
  set rs := (n50_p347_up θ).re
  have hv : |v| ≤ 1.25 := by
    rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_d2]
  have hgs : n45_g v rs = 0 := by
    rw [n50_p347_g_eq θ, show (rs : ℂ) + v * I = n50_p347_up θ from Complex.re_add_im _,
      n50_p347_S1_up h0 hπ, zero_re]
  have hanti : StrictAntiOn (n45_g v) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun x _ ↦ (n45_g_deriv hv x).1.continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(n45_g_deriv hv x).1.deriv]
    linarith [(n45_g_deriv hv x).2 (le_of_lt hx)]
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (n50_p347_rho θ v) (n45_g v x) x :=
    fun x hx ↦ n50_p347_hasDerivAt_rho θ hv hx
  have hc : ∀ a b : ℝ, 0 ≤ a → ContinuousOn (n50_p347_rho θ v) (Icc a b) := fun a b ha x hx ↦
    (hd x (ha.trans hx.1)).continuousAt.continuousWithinAt
  rcases lt_trichotomy r rs with h | h | h
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (n50_p347_rho θ v) (n45_g v) h
      (hc r rs hr) (fun x hx ↦ hd x (hr.trans hx.1.le))
    have : 0 < n45_g v ξ := by
      rw [← hgs]; exact hanti (show (0 : ℝ) ≤ ξ from hr.trans hξ.1.le) hr0 hξ.2
    rw [hξd, lt_div_iff₀ (by linarith)] at this
    linarith
  · rw [h]
  · obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (n50_p347_rho θ v) (n45_g v) h
      (hc rs r hr0) (fun x hx ↦ hd x (hr0.trans hx.1.le))
    have : n45_g v ξ < 0 := by
      rw [← hgs]; exact hanti hr0 (show (0 : ℝ) ≤ ξ from hr0.trans hξ.1.le) hξ.1
    rw [hξd, div_lt_iff₀ (by linarith)] at this
    linarith

/-! ### The height `σ` -/

/-- `σ(θ) = Re S_θ(u₊(θ))`. -/
def n50_p347_sigma (θ : ℝ) : ℝ := (n50_p348_S θ (n50_p347_up θ)).re

/-- `P(z) = z(z + (4 + z²)^{1/2})/2`, so that `Y₊(θ) = P(e^{iθ/2})`. -/
def n50_p347_P (z : ℂ) : ℂ := z * (z + (4 + z ^ 2) ^ (2⁻¹ : ℂ)) / 2

lemma n50_p347_Y_slit {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : n45_Yp θ ∈ slitPlane := by
  obtain ⟨hY0, -, -, ha3, -⟩ := n50_p347_arg h0 hπ
  rw [mem_slitPlane_iff_arg]
  exact ⟨fun h ↦ by rw [h] at ha3; linarith [Real.pi_pos], hY0⟩

/-- `u₊` is differentiable in `θ` on `[0, π]`. -/
theorem n50_p347_up_hasDerivAt {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∃ u' : ℂ, HasDerivAt n50_p347_up u' θ := by
  have hh : HasDerivAt n45_h (cexp (θ / 2 * I) * (1 / 2 * I)) θ := by
    have := (((hasDerivAt_id θ).ofReal_comp.div_const 2).mul_const I).cexp
    convert this using 1
    · funext x; simp [n45_h]
    · simp
  have hw : 4 + n45_h θ ^ 2 ∈ slitPlane :=
    Or.inl (by rw [n45_w_re]; linarith [Real.neg_one_le_cos θ])
  have hs : DifferentiableAt ℂ (fun z : ℂ ↦ (4 + z ^ 2) ^ (2⁻¹ : ℂ)) (n45_h θ) :=
    ((differentiableAt_id.pow 2).const_add 4).cpow (differentiableAt_const _) hw
  have hP : DifferentiableAt ℂ n50_p347_P (n45_h θ) := by
    unfold n50_p347_P
    exact ((differentiableAt_id.mul (differentiableAt_id.add hs)).div_const 2)
  have hYs : n50_p347_P (n45_h θ) ∈ slitPlane := n50_p347_Y_slit h0 hπ
  have hQ : DifferentiableAt ℂ (fun z ↦ Complex.log (n50_p347_P z) / 2) (n45_h θ) :=
    (hP.clog hYs).div_const 2
  exact ⟨_, hQ.hasDerivAt.comp θ hh⟩

/-- **(d)** `σ′(θ) = −v*(θ)` on `[0, π]`. -/
theorem n50_p347_sigma_deriv {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    HasDerivAt n50_p347_sigma (-(n50_p347_up θ).im) θ := by
  obtain ⟨u', hu'⟩ := n50_p347_up_hasDerivAt h0 hπ
  have hS0 := n50_p347_hasDerivAt_S 0 (n50_p347_one_add h0 hπ).1
  have h2 : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ) * n50_p347_up t)
      (I * n50_p347_up θ + I * θ * u') θ := by
    have := ((hasDerivAt_id θ).ofReal_comp.const_mul I).mul hu'
    convert this using 1
    · funext t; simp
    · simp
  have hF := (hS0.comp θ hu').add h2
  have hval : n50_p347_S1 0 (n50_p347_up θ) * u' + (I * n50_p347_up θ + I * θ * u') =
      I * n50_p347_up θ := by
    have h1 := n50_p347_S1_up h0 hπ
    have e : n50_p347_S1 θ (n50_p347_up θ) = n50_p347_S1 0 (n50_p347_up θ) + I * θ := by
      simp only [n50_p347_S1]; push_cast; ring
    linear_combination u' * h1 - u' * e
  rw [hval] at hF
  have := reCLM.hasFDerivAt.comp_hasDerivAt θ hF
  convert this using 1
  · funext t
    simp only [n50_p347_sigma, Function.comp, reCLM_apply, n50_p348_S, Pi.add_apply]
    push_cast; ring_nf
  · simp

lemma n50_p347_up_continuousOn : ContinuousOn (fun θ ↦ (n50_p347_up θ).im) (Icc 0 π) :=
  fun _θ hθ ↦ (Complex.continuous_im.continuousAt.comp
    (n50_p347_up_hasDerivAt hθ.1 hθ.2).choose_spec.continuousAt).continuousWithinAt

lemma n50_p347_sigma_continuousOn : ContinuousOn n50_p347_sigma (Icc 0 π) :=
  fun _θ hθ ↦ (n50_p347_sigma_deriv hθ.1 hθ.2).continuousAt.continuousWithinAt

/-- `σ(0) = π²/120`. -/
theorem n50_p347_sigma_zero : n50_p347_sigma 0 = π ^ 2 / 120 := by
  have hs : n45_s 0 = ((√5 : ℝ) : ℂ) := by
    rw [n45_s, n45_h, Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
    push_cast; norm_num
  have hY : n45_Yp 0 = ((Real.goldenRatio : ℝ) : ℂ) := by
    rw [n45_Yp, hs, n45_h]; push_cast; simp
  have hu : n50_p347_up 0 = (z8_Xs : ℂ) / 2 := by
    rw [n50_p347_up, hY, z8_Xs, ofReal_log Real.goldenRatio_pos.le]
  have key : n50_p348_S 0 (n50_p347_up 0) = z8_U z8_Xs / 2 := by
    rw [hu, n50_p348_S, z8_U]
    push_cast; ring_nf
  rw [n50_p347_sigma, key, z8_U_Xs,
    show ((π ^ 2 / 60 : ℝ) : ℂ) / 2 = ((π ^ 2 / 120 : ℝ) : ℂ) by push_cast; ring, ofReal_re]

/-- `σ(π) = −π²/6`. -/
theorem n50_p347_sigma_pi : n50_p347_sigma π = -(π ^ 2 / 6) := by
  have hs : n45_s π = ((√3 : ℝ) : ℂ) := by
    rw [n45_s, n45_h, Complex.exp_pi_div_two_mul_I, Real.sqrt_eq_rpow,
      ofReal_cpow (by norm_num)]
    push_cast; norm_num
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hY : n45_Yp π = cexp (((2 * π / 3 : ℝ) : ℂ) * I) := by
    rw [n45_Yp, hs, n45_h, Complex.exp_pi_div_two_mul_I, Complex.exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp; ring
  have hu : n50_p347_up π = ((π / 3 : ℝ) : ℂ) * I := by
    rw [n50_p347_up, hY, Complex.log_exp (by simp; linarith [Real.pi_pos])
      (by simp; linarith [Real.pi_pos])]
    push_cast; ring
  have hsl := (n50_p347_one_add Real.pi_pos.le le_rfl |>.1)
  have h1 : -cexp (-2 * n50_p347_up π) ≠ 1 := fun h ↦
    slitPlane_ne_zero hsl (by linear_combination -h)
  rw [n50_p347_sigma, n50_p348_S_eq_n45_S π (by rw [hu]; simp) h1, hu,
    (N45.n45_P347_a π (v := π / 3) (by positivity) (by linarith [Real.pi_pos])).1]
  ring

/-- **(d)** `σ` is strictly decreasing on `[0, π]` and has exactly one zero `θ_c ∈ (0, π)`, with
`σ > 0` on `[0, θ_c)` and `σ < 0` on `(θ_c, π]`. -/
theorem n50_p347_theta_c :
    StrictAntiOn n50_p347_sigma (Icc 0 π) ∧
    ∃ θc ∈ Ioo 0 π, n50_p347_sigma θc = 0 ∧
      (∀ θ ∈ Icc 0 π, θ < θc → 0 < n50_p347_sigma θ) ∧
      (∀ θ ∈ Icc 0 π, θc < θ → n50_p347_sigma θ < 0) := by
  have hanti : StrictAntiOn n50_p347_sigma (Icc 0 π) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 π) n50_p347_sigma_continuousOn
      fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    rw [(n50_p347_sigma_deriv hθ.1.le hθ.2.le).deriv]
    linarith [(n50_p347_up_bounds hθ.1.le hθ.2.le).2.1, hθ.1]
  refine ⟨hanti, ?_⟩
  have hmem : (0 : ℝ) ∈ Ioo (n50_p347_sigma π) (n50_p347_sigma 0) := by
    rw [n50_p347_sigma_zero, n50_p347_sigma_pi]
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨θc, hθc, hz⟩ :=
    intermediate_value_Ioo' Real.pi_pos.le n50_p347_sigma_continuousOn hmem
  have hθc' : θc ∈ Icc 0 π := ⟨hθc.1.le, hθc.2.le⟩
  refine ⟨θc, hθc, hz, fun θ hθ hlt ↦ ?_, fun θ hθ hlt ↦ ?_⟩
  · rw [← hz]; exact hanti hθ hθc' hlt
  · rw [← hz]; exact hanti hθc' hθ hlt

/-! ### The whole lemma -/

/-- **v257 Lemma P347.** For `0 ≤ θ ≤ π`:
(a) `Re S_θ(±iv) = (3/2)v² ∓ θv` for `0 ≤ v ≤ π/2`.
(b) For `|v| ≤ 1.25`, `r ≥ 0`: `ρ_v′(r) = g_v(r) = −2r + ½·log(1 + 2e^{−2r}cos 2v + e^{−4r})`
(independent of `θ`) and `ρ_v″(r) = g_v′(r) ≤ −0.13`; for `|v| = π/3`, `ρ_v′(r) ≤ 0`.
(c) `Y₊² = e^{iθ}(Y₊ + 1)`, `|Y₊| ≥ 1` with equality only for `θ = π`, `θ/2 ≤ Arg Y₊ ≤ θ`;
`u₊ = ½·Log Y₊ = r* + iv*` has `r* ≥ 0`, `θ/4 ≤ v* ≤ θ/2`, `v* ≤ π/3 < 1.16`, `u₊ ∈ D`,
`S_θ′(u₊) = 0`, `S_θ″(u₊) = −2(Y₊ + 2)/(Y₊ + 1)`, and `ρ_{v*}` has its maximum over `r ≥ 0` at
`r*`. (d) `σ(θ) = Re S_θ(u₊(θ))` has `σ′ = −v* ≤ −θ/4` (continuous) on `[0, π]`,
`σ(0) = π²/120`, `σ(π) = −π²/6`, and exactly one zero `θ_c ∈ (0, π)`, `σ > 0` on `[0, θ_c)`,
`σ < 0` on `(θ_c, π]`.

[formalises: v257 Lemma P347]

Scope: (a) is stated for the power-series action `N45.n45_S` (as in `N45P347.lean`; at
`v = π/2` the point `iπ/2` is outside the domain `D` of the dilogarithm `Li2c`, but the series
converges there); (b)–(d) use `S_θ = n50_p348_S` with the principal dilogarithm `V189.Li2c`
on `ℂ ∖ [1, ∞)`, which agrees with `n45_S` for `Re u ≥ 0` (`n50_p348_S_eq_n45_S`), and
`ρ_v = n50_p347_rho`. In (b) `ρ_v″` is the derivative of the closed form `g_v = n45_g` of `ρ_v′`.
`S_θ″(u₊)` is the derivative at `u₊` of `S_θ′ = n50_p347_S1`, which is the derivative of `S_θ`
on a neighbourhood of `u₊`. The bound `v* < 1.16` is improved to `v* ≤ π/3` (from
`|Y₊ + 1| = |Y₊|²`), and `θ/4 ≤ v*` is proved for `0 ≤ θ ≤ π`. The value
`θ_c = 0.674599…` is not formalised. -/
theorem n50_lemmaP347 :
    (∀ θ ∈ Icc 0 π,
      (∀ v : ℝ, 0 ≤ v → v ≤ π / 2 → (N45.n45_S θ (v * I)).re = 3 / 2 * v ^ 2 - θ * v ∧
        (N45.n45_S θ (-(v * I))).re = 3 / 2 * v ^ 2 + θ * v) ∧
      (∀ v : ℝ, |v| ≤ 1.25 → ∀ r : ℝ, 0 ≤ r →
        HasDerivAt (n50_p347_rho θ v) (n45_g v r) r ∧ HasDerivAt (n45_g v) (n45_gd v r) r ∧
          n45_gd v r ≤ -0.13) ∧
      (∀ v : ℝ, |v| = π / 3 → ∀ r : ℝ, 0 ≤ r →
        HasDerivAt (n50_p347_rho θ v) (n45_g v r) r ∧ n45_g v r ≤ 0) ∧
      n45_Yp θ ^ 2 = cexp (θ * I) * (n45_Yp θ + 1) ∧ 1 ≤ ‖n45_Yp θ‖ ∧
      (‖n45_Yp θ‖ = 1 → θ = π) ∧ θ / 2 ≤ arg (n45_Yp θ) ∧ arg (n45_Yp θ) ≤ θ ∧
      0 ≤ (n50_p347_up θ).re ∧ θ / 4 ≤ (n50_p347_up θ).im ∧ (n50_p347_up θ).im ≤ θ / 2 ∧
      (n50_p347_up θ).im ≤ π / 3 ∧ (n50_p347_up θ).im < 1.16 ∧
      |(n50_p347_up θ).im| < π / 2 ∧
      HasDerivAt (n50_p348_S θ) 0 (n50_p347_up θ) ∧
      (∀ᶠ u in 𝓝 (n50_p347_up θ), HasDerivAt (n50_p348_S θ) (n50_p347_S1 θ u) u) ∧
      HasDerivAt (n50_p347_S1 θ) (-2 * (n45_Yp θ + 2) / (n45_Yp θ + 1)) (n50_p347_up θ) ∧
      (∀ r : ℝ, 0 ≤ r → n50_p347_rho θ (n50_p347_up θ).im r ≤
        n50_p347_rho θ (n50_p347_up θ).im (n50_p347_up θ).re) ∧
      HasDerivAt n50_p347_sigma (-(n50_p347_up θ).im) θ ∧
      -(n50_p347_up θ).im ≤ -(θ / 4)) ∧
    ContinuousOn (fun θ ↦ (n50_p347_up θ).im) (Icc 0 π) ∧
    n50_p347_sigma 0 = π ^ 2 / 120 ∧ n50_p347_sigma π = -(π ^ 2 / 6) ∧
    ∃ θc ∈ Ioo 0 π, n50_p347_sigma θc = 0 ∧
      (∀ θ ∈ Icc 0 π, θ < θc → 0 < n50_p347_sigma θ) ∧
      (∀ θ ∈ Icc 0 π, θc < θ → n50_p347_sigma θ < 0) := by
  refine ⟨fun θ hθ ↦ ?_, n50_p347_up_continuousOn, n50_p347_sigma_zero, n50_p347_sigma_pi,
    n50_p347_theta_c.2⟩
  obtain ⟨h0, hπ⟩ := hθ
  have hθa : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ⟩
  obtain ⟨-, ha1, ha2, -, -⟩ := n50_p347_arg h0 hπ
  obtain ⟨hr0, hv1, hv2, hv3⟩ := n50_p347_up_bounds h0 hπ
  have hsl := (n50_p347_one_add h0 hπ).1
  have hS := n50_p347_hasDerivAt_S θ hsl
  rw [n50_p347_S1_up h0 hπ] at hS
  have hopen : IsOpen {u : ℂ | 1 + cexp (-2 * u) ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  have hπ3 : π / 3 ≤ 1.25 := by linarith [Real.pi_lt_d2]
  refine ⟨fun v h1 h2 ↦ N45.n45_P347_a θ h1 h2, fun v hv r hr ↦ ?_, fun v hv r hr ↦ ?_,
    n45_Yp_sq θ, n45_one_le_norm_Yp θ hθa, n45_norm_Yp_eq_one h0 hπ, ha1, ha2, hr0, hv1, hv2,
    hv3, by linarith [Real.pi_lt_d2], by
      rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos], hS,
    Filter.mem_of_superset (hopen.mem_nhds hsl) fun u hu ↦
      n50_p347_hasDerivAt_S θ hu, n50_p347_S2_up h0 hπ,
    fun r hr ↦ n50_p347_max h0 hπ hr, n50_p347_sigma_deriv h0 hπ, by linarith⟩
  · obtain ⟨h1, h2⟩ := n45_g_deriv hv r
    exact ⟨n50_p347_hasDerivAt_rho θ hv hr, h1, h2 hr⟩
  · exact ⟨n50_p347_hasDerivAt_rho θ (by rw [hv]; exact hπ3) hr, n45_g_third hv hr⟩

end MockTheta.N50
