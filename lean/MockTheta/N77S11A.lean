module

public import MockTheta.N77S10Ray
public import MockTheta.N74FL1
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# v281 Lemma P389 (1a): the heights on `Γ₋` and `Γ₊`

`E_ε(Z) = sin ε·Re Z − cos ε·Im Z` (`n77_s11_E`), so that `|e^{Z/t}| = e^{E_ε(Z)/|t|}` for
`arg x = ε`, `t = −2πix`. With `w₊ = 2πi/3`, `V(w) = −w²/4 − Li₂(−e^w)` and its continuation
`V₊(w) = w²/4 + π²/6 + Li₂(−e^{−w})`:

* on `Γ₋ = {r + 2πi/3 : r ≤ 0}`, `Im V(r + w₊) − Im V(w₊) ≥ 0.3374·min(r², |r|)`
  (`n77_s11_left_im`), from `Im V′(w₊ + r) = arg(cosh(r/2) + i√3 sinh(r/2))
  ≤ √3(r/2 − r³/6)` (`arctan y ≥ y − y³/3`, `tanh u ≥ u − u³/3`);
* on `Γ₊ = {w₊ + u(1 + i) : u ≥ 0}`, `Im V₊` increases (`(Im V₊)″ = (1 − |ζ|²)/|1 + ζ|²`,
  `ζ = e^{−w}`) and `Re V₊(w) − Re V₊(w₊) ≤ −0.37(πu²/6 − u³/6)` on `[0, π/3]`,
  `≤ −0.1416 − (u − π/3)/10` beyond (`n77_s11_right_re`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 QSeries.Analytic MockTheta.N74

/-- `E_ε(Z) = sin ε·Re Z − cos ε·Im Z`. -/
def n77_s11_E (ε : ℝ) (Z : ℂ) : ℝ := Real.sin ε * Z.re - Real.cos ε * Z.im

/-! ### Elementary bounds -/

lemma n77_s11_sinh_le {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y :=
    fun y ↦ by
      exact (((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub
        (Real.hasDerivAt_sinh y)).congr_deriv (by ring)
  have hm : MonotoneOn (fun y ↦ y * Real.cosh y - Real.sinh y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.2 (le_of_lt hy))
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp at this
  linarith

lemma n77_s11_sinh_ge {u : ℝ} (hu : 0 ≤ u) : (u - u ^ 3 / 3) * Real.cosh u ≤ Real.sinh u := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ Real.sinh y - (y - y ^ 3 / 3) * Real.cosh y)
      (y ^ 2 * Real.cosh y - (y - y ^ 3 / 3) * Real.sinh y) y := fun y ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 3) (1 - y ^ 2) y :=
      ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv
        (by norm_num <;> ring)
    have := (Real.hasDerivAt_sinh y).sub (h1.mul (Real.hasDerivAt_cosh y))
    convert this using 1; ring
  have hm : MonotoneOn (fun y ↦ Real.sinh y - (y - y ^ 3 / 3) * Real.cosh y) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    have hy0 : 0 ≤ y := le_of_lt hy
    have h1 := n77_s11_sinh_le hy0
    have h2 : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.2 hy0
    have h3 : 0 ≤ y ^ 3 / 3 * Real.sinh y := by positivity
    nlinarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp at this
  linarith

lemma n77_s11_arctan_ge {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 / 3 ≤ Real.arctan y := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z ↦ Real.arctan z - (z - z ^ 3 / 3))
      (1 / (1 + z ^ 2) - (1 - z ^ 2)) z := fun z ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 3 / 3) (1 - z ^ 2) z :=
      ((hasDerivAt_id' z).sub ((hasDerivAt_pow 3 z).div_const 3)).congr_deriv
        (by norm_num <;> ring)
    exact (Real.hasDerivAt_arctan z).sub h1
  have hm : MonotoneOn (fun z ↦ Real.arctan z - (z - z ^ 3 / 3)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) fun z _ ↦ ?_
    rw [(hd z).deriv]
    have hp : 0 < 1 + z ^ 2 := by positivity
    rw [div_sub' hp.ne', le_div_iff₀ hp]
    nlinarith [sq_nonneg (z ^ 2)]
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp at this
  linarith

lemma n77_s11_sqrt3 : 1.732 ≤ √3 ∧ √3 ≤ 1.7321 := n74_f_sqrt3

/-! ### `Γ₋`: the imaginary part -/

/-- `arg z(r) = −arctan(√3·sinh u/cosh u)`, `u = −r/2`, for `r ≤ 0`. -/
lemma n77_s11_arg_z (r : ℝ) :
    arg (n74_f_z r) = Real.arctan (√3 * Real.sinh (r / 2) / Real.cosh (r / 2)) := by
  have hre : 0 < (n74_f_z r).re := by rw [n74_f_z_re]; exact Real.cosh_pos _
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [abs_lt] at h
  rw [← Real.arctan_tan h.1 h.2, Complex.tan_arg, n74_f_z_re, n74_f_z_im]

/-- `arg z(r) ≤ √3(r/2 − r³/6)` for `r ≤ 0`. -/
lemma n77_s11_arg_z_le {r : ℝ} (hr : r ≤ 0) : arg (n74_f_z r) ≤ √3 * (r / 2 - r ^ 3 / 6) := by
  set u := -(r / 2) with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hc := Real.cosh_pos u
  have h1 := n77_s11_sinh_le hu0
  have h2 := n77_s11_sinh_ge hu0
  set T := Real.sinh u / Real.cosh u with hT
  have hT1 : T ≤ u := by rw [hT, div_le_iff₀ hc]; linarith
  have hT2 : u - u ^ 3 / 3 ≤ T := by rw [hT, le_div_iff₀ hc]; linarith
  have hT0 : 0 ≤ T := div_nonneg (Real.sinh_nonneg_iff.2 hu0) hc.le
  have e : √3 * Real.sinh (r / 2) / Real.cosh (r / 2) = -(√3 * T) := by
    rw [show r / 2 = -u by rw [hu]; ring, Real.sinh_neg, Real.cosh_neg, hT]; ring
  rw [n77_s11_arg_z, e, Real.arctan_neg]
  have hy : 0 ≤ √3 * T := mul_nonneg (Real.sqrt_nonneg _) hT0
  have ha := n77_s11_arctan_ge hy
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e2 : (√3 * T) ^ 3 / 3 = √3 * T ^ 3 := by
    rw [mul_pow, show √3 ^ 3 = √3 ^ 2 * √3 by ring, h3]; ring
  rw [e2] at ha
  have hT3 : T ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hT0 hT1 3
  have hs := Real.sqrt_nonneg 3
  have key : √3 * (u - u ^ 3 / 3) - √3 * u ^ 3 ≤ √3 * T - √3 * T ^ 3 := by
    have := mul_le_mul_of_nonneg_left hT2 hs
    have := mul_le_mul_of_nonneg_left hT3 hs
    linarith
  have e3 : √3 * (r / 2 - r ^ 3 / 6) = -(√3 * (u - u ^ 3 / 3) - √3 * u ^ 3) := by
    rw [hu]; ring
  rw [e3]
  linarith

/-- `arg z(r) ≤ −0.3374` for `r ≤ −1`. -/
lemma n77_s11_arg_z_le_one {r : ℝ} (hr : r ≤ -1) : arg (n74_f_z r) ≤ -0.3374 := by
  set u := -(r / 2) with hu
  have hu0 : 1 / 2 ≤ u := by rw [hu]; linarith
  have hc := Real.cosh_pos u
  set T := Real.sinh u / Real.cosh u with hT
  have hT45 : 0.45 ≤ T := by
    rw [hT, le_div_iff₀ hc, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp 1 ≤ Real.exp (2 * u) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_one_gt_d9
    have hp := Real.exp_pos u
    have hq := Real.exp_pos (-u)
    nlinarith
  have e : √3 * Real.sinh (r / 2) / Real.cosh (r / 2) = -(√3 * T) := by
    rw [show r / 2 = -u by rw [hu]; ring, Real.sinh_neg, Real.cosh_neg, hT]; ring
  rw [n77_s11_arg_z, e, Real.arctan_neg]
  have hs := n77_s11_sqrt3
  have hy : (0.75 : ℝ) ≤ √3 * T := by nlinarith
  have h1 := Real.arctan_mono hy
  have h2 := n77_s11_arctan_ge (show (0 : ℝ) ≤ 0.75 by norm_num)
  norm_num at h2
  linarith

/-- **`Γ₋`, imaginary part**: `Im V(w₊ + r) − Im V(w₊) ≥ 0.3374·min(r², |r|)` for `r ≤ 0`. -/
theorem n77_s11_left_im {r : ℝ} (hr : r ≤ 0) :
    0.3374 * min (r ^ 2) |r| ≤ (n74_f_V (n74_f_ws + r)).im - (n74_f_V n74_f_ws).im := by
  have hd : ∀ s : ℝ, HasDerivAt (n74_f_phiL (-1) 0) (arg (n74_f_z s)) s := fun s ↦ by
    have h := n74_f_hasDerivAt_phiL (-1) 0 s
    convert h using 1
    rw [n74_f_V1_line, Complex.log_im]; ring
  have hphi : ∀ s : ℝ, n74_f_phiL (-1) 0 s =
      (n74_f_V (n74_f_ws + s)).im - (n74_f_V n74_f_ws).im := fun s ↦ by
    simp [n74_f_phiL]
  rw [← hphi]
  have hs := n77_s11_sqrt3
  -- the bound on `[−1, 0]`
  have hA : ∀ q : ℝ, -1 ≤ q → q ≤ 0 → √3 * (q ^ 2 / 4 - q ^ 4 / 24) ≤ n74_f_phiL (-1) 0 q := by
    intro q hq1 hq0
    have := n74_f_sub_le_of_deriv (p := q) (q := 0) hq0 (fun s _ ↦ hd s)
      (ψ := fun s ↦ √3 * (s ^ 2 / 4 - s ^ 4 / 24)) (ψ' := fun s ↦ √3 * (s / 2 - s ^ 3 / 6))
      (fun s _ ↦ by
        have := (((hasDerivAt_pow 2 s).div_const 4).sub ((hasDerivAt_pow 4 s).div_const 24)
          ).const_mul √3
        convert this using 1; push_cast; ring)
      (fun s hs ↦ n77_s11_arg_z_le hs.2.le)
    have h0 : n74_f_phiL (-1) 0 0 = 0 := n74_f_phiL_zero _ _
    rw [h0] at this
    linarith
  rcases le_total (-1) r with h1 | h1
  · have h := hA r h1 hr
    have hm : min (r ^ 2) |r| ≤ r ^ 2 := min_le_left _ _
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have : 0.3374 * r ^ 2 ≤ √3 * (r ^ 2 / 4 - r ^ 4 / 24) := by
      have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg r]
  · have h := hA (-1) le_rfl (by norm_num)
    have := n74_f_sub_le_of_deriv (p := r) (q := -1) h1 (fun s _ ↦ hd s)
      (ψ := fun s ↦ -(0.3374 * s)) (ψ' := fun _ ↦ -0.3374)
      (fun s _ ↦ ((hasDerivAt_id' s).const_mul (0.3374 : ℝ)).neg.congr_deriv (by ring))
      (fun s hs ↦ by have := n77_s11_arg_z_le_one hs.2.le; linarith)
    have hm : min (r ^ 2) |r| ≤ |r| := min_le_right _ _
    rw [abs_of_nonpos hr] at hm ⊢
    norm_num at h
    nlinarith

/-! ### `Γ₊ = {w₊ + u(1 + i) : u ≥ 0}` -/

/-- `W(z) = w₊ + z(1 + i)`. -/
def n77_s11_W (z : ℂ) : ℂ := n77_s10_wp + z * (1 + I)

lemma n77_s11_W_re (u : ℝ) : (n77_s11_W u).re = u := by simp [n77_s11_W, n77_s10_wp]

lemma n77_s11_W_im (u : ℝ) : (n77_s11_W u).im = 2 * π / 3 + u := by
  simp [n77_s11_W, n77_s10_wp]

lemma n77_s11_zeta_re (u : ℝ) :
    (cexp (-n77_s11_W u)).re = Real.exp (-u) * Real.cos (2 * π / 3 + u) := by
  rw [Complex.exp_re, neg_re, neg_im, n77_s11_W_re, n77_s11_W_im, Real.cos_neg]

lemma n77_s11_zeta_im (u : ℝ) :
    (cexp (-n77_s11_W u)).im = -(Real.exp (-u) * Real.sin (2 * π / 3 + u)) := by
  rw [Complex.exp_im, neg_re, neg_im, n77_s11_W_re, n77_s11_W_im, Real.sin_neg]; ring

lemma n77_s11_zeta_norm (u : ℝ) : ‖cexp (-n77_s11_W u)‖ = Real.exp (-u) := by
  rw [Complex.norm_exp, neg_re, n77_s11_W_re]

lemma n77_s11_one_add_re_pos {u : ℝ} (hu : 0 ≤ u) : 0 < (1 + cexp (-n77_s11_W u)).re := by
  rw [add_re, one_re, n77_s11_zeta_re]
  rcases hu.lt_or_eq with hu | hu
  · have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 := Real.neg_one_le_cos (2 * π / 3 + u)
    have h3 := Real.exp_pos (-u)
    nlinarith
  · rw [← hu]; simp [n77_s10_cos23]; norm_num

lemma n77_s11_slit {u : ℝ} (hu : 0 ≤ u) : 1 + cexp (-n77_s11_W u) ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (n77_s11_one_add_re_pos hu))

lemma n77_s11_Uslit {u : ℝ} (hu : 0 ≤ u) : -cexp (-n77_s11_W u) ∈ Uslit := by
  change 1 - -cexp (-n77_s11_W u) ∈ slitPlane
  rw [sub_neg_eq_add]; exact n77_s11_slit hu

/-- `F(z) = V₊(W(z))`. -/
def n77_s11_F (z : ℂ) : ℂ := n77_s10_Vp (n77_s11_W z)

/-- `F′(z) = (1 + i)(W/2 + log(1 + e^{−W}))`. -/
def n77_s11_F1 (z : ℂ) : ℂ :=
  (1 + I) * (n77_s11_W z / 2 + Complex.log (1 + cexp (-n77_s11_W z)))

/-- `F″(z) = i(1 − e^{−W})/(1 + e^{−W})`. -/
def n77_s11_F2 (z : ℂ) : ℂ := I * (1 - cexp (-n77_s11_W z)) / (1 + cexp (-n77_s11_W z))

lemma n77_s11_hasDerivAt_W (z : ℂ) : HasDerivAt n77_s11_W (1 + I) z :=
  (((hasDerivAt_id' z).mul_const (1 + I)).const_add n77_s10_wp).congr_deriv (by ring)

lemma n77_s11_hasDerivAt_F {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt n77_s11_F (n77_s11_F1 u) (u : ℂ) := by
  have hV := n77_s10_hasDerivAt_V (n77_s11_Uslit hu)
  have h := (hV.comp (u : ℂ) (n77_s11_hasDerivAt_W u).neg).const_sub ((π : ℂ) ^ 2 / 6)
  refine h.congr_deriv ?_
  rw [n77_s11_F1]; ring

lemma n77_s11_hasDerivAt_F1 {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt n77_s11_F1 (n77_s11_F2 u) (u : ℂ) := by
  have hslit := n77_s11_slit hu
  have hne : 1 + cexp (-n77_s11_W u) ≠ 0 := slitPlane_ne_zero hslit
  have hin : HasDerivAt (fun z ↦ 1 + cexp (-n77_s11_W z))
      (cexp (-n77_s11_W u) * -(1 + I)) (u : ℂ) :=
    ((n77_s11_hasDerivAt_W u).neg.cexp).const_add 1
  have h := (((n77_s11_hasDerivAt_W u).div_const 2).add (hin.clog hslit)).const_mul (1 + I)
  refine h.congr_deriv ?_
  rw [n77_s11_F2]
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n77_s11_F1_zero : n77_s11_F1 0 = 0 := by
  have hW : n77_s11_W 0 = n77_s10_wp := by simp [n77_s11_W]
  rw [n77_s11_F1, hW, n77_s10_exp_neg_wp, Complex.log_exp]
  · rw [n77_s10_wp]; push_cast; ring
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

lemma n77_s11_F_zero : n77_s11_F 0 = n74_f_V n74_f_ws := by
  have hW : n77_s11_W 0 = n77_s10_wp := by simp [n77_s11_W]
  have hV : n77_s10_V (-n77_s10_wp) = n74_f_V (-n74_f_ws) := rfl
  rw [n77_s11_F, hW, n77_s10_Vp, hV, n74_f_V_vm, n74_f_V_ws]
  ring

/-- `F′` along the reals. -/
lemma n77_s11_hasDerivAt_f {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ ↦ (n77_s11_F v).re) (n77_s11_F1 u).re u :=
  (n77_s11_hasDerivAt_F hu).real_of_complex

lemma n77_s11_hasDerivAt_fd {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ ↦ (n77_s11_F1 v).re) (n77_s11_F2 u).re u :=
  (n77_s11_hasDerivAt_F1 hu).real_of_complex

lemma n77_s11_hasDerivAt_g {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ ↦ (n77_s11_F v).im) (n77_s11_F1 u).im u := by
  have h := ((n77_s11_hasDerivAt_F hu).const_mul (-I)).real_of_complex
  simpa using h

lemma n77_s11_hasDerivAt_gd {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ ↦ (n77_s11_F1 v).im) (n77_s11_F2 u).im u := by
  have h := ((n77_s11_hasDerivAt_F1 hu).const_mul (-I)).real_of_complex
  simpa using h

/-- `(Im F)″ = (1 − |ζ|²)/|1 + ζ|² ≥ 0`. -/
lemma n77_s11_gdd_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ (n77_s11_F2 u).im := by
  set ζ := cexp (-n77_s11_W u) with hζ
  have hn : ‖ζ‖ ≤ 1 := by rw [hζ, n77_s11_zeta_norm]; exact Real.exp_le_one_iff.2 (by linarith)
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 := by
    have h3 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    nlinarith [norm_nonneg ζ]
  rw [n77_s11_F2, ← hζ, mul_div_assoc, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re]
  simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
  rw [← add_div]
  apply div_nonneg _ (normSq_nonneg _)
  nlinarith

/-- `Im V₊` increases along `Γ₊`. -/
theorem n77_s11_right_im {u : ℝ} (hu : 0 ≤ u) : (n74_f_V n74_f_ws).im ≤ (n77_s11_F u).im := by
  have hgd : MonotoneOn (fun v : ℝ ↦ (n77_s11_F1 v).im) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy ↦ (n77_s11_hasDerivAt_gd hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (n77_s11_hasDerivAt_gd (interior_subset hy)).differentiableAt
        |>.differentiableWithinAt) fun y hy ↦ ?_
    rw [(n77_s11_hasDerivAt_gd (interior_subset hy)).deriv]
    exact n77_s11_gdd_nonneg (interior_subset hy)
  have hg : MonotoneOn (fun v : ℝ ↦ (n77_s11_F v).im) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy ↦ (n77_s11_hasDerivAt_g hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (n77_s11_hasDerivAt_g (interior_subset hy)).differentiableAt
        |>.differentiableWithinAt) fun y hy ↦ ?_
    rw [(n77_s11_hasDerivAt_g (interior_subset hy)).deriv]
    have := hgd (mem_Ici.2 le_rfl) (interior_subset hy) (interior_subset hy : (0:ℝ) ≤ y)
    simp only at this
    rwa [ofReal_zero, n77_s11_F1_zero, zero_im] at this
  have := hg (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp only at this
  rwa [ofReal_zero, n77_s11_F_zero] at this

lemma n77_s11_exp_pi_three : Real.exp (π / 3) ≤ 3 := by
  have hpi := Real.pi_lt_d4
  have h1 : Real.exp (π / 3) ≤ Real.exp 1 * Real.exp 0.0472 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp 0.0472 * (1 - 0.0472) ≤ 1 := by
    have h3 := Real.add_one_le_exp (-0.0472)
    have h4 : Real.exp 0.0472 * Real.exp (-0.0472) = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos 0.0472
    nlinarith
  have h6 := Real.exp_one_lt_d9
  have h7 := Real.exp_pos 0.0472
  nlinarith

/-- `(Re F)″ ≤ −0.37(π/3 − u)` on `[0, π/3]`. -/
lemma n77_s11_fdd_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ π / 3) :
    (n77_s11_F2 u).re ≤ -(0.37 * (π / 3 - u)) := by
  set ζ := cexp (-n77_s11_W u) with hζ
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  set y := Real.exp (-u) with hy
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hy0 : 1 / 3 ≤ y := by
    have h := Real.exp_le_exp.2 (show u ≤ π / 3 from hu1)
    have h2 := n77_s11_exp_pi_three
    have h3 : Real.exp u * y = 1 := by rw [hy, ← Real.exp_add]; simp
    nlinarith [Real.exp_pos u]
  have hre : ζ.re = y * Real.cos (2 * π / 3 + u) := n77_s11_zeta_re u
  have him : ζ.im = -(y * Real.sin (2 * π / 3 + u)) := n77_s11_zeta_im u
  have hcos : Real.cos (2 * π / 3 + u) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hsin : Real.sin (2 * π / 3 + u) = Real.sin (π / 3 - u) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have hms := Real.mul_le_sin (x := π / 3 - u) (by linarith) (by linarith)
  have hnorm : ζ.re ^ 2 + ζ.im ^ 2 = y ^ 2 := by
    rw [hre, him]; have := Real.cos_sq_add_sin_sq (2 * π / 3 + u); nlinarith
  have hpos : 0 < (1 + ζ).re := n77_s11_one_add_re_pos hu
  have hN : normSq (1 + ζ) = 1 + 2 * ζ.re + y ^ 2 := by
    rw [normSq_apply]; simp; nlinarith [hnorm]
  have hN0 : 0 < normSq (1 + ζ) := by
    rw [normSq_apply]; simp only [add_re, one_re, add_im, one_im, zero_add] at hpos ⊢
    nlinarith [sq_nonneg ζ.im]
  have e : (n77_s11_F2 u).re = 2 * ζ.im / normSq (1 + ζ) := by
    rw [n77_s11_F2, ← hζ, mul_div_assoc, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, div_im]
    simp only [sub_re, one_re, sub_im, one_im, add_re, add_im]
    field_simp
    ring
  rw [e, div_le_iff₀ hN0, hN, him, hsin]
  have hζre : ζ.re ≤ 0 := by rw [hre]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
  have hq : 0.37 * π * (1 + y ^ 2) ≤ 4 * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy0) (sub_nonneg.2 hy1)]
  have hd : 0 ≤ π / 3 - u := by linarith
  have hs2 : 2 / π * (π / 3 - u) ≤ Real.sin (π / 3 - u) := hms
  have hs3 : 2 * (π / 3 - u) ≤ π * Real.sin (π / 3 - u) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hs2; linarith
  nlinarith [mul_nonneg hd (by positivity : (0:ℝ) ≤ y), mul_nonneg hd (neg_nonneg.2 hζre)]

lemma n77_s11_exp_neg_one : Real.exp (-1) ≤ 0.36788 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.exp_one_gt_d9
  norm_num at this ⊢
  linarith

/-- `(Re F)′ ≤ −1/10` for `u ≥ π/3`. -/
lemma n77_s11_fd_le {u : ℝ} (hu : π / 3 ≤ u) : (n77_s11_F1 u).re ≤ -(1 / 10) := by
  set ζ := cexp (-n77_s11_W u) with hζ
  have hpi := Real.pi_gt_d4
  have hu1 : 1 ≤ u := by linarith
  have hn : ‖ζ‖ ≤ 0.36788 := by
    rw [hζ, n77_s11_zeta_norm]
    exact (Real.exp_le_exp.2 (by linarith)).trans n77_s11_exp_neg_one
  have hlog : Real.log ‖1 + ζ‖ ≤ ‖ζ‖ := by
    have hn0 : 0 < ‖1 + ζ‖ := norm_pos_iff.2 (slitPlane_ne_zero (n77_s11_slit (by linarith)))
    have := Real.log_le_sub_one_of_pos hn0
    have := norm_add_le (1 : ℂ) ζ
    rw [norm_one] at this; linarith
  have harg := n77_s10_abs_arg_le (u := ζ) (by linarith)
  have e : (n77_s11_F1 u).re = -(π / 3) + Real.log ‖1 + ζ‖ - arg (1 + ζ) := by
    rw [n77_s11_F1, ← hζ]
    simp only [mul_re, add_re, add_im, one_re, one_im, I_re, I_im, div_ofNat_re, div_ofNat_im,
      Complex.log_re, Complex.log_im, n77_s11_W_re, n77_s11_W_im]
    ring
  rw [e]
  have := neg_abs_le (arg (1 + ζ))
  have h2 : π / 2 * ‖ζ‖ ≤ π / 2 * 0.36788 := by gcongr
  nlinarith

/-- **`Γ₊`, real part**: `Re V₊(W(u)) − Re V(w₊) ≤ −0.37(πu²/6 − u³/6)` on `[0, π/3]` and
`≤ −0.1416 − (u − π/3)/10` for `u ≥ π/3`. -/
theorem n77_s11_right_re {u : ℝ} (hu : 0 ≤ u) :
    (u ≤ π / 3 → (n77_s11_F u).re - (n74_f_V n74_f_ws).re ≤ -(0.37 * (π / 6 * u ^ 2 - u ^ 3 / 6)))
    ∧ (π / 3 ≤ u →
      (n77_s11_F u).re - (n74_f_V n74_f_ws).re ≤ -(0.1416 + (u - π / 3) / 10)) := by
  have hpi := Real.pi_gt_d4
  have hfd0 : (n77_s11_F1 ((0 : ℝ) : ℂ)).re = 0 := by rw [ofReal_zero, n77_s11_F1_zero, zero_re]
  have hf0 : (n77_s11_F ((0 : ℝ) : ℂ)).re = (n74_f_V n74_f_ws).re := by
    rw [ofReal_zero, n77_s11_F_zero]
  -- `F′ ≤ −0.37(πv/3 − v²/2)` on `[0, π/3]`
  have hA : ∀ v : ℝ, 0 ≤ v → v ≤ π / 3 →
      (n77_s11_F1 v).re ≤ -(0.37 * (π / 3 * v - v ^ 2 / 2)) := by
    intro v hv0 hv1
    have := n74_f_sub_le_of_deriv (p := 0) (q := v) hv0
      (fun s hs ↦ n77_s11_hasDerivAt_fd hs.1)
      (ψ := fun s ↦ -(0.37 * (π / 3 * s - s ^ 2 / 2))) (ψ' := fun s ↦ -(0.37 * (π / 3 - s)))
      (fun s _ ↦ ((((hasDerivAt_id' s).const_mul (π / 3)).sub
        ((hasDerivAt_pow 2 s).div_const 2)).const_mul (0.37 : ℝ)).neg.congr_deriv
          (by norm_num <;> ring))
      (fun s hs ↦ n77_s11_fdd_le hs.1.le (by linarith [hs.2]))
    rw [hfd0] at this
    linarith
  have hB : ∀ v : ℝ, 0 ≤ v → v ≤ π / 3 →
      (n77_s11_F v).re - (n77_s11_F ((0 : ℝ) : ℂ)).re ≤
        -(0.37 * (π / 6 * v ^ 2 - v ^ 3 / 6)) := by
    intro v hv0 hv1
    have := n74_f_sub_le_of_deriv (p := 0) (q := v) hv0
      (fun s hs ↦ n77_s11_hasDerivAt_f hs.1)
      (ψ := fun s ↦ -(0.37 * (π / 6 * s ^ 2 - s ^ 3 / 6)))
      (ψ' := fun s ↦ -(0.37 * (π / 3 * s - s ^ 2 / 2)))
      (fun s _ ↦ ((((hasDerivAt_pow 2 s).const_mul (π / 6)).sub
        ((hasDerivAt_pow 3 s).div_const 6)).const_mul (0.37 : ℝ)).neg.congr_deriv
          (by norm_num <;> ring))
      (fun s hs ↦ hA s hs.1.le (by linarith [hs.2]))
    linarith
  refine ⟨fun h ↦ by rw [← hf0]; exact hB u hu h, fun h ↦ ?_⟩
  have h1 := hB (π / 3) (by positivity) le_rfl
  have h2 := n74_f_sub_le_of_deriv (p := π / 3) (q := u) h
    (fun s hs ↦ n77_s11_hasDerivAt_f (by linarith [hs.1, Real.pi_pos]))
    (ψ := fun s ↦ -((s - π / 3) / 10)) (ψ' := fun _ ↦ -(1 / 10))
    (fun s _ ↦ (((hasDerivAt_id' s).sub_const (π / 3)).div_const 10).neg.congr_deriv (by ring))
    (fun s hs ↦ n77_s11_fd_le hs.1.le)
  have hp3 : 31.0062 ≤ π ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 3
    norm_num at this ⊢; linarith
  have h3 : 0.1416 ≤ 0.37 * (π / 6 * (π / 3) ^ 2 - (π / 3) ^ 3 / 6) := by
    have e : π / 6 * (π / 3) ^ 2 - (π / 3) ^ 3 / 6 = π ^ 3 / 81 := by ring
    rw [e]; linarith
  rw [← hf0]
  linarith

/-! ### Lemma P389 (1a) -/

lemma n77_s11_Vp_eq (w : ℂ) : n74_f_Vp w = n77_s10_Vp w := by
  simp only [n74_f_Vp, n77_s10_Vp, n77_s10_V]; ring

lemma n77_s11_exp_pi_four : cexp ((π / 4 : ℝ) * I) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

lemma n77_s11_sin_ge {ε : ℝ} (h0 : π / 9 ≤ ε) (h1 : ε ≤ π / 2) : 0.3419 ≤ Real.sin ε := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have h := Real.sin_gt_sub_cube (x := π / 9) (by positivity)
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h0
  have hc : (π / 9) ^ 3 ≤ 0.3491 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  norm_num at hc
  linarith

/-- **Lemma P389 (1a)**: with `w₊ = 2πi/3`, `E_ε(Z) = sin ε·Re Z − cos ε·Im Z`,
`V(w) = −w²/4 − Li₂(−e^w)` and `V₊(w) = w²/4 + π²/6 + Li₂(−e^{−w})`:
on `Γ₊ = {w₊ + s e^{iπ/4} : s ≥ 0}`, `E_ε(V₊(w)) − E_ε(V(w₊)) ≤ −0.02·min(s², s)` for all
`ε ∈ [20°, 90°]`; on `Γ₋ = {r + w₊ : r ≤ 0}`, `E_ε(V(w)) − E_ε(V(w₊)) ≤
−0.3374·cos ε·min(r², |r|) − sin ε·I₂(|r|)` for all `ε ∈ [0°, 90°]`
(`I₂(x) = ∫₀ˣ ½ ln(2 cosh u − 1) du`, `n77_s10_I2`).
[formalises: v281 Lemma P389 (1a)] -/
theorem n77_s11_P389_1a :
    (∀ ε : ℝ, π / 9 ≤ ε → ε ≤ π / 2 → ∀ s : ℝ, 0 ≤ s → ∀ w : ℂ,
      w = n74_f_ws + s * cexp ((π / 4 : ℝ) * I) →
        n77_s11_E ε (n74_f_Vp w) - n77_s11_E ε (n74_f_V n74_f_ws) ≤ -(0.02 * min (s ^ 2) s)) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ π / 2 → ∀ r : ℝ, r ≤ 0 →
      n77_s11_E ε (n74_f_V (r + n74_f_ws)) - n77_s11_E ε (n74_f_V n74_f_ws) ≤
        -(0.3374 * Real.cos ε * min (r ^ 2) |r|) - Real.sin ε * n77_s10_I2 |r|) := by
  have hpi := Real.pi_gt_d6
  refine ⟨fun ε h0 h1 s hs w hw ↦ ?_, fun ε h0 h1 r hr ↦ ?_⟩
  · set u := s * (√2 / 2) with hu
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2a : 1.4142 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2b : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hu0 : 0 ≤ u := by positivity
    have hsu : s = √2 * u := by rw [hu]; nlinarith
    have hwW : w = n77_s11_W u := by
      rw [hw, n77_s11_exp_pi_four, n77_s11_W, hu, show n74_f_ws = n77_s10_wp from rfl]
      push_cast; ring
    have hF : n74_f_Vp w = n77_s11_F u := by rw [n77_s11_Vp_eq, hwW]; rfl
    rw [hF]
    have hsin := n77_s11_sin_ge h0 h1
    have hcos : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
    have him := n77_s11_right_im hu0
    obtain ⟨hR1, hR2⟩ := n77_s11_right_re hu0
    have e : n77_s11_E ε (n77_s11_F u) - n77_s11_E ε (n74_f_V n74_f_ws) =
        Real.sin ε * ((n77_s11_F u).re - (n74_f_V n74_f_ws).re) -
          Real.cos ε * ((n77_s11_F u).im - (n74_f_V n74_f_ws).im) := by
      simp only [n77_s11_E]; ring
    rw [e]
    have hci : 0 ≤ Real.cos ε * ((n77_s11_F u).im - (n74_f_V n74_f_ws).im) :=
      mul_nonneg hcos (by linarith)
    set D := (n74_f_V n74_f_ws).re - (n77_s11_F u).re with hD
    have hm1 : min (s ^ 2) s ≤ s ^ 2 := min_le_left _ _
    have hm2 : min (s ^ 2) s ≤ s := min_le_right _ _
    have hs2 : s ^ 2 = 2 * u ^ 2 := by rw [hsu, mul_pow, h2]
    suffices 0.02 * min (s ^ 2) s ≤ 0.3419 * D by
      have : 0.3419 * D ≤ Real.sin ε * D := by
        apply mul_le_mul_of_nonneg_right hsin
        rcases le_total u (π / 3) with h | h
        · have := hR1 h
          have : 0 ≤ π / 6 * u ^ 2 - u ^ 3 / 6 := by
            have : u ^ 3 = u * u ^ 2 := by ring
            nlinarith [sq_nonneg u]
          linarith
        · have := hR2 h; linarith
      nlinarith
    have hms : min (s ^ 2) s ≤ 1.4143 * u := by
      have : s ≤ 1.4143 * u := by rw [hsu]; exact mul_le_mul_of_nonneg_right h2b hu0
      linarith
    rcases le_total u (π / 3) with h | h
    · have hDl := hR1 h
      have e3 : 0.37 * (π / 6 * u ^ 2 - u ^ 3 / 6) = 0.37 / 6 * (u * (u * (π - u))) := by ring
      rw [e3] at hDl
      rcases le_total u 0.7 with h7 | h7
      · have hq : u * (u * 2.44) ≤ u * (u * (π - u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hu0) hu0
        have : min (s ^ 2) s ≤ 2 * u ^ 2 := by rw [← hs2]; exact hm1
        nlinarith
      · have hq : 0.7 * 2.09 ≤ u * (π - u) :=
          mul_le_mul h7 (by linarith) (by norm_num) hu0
        have hq2 : u * (0.7 * 2.09) ≤ u * (u * (π - u)) := mul_le_mul_of_nonneg_left hq hu0
        linarith
    · have hDl := hR2 h
      have := Real.pi_lt_d6
      linarith
  · have hsin : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hcos : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
    have him := n77_s11_left_im hr
    have hre : (n74_f_V (r + n74_f_ws)).re - (n74_f_V n74_f_ws).re = -n77_s10_I2 |r| := by
      rw [abs_of_nonpos hr, n77_s10_I2]
      have h1 : n77_s10_V (-((-r : ℝ) : ℂ) + n77_s10_wp) = n74_f_V (r + n74_f_ws) := by
        rw [show n77_s10_V = n74_f_V from rfl, show n77_s10_wp = n74_f_ws from rfl]
        push_cast; rw [neg_neg]
      have h2 : (n74_f_V n74_f_ws).re = π ^ 2 / 12 := n77_s10_V_wp
      rw [h1, h2]; ring
    have e : n77_s11_E ε (n74_f_V (r + n74_f_ws)) - n77_s11_E ε (n74_f_V n74_f_ws) =
        Real.sin ε * ((n74_f_V (r + n74_f_ws)).re - (n74_f_V n74_f_ws).re) -
          Real.cos ε * ((n74_f_V (n74_f_ws + r)).im - (n74_f_V n74_f_ws).im) := by
      simp only [n77_s11_E]; rw [add_comm (r : ℂ)]; ring
    rw [e, hre]
    have := mul_le_mul_of_nonneg_left him hcos
    nlinarith

end MockTheta.N77
