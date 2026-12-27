module

public import MockTheta.N77AB1P401
public import MockTheta.N49Li2
public import MockTheta.Z8U
public import MockTheta.N53L6
public import MockTheta.N69FP275A
import Mathlib.Tactic

/-!
# v285 Lemma P401 (2): the saddle `−i·log φ` and the U-contour bounds for `Φ_{−1}`

`Φ_{−1}(u) = −u²/2 + ½Li₂(−e^{iu})` with the continuation `Li2c` of `Li₂` to `ℂ ∖ [1, ∞)`
(`n77_ab2_Phic`), holomorphic where `1 + e^{iu} ∉ (−∞, 0]`, with `Φ′ = −u − (i/2)·log(1 + e^{iu})`
and `Φ″ = −1 + e^{iu}/(2(1 + e^{iu}))`. At `u = −iL` (`L = log φ`): `−e^{iu} = −φ`, and
`Li₂(−φ) = −π²/10 − L²` from the reflection `Li₂(−e^{L}) + Li₂(−e^{−L}) = −π²/6 − L²/2` and
`Li₂(−1/φ) = L²/2 − π²/15`; so `Φ(−iL) = −π²/20`, `Φ′(−iL) = 0`, `Φ″(−iL) = −√5/(2φ)`.
Bottom segment: `h(v) = Re((1 − iσ)Φ(v − iL)) + v²/5` has `h″ = Re((1 − iσ)Φ″) + 2/5 ≤ 0` on
`|v| ≤ π/2` (with `Φ″ = −½ − 1/(2(1 + φe^{iv}))`), `h′(0) = 0`, so `h ≤ h(0) = −π²/20`.
Vertical segments: `d/dy Φ(π/2 − iy) = y + iπ/2 − ½log(1 + ie^y)`, whose real part is `≤ y/2` and
whose imaginary part lies in `[π/4, π/2]`; with `Φ(π/2) = −13π²/96 − (i/2)Cl₂(π/2)`,
`Cl₂(π/2) ≥ π/2 − (π/2)·log(π/2)` and the symmetry `Φ(−ū) = conj Φ(u)`. Real tails: from the
facts of `N77AB1P401` on the real line.
-/

@[expose] public section

open Complex Set
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N71

/-- `Φ_{−1}(u) = −u²/2 + ½Li₂(−e^{iu})` with the continuation `Li2c` of `Li₂`. -/
def n77_ab2_Phic (u : ℂ) : ℂ := -u ^ 2 / 2 + Li2c (-cexp (I * u)) / 2

/-- `Φ′_{−1}(u) = −u − (i/2)·log(1 + e^{iu})`. -/
def n77_ab2_Phi1 (u : ℂ) : ℂ := -u - I / 2 * Complex.log (1 + cexp (I * u))

/-- `Φ″_{−1}(u) = −1 + e^{iu}/(2(1 + e^{iu}))`. -/
def n77_ab2_Phi2 (u : ℂ) : ℂ := -1 + cexp (I * u) / (2 * (1 + cexp (I * u)))

/-- `L = log φ`. -/
def n77_ab2_L : ℝ := Real.log Real.goldenRatio

lemma n77_ab2_hasDerivAt_Phic {u : ℂ} (hu : 1 + cexp (I * u) ∈ slitPlane) :
    HasDerivAt n77_ab2_Phic (n77_ab2_Phi1 u) u := by
  set w := cexp (I * u)
  have hw0 : -w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hm : -w ∈ Uslit := by change 1 - -w ∈ slitPlane; rwa [sub_neg_eq_add]
  have hin : HasDerivAt (fun z : ℂ ↦ -cexp (I * z)) (-(w * I)) u := by
    have := (((hasDerivAt_id u).const_mul I).cexp).neg
    refine this.congr_deriv ?_; simp only [w, id]; ring
  have h := ((hasDerivAt_pow 2 u).neg.div_const 2).add
    (((hasDerivAt_Li2c hm).comp u hin).div_const 2)
  refine h.congr_deriv ?_
  rw [fL_eq hw0, n77_ab2_Phi1, sub_neg_eq_add]
  have : w ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

lemma n77_ab2_hasDerivAt_Phi1 {u : ℂ} (hu : 1 + cexp (I * u) ∈ slitPlane) :
    HasDerivAt n77_ab2_Phi1 (n77_ab2_Phi2 u) u := by
  set w := cexp (I * u)
  have hin : HasDerivAt (fun z : ℂ ↦ 1 + cexp (I * z)) (w * I) u := by
    have := (((hasDerivAt_id u).const_mul I).cexp).const_add 1
    refine this.congr_deriv ?_; simp only [w, id]; ring
  have h := (hasDerivAt_id u).neg.sub ((hin.clog hu).const_mul (I / 2))
  refine h.congr_deriv ?_
  have h1 : 1 + w ≠ 0 := slitPlane_ne_zero hu
  rw [n77_ab2_Phi2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `e^{i(x + iy)} = e^{−y}(cos x + i sin x)`. -/
lemma n77_ab2_exp_reim (x y : ℝ) :
    (cexp (I * (x + y * I))).re = Real.exp (-y) * Real.cos x ∧
      (cexp (I * (x + y * I))).im = Real.exp (-y) * Real.sin x := by
  have h : I * ((x : ℂ) + y * I) = ((-y : ℝ) : ℂ) + (x : ℝ) * I := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [h, Complex.exp_re, Complex.exp_im]
  simp

lemma n77_ab2_slit_of_re {u : ℂ} (h : 0 ≤ (cexp (I * u)).re) : 1 + cexp (I * u) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; simp only [add_re, one_re]; linarith

/-- `Re((1 − iσ)w) = Re w + σ·Im w`. -/
lemma n77_ab2_re_mul (σ : ℝ) (w : ℂ) : ((1 - σ * I) * w).re = w.re + σ * w.im := by
  simp [mul_re]

/-! ### The saddle `u = −iL` -/

lemma n77_ab2_L_pos : 0 < n77_ab2_L := Real.log_pos Real.one_lt_goldenRatio

lemma n77_ab2_I_saddle : I * (-(n77_ab2_L : ℂ) * I) = n77_ab2_L := by
  ring_nf; rw [Complex.I_sq]; ring

lemma n77_ab2_exp_L : cexp (n77_ab2_L : ℂ) = (Real.goldenRatio : ℂ) := by
  rw [← Complex.ofReal_exp, n77_ab2_L, Real.exp_log Real.goldenRatio_pos]

lemma n77_ab2_exp_negL : cexp (-(n77_ab2_L : ℂ)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, n77_ab2_L,
    Real.exp_log Real.goldenRatio_pos]

/-- `Li₂(−1/φ) = L²/2 − π²/15` for the continuation. -/
lemma n77_ab2_Li2c_neg_inv_gold :
    Li2c (-cexp (-(n77_ab2_L : ℂ))) = (n77_ab2_L : ℂ) ^ 2 / 2 - (π : ℂ) ^ 2 / 15 := by
  have hi0 : 0 < Real.goldenRatio⁻¹ := inv_pos.2 Real.goldenRatio_pos
  have hi1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  rw [n77_ab2_exp_negL]
  have hn : ‖-((Real.goldenRatio⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hi0.le]; exact hi1.le
  have h1 : -((Real.goldenRatio⁻¹ : ℝ) : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [neg_re, ofReal_re, one_re] at this
    linarith
  rw [Li2c_eq_Li2 hn h1, show -((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((-Real.goldenRatio⁻¹ : ℝ) : ℂ)
    by push_cast; rfl, MockTheta.Z8.z8_Li2_ofReal, MockTheta.Z8.z8_Li2R_neg_inv_gold, n77_ab2_L]
  push_cast; ring

/-- `Li₂(−φ) = −π²/10 − L²`. -/
lemma n77_ab2_Li2c_neg_gold :
    Li2c (-cexp (n77_ab2_L : ℂ)) = -((π : ℂ) ^ 2 / 10) - (n77_ab2_L : ℂ) ^ 2 := by
  have hr := MockTheta.N49.n49_Li2c_reflect (w := (n77_ab2_L : ℂ)) (by simp [Real.pi_pos])
  rw [n77_ab2_Li2c_neg_inv_gold] at hr
  linear_combination hr

lemma n77_ab2_one_add_gold : 1 + Real.goldenRatio = Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq]; ring

/-- `Φ(−iL) = −π²/20`, `Φ′(−iL) = 0`, `Φ″(−iL) = −√5/(2φ)`. -/
lemma n77_ab2_saddle_values :
    n77_ab2_Phic (-(n77_ab2_L : ℂ) * I) = -((π : ℂ) ^ 2 / 20) ∧
    n77_ab2_Phi1 (-(n77_ab2_L : ℂ) * I) = 0 ∧
    n77_ab2_Phi2 (-(n77_ab2_L : ℂ) * I) = -((√5 : ℂ) / (2 * Real.goldenRatio)) := by
  have hφ0 := Real.goldenRatio_pos
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ0.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [n77_ab2_Phic, n77_ab2_I_saddle, n77_ab2_Li2c_neg_gold]
    ring_nf; rw [Complex.I_sq]; ring
  · rw [n77_ab2_Phi1, n77_ab2_I_saddle, n77_ab2_exp_L]
    have e : (1 : ℂ) + Real.goldenRatio = ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
      rw [← n77_ab2_one_add_gold]; push_cast; ring
    rw [e, ← Complex.ofReal_log (by positivity), Real.log_pow, ← n77_ab2_L]
    push_cast; ring
  · rw [n77_ab2_Phi2, n77_ab2_I_saddle, n77_ab2_exp_L]
    have e : (1 : ℂ) + Real.goldenRatio = (Real.goldenRatio : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← n77_ab2_one_add_gold]; push_cast; ring
    have hs : (√5 : ℂ) = 2 * Real.goldenRatio - 1 := by
      rw [Real.goldenRatio]; push_cast; ring
    rw [e, hs]
    field_simp
    ring

/-! ### The bottom segment -/

/-- A real function with `f″ ≤ 0` on `[−a, a]` and `f′(0) = 0` is at most `f(0)` there. -/
lemma n77_ab2_le_of_deriv2 {f f1 f2 : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ∈ Icc (-a) a, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Icc (-a) a, HasDerivAt f1 (f2 x) x)
    (h2 : ∀ x ∈ Icc (-a) a, f2 x ≤ 0) (h0 : f1 0 = 0) :
    ∀ x ∈ Icc (-a) a, f x ≤ f 0 := by
  have hanti : AntitoneOn f1 (Icc (-a) a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx ↦ (hf1 x hx).continuousAt.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hf1 x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [(hf1 x (Ioo_subset_Icc_self hx)).deriv]; exact h2 x (Ioo_subset_Icc_self hx)
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  have ha : 0 ≤ a := by linarith
  have h0m : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha⟩
  rcases le_total 0 x with hx0 | hx0
  · have hs : Icc 0 a ⊆ Icc (-a) a := Icc_subset_Icc (by linarith) le_rfl
    have hA : AntitoneOn f (Icc 0 a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy ↦ (hf y (hs hy)).continuousAt.continuousWithinAt) (fun y hy ↦ ?_)
        (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hf y (hs (Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hy
        rw [(hf y (hs (Ioo_subset_Icc_self hy))).deriv, ← h0]
        exact hanti h0m (hs (Ioo_subset_Icc_self hy)) hy.1.le
    exact hA ⟨le_rfl, ha⟩ ⟨hx0, hx2⟩ hx0
  · have hs : Icc (-a) 0 ⊆ Icc (-a) a := Icc_subset_Icc le_rfl ha
    have hM : MonotoneOn f (Icc (-a) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y hy ↦ (hf y (hs hy)).continuousAt.continuousWithinAt) (fun y hy ↦ ?_)
        (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hf y (hs (Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hy
        rw [(hf y (hs (Ioo_subset_Icc_self hy))).deriv, ← h0]
        exact hanti (hs (Ioo_subset_Icc_self hy)) h0m hy.2.le
    exact hM ⟨hx1, hx0⟩ ⟨by linarith, le_rfl⟩ hx0

lemma n77_ab2_bottom_pt (v : ℝ) :
    (v : ℂ) - n77_ab2_L * I = (v : ℂ) + ((-n77_ab2_L : ℝ) : ℂ) * I := by
  push_cast; ring

lemma n77_ab2_bottom_exp (v : ℝ) :
    (cexp (I * ((v : ℂ) - n77_ab2_L * I))).re = Real.goldenRatio * Real.cos v ∧
      (cexp (I * ((v : ℂ) - n77_ab2_L * I))).im = Real.goldenRatio * Real.sin v := by
  rw [n77_ab2_bottom_pt, (n77_ab2_exp_reim v _).1, (n77_ab2_exp_reim v _).2, neg_neg, n77_ab2_L,
    Real.exp_log Real.goldenRatio_pos]
  exact ⟨rfl, rfl⟩

lemma n77_ab2_bottom_slit {v : ℝ} (hv : |v| ≤ π / 2) :
    1 + cexp (I * ((v : ℂ) - n77_ab2_L * I)) ∈ slitPlane := by
  refine n77_ab2_slit_of_re ?_
  rw [(n77_ab2_bottom_exp v).1]
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  exact mul_nonneg Real.goldenRatio_pos.le (Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩)

/-- `Re Φ″ + σ·Im Φ″ ≤ −2/5` on the bottom segment. -/
lemma n77_ab2_bottom_d2 {v σ : ℝ} (hv : |v| ≤ π / 2) (hσ : |σ| ≤ 1) :
    ((1 - σ * I) * n77_ab2_Phi2 ((v : ℂ) - n77_ab2_L * I)).re ≤ -(2 / 5) := by
  rw [n77_ab2_re_mul]
  obtain ⟨hre, him⟩ := n77_ab2_bottom_exp v
  have hw1 : 1 + cexp (I * ((v : ℂ) - n77_ab2_L * I)) ≠ 0 :=
    slitPlane_ne_zero (n77_ab2_bottom_slit hv)
  set w := cexp (I * ((v : ℂ) - n77_ab2_L * I))
  have hc : 0 ≤ Real.cos v := by
    obtain ⟨h1, h2⟩ := abs_le.1 hv; exact Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩
  have hφ := Real.goldenRatio_pos
  have hφ2 := Real.goldenRatio_lt_two
  have hφ1 := Real.one_lt_goldenRatio
  have hsq := Real.goldenRatio_sq
  have hcs := Real.sin_sq_add_cos_sq v
  set φ := Real.goldenRatio
  set a := φ * Real.cos v
  set b := φ * Real.sin v
  have ha : 0 ≤ a := mul_nonneg hφ.le hc
  have hab : a ^ 2 + b ^ 2 = φ ^ 2 := by simp only [a, b]; nlinarith
  have e : n77_ab2_Phi2 ((v : ℂ) - n77_ab2_L * I) = -(1 / 2) - (1 + w)⁻¹ / 2 := by
    rw [n77_ab2_Phi2]; change -1 + w / (2 * (1 + w)) = _; field_simp; ring
  set D := (1 + a) ^ 2 + b ^ 2
  have hD : 0 < D := by positivity
  have hns : Complex.normSq (1 + w) = D := by
    rw [Complex.normSq_apply]; simp only [add_re, one_re, add_im, one_im, hre, him]; ring
  have hRe : (n77_ab2_Phi2 ((v : ℂ) - n77_ab2_L * I)).re = -(1 / 2) - (1 + a) / D / 2 := by
    rw [e]
    simp only [sub_re, neg_re, div_re, Complex.inv_re, Complex.inv_im, add_re, add_im, one_re,
      one_im, hre, him, hns]
    norm_num
    ring
  have hIm : (n77_ab2_Phi2 ((v : ℂ) - n77_ab2_L * I)).im = b / D / 2 := by
    rw [e]
    simp only [sub_im, neg_im, div_im, Complex.inv_re, Complex.inv_im, add_re, add_im, one_re,
      one_im, hre, him, hns]
    norm_num
    ring
  rw [hRe, hIm]
  have hb : σ * b ≤ φ := by
    have : |σ * b| ≤ φ := by
      rw [abs_mul]
      have hbφ : |b| ≤ φ := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (b - φ), sq_nonneg (b + φ), sq_nonneg a]
      calc |σ| * |b| ≤ 1 * φ := mul_le_mul hσ hbφ (abs_nonneg _) zero_le_one
        _ = φ := one_mul _
    exact (abs_le.1 this).2
  have key : σ * b - (1 + a) ≤ D / 5 := by simp only [D]; nlinarith
  have h1 : σ * (b / D / 2) - (1 + a) / D / 2 = (σ * b - (1 + a)) / D / 2 := by ring
  have h2 : (σ * b - (1 + a)) / D ≤ 1 / 5 := by
    rw [div_le_iff₀ hD]; linarith
  linarith

/-- **Bottom segment**: `Re Φ(v − iL) + σ·Im Φ(v − iL) ≤ −π²/20 − v²/5`. -/
theorem n77_ab2_bottom {v σ : ℝ} (hv : |v| ≤ π / 2) (hσ : |σ| ≤ 1) :
    (n77_ab2_Phic ((v : ℂ) - n77_ab2_L * I)).re +
      σ * (n77_ab2_Phic ((v : ℂ) - n77_ab2_L * I)).im ≤ -(π ^ 2 / 20) - v ^ 2 / 5 := by
  set f : ℝ → ℝ := fun x ↦ ((1 - σ * I) * n77_ab2_Phic ((x : ℂ) - n77_ab2_L * I)).re + x ^ 2 / 5
  set f1 : ℝ → ℝ := fun x ↦ ((1 - σ * I) * n77_ab2_Phi1 ((x : ℂ) - n77_ab2_L * I)).re + 2 * x / 5
  set f2 : ℝ → ℝ := fun x ↦ ((1 - σ * I) * n77_ab2_Phi2 ((x : ℂ) - n77_ab2_L * I)).re + 2 / 5
  have hmem : ∀ x ∈ Icc (-(π / 2)) (π / 2), |x| ≤ π / 2 := fun x hx ↦ abs_le.2 hx
  have hf : ∀ x ∈ Icc (-(π / 2)) (π / 2), HasDerivAt f (f1 x) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 - σ * I) * n77_ab2_Phic (z - n77_ab2_L * I))
        ((1 - σ * I) * n77_ab2_Phi1 ((x : ℂ) - n77_ab2_L * I)) (x : ℂ) := by
      have := ((n77_ab2_hasDerivAt_Phic (n77_ab2_bottom_slit (hmem x hx))).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).sub_const (n77_ab2_L * I))).const_mul (1 - σ * I)
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 5) (2 * x / 5) x := by
      have := (hasDerivAt_pow 2 x).div_const 5; simpa using this
    exact h1.real_of_complex.add h2
  have hf1 : ∀ x ∈ Icc (-(π / 2)) (π / 2), HasDerivAt f1 (f2 x) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 - σ * I) * n77_ab2_Phi1 (z - n77_ab2_L * I))
        ((1 - σ * I) * n77_ab2_Phi2 ((x : ℂ) - n77_ab2_L * I)) (x : ℂ) := by
      have := ((n77_ab2_hasDerivAt_Phi1 (n77_ab2_bottom_slit (hmem x hx))).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).sub_const (n77_ab2_L * I))).const_mul (1 - σ * I)
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y / 5) (2 / 5) x := by
      have := ((hasDerivAt_id x).const_mul 2).div_const 5; simpa using this
    exact h1.real_of_complex.add h2
  have h2 : ∀ x ∈ Icc (-(π / 2)) (π / 2), f2 x ≤ 0 := by
    intro x hx
    have := n77_ab2_bottom_d2 (hmem x hx) hσ
    simp only [f2]; linarith
  have hsad := n77_ab2_saddle_values
  have h0 : f1 0 = 0 := by
    simp only [f1]
    rw [show ((0 : ℝ) : ℂ) - n77_ab2_L * I = -(n77_ab2_L : ℂ) * I by push_cast; ring, hsad.2.1]
    simp
  have key := n77_ab2_le_of_deriv2 hf hf1 h2 h0 v (abs_le.1 hv)
  have hf0 : f 0 = -(π ^ 2 / 20) := by
    simp only [f]
    rw [show ((0 : ℝ) : ℂ) - n77_ab2_L * I = -(n77_ab2_L : ℂ) * I by push_cast; ring, hsad.1]
    rw [n77_ab2_re_mul]
    simp [← Complex.ofReal_pow]
  have key2 : f v ≤ f 0 := key
  rw [hf0] at key2
  simp only [f] at key2
  rw [n77_ab2_re_mul] at key2
  linarith

/-! ### The vertical segments -/

lemma n77_ab2_vert_exp (y : ℝ) :
    cexp (I * ((π / 2 : ℝ) - (y : ℂ) * I)) = Real.exp y * I := by
  have h : I * (((π / 2 : ℝ) : ℂ) - (y : ℂ) * I) = (y : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two, ← Complex.ofReal_exp]
  simp

lemma n77_ab2_vert_slit (y : ℝ) : 1 + cexp (I * ((π / 2 : ℝ) - (y : ℂ) * I)) ∈ slitPlane := by
  refine n77_ab2_slit_of_re ?_
  rw [n77_ab2_vert_exp]; simp

/-- `−i·Φ′(π/2 − iy)`: real part `≤ y/2`, imaginary part in `[0, π/2]`... in fact `≥ π/4`. -/
lemma n77_ab2_vert_d1 (y : ℝ) :
    (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (y : ℂ) * I)).re ≤ y / 2 ∧
    0 ≤ (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (y : ℂ) * I)).im ∧
    (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (y : ℂ) * I)).im ≤ π / 2 := by
  rw [n77_ab2_Phi1, n77_ab2_vert_exp]
  set z : ℂ := 1 + Real.exp y * I
  have hzre : z.re = 1 := by
    simp only [z, add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hzim : z.im = Real.exp y := by
    simp only [z, add_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have e : -I * (-(((π / 2 : ℝ) : ℂ) - (y : ℂ) * I) - I / 2 * Complex.log z) =
      (y : ℂ) + ((π / 2 : ℝ) : ℂ) * I - Complex.log z / 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [e]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
    sub_zero, div_re, Complex.log_re, sub_im, add_im, mul_im, zero_add, div_im, Complex.log_im]
  norm_num
  have hz0 : 0 < ‖z‖ := by rw [norm_pos_iff]; intro h; rw [h] at hzre; simp at hzre
  have hlog : y ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le hz0]
    have := Complex.abs_im_le_norm z
    rw [hzim, abs_of_pos (Real.exp_pos y)] at this; exact this
  have ha0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 (by rw [hzim]; positivity)
  have ha1 : |Complex.arg z| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (by rw [hzre]; simp)
  have ha2 := (abs_le.1 ha1).2
  refine ⟨by linarith, by linarith, by linarith⟩

lemma n77_ab2_Phic_eq_Phim {u : ℝ} (hu : |u| < π) : n77_ab2_Phic u = n77_ab1_Phim u := by
  rw [n77_ab2_Phic, n77_ab1_Phim]
  have hn : ‖-cexp (I * u)‖ ≤ 1 := by
    rw [norm_neg, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h1 : -cexp (I * u) ≠ 1 := by
    rw [show -cexp (I * u) = (-1) * cexp (I * u) by ring, n77_ab1_neg_exp]
    intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    have := Complex.exp_eq_one_iff.1 h
    obtain ⟨n, hn⟩ := this
    have e2 : u + π = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hp := Real.pi_pos
    have hn0 : (0 : ℝ) < n := by nlinarith
    have hn1 : (n : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < n := by exact_mod_cast hn0
    have : n < (1 : ℤ) := by exact_mod_cast hn1
    omega
  rw [Li2c_eq_Li2 hn h1, neg_one_mul]

/-- `Φ(π/2) = −13π²/96 − (i/2)·Cl₂(π/2)`. -/
lemma n77_ab2_Phic_half_pi :
    (n77_ab2_Phic ((π / 2 : ℝ) : ℂ)).re = -(13 * π ^ 2 / 96) ∧
      (n77_ab2_Phic ((π / 2 : ℝ) : ℂ)).im = -(Cl2 (π / 2) / 2) := by
  have hp := Real.pi_pos
  have hu : |π / 2| < π := by rw [abs_of_pos (by positivity)]; linarith
  rw [n77_ab2_Phic_eq_Phim hu]
  refine ⟨?_, ?_⟩
  · rw [n77_ab1_re_small hu.le]; ring
  · rw [(n77_ab1_Phim_re_im _).2]
    have := Cl2_periodic (-(π / 2))
    rw [show -(π / 2) + 2 * π = π / 2 + π by ring, Cl2_neg] at this
    rw [this]; ring

lemma n77_ab2_Cl2_half_pi_ge : 0.6 ≤ Cl2 (π / 2) := by
  have hp := Real.pi_pos
  have h := MockTheta.N69.n69_f_Cl2_ge (x := π / 2) (by positivity) (by linarith)
  have hl := Real.log_le_sub_one_of_pos (x := π / 2) (by positivity)
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  nlinarith

/-- **Right vertical segment**: `Re Φ(π/2 − iy) + σ·Im Φ(π/2 − iy) ≤ −π²/20 − 1/4`. -/
theorem n77_ab2_vert_right {y σ : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ n77_ab2_L) (hσ : |σ| ≤ 1) :
    (n77_ab2_Phic ((π / 2 : ℝ) - (y : ℂ) * I)).re +
      σ * (n77_ab2_Phic ((π / 2 : ℝ) - (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4 := by
  set c : ℝ := max σ 0 * (π / 2)
  set k : ℝ → ℝ := fun x ↦ ((1 - σ * I) * n77_ab2_Phic ((π / 2 : ℝ) - (x : ℂ) * I)).re -
    x ^ 2 / 4 - c * x
  set k1 : ℝ → ℝ := fun x ↦ ((1 - σ * I) * (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (x : ℂ) * I))).re -
    x / 2 - c
  have hk : ∀ x, HasDerivAt k (k1 x) x := by
    intro x
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 - σ * I) * n77_ab2_Phic ((π / 2 : ℝ) - z * I))
        ((1 - σ * I) * (-I * n77_ab2_Phi1 ((π / 2 : ℝ) - (x : ℂ) * I))) (x : ℂ) := by
      have hin : HasDerivAt (fun z : ℂ ↦ ((π / 2 : ℝ) : ℂ) - z * I) (-I) (x : ℂ) := by
        have := ((hasDerivAt_id (x : ℂ)).mul_const I).const_sub ((π / 2 : ℝ) : ℂ)
        simpa using this
      have := ((n77_ab2_hasDerivAt_Phic (n77_ab2_vert_slit x)).comp (x : ℂ) hin).const_mul
        (1 - σ * I)
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4 + c * y) (x / 2 + c) x := by
      have := ((hasDerivAt_pow 2 x).div_const 4).add ((hasDerivAt_id x).const_mul c)
      refine this.congr_deriv ?_; simp; ring
    have := h1.real_of_complex.sub h2
    refine (this.congr_deriv (by simp only [k1]; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun z ↦ by simp only [k, Pi.sub_apply]; ring
  have hanti : AntitoneOn k (Icc 0 n77_ab2_L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hk x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hk x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
    rw [interior_Icc] at hx
    rw [(hk x).deriv]
    obtain ⟨d1, d2, d3⟩ := n77_ab2_vert_d1 x
    simp only [k1]
    rw [n77_ab2_re_mul]
    rcases le_total 0 σ with hs | hs
    · have : max σ 0 = σ := max_eq_left hs
      simp only [c, this]
      nlinarith
    · have : max σ 0 = 0 := max_eq_right hs
      simp only [c, this]
      nlinarith
  have hkk := hanti ⟨le_rfl, n77_ab2_L_pos.le⟩ ⟨hy0, hyL⟩ hy0
  simp only [k] at hkk
  rw [n77_ab2_re_mul, n77_ab2_re_mul] at hkk
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, mul_zero] at hkk
  obtain ⟨h0re, h0im⟩ := n77_ab2_Phic_half_pi
  rw [h0re, h0im] at hkk
  have hL := MockTheta.Z8.z8_Xs_bounds
  have hLL : n77_ab2_L < 1 / 2 := hL.2
  have hCl := n77_ab2_Cl2_half_pi_ge
  have hClV : Cl2 (π / 2) ≤ V210.Vcl := (le_abs_self _).trans (n77_ab1_abs_Cl2_le_V _)
  have hV := n71_c_V_bounds.2
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨hs1, hs2⟩ := abs_le.1 hσ
  rcases le_total 0 σ with hs | hs
  · have : max σ 0 = σ := max_eq_left hs
    simp only [c, this] at hkk
    have h3 : σ * (π / 2) * y ≤ σ * (π / 4) := by
      have := mul_le_mul_of_nonneg_left (show y ≤ 1 / 2 by linarith) hs
      nlinarith
    have h4 : σ * 0.3 ≤ σ * (Cl2 (π / 2) / 2) := mul_le_mul_of_nonneg_left (by linarith) hs
    have h5 : σ * (π / 4 - 0.3) ≤ 0.4875 := by nlinarith
    nlinarith
  · have : max σ 0 = 0 := max_eq_right hs
    simp only [c, this] at hkk
    have h4 : σ * -(Cl2 (π / 2) / 2) ≤ V210.Vcl / 2 := by nlinarith
    nlinarith

/-- `Φ(−ū) = conj Φ(u)` when `Im e^{iu} ≠ 0`. -/
lemma n77_ab2_Phic_conj {u : ℂ} (hu : (cexp (I * u)).im ≠ 0) :
    n77_ab2_Phic (-conj u) = conj (n77_ab2_Phic u) := by
  have e : cexp (I * -conj u) = conj (cexp (I * u)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  have e2 : -cexp (I * -conj u) = conj (-cexp (I * u)) := by rw [e, map_neg]
  rw [n77_ab2_Phic, n77_ab2_Phic, e2, MockTheta.N53.n53_l_Li2c_conj (by simpa using hu)]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  simp [map_div₀, h2]

/-- **Left vertical segment**: `Re Φ(−π/2 − iy) + σ·Im Φ(−π/2 − iy) ≤ −π²/20 − 1/4`. -/
theorem n77_ab2_vert_left {y σ : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ n77_ab2_L) (hσ : |σ| ≤ 1) :
    (n77_ab2_Phic ((-(π / 2) : ℝ) - (y : ℂ) * I)).re +
      σ * (n77_ab2_Phic ((-(π / 2) : ℝ) - (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4 := by
  have hu : (cexp (I * ((π / 2 : ℝ) - (y : ℂ) * I))).im ≠ 0 := by
    rw [n77_ab2_vert_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
    simp [(Real.exp_pos y).ne']
  have e : ((-(π / 2) : ℝ) : ℂ) - (y : ℂ) * I = -conj (((π / 2 : ℝ) : ℂ) - (y : ℂ) * I) := by
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, n77_ab2_Phic_conj hu, Complex.conj_re, Complex.conj_im]
  have := n77_ab2_vert_right hy0 hyL (σ := -σ) (by rwa [abs_neg])
  linarith

/-! ### The real tails -/

/-- **Real tails**: `≤ −π²/20 − 1/4` for `π/2 ≤ |u| ≤ π` and `≤ −π²/20 − u²/4` for `|u| ≥ π`. -/
theorem n77_ab2_tails {u σ : ℝ} (hσ : |σ| ≤ 1) :
    (π / 2 ≤ |u| → |u| ≤ π →
      (n77_ab1_Phim u).re + σ * (n77_ab1_Phim u).im ≤ -(π ^ 2 / 20) - 1 / 4) ∧
    (π ≤ |u| → (n77_ab1_Phim u).re + σ * (n77_ab1_Phim u).im ≤ -(π ^ 2 / 20) - u ^ 2 / 4) := by
  obtain ⟨hre, him⟩ := n77_ab1_Phim_re_im u
  have hCV := n77_ab1_abs_Cl2_le_V (u + π)
  have hV := n71_c_V_bounds.2
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hm : |σ * (n77_ab1_Phim u).im| ≤ V210.Vcl / 2 := by
    rw [abs_mul, him, abs_div, abs_two]
    calc |σ| * (|Cl2 (u + π)| / 2) ≤ 1 * (V210.Vcl / 2) :=
          mul_le_mul hσ (by linarith) (by positivity) zero_le_one
      _ = V210.Vcl / 2 := one_mul _
  have hm2 := (abs_le.1 hm).2
  refine ⟨fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [n77_ab1_re_small h2]
    have : (π / 2) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  · have hCc := Cc2_le (u + π)
    have : π ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith

/-! ### Lemma P401 (2) and the whole Lemma P401 -/

/-- The statement of Lemma P401 (2). -/
def n77_ab2_P401b_stmt : Prop :=
  n77_ab2_Phic (-(n77_ab2_L : ℂ) * I) = -((π : ℂ) ^ 2 / 20) ∧
  HasDerivAt n77_ab2_Phic 0 (-(n77_ab2_L : ℂ) * I) ∧
  HasDerivAt n77_ab2_Phi1 (-((√5 : ℂ) / (2 * Real.goldenRatio))) (-(n77_ab2_L : ℂ) * I) ∧
  -(√5 / (2 * Real.goldenRatio)) < 0 ∧
  (∀ u : ℂ, 1 + cexp (I * u) ∈ slitPlane → HasDerivAt n77_ab2_Phic (n77_ab2_Phi1 u) u) ∧
  (∀ u : ℝ, |u| < π → n77_ab2_Phic u = n77_ab1_Phim u) ∧
  ∀ σ : ℝ, |σ| ≤ 1 →
    (∀ v : ℝ, |v| ≤ π / 2 →
      (n77_ab2_Phic ((v : ℂ) - n77_ab2_L * I)).re +
        σ * (n77_ab2_Phic ((v : ℂ) - n77_ab2_L * I)).im ≤ -(π ^ 2 / 20) - v ^ 2 / 5) ∧
    (∀ y : ℝ, 0 ≤ y → y ≤ n77_ab2_L →
      (n77_ab2_Phic ((π / 2 : ℝ) - (y : ℂ) * I)).re +
        σ * (n77_ab2_Phic ((π / 2 : ℝ) - (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4 ∧
      (n77_ab2_Phic ((-(π / 2) : ℝ) - (y : ℂ) * I)).re +
        σ * (n77_ab2_Phic ((-(π / 2) : ℝ) - (y : ℂ) * I)).im ≤ -(π ^ 2 / 20) - 1 / 4) ∧
    (∀ u : ℝ, π / 2 ≤ |u| → |u| ≤ π →
      (n77_ab1_Phim u).re + σ * (n77_ab1_Phim u).im ≤ -(π ^ 2 / 20) - 1 / 4) ∧
    (∀ u : ℝ, π ≤ |u| →
      (n77_ab1_Phim u).re + σ * (n77_ab1_Phim u).im ≤ -(π ^ 2 / 20) - u ^ 2 / 4)

lemma n77_ab2_saddle_slit : 1 + cexp (I * (-(n77_ab2_L : ℂ) * I)) ∈ slitPlane := by
  refine n77_ab2_slit_of_re ?_
  rw [n77_ab2_I_saddle, n77_ab2_exp_L]; simp [Real.goldenRatio_pos.le]

/-- **Lemma P401 (2)** of v285.

Scope: `Φ_{−1}(u) = −u²/2 + ½Li₂(−e^{iu})` with the continuation `Li2c` of `Li₂` to
`ℂ ∖ [1, ∞)` (`n77_ab2_Phic`), equal to the series version `n77_ab1_Phim` on `(−π, π)`; the real
tails are stated for the series version (as in the text, on all of `ℝ`); `L = log φ`. The
saddle clause is: `Φ(−iL) = −π²/20`, `Φ′(−iL) = 0`, and `Φ′ = n77_ab2_Phi1` (derivative where
`1 + e^{iu} ∉ (−∞, 0]`) has the derivative `−√5/(2φ) < 0` at `−iL`. All four bounds are proved.
[formalises: v285 Lemma P401 (2)] -/
theorem n77_ab2_P401b : n77_ab2_P401b_stmt := by
  have hs := n77_ab2_saddle_values
  refine ⟨hs.1, ?_, ?_, ?_, fun u hu ↦ n77_ab2_hasDerivAt_Phic hu,
    fun u hu ↦ n77_ab2_Phic_eq_Phim hu, fun σ hσ ↦ ⟨fun v hv ↦ n77_ab2_bottom hv hσ,
    fun y h0 h1 ↦ ⟨n77_ab2_vert_right h0 h1 hσ, n77_ab2_vert_left h0 h1 hσ⟩,
    fun u ↦ (n77_ab2_tails (u := u) hσ).1, fun u ↦ (n77_ab2_tails (u := u) hσ).2⟩⟩
  · rw [← hs.2.1]; exact n77_ab2_hasDerivAt_Phic n77_ab2_saddle_slit
  · rw [← hs.2.2]; exact n77_ab2_hasDerivAt_Phi1 n77_ab2_saddle_slit
  · have := Real.goldenRatio_pos
    have : 0 < √5 := by positivity
    have : 0 < √5 / (2 * Real.goldenRatio) := by positivity
    linarith

/-- **Lemma P401** of v285 (both parts).

Scope: part (1) is `n77_ab1_P401a` (series version of `Φ_{−1}` on the real line), part (2) is
`n77_ab2_P401b` (continuation `Li2c`, saddle `−i·log φ`, the four U-contour bounds).
[formalises: v285 Lemma P401] -/
theorem n77_ab2_P401 :
    ((∀ u s : ℝ, ((n77_ab1_Phim u).re + s * (n77_ab1_Phim u).im) / (1 + s ^ 2) ≤ n77_ab1_K) ∧
      n77_ab1_K < 0.053 ∧ (0.053 : ℝ) < π ^ 2 / 180 ∧
      ∀ Λ : ℝ, 0 < Λ → ∀ u s : ℝ, 2 * π + 2 * Λ ≤ |u| → |s| ≤ Λ →
        (n77_ab1_Phim u).re + s * (n77_ab1_Phim u).im ≤ -u ^ 2 / 4) ∧
    n77_ab2_P401b_stmt :=
  ⟨n77_ab1_P401a, n77_ab2_P401b⟩

end MockTheta.N77
