module

public import MockTheta.N43J
public import MockTheta.N45P350
public import QSeries.Analytic.StripShift
import Mathlib.Tactic

/-!
# v254 Lemma P344: the three-term relation of the state integrals at real `x`

Real `x > 0`, `b = √x`, `Ψ = n29_Psi x (n29_c x)` the continuation of `1/Φ_b` (Faddeev's
integral), `I(u) = n29_FI δ x u = ∫_L e^{−πiy² + 2πuy}·Ψ(y) dy`, `L = e^{−iδ}ℝ`, `0 < δ < π/2`.

* `n46_Psi_shift`: `Ψ(y + i/b) = (1 + e^{πi/x}·e^{2πy/b})·Ψ(y)` (the functional equation in the
  direction `i/b`; in `w = 2πby` it is the step `N ↦ N + 1` of the definition of `Ψ`), for
  `Re y ≠ 0` or `Im(2πby) ≥ −π`;
* `n46_g_bound`: `|e^{−πiy² + 2πuy}Ψ(y)| ≤ Ce^{−|t|}` at `y = e^{−iδ}(t + is)`, `0 ≤ s ≤ s₁`
  (`N43.n43_left_bound`, `N43.n43_right_bound` far out, compactness in the middle);
* `n46_I_shift`: `I(u − 1/b) = e^{2πiu/b − πi/x}·(I(u) + e^{πi/x}·I(u + 1/b))` for real `u`
  (`L` is moved to `L + i/b` across a strip without poles,
  `QSeries.Analytic.integral_horizontal_eq`);
* `n46_lemmaP344`: for `x = 1/X`, `X` odd, every real `a`:
  `I((a − 1)/b) + z^X·I(a/b) = z^X·I((a + 1)/b)`, `z^X = e^{2πiaX}`;
* `n46_lemmaP350`: v258 Lemma P350 for `I_n = I((a + n)/b)` without the hypothesis.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N46

open MockTheta.Z9 MockTheta.N29 MockTheta.N43 QSeries.Analytic

/-! ### The functional equation of `Ψ` -/

lemma n46_f_shift (x w : ℂ) (j : ℤ) : n29_f x (w + 2 * π * I) j = n29_f x w (j - 1) := by
  unfold n29_f; congr 2; push_cast; ring

lemma n46_P_shift (x w : ℂ) (N : ℤ) (h : 0 ≤ N ∨ n29_f x w (-1) ≠ 0) :
    n29_P x (w + 2 * π * I) (N + 1) = n29_f x w (-1) * n29_P x w N := by
  unfold n29_P
  rcases le_or_gt 0 N with hN | hN
  · rw [if_pos (by omega), if_pos hN, show (N + 1).toNat = N.toNat + 1 by omega,
      Finset.prod_range_succ', mul_comm]
    congr 1
    · rw [n46_f_shift]; norm_num
    · apply Finset.prod_congr rfl; intro j _
      rw [n46_f_shift]; congr 1; push_cast; ring
  · have hf : n29_f x w (-1) ≠ 0 := h.resolve_left (by omega)
    simp only [show ¬ (0 : ℤ) ≤ N by omega, ↓reduceIte]
    have hM : (-N).toNat = (-(N + 1)).toNat + 1 := by omega
    have hprod : ∏ k ∈ Finset.range (-N).toNat, n29_f x w (-1 - k) =
        (∏ k ∈ Finset.range (-(N + 1)).toNat, n29_f x (w + 2 * π * I) (-1 - k)) *
          n29_f x w (-1) := by
      rw [hM, Finset.prod_range_succ']
      congr 1
      apply Finset.prod_congr rfl; intro k _
      rw [n46_f_shift]; congr 1; push_cast; ring
    rw [hprod, mul_inv, mul_left_comm, mul_inv_cancel₀ hf, mul_one]
    split_ifs with h0
    · have h1 : (N + 1).toNat = 0 := by omega
      have h2 : (-(N + 1)).toNat = 0 := by omega
      rw [h1, h2]; simp
    · rfl

lemma n46_N_shift (w : ℂ) : n29_N (w + 2 * π * I) = n29_N w + 1 := by
  unfold n29_N
  have hpi := Real.pi_pos
  rw [show (w + 2 * π * I).im / (2 * π) + 1 / 2 = (w.im / (2 * π) + 1 / 2) + 1 by
    simp; field_simp; ring]
  exact Int.floor_add_one _

lemma n46_b_ne {x : ℝ} (hx : 0 < x) : z9_b (x : ℂ) ≠ 0 := by
  rw [n29_b_real hx]; exact_mod_cast (Real.sqrt_pos.2 hx).ne'

lemma n46_w_shift {x : ℝ} (hx : 0 < x) (y : ℂ) :
    n29_w x (y + I / z9_b x) = n29_w x y + 2 * π * I := by
  unfold n29_w; have := n46_b_ne hx; field_simp

lemma n46_f_neg_one {x : ℝ} (hx : 0 < x) (y : ℂ) :
    n29_f x (n29_w x y) (-1) = 1 + cexp (π * I / x) * cexp (2 * π * y / z9_b x) := by
  unfold n29_f n29_w
  have hb := n46_b_ne hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hb2 : z9_b (x : ℂ) ^ 2 = x := by
    rw [n29_b_real hx, ← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  rw [← Complex.exp_add]; congr 2
  rw [div_add_div _ _ hx0 hb, div_eq_div_iff hx0 (mul_ne_zero hx0 hb)]
  push_cast
  linear_combination (2 * π * y * x) * hb2

/-- **The functional equation** `Ψ(y + i/b) = (1 + e^{πi/x}e^{2πy/b})Ψ(y)`, where the factor is
`f₋₁(2πby)`, for `0 ≤ N(2πby)` or `f₋₁ ≠ 0`. -/
theorem n46_Psi_shift {x : ℝ} (hx : 0 < x) (c : ℝ) (y : ℂ)
    (h : 0 ≤ n29_N (n29_w x y) ∨ n29_f x (n29_w x y) (-1) ≠ 0) :
    n29_Psi x c (y + I / z9_b x) =
      (1 + cexp (π * I / x) * cexp (2 * π * y / z9_b x)) * n29_Psi x c y := by
  unfold n29_Psi
  rw [n46_w_shift hx, n46_N_shift, n29_T, n29_T, n46_P_shift _ _ _ h, ← n46_f_neg_one hx]
  rw [show n29_w (↑x) y + 2 * ↑π * I - 2 * ↑π * I * ↑(n29_N (n29_w (↑x) y) + 1) =
    n29_w (↑x) y - 2 * ↑π * I * ↑(n29_N (n29_w (↑x) y)) by push_cast; ring]
  ring

/-! ### The integrand -/

/-- `g_u(y) = e^{−πiy² + 2πuy}·Ψ(y)` at real `x`. -/
def n46_g (x : ℝ) (u y : ℂ) : ℂ := cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n29_Psi x (n29_c x) y

lemma n46_FI_eq (x δ : ℝ) (u : ℂ) :
    n29_FI δ x u = ∫ r : ℝ, n46_g x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  unfold n29_FI
  simp only [ofReal_im, lt_irrefl, ite_false]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only [n29_gI, n46_g, mul_one]

/-- Points off the imaginary axis and points with `Im y ≥ 0` are not zeros of `Φ_b`. -/
lemma n46_good {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : y.re ≠ 0 ∨ 0 ≤ y.im) : n29_good x y := by
  intro m n h
  have hb := n29_b_real hx
  rw [hb] at h
  have hβ := Real.sqrt_pos.2 hx
  rcases hy with hy | hy
  · apply hy; rw [h]; simp [div_re]
  · have := congrArg Complex.im h
    simp [div_im] at this
    have h1 : 0 < ((m : ℝ) + 1 / 2) / Real.sqrt x + ((n : ℝ) + 1 / 2) * Real.sqrt x := by
      positivity
    have e : ((m : ℝ) + 1 / 2) * Real.sqrt x / Real.sqrt x ^ 2 =
        ((m : ℝ) + 1 / 2) / Real.sqrt x := by field_simp
    nlinarith [e]

lemma n46_c_valid {x : ℝ} (hx : 0 < x) :
    0 < n29_c x ∧ n29_c x < 1 ∧ n29_c x < ((x : ℂ)⁻¹).re :=
  n29_c_valid (by rw [← ofReal_inv, ofReal_re]; positivity)

lemma n46_g_diff {x : ℝ} (hx : 0 < x) (u : ℂ) {y : ℂ} (hy : y.re ≠ 0 ∨ 0 ≤ y.im) :
    DifferentiableAt ℂ (n46_g x u) y := by
  obtain ⟨hc, hc1, hcx⟩ := n46_c_valid hx
  have hP := (n29_differentiableAt_Psi (by simpa using hx) hc hc1 hcx (n46_good hx hy)).comp y
    (f := fun y : ℂ ↦ ((x : ℂ), y)) (by fun_prop)
  unfold n46_g
  exact (by fun_prop : DifferentiableAt ℂ
    (fun y : ℂ ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) y).mul hP

lemma n46_line_re (δ t s : ℝ) :
    (cexp (-(δ * I)) * (t + s * I)).re = t * Real.cos δ + s * Real.sin δ := by
  simp [Complex.mul_re, Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg]; ring

lemma n46_line_im (δ t s : ℝ) :
    (cexp (-(δ * I)) * (t + s * I)).im = -(t * Real.sin δ) + s * Real.cos δ := by
  simp [Complex.mul_im, Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg]; ring

lemma n46_line_norm (δ t s : ℝ) : |t| ≤ ‖cexp (-(δ * I)) * (t + s * I)‖ := by
  rw [norm_mul, n43_e_norm, one_mul]
  have := Complex.abs_re_le_norm ((t : ℂ) + s * I)
  simpa using this

/-- `cos α·|y| ≤ X` if `0 ≤ X`, `X² = Re(y)²` and `cos α·|Im y| ≤ sin α·X`. -/
lemma n46_wedge {y : ℂ} {α X : ℝ} (hα0 : 0 ≤ α) (hα : α < π / 2) (hX : 0 ≤ X)
    (hXre : X ^ 2 = y.re ^ 2) (h : Real.cos α * |y.im| ≤ Real.sin α * X) :
    Real.cos α * ‖y‖ ≤ X := by
  have hc : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα.le⟩
  have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  have hn : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp := Real.sin_sq_add_cos_sq α
  have h2 : (Real.cos α * |y.im|) ^ 2 ≤ (Real.sin α * X) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, sq_abs] at h2
  have : (Real.cos α * ‖y‖) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, hn]; nlinarith
  exact (sq_le_sq₀ (by positivity) hX).1 this

/-- `exp(−At² + B|t| + D) ≤ exp(D + (B + 1)²/(4A))·e^{−|t|}`. -/
lemma n46_gauss_le {A B D t : ℝ} (hA : 0 < A) :
    Real.exp (-(A * t ^ 2) + B * |t| + D) ≤
      Real.exp (D + (B + 1) ^ 2 / (4 * A)) * Real.exp (-(1 * |t|)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [h1]
  have : 0 ≤ (A * |t| - (B + 1) / 2) ^ 2 / A := by positivity
  have e : (A * |t| - (B + 1) / 2) ^ 2 / A =
      A * |t| ^ 2 - (B + 1) * |t| + (B + 1) ^ 2 / (4 * A) := by
    field_simp; ring
  linarith

lemma n46_line_good (δ t s : ℝ) (hc : 0 < Real.cos δ) (hs : 0 ≤ s) :
    (cexp (-(δ * I)) * (t + s * I)).re ≠ 0 ∨ 0 ≤ (cexp (-(δ * I)) * (t + s * I)).im := by
  by_cases h : (cexp (-(δ * I)) * (t + s * I)).re = 0
  · right
    rw [n46_line_re] at h
    rw [n46_line_im]
    have hp := Real.sin_sq_add_cos_sq δ
    have : (-(t * Real.sin δ) + s * Real.cos δ) * Real.cos δ = s := by
      linear_combination (-Real.sin δ) * h + s * hp
    by_contra hn; push Not at hn
    nlinarith
  · left; exact h

lemma n46_reim_le (δ t s s₁ : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ s₁) :
    (t * Real.cos δ + s * Real.sin δ) * (-(t * Real.sin δ) + s * Real.cos δ) ≤
      -(Real.cos δ * Real.sin δ * t ^ 2) + s₁ * |t| + s₁ ^ 2 := by
  have hc := Real.cos_sq_le_one δ
  have hsn := Real.sin_sq_le_one δ
  have hc0 := sq_nonneg (Real.cos δ)
  have hs0 := sq_nonneg (Real.sin δ)
  have h1 : t * s * (Real.cos δ ^ 2 - Real.sin δ ^ 2) ≤ s₁ * |t| := by
    have : |t * s * (Real.cos δ ^ 2 - Real.sin δ ^ 2)| ≤ |t| * s₁ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs]
      have : |Real.cos δ ^ 2 - Real.sin δ ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |t| * s * |Real.cos δ ^ 2 - Real.sin δ ^ 2| ≤ |t| * s * 1 := by gcongr
        _ ≤ |t| * s₁ := by rw [mul_one]; gcongr
    linarith [le_abs_self (t * s * (Real.cos δ ^ 2 - Real.sin δ ^ 2))]
  have h2 : s ^ 2 * (Real.sin δ * Real.cos δ) ≤ s₁ ^ 2 := by
    have h3 : Real.sin δ * Real.cos δ ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin δ - Real.cos δ), Real.sin_sq_add_cos_sq δ]
    have h4 : s ^ 2 ≤ s₁ ^ 2 := pow_le_pow_left₀ hs hs₁ 2
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
    linarith
  have e : (t * Real.cos δ + s * Real.sin δ) * (-(t * Real.sin δ) + s * Real.cos δ) =
      -(Real.cos δ * Real.sin δ * t ^ 2) + t * s * (Real.cos δ ^ 2 - Real.sin δ ^ 2) +
        s ^ 2 * (Real.sin δ * Real.cos δ) := by ring
  rw [e]; linarith

/-- **The bound of the integrand on the strip** `y = e^{−iδ}(t + is)`, `0 ≤ s ≤ s₁`:
`|g_u(y)| ≤ Ce^{−|t|}`, real `u`. -/
theorem n46_g_bound {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) {s₁ : ℝ}
    (hs₁ : 0 ≤ s₁) : ∃ C : ℝ, ∀ t : ℝ, ∀ s ∈ Icc 0 s₁,
      ‖n46_g x u (cexp (-(δ * I)) * (t + s * I))‖ ≤ C * Real.exp (-(1 * |t|)) := by
  have hpi := Real.pi_pos
  set c := Real.cos δ with hcdef
  set σ := Real.sin δ with hσdef
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ⟩
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  set δ' := δ / 2 + π / 4
  set d := δ' - δ
  have hd0 : 0 < d := by simp only [d, δ']; linarith
  have hd1 : d < π / 2 := by simp only [d, δ']; linarith
  have hsd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hcd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith, hd1⟩
  have hδ'0 : 0 ≤ δ' := by simp only [δ']; positivity
  have hδ'2 : δ' < π / 2 := by simp only [δ']; linarith
  have hsδ' : 0 < Real.sin δ' := Real.sin_pos_of_pos_of_lt_pi (by simp only [δ']; positivity)
    (by linarith)
  obtain ⟨C₁, hC₁, _c₀, _hc₀, _S, hL⟩ := n43_left_bound hx hδ'0 hδ'2
  obtain ⟨c₀', hc₀', S', hR⟩ := n43_right_bound hx hδ0.le hδ
  set T := max (max S' 1) (max (s₁ * c / σ) (s₁ * Real.cos d / Real.sin d))
  have hT1 : 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTS : S' ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTc : s₁ * c / σ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTd : s₁ * Real.cos d / Real.sin d ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  -- the exponent
  set A₁ := 4 * π * (c * σ)
  set B₁ := 4 * π * s₁ + 2 * π * |u|
  set D₁ := 4 * π * s₁ ^ 2 + 2 * π * |u| * s₁
  set A₂ := 2 * π * (c * σ)
  set B₂ := 2 * π * s₁ + 2 * π * |u|
  set D₂ := 2 * π * s₁ ^ 2 + 2 * π * |u| * s₁
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  -- the middle part
  set F : ℝ × ℝ → ℂ := fun p ↦ n46_g x u (cexp (-(δ * I)) * (p.1 + p.2 * I))
  have hK : IsCompact (Icc (-T) T ×ˢ Icc 0 s₁) := isCompact_Icc.prod isCompact_Icc
  have hFc : ContinuousOn F (Icc (-T) T ×ˢ Icc 0 s₁) := by
    intro p hp
    have hg := (n46_g_diff hx u (n46_line_good δ p.1 p.2 hc hp.2.1)).continuousAt
    exact (hg.comp (f := fun p : ℝ × ℝ ↦ cexp (-(δ * I)) * (p.1 + p.2 * I))
      (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hFc
  refine ⟨max (max (Real.exp (D₁ + (B₁ + 1) ^ 2 / (4 * A₁)) * (1 / c₀'))
    (Real.exp (D₂ + (B₂ + 1) ^ 2 / (4 * A₂)) * C₁)) (max M 0 * Real.exp T), fun t s hs ↦ ?_⟩
  set y := cexp (-(δ * I)) * (t + s * I)
  have hre : y.re = t * c + s * σ := n46_line_re δ t s
  have him : y.im = -(t * σ) + s * c := n46_line_im δ t s
  have hn : |t| ≤ ‖y‖ := n46_line_norm δ t s
  have hRI : y.re * y.im ≤ -(c * σ * t ^ 2) + s₁ * |t| + s₁ ^ 2 := by
    rw [hre, him]; exact n46_reim_le δ t s s₁ hs.1 hs.2
  have hU : u * y.re ≤ |u| * (|t| + s₁) := by
    have h1 : |y.re| ≤ |t| + s₁ := by
      rw [hre]
      have hc1 := Real.cos_le_one δ
      have hs1 := Real.sin_le_one δ
      calc |t * c + s * σ| ≤ |t * c| + |s * σ| := abs_add_le _ _
        _ = |t| * c + s * σ := by
          rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hσ, abs_of_nonneg hs.1]
        _ ≤ |t| * 1 + s₁ * 1 := by
          gcongr
          · exact hs.2
        _ = |t| + s₁ := by ring
    calc u * y.re ≤ |u * y.re| := le_abs_self _
      _ = |u| * |y.re| := abs_mul _ _
      _ ≤ |u| * (|t| + s₁) := by gcongr
  have hg : ‖n46_g x u y‖ = Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) *
      ‖n29_Psi x (n29_c x) y‖ := by
    rw [n46_g, norm_mul, Complex.norm_exp, n43_re_quad]
  rcases le_or_gt T t with htR | htR
  · -- the right wedge
    have ht0 : 0 < t := by linarith
    have hy0 : y ≠ 0 := fun h ↦ by rw [h, norm_zero, abs_of_pos ht0] at hn; linarith
    have himle : y.im ≤ 0 := by
      rw [him]
      have : s₁ * c ≤ t * σ := by
        have := (div_le_iff₀ hσ).1 (hTc.trans htR); linarith
      linarith [mul_le_mul_of_nonneg_right hs.2 hc.le]
    have hrepos : 0 ≤ y.re := by rw [hre]; linarith [mul_pos ht0 hc, mul_nonneg hs.1 hσ.le]
    have hw : Real.cos δ * ‖y‖ ≤ y.re := by
      refine n46_wedge hδ0.le hδ hrepos rfl ?_
      rw [abs_of_nonpos himle, him, hre]
      nlinarith [mul_nonneg hs.1 (sq_nonneg c), mul_nonneg hs.1 (sq_nonneg σ)]
    have hr := hR y hy0 hw himle (hTS.trans (htR.trans (le_abs_self t |>.trans hn)))
    have hPsi : ‖n29_Psi x (n29_c x) y‖ ≤ Real.exp (2 * π * y.re * y.im) * (1 / c₀') := by
      have hq : ‖cexp (π * I * y ^ 2)‖ = Real.exp (-(2 * π * y.re * y.im)) := by
        rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im, sq]; ring
      rw [norm_mul, hq] at hr
      have h3 : Real.exp (2 * π * y.re * y.im) * Real.exp (-(2 * π * y.re * y.im)) = 1 := by
        rw [← Real.exp_add]; simp
      calc ‖n29_Psi x (n29_c x) y‖ = Real.exp (2 * π * y.re * y.im) *
            (Real.exp (-(2 * π * y.re * y.im)) * ‖n29_Psi x (n29_c x) y‖) := by
            rw [← mul_assoc, h3, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
    rw [hg]
    calc Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) * ‖n29_Psi x (n29_c x) y‖
        ≤ Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) *
          (Real.exp (2 * π * y.re * y.im) * (1 / c₀')) := by gcongr
      _ = Real.exp (4 * π * (y.re * y.im) + 2 * π * (u * y.re)) * (1 / c₀') := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(A₁ * t ^ 2) + B₁ * |t| + D₁) * (1 / c₀') := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
          have e1 := mul_le_mul_of_nonneg_left hRI (by positivity : (0 : ℝ) ≤ 4 * π)
          have e2 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 2 * π)
          simp only [A₁, B₁, D₁]; linarith
      _ ≤ Real.exp (D₁ + (B₁ + 1) ^ 2 / (4 * A₁)) * Real.exp (-(1 * |t|)) * (1 / c₀') := by
          gcongr; exact n46_gauss_le hA₁
      _ = Real.exp (D₁ + (B₁ + 1) ^ 2 / (4 * A₁)) * (1 / c₀') * Real.exp (-(1 * |t|)) := by
          ring
      _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
  rcases le_or_gt t (-T) with htL | htL
  · -- the left wedge
    have ht0 : t < 0 := by linarith
    have hy0 : y ≠ 0 := fun h ↦ by rw [h, norm_zero, abs_of_neg ht0] at hn; linarith
    have himge : 0 ≤ y.im := by
      rw [him]; linarith [mul_neg_of_neg_of_pos ht0 hσ, mul_nonneg hs.1 hc.le]
    have hsdd : Real.sin d = Real.sin δ' * c - Real.cos δ' * σ := by
      simp only [d]; rw [Real.sin_sub]
    have hcdd : Real.cos d = Real.cos δ' * c + Real.sin δ' * σ := by
      simp only [d]; rw [Real.cos_sub]
    have hkey : s * Real.cos d ≤ -t * Real.sin d := by
      have h1 : s₁ * Real.cos d ≤ -t * Real.sin d := by
        have := (div_le_iff₀ hsd).1 (hTd.trans (by linarith : T ≤ -t)); linarith
      linarith [mul_le_mul_of_nonneg_right hs.2 hcd.le]
    have hcond : Real.cos δ' * y.im ≤ Real.sin δ' * -y.re := by
      rw [him, hre]; rw [hsdd, hcdd] at hkey; linarith
    have hXpos : 0 ≤ -y.re := by
      have : 0 ≤ Real.cos δ' * y.im :=
        mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδ'2.le⟩) himge
      by_contra h; push Not at h
      have := mul_neg_of_pos_of_neg hsδ' (by linarith : -y.re < 0); linarith
    have hw : Real.cos δ' * ‖y‖ ≤ -y.re := by
      refine n46_wedge hδ'0 hδ'2 hXpos (by ring) ?_
      rw [abs_of_nonneg himge]; exact hcond
    have hl := (hL y hy0 hw himge).1
    rw [hg]
    calc Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) * ‖n29_Psi x (n29_c x) y‖
        ≤ Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) * C₁ := by gcongr
      _ ≤ Real.exp (-(A₂ * t ^ 2) + B₂ * |t| + D₂) * C₁ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hC₁.le
          have e1 := mul_le_mul_of_nonneg_left hRI (by positivity : (0 : ℝ) ≤ 2 * π)
          have e2 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 2 * π)
          simp only [A₂, B₂, D₂]; linarith
      _ ≤ Real.exp (D₂ + (B₂ + 1) ^ 2 / (4 * A₂)) * Real.exp (-(1 * |t|)) * C₁ := by
          gcongr; exact n46_gauss_le hA₂
      _ = Real.exp (D₂ + (B₂ + 1) ^ 2 / (4 * A₂)) * C₁ * Real.exp (-(1 * |t|)) := by ring
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)
  · -- the middle
    have hm := hM (t, s) ⟨⟨htL.le, htR.le⟩, hs⟩
    have habs : |t| ≤ T := abs_le.2 ⟨htL.le, htR.le⟩
    have h1 : 1 ≤ Real.exp T * Real.exp (-(1 * |t|)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖n46_g x u y‖ = ‖F (t, s)‖ := rfl
      _ ≤ max M 0 := hm.trans (le_max_left _ _)
      _ ≤ max M 0 * (Real.exp T * Real.exp (-(1 * |t|))) :=
          le_mul_of_one_le_right (le_max_right _ _) h1
      _ = max M 0 * Real.exp T * Real.exp (-(1 * |t|)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ### Moving the contour by `i/b` -/

/-- `f_u(ζ) = g_u(e^{−iδ}ζ)·e^{−iδ}`. -/
def n46_f (x δ : ℝ) (u ζ : ℂ) : ℂ := n46_g x u (cexp (-(δ * I)) * ζ) * cexp (-(δ * I))

lemma n46_f_diff {x δ : ℝ} (hx : 0 < x) (hc : 0 < Real.cos δ) (u : ℂ) {z : ℂ}
    (hz : 0 ≤ z.im) : DifferentiableAt ℂ (n46_f x δ u) z := by
  have h := n46_line_good δ z.re z.im hc hz
  rw [Complex.re_add_im] at h
  unfold n46_f
  exact ((n46_g_diff hx u h).comp z (by fun_prop)).mul_const _

lemma n46_f_bound {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) {s₁ : ℝ}
    (hs₁ : 0 ≤ s₁) : ∃ C : ℝ, ∀ t : ℝ, ∀ s ∈ Icc 0 s₁,
      ‖n46_f x δ u (t + s * I)‖ ≤ C * Real.exp (-(1 * |t|)) := by
  obtain ⟨C, hC⟩ := n46_g_bound hx hδ0 hδ u hs₁
  exact ⟨C, fun t s hs ↦ by rw [n46_f, norm_mul, n43_e_norm, mul_one]; exact hC t s hs⟩

lemma n46_FI_eq_f (x δ : ℝ) (u : ℂ) :
    n29_FI δ x u = ∫ t : ℝ, n46_f x δ u (t + (0 : ℝ) * I) := by
  rw [n46_FI_eq]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only [n46_f, ofReal_zero, zero_mul, add_zero, mul_comm (r : ℂ)]

lemma n46_integrable {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) :
    Integrable fun t : ℝ ↦ n46_f x δ u (t + (0 : ℝ) * I) := by
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ⟩
  obtain ⟨C, hC⟩ := n46_f_bound hx hδ0 hδ u le_rfl
  refine integrable_horizontal_of_bound one_pos ?_ fun t ↦ hC t 0 ⟨le_rfl, le_rfl⟩
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  exact ((n46_f_diff hx hc u (by simp)).continuousAt).comp (by fun_prop)

lemma n46_e_shift (δ : ℝ) :
    cexp (-(δ * I)) * ((Real.cos δ : ℂ) * I - Real.sin δ) = I := by
  have h : ((Real.cos δ : ℂ) * I - Real.sin δ) = I * cexp (δ * I) := by
    rw [Complex.exp_mul_I]; push_cast; ring_nf; rw [I_sq]; ring
  rw [h, mul_left_comm, ← Complex.exp_add]; simp

lemma n46_exp_quad (b x v y : ℂ) (hb : b ≠ 0) (hbx : b ^ 2 = x) :
    -(π * I * (y + I / b) ^ 2) + 2 * π * v * (y + I / b) =
      (π * I / x + 2 * π * I * v / b) + (-(π * I * y ^ 2) + 2 * π * (v + 1 / b) * y) := by
  subst hbx
  field_simp
  ring_nf
  rw [I_sq]; ring_nf
  rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring

lemma n46_g_shift {x : ℝ} (hx : 0 < x) (v y : ℂ)
    (h : 0 ≤ n29_N (n29_w x y) ∨ n29_f x (n29_w x y) (-1) ≠ 0) :
    n46_g x v (y + I / z9_b x) = cexp (π * I / x + 2 * π * I * v / z9_b x) *
      (n46_g x (v + 1 / z9_b x) y + cexp (π * I / x) * n46_g x (v + 2 / z9_b x) y) := by
  have hb2 : z9_b (x : ℂ) ^ 2 = x := by
    rw [n29_b_real hx, ← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  unfold n46_g
  rw [n46_Psi_shift hx _ y h, n46_exp_quad _ _ v y (n46_b_ne hx) hb2, Complex.exp_add]
  have E2 : cexp (-(π * I * y ^ 2) + 2 * π * (v + 1 / z9_b x) * y) *
      (cexp (π * I / x) * cexp (2 * π * y / z9_b x)) =
      cexp (π * I / x) * cexp (-(π * I * y ^ 2) + 2 * π * (v + 2 / z9_b x) * y) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (cexp (π * I / x + 2 * π * I * v / z9_b x) *
    n29_Psi x (n29_c x) y) * E2

lemma n46_shift_cond {x δ : ℝ} (hx : 0 < x) (hc : 0 < Real.cos δ) (t : ℝ) :
    0 ≤ n29_N (n29_w x (t * cexp (-(δ * I)))) ∨
      n29_f x (n29_w x (t * cexp (-(δ * I)))) (-1) ≠ 0 := by
  rcases eq_or_ne t 0 with ht | ht
  · left; subst ht; simp [n29_N, n29_w]; exact Int.floor_nonneg.2 (by norm_num)
  · right
    rw [n46_f_neg_one hx]
    intro h0
    have h1 : ‖cexp (π * I / x) * cexp (2 * π * (t * cexp (-(δ * I))) / z9_b x)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    have h2 : ‖cexp (π * I / x)‖ = 1 := by
      rw [show π * I / (x : ℂ) = ((π / x : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [norm_mul, h2, one_mul, n29_b_real hx, n43_norm_exp_ker] at h1
    have h3 : (t * cexp (-(δ * I))).re = t * Real.cos δ := by
      rw [re_ofReal_mul, n43_e_re]
    rw [Real.exp_eq_one_iff, h3] at h1
    have hβ := Real.sqrt_pos.2 hx
    have : t * Real.cos δ = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · have := Real.pi_pos; nlinarith
      · linarith
    rcases mul_eq_zero.1 this with h | h
    · exact ht h
    · linarith

/-- **The three-term relation at real `u`**:
`I(u) = e^{πi/x + 2πiu/b}·(I(u + 1/b) + e^{πi/x}·I(u + 2/b))`. -/
theorem n46_I_shift0 {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) :
    n29_FI δ x u = cexp (π * I / x + 2 * π * I * u / z9_b x) *
      (n29_FI δ x (u + 1 / z9_b x) + cexp (π * I / x) * n29_FI δ x (u + 2 / z9_b x)) := by
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ⟩
  set s₁ := Real.cos δ / β
  set τ := Real.sin δ / β
  have hs₁ : 0 ≤ s₁ := by positivity
  obtain ⟨C, hC⟩ := n46_f_bound hx hδ0 hδ u hs₁
  have hstrip := integral_horizontal_eq (f := n46_f x δ u) (c₁ := 0) (c₂ := s₁)
    (fun z hz ↦ n46_f_diff hx hc u (by rw [uIcc_of_le hs₁] at hz; exact hz.1)) one_pos
    (fun t s hs ↦ hC t s (by rwa [uIcc_of_le hs₁] at hs))
  have hpt : ∀ t : ℝ, cexp (-(δ * I)) * (t + s₁ * I) =
      ((t + τ : ℝ) : ℂ) * cexp (-(δ * I)) + I / z9_b x := by
    intro t
    have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have e := n46_e_shift δ
    rw [hb]; simp only [s₁, τ]; push_cast at e ⊢
    linear_combination (1 / (β : ℂ)) * e
  set h : ℝ → ℂ := fun t ↦ n46_g x u (t * cexp (-(δ * I)) + I / z9_b x) * cexp (-(δ * I))
  have hshift : ∫ t : ℝ, n46_f x δ u (t + s₁ * I) = ∫ t : ℝ, h t := by
    rw [← integral_add_right_eq_self h τ]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [n46_f, h, hpt]
  set K := cexp (π * I / x + 2 * π * I * u / z9_b x)
  set P := cexp (π * I / x)
  have hu1 : (u : ℂ) + 1 / z9_b x = ((u + 1 / β : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have hu2 : (u : ℂ) + 2 / z9_b x = ((u + 2 / β : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have hhK : ∀ t : ℝ, h t = K * (n46_f x δ (u + 1 / z9_b x) (t + (0 : ℝ) * I) +
      P * n46_f x δ (u + 2 / z9_b x) (t + (0 : ℝ) * I)) := by
    intro t
    simp only [h, n46_f, ofReal_zero, zero_mul, add_zero, mul_comm (cexp (-(δ * I))) (t : ℂ)]
    rw [n46_g_shift hx u _ (n46_shift_cond hx hc t)]
    ring
  rw [n46_FI_eq_f, hstrip, hshift, integral_congr_ae (Eventually.of_forall hhK),
    integral_const_mul, integral_add, integral_const_mul, n46_FI_eq_f, n46_FI_eq_f]
  · rw [hu1]; exact n46_integrable hx hδ0 hδ _
  · rw [hu2]; exact (n46_integrable hx hδ0 hδ _).const_mul _

/-- **The shift identity at real `x` and real `u`**:
`I(u − 1/b) = e^{2πiu/b − πi/x}·(I(u) + e^{πi/x}·I(u + 1/b))`. -/
theorem n46_I_shift {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) :
    n29_FI δ x (u - 1 / z9_b x) = cexp (2 * π * I * u / z9_b x - π * I / x) *
      (n29_FI δ x u + cexp (π * I / x) * n29_FI δ x (u + 1 / z9_b x)) := by
  have hb : z9_b (x : ℂ) = Real.sqrt x := n29_b_real hx
  have hb0 := n46_b_ne hx
  have hb2 : z9_b (x : ℂ) ^ 2 = x := by
    rw [hb, ← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have h := n46_I_shift0 hx hδ0 hδ (u - 1 / Real.sqrt x)
  have e0 : ((u - 1 / Real.sqrt x : ℝ) : ℂ) = u - 1 / z9_b x := by rw [hb]; push_cast; ring
  rw [e0] at h
  rw [h, show (u : ℂ) - 1 / z9_b x + 1 / z9_b x = u by ring,
    show (u : ℂ) - 1 / z9_b x + 2 / z9_b x = u + 1 / z9_b x by ring]
  have hx2 : (x : ℂ) = (Real.sqrt x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have hs0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  congr 2
  rw [hb, hx2]; field_simp; ring

/-! ### Odd `X` -/

lemma n46_exp_odd {X : ℕ} (hX : Odd X) : cexp (π * I * X) = -1 := by
  obtain ⟨k, rfl⟩ := hX
  rw [show (π : ℂ) * I * ((2 * k + 1 : ℕ) : ℂ) = (k : ℂ) * (2 * π * I) + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- `x = 1/X`. -/
abbrev n46_xX (X : ℕ) : ℝ := (X : ℝ)⁻¹

/-- [formalises: v254 Lemma P344]

Scope: the integrals are `n29_FI δ x`, `x = 1/X`, along `e^{−iδ}ℝ` with any `0 < δ < π/2`
(the text's contour `L`), `b = √x = z9_b x`, `z^X = e^{2πiaX}`, and `a` is real (the text:
every `a` with no zero of `Φ_b` between the contours). The general form at real `x` and real
`u` is `n46_I_shift`. -/
theorem n46_lemmaP344 {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) (a : ℝ) :
    n29_FI δ (n46_xX X) ((a - 1) / z9_b (n46_xX X)) +
        cexp (2 * π * a * X * I) * n29_FI δ (n46_xX X) (a / z9_b (n46_xX X)) =
      cexp (2 * π * a * X * I) * n29_FI δ (n46_xX X) ((a + 1) / z9_b (n46_xX X)) := by
  have hX0 : 0 < X := hX.pos
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  set x := n46_xX X
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hX1 : ((X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hxX : (x : ℂ) = ((X : ℂ))⁻¹ := by simp [x, n46_xX]
  have hx2 : (β : ℂ) ^ 2 = (X : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le, ← hxX]
  have h := n46_I_shift hx hδ0 hδ (a / β)
  have e1 : ((a / β : ℝ) : ℂ) - 1 / z9_b x = (a - 1) / z9_b x := by rw [hb]; push_cast; ring
  have e2 : ((a / β : ℝ) : ℂ) + 1 / z9_b x = (a + 1) / z9_b x := by rw [hb]; push_cast; ring
  have e3 : ((a / β : ℝ) : ℂ) = a / z9_b x := by rw [hb]; push_cast; ring
  have hP : cexp (π * I / x) = -1 := by
    rw [hxX, div_inv_eq_mul]; exact n46_exp_odd hX
  have hK : cexp (2 * π * I * ((a / β : ℝ) : ℂ) / z9_b x - π * I / x) =
      -cexp (2 * π * a * X * I) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, hP]
    have : 2 * π * I * ((a / β : ℝ) : ℂ) / z9_b x = 2 * π * a * X * I := by
      have hX2 : (X : ℂ) = ((β : ℂ) ^ 2)⁻¹ := by rw [hx2, inv_inv]
      rw [hb, hX2]; push_cast; field_simp
    rw [this]; ring
  rw [e1, e2, hK, e3, hP] at h
  rw [h]; ring

/-- [formalises: v258 Lemma P350]

Scope: `I_n = n29_FI δ x ((a + n)/b)`, `x = 1/X`, `X` odd, `a` real, `0 < δ < π/2`; `θ` is any
real number with `|θ| ≤ π` and `e^{iθ} = z^X = e^{2πiaX}`; `Y₊ = N45.n45_Yp θ` (v257 Lemma P347
(c)). The statement is that of `N45.n45_lemmaP350`, whose hypothesis is `n46_lemmaP344`. -/
theorem n46_lemmaP350 {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) (a θ : ℝ)
    (hθ : |θ| ≤ π) (hθa : cexp (θ * I) = cexp (2 * π * a * X * I)) (Is : ℤ → ℂ)
    (hIs : ∀ n : ℤ, Is n = n29_FI δ (n46_xX X) ((a + n) / z9_b (n46_xX X))) :
    (-Is (-1) + cexp (θ * I) * Is 0 / N45.n45_Yp θ = N45.n45_Yp θ * Is 0 - cexp (θ * I) * Is 1) ∧
    ((∀ n : ℤ, Is (n + 1) = Is n + (cexp (θ * I))⁻¹ * Is (n - 1)) ∧
      (N45.n45_Yp θ / cexp (θ * I)) ^ 2 = N45.n45_Yp θ / cexp (θ * I) + (cexp (θ * I))⁻¹ ∧
      (-1 / N45.n45_Yp θ) ^ 2 = -1 / N45.n45_Yp θ + (cexp (θ * I))⁻¹ ∧
      N45.n45_Yp θ / cexp (θ * I) ≠ -1 / N45.n45_Yp θ ∧
      ‖-1 / N45.n45_Yp θ‖ ≤ 1 ∧ 1 ≤ ‖N45.n45_Yp θ / cexp (θ * I)‖ ∧
      ∃ A B : ℂ, (∀ n : ℤ, Is n = A * (N45.n45_Yp θ / cexp (θ * I)) ^ n +
          B * (-1 / N45.n45_Yp θ) ^ n) ∧
        -Is (-1) + cexp (θ * I) * Is 0 / N45.n45_Yp θ =
          cexp (θ * I) * (N45.n45_Yp θ / cexp (θ * I) - -1 / N45.n45_Yp θ) * B ∧
        (-Is (-1) + cexp (θ * I) * Is 0 / N45.n45_Yp θ = 0 ↔
          ∀ n : ℤ, Is n = (N45.n45_Yp θ / cexp (θ * I)) ^ n * Is 0)) := by
  refine N45.n45_lemmaP350 θ hθ Is fun n ↦ ?_
  have h := n46_lemmaP344 hX hδ0 hδ (a + n)
  have hZ : cexp (2 * π * ((a + n : ℝ) : ℂ) * X * I) = cexp (θ * I) := by
    rw [hθa, show 2 * π * ((a + n : ℝ) : ℂ) * X * I =
      2 * π * a * X * I + ((n * X : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hZ] at h
  rw [hIs, hIs, hIs]
  convert h using 3 <;> push_cast <;> ring_nf

end MockTheta.N46
