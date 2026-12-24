module

public import MockTheta.N29Psi
import Mathlib.Tactic

/-!
# Gluing the continuation `Ψ` with `1/Φ_b`, and the inversion relation of `Ψ` on a line

* `n29_inv_Phi_upper`, `n29_inv_Phi_lower`: for `Im x > 0` (resp. `Im x < 0`) the continuation
  `Ψ(x, y)` is `1/Φ_b(y)` at modulus `x` (resp. `1/x`, with `b(1/x) = 1/b`) wherever the
  numerator product does not vanish.
* `n29_Psi_inversion`: on the line `y = r e^{−iδ}`, `0 < δ < π/2 − |arg b|`,
  `Ψ(y)Ψ(−y) = Ψ(0)²e^{−πiy²}` for every `x` with `Re x > 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N29

open MockTheta.Z9 QSeries.Analytic

variable {x w : ℂ} {c : ℝ}

/-! ### The line `y = r e^{−iδ}` avoids the poles -/

theorem n29_good_line (hx : 0 < x.re) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (r : ℝ) : n29_good x (r * cexp (-(δ * I))) := by
  intro m n h
  set b := z9_b x with hbdef
  have hb := n29_b_ne hx
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hcos : Real.cos (arg b) = b.re / ‖b‖ := cos_arg hb
  have hsin : Real.sin (arg b) = b.im / ‖b‖ := sin_arg b
  obtain ⟨ha1, ha2⟩ := abs_lt.1 (show |arg b| < π / 2 - δ by linarith)
  have h1 : 0 < Real.cos (δ + arg b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (δ - arg b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_add, hcos, hsin] at h1
  rw [Real.cos_sub, hcos, hsin] at h2
  have k1 : 0 < Real.cos δ * b.re - Real.sin δ * b.im := by
    have : Real.cos δ * (b.re / ‖b‖) - Real.sin δ * (b.im / ‖b‖) =
      (Real.cos δ * b.re - Real.sin δ * b.im) / ‖b‖ := by ring
    rw [this] at h1; exact (div_pos_iff_of_pos_right hb0).1 h1
  have k2 : 0 < Real.cos δ * b.re + Real.sin δ * b.im := by
    have : Real.cos δ * (b.re / ‖b‖) + Real.sin δ * (b.im / ‖b‖) =
      (Real.cos δ * b.re + Real.sin δ * b.im) / ‖b‖ := by ring
    rw [this] at h2; exact (div_pos_iff_of_pos_right hb0).1 h2
  have hns : 0 < normSq b := normSq_pos.2 hb
  have e : (r : ℂ) = -(I * (cexp (δ * I) * ((m + 1 / 2) / b + (n + 1 / 2) * b))) := by
    have h0 : cexp (δ * I) * cexp (-(δ * I)) = 1 := by rw [← Complex.exp_add]; simp
    calc (r : ℂ) = cexp (δ * I) * (r * cexp (-(δ * I))) := by linear_combination (-r) * h0
      _ = _ := by rw [h]; ring
  have hZ : ((m + 1 / 2) / b + (n + 1 / 2) * b : ℂ) =
      ((m + 1 / 2 : ℝ) : ℂ) * b⁻¹ + ((n + 1 / 2 : ℝ) : ℂ) * b := by push_cast; ring
  rw [hZ] at e
  have him := congrArg Complex.im e
  have hE : cexp (δ * I) = Real.cos δ + Real.sin δ * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [hE] at him
  simp only [ofReal_im, neg_im, mul_im, I_re, I_im, zero_mul, one_mul, mul_re, add_re,
    add_im, ofReal_re, inv_re, inv_im, mul_zero, sub_zero, zero_add, add_zero,
    mul_one] at him
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have key : 0 < (m + 1 / 2) * ((Real.cos δ * b.re + Real.sin δ * b.im) / normSq b) +
      (n + 1 / 2) * (Real.cos δ * b.re - Real.sin δ * b.im) := by positivity
  have : (m + 1 / 2) * ((Real.cos δ * b.re + Real.sin δ * b.im) / normSq b) +
      (n + 1 / 2) * (Real.cos δ * b.re - Real.sin δ * b.im) = 0 := by
    rw [neg_div] at him; field_simp at him ⊢; linarith
  linarith

lemma n29_good_line_neg (hx : 0 < x.re) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (r : ℝ) : n29_good x (-(r * cexp (-(δ * I)))) := by
  have := n29_good_line hx hδ hδ' (-r)
  rwa [ofReal_neg, neg_mul] at this

/-! ### `b(1/x) = 1/b(x)` -/

theorem n29_b_inv (hx : 0 < x.re) : z9_b x⁻¹ = (z9_b x)⁻¹ := by
  have : x.arg ≠ π := slitPlane_arg_ne_pi (n29_slit hx)
  exact inv_cpow x _ this

/-! ### Shift relations of the products -/

lemma n29_ne_zero_of_re (hx : 0 < x.re) : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx

lemma n29_fadD_step (hxi : 0 < x.im) (v : ℂ) :
    fadD x v = (1 + cexp ((v - π * I) / x)) * fadD x (v - 2 * π * I) := by
  unfold fadD
  rw [qPochhammerInf_eq_one_sub_mul _ (fad_qtU hxi)]
  congr 2
  · rw [neg_mul, sub_neg_eq_add, ← Complex.exp_add]; congr 2; ring
  · rw [neg_mul, neg_mul, neg_mul, mul_assoc, ← Complex.exp_add]; congr 3; ring

lemma n29_fadNl_step (hxi : x.im < 0) (v : ℂ) :
    fadNl x v = (1 + cexp ((v + π * I) / x)) * fadNl x (v + 2 * π * I) := by
  unfold fadNl
  rw [qPochhammerInf_eq_one_sub_mul _ (fad_qtL hxi)]
  congr 2
  · rw [neg_mul, sub_neg_eq_add, ← Complex.exp_add]; congr 2; ring
  · rw [neg_mul, neg_mul, mul_assoc, ← Complex.exp_add]; ring_nf

lemma n29_f_nat (w : ℂ) (n : ℕ) :
    n29_f x w n = 1 + cexp ((w - 2 * π * I * n - π * I) / x) := by
  simp [n29_f]

lemma n29_f_neg (w : ℂ) (m : ℕ) :
    n29_f x w (-1 - m) = 1 + cexp ((w + 2 * π * I * m + π * I) / x) := by
  unfold n29_f; push_cast; congr 3; ring

lemma n29_fadD_shift_nat (hxi : 0 < x.im) (w : ℂ) (n : ℕ) :
    fadD x w = (∏ j ∈ Finset.range n, n29_f x w j) * fadD x (w - 2 * π * I * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, n29_fadD_step hxi (w - 2 * π * I * n), Finset.prod_range_succ,
      show ((n : ℤ) : ℤ) = ((n : ℕ) : ℤ) from rfl, n29_f_nat,
      show w - 2 * π * I * n - 2 * π * I = w - 2 * π * I * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    ring

lemma n29_fadD_shift_neg (hxi : 0 < x.im) (w : ℂ) (m : ℕ) :
    fadD x (w + 2 * π * I * m) =
      (∏ k ∈ Finset.range m, n29_f x w (-1 - k)) * fadD x w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [n29_fadD_step hxi, show w + 2 * π * I * ((m + 1 : ℕ) : ℂ) - 2 * π * I =
      w + 2 * π * I * m by push_cast; ring, ih, Finset.prod_range_succ, n29_f_neg,
      show w + 2 * π * I * ((m + 1 : ℕ) : ℂ) - π * I = w + 2 * π * I * m + π * I by
        push_cast; ring]
    ring

lemma n29_fadNl_shift_nat (hxi : x.im < 0) (w : ℂ) (n : ℕ) :
    fadNl x (w - 2 * π * I * n) = (∏ j ∈ Finset.range n, n29_f x w j) * fadNl x w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [n29_fadNl_step hxi, show w - 2 * π * I * ((n + 1 : ℕ) : ℂ) + 2 * π * I =
      w - 2 * π * I * n by push_cast; ring, ih, Finset.prod_range_succ, n29_f_nat,
      show w - 2 * π * I * ((n + 1 : ℕ) : ℂ) + π * I = w - 2 * π * I * n - π * I by
        push_cast; ring]
    ring

lemma n29_fadNl_shift_neg (hxi : x.im < 0) (w : ℂ) (m : ℕ) :
    fadNl x w = (∏ k ∈ Finset.range m, n29_f x w (-1 - k)) * fadNl x (w + 2 * π * I * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, n29_fadNl_step hxi (w + 2 * π * I * m), Finset.prod_range_succ, n29_f_neg,
      show w + 2 * π * I * m + 2 * π * I = w + 2 * π * I * ((m + 1 : ℕ) : ℂ) by push_cast; ring]
    ring

/-- `D(w) = P_N(w)·D(w − 2πiN)` (if `D(w − 2πiN) ≠ 0`). -/
lemma n29_fadD_P (hxi : 0 < x.im) (w : ℂ) (N : ℤ) (h : fadD x (w - 2 * π * I * N) ≠ 0) :
    fadD x w = n29_P x w N * fadD x (w - 2 * π * I * N) := by
  unfold n29_P
  rcases le_or_gt 0 N with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [ite_eq_left h0, Int.toNat_natCast, Int.cast_natCast]
    exact n29_fadD_shift_nat hxi w n
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h0.le
    subst hm
    rw [ite_eq_right (by omega), neg_neg, Int.toNat_natCast]
    rw [show w - 2 * π * I * ((-(m : ℤ) : ℤ) : ℂ) = w + 2 * π * I * m by push_cast; ring]
      at h ⊢
    rw [n29_fadD_shift_neg hxi] at h ⊢
    have hp := left_ne_zero_of_mul h
    rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]

/-- `N′(w − 2πiN) = P_N(w)·N′(w)` (if `N′(w) ≠ 0`). -/
lemma n29_fadNl_P (hxi : x.im < 0) (w : ℂ) (N : ℤ) (h : fadNl x w ≠ 0) :
    fadNl x (w - 2 * π * I * N) = n29_P x w N * fadNl x w := by
  unfold n29_P
  rcases le_or_gt 0 N with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [ite_eq_left h0, Int.toNat_natCast, Int.cast_natCast]
    exact n29_fadNl_shift_nat hxi w n
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h0.le
    subst hm
    rw [ite_eq_right (by omega), neg_neg, Int.toNat_natCast]
    rw [show w - 2 * π * I * ((-(m : ℤ) : ℤ) : ℂ) = w + 2 * π * I * m by push_cast; ring]
    rw [n29_fadNl_shift_neg hxi w m] at h ⊢
    have hp := left_ne_zero_of_mul h
    rw [← mul_assoc, inv_mul_cancel₀ hp, one_mul]

lemma n29_cexp_shift (w : ℂ) (N : ℤ) : cexp (w - 2 * π * I * N) = cexp w := by
  rw [Complex.exp_sub, show 2 * π * I * (N : ℂ) = N * (2 * π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

lemma n29_im_line (w : ℂ) (hx : 0 < x.re) :
    |(w - 2 * π * I * n29_N w).im| < π * (1 + x.re) := by
  obtain ⟨h1, h2⟩ := n29_N_spec w
  rw [n29_im_shift, abs_lt]
  have := mul_pos Real.pi_pos hx
  constructor <;> nlinarith

/-! ### Gluing with `1/Φ_b` -/

/-- Above the axis, `Ψ = 1/Φ_b` wherever the numerator `N(y)` does not vanish. -/
theorem n29_inv_Phi_upper (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {y : ℂ} (hN : z9_N x y ≠ 0) : (z9_Phi x y)⁻¹ = n29_Psi x c y := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 := n29_ne_zero_of_re hx
  set w := n29_w x y with hw
  have hNe : z9_N x y = fadN x w := rfl
  have key : w / x = 2 * π * y / z9_b x := by
    rw [div_eq_div_iff hx0 hb, hw, n29_w]; linear_combination (2 * π * y) * hb2
  have hDe : z9_D x y = fadD x w := by
    unfold z9_D fadD z9_aD z9_Qt; rw [key]
  have hper : fadN x (w - 2 * π * I * n29_N w) = fadN x w := by
    unfold fadN; rw [n29_cexp_shift]
  have hprod := fad_product_upper hxi hx hc hc1 hcx (n29_im_line w hx)
  rw [hper, ← hNe] at hprod
  have hD' : fadD x (w - 2 * π * I * n29_N w) ≠ 0 := fun h ↦ hN (by rw [← hprod, h, mul_zero])
  have hD := n29_fadD_P hxi w (n29_N w) hD'
  have he := Complex.exp_ne_zero (fadInt x (w - 2 * π * I * n29_N w) c)
  change _ = n29_T x c w (n29_N w)
  rw [z9_Phi, inv_div, n29_T, hDe, hD, ← hprod, Complex.exp_neg]
  field_simp

/-- Below the axis, `Ψ = 1/Φ_{1/b}` (modulus `1/x`) wherever its numerator does not vanish. -/
theorem n29_inv_Phi_lower (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {y : ℂ} (hN : z9_N x⁻¹ y ≠ 0) :
    (z9_Phi x⁻¹ y)⁻¹ = n29_Psi x c y := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 := n29_ne_zero_of_re hx
  have hbi := n29_b_inv hx
  set w := n29_w x y with hw
  have e1 : 2 * π * (z9_b x)⁻¹ * y = w / x := by
    rw [eq_div_iff hx0, hw, n29_w]; field_simp; linear_combination (-y) * hb2
  have e4 : 2 * π * y * z9_b x = w := by rw [hw, n29_w]; ring
  have hNe : z9_N x⁻¹ y = fadNl x w := by
    unfold z9_N fadNl z9_aN z9_Q
    rw [hbi, e1, div_eq_mul_inv (π * I), div_eq_mul_inv (2 * π * I)]
  have hDe : z9_D x⁻¹ y = fadDl x w := by
    unfold z9_D fadDl z9_aD z9_Qt
    rw [hbi, div_inv_eq_mul, div_inv_eq_mul, div_inv_eq_mul, e4]
  have hper : fadDl x (w - 2 * π * I * n29_N w) = fadDl x w := by
    unfold fadDl; rw [n29_cexp_shift]
  rw [hNe] at hN
  have hprod := fad_product_lower hxi hx hc hc1 hcx (n29_im_line w hx)
  rw [hper, n29_fadNl_P hxi w (n29_N w) hN] at hprod
  have he := Complex.exp_ne_zero (fadInt x (w - 2 * π * I * n29_N w) c)
  change _ = n29_T x c w (n29_N w)
  rw [z9_Phi, inv_div, n29_T, hDe, hNe, Complex.exp_neg]
  field_simp
  linear_combination hprod

/-! ### The numerator vanishes only on a null set of a line -/

/-- For `Im X > 0` and `κ ≠ 0`, `N(κr) ≠ 0` for almost every real `r`. -/
theorem n29_ae_N_ne_zero {X : ℂ} (hX : 0 < X.im) {κ : ℂ} (hκ : κ ≠ 0) :
    ∀ᵐ r : ℝ, z9_N X (r * κ) ≠ 0 := by
  have hq := z9_norm_Q_lt_one hX
  set u := 2 * π * z9_b X * κ with hu
  have hu0 : u ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hu, hpi, z9_b_ne_zero hX, hκ]
  set S : Set ℝ := range fun p : ℕ × ℤ ↦
    ((log (-(cexp (π * I * X) * z9_Q X ^ p.1))⁻¹ + p.2 * (2 * π * I)) / u).re
  have hS : S.Countable := countable_range _
  have h0 := hS.measure_zero volume
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with r hr h
  apply hr
  rw [z9_N, qPochhammerInf_eq_zero_iff _ hq] at h
  obtain ⟨i, hi⟩ := h
  have hC : -(cexp (π * I * X) * z9_Q X ^ i) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (z9_Q_ne_zero X)))
  have he : cexp (u * r) = cexp (log (-(cexp (π * I * X) * z9_Q X ^ i))⁻¹) := by
    rw [exp_log (inv_ne_zero hC)]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [z9_aN] at hi
    rw [← hi, hu]; ring_nf
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
  refine ⟨(i, k), ?_⟩
  simp only
  rw [← hk, mul_div_cancel_left₀ _ hu0, ofReal_re]

/-! ### The inversion relation on the line -/

lemma n29_N_zero_ne {X : ℂ} (hX : 0 < X.im) : z9_N X 0 ≠ 0 := by
  have := z9_N_neg_ne_zero hX (y := 0) (by simp [z9_cM])
  rwa [neg_zero] at this

/-- The algebra: if `A, B, Z` are `1/Φ_b` at `y, −y, 0`, then `AB = Z²e^{−πiy²}`. -/
lemma n29_inv_alg {X : ℂ} (hX : 0 < X.im) {y A B Z : ℂ} (hA : A = (z9_Phi X y)⁻¹)
    (hB : B = (z9_Phi X (-y))⁻¹) (hZ : Z = (z9_Phi X 0)⁻¹) (h1 : z9_N X y ≠ 0)
    (h2 : z9_N X (-y) ≠ 0) : A * B = Z ^ 2 * cexp (-(π * I * y ^ 2)) := by
  have h0 := n29_N_zero_ne hX
  have hy := z9_inversion hX y
  have hz := z9_inversion hX 0
  simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.exp_zero, mul_one] at hz
  have he := Complex.exp_ne_zero (π * I * y ^ 2)
  rw [hA, hB, hZ, z9_Phi, z9_Phi, z9_Phi, inv_div, inv_div, inv_div, Complex.exp_neg]
  set E := cexp (π * I * y ^ 2)
  field_simp
  linear_combination (z9_D X y * z9_D X (-y) * E) * hz -
    z9_D X 0 ^ 2 * hy

/-- The inversion relation on the line from a gluing `Ψ = 1/Φ` at a modulus `X`, `Im X > 0`. -/
lemma n29_inversion_of_glue {X : ℂ} (hX : 0 < X.im) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|)
    (hglue : ∀ y, z9_N X y ≠ 0 → (z9_Phi X y)⁻¹ = n29_Psi x c y) (r : ℝ) :
    n29_Psi x c (r * cexp (-(δ * I))) * n29_Psi x c (-(r * cexp (-(δ * I)))) =
      n29_Psi x c 0 ^ 2 * cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2)) := by
  set e := cexp (-(δ * I))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hcont : ∀ (g : ℝ → ℂ), Continuous g → (∀ r, n29_good x (g r)) →
      Continuous fun r ↦ n29_Psi x c (g r) := fun g hg hgood ↦
    continuous_iff_continuousAt.2 fun r ↦
      (n29_continuousAt_Psi hx hc hc1 hcx (hgood r)).comp (f := fun r ↦ (x, g r))
        (continuousAt_const.prodMk hg.continuousAt)
  have hg1 : Continuous fun r : ℝ ↦ (r : ℂ) * e := by fun_prop
  have hg2 : Continuous fun r : ℝ ↦ -((r : ℂ) * e) := by fun_prop
  have hL : Continuous fun r : ℝ ↦
      n29_Psi x c (r * e) * n29_Psi x c (-(r * e)) :=
    (hcont _ hg1 (n29_good_line hx hδ hδ')).mul (hcont _ hg2 (n29_good_line_neg hx hδ hδ'))
  have hR : Continuous fun r : ℝ ↦ n29_Psi x c 0 ^ 2 * cexp (-(π * I * (r * e) ^ 2)) := by
    fun_prop
  have hae1 := n29_ae_N_ne_zero hX he
  have hae2 := n29_ae_N_ne_zero hX (neg_ne_zero.2 he)
  have hae : (fun r : ℝ ↦ n29_Psi x c (r * e) * n29_Psi x c (-(r * e))) =ᵐ[volume]
      fun r : ℝ ↦ n29_Psi x c 0 ^ 2 * cexp (-(π * I * (r * e) ^ 2)) := by
    filter_upwards [hae1, hae2] with r h1 h2
    rw [mul_neg] at h2
    exact n29_inv_alg hX (hglue _ h1).symm (hglue _ h2).symm (hglue 0 (n29_N_zero_ne hX)).symm
      h1 h2
  exact congrFun ((Continuous.ae_eq_iff_eq volume hL hR).1 hae) r

lemma n29_inversion_upper (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) (r : ℝ) :
    n29_Psi x c (r * cexp (-(δ * I))) * n29_Psi x c (-(r * cexp (-(δ * I)))) =
      n29_Psi x c 0 ^ 2 * cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2)) :=
  n29_inversion_of_glue hxi hx hc hc1 hcx hδ hδ'
    (fun _ h ↦ n29_inv_Phi_upper hxi hx hc hc1 hcx h) r

lemma n29_inversion_lower (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) (r : ℝ) :
    n29_Psi x c (r * cexp (-(δ * I))) * n29_Psi x c (-(r * cexp (-(δ * I)))) =
      n29_Psi x c 0 ^ 2 * cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2)) := by
  have hX : 0 < (x⁻¹).im := by
    rw [z9_im_inv]; exact neg_pos.2 (div_neg_of_neg_of_pos hxi (normSq_pos.2
      (n29_ne_zero_of_re hx)))
  exact n29_inversion_of_glue hX hx hc hc1 hcx hδ hδ'
    (fun _ h ↦ n29_inv_Phi_lower hxi hx hc hc1 hcx h) r

/-- **The inversion relation of `Ψ` on the line** `y = r e^{−iδ}`, `0 < δ < π/2 − |arg b|`:
`Ψ(y)Ψ(−y) = Ψ(0)²e^{−πiy²}`, for every `x` with `Re x > 0` (and `0 < c < min(1, Re(1/x))`). -/
theorem n29_Psi_inversion (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) (r : ℝ) :
    n29_Psi x c (r * cexp (-(δ * I))) * n29_Psi x c (-(r * cexp (-(δ * I)))) =
      n29_Psi x c 0 ^ 2 * cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2)) := by
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · exact n29_inversion_lower hxi hx hc hc1 hcx hδ hδ' r
  swap
  · exact n29_inversion_upper hxi hx hc hc1 hcx hδ hδ' r
  -- `x` real: a limit from the upper half-plane
  set y := (r : ℂ) * cexp (-(δ * I))
  have hg0 : n29_good x 0 := by simpa using n29_good_line hx hδ hδ' 0
  have hcA : ∀ y', n29_good x y' → ContinuousAt (fun x' ↦ n29_Psi x' c y') x := fun y' hg ↦
    (n29_continuousAt_Psi hx hc hc1 hcx hg).comp (f := fun x' ↦ (x', y'))
      (continuousAt_id.prodMk continuousAt_const)
  have hL : ContinuousAt (fun x' ↦ n29_Psi x' c y * n29_Psi x' c (-y)) x :=
    (hcA _ (n29_good_line hx hδ hδ' r)).mul (hcA _ (n29_good_line_neg hx hδ hδ' r))
  have hR : ContinuousAt (fun x' ↦ n29_Psi x' c 0 ^ 2 * cexp (-(π * I * y ^ 2))) x :=
    ((hcA _ hg0).pow 2).mul continuousAt_const
  -- the hypotheses hold near `x`
  have hb := n29_b_ne hx
  have hslit : z9_b x ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h ↦ ?_, hb⟩
    rw [h, abs_of_pos Real.pi_pos] at hδ'
    linarith [Real.pi_pos]
  have hargc : ContinuousAt (fun x' ↦ π / 2 - |arg (z9_b x')|) x :=
    continuousAt_const.sub (((continuousAt_arg hslit).comp
      (n29_differentiableAt_b hx).continuousAt).abs)
  have hx0 := n29_ne_zero_of_re hx
  have ev1 : ∀ᶠ x' in 𝓝 x, 0 < x'.re :=
    continuousAt_const.eventually_lt continuous_re.continuousAt hx
  have ev2 : ∀ᶠ x' in 𝓝 x, c < (x'⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp (continuousAt_inv₀ hx0))
      hcx
  have ev3 : ∀ᶠ x' in 𝓝 x, δ < π / 2 - |arg (z9_b x')| :=
    continuousAt_const.eventually_lt hargc hδ'
  have hne : (𝓝[{z : ℂ | 0 < z.im}] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_setOfPred_lt_im]; exact hxi.ge
  have hev : (fun x' ↦ n29_Psi x' c y * n29_Psi x' c (-y)) =ᶠ[𝓝[{z : ℂ | 0 < z.im}] x]
      fun x' ↦ n29_Psi x' c 0 ^ 2 * cexp (-(π * I * y ^ 2)) := by
    filter_upwards [nhdsWithin_le_nhds (ev1.and (ev2.and ev3)), self_mem_nhdsWithin] with x' h h'
    exact n29_inversion_upper h' h.1 hc hc1 h.2.1 hδ h.2.2 r
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

end MockTheta.N29
