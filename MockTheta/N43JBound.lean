module

public import MockTheta.N43U
public import MockTheta.N33MBound
public import MockTheta.N39Phi
import Mathlib.Tactic

/-!
# v23 Lemma J: bounds for the kernel integrand at real `x` in the two wedges

Real `x > 0`, `b = √x`, `Ψ = n29_Psi x c` (`c = n29_c x`) the continuation of `1/Φ_b`
(Faddeev's integral). For `0 ≤ δ < π/2`:

* `n43_left_bound`: on the left wedge `{cos δ·|y| ≤ −Re y, Im y ≥ 0}` (`π − δ ≤ arg y ≤ π`),
  `|Ψ(y)| ≤ C`, and `|Ψ(y)| ≥ c₀ > 0` far out (`n33_m_core` with `y₀ = 0`, uniformly in the
  direction, including the real axis);
* `n43_right_bound`: on the right wedge `{cos δ·|y| ≤ Re y, Im y ≤ 0}` (`−δ ≤ arg y ≤ 0`),
  `|e^{πiy²}Ψ(y)| ≤ 1/c₀` far out (the inversion relation `n39_inversion`);
* `n43_jF x u y = e^{−πiy² + 2πuy}·Ψ(y)/(1 + e^{2πy/b})` and `n43_jF_bound`: for `u = a/b`,
  `0 < a < 1`, `|n43_jF| ≤ Ce^{−κ(p+q)}` at `y = ±(p·e^{−iδ} + q)`, `p, q ≥ 0`, `p + q ≥ R₀`;
* `n43_jF_diff`: `n43_jF x u` is holomorphic at every `y` with `Re y ≠ 0` and at `y = 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N43

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 QSeries.Analytic

/-- The kernel integrand `e^{−πiy² + 2πuy}·(1/Φ_b(y))/(1 + e^{2πy/b})` at real `x`. -/
def n43_jF (x : ℝ) (u y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n34_e_iPhi x y / (1 + cexp (2 * π * y / z9_b x))

lemma n43_iPhi_real {x : ℝ} (y : ℂ) : n34_e_iPhi x y = n29_Psi x (n29_c x) y := by
  unfold n34_e_iPhi; simp

/-- Points off the imaginary axis, and `0`, are not zeros of `Φ_b` (real `x > 0`). -/
lemma n43_good {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : y.re ≠ 0 ∨ y = 0) : n29_good x y := by
  intro m n h
  have hb := n29_b_real hx
  rw [hb] at h
  have hβ := Real.sqrt_pos.2 hx
  rcases hy with hy | hy
  · apply hy; rw [h]; simp [div_re]
  · rw [hy] at h
    have := congrArg Complex.im h
    simp [div_im] at this
    have h1 : 0 < ((m : ℝ) + 1 / 2) / Real.sqrt x + ((n : ℝ) + 1 / 2) * Real.sqrt x := by
      positivity
    have e : ((m : ℝ) + 1 / 2) * Real.sqrt x / Real.sqrt x ^ 2 =
        ((m : ℝ) + 1 / 2) / Real.sqrt x := by field_simp
    nlinarith [e]

lemma n43_ker_ne {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : y.re ≠ 0 ∨ y = 0) :
    1 + cexp (2 * π * y / z9_b x) ≠ 0 := by
  rw [n29_b_real hx]
  have hβ := Real.sqrt_pos.2 hx
  intro h
  have h1 : ‖cexp (2 * π * y / (Real.sqrt x : ℂ))‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  rw [Complex.norm_exp] at h1
  have h2 : (2 * π * y / (Real.sqrt x : ℂ)).re = 2 * π * y.re / Real.sqrt x := by
    rw [show (2 * π * y / (Real.sqrt x : ℂ)) = ((2 * π / Real.sqrt x : ℝ) : ℂ) * y by
      push_cast; ring, re_ofReal_mul]; ring
  rw [h2, Real.exp_eq_one_iff] at h1
  have hre : y.re = 0 := by
    have : 2 * π * y.re = 0 := by
      rwa [div_eq_zero_iff, or_iff_left hβ.ne'] at h1
    nlinarith [Real.pi_pos]
  rcases hy with hy | hy
  · exact hy hre
  · rw [hy] at h; norm_num at h

/-- `n43_jF x u` is holomorphic off the imaginary axis and at `0`. -/
lemma n43_jF_diff {x : ℝ} (hx : 0 < x) (u : ℂ) {y : ℂ} (hy : y.re ≠ 0 ∨ y = 0) :
    DifferentiableAt ℂ (n43_jF x u) y := by
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx)
  have hP : DifferentiableAt ℂ (fun y ↦ n34_e_iPhi x y) y :=
    (n39_iPhi_diff hslit (n43_good hx hy)).comp y (f := fun y : ℂ ↦ ((x : ℂ), y))
      (by fun_prop)
  unfold n43_jF
  exact ((by fun_prop : DifferentiableAt ℂ
    (fun y : ℂ ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) y).mul hP).div
    (by fun_prop) (n43_ker_ne hx hy)

/-! ### `Ψ` on the two wedges -/

theorem n43_left_bound {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ2 : δ < π / 2) :
    ∃ C > 0, ∃ c₀ > 0, ∃ S : ℝ, ∀ y : ℂ, y ≠ 0 → Real.cos δ * ‖y‖ ≤ -y.re → 0 ≤ y.im →
      ‖n29_Psi x (n29_c x) y‖ ≤ C ∧ (S ≤ ‖y‖ → c₀ ≤ ‖n29_Psi x (n29_c x) y‖) := by
  have hpi := Real.pi_pos
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hxinv : 0 < ((x : ℂ)⁻¹).re := by
    rw [← ofReal_inv, ofReal_re]; positivity
  obtain ⟨hc, hc1, hcx⟩ := n29_c_valid hxinv
  set c := n29_c (x : ℂ)
  set l := π * (1 + x / 2)
  obtain ⟨r₁, hr₁, κ, hκ, hball⟩ := fadDen_lower (l := l) hx' hc hc1 hcx (by
    simp only [ofReal_re, l]; nlinarith)
  have hl : π < l := by simp only [l]; nlinarith
  have hden := (hball x (mem_closedBall_self hr₁.le)).2.2
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  set γ₁ := Real.cos δ / β
  have hγ₁ : 0 < γ₁ := by positivity
  set K := 2 / (κ * (l - π))
  set M := Real.exp (0 * β⁻¹ + 0) * (β / (π * γ₁) + 0 + 1 / 2)
  refine ⟨Real.exp (1 * K + M), by positivity, Real.exp (-(1 * K) - 2 * M),
    by positivity, Real.log 2 / (π * γ₁), fun y hy0 hre him ↦ ?_⟩
  set ρ := ‖y‖
  have hρ : 0 < ρ := norm_pos_iff.2 hy0
  set e : ℂ := -y / (ρ : ℂ)
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have he1 : ‖e‖ = 1 := by
    simp only [e, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact div_self hρ.ne'
  set δ' := -arg e
  have hee : cexp (-(δ' * I)) = e := by
    have h := Complex.norm_mul_exp_arg_mul_I e
    rw [he1, ofReal_one, one_mul] at h
    simp only [δ', ofReal_neg, neg_mul, neg_neg]; exact h
  have hyf : (0 : ℂ) + ((-ρ : ℝ) : ℂ) * cexp (-(δ' * I)) = y := by
    rw [hee, zero_add]; simp only [e]; push_cast; field_simp
  have hre' : 0 ≤ (z9_b (x : ℂ) * cexp (-(δ' * I))).re := by
    rw [hb, hee, show (β : ℂ) * e = ((β / ρ : ℝ) : ℂ) * (-y) by simp only [e]; push_cast; ring,
      re_ofReal_mul, neg_re]
    have : 0 ≤ -y.re := le_trans (by positivity) hre
    positivity
  have hγ : γ₁ ≤ (cexp (-(δ' * I)) / z9_b (x : ℂ)).re := by
    rw [hb, hee, show e / (β : ℂ) = ((1 / (ρ * β) : ℝ) : ℂ) * (-y) by
      simp only [e]; push_cast; field_simp, re_ofReal_mul, neg_re]
    simp only [γ₁]
    rw [div_le_iff₀ hβ, one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hB : ‖z9_b (x : ℂ)‖ ≤ β := by rw [hb, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hB' : ‖(z9_b (x : ℂ))⁻¹‖ ≤ β⁻¹ := by
    rw [hb, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hε : |((x : ℂ)⁻¹).im| ≤ 0 := by rw [← ofReal_inv, ofReal_im, abs_zero]
  have hεB : 0 * β ≤ γ₁ / 2 := by rw [zero_mul]; positivity
  have hN0 : 0 ≤ (n29_w x ((0 : ℂ) + ((-ρ : ℝ) : ℂ) * cexp (-(δ' * I)))).im := by
    rw [hyf, n29_w, hb, show 2 * π * (β : ℂ) * y = ((2 * π * β : ℝ) : ℂ) * y by push_cast; ring,
      im_ofReal_mul]
    positivity
  obtain ⟨h1, h2⟩ := n33_m_core (x := x) (y₀ := 0) (s := -ρ) (δ := δ') (by linarith) hx' hc hc1
    hcx hκ hden hl hre' hγ₁ hγ hB hB' hε hεB hN0
  rw [hyf] at h1 h2
  simp only [norm_zero, mul_zero, Real.exp_zero] at h1 h2
  refine ⟨h1, fun hS ↦ h2 ?_⟩
  rw [abs_neg, abs_of_pos hρ, show (0 : ℝ) * β⁻¹ + 0 = 0 by ring, Real.exp_zero, one_mul]
  have : Real.log 2 ≤ π * γ₁ * ρ := by
    rw [div_le_iff₀ (by positivity)] at hS; linarith
  calc Real.exp (-(π * γ₁ * ρ)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

lemma n43_norm_K0 (x : ℝ) : ‖n39_K0 x‖ = 1 := by
  rw [n39_K0, Complex.norm_exp]
  have : (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12).re = 0 := by
    rw [← ofReal_inv, ← ofReal_add]
    simp [mul_re, div_re]
  rw [this, Real.exp_zero]

theorem n43_right_bound {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ2 : δ < π / 2) :
    ∃ c₀ > 0, ∃ S : ℝ, ∀ y : ℂ, y ≠ 0 → Real.cos δ * ‖y‖ ≤ y.re → y.im ≤ 0 → S ≤ ‖y‖ →
      ‖cexp (π * I * y ^ 2) * n29_Psi x (n29_c x) y‖ ≤ 1 / c₀ := by
  obtain ⟨C, hC, c₀, hc₀, S, h⟩ := n43_left_bound hx hδ0 hδ2
  refine ⟨c₀, hc₀, S, fun y hy0 hre him hS ↦ ?_⟩
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hρ : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hyre : y.re ≠ 0 := by have : 0 < Real.cos δ * ‖y‖ := by positivity
                             linarith
  have hl := (h (-y) (neg_ne_zero.2 hy0) (by rw [norm_neg, neg_re, neg_neg]; exact hre)
    (by rw [neg_im]; linarith)).2 (by rwa [norm_neg])
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx)
  have hinv := n39_inversion hslit (n43_good hx (Or.inl hyre))
    (n43_good hx (Or.inl (by rw [neg_re]; exact neg_ne_zero.2 hyre)))
  rw [n43_iPhi_real, n43_iPhi_real] at hinv
  have hn := congrArg norm hinv
  rw [norm_one, norm_mul, norm_mul, norm_mul, n43_norm_K0, one_mul] at hn
  have hP : 0 < ‖n29_Psi x (n29_c x) (-y)‖ := lt_of_lt_of_le hc₀ hl
  rw [norm_mul, le_div_iff₀ hc₀]
  calc ‖cexp (π * I * y ^ 2)‖ * ‖n29_Psi x (n29_c x) y‖ * c₀ ≤
      ‖cexp (π * I * y ^ 2)‖ * ‖n29_Psi x (n29_c x) y‖ * ‖n29_Psi x (n29_c x) (-y)‖ :=
        mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 1 := by rw [← hn]; ring

/-! ### The integrand -/

lemma n43_re_quad (u : ℝ) (y : ℂ) :
    (-(π * I * y ^ 2) + 2 * π * (u : ℂ) * y).re = 2 * π * y.re * y.im + 2 * π * u * y.re := by
  simp [mul_re, mul_im, sq]; ring

lemma n43_norm_exp_ker {β : ℝ} (y : ℂ) :
    ‖cexp (2 * π * y / (β : ℂ))‖ = Real.exp (2 * π * y.re / β) := by
  rw [Complex.norm_exp, show (2 * π * y / (β : ℂ)) = ((2 * π / β : ℝ) : ℂ) * y by
    push_cast; ring, re_ofReal_mul]; ring_nf

/-- **The bound on both wedges**: `|n43_jF x (a/b) (±(p·e^{−iδ} + q))| ≤ Ce^{−κ(p+q)}`. -/
theorem n43_jF_bound {x δ a : ℝ} (hx : 0 < x) (hδ0 : 0 ≤ δ) (hδ2 : δ < π / 2) (ha0 : 0 < a)
    (ha1 : a < 1) :
    ∃ C κ R₀ : ℝ, 0 < κ ∧ ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → R₀ ≤ p + q →
      ‖n43_jF x (a / z9_b x) (p * cexp (-(δ * I)) + q)‖ ≤ C * Real.exp (-(κ * (p + q))) ∧
      ‖n43_jF x (a / z9_b x) (-(p * cexp (-(δ * I)) + q))‖ ≤ C * Real.exp (-(κ * (p + q))) := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, c₀, hc₀, S, hL⟩ := n43_left_bound hx hδ0 hδ2
  obtain ⟨c₀', hc₀', S', hR⟩ := n43_right_bound hx hδ0 hδ2
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hsin : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  set κ := 2 * π * min a (1 - a) * Real.cos δ / β
  have hmin : 0 < min a (1 - a) := lt_min ha0 (by linarith)
  set T := max (max S S') (β * Real.log 2 / (2 * π))
  refine ⟨2 * max C₁ (1 / c₀'), κ, (max T 0 + 1) / Real.cos δ, by positivity,
    fun p q hp hq hpq ↦ ?_⟩
  rw [div_le_iff₀ hcos] at hpq
  set y : ℂ := p * cexp (-(δ * I)) + q
  have hyre : y.re = p * Real.cos δ + q := by
    simp [y, Complex.exp_re, Real.cos_neg]
  have hyim : y.im = -(p * Real.sin δ) := by
    simp [y, Complex.exp_im, Real.sin_neg]
  have hyn : ‖y‖ ≤ p + q := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, Complex.norm_real,
      Real.norm_of_nonneg hq, show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hX : Real.cos δ * (p + q) ≤ y.re := by
    rw [hyre]; nlinarith [Real.cos_le_one δ]
  have hT : T + 1 ≤ Real.cos δ * (p + q) := by
    have := le_max_left T 0; nlinarith
  have hXT : T + 1 ≤ y.re := hT.trans hX
  have hy0 : y ≠ 0 := fun h ↦ by
    rw [h, zero_re] at hXT
    have h1 := le_max_right (max S S') (β * Real.log 2 / (2 * π))
    have h2 : 0 ≤ β * Real.log 2 / (2 * π) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    linarith
  have hyS : max S S' ≤ ‖y‖ := by
    have h1 : max S S' ≤ T := le_max_left _ _
    linarith [re_le_norm y]
  have hylog : Real.log 2 ≤ 2 * π * y.re / β := by
    rw [le_div_iff₀ hβ]
    have h1 := le_max_right (max S S') (β * Real.log 2 / (2 * π))
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  have hXY : y.re * y.im ≤ 0 := by
    have hT0 : 0 ≤ T := le_trans (by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity) (le_max_right _ _)
    rw [hyim]; have : 0 ≤ y.re := by linarith [hXT]
    nlinarith [mul_nonneg hp hsin]
  have hcosn : Real.cos δ * ‖y‖ ≤ y.re := by
    nlinarith [hyn]
  have hu : (a / z9_b (x : ℂ) : ℂ) = ((a / β : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have hκ1 : κ ≤ 2 * π * (1 - a) * Real.cos δ / β := by
    simp only [κ]; gcongr; exact min_le_right _ _
  have hκ2 : κ ≤ 2 * π * a * Real.cos δ / β := by
    simp only [κ]; gcongr; exact min_le_left _ _
  constructor
  · -- the right wedge
    have hr := hR y hy0 hcosn (by rw [hyim]; nlinarith [mul_nonneg hp hsin])
      ((le_max_right _ _).trans hyS)
    have hE : 2 ≤ Real.exp (2 * π * y.re / β) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.2 hylog
    have hker : Real.exp (2 * π * y.re / β) / 2 ≤ ‖1 + cexp (2 * π * y / z9_b (x : ℂ))‖ := by
      have := norm_sub_norm_le (cexp (2 * π * y / z9_b (x : ℂ))) (-1)
      rw [hb, n43_norm_exp_ker, norm_neg, norm_one, sub_neg_eq_add, add_comm] at this
      rw [hb]; linarith
    have hkpos : 0 < ‖1 + cexp (2 * π * y / z9_b (x : ℂ))‖ :=
      lt_of_lt_of_le (by positivity) hker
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
    unfold n43_jF
    rw [norm_div, norm_mul, Complex.norm_exp, hu, n43_re_quad, n43_iPhi_real,
      div_le_iff₀ hkpos]
    have hexp : Real.exp (2 * π * y.re * y.im + 2 * π * (a / β) * y.re) *
        Real.exp (2 * π * y.re * y.im) ≤ Real.exp (2 * π * (a / β) * y.re) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have hdec : Real.exp (2 * π * (a / β) * y.re) * 2 ≤ 2 * Real.exp (-(κ * (p + q))) *
        Real.exp (2 * π * y.re / β) := by
      have : κ * (p + q) ≤ 2 * π * (1 - a) * y.re / β := by
        calc κ * (p + q) ≤ 2 * π * (1 - a) * Real.cos δ / β * (p + q) :=
              mul_le_mul_of_nonneg_right hκ1 (by linarith)
          _ = 2 * π * (1 - a) / β * (Real.cos δ * (p + q)) := by ring
          _ ≤ 2 * π * (1 - a) / β * y.re := by gcongr
          _ = _ := by ring
      have e : 2 * π * (a / β) * y.re = 2 * π * y.re / β - 2 * π * (1 - a) * y.re / β := by
        field_simp; ring
      have hA : 2 * π * (a / β) * y.re ≤ -(κ * (p + q)) + 2 * π * y.re / β := by linarith
      calc Real.exp (2 * π * (a / β) * y.re) * 2 = 2 * Real.exp (2 * π * (a / β) * y.re) := by
            ring
        _ ≤ 2 * Real.exp (-(κ * (p + q)) + 2 * π * y.re / β) := by gcongr
        _ = _ := by rw [Real.exp_add]; ring
    have hmax : 1 / c₀' ≤ max C₁ (1 / c₀') := le_max_right _ _
    calc Real.exp (2 * π * y.re * y.im + 2 * π * (a / β) * y.re) * ‖n29_Psi x (n29_c x) y‖
        ≤ Real.exp (2 * π * y.re * y.im + 2 * π * (a / β) * y.re) *
            (Real.exp (2 * π * y.re * y.im) * (1 / c₀')) :=
          mul_le_mul_of_nonneg_left hPsi (Real.exp_pos _).le
      _ ≤ Real.exp (2 * π * (a / β) * y.re) * (1 / c₀') := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ Real.exp (2 * π * (a / β) * y.re) * 2 * (max C₁ (1 / c₀')) / 2 := by
          have := mul_le_mul_of_nonneg_left hmax (Real.exp_pos (2 * π * (a / β) * y.re)).le
          linarith
      _ ≤ 2 * Real.exp (-(κ * (p + q))) * Real.exp (2 * π * y.re / β) * max C₁ (1 / c₀') / 2 := by
          gcongr
      _ = 2 * max C₁ (1 / c₀') * Real.exp (-(κ * (p + q))) *
            (Real.exp (2 * π * y.re / β) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hker (by positivity)
  · -- the left wedge
    have hl := hL (-y) (neg_ne_zero.2 hy0) (by rw [norm_neg, neg_re, neg_neg]; exact hcosn)
      (by rw [neg_im, hyim, neg_neg]; exact mul_nonneg hp hsin)
    have hE : Real.exp (2 * π * (-y).re / β) ≤ 1 / 2 := by
      rw [neg_re]
      calc Real.exp (2 * π * -y.re / β) ≤ Real.exp (-Real.log 2) :=
            Real.exp_le_exp.2 (by rw [mul_neg, neg_div]; linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hker : 1 / 2 ≤ ‖1 + cexp (2 * π * (-y) / z9_b (x : ℂ))‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-cexp (2 * π * (-y) / z9_b (x : ℂ)))
      rw [hb, norm_neg, n43_norm_exp_ker, norm_one, sub_neg_eq_add] at this
      rw [hb]; linarith
    have hkpos : 0 < ‖1 + cexp (2 * π * (-y) / z9_b (x : ℂ))‖ :=
      lt_of_lt_of_le (by norm_num) hker
    unfold n43_jF
    rw [norm_div, norm_mul, Complex.norm_exp, hu, n43_re_quad, n43_iPhi_real,
      div_le_iff₀ hkpos]
    have hexp : Real.exp (2 * π * (-y).re * (-y).im + 2 * π * (a / β) * (-y).re) ≤
        Real.exp (-(κ * (p + q))) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_re, neg_im]
      have : κ * (p + q) ≤ 2 * π * (a / β) * y.re := by
        calc κ * (p + q) ≤ 2 * π * a * Real.cos δ / β * (p + q) :=
              mul_le_mul_of_nonneg_right hκ2 (by linarith)
          _ = 2 * π * (a / β) * (Real.cos δ * (p + q)) := by ring
          _ ≤ 2 * π * (a / β) * y.re := by gcongr
      nlinarith
    have hmax : C₁ ≤ max C₁ (1 / c₀') := le_max_left _ _
    calc Real.exp (2 * π * (-y).re * (-y).im + 2 * π * (a / β) * (-y).re) *
          ‖n29_Psi x (n29_c x) (-y)‖ ≤ Real.exp (-(κ * (p + q))) * max C₁ (1 / c₀') :=
          mul_le_mul hexp (hl.1.trans hmax) (norm_nonneg _) (Real.exp_pos _).le
      _ = 2 * max C₁ (1 / c₀') * Real.exp (-(κ * (p + q))) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hker (by positivity)

end MockTheta.N43
