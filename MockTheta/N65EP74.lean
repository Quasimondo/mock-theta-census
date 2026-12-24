module

public import MockTheta.N64EP74iii
public import QSeries.Analytic.CoshMomentODE
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
# v95 Lemma P74 (v): `u₁`, `u₃` are eigenfunctions of the hyperbolic Laplacian

For the `K₀`-series `u_a(τ) = √v·Σ_n w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)` of
`MockTheta.N60FLemmaP79` (`τ = u + iv`, `r = a + n`, `K₀(t) = ∫₀^∞ e^{−t cosh s} ds`), with
`|Q(r)| ≥ μ > 0` on the coset:

`v²(∂ᵤ² + ∂ᵥ²)u_a = −¼·u_a` (`n65e_laplace`),

i.e. `Δu_a = ¼u_a` for `Δ = −v²(∂ᵤ² + ∂ᵥ²)`. Each term `√v·K₀(αv)e(Qu)` (`α = 2π|Q|`)
satisfies the equation by Bessel's equation for `K₀`
(`QSeries.Analytic.hasDerivAt_sqrtK0D`); the series may be differentiated twice termwise in `u`
and in `v`, because `(1 + α²)(K₀ + K₁)(αv)·w(r)` has a Gaussian majorant in `r`, uniformly on
`v ≥ v₁ > 0` (`n65e_lkey`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N65

open MockTheta.ZwegersS MockTheta.N60 QSeries.Analytic

variable {k : ℕ} {a : ℝ × ℝ}

lemma n65e_K0_eq (t : ℝ) : V209.K0 t = coshMoment 0 t := by
  simp [V209.K0, coshMoment]

/-- `Q_n = Q(a + n)`. -/
abbrev n65e_lQ (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) : ℝ := n60f_Q k (n60f_pt a n)

/-- `α_n = 2π|Q_n|`. -/
abbrev n65e_lal (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) : ℝ := 2 * π * |n65e_lQ k a n|

/-- The weight and sign `w(r)(−1)^{n+ν}`. -/
def n65e_lW (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  (n60f_w k (n60f_X k (n60f_pt a n)) (n60f_Y k (n60f_pt a n)) : ℂ) * (-1 : ℂ) ^ (n.1 + n.2)

/-- `e(Q_n x)`. -/
def n65e_lE (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) (x : ℝ) : ℂ :=
  cexp (2 * π * I * n65e_lQ k a n * x)

/-- The term `w(r)(−1)^{n+ν}·√y·K₀(α_n y)·e(Q_n x)` of `u_a(x + iy)`. -/
def n65e_lT (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) (x y : ℝ) : ℂ :=
  n65e_lW k a n * n65e_lE k a n x * (sqrtK0 (n65e_lal k a n) y : ℂ)

lemma n65e_u_eq (x y : ℝ) : n60f_u k a (x + y * I) = ∑' n, n65e_lT k a n x y := by
  rw [n60f_u_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [n60f_term, n65e_lT, n65e_lW, n65e_lE, sqrtK0, n65e_K0_eq, add_im, ofReal_im,
    mul_im, I_re, I_im, mul_zero, mul_one, zero_add, add_re, ofReal_re, mul_re, sub_zero, add_zero]
  push_cast
  ring

lemma n65e_norm_lW (n : ℤ × ℤ) : ‖n65e_lW k a n‖ =
    n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n) := by
  rw [n65e_lW, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, norm_real,
    Real.norm_eq_abs, ← n60f_rho_eq_w, abs_of_nonneg (n60f_w_nonneg _)]

lemma n65e_norm_lE (n : ℤ × ℤ) (x : ℝ) : ‖n65e_lE k a n x‖ = 1 := n60f_norm_cexp_freq _ x

/-- The Gaussian majorant: `‖W_n‖(1 + α_n²)(K₀ + K₁)(α_n t) ≤ M_n` for `t ≥ y₁ > 0`. -/
lemma n65e_lkey {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n65e_lQ k a n|) {y₁ : ℝ} (hy₁ : 0 < y₁) :
    ∃ M : ℤ × ℤ → ℝ, Summable M ∧ ∀ n t, y₁ ≤ t →
      ‖n65e_lW k a n‖ * ((1 + n65e_lal k a n ^ 2) *
        (coshMoment 0 (n65e_lal k a n * t) + coshMoment 1 (n65e_lal k a n * t))) ≤ M n := by
  set σ := 2 * π * μ * y₁ with hσ
  have hσ0 : 0 < σ := by positivity
  set C := 2 * (Real.exp σ * (coshMoment 0 σ + coshMoment 1 σ) * (1 + 8 / y₁ ^ 2)) with hC
  have hC0 : 0 ≤ C := by
    have := coshMoment_nonneg 0 σ; have := coshMoment_nonneg 1 σ; positivity
  refine ⟨fun n ↦ C * Real.exp (-π * (y₁ / 8) * ((1 * (n.1 : ℝ) + a.1) ^ 2 +
      (1 * (n.2 : ℝ) + a.2) ^ 2)),
    (summable_gauss2 (by positivity) one_ne_zero one_ne_zero a.1 a.2).mul_left C,
    fun n t ht ↦ ?_⟩
  set α := n65e_lal k a n with hα
  have hQ := ha n
  have hQ0 : 0 < |n65e_lQ k a n| := hμ.trans_le hQ
  have hα0 : 0 < α := by positivity
  have hασ : σ ≤ α * t := by
    rw [hσ, hα]
    have : μ * y₁ ≤ |n65e_lQ k a n| * t := mul_le_mul hQ ht hy₁.le (abs_nonneg _)
    nlinarith [Real.pi_pos]
  by_cases hw : n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n) = 0
  · rw [n65e_norm_lW, hw, zero_mul]; positivity
  have hQr := n60f_Q_ge_of_w (n60f_pt a n) hw
  rw [n60f_pt_sq] at hQr
  rw [n65e_norm_lW]
  have hw2 := n60f_w_le_two (k := k) (n60f_pt a n)
  have hw0 := n60f_w_nonneg (k := k) (n60f_pt a n)
  -- the moments
  have hK : ∀ j, coshMoment j (α * t) ≤ Real.exp σ * coshMoment j σ * Real.exp (-(α * y₁)) := by
    intro j
    have hm := mul_le_mul_of_nonneg_left ht hα0.le
    calc coshMoment j (α * t) ≤ Real.exp (-(α * t - σ)) * coshMoment j σ :=
          coshMoment_le_exp j hσ0 hασ
      _ ≤ Real.exp (σ + -(α * y₁)) * coshMoment j σ := by
          gcongr
          · exact coshMoment_nonneg _ _
          · linarith
      _ = _ := by rw [Real.exp_add]; ring
  -- `(1 + α²)e^{−αy₁} ≤ (1 + 8/y₁²)e^{−αy₁/2}`
  set x := α * y₁ / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hpoly : 1 + α ^ 2 ≤ (1 + 8 / y₁ ^ 2) * Real.exp x := by
    have h2 := Real.pow_div_factorial_le_exp (x := x) hx0 2
    have h1 := Real.one_le_exp hx0
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] at h2
    have : α ^ 2 = 4 * x ^ 2 / y₁ ^ 2 := by rw [hx]; field_simp; ring
    rw [this]
    have : 4 * x ^ 2 / y₁ ^ 2 ≤ 8 / y₁ ^ 2 * Real.exp x := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; linarith
    nlinarith
  have hexp : Real.exp (-(α * y₁)) * Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; rw [hx]; ring
  have hgauss : Real.exp (-x) ≤ Real.exp (-π * (y₁ / 8) * ((1 * (n.1 : ℝ) + a.1) ^ 2 +
      (1 * (n.2 : ℝ) + a.2) ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [hx, hα]
    have := mul_le_mul_of_nonneg_left hQr (by positivity : (0 : ℝ) ≤ π * y₁)
    nlinarith
  have h0 := coshMoment_nonneg 0 σ
  have h1 := coshMoment_nonneg 1 σ
  have hsum : coshMoment 0 (α * t) + coshMoment 1 (α * t) ≤
      Real.exp σ * (coshMoment 0 σ + coshMoment 1 σ) * Real.exp (-(α * y₁)) := by
    linarith [hK 0, hK 1]
  calc (n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n)) *
        ((1 + α ^ 2) * (coshMoment 0 (α * t) + coshMoment 1 (α * t)))
      ≤ 2 * ((1 + 8 / y₁ ^ 2) * Real.exp x *
          (Real.exp σ * (coshMoment 0 σ + coshMoment 1 σ) * Real.exp (-(α * y₁)))) := by
        have hs0 := add_nonneg (coshMoment_nonneg 0 (α * t)) (coshMoment_nonneg 1 (α * t))
        refine mul_le_mul hw2 (mul_le_mul hpoly hsum hs0 (by positivity)) (by positivity)
          (by norm_num)
    _ = C * (Real.exp (-(α * y₁)) * Real.exp x) := by rw [hC]; ring
    _ ≤ _ := by rw [hexp]; exact mul_le_mul_of_nonneg_left hgauss hC0

/-! ### Termwise differentiation -/

lemma n65e_hasDerivAt_lE (n : ℤ × ℤ) (x : ℝ) :
    HasDerivAt (n65e_lE k a n) (2 * π * I * n65e_lQ k a n * n65e_lE k a n x) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul (2 * π * I * n65e_lQ k a n)).cexp
  exact h.congr_deriv (by simp only [n65e_lE, id, ofReal_one, mul_one]; ring)

lemma n65e_norm_lT_le (n : ℤ × ℤ) (x y : ℝ) :
    ‖n65e_lT k a n x y‖ ≤ ‖n65e_lW k a n‖ * (√y * coshMoment 0 (n65e_lal k a n * y)) := by
  rw [n65e_lT, norm_mul, norm_mul, n65e_norm_lE, mul_one, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_sqrtK0_le le_rfl) (norm_nonneg _)

/-- `‖W‖·√y·K₀(αy)·β ≤ √y·M` for `0 ≤ β ≤ 1 + α²`. -/
lemma n65e_le_M {W α y β M : ℝ} (hW : 0 ≤ W) (hy : 0 < y) (hβ : β ≤ 1 + α ^ 2)
    (hM : W * ((1 + α ^ 2) * (coshMoment 0 (α * y) + coshMoment 1 (α * y))) ≤ M) :
    β * (W * (√y * coshMoment 0 (α * y))) ≤ √y * M := by
  have h0 := coshMoment_nonneg 0 (α * y)
  have h1 := coshMoment_nonneg 1 (α * y)
  have hs := Real.sqrt_nonneg y
  calc β * (W * (√y * coshMoment 0 (α * y))) ≤
        √y * (W * ((1 + α ^ 2) * (coshMoment 0 (α * y) + coshMoment 1 (α * y)))) := by
        have : β * coshMoment 0 (α * y) ≤ (1 + α ^ 2) * (coshMoment 0 (α * y) +
            coshMoment 1 (α * y)) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hW hs)]
    _ ≤ √y * M := by gcongr

lemma n65e_norm_c (n : ℤ × ℤ) : ‖2 * π * I * (n65e_lQ k a n : ℂ)‖ = n65e_lal k a n := by
  simp only [norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    mul_one]
  norm_num

lemma n65e_c_sq (n : ℤ × ℤ) :
    (2 * π * I * (n65e_lQ k a n : ℂ)) ^ 2 = -((n65e_lal k a n : ℝ) : ℂ) ^ 2 := by
  have h : (((|n65e_lQ k a n| : ℝ)) : ℂ) ^ 2 = ((n65e_lQ k a n : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast sq_abs (n65e_lQ k a n)
  simp only [n65e_lal]
  push_cast
  linear_combination (4 * π ^ 2 : ℂ) * h + (4 * π ^ 2 * (n65e_lQ k a n : ℂ) ^ 2) * I_sq

/-- The second derivative in `x`: `∂ₓ² u_a(x + iy) = Σ (2πiQ_n)²·T_n`. -/
lemma n65e_deriv2_x {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n65e_lQ k a n|) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    Summable (fun n ↦ (2 * π * I * (n65e_lQ k a n : ℂ)) ^ 2 * n65e_lT k a n x y) ∧
    deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u k a (t + y * I)) s) x =
      ∑' n, (2 * π * I * (n65e_lQ k a n : ℂ)) ^ 2 * n65e_lT k a n x y := by
  obtain ⟨M, hM, hMb⟩ := n65e_lkey hμ ha hy
  set c : ℤ × ℤ → ℂ := fun n ↦ 2 * π * I * (n65e_lQ k a n : ℂ) with hc
  have hb : ∀ (j : ℕ), j ≤ 2 → ∀ n x', ‖c n ^ j * n65e_lT k a n x' y‖ ≤ √y * M n := by
    intro j hj n x'
    rw [norm_mul, norm_pow, n65e_norm_c]
    refine (mul_le_mul_of_nonneg_left (n65e_norm_lT_le n x' y) (by positivity)).trans ?_
    refine n65e_le_M (norm_nonneg _) hy ?_ (hMb n y le_rfl)
    set α := n65e_lal k a n
    have hα : 0 ≤ α := by positivity
    interval_cases j
    · simp only [pow_zero, le_add_iff_nonneg_right]; positivity
    · rw [pow_one]; nlinarith [sq_nonneg (α - 1)]
    · linarith
  have hT : ∀ n x', HasDerivAt (fun x ↦ c n ^ 0 * n65e_lT k a n x y)
      (c n ^ 1 * n65e_lT k a n x' y) x' := fun n x' ↦ by
    have := ((n65e_hasDerivAt_lE (k := k) (a := a) n x').const_mul (n65e_lW k a n)).mul_const
      ((sqrtK0 (n65e_lal k a n) y : ℝ) : ℂ)
    simp only [pow_zero, one_mul, pow_one, n65e_lT]
    exact this.congr_deriv (by ring)
  have hT1 : ∀ n x', HasDerivAt (fun x ↦ c n ^ 1 * n65e_lT k a n x y)
      (c n ^ 2 * n65e_lT k a n x' y) x' := fun n x' ↦ by
    have := (hT n x').const_mul (c n)
    simp only [pow_zero, one_mul, pow_one] at this ⊢
    refine this.congr_deriv ?_
    ring
  have hs0 : ∀ x', Summable fun n ↦ c n ^ 0 * n65e_lT k a n x' y := fun x' ↦
    (hM.mul_left √y).of_norm_bounded fun n ↦ hb 0 (by norm_num) n x'
  have hs1 : ∀ x', Summable fun n ↦ c n ^ 1 * n65e_lT k a n x' y := fun x' ↦
    (hM.mul_left √y).of_norm_bounded fun n ↦ hb 1 (by norm_num) n x'
  have hD1 : ∀ x', HasDerivAt (fun x ↦ ∑' n, c n ^ 0 * n65e_lT k a n x y)
      (∑' n, c n ^ 1 * n65e_lT k a n x' y) x' := fun x' ↦
    hasDerivAt_tsum (hM.mul_left √y) hT (fun n x ↦ hb 1 (by norm_num) n x) (hs0 0) x'
  have hD2 : HasDerivAt (fun x ↦ ∑' n, c n ^ 1 * n65e_lT k a n x y)
      (∑' n, c n ^ 2 * n65e_lT k a n x y) x :=
    hasDerivAt_tsum (hM.mul_left √y) hT1 (fun n x ↦ hb 2 le_rfl n x) (hs1 0) x
  refine ⟨(hM.mul_left √y).of_norm_bounded fun n ↦ hb 2 le_rfl n x, ?_⟩
  have e1 : (fun t : ℝ ↦ n60f_u k a (t + y * I)) = fun x ↦ ∑' n, c n ^ 0 * n65e_lT k a n x y := by
    funext t; rw [n65e_u_eq]; simp
  have e2 : deriv (fun t : ℝ ↦ n60f_u k a (t + y * I)) =
      fun x ↦ ∑' n, c n ^ 1 * n65e_lT k a n x y := by
    funext s; rw [e1]; exact (hD1 s).deriv
  rw [e2]; exact hD2.deriv

/-- The second derivative in `y`: `∂_y² u_a(x + iy) = Σ (α_n² − 1/(4y²))·T_n`. -/
lemma n65e_deriv2_y {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n65e_lQ k a n|) {y : ℝ} (hy : 0 < y)
    (x : ℝ) :
    Summable (fun n ↦ ((n65e_lal k a n ^ 2 - 1 / (4 * y ^ 2) : ℝ) : ℂ) * n65e_lT k a n x y) ∧
    deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u k a (x + t * I)) s) y =
      ∑' n, ((n65e_lal k a n ^ 2 - 1 / (4 * y ^ 2) : ℝ) : ℂ) * n65e_lT k a n x y := by
  set y₁ := y / 2
  set y₂ := 2 * y
  have hy₁ : 0 < y₁ := by positivity
  obtain ⟨M, hM, hMb⟩ := n65e_lkey hμ ha hy₁
  set D := √y₂ + (2 * √y₁)⁻¹ + (1 + 1 / (4 * y₁ ^ 2)) * √y₂ with hD
  have hs1 : 0 < √y₁ := Real.sqrt_pos.2 hy₁
  have hD0 : 0 ≤ D := by positivity
  set U := Ioo y₁ y₂
  have hyU : y ∈ U := ⟨by simp only [y₁]; linarith, by simp only [y₂]; linarith⟩
  have hαpos : ∀ n, 0 < n65e_lal k a n := fun n ↦ by
    have := hμ.trans_le (ha n); positivity
  -- the three functions of `t`, and a common bound
  set A0 : ℤ × ℤ → ℝ → ℂ := fun n t ↦ n65e_lW k a n * n65e_lE k a n x *
    (sqrtK0 (n65e_lal k a n) t : ℂ)
  set A1 : ℤ × ℤ → ℝ → ℂ := fun n t ↦ n65e_lW k a n * n65e_lE k a n x *
    (sqrtK0D (n65e_lal k a n) t : ℂ)
  set A2 : ℤ × ℤ → ℝ → ℂ := fun n t ↦ n65e_lW k a n * n65e_lE k a n x *
    (((n65e_lal k a n ^ 2 - 1 / (4 * t ^ 2)) * sqrtK0 (n65e_lal k a n) t : ℝ) : ℂ)
  have hbnd : ∀ n t, t ∈ U → ∀ r : ℝ, |r| ≤ D * ((1 + n65e_lal k a n ^ 2) *
      (coshMoment 0 (n65e_lal k a n * t) + coshMoment 1 (n65e_lal k a n * t))) →
      ‖n65e_lW k a n * n65e_lE k a n x * (r : ℂ)‖ ≤ D * M n := by
    intro n t ht r hr
    rw [norm_mul, norm_mul, n65e_norm_lE, mul_one, norm_real, Real.norm_eq_abs]
    have := hMb n t ht.1.le
    calc ‖n65e_lW k a n‖ * |r| ≤ ‖n65e_lW k a n‖ * (D * ((1 + n65e_lal k a n ^ 2) *
          (coshMoment 0 (n65e_lal k a n * t) + coshMoment 1 (n65e_lal k a n * t)))) :=
          mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = D * (‖n65e_lW k a n‖ * ((1 + n65e_lal k a n ^ 2) *
          (coshMoment 0 (n65e_lal k a n * t) + coshMoment 1 (n65e_lal k a n * t)))) := by ring
      _ ≤ D * M n := mul_le_mul_of_nonneg_left this hD0
  have hcm : ∀ n t, 0 ≤ coshMoment 0 (n65e_lal k a n * t) ∧
      0 ≤ coshMoment 1 (n65e_lal k a n * t) := fun n t ↦
    ⟨coshMoment_nonneg _ _, coshMoment_nonneg _ _⟩
  have hb0 : ∀ n t, t ∈ U → ‖A0 n t‖ ≤ D * M n := by
    intro n t ht
    refine hbnd n t ht _ ((abs_sqrtK0_le ht.2.le).trans ?_)
    obtain ⟨h0, h1⟩ := hcm n t
    have : √y₂ ≤ D := by
      rw [hD]
      have : 0 ≤ (2 * √y₁)⁻¹ := by positivity
      have : 0 ≤ (1 + 1 / (4 * y₁ ^ 2)) * √y₂ := by positivity
      linarith
    have hα2 := sq_nonneg (n65e_lal k a n)
    have h3 : coshMoment 0 (n65e_lal k a n * t) ≤ (1 + n65e_lal k a n ^ 2) *
        (coshMoment 0 (n65e_lal k a n * t) + coshMoment 1 (n65e_lal k a n * t)) := by
      nlinarith
    exact mul_le_mul this h3 h0 hD0
  have hDs1 : (2 * √y₁)⁻¹ ≤ D := by
    rw [hD]
    have : 0 ≤ √y₂ := Real.sqrt_nonneg _
    have : 0 ≤ (1 + 1 / (4 * y₁ ^ 2)) * √y₂ := by positivity
    linarith
  have hDs2 : √y₂ ≤ D := by
    rw [hD]
    have : 0 ≤ (2 * √y₁)⁻¹ := by positivity
    have : 0 ≤ (1 + 1 / (4 * y₁ ^ 2)) * √y₂ := by positivity
    linarith
  have hDs3 : (1 + 1 / (4 * y₁ ^ 2)) * √y₂ ≤ D := by
    rw [hD]
    have : 0 ≤ (2 * √y₁)⁻¹ := by positivity
    have : 0 ≤ √y₂ := Real.sqrt_nonneg _
    linarith
  have hb1 : ∀ n t, t ∈ U → ‖A1 n t‖ ≤ D * M n := by
    intro n t ht
    refine hbnd n t ht _ ((abs_sqrtK0D_le (hαpos n).le hy₁ ht.1.le ht.2.le).trans ?_)
    obtain ⟨h0, h1⟩ := hcm n t
    set α := n65e_lal k a n
    have eα : α ≤ 1 + α ^ 2 := by nlinarith [sq_nonneg (α - 1)]
    have e1 : 1 ≤ 1 + α ^ 2 := by nlinarith [sq_nonneg α]
    have f1 : (2 * √y₁)⁻¹ ≤ D * (1 + α ^ 2) := hDs1.trans (le_mul_of_one_le_right hD0 e1)
    have f2 : α * √y₂ ≤ (1 + α ^ 2) * D :=
      mul_le_mul eα hDs2 (Real.sqrt_nonneg _) (by positivity)
    calc (2 * √y₁)⁻¹ * coshMoment 0 (α * t) + α * √y₂ * coshMoment 1 (α * t)
        ≤ D * (1 + α ^ 2) * coshMoment 0 (α * t) + (1 + α ^ 2) * D * coshMoment 1 (α * t) :=
          add_le_add (mul_le_mul_of_nonneg_right f1 h0) (mul_le_mul_of_nonneg_right f2 h1)
      _ = _ := by ring
  have hb2 : ∀ n t, t ∈ U → ‖A2 n t‖ ≤ D * M n := by
    intro n t ht
    refine hbnd n t ht _ ?_
    obtain ⟨h0, h1⟩ := hcm n t
    set α := n65e_lal k a n
    have ht0 : 0 < t := hy₁.trans ht.1
    have e1 : 1 ≤ 1 + α ^ 2 := by nlinarith [sq_nonneg α]
    have g1 : |α ^ 2 - 1 / (4 * t ^ 2)| ≤ (1 + 1 / (4 * y₁ ^ 2)) * (1 + α ^ 2) := by
      have : 1 / (4 * t ^ 2) ≤ 1 / (4 * y₁ ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1])
      have : 0 ≤ 1 / (4 * t ^ 2) := by positivity
      have : 0 ≤ 1 / (4 * y₁ ^ 2) * α ^ 2 := by positivity
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α]
    rw [abs_mul]
    calc |α ^ 2 - 1 / (4 * t ^ 2)| * |sqrtK0 α t|
        ≤ ((1 + 1 / (4 * y₁ ^ 2)) * (1 + α ^ 2)) * (√y₂ * coshMoment 0 (α * t)) :=
          mul_le_mul g1 (abs_sqrtK0_le ht.2.le) (abs_nonneg _) (by positivity)
      _ = ((1 + 1 / (4 * y₁ ^ 2)) * √y₂) * ((1 + α ^ 2) * coshMoment 0 (α * t)) := by ring
      _ ≤ D * ((1 + α ^ 2) * (coshMoment 0 (α * t) + coshMoment 1 (α * t))) := by
          refine mul_le_mul hDs3 ?_ (by positivity) hD0
          nlinarith
  have hA0 : ∀ n t, t ∈ U → HasDerivAt (A0 n) (A1 n t) t := fun n t ht ↦
    ((hasDerivAt_sqrtK0 (hαpos n) (hy₁.trans ht.1)).ofReal_comp).const_mul _
  have hA1 : ∀ n t, t ∈ U → HasDerivAt (A1 n) (A2 n t) t := fun n t ht ↦
    ((hasDerivAt_sqrtK0D (hαpos n) (hy₁.trans ht.1)).ofReal_comp).const_mul _
  have hS0 : Summable fun n ↦ A0 n y := (hM.mul_left D).of_norm_bounded fun n ↦ hb0 n y hyU
  have hS1 : Summable fun n ↦ A1 n y := (hM.mul_left D).of_norm_bounded fun n ↦ hb1 n y hyU
  have hS2 : Summable fun n ↦ A2 n y := (hM.mul_left D).of_norm_bounded fun n ↦ hb2 n y hyU
  have hD1 : ∀ t, t ∈ U → HasDerivAt (fun z ↦ ∑' n, A0 n z) (∑' n, A1 n t) t := fun t ht ↦
    hasDerivAt_tsum_of_isPreconnected (hM.mul_left D) isOpen_Ioo isPreconnected_Ioo hA0 hb1 hyU
      hS0 ht
  have hD2 : HasDerivAt (fun z ↦ ∑' n, A1 n z) (∑' n, A2 n y) y :=
    hasDerivAt_tsum_of_isPreconnected (hM.mul_left D) isOpen_Ioo isPreconnected_Ioo hA1 hb2 hyU
      hS1 hyU
  have e1 : (fun t : ℝ ↦ n60f_u k a (x + t * I)) = fun z ↦ ∑' n, A0 n z := by
    funext t; rw [n65e_u_eq]; rfl
  have e2 : deriv (fun t : ℝ ↦ n60f_u k a (x + t * I)) =ᶠ[𝓝 y] fun z ↦ ∑' n, A1 n z := by
    filter_upwards [isOpen_Ioo.mem_nhds hyU] with s hs
    rw [e1]; exact (hD1 s hs).deriv
  have e3 : ∀ n, A2 n y = ((n65e_lal k a n ^ 2 - 1 / (4 * y ^ 2) : ℝ) : ℂ) *
      n65e_lT k a n x y := fun n ↦ by
    simp only [A2, n65e_lT]; push_cast; ring
  refine ⟨hS2.congr e3, ?_⟩
  rw [e2.deriv_eq, hD2.deriv]
  exact tsum_congr e3

/-- **The eigenvalue equation.** If `|Q(r)| ≥ μ > 0` on the coset `a + ℤ²`, the `K₀`-series
`u_a(τ) = √v·Σ w(r)(−1)^{n+ν}K₀(2π|Q(r)|v)e(Q(r)u)` satisfies
`v²(∂ᵤ² + ∂ᵥ²)u_a = −¼·u_a` at every `τ = u + iv`, `v > 0`. -/
theorem n65e_laplace {μ : ℝ} (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n65e_lQ k a n|) {x y : ℝ}
    (hy : 0 < y) :
    (y : ℂ) ^ 2 * (deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u k a (t + y * I)) s) x +
      deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u k a (x + t * I)) s) y) =
      -(1 / 4) * n60f_u k a (x + y * I) := by
  obtain ⟨hs1, h1⟩ := n65e_deriv2_x hμ ha hy x
  obtain ⟨hs2, h2⟩ := n65e_deriv2_y hμ ha hy x
  rw [h1, h2, ← hs1.tsum_add hs2, n65e_u_eq, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [n65e_c_sq]
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  ring

/-- **Lemma P74 (v)** of v95, the eigenvalue equation: `u₁`, `u₃` satisfy
`v²(∂ᵤ² + ∂ᵥ²)u_j = −¼·u_j` on the upper half-plane, i.e. `Δu_j = ¼u_j` for the hyperbolic
Laplacian `Δ = −v²(∂ᵤ² + ∂ᵥ²)`.

Scope: `u_j` are the `K₀`-series `N60.n60f_u1`, `n60f_u3` (equal to `û_a` given `Φ̂ = Φ`, part
(ii)) with `K₀(t) = ∫₀^∞ e^{−t cosh s} ds`; the Laplacian is written with iterated real
derivatives in `u = Re τ` and `v = Im τ`; the sign convention `Δ = −v²(∂ᵤ² + ∂ᵥ²)` is the one
for which the text's eigenvalue `¼` is correct. -/
theorem n65e_lemmaP74_v_eigen {x y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ 2 * (deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u1 (t + y * I)) s) x +
      deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u1 (x + t * I)) s) y) =
      -(1 / 4) * n60f_u1 (x + y * I) ∧
    (y : ℂ) ^ 2 * (deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u3 (t + y * I)) s) x +
      deriv (fun s ↦ deriv (fun t : ℝ ↦ n60f_u3 (x + t * I)) s) y) =
      -(1 / 4) * n60f_u3 (x + y * I) :=
  ⟨n65e_laplace (by norm_num : (0 : ℝ) < 1 / 60) n60f_Q1_ge hy,
    n65e_laplace (by norm_num : (0 : ℝ) < 1 / 60) n60f_Q3_ge hy⟩

/-- **Lemma P74 (v)** of v95, all of it: absolute and locally uniform convergence, the
`T`-relation, the decay, the number of terms of a frequency (`N60.n60_lemmaP74_v`), and the
eigenvalue equation `Δu_j = ¼u_j` (`n65e_lemmaP74_v_eigen`).

Scope: as in `N60.n60_lemmaP74_v` and `n65e_lemmaP74_v_eigen` (`Δ = −v²(∂ᵤ² + ∂ᵥ²)`, iterated
real derivatives).
[formalises: v95 Lemma P74 (v)] -/
theorem n65e_lemmaP74_v :
    type_of% N60.n60_lemmaP74_v ∧ ∀ x y : ℝ, type_of% (n65e_lemmaP74_v_eigen (x := x) (y := y)) :=
  ⟨N60.n60_lemmaP74_v, fun _ _ ↦ n65e_lemmaP74_v_eigen⟩

/-- **Lemma P74** of v95: parts (i)–(iv) (`N64.n64_lemmaP74`, `N60.n60_lemmaP74`) and all of
(v), including the eigenvalue equation `Δu_j = ¼u_j`.

Scope: as in `N64.n64_lemmaP74` (parts (i)–(iv) and (v) without the eigenvalue equation) and
`n65e_lemmaP74_v_eigen` (the eigenvalue equation for the `K₀`-series, `Δ = −v²(∂ᵤ² + ∂ᵥ²)`).
[formalises: v95 Lemma P74] -/
theorem n65e_lemmaP74 :
    type_of% N64.n64_lemmaP74 ∧ ∀ x y : ℝ, type_of% (n65e_lemmaP74_v_eigen (x := x) (y := y)) :=
  ⟨N64.n64_lemmaP74, fun _ _ ↦ n65e_lemmaP74_v_eigen⟩

end MockTheta.N65
