module

public import MockTheta.N77G9B1b
import Mathlib.Tactic

/-!
# The pieces of `G₃(q, y)` near a root of unity

With `c(ν) = (−1)^ν ξ^{−e(ν)}` and `q = e^{−t}ξ`, the inner sums of `T³_r` are
`I₃(r + 1) = S₃(r)f₂(r) + c̄₂(e^{tℓ} − 1) + B₊(r)(f₊(r) − f₂(r)) + O(f₂(r) t r)` with
`f₂(r) = e^{tE₋(r+1)}` (`n77_g9_I3_approx`). The main terms
`π₃(r) = (−1)^r ξ^{A₃(r+1)}(1 + ξ^{r+1})S₃(r)W₃(ξ, y; r)` are periodic of mean zero, and
`h₃(r) = e^{−t((r+1)² + (k−ℓ)(r+1))}W₃(q, y; r)/W₃(ξ, y; r)` varies slowly.
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

lemma n77_g9_Em1_conv (k ℓ i : ℕ) :
    n77_v7_Em k ℓ (i + 1 + 1) + n77_v7_Em k ℓ (i + 1 + 1) ≤
      n77_v7_Em k ℓ (i + 1) + n77_v7_Em k ℓ (i + 2 + 1) := by
  have := n77_g9_Em_conv k ℓ (i + 1)
  rwa [show i + 1 + 2 = i + 2 + 1 by ring] at this

lemma n77_g9_Em1_D (k ℓ r : ℕ) :
    (n77_v7_Em k ℓ (r + 1) : ℝ) - n77_v7_Em k ℓ (r - 1 + 1) ≤ (2 * k + 1 + ℓ) * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, n77_v7_Em_succ k ℓ (s + 1)]
  push_cast; nlinarith [(s.cast_nonneg : (0 : ℝ) ≤ s), (ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]

lemma n77_g9_Ep_D3 (k ℓ r : ℕ) :
    (n77_v7_Ep k ℓ r : ℝ) - n77_v7_Ep k ℓ (r - 1) ≤ (2 * k + 1 + ℓ) * r := by
  refine (n77_g9_Ep_D k ℓ r).trans ?_
  have : (0 : ℝ) ≤ ℓ * r := by positivity
  nlinarith

/-- **The inner sums of `F₃`.** -/
lemma n77_g9_I3_approx {k ℓ m : ℕ} (hℓ : ℓ ≤ k) (hm : 0 < m) {ξ : ℂ}
    (hp : IsPrimitiveRoot ξ m) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    ‖n77_g9_I3 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) (r + 1) -
        (n77_g9_S3 (n77_g9_cz k ℓ ξ) r * ((Real.exp (t * n77_v7_Em k ℓ (r + 1)) : ℝ) : ℂ) +
          n77_g9_cb (fun i ↦ n77_g9_cz k ℓ ξ (-1 - (i : ℤ))) (2 * m) *
            (((Real.exp (t * ℓ) : ℝ) : ℂ) - 1) +
          (n77_g9_Cs (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) r -
            n77_g9_cb (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m)) *
          (((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ) -
            ((Real.exp (t * n77_v7_Em k ℓ (r + 1)) : ℝ) : ℂ)))‖ ≤
      2 * (n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (i : ℤ)) (2 * m) +
        n77_g9_KD (fun i ↦ n77_g9_cz k ℓ ξ (-1 - (i : ℤ))) (2 * m)) *
        (Real.exp (t * n77_v7_Em k ℓ (r + 1)) * (t * ((2 * k + 1 + ℓ) * r))) := by
  set c := n77_g9_cz k ℓ ξ
  set cp : ℕ → ℂ := fun i ↦ c (i : ℤ) with hcp
  set c2 : ℕ → ℂ := fun i ↦ c (-1 - (i : ℤ)) with hc2
  obtain ⟨hcpP, hcp0⟩ := n77_g9_anti_facts (u := cp) (m := m) (n77_g9_cp_anti hm hp)
  obtain ⟨hc2P, hc20⟩ := n77_g9_anti_facts (u := c2) (m := m) (n77_g9_c3_anti hm hp)
  have hP : 0 < 2 * m := by omega
  have hip := n77_g9_inner_exp hP hcpP hcp0 (n77_g9_Ep_step k ℓ) (n77_g9_Ep_conv k ℓ) ht
    (n77_g9_Ep_D3 k ℓ) r
  have him := n77_g9_inner_exp hP hc2P hc20 (E := fun i ↦ n77_v7_Em k ℓ (i + 1))
    (fun i ↦ n77_g9_Em_step k ℓ (i + 1)) (n77_g9_Em1_conv k ℓ) ht (n77_g9_Em1_D k ℓ) r
  have hE0 : n77_v7_Ep k ℓ 0 = 0 := by simp [n77_v7_Ep]
  have hM1 : n77_v7_Em k ℓ (0 + 1) = ℓ := by simp [n77_v7_Em]
  rw [hE0, CharP.cast_eq_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at hip
  simp only [hM1] at him
  have hs : n77_g9_I3 k ℓ (((Real.exp (-t) : ℝ) : ℂ) * ξ) (r + 1) =
      ∑ i ∈ range (r + 1), cp i * ((Real.exp (t * n77_v7_Ep k ℓ i) : ℝ) : ℂ) +
      ∑ i ∈ range (r + 1), c2 i * ((Real.exp (t * n77_v7_Em k ℓ (i + 1)) : ℝ) : ℂ) := by
    rw [n77_g9_I3, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hcp, hc2, c]
    rw [n77_g9_qinv, n77_g9_qinv, n77_g9_cz_pos hℓ, n77_g9_cz_negsucc]; ring
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hS : ∀ j, n77_g9_S3 c j = n77_g9_Cs cp j + n77_g9_Cs c2 j := fun j ↦ by
    rw [n77_g9_S3_eq, sum_add_distrib]; rfl
  have hSsum : ∑ j ∈ range (2 * m), n77_g9_S3 c j = 0 := by
    rw [two_mul, sum_range_add, ← sum_add_distrib]
    exact sum_eq_zero fun j _ ↦ by rw [add_comm m j, n77_g9_S3_shift hc]; ring
  have hcb : n77_g9_cb cp (2 * m) + n77_g9_cb c2 (2 * m) = 0 := by
    have e : ∑ j ∈ range (2 * m), (n77_g9_Cs cp j + n77_g9_Cs c2 j) = 0 := by
      rw [← hSsum]; exact sum_congr rfl fun j _ ↦ (hS j).symm
    rw [sum_add_distrib] at e
    simp only [n77_g9_cb]
    rw [← add_div, e, zero_div]
  rw [hs]
  set fp := ((Real.exp (t * n77_v7_Ep k ℓ r) : ℝ) : ℂ)
  set f2 := ((Real.exp (t * n77_v7_Em k ℓ (r + 1)) : ℝ) : ℂ)
  set el := ((Real.exp (t * ℓ) : ℝ) : ℂ)
  have e : ∑ i ∈ range (r + 1), cp i * ((Real.exp (t * n77_v7_Ep k ℓ i) : ℝ) : ℂ) +
      ∑ i ∈ range (r + 1), c2 i * ((Real.exp (t * n77_v7_Em k ℓ (i + 1)) : ℝ) : ℂ) -
      (n77_g9_S3 c r * f2 + n77_g9_cb c2 (2 * m) * (el - 1) +
        (n77_g9_Cs cp r - n77_g9_cb cp (2 * m)) * (fp - f2)) =
      (∑ i ∈ range (r + 1), cp i * ((Real.exp (t * n77_v7_Ep k ℓ i) : ℝ) : ℂ) -
        n77_g9_cb cp (2 * m) - (n77_g9_Cs cp r - n77_g9_cb cp (2 * m)) * fp) +
      (∑ i ∈ range (r + 1), c2 i * ((Real.exp (t * n77_v7_Em k ℓ (i + 1)) : ℝ) : ℂ) -
        n77_g9_cb c2 (2 * m) * el - (n77_g9_Cs c2 r - n77_g9_cb c2 (2 * m)) * f2) := by
    rw [hS]; linear_combination (1 - f2) * hcb
  rw [e]
  have hple : Real.exp (t * n77_v7_Ep k ℓ r) ≤ Real.exp (t * n77_v7_Em k ℓ (r + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
      rw [n77_v7_Em_succ_Ep hℓ]; push_cast; nlinarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]) ht)
  have hKp := n77_g9_KD_nonneg cp (2 * m)
  have hx : 0 ≤ t * ((2 * k + 1 + ℓ) * r) := by positivity
  refine (norm_add_le _ _).trans ?_
  have hip' : 2 * n77_g9_KD cp (2 * m) * (Real.exp (t * n77_v7_Ep k ℓ r) *
      (t * ((2 * k + 1 + ℓ) * r))) ≤ 2 * n77_g9_KD cp (2 * m) *
      (Real.exp (t * n77_v7_Em k ℓ (r + 1)) * (t * ((2 * k + 1 + ℓ) * r))) := by gcongr
  have := hip.trans hip'
  linarith

/-- `π₃(r) = (−1)^r ξ^{A₃(r+1)}(1 + ξ^{r+1}) S₃(r) W₃(ξ, y; r)`. -/
def n77_g9_pi3 (k ℓ : ℕ) (ξ y : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ r * ξ ^ n77_v7_A3 k (r + 1) * (1 + ξ ^ (r + 1)) * n77_g9_S3 (n77_g9_cz k ℓ ξ) r *
    n77_g9_W3 ξ y r

/-- `g₃(r) = (r + 1)² + (k − ℓ)(r + 1)`. -/
def n77_g9_g3 (k ℓ r : ℕ) : ℕ := (r + 1) ^ 2 + (k - ℓ) * (r + 1)

/-- `h₃(r) = e^{−t g₃(r)} W₃(q, y; r)/W₃(ξ, y; r)`, `q = e^{−t}ξ`. -/
def n77_g9_h3 (k ℓ : ℕ) (t : ℝ) (ξ y : ℂ) (r : ℕ) : ℂ :=
  ((Real.exp (-(t * n77_g9_g3 k ℓ r)) : ℝ) : ℂ) *
    (n77_g9_W3 (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r / n77_g9_W3 ξ y r)

section pi

variable {k ℓ m : ℕ} (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) {y : ℂ} (hy : ‖y‖ < 1)
include hm hp hy

lemma n77_g9_w3per (r : ℕ) : n77_g9_W3 ξ y (r + m) = n77_g9_W3 ξ y r := by
  have hξ := hp.pow_eq_one
  rw [n77_g9_W3_eq, n77_g9_W3_eq, n77_g9_wper hm hξ (hp.norm'_eq_one hm.ne') hy,
    show r + m + 1 = (r + 1) + m by ring, pow_add, hξ, mul_one]

lemma n77_g9_pi3_per (r : ℕ) : n77_g9_pi3 k ℓ ξ y (r + m) = n77_g9_pi3 k ℓ ξ y r := by
  have hξ := hp.pow_eq_one
  have hc := n77_g9_cz_anti k ℓ hm hp
  simp only [n77_g9_pi3]
  rw [n77_g9_w3per hm hp hy, n77_g9_S3_shift hc,
    show r + m + 1 = (r + 1) + m * 1 by ring, n77_g9_pow_add_mul hξ]
  have := n77_g9_d3_shift k hm hp r
  rw [show r + m + 1 = (r + 1) + m * 1 by ring] at this
  linear_combination (1 + ξ ^ (r + 1)) * (-n77_g9_S3 (n77_g9_cz k ℓ ξ) r) *
    n77_g9_W3 ξ y r * this

lemma n77_g9_pi3_sum : ∑ j ∈ range m, n77_g9_pi3 k ℓ ξ y j = 0 := by
  have hξ := hp.pow_eq_one
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hc := n77_g9_cz_anti k ℓ hm hp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ]
  have hlast : n77_g9_pi3 k ℓ ξ y n = 0 := by
    have := n77_g9_S3_last hc hm
    rw [Nat.add_sub_cancel] at this
    simp only [n77_g9_pi3, this, mul_zero, zero_mul]
  rw [hlast, add_zero]
  have hrefl : ∀ r ∈ range n, n77_g9_pi3 k ℓ ξ y (n - 1 - r) = -n77_g9_pi3 k ℓ ξ y r :=
    fun r hr ↦ by
      have hr' := mem_range.mp hr
      simp only [n77_g9_pi3]
      have hab : r + (n - 1 - r) + 2 = n + 1 := by omega
      rw [n77_g9_w3refl hξ hξ1 hy hab, n77_g9_S3_refl hc hab]
      have := n77_g9_d3_refl k hp hab
      linear_combination (n77_g9_S3 (n77_g9_cz k ℓ ξ) (n - 1 - r) *
        n77_g9_W3 ξ y (n - 1 - r)) * this
  have h2s : ∑ j ∈ range n, n77_g9_pi3 k ℓ ξ y j = -∑ j ∈ range n, n77_g9_pi3 k ℓ ξ y j := by
    calc ∑ j ∈ range n, n77_g9_pi3 k ℓ ξ y j
        = ∑ j ∈ range n, n77_g9_pi3 k ℓ ξ y (n - 1 - j) := (sum_range_reflect _ n).symm
      _ = ∑ j ∈ range n, -n77_g9_pi3 k ℓ ξ y j := sum_congr rfl hrefl
      _ = -∑ j ∈ range n, n77_g9_pi3 k ℓ ξ y j := sum_neg_distrib _
  linear_combination h2s / 2

end pi

lemma n77_g9_pi3_le {k ℓ m : ℕ} (hm : 0 < m) {ξ : ℂ} (hp : IsPrimitiveRoot ξ m) {y : ℂ}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {j : ℕ} (hj : j < m) :
    ‖n77_g9_pi3 k ℓ ξ y j‖ ≤
      2 * (∑ i ∈ range m, ‖n77_g9_S3 (n77_g9_cz k ℓ ξ) i‖) *
        (((1 + R) / (1 - R)) ^ m * (1 + R)) := by
  have hξ1 : ‖ξ‖ = 1 := hp.norm'_eq_one hm.ne'
  have hξ0 : ξ ≠ 0 := hp.ne_zero hm.ne'
  have hc := n77_g9_cz_anti k ℓ hm hp
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  simp only [n77_g9_pi3]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, hξ1, one_pow, one_mul]
  have hX : ‖(1 : ℂ) + ξ ^ (j + 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow, hξ1, one_pow]; norm_num
  have hS := n77_g9_per_le hm (f := fun r ↦ ‖n77_g9_S3 (n77_g9_cz k ℓ ξ) r‖)
    (fun i ↦ by rw [n77_g9_S3_shift hc, norm_neg]) (fun _ ↦ norm_nonneg _) j
  have hW : ‖n77_g9_W3 ξ y j‖ ≤ ((1 + R) / (1 - R)) ^ m * (1 + R) := by
    rw [n77_g9_W3_eq, norm_mul]
    refine mul_le_mul (n77_g9_wup hξ1 hy hR hj) ?_ (norm_nonneg _) (by
      have : 0 < 1 - R := by linarith
      positivity)
    refine n77_g9_norm_one_sub_le.trans ?_
    rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
  have h1R : 0 < 1 - R := by linarith
  exact mul_le_mul (mul_le_mul hX hS (norm_nonneg _) (by norm_num)) hW (norm_nonneg _)
    (by positivity)

/-- `C_{V,3} = C_V e (1 + R)/(1 − R)`. -/
def n77_g9_CV3 (R : ℝ) (m : ℕ) : ℝ := n77_g9_CV R m * (Real.exp 1 * ((1 + R) / (1 - R)))

lemma n77_g9_CV3_nonneg {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (m : ℕ) : 0 ≤ n77_g9_CV3 R m := by
  have h1R : 0 < 1 - R := by linarith
  have := n77_g9_CV_nonneg hR0 hR m
  simp only [n77_g9_CV3]; positivity

/-- `|W₃(q, y; r)/W₃(ξ, y; r)| ≤ C_{V,3} e^{t(r(r+1)/2 + (K+1)r)}`. -/
lemma n77_g9_V3_le {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) :
    ‖n77_g9_W3 (((Real.exp (-t) : ℝ) : ℂ) * ξ) y r / n77_g9_W3 ξ y r‖ ≤
      n77_g9_CV3 R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + (R * m / (1 - R) + 1) * r)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  have hξ0 : ξ ≠ 0 := by rw [← norm_pos_iff, hξ1]; norm_num
  rw [n77_g9_W3_eq, n77_g9_W3_eq, mul_div_mul_comm, norm_mul]
  have hV := n77_g9_V_le hm hξ hξ1 hy hR ht ht1 r
  have hq : ‖(1 - y / (((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (r + 1)) / (1 - y / ξ ^ (r + 1))‖ ≤
      Real.exp 1 * ((1 + R) / (1 - R)) * Real.exp (t * r) := by
    rw [norm_div]
    have hden : 1 - R ≤ ‖1 - y / ξ ^ (r + 1)‖ := by
      refine le_trans ?_ n77_g9_norm_one_sub_ge
      rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
    have hnum : ‖1 - y / (((Real.exp (-t) : ℝ) : ℂ) * ξ) ^ (r + 1)‖ ≤
        (1 + R) * Real.exp (t * (r + 1)) := by
      refine n77_g9_norm_one_sub_le.trans ?_
      rw [norm_div, norm_pow, norm_mul, hξ1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      push_cast
      have h1 : 1 ≤ Real.exp (t * ((r : ℝ) + 1)) := Real.one_le_exp (by positivity)
      have h2 : ‖y‖ / Real.exp (((r : ℝ) + 1) * -t) ≤ R * Real.exp (t * ((r : ℝ) + 1)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, show -(((r : ℝ) + 1) * -t) = t * ((r : ℝ) + 1) by
          ring]
        exact mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
      nlinarith
    rw [div_le_iff₀ (h1R.trans_le hden)]
    have he : Real.exp (t * ((r : ℝ) + 1)) ≤ Real.exp 1 * Real.exp (t * r) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc _ ≤ (1 + R) * Real.exp (t * (r + 1)) := hnum
      _ ≤ (1 + R) * (Real.exp 1 * Real.exp (t * r)) := by gcongr
      _ = Real.exp 1 * ((1 + R) / (1 - R)) * Real.exp (t * r) * (1 - R) := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ (n77_g9_CV R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r))) *
        (Real.exp 1 * ((1 + R) / (1 - R)) * Real.exp (t * r)) :=
        mul_le_mul hV hq (norm_nonneg _) (by have := n77_g9_CV_nonneg hR0 hR m; positivity)
    _ = _ := by
        simp only [n77_g9_CV3]
        rw [show t * ((r : ℝ) * (r + 1) / 2 + (R * m / (1 - R) + 1) * r) =
          t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r) + t * r by ring, Real.exp_add]
        ring

/-- **`h₃` varies slowly.** -/
lemma n77_g9_h3_diff (k ℓ : ℕ) {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1)
    {y : ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (r : ℕ) :
    ‖n77_g9_h3 k ℓ t ξ y (r + 1) - n77_g9_h3 k ℓ t ξ y r‖ ≤
      n77_g9_CV3 R m * (2 * R / (1 - R) ^ 2 * (2 * Real.exp 1) + ((k - ℓ : ℕ) + 3)) *
        Real.exp ((R * m / (1 - R) + 1 + 2) ^ 2 + 1) *
        (((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  set q : ℂ := ((Real.exp (-t) : ℝ) : ℂ) * ξ with hq
  exact n77_g9_hdiff ht ht1 (V := fun r ↦ n77_g9_W3 q y r / n77_g9_W3 ξ y r)
    (ϱ := fun r ↦ ((1 - y / q ^ (r + 2)) / (1 - y * q ^ (r + 1))) /
      ((1 - y / ξ ^ (r + 2)) / (1 - y * ξ ^ (r + 1))))
    (g := n77_g9_g3 k ℓ) (by positivity) (n77_g9_CV3_nonneg hR0 hR m) (by positivity)
    (by positivity)
    (fun r ↦ by rw [n77_g9_W3_succ, n77_g9_W3_succ, mul_div_mul_comm])
    (fun r ↦ by
      refine (n77_g9_ratio hξ1 hy hR ht.le (by omega : r + 1 ≤ r + 2)).trans ?_
      push_cast
      have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
      have he : Real.exp (t * ((r : ℝ) + 2)) ≤ Real.exp 1 * Real.exp (t * ((r : ℝ) + 1)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hC : 0 ≤ 2 * R / (1 - R) ^ 2 := by positivity
      have hE : 0 ≤ Real.exp (t * ((r : ℝ) + 1)) := (Real.exp_pos _).le
      calc 2 * R / (1 - R) ^ 2 * (((r : ℝ) + 2) * t * Real.exp (t * ((r : ℝ) + 2)))
          ≤ 2 * R / (1 - R) ^ 2 * ((2 * ((r : ℝ) + 1)) * t *
              (Real.exp 1 * Real.exp (t * ((r : ℝ) + 1)))) := by gcongr; linarith
        _ = _ := by ring)
    (fun r ↦ n77_g9_V3_le hm hξ hξ1 hy hR ht.le ht1 r)
    (fun r ↦ by
      simp only [n77_g9_g3]; push_cast
      nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r), ((k - ℓ : ℕ).cast_nonneg : (0 : ℝ) ≤ (k - ℓ : ℕ))])
    (fun a b hab ↦ by simp only [n77_g9_g3]; gcongr)
    (fun r ↦ by
      simp only [n77_g9_g3]; push_cast
      nlinarith [(r.cast_nonneg : (0 : ℝ) ≤ r), ((k - ℓ : ℕ).cast_nonneg : (0 : ℝ) ≤ (k - ℓ : ℕ))])
    r

end MockTheta.N77
