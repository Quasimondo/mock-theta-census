module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# Exponential sums by summation by parts (Kusmin–Landau type), and cotangent facts

* `norm_sum_le_kusminLandau`: for unimodular `z_j` with `z_{j+1} = z_j·e(θ_j)`,
  `‖Σ_{j<n} z_j‖ ≤ 1 + |cot(πθ_{n−1})| + Σ|cot(πθ_{i+1}) − cot(πθ_i)|`; with `cot(πθ_j)`
  monotone this is `O(1/min|θ_j|)` (`inv_cexp_two_pi_I_sub_one`:
  `1/(e(θ) − 1) = −1/2 − (i/2)cot(πθ)`).
* Summation by parts against `(−1)^j` (`norm_alt_sum_le`) and against real weights
  (`norm_sum_mul_ofReal_le`); telescoping of monotone sequences.
* `cot` is antitone on each half of `(−π, π) \ {0}` (`cot_le_cot_of_le`), `0 < cot y ≤ 1/y` on
  `(0, π/2)` (`cot_pos_le_inv`), `cot y − 1/y` is antitone on `(0, π)` (`cot_sub_inv_antitoneOn`).
* Leibniz's series with its error: `|Σ_{i<k} (−1)^i/(2i + 1) − π/4| ≤ 1/(2k + 1)`.

Not covered: the general Kusmin–Landau theorem for real phases with monotone derivative.
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Complex

/-- `1/(e(θ) − 1) = −1/2 − (i/2)·cot(πθ)` when `sin(πθ) ≠ 0`. -/
theorem inv_cexp_two_pi_I_sub_one {θ : ℝ} (h : Real.sin (Real.pi * θ) ≠ 0) :
    1 / (cexp (2 * Real.pi * I * θ) - 1) = -1 / 2 - I / 2 * (Real.cot (Real.pi * θ) : ℂ) := by
  set x := Real.pi * θ with hx
  have he : cexp (2 * Real.pi * I * θ) = cexp (x * I) * cexp (x * I) := by
    rw [← Complex.exp_add, hx]; push_cast; ring_nf
  have hc : cexp (x * I) = Real.cos x + Real.sin x * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hs : (Real.sin x : ℂ) ≠ 0 := by exact_mod_cast h
  have hpy : (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  have hden : cexp (2 * Real.pi * I * θ) - 1 =
      2 * I * Real.sin x * (Real.cos x + Real.sin x * I) := by
    rw [he, hc]
    linear_combination hpy - (Real.sin x : ℂ) ^ 2 * I_sq
  have hne : (Real.cos x : ℂ) + Real.sin x * I ≠ 0 := by
    rw [← hc]; exact Complex.exp_ne_zero _
  have hd0 : 2 * I * (Real.sin x : ℂ) * (Real.cos x + Real.sin x * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs) hne
  rw [hden, div_eq_iff hd0, Real.cot_eq_cos_div_sin, ofReal_div]
  generalize (Real.cos x : ℂ) = c at *
  generalize (Real.sin x : ℂ) = s at *
  field_simp
  linear_combination (-1 : ℂ) * hpy + (s * c * I + s ^ 2 + c ^ 2) * I_sq

/-- `‖Σ_{j<k} (−1)^j‖ ≤ 1` in `ℂ`. -/
theorem norm_sum_neg_one_pow_le_complex (k : ℕ) : ‖∑ j ∈ range k, (-1 : ℂ) ^ j‖ ≤ 1 := by
  rw [geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1), norm_div]
  rw [show ((-1 : ℂ) - 1) = -2 by norm_num, norm_neg, Complex.norm_ofNat,
    div_le_one (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  norm_num

/-- Summation by parts against the alternating signs. -/
theorem norm_alt_sum_le (x : ℕ → ℂ) (n : ℕ) :
    ‖∑ j ∈ range n, (-1 : ℂ) ^ j * x j‖ ≤
      ‖x (n - 1)‖ + ∑ i ∈ range (n - 1), ‖x (i + 1) - x i‖ := by
  have h := sum_range_by_parts x (fun j ↦ (-1 : ℂ) ^ j) n
  simp only [smul_eq_mul] at h
  rw [show ∑ j ∈ range n, (-1 : ℂ) ^ j * x j = ∑ j ∈ range n, x j * (-1) ^ j from
    sum_congr rfl fun _ _ ↦ mul_comm _ _, h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_)))
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_sum_neg_one_pow_le_complex n)
  · intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_sum_neg_one_pow_le_complex _)

/-- Summation by parts with real weights. -/
theorem norm_sum_mul_ofReal_le (f : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) :
    ‖∑ j ∈ range n, f j * (w j : ℂ)‖ ≤
      |w (n - 1)| * ‖∑ j ∈ range n, f j‖ +
        ∑ i ∈ range (n - 1), |w (i + 1) - w i| * ‖∑ j ∈ range (i + 1), f j‖ := by
  have h := sum_range_by_parts (fun j ↦ (w j : ℂ)) f n
  simp only [smul_eq_mul] at h
  rw [show ∑ j ∈ range n, f j * (w j : ℂ) = ∑ j ∈ range n, (w j : ℂ) * f j from
    sum_congr rfl fun _ _ ↦ mul_comm _ _, h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · intro i _
    rw [norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Telescoping a monotone sequence. -/
theorem sum_abs_sub_of_monotone (g : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, g i ≤ g (i + 1)) :
    ∑ i ∈ range n, |g (i + 1) - g i| = g n - g 0 := by
  rw [← sum_range_sub g n]
  exact sum_congr rfl fun i hi ↦ abs_of_nonneg (sub_nonneg.2 (h i (mem_range.1 hi)))

/-- Telescoping an antitone sequence. -/
theorem sum_abs_sub_of_antitone (g : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, g (i + 1) ≤ g i) :
    ∑ i ∈ range n, |g (i + 1) - g i| = g 0 - g n := by
  have := sum_abs_sub_of_monotone (fun i ↦ -g i) n (fun i hi ↦ neg_le_neg (h i hi))
  rw [show g 0 - g n = -g n - -g 0 by ring, ← this]
  exact sum_congr rfl fun i _ ↦ by rw [← abs_neg]; congr 1; ring

/-- `cot` is antitone on each half of `(−π, π) \ {0}`:
`cot x − cot y = sin(y − x)/(sin x sin y)`. -/
theorem cot_le_cot_of_le {x y : ℝ} (hxy : x ≤ y) (hy : y - x < Real.pi)
    (hs : 0 < Real.sin x * Real.sin y) : Real.cot y ≤ Real.cot x := by
  have hsx : Real.sin x ≠ 0 := by intro h; rw [h, zero_mul] at hs; exact lt_irrefl _ hs
  have hsy : Real.sin y ≠ 0 := by intro h; rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  have hd : Real.cot x - Real.cot y = Real.sin (y - x) / (Real.sin x * Real.sin y) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp
  have : 0 ≤ Real.sin (y - x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hxy) hy.le
  have := div_nonneg this hs.le
  linarith

/-- `0 < cot y ≤ 1/y` for `0 < y < π/2`. -/
theorem cot_pos_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < Real.pi / 2) :
    0 < Real.cot y ∧ Real.cot y ≤ 1 / y := by
  have ht := Real.lt_tan h0 h1
  have htp : 0 < Real.tan y := h0.trans ht
  rw [Real.cot_eq_cos_div_sin]
  have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [Real.tan_eq_sin_div_cos] at ht
  refine ⟨div_pos hc hs, ?_⟩
  rw [div_le_div_iff₀ hs h0, one_mul]
  rw [lt_div_iff₀ hc] at ht
  linarith

/-- The derivative of `cos y/sin y − 1/y` on `(0, π)`. -/
theorem hasDerivAt_cot_sub_inv {y : ℝ} (hy : y ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (fun y ↦ Real.cos y / Real.sin y - y⁻¹)
      ((-Real.sin y * Real.sin y - Real.cos y * Real.cos y) / Real.sin y ^ 2 - -(y ^ 2)⁻¹) y := by
  have hs : Real.sin y ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  exact ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hs).sub (hasDerivAt_inv hy.1.ne')

/-- `cot y − 1/y` is antitone on `(0, π)`. -/
theorem cot_sub_inv_antitoneOn : AntitoneOn (fun y ↦ Real.cot y - 1 / y) (Set.Ioo 0 Real.pi) := by
  have hf : (fun y ↦ Real.cot y - 1 / y) = fun y ↦ Real.cos y / Real.sin y - y⁻¹ := by
    funext y; rw [Real.cot_eq_cos_div_sin, one_div]
  rw [hf]
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 Real.pi)
  · exact fun y hy ↦ (hasDerivAt_cot_sub_inv hy).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact fun y hy ↦ (hasDerivAt_cot_sub_inv hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro y hy
    rw [(hasDerivAt_cot_sub_inv hy).deriv]
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    have hsy : Real.sin y < y := Real.sin_lt hy.1
    have hpy := Real.sin_sq_add_cos_sq y
    have e : (-Real.sin y * Real.sin y - Real.cos y * Real.cos y) / Real.sin y ^ 2 - -(y ^ 2)⁻¹ =
        (y ^ 2)⁻¹ - (Real.sin y ^ 2)⁻¹ := by
      field_simp
      linear_combination (-1 : ℝ) * hpy
    rw [e, sub_nonpos]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hs.le hsy.le 2)

/-- Leibniz with the error term: `|Σ_{i<k} (−1)^i/(2i + 1) − π/4| ≤ 1/(2k + 1)`. -/
theorem leibniz_sub_pi_div_four_le (k : ℕ) :
    |∑ i ∈ range k, (-1 : ℝ) ^ i / (2 * i + 1) - Real.pi / 4| ≤ 1 / (2 * k + 1) := by
  set f : ℕ → ℝ := fun i ↦ 1 / (2 * i + 1) with hf
  have hfa : Antitone f := by
    intro a b hab
    simp only [hf]
    gcongr
  have hl : Filter.Tendsto (fun n ↦ ∑ i ∈ range n, (-1 : ℝ) ^ i * f i) Filter.atTop
      (nhds (Real.pi / 4)) := by
    simpa [hf, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have hs : ∀ n, ∑ i ∈ range n, (-1 : ℝ) ^ i / (2 * i + 1) =
      ∑ i ∈ range n, (-1 : ℝ) ^ i * f i := fun n ↦
    sum_congr rfl fun i _ ↦ by simp [hf, div_eq_mul_inv]
  rw [hs]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 := hfa.alternating_series_le_tendsto hl m
    have h2 := hfa.tendsto_le_alternating_series hl m
    rw [sum_range_succ, show 2 * m = m + m by ring] at h2
    rw [show 2 * m = m + m by ring] at h1
    rw [Even.neg_one_pow (⟨m, rfl⟩ : Even (m + m)), one_mul] at h2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simp only [hf] at h2 ⊢
    push_cast at h2 ⊢
    linarith
  · have h1 := hfa.alternating_series_le_tendsto hl (m + 1)
    have h2 := hfa.tendsto_le_alternating_series hl m
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ,
      Odd.neg_one_pow (⟨m, by ring⟩ : Odd (2 * m + 1))] at h1
    rw [abs_of_nonneg (by linarith)]
    simp only [hf] at h1 ⊢
    push_cast at h1 ⊢
    linarith

/-- `e(θ) ≠ 1` when `sin(πθ) ≠ 0`. -/
theorem cexp_two_pi_I_sub_one_ne {θ : ℝ} (h : Real.sin (Real.pi * θ) ≠ 0) :
    cexp (2 * Real.pi * I * θ) - 1 ≠ 0 := by
  intro h0
  have := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * θ)
  rw [show I * ((2 * Real.pi * θ : ℝ) : ℂ) = 2 * Real.pi * I * θ by push_cast; ring, h0,
    norm_zero, show 2 * Real.pi * θ / 2 = Real.pi * θ by ring] at this
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at this
  have := abs_pos.2 h
  norm_num at *
  exact h (by linarith)

/-- Kusmin–Landau type bound: if `‖z_j‖ = 1`, `z_{j+1} = z_j·e(θ_j)` and `sin(πθ_j) ≠ 0` for
`j < n`, then `‖Σ_{j<n} z_j‖ ≤ 1 + |cot(πθ_{n−1})| + Σ_{i<n−1} |cot(πθ_{i+1}) − cot(πθ_i)|`
(summation by parts against `1/(e(θ_j) − 1) = −1/2 − (i/2)cot(πθ_j)`). -/
theorem norm_sum_le_kusminLandau (z : ℕ → ℂ) (θ : ℕ → ℝ) (n : ℕ) (hz : ∀ j, ‖z j‖ = 1)
    (hs : ∀ j < n, Real.sin (Real.pi * θ j) ≠ 0)
    (hr : ∀ j, z (j + 1) = z j * cexp (2 * Real.pi * I * (θ j : ℂ))) :
    ‖∑ j ∈ range n, z j‖ ≤ 1 + |Real.cot (Real.pi * θ (n - 1))| +
      ∑ i ∈ range (n - 1), |Real.cot (Real.pi * θ (i + 1)) - Real.cot (Real.pi * θ i)| := by
  set c : ℕ → ℂ := fun j ↦ -1 / 2 - I / 2 * (Real.cot (Real.pi * θ j) : ℂ) with hc
  have hzc : ∀ j < n, z j = c j * (z (j + 1) - z j) := by
    intro j hj
    have h1 := inv_cexp_two_pi_I_sub_one (hs j hj)
    have h2 := cexp_two_pi_I_sub_one_ne (hs j hj)
    rw [hr, hc]
    simp only
    rw [← h1]
    field_simp
  rw [sum_congr rfl fun j hj ↦ hzc j (mem_range.1 hj)]
  have hp := sum_range_by_parts c (fun j ↦ z (j + 1) - z j) n
  simp only [smul_eq_mul, sum_range_sub (fun j ↦ z j)] at hp
  rw [hp]
  have hD : ∀ k, ‖z k - z 0‖ ≤ 2 := fun k ↦
    (norm_sub_le _ _).trans (by rw [hz, hz]; norm_num)
  have hcn : ∀ j, ‖c j‖ ≤ 1 / 2 + |Real.cot (Real.pi * θ j)| / 2 := by
    intro j
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_div, norm_div, norm_neg, norm_one, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hcd : ∀ i, ‖c (i + 1) - c i‖ =
      |Real.cot (Real.pi * θ (i + 1)) - Real.cot (Real.pi * θ i)| / 2 := by
    intro i
    rw [hc]
    simp only
    rw [show -1 / 2 - I / 2 * (Real.cot (Real.pi * θ (i + 1)) : ℂ) -
        (-1 / 2 - I / 2 * (Real.cot (Real.pi * θ i) : ℂ)) =
        -(I / 2) * ((Real.cot (Real.pi * θ (i + 1)) - Real.cot (Real.pi * θ i) : ℝ) : ℂ) by
      push_cast; ring]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    ring
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖c (n - 1) * (z n - z 0)‖ ≤ 1 + |Real.cot (Real.pi * θ (n - 1))| := by
    rw [norm_mul]
    calc ‖c (n - 1)‖ * ‖z n - z 0‖ ≤ (1 / 2 + |Real.cot (Real.pi * θ (n - 1))| / 2) * 2 :=
          mul_le_mul (hcn _) (hD n) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : ‖∑ i ∈ range (n - 1), (c (i + 1) - c i) * (z (i + 1) - z 0)‖ ≤
      ∑ i ∈ range (n - 1), |Real.cot (Real.pi * θ (i + 1)) - Real.cot (Real.pi * θ i)| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, hcd]
    calc _ ≤ |Real.cot (Real.pi * θ (i + 1)) - Real.cot (Real.pi * θ i)| / 2 * 2 :=
          mul_le_mul_of_nonneg_left (hD _) (by positivity)
      _ = _ := by ring
  linarith

/-- `Σ_{j<b} f j = Σ_{j<a} f j + Σ_{i<b−a} f(a + i)` for `a ≤ b`. -/
theorem sum_range_split {β : Type*} [AddCommMonoid β] (f : ℕ → β) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ range b, f j = ∑ j ∈ range a, f j + ∑ i ∈ range (b - a), f (a + i) := by
  conv_lhs => rw [← Nat.add_sub_cancel' hab]
  rw [sum_range_add]

end QSeries.Analytic
