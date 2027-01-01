module

public import QSeries.Analytic.BesselKMellin
public import QSeries.Analytic.MellinSector
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# K-Bessel sums with a functional equation under `t ↦ 1/t`

Data of one component of a Maass form: frequencies `λ_j` and coefficients `c_j`
(`MaassCoeffs`), with `|λ_j| ≥ δ > 0` where `c_j ≠ 0` and `Σ ‖c_j‖·|λ_j|^{−M} < ∞`.

* `MaassCoeffs.besselSum D w ν t = Σ_j w_j c_j K_ν(2π|λ_j| t)`: holomorphic on `Re t > 0`
  (`differentiableOn_besselSum`) and exponentially small in closed subsectors
  (`norm_besselSum_le`), for weights `‖w_j‖ ≤ |λ_j|^p`;
* `eqOn_of_seq`: the identity theorem along a sequence `z₀ + v/(n + 1)`;
* `two_sided_of_funcEq`: functions `f_k` holomorphic on `Re t > 0`, small at `∞` in a sector and
  satisfying `f_k(1/t) = ε t Σ_j W_{kj} f_j(t)`, decay at both ends of the rays
  `arg t = α`, `|α| ≤ 1/4`;
* `mellin_bound_of_two_sided`, `differentiable_mellin_of_two_sided`,
  `mellin_funcEq_of_two_sided`: their Mellin transforms are entire, `O(e^{−|Im ρ|/4})` in
  vertical strips, and satisfy `L_k(1 − ρ) = ε Σ_j W_{kj} L_j(ρ)`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

/-! ### Elementary bounds -/

/-- `y^q e^{−by} ≤ δ^{q−n} n!/b^n` for `y ≥ δ > 0`, `n = ⌈q⌉₊`. -/
lemma rpow_mul_exp_neg_le {q b δ y : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hy : δ ≤ y) :
    y ^ q * Real.exp (-(b * y)) ≤
      δ ^ (q - ⌈q⌉₊) * ((⌈q⌉₊).factorial / b ^ ⌈q⌉₊) := by
  set n := ⌈q⌉₊
  have hy0 : 0 < y := lt_of_lt_of_le hδ hy
  have hqn : q ≤ n := Nat.le_ceil q
  have h1 : y ^ q ≤ y ^ (n : ℝ) * δ ^ (q - n) := by
    rw [show y ^ q = y ^ (n : ℝ) * y ^ (q - n) by
      rw [← Real.rpow_add hy0]; ring_nf]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hy (by linarith))
      (by positivity)
  have h2 := Real.pow_div_factorial_le_exp (x := b * y) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h3 : y ^ (n : ℝ) * Real.exp (-(b * y)) ≤ n.factorial / b ^ n := by
    rw [Real.rpow_natCast, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _)
      (by positivity)]
    rw [mul_pow, div_le_iff₀ hf] at h2
    nlinarith [pow_pos hb n]
  calc y ^ q * Real.exp (-(b * y)) ≤ y ^ (n : ℝ) * δ ^ (q - n) * Real.exp (-(b * y)) := by
        gcongr
    _ = δ ^ (q - n) * (y ^ (n : ℝ) * Real.exp (-(b * y))) := by ring
    _ ≤ δ ^ (q - n) * (n.factorial / b ^ n) := by gcongr

/-- The identity theorem along the sequence `z₀ + v/(n + 1)`. -/
theorem eqOn_of_seq {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {z₀ v : ℂ} (hz₀ : z₀ ∈ U)
    (hv : v ≠ 0) (h : ∀ n : ℕ, f (z₀ + v / (n + 1)) = g (z₀ + v / (n + 1))) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc
    hz₀ ?_
  have ht : Tendsto (fun n : ℕ ↦ z₀ + v / (n + 1)) atTop (𝓝[≠] z₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have : Tendsto (fun n : ℕ ↦ v / ((n : ℂ) + 1)) atTop (𝓝 0) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
        simpa [div_eq_mul_one_div v] using h1.const_mul v
      simpa using this.const_add z₀
    · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
      exact div_ne_zero hv (by exact_mod_cast Nat.succ_ne_zero n)
  exact ht.frequently (Frequently.of_forall h)

/-! ### Coefficient data -/

/-- The Fourier data of one component: frequencies `λ_j`, coefficients `c_j`, with
`|λ_j| ≥ δ > 0` where `c_j ≠ 0` and `Σ ‖c_j‖·|λ_j|^{−M} < ∞`. -/
structure MaassCoeffs (J : Type*) where
  lam : J → ℝ
  c : J → ℂ
  δ : ℝ
  M : ℝ
  hδ : 0 < δ
  hM : 0 ≤ M
  hlam : ∀ j, c j ≠ 0 → δ ≤ |lam j|
  hsum : Summable fun j ↦ ‖c j‖ * |lam j| ^ (-M)

namespace MaassCoeffs

variable {J : Type*} (D : MaassCoeffs J)

/-- The data with all frequencies negated. -/
def reflect : MaassCoeffs J where
  lam j := -D.lam j
  c := D.c
  δ := D.δ
  M := D.M
  hδ := D.hδ
  hM := D.hM
  hlam j hj := by rw [abs_neg]; exact D.hlam j hj
  hsum := by simpa only [abs_neg] using D.hsum

lemma summable_rpow {x : ℝ} (hx : D.M ≤ x) : Summable fun j ↦ ‖D.c j‖ * |D.lam j| ^ (-x) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    (D.hsum.mul_left (D.δ ^ (D.M - x)))
  by_cases hc : D.c j = 0
  · simp [hc]
  have hl := D.hlam j hc
  have hl0 : 0 < |D.lam j| := lt_of_lt_of_le D.hδ hl
  rw [show -x = -D.M + (D.M - x) by ring, Real.rpow_add hl0]
  have : |D.lam j| ^ (D.M - x) ≤ D.δ ^ (D.M - x) :=
    Real.rpow_le_rpow_of_nonpos D.hδ hl (by linarith)
  calc ‖D.c j‖ * (|D.lam j| ^ (-D.M) * |D.lam j| ^ (D.M - x))
      ≤ ‖D.c j‖ * (|D.lam j| ^ (-D.M) * D.δ ^ (D.M - x)) := by gcongr
    _ = _ := by ring

/-- `Σ ‖c_j‖·|λ_j|^p·e^{−b|λ_j|} < ∞` for `b > 0`. -/
lemma summable_mul_exp (p : ℝ) {b : ℝ} (hb : 0 < b) :
    Summable fun j ↦ ‖D.c j‖ * |D.lam j| ^ p * Real.exp (-(b * |D.lam j|)) := by
  set K := D.δ ^ (p + D.M - ⌈p + D.M⌉₊) * ((⌈p + D.M⌉₊).factorial / b ^ ⌈p + D.M⌉₊)
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) (D.hsum.mul_left K)
  by_cases hc : D.c j = 0
  · simp [hc]
  have hl := D.hlam j hc
  have hl0 : 0 < |D.lam j| := lt_of_lt_of_le D.hδ hl
  have h := rpow_mul_exp_neg_le (q := p + D.M) hb D.hδ hl
  have e : |D.lam j| ^ p = |D.lam j| ^ (p + D.M) * |D.lam j| ^ (-D.M) := by
    rw [← Real.rpow_add hl0]; ring_nf
  rw [e]
  calc ‖D.c j‖ * (|D.lam j| ^ (p + D.M) * |D.lam j| ^ (-D.M)) * Real.exp (-(b * |D.lam j|))
      = ‖D.c j‖ * |D.lam j| ^ (-D.M) * (|D.lam j| ^ (p + D.M) * Real.exp (-(b * |D.lam j|))) := by
        ring
    _ ≤ ‖D.c j‖ * |D.lam j| ^ (-D.M) * K := by gcongr
    _ = _ := by ring

/-! ### Bessel sums -/

/-- `Σ_j w_j c_j K_ν(2π|λ_j| t)`. -/
def besselSum (w : J → ℂ) (ν t : ℂ) : ℂ :=
  ∑' j, w j * D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * t)

/-- One term of a Bessel sum on `Re t ≥ r > 0`. -/
lemma norm_besselTerm_le (w : J → ℂ) {p : ℕ} (hw : ∀ j, ‖w j‖ ≤ |D.lam j| ^ p) (ν : ℂ)
    {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : r ≤ t.re) (j : J) :
    ‖w j * D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * t)‖ ≤
      Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * r)) *
        (‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(2 * π * r * |D.lam j|))) := by
  by_cases hc : D.c j = 0
  · simp [hc]
  have hl := D.hlam j hc
  have hl0 : 0 < |D.lam j| := lt_of_lt_of_le D.hδ hl
  have hX : (((2 * π * |D.lam j| : ℝ) : ℂ) * t).re = 2 * π * |D.lam j| * t.re := by
    simp [mul_re]
  have hXpos : 0 < 2 * π * |D.lam j| * t.re := by
    have := lt_of_lt_of_le hr ht; positivity
  have hK := norm_besselK_le ν (x := ((2 * π * |D.lam j| : ℝ) : ℂ) * t) (by rw [hX]; exact hXpos)
  rw [hX] at hK
  have h1 : (|ν.re| + 1) ^ 2 / (2 * π * |D.lam j| * t.re) ≤
      (|ν.re| + 1) ^ 2 / (2 * π * D.δ * r) := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by have := D.hδ; positivity) ?_
    have h3 : D.δ * r ≤ |D.lam j| * t.re := mul_le_mul hl ht hr.le hl0.le
    nlinarith [Real.pi_pos]
  have h2 : 2 * π * r * |D.lam j| ≤ 2 * π * |D.lam j| * t.re := by
    have : r * |D.lam j| ≤ |D.lam j| * t.re := by nlinarith
    nlinarith [Real.pi_pos]
  have hK' : ‖besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * t)‖ ≤
      Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * r)) *
        Real.exp (-(2 * π * r * |D.lam j|)) := by
    refine hK.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [norm_mul, norm_mul]
  calc ‖w j‖ * ‖D.c j‖ * ‖besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * t)‖
      ≤ |D.lam j| ^ p * ‖D.c j‖ * (Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * r)) *
        Real.exp (-(2 * π * r * |D.lam j|))) := by gcongr; exact hw j
    _ = _ := by rw [Real.rpow_natCast]; ring

lemma summable_besselTerm (w : J → ℂ) {p : ℕ} (hw : ∀ j, ‖w j‖ ≤ |D.lam j| ^ p) (ν : ℂ)
    {r : ℝ} (hr : 0 < r) :
    Summable fun j ↦ Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * r)) *
        (‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(2 * π * r * |D.lam j|))) :=
  (D.summable_mul_exp p (by positivity)).mul_left _

/-- Bessel sums are holomorphic on `Re t > 0`. -/
theorem differentiableOn_besselSum (w : J → ℂ) {p : ℕ} (hw : ∀ j, ‖w j‖ ≤ |D.lam j| ^ p)
    (ν : ℂ) : DifferentiableOn ℂ (D.besselSum w ν) {t | 0 < t.re} := by
  intro t₀ ht₀
  have ht₀' : (0 : ℝ) < t₀.re := ht₀
  set r := t₀.re / 2
  have hr : 0 < r := by positivity
  set U : Set ℂ := {t | r < t.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiff := differentiableOn_tsum_of_summable_norm (D.summable_besselTerm w hw ν hr)
    (fun j ↦ ?_) hU (fun j t ht ↦ D.norm_besselTerm_le w hw ν hr (le_of_lt ht) j)
  · have hmem : U ∈ 𝓝 t₀ := hU.mem_nhds (show r < t₀.re by simp only [r]; linarith)
    exact (hdiff.differentiableAt hmem).differentiableWithinAt
  · by_cases hl : D.lam j = 0
    · simp only [hl, abs_zero, mul_zero, ofReal_zero, zero_mul]
      exact differentiableOn_const _
    have hl0 : 0 < |D.lam j| := abs_pos.2 hl
    refine DifferentiableOn.const_mul (fun t ht ↦ ?_) _
    have ht' : r < t.re := ht
    refine ((differentiableOn_besselK ν).differentiableAt ?_).comp t
      (differentiableAt_id.const_mul _) |>.differentiableWithinAt
    refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
    simp only [mem_setOf_eq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have : 0 < t.re := by linarith
    positivity

/-- **Decay of Bessel sums in a closed sector**: for `κ > 0` and `κ|t| ≤ Re t`, `1 ≤ |t|`,
`‖Σ_j w_j c_j K_ν(2π|λ_j| t)‖ ≤ A e^{−πκδ|t|}`. -/
theorem norm_besselSum_le (w : J → ℂ) {p : ℕ} (hw : ∀ j, ‖w j‖ ≤ |D.lam j| ^ p) (ν : ℂ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℂ, κ * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖D.besselSum w ν t‖ ≤ A * Real.exp (-(π * κ * D.δ * ‖t‖)) := by
  set B := Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * κ))
  have hS := D.summable_mul_exp p (b := π * κ) (by positivity)
  refine ⟨B * ∑' j, ‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(π * κ * |D.lam j|)),
    by positivity, fun t ht h1 ↦ ?_⟩
  have hr : 0 < κ * ‖t‖ := by positivity
  have hb : ∀ j, ‖w j * D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * t)‖ ≤
      Real.exp (-(π * κ * D.δ * ‖t‖)) *
        (B * (‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(π * κ * |D.lam j|)))) := by
    intro j
    refine (D.norm_besselTerm_le w hw ν hr ht j).trans ?_
    by_cases hc : D.c j = 0
    · simp [hc]
    have hl := D.hlam j hc
    have hB : Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * (κ * ‖t‖))) ≤ B := by
      refine Real.exp_le_exp.2 ?_
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by have := D.hδ; positivity) ?_
      have : κ ≤ κ * ‖t‖ := by nlinarith
      have := D.hδ
      have h2 : 0 < 2 * π * D.δ := by positivity
      nlinarith
    have hE : Real.exp (-(2 * π * (κ * ‖t‖) * |D.lam j|)) ≤
        Real.exp (-(π * κ * D.δ * ‖t‖)) * Real.exp (-(π * κ * |D.lam j|)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hpk : 0 < π * κ := by positivity
      have e1 : π * κ * D.δ * ‖t‖ ≤ π * κ * ‖t‖ * |D.lam j| := by
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ π * κ * ‖t‖)
        linarith
      have e2 : π * κ * |D.lam j| ≤ π * κ * ‖t‖ * |D.lam j| := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π * κ * |D.lam j|)
        linarith
      nlinarith
    calc Real.exp ((|ν.re| + 1) ^ 2 / (2 * π * D.δ * (κ * ‖t‖))) *
          (‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(2 * π * (κ * ‖t‖) * |D.lam j|)))
        ≤ B * (‖D.c j‖ * |D.lam j| ^ (p : ℝ) *
          (Real.exp (-(π * κ * D.δ * ‖t‖)) * Real.exp (-(π * κ * |D.lam j|)))) := by
          gcongr
      _ = _ := by ring
  have hsum2 : Summable fun j ↦ Real.exp (-(π * κ * D.δ * ‖t‖)) *
      (B * (‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(π * κ * |D.lam j|)))) :=
    (hS.mul_left B).mul_left _
  calc ‖D.besselSum w ν t‖ ≤ ∑' j, Real.exp (-(π * κ * D.δ * ‖t‖)) *
        (B * (‖D.c j‖ * |D.lam j| ^ (p : ℝ) * Real.exp (-(π * κ * |D.lam j|)))) :=
        tsum_of_norm_bounded hsum2.hasSum hb
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]; ring

end MaassCoeffs

/-! ### Functional equations and two-sided decay -/

lemma norm_cexp_add_mul_I (u α : ℝ) : ‖cexp (u + α * I)‖ = Real.exp u := by
  rw [Complex.norm_exp]; simp

lemma re_cexp_add_mul_I (u α : ℝ) : (cexp (u + α * I)).re = Real.exp u * Real.cos α := by
  rw [Complex.exp_re]; simp

/-- **Two-sided decay from a functional equation.** Let `f_k` (`k ∈ ι`) be holomorphic on
`Re t > 0`, with `‖f_k(t)‖ ≤ A(1 + |t|)e^{−c|t|}` for `|t| ≥ 1`, `cos(1/4)|t| ≤ Re t`, and
`f_k(1/t) = ε t Σ_j W_{kj} f_j(t)` (`‖ε‖ = 1`). Then for every `X` there is `C` with
`‖f_k(e^{u+iα})‖e^{xu} ≤ Ce^{−|u|}` for `|α| ≤ 1/4`, `|x| ≤ X`. -/
theorem two_sided_of_funcEq {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (W : Matrix ι ι ℂ)
    {ε : ℂ} (hε : ‖ε‖ = 1)
    (hfe : ∀ k t, 0 < t.re → f k t⁻¹ = ε * t * ∑ j, W k j * f j t)
    {A c : ℝ} (hc : 0 < c)
    (hdec : ∀ k t, Real.cos (1 / 4) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖))) (X : ℝ) :
    ∃ C : ℝ, ∀ k (u α x : ℝ), |α| ≤ 1 / 4 → |x| ≤ X →
      ‖f k (cexp (u + α * I))‖ * Real.exp (x * u) ≤ C * Real.exp (-|u|) := by
  set Wn : ℝ := ∑ k, ∑ j, ‖W k j‖
  set A' := max A 0
  set N₁ := ⌈X + 1⌉₊ + 1
  set N₂ := ⌈X + 2⌉₊ + 1
  set C : ℝ := 2 * A' * (1 + Wn) * ((N₁.factorial / c ^ N₁) + (N₂.factorial / c ^ N₂))
  have hWn : 0 ≤ Wn := by positivity
  have hF1 : 0 ≤ (N₁.factorial / c ^ N₁ : ℝ) := by positivity
  have hF2 : 0 ≤ (N₂.factorial / c ^ N₂ : ℝ) := by positivity
  refine ⟨C, fun k u α x hα hx ↦ ?_⟩
  have hcos : Real.cos (1 / 4) ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hα
  have hsec : ∀ u' α' : ℝ, |α'| ≤ 1 / 4 → Real.cos (1 / 4) * ‖cexp (u' + α' * I)‖ ≤
      (cexp (u' + α' * I)).re := by
    intro u' α' hα'
    rw [norm_cexp_add_mul_I, re_cexp_add_mul_I]
    have : Real.cos (1 / 4) ≤ Real.cos α' := by
      rw [← Real.cos_abs α']
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
        hα'
    nlinarith [Real.exp_pos u']
  have hdec' : ∀ k t, Real.cos (1 / 4) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A' * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := fun k t h1 h2 ↦
    (hdec k t h1 h2).trans (by gcongr; exact le_max_left _ _)
  have hxu : Real.exp (x * u) ≤ Real.exp (X * |u|) := by
    refine Real.exp_le_exp.2 ?_
    calc x * u ≤ |x * u| := le_abs_self _
      _ = |x| * |u| := abs_mul _ _
      _ ≤ X * |u| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rcases le_total 0 u with hu | hu
  · -- `|t| ≥ 1`
    have h1 : 1 ≤ ‖cexp (u + α * I)‖ := by
      rw [norm_cexp_add_mul_I]; exact Real.one_le_exp hu
    have hb := hdec' k _ (hsec u α hα) h1
    rw [norm_cexp_add_mul_I] at hb
    have hE : 1 + Real.exp u ≤ 2 * Real.exp u := by linarith [Real.one_le_exp hu]
    have key := exp_neg_mul_exp_mul_le (X := X + 1) hc hu
    calc ‖f k (cexp (u + α * I))‖ * Real.exp (x * u)
        ≤ (A' * (1 + Real.exp u) * Real.exp (-(c * Real.exp u))) * Real.exp (X * |u|) := by
          gcongr
      _ ≤ (A' * (2 * Real.exp u) * Real.exp (-(c * Real.exp u))) * Real.exp (X * u) := by
          rw [abs_of_nonneg hu]; gcongr
      _ = 2 * A' * (Real.exp (-(c * Real.exp u)) * Real.exp ((X + 1) * u)) := by
          rw [show (X + 1) * u = X * u + u by ring, Real.exp_add]; ring
      _ ≤ 2 * A' * ((N₁.factorial / c ^ N₁) * Real.exp (-u)) := by
          gcongr
      _ ≤ C * Real.exp (-|u|) := by
          rw [abs_of_nonneg hu]
          have : 2 * A' * (N₁.factorial / c ^ N₁) ≤ C := by
            simp only [C]
            have hA : 0 ≤ 2 * A' := by have := le_max_right A 0; positivity
            nlinarith [mul_nonneg hA hF1, mul_nonneg hA hF2, mul_nonneg (mul_nonneg hA hF1) hWn,
              mul_nonneg (mul_nonneg hA hF2) hWn]
          nlinarith [Real.exp_pos (-u)]
  · -- `|t| ≤ 1`: use the functional equation at `1/t`
    set t' := cexp ((-u : ℝ) + (-α : ℝ) * I)
    have ht' : cexp (u + α * I) = t'⁻¹ := by
      simp only [t', ← Complex.exp_neg]; congr 1; push_cast; ring
    have hα' : |(-α)| ≤ 1 / 4 := by rwa [abs_neg]
    have hre : 0 < t'.re := by
      rw [re_cexp_add_mul_I]
      have : 0 < Real.cos (-α) := by
        rw [Real.cos_neg]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_le.1 hα, Real.pi_gt_three],
          by linarith [abs_le.1 hα, Real.pi_gt_three]⟩
      positivity
    have hn' : ‖t'‖ = Real.exp (-u) := norm_cexp_add_mul_I _ _
    have h1 : 1 ≤ ‖t'‖ := by rw [hn']; exact Real.one_le_exp (by linarith)
    rw [ht', hfe k t' hre]
    have hsum : ‖∑ j, W k j * f j t'‖ ≤
        Wn * (A' * (1 + ‖t'‖) * Real.exp (-(c * ‖t'‖))) := by
      refine (norm_sum_le _ _).trans ?_
      have hrow : ∑ j, ‖W k j‖ ≤ Wn := by
        have := Finset.single_le_sum (f := fun k ↦ ∑ j, ‖W k j‖)
          (fun i _ ↦ by positivity) (Finset.mem_univ k)
        exact this
      calc ∑ j, ‖W k j * f j t'‖ ≤ ∑ j, ‖W k j‖ * (A' * (1 + ‖t'‖) *
            Real.exp (-(c * ‖t'‖))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hdec' j t' (hsec _ _ hα') h1) (norm_nonneg _)
        _ = (∑ j, ‖W k j‖) * (A' * (1 + ‖t'‖) * Real.exp (-(c * ‖t'‖))) := by
            rw [Finset.sum_mul]
        _ ≤ Wn * (A' * (1 + ‖t'‖) * Real.exp (-(c * ‖t'‖))) :=
            mul_le_mul_of_nonneg_right hrow (by have := le_max_right A 0; positivity)
    rw [hn'] at hsum
    have hu' : 0 ≤ -u := by linarith
    have key := exp_neg_mul_exp_mul_le (X := X + 2) hc hu'
    have hE : 1 + Real.exp (-u) ≤ 2 * Real.exp (-u) := by linarith [Real.one_le_exp hu']
    have hA : 0 ≤ A' := le_max_right A 0
    calc ‖ε * t' * ∑ j, W k j * f j t'‖ * Real.exp (x * u)
        = Real.exp (-u) * ‖∑ j, W k j * f j t'‖ * Real.exp (x * u) := by
          rw [norm_mul, norm_mul, hε, hn', one_mul]
      _ ≤ Real.exp (-u) * (Wn * (A' * (2 * Real.exp (-u)) * Real.exp (-(c * Real.exp (-u))))) *
          Real.exp (X * (-u)) := by
          rw [abs_of_nonpos hu] at hxu
          have hsum' : ‖∑ j, W k j * f j t'‖ ≤
              Wn * (A' * (2 * Real.exp (-u)) * Real.exp (-(c * Real.exp (-u)))) :=
            hsum.trans (by gcongr)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum' (Real.exp_pos _).le) hxu
            (Real.exp_pos _).le (by positivity)
      _ = 2 * A' * Wn * (Real.exp (-(c * Real.exp (-u))) * Real.exp ((X + 2) * (-u))) := by
          rw [show (X + 2) * -u = X * -u + -u + -u by ring, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * A' * Wn * ((N₂.factorial / c ^ N₂) * Real.exp (-(-u))) := by gcongr
      _ ≤ C * Real.exp (-|u|) := by
          rw [abs_of_nonpos hu]
          have : 2 * A' * Wn * (N₂.factorial / c ^ N₂) ≤ C := by
            simp only [C]
            have hA2 : 0 ≤ 2 * A' := by positivity
            nlinarith [mul_nonneg hA2 hF1, mul_nonneg hA2 hF2, mul_nonneg (mul_nonneg hA2 hF1) hWn,
              mul_nonneg (mul_nonneg hA2 hF2) hWn]
          nlinarith [Real.exp_pos (-(-u))]

/-- Mellin transforms of two-sided decaying functions converge everywhere. -/
theorem mellinConvergent_of_two_sided {f : ℂ → ℂ} (hcont : ContinuousOn f {t | 0 < t.re})
    (h2 : ∀ X, ∃ C : ℝ, ∀ (u x : ℝ), |x| ≤ X → ‖f (cexp u)‖ * Real.exp (x * u) ≤
      C * Real.exp (-|u|)) (ρ : ℂ) :
    MellinConvergent (fun t : ℝ ↦ f t) ρ := by
  obtain ⟨C, hC⟩ := h2 (|ρ.re|)
  rw [MellinConvergent, ← integrable_comp_exp]
  refine ((integrable_exp_neg_mul_abs one_pos).const_mul C).mono' ?_
    (Eventually.of_forall fun u ↦ ?_)
  · refine (Continuous.aestronglyMeasurable ?_)
    have hc : Continuous fun u : ℝ ↦ f (Real.exp u) := by
      refine hcont.comp_continuous (by fun_prop) fun u ↦ ?_
      simp only [mem_setOf_eq, ofReal_re]; exact Real.exp_pos u
    have hc2 : Continuous fun u : ℝ ↦ ((Real.exp u : ℝ) : ℂ) ^ (ρ - 1) := by
      have : (fun u : ℝ ↦ ((Real.exp u : ℝ) : ℂ) ^ (ρ - 1)) = fun u : ℝ ↦ cexp (u * (ρ - 1)) := by
        funext u; exact ofReal_exp_cpow u _
      rw [this]; fun_prop
    exact Real.continuous_exp.smul (hc2.smul hc)
  · have := hC u ρ.re le_rfl
    rw [norm_smul, norm_smul, ofReal_exp_cpow, Complex.norm_exp, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos u), ofReal_exp]
    have hre : ((u : ℂ) * (ρ - 1)).re = u * (ρ.re - 1) := by simp [mul_re]
    rw [hre]
    calc Real.exp u * (Real.exp (u * (ρ.re - 1)) * ‖f (cexp u)‖)
        = ‖f (cexp u)‖ * Real.exp (ρ.re * u) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (-(1 * |u|)) := by rw [one_mul]; exact this

/-- A function with two-sided decay is `O(t^{−x})` on `(0, ∞)` for `|x| ≤ X`. -/
lemma norm_le_rpow_of_two_sided {f : ℂ → ℂ} {X C : ℝ}
    (hC : ∀ (u x : ℝ), |x| ≤ X → ‖f (cexp u)‖ * Real.exp (x * u) ≤ C * Real.exp (-|u|))
    {x : ℝ} (hx : |x| ≤ X) {t : ℝ} (ht : 0 < t) : ‖f t‖ ≤ C * t ^ (-x) := by
  have h := hC (Real.log t) x hx
  rw [← ofReal_exp, Real.exp_log ht] at h
  have hC0 : 0 ≤ C := by
    have := h.trans' (by positivity : (0 : ℝ) ≤ ‖f t‖ * Real.exp (x * Real.log t))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have h1 : Real.exp (-|Real.log t|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [abs_nonneg (Real.log t)])
  have h2 : Real.exp (x * Real.log t) = t ^ x := by
    rw [Real.rpow_def_of_pos ht]; ring_nf
  rw [h2] at h
  have htx : 0 < t ^ x := Real.rpow_pos_of_pos ht x
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ htx]
  calc ‖f t‖ * t ^ x ≤ C * Real.exp (-|Real.log t|) := h
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one C

/-- Mellin transforms of functions holomorphic on `Re t > 0` with two-sided decay are entire. -/
theorem differentiable_mellin_of_two_sided {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {t | 0 < t.re})
    (h2 : ∀ X, ∃ C : ℝ, ∀ (u x : ℝ), |x| ≤ X → ‖f (cexp u)‖ * Real.exp (x * u) ≤
      C * Real.exp (-|u|)) :
    Differentiable ℂ (mellin fun t : ℝ ↦ f t) := by
  intro ρ
  obtain ⟨C, hC⟩ := h2 (|ρ.re| + 1)
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ f t) (Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    exact hd.continuousOn.comp continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦ by simpa
  refine mellin_differentiableAt_of_isBigO_rpow (a := ρ.re + 1) (b := ρ.re - 1) hloc ?_
    (by linarith) ?_ (by linarith)
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact norm_le_rpow_of_two_sided hC (by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (le_refl |ρ.re|), le_abs_self ρ.re,
        neg_abs_le ρ.re]) ht
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact norm_le_rpow_of_two_sided hC (by
      rw [abs_le]; constructor <;> linarith [le_abs_self ρ.re, neg_abs_le ρ.re]) ht

/-- **Vertical decay of Mellin transforms**: if `f` is holomorphic on `Re t > 0` and has
two-sided decay along the rays `|arg t| ≤ 1/4`, then `‖mellin f ρ‖ ≤ Ke^{−|Im ρ|/4}` for
`|Re ρ| ≤ X`. -/
theorem mellin_bound_of_two_sided {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f {t | 0 < t.re})
    (h2 : ∀ X, ∃ C : ℝ, ∀ (u α x : ℝ), |α| ≤ 1 / 4 → |x| ≤ X →
      ‖f (cexp (u + α * I))‖ * Real.exp (x * u) ≤ C * Real.exp (-|u|)) (X : ℝ) :
    ∃ K : ℝ, ∀ ρ : ℂ, |ρ.re| ≤ X →
      ‖mellin (fun t : ℝ ↦ f t) ρ‖ ≤ K * Real.exp (-(|ρ.im| / 4)) := by
  obtain ⟨C, hC⟩ := h2 X
  refine ⟨2 * C, fun ρ hρ ↦ ?_⟩
  have hdiff : ∀ θ : ℝ, |θ| ≤ 1 / 4 → ∀ w : ℂ, w.im ∈ [[0, θ]] →
      DifferentiableAt ℂ f (cexp w) := by
    intro θ hθ w hw
    have hw' : |w.im| ≤ 1 / 4 := by
      rcases le_total 0 θ with h0 | h0
      · rw [uIcc_of_le h0] at hw; rw [abs_le]; constructor <;> linarith [hw.1, hw.2,
          abs_le.1 hθ]
      · rw [uIcc_of_ge h0] at hw; rw [abs_le]; constructor <;> linarith [hw.1, hw.2,
          abs_le.1 hθ]
    refine hd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_)
    simp only [mem_setOf_eq, Complex.exp_re]
    have : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_le.1 hw',
      Real.pi_gt_three], by linarith [abs_le.1 hw', Real.pi_gt_three]⟩
    positivity
  have hbd : ∀ θ : ℝ, |θ| ≤ 1 / 4 → ∀ u : ℝ, ∀ α ∈ [[0, θ]],
      ‖f (cexp (u + α * I))‖ * Real.exp (ρ.re * u) ≤ C * Real.exp (-(1 * |u|)) := by
    intro θ hθ u α hα
    have hα' : |α| ≤ 1 / 4 := by
      rcases le_total 0 θ with h0 | h0
      · rw [uIcc_of_le h0] at hα; rw [abs_le]; constructor <;> linarith [hα.1, hα.2,
          abs_le.1 hθ]
      · rw [uIcc_of_ge h0] at hα; rw [abs_le]; constructor <;> linarith [hα.1, hα.2,
          abs_le.1 hθ]
    rw [one_mul]; exact hC u α ρ.re hα' hρ
  rcases le_total 0 ρ.im with him | him
  · have := norm_mellin_le_of_rotate one_pos (hdiff (1 / 4) (by norm_num))
      (hbd (1 / 4) (by norm_num))
    rw [abs_of_nonneg him]
    calc _ ≤ Real.exp (-(1 / 4 * ρ.im)) * (2 * C / 1) := this
      _ = _ := by ring_nf
  · have := norm_mellin_le_of_rotate one_pos (hdiff (-(1 / 4)) (by norm_num))
      (hbd (-(1 / 4)) (by norm_num))
    rw [abs_of_nonpos him]
    calc _ ≤ Real.exp (-(-(1 / 4) * ρ.im)) * (2 * C / 1) := this
      _ = _ := by ring_nf

/-- Linearity of the Mellin transform for convergent transforms. -/
lemma mellin_finset_sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (g : ι → ℝ → ℂ) (ρ : ℂ)
    (hg : ∀ j ∈ S, MellinConvergent (g j) ρ) :
    mellin (fun t ↦ ∑ j ∈ S, a j * g j t) ρ = ∑ j ∈ S, a j * mellin (g j) ρ := by
  simp only [mellin, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_const_mul]
    congr 1; funext t; ring
  · intro j hj
    have := (hg j hj).const_mul (a j)
    refine IntegrableOn.congr_fun this (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul]; ring

/-- **Functional equation of Mellin transforms**: if `f_k(1/t) = ε t Σ_j W_{kj} f_j(t)` for
`t > 0` and all `f_j` have convergent Mellin transforms everywhere, then
`L_k(1 − ρ) = ε Σ_j W_{kj} L_j(ρ)`. -/
theorem mellin_funcEq {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (W : Matrix ι ι ℂ) (ε : ℂ)
    (hfe : ∀ k (t : ℝ), 0 < t → f k ((t : ℂ)⁻¹) = ε * t * ∑ j, W k j * f j t)
    (hconv : ∀ k ρ, MellinConvergent (fun t : ℝ ↦ f k t) ρ) (k : ι) (ρ : ℂ) :
    mellin (fun t : ℝ ↦ f k t) (1 - ρ) = ε * ∑ j, W k j * mellin (fun t : ℝ ↦ f j t) ρ := by
  have h1 : mellin (fun t : ℝ ↦ f k t) (1 - ρ) =
      mellin (fun t : ℝ ↦ (fun t : ℝ ↦ f k t) t⁻¹) (ρ - 1) := by
    have := mellin_comp_inv (fun t : ℝ ↦ f k (t : ℂ)) (ρ - 1)
    rw [neg_sub] at this
    exact this.symm
  rw [h1]
  have h2 : mellin (fun t : ℝ ↦ (fun t : ℝ ↦ f k t) t⁻¹) (ρ - 1) =
      mellin (fun t : ℝ ↦ ε • ∑ j ∈ Finset.univ, W k j * ((t : ℂ) ^ (1 : ℂ) • f j t)) (ρ - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only
    rw [ofReal_inv, hfe k t ht]
    simp only [smul_eq_mul, cpow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h2, mellin_const_smul, smul_eq_mul, mellin_finset_sum]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mellin_cpow_smul]; congr 2; ring
  · intro j _
    have := hconv j ρ
    rw [MellinConvergent] at this ⊢
    refine IntegrableOn.congr_fun this (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, cpow_one]
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    conv_lhs => rw [show ρ - 1 = (ρ - 1 - 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
    ring

end QSeries.Analytic
