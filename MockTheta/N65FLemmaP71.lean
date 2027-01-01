module

public import QSeries.Analytic.MaassPeriod
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# v94 Lemma P71: period functions of vectors of Maass forms

Setting of `docs/addendum-v94.md` §1: `U = (u_k)_{k ∈ ι}` on the upper half-plane with
`u_k(x + iy) = √y Σ_{n ∈ κ_k + ℤ} A_{k,n} K_{s−1/2}(2π|n|y) e^{2πinx}`, `U(−1/z) = W U(z)`,
`W² = 1`, `A_{k,n} = O(|n|^c)`, `Re s > 0`. With `F_k(z) = Σ_{n>0} n^{s−1/2} A_{k,n} e^{2πinz}`
(`Im z > 0`) and `F_k(z) = −Σ_{n<0} |n|^{s−1/2} A_{k,n} e^{2πinz}` (`Im z < 0`), the function
`Ψ(z) = F(z) − z^{−2s} W F(−1/z)` on `ℂ ∖ ℝ` extends holomorphically to `ℂ ∖ (−∞, 0]` and is
`O(|z|^{−C})` uniformly on `Re z ≥ 0` for every `0 < C < 2 Re s` (`n65f_lemmaP71`).

The analysis is `QSeries.Analytic.maass_period_function`; this file builds its coefficient data
from the Fourier expansion and derives the functional equations of `φ₀(y) = y^{−1/2} u(iy)` and
`φ₁(y) = (√y/2πi) ∂ₓu(iy)` from `U(−1/z) = W U(z)`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N65

open QSeries.Analytic Complex Set Filter Topology
open scoped Real

/-- The nonzero points of `κ + ℤ` stay away from `0`. -/
lemma n65f_exists_delta (κ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℤ, (m : ℝ) + κ ≠ 0 → δ ≤ |(m : ℝ) + κ| := by
  set f := Int.fract κ
  have hf0 : 0 ≤ f := Int.fract_nonneg κ
  have hf1 : f < 1 := Int.fract_lt_one κ
  have hκ : κ = ⌊κ⌋ + f := (Int.floor_add_fract κ).symm
  rcases hf0.lt_or_eq with hf | hf
  · refine ⟨min f (1 - f), lt_min hf (by linarith), fun m _ ↦ ?_⟩
    rw [hκ, ← add_assoc]
    set N : ℤ := m + ⌊κ⌋
    have hN : (m : ℝ) + ⌊κ⌋ = N := by simp [N]
    rw [hN]
    rcases le_or_gt 0 N with h | h
    · have : (0 : ℝ) ≤ N := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith [min_le_left f (1 - f)]
    · have : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_neg (by linarith)]; linarith [min_le_right f (1 - f)]
  · refine ⟨1, one_pos, fun m hm ↦ ?_⟩
    rw [hκ, ← hf, add_zero] at hm ⊢
    have h : ((m + ⌊κ⌋ : ℤ) : ℝ) ≠ 0 := by push_cast; exact hm
    have h' : (m + ⌊κ⌋ : ℤ) ≠ 0 := by exact_mod_cast h
    have := Int.one_le_abs h'
    have e : |(m : ℝ) + ⌊κ⌋| = ((|m + ⌊κ⌋| : ℤ) : ℝ) := by push_cast; rfl
    rw [e]; exact_mod_cast this

/-- `|m + κ| ≥ c₀ |m|` on the nonzero points of `κ + ℤ`. -/
lemma n65f_lower (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) (h : ∀ m : ℤ, (m : ℝ) + κ ≠ 0 → δ ≤ |(m : ℝ) + κ|) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℤ, (m : ℝ) + κ ≠ 0 → c₀ * |(m : ℝ)| ≤ |(m : ℝ) + κ| := by
  refine ⟨min (1 / 2) (δ / (2 * |κ| + 2)), lt_min (by norm_num) (by positivity), fun m hm ↦ ?_⟩
  have hδm := h m hm
  rcases le_or_gt (2 * |κ| + 1) |(m : ℝ)| with hm' | hm'
  · have h1 : |(m : ℝ)| - |κ| ≤ |(m : ℝ) + κ| := by
      have := abs_sub_abs_le_abs_sub (m : ℝ) (-κ)
      rw [abs_neg, sub_neg_eq_add] at this; linarith
    have : min (1 / 2) (δ / (2 * |κ| + 2)) * |(m : ℝ)| ≤ 1 / 2 * |(m : ℝ)| :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    linarith
  · have : min (1 / 2) (δ / (2 * |κ| + 2)) * |(m : ℝ)| ≤ δ / (2 * |κ| + 2) * (2 * |κ| + 2) :=
      mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith

/-- The coefficient data of one component. -/
def n65fCoeffs (κ : ℝ) (A : ℤ → ℂ) (hA0 : ∀ m : ℤ, (m : ℝ) + κ = 0 → A m = 0) {c B : ℝ}
    (hg : ∀ m : ℤ, ‖A m‖ ≤ B * |(m : ℝ) + κ| ^ c) : MaassCoeffs ℤ where
  lam m := m + κ
  c := A
  δ := (n65f_exists_delta κ).choose
  M := max c 0 + 2
  hδ := (n65f_exists_delta κ).choose_spec.1
  hM := by positivity
  hlam m hm := (n65f_exists_delta κ).choose_spec.2 m fun h ↦ hm (hA0 m h)
  hsum := by
    obtain ⟨hδ, hδm⟩ := (n65f_exists_delta κ).choose_spec
    set δ := (n65f_exists_delta κ).choose
    obtain ⟨c₀, hc₀, hc₀m⟩ := n65f_lower κ hδ hδm
    set K := max B 0 * δ ^ (c - (max c 0 + 2) + 2) * c₀ ^ (-2 : ℝ)
    refine Summable.of_norm_bounded_eventually (g := fun m : ℤ ↦ K * |(m : ℝ)| ^ (-2 : ℝ))
      ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left K) ?_
    filter_upwards [eventually_cofinite_ne 0] with m hm0
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hz : (m : ℝ) + κ = 0
    · rw [hA0 m hz]; simp only [norm_zero, zero_mul]; positivity
    have hl := hδm m hz
    have hl0 : 0 < |(m : ℝ) + κ| := lt_of_lt_of_le hδ hl
    have hm0' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm0)
    have h1 : ‖A m‖ ≤ max B 0 * |(m : ℝ) + κ| ^ c :=
      (hg m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 : |(m : ℝ) + κ| ^ c * |(m : ℝ) + κ| ^ (-(max c 0 + 2)) ≤
        δ ^ (c - (max c 0 + 2) + 2) * |(m : ℝ) + κ| ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hl0, show c + -(max c 0 + 2) = (c - (max c 0 + 2) + 2) + (-2) by ring,
        Real.rpow_add hl0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ hl
        (by linarith [le_max_left c 0])) (by positivity)
    have h3 : |(m : ℝ) + κ| ^ (-2 : ℝ) ≤ c₀ ^ (-2 : ℝ) * |(m : ℝ)| ^ (-2 : ℝ) := by
      rw [← Real.mul_rpow hc₀.le (abs_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (hc₀m m hz) (by norm_num)
    calc ‖A m‖ * |(m : ℝ) + κ| ^ (-(max c 0 + 2))
        ≤ max B 0 * |(m : ℝ) + κ| ^ c * |(m : ℝ) + κ| ^ (-(max c 0 + 2)) := by gcongr
      _ = max B 0 * (|(m : ℝ) + κ| ^ c * |(m : ℝ) + κ| ^ (-(max c 0 + 2))) := by ring
      _ ≤ max B 0 * (δ ^ (c - (max c 0 + 2) + 2) * (c₀ ^ (-2 : ℝ) * |(m : ℝ)| ^ (-2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
            (by positivity))) (le_max_right _ _)
      _ = K * |(m : ℝ)| ^ (-2 : ℝ) := by ring

/-- Termwise differentiation of a K-Bessel Fourier series in `x` at `x = 0`. -/
lemma n65f_hasDerivAt_series {J : Type*} [Countable J] (D : MaassCoeffs J) (ν : ℂ) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ ∑' j, D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * y) *
        cexp (2 * π * I * D.lam j * x))
      (2 * π * I * D.besselSum (fun j ↦ ((D.lam j : ℝ) : ℂ)) ν y) 0 := by
  set g : J → ℝ → ℂ := fun j x ↦ D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * y) *
    cexp (2 * π * I * D.lam j * x)
  set g' : J → ℝ → ℂ := fun j x ↦ D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * y) *
    (cexp (2 * π * I * D.lam j * x) * (2 * π * I * D.lam j))
  have hyre : y ≤ (y : ℂ).re := by simp
  have hderiv : ∀ j x, HasDerivAt (g j) (g' j x) x := by
    intro j x
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * π * I * D.lam j * (x : ℂ)) (2 * π * I * D.lam j * 1) x :=
      (hasDerivAt_id x).ofReal_comp.const_mul _
    have h2 := h1.cexp
    rw [mul_one] at h2
    exact h2.const_mul _
  have hnorm : ∀ j x, ‖g' j x‖ = 2 * π * ‖((D.lam j : ℝ) : ℂ) * D.c j *
      besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * y)‖ := by
    intro j x
    have he : ‖cexp (2 * π * I * D.lam j * x)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    simp only [g', norm_mul, he, Complex.norm_real, Real.norm_eq_abs, norm_I,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    ring
  have hsum := D.summable_besselTerm (fun j ↦ ((D.lam j : ℝ) : ℂ)) (weight_lam_le D) ν hy
  have hb := fun j ↦ D.norm_besselTerm_le (fun j ↦ ((D.lam j : ℝ) : ℂ)) (weight_lam_le D) ν hy
    hyre j
  have hsum0 := D.summable_besselTerm (fun _ ↦ (1 : ℂ)) (weight_one_le D) ν hy
  have hb0 := fun j ↦ D.norm_besselTerm_le (fun _ ↦ (1 : ℂ)) (weight_one_le D) ν hy hyre j
  have h := hasDerivAt_tsum (hsum.mul_left (2 * π)) hderiv
    (fun j x ↦ by rw [hnorm]; exact mul_le_mul_of_nonneg_left (hb j) (by positivity))
    (y₀ := 0) (Summable.of_norm_bounded hsum0 fun j ↦ by
      simpa [g] using hb0 j) 0
  convert h using 1
  simp only [g', ofReal_zero, mul_zero, Complex.exp_zero, one_mul, MaassCoeffs.besselSum]
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  ring

/-- The function `F` of (1.11): `Σ_{n>0} n^{s−1/2} A_{k,n} e^{2πinz}` for `Im z > 0` and
`−Σ_{n<0} |n|^{s−1/2} A_{k,n} e^{2πinz}` for `Im z ≤ 0`, with `n = m + κ_k`, `m ∈ ℤ`. -/
def n65fF {ι : Type*} (κ : ι → ℝ) (A : ι → ℤ → ℂ) (s : ℂ) (k : ι) (z : ℂ) : ℂ :=
  if 0 < z.im then
    ∑' m : ℤ, if 0 < (m : ℝ) + κ k then
      (((m : ℝ) + κ k : ℝ) : ℂ) ^ (s - 1 / 2) * A k m *
        cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * z)
    else 0
  else
    -∑' m : ℤ, if (m : ℝ) + κ k < 0 then
      ((|(m : ℝ) + κ k| : ℝ) : ℂ) ^ (s - 1 / 2) * A k m *
        cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * z)
    else 0

lemma n65f_neg_one_div_I (y : ℝ) (hy : 0 < y) :
    -1 / ((0 : ℝ) + (y : ℂ) * I) = ((0 : ℝ) : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [div_eq_iff (by simp [hy0, I_ne_zero])]
  push_cast
  field_simp
  linear_combination (-(y : ℂ)) * I_sq

/-- **v94 Lemma P71.** Let `Re s > 0`, `W² = 1`, and let `U = (u_k)` (`k ∈ ι`, `ι` finite) be
ℝ-differentiable on the upper half-plane with
`u_k(x + iy) = √y Σ_{m ∈ ℤ} A_{k,m} K_{s−1/2}(2π|m + κ_k|y) e^{2πi(m+κ_k)x}`,
`A_{k,m} = 0` if `m + κ_k = 0`, `|A_{k,m}| ≤ B|m + κ_k|^c`, and `U(−1/z) = W U(z)`. Then
`Ψ(z) = F(z) − z^{−2s} W F(−1/z)` (`F = n65fF`, on `Im z ≠ 0`) extends to a holomorphic function
on `ℂ ∖ (−∞, 0]` which is `O(|z|^{−C})` uniformly on `Re z ≥ 0` for every `0 < C < 2 Re s`.

Scope: `K_ν` is `QSeries.Analytic.besselK`, `K_ν(x) = ½∫_ℝ e^{−x cosh u + νu} du` (`Re x > 0`;
the standard `K_ν`, DLMF 10.32.9). The Fourier expansion, ℝ-differentiability (the text assumes
real-analyticity) and `A_{k,0} = 0` are hypotheses; `Δu_k = s(1 − s)u_k`, the periodicity and the
cusp condition, from which the text derives the expansion, are not used. The frequencies
`κ_k` may be any reals. Below the axis `Ψ` is the same formula with `F⁻`.
[formalises: v94 Lemma P71] -/
theorem n65f_lemmaP71 {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℂ) (hs : 0 < s.re)
    (κ : ι → ℝ) (A : ι → ℤ → ℂ) (W : Matrix ι ι ℂ) (hW : W * W = 1) (U : ι → ℂ → ℂ)
    (hA0 : ∀ k (m : ℤ), (m : ℝ) + κ k = 0 → A k m = 0)
    (hgrowth : ∃ c B : ℝ, ∀ k (m : ℤ), ‖A k m‖ ≤ B * |(m : ℝ) + κ k| ^ c)
    (hexp : ∀ k (x y : ℝ), 0 < y → U k (x + y * I) = (Real.sqrt y : ℂ) * ∑' m : ℤ,
      A k m * besselK (s - 1 / 2) ((2 * π * |(m : ℝ) + κ k| * y : ℝ) : ℂ) *
        cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * x))
    (hmod : ∀ k z, 0 < z.im → U k (-1 / z) = ∑ j, W k j * U j z)
    (hsmooth : ∀ k, DifferentiableOn ℝ (U k) {z | 0 < z.im}) :
    ∃ Φ : ι → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (Φ k) slitPlane) ∧
      (∀ k z, z.im ≠ 0 →
        Φ k z = n65fF κ A s k z - z ^ (-(2 * s)) * ∑ j, W k j * n65fF κ A s j (-1 / z)) ∧
      ∀ C : ℝ, 0 < C → C < 2 * s.re →
        ∃ K : ℝ, ∀ k z, 0 ≤ z.re → z ≠ 0 → ‖Φ k z‖ ≤ K * ‖z‖ ^ (-C) := by
  obtain ⟨c, B, hg⟩ := hgrowth
  set D : ι → MaassCoeffs ℤ := fun k ↦ n65fCoeffs (κ k) (A k) (hA0 k) (hg k)
  set ν := s - 1 / 2
  -- the expansion in terms of `D`
  have hser : ∀ k (x y : ℝ), 0 < y → U k (x + y * I) = (Real.sqrt y : ℂ) * ∑' m : ℤ,
      (D k).c m * besselK ν ((((2 * π * |(D k).lam m|) : ℝ) : ℂ) * y) *
        cexp (2 * π * I * (D k).lam m * x) := by
    intro k x y hy
    rw [hexp k x y hy]
    congr 1
    refine tsum_congr fun m ↦ ?_
    simp only [D, n65fCoeffs, ν]
    push_cast
    ring_nf
  have hT : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  -- `x`-derivatives on horizontal lines
  have hD : ∀ k (t : ℝ), 0 < t → HasDerivAt (fun x : ℝ ↦ U k (x + t * I))
      ((Real.sqrt t : ℂ) * (2 * π * I * (D k).besselSum (fun m ↦ (((D k).lam m : ℝ) : ℂ)) ν t))
      0 := by
    intro k t ht
    have := (n65f_hasDerivAt_series (D k) ν ht).const_mul (Real.sqrt t : ℂ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact hser k x t ht
  -- the functional equations
  have hFE : MaassFE D s W := by
    refine ⟨fun k y hy ↦ ?_, fun k y hy ↦ ?_⟩
    · have hy' : 0 < y⁻¹ := inv_pos.2 hy
      have e1 := hser k 0 y⁻¹ hy'
      have e2 := hmod k ((0 : ℝ) + (y : ℂ) * I) (by simp [hy])
      rw [n65f_neg_one_div_I y hy, e1] at e2
      simp_rw [hser _ 0 y hy] at e2
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at e2
      have h0 : ∀ j (t : ℝ), maassPhi0 D ν j t = ∑' m : ℤ,
          (D j).c m * besselK ν ((((2 * π * |(D j).lam m|) : ℝ) : ℂ) * t) := by
        intro j t; simp [maassPhi0, MaassCoeffs.besselSum]
      rw [← h0] at e2
      simp_rw [← h0] at e2
      set R := (Real.sqrt y : ℂ)
      have hR : R ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hy).ne'
      have hR2 : R * R = y := by simp only [R]; exact_mod_cast Real.mul_self_sqrt hy.le
      have hRinv : (Real.sqrt y⁻¹ : ℂ) = R⁻¹ := by simp only [R]; rw [Real.sqrt_inv]; push_cast; rfl
      rw [hRinv] at e2
      have hcast : ((y⁻¹ : ℝ) : ℂ) = (y : ℂ)⁻¹ := by push_cast; rfl
      rw [hcast] at e2
      calc maassPhi0 D ν k (y : ℂ)⁻¹ = R * (R⁻¹ * maassPhi0 D ν k (y : ℂ)⁻¹) := by field_simp
        _ = R * ∑ j, W k j * (R * maassPhi0 D ν j y) := by rw [e2]
        _ = 1 * y * ∑ j, W k j * maassPhi0 D ν j y := by
            rw [← hR2, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    · have hy' : 0 < y⁻¹ := inv_pos.2 hy
      set S : ι → ℝ → ℂ := fun j t ↦ (D j).besselSum (fun m ↦ (((D j).lam m : ℝ) : ℂ)) ν t
      set T : ℂ := 2 * π * I
      set p : ℂ := ((0 : ℝ) : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I
      have hp : 0 < p.im := by simp [p, hy]
      have hU := ((hsmooth k p hp).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)).hasFDerivAt
      set L := fderiv ℝ (U k) p
      have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.add_const (((y⁻¹ : ℝ) : ℂ) * I)
      have hL1 : L 1 = (Real.sqrt y⁻¹ : ℂ) * (T * S k y⁻¹) :=
        (hU.comp_hasDerivAt (0 : ℝ) hline).unique (hD k y⁻¹ hy')
      have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
      have hγ : HasDerivAt (fun x : ℝ ↦ -1 / ((x : ℂ) + (y : ℂ) * I))
          (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) 0 := by
        have hw : ((0 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := by simp [hy0, I_ne_zero]
        have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.add_const ((y : ℂ) * I)).inv hw).neg
        convert this using 1
        · funext x; simp [div_eq_mul_inv]
        · simp only [id_eq, ofReal_zero, zero_add]
          push_cast
          field_simp
          linear_combination (-1 : ℂ) * I_sq
      have hγ0 : (fun x : ℝ ↦ -1 / ((x : ℂ) + (y : ℂ) * I)) 0 = p := n65f_neg_one_div_I y hy
      rw [← hγ0] at hU
      have h2 := hU.comp_hasDerivAt (0 : ℝ) hγ
      have h3 : HasDerivAt (fun x : ℝ ↦ ∑ j, W k j * U j (x + y * I))
          (∑ j, W k j * ((Real.sqrt y : ℂ) * (T * S j y))) 0 :=
        HasDerivAt.fun_sum fun j _ ↦ (hD j y hy).const_mul _
      have hfun : (U k ∘ fun x : ℝ ↦ -1 / ((x : ℂ) + (y : ℂ) * I)) =
          fun x : ℝ ↦ ∑ j, W k j * U j (x + y * I) := by
        funext x; exact hmod k _ (by simp [hy])
      rw [hfun] at h2
      have e := h2.unique h3
      have hr : (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) = (-(y ^ 2)⁻¹ : ℝ) • (1 : ℂ) := by simp
      rw [hr, map_smul, hL1, Complex.real_smul] at e
      set R := (Real.sqrt y : ℂ)
      have hR : R ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hy).ne'
      have hR2 : R * R = y := by simp only [R]; exact_mod_cast Real.mul_self_sqrt hy.le
      have hRinv : (Real.sqrt y⁻¹ : ℂ) = R⁻¹ := by simp only [R]; rw [Real.sqrt_inv]; push_cast; rfl
      rw [hRinv] at e
      have hsum : ∑ j, W k j * (R * (T * S j y)) = R * T * ∑ j, W k j * S j y := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum] at e
      have hT0 : T ≠ 0 := hT
      have key : S k y⁻¹ = -(y : ℂ) ^ 3 * ∑ j, W k j * S j y := by
        have hc : (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) * (R⁻¹ * T) ≠ 0 := by
          refine mul_ne_zero ?_ (mul_ne_zero (inv_ne_zero hR) hT0)
          exact ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hy.ne')))
        apply mul_left_cancel₀ hc
        calc (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) * (R⁻¹ * T) * S k y⁻¹ = R * T * ∑ j, W k j * S j y := by
              rw [← e]; ring
          _ = _ := by
              push_cast
              rw [← hR2]
              field_simp
      have h1 : ∀ j (t : ℝ), maassPhi1 D ν j t = t * S j t := fun j t ↦ rfl
      have hcast : ((y⁻¹ : ℝ) : ℂ) = (y : ℂ)⁻¹ := by push_cast; rfl
      rw [← hcast, h1, key, hcast]
      have h1' : ∀ j (t : ℝ), maassPhi1 D (s - 1 / 2) j t = t * S j t := fun j t ↦ rfl
      simp_rw [h1']
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp
  have hplus : ∀ k z, 0 < z.im → n65fF κ A s k z = maassFPlus D s k z := by
    intro k z hz
    simp only [n65fF, if_pos hz]
    rfl
  have hminus : ∀ k z, z.im < 0 → n65fF κ A s k z = maassFMinus D s k z := by
    intro k z hz
    simp only [n65fF, if_neg (not_lt.2 hz.le)]
    rfl
  obtain ⟨Φ, h1, h2, h3, h4⟩ := maass_period_function D s W hs hW hFE
  refine ⟨Φ, h1, fun k z hz ↦ ?_, h4⟩
  rcases hz.lt_or_gt with hz | hz
  · rw [h3 k z hz, hminus k z hz]
    simp only [hminus _ _ (neg_one_div_im_neg hz)]
  · rw [h2 k z hz, hplus k z hz]
    simp only [hplus _ _ (neg_one_div_im_pos hz)]

end MockTheta.N65
