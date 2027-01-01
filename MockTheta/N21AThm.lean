module

public import MockTheta.N21AKernel
public import MockTheta.N21ARes
import Mathlib.Tactic

/-!
# v12 Theorem A: the contour-integral identities for `J(u)`

Notation of `MockTheta.N21Defs`, `MockTheta.N21ABound`, `MockTheta.N21AKernel`. By
`n21_a_J_Z`, `J(u)` is the integral of `G_u/(1 + w)` over a Z-shaped contour with the
horizontal half-lines `ν = ±¼`.

* `n21_a_pgram`: the residue theorem for `G_u/(1 + w)` on the parallelogram with corners
  `∓i/(4b)`, `±i/(4b)`, `±i/(4b) ± ibK`, `∓i/(4b) ± ibK`: the poles are the zeros
  `y = ±ib(k + ½)` of `1 + w`, with residue `−(b/2π)·g_u(y)`.
* `n21_a_strip`: the limit `K → ∞`, the contour around the half-strip.
* `n21_a_LK_series`: on the lines `ν = ±¼` the kernel `1/(1 + w)` is a geometric series in
  `w^{∓1}`, and `G_u·w^m = G_{u + m/b}`; the sum and the integral are exchanged by dominated
  convergence.
* `n21_thmA_down`, `n21_thmA_up`: Theorem A.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular

variable {x : ℂ} {δ : ℝ}

/-! ### The residue theorem on the parallelograms -/

/-- The numerator of `G_u/(1 + w)` on `ν > −½`: `e^{−2πiy² + 2πuy}·N(−y)`. -/
def n21_a_num (x u y : ℂ) : ℂ := cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * z9_N x (-y)

/-- The denominator of `G_u/(1 + w)` on `ν > −½`: `K₀·D(−y)·(1 + w)`. -/
def n21_a_den (x y : ℂ) : ℂ := z9_K0 x * z9_D x (-y) * (1 + n21_w x y)

lemma n21_a_hK_eq (x u : ℂ) {y : ℂ} (hy : -(1 / 2) < z9_cN x y) :
    n21_a_hK x u y = n21_a_num x u y / n21_a_den x y := by
  rw [n21_a_hK, n21_a_G_eq_gh x u hy, n21_a_gh, n21_a_num, n21_a_den, div_div]

lemma n21_a_differentiable_num (hx : 0 < x.im) (u : ℂ) : Differentiable ℂ (n21_a_num x u) := by
  have e : n21_a_num x u =
      fun y ↦ cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * z9_N x (-y) := rfl
  rw [e]
  exact (Differentiable.cexp (by fun_prop)).mul
    ((z9_differentiable_N hx).comp differentiable_neg)

lemma n21_a_differentiable_den (hx : 0 < x.im) : Differentiable ℂ (n21_a_den x) := by
  have e : n21_a_den x =
      fun y ↦ z9_K0 x * z9_D x (-y) * (1 + cexp (2 * π * y / z9_b x)) := rfl
  rw [e]
  exact ((differentiable_const _).mul ((z9_differentiable_D hx).comp differentiable_neg)).mul
    ((differentiable_const 1).add (Differentiable.cexp (by fun_prop)))

/-- The derivative of the denominator at a zero of `1 + w`. -/
lemma n21_a_deriv_den (hx : 0 < x.im) {y : ℂ} (hw : n21_w x y = -1) :
    deriv (n21_a_den x) y = -(2 * π / z9_b x) * (z9_K0 x * z9_D x (-y)) := by
  have hA : HasDerivAt (fun y ↦ z9_K0 x * z9_D x (-y))
      (deriv (fun y ↦ z9_K0 x * z9_D x (-y)) y) y :=
    (((differentiable_const (z9_K0 x)).mul
      ((z9_differentiable_D hx).comp differentiable_neg)) y).hasDerivAt
  have hW : HasDerivAt (fun y ↦ 1 + n21_w x y) (n21_w x y * (2 * π * 1 / z9_b x)) y :=
    ((((hasDerivAt_id' y).const_mul (2 * π : ℂ)).div_const (z9_b x)).cexp).const_add 1
  have h : HasDerivAt (n21_a_den x) _ y := hA.mul hW
  rw [h.deriv]
  simp only [hw]
  ring

lemma n21_a_w_halfs (hx : 0 < x.im) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    n21_w x (z9_pt x (s * (k + 1 / 2)) 0) = -1 := by
  rcases hs with rfl | rfl
  · have h := n21_a_w_half hx (k : ℤ)
    push_cast at h
    rwa [one_mul]
  · have h := n21_a_w_half hx (-(k : ℤ) - 1)
    push_cast at h
    have e : (-1 : ℝ) * (k + 1 / 2) = -(k : ℝ) - 1 + 1 / 2 := by ring
    rw [e]; exact h

lemma n21_a_pgram_pt (x : ℂ) (s a c : ℝ) :
    z9_pt x 0 (-s / 4) + a * z9_pt x 0 s + c * z9_pt x s 0 =
      z9_pt x (c * s) (-s / 4 + a * s) := by
  simp only [z9_pt]; push_cast; ring

/-- The boundary integral of a parallelogram only depends on the values on the closed
parallelogram. -/
lemma n21_a_pgramInt_congr {f g : ℂ → ℂ} {y₀ e₁ e₂ : ℂ} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, f (y₀ + s * e₁ + t * e₂) = g (y₀ + s * e₁ + t * e₂)) :
    pgramInt f y₀ e₁ e₂ S T = pgramInt g y₀ e₁ e₂ S T := by
  have key : ∀ a c : ℂ, (∀ τ ∈ Icc (0 : ℝ) 1, f (a + τ * (c - a)) = g (a + τ * (c - a))) →
      segInt f a c = segInt g a c := fun a c hac ↦ by
    unfold segInt
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    simp only [hac τ hτ]
  have hτS : ∀ τ ∈ Icc (0 : ℝ) 1, τ * S ∈ Icc 0 S := fun τ hτ ↦
    ⟨mul_nonneg hτ.1 hS, mul_le_of_le_one_left hS hτ.2⟩
  have hτT : ∀ τ ∈ Icc (0 : ℝ) 1, τ * T ∈ Icc 0 T := fun τ hτ ↦
    ⟨mul_nonneg hτ.1 hT, mul_le_of_le_one_left hT hτ.2⟩
  have h1 : segInt f y₀ (y₀ + S * e₁) = segInt g y₀ (y₀ + S * e₁) := key _ _ fun τ hτ ↦ by
    have e : y₀ + τ * (y₀ + S * e₁ - y₀) =
        y₀ + ((τ * S : ℝ) : ℂ) * e₁ + ((0 : ℝ) : ℂ) * e₂ := by push_cast; ring
    rw [e]; exact h _ (hτS τ hτ) _ ⟨le_rfl, hT⟩
  have h2 : segInt f (y₀ + S * e₁) (y₀ + S * e₁ + T * e₂) =
      segInt g (y₀ + S * e₁) (y₀ + S * e₁ + T * e₂) := key _ _ fun τ hτ ↦ by
    have e : y₀ + S * e₁ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + S * e₁)) =
        y₀ + S * e₁ + ((τ * T : ℝ) : ℂ) * e₂ := by push_cast; ring
    rw [e]; exact h _ ⟨hS, le_rfl⟩ _ (hτT τ hτ)
  have h3 : segInt f y₀ (y₀ + T * e₂) = segInt g y₀ (y₀ + T * e₂) := key _ _ fun τ hτ ↦ by
    have e : y₀ + τ * (y₀ + T * e₂ - y₀) =
        y₀ + ((0 : ℝ) : ℂ) * e₁ + ((τ * T : ℝ) : ℂ) * e₂ := by push_cast; ring
    rw [e]; exact h _ ⟨le_rfl, hS⟩ _ (hτT τ hτ)
  have h4 : segInt f (y₀ + T * e₂) (y₀ + S * e₁ + T * e₂) =
      segInt g (y₀ + T * e₂) (y₀ + S * e₁ + T * e₂) := key _ _ fun τ hτ ↦ by
    have e : y₀ + T * e₂ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + T * e₂)) =
        y₀ + ((τ * S : ℝ) : ℂ) * e₁ + T * e₂ := by push_cast; ring
    rw [e]; exact h _ (hτS τ hτ) _ ⟨hT, le_rfl⟩
  unfold pgramInt
  rw [h1, h2, h3, h4]

/-- **The residue theorem for `G_u/(1 + w)`** on the parallelogram with corners `∓i/(4b)`,
`±i/(4b)`, `±i/(4b) ± ibK`, `∓i/(4b) ± ibK` (`s = ±1`): the poles are `y = s·ib(k + ½)`,
`0 ≤ k < K`, with residue `−(b/2π)·g_u(y)`. -/
lemma n21_a_pgram (hx : 0 < x.im) (u : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (K : ℕ) :
    pgramInt (n21_a_hK x u) (z9_pt x 0 (-s / 4)) (z9_pt x 0 s) (z9_pt x s 0) (1 / 2) K =
      -(I * z9_b x) * ∑ k ∈ Finset.range K, n21_g x u (z9_pt x (s * (k + 1 / 2)) 0) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hb := z9_b_ne_zero hx
  have hK0 := n21_a_K0_ne_zero hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsN : ∀ a : ℝ, a ∈ Icc (0 : ℝ) (1 / 2) → -(1 / 2) < -s / 4 + a * s := by
    intro a ha; rcases hs with rfl | rfl <;> linarith [ha.1, ha.2]
  have hcg := n21_a_pgramInt_congr (f := n21_a_hK x u)
    (g := fun y ↦ n21_a_num x u y / n21_a_den x y) (y₀ := z9_pt x 0 (-s / 4))
    (e₁ := z9_pt x 0 s) (e₂ := z9_pt x s 0) (S := 1 / 2) (T := K) (by norm_num) hK
    fun a ha c hc ↦ by
      rw [n21_a_pgram_pt]
      exact n21_a_hK_eq x u (by rw [z9_cN_pt hx]; exact hsN a ha)
  set f : ℕ → ℝ × ℝ := fun k ↦ (1 / 4, (k : ℝ) + 1 / 2) with hf
  have hinj : Set.InjOn f ↑(Finset.range K) := by
    intro a _ c _ h
    simp only [hf, Prod.mk.injEq, add_left_inj, Nat.cast_inj, true_and] at h
    exact h
  have hpt : ∀ k : ℕ, z9_pt x 0 (-s / 4) + ((1 / 4 : ℝ) : ℂ) * z9_pt x 0 s +
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * z9_pt x s 0 = z9_pt x (s * (k + 1 / 2)) 0 := fun k ↦ by
    rw [n21_a_pgram_pt]; congr 1 <;> ring
  have hD : ∀ k : ℕ, z9_D x (-z9_pt x (s * (k + 1 / 2)) 0) ≠ 0 := fun k ↦
    n21_a_D_neg_ne_zero hx (by rw [z9_cN_pt hx]; norm_num)
  have hder : ∀ k : ℕ, deriv (n21_a_den x) (z9_pt x (s * (k + 1 / 2)) 0) =
      -(2 * π / z9_b x) * (z9_K0 x * z9_D x (-z9_pt x (s * (k + 1 / 2)) 0)) := fun k ↦
    n21_a_deriv_den hx (n21_a_w_halfs hx hs k)
  have he : 0 < (z9_pt x s 0 / z9_pt x 0 s).im := by
    have e : z9_pt x s 0 / z9_pt x 0 s = x := by
      have h2 := z9_b_sq hx
      have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
      simp only [z9_pt, ofReal_zero, zero_mul, zero_div, add_zero, zero_add]
      field_simp
      exact h2
    rw [e]; exact hx
  have hZ : ∀ z ∈ (Finset.range K).image f, 0 < z.1 ∧ z.1 < 1 / 2 ∧ 0 < z.2 ∧ z.2 < (K : ℝ) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hk
    simp only [hf]
    exact ⟨by norm_num, by norm_num, by positivity, by linarith⟩
  have hZ0 : ∀ z ∈ (Finset.range K).image f, n21_a_den x
      (z9_pt x 0 (-s / 4) + z.1 * z9_pt x 0 s + z.2 * z9_pt x s 0) = 0 := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hf]
    rw [hpt, n21_a_den, n21_a_w_halfs hx hs k]; ring
  have hZ' : ∀ z ∈ (Finset.range K).image f, deriv (n21_a_den x)
      (z9_pt x 0 (-s / 4) + z.1 * z9_pt x 0 s + z.2 * z9_pt x s 0) ≠ 0 := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hf]
    rw [hpt, hder]
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero two_ne_zero hpi) hb))
      (mul_ne_zero hK0 (hD k))
  have hzero : ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ c ∈ Icc (0 : ℝ) K, n21_a_den x
      (z9_pt x 0 (-s / 4) + a * z9_pt x 0 s + c * z9_pt x s 0) = 0 →
      (a, c) ∈ (Finset.range K).image f := by
    intro a ha c hc h0
    rw [n21_a_pgram_pt] at h0
    have hDn : z9_D x (-z9_pt x (c * s) (-s / 4 + a * s)) ≠ 0 :=
      n21_a_D_neg_ne_zero hx (by rw [z9_cN_pt hx]; exact hsN a ha)
    have hw : 1 + n21_w x (z9_pt x (c * s) (-s / 4 + a * s)) = 0 := by
      rw [n21_a_den] at h0
      exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hK0 hDn)
    obtain ⟨hN, k, hk⟩ := n21_a_one_add_w_eq_zero hx hw
    have ha' : a = 1 / 4 := by
      have : s * (-s / 4 + a * s) = -1 / 4 + a := by linear_combination (a - 1 / 4) * hss
      rw [hN, mul_zero] at this; linarith
    obtain ⟨j, hj⟩ : ∃ j : ℤ, c = j + 1 / 2 := by
      rcases hs with rfl | rfl
      · exact ⟨k, by linarith⟩
      · exact ⟨-k - 1, by push_cast; linarith⟩
    have hj0 : 0 ≤ j := by
      have h1 : (-1 : ℝ) < j := by linarith [hc.1]
      have h2 : (-1 : ℤ) < j := by exact_mod_cast h1
      omega
    have hjK : j.toNat < K := by
      have h1 : (j : ℝ) < K := by linarith [hc.2]
      have h2 : j < (K : ℤ) := by exact_mod_cast h1
      omega
    have hjc : ((j.toNat : ℕ) : ℝ) = j := by
      have : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
      exact_mod_cast this
    refine Finset.mem_image.2 ⟨j.toNat, Finset.mem_range.2 hjK, ?_⟩
    simp only [hf, hjc, Prod.mk.injEq]
    exact ⟨ha'.symm, hj.symm⟩
  rw [hcg, pgramInt_div_eq_sum_residues he (by norm_num) hK (n21_a_differentiable_num hx u)
    (n21_a_differentiable_den hx) ((Finset.range K).image f) hZ hZ0 hZ' hzero,
    Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hf]
  rw [hpt, hder, ← n21_a_gh_eq_g hx u (n21_a_N_ne_zero_strip hx (by norm_num) (by norm_num))
    (hD k), n21_a_gh, n21_a_num]
  have hDk := hD k
  generalize z9_pt x (s * (k + 1 / 2)) 0 = y at hDk ⊢
  generalize z9_D x (-y) = d at hDk ⊢
  field_simp

/-! ### The limit `K → ∞` -/

/-- `|1 + w| ≥ c > 0` on the lines `M ∈ ℤ`. -/
lemma n21_a_one_add_w_int (hx : 0 < x.im) :
    ∃ c > 0, ∀ (k : ℤ) (N : ℝ), c ≤ ‖1 + n21_w x (z9_pt x k N)‖ := by
  obtain ⟨c, hc, h⟩ := z9_exists_lower hx (α := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨c, hc, fun k N ↦ ?_⟩
  have e : 1 + n21_w x (z9_pt x k N) =
      1 - cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ) + 2 * π * I * N / x) := by
    rw [n21_a_w_pt hx]
    have e1 : 2 * π * I * (((k : ℝ) : ℂ) + N / x) = 2 * π * I * N / x + k * (2 * π * I) := by
      push_cast; ring
    have e2 : 2 * π * I * ((1 / 2 : ℝ) : ℂ) + 2 * π * I * N / x =
        2 * π * I * N / x + π * I := by push_cast; ring
    rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    ring
  rw [e]; exact h N

/-- The far side `M = sK` of the parallelogram does not contribute in the limit. -/
lemma n21_a_far (hx : 0 < x.im) (u : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun K : ℕ ↦ segInt (n21_a_hK x u) (z9_pt x (K * s) (-s / 4))
      (z9_pt x (K * s) (s / 4))) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, C, hC, hG⟩ := n21_a_G_quarter hx u hs
  obtain ⟨c, hc, hw⟩ := n21_a_one_add_w_int hx
  have hn := normSq_pos.2 (z9_ne_zero hx)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : s ^ 2 = 1 := by rw [pow_two]; exact hss
  have key : Tendsto (fun R : ℝ ↦ segInt (n21_a_hK x u) (z9_pt x (⌊R⌋₊ * s) (-s / 4))
      (z9_pt x (⌊R⌋₊ * s) (s / 4))) atTop (𝓝 0) := by
    refine n21_a_tendsto_far (x := x) (u := u) (P := -(Q * normSq x)) (Q := Q) (div_pos hC hc)
      (κ := Q * normSq x) (mul_pos hQ hn) (K := 1) (K' := ‖z9_pt x 0 (s / 2)‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      have e : z9_pt x (⌊R⌋₊ * s) (s / 4) - z9_pt x (⌊R⌋₊ * s) (-s / 4) =
          z9_pt x 0 (s / 2) := by
        simp only [z9_pt]; push_cast; ring
      rw [e]
      exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
    · filter_upwards [eventually_ge_atTop 0] with R hR t ht
      have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
      have hfl' : R < ⌊R⌋₊ + 1 := Nat.lt_floor_add_one R
      have h1 : 0 ≤ s * (s * R + s * (⌊R⌋₊ - R)) := by
        have e : s * (s * R + s * (⌊R⌋₊ - R)) = ⌊R⌋₊ := by linear_combination (⌊R⌋₊ : ℝ) * hss
        rw [e]; positivity
      have h3 : s * (0 * R + (-s / 4 + t * (s / 2))) ≤ 1 / 4 := by
        have e : s * (0 * R + (-s / 4 + t * (s / 2))) = t / 2 - 1 / 4 := by
          linear_combination (t / 2 - 1 / 4) * hss
        rw [e]; linarith [ht.2]
      obtain ⟨k, hk⟩ : ∃ k : ℤ, s * R + s * (⌊R⌋₊ - R) = k := by
        rcases hs with rfl | rfl
        · exact ⟨⌊R⌋₊, by push_cast; ring⟩
        · exact ⟨-⌊R⌋₊, by push_cast; ring⟩
      have hw' : c ≤ ‖1 + n21_w x (z9_pt x (s * R + s * (⌊R⌋₊ - R))
          (0 * R + (-s / 4 + t * (s / 2))))‖ := by rw [hk]; exact hw k _
      refine ⟨s, 0, s * (⌊R⌋₊ - R), -s / 4 + t * (s / 2), hsa.le, by norm_num, ?_, ?_,
        le_of_eq (by rw [h2]; ring), ?_, n21_a_hK_Bd hc (hG _ _ h1 h3) hw'⟩
      · rw [abs_mul, hsa, one_mul, abs_le]; constructor <;> linarith
      · have e : -s / 4 + t * (s / 2) = s * (t / 2 - 1 / 4) := by ring
        rw [e, abs_mul, hsa, one_mul, abs_le]; constructor <;> linarith [ht.1, ht.2]
      · simp only [z9_pt]; push_cast; ring
  have := key.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine this.congr fun K ↦ ?_
  simp only [Function.comp, Nat.floor_natCast]

/-- **The contour around the half-strip** `sM ≥ 0`, `|ν| ≤ ¼` (`s = ±1`): the residues at
the zeros `s·ib(k + ½)` of `1 + w` sum up to the series of the values of `g_u`. -/
lemma n21_a_strip (hx : 0 < x.im) (u : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (s * (k + 1 / 2)) 0)) :
    segInt (n21_a_hK x u) (z9_pt x 0 (-s / 4)) (z9_pt x 0 (s / 4)) +
        n21_a_ray (n21_a_hK x u) (z9_pt x 0 (s / 4)) (z9_pt x s 0) -
        n21_a_ray (n21_a_hK x u) (z9_pt x 0 (-s / 4)) (z9_pt x s 0) =
      -(I * z9_b x) * ∑' k : ℕ, n21_g x u (z9_pt x (s * (k + 1 / 2)) 0) := by
  have i1 : n21_a_rayI (n21_a_hK x u) (z9_pt x 0 (s / 4)) (z9_pt x s 0) :=
    n21_a_hK_rayI hx u hs hs
  have i2 : n21_a_rayI (n21_a_hK x u) (z9_pt x 0 (-s / 4)) (z9_pt x s 0) :=
    n21_a_hK_rayI hx u (s := -s) (by rcases hs with rfl | rfl <;> norm_num) hs
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 i1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have t2 := intervalIntegral_tendsto_integral_Ioi 0 i2 (tendsto_natCast_atTop_atTop (R := ℝ))
  have t3 := n21_a_far hx u hs
  have t4 := ((tendsto_const_nhds (x := segInt (n21_a_hK x u) (z9_pt x 0 (-s / 4))
    (z9_pt x 0 (s / 4))) (f := (atTop : Filter ℕ))).add t1).sub (t2.add t3)
  rw [add_zero] at t4
  have t5 : Tendsto (fun K : ℕ ↦ pgramInt (n21_a_hK x u) (z9_pt x 0 (-s / 4)) (z9_pt x 0 s)
      (z9_pt x s 0) (1 / 2) K) atTop
      (𝓝 (-(I * z9_b x) * ∑' k : ℕ, n21_g x u (z9_pt x (s * (k + 1 / 2)) 0))) := by
    simp only [n21_a_pgram hx u hs]
    exact (hsum.hasSum.tendsto_sum_nat).const_mul _
  refine tendsto_nhds_unique (t4.congr fun K ↦ ?_) t5
  have p1 : z9_pt x 0 (-s / 4) + ((1 / 2 : ℝ) : ℂ) * z9_pt x 0 s = z9_pt x 0 (s / 4) := by
    simp only [z9_pt]; push_cast; ring
  have p2 : z9_pt x 0 (-s / 4) + ((K : ℝ) : ℂ) * z9_pt x s 0 = z9_pt x (K * s) (-s / 4) := by
    simp only [z9_pt]; push_cast; ring
  have p3 : z9_pt x 0 (s / 4) + ((K : ℝ) : ℂ) * z9_pt x s 0 = z9_pt x (K * s) (s / 4) := by
    simp only [z9_pt]; push_cast; ring
  rw [pgramInt, p1, segInt_add_mul, segInt_add_mul, p2, p3]

/-- `J(u)` by the residues in the half-strip `M ≥ 0`. -/
lemma n21_a_J_up (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ)
    (hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (k + 1 / 2) 0)) :
    n21_J x δ u = n21_a_LK x u (1 / 4) -
      I * z9_b x * ∑' k : ℕ, n21_g x u (z9_pt x (k + 1 / 2) 0) := by
  obtain ⟨-, -, eJ⟩ := n21_a_J_Z hx hδ hδ' u
  have e := n21_a_strip hx u (s := 1) (Or.inl rfl) (by simpa only [one_mul] using hsum)
  simp only [one_mul] at e
  have sg := n21_a_hK_seg hx u (-1 / 4) (1 / 4)
  rw [eJ, n21_a_LK]
  linear_combination e - sg

/-- `J(u)` by the residues in the half-strip `M ≤ 0`. -/
lemma n21_a_J_down (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ)
    (hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (-(k + 1 / 2)) 0)) :
    n21_J x δ u = n21_a_LK x u (-1 / 4) +
      I * z9_b x * ∑' k : ℕ, n21_g x u (z9_pt x (-(k + 1 / 2)) 0) := by
  obtain ⟨-, -, eJ⟩ := n21_a_J_Z hx hδ hδ' u
  have e := n21_a_strip hx u (s := -1) (Or.inr rfl) (by simpa only [neg_one_mul] using hsum)
  simp only [neg_one_mul, neg_neg] at e
  have sg := n21_a_hK_seg hx u (1 / 4) (-1 / 4)
  rw [eJ, n21_a_LK]
  linear_combination -e + sg

/-! ### The kernel as a geometric series on the lines `ν = ±¼` -/

/-- On the line `ν = s/4` (`s = ±1`): if `1/(1 + w) = Σ_m (−1)^m e^{2πc_m y}` with
`|e^{2πc_m y}| ≤ Aρ^m`, `ρ < 1`, then the line integral of `G_u/(1 + w)` is
`Σ_m (−1)^m ∫ G_{u + c_m}`, and the norms of these integrals are summable. -/
lemma n21_a_LK_series (hx : 0 < x.im) (u : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (c : ℕ → ℂ)
    {A ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hsum : ∀ M : ℝ, HasSum (fun m : ℕ ↦ (-1) ^ m * cexp (2 * π * c m * z9_pt x M (s / 4)))
      (1 + n21_w x (z9_pt x M (s / 4)))⁻¹)
    (hbd : ∀ (m : ℕ) (M : ℝ), ‖cexp (2 * π * c m * z9_pt x M (s / 4))‖ ≤ A * ρ ^ m) :
    Summable (fun m : ℕ ↦ ‖n21_a_LG x (u + c m) (s / 4)‖) ∧
      n21_a_LK x u (s / 4) = ∑' m : ℕ, (-1) ^ m * n21_a_LG x (u + c m) (s / 4) := by
  have hν : -(1 / 2) < s / 4 := by rcases hs with rfl | rfl <;> norm_num
  set F : ℕ → ℝ → ℂ := fun m M ↦ (-1) ^ m * n21_a_G x (u + c m) (z9_pt x M (s / 4)) with hF
  have hFi : ∀ m, Integrable (F m) := fun m ↦ (n21_a_lineM hx (u + c m) hν).1.const_mul _
  have hG0 := (n21_a_lineM hx u hν).1
  have hFn : ∀ m M, ‖F m M‖ ≤ ‖n21_a_G x u (z9_pt x M (s / 4))‖ * (A * ρ ^ m) := fun m M ↦ by
    simp only [hF]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, n21_a_G_shift, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd m M) (norm_nonneg _)
  have hFs : Summable fun m ↦ ∫ M, ‖F m M‖ := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun M ↦ norm_nonneg _)
      (fun m ↦ ?_) (((summable_geometric_of_lt_one hρ0 hρ).mul_left A).mul_left
        (∫ M, ‖n21_a_G x u (z9_pt x M (s / 4))‖))
    rw [← integral_mul_const]
    exact integral_mono (hFi m).norm (hG0.norm.mul_const _) (hFn m)
  have hS := hasSum_integral_of_summable_integral_norm hFi hFs
  have hpt : ∀ M : ℝ, ∑' m, F m M = n21_a_hK x u (z9_pt x M (s / 4)) := fun M ↦ by
    have h := (hsum M).mul_left (n21_a_G x u (z9_pt x M (s / 4)))
    rw [n21_a_hK, div_eq_mul_inv, ← h.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [hF]; rw [n21_a_G_shift]; ring
  simp only [hpt] at hS
  obtain ⟨-, eK⟩ := n21_a_lineM_of_rays hx (f := n21_a_hK x u) (ν := s / 4)
    (n21_a_hK_rayI hx u hs (Or.inl rfl)) (n21_a_hK_rayI hx u hs (Or.inr rfl))
  have eF : ∀ m, -(I * z9_b x) * ∫ M, F m M =
      (-1) ^ m * n21_a_LG x (u + c m) (s / 4) := fun m ↦ by
    rw [← (n21_a_lineM hx (u + c m) hν).2]
    simp only [hF]; rw [integral_const_mul]; ring
  have hS' := hS.mul_left (-(I * z9_b x))
  simp only [eF] at hS'
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      (hFs.mul_left ‖I * z9_b x‖)
    have e : ‖n21_a_LG x (u + c m) (s / 4)‖ = ‖-(I * z9_b x) * ∫ M, F m M‖ := by
      rw [eF]; simp
    rw [e, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  · rw [n21_a_LK, ← eK, ← hS'.tsum_eq]

/-- The line `ν = −¼`: `1/(1 + w) = Σ_m (−1)^m w^m`. -/
lemma n21_a_LK_down (hx : 0 < x.im) (u : ℂ) :
    Summable (fun m : ℕ ↦ ‖n21_a_LG x (u + m / z9_b x) (-1 / 4)‖) ∧
      n21_a_LK x u (-1 / 4) =
        ∑' m : ℕ, (-1) ^ m * n21_a_LG x (u + m / z9_b x) (-1 / 4) := by
  have hlam := z9_lam_pos hx
  have hw : ∀ M : ℝ, ‖n21_w x (z9_pt x M (-1 / 4))‖ = Real.exp (-(z9_lam x / 4)) := fun M ↦ by
    rw [n21_a_norm_w hx]; congr 1; ring
  have hρ : Real.exp (-(z9_lam x / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he : ∀ (m : ℕ) (y : ℂ), cexp (2 * π * (m / z9_b x) * y) = n21_w x y ^ m := fun m y ↦ by
    rw [n21_w, ← Complex.exp_nat_mul]; congr 1; ring
  refine n21_a_LK_series hx u (s := -1) (Or.inr rfl) (fun m ↦ m / z9_b x) (A := 1)
    (Real.exp_pos _).le hρ (fun M ↦ ?_) (fun m M ↦ ?_)
  · simp only [he]
    have h := hasSum_geometric_of_norm_lt_one (ξ := -n21_w x (z9_pt x M (-1 / 4)))
      (by rw [norm_neg, hw]; exact hρ)
    rw [sub_neg_eq_add] at h
    have e : (fun m : ℕ ↦ (-1 : ℂ) ^ m * n21_w x (z9_pt x M (-1 / 4)) ^ m) =
        fun m ↦ (-n21_w x (z9_pt x M (-1 / 4))) ^ m := funext fun m ↦ (neg_pow _ _).symm
    rw [e]; exact h
  · simp only [he]
    rw [norm_pow, hw, one_mul]

/-- The line `ν = ¼`: `1/(1 + w) = Σ_m (−1)^m w^{−(m+1)}`. -/
lemma n21_a_LK_up (hx : 0 < x.im) (u : ℂ) :
    Summable (fun m : ℕ ↦ ‖n21_a_LG x (u - (m + 1) / z9_b x) (1 / 4)‖) ∧
      n21_a_LK x u (1 / 4) =
        ∑' m : ℕ, (-1) ^ m * n21_a_LG x (u - (m + 1) / z9_b x) (1 / 4) := by
  have hlam := z9_lam_pos hx
  have hw : ∀ M : ℝ, ‖(n21_w x (z9_pt x M (1 / 4)))⁻¹‖ = Real.exp (-(z9_lam x / 4)) :=
    fun M ↦ by
      rw [norm_inv, n21_a_norm_w hx, ← Real.exp_neg]; congr 1; ring
  have hρ : Real.exp (-(z9_lam x / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have he : ∀ (m : ℕ) (y : ℂ), cexp (2 * π * (-((m + 1) / z9_b x)) * y) =
      (n21_w x y)⁻¹ ^ (m + 1) := fun m y ↦ by
    rw [n21_w, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have geo : ∀ w : ℂ, w ≠ 0 → ‖w⁻¹‖ < 1 →
      HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * w⁻¹ ^ (m + 1)) (1 + w)⁻¹ := fun w hw0 hw1 ↦ by
    have h := (hasSum_geometric_of_norm_lt_one (ξ := -w⁻¹) (by rwa [norm_neg])).mul_left w⁻¹
    have e : (fun m : ℕ ↦ (-1 : ℂ) ^ m * w⁻¹ ^ (m + 1)) = fun m ↦ w⁻¹ * (-w⁻¹) ^ m :=
      funext fun m ↦ by rw [neg_pow w⁻¹]; ring
    have e2 : (1 + w)⁻¹ = w⁻¹ * (1 - -w⁻¹)⁻¹ := by
      rw [sub_neg_eq_add, ← mul_inv, mul_add, mul_one, mul_inv_cancel₀ hw0, add_comm]
    rw [e, e2]; exact h
  have hA : ∀ M : ℝ, HasSum (fun m : ℕ ↦ (-1) ^ m *
      cexp (2 * π * (-((m + 1) / z9_b x)) * z9_pt x M (1 / 4)))
      (1 + n21_w x (z9_pt x M (1 / 4)))⁻¹ := fun M ↦ by
    simp only [he]
    exact geo _ (n21_a_w_ne_zero _ _) (by rw [hw]; exact hρ)
  have hB : ∀ (m : ℕ) (M : ℝ), ‖cexp (2 * π * (-((m + 1) / z9_b x)) * z9_pt x M (1 / 4))‖ ≤
      Real.exp (-(z9_lam x / 4)) * Real.exp (-(z9_lam x / 4)) ^ m := fun m M ↦ by
    rw [he, norm_pow, hw, pow_succ']
  have key := n21_a_LK_series hx u (s := 1) (Or.inl rfl) (fun m ↦ -((m + 1) / z9_b x))
    (Real.exp_pos _).le hρ hA hB
  simpa only [← sub_eq_add_neg] using key

/-! ### Theorem A -/

/-- **Theorem A, lower half-plane version** (v12 §3): closing the contour of `J(u)` around
the zeros `y = −ib(j + ½)`, `j ≥ 0`, of `1 + e^{2πy/b}`,
`J(u) = ib·q^{1/8}e^{−πiub}·(p; p²)_∞/(2(−q; q)_∞)·F^c(q, e^{−2πiub}) + Σ_{m ≥ 0} (−1)^m
I(u + m/b)`, and the series converges absolutely. -/
theorem n21_thmA_down (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    Summable (fun m : ℕ ↦ ‖n21_I x δ (u + m / z9_b x)‖) ∧
    n21_J x δ u = I * z9_b x * qOf (x / 8) * cexp (-(π * I * u * z9_b x)) *
        ((n21_p x; n21_p x ^ 2)_∞ / (2 * (-qOf x; qOf x)_∞)) *
        n21_Fc (qOf x) (cexp (-(2 * π * I * u * z9_b x))) +
      ∑' m : ℕ, (-1) ^ m * n21_I x δ (u + m / z9_b x) := by
  have hI : ∀ u' : ℂ, n21_I x δ u' = n21_a_LG x u' (-1 / 4) := fun u' ↦ by
    rw [n21_a_I_eq hx hδ hδ', ← n21_a_LG_eq_zero hx u' (ν := -1 / 4) (by norm_num)]
  obtain ⟨h1, h2⟩ := n21_a_LK_down hx u
  simp only [hI]
  refine ⟨h1, ?_⟩
  have hq : ‖qOf x‖ < 1 := z9_norm_Q_lt_one hx
  have hg := n21_a_g_pole_down hx u
  have hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (-(k + 1 / 2)) 0) := by
    simp only [hg]
    exact (n21_a_summable_Fc hq _).mul_left _
  rw [n21_a_J_down hx hδ hδ' u hsum, h2]
  simp only [hg]
  rw [tsum_mul_left, n21_Fc]
  ring

/-- **Theorem A, upper half-plane version** (v12 §3): closing the contour of `J(u)` around
the zeros `y = ib(n + ½)`, `n ≥ 0`, of `1 + e^{2πy/b}`,
`J(u) = −ib·q^{1/8}e^{πiub}·(p; p²)_∞/(−q; q)_∞·F(q, e^{2πiub}) − Σ_{m ≥ 0} (−1)^{m+1}
I(u − (m+1)/b)`, and the series converges absolutely. -/
theorem n21_thmA_up (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    Summable (fun m : ℕ ↦ ‖n21_I x δ (u - (m + 1) / z9_b x)‖) ∧
    n21_J x δ u = -(I * z9_b x * qOf (x / 8) * cexp (π * I * u * z9_b x) *
        ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞) *
        n21_F (qOf x) (cexp (2 * π * I * u * z9_b x))) -
      ∑' m : ℕ, (-1) ^ (m + 1) * n21_I x δ (u - (m + 1) / z9_b x) := by
  have hI : ∀ u' : ℂ, n21_I x δ u' = n21_a_LG x u' (1 / 4) := fun u' ↦ by
    rw [n21_a_I_eq hx hδ hδ', ← n21_a_LG_eq_zero hx u' (ν := 1 / 4) (by norm_num)]
  obtain ⟨h1, h2⟩ := n21_a_LK_up hx u
  simp only [hI]
  refine ⟨h1, ?_⟩
  have hq : ‖qOf x‖ < 1 := z9_norm_Q_lt_one hx
  have hg := n21_a_g_pole_up hx u
  have hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (k + 1 / 2) 0) := by
    simp only [hg]
    exact (n21_a_summable_F hq _).mul_left _
  have hneg : ∀ m : ℕ, (-1 : ℂ) ^ (m + 1) * n21_a_LG x (u - (m + 1) / z9_b x) (1 / 4) =
      -((-1) ^ m * n21_a_LG x (u - (m + 1) / z9_b x) (1 / 4)) := fun m ↦ by ring
  rw [n21_a_J_up hx hδ hδ' u hsum, h2]
  simp only [hg, hneg]
  rw [tsum_mul_left, tsum_neg, n21_F]
  ring

end MockTheta.N21
