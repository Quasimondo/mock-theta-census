module

public import MockTheta.N37AKer
import Mathlib.Tactic

/-!
# v12 Theorem A with a twisted kernel: the upper half-plane version

Notation of `MockTheta.N21AThm`, `MockTheta.N37AKer`. `W = e^{2πiθ}`, `−½ < θ < ½`.

* `n37_pgram`, `n37_strip`: the residue theorem for `G_u/(1 + w/W)` on the parallelograms
  in `M ≥ 0`, `|ν| ≤ ¼`, and the limit; the poles are `y = ib(θ + k + ½)`, `k ≥ 0`, with
  residue `−(b/2π)·g_u(y)` as for `W = 1`.
* `n37_LK_up`: on `ν = ¼`, `1/(1 + w/W) = Σ_m (−1)^m W^{m+1} w^{−(m+1)}`.
* `n37_thmA_up_W`: `J_W(u) = −ib·Σ_k g_u(ib(θ + k + ½)) + Σ_m (−1)^m W^{m+1} I(u − (m+1)/b)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 QSeries.Modular

variable {x : ℂ} {δ θ : ℝ}

/-! ### The residue theorem on the parallelograms -/

/-- The denominator of `G_u/(1 + w/W)` on `ν > −½`: `K₀·D(−y)·(1 + w/W)`. -/
def n37_den (x : ℂ) (θ : ℝ) (y : ℂ) : ℂ :=
  z9_K0 x * z9_D x (-y) * (1 + n21_w x (y - z9_pt x θ 0))

lemma n37_hK_eq (x u : ℂ) (θ : ℝ) {y : ℂ} (hy : -(1 / 2) < z9_cN x y) :
    n37_hK x θ u y = n21_a_num x u y / n37_den x θ y := by
  rw [n37_hK, n21_a_G_eq_gh x u hy, n21_a_gh, n21_a_num, n37_den, div_div]

lemma n37_differentiable_den (hx : 0 < x.im) (θ : ℝ) : Differentiable ℂ (n37_den x θ) := by
  have e : n37_den x θ = fun y ↦
      z9_K0 x * z9_D x (-y) * (1 + cexp (2 * π * (y - z9_pt x θ 0) / z9_b x)) := rfl
  rw [e]
  exact ((differentiable_const _).mul ((z9_differentiable_D hx).comp differentiable_neg)).mul
    ((differentiable_const 1).add (Differentiable.cexp (by fun_prop)))

/-- The derivative of the denominator at a zero of `1 + w/W`. -/
lemma n37_deriv_den (hx : 0 < x.im) {y : ℂ} (hw : n21_w x (y - z9_pt x θ 0) = -1) :
    deriv (n37_den x θ) y = -(2 * π / z9_b x) * (z9_K0 x * z9_D x (-y)) := by
  have hA : HasDerivAt (fun y ↦ z9_K0 x * z9_D x (-y))
      (deriv (fun y ↦ z9_K0 x * z9_D x (-y)) y) y :=
    (((differentiable_const (z9_K0 x)).mul
      ((z9_differentiable_D hx).comp differentiable_neg)) y).hasDerivAt
  have hW : HasDerivAt (fun y ↦ 1 + n21_w x (y - z9_pt x θ 0))
      (n21_w x (y - z9_pt x θ 0) * (2 * π * 1 / z9_b x)) y :=
    (((((hasDerivAt_id' y).sub_const (z9_pt x θ 0)).const_mul (2 * π : ℂ)).div_const
      (z9_b x)).cexp).const_add 1
  have h : HasDerivAt (n37_den x θ) _ y := hA.mul hW
  rw [h.deriv]
  simp only [hw]
  ring

/-- `w/W = −1` at `y = ib(θ + k + ½)`. -/
lemma n37_w_pole (hx : 0 < x.im) (k : ℕ) :
    n21_w x (z9_pt x (θ + (k + 1 / 2)) 0 - z9_pt x θ 0) = -1 := by
  rw [n37_pt_sub]
  have e : θ + ((k : ℝ) + 1 / 2) - θ = ((k : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
  rw [e]; exact n21_a_w_half hx k

lemma n37_pgram_pt (x : ℂ) (a c : ℝ) :
    z9_pt x 0 (-1 / 4) + a * z9_pt x 0 1 + c * z9_pt x 1 0 = z9_pt x c (-1 / 4 + a) := by
  simp only [z9_pt]; push_cast; ring

/-- **The residue theorem for `G_u/(1 + w/W)`** on the parallelogram with corners `−i/(4b)`,
`i/(4b)`, `i/(4b) + ibK`, `−i/(4b) + ibK`: the poles are `y = ib(θ + k + ½)`, `0 ≤ k < K`,
with residue `−(b/2π)·g_u(y)`. -/
lemma n37_pgram (hx : 0 < x.im) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ) (K : ℕ) :
    pgramInt (n37_hK x θ u) (z9_pt x 0 (-1 / 4)) (z9_pt x 0 1) (z9_pt x 1 0) (1 / 2) K =
      -(I * z9_b x) * ∑ k ∈ Finset.range K, n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0) := by
  have hb := z9_b_ne_zero hx
  have hK0 := n21_a_K0_ne_zero hx
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsN : ∀ a : ℝ, a ∈ Icc (0 : ℝ) (1 / 2) → -(1 / 2) < -1 / 4 + a := by
    intro a ha; linarith [ha.1]
  have hcg := n21_a_pgramInt_congr (f := n37_hK x θ u)
    (g := fun y ↦ n21_a_num x u y / n37_den x θ y) (y₀ := z9_pt x 0 (-1 / 4))
    (e₁ := z9_pt x 0 1) (e₂ := z9_pt x 1 0) (S := 1 / 2) (T := K) (by norm_num) hK
    fun a ha c hc ↦ by
      rw [n37_pgram_pt]
      exact n37_hK_eq x u θ (by rw [z9_cN_pt hx]; exact hsN a ha)
  set f : ℕ → ℝ × ℝ := fun k ↦ (1 / 4, θ + ((k : ℝ) + 1 / 2)) with hf
  have hinj : Set.InjOn f ↑(Finset.range K) := by
    intro a _ c _ h
    simp only [hf, Prod.mk.injEq, add_left_inj, add_right_inj, Nat.cast_inj, true_and] at h
    exact h
  have hpt : ∀ k : ℕ, z9_pt x 0 (-1 / 4) + ((1 / 4 : ℝ) : ℂ) * z9_pt x 0 1 +
      ((θ + ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * z9_pt x 1 0 = z9_pt x (θ + (k + 1 / 2)) 0 :=
    fun k ↦ by rw [n37_pgram_pt]; norm_num
  have hD : ∀ k : ℕ, z9_D x (-z9_pt x (θ + (k + 1 / 2)) 0) ≠ 0 := fun k ↦
    n21_a_D_neg_ne_zero hx (by rw [z9_cN_pt hx]; norm_num)
  have hder : ∀ k : ℕ, deriv (n37_den x θ) (z9_pt x (θ + (k + 1 / 2)) 0) =
      -(2 * π / z9_b x) * (z9_K0 x * z9_D x (-z9_pt x (θ + (k + 1 / 2)) 0)) := fun k ↦
    n37_deriv_den hx (n37_w_pole hx k)
  have he : 0 < (z9_pt x 1 0 / z9_pt x 0 1).im := by
    have e : z9_pt x 1 0 / z9_pt x 0 1 = x := by
      have h2 := z9_b_sq hx
      simp only [z9_pt, ofReal_zero, ofReal_one, zero_mul, zero_div, add_zero, zero_add,
        one_mul]
      field_simp
      exact h2
    rw [e]; exact hx
  have hZ : ∀ z ∈ (Finset.range K).image f,
      0 < z.1 ∧ z.1 < 1 / 2 ∧ 0 < z.2 ∧ z.2 < (K : ℝ) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hf]
    exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
  have hZ0 : ∀ z ∈ (Finset.range K).image f, n37_den x θ
      (z9_pt x 0 (-1 / 4) + z.1 * z9_pt x 0 1 + z.2 * z9_pt x 1 0) = 0 := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hf]
    rw [hpt, n37_den, n37_w_pole hx k]; ring
  have hZ' : ∀ z ∈ (Finset.range K).image f, deriv (n37_den x θ)
      (z9_pt x 0 (-1 / 4) + z.1 * z9_pt x 0 1 + z.2 * z9_pt x 1 0) ≠ 0 := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hf]
    rw [hpt, hder]
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero two_ne_zero hpi) hb))
      (mul_ne_zero hK0 (hD k))
  have hzero : ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ c ∈ Icc (0 : ℝ) K, n37_den x θ
      (z9_pt x 0 (-1 / 4) + a * z9_pt x 0 1 + c * z9_pt x 1 0) = 0 →
      (a, c) ∈ (Finset.range K).image f := by
    intro a ha c hc h0
    rw [n37_pgram_pt] at h0
    have hDn : z9_D x (-z9_pt x c (-1 / 4 + a)) ≠ 0 :=
      n21_a_D_neg_ne_zero hx (by rw [z9_cN_pt hx]; exact hsN a ha)
    have hw : 1 + n21_w x (z9_pt x c (-1 / 4 + a) - z9_pt x θ 0) = 0 := by
      rw [n37_den] at h0
      exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hK0 hDn)
    rw [n37_pt_sub] at hw
    obtain ⟨hN, j, hj⟩ := n21_a_one_add_w_eq_zero hx hw
    have ha' : a = 1 / 4 := by linarith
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
    exact ⟨ha'.symm, by linarith⟩
  rw [hcg, pgramInt_div_eq_sum_residues he (by norm_num) hK (n21_a_differentiable_num hx u)
    (n37_differentiable_den hx θ) ((Finset.range K).image f) hZ hZ0 hZ' hzero,
    Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hf]
  rw [hpt, hder, ← n21_a_gh_eq_g hx u (n21_a_N_ne_zero_strip hx (by norm_num) (by norm_num))
    (hD k), n21_a_gh, n21_a_num]
  have hDk := hD k
  generalize z9_pt x (θ + (k + 1 / 2)) 0 = y at hDk ⊢
  generalize z9_D x (-y) = d at hDk ⊢
  field_simp

/-! ### The limit `K → ∞` -/

/-- `|1 + w/W| ≥ c > 0` on the lines `M ∈ ℤ`. -/
lemma n37_one_add_w_int (hx : 0 < x.im) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) :
    ∃ c > 0, ∀ (k : ℤ) (N : ℝ), c ≤ ‖1 + n21_w x (z9_pt x k N - z9_pt x θ 0)‖ := by
  obtain ⟨c, hc, h⟩ := z9_exists_lower hx (α := 1 / 2 - θ) (by linarith) (by linarith)
  refine ⟨c, hc, fun k N ↦ ?_⟩
  have e : 1 + n21_w x (z9_pt x k N - z9_pt x θ 0) =
      1 - cexp (2 * π * I * ((1 / 2 - θ : ℝ) : ℂ) + 2 * π * I * N / x) := by
    rw [n37_pt_sub, n21_a_w_pt hx]
    have e1 : 2 * π * I * (((k - θ : ℝ) : ℂ) + N / x) =
        (2 * π * I * N / x - 2 * π * I * θ) + k * (2 * π * I) := by
      push_cast; ring
    have e2 : 2 * π * I * ((1 / 2 - θ : ℝ) : ℂ) + 2 * π * I * N / x =
        (2 * π * I * N / x - 2 * π * I * θ) + π * I := by push_cast; ring
    rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    ring
  rw [e]; exact h N

/-- The far side `M = sK` of the parallelogram does not contribute in the limit. -/
lemma n37_far (hx : 0 < x.im) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    Tendsto (fun K : ℕ ↦ segInt (n37_hK x θ u) (z9_pt x (K * s) (-s / 4))
      (z9_pt x (K * s) (s / 4))) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, C, hC, hG⟩ := n21_a_G_quarter hx u hs
  obtain ⟨c, hc, hw⟩ := n37_one_add_w_int hx hθ1 hθ2
  have hn := normSq_pos.2 (z9_ne_zero hx)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : s ^ 2 = 1 := by rw [pow_two]; exact hss
  have key : Tendsto (fun R : ℝ ↦ segInt (n37_hK x θ u) (z9_pt x (⌊R⌋₊ * s) (-s / 4))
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
        have e : s * (s * R + s * (⌊R⌋₊ - R)) = ⌊R⌋₊ := by
          linear_combination (⌊R⌋₊ : ℝ) * hss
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
          (0 * R + (-s / 4 + t * (s / 2))) - z9_pt x θ 0)‖ := by rw [hk]; exact hw k _
      refine ⟨s, 0, s * (⌊R⌋₊ - R), -s / 4 + t * (s / 2), hsa.le, by norm_num, ?_, ?_,
        le_of_eq (by rw [h2]; ring), ?_, n37_hK_Bd hc (hG _ _ h1 h3) hw'⟩
      · rw [abs_mul, hsa, one_mul, abs_le]; constructor <;> linarith
      · have e : -s / 4 + t * (s / 2) = s * (t / 2 - 1 / 4) := by ring
        rw [e, abs_mul, hsa, one_mul, abs_le]; constructor <;> linarith [ht.1, ht.2]
      · simp only [z9_pt]; push_cast; ring
  have := key.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine this.congr fun K ↦ ?_
  simp only [Function.comp, Nat.floor_natCast]

/-- **The contour around the half-strip** `M ≥ 0`, `|ν| ≤ ¼`: the residues at the poles
`ib(θ + k + ½)` sum up to the series of the values of `g_u`. -/
lemma n37_strip (hx : 0 < x.im) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ)
    (hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0)) :
    segInt (n37_hK x θ u) (z9_pt x 0 (-1 / 4)) (z9_pt x 0 (1 / 4)) +
        n21_a_ray (n37_hK x θ u) (z9_pt x 0 (1 / 4)) (z9_pt x 1 0) -
        n21_a_ray (n37_hK x θ u) (z9_pt x 0 (-1 / 4)) (z9_pt x 1 0) =
      -(I * z9_b x) * ∑' k : ℕ, n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0) := by
  have i1 : n21_a_rayI (n37_hK x θ u) (z9_pt x 0 (1 / 4)) (z9_pt x 1 0) :=
    n37_hK_rayI hx u (s := 1) (Or.inl rfl) (Or.inl rfl)
  have i2 : n21_a_rayI (n37_hK x θ u) (z9_pt x 0 (-1 / 4)) (z9_pt x 1 0) :=
    n37_hK_rayI hx u (s := -1) (Or.inr rfl) (Or.inl rfl)
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 i1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have t2 := intervalIntegral_tendsto_integral_Ioi 0 i2 (tendsto_natCast_atTop_atTop (R := ℝ))
  have t3 := n37_far hx hθ1 hθ2 u (s := 1) (Or.inl rfl)
  simp only [mul_one] at t3
  have t4 := ((tendsto_const_nhds (x := segInt (n37_hK x θ u) (z9_pt x 0 (-1 / 4))
    (z9_pt x 0 (1 / 4))) (f := (atTop : Filter ℕ))).add t1).sub (t2.add t3)
  rw [add_zero] at t4
  have t5 : Tendsto (fun K : ℕ ↦ pgramInt (n37_hK x θ u) (z9_pt x 0 (-1 / 4)) (z9_pt x 0 1)
      (z9_pt x 1 0) (1 / 2) K) atTop
      (𝓝 (-(I * z9_b x) * ∑' k : ℕ, n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0))) := by
    simp only [n37_pgram hx hθ1 hθ2 u]
    exact (hsum.hasSum.tendsto_sum_nat).const_mul _
  refine tendsto_nhds_unique (t4.congr fun K ↦ ?_) t5
  have p1 : z9_pt x 0 (-1 / 4) + ((1 / 2 : ℝ) : ℂ) * z9_pt x 0 1 = z9_pt x 0 (1 / 4) := by
    simp only [z9_pt]; push_cast; ring
  have p2 : z9_pt x 0 (-1 / 4) + ((K : ℝ) : ℂ) * z9_pt x 1 0 = z9_pt x K (-1 / 4) := by
    simp only [z9_pt]; push_cast; ring
  have p3 : z9_pt x 0 (1 / 4) + ((K : ℝ) : ℂ) * z9_pt x 1 0 = z9_pt x K (1 / 4) := by
    simp only [z9_pt]; push_cast; ring
  rw [pgramInt, p1, segInt_add_mul, segInt_add_mul, p2, p3]

/-- The twisted kernel integral by the residues in the half-strip `M ≥ 0`. -/
lemma n37_J_up (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ)
    (hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0)) :
    n37_JW x θ δ u = n37_LK x θ u (1 / 4) -
      I * z9_b x * ∑' k : ℕ, n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0) := by
  have eJ := n37_J_Z hx hδ hδ' hθ1 hθ2 u
  have e := n37_strip hx hθ1 hθ2 u hsum
  have sg := n37_hK_seg hx hθ1 hθ2 u (-1 / 4) (1 / 4)
  rw [eJ, n37_LK]
  linear_combination e - sg

/-! ### The kernel as a geometric series on the line `ν = ¼` -/

/-- On the line `ν = s/4` (`s = ±1`): if `1/(1 + w/W) = Σ_m (−1)^m d_m e^{2πc_m y}` with
`|d_m| ≤ 1`, `|e^{2πc_m y}| ≤ Aρ^m`, `ρ < 1`, then the line integral of `G_u/(1 + w/W)` is
`Σ_m (−1)^m d_m ∫ G_{u + c_m}`. -/
lemma n37_LK_series (hx : 0 < x.im) (u : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (c d : ℕ → ℂ)
    {A ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hd : ∀ m, ‖d m‖ ≤ 1)
    (hsum : ∀ M : ℝ, HasSum
      (fun m : ℕ ↦ (-1) ^ m * d m * cexp (2 * π * c m * z9_pt x M (s / 4)))
      (1 + n21_w x (z9_pt x M (s / 4) - z9_pt x θ 0))⁻¹)
    (hbd : ∀ (m : ℕ) (M : ℝ), ‖cexp (2 * π * c m * z9_pt x M (s / 4))‖ ≤ A * ρ ^ m) :
    n37_LK x θ u (s / 4) = ∑' m : ℕ, (-1) ^ m * d m * n21_a_LG x (u + c m) (s / 4) := by
  have hν : -(1 / 2) < s / 4 := by rcases hs with rfl | rfl <;> norm_num
  set F : ℕ → ℝ → ℂ := fun m M ↦
    (-1) ^ m * d m * n21_a_G x (u + c m) (z9_pt x M (s / 4)) with hF
  have hFi : ∀ m, Integrable (F m) := fun m ↦ (n21_a_lineM hx (u + c m) hν).1.const_mul _
  have hG0 := (n21_a_lineM hx u hν).1
  have hFn : ∀ m M, ‖F m M‖ ≤ ‖n21_a_G x u (z9_pt x M (s / 4))‖ * (A * ρ ^ m) := fun m M ↦ by
    simp only [hF]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, n21_a_G_shift,
      norm_mul]
    have h1 := hbd m M
    have h2 := hd m
    have h3 := norm_nonneg (n21_a_G x u (z9_pt x M (s / 4)))
    have h4 := norm_nonneg (cexp (2 * π * c m * z9_pt x M (s / 4)))
    have h5 := norm_nonneg (d m)
    calc ‖d m‖ * (‖n21_a_G x u (z9_pt x M (s / 4))‖ * ‖cexp (2 * π * c m * z9_pt x M (s / 4))‖)
        ≤ 1 * (‖n21_a_G x u (z9_pt x M (s / 4))‖ * ‖cexp (2 * π * c m * z9_pt x M (s / 4))‖) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg h3 h4)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h1 h3
  have hFs : Summable fun m ↦ ∫ M, ‖F m M‖ := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun M ↦ norm_nonneg _)
      (fun m ↦ ?_) (((summable_geometric_of_lt_one hρ0 hρ).mul_left A).mul_left
        (∫ M, ‖n21_a_G x u (z9_pt x M (s / 4))‖))
    rw [← integral_mul_const]
    exact integral_mono (hFi m).norm (hG0.norm.mul_const _) (hFn m)
  have hS := hasSum_integral_of_summable_integral_norm hFi hFs
  have hpt : ∀ M : ℝ, ∑' m, F m M = n37_hK x θ u (z9_pt x M (s / 4)) := fun M ↦ by
    have h := (hsum M).mul_left (n21_a_G x u (z9_pt x M (s / 4)))
    rw [n37_hK, div_eq_mul_inv, ← h.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [hF]; rw [n21_a_G_shift]; ring
  simp only [hpt] at hS
  obtain ⟨-, eK⟩ := n21_a_lineM_of_rays hx (f := n37_hK x θ u) (ν := s / 4)
    (n37_hK_rayI hx u hs (Or.inl rfl)) (n37_hK_rayI hx u hs (Or.inr rfl))
  have eF : ∀ m, -(I * z9_b x) * ∫ M, F m M =
      (-1) ^ m * d m * n21_a_LG x (u + c m) (s / 4) := fun m ↦ by
    rw [← (n21_a_lineM hx (u + c m) hν).2]
    simp only [hF]; rw [integral_const_mul]; ring
  have hS' := hS.mul_left (-(I * z9_b x))
  simp only [eF] at hS'
  rw [n37_LK, ← eK, ← hS'.tsum_eq]

/-- The line `ν = ¼`: `1/(1 + w/W) = Σ_m (−1)^m W^{m+1} w^{−(m+1)}`. -/
lemma n37_LK_up (hx : 0 < x.im) (u : ℂ) :
    n37_LK x θ u (1 / 4) = ∑' m : ℕ, (-1) ^ m * cexp (2 * π * I * θ) ^ (m + 1) *
      n21_a_LG x (u - (m + 1) / z9_b x) (1 / 4) := by
  have hlam := z9_lam_pos hx
  have hW : ‖cexp (2 * π * I * θ)‖ = 1 := by rw [norm_exp]; simp
  have hW0 : cexp (2 * π * I * θ) ≠ 0 := exp_ne_zero _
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
  have hA : ∀ M : ℝ, HasSum (fun m : ℕ ↦ (-1) ^ m * cexp (2 * π * I * θ) ^ (m + 1) *
      cexp (2 * π * (-((m + 1) / z9_b x)) * z9_pt x M (1 / 4)))
      (1 + n21_w x (z9_pt x M (1 / 4) - z9_pt x θ 0))⁻¹ := fun M ↦ by
    rw [← n37_w_div hx]
    simp only [he]
    set w := n21_w x (z9_pt x M (1 / 4)) with hwdef
    set W := cexp (2 * π * I * θ)
    have hw0 : w ≠ 0 := n21_a_w_ne_zero _ _
    have e : ∀ m : ℕ, (-1 : ℂ) ^ m * W ^ (m + 1) * w⁻¹ ^ (m + 1) =
        (-1) ^ m * (w / W)⁻¹ ^ (m + 1) := fun m ↦ by
      rw [inv_div, div_eq_mul_inv W, mul_pow]; ring
    simp only [e]
    refine geo _ (div_ne_zero hw0 hW0) ?_
    rw [inv_div, norm_div, hW, one_div, ← norm_inv, hwdef, hw]; exact hρ
  have hB : ∀ (m : ℕ) (M : ℝ), ‖cexp (2 * π * (-((m + 1) / z9_b x)) * z9_pt x M (1 / 4))‖ ≤
      Real.exp (-(z9_lam x / 4)) * Real.exp (-(z9_lam x / 4)) ^ m := fun m M ↦ by
    rw [he, norm_pow, hw, pow_succ']
  have key := n37_LK_series hx u (θ := θ) (s := 1) (Or.inl rfl) (fun m ↦ -((m + 1) / z9_b x))
    (fun m ↦ cexp (2 * π * I * θ) ^ (m + 1)) (Real.exp_pos _).le hρ
    (fun m ↦ by rw [norm_pow, hW, one_pow]) hA hB
  simpa only [← sub_eq_add_neg] using key

/-! ### Theorem A with the twisted kernel -/

/-- **Theorem A, upper half-plane version, with the kernel `1/(1 + e^{2πy/b}/W)`**,
`W = e^{2πiθ}`, `−½ < θ < ½`: closing the contour around the poles `y = ib(θ + k + ½)`,
`k ≥ 0`, `J_W(u) = −ib·Σ_k g_u(ib(θ + k + ½)) + Σ_{m ≥ 0} (−1)^m W^{m+1} I(u − (m+1)/b)`,
and the series of the `|I(u − (m+1)/b)|` converges. -/
theorem n37_thmA_up_W {x : ℂ} {δ θ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ)
    (hsum : Summable fun k : ℕ ↦ n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0)) :
    Summable (fun m : ℕ ↦ ‖n21_I x δ (u - (m + 1) / z9_b x)‖) ∧
    n37_JW x θ δ u = -(I * z9_b x) * ∑' k : ℕ, n21_g x u (z9_pt x (θ + (k + 1 / 2)) 0) +
      ∑' m : ℕ, (-1) ^ m * cexp (2 * π * I * θ) ^ (m + 1) *
        n21_I x δ (u - (m + 1) / z9_b x) := by
  have hI : ∀ u' : ℂ, n21_I x δ u' = n21_a_LG x u' (1 / 4) := fun u' ↦ by
    rw [n21_a_I_eq hx hδ hδ', ← n21_a_LG_eq_zero hx u' (ν := 1 / 4) (by norm_num)]
  refine ⟨(n21_thmA_up hx hδ hδ' u).1, ?_⟩
  rw [n37_J_up hx hδ hδ' hθ1 hθ2 u hsum, n37_LK_up hx u]
  simp only [hI]
  ring

end MockTheta.N37
