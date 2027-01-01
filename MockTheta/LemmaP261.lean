module

public import MockTheta.LemmaP256
import Mathlib.Tactic

/-!
# v216: Lemma P261, the characters at the roots of unity of the orders 3 and 6

`ω = e^{2πi/3}` (`om`), `ζ = e^{iπ/3} = −ω²`. `ω^{m(m+1)/2}` is a combination of the three
characters `ω^{km}`, and `ζ^{m(m+1)/2}` of the six characters `(±i·ω^k)^m`; so `𝒪(ω·e^{−τ})` is a
combination of three functions `G^{ω²}_c` and `𝒪(ζ·e^{−τ})` of six functions `G^ω_c`
(`V215.oeF_split`). The integral of `G^ξ_c` and the conjugation are those of `V215`, for any root
of unity `ξ`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.V216

open V189 V215

/-- `ω = e^{2πi/3}`. -/
def om : ℂ := cexp (2 * π * I / 3)

lemma om_eq : om = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [om, show 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

lemma om_sq_add : om ^ 2 + om + 1 = 0 := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [om_eq]
  push_cast
  linear_combination ((√3 : ℂ) ^ 2 / 4) * I_sq - (1 / 4 : ℂ) * hs

lemma om_cube : om ^ 3 = 1 := by linear_combination (om - 1) * om_sq_add

lemma norm_om : ‖om‖ = 1 := by
  rw [om, Complex.norm_exp]; simp

/-- `e^{iπ/3} = −ω²`. -/
lemma zeta6_eq : cexp (π * I / 3) = -om ^ 2 := by
  rw [om, ← Complex.exp_nat_mul, ← mul_neg_one, ← exp_pi_mul_I, ← Complex.exp_add,
    show ((2 : ℕ) : ℂ) * (2 * π * I / 3) + π * I = π * I / 3 + (1 : ℤ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The characters for `ω^{m(m+1)/2}`, for any `ω` with `ω² + ω + 1 = 0`. -/
lemma char3 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    ω ^ (m * (m + 1) / 2) =
      (2 + ω) / 3 + (2 + ω) / 3 * ω ^ m + (1 + 2 * ω ^ 2) / 3 * (ω ^ 2) ^ m := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h6 : ω ^ (2 * 3) = 1 := by rw [pow_mul', hω3, one_pow]
  have h6' : (ω ^ 2) ^ (2 * 3) = 1 := by
    rw [← pow_mul, show 2 * (2 * 3) = 3 * 4 by norm_num, pow_mul, hω3, one_pow]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 6 ∧ m = 2 * 3 * j + r :=
    ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), by have := Nat.div_add_mod m 6; omega⟩
  rw [pow_tri_red hω3, pow_red h6, pow_red h6']
  interval_cases r
  · linear_combination (-2/3) * hω
  · linear_combination (-2*ω/3) * hω3 + (-2/3) * hω
  · linear_combination (-2*ω^3/3 - ω/3) * hω3 + (-2/3) * hω
  · linear_combination (-2*ω^5/3 + 2*ω^3/3 - 2*ω^2/3 - ω/3) * hω3 + (-2/3) * hω
  · linear_combination (ω^7/3 - ω^5/3 + ω^4/3 - 2*ω^2/3 - ω/3) * hω3 + (-2/3) * hω
  · linear_combination (ω^12 + ω^9/3 - ω^7/3 + ω^6/3 - ω^4/3 - 2*ω^2/3 - ω/3) * hω3 + (-2/3) *
      hω

/-- The characters for `(ω²)^{m(m+1)/2} = ω^{m(m+1)}`, for any `ω` with `ω² + ω + 1 = 0`. -/
lemma char3' {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    (ω ^ 2) ^ (m * (m + 1) / 2) =
      (2 + ω ^ 2) / 3 + (1 + 2 * ω) / 3 * ω ^ m + (2 + ω ^ 2) / 3 * (ω ^ 2) ^ m := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h3 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, pow_mul', hω3, one_pow]
  have h6 : ω ^ (2 * 3) = 1 := by rw [pow_mul', hω3, one_pow]
  have h6' : (ω ^ 2) ^ (2 * 3) = 1 := by
    rw [← pow_mul, show 2 * (2 * 3) = 3 * 4 by norm_num, pow_mul, hω3, one_pow]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 6 ∧ m = 2 * 3 * j + r :=
    ⟨m / 6, m % 6, Nat.mod_lt _ (by norm_num), by have := Nat.div_add_mod m 6; omega⟩
  rw [pow_tri_red h3, pow_red h6, pow_red h6']
  interval_cases r
  · linear_combination (-2/3) * hω
  · linear_combination (-ω/3) * hω3 + (-2/3) * hω
  · linear_combination (2*ω^3/3 - 2*ω/3) * hω3 + (-2/3) * hω
  · linear_combination (ω^9 + ω^6 - ω^5/3 + ω^3/3 - ω^2/3 - 2*ω/3) * hω3 + (-2/3) * hω
  · linear_combination (ω^17 + ω^14 + ω^11 + ω^8 - ω^7/3 + ω^5/3 - ω^4/3 - ω^2/3 - 2*ω/3) *
      hω3 + (-2/3) * hω
  · linear_combination (ω^27 + ω^24 + ω^21 + ω^18 + ω^15 + ω^12 + 2*ω^9/3 - 2*ω^7/3 + 2*ω^6/3
      - 2*ω^4/3 - ω^2/3 - 2*ω/3) * hω3 + (-2/3) * hω

/-- The coefficients `a_k` at the order 3. -/
def a3 : Fin 3 → ℂ := ![(2 + om) / 3, (2 + om) / 3, (1 + 2 * om ^ 2) / 3]

/-- The coefficients `a′_k` at the order 6. -/
def a6 : Fin 3 → ℂ := ![(2 + om ^ 2) / 3, (1 + 2 * om) / 3, (2 + om ^ 2) / 3]

lemma norm_om_pow (k : ℕ) : ‖om ^ k‖ = 1 := by rw [norm_pow, norm_om, one_pow]

/-- **Lemma P261 (a)** (the order 3): `ω^{m(m+1)/2} = Σ_{k<3} a_k·ω^{km}` with
`a₀ = a₁ = (2 + ω)/3`, `a₂ = (1 + 2ω²)/3`; hence `𝒪(ω·e^{−τ}) = Σ_k a_k·G^{ω²}_{ω^k}(τ)` for
`Re τ > 0`.

[formalises: v216 Lemma P261 (a)]

Scope: `𝒪(q) = Σ_k q^{k(k+1)/2}/(q²; q²)_k` (`V215.oeF`),
`G^ξ_c(τ) = Σ_m c^m e^{−τm(m+1)/2}/(ξQ; ξQ)_m`, `Q = e^{−2τ}` (`V215.Gx`). -/
theorem lemmaP261_a :
    (∀ m : ℕ, om ^ (m * (m + 1) / 2) = ∑ k : Fin 3, a3 k * (om ^ (k : ℕ)) ^ m) ∧
    ∀ τ : ℂ, 0 < τ.re →
      oeF (om * cexp (-τ)) = ∑ k : Fin 3, a3 k * Gx (om ^ 2) (om ^ (k : ℕ)) τ := by
  have hch : ∀ m : ℕ, om ^ (m * (m + 1) / 2) = ∑ k : Fin 3, a3 k * (om ^ (k : ℕ)) ^ m := by
    intro m
    rw [char3 om_sq_add m, Fin.sum_univ_three]
    simp [a3]
  exact ⟨hch, fun τ hτ ↦ oeF_split norm_om hτ a3 _ (fun k ↦ (norm_om_pow k).le) hch⟩

/-- **Lemma P261 (b)** (the order 6): with `ζ = e^{iπ/3} = −ω²`,
`ζ^{m(m+1)/2} = Σ_{s=±i} ½(1 + s)·Σ_{k<3} a′_k·(s·ω^k)^m`, `a′₀ = a′₂ = (2 + ω²)/3`,
`a′₁ = (1 + 2ω)/3`; hence
`𝒪(ζ·e^{−τ}) = ½(1 − i)·Σ_k a′_k·G^ω_{−iω^k}(τ) + ½(1 + i)·Σ_k a′_k·G^ω_{iω^k}(τ)` for `Re τ > 0`.

[formalises: v216 Lemma P261 (b)]

Scope: as part (a); `ζ = −ω²` is `zeta6_eq`. -/
theorem lemmaP261_b :
    cexp (π * I / 3) = -om ^ 2 ∧
    (∀ m : ℕ, cexp (π * I / 3) ^ (m * (m + 1) / 2) =
      (1 + I) / 2 * ∑ k : Fin 3, a6 k * (I * om ^ (k : ℕ)) ^ m +
        (1 - I) / 2 * ∑ k : Fin 3, a6 k * (-I * om ^ (k : ℕ)) ^ m) ∧
    ∀ τ : ℂ, 0 < τ.re → oeF (cexp (π * I / 3) * cexp (-τ)) =
      (1 - I) / 2 * ∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) τ +
        (1 + I) / 2 * ∑ k : Fin 3, a6 k * Gx om (I * om ^ (k : ℕ)) τ := by
  have hch : ∀ m : ℕ, cexp (π * I / 3) ^ (m * (m + 1) / 2) =
      (1 + I) / 2 * ∑ k : Fin 3, a6 k * (I * om ^ (k : ℕ)) ^ m +
        (1 - I) / 2 * ∑ k : Fin 3, a6 k * (-I * om ^ (k : ℕ)) ^ m := by
    intro m
    rw [zeta6_eq, neg_pow, neg_one_pow_tri, char3' om_sq_add m, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [a6, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      mul_pow, one_pow]
    ring
  refine ⟨zeta6_eq, hch, fun τ hτ ↦ ?_⟩
  have hz : ‖cexp (π * I / 3)‖ = 1 := by rw [Complex.norm_exp]; simp
  have hz2 : cexp (π * I / 3) ^ 2 = om := by
    rw [zeta6_eq]; linear_combination om * om_cube
  set w : Fin 2 → ℂ := ![(1 + I) / 2, (1 - I) / 2]
  set sg : Fin 2 → ℂ := ![I, -I]
  have hc : ∀ p : Fin 2 × Fin 3, ‖sg p.1 * om ^ (p.2 : ℕ)‖ ≤ 1 := fun p ↦ by
    rw [norm_mul, norm_om_pow, mul_one]
    fin_cases p <;> simp [sg]
  have h := oeF_split hz hτ (fun p : Fin 2 × Fin 3 ↦ w p.1 * a6 p.2) _ hc (fun m ↦ by
    rw [hch m, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [w, sg, Matrix.cons_val, mul_sum, mul_assoc])
  rw [h, hz2, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [w, sg, Matrix.cons_val, mul_sum, mul_assoc]
  ring

/-- **Lemma P261 (c)**: for `Re τ > 0`, a root of unity `ξ` and `|c| = 1`,
`G^ξ_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; ξQ)_∞ du`, and with `ũ = u + iτ/2` the
integrand is `e^{τ/8}·e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; ξQ)_∞`.

[formalises: v216 Lemma P261 (c)]

Scope: as Lemma P184 of v189 (`V189.lemmaP184`), with the base `ξQ`; the proof is
`V215.sumQ_eq_integral`, for any `|ξ| ≤ 1`. -/
theorem lemmaP261_c {ξ c τ : ℂ} {N : ℕ} (hN : N ≠ 0) (hξ : ξ ^ N = 1) (hc : ‖c‖ = 1)
    (hτ : 0 < τ.re) :
    Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * (ξ * cexp (-2 * τ)) ^ k))⁻¹ ∧
    ∀ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * (ξ * cexp (-2 * τ)) ^ k))⁻¹ =
      cexp (τ / 8) * (cexp (I * (u + I * τ / 2) / 2) * cexp (-(u + I * τ / 2) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (u + I * τ / 2)) * (ξ * cexp (-2 * τ)) ^ k))⁻¹) :=
  ⟨Gx_eq_integral (norm_eq_one_of_pow_eq_one hξ hN).le hc hτ,
    integrand_shiftQ _ c (fun h ↦ by simp [h] at hτ)⟩

/-- **Lemma P261 (d)**: `G^{ξ̄}_{c̄}(τ̄) = conj G^ξ_c(τ)`, and
`𝒪(ζ̄·e^{−τ}) = conj 𝒪(ζ·e^{−τ̄})`.

[formalises: v216 Lemma P261 (d)]

Scope: for all `ξ, c, τ` and every `ζ` (the addendum: `ζ = e^{iπ/3}`). -/
theorem lemmaP261_d (ξ c τ ζ : ℂ) :
    Gx (starRingEnd ℂ ξ) (starRingEnd ℂ c) (starRingEnd ℂ τ) = starRingEnd ℂ (Gx ξ c τ) ∧
    oeF (starRingEnd ℂ ζ * cexp (-τ)) =
      starRingEnd ℂ (oeF (ζ * cexp (-starRingEnd ℂ τ))) := by
  refine ⟨Gx_conj ξ c τ, ?_⟩
  rw [← oeF_conj, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_conj]

end MockTheta.V216
