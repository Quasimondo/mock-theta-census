module

public import MockTheta.K141T136d
import Mathlib.Tactic

/-!
# Observation M27 of v136: (b), (c) and the whole observation

(a) is Theorem 135 (`kf_theorem135`), (d) is Theorem 136 (c) (`kf_thm136c`). (b) and (c) are
Corollary 17 (`kf_cor17`) with the rows `T₁[0, ·] = w`, `T₁[2, ·] = w′`, `T₁[1, ·] = v`,
`T₁[3, ·] = v′` (Corollaries 15, 16 at `m = 0, 1`) and the independence of `w, w′` and of `v, v′`
(the minors `K(0,0)K(1,1) − K(0,1)K(1,0) = 1` of Theorem 131 (c) and `U₀V₁ − U₁V₀ = 1` of
Theorem 132 (c)).
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

open MockTheta.V152 MockTheta.Paths MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝐐" => ((sL : K⸨X⸩) ^ 2)

/-- Two sequences with a nonzero `2 × 2` minor are linearly independent. -/
lemma kf_indep {x y : ℕ → K⸨X⸩} (h : x 0 * y 1 - x 1 * y 0 ≠ 0) (a b : K⸨X⸩)
    (hab : ∀ i, a * x i + b * y i = 0) : a = 0 ∧ b = 0 := by
  have h0 := hab 0
  have h1 := hab 1
  constructor
  · refine (mul_eq_zero.1 (?_ : (x 0 * y 1 - x 1 * y 0) * a = 0)).resolve_left h
    linear_combination y 1 * h0 - y 0 * h1
  · refine (mul_eq_zero.1 (?_ : (x 0 * y 1 - x 1 * y 0) * b = 0)).resolve_left h
    linear_combination x 0 * h1 - x 1 * h0

lemma kf_wt_minor : kf_wt (K := K) 0 * kf_wt' 1 - kf_wt 1 * kf_wt' 0 ≠ 0 := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have h2 := kf_Qs_poch_ne (K := K) 2
  have e : kf_wt (K := K) 0 * kf_wt' 1 - kf_wt 1 * kf_wt' 0 =
      𝐐 / ((𝐐 : K⸨X⸩); 𝐐)_2 ^ 2 *
        (kf_K 𝐐 0 0 * kf_K 𝐐 1 1 - kf_K 𝐐 0 1 * kf_K 𝐐 1 0) := by
    simp only [kf_wt, kf_wt']
    norm_num
    field_simp
  rw [e, (kf_thm131c (𝐐 : K⸨X⸩) hQ).2.2.2.2, mul_one]
  exact div_ne_zero hQ (pow_ne_zero 2 h2)

lemma kf_vt_minor : kf_vt (K := K) 0 * kf_vt' 1 - kf_vt 1 * kf_vt' 0 ≠ 0 := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have h1 := kf_Qs_poch_ne (K := K) 1
  have h3 := kf_Qs_poch_ne (K := K) 3
  have e : kf_vt (K := K) 0 * kf_vt' 1 - kf_vt 1 * kf_vt' 0 =
      𝐐 ^ 3 / (((𝐐 : K⸨X⸩); 𝐐)_1 ^ 2 * ((𝐐 : K⸨X⸩); 𝐐)_3 ^ 2) *
        (kf_Ko 𝐐 0 0 * kf_Ko 𝐐 1 1 - kf_Ko 𝐐 1 0 * kf_Ko 𝐐 0 1) := by
    simp only [kf_vt, kf_vt']
    norm_num
    field_simp
  rw [e, (kf_thm132c (𝐐 : K⸨X⸩) hQ).2.2.2.2.1, mul_one]
  exact div_ne_zero (pow_ne_zero 3 hQ) (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h3))

/-- The basis rows: `T₁[0, 2i] = w_i`, `T₁[2, 2i] = w′_i`, `T₁[1, 2i+1] = v_i`,
`T₁[3, 2i+1] = v′_i`. -/
lemma kf_rows (i : ℕ) :
    kf_T (K := K) 1 0 (2 * i) = kf_wt i ∧ kf_T (K := K) 1 2 (2 * i) = kf_wt' i ∧
    kf_T (K := K) 1 1 (2 * i + 1) = kf_vt i ∧ kf_T (K := K) 1 3 (2 * i + 1) = kf_vt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have h1 := kf_Qs_poch_ne (K := K) 1
  have h2 := kf_Qs_poch_ne (K := K) 2
  have h3 := kf_Qs_poch_ne (K := K) 3
  have hc := kf_thm132c (𝐐 : K⸨X⸩) hQ
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have hA0 : kf_A (𝐐 : K⸨X⸩) 0 = 1 := by
    rw [hc.2.2.2.2.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]; field_simp; ring
  have hB0 : kf_B (𝐐 : K⸨X⸩) 0 = 0 := by
    rw [hc.2.2.2.2.2.2.1, hc.1, hc.2.2.1]; ring
  have hA1 : kf_A (𝐐 : K⸨X⸩) 1 = 0 := by
    rw [hc.2.2.2.2.2.1]; ring
  have hB1 : kf_B (𝐐 : K⸨X⸩) 1 = 1 := by
    rw [hc.2.2.2.2.2.2.1, hc.2.1, hc.2.2.1, hc.2.2.2.1]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := kf_cor15 (K := K) 0 i
    simp only [mul_zero, kf_K00, kf_K10] at h
    rw [h]; norm_num
  · have h := kf_cor15 (K := K) 1 i
    simp only [mul_one, kf_K01, kf_K11] at h
    rw [h]
    simp only [Nat.cast_one, one_pow, sub_self, zpow_zero, mul_zero, zero_div, zero_mul,
      zero_add, one_mul]
    rw [show (2 : K⸨X⸩) - 1 = 1 by norm_num, mul_one, div_self h2, one_mul]
  · have h := kf_cor16 (K := K) 0 i
    simp only [mul_zero, zero_add, hA0, hB0] at h
    rw [h]; simp only [mul_one, zero_div, zero_mul, add_zero, Nat.cast_zero, zero_pow two_ne_zero,
      zpow_zero, one_mul, div_self h1]
  · have h := kf_cor16 (K := K) 1 i
    simp only [mul_one, hA1, hB1] at h
    rw [h]; simp only [mul_zero, zero_div, zero_mul, zero_add, Nat.cast_one, one_pow,
      show (1 : ℤ) + 1 - 2 = 0 by norm_num, zpow_zero, one_mul, show 2 + 1 = 3 from rfl,
      div_self h3]

/-- **Observation M27 (b)** (v136): for even `κ` and for odd `κ` separately, the rows
`(T_ℓ[s, κ])_κ`, `ℓ = 1, …, 4`, `s ≥ 0`, span a space of dimension exactly `2`: every row is a
combination of `w, w′` (even `κ = 2i`) or of `v, v′` (odd `κ = 2i + 1`), these pairs are rows
themselves (`T₁[0, ·], T₁[2, ·]` and `T₁[1, ·], T₁[3, ·]`), and each pair is linearly independent.

Scope: in `K⸨X⸩` with `Q = s²`; `T_ℓ[s, κ]` is `kf_T` (the grouped coefficient of the rule),
`w, w′, v, v′` are `kf_wt`, `kf_wt'`, `kf_vt`, `kf_vt'`; "dimension 2" is stated as spanning plus
independence (no `Module.finrank`).

[formalises: v136 Observation M27 (b)] -/
theorem kf_M27b :
    ((∀ ℓ s : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_wt i + B * kf_wt' i) ∧
      (∀ i, kf_T (K := K) 1 0 (2 * i) = kf_wt i ∧ kf_T (K := K) 1 2 (2 * i) = kf_wt' i) ∧
      ∀ a b : K⸨X⸩, (∀ i, a * kf_wt i + b * kf_wt' i = 0) → a = 0 ∧ b = 0) ∧
    ((∀ ℓ s : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i + 1) = A * kf_vt i + B * kf_vt' i) ∧
      (∀ i, kf_T (K := K) 1 1 (2 * i + 1) = kf_vt i ∧ kf_T (K := K) 1 3 (2 * i + 1) = kf_vt' i) ∧
      ∀ a b : K⸨X⸩, (∀ i, a * kf_vt i + b * kf_vt' i = 0) → a = 0 ∧ b = 0) :=
  ⟨⟨fun ℓ s h1 h4 ↦ (kf_cor17 ℓ s h1 h4).1, fun i ↦ ⟨(kf_rows i).1, (kf_rows i).2.1⟩,
      fun a b h ↦ kf_indep kf_wt_minor a b h⟩,
    ⟨fun ℓ s h1 h4 ↦ (kf_cor17 ℓ s h1 h4).2, fun i ↦ ⟨(kf_rows i).2.2.1, (kf_rows i).2.2.2⟩,
      fun a b h ↦ kf_indep kf_vt_minor a b h⟩⟩

/-- **Observation M27 (c)** (v136): the rows `T₁[0, ·]`, `T₁[2, ·]` (that is `w`, `w′`) span the
even part and `T₁[1, ·]`, `T₁[3, ·]` (that is `v`, `v′`) the odd part:
`T_ℓ[s, 2i] = A_{ℓ,s}·w_i + B_{ℓ,s}·w′_i`, `T_ℓ[s, 2i+1] = A°_{ℓ,s}·v_i + B°_{ℓ,s}·v′_i`.

Scope: in `K⸨X⸩` with `Q = s²`, as in (b); the coefficients `A, B, A°, B°` exist in `K⸨X⸩` (they
are rational functions of `Q`, explicit in `kf_cor17`); the identification of the rows with
`w, w′, v, v′` is `kf_rows`.

[formalises: v136 Observation M27 (c)] -/
theorem kf_M27c (ℓ s : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    (∀ i, kf_T (K := K) 1 0 (2 * i) = kf_wt i ∧ kf_T (K := K) 1 2 (2 * i) = kf_wt' i ∧
      kf_T (K := K) 1 1 (2 * i + 1) = kf_vt i ∧ kf_T (K := K) 1 3 (2 * i + 1) = kf_vt' i) ∧
    (∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_T 1 0 (2 * i) + B * kf_T 1 2 (2 * i)) ∧
    (∃ A B : K⸨X⸩, ∀ i : ℕ,
      kf_T ℓ s (2 * i + 1) = A * kf_T 1 1 (2 * i + 1) + B * kf_T 1 3 (2 * i + 1)) := by
  obtain ⟨⟨A, B, hAB⟩, ⟨A', B', hAB'⟩⟩ := kf_cor17 (K := K) ℓ s hℓ1 hℓ
  refine ⟨kf_rows, ⟨A, B, fun i ↦ ?_⟩, ⟨A', B', fun i ↦ ?_⟩⟩
  · rw [hAB, (kf_rows i).1, (kf_rows i).2.1]
  · rw [hAB', (kf_rows i).2.2.1, (kf_rows i).2.2.2]

/-- **Observation M27** (v136), all four parts for `k = 4`: (a) the closed form of the terms
`T_ℓ[s, κ]` (Theorem 135, `kf_theorem135`); (b) rank two for each parity of `κ` (`kf_M27b`);
(c) the basis rows `T₁[0, ·], T₁[2, ·]` and `T₁[1, ·], T₁[3, ·]` (`kf_M27c`); (d) the collapse of
`R_{4,ℓ}` onto four single sums (Theorem 136 (c), `kf_thm136c`, in the basis `𝔏₁, …, 𝔏₄`).

Scope: in `K⸨X⸩` with `Q = s²`, `K` any field; as in the four parts. In (a) the statement holds for
every `ℓ`; in (d) the single sums are `𝔏_j = kf_frakL j`, an invertible change of basis from the
sums with `w, w′, v, v′` (see `kf_thm136`).

[formalises: v136 Observation M27] -/
theorem kf_M27 :
    (∀ ℓ s κ : ℕ,
      (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
        HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        Tgen (K := K) ℓ 0 2 ((s : ℤ) + κ) κ =
      if (2 : ℤ) ∣ ((s + κ : ℕ) : ℤ) - kf_chi ℓ ∧ (kf_chi ℓ : ℤ) ≤ (s + κ : ℕ) then
        ((sL : K⸨X⸩) ^ 2) ^ kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2)
            ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ *
          kf_P ((sL : K⸨X⸩) ^ 2) (chi ℓ 0) (chi ℓ 1) ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ
      else 0) ∧
    (((∀ ℓ s : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_wt i + B * kf_wt' i) ∧
      (∀ i, kf_T (K := K) 1 0 (2 * i) = kf_wt i ∧ kf_T (K := K) 1 2 (2 * i) = kf_wt' i) ∧
      ∀ a b : K⸨X⸩, (∀ i, a * kf_wt i + b * kf_wt' i = 0) → a = 0 ∧ b = 0) ∧
    ((∀ ℓ s : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i + 1) = A * kf_vt i + B * kf_vt' i) ∧
      (∀ i, kf_T (K := K) 1 1 (2 * i + 1) = kf_vt i ∧ kf_T (K := K) 1 3 (2 * i + 1) = kf_vt' i) ∧
      ∀ a b : K⸨X⸩, (∀ i, a * kf_vt i + b * kf_vt' i = 0) → a = 0 ∧ b = 0)) ∧
    (∀ ℓ s : ℕ, 1 ≤ ℓ → ℓ ≤ 4 →
      (∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_T 1 0 (2 * i) + B * kf_T 1 2 (2 * i)) ∧
      (∃ A B : K⸨X⸩, ∀ i : ℕ,
        kf_T ℓ s (2 * i + 1) = A * kf_T 1 1 (2 * i + 1) + B * kf_T 1 3 (2 * i + 1))) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ 4 → (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      HasSum (fun s : ℕ ↦ kf_Lt (𝐐 : K⸨X⸩) ℓ j s / ((𝐐 : K⸨X⸩); 𝐐)_s) (kf_Lam 𝐐 ℓ j) ∧
      HasSum (kf_Lx (K := K) j) (kf_frakL j)) ∧
      ruleB 2 ℓ 1 = kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2 +
        kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL 4) :=
  ⟨kf_theorem135, kf_M27b, fun ℓ s h1 h4 ↦ (kf_M27c ℓ s h1 h4).2, kf_thm136c⟩

end MockTheta.K4
