module

public import MockTheta.K140T135
public import MockTheta.K139
import Mathlib.Tactic

/-!
# Corollaries 15, 16 (v137, v138) and 17 (v139): the terms of the rule in four weights

With Theorem 135 (`kf_theorem135`) the terms `T_ℓ[s, κ]` of the rule for `k = 4` are
`(−1)ˢQ^F·P^{(χ₁,χ₂)}_{M,κ}/((Q)_s(Q)_κ)`, and Theorems 131 to 134 write `P^{(χ₁,χ₂)}_{M,κ}` in
`K(i, 0)`, `J(i, 0)` (κ = 2i) or `U_i`, `V_i` (κ = 2i + 1). With the weights of v136 §0 item 2,

  `w_i = Q^{i²−i}K(i, 0)/(Q)_{2i}`, `w′_i = Q^{i²−i+1}K(i, 1)/((Q)_{2i}(Q)₂)`,
  `v_i = −Q^{i²}U_i/((Q)_{2i+1}(Q)₁)`, `v′_i = −Q^{i²+2}V_i/((Q)_{2i+1}(Q)₃)`,

every row `T_ℓ[s, ·]` is a combination of `w, w′` (even `κ`) or `v, v′` (odd `κ`) with
coefficients free of `i`. Everything is in `K⸨X⸩` with `Q = s²`.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.K4

open MockTheta.V152 MockTheta.Paths MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝐐" => ((sL : K⸨X⸩) ^ 2)

/-! ## The base `Q = s²` -/

lemma kf_Qs_ne1 : (𝐐 : K⸨X⸩) ≠ 1 := by
  have h := (isBase_Qt (K := K)).v_lt_one
  rw [Qt_eq2] at h
  intro h1
  rw [h1, map_one] at h
  exact lt_irrefl _ h

lemma kf_Qs_poch_ne (n : ℕ) : ((𝐐 : K⸨X⸩); 𝐐)_n ≠ 0 := by
  rw [← Qt_eq2]; exact (isBase_Qt (K := K)).poch_ne_zero n

lemma kf_map_poch (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_n) = ((𝐐 : K⸨X⸩); 𝐐)_n := by
  rw [map_poch, Qt_eq2]

/-- `T_ℓ[s, κ]`, the grouped coefficient of the rule for `k = 4` (`Tgen ℓ 0 2`). -/
noncomputable def kf_T (ℓ s κ : ℕ) : K⸨X⸩ := Tgen (K := K) ℓ 0 2 ((s : ℤ) + κ) κ

lemma kf_chi_le3 (ℓ : ℕ) : kf_chi ℓ ≤ 3 := by
  have := kf_chi_le ℓ 0; have := kf_chi_le ℓ 1; have := kf_chi_le ℓ 2; unfold kf_chi; omega

lemma kf_P_neg1 (Q : K⸨X⸩) (ε δ κ : ℤ) : kf_P Q ε δ (-1) κ = 0 := by
  simp only [kf_P, show (-1 : ℤ).toNat = 0 by rfl, zero_add, range_one, sum_singleton, kf_Pt]
  rw [kf_gb_of_lt Q (show (-1 : ℤ) + ((0 : ℕ) : ℤ) + ε + δ < 2 * ((0 : ℕ) : ℤ) + ε + δ by omega),
    mul_zero]

/-- Theorem 135 when `s + κ − χ` is even (then `M ≥ −1`, and `P_{−1,κ} = 0`). -/
lemma kf_T_mul (ℓ s κ : ℕ) (hpar : (2 : ℤ) ∣ ((s + κ : ℕ) : ℤ) - kf_chi ℓ) :
    (-1 : K⸨X⸩) ^ s * ((𝐐 : K⸨X⸩); 𝐐)_s * ((𝐐 : K⸨X⸩); 𝐐)_κ * kf_T ℓ s κ =
      𝐐 ^ kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ *
        kf_P 𝐐 (chi ℓ 0) (chi ℓ 1) ((((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2) κ := by
  have h := kf_theorem135 (K := K) ℓ s κ
  rw [kf_map_poch, kf_map_poch] at h
  rw [kf_T, h]
  split_ifs with hc
  · rfl
  · have h3 := kf_chi_le3 ℓ
    have hM : (((s + κ : ℕ) : ℤ) - kf_chi ℓ) / 2 = -1 := by
      have : ¬ (kf_chi ℓ : ℤ) ≤ (s + κ : ℕ) := fun h' ↦ hc ⟨hpar, h'⟩
      omega
    rw [hM, kf_P_neg1, mul_zero]

/-- `T_ℓ[s, κ] = 0` when `s + κ − χ` is odd. -/
lemma kf_T_zero (ℓ s κ : ℕ) (hpar : ¬ (2 : ℤ) ∣ ((s + κ : ℕ) : ℤ) - kf_chi ℓ) :
    kf_T (K := K) ℓ s κ = 0 := by
  have h := kf_theorem135 (K := K) ℓ s κ
  rw [kf_map_poch, kf_map_poch, kf_ite_neg (fun h' ↦ hpar h'.1)] at h
  have h1 := kf_Qs_poch_ne (K := K) s
  have h2 := kf_Qs_poch_ne (K := K) κ
  have h0 : (-1 : K⸨X⸩) ^ s ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  rw [kf_T]
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero h0 h1) h2)

/-! ## The exponent `F` -/

lemma kf_choose2 (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) * 2 = n * ((n : ℤ) - 1) := by
  have h : ((n.choose 2 : ℕ) : ℚ) * 2 = n * ((n : ℚ) - 1) := by
    rw [Nat.cast_choose_two]; ring
  exact_mod_cast h

lemma kf_choose2_even (i : ℕ) : (((2 * i).choose 2 : ℕ) : ℤ) = i * (2 * (i : ℤ) - 1) :=
  Int.eq_of_mul_eq_mul_right two_ne_zero (by rw [kf_choose2]; push_cast; ring)

lemma kf_choose2_odd (i : ℕ) : (((2 * i + 1).choose 2 : ℕ) : ℤ) = i * (2 * (i : ℤ) + 1) :=
  Int.eq_of_mul_eq_mul_right two_ne_zero (by rw [kf_choose2]; push_cast; ring)

lemma kf_F_even (c₁ c₂ c₃ M₀ : ℤ) (i : ℕ) :
    kf_F135 c₁ c₂ c₃ (i + M₀) (2 * i) + (c₁ + c₂) * i =
      kf_F135 c₁ c₂ c₃ M₀ 0 + ((i : ℤ) ^ 2 - i) := by
  unfold kf_F135
  rw [kf_choose2_even]
  simp only [Nat.choose_zero_succ, CharP.cast_eq_zero]
  push_cast
  ring

lemma kf_F_odd (c₁ c₂ c₃ M₀ : ℤ) (i : ℕ) :
    kf_F135 c₁ c₂ c₃ (i + M₀) (2 * i + 1) + (c₁ + c₂) * i =
      kf_F135 c₁ c₂ c₃ M₀ 1 + (i : ℤ) ^ 2 := by
  unfold kf_F135
  rw [kf_choose2_odd]
  rw [show Nat.choose 1 2 = 0 from rfl]
  push_cast
  ring

/-! ## The four weights -/

/-- `w_i = Q^{i²−i}K(i, 0)/(Q)_{2i}` (v136 §0 item 2). -/
noncomputable def kf_wt (i : ℕ) : K⸨X⸩ :=
  𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_K 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i)

/-- `w′_i = Q^{i²−i+1}K(i, 1)/((Q)_{2i}(Q)₂)`. -/
noncomputable def kf_wt' (i : ℕ) : K⸨X⸩ :=
  𝐐 ^ ((i : ℤ) ^ 2 - i + 1) * kf_K 𝐐 i 1 / (((𝐐 : K⸨X⸩); 𝐐)_(2 * i) * ((𝐐 : K⸨X⸩); 𝐐)_2)

/-- `v_i = −Q^{i²}U_i/((Q)_{2i+1}(Q)₁)`, `U_i = K°(i, 0)`. -/
noncomputable def kf_vt (i : ℕ) : K⸨X⸩ :=
  -(𝐐 ^ ((i : ℤ) ^ 2) * kf_Ko 𝐐 i 0 / (((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1) * ((𝐐 : K⸨X⸩); 𝐐)_1))

/-- `v′_i = −Q^{i²+2}V_i/((Q)_{2i+1}(Q)₃)`, `V_i = K°(i, 1)`. -/
noncomputable def kf_vt' (i : ℕ) : K⸨X⸩ :=
  -(𝐐 ^ ((i : ℤ) ^ 2 + 2) * kf_Ko 𝐐 i 1 / (((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1) * ((𝐐 : K⸨X⸩); 𝐐)_3))

lemma kf_span_even (T : ℕ → K⸨X⸩) (D x y : K⸨X⸩) (G : ℤ) (hD : D ≠ 0)
    (hT : ∀ i : ℕ, D * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i) * T i =
      𝐐 ^ (G + ((i : ℤ) ^ 2 - i)) * (x * kf_K 𝐐 i 0 + y * kf_Jm 𝐐 i 0)) :
    ∃ A B : K⸨X⸩, ∀ i : ℕ, T i = A * kf_wt i + B * kf_wt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  refine ⟨𝐐 ^ G * (x + y) / D, -(𝐐 ^ G * y * ((𝐐 : K⸨X⸩); 𝐐)_2 / (D * 𝐐)), fun i ↦ ?_⟩
  have h := hT i
  have hJ := kf_relA (𝐐 : K⸨X⸩) hQ (i := i) (by omega)
  have h2 := kf_Qs_poch_ne (K := K) (2 * i)
  have h3 := kf_Qs_poch_ne (K := K) 2
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  rw [zpow_add₀ hQ] at h
  have hTi : T i = 𝐐 ^ G * 𝐐 ^ ((i : ℤ) ^ 2 - i) * (x * kf_K 𝐐 i 0 + y * kf_Jm 𝐐 i 0) /
      (D * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i)) := by
    rw [eq_div_iff (mul_ne_zero hD h2), ← h]; ring
  have hJ' : kf_Jm 𝐐 i 0 = kf_K 𝐐 i 0 - kf_K 𝐐 i 1 := by rw [hJ]; ring
  rw [hTi, hJ', kf_wt, kf_wt', zpow_add₀ hQ, zpow_one]
  field_simp
  ring

lemma kf_span_odd (T : ℕ → K⸨X⸩) (D x y : K⸨X⸩) (G : ℤ) (hD : D ≠ 0)
    (hT : ∀ i : ℕ, D * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1) * T i =
      𝐐 ^ (G + (i : ℤ) ^ 2) * (x * kf_Ko 𝐐 i 0 + y * kf_Ko 𝐐 i 1)) :
    ∃ A B : K⸨X⸩, ∀ i : ℕ, T i = A * kf_vt i + B * kf_vt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  refine ⟨-(𝐐 ^ G * x * ((𝐐 : K⸨X⸩); 𝐐)_1 / D),
    -(𝐐 ^ G * y * ((𝐐 : K⸨X⸩); 𝐐)_3 / (D * 𝐐 ^ 2)), fun i ↦ ?_⟩
  have h := hT i
  have h1 := kf_Qs_poch_ne (K := K) 1
  have h2 := kf_Qs_poch_ne (K := K) (2 * i + 1)
  have h3 := kf_Qs_poch_ne (K := K) 3
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  rw [zpow_add₀ hQ] at h
  have hTi : T i = 𝐐 ^ G * 𝐐 ^ ((i : ℤ) ^ 2) * (x * kf_Ko 𝐐 i 0 + y * kf_Ko 𝐐 i 1) /
      (D * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1)) := by
    rw [eq_div_iff (mul_ne_zero hD h2), ← h]; ring
  rw [hTi, kf_vt, kf_vt', zpow_add₀ hQ, zpow_two]
  field_simp

/-! ## Corollaries 15 and 16 (`ℓ = 1`) -/

lemma kf_chi_one (j : ℕ) : chi 1 j = 0 := by unfold chi; split_ifs <;> omega

lemma kf_chi1 : kf_chi 1 = 0 := by simp [kf_chi, kf_chi_one]

/-- `T₁[2m, 2i]·(Q)_{2m}(Q)_{2i} = Q^{m²}·Q^{i²−i}·K(i, m)` (Theorem 135, `χ = 0`). -/
lemma kf_T1_even (m i : ℕ) :
    ((𝐐 : K⸨X⸩); 𝐐)_(2 * m) * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i) * kf_T 1 (2 * m) (2 * i) =
      𝐐 ^ ((m : ℤ) ^ 2) * 𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_K 𝐐 i m := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have h := kf_T_mul (K := K) 1 (2 * m) (2 * i)
    (by rw [kf_chi1]; exact ⟨m + i, by push_cast; ring⟩)
  have hM : ((((2 * m + 2 * i : ℕ) : ℤ)) - kf_chi 1) / 2 = i + m := by
    rw [kf_chi1]; push_cast; omega
  have hF := kf_F_even 0 0 0 m i
  simp only [kf_chi_one, CharP.cast_eq_zero] at h
  have hP : kf_P 𝐐 0 0 ((i : ℤ) + m) ((2 * i : ℕ) : ℤ) = kf_K 𝐐 i m := by
    rw [kf_K]; push_cast; rfl
  rw [hM, hP, show (-1 : K⸨X⸩) ^ (2 * m) = 1 by rw [pow_mul]; simp, one_mul] at h
  rw [h, ← zpow_add₀ hQ]
  congr 2
  simp only [add_zero, zero_mul] at hF
  rw [hF]
  unfold kf_F135
  simp

/-- **Corollary 15** (v137): `T₁[2m, 2i] = A_m·w_i + B_m·w′_i` for all `i, m ≥ 0`, with
`A_m = Q^{m²}(2C_m − D_m)/(Q)_{2m}`, `B_m = Q^{m²−1}(Q)₂(D_m − C_m)/(Q)_{2m}`, `C_m = K(0, m)`,
`D_m = K(1, m)`.

Scope: in `K⸨X⸩` with `Q = s²`, `T₁[s, κ]` the grouped coefficient of the rule (`kf_T`, from
`Tgen`), through Theorem 135 (`kf_theorem135`) and Theorem 131 (c).

[formalises: v137 Corollary 15] -/
theorem kf_cor15 (m i : ℕ) :
    kf_T 1 (2 * m) (2 * i) =
      𝐐 ^ ((m : ℤ) ^ 2) * (2 * kf_K 𝐐 0 m - kf_K 𝐐 1 m) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * m) * kf_wt i +
        𝐐 ^ ((m : ℤ) ^ 2 - 1) * ((𝐐 : K⸨X⸩); 𝐐)_2 * (kf_K 𝐐 1 m - kf_K 𝐐 0 m) /
          ((𝐐 : K⸨X⸩); 𝐐)_(2 * m) * kf_wt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have h1 := kf_Qs_poch_ne (K := K) (2 * m)
  have h2 := kf_Qs_poch_ne (K := K) (2 * i)
  have h3 := kf_Qs_poch_ne (K := K) 2
  have hT := kf_T1_even (K := K) m i
  have hK := (kf_thm131c (𝐐 : K⸨X⸩) hQ).2.2.2.1 i m (by omega)
  have hTi : kf_T 1 (2 * m) (2 * i) = 𝐐 ^ ((m : ℤ) ^ 2) * 𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_K 𝐐 i m /
      (((𝐐 : K⸨X⸩); 𝐐)_(2 * m) * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i)) := by
    rw [eq_div_iff (mul_ne_zero h1 h2), ← hT]; ring
  rw [hTi, hK, kf_wt, kf_wt', zpow_sub₀ hQ ((m : ℤ) ^ 2) 1, zpow_add₀ hQ ((i : ℤ) ^ 2 - i) 1,
    zpow_one]
  generalize (𝐐 : K⸨X⸩) ^ ((m : ℤ) ^ 2) = a
  generalize (𝐐 : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) = b
  field_simp
  ring

/-- `T₁[2m+1, 2i+1]·(Q)_{2m+1}(Q)_{2i+1} = −Q^{m²+m}·Q^{i²}·K°(i, m)`. -/
lemma kf_T1_odd (m i : ℕ) :
    ((𝐐 : K⸨X⸩); 𝐐)_(2 * m + 1) * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1) * kf_T 1 (2 * m + 1) (2 * i + 1) =
      -(𝐐 ^ ((m : ℤ) ^ 2 + m) * 𝐐 ^ ((i : ℤ) ^ 2) * kf_Ko 𝐐 i m) := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have h := kf_T_mul (K := K) 1 (2 * m + 1) (2 * i + 1)
    (by rw [kf_chi1]; exact ⟨m + i + 1, by push_cast; ring⟩)
  have hM : ((((2 * m + 1 + (2 * i + 1) : ℕ) : ℤ)) - kf_chi 1) / 2 = i + m + 1 := by
    rw [kf_chi1]; push_cast; omega
  have hF := kf_F_odd 0 0 0 (m + 1) i
  simp only [kf_chi_one, CharP.cast_eq_zero] at h
  have hP : kf_P 𝐐 0 0 ((i : ℤ) + m + 1) ((2 * i + 1 : ℕ) : ℤ) = kf_Ko 𝐐 i m := by
    rw [kf_Ko]; push_cast; rfl
  rw [hM, hP, show (-1 : K⸨X⸩) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; simp] at h
  have hFv : kf_F135 0 0 0 ((i : ℤ) + m + 1) (2 * i + 1) = (m : ℤ) ^ 2 + m + (i : ℤ) ^ 2 := by
    simp only [add_zero, zero_mul] at hF
    rw [show (i : ℤ) + m + 1 = i + ((m : ℤ) + 1) by ring, hF]
    unfold kf_F135
    rw [show Nat.choose 1 2 = 0 from rfl]
    push_cast
    ring
  rw [hFv] at h
  rw [← zpow_add₀ hQ]
  linear_combination -h

/-- **Corollary 16** (v138): `T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i` for all `i, m ≥ 0`, with
`A°_m = Q^{m²+m}(Q)₁·A_m/(Q)_{2m+1}`, `B°_m = Q^{m²+m−2}(Q)₃·B_m/(Q)_{2m+1}`.

Scope: in `K⸨X⸩` with `Q = s²`, `T₁[s, κ]` the grouped coefficient of the rule (`kf_T`), through
Theorem 135 (`kf_theorem135`) and Theorem 132 (b); `A_m`, `B_m` are defined by their recurrences
(`kf_A`, `kf_B`).

[formalises: v138 Corollary 16] -/
theorem kf_cor16 (m i : ℕ) :
    kf_T 1 (2 * m + 1) (2 * i + 1) =
      𝐐 ^ ((m : ℤ) ^ 2 + m) * ((𝐐 : K⸨X⸩); 𝐐)_1 * kf_A 𝐐 m / ((𝐐 : K⸨X⸩); 𝐐)_(2 * m + 1) *
          kf_vt i +
        𝐐 ^ ((m : ℤ) ^ 2 + m - 2) * ((𝐐 : K⸨X⸩); 𝐐)_3 * kf_B 𝐐 m / ((𝐐 : K⸨X⸩); 𝐐)_(2 * m + 1) *
          kf_vt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have h1 := kf_Qs_poch_ne (K := K) (2 * m + 1)
  have h2 := kf_Qs_poch_ne (K := K) (2 * i + 1)
  have h3 := kf_Qs_poch_ne (K := K) 1
  have h4 := kf_Qs_poch_ne (K := K) 3
  have hT := kf_T1_odd (K := K) m i
  have hK := (kf_thm132b (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m).1
  have hTi : kf_T 1 (2 * m + 1) (2 * i + 1) = -(𝐐 ^ ((m : ℤ) ^ 2 + m) * 𝐐 ^ ((i : ℤ) ^ 2) *
      kf_Ko 𝐐 i m) / (((𝐐 : K⸨X⸩); 𝐐)_(2 * m + 1) * ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1)) := by
    rw [eq_div_iff (mul_ne_zero h1 h2), ← hT]; ring
  rw [hTi, hK, kf_vt, kf_vt', zpow_sub₀ hQ ((m : ℤ) ^ 2 + m) 2, zpow_add₀ hQ ((i : ℤ) ^ 2) 2]
  generalize (𝐐 : K⸨X⸩) ^ ((m : ℤ) ^ 2 + m) = a
  generalize (𝐐 : K⸨X⸩) ^ ((i : ℤ) ^ 2) = b
  field_simp
  ring

/-! ## Corollary 17 -/

lemma kf_even_row (ℓ s : ℕ) (M₀ : ℤ) (x y : K⸨X⸩)
    (hM : ∀ i : ℕ, (((s + 2 * i : ℕ) : ℤ) - kf_chi ℓ) / 2 = i + M₀)
    (hpar : ∀ i : ℕ, (2 : ℤ) ∣ ((s + 2 * i : ℕ) : ℤ) - kf_chi ℓ)
    (hP : ∀ i : ℕ, kf_P 𝐐 (chi ℓ 0) (chi ℓ 1) (i + M₀) (2 * i) =
      𝐐 ^ (((chi ℓ 0 : ℤ) + chi ℓ 1) * i) * (x * kf_K 𝐐 i 0 + y * kf_Jm 𝐐 i 0)) :
    ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_wt i + B * kf_wt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  refine kf_span_even _ ((-1) ^ s * ((𝐐 : K⸨X⸩); 𝐐)_s) x y
    (kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) M₀ 0)
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (kf_Qs_poch_ne s)) fun i ↦ ?_
  have h := kf_T_mul (K := K) ℓ s (2 * i) (hpar i)
  rw [hM i, show (((2 * i : ℕ) : ℤ)) = 2 * (i : ℤ) by push_cast; ring, hP i] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hQ, kf_F_even]

lemma kf_odd_row (ℓ s : ℕ) (M₀ : ℤ) (x y : K⸨X⸩)
    (hM : ∀ i : ℕ, (((s + (2 * i + 1) : ℕ) : ℤ) - kf_chi ℓ) / 2 = i + M₀)
    (hpar : ∀ i : ℕ, (2 : ℤ) ∣ ((s + (2 * i + 1) : ℕ) : ℤ) - kf_chi ℓ)
    (hP : ∀ i : ℕ, kf_P 𝐐 (chi ℓ 0) (chi ℓ 1) (i + M₀) (2 * i + 1) =
      𝐐 ^ (((chi ℓ 0 : ℤ) + chi ℓ 1) * i) * (x * kf_Ko 𝐐 i 0 + y * kf_Ko 𝐐 i 1)) :
    ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i + 1) = A * kf_vt i + B * kf_vt' i := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  refine kf_span_odd _ ((-1) ^ s * ((𝐐 : K⸨X⸩); 𝐐)_s) x y
    (kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) M₀ 1)
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (kf_Qs_poch_ne s)) fun i ↦ ?_
  have h := kf_T_mul (K := K) ℓ s (2 * i + 1) (hpar i)
  rw [hM i, show (((2 * i + 1 : ℕ) : ℤ)) = 2 * (i : ℤ) + 1 by push_cast; ring, hP i] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hQ, kf_F_odd]

lemma kf_zero_even (ℓ s : ℕ) (hpar : ¬ (2 : ℤ) ∣ (s : ℤ) - kf_chi ℓ) :
    ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_wt i + B * kf_wt' i :=
  ⟨0, 0, fun i ↦ by
    rw [kf_T_zero ℓ s (2 * i) (fun h ↦ hpar (by push_cast at h; omega))]; ring⟩

lemma kf_zero_odd (ℓ s : ℕ) (hpar : (2 : ℤ) ∣ (s : ℤ) - kf_chi ℓ) :
    ∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i + 1) = A * kf_vt i + B * kf_vt' i :=
  ⟨0, 0, fun i ↦ by
    rw [kf_T_zero ℓ s (2 * i + 1) (fun h ↦ by push_cast at h; omega)]; ring⟩

/-- **Corollary 17** (v139): for `k = 4`, every `ℓ = 1, …, 4` and every `s ≥ 0` there are
`A, B, A°, B°`, free of `i`, with `T_ℓ[s, 2i] = A·w_i + B·w′_i` and
`T_ℓ[s, 2i+1] = A°·v_i + B°·v′_i` for all `i ≥ 0`. These are parts (b) and (c) of Observation M27
of v136 (the spanning; that the rank is exactly 2 is Theorems 131 (c), 132 (c)).

Scope: in `K⸨X⸩` with `Q = s²`; `T_ℓ[s, κ]` is the grouped coefficient of the rule (`kf_T`, from
`Tgen`); the coefficients are explicit in the proof (`kf_even_row`, `kf_odd_row`: the sequences of
Theorems 131 to 134 times a power of `Q` and `(−1)ˢ/(Q)_s`, or `0` for the other parity of `s`).

[formalises: v139 Corollary 17] -/
theorem kf_cor17 (ℓ s : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    (∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i) = A * kf_wt i + B * kf_wt' i) ∧
    (∃ A B : K⸨X⸩, ∀ i : ℕ, kf_T ℓ s (2 * i + 1) = A * kf_vt i + B * kf_vt' i) := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have hQ1 : (𝐐 : K⸨X⸩) ≠ 1 := kf_Qs_ne1
  have c10 : chi 1 0 = 0 := by decide
  have c11 : chi 1 1 = 0 := by decide
  have c20 : chi 2 0 = 1 := by decide
  have c21 : chi 2 1 = 0 := by decide
  have c30 : chi 3 0 = 1 := by decide
  have c31 : chi 3 1 = 1 := by decide
  have c40 : chi 4 0 = 1 := by decide
  have c41 : chi 4 1 = 1 := by decide
  have k1 : kf_chi 1 = 0 := by decide
  have k2 : kf_chi 2 = 1 := by decide
  have k3 : kf_chi 3 = 2 := by decide
  have k4 : kf_chi 4 = 3 := by decide
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s <;> interval_cases ℓ
  · -- ℓ = 1, s = 2m
    refine ⟨kf_even_row 1 (2 * m) m (kf_a 𝐐 m) (kf_b 𝐐 m) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_),
      kf_zero_odd 1 (2 * m) ?_⟩
    · rw [k1]; push_cast; omega
    · rw [k1]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c10, c11]; push_cast
      rw [zero_mul, zpow_zero, one_mul]
      exact (kf_thm131b (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m).1
    · rw [k1]; exact ⟨m, by push_cast; ring⟩
  · -- ℓ = 2, s = 2m
    refine ⟨kf_zero_even 2 (2 * m) ?_,
      kf_odd_row 2 (2 * m) m (kf_go 𝐐 m) (kf_ho 𝐐 m) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)⟩
    · rw [k2]; push_cast; omega
    · rw [k2]; push_cast; omega
    · rw [k2]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c20, c21]; push_cast
      rw [one_mul]
      exact kf_thm133b_odd (𝐐 : K⸨X⸩) hQ hQ1 (i := i) (by omega) m
  · -- ℓ = 3, s = 2m
    refine ⟨kf_even_row 3 (2 * m) (m - 1) (kf_G 𝐐 m) (kf_H 𝐐 m) (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_), kf_zero_odd 3 (2 * m) ?_⟩
    · rw [k3]; push_cast; omega
    · rw [k3]; exact ⟨m + i - 1, by push_cast; ring⟩
    · rw [c30, c31]; push_cast
      rw [show (i : ℤ) + (m - 1) = i + m - 1 by ring]
      exact kf_thm134b_even (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m
    · rw [k3]; exact ⟨m - 1, by push_cast; ring⟩
  · -- ℓ = 4, s = 2m
    refine ⟨kf_zero_even 4 (2 * m) ?_,
      kf_odd_row 4 (2 * m) (m - 1) (kf_Go 𝐐 m) (kf_Ho 𝐐 m) (fun i ↦ ?_) (fun i ↦ ?_)
        (fun i ↦ ?_)⟩
    · rw [k4]; push_cast; omega
    · rw [k4]; push_cast; omega
    · rw [k4]; exact ⟨m + i - 1, by push_cast; ring⟩
    · rw [c40, c41]; push_cast
      rw [show (i : ℤ) + (m - 1) = i + m - 1 by ring]
      exact kf_thm134b_odd (𝐐 : K⸨X⸩) hQ hQ1 (i := i) (by omega) m
  · -- ℓ = 1, s = 2m + 1
    refine ⟨kf_zero_even 1 (2 * m + 1) ?_,
      kf_odd_row 1 (2 * m + 1) (m + 1) (kf_A 𝐐 m) (kf_B 𝐐 m) (fun i ↦ ?_) (fun i ↦ ?_)
        (fun i ↦ ?_)⟩
    · rw [k1]; push_cast; omega
    · rw [k1]; push_cast; omega
    · rw [k1]; exact ⟨m + i + 1, by push_cast; ring⟩
    · rw [c10, c11]; push_cast
      rw [zero_mul, zpow_zero, one_mul, show (i : ℤ) + (m + 1) = i + m + 1 by ring]
      exact (kf_thm132b (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m).1
  · -- ℓ = 2, s = 2m + 1
    refine ⟨kf_even_row 2 (2 * m + 1) m (kf_g 𝐐 m) (kf_h 𝐐 m) (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_), kf_zero_odd 2 (2 * m + 1) ?_⟩
    · rw [k2]; push_cast; omega
    · rw [k2]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c20, c21]; push_cast
      rw [one_mul]
      exact kf_thm133b_even (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m
    · rw [k2]; exact ⟨m, by push_cast; ring⟩
  · -- ℓ = 3, s = 2m + 1
    refine ⟨kf_zero_even 3 (2 * m + 1) ?_,
      kf_odd_row 3 (2 * m + 1) m (kf_Go 𝐐 (m + 1)) (kf_Ho 𝐐 (m + 1)) (fun i ↦ ?_)
        (fun i ↦ ?_) (fun i ↦ ?_)⟩
    · rw [k3]; push_cast; omega
    · rw [k3]; push_cast; omega
    · rw [k3]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c30, c31]; push_cast
      rw [show (i : ℤ) + m = i + ((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      exact kf_thm134b_odd (𝐐 : K⸨X⸩) hQ hQ1 (i := i) (by omega) (m + 1)
  · -- ℓ = 4, s = 2m + 1
    refine ⟨kf_even_row 4 (2 * m + 1) (m - 1) (kf_G 𝐐 m) (kf_H 𝐐 m) (fun i ↦ ?_)
      (fun i ↦ ?_) (fun i ↦ ?_), kf_zero_odd 4 (2 * m + 1) ?_⟩
    · rw [k4]; push_cast; omega
    · rw [k4]; exact ⟨m + i - 1, by push_cast; ring⟩
    · rw [c40, c41]; push_cast
      rw [show (i : ℤ) + (m - 1) = i + m - 1 by ring]
      exact kf_thm134b_even (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m
    · rw [k4]; exact ⟨m - 1, by push_cast; ring⟩

end MockTheta.K4
