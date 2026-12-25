module

public import MockTheta.K140C17
public import MockTheta.K142T137c
public import MockTheta.K142T138
public import MockTheta.K141P113
public import MockTheta.Theorem141c
import Mathlib.Tactic

/-!
# Theorem 136 (a), (b) of v141

(a) For `k = 4` the terms of the rule for `F₁(4, ℓ)` (`ruleB 2 ℓ 1`, the family of `B_α` with
weight `1` and the values `u_j`) form a summable family, and the rule is the sum of the grouped
terms `T_ℓ[s, κ]·u_{−κ}` (Theorem 141 (a) of v145 and `hasSum_group`).

(b) `T_ℓ[s, 2i] = (−1)ˢ(Q^g/(Q)_s)·Q^{i²−i}(α·K(i, 0) + β·J(i, 0))/(Q)_{2i}` and
`T_ℓ[s, 2i+1] = (−1)ˢ(Q^g/(Q)_s)·Q^{i²}(α·U_i + β·V_i)/(Q)_{2i+1}` with `(g, α, β)` of the table
(`kf_gab`), and `T_ℓ[s, κ] = 0` outside the columns.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.K4

open MockTheta.V152 MockTheta.Paths MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝐐" => ((sL : K⸨X⸩) ^ 2)

lemma kf_close (s g : ℕ) (E : ℤ) (C T : K⸨X⸩) (n : ℕ)
    (h : (-1 : K⸨X⸩) ^ s * ((𝐐 : K⸨X⸩); 𝐐)_s * ((𝐐 : K⸨X⸩); 𝐐)_n * T = 𝐐 ^ ((g : ℤ) + E) * C) :
    T = (-1) ^ s * 𝐐 ^ g / ((𝐐 : K⸨X⸩); 𝐐)_s * (𝐐 ^ E * C / ((𝐐 : K⸨X⸩); 𝐐)_n) := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have h1 := kf_Qs_poch_ne (K := K) s
  have h2 := kf_Qs_poch_ne (K := K) n
  rw [zpow_add₀ hQ, zpow_natCast] at h
  rcases neg_one_pow_eq_or K⸨X⸩ s with hs | hs <;> rw [hs] at h ⊢
  · field_simp
    linear_combination h
  · have hT : T = -(𝐐 ^ g * 𝐐 ^ E * C) / (((𝐐 : K⸨X⸩); 𝐐)_s * ((𝐐 : K⸨X⸩); 𝐐)_n) := by
      rw [eq_div_iff (mul_ne_zero h1 h2)]; linear_combination -h
    rw [hT]
    ring

lemma kf_even_formula (ℓ s : ℕ) (M₀ : ℤ) (x y : K⸨X⸩) (g : ℕ)
    (hg : kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) M₀ 0 = g)
    (hM : ∀ i : ℕ, (((s + 2 * i : ℕ) : ℤ) - kf_chi ℓ) / 2 = i + M₀)
    (hpar : ∀ i : ℕ, (2 : ℤ) ∣ ((s + 2 * i : ℕ) : ℤ) - kf_chi ℓ)
    (hP : ∀ i : ℕ, kf_P 𝐐 (chi ℓ 0) (chi ℓ 1) (i + M₀) (2 * i) =
      𝐐 ^ (((chi ℓ 0 : ℤ) + chi ℓ 1) * i) * (x * kf_K 𝐐 i 0 + y * kf_Jm 𝐐 i 0)) (i : ℕ) :
    kf_T ℓ s (2 * i) = (-1) ^ s * 𝐐 ^ g / ((𝐐 : K⸨X⸩); 𝐐)_s *
      (𝐐 ^ ((i : ℤ) ^ 2 - i) * (x * kf_K 𝐐 i 0 + y * kf_Jm 𝐐 i 0) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i)) := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  refine kf_close s g _ _ _ _ ?_
  have h := kf_T_mul (K := K) ℓ s (2 * i) (hpar i)
  rw [hM i, show (((2 * i : ℕ) : ℤ)) = 2 * (i : ℤ) by push_cast; ring, hP i] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hQ, kf_F_even, hg]

lemma kf_odd_formula (ℓ s : ℕ) (M₀ : ℤ) (x y : K⸨X⸩) (g : ℕ)
    (hg : kf_F135 (chi ℓ 0) (chi ℓ 1) (chi ℓ 2) M₀ 1 = g)
    (hM : ∀ i : ℕ, (((s + (2 * i + 1) : ℕ) : ℤ) - kf_chi ℓ) / 2 = i + M₀)
    (hpar : ∀ i : ℕ, (2 : ℤ) ∣ ((s + (2 * i + 1) : ℕ) : ℤ) - kf_chi ℓ)
    (hP : ∀ i : ℕ, kf_P 𝐐 (chi ℓ 0) (chi ℓ 1) (i + M₀) (2 * i + 1) =
      𝐐 ^ (((chi ℓ 0 : ℤ) + chi ℓ 1) * i) * (x * kf_Ko 𝐐 i 0 + y * kf_Ko 𝐐 i 1)) (i : ℕ) :
    kf_T ℓ s (2 * i + 1) = (-1) ^ s * 𝐐 ^ g / ((𝐐 : K⸨X⸩); 𝐐)_s *
      (𝐐 ^ ((i : ℤ) ^ 2) * (x * kf_Ko 𝐐 i 0 + y * kf_Ko 𝐐 i 1) /
        ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1)) := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  refine kf_close s g _ _ _ _ ?_
  have h := kf_T_mul (K := K) ℓ s (2 * i + 1) (hpar i)
  rw [hM i, show (((2 * i + 1 : ℕ) : ℤ)) = 2 * (i : ℤ) + 1 by push_cast; ring, hP i] at h
  rw [h, ← mul_assoc, ← zpow_add₀ hQ, kf_F_odd, hg]

/-- **Theorem 136 (b)** (v141), even `κ = 2i`: with `(g, α, β)` of the table (`kf_gab`),
`T_ℓ[s, 2i] = (−1)ˢ(Q^g/(Q)_s)·Q^{i²−i}(α·K(i, 0) + β·J(i, 0))/(Q)_{2i}` for `s` in the column
"even κ" (`s + ℓ` odd), and `T_ℓ[s, 2i] = 0` otherwise.

Scope: in `K⸨X⸩` with `Q = s²`, `ℓ = 1, …, 4`, all `s, i ≥ 0`; `T_ℓ[s, κ]` is the grouped
coefficient of the rule (`kf_T`), and the sequences are those of Theorems 131 to 134 (defined by
their recurrences); `J(i, 0) = K(i, 0) − K(i, 1)` (Theorem 131 (a)).

[formalises: v141 Theorem 136 (b, even κ)] -/
theorem kf_thm136b_even (ℓ s i : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    kf_T ℓ s (2 * i) = if (s + ℓ) % 2 = 1 then
      (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
        (𝐐 ^ ((i : ℤ) ^ 2 - i) * ((kf_gab 𝐐 ℓ s).2.1 * kf_K 𝐐 i 0 +
          (kf_gab 𝐐 ℓ s).2.2 * kf_Jm 𝐐 i 0) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i))
    else 0 := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have c10 : chi 1 0 = 0 := by decide
  have c11 : chi 1 1 = 0 := by decide
  have c12 : chi 1 2 = 0 := by decide
  have c20 : chi 2 0 = 1 := by decide
  have c21 : chi 2 1 = 0 := by decide
  have c22 : chi 2 2 = 0 := by decide
  have c30 : chi 3 0 = 1 := by decide
  have c31 : chi 3 1 = 1 := by decide
  have c32 : chi 3 2 = 0 := by decide
  have c40 : chi 4 0 = 1 := by decide
  have c41 : chi 4 1 = 1 := by decide
  have c42 : chi 4 2 = 1 := by decide
  have k1 : kf_chi 1 = 0 := by decide
  have k2 : kf_chi 2 = 1 := by decide
  have k3 : kf_chi 3 = 2 := by decide
  have k4 : kf_chi 4 = 3 := by decide
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s <;> interval_cases ℓ
  · -- ℓ = 1, s = 2m
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega,
      ↓reduceIte]
    refine kf_even_formula 1 (2 * m) m _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [c10, c11, c12]; unfold kf_F135; rw [show Nat.choose 0 2 = 0 from rfl]; push_cast; ring
    · rw [k1]; push_cast; omega
    · rw [k1]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c10, c11]; push_cast
      rw [zero_mul, zpow_zero, one_mul]
      exact (kf_thm131b (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m).1
  · -- ℓ = 2, s = 2m
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 2 (2 * m) (2 * i) (by rw [k2]; push_cast; omega)
  · -- ℓ = 3, s = 2m
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega,
      ↓reduceIte]
    refine kf_even_formula 3 (2 * m) (m - 1) _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [c30, c31, c32]; unfold kf_F135; rw [show Nat.choose 0 2 = 0 from rfl]; push_cast; ring
    · rw [k3]; push_cast; omega
    · rw [k3]; exact ⟨m + i - 1, by push_cast; ring⟩
    · rw [c30, c31]; push_cast
      rw [show (i : ℤ) + (m - 1) = i + m - 1 by ring]
      exact kf_thm134b_even (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m
  · -- ℓ = 4, s = 2m
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 4 (2 * m) (2 * i) (by rw [k4]; push_cast; omega)
  · -- ℓ = 1, s = 2m + 1
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 1 (2 * m + 1) (2 * i) (by rw [k1]; push_cast; omega)
  · -- ℓ = 2, s = 2m + 1
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte]
    refine kf_even_formula 2 (2 * m + 1) m _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [c20, c21, c22]; unfold kf_F135; rw [show Nat.choose 0 2 = 0 from rfl]; push_cast; ring
    · rw [k2]; push_cast; omega
    · rw [k2]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c20, c21]; push_cast
      rw [one_mul]
      exact kf_thm133b_even (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m
  · -- ℓ = 3, s = 2m + 1
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 3 (2 * m + 1) (2 * i) (by rw [k3]; push_cast; omega)
  · -- ℓ = 4, s = 2m + 1
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte]
    refine kf_even_formula 4 (2 * m + 1) (m - 1) _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) i
    · rw [c40, c41, c42]; unfold kf_F135; rw [show Nat.choose 0 2 = 0 from rfl]; push_cast; ring
    · rw [k4]; push_cast; omega
    · rw [k4]; exact ⟨m + i - 1, by push_cast; ring⟩
    · rw [c40, c41]; push_cast
      rw [show (i : ℤ) + (m - 1) = i + m - 1 by ring]
      exact kf_thm134b_even (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m

/-- **Theorem 136 (b)** (v141), odd `κ = 2i+1`: with `(g, α, β)` of the table (`kf_gab`),
`T_ℓ[s, 2i+1] = (−1)ˢ(Q^g/(Q)_s)·Q^{i²}(α·U_i + β·V_i)/(Q)_{2i+1}` for `s` in the column
"odd κ" (`s + ℓ` even), and `T_ℓ[s, 2i+1] = 0` otherwise.

Scope: in `K⸨X⸩` with `Q = s²`, `ℓ = 1, …, 4`, all `s, i ≥ 0`; `T_ℓ[s, κ]` is the grouped
coefficient of the rule (`kf_T`); `U_i = K°(i, 0)`, `V_i = K°(i, 1)` (`kf_Ko`), and the sequences
are those of Theorems 131 to 134 (defined by their recurrences).

[formalises: v141 Theorem 136 (b, odd κ)] -/
theorem kf_thm136b_odd (ℓ s i : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    kf_T ℓ s (2 * i + 1) = if (s + ℓ) % 2 = 0 then
      (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
        (𝐐 ^ ((i : ℤ) ^ 2) * ((kf_gab 𝐐 ℓ s).2.1 * kf_Ko 𝐐 i 0 +
          (kf_gab 𝐐 ℓ s).2.2 * kf_Ko 𝐐 i 1) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1))
    else 0 := by
  have hQ : (𝐐 : K⸨X⸩) ≠ 0 := sL2_ne_zero
  have hQ1 : (𝐐 : K⸨X⸩) ≠ 1 := kf_Qs_ne1
  have c10 : chi 1 0 = 0 := by decide
  have c11 : chi 1 1 = 0 := by decide
  have c12 : chi 1 2 = 0 := by decide
  have c20 : chi 2 0 = 1 := by decide
  have c21 : chi 2 1 = 0 := by decide
  have c22 : chi 2 2 = 0 := by decide
  have c30 : chi 3 0 = 1 := by decide
  have c31 : chi 3 1 = 1 := by decide
  have c32 : chi 3 2 = 0 := by decide
  have c40 : chi 4 0 = 1 := by decide
  have c41 : chi 4 1 = 1 := by decide
  have c42 : chi 4 2 = 1 := by decide
  have k1 : kf_chi 1 = 0 := by decide
  have k2 : kf_chi 2 = 1 := by decide
  have k3 : kf_chi 3 = 2 := by decide
  have k4 : kf_chi 4 = 3 := by decide
  have ch : Nat.choose 1 2 = 0 := rfl
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' s <;> interval_cases ℓ
  · -- ℓ = 1, s = 2m
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 1 (2 * m) (2 * i + 1) (by rw [k1]; push_cast; omega)
  · -- ℓ = 2, s = 2m
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega]
    refine kf_odd_formula 2 (2 * m) m _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [c20, c21, c22]; unfold kf_F135; rw [ch]; push_cast; ring
    · rw [k2]; push_cast; omega
    · rw [k2]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c20, c21]; push_cast
      rw [one_mul]
      exact kf_thm133b_odd (𝐐 : K⸨X⸩) hQ hQ1 (i := i) (by omega) m
  · -- ℓ = 3, s = 2m
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 3 (2 * m) (2 * i + 1) (by rw [k3]; push_cast; omega)
  · -- ℓ = 4, s = 2m
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega]
    refine kf_odd_formula 4 (2 * m) (m - 1) _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) i
    · rw [c40, c41, c42]; unfold kf_F135; rw [ch]; push_cast; ring
    · rw [k4]; push_cast; omega
    · rw [k4]; exact ⟨m + i - 1, by push_cast; ring⟩
    · rw [c40, c41]; push_cast
      rw [show (i : ℤ) + (m - 1) = i + m - 1 by ring]
      exact kf_thm134b_odd (𝐐 : K⸨X⸩) hQ hQ1 (i := i) (by omega) m
  · -- ℓ = 1, s = 2m + 1
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) % 2 = 1 by omega]
    refine kf_odd_formula 1 (2 * m + 1) (m + 1) _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) i
    · rw [c10, c11, c12]; unfold kf_F135; rw [ch]; push_cast; ring
    · rw [k1]; push_cast; omega
    · rw [k1]; exact ⟨m + i + 1, by push_cast; ring⟩
    · rw [c10, c11]; push_cast
      rw [zero_mul, zpow_zero, one_mul, show (i : ℤ) + (m + 1) = i + m + 1 by ring]
      exact (kf_thm132b (𝐐 : K⸨X⸩) hQ (i := i) (by omega) m).1
  · -- ℓ = 2, s = 2m + 1
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 2 (2 * m + 1) (2 * i + 1) (by rw [k2]; push_cast; omega)
  · -- ℓ = 3, s = 2m + 1
    rw [kf_ite_pos (by omega)]
    simp only [kf_gab, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) % 2 = 1 by omega]
    refine kf_odd_formula 3 (2 * m + 1) m _ _ _ ?_ (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i ↦ ?_) i
    · rw [c30, c31, c32]; unfold kf_F135; rw [ch]; push_cast; ring
    · rw [k3]; push_cast; omega
    · rw [k3]; exact ⟨m + i, by push_cast; ring⟩
    · rw [c30, c31]; push_cast
      rw [show (i : ℤ) + m = i + ((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
      exact kf_thm134b_odd (𝐐 : K⸨X⸩) hQ hQ1 (i := i) (by omega) (m + 1)
  · -- ℓ = 4, s = 2m + 1
    rw [kf_ite_neg (by omega)]
    exact kf_T_zero 4 (2 * m + 1) (2 * i + 1) (by rw [k4]; push_cast; omega)

/-- **Theorem 136 (b)** (v141): both columns (`kf_thm136b_even`, `kf_thm136b_odd`).

Scope: in `K⸨X⸩` with `Q = s²`, `ℓ = 1, …, 4`, all `s, i ≥ 0`, `T_ℓ[s, κ]` the grouped coefficient
of the rule (`kf_T`), the table `(g, α, β)` as `kf_gab`.

[formalises: v141 Theorem 136 (b)] -/
theorem kf_thm136b (ℓ s i : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    (kf_T ℓ s (2 * i) = if (s + ℓ) % 2 = 1 then
      (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
        (𝐐 ^ ((i : ℤ) ^ 2 - i) * ((kf_gab 𝐐 ℓ s).2.1 * kf_K 𝐐 i 0 +
          (kf_gab 𝐐 ℓ s).2.2 * kf_Jm 𝐐 i 0) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i))
    else 0) ∧
    (kf_T ℓ s (2 * i + 1) = if (s + ℓ) % 2 = 0 then
      (-1) ^ s * 𝐐 ^ (kf_gab 𝐐 ℓ s).1 / ((𝐐 : K⸨X⸩); 𝐐)_s *
        (𝐐 ^ ((i : ℤ) ^ 2) * ((kf_gab 𝐐 ℓ s).2.1 * kf_Ko 𝐐 i 0 +
          (kf_gab 𝐐 ℓ s).2.2 * kf_Ko 𝐐 i 1) / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1))
    else 0) :=
  ⟨kf_thm136b_even ℓ s i hℓ1 hℓ, kf_thm136b_odd ℓ s i hℓ1 hℓ⟩

/-! ## Theorem 136 (a): summability and grouping -/

lemma kf_isBase : V73.IsBase (𝐐 : K⸨X⸩) 2 := Qt_eq2 (K := K) ▸ isBase_Qt

lemma kf_Lam_T (κ : ℤ) : Lam uZ (1 * LaurentPolynomial.T κ) = uZ (K := K) (-κ) := by
  have h := Lam_CT (uZ (K := K)) 1 κ
  simpa using h

/-- **Theorem 136 (a)** (v141): for `k = 4`, the exponent of every term of the rule for
`F₁(4, ℓ)` is `≤ 0` in `s` (`E ≥ 0` in `Q`), the terms form a summable family, and
`R_{4,ℓ} = Σ_{s,κ≥0} T_ℓ[s, κ]·u_{−κ}` as a sum over `ℕ × ℕ`.

Scope: in `K⸨X⸩` with `Q = s²`, every `ℓ`; `R_{4,ℓ}` is `ruleB 2 ℓ 1` (Rule.lean), its terms
`ruleBt`, the exponent `expo` (`−expo = 2E`, the formula for `E` is `theorem141_a`, which this
specialises to `K' = 2`), `T_ℓ[s, κ]` is `kf_T`. "Only finitely many terms below a bound" is used
in the form of summability.

[formalises: v141 Theorem 136 (a)] -/
theorem kf_thm136a (ℓ : ℕ) :
    (∀ (e : ℕ → ℕ) (j : ℤ), j ≤ cN ℓ 0 e 2 → expo ℓ 0 2 e j ≤ 0) ∧
    Summable (ruleBt (K := K) (K' := 2) ℓ 1) ∧
    HasSum (fun p : ℕ × ℕ ↦ kf_T (K := K) ℓ p.1 p.2 * uZ (-(p.2 : ℤ))) (ruleB 2 ℓ 1) := by
  refine ⟨fun e j hj ↦ (theorem141_a (K := K) 2 ℓ 1).2.1 0 (by norm_num) e j hj,
    (theorem141_a (K := K) 2 ℓ 1).2.2.2.1, ?_⟩
  have h := ruleB_group (K := K) 2 ℓ 1
  let g : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hg : Function.Injective g := fun a b h ↦ by
    simp only [g, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  rw [← hg.hasSum_iff] at h
  · refine h.congr_fun fun p ↦ ?_
    simp only [Function.comp_apply, g, kf_Lam_T, kf_T]
  · rintro ⟨a, b⟩ hx
    rw [Tgen_eq_zero, zero_mul]
    intro ⟨h1, h2⟩
    exact hx ⟨(a.toNat, b.toNat), by simp only [g, Prod.mk.injEq]; omega⟩

/-! ## Theorem 136 (c): the collapse -/

/-- The terms of `𝔏₁, …, 𝔏₄`. -/
noncomputable def kf_Lx (j i : ℕ) : K⸨X⸩ :=
  match j with
  | 1 => 𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_K 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i) * uZ (-((2 * i : ℕ) : ℤ))
  | 2 => 𝐐 ^ ((i : ℤ) ^ 2 - i) * kf_Jm 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i) *
      uZ (-((2 * i : ℕ) : ℤ))
  | 3 => 𝐐 ^ ((i : ℤ) ^ 2) * kf_Ko 𝐐 i 0 / ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1) *
      uZ (-((2 * i + 1 : ℕ) : ℤ))
  | 4 => 𝐐 ^ ((i : ℤ) ^ 2) * (kf_Ko 𝐐 i 1 - (1 + 𝐐) * kf_Ko 𝐐 i 0) /
      ((𝐐 : K⸨X⸩); 𝐐)_(2 * i + 1) * uZ (-((2 * i + 1 : ℕ) : ℤ))
  | _ => 0

/-- The lattice sums `𝔏_j = Σ_i (term)`, `j = 1, …, 4`. -/
noncomputable def kf_frakL (j : ℕ) : K⸨X⸩ := ∑' i : ℕ, kf_Lx (K := K) j i

lemma kf_v_div_u (x : K⸨X⸩) (n : ℕ) (u : K⸨X⸩) (hu : Valued.v u ≤ 1) :
    Valued.v (x / ((𝐐 : K⸨X⸩); 𝐐)_n * u) ≤ Valued.v x := by
  rw [map_mul, map_div₀, kf_isBase.v_poch, div_one]
  exact mul_le_of_le_one_right' hu

lemma kf_Lx_summable (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ 4) : Summable (kf_Lx (K := K) j) := by
  have hB := kf_isBase (K := K)
  refine hB.summable 3 fun i ↦ ?_
  have hK := kf_lemmaP113b hB i (i - 3)
  have hc1 : 3 * ((i : ℤ) - 3) ≤ (i : ℤ) ^ 2 - 3 * i := by nlinarith [sq_nonneg ((i : ℤ) - 3)]
  have hc2 : 6 * ((i : ℤ) - 3) ≤ 2 * (i : ℤ) ^ 2 - 4 * i - 1 := by
    nlinarith [sq_nonneg (2 * (i : ℤ) - 5)]
  have h1 := (hK.1 hc1).1
  have h2 := (hK.1 hc1).2
  have h3 := (hK.2 hc2).1
  have h4 := (hK.2 hc2).2
  have hu := fun z ↦ v_uZ_le_one (K := K) z
  have hJ : kf_Jm 𝐐 (i : ℤ) 0 = kf_K 𝐐 i 0 - kf_K 𝐐 i 1 := by
    rw [kf_relA _ sL2_ne_zero (by omega)]; ring
  interval_cases j <;> unfold kf_Lx <;> refine (kf_v_div_u _ _ _ (hu _)).trans ?_
  · exact h1
  · rw [hJ, mul_sub]; exact Valuation.map_sub_le _ h1 h2
  · exact h3
  · rw [mul_sub, show 𝐐 ^ ((i : ℤ) ^ 2) * ((1 + 𝐐) * kf_Ko 𝐐 i 0) =
      (1 + 𝐐) * (𝐐 ^ ((i : ℤ) ^ 2) * kf_Ko 𝐐 i 0) by ring]
    refine Valuation.map_sub_le _ h4 ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (kf_b1_add (map_one _).le
      (hB.v_pow_le_one 1 |>.trans_eq' (by rw [pow_one])))).trans h3

lemma kf_Lt_summable (ℓ j : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (hj1 : 1 ≤ j) (hj : j ≤ 4) :
    Summable (fun s : ℕ ↦ kf_Lt (𝐐 : K⸨X⸩) ℓ j s / ((𝐐 : K⸨X⸩); 𝐐)_s) := by
  have hB := kf_isBase (K := K)
  refine hB.summable 10 fun s ↦ ?_
  have hP := kf_lemmaP113a hB ℓ s hℓ1 hℓ (s - 10) (by nlinarith [sq_nonneg ((s : ℤ) - 4)])
  have h1 : Valued.v (1 + 𝐐 : K⸨X⸩) ≤ 1 :=
    kf_b1_add (map_one _).le (hB.v_pow_le_one 1 |>.trans_eq' (by rw [pow_one]))
  rw [map_div₀, hB.v_poch, div_one, kf_Lt, mul_assoc, map_mul, map_pow, Valuation.map_neg,
    map_one, one_pow, one_mul]
  have h0 : Valued.v (𝐐 ^ (kf_gab 𝐐 ℓ s).1 * (0 : K⸨X⸩)) ≤ exp (-(2 * ((s : ℤ) - 10))) := by
    rw [mul_zero, map_zero]; exact zero_le
  interval_cases j <;> simp only [kf_coef] <;> split_ifs
  · exact hP.1
  · exact h0
  · exact hP.2
  · exact h0
  · rw [mul_add, show 𝐐 ^ (kf_gab 𝐐 ℓ s).1 * ((1 + 𝐐) * (kf_gab 𝐐 ℓ s).2.2) =
      (1 + 𝐐) * (𝐐 ^ (kf_gab 𝐐 ℓ s).1 * (kf_gab 𝐐 ℓ s).2.2) by ring]
    refine Valuation.map_add_le _ hP.1 ?_
    rw [map_mul]; exact (mul_le_of_le_one_left' h1).trans hP.2
  · exact h0
  · exact hP.2
  · exact h0

lemma kf_split_even (ℓ s i : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    kf_T ℓ s (2 * i) * uZ (-((2 * i : ℕ) : ℤ)) =
      kf_Lt (𝐐 : K⸨X⸩) ℓ 1 s / ((𝐐 : K⸨X⸩); 𝐐)_s * kf_Lx 1 i +
        kf_Lt (𝐐 : K⸨X⸩) ℓ 2 s / ((𝐐 : K⸨X⸩); 𝐐)_s * kf_Lx 2 i := by
  rw [kf_thm136b_even ℓ s i hℓ1 hℓ]
  simp only [kf_Lt, kf_coef, kf_Lx]
  split_ifs <;> ring

lemma kf_split_odd (ℓ s i : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    kf_T ℓ s (2 * i + 1) * uZ (-((2 * i + 1 : ℕ) : ℤ)) =
      kf_Lt (𝐐 : K⸨X⸩) ℓ 3 s / ((𝐐 : K⸨X⸩); 𝐐)_s * kf_Lx 3 i +
        kf_Lt (𝐐 : K⸨X⸩) ℓ 4 s / ((𝐐 : K⸨X⸩); 𝐐)_s * kf_Lx 4 i := by
  rw [kf_thm136b_odd ℓ s i hℓ1 hℓ]
  simp only [kf_Lt, kf_coef, kf_Lx]
  split_ifs <;> ring

/-- `ℕ × ℕ ⊕ ℕ × ℕ ≃ ℕ × ℕ`, `(s, i) ↦ (s, 2i)`, resp. `(s, 2i + 1)`. -/
def kf_evod : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ :=
  (Equiv.prodSumDistrib ℕ ℕ ℕ).symm.trans (Equiv.prodCongr (Equiv.refl ℕ) Equiv.natSumNatEquivNat)

/-- **Theorem 136 (c)** (v141), the collapse: for `k = 4` and `ℓ = 1, …, 4` the sixteen series
`Λ_{ℓ,j}` and the four lattice sums `𝔏_j` converge, and
`R_{4,ℓ} = Λ_{ℓ,1}𝔏₁ + Λ_{ℓ,2}𝔏₂ + Λ_{ℓ,3}𝔏₃ + Λ_{ℓ,4}𝔏₄`.

Scope: in `K⸨X⸩` with `Q = s²`; `R_{4,ℓ}` is `ruleB 2 ℓ 1`, `u_j` is `uZ`, `Λ_{ℓ,j}` is
`kf_Lam` (the single sums over `s` with `coef_{ℓ,j}(s)`, `0` outside the column), `𝔏_j` is
`kf_frakL` (terms `kf_Lx`). The equivalent form with `h_κ(ℓ)` is not stated separately.

[formalises: v141 Theorem 136 (c)] -/
theorem kf_thm136c (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      HasSum (fun s : ℕ ↦ kf_Lt (𝐐 : K⸨X⸩) ℓ j s / ((𝐐 : K⸨X⸩); 𝐐)_s) (kf_Lam 𝐐 ℓ j) ∧
      HasSum (kf_Lx (K := K) j) (kf_frakL j)) ∧
    ruleB 2 ℓ 1 = kf_Lam 𝐐 ℓ 1 * kf_frakL 1 + kf_Lam 𝐐 ℓ 2 * kf_frakL 2 +
      kf_Lam 𝐐 ℓ 3 * kf_frakL 3 + kf_Lam 𝐐 ℓ 4 * kf_frakL 4 := by
  have hc : ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      HasSum (fun s : ℕ ↦ kf_Lt (𝐐 : K⸨X⸩) ℓ j s / ((𝐐 : K⸨X⸩); 𝐐)_s) (kf_Lam 𝐐 ℓ j) ∧
      HasSum (kf_Lx (K := K) j) (kf_frakL j) := fun j hj1 hj ↦
    ⟨(kf_Lt_summable ℓ j hℓ1 hℓ hj1 hj).hasSum, (kf_Lx_summable j hj1 hj).hasSum⟩
  refine ⟨hc, ?_⟩
  have hp : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → HasSum (fun p : ℕ × ℕ ↦
      kf_Lt (𝐐 : K⸨X⸩) ℓ j p.1 / ((𝐐 : K⸨X⸩); 𝐐)_p.1 * kf_Lx j p.2)
      (kf_Lam 𝐐 ℓ j * kf_frakL j) := fun j hj1 hj ↦
    (hc j hj1 hj).1.mul_of_nonarchimedean (hc j hj1 hj).2
  have hE := ((hp 1 le_rfl (by norm_num)).add (hp 2 (by norm_num) (by norm_num))).congr_fun
    fun p : ℕ × ℕ ↦ kf_split_even ℓ p.1 p.2 hℓ1 hℓ
  have hO := ((hp 3 (by norm_num) (by norm_num)).add (hp 4 (by norm_num) le_rfl)).congr_fun
    fun p : ℕ × ℕ ↦ kf_split_odd ℓ p.1 p.2 hℓ1 hℓ
  set G : ℕ × ℕ → K⸨X⸩ := fun p ↦ kf_T ℓ p.1 p.2 * uZ (-(p.2 : ℤ)) with hG
  have h1 : HasSum ((G ∘ kf_evod) ∘ Sum.inl) _ := hE.congr_fun fun p ↦ by
    simp [G, kf_evod]
  have h2 : HasSum ((G ∘ kf_evod) ∘ Sum.inr) _ := hO.congr_fun fun p ↦ by
    simp [G, kf_evod]
  have hS := kf_evod.hasSum_iff.mp (h1.sum h2)
  rw [(kf_thm136a ℓ).2.2.unique hS]
  ring

end MockTheta.K4
