module

public import MockTheta.N72Check330
public import MockTheta.N25T270
public import MockTheta.N72Vig10G
public import QSeries.ClassNumber.OddThetaProduct
import Mathlib.Tactic

/-!
# The identity behind v247 Theorem 270 (1) for small `D` (kernel check)

For `D ≡ 3 (mod 8)`, `D < 97`:
`3c_D(F₁₀) = 3Σ_y H(D − 10y²) + 2(5p₂(D) − p₁(D))` (`n72_T270_lt`), where `p₁(D)`, `p₂(D)` count
the odd positive solutions of `2n₁² + 2n₂² + 2n₃² + 5n₄² = D` and `2n₁² + 5n₂² + 10n₃² + 10n₄² = D`
(`QSeries.ClassNumber.oddCount`). The class numbers are computed by `hurwitzFast`, the sums cut
to `√D`-boxes (`n72_tcF_eq`, `n72_tcG_eq`, `QSeries.ClassNumber.oddCount_eq_sqrt`). This is the
finite part of the valence argument of `MockTheta.N72T270`.
-/

@[expose] public section

open Finset

namespace MockTheta.N72

open MockTheta.N25 MockTheta.Z4 QSeries.ClassNumber

/-- `3H(k)` by the fast formula (`0` at `k = 0`). -/
def n72_tcH3 (k : ℕ) : ℚ := if k = 0 then 0 else 3 * hurwitzFast k

/-- `3c_D(F₁₀)` with fast class numbers and the Pell points in the box `j ≤ 2√D`, `m ≤ 3√D`. -/
def n72_tcF (D : ℕ) : ℚ :=
  ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D), n72_tcH3 ((D - 5 * j ^ 2) / 2) +
    ∑ p ∈ ((Icc (1 : ℤ) (2 * Nat.sqrt D)) ×ˢ (Icc (1 : ℤ) (3 * Nat.sqrt D))).filter
      (fun p : ℤ × ℤ ↦ 5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ) ∧ p.1 % 2 = 1 ∧ 2 * p.2 < 3 * p.1),
      ((5 * p.1 - 3 * p.2 : ℤ) : ℚ) / 2

/-- `Σ_y H(D − 10y²)` with fast class numbers and `|y| ≤ √D`. -/
def n72_tcG (D : ℕ) : ℚ :=
  ∑ y ∈ (Icc (-(Nat.sqrt D : ℤ)) (Nat.sqrt D)).filter (fun y ↦ 10 * y.natAbs ^ 2 ≤ D),
    hurwitzFast (D - 10 * y.natAbs ^ 2)

/-- The odd-solution count in the `√D`-box. -/
def n72_tcP (a1 a2 a3 a4 D : ℕ) : ℕ :=
  (((range (Nat.sqrt D + 1) ×ˢ range (Nat.sqrt D + 1)) ×ˢ
    (range (Nat.sqrt D + 1) ×ˢ range (Nat.sqrt D + 1))).filter fun v ↦
    v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
      a1 * v.1.1 ^ 2 + a2 * v.1.2 ^ 2 + a3 * v.2.1 ^ 2 + a4 * v.2.2 ^ 2 = D).card

/-- The checked predicate. -/
def n72_T270ok (D : ℕ) : Prop :=
  D % 8 = 3 → n72_tcF D = 3 * n72_tcG D +
    2 * (5 * (n72_tcP 2 5 10 10 D : ℚ) - (n72_tcP 2 2 2 5 D : ℚ))

instance (D : ℕ) : Decidable (n72_T270ok D) := by unfold n72_T270ok; infer_instance

set_option maxRecDepth 100000 in
lemma n72_ct270_0 : ∀ r < 6, n72_T270ok (8 * r + 3) := by decide +kernel

set_option maxRecDepth 100000 in
lemma n72_ct270_1 : ∀ r < 6, n72_T270ok (8 * r + 51) := by decide +kernel

/-! ## The fast forms -/

/-- `3H(k) = z4_H3 k` by the fast formula. -/
lemma n72_z4H3_eq_fast (k : ℕ) : z4_H3 k = n72_tcH3 k := by
  unfold n72_tcH3
  split_ifs with h
  · subst h; simp [z4_H3, z4_red]
  · have h1 := n72_n25H_eq_fast (k : ℤ)
    rw [n25_H] at h1
    simp only [show (0 : ℤ) < k by omega, ↓reduceIte, show ¬ ((k : ℤ) ≤ 0) by omega,
      Int.toNat_natCast] at h1
    linarith

/-- `3H(k) = z4_H3 k` for `k > 0`. -/
lemma n72_z4H3_eq_hurwitz {k : ℕ} (hk : 0 < k) : z4_H3 k = 3 * hurwitzH k := by
  rw [n72_z4H3_eq_fast, n72_tcH3, hurwitzH_eq_fast]
  simp [hk.ne']

lemma n72_le_sqrt_of_sq_le {n D : ℕ} (h : n ^ 2 ≤ D) : n ≤ Nat.sqrt D := Nat.le_sqrt'.2 h

lemma n72_tcF_eq {D : ℕ} (hD : 0 < D) : n25_F10 D = n72_tcF D := by
  rw [n25_F10, n25_e_F10hol, n25_e_F10non, n72_tcF]
  congr 1
  · exact sum_congr rfl fun j _ ↦ n72_z4H3_eq_fast _
  · congr 1
    ext ⟨j, m⟩
    rw [n25_e_mem_pell]
    simp only [mem_filter, mem_product, mem_Icc]
    have hs := Nat.lt_succ_sqrt' D
    have hs1 : 1 ≤ Nat.sqrt D := Nat.le_sqrt'.2 (by omega)
    set s := Nat.sqrt D
    constructor
    · rintro ⟨h, hj, hjo, hm, hjm⟩
      have hj2 : j ≤ 2 * (s : ℤ) := by
        by_contra hc
        push Not at hc
        have h1 : 2 * (s : ℤ) + 1 ≤ j := by omega
        have h2 : (D : ℤ) < ((s : ℤ) + 1) ^ 2 := by exact_mod_cast hs
        have hs1' : (1 : ℤ) ≤ s := by exact_mod_cast hs1
        nlinarith
      exact ⟨⟨⟨by omega, hj2⟩, ⟨by omega, by omega⟩⟩, h, hjo, hjm⟩
    · rintro ⟨⟨⟨hj, -⟩, ⟨hm, -⟩⟩, h, hjo, hjm⟩
      exact ⟨h, by omega, hjo, by omega, hjm⟩

lemma n72_tcG_eq (D : ℕ) : n72_tbA D = n72_tcG D := by
  rw [n72_tbA, n72_tcG]
  have hset : n72_tbYs D =
      (Icc (-(Nat.sqrt D : ℤ)) (Nat.sqrt D)).filter (fun y ↦ 10 * y.natAbs ^ 2 ≤ D) := by
    ext y
    simp only [n72_tbYs, mem_filter, mem_Icc]
    have hsD : Nat.sqrt D ≤ D := Nat.sqrt_le_self D
    constructor
    · rintro ⟨-, h⟩
      have : y.natAbs ≤ Nat.sqrt D := n72_le_sqrt_of_sq_le (by omega)
      exact ⟨⟨by omega, by omega⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
  rw [hset]
  exact sum_congr rfl fun y _ ↦ hurwitzH_eq_fast _

lemma n72_tcP_eq {a1 a2 a3 a4 : ℕ} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4)
    (D : ℕ) : oddCount a1 a2 a3 a4 D = n72_tcP a1 a2 a3 a4 D :=
  oddCount_eq_sqrt h1 h2 h3 h4 D

/-- **The identity for `D < 97`** (kernel check): for `D ≡ 3 (mod 8)`,
`3c_D(F₁₀) = 3Σ_y H(D − 10y²) + 2(5p₂(D) − p₁(D))`. -/
theorem n72_T270_lt {D : ℕ} (hD : D < 97) (h8 : D % 8 = 3) :
    n25_F10 D = 3 * n72_tbA D +
      2 * (5 * (oddCount 2 5 10 10 D : ℚ) - (oddCount 2 2 2 5 D : ℚ)) := by
  rw [n72_tcF_eq (by omega), n72_tcG_eq, n72_tcP_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), n72_tcP_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨r, hr⟩ : ∃ r, D = 8 * r + 3 := ⟨D / 8, by omega⟩
  subst hr
  by_cases hr6 : r < 6
  · exact n72_ct270_0 r hr6 h8
  · have h := n72_ct270_1 (r - 6) (by omega) (by omega)
    rwa [show 8 * (r - 6) + 51 = 8 * r + 3 by omega] at h

end MockTheta.N72
