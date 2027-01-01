module

public import MockTheta.N25EBase
public import MockTheta.N25ECount
import Mathlib.Tactic

/-!
# v247 Theorem 270 (2): the Hurwitz parity identity on `D ≡ 3 (mod 8)`, `(D/5) = +1`

`n25_F10 D = 3c_D(F₁₀)` is the right-hand side of the formula of v247 Theorem 270 (1),
`Σ_{j≥1 odd, 5j² < D} 3H((D − 5j²)/2) + Σ_{5j² − 2m² = D, j > 0 odd, 0 < 2m < 3j} (5j − 3m)/2`
(`n25_e_F10hol D + n25_e_F10non D`); that it is three times the `D`-th coefficient of the
holomorphic projection `F₁₀ = π_hol(½θ₂(20τ)ℋ̂(2τ))` is not formalised. It is an integer for every
`D ≡ 3 (mod 8)` (`n25_e_F10_int`).

`n25_HypT270` is the congruence `3c_D(F₁₀) ≡ 3H(D) (mod 2)` of Theorem 270 (1) as a hypothesis
(holomorphic projection and Sturm's theorem). Given it, part (2) (`n25_theorem270_two`): for
`D ≡ 3 (mod 8)`, `D ≡ ±1 (mod 5)`, there is no solution of `5j² − 2m² = D` (already modulo `5`:
`−2m² ≡ 0, 2, 3`), `nh₅(D)` is even, and
`Σ_{j≥1 odd, 5j² < D} 3H((D − 5j²)/2) ≡ H(D) + nh₅(D) (mod 2)`.
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open MockTheta.Z4

/-! ## `3c_D(F₁₀)` -/

/-- The holomorphic part of `3c_D(F₁₀)`: `Σ_{j≥1 odd, 5j² < D} 3H((D − 5j²)/2)`. -/
noncomputable def n25_e_F10hol (D : ℕ) : ℚ :=
  ∑ j ∈ (range (D + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < D), z4_H3 ((D - 5 * j ^ 2) / 2)

/-- The points `(j, m)` with `5j² − 2m² = D`, `j > 0` odd, `0 < 2m < 3j` (they lie in the box
`1 ≤ j ≤ 2D`, `1 ≤ m ≤ 3D`, `n25_e_mem_pell`). -/
def n25_e_pell (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) (2 * D)) ×ˢ (Icc (1 : ℤ) (3 * D))).filter fun p : ℤ × ℤ ↦
    5 * p.1 ^ 2 - 2 * p.2 ^ 2 = (D : ℤ) ∧ p.1 % 2 = 1 ∧ 2 * p.2 < 3 * p.1

/-- The non-holomorphic part of `3c_D(F₁₀)`:
`Σ_{5j² − 2m² = D, j > 0 odd, 0 < 2m < 3j} (5j − 3m)/2`. -/
noncomputable def n25_e_F10non (D : ℕ) : ℚ :=
  ∑ p ∈ n25_e_pell D, ((5 * p.1 - 3 * p.2 : ℤ) : ℚ) / 2

/-- `3c_D(F₁₀)`: the right-hand side of the formula of v247 Theorem 270 (1). -/
noncomputable def n25_F10 (D : ℕ) : ℚ := n25_e_F10hol D + n25_e_F10non D

/-- **v247 Theorem 270 (1)**, the congruence, as a hypothesis: for every `D ≡ 3 (mod 8)`,
`3c_D(F₁₀)` and `3H(D)` are integers and `3c_D(F₁₀) ≡ 3H(D) (mod 2)`. (v247: `3F₁₀ − E_B` is a
modular form of weight `2` on `Γ₀(80)` with character `χ₄₀` by regularised holomorphic
projection; Sturm's theorem modulo `2` on `M₄(Γ₀(160))` and Lemma P336.) -/
def n25_HypT270 : Prop :=
  ∀ D : ℕ, D % 8 = 3 → ∃ a b : ℤ, n25_F10 D = a ∧ z4_H3 D = b ∧ a ≡ b [ZMOD 2]

/-- The box in `n25_e_pell` is no restriction. -/
lemma n25_e_mem_pell {D : ℕ} (j m : ℤ) : (j, m) ∈ n25_e_pell D ↔
    5 * j ^ 2 - 2 * m ^ 2 = D ∧ 0 < j ∧ j % 2 = 1 ∧ 0 < m ∧ 2 * m < 3 * j := by
  simp only [n25_e_pell, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩
    exact ⟨h5, by omega, h6, by omega, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h6 : 4 * m ^ 2 < 9 * j ^ 2 := by nlinarith
    have h7 : j ≤ j ^ 2 := by nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h3, h5⟩

/-- No solutions of `5j² − 2m² = D` for `D ≡ ±1 (mod 5)`: `−2m² ≡ 0, 3, 2 (mod 5)`. -/
lemma n25_e_no_pell {D : ℕ} (h5 : D % 5 = 1 ∨ D % 5 = 4) (j m : ℤ) :
    5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ) := by
  intro h
  have := n25_e_sq_mod5 m
  omega

lemma n25_e_pell_empty {D : ℕ} (h5 : D % 5 = 1 ∨ D % 5 = 4) : n25_e_pell D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨j, m⟩ h
  exact n25_e_no_pell h5 j m ((n25_e_mem_pell j m).1 h).1

/-! ## Integrality -/

lemma n25_e_sum_int {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, ∃ m : ℤ, f i = m) :
    ∃ a : ℤ, ∑ i ∈ s, f i = a := by
  choose! g hg using h
  exact ⟨∑ i ∈ s, g i, by rw [Int.cast_sum]; exact sum_congr rfl hg⟩

/-- The terms of the holomorphic part: `(D − 5j²)/2 ≡ 3 (mod 4)` for `D ≡ 3 (mod 8)`, `j` odd,
`5j² < D`. -/
lemma n25_e_half_mod {D j : ℕ} (h8 : D % 8 = 3) (hj : j % 2 = 1) (hlt : 5 * j ^ 2 < D) :
    (D - 5 * j ^ 2) / 2 % 4 = 3 := by
  obtain ⟨w, hw⟩ := n25_e_odd_sq hj
  omega

lemma n25_e_F10hol_int {D : ℕ} (h8 : D % 8 = 3) : ∃ a : ℤ, n25_e_F10hol D = a := by
  refine n25_e_sum_int _ _ fun j hj ↦ ?_
  rw [mem_filter] at hj
  obtain ⟨m, hm, -⟩ := z4_H3_mod (n25_e_half_mod h8 hj.2.1 hj.2.2)
  exact ⟨m, hm⟩

lemma n25_e_F10non_int {D : ℕ} (h8 : D % 8 = 3) : ∃ a : ℤ, n25_e_F10non D = a := by
  refine n25_e_sum_int _ _ fun p hp ↦ ?_
  obtain ⟨j, m⟩ := p
  rw [n25_e_mem_pell] at hp
  obtain ⟨hE, -, hj, -, -⟩ := hp
  have hm : m % 2 = 1 := by
    obtain ⟨j', rfl⟩ : ∃ j', j = 2 * j' + 1 := ⟨j / 2, by omega⟩
    obtain ⟨w, hw⟩ := Int.even_mul_succ_self j'
    obtain ⟨m', rfl | rfl⟩ := Int.even_or_odd' m
    · have : (D : ℤ) = 8 * (5 * w - m' ^ 2) + 5 := by linear_combination -hE + 20 * hw
      omega
    · omega
  obtain ⟨t, ht⟩ : ∃ t, 5 * j - 3 * m = 2 * t := ⟨(5 * j - 3 * m) / 2, by omega⟩
  exact ⟨t, by rw [ht]; push_cast; ring⟩

/-- The integrality claim of v247 Theorem 270 (1): the right-hand side `3c_D(F₁₀)` is an integer
for every `D ≡ 3 (mod 8)`. -/
theorem n25_e_F10_int {D : ℕ} (h8 : D % 8 = 3) : ∃ a : ℤ, n25_F10 D = a := by
  obtain ⟨a, ha⟩ := n25_e_F10hol_int h8
  obtain ⟨b, hb⟩ := n25_e_F10non_int h8
  exact ⟨a + b, by rw [n25_F10, ha, hb]; push_cast; ring⟩

/-! ## Part (2) -/

/-- **v247 Theorem 270 (2).** For every `D ≡ 3 (mod 8)` with `(D/5) = +1`: `5j² − 2m² = D` has no
solution, so the second sum of `3c_D(F₁₀)` vanishes; `nh₅(D)` is even; and
`Σ_{j≥1 odd, 5j² < D} 3H((D − 5j²)/2) ≡ H(D) + nh₅(D) (mod 2)` (both sides integers).

Scope: `(D/5) = +1` is `D % 5 = 1 ∨ D % 5 = 4`. Given the congruence `3c_D(F₁₀) ≡ 3H(D) (mod 2)`
of part (1) as the hypothesis `n25_HypT270` (holomorphic projection, Sturm's theorem; not
formalised), where `3c_D(F₁₀)` is by definition the right-hand side `n25_F10 D` of the formula of
part (1). The first sum is `n25_e_F10hol D` (over `j ≤ D`; `3H = MockTheta.Z4.z4_H3`), the second
`n25_e_F10non D` over `n25_e_pell D`; `H(D)` is `n25_H`, `nh₅` is `n25_nh5`. The non-existence of
solutions is stated for all `j, m ∈ ℤ` and proved modulo `5` (`−2m² ≡ 0, 2, 3`), not by the
descent of the text; `D ≡ 3 (mod 8)` is not needed for it.
[formalises: v247 Theorem 270 (2, given the congruence of 1)] -/
theorem n25_theorem270_two (hT : n25_HypT270) (D : ℕ) (h8 : D % 8 = 3)
    (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    (∀ j m : ℤ, 5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ)) ∧ n25_e_F10non D = 0 ∧
      (2 : ℤ) ∣ n25_nh5 D ∧
      ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2] := by
  have hnon : n25_e_F10non D = 0 := by rw [n25_e_F10non, n25_e_pell_empty h5, sum_empty]
  have hnh := n25_e_nh5_even h8
  refine ⟨n25_e_no_pell h5, hnon, hnh, ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hT D h8
  rw [n25_F10, hnon, add_zero] at ha
  have h4 : D % 4 = 3 := by omega
  rw [n25_e_H3_eq h4 h5] at hb
  have hb' : 3 * ((z4_red D).card : ℤ) = b := by exact_mod_cast hb
  refine ⟨a, (z4_red D).card, ha, n25_e_H_eq h4 h5, ?_⟩
  have h1 := hab.dvd
  rw [Int.modEq_iff_dvd]
  omega

end MockTheta.N25
