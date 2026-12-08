module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Words in `T`, `S` and `Σ_m` (Lemma W of v33, Lemma W2 of v37)

The step of the Euclidean algorithm that writes a matrix of `SL₂(ℤ)` (v37) or of `Γ₀(2)` (v33)
as a word in `T = (1 1; 0 1)`, `S = (0 −1; 1 0)` and `Σ_m = S·T^{2m}·S = (−1 0; 2m −1)`, with the
positivity of the linear forms that decides on which side of the cut each `S` is applied.

Matrices are `2 × 2` integer matrices `!![a, b; c, d]` with determinant `1`; `T^n` is
`!![1, n; 0, 1]`. The real variable `x` is in `ℝ`.

* `lemmaW2`: **Lemma W2** (v37), the step and its properties.
* `lemmaW_v33`: **Lemma W** (v33), the step and its properties.

Not done: the iterated words (the lists `n_k, …, n₀` and `m_k, …, m₁`) and the positivity for
the partial products of W2; the one-step statements are what the iterations use.
-/

open Matrix

@[expose] public section

namespace MockTheta

/-- `T^n = (1 n; 0 1)`. -/
def Tpow (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, n; 0, 1]

/-- `S = (0 −1; 1 0)`. -/
def Smat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- `Σ_m = S·T^{2m}·S = (−1 0; 2m −1)`. -/
def Sigma (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 2 * m, -1]

lemma Sigma_eq (m : ℤ) : Sigma m = Smat * Tpow (2 * m) * Smat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sigma, Smat, Tpow]

/-- **Lemma W2** (v37). Let `g = (A B; C D) ∈ SL₂(ℤ)` with `C > 0`, `n = ⌈A/C⌉` and
`g′ = (C, D; nC − A, nD − B)`. Then `g = Tⁿ·S·g′`, `det g′ = 1`, `0 ≤ nC − A < C`, both rows of
`g′` are positive linear forms for `x > −D/C`, and if `nC − A = 0` then `C = 1` and `g′ = T^D`.

[formalises: v37 Lemma W2 (one step)] -/
theorem lemmaW2 (A B C D : ℤ) (hdet : A * D - B * C = 1) (hC : 0 < C) :
    let n : ℤ := ⌈(A : ℚ) / C⌉
    let g' : Matrix (Fin 2) (Fin 2) ℤ := !![C, D; n * C - A, n * D - B]
    !![A, B; C, D] = Tpow n * Smat * g' ∧ g'.det = 1 ∧ 0 ≤ n * C - A ∧ n * C - A < C ∧
      (∀ x : ℝ, -D / C < x → 0 < C * x + D ∧ 0 < (n * C - A : ℤ) * x + (n * D - B : ℤ)) ∧
      (n * C - A = 0 → C = 1 ∧ g' = Tpow D) := by
  intro n g'
  have hCq : (0 : ℚ) < C := by exact_mod_cast hC
  have h1 : (A : ℚ) ≤ n * C := (div_le_iff₀ hCq).mp (Int.le_ceil _)
  have h2 : (n : ℚ) * C < A + C := by
    have h := (lt_div_iff₀ hCq).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one ((A : ℚ) / C)))
    linarith [h, show ((n : ℚ) - 1) * C = n * C - C by ring]
  have hlo : 0 ≤ n * C - A := by
    have : (A : ℚ) ≤ (n * C : ℤ) := by push_cast; exact h1
    have := Int.cast_le.mp this
    omega
  have hhi : n * C - A < C := by
    have : ((n * C : ℤ) : ℚ) < (A + C : ℤ) := by push_cast; exact h2
    have := Int.cast_lt.mp this
    omega
  have hdet' : C * (n * D - B) - D * (n * C - A) = 1 := by linear_combination hdet
  refine ⟨?_, ?_, hlo, hhi, fun x hx ↦ ?_, fun h0 ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [g', Tpow, Smat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [g', det_fin_two_of]
    linear_combination hdet
  · have hCr : (0 : ℝ) < C := by exact_mod_cast hC
    have hpos : 0 < (C : ℝ) * x + D := by
      rw [div_lt_iff₀ hCr] at hx
      linarith
    refine ⟨hpos, ?_⟩
    have hk : (0 : ℝ) ≤ (n * C - A : ℤ) := by exact_mod_cast hlo
    have hid : (C : ℝ) * ((n * C - A : ℤ) * x + (n * D - B : ℤ)) =
        (n * C - A : ℤ) * (C * x + D) + 1 := by
      have : ((C * (n * D - B) - D * (n * C - A) : ℤ) : ℝ) = 1 := by exact_mod_cast hdet'
      push_cast at this ⊢
      linear_combination this
    have : 0 < (C : ℝ) * ((n * C - A : ℤ) * x + (n * D - B : ℤ)) := by
      rw [hid]
      nlinarith
    exact pos_of_mul_pos_right this hCr.le
  · rw [h0, mul_zero, sub_zero] at hdet'
    have hC1 : C = 1 := Int.eq_one_of_mul_eq_one_right hC.le hdet'
    refine ⟨hC1, ?_⟩
    rw [hC1, one_mul] at hdet'
    have h0' : n - A = 0 := by rw [hC1, mul_one] at h0; exact h0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g', Tpow, hC1, h0', hdet']

/-- **Lemma W** (v33). Let `g = (a b; c d) ∈ Γ₀(2)` (`ad − bc = 1`, `c` even) with `c > 0`. Put
`n = ⌊a/c⌋ + 1`, `c₁ = nc − a`, `d₁ = nd − b`, `m = ⌈c/(2c₁)⌉`, `c₂ = 2mc₁ − c`, `d₂ = 2md₁ − d`,
`g′ = (c₁ d₁; c₂ d₂)`. Then `0 < c₁ < c`, `m ≥ 1`, `0 ≤ c₂ < c`, `c₂` is even, `det g′ = 1`
(so `g′ ∈ Γ₀(2)`), `g = Tⁿ·Σ_m·g′` and `T^{−n}·g = (−c₁, −d₁; c, d)` (the two moduli); if
`c₂ = 0` then `g′ = T^{d₁}`; and for real `x`, `cx + d > 0` implies `c₁x + d₁ > 0` and
`c₂x + d₂ > 0`.

[formalises: v33 Lemma W (one step)] -/
theorem lemmaW_v33 (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 0 < c) (heven : Even c) :
    let n : ℤ := ⌊(a : ℚ) / c⌋ + 1
    let c₁ := n * c - a
    let d₁ := n * d - b
    let m : ℤ := ⌈(c : ℚ) / (2 * c₁)⌉
    let c₂ := 2 * m * c₁ - c
    let d₂ := 2 * m * d₁ - d
    let g' : Matrix (Fin 2) (Fin 2) ℤ := !![c₁, d₁; c₂, d₂]
    (0 < c₁ ∧ c₁ < c) ∧ 1 ≤ m ∧ (0 ≤ c₂ ∧ c₂ < c) ∧ Even c₂ ∧ g'.det = 1 ∧
      !![a, b; c, d] = Tpow n * Sigma m * g' ∧ Tpow (-n) * !![a, b; c, d] = !![-c₁, -d₁; c, d] ∧
      (c₂ = 0 → g' = Tpow d₁) ∧
      (∀ x : ℝ, 0 < c * x + d → 0 < c₁ * x + d₁ ∧ 0 < c₂ * x + d₂) := by
  intro n c₁ d₁ m c₂ d₂ g'
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  -- `c` does not divide `a`: otherwise `c ∣ 1`
  have hndvd : ¬ c ∣ a := by
    rintro ⟨k, rfl⟩
    have : c * (k * d - b) = 1 := by linear_combination hdet
    have := Int.eq_one_of_mul_eq_one_right hc.le this
    subst this
    exact absurd heven (by decide)
  have hfl1 : (⌊(a : ℚ) / c⌋ : ℚ) * c ≤ a := (le_div_iff₀ hcq).mp (Int.floor_le _)
  have hfl2 : (a : ℚ) < (⌊(a : ℚ) / c⌋ + 1 : ℚ) * c :=
    (div_lt_iff₀ hcq).mp (Int.lt_floor_add_one _)
  have hc1pos : 0 < c₁ := by
    have : ((a : ℤ) : ℚ) < ((⌊(a : ℚ) / c⌋ + 1) * c : ℤ) := by push_cast; exact hfl2
    have := Int.cast_lt.mp this
    simp only [c₁, n]
    linarith
  have hc1lt : c₁ < c := by
    have : ((⌊(a : ℚ) / c⌋ * c : ℤ) : ℚ) ≤ (a : ℤ) := by push_cast; exact hfl1
    have hle := Int.cast_le.mp this
    have hne : ⌊(a : ℚ) / c⌋ * c ≠ a := fun h ↦ hndvd ⟨_, by rw [← h, mul_comm]⟩
    simp only [c₁, n]
    have := lt_of_le_of_ne hle hne
    linarith
  have hc1q : (0 : ℚ) < 2 * c₁ := by exact_mod_cast (by omega : 0 < 2 * c₁)
  have hm1 : (c : ℚ) ≤ m * (2 * c₁) := (div_le_iff₀ hc1q).mp (Int.le_ceil _)
  have hm2 : (m : ℚ) * (2 * c₁) < c + 2 * c₁ := by
    have h := (lt_div_iff₀ hc1q).mp
      (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one ((c : ℚ) / (2 * c₁))))
    linarith [h, show ((m : ℚ) - 1) * (2 * c₁) = m * (2 * c₁) - 2 * c₁ by ring]
  have hm1' : c ≤ m * (2 * c₁) := by exact_mod_cast hm1
  have hm2' : m * (2 * c₁) < c + 2 * c₁ := by exact_mod_cast hm2
  have hmpos : 1 ≤ m := by
    by_contra h
    push Not at h
    nlinarith
  have hdet1 : c * d₁ - d * c₁ = 1 := by simp only [c₁, d₁]; linear_combination hdet
  have hdet2 : c₁ * d₂ - d₁ * c₂ = 1 := by simp only [c₂, d₂]; linear_combination hdet1
  have hc2lo : 0 ≤ c₂ := by simp only [c₂]; linarith
  have hc2hi : c₂ < c := by
    simp only [c₂]
    rcases eq_or_lt_of_le hmpos with h | h
    · rw [← h]; linarith
    · nlinarith
  refine ⟨⟨hc1pos, hc1lt⟩, hmpos, ⟨hc2lo, hc2hi⟩, ?_, ?_, ?_, ?_, fun h0 ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := heven
    exact ⟨m * c₁ - k, by simp only [c₂]; rw [hk]; ring⟩
  · simp only [g', det_fin_two_of]
    linear_combination hdet2
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g', Tpow, Sigma, Matrix.mul_apply, Fin.sum_univ_two, c₂, d₂, c₁, d₁] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Tpow, Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁] <;> ring
  · rw [h0, mul_zero, sub_zero] at hdet2
    have h11 : c₁ = 1 := Int.eq_one_of_mul_eq_one_right hc1pos.le hdet2
    rw [h11, one_mul] at hdet2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g', Tpow, h11, h0, hdet2]
  · have hcr : (0 : ℝ) < c := by exact_mod_cast hc
    have hc1r : (0 : ℝ) < c₁ := by exact_mod_cast hc1pos
    have hc2r : (0 : ℝ) ≤ c₂ := by exact_mod_cast hc2lo
    have e1 : (c : ℝ) * (c₁ * x + d₁) = c₁ * (c * x + d) + 1 := by
      have : ((c * d₁ - d * c₁ : ℤ) : ℝ) = 1 := by exact_mod_cast hdet1
      push_cast at this
      linear_combination this
    have p1 : 0 < (c₁ : ℝ) * x + d₁ := by
      have : 0 < (c : ℝ) * (c₁ * x + d₁) := by rw [e1]; nlinarith
      exact pos_of_mul_pos_right this hcr.le
    have e2 : (c₁ : ℝ) * (c₂ * x + d₂) = c₂ * (c₁ * x + d₁) + 1 := by
      have : ((c₁ * d₂ - d₁ * c₂ : ℤ) : ℝ) = 1 := by exact_mod_cast hdet2
      push_cast at this
      linear_combination this
    refine ⟨p1, ?_⟩
    have : 0 < (c₁ : ℝ) * (c₂ * x + d₂) := by rw [e2]; nlinarith
    exact pos_of_mul_pos_right this hc1r.le

end MockTheta
