module

public import MockTheta.N25Defs
import Mathlib.Tactic

/-!
# v235, v244: definitions for the fifth order functions `ψ₀`, `ψ₁`

Coefficient sequences in `ℤ` for Ramanujan's fifth order mock theta functions
`ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n`, `ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n` and for the
Bringmann–Lovejoy–Rolen series `F₁(1, 1; q) = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q; q)_n`,
`F₃(1, 1; q) = Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q; q)_{n−1}` (`docs/addendum-v235.md`,
`docs/addendum-v244.md`):

* `n25_dposPoch n = (−q; q)_n = ∏_{i=1}^{n} (1 + q^i)`, `n25_dnegPoch n = (q; q)_n`;
* `n25_dpsi0`, `n25_dpsi1`, `n25_dF1`, `n25_dF3 : ℤ⟦X⟧`: the four series; the coefficient of
  `q^m` is the finite sum over `n ≤ m` of the coefficients of the terms (the terms with `n > m`
  begin beyond `q^m`); `F₃(1, 1; q)` is indexed by `n − 1 ≥ 0`;
* `n25_dcψ0 n = c(ψ₀; n)`, `n25_dcψ1 n = c(ψ₁; n)`, `n25_dcF1 n = c(F₁(1, 1); n)`,
  `n25_dcF3 n = c(F₃(1, 1); n)`;
* `n25_dFD D = 𝓕(D) = {(x, y) ∈ ℤ² : 15y² − x² = D, y > 0, 0 < x < 3y}` (pairs `(x, y)`; the
  points lie in the box `1 ≤ x ≤ 3D`, `1 ≤ y ≤ D`, `n25_d_mem_FD`);
* `n25_dA0 D`, `n25_dB0 D`: the number of points of `𝓕(D)` with `x ≡ ±1, ±4 (mod 30)`, resp.
  `x ≡ ±11, ±14 (mod 30)`; `n25_dA1 D`, `n25_dB1 D`: the same with `x ≡ ±2, ±7 (mod 30)`, resp.
  `x ≡ ±8, ±13 (mod 30)`.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-! ## The series -/

/-- `(−q; q)_n = ∏_{i=1}^{n} (1 + q^i)`. -/
noncomputable def n25_dposPoch (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 + (X : ℤ⟦X⟧) ^ (i + 1))

/-- `(q; q)_n = ∏_{i=1}^{n} (1 − q^i)`. -/
noncomputable def n25_dnegPoch (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 - (X : ℤ⟦X⟧) ^ (i + 1))

/-- `ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n`. -/
noncomputable def n25_dpsi0 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n + 2).choose 2 * n25_dposPoch n)

/-- `ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n`. -/
noncomputable def n25_dpsi1 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n + 1).choose 2 * n25_dposPoch n)

/-- `F₁(1, 1; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2}(q; q)_n`. -/
noncomputable def n25_dF1 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((-1) ^ n * (X : ℤ⟦X⟧) ^ (n + 1).choose 2 * n25_dnegPoch n)

/-- `F₃(1, 1; q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}(q; q)_{n−1}
= Σ_{n≥0} (−1)^{n+1} q^{(n+1)(n+2)/2}(q; q)_n`. -/
noncomputable def n25_dF3 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1),
    coeff m ((-1) ^ (n + 1) * (X : ℤ⟦X⟧) ^ (n + 2).choose 2 * n25_dnegPoch n)

/-- `c(ψ₀; n)`. -/
noncomputable def n25_dcψ0 (n : ℕ) : ℤ := coeff n n25_dpsi0

/-- `c(ψ₁; n)`. -/
noncomputable def n25_dcψ1 (n : ℕ) : ℤ := coeff n n25_dpsi1

/-- `c(F₁(1, 1); n)`. -/
noncomputable def n25_dcF1 (n : ℕ) : ℤ := coeff n n25_dF1

/-- `c(F₃(1, 1); n)`. -/
noncomputable def n25_dcF3 (n : ℕ) : ℤ := coeff n n25_dF3

/-! ## The fundamental domain of `15y² − x² = D` -/

/-- `𝓕(D) = {(x, y) ∈ ℤ² : 15y² − x² = D, y > 0, 0 < x < 3y}` (in the box `1 ≤ x ≤ 3D`,
`1 ≤ y ≤ D`, which contains all these points: `n25_d_mem_FD`). -/
def n25_dFD (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) (3 * D)) ×ˢ (Icc (1 : ℤ) D)).filter fun p : ℤ × ℤ ↦
    15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) ∧ p.1 < 3 * p.2

lemma n25_d_mem_FD (D : ℕ) (x y : ℤ) : (x, y) ∈ n25_dFD D ↔
    15 * y ^ 2 - x ^ 2 = (D : ℤ) ∧ 0 < y ∧ 0 < x ∧ x < 3 * y := by
  simp only [n25_dFD, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, h2, -⟩, h3, h4⟩
    exact ⟨h3, by omega, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hy : y ≤ y ^ 2 := by nlinarith
    have hD : 6 * y ^ 2 < (D : ℤ) := by nlinarith
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h1, h4⟩

/-- `A₀(D)`: the points of `𝓕(D)` with `x ≡ ±1, ±4 (mod 30)`. -/
def n25_dA0 (D : ℕ) : ℕ := ((n25_dFD D).filter fun p : ℤ × ℤ ↦
  p.1 % 30 = 1 ∨ p.1 % 30 = 4 ∨ p.1 % 30 = 26 ∨ p.1 % 30 = 29).card

/-- `B₀(D)`: the points of `𝓕(D)` with `x ≡ ±11, ±14 (mod 30)`. -/
def n25_dB0 (D : ℕ) : ℕ := ((n25_dFD D).filter fun p : ℤ × ℤ ↦
  p.1 % 30 = 11 ∨ p.1 % 30 = 14 ∨ p.1 % 30 = 16 ∨ p.1 % 30 = 19).card

/-- `A₁(D)`: the points of `𝓕(D)` with `x ≡ ±2, ±7 (mod 30)`. -/
def n25_dA1 (D : ℕ) : ℕ := ((n25_dFD D).filter fun p : ℤ × ℤ ↦
  p.1 % 30 = 2 ∨ p.1 % 30 = 7 ∨ p.1 % 30 = 23 ∨ p.1 % 30 = 28).card

/-- `B₁(D)`: the points of `𝓕(D)` with `x ≡ ±8, ±13 (mod 30)`. -/
def n25_dB1 (D : ℕ) : ℕ := ((n25_dFD D).filter fun p : ℤ × ℤ ↦
  p.1 % 30 = 8 ∨ p.1 % 30 = 13 ∨ p.1 % 30 = 17 ∨ p.1 % 30 = 22).card

end MockTheta.N25
