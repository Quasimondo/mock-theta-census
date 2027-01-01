module

public import MockTheta.Z4P336
public import QSeries.Arithmetic.GoldenInt
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# v235, v244, v245, v247: common definitions (integer coefficient sequences)

Coefficient sequences in `ℤ` for the cluster on the tenth order mock theta functions
`φ₁₀(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1}`, `ψ₁₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1}`
(`docs/addendum-v245.md`, `docs/addendum-v247.md`):

* `n25_θ4c n`, `n25_θ3c n`: the coefficients of `θ₄(0, q) = Σ_{k∈ℤ} (−1)^k q^{k²}` and of
  `θ₃(0, q) = Σ_{k∈ℤ} q^{k²}`;
* `n25_phi10`, `n25_psi10 : ℤ⟦X⟧` and `n25_cφ n = c(φ₁₀; n)`, `n25_cψ n = c(ψ₁₀; n)`: the
  series, with `1/(1 − q^k) = Σ_j q^{kj}` (`n25_geom k`) and
  `1/(q; q²)_{n+1} = ∏_{i≤n} 1/(1 − q^{2i+1})` (`n25_invOdd n`); the coefficient of `q^m` is the
  finite sum over `n ≤ m` of the coefficients of the terms (the terms with `n > m` begin beyond
  `q^m`);
* `n25_conv a b n = Σ_{i+j=n} a_i b_j`: the Cauchy product of two sequences;
* `n25_coneSet M`, `n25_cone5 M`: the points `(x, y)` with `x² − 5y² = 4M`, `x > 0`, `|5y| < x`,
  and `Σ (−1)^{⌊x/5⌋}` over them (v245 Lemma P332: `(θ₄φ₁₀)[n] = n25_cone5 (5n + 1)`,
  `(θ₄ψ₁₀)[n] = n25_cone5 (5n − 1)`);
* `n25_H D = H(D)` for `D > 0`: the Hurwitz class number as the weighted number of reduced
  forms, `MockTheta.Z4.z4_H3 D / 3`; `0` for `D ≤ 0` (so `H(0) = −1/12` is not represented; it is
  not needed, the arguments `D − 5y²`, `D − 15y²` that occur are never `0`);
* `n25_nh5 D = Σ_{20k² − x² = D, k > 0, 0 < x < 4k} (5k − x)`, `n25_σχ5 D = Σ_{d∣D} (5/d)d`;
* `n25_d3 m`: the number of divisors `d ≡ 3 (mod 4)` of `m`; `n25_oddPart m`: the odd part;
  `n25_sqTerm M = (−1)^{⌊2s/5⌋}` if `M = s²`, else `0`.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-! ## Theta coefficients and Cauchy products -/

/-- The coefficient of `qⁿ` in `θ₄(0, q) = Σ_{k∈ℤ} (−1)^k q^{k²}`. -/
def n25_θ4c (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 * (-1) ^ n.sqrt else 0

/-- The coefficient of `qⁿ` in `θ₃(0, q) = Σ_{k∈ℤ} q^{k²}`. -/
def n25_θ3c (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- The Cauchy product `Σ_{i+j=n} a_i b_j`. -/
def n25_conv (a b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range (n + 1), a i * b (n - i)

/-! ## The tenth order functions `φ₁₀`, `ψ₁₀` in `ℤ⟦X⟧` -/

/-- `1/(1 − q^k) = Σ_j q^{kj}`. -/
def n25_geom (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun j ↦ if k ∣ j then 1 else 0

/-- `1/(q; q²)_{n+1} = ∏_{i=0}^{n} 1/(1 − q^{2i+1})`. -/
noncomputable def n25_invOdd (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range (n + 1), n25_geom (2 * i + 1)

/-- `φ₁₀(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1}`. -/
noncomputable def n25_phi10 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n + 1).choose 2 * n25_invOdd n)

/-- `ψ₁₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1}`. -/
noncomputable def n25_psi10 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n + 2).choose 2 * n25_invOdd n)

/-- `c(φ₁₀; n)`. -/
noncomputable def n25_cφ (n : ℕ) : ℤ := coeff n n25_phi10

/-- `c(ψ₁₀; n)`. -/
noncomputable def n25_cψ (n : ℕ) : ℤ := coeff n n25_psi10

/-! ## The norm cone of `ℚ(√5)` -/

/-- The points `(x, y)` with `x² − 5y² = 4M`, `x > 0`, `|5y| < x` (they lie in the box
`1 ≤ x ≤ 5M`, `|y| ≤ M`). -/
def n25_coneSet (M : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) (5 * M)) ×ˢ (Icc (-(M : ℤ)) M)).filter fun p : ℤ × ℤ ↦
    p.1 ^ 2 - 5 * p.2 ^ 2 = 4 * (M : ℤ) ∧ |5 * p.2| < p.1

/-- `Σ_{x² − 5y² = 4M, x > 0, |5y| < x} (−1)^{⌊x/5⌋}`. -/
def n25_cone5 (M : ℕ) : ℤ := ∑ p ∈ n25_coneSet M, (-1) ^ (p.1 / 5).natAbs

/-! ## Class numbers and divisor sums -/

/-- The Hurwitz class number `H(D)` for `D > 0` (`0` for `D ≤ 0`). -/
noncomputable def n25_H (D : ℤ) : ℚ := if 0 < D then MockTheta.Z4.z4_H3 D.toNat / 3 else 0

/-- `nh₅(D) = Σ_{20k² − x² = D, k > 0, 0 < x < 4k} (5k − x)` (the points lie in the box
`1 ≤ k ≤ D`, `1 ≤ x ≤ 4D`). -/
def n25_nh5 (D : ℕ) : ℤ :=
  ∑ p ∈ ((Icc (1 : ℤ) D) ×ˢ (Icc (1 : ℤ) (4 * D))).filter
    (fun p : ℤ × ℤ ↦ 20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧ p.2 < 4 * p.1), (5 * p.1 - p.2)

/-- `σ₁^{χ₅}(D) = Σ_{d∣D} (5/d)·d`. -/
def n25_σχ5 (D : ℕ) : ℤ := ∑ d ∈ D.divisors, QSeries.Arithmetic.GoldenInt.chi5 d * d

/-- The number of divisors `d ≡ 3 (mod 4)` of `m`. -/
def n25_d3 (m : ℕ) : ℕ := (m.divisors.filter fun d ↦ d % 4 = 3).card

/-- The odd part of `m`. -/
def n25_oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

/-- `(−1)^{⌊2s/5⌋}` if `M = s²` (`s ≥ 0`), else `0`. -/
def n25_sqTerm (M : ℕ) : ℤ := if IsSquare M then (-1) ^ (2 * M.sqrt / 5) else 0

end MockTheta.N25
