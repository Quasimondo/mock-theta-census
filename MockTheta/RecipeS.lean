module

public import MockTheta.RecipeR
import Mathlib.Tactic

/-!
# v213: the recipe (S) and its duality (Lemma P254)

The recipe (S) of v45 §1 (v213, notation): for `D = A + y ≠ 0`,
`S(t, h) = (1/h)Σ_{m≥3} φ_m t^m/m! + Σ_{m≥1} ℓ_m t^m/m! − h/24 −
Σ_{k≥1} B_{2k}h^{2k−1}/(2k)!·Σ_{m≥0} p_{2k+m−2}(y)t^m/m!`, `φ_m = −p_{m−2}(y)`, `ℓ₁ = B + y/2`,
`ℓ_m = ½p_{m−1}(y)`, and `a_j(A, B; y)` is the coefficient of `h^j` in `⟨e^{S}⟩`,
`⟨t^{2m}⟩ = (2m − 1)!!(h/D)^m`. Both recipes are formal Gaussian integrals of the same shape
(`fgauss`), so `cR` is one too.
-/

@[expose] public section

open Complex PowerSeries

noncomputable section

namespace MockTheta.V213

open MockTheta.V190

/-- The formal Gaussian integral: the coefficient of `τ^j` in `⟨e^{χ(X)/τ}·Σ_k amp_k(X)τ^k⟩`
with `⟨X^{2m}⟩ = (2m − 1)!!·(τ/D)^m`, `⟨X^{2m+1}⟩ = 0`, for `χ` of order at least `3`. -/
def fgauss (χ : ℂ⟦X⟧) (amp : ℕ → ℂ⟦X⟧) (D : ℂ) (j : ℕ) : ℂ :=
  ∑ x ∈ lapIdx j, coeff (2 * x.2.2) (χ ^ x.2.1 * amp x.1) / x.2.1.factorial *
    ((2 * x.2.2 - 1).doubleFactorial : ℂ) / D ^ x.2.2

lemma cR_eq_fgauss (y0 : ℂ) (j : ℕ) : cR y0 j = fgauss (chiR y0) (ampR y0) (PhiPP y0) j := rfl

/-- `(1/h)·Σ_{m≥3} φ_m t^m/m!`, `φ_m = −p_{m−2}(y)` (without the factor `1/h`). -/
def chiS (y : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun m ↦ if m < 3 then 0 else -pN (m - 2) y / m.factorial

/-- `Σ_{m≥1} ℓ_m t^m/m!`, `ℓ₁ = B + y/2`, `ℓ_m = ½p_{m−1}(y)`. -/
def a0S (B y : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else
    ((if m = 1 then B else 0) + pN (m - 1) y / 2) / m.factorial

/-- The coefficient of `h^m` in `−h/24 − Σ_{k≥1} B_{2k}h^{2k−1}/(2k)!·Σ_p p_{2k+p−2}(y)t^p/p!`. -/
def qS (y : ℂ) (m : ℕ) : ℂ⟦X⟧ :=
  C (if m = 1 then -1 / 24 else 0) +
    C (if m % 2 = 1 then -bc ((m + 1) / 2) else 0) * PS y (m - 1)

/-- The coefficient of `h^k` of `exp(Σ ℓ_m t^m/m! + Σ_m q_m(t)h^m)`. -/
def ampS (B y : ℂ) (k : ℕ) : ℂ⟦X⟧ := expS (a0S B y) * eRecA (qS y) k

/-- **The recipe (S)**: `a_j(A, B; y)`. -/
def aS (A B y : ℂ) (j : ℕ) : ℂ := fgauss (chiS y) (ampS B y) (A + y) j

/-! ### Lemma P254: the duality `y ↦ −1 − y` -/

lemma pN_zero (y : ℂ) : pN 0 y = y := by simp [pN, dN_zero_right]

lemma pN_one (y : ℂ) : pN 1 y = y + y ^ 2 := by
  have h : dN 1 1 = 1 := by simp [dN, DN, Finset.sum_range_succ]
  simp [pN, Finset.sum_range_succ, dN_zero_right, h]

lemma pN_neg_deriv {n : ℕ} {c : ℂ} (h : ∀ y, pN n (-1 - y) = c * pN n y) (y : ℂ) :
    pN' n (-1 - y) = -c * pN' n y := by
  have h1 : HasDerivAt (fun y ↦ pN n (-1 - y)) (pN' n (-1 - y) * (-1)) y := by
    exact (hasDerivAt_pN n (-1 - y)).comp y ((hasDerivAt_id' y).const_sub (-1))
  have h2 : HasDerivAt (fun y ↦ pN n (-1 - y)) (c * pN' n y) y := by
    simp only [h]; exact (hasDerivAt_pN n y).const_mul c
  have := h1.unique h2
  linear_combination -this

/-- `Li_{−n}(1/x) = (−1)^{n+1}Li_{−n}(x)`: `p_n(−1 − y) = (−1)^{n+1}p_n(y)` for `n ≥ 1`. -/
lemma pN_neg (n : ℕ) : ∀ y, pN (n + 1) (-1 - y) = (-1) ^ n * pN (n + 1) y := by
  induction n with
  | zero => intro y; rw [pN_one, pN_one]; ring
  | succ n ih =>
    intro y
    rw [pN_succ, pN_succ, pN_neg_deriv ih y]
    ring

lemma pN_neg' (n : ℕ) (hn : n ≠ 0) (y : ℂ) : pN n (-1 - y) = -(-1) ^ n * pN n y := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [pN_neg]; ring

lemma chiS_neg (y : ℂ) : chiS (-1 - y) = -rescale (-1 : ℂ) (chiS y) := by
  ext m
  simp only [chiS, coeff_mk, map_neg, coeff_rescale]
  split_ifs with h
  · simp
  · rw [pN_neg' _ (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]; ring

lemma a0S_neg (B y : ℂ) : a0S (1 / 2 - B) (-1 - y) = rescale (-1 : ℂ) (a0S B y) := by
  ext m
  simp only [a0S, coeff_mk, coeff_rescale]
  rcases m with _ | _ | m
  · simp
  · simp [pN_zero]; ring
  · simp only [show m + 1 + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 1 by omega, ite_false,
      show m + 1 + 1 - 1 = m + 1 by omega, pN_neg]
    ring

lemma bc_one : bc 1 = 1 / 12 := by
  simp [bc, bernoulli_two]; norm_num

lemma qS_neg (y : ℂ) (m : ℕ) : qS (-1 - y) m = C ((-1) ^ m) * rescale (-1 : ℂ) (qS y m) := by
  ext p
  simp only [qS, map_add, map_mul, coeff_C_mul, rescale_C', coeff_C, coeff_rescale, PS, coeff_mk]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, rfl⟩
  · have h1 : m ≠ 1 := by omega
    have h2 : m % 2 ≠ 1 := by omega
    simp [h1, h2]
  · have h2 : (2 * r + 1) % 2 = 1 := by omega
    have h3 : 2 * r + 1 - 1 = 2 * r := by omega
    simp only [h2, ite_true, h3, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    by_cases h0 : r = 0 ∧ p = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp [pN_zero, bc_one]; ring
    · rw [pN_neg' _ (by omega)]
      have hp : (-1 : ℂ) ^ (2 * r + p) = (-1) ^ p := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hp]
      by_cases h1 : r = 0
      · subst h1
        have : p ≠ 0 := by omega
        simp [this]
        ring
      · have h1' : 2 * r + 1 ≠ 1 := by omega
        simp only [h1', ite_false]
        split_ifs <;> ring

lemma eRecA_scale (c : ℂ) (q : ℕ → ℂ⟦X⟧) (k : ℕ) :
    eRecA (fun m ↦ C (c ^ m) * q m) k = C (c ^ k) * eRecA q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [eRecA_zero]
    · rw [eRecA_succ, eRecA_succ, smul_eq_C_mul, smul_eq_C_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [smul_eq_C_mul, smul_eq_C_mul, ih (k - i) (by omega),
        show k + 1 = (i + 1) + (k - i) by omega, pow_add]
      simp only [map_mul, map_pow]
      ring

lemma ampS_neg (B y : ℂ) (k : ℕ) :
    ampS (1 / 2 - B) (-1 - y) k = C ((-1) ^ k) * rescale (-1 : ℂ) (ampS B y k) := by
  rw [ampS, ampS, a0S_neg, expS_rescale,
    show qS (-1 - y) = fun m ↦ C ((-1) ^ m) * rescale (-1 : ℂ) (qS y m) from funext (qS_neg y),
    eRecA_scale, ← rescale_eRecA, map_mul]
  ring

lemma fgauss_neg (χ : ℂ⟦X⟧) (amp : ℕ → ℂ⟦X⟧) (D : ℂ) (j : ℕ) :
    fgauss (-rescale (-1 : ℂ) χ) (fun k ↦ C ((-1) ^ k) * rescale (-1 : ℂ) (amp k)) (-D) j =
      (-1) ^ j * fgauss χ amp D j := by
  rw [fgauss, fgauss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨k, l, m⟩ := x
  have hidx : m + k = j + l := (Finset.mem_filter.1 hx).2
  simp only
  have hc : coeff (2 * m) ((-rescale (-1 : ℂ) χ) ^ l * (C ((-1) ^ k) * rescale (-1 : ℂ) (amp k))) =
      (-1) ^ (l + k) * coeff (2 * m) (χ ^ l * amp k) := by
    rw [show (-rescale (-1 : ℂ) χ) ^ l * (C ((-1) ^ k) * rescale (-1 : ℂ) (amp k)) =
        C ((-1) ^ (l + k)) * rescale (-1 : ℂ) (χ ^ l * amp k) by
      rw [neg_pow, map_mul, map_pow, pow_add, map_mul]
      simp only [map_pow, map_neg, map_one]
      ring, coeff_C_mul, coeff_rescale, pow_mul, neg_one_sq, one_pow, one_mul]
  have hs : (-1 : ℂ) ^ (l + k) = (-1) ^ j * (-1) ^ m := by
    have : (-1 : ℂ) ^ (l + k) * (-1) ^ m = (-1) ^ j := by
      rw [← pow_add, show l + k + m = j + 2 * l by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        mul_one]
    rw [← this, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  have hneg : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hc, hs, neg_pow D]
  set c := coeff (2 * m) (χ ^ l * amp k)
  rw [show (-1) ^ j * (-1) ^ m * c / (l.factorial : ℂ) * ((2 * m - 1).doubleFactorial : ℂ) /
      ((-1) ^ m * D ^ m) = ((-1) ^ m * ((-1) ^ j * c / l.factorial *
        (2 * m - 1).doubleFactorial)) / ((-1) ^ m * D ^ m) by ring,
    mul_div_mul_left _ _ hneg]
  ring

/-- **Lemma P254** (the duality of the formal recipe): `a_j(1 − A, ½ − B; −1 − y) =
(−1)^j·a_j(A, B; y)` for all `A, B, y` and every `j`.

[formalises: v213 Lemma P254]

Scope: `a_j(A, B; y)` is the recipe (S) as defined here (`aS`); for `A + y = 0` both sides are the
values of the formula with `D^{−m} = 0` (Lean's `x/0 = 0`), so no hypothesis is needed. -/
theorem lemmaP254 (A B y : ℂ) (j : ℕ) :
    aS (1 - A) (1 / 2 - B) (-1 - y) j = (-1) ^ j * aS A B y j := by
  rw [aS, aS, chiS_neg, show 1 - A + (-1 - y) = -(A + y) by ring,
    show ampS (1 / 2 - B) (-1 - y) = fun k ↦ C ((-1) ^ k) * rescale (-1 : ℂ) (ampS B y k) from
      funext (ampS_neg B y), fgauss_neg]

end MockTheta.V213
