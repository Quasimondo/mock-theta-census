module

public import QSeries.Arithmetic.SqrtNegFive
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# The ring `ℤ[√15]`: units, ideals of norm `M`, the class group, and `15y² − x² = D`

`ℤ[√15] = QuadraticAlgebra ℤ 15 0` (`ω = √15`, `ω² = 15`), the ring of integers of `ℚ(√15)` (its
discriminant `60` is fundamental; Mathlib's `QuadraticAlgebra.Int.isIntegrallyClosed_iff`). Its
class number is `2`, so, as in `SqrtNegFive.lean` for `ℤ[√−5]`, the arithmetic is done with
ideals; unlike there, the unit group `±ε^ℤ`, `ε = 4 + √15`, is infinite. Here:

* `ℤ[√15]` is a Dedekind domain (`instIsDedekindDomain`); `N(x + y√15) = x² − 15y²` (`norm_eq`),
  `Ideal.absNorm (span {γ}) = |N(γ)|` (`absNorm_span`); the isomorphism with Mathlib's `ℤ√15`
  (`toZsqrtd`); the conjugation `conj` and `I · conj(I) = (N(I))` (`mul_map_conj`);
* the units are `±ε^k` (`units_eq`, `isUnit_iff`; all of norm `1`, `norm_unit`), and
  `InDom z` (`y > 0`, `−3y < x ≤ 3y`) is a fundamental domain for their action on the elements of
  negative norm: existence by descent on `y` (`exists_unit_mul_inDom`: multiplication by `ε^{±1}`
  lowers `y` outside the domain), uniqueness because `ε^k`, `k ≥ 1`, maps the domain into
  `x > 3y` (`inDom_unique`); the units themselves come from the descent applied to `u√15`;
* the primes above `p`: for a root `b` of `15` modulo `p`, `primeAbove b` is the kernel of
  `√15 ↦ b`, `ℤ[√15] → ℤ/p`, a prime ideal of norm `p`, and every prime ideal containing `p` is
  `primeAbove (±b)` (`eq_primeAbove`), with `(p) = 𝔭_b 𝔭_{−b}` if `b ≠ −b` (`span_natCast_eq_mul`)
  and `conj(𝔭_b) = 𝔭_{−b}` (`map_conj_primeAbove`); if `15` is not a square modulo `p`, then `p`
  is prime (`prime_natCast`); `2`, `3`, `5` ramify (`primeTwo_mul_self`, `primeThree_mul_self`,
  `primeFive_mul_self`);
* the number `rI M` of ideals of norm `M ≥ 1` is `rD M = Σ_{d∣M} χ₆₀(d)` (`rI_eq_rD`), the
  classical identity `ζ_{ℚ(√15)}(s) = ζ(s)L(s, χ₆₀)`, where `chi = χ₆₀` is the Kronecker symbol
  `(60/·)`, given by residues modulo `60` (`chi_eq_one_iff`, `chi_eq_neg_one_iff`,
  `chi_eq_zero_iff`) and equal to the Jacobi symbol `(15/d)` for odd `d` (`chi_eq_jacobiSym`): a
  prime `p ≠ 2, 3, 5` splits or is inert as `χ₆₀(p) = (15/p)` is `1` or `−1`
  (`exists_sq_eq_fifteen_iff`, `exists_sq_of_chi`, `prime_natCast_of_chi`), so
  `r(pM) = (1 + χ(p))r(M) − χ(p)r(M/p)` (`rI_ramified`, `rI_split`, `rI_inert`);
* the class group: by the pigeonhole principle an ideal `I ≠ 0` contains `α ≠ 0` with
  `|N(α)| < 4N(I)` (`exists_mem_abs_norm_lt`), so `(α) = IJ` with `N(J) ≤ 3`
  (`exists_span_eq_mul`); as norms of elements are `≡ 0, ±1 (mod 5)`, every ideal of norm
  `≡ ±1 (mod 5)` is principal (`exists_eq_span`) and no ideal of norm `≡ ±2 (mod 5)` is
  (`ne_span_of_absNorm`); every ideal `I` is principal or `I𝔭₇` is principal
  (`exists_eq_span_or`, `not_exists_eq_span_iff`), where `𝔭₇ = primeSeven = (7, 1 + √15)` is not
  principal and `𝔭₇² = (8 + √15)`, `𝔭₂𝔭₇ = (1 + √15)`, `𝔭₃𝔭₇ = (6 − √15)`; the product of two
  non-principal ideals is principal (`exists_mul_eq_span`); the primes above a split prime
  `p ≥ 7` are principal iff `p ≡ 1, 11, 49, 59 (mod 60)` and non-principal iff
  `p ≡ ±7, ±17 (mod 60)` (`primeAbove_principal_iff`);
* the equation `15y² − x² = D` for `D ≡ 11, 19 (mod 20)` (in particular `D ≡ 11, 59 (mod 60)`):
  every ideal of norm `D` is `(x + y√15)` for exactly one point `(x, y)` of
  `dom D = {15y² − x² = D, y > 0, −3y < x < 3y}` (`existsUnique_mem_dom`, `domEquiv`,
  `card_dom`, `sum_ideals_eq_sum_dom`), conjugation is `x ↦ −x` (`domEquiv_neg`), and `x ≠ 0`,
  so (`card_fundDomain`) `2·#{15y² − x² = D, y > 0, 0 < x < 3y} = Σ_{d∣D} (15/d)`
  (`domPos D` is this half, `sum_dom` pairs `(x, y)` with `(−x, y)`).

Not covered: the class group as a group (only the statements above about principal and
non-principal ideals); the narrow class group and the genus characters; the identification of
`ℤ[√15]` with the integral closure is Mathlib's and is not restated.
-/

@[expose] public section

noncomputable section

namespace QSeries.Arithmetic.SqrtFifteen

open QuadraticAlgebra

/-- `ℤ[√15]`, `ω² = 15`. -/
abbrev ZSqrt15 : Type := QuadraticAlgebra ℤ 15 0

instance fact_not_square : Fact (¬ IsSquare (discr (15 : ℤ) 0)) := ⟨by
  rw [discr_def]
  rintro ⟨r, hr⟩
  have h1 : -8 < r := by nlinarith
  have h2 : r < 8 := by nlinarith
  interval_cases r <;> omega⟩

instance fact_fundamental : Fact (Int.IsFundamentalDiscr (discr (15 : ℤ) 0)) := ⟨by
  rw [discr_def, Int.isFundamentalDiscr_iff_forall_prime]
  refine ⟨by norm_num, ?_⟩
  rintro p hp ⟨e, he, he'⟩
  have h1 : (p : ℤ) ^ 2 ∣ 60 := ⟨e, by linarith⟩
  have h2 : p ^ 2 ∣ 60 := by exact_mod_cast h1
  have h3 : p ≤ 7 := by
    have := Nat.le_of_dvd (by norm_num) h2
    nlinarith
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)⟩

instance : Ring.HasFiniteQuotients ZSqrt15 := .of_module_finite ℤ _

instance : Infinite ZSqrt15 :=
  Infinite.of_injective (fun n : ℕ ↦ (n : ZSqrt15)) fun a b h ↦ by
    simpa using congrArg QuadraticAlgebra.re h

/-- **`ℤ[√15]` is a Dedekind domain** (it is integrally closed, as `60` is a fundamental
discriminant, and of finite rank over `ℤ`). -/
instance instIsDedekindDomain : IsDedekindDomain ZSqrt15 where

/-! ## Norms -/

/-- The norm `N(x + y√15) = x² − 15y²`. -/
lemma norm_eq (z : ZSqrt15) : z.norm = z.re ^ 2 - 15 * z.im ^ 2 := by
  rw [norm_def]; ring

lemma norm_eq_zero {z : ZSqrt15} : z.norm = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, norm_eq]; simp⟩
  have h2 : z * star z = 0 := by
    rw [← algebraMap_norm_eq_mul_star, h, map_zero]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact h3
  · simpa using congrArg star h3

lemma norm_mk (x y : ℤ) : (⟨x, y⟩ : ZSqrt15).norm = x ^ 2 - 15 * y ^ 2 := norm_eq _

lemma mk_ne_zero {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) : (⟨x, y⟩ : ZSqrt15) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg QuadraticAlgebra.re h0
  have h2 := congrArg QuadraticAlgebra.im h0
  simp only [re_zero, im_zero] at h1 h2
  tauto

lemma int_dvd_iff (n : ℤ) (z : ZSqrt15) : (n : ZSqrt15) ∣ z ↔ n ∣ z.re ∧ n ∣ z.im := by
  rw [← eq_intCast (algebraMap ℤ ZSqrt15) n, algebraMap_dvd_iff]

/-- Norms are `≡ 0, 1 (mod 3)`. -/
lemma norm_emod_three (z : ZSqrt15) : z.norm % 3 = 0 ∨ z.norm % 3 = 1 := by
  rw [norm_eq]
  obtain ⟨q, r, h1, h2, e⟩ : ∃ q r, 0 ≤ r ∧ r < 3 ∧ z.re = 3 * q + r :=
    ⟨z.re / 3, z.re % 3, by omega, by omega, by omega⟩
  have e' : z.re ^ 2 - 15 * z.im ^ 2 = 3 * (3 * q ^ 2 + 2 * q * r - 5 * z.im ^ 2) + r ^ 2 := by
    rw [e]; ring
  rw [e']
  interval_cases r <;> omega

/-- Norms are `≡ 0, 1, 2 (mod 4)`. -/
lemma norm_emod_four (z : ZSqrt15) : z.norm % 4 ≠ 3 := by
  rw [norm_eq]
  obtain ⟨q, r, h1, h2, e⟩ : ∃ q r, 0 ≤ r ∧ r < 2 ∧ z.re = 2 * q + r :=
    ⟨z.re / 2, z.re % 2, by omega, by omega, by omega⟩
  obtain ⟨s, t, h3, h4, e2⟩ : ∃ s t, 0 ≤ t ∧ t < 2 ∧ z.im = 2 * s + t :=
    ⟨z.im / 2, z.im % 2, by omega, by omega, by omega⟩
  have e' : z.re ^ 2 - 15 * z.im ^ 2 =
      4 * (q ^ 2 + q * r - 15 * s ^ 2 - 15 * s * t - 4 * t ^ 2) + (r ^ 2 + t ^ 2) := by
    rw [e, e2]; ring
  rw [e']
  interval_cases r <;> interval_cases t <;> omega

/-- Norms are `≡ 0, ±1 (mod 5)`. -/
lemma norm_emod_five (z : ZSqrt15) : z.norm % 5 = 0 ∨ z.norm % 5 = 1 ∨ z.norm % 5 = 4 := by
  rw [norm_eq]
  obtain ⟨q, r, h1, h2, e⟩ : ∃ q r, 0 ≤ r ∧ r < 5 ∧ z.re = 5 * q + r :=
    ⟨z.re / 5, z.re % 5, by omega, by omega, by omega⟩
  have e' : z.re ^ 2 - 15 * z.im ^ 2 = 5 * (5 * q ^ 2 + 2 * q * r - 3 * z.im ^ 2) + r ^ 2 := by
    rw [e]; ring
  rw [e']
  interval_cases r <;> omega

/-! ## The isomorphism with Mathlib's `ℤ√15` -/

/-- `ℤ[√15] ≃+* ℤ√15` (Mathlib's `Zsqrtd 15`), `x + y√15 ↦ ⟨x, y⟩`. -/
def toZsqrtd : ZSqrt15 ≃+* ℤ√15 where
  toFun z := ⟨z.re, z.im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] lemma toZsqrtd_re (z : ZSqrt15) : (toZsqrtd z).re = z.re := rfl

@[simp] lemma toZsqrtd_im (z : ZSqrt15) : (toZsqrtd z).im = z.im := rfl

@[simp] lemma toZsqrtd_symm_re (w : ℤ√15) : (toZsqrtd.symm w).re = w.re := rfl

@[simp] lemma toZsqrtd_symm_im (w : ℤ√15) : (toZsqrtd.symm w).im = w.im := rfl

lemma toZsqrtd_mk (x y : ℤ) : toZsqrtd ⟨x, y⟩ = ⟨x, y⟩ := rfl

lemma norm_toZsqrtd (z : ZSqrt15) : (toZsqrtd z).norm = z.norm := by
  rw [Zsqrtd.norm, norm_eq, toZsqrtd_re, toZsqrtd_im]; ring

lemma toZsqrtd_star (z : ZSqrt15) : toZsqrtd (star z) = star (toZsqrtd z) := by
  ext <;> simp

/-! ## The unit `ε = 4 + √15` and the fundamental domain -/

/-- The fundamental unit `ε = 4 + √15` (inverse `4 − √15`). -/
def ε : ZSqrt15ˣ where
  val := ⟨4, 1⟩
  inv := ⟨4, -1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

lemma ε_mul (z : ZSqrt15) :
    (ε : ZSqrt15) * z = ⟨4 * z.re + 15 * z.im, z.re + 4 * z.im⟩ := by
  ext <;> simp [ε]; ring

lemma ε_inv_mul (z : ZSqrt15) :
    ((ε⁻¹ : ZSqrt15ˣ) : ZSqrt15) * z = ⟨4 * z.re - 15 * z.im, 4 * z.im - z.re⟩ := by
  ext <;> simp [ε] <;> ring

lemma toZsqrtd_ε : toZsqrtd (ε : ZSqrt15) = ⟨4, 1⟩ := rfl

/-- The norm of a unit is `1` (`x² − 15y² = −1` is impossible modulo `3`). -/
lemma norm_unit (u : ZSqrt15ˣ) : (u : ZSqrt15).norm = 1 := by
  have h := isUnit_iff_norm_isUnit.1 u.isUnit
  rw [Int.isUnit_iff] at h
  have h3 := norm_emod_three (u : ZSqrt15)
  omega

lemma norm_unit_mul (u : ZSqrt15ˣ) (z : ZSqrt15) : ((u : ZSqrt15) * z).norm = z.norm := by
  rw [map_mul, norm_unit, one_mul]

/-- The fundamental domain for the multiplication by the units `±ε^k` on the elements
`x + y√15` of negative norm: `y > 0` and `−3y < x ≤ 3y` (`ε` maps the ray `x = −3y` to
`x = 3y`). -/
def InDom (z : ZSqrt15) : Prop := 0 < z.im ∧ -3 * z.im < z.re ∧ z.re ≤ 3 * z.im

lemma norm_neg_of_inDom {z : ZSqrt15} (h : InDom z) : z.norm < 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [norm_eq]
  nlinarith

lemma exists_zpow_mul_inDom_aux (n : ℕ) : ∀ z : ZSqrt15, z.im.toNat = n → 0 < z.im →
    z.norm < 0 → ∃ k : ℤ, InDom (((ε ^ k : ZSqrt15ˣ) : ZSqrt15) * z) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hn hy hN
  have hN' := hN
  rw [norm_eq] at hN'
  by_cases h1 : 3 * z.im < z.re
  · have h4 : z.re < 4 * z.im := by nlinarith
    obtain ⟨k, hk⟩ := ih (4 * z.im - z.re).toNat (by omega) (((ε⁻¹ : ZSqrt15ˣ) : ZSqrt15) * z)
      (by rw [ε_inv_mul]) (by rw [ε_inv_mul]; simp only; omega) (by rwa [norm_unit_mul])
    refine ⟨k - 1, ?_⟩
    rw [zpow_sub_one, Units.val_mul, mul_assoc]
    exact hk
  by_cases h2 : z.re < -3 * z.im
  · have h4 : -4 * z.im < z.re := by nlinarith
    obtain ⟨k, hk⟩ := ih (z.re + 4 * z.im).toNat (by omega) ((ε : ZSqrt15) * z)
      (by rw [ε_mul]) (by rw [ε_mul]; simp only; omega) (by rwa [norm_unit_mul])
    refine ⟨k + 1, ?_⟩
    rw [zpow_add_one, Units.val_mul, mul_assoc]
    exact hk
  by_cases h3 : z.re = -3 * z.im
  · refine ⟨1, ?_⟩
    rw [zpow_one, ε_mul]
    exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  · exact ⟨0, by rw [zpow_zero, Units.val_one, one_mul]; exact ⟨hy, by omega, by omega⟩⟩

/-- **Fundamental domain, existence**: an element of negative norm has an associate `±ε^k z`
in the fundamental domain. -/
lemma exists_unit_mul_inDom {z : ZSqrt15} (hz : z.norm < 0) :
    ∃ u : ZSqrt15ˣ, (∃ k : ℤ, u = ε ^ k ∨ u = -ε ^ k) ∧ InDom ((u : ZSqrt15) * z) := by
  have hy : z.im ≠ 0 := by
    intro h0
    rw [norm_eq, h0] at hz
    nlinarith [sq_nonneg z.re]
  rcases lt_or_gt_of_ne hy with h | h
  · obtain ⟨k, hk⟩ := exists_zpow_mul_inDom_aux _ (-z) rfl (by simpa using h)
      (by rwa [QuadraticAlgebra.norm_neg])
    refine ⟨-ε ^ k, ⟨k, Or.inr rfl⟩, ?_⟩
    rw [Units.val_neg, neg_mul, ← mul_neg]
    exact hk
  · obtain ⟨k, hk⟩ := exists_zpow_mul_inDom_aux _ z rfl h hz
    exact ⟨ε ^ k, ⟨k, Or.inl rfl⟩, hk⟩

/-- The only point of the fundamental domain of norm `−15` is `√15`. -/
lemma inDom_norm_neg_fifteen {z : ZSqrt15} (h : InDom z) (hN : z.norm = -15) : z = ω := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [norm_eq] at hN
  have hy : z.im = 1 := by nlinarith
  rw [hy] at hN
  have hx : z.re = 0 := by nlinarith
  ext <;> simp [hx, hy]

/-- **The units of `ℤ[√15]` are `±ε^k`**, `k ∈ ℤ`, `ε = 4 + √15`. -/
theorem units_eq (u : ZSqrt15ˣ) : ∃ k : ℤ, u = ε ^ k ∨ u = -ε ^ k := by
  have hω : (ω : ZSqrt15) ≠ 0 := fun h0 ↦ by
    have := congrArg QuadraticAlgebra.im h0
    simp at this
  have hN : ((u : ZSqrt15) * ω).norm = -15 := by
    rw [norm_unit_mul, norm_eq]; simp
  obtain ⟨v, ⟨k, hv⟩, hd⟩ := exists_unit_mul_inDom (z := (u : ZSqrt15) * ω) (by rw [hN]; norm_num)
  have h1 := inDom_norm_neg_fifteen hd (by rw [norm_unit_mul, hN])
  have h2 : v * u = 1 := by
    apply Units.ext
    apply mul_right_cancel₀ hω
    rw [Units.val_mul, mul_assoc, h1, Units.val_one, one_mul]
  have h3 : u = v⁻¹ := eq_inv_of_mul_eq_one_right h2
  refine ⟨-k, ?_⟩
  rcases hv with hv | hv
  · exact Or.inl (by rw [h3, hv, zpow_neg])
  · exact Or.inr (by rw [h3, hv, zpow_neg, inv_neg])

/-- The units as a statement about elements. -/
lemma isUnit_iff (z : ZSqrt15) : IsUnit z ↔
    ∃ k : ℤ, z = ((ε ^ k : ZSqrt15ˣ) : ZSqrt15) ∨ z = -((ε ^ k : ZSqrt15ˣ) : ZSqrt15) := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨k, h | h⟩ := units_eq u
    · exact ⟨k, Or.inl (by rw [h])⟩
    · exact ⟨k, Or.inr (by rw [h, Units.val_neg])⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact Units.isUnit _
    · exact (Units.isUnit _).neg

/-- `ε^k`, `k ≥ 1`, maps the fundamental domain into the region `x > 3y > 0`. -/
lemma pow_succ_mul_of_inDom {z : ZSqrt15} (hz : InDom z) (n : ℕ) :
    0 < (((ε ^ (n + 1) : ZSqrt15ˣ) : ZSqrt15) * z).im ∧
      3 * (((ε ^ (n + 1) : ZSqrt15ˣ) : ZSqrt15) * z).im <
        (((ε ^ (n + 1) : ZSqrt15ˣ) : ZSqrt15) * z).re := by
  obtain ⟨h1, h2, h3⟩ := hz
  induction n with
  | zero =>
    rw [zero_add, pow_one, ε_mul]
    exact ⟨by simp only; omega, by simp only; omega⟩
  | succ n ih =>
    rw [pow_succ', Units.val_mul, mul_assoc, ε_mul]
    exact ⟨by simp only; omega, by simp only; omega⟩

lemma inDom_unique_aux {z w : ZSqrt15} (hz : InDom z) (hw : InDom w) (n : ℕ)
    (h : w = ((ε ^ (n + 1) : ZSqrt15ˣ) : ZSqrt15) * z ∨
      w = -(((ε ^ (n + 1) : ZSqrt15ˣ) : ZSqrt15) * z)) : False := by
  obtain ⟨h1, h2⟩ := pow_succ_mul_of_inDom hz n
  obtain ⟨h3, -, h5⟩ := hw
  rcases h with h | h
  · rw [h] at h5
    omega
  · rw [h, im_neg] at h3
    omega

/-- **Fundamental domain, uniqueness**: two associated elements of the fundamental domain are
equal. -/
lemma inDom_unique {z w : ZSqrt15} (hz : InDom z) (hw : InDom w) (u : ZSqrt15ˣ)
    (h : w = (u : ZSqrt15) * z) : w = z := by
  obtain ⟨k, hk⟩ := units_eq u
  have h' : z = ((u⁻¹ : ZSqrt15ˣ) : ZSqrt15) * w := by
    rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rcases n with _ | n
    · rcases hk with hk | hk
      · rw [h, hk]; simp
      · exfalso
        rw [hk] at h
        have := congrArg QuadraticAlgebra.im h
        simp at this
        have h3 := hz.1
        have h4 := hw.1
        omega
    · exfalso
      refine inDom_unique_aux hz hw n ?_
      rcases hk with hk | hk
      · exact Or.inl (by rw [h, hk, zpow_natCast])
      · exact Or.inr (by rw [h, hk, Units.val_neg, neg_mul, zpow_natCast])
  · rcases n with _ | n
    · rcases hk with hk | hk
      · rw [h, hk]; simp
      · exfalso
        rw [hk] at h
        have := congrArg QuadraticAlgebra.im h
        simp at this
        have h3 := hz.1
        have h4 := hw.1
        omega
    · exfalso
      refine inDom_unique_aux hw hz n ?_
      rcases hk with hk | hk
      · exact Or.inl (by rw [h', hk, zpow_neg, inv_inv, zpow_natCast])
      · exact Or.inr (by rw [h', hk, zpow_neg, inv_neg, inv_inv, Units.val_neg, neg_mul,
          zpow_natCast])

/-! ## Ideals -/

open Ideal

lemma absNorm_span (z : ZSqrt15) : absNorm (span {z}) = z.norm.natAbs := by
  rw [absNorm_span_singleton, Algebra.norm_apply, ← det_toLinearMap_eq_norm]; rfl

lemma absNorm_span_natCast (n : ℕ) : absNorm (span {(n : ZSqrt15)}) = n ^ 2 := by
  rw [absNorm_span, QuadraticAlgebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]

lemma finite_absNorm (M : ℕ) : {I : Ideal ZSqrt15 | absNorm I = M}.Finite :=
  Ring.HasFiniteQuotients.finite_absNorm_eq M

/-- The number of ideals of `ℤ[√15]` of norm `M`. -/
def rI (M : ℕ) : ℕ := {I : Ideal ZSqrt15 | absNorm I = M}.ncard

/-- The ideals of norm `K` inside `Q ≠ 0` are `QJ`, `N(J) = K/N(Q)`. -/
lemma ncard_le {Q : Ideal ZSqrt15} (hQ : Q ≠ ⊥) (K : ℕ) :
    {I : Ideal ZSqrt15 | absNorm I = K ∧ I ≤ Q}.ncard =
      if absNorm Q ∣ K then rI (K / absNorm Q) else 0 := by
  have hq : 0 < absNorm Q := Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hQ)
  have key : ∀ I : Ideal ZSqrt15, I ≤ Q → ∃ J, I = Q * J := fun I h ↦
    Ideal.dvd_iff_le.2 h
  split_ifs with h
  · obtain ⟨L, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hq]
    have e : {I : Ideal ZSqrt15 | absNorm I = absNorm Q * L ∧ I ≤ Q} =
        (fun J ↦ Q * J) '' {J | absNorm J = L} := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hK, hle⟩
        obtain ⟨J, rfl⟩ := key I hle
        rw [map_mul] at hK
        exact ⟨J, Nat.eq_of_mul_eq_mul_left hq hK, rfl⟩
      · rintro ⟨J, hJ, rfl⟩
        exact ⟨by rw [map_mul, hJ], Ideal.mul_le_left⟩
    rw [e, Set.ncard_image_of_injective _ (mul_right_injective₀ hQ)]
    rfl
  · have e : {I : Ideal ZSqrt15 | absNorm I = K ∧ I ≤ Q} = ∅ := by
      ext I
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hK hle
      obtain ⟨J, rfl⟩ := key I hle
      rw [map_mul] at hK
      exact h ⟨_, hK.symm⟩
    rw [e, Set.ncard_empty]

/-! ## The prime ideals above a rational prime -/

/-- The ring homomorphism `ℤ[√15] → ℤ/p`, `√15 ↦ b`, for a root `b` of `15` modulo `p`. -/
def evalHom {p : ℕ} (b : ZMod p) (hb : b * b = 15) : ZSqrt15 →+* ZMod p where
  toFun z := z.re + z.im * b
  map_one' := by simp
  map_mul' x y := by
    simp only [re_mul, im_mul]
    push_cast
    linear_combination (-(x.im : ZMod p) * y.im) * hb
  map_zero' := by simp
  map_add' x y := by
    simp only [re_add, im_add]
    push_cast
    ring

/-- The ideal `𝔭_b = (p, √15 − b)` above `p`, for `b² ≡ 15 (mod p)`: the kernel of
`√15 ↦ b`. -/
def primeAbove {p : ℕ} (b : ZMod p) (hb : b * b = 15) : Ideal ZSqrt15 :=
  RingHom.ker (evalHom b hb)

section primeAbove

variable {p : ℕ} (b : ZMod p) (hb : b * b = 15)

lemma mem_primeAbove (z : ZSqrt15) :
    z ∈ primeAbove b hb ↔ (z.re : ZMod p) + z.im * b = 0 := Iff.rfl

lemma primeAbove_congr {c : ZMod p} (h : b = c) (hc : c * c = 15) :
    primeAbove b hb = primeAbove c hc := by
  subst h; rfl

lemma natCast_mem_primeAbove : (p : ZSqrt15) ∈ primeAbove b hb := by
  rw [mem_primeAbove]; simp

lemma evalHom_surjective : Function.Surjective (evalHom b hb) := fun x ↦ by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(n : ZSqrt15), by simp [evalHom]⟩

lemma absNorm_primeAbove : absNorm (primeAbove b hb) = p := by
  rw [absNorm_eq_natCard, primeAbove,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (evalHom_surjective b hb)).toEquiv,
    Nat.card_zmod]

lemma primeAbove_ne_bot (hp : p ≠ 0) : primeAbove b hb ≠ ⊥ := fun h ↦ by
  have := absNorm_primeAbove b hb
  rw [h, absNorm_bot] at this
  exact hp this.symm

lemma primeAbove_isPrime (hp : p.Prime) : (primeAbove b hb).IsPrime := by
  have := Fact.mk hp
  exact RingHom.ker_isPrime _

lemma primeAbove_isMaximal (hp : p.Prime) : (primeAbove b hb).IsMaximal :=
  (primeAbove_isPrime b hb hp).isMaximal (primeAbove_ne_bot b hb hp.ne_zero)

/-- `𝔭_b ⊆ 𝔮` as soon as `p, √15 − t ∈ 𝔮` for a lift `t` of `b`. -/
lemma primeAbove_le {Q : Ideal ZSqrt15} (hpQ : (p : ZSqrt15) ∈ Q) (t : ℤ)
    (ht : (t : ZMod p) = b) (hQ : (ω - (t : ZSqrt15)) ∈ Q) : primeAbove b hb ≤ Q := by
  intro z hz
  rw [mem_primeAbove, ← ht] at hz
  have h1 : ((z.re + z.im * t : ℤ) : ZMod p) = 0 := by push_cast; exact hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have e : z = (k : ZSqrt15) * (p : ZSqrt15) + (z.im : ZSqrt15) * (ω - (t : ZSqrt15)) := by
    ext
    · simp; linarith
    · simp
  rw [e]
  exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hQ)

/-- **The primes above `p`**: a prime ideal containing `p` is `𝔭_b` or `𝔭_{−b}`. -/
lemma eq_primeAbove (hp : p.Prime) {Q : Ideal ZSqrt15} (hQ : Q.IsPrime)
    (hpQ : (p : ZSqrt15) ∈ Q) :
    Q = primeAbove b hb ∨ Q = primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective b
  have h1 : ((t * t - 15 : ℤ) : ZMod p) = 0 := by
    push_cast; rw [ht, hb]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have e : (ω - (t : ZSqrt15)) * (ω - ((-t : ℤ) : ZSqrt15)) =
      (-k : ZSqrt15) * (p : ZSqrt15) := by
    ext
    · simp; linarith
    · simp
  have hmem : (ω - (t : ZSqrt15)) * (ω - ((-t : ℤ) : ZSqrt15)) ∈ Q := by
    rw [e]; exact Q.mul_mem_left _ hpQ
  rcases hQ.mem_or_mem hmem with h | h
  · exact Or.inl ((primeAbove_isMaximal b hb hp).eq_of_le hQ.ne_top
      (primeAbove_le b hb hpQ t ht h)).symm
  · exact Or.inr ((primeAbove_isMaximal (-b) _ hp).eq_of_le hQ.ne_top
      (primeAbove_le (-b) _ hpQ (-t) (by rw [Int.cast_neg, ht]) h)).symm

end primeAbove

/-- A prime ideal containing `n ≠ 0` contains a prime factor of `n`. -/
lemma exists_prime_mem {Q : Ideal ZSqrt15} (hQ : Q.IsPrime) {n : ℕ} (hn : n ≠ 0)
    (h : (n : ZSqrt15) ∈ Q) : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q : ZSqrt15) ∈ Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h1 : n = 1
  · subst h1
    exact absurd (Q.eq_top_of_isUnit_mem h (by simp)) hQ.ne_top
  have hq : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hn hm
  have hmem : (n.minFac : ZSqrt15) * (m : ZSqrt15) ∈ Q := by
    rw [← Nat.cast_mul, ← hm]; exact h
  rcases hQ.mem_or_mem hmem with h2 | h2
  · exact ⟨_, hq, Nat.minFac_dvd n, h2⟩
  · have hlt : m < n := by
      conv_rhs => rw [hm]
      exact lt_mul_left (Nat.pos_of_ne_zero hm0) hq.one_lt
    obtain ⟨q, hq', hqm, hqQ⟩ := ih m hlt hm0 h2
    exact ⟨q, hq', hqm.trans (Dvd.intro_left _ hm.symm), hqQ⟩

/-- A nonzero prime ideal whose norm is divisible by `p` contains `p`. -/
lemma natCast_mem_of_dvd_absNorm {p : ℕ} (hp : p.Prime) {Q : Ideal ZSqrt15} (hQ : Q.IsPrime)
    (hQ0 : Q ≠ ⊥) (h : p ∣ absNorm Q) : (p : ZSqrt15) ∈ Q := by
  obtain ⟨q, hq, -, hqQ⟩ := exists_prime_mem hQ (absNorm_eq_zero_iff.not.2 hQ0) (absNorm_mem Q)
  have h1 : absNorm Q ∣ q ^ 2 := by
    rw [← absNorm_span_natCast]
    exact absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem Q).2 hqQ)
  have h2 : p ∣ q := hp.dvd_of_dvd_pow (h.trans h1)
  rwa [(Nat.prime_dvd_prime_iff_eq hp hq).1 h2]

/-- An ideal whose norm is divisible by `p` lies in a prime ideal containing `p`. -/
lemma exists_isPrime_le {p : ℕ} (hp : p.Prime) (I : Ideal ZSqrt15) (hI : I ≠ ⊥)
    (h : p ∣ absNorm I) : ∃ Q : Ideal ZSqrt15, Q.IsPrime ∧ (p : ZSqrt15) ∈ Q ∧ I ≤ Q := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ I hu =>
    rw [Ideal.isUnit_iff] at hu
    rw [hu, absNorm_top] at h
    exact absurd (Nat.dvd_one.1 h) hp.ne_one
  | h₃ I Q hI0 hQ ih =>
    rw [map_mul] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · have hQ' : Q.IsPrime := (Ideal.prime_iff_isPrime hQ.ne_zero).1 hQ
      exact ⟨Q, hQ', natCast_mem_of_dvd_absNorm hp hQ' hQ.ne_zero h1, Ideal.mul_le_left⟩
    · obtain ⟨Q', h2, h3, h4⟩ := ih hI0 h1
      exact ⟨Q', h2, h3, Ideal.mul_le_right.trans h4⟩

/-- An ideal whose norm is divisible by `p` lies in `𝔭_b` or in `𝔭_{−b}`. -/
lemma le_primeAbove {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15)
    (I : Ideal ZSqrt15) (h : p ∣ absNorm I) :
    I ≤ primeAbove b hb ∨ I ≤ primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  by_cases hI : I = ⊥
  · rw [hI]; exact Or.inl bot_le
  obtain ⟨Q, hQ, hpQ, hle⟩ := exists_isPrime_le hp I hI h
  rcases eq_primeAbove b hb hp hQ hpQ with rfl | rfl
  · exact Or.inl hle
  · exact Or.inr hle

/-! ## The recursion for the number of ideals of norm `pM` -/

/-- If `15` is not a square modulo `p`, an element whose norm is divisible by `p` is divisible
by `p`. -/
lemma natCast_dvd_of_dvd_norm {p : ℕ} (hp : p.Prime) (h : ∀ b : ZMod p, b * b ≠ 15)
    {z : ZSqrt15} (hz : (p : ℤ) ∣ z.norm) : (p : ZSqrt15) ∣ z := by
  have := Fact.mk hp
  rw [norm_eq] at hz
  have h1 : (z.re : ZMod p) ^ 2 - 15 * (z.im : ZMod p) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hz
    push_cast at this
    exact this
  have h2 : (z.im : ZMod p) = 0 := by
    by_contra hne
    refine h ((z.re : ZMod p) / z.im) ?_
    field_simp
    linear_combination h1
  have h3 : (z.re : ZMod p) = 0 := by
    rw [h2] at h1
    simpa using h1
  rw [← Int.cast_natCast, int_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2⟩

/-- **Inert primes**: if `15` is not a square modulo `p`, then `p` is prime in `ℤ[√15]`. -/
lemma prime_natCast {p : ℕ} (hp : p.Prime) (h : ∀ b : ZMod p, b * b ≠ 15) :
    Prime (p : ZSqrt15) := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have := congrArg QuadraticAlgebra.re h0
    simp only [re_natCast, re_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  · rw [isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_natCast, Int.isUnit_iff] at hu
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    rcases hu with hu | hu <;> nlinarith
  · have h1 : (p : ℤ) ∣ a.norm * b.norm := by
      rw [← map_mul]
      have := map_dvd QuadraticAlgebra.norm hab
      rw [QuadraticAlgebra.norm_natCast] at this
      exact (dvd_pow_self _ two_ne_zero).trans this
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h1 with h2 | h2
    · exact Or.inl (natCast_dvd_of_dvd_norm hp h h2)
    · exact Or.inr (natCast_dvd_of_dvd_norm hp h h2)

/-- Inert: `r(pM) = r(M/p)` if `p ∣ M`, else `0`. -/
lemma rI_inert {p : ℕ} (hp : p.Prime) (h : ∀ b : ZMod p, b * b ≠ 15) (M : ℕ) :
    rI (p * M) = if p ∣ M then rI (M / p) else 0 := by
  have hP := prime_natCast hp h
  have hPI : (span {(p : ZSqrt15)}).IsPrime := (span_singleton_prime hP.ne_zero).2 hP
  have hbot : span {(p : ZSqrt15)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]; exact hP.ne_zero
  have e : {I : Ideal ZSqrt15 | absNorm I = p * M} =
      {I : Ideal ZSqrt15 | absNorm I = p * M ∧ I ≤ span {(p : ZSqrt15)}} := by
    ext I
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    by_cases hI : I = ⊥
    · rw [hI]; exact bot_le
    obtain ⟨Q, hQ, hpQ, hle⟩ := exists_isPrime_le hp I hI (h ▸ dvd_mul_right p M)
    have : span {(p : ZSqrt15)} = Q :=
      (hPI.isMaximal hbot).eq_of_le hQ.ne_top ((span_singleton_le_iff_mem Q).2 hpQ)
    rw [this]; exact hle
  rw [rI, e, ncard_le hbot, absNorm_span_natCast]
  have hp0 := hp.pos
  by_cases hd : p ∣ M
  · obtain ⟨L, rfl⟩ := hd
    rw [ite_eq_left (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _),
      ite_eq_left (dvd_mul_right _ _), sq, Nat.mul_div_mul_left _ _ hp0,
      Nat.mul_div_cancel_left _ hp0]
  · rw [ite_eq_right hd, ite_eq_right (fun h ↦ hd ?_)]
    rw [sq] at h
    exact (Nat.mul_dvd_mul_iff_left hp0).1 h

/-- Ramified (`15` has the single root `b = −b` modulo `p`): `r(pM) = r(M)`. -/
lemma rI_ramified {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15) (hbb : -b = b)
    (M : ℕ) : rI (p * M) = rI M := by
  have e : {I : Ideal ZSqrt15 | absNorm I = p * M} =
      {I : Ideal ZSqrt15 | absNorm I = p * M ∧ I ≤ primeAbove b hb} := by
    ext I
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    rcases le_primeAbove hp b hb I (h ▸ dvd_mul_right p M) with h1 | h1
    · exact h1
    · rwa [primeAbove_congr (-b) _ hbb hb] at h1
  rw [rI, e, ncard_le (primeAbove_ne_bot b hb hp.ne_zero), absNorm_primeAbove,
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]

/-- `𝔭_b ∩ 𝔭_{−b} = (p)` for `b ≠ −b`. -/
lemma primeAbove_inf {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15) (hbb : -b ≠ b) :
    primeAbove b hb ⊓ primeAbove (-b) ((neg_mul_neg b b).trans hb) =
      span {(p : ZSqrt15)} := by
  have := Fact.mk hp
  refine le_antisymm (fun z hz ↦ ?_) (le_inf ?_ ?_)
  · obtain ⟨h1, h2⟩ := hz
    rw [SetLike.mem_coe, mem_primeAbove] at h1 h2
    have h3 : (z.im : ZMod p) * (b - -b) = 0 := by linear_combination h1 - h2
    have h4 : (z.im : ZMod p) = 0 :=
      (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 (Ne.symm hbb))
    have h5 : (z.re : ZMod p) = 0 := by
      rw [h4] at h1
      simpa using h1
    rw [mem_span_singleton, ← Int.cast_natCast, int_dvd_iff]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h5,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4⟩
  · exact (span_singleton_le_iff_mem _).2 (natCast_mem_primeAbove b hb)
  · exact (span_singleton_le_iff_mem _).2 (natCast_mem_primeAbove (-b) _)

/-- Split (`15` has two roots `±b` modulo `p`): `r(pM) = 2r(M) − r(M/p)` (the last term only
if `p ∣ M`). -/
lemma rI_split {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15) (hbb : -b ≠ b) (M : ℕ) :
    (rI (p * M) : ℤ) = 2 * rI M - if p ∣ M then (rI (M / p) : ℤ) else 0 := by
  have hb' : -b * -b = 15 := (neg_mul_neg b b).trans hb
  set S := {I : Ideal ZSqrt15 | absNorm I = p * M}
  set A := {I : Ideal ZSqrt15 | absNorm I = p * M ∧ I ≤ primeAbove b hb}
  set B := {I : Ideal ZSqrt15 | absNorm I = p * M ∧ I ≤ primeAbove (-b) hb'}
  have hU : S = A ∪ B := by
    ext I
    simp only [S, A, B, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    rcases le_primeAbove hp b hb I (h ▸ dvd_mul_right p M) with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩
  have hI : A ∩ B =
      {I : Ideal ZSqrt15 | absNorm I = p * M ∧ I ≤ span {(p : ZSqrt15)}} := by
    ext I
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [← primeAbove_inf hp b hb hbb, le_inf_iff]
    tauto
  have hfA : A.Finite := (finite_absNorm (p * M)).subset fun _ h ↦ h.1
  have hfB : B.Finite := (finite_absNorm (p * M)).subset fun _ h ↦ h.1
  have hbot : span {(p : ZSqrt15)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    intro h0
    have := congrArg QuadraticAlgebra.re h0
    simp only [re_natCast, re_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have hc := Set.ncard_union_add_ncard_inter A B hfA hfB
  rw [← hU, hI, ncard_le (primeAbove_ne_bot b hb hp.ne_zero),
    ncard_le (primeAbove_ne_bot (-b) hb' hp.ne_zero) (p * M), ncard_le hbot,
    absNorm_primeAbove, absNorm_primeAbove, absNorm_span_natCast,
    ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos] at hc
  have hp0 := hp.pos
  have hS : S.ncard = rI (p * M) := rfl
  rw [hS] at hc
  by_cases hd : p ∣ M
  · obtain ⟨L, rfl⟩ := hd
    rw [ite_eq_left (by rw [sq, ← mul_assoc]; exact dvd_mul_right _ _), sq,
      Nat.mul_div_mul_left _ _ hp0, Nat.mul_div_cancel_left _ hp0] at hc
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp0]
    omega
  · rw [ite_eq_right (fun h ↦ hd ((Nat.mul_dvd_mul_iff_left hp0).1 (by rwa [sq] at h)))] at hc
    rw [ite_eq_right hd]; omega


/-! ## The character `χ₆₀` and `r(M) = Σ_{d∣M} χ₆₀(d)` -/

open GoldenInt (chi5 chi5_mul chi5_of_mod)

/-- The quadratic character modulo `12` (the Kronecker symbol `(12/d)`): `1` for
`d ≡ ±1 (mod 12)`, `−1` for `d ≡ ±5 (mod 12)`, `0` if `d` is not prime to `6`. -/
def chi12 (d : ℕ) : ℤ :=
  if d % 12 = 1 ∨ d % 12 = 11 then 1 else if d % 12 = 5 ∨ d % 12 = 7 then -1 else 0

lemma chi12_mul (a b : ℕ) : chi12 (a * b) = chi12 a * chi12 b := by
  unfold chi12
  rw [Nat.mul_mod]
  have ha := Nat.mod_lt a (by norm_num : 12 > 0)
  have hb := Nat.mod_lt b (by norm_num : 12 > 0)
  generalize a % 12 = x at *
  generalize b % 12 = y at *
  interval_cases x <;> interval_cases y <;> simp

/-- The quadratic character `χ₆₀ = χ₁₂χ₅` of `ℚ(√15)` (the Kronecker symbol `(60/d)`): `1` for
`d ≡ ±1, ±7, ±11, ±17 (mod 60)`, `−1` for `d ≡ ±13, ±19, ±23, ±29 (mod 60)`, `0` if `d` is not
prime to `30` (`chi_eq_one_iff`, `chi_eq_neg_one_iff`, `chi_eq_zero_iff`). -/
def chi (d : ℕ) : ℤ := chi12 d * chi5 d

lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  rw [chi, chi, chi, chi12_mul, chi5_mul]; ring

lemma chi_mod (d : ℕ) : chi (d % 60) = chi d := by
  rw [chi, chi, chi12, chi12, chi5, chi5, Nat.mod_mod_of_dvd d (by norm_num : 12 ∣ 60),
    Nat.mod_mod_of_dvd d (by norm_num : 5 ∣ 60)]

lemma chi_eq_one_iff (d : ℕ) : chi d = 1 ↔
    d % 60 = 1 ∨ d % 60 = 7 ∨ d % 60 = 11 ∨ d % 60 = 17 ∨ d % 60 = 43 ∨ d % 60 = 49 ∨
      d % 60 = 53 ∨ d % 60 = 59 := by
  have h := Nat.mod_lt d (by norm_num : 60 > 0)
  rw [← chi_mod d]
  generalize d % 60 = r at h ⊢
  interval_cases r <;> decide

lemma chi_eq_neg_one_iff (d : ℕ) : chi d = -1 ↔
    d % 60 = 13 ∨ d % 60 = 19 ∨ d % 60 = 23 ∨ d % 60 = 29 ∨ d % 60 = 31 ∨ d % 60 = 37 ∨
      d % 60 = 41 ∨ d % 60 = 47 := by
  have h := Nat.mod_lt d (by norm_num : 60 > 0)
  rw [← chi_mod d]
  generalize d % 60 = r at h ⊢
  interval_cases r <;> decide

lemma chi_eq_zero_iff (d : ℕ) : chi d = 0 ↔ d % 2 = 0 ∨ d % 3 = 0 ∨ d % 5 = 0 := by
  have h := Nat.mod_lt d (by norm_num : 60 > 0)
  rw [← chi_mod d, ← Nat.mod_mod_of_dvd d (by norm_num : 2 ∣ 60),
    ← Nat.mod_mod_of_dvd d (by norm_num : 3 ∣ 60), ← Nat.mod_mod_of_dvd d (by norm_num : 5 ∣ 60)]
  generalize d % 60 = r at h ⊢
  interval_cases r <;> decide

/-- `χ₆₀(d)` is the Jacobi symbol `(15/d)` for odd `d`. -/
lemma chi_eq_jacobiSym {d : ℕ} (hd : Odd d) : chi d = jacobiSym 15 d := by
  rw [jacobiSym.mod_right 15 hd, ← chi_mod d, show 4 * (15 : ℤ).natAbs = 60 by norm_num]
  have h := Nat.mod_lt d (by norm_num : 60 > 0)
  have h2 : d % 60 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd d (by norm_num : 2 ∣ 60)]
    exact Nat.odd_iff.1 hd
  generalize d % 60 = r at h h2 ⊢
  interval_cases r <;> first | omega | (norm_num [chi, chi12, chi5])

/-- `Σ_{d∣M} χ₆₀(d)` (`0` for `M = 0`). -/
def rD (M : ℕ) : ℤ := ∑ d ∈ M.divisors, chi d

lemma rD_mul_prime {p : ℕ} (hp : p.Prime) {M : ℕ} (hM : M ≠ 0) :
    rD (p * M) = (1 + chi p) * rD M - chi p * (if p ∣ M then rD (M / p) else 0) :=
  SqrtNegFive.sum_divisors_mul_prime chi_mul hp hM

/-- For odd `M`, `Σ_{d∣M} χ₆₀(d) = Σ_{d∣M} (15/d)` with the Jacobi symbol. -/
lemma rD_eq_sum_jacobiSym {M : ℕ} (hM : Odd M) : rD M = ∑ d ∈ M.divisors, jacobiSym 15 d :=
  Finset.sum_congr rfl fun _ hd ↦ chi_eq_jacobiSym (hM.of_dvd_nat (Nat.dvd_of_mem_divisors hd))

section legendre

variable {p : ℕ} [Fact p.Prime]

/-- `(15/p) = χ₆₀(p)` for an odd prime `p`. -/
lemma legendreSym_fifteen (h2 : p ≠ 2) : legendreSym p 15 = chi p := by
  rw [jacobiSym.legendreSym.to_jacobiSym, chi_eq_jacobiSym ((Fact.out : p.Prime).odd_of_ne_two h2)]

lemma intCast_fifteen_ne_zero (h3 : p ≠ 3) (h5 : p ≠ 5) : ((15 : ℤ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have h' : p ∣ 3 * 5 := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul Fact.out).1 h' with h'' | h''
  · exact h3 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).1 h'')
  · exact h5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).1 h'')

/-- `15` is a square modulo the prime `p ≠ 2, 3, 5` iff `χ₆₀(p) = 1`. -/
lemma exists_sq_eq_fifteen_iff (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    (∃ b : ZMod p, b * b = 15) ↔ chi p = 1 := by
  rw [← legendreSym_fifteen h2, legendreSym.eq_one_iff p (intCast_fifteen_ne_zero h3 h5)]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by push_cast; exact hb.symm⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by rw [← hb]; push_cast; rfl⟩

lemma chi_eq_one_or (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) : chi p = 1 ∨ chi p = -1 := by
  rw [← legendreSym_fifteen h2]
  exact legendreSym.eq_one_or_neg_one p (intCast_fifteen_ne_zero h3 h5)

/-- The two roots `±b` of `15` modulo a prime `p ≠ 2, 3, 5` are different. -/
lemma neg_ne_self_of_sq (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) {b : ZMod p}
    (hb : b * b = 15) : -b ≠ b := fun h ↦ by
  have hp : p.Prime := Fact.out
  have h2b : (2 : ZMod p) * b = 0 := by linear_combination -h
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h'
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h'
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hb0 : b = 0 := (mul_eq_zero.1 h2b).resolve_left h20
  rw [hb0, mul_zero] at hb
  refine intCast_fifteen_ne_zero h3 h5 ?_
  push_cast
  exact hb.symm

end legendre

lemma rI_one : rI 1 = 1 := by
  rw [rI, show {I : Ideal ZSqrt15 | absNorm I = 1} = {⊤} by ext; simp [absNorm_eq_one_iff],
    Set.ncard_singleton]

/-- `2` is ramified: `r(2M) = r(M)`. -/
lemma rI_two (M : ℕ) : rI (2 * M) = rI M :=
  rI_ramified Nat.prime_two (1 : ZMod 2) (by decide) (by decide) M

/-- `3` is ramified: `r(3M) = r(M)`. -/
lemma rI_three (M : ℕ) : rI (3 * M) = rI M :=
  rI_ramified (by norm_num) (0 : ZMod 3) (by decide) (by decide) M

/-- `5` is ramified: `r(5M) = r(M)`. -/
lemma rI_five (M : ℕ) : rI (5 * M) = rI M :=
  rI_ramified (by norm_num) (0 : ZMod 5) (by decide) (by decide) M

/-- **The number of ideals of `ℤ[√15]` of norm `M ≥ 1` is `Σ_{d∣M} χ₆₀(d)`**
(`ζ_{ℚ(√15)} = ζ · L(·, χ₆₀)`). -/
theorem rI_eq_rD {M : ℕ} (hM : M ≠ 0) : (rI M : ℤ) = rD M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  by_cases h1 : M = 1
  · subst h1; rw [rI_one]; simp [rD, chi, chi12, chi5]
  set p := M.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  obtain ⟨L, hL⟩ : p ∣ M := Nat.minFac_dvd M
  have hL0 : L ≠ 0 := by rintro rfl; rw [mul_zero] at hL; exact hM hL
  have hLM : L < M := by
    rw [hL]; exact lt_mul_left (Nat.pos_of_ne_zero hL0) hp.one_lt
  have hdiv : ∀ (h : p ∣ L), (rI (L / p) : ℤ) = rD (L / p) := fun h ↦
    ih _ ((Nat.div_le_self _ _).trans_lt hLM)
      (by obtain ⟨k, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ hp.pos]; rintro rfl; simp at hL0)
  rw [hL, rD_mul_prime hp hL0]
  by_cases h2 : p = 2
  · rw [h2, rI_two, ← ih L hLM hL0, show chi 2 = 0 by decide]
    ring
  by_cases h3 : p = 3
  · rw [h3, rI_three, ← ih L hLM hL0, show chi 3 = 0 by decide]
    ring
  by_cases h5 : p = 5
  · rw [h5, rI_five, ← ih L hLM hL0, show chi 5 = 0 by decide]
    ring
  have := Fact.mk hp
  by_cases hex : ∃ b : ZMod p, b * b = 15
  · have hchi := (exists_sq_eq_fifteen_iff h2 h3 h5).1 hex
    obtain ⟨b, hb⟩ := hex
    rw [rI_split hp b hb (neg_ne_self_of_sq h2 h3 h5 hb), hchi, ← ih L hLM hL0]
    split_ifs with h
    · rw [hdiv h]; ring
    · ring
  · have hchi : chi p = -1 :=
      (chi_eq_one_or h2 h3 h5).resolve_left fun h ↦ hex ((exists_sq_eq_fifteen_iff h2 h3 h5).2 h)
    rw [rI_inert hp (fun b hb ↦ hex ⟨b, hb⟩), hchi]
    split_ifs with h
    · rw [hdiv h]; ring
    · simp

/-! ## Principal ideals -/

/-- A nonzero ideal `I` contains some `α ≠ 0` with `|N(α)| < 4N(I)` (pigeonhole on the
`(X + 1)(Y + 1) > n = N(I)` elements `a + b√15`, `0 ≤ a ≤ X = ⌊√(4n − 1)⌋`,
`0 ≤ b ≤ Y = ⌊√(n/4)⌋`). -/
lemma exists_mem_abs_norm_lt {I : Ideal ZSqrt15} (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ |α.norm| < 4 * absNorm I := by
  classical
  have hn0 : absNorm I ≠ 0 := absNorm_eq_zero_iff.not.2 hI
  have : Finite (ZSqrt15 ⧸ I) := (absNorm_ne_zero_iff I).1 hn0
  have := Fintype.ofFinite (ZSqrt15 ⧸ I)
  have hcard : Fintype.card (ZSqrt15 ⧸ I) = absNorm I := by
    rw [← Nat.card_eq_fintype_card, ← absNorm_eq_natCard]
  set n := absNorm I
  set X := Nat.sqrt (4 * n - 1)
  set Y := Nat.sqrt (n / 4)
  have hX1 : X * X ≤ 4 * n - 1 := Nat.sqrt_le _
  have hX2 : 4 * n - 1 < (X + 1) * (X + 1) := Nat.lt_succ_sqrt _
  have hY1 : Y * Y ≤ n / 4 := Nat.sqrt_le _
  have hY2 : n / 4 < (Y + 1) * (Y + 1) := Nat.lt_succ_sqrt _
  set box : Finset (ℕ × ℕ) := Finset.range (X + 1) ×ˢ Finset.range (Y + 1)
  set f : ℕ × ℕ → ZSqrt15 ⧸ I := fun a ↦ Ideal.Quotient.mk I ⟨a.1, a.2⟩
  have hlt : (Finset.univ : Finset (ZSqrt15 ⧸ I)).card < box.card := by
    rw [Finset.card_univ, hcard, Finset.card_product, Finset.card_range, Finset.card_range]
    by_contra hc
    rw [not_lt] at hc
    have h1 : 4 * n ≤ (X + 1) * (X + 1) := by omega
    have h2 : n + 1 ≤ 4 * ((Y + 1) * (Y + 1)) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 := Nat.mul_le_mul hc hc
    nlinarith [Nat.pos_of_ne_zero hn0]
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := f)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
  simp only [box, Finset.mem_product, Finset.mem_range] at hx hy
  refine ⟨⟨(x.1 : ℤ) - y.1, (x.2 : ℤ) - y.2⟩, ?_, ?_, ?_⟩
  · have h1 := Ideal.Quotient.eq.1 hf
    have e : (⟨(x.1 : ℤ) - y.1, (x.2 : ℤ) - y.2⟩ : ZSqrt15) =
        (⟨(x.1 : ℤ), (x.2 : ℤ)⟩ : ZSqrt15) - ⟨(y.1 : ℤ), (y.2 : ℤ)⟩ := by
      ext <;> simp
    rw [e]; exact h1
  · intro h0
    apply hxy
    have h1 := congrArg QuadraticAlgebra.re h0
    have h2 := congrArg QuadraticAlgebra.im h0
    simp only [re_zero, im_zero] at h1 h2
    ext <;> omega
  · rw [norm_eq]
    have hX : (X : ℤ) ^ 2 + 1 ≤ 4 * n := by
      have : X * X + 1 ≤ 4 * n := by omega
      rw [sq]; exact_mod_cast this
    have hY : 4 * (Y : ℤ) ^ 2 ≤ n := by
      have : 4 * (Y * Y) ≤ n := by omega
      rw [sq]; exact_mod_cast this
    have b1 : ((x.1 : ℤ) - y.1) ^ 2 ≤ (X : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have b2 : ((x.2 : ℤ) - y.2) ^ 2 ≤ (Y : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have b3 := sq_nonneg ((x.1 : ℤ) - y.1)
    have b4 := sq_nonneg ((x.2 : ℤ) - y.2)
    have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    change |((x.1 : ℤ) - y.1) ^ 2 - 15 * ((x.2 : ℤ) - y.2) ^ 2| < 4 * (n : ℤ)
    rw [abs_lt]
    constructor <;> linarith

/-- An element `z ≠ 0` of an ideal with `|N(z)| = N(I)` generates it. -/
lemma eq_span_of_mem_of_absNorm {I : Ideal ZSqrt15} {z : ZSqrt15} (hz : z ∈ I)
    (h : absNorm I = z.norm.natAbs) (h0 : z ≠ 0) : I = span {z} := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((span_singleton_le_iff_mem I).2 hz)
  have hn : 0 < absNorm I := by
    rw [h]
    exact Int.natAbs_pos.2 (norm_eq_zero.not.2 h0)
  have h1 : absNorm I * absNorm J = absNorm I := by rw [← map_mul, ← hJ, absNorm_span, h]
  have h2 : absNorm J = 1 := Nat.eq_of_mul_eq_mul_left hn (by rw [h1, mul_one])
  rw [hJ, absNorm_eq_one_iff.1 h2, Ideal.mul_top]

/-- If `I·(γ)` is principal with `γ ≠ 0`, then `I` is principal. -/
lemma exists_eq_span_of_mul {I : Ideal ZSqrt15} {γ α : ZSqrt15} (hγ : γ ≠ 0)
    (h : span {α} = I * span {γ}) : ∃ β : ZSqrt15, I = span {β} := by
  have h1 : α ∈ span {γ} := by
    have : α ∈ I * span {γ} := h ▸ mem_span_singleton_self α
    exact Ideal.mul_le_right this
  obtain ⟨β, rfl⟩ := mem_span_singleton.1 h1
  refine ⟨β, ?_⟩
  have hγ' : span {γ} ≠ ⊥ := by rwa [Ne, span_singleton_eq_bot]
  apply mul_left_injective₀ hγ'
  simp only
  rw [← h, mul_comm, span_singleton_mul_span_singleton]

/-- For `I ≠ 0` there are `α ≠ 0` and an ideal `J` of norm `1`, `2` or `3` with
`(α) = IJ`. -/
lemma exists_span_eq_mul {I : Ideal ZSqrt15} (hI : I ≠ ⊥) :
    ∃ (α : ZSqrt15) (J : Ideal ZSqrt15), α ≠ 0 ∧ span {α} = I * J ∧
      α.norm.natAbs = absNorm I * absNorm J ∧
      (absNorm J = 1 ∨ absNorm J = 2 ∨ absNorm J = 3) := by
  obtain ⟨α, hαI, hα0, hlt⟩ := exists_mem_abs_norm_lt hI
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((span_singleton_le_iff_mem I).2 hαI)
  have hN : α.norm.natAbs = absNorm I * absNorm J := by rw [← absNorm_span, hJ, map_mul]
  have hn0 : absNorm I ≠ 0 := absNorm_eq_zero_iff.not.2 hI
  have hne : α.norm ≠ 0 := norm_eq_zero.not.2 hα0
  refine ⟨α, J, hα0, hJ, hN, ?_⟩
  set n := absNorm I
  set j := absNorm J
  have hj0 : j ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hN
    omega
  have hj4 : j < 4 := by
    have h1 : n * j < 4 * n := by
      rw [← hN]
      rw [abs_lt] at hlt
      omega
    nlinarith [Nat.pos_of_ne_zero hn0]
  omega

/-- **Ideals of norm `≡ ±1 (mod 5)` are principal** (the class group of `ℤ[√15]` has order
`2`, and the non-principal class has norms `≡ ±2 (mod 5)`): by the pigeonhole principle `I`
contains `α ≠ 0` with `(α) = IJ`, `N(J) ≤ 3`; as `N(α) ≡ 0, ±1 (mod 5)`, `N(J) = 1`. -/
theorem exists_eq_span {I : Ideal ZSqrt15} (h : absNorm I % 5 = 1 ∨ absNorm I % 5 = 4) :
    ∃ β : ZSqrt15, I = span {β} := by
  have hI : I ≠ ⊥ := by
    rintro rfl
    simp at h
  obtain ⟨α, J, -, hJ, hN, hj⟩ := exists_span_eq_mul hI
  have hmod := norm_emod_five α
  have hj1 : absNorm J = 1 := by
    rcases hj with hj | hj | hj
    · exact hj
    · rw [hj] at hN; omega
    · rw [hj] at hN; omega
  exact ⟨α, by rw [hJ, absNorm_eq_one_iff.1 hj1, Ideal.mul_top]⟩

/-- A principal ideal has norm `≡ 0, ±1 (mod 5)`. -/
lemma absNorm_span_emod_five (z : ZSqrt15) :
    absNorm (span {z}) % 5 = 0 ∨ absNorm (span {z}) % 5 = 1 ∨ absNorm (span {z}) % 5 = 4 := by
  rw [absNorm_span]
  have := norm_emod_five z
  omega

/-- **Ideals of norm `≡ ±2 (mod 5)` are not principal.** -/
theorem ne_span_of_absNorm {I : Ideal ZSqrt15} (h : absNorm I % 5 = 2 ∨ absNorm I % 5 = 3)
    (β : ZSqrt15) : I ≠ span {β} := by
  rintro rfl
  have := absNorm_span_emod_five β
  omega

/-! ## The equation `15y² − x² = D` -/

/-- The points `(x, y)` with `15y² − x² = D`, `y > 0`, `−3y < x < 3y` (they lie in the box
`|x| ≤ 3D`, `1 ≤ y ≤ D`). -/
def dom (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(3 * D : ℤ)) (3 * D)) ×ˢ (Finset.Icc (1 : ℤ) D)).filter
    fun p : ℤ × ℤ ↦ 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) ∧ -3 * p.2 < p.1 ∧ p.1 < 3 * p.2

/-- The box of `dom` contains every `(x, y)` with `15y² − x² = D`, `y > 0`, `−3y < x < 3y`. -/
lemma mem_dom {D : ℕ} {a : ℤ × ℤ} : a ∈ dom D ↔
    15 * a.2 ^ 2 - a.1 ^ 2 = (D : ℤ) ∧ 0 < a.2 ∧ -3 * a.2 < a.1 ∧ a.1 < 3 * a.2 := by
  rw [dom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h1, -⟩, h2, h3, h4⟩
    exact ⟨h2, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h6 : a.1 ^ 2 < 9 * a.2 ^ 2 := by nlinarith
    have h7 : a.2 ≤ a.2 ^ 2 := by nlinarith
    have h5 : a.2 ≤ D := by linarith
    exact ⟨⟨⟨by omega, by omega⟩, by omega, h5⟩, h1, h3, h4⟩

lemma neg_mem_dom {D : ℕ} {a : ℤ × ℤ} (h : a ∈ dom D) : (-a.1, a.2) ∈ dom D := by
  rw [mem_dom] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by simpa using h1, h2, by simp only; omega, by simp only; omega⟩

lemma inDom_of_mem_dom {D : ℕ} {a : ℤ × ℤ} (h : a ∈ dom D) : InDom ⟨a.1, a.2⟩ := by
  obtain ⟨-, h2, h3, h4⟩ := mem_dom.1 h
  exact ⟨h2, h3, h4.le⟩

lemma absNorm_span_of_mem_dom {D : ℕ} {a : ℤ × ℤ} (h : a ∈ dom D) :
    absNorm (span {(⟨a.1, a.2⟩ : ZSqrt15)}) = D := by
  have h1 := (mem_dom.1 h).1
  rw [absNorm_span, norm_mk]
  omega

/-- Different points of `dom D` generate different ideals. -/
lemma eq_of_span_eq {D : ℕ} {a b : ℤ × ℤ} (ha : a ∈ dom D) (hb : b ∈ dom D)
    (h : span {(⟨a.1, a.2⟩ : ZSqrt15)} = span {(⟨b.1, b.2⟩ : ZSqrt15)}) : a = b := by
  obtain ⟨u, hu⟩ := span_singleton_eq_span_singleton.1 h
  have h1 := inDom_unique (inDom_of_mem_dom ha) (inDom_of_mem_dom hb) u (by rw [← hu, mul_comm])
  have h2 := congrArg QuadraticAlgebra.re h1
  have h3 := congrArg QuadraticAlgebra.im h1
  exact (Prod.ext h2 h3).symm

/-- **Every ideal of norm `D ≡ 11, 19 (mod 20)` is `(x + y√15)` for a point `(x, y)` with
`15y² − x² = D`, `y > 0`, `−3y < x < 3y`**: it is principal as `D ≡ ±1 (mod 5)`, the norm of a
generator is `−D` as `D ≡ 3 (mod 4)`, a generator can be moved into the fundamental domain
`−3y < x ≤ 3y`, and `x = 3y` is impossible for odd `D = 6y²`. -/
lemma exists_mem_dom_eq_span {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) {I : Ideal ZSqrt15}
    (hI : absNorm I = D) : ∃ a ∈ dom D, I = span {(⟨a.1, a.2⟩ : ZSqrt15)} := by
  obtain ⟨β, rfl⟩ := exists_eq_span (I := I) (by omega)
  rw [absNorm_span] at hI
  have h4 := norm_emod_four β
  have hN : β.norm = -(D : ℤ) := by omega
  obtain ⟨u, -, hu⟩ := exists_unit_mul_inDom (z := β) (by rw [hN]; omega)
  set γ := (u : ZSqrt15) * β with hγ
  have hNγ : γ.norm = -(D : ℤ) := by rw [hγ, norm_unit_mul, hN]
  refine ⟨(γ.re, γ.im), ?_, ?_⟩
  · rw [mem_dom]
    rw [norm_eq] at hNγ
    obtain ⟨h1, h2, h3⟩ := hu
    refine ⟨by simp only; linarith, h1, h2, lt_of_le_of_ne h3 fun h ↦ ?_⟩
    have h' : γ.re = 3 * γ.im := h
    rw [h'] at hNγ
    have : (D : ℤ) = 2 * (3 * γ.im ^ 2) := by linarith
    omega
  · change span {β} = span {γ}
    rw [span_singleton_eq_span_singleton]
    exact ⟨u, by rw [hγ, mul_comm]⟩

/-- **The points of `15y² − x² = D` in the fundamental domain and the ideals of norm `D`**, for
`D ≡ 11, 19 (mod 20)`: `(x, y) ↦ (x + y√15)` is a bijection, so their number is `rI D`. -/
theorem card_dom {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) : (dom D).card = rI D := by
  rw [rI, Set.ncard_eq_toFinset_card _ (finite_absNorm D)]
  refine Finset.card_bij (fun a _ ↦ span {(⟨a.1, a.2⟩ : ZSqrt15)}) (fun a ha ↦ ?_)
    (fun a ha b hb h ↦ eq_of_span_eq ha hb h) (fun I hI ↦ ?_)
  · rw [Set.Finite.mem_toFinset]
    exact absNorm_span_of_mem_dom ha
  · rw [Set.Finite.mem_toFinset] at hI
    obtain ⟨a, ha, h⟩ := exists_mem_dom_eq_span hD hI
    exact ⟨a, ha, h.symm⟩

/-- A point of `dom D` has `x ≠ 0` if `15 ∤ D`. -/
lemma dom_fst_ne_zero {D : ℕ} (hD : D % 15 ≠ 0) {a : ℤ × ℤ} (h : a ∈ dom D) : a.1 ≠ 0 := by
  have h0 := (mem_dom.1 h).1
  intro h0'
  rw [h0'] at h0
  omega

/-- The half `x > 0` of `dom D`: the points `(x, y)` with `15y² − x² = D`, `y > 0`,
`0 < x < 3y`, in the box `1 ≤ x ≤ 3D`, `1 ≤ y ≤ D` (the set of `card_fundDomain`). -/
def domPos (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1 : ℤ) (3 * D)) ×ˢ (Finset.Icc (1 : ℤ) D)).filter
    fun p : ℤ × ℤ ↦ 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) ∧ p.1 < 3 * p.2

lemma mem_domPos {D : ℕ} {a : ℤ × ℤ} : a ∈ domPos D ↔ a ∈ dom D ∧ 0 < a.1 := by
  simp only [domPos, dom, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    exact ⟨⟨⟨⟨by omega, h2⟩, h3, h4⟩, h5, by omega, h6⟩, by omega⟩
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩, h8⟩
    exact ⟨⟨⟨by omega, h2⟩, h3, h4⟩, h5, h7⟩

/-- **The box of `card_fundDomain` contains every `(x, y)` with `15y² − x² = D`, `y > 0`,
`0 < x < 3y`**: the set counted there is exactly the set of these points. -/
lemma mem_domPos_iff {D : ℕ} {a : ℤ × ℤ} : a ∈ domPos D ↔
    15 * a.2 ^ 2 - a.1 ^ 2 = (D : ℤ) ∧ 0 < a.2 ∧ 0 < a.1 ∧ a.1 < 3 * a.2 := by
  rw [mem_domPos, mem_dom]
  constructor
  · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
    exact ⟨h1, h2, h5, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, by omega, h4⟩, h3⟩

/-- A sum over `dom D` in terms of its half `x > 0` (for `15 ∤ D`, so that `x ≠ 0`):
`(x, y)` and `(−x, y)` are paired. -/
lemma sum_dom {M : Type*} [AddCommMonoid M] {D : ℕ} (hD : D % 15 ≠ 0) (g : ℤ × ℤ → M) :
    ∑ a ∈ dom D, g a = ∑ a ∈ domPos D, (g a + g (-a.1, a.2)) := by
  classical
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not (dom D) (fun a : ℤ × ℤ ↦ 0 < a.1)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    rw [Finset.mem_filter, mem_domPos]
  · symm
    refine Finset.sum_bij (fun a _ ↦ (-a.1, a.2)) (fun a ha ↦ ?_) (fun a _ b _ h ↦ ?_)
      (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_domPos] at ha
      rw [Finset.mem_filter]
      exact ⟨neg_mem_dom ha.1, by simp only; omega⟩
    · rw [Prod.mk.injEq] at h
      ext <;> omega
    · rw [Finset.mem_filter] at hb
      have hne := dom_fst_ne_zero hD hb.1
      refine ⟨(-b.1, b.2), ?_, by simp⟩
      rw [mem_domPos]
      exact ⟨neg_mem_dom hb.1, by simp only; omega⟩

lemma card_dom_eq_two_mul {D : ℕ} (hD : D % 15 ≠ 0) : (dom D).card = 2 * (domPos D).card := by
  rw [Finset.card_eq_sum_ones (dom D), sum_dom hD, Finset.sum_const, smul_eq_mul]
  omega

/-- `card_fundDomain` for all `D ≡ 11, 19 (mod 20)`. -/
theorem card_fundDomain_of_mod_twenty {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) :
    (2 * ((domPos D).card : ℤ)) = ∑ d ∈ D.divisors, jacobiSym 15 d := by
  rw [← rD_eq_sum_jacobiSym (Nat.odd_iff.2 (by omega)), ← rI_eq_rD (by omega), ← card_dom hD,
    card_dom_eq_two_mul (by omega)]
  push_cast
  rfl

/-- **The number of points of `15y² − x² = D` in half of the fundamental domain** of the unit
`ε = 4 + √15`: for `D ≡ 11, 59 (mod 60)`, twice the number of `(x, y)` with `15y² − x² = D`,
`y > 0`, `0 < x < 3y` is `Σ_{d∣D} (15/d)`, the number of ideals of `ℤ[√15]` of norm `D`
(every such ideal has exactly one generator `x + y√15` with `y > 0`, `−3y < x < 3y`; there
`x ≠ 0`, and conjugation exchanges `x` and `−x`). The box `1 ≤ x ≤ 3D`, `1 ≤ y ≤ D` contains
all these points (`mem_domPos_iff`; the set is `domPos D`). -/
theorem card_fundDomain {D : ℕ} (hD : D % 60 = 11 ∨ D % 60 = 59) :
    (2 * (((Finset.Icc (1 : ℤ) (3 * D)) ×ˢ (Finset.Icc (1 : ℤ) D)).filter
      fun p : ℤ × ℤ ↦ 15 * p.2 ^ 2 - p.1 ^ 2 = (D : ℤ) ∧ p.1 < 3 * p.2).card : ℤ) =
    ∑ d ∈ D.divisors, jacobiSym 15 d :=
  card_fundDomain_of_mod_twenty (by omega)

/-! ## Conjugation -/

/-- The conjugation `x + y√15 ↦ x − y√15` as a ring automorphism. -/
def conj : ZSqrt15 ≃+* ZSqrt15 := starRingAut

@[simp] lemma conj_apply (z : ZSqrt15) : conj z = star z := rfl

@[simp] lemma conj_symm_apply (z : ZSqrt15) : conj.symm z = star z := rfl

lemma conj_mk (x y : ℤ) : conj (⟨x, y⟩ : ZSqrt15) = ⟨x, -y⟩ := by
  ext <;> simp

lemma mem_map_conj {I : Ideal ZSqrt15} {z : ZSqrt15} : z ∈ I.map conj ↔ star z ∈ I := by
  rw [← Ideal.comap_symm, Ideal.mem_comap, conj_symm_apply]

lemma map_conj_map_conj (I : Ideal ZSqrt15) : (I.map conj).map conj = I := by
  ext z
  rw [mem_map_conj, mem_map_conj, star_star]

lemma map_conj_span (z : ZSqrt15) : (span {z}).map conj = span {star z} := by
  rw [Ideal.map_span, Set.image_singleton]; rfl

lemma absNorm_map_conj (I : Ideal ZSqrt15) : absNorm (I.map conj) = absNorm I := by
  rw [absNorm_eq_natCard, absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map conj) conj rfl).toEquiv.symm

/-- The conjugate of `𝔭_b` is `𝔭_{−b}`. -/
lemma map_conj_primeAbove {p : ℕ} (b : ZMod p) (hb : b * b = 15) :
    (primeAbove b hb).map conj = primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  ext z
  rw [mem_map_conj, mem_primeAbove, mem_primeAbove]
  simp

/-- `(x + y√15)` and `(−x + y√15)` are conjugate ideals. -/
lemma map_conj_span_mk (x y : ℤ) :
    (span {(⟨x, y⟩ : ZSqrt15)}).map conj = span {(⟨-x, y⟩ : ZSqrt15)} := by
  rw [map_conj_span, ← Ideal.span_singleton_neg]
  congr 2
  ext <;> simp

/-! ## The points of `15y² − x² = D` and the ideals of norm `D`, as an equivalence -/

/-- For `D ≡ 11, 19 (mod 20)`, every ideal of norm `D` is `(x + y√15)` for exactly one point
`(x, y)` with `15y² − x² = D`, `y > 0`, `−3y < x < 3y`. -/
theorem existsUnique_mem_dom {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) {I : Ideal ZSqrt15}
    (hI : absNorm I = D) : ∃! a : ℤ × ℤ, a ∈ dom D ∧ I = span {(⟨a.1, a.2⟩ : ZSqrt15)} := by
  obtain ⟨a, ha, h⟩ := exists_mem_dom_eq_span hD hI
  exact ⟨a, ⟨ha, h⟩, fun b hb ↦ eq_of_span_eq hb.1 ha (hb.2.symm.trans h)⟩

/-- The equivalence `(x, y) ↦ (x + y√15)` between the points of `dom D` and the ideals of
norm `D`, for `D ≡ 11, 19 (mod 20)` (in particular for `D ≡ 11, 59 (mod 60)`). -/
def domEquiv {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) :
    {a : ℤ × ℤ // a ∈ dom D} ≃ {I : Ideal ZSqrt15 // absNorm I = D} :=
  Equiv.ofBijective
    (fun a ↦ ⟨span {(⟨a.1.1, a.1.2⟩ : ZSqrt15)}, absNorm_span_of_mem_dom a.2⟩)
    ⟨fun a b h ↦ Subtype.ext (eq_of_span_eq a.2 b.2 (congrArg Subtype.val h)), fun I ↦ by
      obtain ⟨a, ha, h⟩ := exists_mem_dom_eq_span hD I.2
      exact ⟨⟨a, ha⟩, Subtype.ext h.symm⟩⟩

lemma domEquiv_apply {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) (a : {a : ℤ × ℤ // a ∈ dom D}) :
    (domEquiv hD a : Ideal ZSqrt15) = span {(⟨a.1.1, a.1.2⟩ : ZSqrt15)} := rfl

/-- The equivalence `domEquiv` turns `x ↦ −x` into the conjugation of ideals. -/
lemma domEquiv_neg {D : ℕ} (hD : D % 20 = 11 ∨ D % 20 = 19) (a : {a : ℤ × ℤ // a ∈ dom D}) :
    (domEquiv hD ⟨(-a.1.1, a.1.2), neg_mem_dom a.2⟩ : Ideal ZSqrt15) =
      (domEquiv hD a : Ideal ZSqrt15).map conj := by
  rw [domEquiv_apply, domEquiv_apply, map_conj_span_mk]

/-- A sum over the ideals of norm `D ≡ 11, 19 (mod 20)` as a sum over the points of `dom D`. -/
lemma sum_ideals_eq_sum_dom {M : Type*} [AddCommMonoid M] {D : ℕ}
    (hD : D % 20 = 11 ∨ D % 20 = 19) (f : Ideal ZSqrt15 → M) :
    ∑ I ∈ (finite_absNorm D).toFinset, f I =
      ∑ a ∈ dom D, f (span {(⟨a.1, a.2⟩ : ZSqrt15)}) := by
  symm
  refine Finset.sum_bij (fun a _ ↦ span {(⟨a.1, a.2⟩ : ZSqrt15)}) (fun a ha ↦ ?_)
    (fun a ha b hb h ↦ eq_of_span_eq ha hb h) (fun I hI ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Set.Finite.mem_toFinset]
    exact absNorm_span_of_mem_dom ha
  · rw [Set.Finite.mem_toFinset] at hI
    obtain ⟨a, ha, h⟩ := exists_mem_dom_eq_span hD hI
    exact ⟨a, ha, h.symm⟩

/-- A point of `dom D` has `x + y` odd if `D` is odd. -/
lemma dom_add_odd {D : ℕ} (hD : D % 2 = 1) {a : ℤ × ℤ} (h : a ∈ dom D) :
    (a.1 + a.2) % 2 = 1 := by
  have h0 := (mem_dom.1 h).1
  by_contra hc
  obtain ⟨k, hk⟩ : ∃ k, a.1 = 2 * k - a.2 := ⟨(a.1 + a.2) / 2, by omega⟩
  have e : 15 * a.2 ^ 2 - a.1 ^ 2 = 2 * (7 * a.2 ^ 2 - 2 * k ^ 2 + 2 * k * a.2) := by
    rw [hk]; ring
  omega

/-! ## The class group has order `2` -/

/-- An element of `P ∩ Q` lies in `PQ` if `P ∋ m` and `Q ∋ n` for coprime integers `m`, `n`. -/
lemma mem_mul_of_mem {P Q : Ideal ZSqrt15} {z : ZSqrt15} {m n : ℤ} (c d : ℤ)
    (h : c * m + d * n = 1) (hm : (m : ZSqrt15) ∈ P) (hn : (n : ZSqrt15) ∈ Q) (hzP : z ∈ P)
    (hzQ : z ∈ Q) : z ∈ P * Q := by
  have e : z = (c : ZSqrt15) * ((m : ZSqrt15) * z) + (d : ZSqrt15) * (z * (n : ZSqrt15)) := by
    have h' : ((c * m + d * n : ℤ) : ZSqrt15) = 1 := by rw [h]; simp
    push_cast at h'
    linear_combination (-z) * h'
  rw [e]
  exact (P * Q).add_mem ((P * Q).mul_mem_left _ (Ideal.mul_mem_mul hm hzQ))
    ((P * Q).mul_mem_left _ (Ideal.mul_mem_mul hzP hn))

lemma mk_mem_primeAbove {p : ℕ} (b : ZMod p) (hb : b * b = 15) (x y : ℤ) :
    (⟨x, y⟩ : ZSqrt15) ∈ primeAbove b hb ↔ (x : ZMod p) + y * b = 0 := Iff.rfl

lemma intCast_mem_primeAbove {p : ℕ} (b : ZMod p) (hb : b * b = 15) (n : ℤ) :
    (n : ZSqrt15) ∈ primeAbove b hb ↔ (n : ZMod p) = 0 := by
  rw [mem_primeAbove]; simp

/-- An ideal of norm `pm` is `𝔭_b J` or `𝔭_{−b} J` with `N(J) = m`. -/
lemma exists_eq_primeAbove_mul {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15)
    {J : Ideal ZSqrt15} {m : ℕ} (h : absNorm J = p * m) :
    ∃ J' : Ideal ZSqrt15, absNorm J' = m ∧
      (J = primeAbove b hb * J' ∨ J = primeAbove (-b) ((neg_mul_neg b b).trans hb) * J') := by
  rcases le_primeAbove hp b hb J (h ▸ dvd_mul_right p m) with h1 | h1
  · obtain ⟨J', rfl⟩ := Ideal.dvd_iff_le.2 h1
    rw [map_mul, absNorm_primeAbove] at h
    exact ⟨J', Nat.eq_of_mul_eq_mul_left hp.pos h, Or.inl rfl⟩
  · obtain ⟨J', rfl⟩ := Ideal.dvd_iff_le.2 h1
    rw [map_mul, absNorm_primeAbove] at h
    exact ⟨J', Nat.eq_of_mul_eq_mul_left hp.pos h, Or.inr rfl⟩

/-- An ideal of prime norm `p` is `𝔭_b` or `𝔭_{−b}`. -/
lemma eq_primeAbove_of_absNorm {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15)
    {J : Ideal ZSqrt15} (h : absNorm J = p) :
    J = primeAbove b hb ∨ J = primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  obtain ⟨J', h1, h2 | h2⟩ :=
    exists_eq_primeAbove_mul hp b hb (J := J) (m := 1) (by rw [h, mul_one])
  · exact Or.inl (by rw [h2, absNorm_eq_one_iff.1 h1, Ideal.mul_top])
  · exact Or.inr (by rw [h2, absNorm_eq_one_iff.1 h1, Ideal.mul_top])

/-- `𝔭₂ = (2, 1 + √15)`, the prime above `2`. -/
def primeTwo : Ideal ZSqrt15 := primeAbove (1 : ZMod 2) (by decide)

/-- `𝔭₃ = (3, √15)`, the prime above `3`. -/
def primeThree : Ideal ZSqrt15 := primeAbove (0 : ZMod 3) (by decide)

/-- `𝔭₇ = (7, 1 + √15)`, a prime above `7` (the kernel of `√15 ↦ −1`, `ℤ[√15] → ℤ/7`); the
other one is its conjugate `(7, 1 − √15)`. -/
def primeSeven : Ideal ZSqrt15 := primeAbove (-1 : ZMod 7) (by decide)

lemma absNorm_primeTwo : absNorm primeTwo = 2 := absNorm_primeAbove _ _

lemma absNorm_primeThree : absNorm primeThree = 3 := absNorm_primeAbove _ _

lemma absNorm_primeSeven : absNorm primeSeven = 7 := absNorm_primeAbove _ _

lemma primeSeven_isPrime : primeSeven.IsPrime := primeAbove_isPrime _ _ (by norm_num)

lemma primeSeven_ne_bot : primeSeven ≠ ⊥ := primeAbove_ne_bot _ _ (by norm_num)

/-- `𝔭₇ = (7, 1 + √15)`. -/
lemma primeSeven_eq_span : primeSeven = span {(7 : ZSqrt15), ⟨1, 1⟩} := by
  refine le_antisymm ?_ (span_le.2 ?_)
  · refine primeAbove_le _ _ (subset_span (by simp)) (-1) (by simp) ?_
    have e : (ω : ZSqrt15) - ((-1 : ℤ) : ZSqrt15) = ⟨1, 1⟩ := by ext <;> simp
    rw [e]
    exact subset_span (by simp)
  · rintro z (rfl | rfl)
    · exact natCast_mem_primeAbove (p := 7) _ _
    · exact (mk_mem_primeAbove _ _ 1 1).2 (by decide)

/-- The only ideal of norm `2` is `𝔭₂`. -/
lemma eq_primeTwo {J : Ideal ZSqrt15} (h : absNorm J = 2) : J = primeTwo := by
  rcases eq_primeAbove_of_absNorm Nat.prime_two 1 (by decide) h with h1 | h1
  · exact h1
  · exact h1

/-- The only ideal of norm `3` is `𝔭₃`. -/
lemma eq_primeThree {J : Ideal ZSqrt15} (h : absNorm J = 3) : J = primeThree := by
  rcases eq_primeAbove_of_absNorm (by norm_num) (0 : ZMod 3) (by decide) h with h1 | h1
  · exact h1
  · rw [h1]; exact primeAbove_congr _ _ neg_zero _

/-- `𝔭₂𝔭₇ = (1 + √15)`. -/
lemma primeTwo_mul_primeSeven : primeTwo * primeSeven = span {(⟨1, 1⟩ : ZSqrt15)} := by
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inl one_ne_zero))
  · exact mem_mul_of_mem (m := 2) (n := 7) (-3) 1 (by norm_num)
      ((intCast_mem_primeAbove _ _ 2).2 (by decide)) ((intCast_mem_primeAbove _ _ 7).2 (by decide))
      ((mk_mem_primeAbove _ _ 1 1).2 (by decide)) ((mk_mem_primeAbove _ _ 1 1).2 (by decide))
  · rw [map_mul, absNorm_primeTwo, absNorm_primeSeven, norm_mk]; rfl

/-- `𝔭₃𝔭₇ = (6 − √15)`. -/
lemma primeThree_mul_primeSeven : primeThree * primeSeven = span {(⟨6, -1⟩ : ZSqrt15)} := by
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inr (by norm_num)))
  · exact mem_mul_of_mem (m := 3) (n := 7) (-2) 1 (by norm_num)
      ((intCast_mem_primeAbove _ _ 3).2 (by decide)) ((intCast_mem_primeAbove _ _ 7).2 (by decide))
      ((mk_mem_primeAbove _ _ 6 (-1)).2 (by decide)) ((mk_mem_primeAbove _ _ 6 (-1)).2 (by decide))
  · rw [map_mul, absNorm_primeThree, absNorm_primeSeven, norm_mk]; rfl

/-- `𝔭₇² = (8 + √15)`. -/
lemma primeSeven_mul_self : primeSeven * primeSeven = span {(⟨8, 1⟩ : ZSqrt15)} := by
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inr one_ne_zero))
  · have h7 : (⟨7, 0⟩ : ZSqrt15) ∈ primeSeven := (mk_mem_primeAbove _ _ 7 0).2 (by decide)
    have h1 : (⟨1, 1⟩ : ZSqrt15) ∈ primeSeven := (mk_mem_primeAbove _ _ 1 1).2 (by decide)
    have e : (⟨8, 1⟩ : ZSqrt15) =
        ⟨4, 0⟩ * (⟨1, 1⟩ * ⟨1, 1⟩) - ⟨7, 0⟩ * ⟨1, 1⟩ - ⟨7, 0⟩ * ⟨7, 0⟩ := by
      ext <;> simp
    rw [e]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h1 h1))
      (Ideal.mul_mem_mul h7 h1)) (Ideal.mul_mem_mul h7 h7)
  · rw [map_mul, absNorm_primeSeven, norm_mk]; rfl

/-- `𝔭₇` is not principal (its norm is `7 ≡ 2 (mod 5)`). -/
lemma primeSeven_ne_span (β : ZSqrt15) : primeSeven ≠ span {β} :=
  ne_span_of_absNorm (by rw [absNorm_primeSeven]; norm_num) β

/-- **The class group has at most two elements**: every ideal `I` is principal or `I𝔭₇` is
principal, `𝔭₇ = (7, 1 + √15)`. -/
theorem exists_eq_span_or (I : Ideal ZSqrt15) :
    (∃ β : ZSqrt15, I = span {β}) ∨ ∃ β : ZSqrt15, I * primeSeven = span {β} := by
  by_cases hI : I = ⊥
  · exact Or.inl ⟨0, by rw [hI]; simp⟩
  obtain ⟨α, J, -, hJ, -, hj | hj | hj⟩ := exists_span_eq_mul hI
  · exact Or.inl ⟨α, by rw [hJ, absNorm_eq_one_iff.1 hj, Ideal.mul_top]⟩
  · right
    rw [eq_primeTwo hj] at hJ
    refine (exists_eq_span_of_mul (γ := ⟨1, 1⟩) (α := α * ⟨8, 1⟩)
      (mk_ne_zero (Or.inl one_ne_zero)) ?_).imp fun β h ↦ h
    rw [← span_singleton_mul_span_singleton, hJ, ← primeSeven_mul_self, ← primeTwo_mul_primeSeven]
    ring
  · right
    rw [eq_primeThree hj] at hJ
    refine (exists_eq_span_of_mul (γ := ⟨6, -1⟩) (α := α * ⟨8, 1⟩)
      (mk_ne_zero (Or.inl (by norm_num))) ?_).imp fun β h ↦ h
    rw [← span_singleton_mul_span_singleton, hJ, ← primeSeven_mul_self,
      ← primeThree_mul_primeSeven]
    ring

/-- **The class group has order `2`**: a nonzero ideal `I` is non-principal iff `I𝔭₇` is
principal (`𝔭₇` itself is not principal). -/
theorem not_exists_eq_span_iff {I : Ideal ZSqrt15} (hI : I ≠ ⊥) :
    (¬ ∃ β : ZSqrt15, I = span {β}) ↔ ∃ β : ZSqrt15, I * primeSeven = span {β} := by
  refine ⟨fun h ↦ (exists_eq_span_or I).resolve_left h, ?_⟩
  rintro ⟨β, hβ⟩ ⟨γ, rfl⟩
  have hγ : γ ≠ 0 := by rwa [Ne, ← span_singleton_eq_bot]
  obtain ⟨δ, hδ⟩ := exists_eq_span_of_mul (I := primeSeven) hγ (by rw [← hβ, mul_comm])
  exact primeSeven_ne_span δ hδ

/-- The product of two non-principal ideals is principal. -/
theorem exists_mul_eq_span {I J : Ideal ZSqrt15} (hI : ¬ ∃ β : ZSqrt15, I = span {β})
    (hJ : ¬ ∃ β : ZSqrt15, J = span {β}) : ∃ β : ZSqrt15, I * J = span {β} := by
  obtain ⟨a, ha⟩ := (exists_eq_span_or I).resolve_left hI
  obtain ⟨b, hb⟩ := (exists_eq_span_or J).resolve_left hJ
  refine exists_eq_span_of_mul (γ := ⟨8, 1⟩) (α := a * b) (mk_ne_zero (Or.inl (by norm_num))) ?_
  rw [← span_singleton_mul_span_singleton, ← ha, ← hb, ← primeSeven_mul_self]
  ring

/-- The product of a principal ideal `≠ 0` and a non-principal ideal is not principal. -/
theorem not_exists_span_mul_eq_span {γ : ZSqrt15} (hγ : γ ≠ 0) {J : Ideal ZSqrt15}
    (hJ : ¬ ∃ β : ZSqrt15, J = span {β}) : ¬ ∃ β : ZSqrt15, span {γ} * J = span {β} := by
  rintro ⟨β, hβ⟩
  exact hJ (exists_eq_span_of_mul hγ (by rw [← hβ, mul_comm]))

/-! ## The primes above `p` -/

/-- `(p) = 𝔭_b 𝔭_{−b}` for a split prime (`b ≠ −b`). -/
lemma span_natCast_eq_mul {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15) (hbb : -b ≠ b) :
    span {(p : ZSqrt15)} = primeAbove b hb * primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  have hb' : -b * -b = 15 := (neg_mul_neg b b).trans hb
  have hne : primeAbove b hb ≠ primeAbove (-b) hb' := fun h ↦ by
    have h1 := primeAbove_inf hp b hb hbb
    rw [← h, inf_idem] at h1
    have h2 := congrArg absNorm h1
    rw [absNorm_primeAbove, absNorm_span_natCast] at h2
    have := hp.one_lt
    nlinarith
  have := primeAbove_isMaximal b hb hp
  have := primeAbove_isMaximal (-b) hb' hp
  rw [← primeAbove_inf hp b hb hbb,
    Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal hne)]

/-- `𝔭_b · conj(𝔭_b) = (p)` for a split prime (`b ≠ −b`). -/
lemma primeAbove_mul_map_conj {p : ℕ} (hp : p.Prime) (b : ZMod p) (hb : b * b = 15)
    (hbb : -b ≠ b) : primeAbove b hb * (primeAbove b hb).map conj = span {(p : ZSqrt15)} := by
  rw [map_conj_primeAbove, span_natCast_eq_mul hp b hb hbb]

/-- `𝔭₇ · conj(𝔭₇) = (7)`. -/
lemma primeSeven_mul_map_conj : primeSeven * primeSeven.map conj = span {(7 : ZSqrt15)} :=
  primeAbove_mul_map_conj (p := 7) (by norm_num) _ _ (by decide)

/-- A prime `p` with `χ₆₀(p) = −1` is inert: `p` is a prime element of `ℤ[√15]`. -/
lemma prime_natCast_of_chi {p : ℕ} (hp : p.Prime) (h : chi p = -1) : Prime (p : ZSqrt15) := by
  have := Fact.mk hp
  have h2 : p ≠ 2 := by rintro rfl; revert h; decide
  have h3 : p ≠ 3 := by rintro rfl; revert h; decide
  have h5 : p ≠ 5 := by rintro rfl; revert h; decide
  refine prime_natCast hp fun b hb ↦ ?_
  have := (exists_sq_eq_fifteen_iff h2 h3 h5).1 ⟨b, hb⟩
  omega

/-- A prime `p` with `χ₆₀(p) = 1` splits: `15` has two different roots `±b` modulo `p`, and
`(p) = 𝔭_b 𝔭_{−b}`. -/
lemma exists_sq_of_chi {p : ℕ} (hp : p.Prime) (h : chi p = 1) :
    ∃ (b : ZMod p) (hb : b * b = 15), -b ≠ b ∧
      span {(p : ZSqrt15)} = primeAbove b hb * primeAbove (-b) ((neg_mul_neg b b).trans hb) := by
  have := Fact.mk hp
  have h2 : p ≠ 2 := by rintro rfl; revert h; decide
  have h3 : p ≠ 3 := by rintro rfl; revert h; decide
  have h5 : p ≠ 5 := by rintro rfl; revert h; decide
  obtain ⟨b, hb⟩ := (exists_sq_eq_fifteen_iff h2 h3 h5).2 h
  have hbb := neg_ne_self_of_sq h2 h3 h5 hb
  exact ⟨b, hb, hbb, span_natCast_eq_mul hp b hb hbb⟩

/-- **The primes above a split prime `p ≥ 7`** (`b² ≡ 15 (mod p)`): they are principal iff
`p ≡ 1, 11, 49, 59 (mod 60)` and non-principal iff `p ≡ ±7, ±17 (mod 60)`. -/
theorem primeAbove_principal_iff {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : ZMod p)
    (hb : b * b = 15) :
    ((∃ β : ZSqrt15, primeAbove b hb = span {β}) ↔
      p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59) ∧
    ((¬ ∃ β : ZSqrt15, primeAbove b hb = span {β}) ↔
      p % 60 = 7 ∨ p % 60 = 17 ∨ p % 60 = 43 ∨ p % 60 = 53) := by
  have := Fact.mk hp
  have hchi := (exists_sq_eq_fifteen_iff (p := p) (by omega) (by omega) (by omega)).1 ⟨b, hb⟩
  rw [chi_eq_one_iff] at hchi
  have key : (∃ β : ZSqrt15, primeAbove b hb = span {β}) ↔ (p % 5 = 1 ∨ p % 5 = 4) := by
    constructor
    · rintro ⟨β, hβ⟩
      by_contra hc
      exact ne_span_of_absNorm (I := primeAbove b hb) (by rw [absNorm_primeAbove]; omega) β hβ
    · intro h
      exact exists_eq_span (by rw [absNorm_primeAbove]; exact h)
  rw [key]
  constructor <;> omega

/-! ## The ramified primes, and `I · conj(I) = (N(I))` -/

/-- `𝔭₅ = (5, √15)`, the prime above `5`. -/
def primeFive : Ideal ZSqrt15 := primeAbove (0 : ZMod 5) (by decide)

lemma absNorm_primeFive : absNorm primeFive = 5 := absNorm_primeAbove _ _

/-- The only ideal of norm `5` is `𝔭₅`. -/
lemma eq_primeFive {J : Ideal ZSqrt15} (h : absNorm J = 5) : J = primeFive := by
  rcases eq_primeAbove_of_absNorm (by norm_num) (0 : ZMod 5) (by decide) h with h1 | h1
  · exact h1
  · rw [h1]; exact primeAbove_congr _ _ neg_zero _

/-- `𝔭₂² = (2)`. -/
lemma primeTwo_mul_self : primeTwo * primeTwo = span {(2 : ZSqrt15)} := by
  have e2 : (2 : ZSqrt15) = ⟨2, 0⟩ := by ext <;> simp
  rw [e2]
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inl (by norm_num)))
  · have h2 : (⟨2, 0⟩ : ZSqrt15) ∈ primeTwo := (mk_mem_primeAbove _ _ 2 0).2 (by decide)
    have h1 : (⟨1, 1⟩ : ZSqrt15) ∈ primeTwo := (mk_mem_primeAbove _ _ 1 1).2 (by decide)
    have e : (⟨2, 0⟩ : ZSqrt15) =
        ⟨1, 1⟩ * ⟨1, 1⟩ - ⟨2, 0⟩ * ⟨1, 1⟩ - ⟨3, 0⟩ * (⟨2, 0⟩ * ⟨2, 0⟩) := by
      ext <;> simp
    rw [e]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_mul h1 h1) (Ideal.mul_mem_mul h2 h1))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2 h2))
  · rw [map_mul, absNorm_primeTwo, norm_mk]; rfl

/-- `𝔭₃² = (3)`. -/
lemma primeThree_mul_self : primeThree * primeThree = span {(3 : ZSqrt15)} := by
  have e3 : (3 : ZSqrt15) = ⟨3, 0⟩ := by ext <;> simp
  rw [e3]
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inl (by norm_num)))
  · have h3 : (⟨3, 0⟩ : ZSqrt15) ∈ primeThree := (mk_mem_primeAbove _ _ 3 0).2 (by decide)
    have h1 : (⟨0, 1⟩ : ZSqrt15) ∈ primeThree := (mk_mem_primeAbove _ _ 0 1).2 (by decide)
    have e : (⟨3, 0⟩ : ZSqrt15) = ⟨2, 0⟩ * (⟨3, 0⟩ * ⟨3, 0⟩) - ⟨0, 1⟩ * ⟨0, 1⟩ := by
      ext <;> simp
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h3 h3))
      (Ideal.mul_mem_mul h1 h1)
  · rw [map_mul, absNorm_primeThree, norm_mk]; rfl

/-- `𝔭₅² = (5)`. -/
lemma primeFive_mul_self : primeFive * primeFive = span {(5 : ZSqrt15)} := by
  have e5 : (5 : ZSqrt15) = ⟨5, 0⟩ := by ext <;> simp
  rw [e5]
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inl (by norm_num)))
  · have h5 : (⟨5, 0⟩ : ZSqrt15) ∈ primeFive := (mk_mem_primeAbove _ _ 5 0).2 (by decide)
    have h1 : (⟨0, 1⟩ : ZSqrt15) ∈ primeFive := (mk_mem_primeAbove _ _ 0 1).2 (by decide)
    have e : (⟨5, 0⟩ : ZSqrt15) = ⟨2, 0⟩ * (⟨0, 1⟩ * ⟨0, 1⟩) - ⟨5, 0⟩ * ⟨5, 0⟩ := by
      ext <;> simp
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h1 h1))
      (Ideal.mul_mem_mul h5 h5)
  · rw [map_mul, absNorm_primeFive, norm_mk]; rfl

/-- `𝔭₂𝔭₃ = (3 + √15)`. -/
lemma primeTwo_mul_primeThree : primeTwo * primeThree = span {(⟨3, 1⟩ : ZSqrt15)} := by
  refine eq_span_of_mem_of_absNorm ?_ ?_ (mk_ne_zero (Or.inr one_ne_zero))
  · exact mem_mul_of_mem (m := 2) (n := 3) (-1) 1 (by norm_num)
      ((intCast_mem_primeAbove _ _ 2).2 (by decide)) ((intCast_mem_primeAbove _ _ 3).2 (by decide))
      ((mk_mem_primeAbove _ _ 3 1).2 (by decide)) ((mk_mem_primeAbove _ _ 3 1).2 (by decide))
  · rw [map_mul, absNorm_primeTwo, absNorm_primeThree, norm_mk]; rfl

lemma eq_one_of_sq_zmod_two : ∀ c : ZMod 2, c * c = 15 → c = 1 := by decide

lemma eq_zero_of_sq_zmod_three : ∀ c : ZMod 3, c * c = 15 → c = 0 := by decide

lemma eq_zero_of_sq_zmod_five : ∀ c : ZMod 5, c * c = 15 → c = 0 := by decide

/-- `𝔮 · conj(𝔮) = (N(𝔮))` for a prime ideal `𝔮 ≠ 0`. -/
lemma prime_mul_map_conj {Q : Ideal ZSqrt15} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    Q * Q.map conj = span {((absNorm Q : ℕ) : ZSqrt15)} := by
  obtain ⟨p, hp, -, hpQ⟩ := exists_prime_mem hQ (absNorm_eq_zero_iff.not.2 hQ0) (absNorm_mem Q)
  have := Fact.mk hp
  by_cases hex : ∃ b : ZMod p, b * b = 15
  · obtain ⟨b, hb⟩ := hex
    have hb' : -b * -b = 15 := (neg_mul_neg b b).trans hb
    by_cases hbb : -b = b
    · have hQb : Q = primeAbove b hb := by
        rcases eq_primeAbove b hb hp hQ hpQ with h | h
        · exact h
        · rw [h]; exact primeAbove_congr _ _ hbb _
      have h235 : p = 2 ∨ p = 3 ∨ p = 5 := by
        by_contra hc
        exact neg_ne_self_of_sq (fun h ↦ hc (Or.inl h)) (fun h ↦ hc (Or.inr (Or.inl h)))
          (fun h ↦ hc (Or.inr (Or.inr h))) hb hbb
      rw [hQb, map_conj_primeAbove, primeAbove_congr (-b) hb' hbb hb, absNorm_primeAbove]
      rcases h235 with rfl | rfl | rfl
      · have hb1 : b = 1 := eq_one_of_sq_zmod_two b hb
        rw [primeAbove_congr b hb hb1 (hb1 ▸ hb), Nat.cast_ofNat]
        exact primeTwo_mul_self
      · have hb1 : b = 0 := eq_zero_of_sq_zmod_three b hb
        rw [primeAbove_congr b hb hb1 (hb1 ▸ hb), Nat.cast_ofNat]
        exact primeThree_mul_self
      · have hb1 : b = 0 := eq_zero_of_sq_zmod_five b hb
        rw [primeAbove_congr b hb hb1 (hb1 ▸ hb), Nat.cast_ofNat]
        exact primeFive_mul_self
    · rcases eq_primeAbove b hb hp hQ hpQ with h | h
      · rw [h, absNorm_primeAbove]
        exact primeAbove_mul_map_conj hp b hb hbb
      · rw [h, absNorm_primeAbove]
        exact primeAbove_mul_map_conj hp (-b) hb' (by rw [neg_neg]; exact fun h' ↦ hbb h'.symm)
  · have hP := prime_natCast hp (fun b hb ↦ hex ⟨b, hb⟩)
    have hPI : (span {(p : ZSqrt15)}).IsPrime := (span_singleton_prime hP.ne_zero).2 hP
    have hbot : span {(p : ZSqrt15)} ≠ ⊥ := by
      rw [Ne, span_singleton_eq_bot]; exact hP.ne_zero
    have hQp : span {(p : ZSqrt15)} = Q :=
      (hPI.isMaximal hbot).eq_of_le hQ.ne_top ((span_singleton_le_iff_mem Q).2 hpQ)
    have hs : star (p : ZSqrt15) = p := by ext <;> simp
    rw [← hQp, map_conj_span, absNorm_span_natCast, span_singleton_mul_span_singleton, hs]
    push_cast
    rw [sq]

/-- **`I · conj(I) = (N(I))`** for every ideal `I` of `ℤ[√15]`. -/
theorem mul_map_conj (I : Ideal ZSqrt15) :
    I * I.map conj = span {((absNorm I : ℕ) : ZSqrt15)} := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ I hu =>
    rw [Ideal.isUnit_iff] at hu
    rw [hu, Ideal.map_top, absNorm_top, Ideal.mul_top]
    simp
  | h₃ I Q hI0 hQ ih =>
    have hQ' : Q.IsPrime := (Ideal.prime_iff_isPrime hQ.ne_zero).1 hQ
    rw [Ideal.map_mul, map_mul, Nat.cast_mul, ← span_singleton_mul_span_singleton, ← ih,
      ← prime_mul_map_conj hQ' hQ.ne_zero]
    ring

/-- A non-principal ideal `I` is in the class of `𝔭₇` and of `conj(𝔭₇)`: with `I𝔭₇ = (β)`,
`(8 + √15) I = 𝔭₇ (β)` and `(7) I = conj(𝔭₇) (β)`. -/
theorem exists_mul_eq_primeSeven_mul {I : Ideal ZSqrt15} (hI : ¬ ∃ β : ZSqrt15, I = span {β}) :
    ∃ β : ZSqrt15, I * primeSeven = span {β} ∧
      span {(⟨8, 1⟩ : ZSqrt15)} * I = primeSeven * span {β} ∧
      span {(7 : ZSqrt15)} * I = primeSeven.map conj * span {β} := by
  obtain ⟨β, hβ⟩ := (exists_eq_span_or I).resolve_left hI
  refine ⟨β, hβ, ?_, ?_⟩
  · rw [← primeSeven_mul_self, ← hβ]; ring
  · rw [← primeSeven_mul_map_conj, ← hβ]; ring

end QSeries.Arithmetic.SqrtFifteen
