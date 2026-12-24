module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.Pell
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# v235 Lemma P313 (a): the quartic character `χ₀` on `ℤ[√15]`

`docs/addendum-v235.md` §4. `𝒪_K = ℤ[√15]` is Mathlib's `ℤ√15` (`Zsqrtd 15`, elements
`⟨x, y⟩ = x + y√15`, norm `x² − 15y²`, conjugation `star`); the values of the characters lie in
`ℤ[i]` (`GaussianInt`, `i = ⟨0, 1⟩`).

* `n25_gψ5 x`: the quartic character `ψ₅` of `(ℤ/5)^×` at `x mod 5`, `ψ₅(1) = 1`, `ψ₅(2) = i`,
  `ψ₅(3) = −i`, `ψ₅(4) = −1` (and `0` for `5 ∣ x`);
* `n25_gleg3 x`: the Legendre symbol `(x/3)` (`n25_gleg3_eq_jacobiSym`);
* `n25_gχ0 α = (−1)^y (x/3) ψ₅(x)` for `α = x + y√15`;
* `n25_gε = 4 + √15` as a unit;
* `n25_lemmaP313_a`: `χ₀` is multiplicative on the elements whose norm is prime to `30`, its
  values there are fourth roots of unity, the units of `ℤ[√15]` are the `±(4 + √15)^k`
  (`k ∈ ℤ`), `χ₀` is `1` on every unit, and `χ₀(ᾱ) = χ₀(α)`.

For the `2`-part: an element of odd norm has `x + y` odd, and then the parity of `y` is additive
under multiplication (`n25_gsign_mul`). The unit group comes from Mathlib's theory of the Pell
equation (`Pell.IsFundamental.eq_zpow_or_neg_zpow`): `x² − 15y² = −1` has no solution modulo `3`
and `(4, 1)` is the fundamental solution of `x² − 15y² = 1`.
-/

@[expose] public section

namespace MockTheta.N25

/-! ## The characters -/

/-- The quartic character `ψ₅` of `(ℤ/5)^×` with `ψ₅(2) = i`, as a function of `x ∈ ℤ`:
`ψ₅(1) = 1`, `ψ₅(2) = i`, `ψ₅(3) = −i`, `ψ₅(4) = −1`, and `0` for `5 ∣ x`. -/
def n25_gψ5 (x : ℤ) : GaussianInt :=
  if x % 5 = 1 then 1 else if x % 5 = 2 then ⟨0, 1⟩ else if x % 5 = 3 then ⟨0, -1⟩
  else if x % 5 = 4 then -1 else 0

/-- The Legendre symbol `(x/3)`: `1`, `−1`, `0` for `x ≡ 1, 2, 0 (mod 3)`. -/
def n25_gleg3 (x : ℤ) : ℤ := if x % 3 = 1 then 1 else if x % 3 = 2 then -1 else 0

/-- `χ₀(x + y√15) = (−1)^y (x/3) ψ₅(x)`. -/
def n25_gχ0 (α : ℤ√15) : GaussianInt :=
  ((-1) ^ α.im.natAbs * n25_gleg3 α.re : ℤ) * n25_gψ5 α.re

/-- The fundamental unit `ε = 4 + √15` of `ℤ[√15]` (inverse `4 − √15`). -/
def n25_gε : (ℤ√15)ˣ := ⟨⟨4, 1⟩, ⟨4, -1⟩, by decide, by decide⟩

lemma n25_gleg3_eq_jacobiSym (x : ℤ) : n25_gleg3 x = jacobiSym x 3 := by
  have h0 := Int.emod_nonneg x (show (3 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos x (show (0 : ℤ) < 3 by norm_num)
  rw [jacobiSym.mod_left, n25_gleg3]
  generalize x % 3 = r at h0 h1 ⊢
  interval_cases r <;> decide +kernel

/-! ## Multiplicativity of the three factors -/

lemma n25_gψ5_mul (a b c : ℤ) : n25_gψ5 (a * b + 15 * c) = n25_gψ5 a * n25_gψ5 b := by
  have h : (a * b + 15 * c) % 5 = a % 5 * (b % 5) % 5 := by
    rw [← Int.mul_emod, show a * b + 15 * c = a * b + 5 * (3 * c) by ring,
      Int.add_mul_emod_self_left]
  have ha0 := Int.emod_nonneg a (show (5 : ℤ) ≠ 0 by norm_num)
  have ha1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 5 by norm_num)
  have hb0 := Int.emod_nonneg b (show (5 : ℤ) ≠ 0 by norm_num)
  have hb1 := Int.emod_lt_of_pos b (show (0 : ℤ) < 5 by norm_num)
  simp only [n25_gψ5, h]
  generalize a % 5 = r at ha0 ha1 ⊢
  generalize b % 5 = s at hb0 hb1 ⊢
  interval_cases r <;> interval_cases s <;> decide

lemma n25_gleg3_mul (a b c : ℤ) : n25_gleg3 (a * b + 15 * c) = n25_gleg3 a * n25_gleg3 b := by
  have h : (a * b + 15 * c) % 3 = a % 3 * (b % 3) % 3 := by
    rw [← Int.mul_emod, show a * b + 15 * c = a * b + 3 * (5 * c) by ring,
      Int.add_mul_emod_self_left]
  have ha0 := Int.emod_nonneg a (show (3 : ℤ) ≠ 0 by norm_num)
  have ha1 := Int.emod_lt_of_pos a (show (0 : ℤ) < 3 by norm_num)
  have hb0 := Int.emod_nonneg b (show (3 : ℤ) ≠ 0 by norm_num)
  have hb1 := Int.emod_lt_of_pos b (show (0 : ℤ) < 3 by norm_num)
  simp only [n25_gleg3, h]
  generalize a % 3 = r at ha0 ha1 ⊢
  generalize b % 3 = s at hb0 hb1 ⊢
  interval_cases r <;> interval_cases s <;> decide

lemma n25_gsign_eq (y : ℤ) : (-1 : ℤ) ^ y.natAbs = if y % 2 = 0 then 1 else -1 := by
  split_ifs with h
  · exact (Int.natAbs_even.2 (Int.even_iff.2 h)).neg_one_pow
  · exact (Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))).neg_one_pow

/-- The parity of `y` is additive on the elements `x + y√15` with `x + y` odd. -/
lemma n25_gsign_mul {x₁ y₁ x₂ y₂ : ℤ} (h₁ : (x₁ + y₁) % 2 = 1) (h₂ : (x₂ + y₂) % 2 = 1) :
    (-1 : ℤ) ^ (x₁ * y₂ + y₁ * x₂).natAbs = (-1) ^ y₁.natAbs * (-1) ^ y₂.natAbs := by
  have h : (x₁ * y₂ + y₁ * x₂) % 2 = (x₁ % 2 * (y₂ % 2) + y₁ % 2 * (x₂ % 2)) % 2 := by
    rw [Int.add_emod, Int.mul_emod x₁, Int.mul_emod y₁]
    exact (Int.add_emod _ _ 2).symm
  simp only [n25_gsign_eq, h]
  have e1 : x₁ % 2 = 1 - y₁ % 2 := by omega
  have e2 : x₂ % 2 = 1 - y₂ % 2 := by omega
  rw [e1, e2]
  rcases Int.emod_two_eq_zero_or_one y₁ with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one y₂ with h2 | h2 <;> simp [h1, h2]

/-! ## Elements of norm prime to `30` -/

/-- For `α = x + y√15` of norm prime to `30`: `x + y` is odd, `3 ∤ x`, `5 ∤ x`. -/
lemma n25_gcoprime {α : ℤ√15} (h : IsCoprime α.norm 30) :
    (α.re + α.im) % 2 = 1 ∧ α.re % 3 ≠ 0 ∧ α.re % 5 ≠ 0 := by
  obtain ⟨u, v, huv⟩ := h
  rw [Zsqrtd.norm] at huv
  set x := α.re
  set y := α.im
  refine ⟨?_, fun h3 ↦ ?_, fun h5 ↦ ?_⟩
  · by_contra hc
    obtain ⟨k, hk⟩ : ∃ k, x = y + 2 * k := ⟨(x - y) / 2, by omega⟩
    have e : u * (x * x - 15 * y * y) + v * 30 =
        2 * (u * (2 * k * k + 2 * k * y - 7 * y * y) + 15 * v) := by rw [hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, x = 3 * k := ⟨x / 3, by omega⟩
    have e : u * (x * x - 15 * y * y) + v * 30 = 3 * (u * (3 * k * k - 5 * y * y) + 10 * v) := by
      rw [hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, x = 5 * k := ⟨x / 5, by omega⟩
    have e : u * (x * x - 15 * y * y) + v * 30 = 5 * (u * (5 * k * k - 3 * y * y) + 6 * v) := by
      rw [hk]; ring
    omega

/-- `χ₀` is multiplicative on the elements of norm prime to `30`. -/
theorem n25_gχ0_mul {α β : ℤ√15} (hα : IsCoprime α.norm 30) (hβ : IsCoprime β.norm 30) :
    n25_gχ0 (α * β) = n25_gχ0 α * n25_gχ0 β := by
  have h1 := (n25_gcoprime hα).1
  have h2 := (n25_gcoprime hβ).1
  have hre : (α * β).re = α.re * β.re + 15 * (α.im * β.im) := by
    rw [Zsqrtd.re_mul]; ring
  have him : (α * β).im = α.re * β.im + α.im * β.re := Zsqrtd.im_mul α β
  rw [n25_gχ0, n25_gχ0, n25_gχ0, hre, him, n25_gψ5_mul, n25_gleg3_mul, n25_gsign_mul h1 h2]
  push_cast
  ring

/-- The values of `χ₀` on the elements of norm prime to `30` are fourth roots of unity. -/
theorem n25_gχ0_pow_four {α : ℤ√15} (hα : IsCoprime α.norm 30) : n25_gχ0 α ^ 4 = 1 := by
  obtain ⟨-, h3, h5⟩ := n25_gcoprime hα
  have ha0 := Int.emod_nonneg α.re (show (3 : ℤ) ≠ 0 by norm_num)
  have ha1 := Int.emod_lt_of_pos α.re (show (0 : ℤ) < 3 by norm_num)
  have hb0 := Int.emod_nonneg α.re (show (5 : ℤ) ≠ 0 by norm_num)
  have hb1 := Int.emod_lt_of_pos α.re (show (0 : ℤ) < 5 by norm_num)
  rw [n25_gχ0, n25_gsign_eq, n25_gleg3, n25_gψ5]
  generalize α.re % 3 = r at h3 ha0 ha1 ⊢
  generalize α.re % 5 = s at h5 hb0 hb1 ⊢
  generalize α.im % 2 = t
  by_cases ht : t = 0
  · subst ht
    interval_cases r <;> interval_cases s <;>
      first | exact absurd rfl h3 | exact absurd rfl h5 | decide
  · simp only [ht, ↓reduceIte]
    interval_cases r <;> interval_cases s <;>
      first | exact absurd rfl h3 | exact absurd rfl h5 | decide

/-- `χ₀(ᾱ) = χ₀(α)`. -/
theorem n25_gχ0_star (α : ℤ√15) : n25_gχ0 (star α) = n25_gχ0 α := by
  rw [n25_gχ0, n25_gχ0, Zsqrtd.re_star, Zsqrtd.im_star, Int.natAbs_neg]

/-! ## The units -/

lemma n25_gunit_coprime (u : (ℤ√15)ˣ) : IsCoprime (u : ℤ√15).norm 30 := by
  have h := Zsqrtd.norm_eq_one_iff.2 u.isUnit
  rcases Int.natAbs_eq (u : ℤ√15).norm with e | e <;> rw [e, h]
  · exact isCoprime_one_left
  · exact isCoprime_one_left.neg_left

/-- `χ₀` on the units, as a homomorphism of monoids. -/
def n25_gχ0Units : (ℤ√15)ˣ →* GaussianInt where
  toFun u := n25_gχ0 u
  map_one' := by decide
  map_mul' u v := by
    rw [Units.val_mul]
    exact n25_gχ0_mul (n25_gunit_coprime u) (n25_gunit_coprime v)

/-- Every unit of `ℤ[√15]` has norm `1` (`x² − 15y² = −1` is impossible modulo `3`). -/
lemma n25_gunit_norm (u : (ℤ√15)ˣ) : (u : ℤ√15).norm = 1 := by
  have h := Zsqrtd.norm_eq_one_iff.2 u.isUnit
  rcases Int.natAbs_eq (u : ℤ√15).norm with e | e
  · rw [e, h]; rfl
  · exfalso
    rw [h, Zsqrtd.norm] at e
    set x := (u : ℤ√15).re
    set y := (u : ℤ√15).im
    obtain ⟨k, r, hk, hr0, hr3⟩ : ∃ k r, x = 3 * k + r ∧ 0 ≤ r ∧ r < 3 :=
      ⟨x / 3, x % 3, by omega, by omega, by omega⟩
    have e2 : x * x - 15 * y * y = 3 * (3 * k * k + 2 * k * r - 5 * y * y) + r * r := by
      rw [hk]; ring
    interval_cases r <;> omega

/-- `(4, 1)` is the fundamental solution of `x² − 15y² = 1`. -/
lemma n25_gfundamental : Pell.IsFundamental (Pell.Solution₁.mk (d := 15) 4 1 (by norm_num)) := by
  refine ⟨by simp, by simp, fun {b} hb ↦ ?_⟩
  rw [Pell.Solution₁.x_mk]
  by_contra hc
  have hp := b.prop
  have h2 : b.x = 2 ∨ b.x = 3 := by omega
  generalize b.y ^ 2 = t at hp
  rcases h2 with h2 | h2 <;> rw [h2] at hp <;> omega

/-- The units of `ℤ[√15]` are the `±(4 + √15)^k`, `k ∈ ℤ`. -/
theorem n25_gunits (u : (ℤ√15)ˣ) : ∃ k : ℤ, u = n25_gε ^ k ∨ u = -n25_gε ^ k := by
  have hmem : (u : ℤ√15) ∈ unitary (ℤ√15) :=
    Zsqrtd.norm_eq_one_iff_mem_unitary.1 (n25_gunit_norm u)
  obtain ⟨k, hk⟩ := n25_gfundamental.eq_zpow_or_neg_zpow ⟨(u : ℤ√15), hmem⟩
  have hε : ∀ k : ℤ, ((Pell.Solution₁.mk (d := 15) 4 1 (by norm_num) ^ k : Pell.Solution₁ 15) :
      ℤ√15) = ((n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) := fun k ↦ by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow,
        Units.val_pow_eq_pow_val]
      rfl
  refine ⟨k, hk.imp (fun h ↦ Units.ext ?_) fun h ↦ Units.ext ?_⟩
  · rw [← hε k, ← h]
  · rw [Units.val_neg, ← hε k]
    exact congrArg (Subtype.val) h

/-- `χ₀` is `1` on every unit of `ℤ[√15]`. -/
theorem n25_gχ0_unit (u : (ℤ√15)ˣ) : n25_gχ0 u = 1 := by
  have h1 : ∀ k : ℤ, n25_gχ0Units (n25_gε ^ k) = 1 := fun k ↦ by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, map_pow, show n25_gχ0Units n25_gε = 1 by decide, one_pow]
    · rw [zpow_neg, zpow_natCast, ← inv_pow, map_pow, show n25_gχ0Units n25_gε⁻¹ = 1 by decide,
        one_pow]
  have hneg : n25_gχ0Units (-1) = 1 := by decide
  obtain ⟨k, rfl | rfl⟩ := n25_gunits u
  · exact h1 k
  · have := map_mul n25_gχ0Units (-1) (n25_gε ^ k)
    rw [neg_one_mul, hneg, h1 k, one_mul] at this
    exact this

/-- `χ₀(±(4 + √15)^k) = 1` for all `k ∈ ℤ`. -/
theorem n25_gχ0_zpow (k : ℤ) :
    n25_gχ0 ((n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) = 1 ∧
      n25_gχ0 ((-n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) = 1 :=
  ⟨n25_gχ0_unit _, n25_gχ0_unit _⟩

/-! ## Lemma P313 (a) -/

/-- **v235 Lemma P313 (a)**: the map `χ₀(x + y√15) = (−1)^y (x/3) ψ₅(x)` on the elements of
`𝒪_K = ℤ[√15]` prime to `30` is multiplicative, trivial on the unit group
`𝒪_K^× = ⟨−1, 4 + √15⟩` and invariant under conjugation.

Scope: `ℤ[√15]` is Mathlib's `ℤ√15`; `α` is prime to `30` if `IsCoprime α.norm 30`
(`α.norm = x² − 15y²`); the values lie in `ℤ[i]` (`GaussianInt`) instead of `ℂ`, `ψ₅` and `(x/3)`
are the explicit functions `n25_gψ5`, `n25_gleg3` of `x mod 5`, `x mod 3`
(`n25_gleg3_eq_jacobiSym`), and `χ₀` is defined on all of `ℤ[√15]` (with value `0` if `3 ∣ x` or
`5 ∣ x`). The eight clauses: the elements prime to `30` are closed under multiplication and `χ₀`
is multiplicative on them; `χ₀(1) = 1`; the values on them are fourth roots of unity; every unit
is `±(4 + √15)^k` with `k ∈ ℤ` (`n25_gε = 4 + √15`); `χ₀(−1) = χ₀(4 + √15) = 1`;
`χ₀(±(4 + √15)^k) = 1` for all `k ∈ ℤ`; `χ₀(u) = 1` for every unit `u`; `χ₀(ᾱ) = χ₀(α)` for all
`α` (`star` is the conjugation). Nothing is omitted.

[formalises: v235 Lemma P313 (a)] -/
theorem n25_lemmaP313_a :
    (∀ α β : ℤ√15, IsCoprime α.norm 30 → IsCoprime β.norm 30 →
      IsCoprime (α * β).norm 30 ∧ n25_gχ0 (α * β) = n25_gχ0 α * n25_gχ0 β) ∧
    n25_gχ0 1 = 1 ∧
    (∀ α : ℤ√15, IsCoprime α.norm 30 → n25_gχ0 α ^ 4 = 1) ∧
    (∀ u : (ℤ√15)ˣ, ∃ k : ℤ, u = n25_gε ^ k ∨ u = -n25_gε ^ k) ∧
    (n25_gχ0 (-1) = 1 ∧ n25_gχ0 ⟨4, 1⟩ = 1) ∧
    (∀ k : ℤ, n25_gχ0 ((n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) = 1 ∧
      n25_gχ0 ((-n25_gε ^ k : (ℤ√15)ˣ) : ℤ√15) = 1) ∧
    (∀ u : (ℤ√15)ˣ, n25_gχ0 u = 1) ∧
    ∀ α : ℤ√15, n25_gχ0 (star α) = n25_gχ0 α :=
  ⟨fun α β hα hβ ↦ ⟨by rw [Zsqrtd.norm_mul]; exact hα.mul_left hβ, n25_gχ0_mul hα hβ⟩,
    by decide, fun _ hα ↦ n25_gχ0_pow_four hα, n25_gunits, ⟨by decide, by decide⟩,
    n25_gχ0_zpow, n25_gχ0_unit, n25_gχ0_star⟩

end MockTheta.N25
