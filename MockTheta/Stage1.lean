module

public import MockTheta.Theorem32
import Mathlib.Tactic

/-!
# Stage 1: the functional equations of the family and of `H`, and the Casoratian

* `fam_functional_eq`: `𝔉(z) = 1 + zq·𝔉(zq) − zqy·𝔉(zq²)` for every `y` (v41; v42 §1);
  at `y = −q` this is the first statement of **Lemma P47** (v78),
  `F(z) = 1 + zq·F(zq) + zq²·F(zq²)`.
* `lemmaW_v30`: **Lemma W** of v30, `H(y) − H(yr) = y·r^{1/4}·H(y·r^{1/2})` and
  `H(y)·H(−y·r^{1/2}) + H(−y)·H(y·r^{1/2}) = 2` (the second is Theorem 32 (c)).
* `propositionC1`, `propositionC2_i`: **Propositions C1** and **C2 (i)** of v29, in any
  commutative ring with any map `σ` for the shift `z ↦ zq`: the proofs use only the two
  equations `L·h = 0`, `L·F = 1`, so they apply to the bilateral series `B` as well.

* `lemmaP47_O`, `lemmaP47_bilateral`, `lemmaP47_whole`: the second statement of **Lemma P47**:
  the other half `O(z) = −F̌(1/z)/(2z)` (a power series in `1/z`) satisfies the same equation,
  and the coefficients of `F − O` over `ℤ` satisfy it without the `1`.

Everything is formal: power series in `z` (or `y`, or `1/z`) over a commutative ring or field,
with `q` an element of it. Parts (ii)–(iv) of Proposition C2 (bilateral series, a false theta
identity) are not done here.
-/

open Finset PowerSeries
open scoped QTheory

@[expose] public section

namespace MockTheta

section family

variable {R : Type*} [CommRing R]

/-- The family `𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)ₙ` as a power series in `z`, for any `q`. -/
noncomputable def famQ (q y : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ q ^ ((n + 1).choose 2) * (y; q)_n

lemma fam_eq_famQ {F : Type*} [Field F] (p y : F) : fam p y = famQ (p ^ 4) y := rfl

/-- **The functional equation of the family**: `𝔉(z) = 1 + zq·𝔉(zq) − zqy·𝔉(zq²)`
(v41, step 1 of the proof of Theorem 31, for `y = −r`; v42 §1, Remarks, for every `y`). -/
theorem fam_functional_eq (q y : R) :
    famQ q y = 1 + C q * X * rescale q (famQ q y) - C (q * y) * X * rescale (q ^ 2) (famQ q y) := by
  ext n
  rcases n with _ | n
  · simp [famQ]
  rw [map_sub, map_add, mul_comm (C q), mul_comm (C (q * y)), mul_assoc, mul_assoc,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_rescale]
  simp only [famQ, coeff_mk, coeff_one, Nat.succ_ne_zero, ite_false, zero_add]
  rw [qPochhammer_succ', Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]
  ring

/-- Lemma P47 of v78 in its own notation: `F(z) = 1 + zq·F(zq) + zq²·F(zq²)` for
`F(z) = 𝔉(z, −q; q) = Σ zⁿ q^{n(n+1)/2} (−q;q)ₙ`.

[formalises: v78 Lemma P47 (F)] -/
theorem lemmaP47 (q : R) :
    famQ q (-q) = 1 + C q * X * rescale q (famQ q (-q)) +
      C (q ^ 2) * X * rescale (q ^ 2) (famQ q (-q)) := by
  have h := fam_functional_eq q (-q)
  rw [show q * -q = -q ^ 2 by ring, map_neg, neg_mul, neg_mul, sub_neg_eq_add] at h
  exact h

end family

section otherHalf

variable {K : Type*} [Field K]

/-- `F̌(w) = Σ_{n≥0} wⁿq^{n²+n}/(−q;q)_n` (v75, v78), as a power series in `w`. -/
noncomputable def famCheck (q : K) : K⟦X⟧ := PowerSeries.mk fun n ↦ q ^ (n ^ 2 + n) / (-q; q)_n

/-- The other half `O(z) = −F̌(1/z)/(2z)` as a power series in `w = 1/z`: `O = −½·w·F̌(w)`. -/
noncomputable def otherHalf (q : K) : K⟦X⟧ := -(C (2⁻¹ : K)) * X * famCheck q

/-- `zq·O(zq)` as a power series in `w = 1/z`: `zq·O(zq) = −½F̌(w/q)`; `zq²·O(zq²)` is the same
with `q²`. -/
noncomputable def otherHalfShift (q : K) (k : ℕ) : K⟦X⟧ :=
  -(C (2⁻¹ : K)) * rescale (q ^ k)⁻¹ (famCheck q)

/-- **Lemma P47** (v78), the other half: `O(z) = 1 + zq·O(zq) + zq²·O(zq²)`, as an identity of
power series in `w = 1/z` (`zq^k·O(zq^k) = otherHalfShift q k`). -/
theorem lemmaP47_O (q : K) (hq : q ≠ 0) (hP : ∀ n, (-q; q)_n ≠ 0) (h2 : (2 : K) ≠ 0) :
    otherHalf q = 1 + otherHalfShift q 1 + otherHalfShift q 2 := by
  ext n
  simp only [otherHalf, otherHalfShift, map_add, neg_mul, map_neg, coeff_C_mul, coeff_rescale]
  rcases n with _ | n
  · simp [famCheck, coeff_one, qPochhammer_zero]
    field_simp
    ring
  rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  simp only [famCheck, coeff_mk, coeff_one, Nat.succ_ne_zero, ite_false, zero_add]
  have h1 := hP n
  have h3 : (1 : K) + q ^ (n + 1) ≠ 0 := by
    intro h; apply hP (n + 1)
    rw [qPochhammer_succ', show (1 : K) - -q * q ^ n = 1 + q ^ (n + 1) by ring, h, mul_zero]
  rw [qPochhammer_succ', show (1 : K) - -q * q ^ n = 1 + q ^ (n + 1) by ring]
  simp only [inv_pow, pow_one]
  field_simp
  ring

/-- The coefficients of the bilateral sum `F − O`: `a_n = q^{n(n+1)/2}(−q;q)_n` for `n ≥ 0` and
`a_{−m−1} = ½q^{m²+m}/(−q;q)_m` for `m ≥ 0`. -/
noncomputable def bilatCoeff (q : K) : ℤ → K
  | Int.ofNat n => q ^ ((n + 1).choose 2) * (-q; q)_n
  | Int.negSucc m => 2⁻¹ * (q ^ (m ^ 2 + m) / (-q; q)_m)

/-- **Lemma P47** (v78): `F − O` solves the equation without the `1`, i.e. its coefficients
satisfy `a_n = qⁿ(1 + qⁿ)·a_{n−1}` for every `n ∈ ℤ` (the coefficient of `zⁿ` in
`G(z) = zq·G(zq) + zq²·G(zq²)`). -/
theorem lemmaP47_bilateral (q : K) (hq : q ≠ 0) (hP : ∀ n, (-q; q)_n ≠ 0) (h2 : (2 : K) ≠ 0)
    (n : ℤ) : bilatCoeff q n = q ^ n * (1 + q ^ n) * bilatCoeff q (n - 1) := by
  rcases n with (_ | n) | m
  · rw [show (Int.ofNat 0 : ℤ) - 1 = Int.negSucc 0 from rfl]
    simp only [bilatCoeff, qPochhammer_zero]
    simp
    field_simp
    norm_num
  · rw [show (Int.ofNat (n + 1) : ℤ) - 1 = Int.ofNat n by simp, show Int.ofNat (n + 1) =
      ((n + 1 : ℕ) : ℤ) from rfl, zpow_natCast]
    simp only [bilatCoeff]
    rw [qPochhammer_succ', Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]
    ring
  · rw [show Int.negSucc m - 1 = Int.negSucc (m + 1) by simp [Int.negSucc_eq]; ring]
    simp only [bilatCoeff]
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    have h1 := hP m
    have h3 : (1 : K) + q ^ (m + 1) ≠ 0 := by
      intro h; apply hP (m + 1); rw [qPochhammer_succ']
      rw [show (1 : K) - -q * q ^ m = 1 + q ^ (m + 1) by ring, h, mul_zero]
    rw [qPochhammer_succ', show (1 : K) - -q * q ^ m = 1 + q ^ (m + 1) by ring]
    field_simp
    simp only [Nat.succ_eq_add_one]
    ring

/-- **Lemma P47** (v78), as a whole: `F(z) = 1 + zq·F(zq) + zq²·F(zq²)`; the other half
`O(z) = −F̌(1/z)/(2z)` satisfies the same equation; and `F − O` satisfies it without the `1`.

Scope: formal power series in `z` (for `F`) and in `w = 1/z` (for `O`) over a field `K`, with
`q ∈ K`; for `O` and `F − O` the hypotheses `q ≠ 0`, `(−q;q)_n ≠ 0` (which hold for complex
`0 < |q| < 1`) and `2 ≠ 0` in `K` (for the `½`) are explicit; `F − O` is stated through its
coefficients over `ℤ` (`bilatCoeff`), since the bilateral sum is not an element of a ring of
formal series; convergence for `|q| < 1` is not formalised.

[formalises: v78 Lemma P47] -/
theorem lemmaP47_whole (q : K) (hq : q ≠ 0) (hP : ∀ n, (-q; q)_n ≠ 0) (h2 : (2 : K) ≠ 0) :
    famQ q (-q) = 1 + C q * X * rescale q (famQ q (-q)) +
      C (q ^ 2) * X * rescale (q ^ 2) (famQ q (-q)) ∧
    otherHalf q = 1 + otherHalfShift q 1 + otherHalfShift q 2 ∧
    ∀ n : ℤ, bilatCoeff q n = q ^ n * (1 + q ^ n) * bilatCoeff q (n - 1) :=
  ⟨lemmaP47 q, lemmaP47_O q hq hP h2, lemmaP47_bilateral q hq hP h2⟩

end otherHalf

section lemmaW

variable {F : Type*} [Field F]

/-- The recursion of `1/(r;r)ₘ` for `H`: `H(y) − H(yr) = y·r^{1/4}·H(y·r^{1/2})`, `r = p⁴`. -/
theorem nahmH_sub_rescale (p : F) (hq : ∀ m, (p ^ 4; p ^ 4)_m ≠ 0) :
    nahmH p - rescale (p ^ 4) (nahmH p) = C p * X * rescale (p ^ 2) (nahmH p) := by
  ext n
  rw [map_sub, coeff_rescale]
  rcases n with _ | n
  · simp [nahmH]
  rw [mul_comm (C p), mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_rescale]
  simp only [nahmH, coeff_mk]
  have h1 := hq n
  have h2 := hq (n + 1)
  rw [qPochhammer_succ'] at h2 ⊢
  have h3 : 1 - p ^ 4 * (p ^ 4) ^ n ≠ 0 := right_ne_zero_of_mul h2
  field_simp
  ring

/-- **Lemma W** (v30): `H(y) − H(yr) = y·r^{1/4}·H(y·r^{1/2})` and
`H(y)·H(−y·r^{1/2}) + H(−y)·H(y·r^{1/2}) = 2`, as power series in `y` with `r = p⁴`.

[formalises: v30 Lemma W] -/
theorem lemmaW_v30 (p : F) (hp : p ≠ 0) (hq : ∀ m, (p ^ 4; p ^ 4)_m ≠ 0) :
    nahmH p - rescale (p ^ 4) (nahmH p) = C p * X * rescale (p ^ 2) (nahmH p) ∧
    nahmH p * rescale (-1) (rescale (p ^ 2) (nahmH p)) +
        rescale (-1) (nahmH p) * rescale (p ^ 2) (nahmH p) = C 2 := by
  refine ⟨nahmH_sub_rescale p hq, ?_⟩
  rw [mul_comm (rescale (-1) (nahmH p))]
  exact theorem32_c p hp hq

end lemmaW

section casoratian

variable {A : Type*} [CommRing A]

/-- **Proposition C1** (v29). Let `σ` stand for the shift `z ↦ zq`, and let `h` solve
`L·h = 0` and `F` solve `L·F = 1`, where `L·y = y − zq·σy − zq²·σ²y`. Then the Casoratian
`D_h = h·σF − σh·F` satisfies `D_h + zq²·σD_h = −σh`. Only the two equations are used, so this
holds in any commutative ring, for any `σ` that is a ring homomorphism.

[formalises: v29 Proposition C1] -/
theorem propositionC1 (σ : A →+* A) (z q h F : A)
    (hh : h - z * q * σ h - z * q ^ 2 * σ (σ h) = 0)
    (hF : F - z * q * σ F - z * q ^ 2 * σ (σ F) = 1) :
    (h * σ F - σ h * F) + z * q ^ 2 * σ (h * σ F - σ h * F) = -σ h := by
  rw [map_sub, map_mul, map_mul]
  linear_combination σ F * hh - σ h * hF

/-- **Proposition C2 (i)** (v29): for `B = F + G`, the Casoratian of `B` equals that of `G`,
`B·σF − σB·F = G·σF − σG·F`.

[formalises: v29 Proposition C2 (i)] -/
theorem propositionC2_i (σ : A →+* A) (F G : A) :
    (F + G) * σ F - σ (F + G) * F = G * σ F - σ G * F := by
  rw [map_add]
  ring

end casoratian

end MockTheta
