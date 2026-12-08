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

Everything is formal: power series in `z` (or `y`) over a commutative ring or field, with `q` an
element of it. Parts (ii)–(iv) of Proposition C2 (bilateral series, a false theta identity) and
the second statement of Lemma P47 (the series `O` in `1/z`) are not done here.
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
