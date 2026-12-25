module

public import MockTheta.LemmaP104
public import MockTheta.LemmaP137
import Mathlib.Tactic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Lemma P138 (v152): the weights `ψ_r` at `q = 1/Q`

`ψ_m(x) = Σ_{r<m} q^{−r(m−1−r)}[m + r; 2r + 1]x^{−r}(qx)_r` (Lemma P104 of v128). Here, for any
`q ≠ 0` in any field:

* `ψ_{r+1}(x) = (x⁻¹ + qx)ψ_r(x) + (1 − qx)ψ_r(qx) − qψ_{r−1}(x)`, which at `q = 1/Q` is
  Lemma P138 (i);
* `ψ_r(1) = Σ_{i<r} q^{−i(r−1−i)}`, which at `q = 1/Q` is Lemma P138 (ii).

The proof of (ii) follows v152: the generating function `T(w) = Σ_r ψ_r(1)w^{r−1}` is
`Σ_n T_n(w)` and satisfies `T(w) − Q·w²·T(Qw) = (1 + w)/(1 − w)` by a telescoping sum. Here the
expansion `T = Σ_n T_n` is read off from the coefficients `B_{r,n}` directly: for fixed `n`,
`Σ_r B_{r,n}w^{r−1} = wⁿ/Π_{i≤n}(1 − q^{−i}w)(1 − q^{i+1}w)` by the recurrence of the `B_{r,n}`
(Step 4 of Lemma P104), so the values `ψ_r(Q^{−n})` for `n ≥ 1` are not needed.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.V152

open MockTheta.V128

variable {F : Type*} [Field F]

/-! ## The weights and their recurrence -/

/-- The Newton basis `f_r(x) = x^{−r}(qx)_r`. -/
noncomputable def fN (q x : F) (r : ℕ) : F := x ^ (-(r : ℤ)) * (q * x; q)_r

/-- `ψ_m(x) = Σ_{r<m} q^{−r(m−1−r)}[m + r; 2r + 1]x^{−r}(qx)_r` (Lemma P104 of v128). -/
noncomputable def psi (q x : F) (m : ℕ) : F := ∑ r ∈ range m, Bψ q m r * fN q x r

/-- `ψ̃_m(x)`: `ψ_m` at `q = 1/Q`. -/
noncomputable def psiT (Q x : F) (m : ℕ) : F := psi Q⁻¹ x m

lemma fN_op {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (r : ℕ) :
    (x⁻¹ + q * x) * fN q x r + (1 - q * x) * fN q (q * x) r =
      fN q x (r + 1) + (q ^ (r + 1) + q ^ (-(r : ℤ))) * fN q x r := by
  simp only [fN]
  have h1 : (q * x; q)_(r + 1) = (q * x; q)_r * (1 - q * x * q ^ r) := qPochhammer_succ'
  have h2 : (q * x; q)_(r + 1) = (1 - q * x) * (q * x * q; q)_r := qPochhammer_succ
  rw [mul_comm (q * x) q] at h2
  have hqx : q * x ≠ 0 := mul_ne_zero hq hx
  have e1 : (q * x) ^ (-(r : ℤ)) = q ^ (-(r : ℤ)) * x ^ (-(r : ℤ)) := mul_zpow q x _
  have e2 : x ^ (-((r + 1 : ℕ) : ℤ)) = x⁻¹ * x ^ (-(r : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hx]; congr 1; push_cast; ring
  have e3 : q ^ (-(r : ℤ)) * q ^ r = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
  have e4 : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  rw [e1, e2]
  linear_combination x ^ (-(r : ℤ)) * ((q ^ (-(r : ℤ)) - x⁻¹) * h1 - q ^ (-(r : ℤ)) * h2) +
    x ^ (-(r : ℤ)) * (q * x; q)_r * (-(q * x) * e3 + q * q ^ r * e4)

/-- `ψ₀ = 0`, `ψ₁ = 1`. -/
lemma psi_zero (q x : F) : psi q x 0 = 0 := by simp [psi]

lemma psi_one (q x : F) : psi q x 1 = 1 := by simp [psi, Bψ_zero, fN, qChoose_self]

lemma sum_ext_range (g : ℕ → F) {m N : ℕ} (h : m ≤ N) (hz : ∀ r, m ≤ r → g r = 0) :
    ∑ r ∈ range m, g r = ∑ r ∈ range N, g r := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [sum_range_add, sum_eq_zero (s := range d) fun r _ ↦ hz (m + r) (by omega), add_zero]

lemma psi_rec {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (m : ℕ) :
    psi q x (m + 2) = (x⁻¹ + q * x) * psi q x (m + 1) + (1 - q * x) * psi q (q * x) (m + 1) -
      q * psi q x m := by
  have hz : ∀ m r, m ≤ r → Bψ q m r = 0 := fun m r h ↦ Bψ_eq_zero q h
  set t : ℕ → F := fun r ↦ q ^ (r + 1) + q ^ (-(r : ℤ)) with ht
  set f := fN q x
  have hL : psi q x (m + 2) = Bψ q (m + 2) 0 * f 0 +
      ∑ r ∈ range (m + 1), Bψ q (m + 2) (r + 1) * f (r + 1) := by
    rw [psi, sum_range_succ']; ring
  have hS : ∑ r ∈ range (m + 1), Bψ q (m + 2) (r + 1) * f (r + 1) =
      ∑ r ∈ range (m + 1), Bψ q (m + 1) r * f (r + 1) +
      ∑ r ∈ range m, t (r + 1) * Bψ q (m + 1) (r + 1) * f (r + 1) -
      ∑ r ∈ range (m + 1), q * (Bψ q m (r + 1) * f (r + 1)) := by
    rw [sum_range_succ (fun r ↦ Bψ q (m + 2) (r + 1) * f (r + 1)),
      sum_range_succ (fun r ↦ Bψ q (m + 1) r * f (r + 1)),
      sum_range_succ (fun r ↦ q * (Bψ q m (r + 1) * f (r + 1))), Bψ_rec hq,
      hz (m + 1) (m + 1) le_rfl, hz m (m + 1) (by omega)]
    have : ∑ r ∈ range m, Bψ q (m + 2) (r + 1) * f (r + 1) =
        ∑ r ∈ range m, Bψ q (m + 1) r * f (r + 1) +
        ∑ r ∈ range m, t (r + 1) * Bψ q (m + 1) (r + 1) * f (r + 1) -
        ∑ r ∈ range m, q * (Bψ q m (r + 1) * f (r + 1)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ ↦ by rw [Bψ_rec hq]; ring
    rw [this]; ring
  have hR : (x⁻¹ + q * x) * psi q x (m + 1) + (1 - q * x) * psi q (q * x) (m + 1) =
      ∑ r ∈ range (m + 1), Bψ q (m + 1) r * f (r + 1) +
        ∑ r ∈ range (m + 1), t r * Bψ q (m + 1) r * f r := by
    rw [psi, psi, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by
      linear_combination Bψ q (m + 1) r * fN_op hq hx r
  have hT : ∑ r ∈ range (m + 1), t r * Bψ q (m + 1) r * f r = t 0 * Bψ q (m + 1) 0 * f 0 +
      ∑ r ∈ range m, t (r + 1) * Bψ q (m + 1) (r + 1) * f (r + 1) := by
    rw [sum_range_succ']; ring
  have hM : q * psi q x m = q * (Bψ q m 0 * f 0) +
      ∑ r ∈ range (m + 1), q * (Bψ q m (r + 1) * f (r + 1)) := by
    rw [psi, sum_ext_range (fun r ↦ Bψ q m r * f r) (Nat.le_add_right m 2)
      (fun r h ↦ by rw [hz m r h, zero_mul]), sum_range_succ', mul_add, mul_sum]
    ring
  rw [hL, hS, hR, hT, Bψ_rec0 q m]
  linear_combination hM

/-- **Lemma P138 (i)** (v152). `ψ̃₁ = 1` (and `ψ̃₀ = 0`), and for `r ≥ 1`:
`ψ̃_{r+1}(x) = (x⁻¹ + x/Q)·ψ̃_r(x) + (1 − x/Q)·ψ̃_r(x/Q) − Q⁻¹·ψ̃_{r−1}(x)`.

Scope: `Q ≠ 0`, `x ≠ 0` in any field; `ψ̃_r` is the closed form of Lemma P104 at `q = 1/Q`
(`psiT`), evaluated at `x`. As identities of Laurent polynomials in `x` over `ℤ[Q, Q⁻¹]`: take the
field of rational functions in `Q`, `x`.

[formalises: v152 Lemma P138 (i)] -/
theorem lemmaP138_i {Q x : F} (hQ : Q ≠ 0) (hx : x ≠ 0) :
    psiT Q x 0 = 0 ∧ psiT Q x 1 = 1 ∧ ∀ r, 1 ≤ r →
      psiT Q x (r + 1) = (x⁻¹ + x / Q) * psiT Q x r + (1 - x / Q) * psiT Q (x / Q) r -
        Q⁻¹ * psiT Q x (r - 1) := by
  refine ⟨psi_zero _ _, psi_one _ _, fun r hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [psiT, div_eq_inv_mul, Nat.add_sub_cancel]
  exact psi_rec (inv_ne_zero hQ) hx m

/-! ## The telescoping sum of v152, as an identity in a field -/

section Tele

variable {E : Type*} [Field E]

/-- `D_n(W) = Π_{i≤n}(1 − q^{−i}W)(1 − q^{i+1}W)`. -/
noncomputable def Dn (q W : E) (n : ℕ) : E :=
  ∏ i ∈ range (n + 1), ((1 - q ^ (-(i : ℤ)) * W) * (1 - q ^ (i + 1) * W))

/-- `T_n(W) = Wⁿ(q; q)_n/D_n(W)`. -/
noncomputable def Tn (q W : E) (n : ℕ) : E := W ^ n * (q; q)_n / Dn q W n

/-- `t_{m+1}(W) = W^{m+1}(q; q)_m(1 − q^{m+1} − q^{m+1}W)/((W; q⁻¹)_{m+1}(qW; q)_{m+1})`. -/
noncomputable def tn (q W : E) (m : ℕ) : E :=
  W ^ (m + 1) * (q; q)_m * (1 - q ^ (m + 1) - q ^ (m + 1) * W) /
    ((∏ i ∈ range (m + 1), (1 - q ^ (-(i : ℤ)) * W)) * ∏ i ∈ range (m + 1), (1 - q ^ (i + 1) * W))

variable {q W : E}

lemma prod_ne (hW : ∀ j : ℤ, 1 - q ^ j * W ≠ 0) (s : Finset ℕ) (g : ℕ → ℤ) :
    ∏ i ∈ s, (1 - q ^ g i * W) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ ↦ hW _

lemma Dn_ne (hW : ∀ j : ℤ, 1 - q ^ j * W ≠ 0) (n : ℕ) : Dn q W n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero (hW _) (by rw [← zpow_natCast]; exact hW _)

lemma tele_step (hq : q ≠ 0) (hW : ∀ j : ℤ, 1 - q ^ j * W ≠ 0) (m : ℕ) :
    Tn q W (m + 1) - q⁻¹ * W ^ 2 * Tn q (q⁻¹ * W) m = tn q W m - tn q W (m + 1) := by
  set A := ∏ i ∈ range m, (1 - q ^ (-((i + 1 : ℕ) : ℤ)) * W) with hA
  set B := ∏ i ∈ range m, (1 - q ^ (((i + 1 : ℕ) : ℤ)) * W) with hB
  set u := q ^ (m + 1) with hu
  have hA0 : A ≠ 0 := prod_ne hW _ _
  have hB0 : B ≠ 0 := prod_ne hW _ _
  have hu0 : u ≠ 0 := pow_ne_zero _ hq
  have hqi : q ^ (-((m + 1 : ℕ) : ℤ)) = u⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hzp : ∀ i : ℕ, q ^ (i + 1) = q ^ ((i + 1 : ℕ) : ℤ) := fun i ↦ (zpow_natCast _ _).symm
  -- the products
  have pA : ∏ i ∈ range (m + 1), (1 - q ^ (-(i : ℤ)) * W) = (1 - W) * A := by
    rw [prod_range_succ', hA]; simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]; ring
  have pA1 : ∏ i ∈ range (m + 1 + 1), (1 - q ^ (-(i : ℤ)) * W) = (1 - W) * A * (1 - u⁻¹ * W) := by
    rw [prod_range_succ, pA, hqi]
  have pB : ∏ i ∈ range (m + 1), (1 - q ^ (i + 1) * W) = B * (1 - u * W) := by
    rw [prod_range_succ]; congr 1; exact prod_congr rfl fun i _ ↦ by rw [hzp]
  have pB1 : ∏ i ∈ range (m + 1 + 1), (1 - q ^ (i + 1) * W) =
      B * (1 - u * W) * (1 - q * u * W) := by
    rw [prod_range_succ, pB, hu]; ring
  have pC : ∏ i ∈ range (m + 1), (1 - q ^ (-(i : ℤ)) * (q⁻¹ * W)) = A * (1 - u⁻¹ * W) := by
    rw [prod_range_succ, hA, ← hqi]
    congr 1
    · refine prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_neg_one, ← mul_assoc, ← zpow_add₀ hq]; congr 3; push_cast; ring
    · rw [← zpow_neg_one, ← mul_assoc, ← zpow_add₀ hq]; congr 3; push_cast; ring
  have pD : ∏ i ∈ range (m + 1), (1 - q ^ (i + 1) * (q⁻¹ * W)) = (1 - W) * B := by
    rw [prod_range_succ']
    simp only [hB, zero_add, pow_one, mul_inv_cancel_left₀ hq, mul_comm (1 - W)]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, pow_succ, mul_assoc _ q, mul_inv_cancel₀ hq, mul_one, hzp]
  have hDn : ∀ (V : E) (n : ℕ), Dn q V n = (∏ i ∈ range (n + 1), (1 - q ^ (-(i : ℤ)) * V)) *
      ∏ i ∈ range (n + 1), (1 - q ^ (i + 1) * V) := fun V n ↦ prod_mul_distrib
  have e1 : (q; q)_(m + 1) = (q; q)_m * (1 - u) := by
    rw [qPochhammer_succ', hu, pow_succ]; ring
  have hW1 : 1 - W ≠ 0 := by simpa using hW 0
  have hW2 : 1 - u⁻¹ * W ≠ 0 := by rw [← hqi]; exact hW _
  have hW3 : 1 - u * W ≠ 0 := by rw [hu, ← zpow_natCast]; exact hW _
  have hW4 : 1 - q * u * W ≠ 0 := by
    rw [hu, ← pow_succ', ← zpow_natCast]; exact hW _
  have hqm : (q⁻¹ * W) ^ m = W ^ m * q * u⁻¹ := by
    rw [mul_pow, inv_pow, hu, pow_succ]; field_simp
  have hD : u - W ≠ 0 := fun h ↦ hW2 (by rw [show W = u by linear_combination -h,
    inv_mul_cancel₀ hu0, sub_self])
  have hD' : -W + u ≠ 0 := by rwa [neg_add_eq_sub]
  have eD : 1 - u⁻¹ * W = (u - W) / u := by field_simp
  have hW4' : 1 - W * u * q ≠ 0 := by rwa [show W * u * q = q * u * W by ring]
  have hW3' : 1 - W * u ≠ 0 := by rwa [mul_comm]
  rw [Tn, Tn, tn, tn, hDn, hDn, pA, pA1, pB, pB1, pC, pD, e1, hqm,
    show m + 1 + 1 = m + 2 by ring, show (q : E) ^ (m + 2) = q * u by rw [hu]; ring, eD, ← hu]
  generalize hc : 1 - q * u * W = c at *
  have hc0 : c ≠ 0 := hc ▸ hW4
  have hcu : q * u * W = 1 - c := by rw [← hc]; ring
  field_simp
  linear_combination (q; q)_m * (u ^ 2 - u) * (W ^ (m + 1) + W ^ (m + 2)) * hcu

lemma tele_zero (hW : ∀ j : ℤ, 1 - q ^ j * W ≠ 0) :
    Tn q W 0 + tn q W 0 = (1 + W) / (1 - W) := by
  have hW1 : 1 - W ≠ 0 := by simpa using hW 0
  have hW2 : 1 - q * W ≠ 0 := by simpa using hW 1
  have hW2' : 1 - W * q ≠ 0 := by rwa [mul_comm]
  simp only [Tn, tn, Dn, zero_add, range_one, prod_singleton, Nat.cast_zero, neg_zero, zpow_zero,
    one_mul, pow_zero, pow_one, qPochhammer_zero, mul_one]
  field_simp
  ring

/-- `Σ_{n<m+1} T_n(W) − Q·W²·Σ_{n<m} T_n(QW) = (1 + W)/(1 − W) − t_{m+1}(W)` (`Q = 1/q`). -/
lemma tele_sum (hq : q ≠ 0) (hW : ∀ j : ℤ, 1 - q ^ j * W ≠ 0) (m : ℕ) :
    ∑ n ∈ range (m + 1), Tn q W n - q⁻¹ * W ^ 2 * ∑ n ∈ range m, Tn q (q⁻¹ * W) n =
      (1 + W) / (1 - W) - tn q W m := by
  induction m with
  | zero => simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, mul_zero,
      sub_zero]; rw [← tele_zero hW]; ring
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (fun n ↦ Tn q (q⁻¹ * W) n)]
    linear_combination ih + tele_step hq hW m

end Tele

/-! ## The generating functions of the columns `B_{·,n}` -/

section PS

/-- `1 − cX`. -/
noncomputable def lin (c : F) : F⟦X⟧ := 1 - C c * X

/-- `Σ_r B_{r+1,n}X^r`: the column `n` of the coefficients of the `ψ_r`. -/
noncomputable def βps (q : F) (n : ℕ) : F⟦X⟧ := PowerSeries.mk fun r ↦ Bψ q (r + 1) n

/-- `Π_{i≤n}(1 − q^{−i}X)(1 − q^{i+1}X)`. -/
noncomputable def Dps (q : F) (n : ℕ) : F⟦X⟧ :=
  ∏ i ∈ range (n + 1), (lin (q ^ (-(i : ℤ))) * lin (q ^ (i + 1)))

lemma lin_mul_lin (a b : F) : lin a * lin b = 1 - C (a + b) * X + C (a * b) * X ^ 2 := by
  simp only [lin, map_add, map_mul]; ring

lemma coeff_quad (f : F⟦X⟧) (a b : F) (i : ℕ) :
    coeff (i + 2) (f * (lin a * lin b)) =
      coeff (i + 2) f - (a + b) * coeff (i + 1) f + a * b * coeff i f := by
  rw [lin_mul_lin, show f * (1 - C (a + b) * X + C (a * b) * X ^ 2) =
      f - C (a + b) * (f * X) + C (a * b) * (f * X ^ 2) by ring, map_add, map_sub,
    coeff_C_mul, coeff_C_mul, coeff_mul_X_pow, show i + 2 = (i + 1) + 1 from rfl,
    coeff_succ_mul_X]

lemma coeff_quad_one (f : F⟦X⟧) (a b : F) :
    coeff 1 (f * (lin a * lin b)) = coeff 1 f - (a + b) * coeff 0 f := by
  rw [lin_mul_lin, show f * (1 - C (a + b) * X + C (a * b) * X ^ 2) =
      f - C (a + b) * (f * X) + C (a * b) * (f * X ^ 2) by ring, map_add, map_sub,
    coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', show 1 = 0 + 1 from rfl, coeff_succ_mul_X]
  simp

lemma coeff_quad_zero (f : F⟦X⟧) (a b : F) : coeff 0 (f * (lin a * lin b)) = coeff 0 f := by
  rw [lin_mul_lin, show f * (1 - C (a + b) * X + C (a * b) * X ^ 2) =
      f - C (a + b) * (f * X) + C (a * b) * (f * X ^ 2) by ring, map_add, map_sub,
    coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', coeff_zero_mul_X]
  simp

lemma Bψ_one_zero (q : F) : Bψ q 1 0 = 1 := by rw [Bψ_zero, qChoose_self]

lemma βps_zero_mul (q : F) : βps q 0 * (lin 1 * lin q) = 1 := by
  ext r
  rcases r with _ | _ | r
  · rw [coeff_quad_zero, βps, coeff_mk, Bψ_one_zero]; simp
  · rw [coeff_quad_one, βps, coeff_mk, coeff_mk, Bψ_rec0 q 0, Bψ_eq_zero q le_rfl]; simp; ring
  · rw [coeff_quad, βps, coeff_mk, coeff_mk, coeff_mk, Bψ_rec0 q (r + 1)]; simp; ring

lemma βps_succ_mul {q : F} (hq : q ≠ 0) (n : ℕ) :
    βps q (n + 1) * (lin (q ^ (-((n + 1 : ℕ) : ℤ))) * lin (q ^ (n + 1 + 1))) = X * βps q n := by
  have hqq : q ^ (-((n + 1 : ℕ) : ℤ)) * q ^ (n + 1 + 1) = q := by
    rw [← zpow_natCast, ← zpow_add₀ hq]; push_cast; ring_nf; exact zpow_one q
  ext r
  rcases r with _ | _ | r
  · rw [coeff_quad_zero, βps, coeff_mk, Bψ_eq_zero q (by omega)]; simp
  · have h1 := coeff_succ_X_mul 0 (βps q n)
    rw [zero_add] at h1
    rw [coeff_quad_one, h1]
    simp only [βps, coeff_mk]
    rw [Bψ_rec hq 0 n, Bψ_eq_zero q (show 1 ≤ n + 1 by omega),
      Bψ_eq_zero q (show 0 ≤ n + 1 by omega)]
    ring
  · rw [coeff_quad, show r + 2 = (r + 1) + 1 from rfl, coeff_succ_X_mul]
    simp only [βps, coeff_mk]
    rw [show r + 1 + 1 + 1 = (r + 1) + 2 by ring, Bψ_rec hq (r + 1) n, hqq]
    ring

lemma βps_mul_Dps {q : F} (hq : q ≠ 0) (n : ℕ) : βps q n * Dps q n = X ^ n := by
  induction n with
  | zero =>
    rw [Dps, zero_add, prod_range_one, Nat.cast_zero, neg_zero, zpow_zero, zero_add, pow_one,
      βps_zero_mul, pow_zero]
  | succ n ih =>
    rw [Dps, prod_range_succ, ← Dps, show βps q (n + 1) * (Dps q n * (lin (q ^ (-((n + 1 : ℕ) : ℤ)))
      * lin (q ^ (n + 1 + 1)))) = βps q (n + 1) * (lin (q ^ (-((n + 1 : ℕ) : ℤ))) *
        lin (q ^ (n + 1 + 1))) * Dps q n by ring, βps_succ_mul hq, mul_assoc, ih, pow_succ']

lemma constantCoeff_lin (c : F) : constantCoeff (lin c) = 1 := by simp [lin]

lemma lin_ne_zero (c : F) : lin c ≠ 0 := fun h ↦ by
  simpa [h] using constantCoeff_lin c

lemma rescale_lin (a c : F) : rescale a (lin c) = lin (c * a) := by
  have hC : rescale a (C c) = C c := by
    ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]
  simp only [lin, map_sub, map_one, map_mul, rescale_X, hC]; ring

end PS

/-! ## In `F((X))`: the generating function of `ψ_r(1)` -/

section Laurent

/-- `F → F((X))`. -/
noncomputable abbrev cL : F →+* F⸨X⸩ := (HahnSeries.ofPowerSeries ℤ F).comp C

/-- `w = X` in `F((X))`. -/
noncomputable abbrev wL : F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F X

lemma ι_lin (c : F) : HahnSeries.ofPowerSeries ℤ F (lin c) = 1 - cL c * wL := by
  simp [lin, cL]

lemma ι_lin_ne (c : F) : (1 : F⸨X⸩) - cL c * wL ≠ 0 := by
  rw [← ι_lin, Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]; exact lin_ne_zero c

variable {q : F}

lemma cL_ne (hq : q ≠ 0) : cL q ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (cL (F := F)).injective]; exact hq

lemma hW_w : ∀ j : ℤ, (1 : F⸨X⸩) - cL q ^ j * wL ≠ 0 := fun j ↦ by
  rw [← map_zpow₀]; exact ι_lin_ne _

lemma hW_w' : ∀ j : ℤ, (1 : F⸨X⸩) - cL q ^ j * ((cL q)⁻¹ * wL) ≠ 0 := fun j ↦ by
  rw [← mul_assoc, ← map_inv₀, ← map_zpow₀, ← map_mul]; exact ι_lin_ne _

lemma ι_Dps (n : ℕ) : HahnSeries.ofPowerSeries ℤ F (Dps q n) = Dn (cL q) wL n := by
  simp only [Dps, Dn, map_prod, map_mul, ι_lin, map_zpow₀, map_pow]

lemma rescale_C' (a c : F) : rescale a (C c) = C c := by
  ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]

lemma ι_rescale_Dps (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ F (rescale q⁻¹ (Dps q n)) = Dn (cL q) ((cL q)⁻¹ * wL) n := by
  simp only [Dps, Dn, map_prod, map_mul, rescale_lin, ι_lin, map_zpow₀, map_pow, map_inv₀]
  refine prod_congr rfl fun i _ ↦ by ring

lemma ι_βps (hq : q ≠ 0) (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ F (βps q n) = wL ^ n / Dn (cL q) wL n := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ F) (βps_mul_Dps hq n)
  rw [map_mul, ι_Dps, map_pow] at h
  exact eq_div_of_mul_eq (Dn_ne hW_w n) h

lemma ι_rescale_βps (hq : q ≠ 0) (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ F (rescale q⁻¹ (βps q n)) =
      ((cL q)⁻¹ * wL) ^ n / Dn (cL q) ((cL q)⁻¹ * wL) n := by
  have h := congrArg (fun f ↦ HahnSeries.ofPowerSeries ℤ F (rescale q⁻¹ f)) (βps_mul_Dps hq n)
  simp only [map_mul, ι_rescale_Dps, map_pow, rescale_X] at h
  refine eq_div_of_mul_eq (Dn_ne hW_w' n) (h.trans ?_)
  simp [cL, map_inv₀]

/-- `Σ_{n<N}(q; q)_n·Σ_r B_{r+1,n}X^r`. -/
noncomputable def Aps (q : F) (N : ℕ) : F⟦X⟧ := ∑ n ∈ range N, C ((q; q)_n) * βps q n

lemma ι_Aps (hq : q ≠ 0) (N : ℕ) :
    HahnSeries.ofPowerSeries ℤ F (Aps q N) = ∑ n ∈ range N, Tn (cL q) wL n := by
  simp only [Aps, map_sum, map_mul, ι_βps hq]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Tn, ← map_qPochhammer (f := cL)]
  simp only [cL, RingHom.coe_comp, Function.comp_apply]
  ring

lemma ι_rescale_Aps (hq : q ≠ 0) (N : ℕ) :
    HahnSeries.ofPowerSeries ℤ F (rescale q⁻¹ (Aps q N)) =
      ∑ n ∈ range N, Tn (cL q) ((cL q)⁻¹ * wL) n := by
  simp only [Aps, map_sum, map_mul, rescale_C', ι_rescale_βps hq]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Tn, ← map_qPochhammer (f := cL)]
  simp only [cL, RingHom.coe_comp, Function.comp_apply]
  ring

/-- The denominators of `t_{m+1}`. -/
noncomputable def Pr (q : F) (m : ℕ) : F⟦X⟧ :=
  (∏ i ∈ range (m + 1), lin (q ^ (-(i : ℤ)))) * ∏ i ∈ range (m + 1), lin (q ^ (i + 1))

/-- `t_{m+1}(w) = w^{m+1}·g_m`. -/
noncomputable def gt (q : F) (m : ℕ) : F⟦X⟧ :=
  C ((q; q)_m) * (1 - C (q ^ (m + 1)) - C (q ^ (m + 1)) * X) * (Pr q m)⁻¹

lemma ι_tn (m : ℕ) :
    tn (cL q) wL m = wL ^ (m + 1) * HahnSeries.ofPowerSeries ℤ F (gt q m) := by
  have hc : constantCoeff (Pr q m) ≠ 0 := by simp [Pr, map_prod, constantCoeff_lin]
  have hinv := congrArg (HahnSeries.ofPowerSeries ℤ F) (PowerSeries.mul_inv_cancel _ hc)
  rw [map_mul, map_one] at hinv
  have hPr : HahnSeries.ofPowerSeries ℤ F (Pr q m) =
      (∏ i ∈ range (m + 1), (1 - cL q ^ (-(i : ℤ)) * wL)) *
        ∏ i ∈ range (m + 1), (1 - cL q ^ (i + 1) * wL) := by
    simp only [Pr, map_mul, map_prod, ι_lin, map_zpow₀, map_pow]
  have hP0 : HahnSeries.ofPowerSeries ℤ F (Pr q m) ≠ 0 := by
    rw [hPr]
    exact mul_ne_zero (prod_ne hW_w _ _) (prod_ne_zero_iff.2 fun i _ ↦ by
      rw [← zpow_natCast]; exact hW_w _)
  rw [gt, map_mul, map_mul, eq_inv_of_mul_eq_one_right hinv, tn, ← hPr,
    ← map_qPochhammer (f := cL)]
  simp only [cL, RingHom.coe_comp, Function.comp_apply, map_sub, map_one, map_mul, map_pow]
  ring

lemma ι_geom : HahnSeries.ofPowerSeries ℤ F ((1 + X) * mk 1) = (1 + wL) / (1 - wL) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ F) (mk_one_mul_one_sub_eq_one (S := F))
  rw [map_mul, map_one, map_sub, map_one] at h
  rw [map_mul, map_add, map_one, eq_div_iff (by simpa using ι_lin_ne (1 : F)), mul_assoc, h,
    mul_one]

/-- `Σ_{n≤m} T_n(w) − Q·w²·Σ_{n<m} T_n(Qw)` as a power series (`Q = 1/q`). -/
noncomputable def Hps (q : F) (m : ℕ) : F⟦X⟧ :=
  Aps q (m + 1) - C q⁻¹ * X ^ 2 * rescale q⁻¹ (Aps q m)

lemma Hps_eq (hq : q ≠ 0) (m : ℕ) : Hps q m = (1 + X) * mk 1 - X ^ (m + 1) * gt q m := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [Hps, map_sub, map_mul, map_mul, map_pow, ι_Aps hq, ι_rescale_Aps hq, map_sub, ι_geom,
    map_mul (HahnSeries.ofPowerSeries ℤ F) (X ^ (m + 1)), map_pow, ← ι_tn,
    show HahnSeries.ofPowerSeries ℤ F (C q⁻¹) = (cL q)⁻¹ by
      simp [cL, map_inv₀]]
  exact tele_sum (W := wL) (cL_ne hq) hW_w m

end Laurent

/-! ## Comparing coefficients -/

section Coeff

variable {q : F}

lemma coeff_Aps (N j : ℕ) (h : j + 1 ≤ N) : coeff j (Aps q N) = psi q 1 (j + 1) := by
  simp only [Aps, map_sum, coeff_C_mul, βps, coeff_mk, psi, fN, one_zpow, mul_one, one_mul]
  rw [sum_ext_range (fun r ↦ Bψ q (j + 1) r * (q; q)_r) h
    (fun r hr ↦ by rw [Bψ_eq_zero q hr, zero_mul])]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma coeff_CX2 (a : F) (f : F⟦X⟧) (j : ℕ) :
    coeff j (C a * X ^ 2 * f) = if 2 ≤ j then a * coeff (j - 2) f else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

lemma coeff_geom (j : ℕ) : coeff j ((1 + X) * mk 1 : F⟦X⟧) = if j = 0 then 1 else 2 := by
  rw [add_mul, one_mul, map_add, coeff_mk]
  rcases j with _ | j
  · simp
  · rw [coeff_succ_X_mul, coeff_mk]; simp; norm_num

lemma coeff_Hps (hq : q ≠ 0) {j m : ℕ} (h : j ≤ m) :
    coeff j (Hps q m) = if j = 0 then 1 else 2 := by
  rw [Hps_eq hq, map_sub, coeff_geom, coeff_X_pow_mul']
  simp only [show ¬ (m + 1 ≤ j) by omega, ↓reduceIte, sub_zero]

lemma psi_one_two (hq : q ≠ 0) : psi q 1 2 = 2 := by
  have h := coeff_Hps hq (q := q) (le_refl 1)
  rw [Hps, map_sub, coeff_Aps 2 1 le_rfl, coeff_CX2] at h
  simpa using h

lemma psi_one_rec (hq : q ≠ 0) (k : ℕ) :
    psi q 1 (k + 3) = q⁻¹ ^ (k + 1) * psi q 1 (k + 1) + 2 := by
  have h := coeff_Hps hq (q := q) (le_refl (k + 2))
  rw [Hps, map_sub, coeff_Aps (k + 3) (k + 2) le_rfl, coeff_CX2] at h
  simp only [show 2 ≤ k + 2 by omega, show k + 2 ≠ 0 by omega, ↓reduceIte,
    show k + 2 - 2 = k by omega] at h
  rw [coeff_rescale, coeff_Aps (k + 2) k (by omega)] at h
  rw [pow_succ']
  linear_combination h

/-- `Σ_{i<n} a^{i(n−1−i)}`. -/
noncomputable def γg (a : F) (n : ℕ) : F := ∑ i ∈ range n, a ^ (i * (n - 1 - i))

lemma γg_rec (a : F) (n : ℕ) : γg a (n + 2) = a ^ n * γg a n + 2 := by
  rw [γg, sum_range_succ, sum_range_succ', γg, mul_sum]
  have e : ∀ j ∈ range n, a ^ ((j + 1) * (n + 2 - 1 - (j + 1))) = a ^ n * a ^ (j * (n - 1 - j)) :=
    fun j hj ↦ by
      have := mem_range.mp hj
      rw [← pow_add]
      congr 1
      obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - j - 1, by omega⟩
      rw [show j + 1 + d + 2 - 1 - (j + 1) = d + 1 by omega, show j + 1 + d - 1 - j = d by omega]
      ring
  rw [sum_congr rfl e]
  simp only [zero_mul, pow_zero, show n + 2 - 1 - (n + 1) = 0 by omega, mul_zero]
  ring

theorem psi_at_one (hq : q ≠ 0) (r : ℕ) : psi q 1 r = γg q⁻¹ r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => simp [psi_zero, γg]
    | 1, _ => simp [psi_one, γg]
    | 2, _ => rw [psi_one_two hq, show (2 : ℕ) = 0 + 2 from rfl, γg_rec]; simp [γg]
    | k + 3, ih =>
      rw [psi_one_rec hq, ih (k + 1) (by omega), show k + 3 = (k + 1) + 2 from rfl, γg_rec]

end Coeff

/-- **Lemma P138 (ii)** (v152). `ψ̃_r(1) = γ_r = Σ_{i=0}^{r−1} Q^{i(r−1−i)}` for every `r`
(both sides `0` at `r = 0`).

Scope: `Q ≠ 0` in any field; `ψ̃_r` the closed form of Lemma P104 at `q = 1/Q` (`psiT`). The
proof is that of v152 with one change: the expansion `T(w) = Σ_n T_n(w)` of the generating
function `T(w) = Σ_r ψ̃_r(1)w^{r−1}` is obtained from the recurrence of the coefficients
`B_{r,n}` of Lemma P104 (the column `n` has the generating function
`wⁿ/Π_{i≤n}(1 − Q^iw)(1 − Q^{−i−1}w)`), not from the values `ψ̃_r(Q^{−n})`. The telescoping
`T_n(w) − Q·w²·T_{n−1}(Qw) = t_n − t_{n+1}` is an identity in the field `F((w))`
(`tele_step`), and `T(w) − Q·w²·T(Qw) = (1 + w)/(1 − w)` is read coefficientwise from the finite
sums. Lemma P124 is not used: the recurrence `γ_{n+2} = Qⁿγ_n + 2` is reproved for the finite
sums (`γg_rec`).

[formalises: v152 Lemma P138 (ii)] -/
theorem lemmaP138_ii {Q : F} (hQ : Q ≠ 0) (r : ℕ) :
    psiT Q 1 r = ∑ i ∈ range r, Q ^ (i * (r - 1 - i)) := by
  rw [psiT, psi_at_one (inv_ne_zero hQ), inv_inv, γg]

/-- **Lemma P138** (v152), both parts.

Scope: as in `lemmaP138_i` and `lemmaP138_ii`: `Q ≠ 0`, `x ≠ 0` in any field.

[formalises: v152 Lemma P138] -/
theorem lemmaP138 {Q x : F} (hQ : Q ≠ 0) (hx : x ≠ 0) :
    (psiT Q x 0 = 0 ∧ psiT Q x 1 = 1 ∧ ∀ r, 1 ≤ r →
      psiT Q x (r + 1) = (x⁻¹ + x / Q) * psiT Q x r + (1 - x / Q) * psiT Q (x / Q) r -
        Q⁻¹ * psiT Q x (r - 1)) ∧
    ∀ r, psiT Q 1 r = ∑ i ∈ range r, Q ^ (i * (r - 1 - i)) :=
  ⟨lemmaP138_i hQ hx, lemmaP138_ii hQ⟩

end MockTheta.V152
