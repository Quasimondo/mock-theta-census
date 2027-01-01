module

public import MockTheta.N21Defs
public import MockTheta.N6C101
import Mathlib.Tactic

/-!
# v18 §3.1: the series of the `z`-family at `z = 1`, `z = q` and `T = p`

At `z = 1` and `z = q` the series `F(z)`, `F̌(v)` of the `z`-family are Ramanujan's fifth-order
mock theta functions `ψ₁, ψ₀, f₁, f₀`, and at `T = p` the dual series are `φ₀, φ₁, F₀, F₁` at the
dual nome:

* `F(1) = ψ₁(q)`, `q·F(q) = ψ₀(q)`, `F̌(1) = f₁(q)`, `F̌(1/q) = f₀(q)`;
* `𝒲(1/p) = φ₀(−p)`, `p·𝒲(p) = −φ₁(−p)`, `𝒢₀(p) = F₀(p)`, `𝒢₁(p) = F₁(p)`.

These are termwise identities.
-/

@[expose] public section

open Complex MockTheta.N6
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

/-- `F(1) = ψ₁(q)`. -/
lemma n21_F_one (q : ℂ) : n21_F q 1 = n6_c101_psi1 q := by
  simp [n21_F, n6_c101_psi1]

/-- `q·F(q) = ψ₀(q)`. -/
lemma n21_F_self (q : ℂ) : q * n21_F q q = n6_c101_psi0 q := by
  rw [n21_F, n6_c101_psi0, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + n + 1 := by
    have h2 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ two_pos]
    ring
  rw [hexp, pow_add, pow_add]
  ring

/-- `F̌(1) = f₁(q)`. -/
lemma n21_Fc_one (q : ℂ) : n21_Fc q 1 = n6_c101_f1 q := by
  simp [n21_Fc, n6_c101_f1]

/-- `F̌(1/q) = f₀(q)`. -/
lemma n21_Fc_inv {q : ℂ} (hq : q ≠ 0) : n21_Fc q q⁻¹ = n6_c101_f0 q := by
  rw [n21_Fc, n6_c101_f0]
  refine tsum_congr fun n ↦ ?_
  rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hq), mul_one]

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ k ^ 2 = (-1) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, (Nat.even_pow.2 ⟨h, two_ne_zero⟩).neg_one_pow]
  · rw [h.neg_one_pow, h.pow.neg_one_pow]

/-- `𝒲(1/p) = φ₀(−p)`. -/
lemma n21_W_inv {p : ℂ} (hp : p ≠ 0) : n21_W p p⁻¹ = n6_c101_phi0 (-p) := by
  rw [n21_W, n6_c101_phi0]
  refine tsum_congr fun k ↦ ?_
  have h1 : (-p⁻¹) ^ k * p ^ (k ^ 2 + k) = (-1) ^ k * p ^ (k ^ 2) := by
    rw [neg_pow, inv_pow, pow_add]
    field_simp
  rw [h1, neg_pow p, neg_one_pow_sq, neg_neg, neg_sq]

/-- `p·𝒲(p) = −φ₁(−p)`. -/
lemma n21_W_self (p : ℂ) : p * n21_W p p = -n6_c101_phi1 (-p) := by
  rw [n21_W, n6_c101_phi1, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [neg_pow p ((k + 1) ^ 2), neg_one_pow_sq, neg_neg, neg_sq, neg_pow p k]
  ring

/-- `𝒢₀(p) = F₀(p)`. -/
lemma n21_G0_self {p : ℂ} (hp : p ≠ 0) : n21_G0 p p = n6_c101_F0 p := by
  rw [n21_G0, n6_c101_F0]
  refine tsum_congr fun k ↦ ?_
  rw [pow_add, inv_pow]
  field_simp

/-- `𝒢₁(p) = F₁(p)`. -/
lemma n21_G1_self {p : ℂ} (hp : p ≠ 0) : n21_G1 p p = n6_c101_F1 p := by
  rw [n21_G1, n6_c101_F1]
  refine tsum_congr fun k ↦ ?_
  rw [show 2 * k ^ 2 + 3 * k = 2 * k ^ 2 + 2 * k + k by ring, pow_add _ _ k, inv_pow]
  field_simp

end MockTheta.N21
