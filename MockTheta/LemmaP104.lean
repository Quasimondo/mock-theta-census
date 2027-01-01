module

public import MockTheta.LovejoyPairs
import Mathlib.Tactic

/-!
# Lemma P104 (v128): closed forms of the weights `φ_α`, `ψ_m` of Theorem 113

`φ₁ = x`, `φ_{2j+3}(x) = x + Σ_{r≤j} q^{−(r+1)(j−r)}[j + r + 2; 2r + 2]x^{−r}(x)_{r+1}` and
`ψ_m(x) = Σ_{r<m} q^{−r(m−1−r)}[m + r; 2r + 1]x^{−r}(qx)_r` have the defining properties
`𝒯₁φ_α = x^{1−a}(1 + x^α)/(1 + x)` (`α = 2a + 1`) and `𝒯₂ψ_m = x^{1−m}(1 − q^mx^{2m})/(1 − qx²)`.

The proof follows v128: the images of the Newton bases satisfy `Q_{r+1} = (z − t_r)Q_r`
(Step 1), the coefficients satisfy a three-term recurrence by the q-binomial identity (∗)
(Steps 4, 5), so the images satisfy the recurrence of the targets (Step 2). The Newton
expansion and the uniqueness (Step 3) are not needed for existence.
-/

public section

open Finset
open scoped QTheory

namespace MockTheta.V128

variable {F : Type*} [Field F]

/-! ## The q-binomial identity (∗) -/

/-- (∗) of v128 with `N = n + 2`, `K = k + 2`. -/
lemma qChoose_star (q : F) (n k : ℕ) :
    qChoose q (n + 2) (k + 2) = q ^ ((n : ℤ) - k) * qChoose q n k +
      (1 + q ^ (k + 2)) * qChoose q (n + 1) (k + 2) - q ^ (k + 2) * qChoose q n (k + 2) := by
  rcases lt_or_ge n k with h | h
  · rw [qChoose_eq_zero_of_lt h, qChoose_eq_zero_of_lt (by omega : n + 2 < k + 2),
      qChoose_eq_zero_of_lt (by omega : n + 1 < k + 2), qChoose_eq_zero_of_lt (by omega)]
    ring
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  rw [show ((k + d : ℕ) : ℤ) - k = (d : ℕ) by push_cast; ring, zpow_natCast]
  -- Pascal: [n+2;k+2] = q^{d}[n+1;k+1] + [n+1;k+2]
  have hA : qChoose q (k + d + 2) (k + 2) =
      q ^ d * qChoose q (k + d + 1) (k + 1) + qChoose q (k + d + 1) (k + 2) := by
    rw [show k + d + 2 = (k + d + 1) + 1 by ring, show k + 2 = (k + 1) + 1 by ring,
      qChoose_succ_succ', show k + d + 1 - (k + 1) = d by omega]
  have hC : qChoose q (k + d + 1) (k + 1) =
      qChoose q (k + d) k + q ^ (k + 1) * qChoose q (k + d) (k + 1) := qChoose_succ_succ
  rcases d with _ | d
  · rw [qChoose_eq_zero_of_lt (by omega : k + 0 < k + 1),
      qChoose_eq_zero_of_lt (by omega : k + 0 < k + 2),
      qChoose_eq_zero_of_lt (by omega : k + 0 + 1 < k + 2)] at *
    rw [hA, hC]
    ring
  · have hB : qChoose q (k + (d + 1) + 1) (k + 2) =
        q ^ d * qChoose q (k + (d + 1)) (k + 1) + qChoose q (k + (d + 1)) (k + 2) := by
      rw [show k + (d + 1) + 1 = (k + (d + 1)) + 1 by ring, show k + 2 = (k + 1) + 1 by ring,
        qChoose_succ_succ', show k + (d + 1) - (k + 1) = d by omega]
    rw [hA, hC, hB]
    ring

/-- (∗) at `K = 1`. -/
lemma qChoose_star_one (q : F) (n : ℕ) :
    qChoose q (n + 2) 1 = (1 + q) * qChoose q (n + 1) 1 - q * qChoose q n 1 := by
  have h1 : qChoose q (n + 2) 1 = 1 + q * qChoose q (n + 1) 1 := by
    rw [qChoose_succ_succ, qChoose_zero, pow_one]
  have h2 : qChoose q (n + 1) 1 = 1 + q * qChoose q n 1 := by
    rw [qChoose_succ_succ, qChoose_zero, pow_one]
  rw [h1, h2]
  ring

/-! ## The recurrence of the Newton sums -/

/-- If `Q_{r+1} = (z − t_r)Q_r` and the coefficients `B m r` satisfy
`B(m+2, r) = δ_{r0}d + B(m+1, r−1) + t_r B(m+1, r) − c B(m, r)` and vanish for `r > m`, then
`S_m = Σ_r B(m, r)Q_r` satisfies `S_{m+2} = dQ₀ + zS_{m+1} − cS_m`. -/
lemma newton_rec (B : ℕ → ℕ → F) (Q t : ℕ → F) (z c d : F)
    (hQ : ∀ r, Q (r + 1) = (z - t r) * Q r)
    (hB0 : ∀ m, B (m + 2) 0 = d + t 0 * B (m + 1) 0 - c * B m 0)
    (hB : ∀ m r, B (m + 2) (r + 1) =
      B (m + 1) r + t (r + 1) * B (m + 1) (r + 1) - c * B m (r + 1))
    (hz : ∀ m r, m < r → B m r = 0) (m : ℕ) :
    ∑ r ∈ range (m + 3), B (m + 2) r * Q r =
      d * Q 0 + z * ∑ r ∈ range (m + 2), B (m + 1) r * Q r -
        c * ∑ r ∈ range (m + 1), B m r * Q r := by
  have e1 : ∑ r ∈ range (m + 2), B (m + 1) r * Q r =
      ∑ r ∈ range (m + 3), B (m + 1) r * Q r := by
    rw [sum_range_succ _ (m + 2), hz (m + 1) (m + 2) (by omega), zero_mul, add_zero]
  have e2 : ∑ r ∈ range (m + 1), B m r * Q r = ∑ r ∈ range (m + 3), B m r * Q r := by
    rw [sum_range_succ _ (m + 2), sum_range_succ _ (m + 1), hz m (m + 2) (by omega),
      hz m (m + 1) (by omega)]
    simp
  have hzQ : ∀ r, z * (B (m + 1) r * Q r) = B (m + 1) r * Q (r + 1) + t r * (B (m + 1) r * Q r) :=
    fun r ↦ by rw [hQ]; ring
  rw [e1, e2, mul_sum]
  simp_rw [hzQ]
  rw [sum_add_distrib, sum_range_succ (fun r ↦ B (m + 1) r * Q (r + 1)),
    hz (m + 1) (m + 2) (by omega), sum_range_succ' (fun r ↦ t r * (B (m + 1) r * Q r)),
    sum_range_succ' (fun r ↦ B m r * Q r), sum_range_succ' (fun r ↦ B (m + 2) r * Q r)]
  simp_rw [hB]
  rw [hB0]
  have s1 : ∑ r ∈ range (m + 2), (B (m + 1) r + t (r + 1) * B (m + 1) (r + 1) -
      c * B m (r + 1)) * Q (r + 1) = ∑ r ∈ range (m + 2), B (m + 1) r * Q (r + 1) +
      ∑ r ∈ range (m + 2), t (r + 1) * (B (m + 1) (r + 1) * Q (r + 1)) -
      c * ∑ r ∈ range (m + 2), B m (r + 1) * Q (r + 1) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [s1]
  ring

/-! ## `ψ_m` -/

/-- `x^{−r}(xq^{1−r})_{2r} = 𝒯₂[x^{−r}(qx)_r]`. -/
noncomputable def Qψ (q x : F) (r : ℕ) : F := x ^ (-(r : ℤ)) * (x * q ^ (1 - (r : ℤ)); q)_(2 * r)

/-- `q^{−r(m−1−r)}[m + r; 2r + 1]`. -/
noncomputable def Bψ (q : F) (m r : ℕ) : F :=
  q ^ (-(r : ℤ) * ((m : ℤ) - 1 - r)) * qChoose q (m + r) (2 * r + 1)

lemma zq {q : F} (hq : q ≠ 0) (a b c : ℤ) (h : a + b = c) : q ^ a * q ^ b = q ^ c := by
  rw [← zpow_add₀ hq, h]

lemma Qψ_succ {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (r : ℕ) :
    Qψ q x (r + 1) = (x⁻¹ + q * x - (q ^ (r + 1) + q ^ (-(r : ℤ)))) * Qψ q x r := by
  simp only [Qψ]
  rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ',
    mul_assoc x (q ^ (1 - ((r + 1 : ℕ) : ℤ))) q,
    show q ^ (1 - ((r + 1 : ℕ) : ℤ)) * q = q ^ (1 - (r : ℤ)) by
      rw [← zpow_add_one₀ hq]; congr 1; push_cast; ring,
    mul_assoc x (q ^ (1 - (r : ℤ))) (q ^ (2 * r)),
    show q ^ (1 - (r : ℤ)) * q ^ (2 * r) = q ^ (r + 1) by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq]; congr 1; push_cast; ring]
  have e1 : x ^ (-((r + 1 : ℕ) : ℤ)) = x⁻¹ * x ^ (-(r : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hx]; congr 1; push_cast; ring
  have e2 : q ^ (1 - ((r + 1 : ℕ) : ℤ)) = q ^ (-(r : ℤ)) := by congr 1; push_cast; ring
  rw [e1, e2]
  have hq' : q ^ (-(r : ℤ)) * q ^ (r + 1) = q := by
    rw [← zpow_natCast, zq hq _ _ 1 (by push_cast; ring), zpow_one]
  have hx' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  linear_combination (x ^ (-(r : ℤ)) * (x * q ^ (1 - (r : ℤ)); q)_(2 * r)) *
    ((-q ^ (-(r : ℤ)) - q ^ (r + 1) + q * x) * hx' + x * x⁻¹ * x * hq')

lemma Bψ_zero (q : F) (m : ℕ) : Bψ q m 0 = qChoose q m 1 := by simp [Bψ]

lemma Bψ_eq_zero (q : F) {m r : ℕ} (h : m ≤ r) : Bψ q m r = 0 := by
  unfold Bψ; rw [qChoose_eq_zero_of_lt (by omega), mul_zero]

lemma Bψ_rec0 (q : F) (m : ℕ) :
    Bψ q (m + 2) 0 = 0 + (q ^ (0 + 1) + q ^ (-((0 : ℕ) : ℤ))) * Bψ q (m + 1) 0 - q * Bψ q m 0 := by
  rw [Bψ_zero, Bψ_zero, Bψ_zero, qChoose_star_one]
  simp only [zero_add, pow_one, Nat.cast_zero, neg_zero, zpow_zero]
  ring

lemma Bψ_rec {q : F} (hq : q ≠ 0) (m r : ℕ) :
    Bψ q (m + 2) (r + 1) = Bψ q (m + 1) r + (q ^ (r + 1 + 1) + q ^ (-((r + 1 : ℕ) : ℤ))) *
      Bψ q (m + 1) (r + 1) - q * Bψ q m (r + 1) := by
  have hs := qChoose_star q (m + r + 1) (2 * r + 1)
  unfold Bψ
  rw [show m + 2 + (r + 1) = m + r + 1 + 2 by ring, show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by ring,
    show m + 1 + r = m + r + 1 by ring, show m + 1 + (r + 1) = m + r + 1 + 1 by ring,
    show m + (r + 1) = m + r + 1 by ring, hs]
  have f1 : q ^ (-((r + 1 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) *
      q ^ (((m + r + 1 : ℕ) : ℤ) - ((2 * r + 1 : ℕ) : ℤ)) =
      q ^ (-(r : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - r)) := zq hq _ _ _ (by push_cast; ring)
  have f2 : q ^ (-((r + 1 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) =
      q ^ (-((r + 1 : ℕ) : ℤ)) *
        q ^ (-((r + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) :=
    (zq hq _ _ _ (by push_cast; ring)).symm
  have f3 : q ^ (-((r + 1 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) *
      q ^ (2 * r + 1 + 2) = q ^ (r + 1 + 1) *
        q ^ (-((r + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (2 * r + 1 + 2), ← zpow_natCast q (r + 1 + 1), ← zpow_add₀ hq,
      ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have f4 : q ^ (-((r + 1 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) *
      q ^ (2 * r + 1 + 2) = q * q ^ (-((r + 1 : ℕ) : ℤ) * ((m : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (2 * r + 1 + 2), ← zpow_add₀ hq]
    nth_rewrite 2 [← zpow_one q]
    rw [← zpow_add₀ hq]
    congr 1; push_cast; ring
  linear_combination qChoose q (m + r + 1) (2 * r + 1) * f1 +
    qChoose q (m + r + 1 + 1) (2 * r + 1 + 2) * (f2 + f3) -
    qChoose q (m + r + 1) (2 * r + 1 + 2) * f4

/-- `𝒯₂` of `Σ_r B_{m,r}x^{−r}(qx)_r`. -/
noncomputable def Sψ (q x : F) (m : ℕ) : F := ∑ r ∈ range (m + 1), Bψ q m r * Qψ q x r

lemma Sψ_eq {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (m : ℕ) :
    x ^ m * (1 - q * x ^ 2) * Sψ q x m = x * (1 - q ^ m * x ^ (2 * m)) := by
  suffices h : ∀ m, x ^ m * (1 - q * x ^ 2) * Sψ q x m = x * (1 - q ^ m * x ^ (2 * m)) ∧
      x ^ (m + 1) * (1 - q * x ^ 2) * Sψ q x (m + 1) =
        x * (1 - q ^ (m + 1) * x ^ (2 * (m + 1))) from (h m).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp [Sψ, Bψ]
    · simp [Sψ, Bψ, Qψ, sum_range_succ, qChoose_eq_zero_of_lt]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := newton_rec (Bψ q) (Qψ q x) (fun r ↦ q ^ (r + 1) + q ^ (-(r : ℤ))) (x⁻¹ + q * x)
      q 0 (Qψ_succ hq hx) (Bψ_rec0 q) (Bψ_rec hq) (fun m r h ↦ Bψ_eq_zero q h.le) m
    have hz : x ^ (m + 2) * x⁻¹ = x ^ (m + 1) := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    change x ^ (m + 2) * (1 - q * x ^ 2) * ∑ r ∈ range (m + 3), Bψ q (m + 2) r * Qψ q x r = _
    rw [hrec, show ∑ r ∈ range (m + 2), Bψ q (m + 1) r * Qψ q x r = Sψ q x (m + 1) from rfl,
      show ∑ r ∈ range (m + 1), Bψ q m r * Qψ q x r = Sψ q x m from rfl]
    linear_combination (1 + q * x ^ 2) * ih.2 - q * x ^ 2 * ih.1 +
      (1 - q * x ^ 2) * Sψ q x (m + 1) * hz

/-! ## `φ_α` -/

/-- `x^{−r}(1 − x)(xq^{−r})_{2r+1} = 𝒯₁[x^{−r}(x)_{r+1}]`. -/
noncomputable def Pφ (q x : F) (r : ℕ) : F :=
  x ^ (-(r : ℤ)) * (1 - x) * (x * q ^ (-(r : ℤ)); q)_(2 * r + 1)

/-- `A_{i−1,r} = q^{−(r+1)(i−1−r)}[i + r + 1; 2r + 2]` (index shifted by one: `α = 2i + 1`). -/
noncomputable def Aφ (q : F) (i r : ℕ) : F :=
  q ^ (-((r : ℤ) + 1) * ((i : ℤ) - 1 - r)) * qChoose q (i + r + 1) (2 * r + 2)

lemma Pφ_zero (q x : F) : Pφ q x 0 = (1 - x) ^ 2 := by
  simp [Pφ, qPochhammer]; ring

lemma Pφ_succ {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (r : ℕ) :
    Pφ q x (r + 1) = (x + x⁻¹ - (q ^ (r + 1) + q ^ (-((r : ℤ) + 1)))) * Pφ q x r := by
  simp only [Pφ]
  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ',
    mul_assoc x (q ^ (-((r + 1 : ℕ) : ℤ))) q,
    show q ^ (-((r + 1 : ℕ) : ℤ)) * q = q ^ (-(r : ℤ)) by
      rw [← zpow_add_one₀ hq]; congr 1; push_cast; ring,
    mul_assoc x (q ^ (-(r : ℤ))) (q ^ (2 * r + 1)),
    show q ^ (-(r : ℤ)) * q ^ (2 * r + 1) = q ^ (r + 1) by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq]; congr 1; push_cast; ring]
  have e1 : x ^ (-((r + 1 : ℕ) : ℤ)) = x⁻¹ * x ^ (-(r : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hx]; congr 1; push_cast; ring
  have e2 : q ^ (-((r + 1 : ℕ) : ℤ)) = q ^ (-((r : ℤ) + 1)) := by push_cast; ring_nf
  rw [e1, e2]
  have huv : q ^ (-((r : ℤ) + 1)) * q ^ (r + 1) = 1 := by
    rw [← zpow_natCast, zq hq _ _ 0 (by push_cast; ring), zpow_zero]
  have hx' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  linear_combination (x ^ (-(r : ℤ)) * (1 - x) * (x * q ^ (-(r : ℤ)); q)_(2 * r + 1)) *
    ((-q ^ (-((r : ℤ) + 1)) - q ^ (r + 1) + x) * hx' + x * x⁻¹ * x * huv)

lemma Aφ_eq_zero (q : F) {i r : ℕ} (h : i ≤ r) : Aφ q i r = 0 := by
  unfold Aφ; rw [qChoose_eq_zero_of_lt (by omega), mul_zero]

lemma Aφ_one_zero (q : F) : Aφ q 1 0 = 1 := by
  unfold Aφ; norm_num [qChoose_self]

lemma Aφ_rec0 {q : F} (hq : q ≠ 0) (i : ℕ) :
    Aφ q (i + 2) 0 = 1 + (q ^ (0 + 1) + q ^ (-(((0 : ℕ) : ℤ) + 1))) * Aφ q (i + 1) 0 -
      1 * Aφ q i 0 := by
  have hs := qChoose_star q (i + 1) 0
  rw [qChoose_zero] at hs
  unfold Aφ
  rw [show 2 * 0 + 2 = 0 + 2 by norm_num, show i + 2 + 0 + 1 = i + 1 + 2 by ring, hs,
    show i + 1 + 0 + 1 = i + 1 + 1 by ring, show i + 0 + 1 = i + 1 by ring]
  have g1 : q ^ (-(((0 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))) *
      q ^ (((i + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by
    rw [zq hq _ _ 0 (by push_cast; ring), zpow_zero]
  have g2 : q ^ (-(((0 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))) =
      q ^ (-(((0 : ℕ) : ℤ) + 1)) * q ^ (-(((0 : ℕ) : ℤ) + 1) * (((i + 1 : ℕ) : ℤ) - 1 -
        ((0 : ℕ) : ℤ))) := (zq hq _ _ _ (by push_cast; ring)).symm
  have g3 : q ^ (-(((0 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))) * q ^ (0 + 2) =
      q ^ (0 + 1) * q ^ (-(((0 : ℕ) : ℤ) + 1) * (((i + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (0 + 2), ← zpow_natCast q (0 + 1), ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have g4 : q ^ (-(((0 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ))) * q ^ (0 + 2) =
      q ^ (-(((0 : ℕ) : ℤ) + 1) * ((i : ℤ) - 1 - ((0 : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (0 + 2), ← zpow_add₀ hq]
    congr 1; push_cast; ring
  linear_combination g1 + qChoose q (i + 1 + 1) (0 + 2) * (g2 + g3) -
    qChoose q (i + 1) (0 + 2) * g4

lemma Aφ_rec {q : F} (hq : q ≠ 0) (i r : ℕ) :
    Aφ q (i + 2) (r + 1) = Aφ q (i + 1) r + (q ^ (r + 1 + 1) + q ^ (-(((r + 1 : ℕ) : ℤ) + 1))) *
      Aφ q (i + 1) (r + 1) - 1 * Aφ q i (r + 1) := by
  have hs := qChoose_star q (i + r + 2) (2 * r + 2)
  unfold Aφ
  rw [show 2 * (r + 1) + 2 = 2 * r + 2 + 2 by ring,
    show i + 2 + (r + 1) + 1 = i + r + 2 + 2 by ring,
    hs, show i + 1 + r + 1 = i + r + 2 by ring, show i + 1 + (r + 1) + 1 = i + r + 2 + 1 by ring,
    show i + (r + 1) + 1 = i + r + 2 by ring]
  have f1 : q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) *
      q ^ (((i + r + 2 : ℕ) : ℤ) - ((2 * r + 2 : ℕ) : ℤ)) =
      q ^ (-((r : ℤ) + 1) * (((i + 1 : ℕ) : ℤ) - 1 - r)) := zq hq _ _ _ (by push_cast; ring)
  have f2 : q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) =
      q ^ (-(((r + 1 : ℕ) : ℤ) + 1)) *
        q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * (((i + 1 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) :=
    (zq hq _ _ _ (by push_cast; ring)).symm
  have f3 : q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) *
      q ^ (2 * r + 2 + 2) = q ^ (r + 1 + 1) *
        q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * (((i + 1 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (2 * r + 2 + 2), ← zpow_natCast q (r + 1 + 1), ← zpow_add₀ hq,
      ← zpow_add₀ hq]
    congr 1; push_cast; ring
  have f4 : q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * (((i + 2 : ℕ) : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) *
      q ^ (2 * r + 2 + 2) = q ^ (-(((r + 1 : ℕ) : ℤ) + 1) * ((i : ℤ) - 1 - ((r + 1 : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (2 * r + 2 + 2), ← zpow_add₀ hq]
    congr 1; push_cast; ring
  linear_combination qChoose q (i + r + 2) (2 * r + 2) * f1 +
    qChoose q (i + r + 2 + 1) (2 * r + 2 + 2) * (f2 + f3) -
    qChoose q (i + r + 2) (2 * r + 2 + 2) * f4

/-- `𝒯₁` of `Σ_r A_{i−1,r}x^{−r}(x)_{r+1}`. -/
noncomputable def Sφ (q x : F) (i : ℕ) : F := ∑ r ∈ range (i + 1), Aφ q i r * Pφ q x r

lemma Sφ_eq {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (i : ℕ) :
    (1 + x) * x ^ i * (x + Sφ q x i) = x * (1 + x ^ (2 * i + 1)) := by
  suffices h : ∀ i, (1 + x) * x ^ i * (x + Sφ q x i) = x * (1 + x ^ (2 * i + 1)) ∧
      (1 + x) * x ^ (i + 1) * (x + Sφ q x (i + 1)) = x * (1 + x ^ (2 * (i + 1) + 1)) from (h i).1
  intro i
  induction i with
  | zero =>
    constructor
    · simp [Sφ, Aφ]; ring
    · simp [Sφ, Aφ, Pφ_zero, sum_range_succ, qChoose_eq_zero_of_lt]; ring
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := newton_rec (Aφ q) (Pφ q x) (fun r ↦ q ^ (r + 1) + q ^ (-((r : ℤ) + 1)))
      (x + x⁻¹) 1 1 (Pφ_succ hq hx) (Aφ_rec0 hq) (Aφ_rec hq) (fun m r h ↦ Aφ_eq_zero q h.le) i
    have hz : x ^ (i + 2) * x⁻¹ = x ^ (i + 1) := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    change (1 + x) * x ^ (i + 2) * (x + ∑ r ∈ range (i + 3), Aφ q (i + 2) r * Pφ q x r) = _
    rw [hrec, show ∑ r ∈ range (i + 2), Aφ q (i + 1) r * Pφ q x r = Sφ q x (i + 1) from rfl,
      show ∑ r ∈ range (i + 1), Aφ q i r * Pφ q x r = Sφ q x i from rfl, Pφ_zero]
    linear_combination (x ^ 2 + 1) * ih.2 - x ^ 2 * ih.1 + (1 + x) * Sφ q x (i + 1) * hz

/-! ## At `q = X`: Lemma P104 and Theorem 113 without (D2) -/

section Laurent

open Theorem31 V105 WithZero
open scoped LaurentSeries

variable {K : Type*} [Field K]

lemma pp_pow_ne_zero' (n : ℕ) : (pp : K⸨X⸩) ^ n ≠ 0 := pow_ne_zero _ pp_ne_zero

lemma one_add_pp_pow_ne {n : ℕ} (hn : 1 ≤ n) : (1 : K⸨X⸩) + pp ^ n ≠ 0 := fun h ↦ by
  have h1 : (pp : K⸨X⸩) ^ n = -1 := by linear_combination h
  have := congrArg Valued.v h1
  rw [Theorem31.v_pp_pow, Valuation.map_neg, map_one, ← exp_zero, exp_inj] at this
  omega

/-- **Lemma P104** (v128), `ψ_m`: `ψ_m(x) = Σ_{r<m} q^{−r(m−1−r)}[m + r; 2r + 1]x^{−r}(qx)_r`
has `𝒯₂ψ_m = x^{1−m}(1 − q^mx^{2m})/(1 − qx²)` at every `x = qⁿ`.

Scope: in `K⸨X⸩` at `q = X`, at the points `x = qⁿ` (the form in which Theorem 113 uses it);
the identity behind it, `x^m(1 − qx²)𝒯₂ψ_m(x) = x(1 − q^mx^{2m})`, is `Sψ_eq` for any `x ≠ 0`,
`q ≠ 0` in any field. The uniqueness of `ψ_m` (Step 3) is in `K2P104.lean`.

[formalises: v128 Lemma P104 (ψ_m)] -/
theorem lemmaP104_ψ (m n : ℕ) :
    T2val m (Bψ (pp : K⸨X⸩) m) ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (m : ℤ)) *
      (1 - pp ^ m * ((pp : K⸨X⸩) ^ n) ^ (2 * m)) / (1 - pp * ((pp : K⸨X⸩) ^ n) ^ 2) := by
  set x : K⸨X⸩ := pp ^ n with hxdef
  have hx : x ≠ 0 := pp_pow_ne_zero' n
  have hden : (1 : K⸨X⸩) - pp * x ^ 2 ≠ 0 := by
    rw [hxdef, show (pp : K⸨X⸩) * (pp ^ n) ^ 2 = pp ^ (2 * n + 1) by ring]
    exact sub_ne_zero.mpr ((Lovejoy.gen_pp (K := K)).2 _ (by omega)).symm
  have hT : T2val m (Bψ (pp : K⸨X⸩) m) x = Sψ pp x m := by
    rw [Sψ, sum_range_succ, Bψ_eq_zero _ le_rfl, zero_mul, add_zero, T2val]
    exact sum_congr rfl fun r _ ↦ by rw [Qψ, mul_assoc]
  have key := Sψ_eq (pp_ne_zero (K := K)) hx m
  rw [hT, eq_div_iff hden, zpow_sub₀ hx, zpow_one, zpow_natCast]
  have hxm : x ^ m ≠ 0 := pow_ne_zero _ hx
  field_simp
  linear_combination key

/-- **Lemma P104** (v128), `φ_α`: `φ_{2a+1}(x) = x + Σ_{r<a} q^{−(r+1)(a−1−r)}
[a + r + 1; 2r + 2]x^{−r}(x)_{r+1}` (`φ₁ = x`, `φ_{2j+3}` with `a = j + 1`) has
`𝒯₁φ = x^{1−a}(1 + x^{2a+1})/(1 + x)` at every `x = qⁿ`, `n ≥ 1`.

Scope: in `K⸨X⸩` at `q = X`, at the points `x = qⁿ`, `n ≥ 1` (the form in which Theorem 113 uses
it); the identity behind it, `(1 + x)x^a𝒯₁φ(x) = x(1 + x^{2a+1})`, is `Sφ_eq` for any `x ≠ 0`,
`q ≠ 0` in any field. The uniqueness of `φ_α` (Step 3) is in `K2P104.lean`.

[formalises: v128 Lemma P104 (φ_α)] -/
theorem lemmaP104_φ (a n : ℕ) (hn : 1 ≤ n) :
    T1val 1 a (Aφ (pp : K⸨X⸩) a) ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (a : ℤ)) *
      (1 + ((pp : K⸨X⸩) ^ n) ^ (2 * a + 1)) / (1 + pp ^ n) := by
  set x : K⸨X⸩ := pp ^ n with hxdef
  have hx : x ≠ 0 := pp_pow_ne_zero' n
  have hden : (1 : K⸨X⸩) + x ≠ 0 := one_add_pp_pow_ne hn
  have hT : T1val 1 a (Aφ (pp : K⸨X⸩) a) x = x + Sφ pp x a := by
    rw [Sφ, sum_range_succ, Aφ_eq_zero _ le_rfl, zero_mul, add_zero, T1val, one_mul]
    refine congrArg (x + ·) (sum_congr rfl fun r _ ↦ ?_)
    simp only [Pφ, mul_assoc]
  have key := Sφ_eq (pp_ne_zero (K := K)) hx a
  rw [hT, eq_div_iff hden, zpow_sub₀ hx, zpow_one, zpow_natCast]
  have hxa : x ^ a ≠ 0 := pow_ne_zero _ hx
  field_simp
  linear_combination key

/-- **Theorem 113** (v105) with the weights of Lemma P104: `A_{2a+1}` and `B_{p−2m}` with
`φ_{2a+1}`, `ψ_m` in closed form are the Hecke-type double sums, with no hypothesis on the
weights.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology. As in
`theorem113`, `β_n` is defined from the `α_n` of Lemma 3.1 of the paper by the Bailey relation
(`β1`, `β2`); that `β_n = H_n(k, ℓ; b; q)` is not formalised. Existence (D2) of `φ_α`, `ψ_m` is
discharged by Lemma P104; their uniqueness is not needed. Not formalised: the analytic statement
for `|q| < 1`.

[formalises: v105 Theorem 113] -/
theorem theorem113_closed (k ℓ : ℕ) (hℓ : ℓ ≤ k) (a m : ℕ) :
    (∃ S, HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
        φval 1 a (Aφ pp a) ((pp : K⸨X⸩) ^ (n + 1)) * β1 k ℓ (n + 1)) S ∧
      HasSum (fun n : ℕ ↦ -∑ ν ∈ Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
        (-1 : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) + ν) * (pp : K⸨X⸩) ^ (E1 k ℓ a (n + 1) ν) *
          (1 + pp ^ ((2 * a + 1) * (n + 1)))) S) ∧
    (∃ S, HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n.choose 2 + n) * (pp; pp)_n *
        ψval m (Bψ pp m) ((pp : K⸨X⸩) ^ n) * β2 k ℓ n) S ∧
      HasSum (fun n : ℕ ↦ ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ((n : ℤ) + ν) *
        (pp : K⸨X⸩) ^ (E2 k ℓ m n ν) * (1 - pp ^ (m * (2 * n + 1)))) S) :=
  theorem113 k ℓ hℓ a 1 a (Aφ pp a) (fun n hn ↦ lemmaP104_φ a n hn) m m (Bψ pp m)
    (fun n ↦ lemmaP104_ψ m n)

end Laurent

end MockTheta.V128
