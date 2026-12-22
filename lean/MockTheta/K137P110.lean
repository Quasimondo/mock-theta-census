module

public import MockTheta.K137Basic
import Mathlib.Tactic

/-!
# Lemma P110 of v137: contiguous relations of `P^{(ε,δ)}_{M,κ}`

(C1) Pascal's rule on the second binomial; (C2), (C3) Pascal's rule on the first binomial and a
shift of the summation indices. The sums are written over a common box `d, a < B` with `B` large
(`kf_P_eq`); the shifts use `kf_shift_d`, `kf_shift_a`. (C4) is in `K139` (it uses Theorems 131,
133 and 134).
-/

@[expose] public section

open Finset

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-- Shift of the outer index of a box sum. -/
lemma kf_shift_d (f : ℕ → ℕ → K) (B : ℕ) (h0 : ∀ a, f 0 a = 0) (hB : ∀ a, f B a = 0) :
    ∑ d ∈ range B, ∑ a ∈ range B, f (d + 1) a = ∑ d ∈ range B, ∑ a ∈ range B, f d a := by
  have h1 := sum_range_succ' (fun d ↦ ∑ a ∈ range B, f d a) B
  have h2 := sum_range_succ (fun d ↦ ∑ a ∈ range B, f d a) B
  simp only [h0, hB, sum_const_zero, add_zero] at h1 h2
  rw [← h1, h2]

/-- Shift of the inner index of a box sum. -/
lemma kf_shift_a (f : ℕ → ℕ → K) (B : ℕ) (h0 : ∀ d, f d 0 = 0) (hB : ∀ d, f d B = 0) :
    ∑ d ∈ range B, ∑ a ∈ range B, f d (a + 1) = ∑ d ∈ range B, ∑ a ∈ range B, f d a := by
  refine sum_congr rfl fun d _ ↦ ?_
  have h1 := sum_range_succ' (fun a ↦ f d a) B
  have h2 := sum_range_succ (fun a ↦ f d a) B
  simp only [h0, hB, add_zero] at h1 h2
  rw [← h1, h2]

lemma kf_gb2_zero (Q x : K) {n₁ k₁ n₂ k₂ : ℤ} (h : ¬(0 ≤ k₁ ∧ k₁ ≤ n₁ ∧ 0 ≤ k₂ ∧ k₂ ≤ n₂)) :
    x * kf_gb Q n₁ k₁ * kf_gb Q n₂ k₂ = 0 := by
  by_cases h₁ : kf_gb Q n₁ k₁ = 0
  · rw [h₁]; ring
  by_cases h₂ : kf_gb Q n₂ k₂ = 0
  · rw [h₂]; ring
  exact absurd ⟨(kf_gb_ne_zero Q h₁).1, (kf_gb_ne_zero Q h₁).2, (kf_gb_ne_zero Q h₂).1,
    (kf_gb_ne_zero Q h₂).2⟩ h

lemma kf_zpow_mul (Q : K) (hQ : Q ≠ 0) (x y : ℤ) : Q ^ x * Q ^ y = Q ^ (x + y) :=
  (zpow_add₀ hQ x y).symm

/-- **Lemma P110 (C1)**: `P^{(ε,δ)}_{M+1,κ} = P^{(ε,δ)}_{M,κ} + Q^{M+1}·P^{(ε,δ−1)}_{M+1,κ}` for
`M ≥ −ε − δ`

Scope: over a field `K` with `Q ≠ 0`, for all integers `ε, δ, M, κ` as stated; `P^{(ε,δ)}_{M,κ}` is
the finite double sum `kf_P` (v137 §0), `[n; k] = 0` outside `0 ≤ k ≤ n`; nothing is left out.

[formalises: v137 Lemma P110 (C1)] -/
theorem kf_C1 (Q : K) (hQ : Q ≠ 0) (ε δ κ : ℤ) {M : ℤ} (hM : -ε - δ ≤ M) :
    kf_P Q ε δ (M + 1) κ = kf_P Q ε δ M κ + Q ^ (M + 1) * kf_P Q ε (δ - 1) (M + 1) κ := by
  set B := (M + 1).toNat + 1
  rw [kf_P_eq Q ε δ (M + 1) κ le_rfl, kf_P_eq Q ε δ M κ (by omega : M.toNat + 1 ≤ B),
    kf_P_eq Q ε (δ - 1) (M + 1) κ le_rfl, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  unfold kf_Pt
  rw [show M + 1 + a + ε + δ = (M + a + ε + δ) + 1 by ring, kf_gb_pascal' Q (by omega),
    show M + 1 + a + ε + (δ - 1) = M + a + ε + δ by ring,
    show 2 * (d : ℤ) + ε + (δ - 1) = 2 * d + ε + δ - 1 by ring]
  have e : Q ^ kf_E ε δ κ a d * Q ^ (M + a + ε + δ + 1 - (2 * d + ε + δ)) =
      Q ^ (M + 1) * Q ^ kf_E ε (δ - 1) κ a d := by
    rw [kf_zpow_mul Q hQ, kf_zpow_mul Q hQ]; congr 1; unfold kf_E; ring
  linear_combination
    kf_gb Q (d + ε) (2 * a + ε) * kf_gb Q (M + a + ε + δ) (2 * d + ε + δ - 1) * e

/-- **Lemma P110 (C2)**: `P^{(1,δ)}_{M,κ} = P^{(0,δ+1)}_{M,κ} + Q^{3+2δ−κ}·P^{(1,δ+2)}_{M−2,κ}`

Scope: over a field `K` with `Q ≠ 0`, for all integers `ε, δ, M, κ` as stated; `P^{(ε,δ)}_{M,κ}` is
the finite double sum `kf_P` (v137 §0), `[n; k] = 0` outside `0 ≤ k ≤ n`; nothing is left out.

[formalises: v137 Lemma P110 (C2)] -/
theorem kf_C2 (Q : K) (hQ : Q ≠ 0) (δ M κ : ℤ) :
    kf_P Q 1 δ M κ = kf_P Q 0 (δ + 1) M κ + Q ^ (3 + 2 * δ - κ) * kf_P Q 1 (δ + 2) (M - 2) κ := by
  set B := M.toNat + 3
  let Y : ℕ → ℕ → K := fun d a ↦
    Q ^ kf_E 1 δ κ a d * kf_gb Q d (2 * a + 1) * kf_gb Q (M + a + 1 + δ) (2 * d + 1 + δ)
  have hsplit : ∀ d a, kf_Pt Q 1 δ M κ d a = kf_Pt Q 0 (δ + 1) M κ d a + Y d a := by
    intro d a
    unfold kf_Pt
    simp only [Y]
    rw [kf_gb_pascal' Q (by omega), show 2 * (a : ℤ) + 1 - 1 = 2 * a by ring,
      show (d : ℤ) + 1 - (2 * a + 1) = d - 2 * a by ring, add_zero, add_zero,
      show M + a + 0 + (δ + 1) = M + a + 1 + δ by ring,
      show 2 * (d : ℤ) + 0 + (δ + 1) = 2 * d + 1 + δ by ring,
      show M + a + 1 + δ = M + a + 1 + δ by rfl]
    have e : Q ^ kf_E 1 δ κ a d * Q ^ ((d : ℤ) - 2 * a) = Q ^ kf_E 0 (δ + 1) κ a d := by
      rw [kf_zpow_mul Q hQ]; congr 1; unfold kf_E; ring
    rw [show M + ↑a + 1 + δ = M + a + 1 + δ by rfl]
    linear_combination kf_gb Q d (2 * a) * kf_gb Q (M + a + 1 + δ) (2 * d + 1 + δ) * e
  have hY : ∀ d a, Y (d + 1) a = Q ^ (3 + 2 * δ - κ) * kf_Pt Q 1 (δ + 2) (M - 2) κ d a := by
    intro d a
    simp only [Y, kf_Pt]
    rw [show M - 2 + a + 1 + (δ + 2) = M + a + 1 + δ by ring,
      show 2 * (d : ℤ) + 1 + (δ + 2) = 2 * ((d + 1 : ℕ) : ℤ) + 1 + δ by push_cast; ring,
      show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring]
    have e : Q ^ kf_E 1 δ κ a (d + 1) = Q ^ (3 + 2 * δ - κ) * Q ^ kf_E 1 (δ + 2) κ a d := by
      rw [kf_zpow_mul Q hQ]; congr 1; unfold kf_E; push_cast; ring
    rw [e]; ring
  rw [kf_P_eq Q 1 δ M κ (by omega : M.toNat + 1 ≤ B),
    kf_P_eq Q 0 (δ + 1) M κ (by omega : M.toNat + 1 ≤ B),
    kf_P_eq Q 1 (δ + 2) (M - 2) κ (by omega : (M - 2).toNat + 1 ≤ B), mul_sum]
  simp_rw [hsplit, sum_add_distrib, mul_sum, ← hY]
  congr 1
  rw [kf_shift_d Y B (fun a ↦ ?_) (fun a ↦ ?_)]
  · simp only [Y]; apply kf_gb2_zero; push_cast; omega
  · simp only [Y]; apply kf_gb2_zero; omega

/-- Peeling off the row `d = 0` of a box sum. -/
lemma kf_peel_d (f : ℕ → ℕ → K) (B : ℕ) (hB : ∀ a, f B a = 0) :
    ∑ d ∈ range B, ∑ a ∈ range B, f d a =
      ∑ a ∈ range B, f 0 a + ∑ d ∈ range B, ∑ a ∈ range B, f (d + 1) a := by
  have h1 := sum_range_succ' (fun d ↦ ∑ a ∈ range B, f d a) B
  have h2 := sum_range_succ (fun d ↦ ∑ a ∈ range B, f d a) B
  simp only [hB, sum_const_zero, add_zero] at h1 h2
  rw [← h2, h1, add_comm]

/-- **Lemma P110 (C3)**: `P^{(0,δ)}_{M,κ} = Q^{6+3δ−2κ}·P^{(1,δ+3)}_{M−3,κ} +
Q^{2+2δ−κ}·P^{(0,δ+2)}_{M−2,κ} + [M+δ; δ]`

Scope: over a field `K` with `Q ≠ 0`, for all integers `ε, δ, M, κ` as stated; `P^{(ε,δ)}_{M,κ}` is
the finite double sum `kf_P` (v137 §0), `[n; k] = 0` outside `0 ≤ k ≤ n`; nothing is left out.

[formalises: v137 Lemma P110 (C3)] -/
theorem kf_C3 (Q : K) (hQ : Q ≠ 0) (δ M κ : ℤ) :
    kf_P Q 0 δ M κ = Q ^ (6 + 3 * δ - 2 * κ) * kf_P Q 1 (δ + 3) (M - 3) κ +
      Q ^ (2 + 2 * δ - κ) * kf_P Q 0 (δ + 2) (M - 2) κ + kf_gb Q (M + δ) δ := by
  set B := M.toNat + 4
  let Z : ℕ → ℕ → K := fun d a ↦ Q ^ (kf_E 0 δ κ a (d + 1) + (d + 1 - 2 * a)) *
    kf_gb Q d (2 * a - 1) * kf_gb Q (M + a + δ) (2 * d + 2 + δ)
  have hsplit : ∀ d a, kf_Pt Q 0 δ M κ (d + 1) a =
      Z d a + Q ^ (2 + 2 * δ - κ) * kf_Pt Q 0 (δ + 2) (M - 2) κ d a := by
    intro d a
    simp only [kf_Pt, Z, add_zero]
    rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; ring, kf_gb_pascal' Q (by omega),
      show M - 2 + a + (δ + 2) = M + a + δ by ring,
      show 2 * (d : ℤ) + (δ + 2) = 2 * d + 2 + δ by ring,
      show 2 * ((d : ℤ) + 1) + δ = 2 * d + 2 + δ by ring, zpow_add₀ hQ]
    have e : Q ^ kf_E 0 δ κ a (d + 1) = Q ^ (2 + 2 * δ - κ) * Q ^ kf_E 0 (δ + 2) κ a d := by
      rw [kf_zpow_mul Q hQ]; congr 1; unfold kf_E; push_cast; ring
    rw [e]; ring
  have hZ : ∀ d a, Z (d + 1) (a + 1) =
      Q ^ (6 + 3 * δ - 2 * κ) * kf_Pt Q 1 (δ + 3) (M - 3) κ d a := by
    intro d a
    simp only [Z, kf_Pt]
    rw [show M - 3 + a + 1 + (δ + 3) = M + ((a + 1 : ℕ) : ℤ) + δ by push_cast; ring,
      show 2 * (d : ℤ) + 1 + (δ + 3) = 2 * ((d + 1 : ℕ) : ℤ) + 2 + δ by push_cast; ring,
      show 2 * ((a + 1 : ℕ) : ℤ) - 1 = 2 * a + 1 by push_cast; ring,
      show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring]
    have e : Q ^ (kf_E 0 δ κ (a + 1) (d + 1 + 1) + (((d + 1 : ℕ) : ℤ) + 1 - 2 * ((a + 1 : ℕ) : ℤ)))
        = Q ^ (6 + 3 * δ - 2 * κ) * Q ^ kf_E 1 (δ + 3) κ a d := by
      rw [kf_zpow_mul Q hQ]; congr 1; unfold kf_E; push_cast; ring
    rw [e]; ring
  rw [kf_P_eq Q 0 δ M κ (by omega : M.toNat + 1 ≤ B),
    kf_P_eq Q 1 (δ + 3) (M - 3) κ (by omega : (M - 3).toNat + 1 ≤ B),
    kf_P_eq Q 0 (δ + 2) (M - 2) κ (by omega : (M - 2).toNat + 1 ≤ B), mul_sum, mul_sum,
    kf_peel_d _ B (fun a ↦ ?_)]
  · simp_rw [hsplit, sum_add_distrib, mul_sum]
    rw [kf_shift_a Z B (fun d ↦ ?_) (fun d ↦ ?_) |>.symm,
      kf_shift_d (fun d a ↦ Z d (a + 1)) B (fun a ↦ ?_) (fun a ↦ ?_) |>.symm]
    · simp_rw [hZ]
      rw [sum_eq_single 0 (fun a _ ha ↦ ?_) (fun h ↦ absurd (mem_range.2 (by omega)) h)]
      · rw [show kf_Pt Q 0 δ M κ 0 0 = kf_gb Q (M + δ) δ by
          simp [kf_Pt, kf_E, kf_gb_zero_right Q (le_refl (0 : ℤ))]]
        ring
      · simp only [kf_Pt]; apply kf_gb2_zero; omega
    · simp only [Z]; apply kf_gb2_zero; push_cast; omega
    · simp only [Z]; apply kf_gb2_zero; push_cast; omega
    · simp only [Z]; apply kf_gb2_zero; omega
    · simp only [Z]; apply kf_gb2_zero; omega
  · by_contra h
    have := kf_Pt_ne_zero h
    omega

end MockTheta.K4
