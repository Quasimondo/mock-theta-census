module

public import MockTheta.N77AC2P405c
public import MockTheta.N77AC1T330
import Mathlib.Tactic

/-!
# v286 Theorem 332 (1) and (2): `h_a` inside the disc and `h̃₁ + h̃₄ = −A`, `h̃₂ + h̃₃ = −qB`

`h_a(q) = q·g₃,₃(q^a; q⁵) = Σ_n q^{(5−a)n+1}/(q^a; q⁵)_{n+1}` (`n77_ac2_h`),
`h̃_a(q) = h_a(1/q)` (`n77_ac2_ht`), `Φ(q) = q·g₃,₁(q; q⁵)`, `Ψ(q) = q·g₃,₁(q²; q⁵)`
(`n77_ac2_Phi`, `n77_ac2_Psi`), `A`, `B` as in `MockTheta.N77AC1T330` (`n77_ac1_FA`, `n77_ac1_FB`).
The proofs are the text's: Lemma P405 (a) and (b) with `Q = q⁵`, `w = q^a`; the false theta
series are compared in blocks of two terms of `ψ₁` and sixty terms of `A`, `B`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N26

/-- `h_a(q) = q·g₃,₃(q^a; q⁵) = Σ_n q·(q⁵/q^a)ⁿ/(q^a; q⁵)_{n+1}`. -/
def n77_ac2_h (a : ℕ) (q : ℂ) : ℂ := q * n77_ac1_g33 (q ^ a) (q ^ 5)

/-- `h̃_a(q) = h_a(1/q)`. -/
def n77_ac2_ht (a : ℕ) (q : ℂ) : ℂ := n77_ac2_h a q⁻¹

/-- Hickerson's `Φ(q) = q·g₃,₁(q; q⁵)`. -/
def n77_ac2_Phi (q : ℂ) : ℂ := q * n77_ac1_g31 q (q ^ 5)

/-- Hickerson's `Ψ(q) = q·g₃,₁(q²; q⁵)`. -/
def n77_ac2_Psi (q : ℂ) : ℂ := q * n77_ac1_g31 (q ^ 2) (q ^ 5)

lemma n77_ac2_q5_hyp {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    q ^ 5 ≠ 0 ∧ ‖q ^ 5‖ < 1 ∧ q ^ a ≠ 0 ∧ ∀ k : ℕ, q ^ a * (q ^ 5) ^ k ≠ 1 := by
  refine ⟨pow_ne_zero _ hq0, ?_, pow_ne_zero _ hq0, fun k h ↦ ?_⟩
  · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  · have : ‖q ^ a * (q ^ 5) ^ k‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (pow_lt_one₀ (norm_nonneg _) hq (by omega))
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le))
    rw [h, norm_one] at this; exact lt_irrefl _ this

/-- **v286 Theorem 332 (1)**: for `0 < ‖q‖ < 1`, `h₁ = h₄ = Φ` and `h₂ = h₃ = Ψ`.
Scope: `q ≠ 0` (the series of `h_a` is written as `q·g₃,₃(q^a; q⁵)`).
[formalises: v286 Theorem 332 (1)] -/
theorem n77_ac2_theorem332_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_h 1 q = n77_ac2_Phi q ∧ n77_ac2_h 4 q = n77_ac2_Phi q ∧
      n77_ac2_h 2 q = n77_ac2_Psi q ∧ n77_ac2_h 3 q = n77_ac2_Psi q := by
  obtain ⟨h5, h5n, -, -⟩ := n77_ac2_q5_hyp hq0 hq (le_refl 1)
  have hn : ∀ a : ℕ, 1 ≤ a → a < 5 → ‖q ^ 5‖ < ‖q ^ a‖ ∧ ‖q ^ a‖ < 1 := by
    intro a ha ha5
    rw [norm_pow, norm_pow]
    exact ⟨pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq ha5,
      pow_lt_one₀ (norm_nonneg _) hq (by omega)⟩
  obtain ⟨-, a1, a1'⟩ := n77_ac1_lemmaP405_a h5 (hn 1 le_rfl (by norm_num)).1
    (hn 1 le_rfl (by norm_num)).2
  obtain ⟨-, a2, a2'⟩ := n77_ac1_lemmaP405_a h5 (hn 2 (by norm_num) (by norm_num)).1
    (hn 2 (by norm_num) (by norm_num)).2
  rw [pow_one] at a1 a1'
  rw [show q ^ 5 / q = q ^ 4 by field_simp] at a1'
  rw [show q ^ 5 / q ^ 2 = q ^ 3 by field_simp] at a2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n77_ac2_h, n77_ac2_Phi, pow_one, a1]
  · rw [n77_ac2_h, n77_ac2_Phi, ← a1']
  · rw [n77_ac2_h, n77_ac2_Psi, a2]
  · rw [n77_ac2_h, n77_ac2_Psi, ← a2']

lemma n77_ac2_ht_eq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    n77_ac2_ht a q = q⁻¹ * n77_ac2_psi1 (q ^ a) (q ^ 5) ∧
      HasSum (n77_ac2_psi1t (q ^ a) (q ^ 5)) (n77_ac2_psi1 (q ^ a) (q ^ 5) / -(q ^ a)) ∧
      HasSum (fun n : ℕ ↦ q⁻¹ * (q⁻¹ ^ 5 / q⁻¹ ^ a) ^ n / (q⁻¹ ^ a; q⁻¹ ^ 5)_(n + 1))
        (n77_ac2_ht a q) := by
  obtain ⟨h5, h5n, ha0, hk⟩ := n77_ac2_q5_hyp hq0 hq ha
  have hb := n77_ac2_lemmaP405_b h5 h5n ha0 hk
  have e : n77_ac2_ht a q = q⁻¹ * n77_ac2_psi1 (q ^ a) (q ^ 5) := by
    rw [n77_ac2_ht, n77_ac2_h, inv_pow, inv_pow, hb.2.2.2]
  refine ⟨e, hb.2.2.1, ?_⟩
  rw [e]
  refine (hb.1.mul_left q⁻¹).congr_fun fun n ↦ ?_
  rw [n77_ac2_g33it, inv_pow, inv_pow, mul_div_assoc]

/-- The terms of `ψ₁(q^a; q⁵)/(−q^a)` with the exponents collected. -/
lemma n77_ac2_psi1t_q5 (q : ℂ) (a n : ℕ) :
    n77_ac2_psi1t (q ^ a) (q ^ 5) n = (-1) ^ n * (q ^ (3 * a * n + 5 * (3 * n.choose 2 + n)) +
      q ^ (3 * a * n + 5 * (3 * n.choose 2 + n) + (a + 5 * n))) := by
  rw [n77_ac2_psi1t]
  simp only [pow_add, pow_mul]
  ring

lemma n77_ac2_choose_even (j : ℕ) : (2 * j).choose 2 + j = 2 * j ^ 2 := by
  nlinarith [n77_ac2_choose_two (2 * j)]

lemma n77_ac2_choose_odd (j : ℕ) : (2 * j + 1).choose 2 = 2 * j ^ 2 + j := by
  rw [QSeries.Analytic.RogersFineInf.choose_succ]; linarith [n77_ac2_choose_even j]

/-- A block of sixty terms of `A`, from `m = 60i`. -/
lemma n77_ac2_blockA0 (q : ℂ) (i : ℕ) :
    ∑ c ∈ range 60, n77_ac1_aA q (60 * i + c) =
      q ^ (30 * i ^ 2 + i) + q ^ (30 * i ^ 2 + 11 * i + 1) +
      q ^ (30 * i ^ 2 + 19 * i + 3) + q ^ (30 * i ^ 2 + 29 * i + 7) -
      q ^ (30 * i ^ 2 + 31 * i + 8) - q ^ (30 * i ^ 2 + 41 * i + 14) -
      q ^ (30 * i ^ 2 + 49 * i + 20) - q ^ (30 * i ^ 2 + 59 * i + 29) := by
  have hc : ∀ c, n77_ac1_aA q (60 * i + c) =
      (n26_p4_chiA (c : ℤ) : ℂ) * q ^ (((60 * i + c) ^ 2 - 1) / 120) := by
    intro c
    rw [n77_ac1_aA, n77_ac1_chiA_add]
  simp only [hc]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [n26_p4_chiA]
  rw [n77_ac1_expA i 1 0 (by norm_num) (by norm_num), n77_ac1_expA i 11 1 (by norm_num)
    (by norm_num), n77_ac1_expA i 19 3 (by norm_num) (by norm_num), n77_ac1_expA i 29 7
    (by norm_num) (by norm_num), n77_ac1_expA i 31 8 (by norm_num) (by norm_num),
    n77_ac1_expA i 41 14 (by norm_num) (by norm_num), n77_ac1_expA i 49 20 (by norm_num)
    (by norm_num), n77_ac1_expA i 59 29 (by norm_num) (by norm_num)]
  ring

lemma n77_ac2_pe (q : ℂ) (a j E : ℕ)
    (h : 3 * a * (2 * j) + 5 * (3 * (2 * j).choose 2 + 2 * j) = E) :
    n77_ac2_psi1t (q ^ a) (q ^ 5) (2 * j) = q ^ E + q ^ (E + (a + 5 * (2 * j))) := by
  rw [n77_ac2_psi1t_q5, h, pow_mul, neg_one_sq, one_pow, one_mul]

lemma n77_ac2_po (q : ℂ) (a j E : ℕ)
    (h : 3 * a * (2 * j + 1) + 5 * (3 * (2 * j + 1).choose 2 + (2 * j + 1)) = E) :
    n77_ac2_psi1t (q ^ a) (q ^ 5) (2 * j + 1) =
      -(q ^ E + q ^ (E + (a + 5 * (2 * j + 1)))) := by
  rw [n77_ac2_psi1t_q5, h, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

lemma n77_ac2_summable_aA {q : ℂ} (hq : ‖q‖ < 1) : HasSum (n77_ac1_aA q) (n77_ac1_FA q) :=
  (n77_ac1_summable_aA hq).of_norm.hasSum

lemma n77_ac2_summable_aB {q : ℂ} (hq : ‖q‖ < 1) : HasSum (n77_ac1_aB q) (n77_ac1_FB q) :=
  (n77_ac1_summable_aB hq).of_norm.hasSum

/-- **v286 Theorem 332 (2)**: for `0 < ‖q‖ < 1`, `h̃₁(q) + h̃₄(q) = −A(q)` and
`h̃₂(q) + h̃₃(q) = −qB(q)`; the series of every `h_a` (`1 ≤ a ≤ 4`) converges at `1/q`, and
`h̃_a(q) = q⁻¹ψ₁(q^a; q⁵)`.
Scope: `q ≠ 0`; the explicit exponents of the text are the terms of `n77_ac2_psi1t (q^a) (q^5)`.
[formalises: v286 Theorem 332 (2)] -/
theorem n77_ac2_theorem332_two {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_ht 1 q + n77_ac2_ht 4 q = -n77_ac1_FA q ∧
      n77_ac2_ht 2 q + n77_ac2_ht 3 q = -(q * n77_ac1_FB q) ∧
      ∀ a : ℕ, 1 ≤ a → (n77_ac2_ht a q = q⁻¹ * n77_ac2_psi1 (q ^ a) (q ^ 5) ∧
        HasSum (fun n : ℕ ↦ q⁻¹ * (q⁻¹ ^ 5 / q⁻¹ ^ a) ^ n / (q⁻¹ ^ a; q⁻¹ ^ 5)_(n + 1))
          (n77_ac2_ht a q)) := by
  obtain ⟨e1, s1, -⟩ := n77_ac2_ht_eq hq0 hq (a := 1) le_rfl
  obtain ⟨e2, s2, -⟩ := n77_ac2_ht_eq hq0 hq (a := 2) (by norm_num)
  obtain ⟨e3, s3, -⟩ := n77_ac2_ht_eq hq0 hq (a := 3) (by norm_num)
  obtain ⟨e4, s4, -⟩ := n77_ac2_ht_eq hq0 hq (a := 4) (by norm_num)
  refine ⟨?_, ?_, fun a ha ↦ ⟨(n77_ac2_ht_eq hq0 hq ha).1, (n77_ac2_ht_eq hq0 hq ha).2.2⟩⟩
  · have hS := n77_ac1_hasSum_blocks (s1.add (s4.mul_left (q ^ 3))) 2
    have hA := n77_ac1_hasSum_blocks (n77_ac2_summable_aA hq) 60
    have key : ∀ j, ∑ c ∈ range 2, (n77_ac2_psi1t (q ^ 1) (q ^ 5) (2 * j + c) +
        q ^ 3 * n77_ac2_psi1t (q ^ 4) (q ^ 5) (2 * j + c)) =
        ∑ c ∈ range 60, n77_ac1_aA q (60 * j + c) := by
      intro j
      have c0 := n77_ac2_choose_even j
      have c1 := n77_ac2_choose_odd j
      rw [n77_ac2_blockA0]
      simp only [sum_range_succ, sum_range_zero, zero_add, add_zero]
      rw [n77_ac2_pe q 1 j (30 * j ^ 2 + j) (by linarith),
        n77_ac2_po q 1 j (30 * j ^ 2 + 31 * j + 8) (by rw [c1]; ring),
        n77_ac2_pe q 4 j (30 * j ^ 2 + 19 * j) (by linarith),
        n77_ac2_po q 4 j (30 * j ^ 2 + 49 * j + 17) (by rw [c1]; ring)]
      ring
    rw [funext key] at hS
    have hX := hS.unique hA
    rw [e1, e4, ← hX]
    field_simp
    ring
  · have hS := n77_ac1_hasSum_blocks (s2.add (s3.mul_left q)) 2
    have hB := n77_ac1_hasSum_blocks (n77_ac2_summable_aB hq) 60
    have key : ∀ j, ∑ c ∈ range 2, (n77_ac2_psi1t (q ^ 2) (q ^ 5) (2 * j + c) +
        q * n77_ac2_psi1t (q ^ 3) (q ^ 5) (2 * j + c)) =
        ∑ c ∈ range 60, n77_ac1_aB q (60 * j + c) := by
      intro j
      have c0 := n77_ac2_choose_even j
      have c1 := n77_ac2_choose_odd j
      rw [n77_ac1_blockB]
      simp only [sum_range_succ, sum_range_zero, zero_add, add_zero]
      rw [n77_ac2_pe q 2 j (30 * j ^ 2 + 7 * j) (by linarith),
        n77_ac2_po q 2 j (30 * j ^ 2 + 37 * j + 11) (by rw [c1]; ring),
        n77_ac2_pe q 3 j (30 * j ^ 2 + 13 * j) (by linarith),
        n77_ac2_po q 3 j (30 * j ^ 2 + 43 * j + 14) (by rw [c1]; ring)]
      ring
    rw [funext key] at hS
    have hX := hS.unique hB
    rw [e2, e3, ← hX]
    field_simp
    ring

end MockTheta.N77
