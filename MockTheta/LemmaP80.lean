module

public import MockTheta.Theorem103
import Mathlib.Tactic

/-!
# Lemma P80 of v102 at `k = 0, −1`, and Theorem 103 of v96 in its own form

Theorem 94 (b) of v92 writes the lattice values `u_k = Ĝ(−Q^k)` as double sums; Lemma P80 of
v102 rewrites them as `u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1}`, that is
`2u_k = Q^{−k}A′_k`. Here `k = 0` and `k = −1`, the two values in Theorem 103 of v96:
`P₁ = −Ĝ(−1)` and `P₃ = −Q⁻¹Ĝ(−1/Q)`. The proof of v102 (the mirror `a ↔ B` of the summand)
is carried out on each diagonal `a + B = N` (`k = −1`) or on the whole quadrant (`k = 0`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## `k = 0` -/

/-- The summand `Q^{ab}/(Q)_{a+b−1}` of Theorem 94 (b) of v92, at `(a − 1, b − 1)`. -/
noncomputable def f0 (p : ℕ × ℕ) : K⟦X⟧ :=
  X ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1)

/-- `Σ_{a≥1} [Σ_{b≥a} + Σ_{b≥a+1}] Q^{ab}/(Q)_{a+b−1}`, so that `Ĝ(−1) = ½(Q)∞·G0`. -/
noncomputable def G0 : K⟦X⟧ := ∑' p : ℕ × ℕ,
  ((if p.1 ≤ p.2 then 1 else 0) + (if p.1 + 1 ≤ p.2 then 1 else 0)) * f0 (K := K) p

lemma summable_w_f0 (w : ℕ × ℕ → K⟦X⟧) : Summable (fun p ↦ w p * f0 (K := K) p) :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _

lemma f0_swap (p : ℕ × ℕ) : (f0 p.swap : K⟦X⟧) = f0 p := by
  simp only [f0, Prod.fst_swap, Prod.snd_swap]
  ring_nf

/-- `2Ĝ(−1) = A′₀`, Lemma P80 of v102 at `k = 0` (Theorem 94 (c) of v92). -/
lemma PQ_G0 : (PQ * G0 : K⟦X⟧) = Ap 0 := by
  have h1 := (summable_w_f0 (K := K) fun p ↦ if p.1 ≤ p.2 then 1 else 0).hasSum
  have h2 := (summable_w_f0 (K := K) fun p ↦ if p.1 + 1 ≤ p.2 then 1 else 0).hasSum
  have hG : HasSum (fun p : ℕ × ℕ ↦ ((if p.1 ≤ p.2 then 1 else 0) +
      (if p.1 + 1 ≤ p.2 then 1 else 0)) * f0 (K := K) p) (G0 : K⟦X⟧) :=
    (summable_w_f0 (K := K) _).hasSum
  have hG' := hG.unique (by convert h1.add h2 using 1; funext p; ring)
  have hsum := h1.add ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h2)
  have e : ∀ p : ℕ × ℕ, (if p.1 ≤ p.2 then (1 : K⟦X⟧) else 0) * f0 p +
      ((fun p : ℕ × ℕ ↦ (if p.1 + 1 ≤ p.2 then (1 : K⟦X⟧) else 0) * f0 p) ∘
        Equiv.prodComm ℕ ℕ) p = X ^ (2 * ((p.1 + 1) * (p.2 + 1))) * Pinv (p.1 + p.2 + 1) := by
    intro p
    simp only [Function.comp_apply, Equiv.prodComm_apply, f0_swap, Prod.fst_swap,
      Prod.snd_swap]
    change _ = f0 p
    by_cases h : p.1 ≤ p.2
    · simp [h, show ¬p.2 + 1 ≤ p.1 by omega]
    · simp [h, show p.2 + 1 ≤ p.1 by omega]
  have hD := (hsum.congr_fun fun p ↦ (e p).symm).unique (hasSum_double (K := K))
  rw [Ap, hG', hD]


/-! ## `k = −1` -/

/-- The summand `Q^{aB}·Q/(Q)_{a+B}` of Theorem 94 (b) of v92 at `k = −1`, `B = b − 1`:
`Q^{k(a−1)+ab} = Q^{aB+1}`, `(Q)_{a+b−1} = (Q)_{a+B}`. -/
noncomputable def f1 (p : ℕ × ℕ) : K⟦X⟧ := X ^ (2 * (p.1 * p.2 + 1)) * Pinv (p.1 + p.2)

/-- The weight `[a ≥ 1, b ≥ a]` of the first sum, in `(a, B)`: `1 ≤ a ≤ B + 1`. -/
abbrev w1 (p : ℕ × ℕ) : Prop := 1 ≤ p.1 ∧ p.1 ≤ p.2 + 1

/-- The window `a ≤ b ≤ a + 2` of the second sum, in `(a, B)`: `a − 1 ≤ B ≤ a + 1`. -/
abbrev w2 (p : ℕ × ℕ) : Prop := p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1

/-- `Σ_{a≥1} Σ_{b≥a} Q^{−(a−1)+ab}/(Q)_{a+b−1}`. -/
noncomputable def G1 : K⟦X⟧ := ∑' p : ℕ × ℕ, (if w1 p then f1 p else 0)

/-- `Σ_{a∈ℤ} Σ_{b=a}^{a+2} Q^{−(a−1)+ab}/(Q)_{a+b−1}`; the terms with `a < 0` or `b = 0` have
`a + b − 1 < 0`, so they are `0`. -/
noncomputable def G2 : K⟦X⟧ := ∑' p : ℕ × ℕ, (if w2 p then f1 p else 0)

lemma summable_f1 (w : ℕ × ℕ → Prop) [DecidablePred w]
    (hw : ∀ p, w p → p.1 + p.2 ≤ 2 * (p.1 * p.2 + 1)) :
    Summable (fun p : ℕ × ℕ ↦ if w p then (f1 p : K⟦X⟧) else 0) :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦ by
    split_ifs with h
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (hw p h)) _
    · exact dvd_zero _

lemma w1_bound (p : ℕ × ℕ) (h : w1 p) : p.1 + p.2 ≤ 2 * (p.1 * p.2 + 1) := by
  obtain ⟨h1, h2⟩ := h; nlinarith

lemma w2_bound (p : ℕ × ℕ) (h : w2 p) : p.1 + p.2 ≤ 2 * (p.1 * p.2 + 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases Nat.eq_zero_or_pos p.1 with h0 | h0
  · rw [h0] at h2 ⊢; omega
  · nlinarith

/-- On the diagonal `a + B = N`: `Σ (2[w1] − [w2])·Q^{aB} = Ω′(N − 1)`. -/
lemma diag_m1 (N : ℕ) : ∑ p ∈ antidiagonal N,
    ((if w1 p then 2 else 0) - (if w2 p then 1 else 0)) * (X : K⟦X⟧) ^ (2 * (p.1 * p.2)) =
    Ωp ((N : ℤ) + -1) := by
  have hs : ∑ p ∈ antidiagonal N, (if w1 p then (2 : K⟦X⟧) else 0) * X ^ (2 * (p.1 * p.2)) =
      ∑ p ∈ antidiagonal N, ((if w1 p then (1 : K⟦X⟧) else 0) +
        (if w1 p.swap then 1 else 0)) * X ^ (2 * (p.1 * p.2)) := by
    have := Finset.Nat.sum_antidiagonal_swap (n := N)
      (f := fun p ↦ (if w1 p then (1 : K⟦X⟧) else 0) * X ^ (2 * (p.1 * p.2)))
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    calc _ = ∑ p ∈ antidiagonal N, (if w1 p then (1 : K⟦X⟧) else 0) * X ^ (2 * (p.1 * p.2)) +
          ∑ p ∈ antidiagonal N, (if w1 p then (1 : K⟦X⟧) else 0) * X ^ (2 * (p.1 * p.2)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun p _ ↦ by split_ifs <;> ring
      _ = ∑ p ∈ antidiagonal N, (if w1 p then (1 : K⟦X⟧) else 0) * X ^ (2 * (p.1 * p.2)) +
          ∑ p ∈ antidiagonal N, (if w1 p.swap then (1 : K⟦X⟧) else 0) *
            X ^ (2 * (p.1 * p.2)) := by
          rw [← this]
          congr 1
          exact sum_congr rfl fun p _ ↦ by rw [mul_comm p.2 p.1]
      _ = _ := by rw [← sum_add_distrib]; exact sum_congr rfl fun p _ ↦ by ring
  rw [sum_congr rfl fun p _ ↦ sub_mul _ _ _, sum_sub_distrib, hs, ← sum_sub_distrib]
  -- pointwise: `[w1 p] + [w1 p.swap] − [w2 p] = [a, B ≥ 1] − [a = B = 0]`
  have pw : ∀ p : ℕ × ℕ, ((if w1 p then (1 : K⟦X⟧) else 0) + (if w1 p.swap then 1 else 0)) *
      X ^ (2 * (p.1 * p.2)) - (if w2 p then 1 else 0) * X ^ (2 * (p.1 * p.2)) =
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 then X ^ (2 * (p.1 * p.2)) else 0) -
        (if p.1 = 0 ∧ p.2 = 0 then 1 else 0) := by
    intro ⟨a, B⟩
    simp only [w1, w2, Prod.swap]
    by_cases ha : a = 0 <;> by_cases hB : B = 0
    · subst ha hB; norm_num
    · subst ha
      by_cases hB1 : B = 1
      · subst hB1; norm_num
      · simp [show ¬B ≤ 1 by omega, hB]
    · subst hB
      by_cases ha1 : a = 1
      · subst ha1; norm_num
      · simp [show ¬a ≤ 1 by omega, ha]
    · rcases le_total a B with h | h
      · by_cases h' : B ≤ a + 1
        · simp [show 1 ≤ a by omega, show 1 ≤ B by omega, h', show a ≤ B + 1 by omega, ha, hB]
          ring
        · simp [show 1 ≤ a by omega, show 1 ≤ B by omega, h', show a ≤ B + 1 by omega, ha, hB]
      · by_cases h' : a ≤ B + 1
        · simp [show 1 ≤ a by omega, show 1 ≤ B by omega, h', show B ≤ a + 1 by omega, ha, hB]
          ring
        · simp [show 1 ≤ a by omega, show 1 ≤ B by omega, h', show B ≤ a + 1 by omega, ha, hB]
  rw [sum_congr rfl fun p _ ↦ pw p, sum_sub_distrib]
  rcases N with _ | n
  · rw [show ((0 : ℕ) : ℤ) + -1 = Int.negSucc 0 by norm_num, Ωp_negSucc, V152.γ_one]
    simp [Finset.filter_singleton]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_range_succ]
    rw [show ((n + 1 : ℕ) : ℤ) + -1 = (n : ℕ) by push_cast; ring]
    change _ = ∑ a ∈ range n, (X : K⟦X⟧) ^ (2 * ((a + 1) * (n - a)))
    have z : ∑ p ∈ antidiagonal (n + 1),
        (if p.1 = 0 ∧ p.2 = 0 then (1 : K⟦X⟧) else 0) = 0 :=
      sum_eq_zero fun p hp ↦ by
        rw [HasAntidiagonal.mem_antidiagonal] at hp; simp only [ite_eq_right_iff]; omega
    rw [z, sub_zero]
    simp only [show ¬1 ≤ 0 by omega, false_and, ↓reduceIte, add_zero, show n + 1 - (n + 1) = 0
      by omega, and_false]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_range] at ha
    simp only [show 1 ≤ a + 1 by omega, show n + 1 - (a + 1) = n - a by omega, true_and,
      show 1 ≤ n - a by omega, ↓reduceIte]

/-- `2Ĝ(−1/Q) = Q·A′₋₁`, Lemma P80 of v102 at `k = −1`. -/
lemma G1_G2 : (2 * PQ * G1 - PQ * G2 : K⟦X⟧) = X ^ 2 * Ap (-1) := by
  have h1 := (summable_f1 (K := K) w1 w1_bound).hasSum
  have h2 := (summable_f1 (K := K) w2 w2_bound).hasSum
  have h := hasSum_antidiag ((h1.mul_left 2).sub h2)
  have e : ∀ N : ℕ, ∑ p ∈ antidiagonal N, (2 * (if w1 p then (f1 p : K⟦X⟧) else 0) -
      (if w2 p then f1 p else 0)) = X ^ 2 * (Pinv N * Ωp ((N : ℤ) + -1)) := fun N ↦ by
    rw [← diag_m1, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [f1, hp]
    rw [show 2 * (p.1 * p.2 + 1) = 2 * (p.1 * p.2) + 2 by ring, pow_add]
    split_ifs <;> ring
  simp_rw [e] at h
  have hu := h.unique ((hasSum_Ap (K := K) (-1)).mul_left (X ^ 2))
  rw [Ap, G1, G2]
  linear_combination PQ * hu

/-- **Lemma P80** (v102) at `k = 0` and `k = −1`: `2u_k = Q^{−k}A′_k`, that is
`u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1}`, with `u_k = Ĝ(−Q^k)` the double
sums of Theorem 94 (b) of v92.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, stated times `2`: `2Ĝ(−1) = (Q)∞·G0` and
`2Ĝ(−1/Q) = 2(Q)∞·G1 − (Q)∞·G2` with `G0`, `G1`, `G2` the sums of Theorem 94 (b) (for `k = −1` in
the coordinates `(a, B = b − 1)`, the terms with `a + b − 1 < 0` left out); `A′_k` as `Ap k`,
whose diagonal `a + B = N` is `Ω′(N + k)`. Only `k = 0, −1`, the two values of Theorem 103 of
v96; that `Ĝ(−Q^k)` given by the rule of v85 equals these sums is Theorem 94 (b) of v92, which is
analytic and not formalised.

[formalises: v102 Lemma P80 (k = 0, −1)] -/
theorem lemmaP80 :
    (PQ * G0 : K⟦X⟧) = Ap 0 ∧ (2 * PQ * G1 - PQ * G2 : K⟦X⟧) = X ^ 2 * Ap (-1) :=
  ⟨PQ_G0, G1_G2⟩

/-- **Theorem 103** (v96) in the form of v96: `P₁ = −Ĝ(−1)` and `P₃ = −Q⁻¹Ĝ(−1/Q)`, with
`Ĝ(−1)`, `Ĝ(−1/Q)` the double sums of Theorem 94 (b) of v92.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`), `Q = s²`, stated times `2` and the second times
`Q`: `2P₁ = −(Q)∞·G0` and `2Q·P₃ = −(2(Q)∞·G1 − (Q)∞·G2)`, with `P₁ = 𝒩⁻_{(3,1)}`,
`P₃ = 𝒩⁻_{(1,1)}` (`Nminus`) and `G0`, `G1`, `G2` as in `lemmaP80`. From `theorem103` (v201's
proof) and `lemmaP80`; the analytic step `Ĝ = ` these sums (Theorem 94 (b) of v92) is not used,
because v96 names `Ĝ(−1/Q)` as that double sum.

[formalises: v96 Theorem 103] -/
theorem theorem103_v96 (h2 : (2 : K) ≠ 0) :
    2 * (Nminus 3 1 : K⟦X⟧) = -(PQ * G0) ∧
    2 * X ^ 2 * (Nminus 1 1 : K⟦X⟧) = -(2 * PQ * G1 - PQ * G2) := by
  have h1 : 2 * (Nminus 3 1 : K⟦X⟧) = -Ap 0 := by
    rw [← (lemmaP130_α (K := K) h2).2, theorem213 h2 0]; simp
  have h3 := (theorem103 (K := K) h2).2
  refine ⟨by rw [h1, PQ_G0], ?_⟩
  rw [G1_G2]
  linear_combination X ^ 2 * h3

end MockTheta.ZS
