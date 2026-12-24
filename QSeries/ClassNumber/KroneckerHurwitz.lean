module

public import QSeries.ClassNumber.ConeCount
public import QSeries.ClassNumber.MatrixCount
public import QSeries.ClassNumber.DivisorMin
import Mathlib.Tactic

/-!
# The Kronecker–Hurwitz class number relation

For `n ≥ 1`,
`Σ_{t ∈ ℤ} H(4n − t²) = 2σ(n) − λ(n) = Σ_{d ∣ n} max(d, n/d)` (`classSum_four_mul`), with
`H(0) = −1/12`; equivalently `Σ_{t² < 4n} H(4n − t²) = Σ_{d∣n} max(d, n/d) + [n = □]/6`
(`sum_traceSet_hurwitzH`).

The proof is elementary (after Popa–Zagier's tessellation proof, recast as the telescoping
argument of `ConeCount`): by `sum_hurwitzH_eq_sum_redMat` the left side counts integer matrices
`N = [[a, b], [c, d]]` of determinant `n` whose form `[c, d − a, −b]` is reduced; reflecting
`N ↦ [[−a, b], [c, −d]]` turns this into twice the `χ⁻`-weighted number `hrSum n` of half-reduced
matrices (`sum_redMat_eq_two_mul_hrSum`), which `hrSum_eq` evaluates.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace QSeries.ClassNumber

open QSeries.Arithmetic.BQF

/-- The form `[c, d − a, −b]` of `N = [[a, b], [c, d]]`. -/
def formOf (N : Mat4) : Form := (N.2.2.1, N.2.2.2 - N.1, -N.2.1)

/-- The form of `N` is reduced (and positive definite: `c > 0`). -/
def IsRedN (N : Mat4) : Prop :=
  0 < N.2.2.1 ∧ |N.2.2.2 - N.1| ≤ N.2.2.1 ∧ N.2.2.1 ≤ -N.2.1 ∧
    ((|N.2.2.2 - N.1| = N.2.2.1 ∨ N.2.2.1 = -N.2.1) → 0 ≤ N.2.2.2 - N.1)

instance : DecidablePred IsRedN := fun _ ↦ by unfold IsRedN; infer_instance

/-- The weight of `N` in the reduced-form count. -/
def redW (N : Mat4) : ℚ := if IsRedN N then formWeight (formOf N) else 0

/-- The matrix count of `MatrixCount` in the coordinates `N = [[−u, −C], [A, w]]`. -/
theorem sum_redMat_eq (n : ℕ) :
    ∑ X ∈ redMat n, formWeight (symPart X) = ∑ N ∈ matSet n, redW N := by
  refine sum_bij_ne_zero (fun X _ _ ↦ (-X.2.1, -X.2.2.2, X.1, X.2.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨A, u, w, C⟩ hX _
    have hX' := (mem_redMat _).mp hX
    simp only [redMat, mem_filter, mem_product, mem_Icc] at hX
    obtain ⟨⟨⟨hA1, hA2⟩, ⟨hu1, hu2⟩, ⟨hw1, hw2⟩, ⟨hC1, hC2⟩⟩, -⟩ := hX
    obtain ⟨hdet, -⟩ := hX'
    rw [mem_matSet, mem_box]
    dsimp only [det4]
    refine ⟨?_, by rw [← hdet]; ring⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> omega
  · rintro ⟨A, u, w, C⟩ _ _ ⟨A', u', w', C'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨a, b, c, d⟩ hN h
    have hr : IsRedN (a, b, c, d) := by
      by_contra h0; exact h (by simp [redW, h0])
    rw [mem_matSet] at hN
    obtain ⟨-, hdet⟩ := hN
    simp only [det4] at hdet
    obtain ⟨hc, hB, hAC, hbd⟩ := hr
    dsimp only at hc hB hAC hbd
    refine ⟨(c, -a, d, -b), ?_, (formWeight_pos _).ne', by simp⟩
    rw [mem_redMat]
    refine ⟨by dsimp only; rw [← hdet]; ring, hc, ?_, hAC, ?_⟩
    · dsimp only; rwa [show -a + d = d - a by ring]
    · dsimp only; rwa [show -a + d = d - a by ring]
  · rintro ⟨A, u, w, C⟩ hX _
    obtain ⟨hdet, hA, hB, hAC, hbd⟩ := (mem_redMat _).mp hX
    dsimp only at hdet hA hB hAC hbd
    have e : w - -u = u + w := by ring
    have hr : IsRedN (-u, -C, A, w) := by
      refine ⟨hA, ?_, ?_, ?_⟩
      · change |w - -u| ≤ A; rw [e]; exact hB
      · change A ≤ - -C; rw [neg_neg]; exact hAC
      · change (|w - -u| = A ∨ A = - -C) → 0 ≤ w - -u; rw [e, neg_neg]; exact hbd
    rw [redW, if_pos hr]
    simp only [symPart, formOf, e, neg_neg]

/-- The reflection `[[a, b], [c, d]] ↦ [[−a, b], [c, −d]]` (form `[A, B, C] ↦ [A, −B, C]`). -/
def refl4 (N : Mat4) : Mat4 := (-N.1, N.2.1, N.2.2.1, -N.2.2.2)

/-- Termwise: the reduced forms with `B ≥ 0` plus the reflections of those with `B < 0` give
twice the `χ⁻`-weight. -/
lemma redW_add_refl (a b c d : ℤ) :
    (if 0 ≤ d - a then redW (a, b, c, d) else 0) +
      (if 0 < d - a then redW (-a, b, c, -d) else 0) = 2 * triW a b c d := by
  by_cases hB : 0 ≤ d - a
  · have e1 : |d - a| = d - a := abs_of_nonneg hB
    have e2 : |-d - -a| = d - a := by rw [show -d - -a = -(d - a) by ring, abs_neg, e1]
    rw [if_pos hB]
    unfold redW IsRedN formOf formWeight triW halfWeight
    dsimp only
    simp only [e1, e2]
    split_ifs <;> first | omega | norm_num
  · rw [if_neg hB, if_neg (by omega)]
    unfold triW
    rw [if_neg (by omega)]
    ring

/-- **Reduced forms versus half-reduced forms.** The weighted number of matrices of determinant
`n` with reduced form is twice the `χ⁻`-weighted number `hrSum n` of half-reduced ones. -/
theorem sum_redW_eq (n : ℕ) : ∑ N ∈ matSet n, redW N = 2 * hrSum n := by
  have hsplit : ∑ N ∈ matSet n, redW N =
      ∑ N ∈ matSet n, (if 0 ≤ N.2.2.2 - N.1 then redW N else 0) +
        ∑ N ∈ matSet n, (if N.2.2.2 - N.1 < 0 then redW N else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun N _ ↦ by split_ifs <;> first | omega | simp
  have hrefl : ∑ N ∈ matSet n, (if N.2.2.2 - N.1 < 0 then redW N else 0) =
      ∑ N ∈ matSet n, (if 0 < N.2.2.2 - N.1 then redW (refl4 N) else 0) := by
    refine sum_nbij' refl4 refl4 ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hN
      rw [mem_matSet, mem_box] at hN ⊢
      dsimp only [refl4, det4] at hN ⊢
      exact ⟨by omega, by rw [← hN.2]; ring⟩
    · rintro ⟨a, b, c, d⟩ hN
      rw [mem_matSet, mem_box] at hN ⊢
      dsimp only [refl4, det4] at hN ⊢
      exact ⟨by omega, by rw [← hN.2]; ring⟩
    · rintro ⟨a, b, c, d⟩ _; simp [refl4]
    · rintro ⟨a, b, c, d⟩ _; simp [refl4]
    · rintro ⟨a, b, c, d⟩ _
      dsimp only [refl4]
      simp only [neg_neg]
      congr 1
      exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hsplit, hrefl, ← sum_add_distrib, hrSum, mul_sum]
  refine sum_congr rfl fun N _ ↦ ?_
  obtain ⟨a, b, c, d⟩ := N
  exact redW_add_refl a b c d

/-! ## The class number relation -/

/-- `#{(q, p) : qp = n, q = p} = [n = □]`. -/
lemma sum_antidiag_diag (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = x.2 then (1 : ℚ) else 0) =
      if IsSquare n then 1 else 0 := by
  rw [← sum_filter]
  split_ifs with hsq
  · obtain ⟨m, rfl⟩ := hsq
    have : (m * m).divisorsAntidiagonal.filter (fun x ↦ x.1 = x.2) = {(m, m)} := by
      ext ⟨q, p⟩
      simp only [mem_filter, Nat.mem_divisorsAntidiagonal, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, -⟩, rfl⟩
        have := Nat.mul_self_inj.mp h1
        exact ⟨this, this⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hn.ne'⟩, rfl⟩
    rw [this, sum_singleton]
  · rw [sum_eq_zero]
    intro x hx
    rw [mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    exact absurd ⟨x.1, by rw [← hx.1.1, hx.2]⟩ hsq

/-- `Σ_{qp = n} 2·gVal q p = Σ_{qp = n} max(q, p) + [n = □]/6`. -/
lemma sum_two_gVal (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ n.divisorsAntidiagonal, 2 * gVal x.1 x.2 =
      ∑ x ∈ n.divisorsAntidiagonal, (max x.1 x.2 : ℚ) + (if IsSquare n then 1 / 6 else 0) := by
  have hsw : ∑ x ∈ n.divisorsAntidiagonal, (if x.2 < x.1 then (x.1 : ℚ) else 0) =
      ∑ x ∈ n.divisorsAntidiagonal, (if x.1 < x.2 then (x.2 : ℚ) else 0) := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro x hx; simpa using Nat.swap_mem_divisorsAntidiagonal.mpr hx
    · intro x hx; simpa using Nat.swap_mem_divisorsAntidiagonal.mpr hx
    · intro x _; simp
    · intro x _; simp
    · intro x _; simp
  have hmax : ∑ x ∈ n.divisorsAntidiagonal, (max x.1 x.2 : ℚ) =
      ∑ x ∈ n.divisorsAntidiagonal, (if x.1 < x.2 then (x.2 : ℚ) else 0) +
      ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = x.2 then (x.1 : ℚ) else 0) +
      ∑ x ∈ n.divisorsAntidiagonal, (if x.2 < x.1 then (x.1 : ℚ) else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · rw [if_pos h, if_neg h.ne, if_neg (by omega), max_eq_right (by exact_mod_cast h.le)]
      ring
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), h, max_self]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos h,
        max_eq_left (by exact_mod_cast h.le)]
      ring
  have hd := sum_antidiag_diag n hn
  have h2 : ∑ x ∈ n.divisorsAntidiagonal, 2 * gVal x.1 x.2 =
      2 * ∑ x ∈ n.divisorsAntidiagonal, (if x.1 < x.2 then (x.2 : ℚ) else 0) +
      ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = x.2 then (x.1 : ℚ) else 0) +
      (1 / 6) * ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = x.2 then (1 : ℚ) else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold gVal
    split_ifs <;> first | omega | ring
  rw [h2, hmax, hsw, hd]
  split_ifs <;> ring

/-- **Kronecker–Hurwitz, strict form.** For `n ≥ 1`,
`Σ_{t² < 4n} H(4n − t²) = Σ_{d ∣ n} max(d, n/d) + [n = □]/6`. -/
theorem sum_traceSet_hurwitzH {n : ℕ} (hn : 0 < n) :
    ∑ t ∈ traceSet n, hurwitzH (4 * n - t ^ 2).toNat =
      ∑ d ∈ n.divisors, ((max d (n / d) : ℕ) : ℚ) + (if IsSquare n then 1 / 6 else 0) := by
  rw [sum_hurwitzH_eq_sum_redMat hn, sum_redMat_eq, sum_redW_eq, hrSum_eq n hn, mul_sum,
    sum_two_gVal n hn, Nat.sum_divisorsAntidiagonal (fun q p ↦ (max q p : ℚ))]
  push_cast; rfl

/-- The terms `t² = 4n` of `classSum (4n)`: `classSum (4n) = Σ_{t² < 4n} H(4n − t²) − [n = □]/6`. -/
lemma classSum_four_mul_eq {n : ℕ} (hn : 0 < n) :
    classSum (4 * n) = ∑ t ∈ traceSet n, hurwitzH (4 * n - t ^ 2).toNat +
      (if IsSquare n then -1 / 6 else 0) := by
  unfold classSum
  set r := (4 * n).sqrt with hr
  rw [← sum_filter_add_sum_filter_not (Icc (-(r : ℤ)) r) (fun s : ℤ ↦ s ^ 2 < 4 * (n : ℤ))]
  congr 1
  · have hset : (Icc (-(r : ℤ)) r).filter (fun s : ℤ ↦ s ^ 2 < 4 * (n : ℤ)) = traceSet n := by
      ext t
      simp only [traceSet, mem_filter, mem_Icc]
      constructor
      · rintro ⟨-, ht⟩
        refine ⟨⟨by nlinarith, by nlinarith⟩, ht⟩
      · rintro ⟨-, ht⟩
        refine ⟨?_, ht⟩
        have hle : t.natAbs ≤ r := by
          rw [hr, Nat.le_sqrt']
          have : ((t.natAbs ^ 2 : ℕ) : ℤ) = t ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
          omega
        omega
    rw [hset]
    refine sum_congr rfl fun t _ ↦ ?_
    congr 1
    have : ((t.natAbs ^ 2 : ℕ) : ℤ) = t ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
    generalize t.natAbs ^ 2 = k at this ⊢
    omega
  · have hval : ∀ s ∈ (Icc (-(r : ℤ)) r).filter (fun s : ℤ ↦ ¬s ^ 2 < 4 * (n : ℤ)),
        hurwitzH (4 * n - s.natAbs ^ 2) = -1 / 12 := by
      intro s hs
      rw [mem_filter, mem_Icc] at hs
      have hle : s.natAbs ≤ r := by omega
      rw [hr, Nat.le_sqrt'] at hle
      have : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      rw [show 4 * n - s.natAbs ^ 2 = 0 by omega, hurwitzH_zero]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    split_ifs with hsq
    · obtain ⟨m, rfl⟩ := hsq
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hn
        · exact h
      have hrm : r = 2 * m := by
        rw [hr, show 4 * (m * m) = (2 * m) ^ 2 by ring, Nat.sqrt_eq']
      have : (Icc (-(r : ℤ)) r).filter (fun s ↦ ¬s ^ 2 < 4 * ((m * m : ℕ) : ℤ)) =
          {2 * (m : ℤ), -(2 * (m : ℤ))} := by
        ext s
        simp only [mem_filter, mem_Icc, mem_insert, mem_singleton, hrm]
        push_cast
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have h4 : s ^ 2 = (2 * m) ^ 2 := by nlinarith
          have h5 : (s - 2 * m) * (s + 2 * m) = 0 := by ring_nf; ring_nf at h4; linarith
          rcases mul_eq_zero.mp h5 with h | h
          · left; linarith
          · right; linarith
        · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by nlinarith⟩
      rw [this, card_pair (by omega)]
      norm_num
    · have : (Icc (-(r : ℤ)) r).filter (fun s : ℤ ↦ ¬s ^ 2 < 4 * (n : ℤ)) = ∅ := by
        ext s
        simp only [mem_filter, mem_Icc, Finset.notMem_empty, iff_false, not_and, not_lt]
        intro hs h4
        have hle : s.natAbs ≤ r := by omega
        rw [hr, Nat.le_sqrt'] at hle
        have : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
        have heq : s ^ 2 = 4 * n := by omega
        obtain ⟨k, hk⟩ := parity_of_sq (b := s) (t := 0) ⟨n, by rw [heq]; ring⟩
        apply hsq
        refine ⟨k.natAbs, ?_⟩
        have : (n : ℤ) = k * k := by
          have : s = 2 * k := by linarith
          subst this; nlinarith
        have h' : ((k.natAbs * k.natAbs : ℕ) : ℤ) = k * k := by
          rw [Nat.cast_mul, Int.natAbs_mul_self']
        omega
      rw [this, card_empty]
      norm_num

/-- **The Kronecker–Hurwitz class number relation.** For `n ≥ 1`,
`Σ_{t ∈ ℤ} H(4n − t²) = 2σ(n) − λ(n)` (with `H(0) = −1/12`). -/
theorem classSum_four_mul {n : ℕ} (hn : 0 < n) :
    classSum (4 * n) = 2 * (σ 1 n : ℚ) - lamMin n := by
  rw [classSum_four_mul_eq hn, sum_traceSet_hurwitzH hn]
  have h := sum_max_add_lamMin n
  have h' : ∑ d ∈ n.divisors, ((max d (n / d) : ℕ) : ℚ) = 2 * (σ 1 n : ℚ) - lamMin n := by
    have : ((∑ d ∈ n.divisors, max d (n / d) + lamMin n : ℕ) : ℚ) = ((2 * σ 1 n : ℕ) : ℚ) := by
      rw [h]
    push_cast at this ⊢
    linarith
  rw [h']
  split_ifs <;> ring

end QSeries.ClassNumber
