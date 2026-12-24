module

public import MockTheta.N10W5
import Mathlib.Tactic

/-!
# v271 Lemma P367: the terms of (W5) by the number of parts

The terms of Warnaar's fermionic sum (W5) with `N₁ + ⋯ + N_K = P` are the generating function of
the Gordon-type partitions `Σ j·f_j` (`f₁ ≤ i − 1`, `f_{L−1} ≤ i′ − 1`, `f_j + f_{j+1} ≤ K`) with
exactly `P` parts. The text takes this from Warnaar's proof of his Theorem 5 (lattice paths and
elementary moves). The proof here does not use that paper: both sides satisfy the same recursion
in `K`,

  `g_{K+1}(L; P) = Σ_x q^{(K+1)x²+(K+2−i)x+2x(P−(K+1)x)}·[x + c; x]·g_K(L − 2x; P − (K+1)x)`,
  `c = (K+1)(L−2) + min(K+1, i−1) + min(K+1, i′−1) − 2P`.

For (W5) this is the sum over `ν_{K+1}` first (`n10_T_rec`). For the partitions it is the
contraction of v146 (Lemma P122): a frequency sequence is a path in the strip `[1, K + 3]` with
exactly `L − 1` turning vertices (`n10_S_gordon`), the contraction removes one step from every
block, and the contracted paths are the frequency sequences of `K` (`n10_gl_rec`).

* `n10_T_eq_gh`: the terms of (W5) with `P` parts, for every `K ≥ 0`, `i, i′ ≥ 1`, `L ≥ 0`.
* `n10_gordon`: the generating function of the partitions, from the definition.
* `n10_lemmaP367`: Lemma P367.
-/

@[expose] public section

open Finset

namespace MockTheta.N10

open MockTheta.Paths MockTheta.V152

variable {F : Type*} [Field F]

/-! ## Paths from the top of the strip -/

/-- `n10_S_gordon` also for the paths from the top `a = K + 2`. -/
theorem n10_S_gordon_top (t : F) (ht : t ≠ 0) (K a i' R C P : ℕ) (ha : 1 ≤ a ∧ a ≤ K + 2)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1)
    (hC : (C : ℤ) = (a : ℤ) + i' - K - 2 + R * ((K : ℤ) + 1) - 2 * P) :
    n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (R + 1)) (K + 1 - i')) R C =
      t ^ (((K : ℤ) + 1) * ((R + 1).choose 2 : ℕ) - R * ((K : ℤ) + 2 - a) - (2 * R + 1) * P) *
        n10_gl (t ^ 2) K (K + 1 - a) (K + 1 - i') R P := by
  rcases Nat.lt_or_ge a (K + 2) with h | h
  · exact n10_S_gordon t ht K a i' R C P ⟨ha.1, by omega⟩ hi' hC
  · obtain rfl : a = K + 2 := by omega
    have ei : ((K + 1 - i' : ℕ) : ℤ) = (K : ℤ) + 1 - i' := by omega
    rw [show K + 1 - (K + 2) = 0 by omega]
    have hcast : ((K + 2 : ℕ) : ℤ) = (K : ℤ) + 2 := by push_cast; ring
    rw [hcast] at hC ⊢
    cases C with
    | zero =>
      rw [n10_S_top_zero t _ _ R (by omega), n10_gl_zero _ _ _ _ _ _ ?_, mul_zero, ite_eq_right]
      · rintro ⟨h1, h2⟩
        subst h2
        simp only [nxt, n10_hgt, Bool.not_false, ↓reduceIte] at h1
        omega
      · have e0 : ((R : ℤ) + 1) * ((K : ℤ) + 1) - ((0 : ℕ) : ℤ) - ((K + 1 - i' : ℕ) : ℤ) -
            2 * (P : ℤ) = 0 := by
          rw [ei]; push_cast at hC ⊢; linear_combination -hC
        rw [e0]; positivity
    | succ C' =>
      rw [n10_S_top_succ t _ _ R C' (by omega)]
      have h1 := n10_S_gordon t ht K (K + 1) i' R C' P ⟨by omega, le_refl _⟩ hi'
        (by push_cast at hC ⊢; linarith)
      rw [show (K : ℤ) + 2 - 1 = ((K + 1 : ℕ) : ℤ) by push_cast; ring, h1,
        show K + 1 - (K + 1) = 0 by omega, ← mul_assoc, ← zpow_natCast t R, ← zpow_add₀ ht]
      congr 2
      push_cast
      ring

theorem n10_S_gordon_top_zero (t : F) (K a i' R C : ℕ) (ha : 1 ≤ a ∧ a ≤ K + 2)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1)
    (hC : ∀ P : ℕ, (C : ℤ) ≠ (a : ℤ) + i' - K - 2 + R * ((K : ℤ) + 1) - 2 * P) :
    n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (R + 1)) (K + 1 - i')) R C = 0 := by
  rcases Nat.lt_or_ge a (K + 2) with h | h
  · exact n10_S_gordon_zero t K a i' R C ⟨ha.1, by omega⟩ hi' hC
  · obtain rfl : a = K + 2 := by omega
    have hcast : ((K + 2 : ℕ) : ℤ) = (K : ℤ) + 2 := by push_cast; ring
    rw [hcast] at hC ⊢
    cases C with
    | zero =>
      rw [n10_S_top_zero t _ _ R (by omega), ite_eq_right]
      rintro ⟨h1, h2⟩
      subst h2
      simp only [nxt, n10_hgt, Bool.not_false, ↓reduceIte] at h1
      omega
    | succ C' =>
      rw [n10_S_top_succ t _ _ R C' (by omega),
        show (K : ℤ) + 2 - 1 = ((K + 1 : ℕ) : ℤ) by push_cast; ring,
        n10_S_gordon_zero t K (K + 1) i' R C' ⟨by omega, le_refl _⟩ hi' fun P hP ↦ hC P (by
          push_cast at hP ⊢; linarith), mul_zero]

/-! ## The contraction for the ends of the frequency sequences -/

/-- The contraction of the paths of a frequency sequence: from the strip `[1, K + 3]` (the
sequences of `K + 1`, last boundary value `K + 2 − b`) to the strip `[1, K + 2]`. If `b ≤ K + 1`
the last block keeps its length; if `b = K + 2` the paths end at the bottom or at the top. -/
theorem n10_contr_gordon (t : F) (K a b M cn : ℕ) (ha : 1 ≤ a ∧ a ≤ K + 2)
    (hb : 1 ≤ b ∧ b ≤ K + 2) :
    n10_S t ((K : ℤ) + 2 + 1) a (n10_hgt (K + 1) (nxt false (M + 1)) (K + 2 - b)) M (cn + M) =
      t ^ M.choose 2 * (∑ j ∈ range (M / 2 + 1), gG (t ^ 2) cn (j : ℤ) *
        n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (M - 2 * j + 1)) (K + 1 - b)) (M - 2 * j)
          (cn + if b ≤ K + 1 then 1 else 0) +
        if M % 2 = 1 ∧ b = K + 2 ∧ cn = 0 ∧ a = K + 2 then 1 else 0) := by
  have hnx : ∀ j ∈ range (M / 2 + 1), nxt false (M - 2 * j + 1) = nxt false (M + 1) := by
    intro j hj
    rw [mem_range] at hj
    rw [n10_nxt_false, n10_nxt_false, show (M - 2 * j + 1) % 2 = (M + 1) % 2 by omega]
  rw [sum_congr rfl fun j hj ↦ by rw [hnx j hj]]
  have ha' : (1 : ℤ) ≤ a ∧ (a : ℤ) ≤ (K : ℤ) + 2 := ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  by_cases hbK : b ≤ K + 1
  · rw [ite_eq_left hbK, ite_eq_right (by omega), add_zero]
    rcases Nat.even_or_odd' M with ⟨r, rfl | rfl⟩
    · have h1 : nxt false (2 * r + 1) = true := by rw [(nxt_two_mul false r).2]; rfl
      have h2 : nxt true (2 * r) = true := (nxt_two_mul true r).1
      have h3 : nxt false (2 * r) = false := (nxt_two_mul false r).1
      have key := n10_contraction_app t ((K : ℤ) + 2) a ((K : ℤ) + 3 - b) 0 (2 * r) cn ha'
        (by omega) (by omega) ⟨by omega, by omega⟩ (by
          rw [h3]; simp only [stp, Bool.false_eq_true, ↓reduceIte]; omega)
      rw [h2, h3] at key
      simp only [off, stp, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, add_zero, mul_zero,
        zero_add] at key
      have e1 : n10_hgt (K + 1) true (K + 2 - b) = (K : ℤ) + 3 - b := by
        simp only [n10_hgt, ↓reduceIte]; omega
      have e2 : n10_hgt K true (K + 1 - b) = (K : ℤ) + 3 - b + -1 := by
        simp only [n10_hgt, ↓reduceIte]; omega
      rw [h1, e1, e2, key]
    · have h1 : nxt false (2 * r + 1 + 1) = false := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring]; exact (nxt_two_mul false (r + 1)).1
      have h2 : nxt true (2 * r + 1) = false := by rw [(nxt_two_mul true r).2]; rfl
      have h3 : nxt false (2 * r + 1) = true := by rw [(nxt_two_mul false r).2]; rfl
      have key := n10_contraction_app t ((K : ℤ) + 2) a (b : ℤ) 0 (2 * r + 1) cn ha'
        (by omega) (by omega) ⟨by omega, by omega⟩ (by
          rw [h3]; simp only [stp, ↓reduceIte]; omega)
      rw [h2, h3] at key
      simp only [off, stp, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, add_zero, mul_zero,
        zero_add] at key
      have e1 : n10_hgt (K + 1) false (K + 2 - b) = (b : ℤ) + 1 := by
        simp only [n10_hgt, Bool.false_eq_true, ↓reduceIte]; push_cast; omega
      have e2 : n10_hgt K false (K + 1 - b) = (b : ℤ) + 1 := by
        simp only [n10_hgt, Bool.false_eq_true, ↓reduceIte]; omega
      rw [h1, e1, e2, key]
  · obtain rfl : b = K + 2 := by omega
    rw [ite_eq_right hbK, add_zero, show K + 2 - (K + 2) = 0 by omega,
      show K + 1 - (K + 2) = 0 by omega]
    rcases Nat.even_or_odd' M with ⟨r, rfl | rfl⟩
    · have h1 : nxt false (2 * r + 1) = true := by rw [(nxt_two_mul false r).2]; rfl
      have key := n10_contraction_bot t ((K : ℤ) + 2) a 0 r cn ha' (by omega) (by omega)
      simp only [Nat.cast_zero, add_zero, mul_zero, zero_add] at key
      have e1 : n10_hgt (K + 1) true 0 = 1 := by simp [n10_hgt]
      have e2 : n10_hgt K true 0 = 1 := by simp [n10_hgt]
      rw [h1, e1, e2, key, ite_eq_right (by omega), add_zero,
        show 2 * r / 2 + 1 = r + 1 by omega]
    · have h1 : nxt false (2 * r + 1 + 1) = false := by
        rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring]; exact (nxt_two_mul false (r + 1)).1
      have key := n10_contraction_top t ((K : ℤ) + 2) a 0 r cn ha' (by omega) (by omega)
      simp only [Nat.cast_zero, add_zero, mul_zero, zero_add] at key
      have e1 : n10_hgt (K + 1) false 0 = (K : ℤ) + 2 + 1 := by
        simp only [n10_hgt, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      have e2 : n10_hgt K false 0 = (K : ℤ) + 2 := by
        simp only [n10_hgt, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      rw [h1, e1, e2, key, show (2 * r + 1) / 2 + 1 = r + 1 by omega]
      congr 2
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h4, h5⟩; exact ⟨by omega, rfl, h4, by exact_mod_cast h5⟩
      · rintro ⟨-, -, h4, h5⟩; exact ⟨h4, by exact_mod_cast h5⟩

/-! ## The recursion of the frequency sequences -/

lemma n10_exp_term (K A M j P' c1 c2 c3 : ℤ) (h1 : 2 * c1 = M * (M - 1))
    (h2 : 2 * c2 = (M + 1) * M) (h3 : 2 * c3 = (M - 2 * j + 1) * (M - 2 * j)) :
    -((K + 2) * c2 - M * (A + 1) - (2 * M + 1) * (P' + (K + 1) * j)) + c1 +
        ((K + 1) * c3 - (M - 2 * j) * A - (2 * (M - 2 * j) + 1) * P') =
      2 * ((K + 1) * j ^ 2 + A * j + 2 * j * P') := by
  have h : 2 * (-((K + 2) * c2 - M * (A + 1) - (2 * M + 1) * (P' + (K + 1) * j)) + c1 +
        ((K + 1) * c3 - (M - 2 * j) * A - (2 * (M - 2 * j) + 1) * P')) =
      2 * (2 * ((K + 1) * j ^ 2 + A * j + 2 * j * P')) := by
    linear_combination -(K + 2) * h2 + h1 + (K + 1) * h3
  linarith

lemma n10_exp_extra (K x P c1 c2 : ℤ) (h1 : 2 * c1 = (2 * x - 1) * (2 * x - 1 - 1))
    (h2 : 2 * c2 = (2 * x - 1 + 1) * (2 * x - 1)) (hP : P = (K + 1) * x) :
    -((K + 2) * c2 - (2 * x - 1) * (0 + 1) - (2 * (2 * x - 1) + 1) * P) + c1 =
      2 * ((K + 1) * x ^ 2) := by
  have h : 2 * (-((K + 2) * c2 - (2 * x - 1) * (0 + 1) - (2 * (2 * x - 1) + 1) * P) + c1) =
      2 * (2 * ((K + 1) * x ^ 2)) := by
    rw [hP]; linear_combination -(K + 2) * h2 + h1
  linarith

/-- **The frequency sequences of `K + 1` from those of `K`**: the recursion of `n10_T_rec` for the
generating functions `n10_gl`, by the contraction of the paths. `cn = c ≥ 0`; the last term is
the path all of whose blocks have one step (`L` even, `i, i′ ≥ K + 2`). -/
theorem n10_gl_rec (t : F) (ht : t ≠ 0) (K i i' M P cn : ℕ) (hi : 1 ≤ i) (hi' : 1 ≤ i')
    (hc : (cn : ℤ) = ((K : ℤ) + 1) * ((M : ℤ) - 1) + ((min (K + 1) (i - 1) : ℕ) : ℤ) +
      ((min (K + 1) (i' - 1) : ℕ) : ℤ) - 2 * (P : ℤ)) :
    n10_gl (t ^ 2) (K + 1) (K + 2 - i) (K + 2 - i') M P =
      ∑ j ∈ range (M / 2 + 1), (if (K + 1) * j ≤ P then
        (t ^ 2) ^ ((K + 1) * j ^ 2 + (K + 1 - (i - 1)) * j + 2 * j * (P - (K + 1) * j)) *
          qChoose (t ^ 2) (cn + j) j *
          n10_gl (t ^ 2) K (K + 1 - i) (K + 1 - i') (M - 2 * j) (P - (K + 1) * j) else 0) +
        if M % 2 = 1 ∧ K + 2 ≤ i ∧ K + 2 ≤ i' ∧ cn = 0 then
          (t ^ 2) ^ ((K + 1) * ((M + 1) / 2) ^ 2) else 0 := by
  set a := min i (K + 2) with ha
  set b := min i' (K + 2) with hb
  have ha1 : 1 ≤ a ∧ a ≤ K + 2 := by omega
  have hb1 : 1 ≤ b ∧ b ≤ K + 2 := by omega
  have hm1 : ((min (K + 1) (i - 1) : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  have hm2 : ((min (K + 1) (i' - 1) : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
  rw [hm1, hm2] at hc
  have hA := n10_S_gordon t ht (K + 1) a b M (cn + M) P ha1 hb1 (by
    push_cast; linear_combination hc)
  rw [show K + 1 + 1 - a = K + 2 - i by omega, show K + 1 + 1 - b = K + 2 - i' by omega,
    show (((K + 1 : ℕ) : ℤ) + 2) = (K : ℤ) + 2 + 1 by push_cast; ring,
    show K + 2 - i' = K + 2 - b by omega, n10_contr_gordon t K a b M cn ha1 hb1] at hA
  set e1 : ℤ := (((K + 1 : ℕ) : ℤ) + 1) * ((M + 1).choose 2 : ℕ) - M * ((K : ℤ) + 2 + 1 - a) -
    (2 * M + 1) * P with he1
  have hgl : n10_gl (t ^ 2) (K + 1) (K + 2 - i) (K + 2 - b) M P = t ^ (-e1) *
      (t ^ M.choose 2 * (∑ j ∈ range (M / 2 + 1), gG (t ^ 2) cn (j : ℤ) *
        n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (M - 2 * j + 1)) (K + 1 - b)) (M - 2 * j)
          (cn + if b ≤ K + 1 then 1 else 0) +
        if M % 2 = 1 ∧ b = K + 2 ∧ cn = 0 ∧ a = K + 2 then 1 else 0)) := by
    rw [hA, ← mul_assoc, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, one_mul]
  rw [show K + 2 - i' = K + 2 - b by omega, hgl, mul_add, mul_add, mul_sum, mul_sum]
  have hch1 := ch2 M
  have hch2 := ch2 (M + 1)
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [show K + 1 - b = K + 1 - min b (K + 1) by omega]
    have e' : ((M - 2 * j : ℕ) : ℤ) = (M : ℤ) - 2 * j := by omega
    have hτ : ((cn + (if b ≤ K + 1 then 1 else 0) : ℕ) : ℤ) + ((K : ℤ) + 2) =
        (cn : ℤ) + ((min b (K + 1) : ℕ) : ℤ) + (K + 3 - b) := by
      by_cases hbb : b ≤ K + 1
      · rw [ite_eq_left hbb, show min b (K + 1) = b by omega]; push_cast; ring
      · rw [ite_eq_right hbb, show min b (K + 1) = K + 1 by omega,
          show (b : ℤ) = K + 2 by omega]
        push_cast; ring
    by_cases hjP : (K + 1) * j ≤ P
    · rw [ite_eq_left hjP]
      have hch3 := ch2 (M - 2 * j + 1)
      have e : ((P - (K + 1) * j : ℕ) : ℤ) = (P : ℤ) - ((K : ℤ) + 1) * j := by
        push_cast [Nat.cast_sub hjP]; ring
      have hS := n10_S_gordon_top t ht K a (min b (K + 1)) (M - 2 * j)
        (cn + if b ≤ K + 1 then 1 else 0) (P - (K + 1) * j) ha1 (by omega) (by
          rw [e, e']; linear_combination hτ + hc)
      rw [hS, show K + 1 - a = K + 1 - i by omega, show K + 1 - min b (K + 1) = K + 1 - i' by omega]
      have hg : gG (t ^ 2) cn (j : ℤ) = qChoose (t ^ 2) (cn + j) j := by
        rw [gG, ite_eq_right (by omega), Int.toNat_natCast]
      rw [hg, ← pow_mul, ← zpow_natCast t (M.choose 2), ← zpow_natCast t (2 * _)]
      have hexp : -e1 + ((M.choose 2 : ℕ) : ℤ) + (((K : ℤ) + 1) * ((M - 2 * j + 1).choose 2 : ℕ) -
          ((M - 2 * j : ℕ) : ℤ) * ((K : ℤ) + 2 - a) -
          (2 * ((M - 2 * j : ℕ) : ℤ) + 1) * ((P - (K + 1) * j : ℕ) : ℤ)) =
          ((2 * ((K + 1) * j ^ 2 + (K + 1 - (i - 1)) * j + 2 * j * (P - (K + 1) * j)) : ℕ) :
            ℤ) := by
        have e'' : ((K + 1 - (i - 1) : ℕ) : ℤ) = (K : ℤ) + 2 - a := by omega
        have h3' : 2 * (((M - 2 * j + 1).choose 2 : ℕ) : ℤ) =
            ((M : ℤ) - 2 * j + 1) * ((M : ℤ) - 2 * j) := by
          rw [hch3]; push_cast [e']; ring
        have h2' : 2 * (((M + 1).choose 2 : ℕ) : ℤ) = ((M : ℤ) + 1) * M := by
          rw [hch2]; push_cast; ring
        have := n10_exp_term (K : ℤ) ((K : ℤ) + 2 - a) M j ((P : ℤ) - ((K : ℤ) + 1) * j)
          (M.choose 2 : ℕ) ((M + 1).choose 2 : ℕ) ((M - 2 * j + 1).choose 2 : ℕ) hch1 h2' h3'
        rw [he1]
        push_cast
        rw [e, e', e'']
        linear_combination this
      have hz : t ^ (-e1) * (t ^ ((M.choose 2 : ℕ) : ℤ) * (qChoose (t ^ 2) (cn + j) j *
          (t ^ (((K : ℤ) + 1) * ((M - 2 * j + 1).choose 2 : ℕ) -
            ((M - 2 * j : ℕ) : ℤ) * ((K : ℤ) + 2 - a) -
            (2 * ((M - 2 * j : ℕ) : ℤ) + 1) * ((P - (K + 1) * j : ℕ) : ℤ)) *
            n10_gl (t ^ 2) K (K + 1 - i) (K + 1 - i') (M - 2 * j) (P - (K + 1) * j)))) =
          t ^ (-e1 + ((M.choose 2 : ℕ) : ℤ) + (((K : ℤ) + 1) * ((M - 2 * j + 1).choose 2 : ℕ) -
            ((M - 2 * j : ℕ) : ℤ) * ((K : ℤ) + 2 - a) -
            (2 * ((M - 2 * j : ℕ) : ℤ) + 1) * ((P - (K + 1) * j : ℕ) : ℤ))) *
            qChoose (t ^ 2) (cn + j) j *
            n10_gl (t ^ 2) K (K + 1 - i) (K + 1 - i') (M - 2 * j) (P - (K + 1) * j) := by
        rw [zpow_add₀ ht, zpow_add₀ ht]; ring
      rw [hz, hexp]
    · rw [ite_eq_right hjP, n10_S_gordon_top_zero t K a (min b (K + 1)) (M - 2 * j) _ ha1
        (by omega) fun P' hP' ↦ ?_, mul_zero, mul_zero, mul_zero]
      rw [e'] at hP'
      have hlt : (P : ℤ) < ((K : ℤ) + 1) * j := by
        have : P < (K + 1) * j := by omega
        exact_mod_cast this
      have h2 : 2 * (P' : ℤ) = 2 * (P : ℤ) - 2 * (((K : ℤ) + 1) * j) := by
        linear_combination hP' - hτ - hc
      have := Int.natCast_nonneg P'
      linarith
  · by_cases hx : M % 2 = 1 ∧ K + 2 ≤ i ∧ K + 2 ≤ i' ∧ cn = 0
    · rw [ite_eq_left (show M % 2 = 1 ∧ b = K + 2 ∧ cn = 0 ∧ a = K + 2 from
          ⟨hx.1, by omega, hx.2.2.2, by omega⟩), ite_eq_left hx, mul_one, ← pow_mul,
        ← zpow_natCast t (M.choose 2), ← zpow_natCast t (2 * _), ← zpow_add₀ ht]
      congr 1
      obtain ⟨x, hxM⟩ : ∃ x : ℕ, M + 1 = 2 * x := ⟨(M + 1) / 2, by omega⟩
      have hMx : (M : ℤ) = 2 * x - 1 := by omega
      have hxx : (M + 1) / 2 = x := by omega
      have haK : (a : ℤ) = K + 2 := by omega
      have hbK : (b : ℤ) = K + 2 := by omega
      have hcn : (cn : ℤ) = 0 := by exact_mod_cast hx.2.2.2
      have hP : (P : ℤ) = ((K : ℤ) + 1) * x := by
        rw [hcn, haK, hbK, hMx] at hc
        linarith
      have h2' : 2 * (((M + 1).choose 2 : ℕ) : ℤ) = ((M : ℤ) + 1) * M := by
        rw [hch2]; push_cast; ring
      rw [hMx] at hch1 h2'
      have := n10_exp_extra (K : ℤ) x P (M.choose 2 : ℕ) ((M + 1).choose 2 : ℕ) hch1 h2' hP
      rw [he1, hxx, haK, hMx]
      push_cast
      linear_combination this
    · rw [ite_eq_right (fun h : M % 2 = 1 ∧ b = K + 2 ∧ cn = 0 ∧ a = K + 2 ↦
          hx ⟨h.1, by omega, by omega, h.2.2.1⟩), ite_eq_right hx, mul_zero, mul_zero]

/-! ## The terms of (W5) with `P` parts -/

lemma n10_sum_range_ite (m N : ℕ) (h : m ≤ N) (G : ℕ → F) :
    ∑ x ∈ range N, (if x < m then G x else 0) = ∑ x ∈ range m, G x := by
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  omega

lemma n10_sum_range_single (x0 N : ℕ) (h : x0 < N) (e : F) :
    ∑ x ∈ range N, (if x = x0 then e else 0) = e := by
  rw [sum_ite_eq' (range N) x0 (fun _ ↦ e), ite_eq_left (mem_range.2 h)]

/-- The sequences for `K = 0`: only `0, …, 0`. -/
lemma n10_gl_level_zero (q : F) (M P : ℕ) : n10_gl q 0 0 0 M P = if P = 0 then 1 else 0 := by
  have key : ∀ (M j : ℕ), n10_lsB (0 + 1) M (fun fs ↦
      if n10_gch 0 0 fs 0 ∧ fs.sum = P then q ^ n10_wsz j fs else 0) =
      if P = 0 then 1 else 0 := by
    intro M
    induction M with
    | zero =>
      intro j
      change (if n10_gch 0 0 [] 0 ∧ ([] : List ℕ).sum = P then q ^ n10_wsz j [] else 0) = _
      by_cases h : P = 0
      · subst h
        rw [ite_eq_left (show n10_gch 0 0 [] 0 ∧ ([] : List ℕ).sum = 0 from
          ⟨Nat.le_refl 0, rfl⟩), ite_eq_left rfl, show n10_wsz j [] = 0 from rfl, pow_zero]
      · rw [ite_eq_right (fun h' : n10_gch 0 0 [] 0 ∧ ([] : List ℕ).sum = P ↦ h h'.2.symm),
          ite_eq_right h]
    | succ M ih =>
      intro j
      rw [n10_lsB_succ, zero_add, range_one, sum_singleton, ← ih (j + 1)]
      refine n10_lsB_congr _ _ fun fs _ _ ↦ ?_
      have e1 : (n10_gch 0 0 (0 :: fs) 0 ∧ (0 :: fs).sum = P) ↔
          (n10_gch 0 0 fs 0 ∧ fs.sum = P) := by
        rw [List.sum_cons, zero_add]
        exact and_congr_left fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_refl 0, h⟩⟩
      have e2 : n10_wsz j (0 :: fs) = n10_wsz (j + 1) fs := by
        change j * 0 + n10_wsz (j + 1) fs = _
        omega
      rw [e2]
      exact if_congr e1 rfl rfl
  exact key M 1

/-- The terms of (W5) for `L = 0`: only `ν = 0`, and only if `i, i′ ≥ K + 1`. -/
theorem n10_T_zero_L (q : F) (K : ℕ) : ∀ (i i' P B : ℕ), 1 ≤ i → 1 ≤ i' → P < B →
    n10_T q K i i' 0 P B = if K + 1 ≤ i ∧ K + 1 ≤ i' ∧ P = 0 then 1 else 0 := by
  induction K with
  | zero =>
    intro i i' P B hi hi' _
    rw [n10_T_zero_level]
    refine if_congr ?_ rfl rfl
    constructor
    · intro h; exact ⟨hi, hi', h⟩
    · intro h; exact h.2.2
  | succ K ih =>
    intro i i' P B hi hi' hB
    rw [n10_T_rec]
    by_cases hc : K + 1 + 1 ≤ i ∧ K + 1 + 1 ≤ i' ∧ P = 0
    · obtain ⟨h1, h2, rfl⟩ := hc
      rw [ite_eq_left (show K + 1 + 1 ≤ i ∧ K + 1 + 1 ≤ i' ∧ 0 = 0 from ⟨h1, h2, rfl⟩),
        sum_eq_single 0]
      · rw [ite_eq_left (by omega), show (0 : ℤ) - 2 * ((0 : ℕ) : ℤ) = 0 by norm_num,
          ih i i' _ B hi hi' (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩,
          n10_gauss, ite_eq_left (by
            rw [show min (K + 1) (i - 1) = K + 1 by omega,
              show min (K + 1) (i' - 1) = K + 1 by omega]
            push_cast; linarith)]
        simp
      · intro x _ hx
        rw [ite_eq_right]
        intro h
        have : 1 ≤ x := by omega
        have := Nat.mul_le_mul_left (K + 1) this
        omega
      · intro h; exact absurd (mem_range.2 hB) h
    · rw [ite_eq_right hc]
      refine sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · rw [n10_gauss_eq_zero _ _ _ ?_, mul_zero, zero_mul]
        have h1 : ((min (K + 1) (i - 1) : ℕ) : ℤ) ≤ K + 1 := by omega
        have h2 : ((min (K + 1) (i' - 1) : ℕ) : ℤ) ≤ K + 1 := by omega
        by_cases hP : P = 0
        · have h3 : ((min (K + 1) (i - 1) : ℕ) : ℤ) + ((min (K + 1) (i' - 1) : ℕ) : ℤ) <
              2 * (K + 1) := by omega
          rw [hP, Nat.cast_zero]; linarith
        · have h3 : (1 : ℤ) ≤ P := by omega
          linarith
      · rfl

/-- **The terms of (W5) with `N₁ + ⋯ + N_K = P`** (`L = M + 1 ≥ 1`) add up to the generating
function of the frequency sequences `f₁, …, f_M` with `P` parts, for all `K ≥ 0` and
`i, i′ ≥ 1`. -/
theorem n10_T_eq_gl (t : F) (ht : t ≠ 0) (K : ℕ) : ∀ (i i' M P B : ℕ), 1 ≤ i → 1 ≤ i' → P < B →
    n10_T (t ^ 2) K i i' ((M : ℤ) + 1) P B = n10_gl (t ^ 2) K (K + 1 - i) (K + 1 - i') M P := by
  induction K with
  | zero =>
    intro i i' M P B hi hi' _
    rw [n10_T_zero_level, show 0 + 1 - i = 0 by omega, show 0 + 1 - i' = 0 by omega,
      n10_gl_level_zero]
  | succ K ih =>
    intro i i' M P B hi hi' hB
    rw [n10_T_rec]
    set c : ℤ := ((K : ℤ) + 1) * ((M : ℤ) + 1 - 2) + ((min (K + 1) (i - 1) : ℕ) : ℤ) +
      ((min (K + 1) (i' - 1) : ℕ) : ℤ) - 2 * (P : ℤ) with hcdef
    have hm1 : ((min (K + 1) (i - 1) : ℕ) : ℤ) ≤ K + 1 := by omega
    have hm2 : ((min (K + 1) (i' - 1) : ℕ) : ℤ) ≤ K + 1 := by omega
    rcases lt_or_ge c 0 with hneg | hpos
    · rw [n10_gl_zero _ _ _ _ _ _ (by
        have e1 : ((K + 1 + 1 - i : ℕ) : ℤ) = (K : ℤ) + 1 - ((min (K + 1) (i - 1) : ℕ) : ℤ) := by
          omega
        have e2 : ((K + 1 + 1 - i' : ℕ) : ℤ) =
            (K : ℤ) + 1 - ((min (K + 1) (i' - 1) : ℕ) : ℤ) := by omega
        rw [e1, e2, Nat.cast_add, Nat.cast_one]; linarith)]
      refine sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · rw [n10_gauss_eq_zero _ _ _ (by linarith), mul_zero, zero_mul]
      · rfl
    · obtain ⟨cn, hcn⟩ : ∃ cn : ℕ, c = cn := ⟨c.toNat, by omega⟩
      have hc : (cn : ℤ) = ((K : ℤ) + 1) * ((M : ℤ) - 1) + ((min (K + 1) (i - 1) : ℕ) : ℤ) +
          ((min (K + 1) (i' - 1) : ℕ) : ℤ) - 2 * (P : ℤ) := by rw [← hcn, hcdef]; ring
      rw [n10_gl_rec t ht K i i' M P cn hi hi' hc, hcn]
      set N := B + M + 2 with hN
      set G : ℕ → F := fun j ↦ if (K + 1) * j ≤ P then
        (t ^ 2) ^ ((K + 1) * j ^ 2 + (K + 1 - (i - 1)) * j + 2 * j * (P - (K + 1) * j)) *
          qChoose (t ^ 2) (cn + j) j *
          n10_gl (t ^ 2) K (K + 1 - i) (K + 1 - i') (M - 2 * j) (P - (K + 1) * j) else 0 with hG
      set ex : F := if M % 2 = 1 ∧ K + 2 ≤ i ∧ K + 2 ≤ i' ∧ cn = 0 then
          (t ^ 2) ^ ((K + 1) * ((M + 1) / 2) ^ 2) else 0 with hex
      have hmul : ∀ x : ℕ, 2 * ((K + 1) * x) = (K + 1) * (2 * x) := fun x ↦ by ring
      rw [← n10_sum_range_ite (M / 2 + 1) N (by omega) G,
        ← n10_sum_range_single ((M + 1) / 2) N (by omega) ex, ← sum_add_distrib]
      rw [← sum_subset (show range B ⊆ range N from range_subset_range.2 (by omega))
        (fun x _ hx ↦ by
          rw [mem_range] at hx
          have h1 : ¬((K + 1) * x ≤ P) := by
            intro h
            have : x ≤ (K + 1) * x := Nat.le_mul_of_pos_left x (Nat.succ_pos K)
            omega
          have h2 : x ≠ (M + 1) / 2 ∨ ex = 0 := by
            by_cases hx0 : x = (M + 1) / 2
            · right
              rw [hex, ite_eq_right]
              rintro ⟨h3, h4, h5, h6⟩
              apply h1
              have e3 : (min (K + 1) (i - 1) : ℕ) = K + 1 := by omega
              have e4 : (min (K + 1) (i' - 1) : ℕ) = K + 1 := by omega
              have hM : (M : ℤ) = 2 * x - 1 := by omega
              rw [e3, e4, h6, hM] at hc
              have : (P : ℤ) = ((K : ℤ) + 1) * x := by push_cast at hc; linarith
              have : P = (K + 1) * x := by exact_mod_cast this
              omega
            · left; exact hx0
          rw [hG]
          simp only []
          rw [ite_eq_right h1]
          rcases h2 with h2 | h2
          · rw [ite_eq_right h2]; simp
          · rw [h2]; simp)]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [mem_range] at hx
      by_cases hxP : (K + 1) * x ≤ P
      · rw [ite_eq_left hxP, n10_gauss_nat]
        have hPx : P - (K + 1) * x < B := by omega
        rcases Nat.lt_or_ge x (M / 2 + 1) with hx1 | hx1
        · -- the terms of the recursion
          have hz : (if x = (M + 1) / 2 then ex else 0) = 0 := by
            by_cases hx0 : x = (M + 1) / 2
            · rw [ite_eq_left hx0, hex, ite_eq_right]
              rintro ⟨h3, -⟩
              omega
            · rw [ite_eq_right hx0]
          rw [ite_eq_left hx1, hz, add_zero, hG]
          simp only []
          rw [ite_eq_left hxP,
            show (M : ℤ) + 1 - 2 * (x : ℤ) = ((M - 2 * x : ℕ) : ℤ) + 1 by omega,
            ih i i' (M - 2 * x) _ B hi hi' hPx]
        · rw [ite_eq_right (by omega), zero_add]
          have h2x : (K + 1) * (M + 1) ≤ (K + 1) * (2 * x) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2x' : ((K : ℤ) + 1) * ((M : ℤ) + 1) ≤ 2 * (((K + 1) * x : ℕ) : ℤ) := by
            have := hmul x
            have h : (((K + 1) * (M + 1) : ℕ) : ℤ) ≤ ((2 * ((K + 1) * x) : ℕ) : ℤ) := by
              exact_mod_cast (by omega : (K + 1) * (M + 1) ≤ 2 * ((K + 1) * x))
            push_cast at h ⊢
            linarith
          have hxP' : (((K + 1) * x : ℕ) : ℤ) ≤ P := by exact_mod_cast hxP
          -- `c ≥ 0` forces `2x = M + 1`, `P = (K + 1)x`, `i, i′ ≥ K + 2` and `c = 0`
          have hcn0 : cn = 0 := by
            have : (cn : ℤ) ≤ 0 := by rw [hc]; linarith
            omega
          have e3 : (min (K + 1) (i - 1) : ℕ) = K + 1 := by
            have : (cn : ℤ) ≥ 0 := by omega
            rw [hc] at this
            have : ((min (K + 1) (i - 1) : ℕ) : ℤ) ≥ K + 1 := by linarith
            omega
          have e4 : (min (K + 1) (i' - 1) : ℕ) = K + 1 := by
            have : (cn : ℤ) ≥ 0 := by omega
            rw [hc] at this
            have : ((min (K + 1) (i' - 1) : ℕ) : ℤ) ≥ K + 1 := by linarith
            omega
          have hPe : P = (K + 1) * x := by
            have : (P : ℤ) ≤ (((K + 1) * x : ℕ) : ℤ) := by
              have h0 : (cn : ℤ) = 0 := by exact_mod_cast hcn0
              rw [hc, e3, e4] at h0
              push_cast at h0 ⊢
              have : ((K : ℤ) + 1) * ((M : ℤ) + 1) = 2 * P := by linarith
              push_cast at h2x'
              linarith
            omega
          have hMx : M + 1 = 2 * x := by
            have h0 : (cn : ℤ) = 0 := by exact_mod_cast hcn0
            rw [hc, e3, e4, hPe] at h0
            push_cast at h0
            have h5 : ((K : ℤ) + 1) * ((M : ℤ) + 1 - 2 * x) = 0 := by linarith
            rcases mul_eq_zero.1 h5 with h6 | h6
            · omega
            · omega
          rw [ite_eq_left (by omega), hex,
            ite_eq_left (show M % 2 = 1 ∧ K + 2 ≤ i ∧ K + 2 ≤ i' ∧ cn = 0 from
              ⟨by omega, by omega, by omega, hcn0⟩),
            show (M : ℤ) + 1 - 2 * (x : ℤ) = 0 by omega, n10_T_zero_L _ K i i' _ B hi hi' hPx,
            ite_eq_left ⟨by omega, by omega, by omega⟩, hcn0, zero_add, qChoose_self,
            show (M + 1) / 2 = x by omega, show K + 1 - (i - 1) = 0 by omega,
            show P - (K + 1) * x = 0 by omega]
          simp
      · rw [ite_eq_right hxP, hG]
        simp only []
        rw [ite_eq_right hxP]
        have h2 : x ≠ (M + 1) / 2 ∨ ex = 0 := by
          by_cases hx0 : x = (M + 1) / 2
          · right
            rw [hex, ite_eq_right]
            rintro ⟨h3, h4, h5, h6⟩
            apply hxP
            have e3 : (min (K + 1) (i - 1) : ℕ) = K + 1 := by omega
            have e4 : (min (K + 1) (i' - 1) : ℕ) = K + 1 := by omega
            have hM : (M : ℤ) = 2 * x - 1 := by omega
            rw [e3, e4, h6, hM] at hc
            have : (P : ℤ) = ((K : ℤ) + 1) * x := by push_cast at hc; linarith
            have : P = (K + 1) * x := by exact_mod_cast this
            omega
          · left; exact hx0
        rcases h2 with h2 | h2
        · rw [ite_eq_right h2]; simp
        · rw [h2]; simp

/-! ## The partitions as tuples of frequencies -/

lemma n10_lsB_eq_sum (B : ℕ) : ∀ (M : ℕ) (Φ : List ℕ → F),
    n10_lsB B M Φ = ∑ f ∈ Fintype.piFinset (fun _ : Fin M ↦ range B), Φ (List.ofFn f)
  | 0, Φ => by
    rw [Fintype.piFinset_of_isEmpty, sum_unique_nonempty _ _ univ_nonempty, List.ofFn_zero]
    rfl
  | M + 1, Φ => by
    have e : ∑ f ∈ Fintype.piFinset (fun _ : Fin (M + 1) ↦ range B), Φ (List.ofFn f) =
        ∑ p ∈ range B ×ˢ Fintype.piFinset (fun _ : Fin M ↦ range B),
          Φ (p.1 :: List.ofFn p.2) := by
      refine sum_nbij' (fun f ↦ (f 0, Fin.tail f)) (fun p ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
      · intro f hf
        simp only [Fintype.mem_piFinset, mem_product] at hf ⊢
        exact ⟨hf 0, fun j ↦ hf j.succ⟩
      · intro p hp
        simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
        intro j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simpa using hp.1
        · simpa using hp.2 j
      · intro f _; exact Fin.cons_self_tail f
      · intro p _; simp
      · intro f _
        rw [List.ofFn_succ]; rfl
    rw [e, sum_product, n10_lsB_succ]
    exact sum_congr rfl fun r _ ↦ n10_lsB_eq_sum B M (fun rs ↦ Φ (r :: rs))

lemma n10_gch_ofFn (K : ℕ) : ∀ (M a a' : ℕ) (f : Fin M → ℕ),
    n10_gch K a (List.ofFn f) a' ↔ (M = 0 → a + a' ≤ K) ∧
      (∀ j : Fin M, (j : ℕ) = 0 → a + f j ≤ K) ∧ (∀ j : Fin M, (j : ℕ) + 1 = M → f j + a' ≤ K) ∧
      ∀ j j' : Fin M, (j : ℕ) + 1 = j' → f j + f j' ≤ K
  | 0, a, a', f => by
    rw [List.ofFn_zero]
    change a + a' ≤ K ↔ _
    constructor
    · intro h; exact ⟨fun _ ↦ h, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    · intro h; exact h.1 rfl
  | M + 1, a, a', f => by
    rw [List.ofFn_succ]
    change (a + f 0 ≤ K ∧ n10_gch K (f 0) (List.ofFn fun i ↦ f i.succ) a') ↔ _
    rw [n10_gch_ofFn K M (f 0) a' (fun i ↦ f i.succ)]
    simp only [Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨fun h ↦ absurd h (Nat.succ_ne_zero M),
        ⟨fun _ ↦ h0, fun i hi ↦ absurd hi (Nat.succ_ne_zero _)⟩,
        ⟨fun h ↦ h1 (by omega), fun i hi ↦ h3 i (by omega)⟩,
        ⟨fun h ↦ absurd h (by omega), fun i hi ↦ h2 i (by omega)⟩,
        fun i ↦ ⟨fun h ↦ absurd h (by omega), fun i' hi ↦ h4 i i' (by omega)⟩⟩
    · rintro ⟨-, ⟨h0, -⟩, ⟨h1, h3⟩, ⟨-, h2⟩, h4⟩
      exact ⟨h0 trivial, fun h ↦ h1 (by omega), fun i hi ↦ h2 i (by omega),
        fun i hi ↦ h3 i (by omega), fun i i' hi ↦ (h4 i).2 i' (by omega)⟩

lemma n10_wsz_ofFn : ∀ (M j : ℕ) (f : Fin M → ℕ),
    n10_wsz j (List.ofFn f) = ∑ r : Fin M, (j + r) * f r
  | 0, j, f => by
    rw [List.ofFn_zero, univ_eq_empty, sum_empty]
    rfl
  | M + 1, j, f => by
    rw [List.ofFn_succ]
    change j * f 0 + n10_wsz (j + 1) (List.ofFn fun i ↦ f i.succ) = _
    rw [n10_wsz_ofFn M (j + 1) (fun i ↦ f i.succ), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, add_zero]
    congr 1
    exact sum_congr rfl fun r _ ↦ by ring

/-- The generating function of the partitions is that of the frequency sequences. -/
theorem n10_gordon_eq_gl (q : F) (K i i' M P : ℕ) (hi : 1 ≤ i ∧ i ≤ K + 1)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1) (hM : M = 0 → K + 2 ≤ i + i') :
    n10_gordon q K i i' M P = n10_gl q K (K + 1 - i) (K + 1 - i') M P := by
  rw [n10_gl, n10_lsB_eq_sum, n10_gordon, ← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun f _ ↦ ?_
  · ext f
    rw [Finset.mem_filter, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Fintype.mem_piFinset, n10_gch_ofFn, List.sum_ofFn]
    constructor
    · rintro ⟨hP, h1, h2, h3⟩
      refine ⟨fun j ↦ mem_range.2 ?_, ⟨fun h ↦ by have := hM h; omega,
        fun j hj ↦ by have := h1 j hj; omega, fun j hj ↦ by have := h2 j hj; omega, h3⟩, hP⟩
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · have := h1 j hj; omega
      · have := h3 ⟨(j : ℕ) - 1, by omega⟩ j (by simp only []; omega)
        omega
    · rintro ⟨-, ⟨-, h1, h2, h3⟩, hP⟩
      exact ⟨hP, fun j hj ↦ by have := h1 j hj; omega, fun j hj ↦ by have := h2 j hj; omega, h3⟩
  · rw [n10_wsz_ofFn]
    congr 1
    exact sum_congr rfl fun r _ ↦ by ring

/-! ## Lemma P367 -/

/-- Lemma P367 at `q = t²`, `t ≠ 0`, in a field. -/
theorem n10_T_eq_gordon_sq (t : F) (ht : t ≠ 0) (K i i' M P B : ℕ) (hi : 1 ≤ i ∧ i ≤ K + 1)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1) (hM : M = 0 → K + 2 ≤ i + i') (hB : P < B) :
    n10_T (t ^ 2) K i i' ((M : ℤ) + 1) P B = n10_gordon (t ^ 2) K i i' M P := by
  rw [n10_T_eq_gl t ht K i i' M P B hi.1 hi'.1 hB, n10_gordon_eq_gl _ K i i' M P hi hi' hM]

open Polynomial in
/-- Lemma P367 as an identity of polynomials in `q` with integer coefficients. -/
theorem n10_T_eq_gordon_X (K i i' M P B : ℕ) (hi : 1 ≤ i ∧ i ≤ K + 1)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1) (hM : M = 0 → K + 2 ≤ i + i') (hB : P < B) :
    n10_T (X : ℤ[X]) K i i' ((M : ℤ) + 1) P B = n10_gordon (X : ℤ[X]) K i i' M P := by
  have hinj : Function.Injective ((algebraMap ℤ[X] (FractionRing ℤ[X])).comp
      (expand ℤ 2 : ℤ[X] →ₐ[ℤ] ℤ[X]).toRingHom) :=
    (IsFractionRing.injective ℤ[X] (FractionRing ℤ[X])).comp (expand_injective two_pos)
  apply hinj
  have hX : ((algebraMap ℤ[X] (FractionRing ℤ[X])).comp
      (expand ℤ 2 : ℤ[X] →ₐ[ℤ] ℤ[X]).toRingHom) X =
      (algebraMap ℤ[X] (FractionRing ℤ[X]) X) ^ 2 := by
    simp
  rw [n10_map_T, n10_map_gordon, hX]
  refine n10_T_eq_gordon_sq _ ?_ K i i' M P B hi hi' hM hB
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℤ[X] (FractionRing ℤ[X]))]
  exact X_ne_zero

/-- **Lemma P367** (v271): the terms of Warnaar's fermionic sum (W5) for `G_{K,i,i′;L}` with
`N₁ + ⋯ + N_K = P` add up to the generating function of the partitions `Σ_{j<L} j·f_j`
(`f₁ ≤ i − 1`, `f_{L−1} ≤ i′ − 1`, `f_j + f_{j+1} ≤ K`) with exactly `P` parts.

Scope: every commutative ring `R` and `q ∈ R` (for `R = ℤ[q]` the identity of generating
functions); all `K ≥ 0`, `1 ≤ i, i′ ≤ K + 1`, `L = M + 1 ≥ 2`, and also `L = 1` if
`i + i′ ≥ K + 2` (then both sides are `1` for `P = 0`). The term of `ν` is `n10_w5Term` with
`ν_{r+1} = v r` (a term with some `m_j < 0` is `0`), `N₁ + ⋯ + N_K` is `n10_parts`, and the sum
is over the `ν` with all `ν_j < B`, for any `B > P` (these are all `ν` with
`N₁ + ⋯ + N_K = P`). The partitions are the tuples of frequencies `f₁, …, f_M ≥ 0` with sum `P`
(`n10_gordon`, `n10_isGordon`). The text takes the statement from Warnaar's proof of his
Theorem 5 (and from (3.1) of Berkovich and Paule); here it is proved without that input, by the
contraction of v146 (Lemma P122) applied to the paths of the frequency sequences
(`n10_T_rec`, `n10_gl_rec`).

[formalises: v271 Lemma P367] -/
theorem n10_lemmaP367 {R : Type*} [CommRing R] (q : R) (K i i' M P B : ℕ)
    (hi : 1 ≤ i ∧ i ≤ K + 1) (hi' : 1 ≤ i' ∧ i' ≤ K + 1) (hM : M = 0 → K + 2 ≤ i + i')
    (hB : P < B) :
    ∑ v ∈ Fintype.piFinset (fun _ : Fin K ↦ range B),
      (if n10_parts K (extDn v) = P then n10_w5Term q K i i' ((M : ℤ) + 1) (extDn v) else 0) =
      n10_gordon q K i i' M P := by
  have h := congrArg (Polynomial.aeval q : Polynomial ℤ →ₐ[ℤ] R)
    (n10_T_eq_gordon_X K i i' M P B hi hi' hM hB)
  rw [n10_map_T (Polynomial.aeval q : Polynomial ℤ →ₐ[ℤ] R),
    n10_map_gordon (Polynomial.aeval q : Polynomial ℤ →ₐ[ℤ] R), Polynomial.aeval_X] at h
  rw [← h]
  exact n10_sum_piFinset_tupS B K
    (fun v ↦ if n10_parts K v = P then n10_w5Term q K i i' ((M : ℤ) + 1) v else 0)

end MockTheta.N10
