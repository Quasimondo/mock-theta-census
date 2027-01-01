module

public import MockTheta.N10Gordon
public import MockTheta.M29
import Mathlib.Tactic

/-!
# The fermionic sum (W5) of Warnaar, graded by `N₁ + ⋯ + N_K` (for v271)

For `K ≥ 0`, `i, i′ ≥ 1` and an integer `L`, the term of `ν = (ν₁, …, ν_K)` in Warnaar's sum

  `(W5)  Σ_ν q^{N₁²+⋯+N_K²+N_i+⋯+N_K}·Π_{j=1}^{K} [ν_j + m_j; ν_j]`,
  `N_j = ν_j + ⋯ + ν_K`,
  `m_j = j(L − 2) + min(j, i − 1) + min(j, i′ − 1) − 2(N₁ + ⋯ + N_j)`

is `n10_w5Term q K i i' L v` with `v r = ν_{r+1}` (indices from `0`); a term with some `m_j < 0`
is `0` (`n10_gauss`). `n10_T q K i i' L P B` is the sum of the terms with `N₁ + ⋯ + N_K = P` over
the tuples with all `ν_j < B` (every `B > P` gives all of them).

`n10_T_rec`: summing over `ν_K` first, the terms of `K + 1` with `P` parts are
`q^{(K+1)x²+(K+2−i)x+2x(P−(K+1)x)}·[x + c; x]` times the terms of `K` for `L − 2x` with
`P − (K + 1)x` parts, `x = ν_{K+1}` and `c = m_{K+1}`.
-/

@[expose] public section

open Finset

namespace MockTheta.N10

open MockTheta.V152

variable {F : Type*} [CommRing F]

/-! ## Iterated sums, for a general field -/

lemma n10_tupS_congr (B i : ℕ) {f f' : (ℕ → ℕ) → F} (h : ∀ e, f e = f' e) :
    tupS B i f = tupS B i f' := by
  rw [show f = f' from funext h]

lemma n10_tupS_zero (B i : ℕ) : tupS B i (fun _ ↦ (0 : F)) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tupS, ih]

lemma n10_tupS_mul_left (B i : ℕ) (c : F) (f : (ℕ → ℕ) → F) :
    tupS B i (fun e ↦ c * f e) = c * tupS B i f := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => simp only [tupS, ih, mul_sum]

lemma n10_tupS_sum {ι : Type*} (s : Finset ι) (B i : ℕ) (f : ι → (ℕ → ℕ) → F) :
    tupS B i (fun e ↦ ∑ j ∈ s, f j e) = ∑ j ∈ s, tupS B i (f j) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [tupS]
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ ih _

/-- A sum over the tuples in a box is an iterated sum. -/
lemma n10_sum_piFinset_tupS (B n : ℕ) (f : (ℕ → ℕ) → F) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin n ↦ range B), f (extDn d) = tupS B n f := by
  induction n generalizing f with
  | zero =>
    rw [tupS, Fintype.piFinset_of_isEmpty, sum_unique_nonempty _ _ univ_nonempty]
    congr 1
  | succ n ih =>
    have e : ∑ d ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ range B), f (extDn d) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin n ↦ range B) ×ˢ range B,
          f (Function.update (extDn p.1) n p.2) := by
      refine (sum_nbij' (fun d ↦ (Fin.init d, d (Fin.last n))) (fun p ↦ Fin.snoc p.1 p.2)
        ?_ ?_ ?_ ?_ ?_)
      · intro d hd
        simp only [Fintype.mem_piFinset, mem_product] at hd ⊢
        exact ⟨fun i ↦ hd _, hd _⟩
      · intro p hp
        simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hp.2
        · simpa using hp.1 j
      · intro d _; simp
      · intro p _; simp
      · intro d _
        rw [← extDn_snoc]; simp
    rw [e, sum_product, sum_comm]
    simp only [tupS]
    exact sum_congr rfl fun x _ ↦ ih (fun e ↦ f (Function.update e n x))

/-! ## The terms of (W5) -/

/-- `[top; a]_q` for an integer `top`: `0` unless `0 ≤ a ≤ top`. -/
noncomputable def n10_gauss (q : F) (top : ℤ) (a : ℕ) : F :=
  if 0 ≤ top then qChoose q top.toNat a else 0

lemma n10_gauss_eq_zero (q : F) (top : ℤ) (a : ℕ) (h : top < a) : n10_gauss q top a = 0 := by
  rw [n10_gauss]
  split_ifs with h0
  · exact qChoose_eq_zero_of_lt (by omega)
  · rfl

lemma n10_gauss_nat (q : F) (c a : ℕ) : n10_gauss q ((a : ℤ) + c) a = qChoose q (c + a) a := by
  rw [n10_gauss, ite_eq_left (by positivity), show ((a : ℤ) + c).toNat = c + a by omega]

/-- `N_{j+1} = ν_{j+1} + ⋯ + ν_K`, for `v r = ν_{r+1}`. -/
def n10_NN (K : ℕ) (v : ℕ → ℕ) (j : ℕ) : ℕ := ∑ r ∈ Ico j K, v r

/-- `N₁ + ⋯ + N_K`. -/
def n10_parts (K : ℕ) (v : ℕ → ℕ) : ℕ := ∑ j ∈ range K, n10_NN K v j

/-- `m_{j+1} = (j + 1)(L − 2) + min(j + 1, i − 1) + min(j + 1, i′ − 1) − 2(N₁ + ⋯ + N_{j+1})`. -/
def n10_m (K i i' : ℕ) (L : ℤ) (v : ℕ → ℕ) (j : ℕ) : ℤ :=
  ((j : ℤ) + 1) * (L - 2) + ((min (j + 1) (i - 1) : ℕ) : ℤ) + ((min (j + 1) (i' - 1) : ℕ) : ℤ) -
    2 * ∑ r ∈ range (j + 1), (n10_NN K v r : ℤ)

/-- The term of `ν` in (W5): `q^{N₁²+⋯+N_K²+N_i+⋯+N_K}·Π_j [ν_j + m_j; ν_j]`. -/
noncomputable def n10_w5Term (q : F) (K i i' : ℕ) (L : ℤ) (v : ℕ → ℕ) : F :=
  q ^ (∑ j ∈ range K, n10_NN K v j ^ 2 + ∑ j ∈ Ico (i - 1) K, n10_NN K v j) *
    ∏ j ∈ range K, n10_gauss q ((v j : ℤ) + n10_m K i i' L v j) (v j)

/-- The terms of (W5) with `N₁ + ⋯ + N_K = P`, summed over the tuples with all `ν_j < B`. -/
noncomputable def n10_T (q : F) (K i i' : ℕ) (L : ℤ) (P B : ℕ) : F :=
  tupS B K (fun v ↦ if n10_parts K v = P then n10_w5Term q K i i' L v else 0)

lemma n10_NN_top (K : ℕ) (v : ℕ → ℕ) : n10_NN K v K = 0 := by simp [n10_NN]

lemma n10_NN_update (K : ℕ) (v : ℕ → ℕ) (x j : ℕ) (hj : j ≤ K) :
    n10_NN (K + 1) (Function.update v K x) j = n10_NN K v j + x := by
  rw [n10_NN, sum_Ico_succ_top hj, Function.update_self, n10_NN]
  congr 1
  refine sum_congr rfl fun r hr ↦ Function.update_of_ne ?_ _ _
  rw [mem_Ico] at hr; omega

lemma n10_parts_update (K : ℕ) (v : ℕ → ℕ) (x : ℕ) :
    n10_parts (K + 1) (Function.update v K x) = n10_parts K v + (K + 1) * x := by
  rw [n10_parts, sum_congr rfl fun j hj ↦ n10_NN_update K v x j (by
    rw [mem_range] at hj; omega), sum_add_distrib, sum_range_succ, n10_NN_top, sum_const,
    card_range, n10_parts, smul_eq_mul]
  ring

lemma n10_m_update (K i i' : ℕ) (L : ℤ) (v : ℕ → ℕ) (x j : ℕ) (hj : j < K) :
    n10_m (K + 1) i i' L (Function.update v K x) j = n10_m K i i' (L - 2 * x) v j := by
  rw [n10_m, n10_m, sum_congr rfl fun r hr ↦ by
    rw [n10_NN_update K v x r (by rw [mem_range] at hr; omega)]]
  push_cast
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

lemma n10_m_top (K i i' : ℕ) (L : ℤ) (v : ℕ → ℕ) :
    n10_m (K + 1) i i' L v K = ((K : ℤ) + 1) * (L - 2) + ((min (K + 1) (i - 1) : ℕ) : ℤ) +
      ((min (K + 1) (i' - 1) : ℕ) : ℤ) - 2 * (n10_parts (K + 1) v : ℤ) := by
  rw [n10_m, n10_parts]; push_cast; rfl

lemma n10_exp_update (K i : ℕ) (v : ℕ → ℕ) (x : ℕ) :
    ∑ j ∈ range (K + 1), n10_NN (K + 1) (Function.update v K x) j ^ 2 +
        ∑ j ∈ Ico (i - 1) (K + 1), n10_NN (K + 1) (Function.update v K x) j =
      ((K + 1) * x ^ 2 + (K + 1 - (i - 1)) * x + 2 * x * n10_parts K v) +
        (∑ j ∈ range K, n10_NN K v j ^ 2 + ∑ j ∈ Ico (i - 1) K, n10_NN K v j) := by
  rw [sum_congr rfl fun j hj ↦ by
      rw [n10_NN_update K v x j (by rw [mem_range] at hj; omega)],
    sum_congr (s₁ := Ico (i - 1) (K + 1)) rfl fun j hj ↦
      n10_NN_update K v x j (by rw [mem_Ico] at hj; omega)]
  have h1 : ∑ j ∈ range (K + 1), (n10_NN K v j + x) ^ 2 =
      ∑ j ∈ range K, n10_NN K v j ^ 2 + 2 * x * n10_parts K v + (K + 1) * x ^ 2 := by
    rw [sum_range_succ, n10_NN_top, n10_parts]
    simp only [add_sq, sum_add_distrib, sum_const, card_range, smul_eq_mul, ← sum_mul,
      ← mul_sum]
    ring
  have h2 : ∑ j ∈ Ico (i - 1) (K + 1), (n10_NN K v j + x) =
      ∑ j ∈ Ico (i - 1) K, n10_NN K v j + (K + 1 - (i - 1)) * x := by
    rw [sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1
    by_cases hi : i - 1 ≤ K
    · rw [sum_Ico_succ_top hi, n10_NN_top, add_zero]
    · rw [Ico_eq_empty_of_le (by omega), Ico_eq_empty_of_le (by omega)]
  rw [h1, h2]
  ring

/-- The term of `(ν₁, …, ν_K, x)` for `K + 1` is a factor times the term of `(ν₁, …, ν_K)` for
`K` and `L − 2x`. -/
lemma n10_w5Term_update (q : F) (K i i' : ℕ) (L : ℤ) (v : ℕ → ℕ) (x : ℕ) :
    n10_w5Term q (K + 1) i i' L (Function.update v K x) =
      q ^ ((K + 1) * x ^ 2 + (K + 1 - (i - 1)) * x + 2 * x * n10_parts K v) *
        n10_gauss q ((x : ℤ) + (((K : ℤ) + 1) * (L - 2) + ((min (K + 1) (i - 1) : ℕ) : ℤ) +
          ((min (K + 1) (i' - 1) : ℕ) : ℤ) - 2 * ((n10_parts K v + (K + 1) * x : ℕ) : ℤ))) x *
        n10_w5Term q K i i' (L - 2 * x) v := by
  rw [n10_w5Term, n10_w5Term, n10_exp_update, pow_add, prod_range_succ, Function.update_self,
    n10_m_top, n10_parts_update,
    prod_congr rfl fun j hj ↦ by
      rw [n10_m_update K i i' L v x j (mem_range.1 hj),
        Function.update_of_ne (by rw [mem_range] at hj; omega)]]
  ring

/-- **The terms of (W5) by `ν_K`.** -/
theorem n10_T_rec (q : F) (K i i' : ℕ) (L : ℤ) (P B : ℕ) :
    n10_T q (K + 1) i i' L P B = ∑ x ∈ range B, if (K + 1) * x ≤ P then
      q ^ ((K + 1) * x ^ 2 + (K + 1 - (i - 1)) * x + 2 * x * (P - (K + 1) * x)) *
        n10_gauss q ((x : ℤ) + (((K : ℤ) + 1) * (L - 2) + ((min (K + 1) (i - 1) : ℕ) : ℤ) +
          ((min (K + 1) (i' - 1) : ℕ) : ℤ) - 2 * (P : ℤ))) x *
        n10_T q K i i' (L - 2 * x) (P - (K + 1) * x) B else 0 := by
  rw [n10_T, tupS]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [n10_T, ← n10_tupS_mul_left]
    refine n10_tupS_congr B K fun v ↦ ?_
    rw [n10_parts_update, n10_w5Term_update]
    by_cases hP : n10_parts K v = P - (K + 1) * x
    · rw [ite_eq_left (by omega), ite_eq_left hP, hP,
        show P - (K + 1) * x + (K + 1) * x = P by omega]
    · rw [ite_eq_right (by omega), ite_eq_right hP, mul_zero]
  · refine (n10_tupS_congr B K fun v ↦ ?_).trans (n10_tupS_zero B K)
    rw [n10_parts_update, ite_eq_right (by omega)]

lemma n10_T_zero_level (q : F) (i i' : ℕ) (L : ℤ) (P B : ℕ) :
    n10_T q 0 i i' L P B = if P = 0 then 1 else 0 := by
  simp only [n10_T, tupS, n10_parts, n10_w5Term, range_zero, sum_empty, prod_empty, mul_one]
  by_cases h : P = 0
  · subst h; simp
  · have h' : ¬(0 = P) := fun h' ↦ h h'.symm
    simp [h, h']

/-! ## The partitions -/

/-- The frequencies `f₁, …, f_M` (`f j` for `f_{j+1}`) of a partition `Σ j·f_j` satisfy
`f₁ ≤ i − 1`, `f_M ≤ i′ − 1` and `f_j + f_{j+1} ≤ K`. -/
def n10_isGordon (K i i' M : ℕ) (f : Fin M → ℕ) : Prop :=
  (∀ j : Fin M, (j : ℕ) = 0 → f j ≤ i - 1) ∧ (∀ j : Fin M, (j : ℕ) + 1 = M → f j ≤ i' - 1) ∧
    ∀ j j' : Fin M, (j : ℕ) + 1 = j' → f j + f j' ≤ K

instance n10_decGordon (K i i' M : ℕ) : DecidablePred (n10_isGordon K i i' M) := fun f ↦ by
  unfold n10_isGordon; infer_instance

/-- The generating function, by the size `Σ j·f_j`, of the partitions with parts `≤ M`, exactly
`P` parts (`f₁ + ⋯ + f_M = P`), `f₁ ≤ i − 1`, `f_M ≤ i′ − 1` and `f_j + f_{j+1} ≤ K`: the
partitions of `G_{K,i,i′;M+1}` with `P` parts. -/
def n10_gordon (q : F) (K i i' M P : ℕ) : F :=
  ∑ f ∈ Finset.Nat.antidiagonalTuple M P,
    if n10_isGordon K i i' M f then q ^ ∑ j : Fin M, ((j : ℕ) + 1) * f j else 0

/-! ## Ring homomorphisms -/

section map

variable {S : Type*} [CommRing S] {G : Type*} [FunLike G F S] [RingHomClass G F S]

lemma n10_map_gauss (g : G) (q : F) (top : ℤ) (a : ℕ) :
    g (n10_gauss q top a) = n10_gauss (g q) top a := by
  rw [n10_gauss, n10_gauss]
  split_ifs
  · exact map_qChoose g
  · exact map_zero g

lemma n10_map_w5Term (g : G) (q : F) (K i i' : ℕ) (L : ℤ) (v : ℕ → ℕ) :
    g (n10_w5Term q K i i' L v) = n10_w5Term (g q) K i i' L v := by
  rw [n10_w5Term, n10_w5Term, map_mul, map_pow, map_prod]
  simp only [n10_map_gauss]

lemma n10_map_tupS (g : G) (B i : ℕ) (f : (ℕ → ℕ) → F) :
    g (tupS B i f) = tupS B i (fun e ↦ g (f e)) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => simp only [tupS, map_sum, ih]

lemma n10_map_T (g : G) (q : F) (K i i' : ℕ) (L : ℤ) (P B : ℕ) :
    g (n10_T q K i i' L P B) = n10_T (g q) K i i' L P B := by
  rw [n10_T, n10_T, n10_map_tupS]
  refine n10_tupS_congr B K fun v ↦ ?_
  split_ifs
  · exact n10_map_w5Term g q K i i' L v
  · exact map_zero g

lemma n10_map_gordon (g : G) (q : F) (K i i' M P : ℕ) :
    g (n10_gordon q K i i' M P) = n10_gordon (g q) K i i' M P := by
  rw [n10_gordon, n10_gordon, map_sum]
  refine sum_congr rfl fun f _ ↦ ?_
  split_ifs
  · exact map_pow g q _
  · exact map_zero g

end map

end MockTheta.N10
