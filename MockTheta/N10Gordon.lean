module

public import MockTheta.N10Paths
import Mathlib.Tactic

/-!
# Gordon-type frequency sequences and paths in a strip (for v271 Lemma P367)

A frequency sequence `f₁, …, f_M` with `f_j + f_{j+1} ≤ K`, extended by the boundary values
`f₀ = φ` and `f_{M+1} = φ′` (`n10_gch K φ fs φ′`), is the path with the blocks
`r_j = K + 1 − f_j − f_{j+1}` (`n10_bl`): the heights of the valleys are `f + 1` and those of the
peaks `K + 2 − f`, so the path stays in the strip `[1, K + 2]`. With the first step removed
(`n10_predHead`) these are the paths of `n10_S` from `a = K + 1 − φ`.

* `n10_core`: the bijection between the block lists of the paths and the frequency sequences, in
  summed form (sums over bounded lists, `n10_lsB`);
* `n10_S_gordon`, `n10_S_gordon_zero`: the path sum `n10_S` is a power of `t` times the generating
  function `n10_gl` of the frequency sequences with a given number of parts, by size.
-/

@[expose] public section

open Finset

namespace MockTheta.N10

open MockTheta.Paths

variable {F : Type*} [Field F]

/-! ## Sums over bounded lists -/

/-- The sum of `f` over the lists of `R` natural numbers `< B`. -/
def n10_lsB (B : ℕ) : ℕ → (List ℕ → F) → F
  | 0, f => f []
  | R + 1, f => ∑ r ∈ range B, n10_lsB B R (fun rs ↦ f (r :: rs))

lemma n10_lsB_succ (B R : ℕ) (f : List ℕ → F) :
    n10_lsB B (R + 1) f = ∑ r ∈ range B, n10_lsB B R (fun rs ↦ f (r :: rs)) := rfl

lemma n10_lsB_congr (B R : ℕ) {f f' : List ℕ → F}
    (h : ∀ rs : List ℕ, rs.length = R → (∀ x ∈ rs, x < B) → f rs = f' rs) :
    n10_lsB B R f = n10_lsB B R f' := by
  induction R generalizing f f' with
  | zero => exact h [] rfl (by simp)
  | succ R ih =>
    simp only [n10_lsB]
    refine sum_congr rfl fun r hr ↦ ih fun rs h1 h2 ↦ h _ (by simp [h1]) ?_
    rw [mem_range] at hr
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hr
    · exact h2 x hx

lemma n10_lsB_zero (B R : ℕ) : n10_lsB B R (fun _ ↦ (0 : F)) = 0 := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [n10_lsB, ih, sum_const_zero]

lemma n10_lsB_mul_left (B R : ℕ) (c : F) (f : List ℕ → F) :
    n10_lsB B R (fun r ↦ c * f r) = c * n10_lsB B R f := by
  induction R generalizing f with
  | zero => rfl
  | succ R ih => simp only [n10_lsB, ih, mul_sum]

lemma n10_lsB_add (B R : ℕ) (f f' : List ℕ → F) :
    n10_lsB B R (fun r ↦ f r + f' r) = n10_lsB B R f + n10_lsB B R f' := by
  induction R generalizing f f' with
  | zero => rfl
  | succ R ih => simp only [n10_lsB, ih, sum_add_distrib]

lemma n10_lsB_sum {ι : Type*} (s : Finset ι) (B R : ℕ) (f : ι → List ℕ → F) :
    n10_lsB B R (fun r ↦ ∑ j ∈ s, f j r) = ∑ j ∈ s, n10_lsB B R (f j) := by
  induction R generalizing f with
  | zero => rfl
  | succ R ih =>
    simp only [n10_lsB, ih]
    exact sum_comm

/-- A sum over the lists with a given sum is a sum over bounded lists. -/
lemma n10_lsum_eq_lsB (B R C : ℕ) (hB : C < B) (f : List ℕ → F) :
    lsum R C f = n10_lsB B R (fun rs ↦ if rs.sum = C then f rs else 0) := by
  induction R generalizing C f with
  | zero =>
    by_cases h : C = 0
    · subst h; simp [lsum, n10_lsB]
    · have h' : ¬(0 = C) := fun h' ↦ h h'.symm
      simp [lsum, n10_lsB, h, h']
  | succ R ih =>
    simp only [lsum, n10_lsB]
    rw [← sum_range_add_sum_Ico _ (show C + 1 ≤ B by omega),
      sum_eq_zero (s := Ico (C + 1) B) fun r hr ↦ ?_, add_zero]
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [mem_range] at hr
      rw [ih (C - r) (by omega)]
      refine n10_lsB_congr _ _ fun rs _ _ ↦ if_congr ?_ rfl rfl
      rw [List.sum_cons]
      omega
    · rw [mem_Ico] at hr
      refine (n10_lsB_congr _ _ fun rs _ _ ↦ ?_).trans (n10_lsB_zero B R)
      rw [ite_eq_right (by rw [List.sum_cons]; omega)]

/-- The path sum as a sum over block lists. -/
lemma n10_S_eq_lsum (t : F) (w a E : ℤ) (R C : ℕ) :
    n10_S t w a E R C = lsum (R + 1) C (fun ρ ↦
      if (∀ x ∈ ρ.tail, 1 ≤ x) ∧ isP w a E (blk false ρ) then t ^ cutS ρ else 0) := by
  set G : List Bool → F := fun g ↦ if isP w a E g ∧ tE false g = R then 1 else 0 with hG
  have step1 : n10_S t w a E R C = wsum C (fun g ↦ G g * lsum (R + 1) C
      (fun r ↦ if blk false r = g then t ^ cutS r else 0)) := by
    rw [n10_S]
    refine wsum_congr _ fun g hg ↦ ?_
    have hc : lsum (R + 1) C (fun r ↦ if blk false r = g then t ^ cutS r else 0) =
        cnt t (R + 1) false g := by rw [cnt, hg]
    rw [hc]
    simp only [hG]
    split_ifs with h
    · rw [one_mul, cnt_eq t g (R + 1) false 0 (by rw [h.2]; push_cast; ring), gG]
      simp
    · simp
  rw [step1, ← lsum_blk]
  refine lsum_congr _ _ fun ρ hl _ ↦ ?_
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
  have hT := tE_blk false r rs
  simp only [hG]
  by_cases hpos : ∀ x ∈ (r :: rs).tail, 1 ≤ x
  · have hR : tE false (blk false (r :: rs)) = R := by rw [hT.2.2 hpos, hl]
    by_cases hp : isP w a E (blk false (r :: rs))
    · rw [ite_eq_left ⟨hp, hR⟩, ite_eq_left ⟨hpos, hp⟩, one_mul]
    · rw [ite_eq_right (fun h ↦ hp h.1), ite_eq_right (fun h ↦ hp h.2), zero_mul]
  · have hR : tE false (blk false (r :: rs)) ≠ R := fun h ↦ hpos (hT.2.1 (by rw [h, hl]))
    rw [ite_eq_right (fun h ↦ hR h.2), ite_eq_right (fun h ↦ hpos h.1), zero_mul]

/-! ## Frequency sequences -/

/-- `φ, f₁, …, f_M, φ′` has all sums of neighbours `≤ K`. -/
def n10_gch (K : ℕ) : ℕ → List ℕ → ℕ → Prop
  | φ, [], φ' => φ + φ' ≤ K
  | φ, x :: xs, φ' => φ + x ≤ K ∧ n10_gch K x xs φ'

instance n10_decGch (K : ℕ) : ∀ φ fs φ', Decidable (n10_gch K φ fs φ')
  | φ, [], φ' => inferInstanceAs (Decidable (φ + φ' ≤ K))
  | φ, x :: xs, φ' =>
    have := n10_decGch K x xs φ'
    inferInstanceAs (Decidable (φ + x ≤ K ∧ n10_gch K x xs φ'))

/-- The blocks `K + 1 − f_j − f_{j+1}`, `0 ≤ j ≤ M`, of `φ, f₁, …, f_M, φ′`. -/
def n10_bl (K : ℕ) : ℕ → List ℕ → ℕ → List ℕ
  | φ, [], φ' => [K + 1 - φ - φ']
  | φ, x :: xs, φ' => (K + 1 - φ - x) :: n10_bl K x xs φ'

/-- The height of the extremum of frequency `φ` before a block of letter `p`: a valley `φ + 1`
before an up-block, a peak `K + 2 − φ` before a down-block. -/
def n10_hgt (K : ℕ) (p : Bool) (φ : ℕ) : ℤ := if p then (φ : ℤ) + 1 else (K : ℤ) + 2 - φ

/-- The first block shortened by one step. -/
def n10_predHead : List ℕ → List ℕ
  | [] => []
  | r :: rs => (r - 1) :: rs

/-- `Σ_j (j₀ + j − 1)·f_j`; the size of the partition is `n10_wsz 1`. -/
def n10_wsz : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, x :: xs => j * x + n10_wsz (j + 1) xs

/-- `Σ_j (2(M − j) + 1)·f_j`. -/
def n10_rw : List ℕ → ℕ
  | [] => 0
  | x :: xs => (2 * xs.length + 1) * x + n10_rw xs

/-- One block of a path between two extrema. -/
lemma n10_isP_block (K : ℕ) (p : Bool) (φ r : ℕ) (hφ : φ ≤ K) (E : ℤ) (g : List Bool) :
    isP ((K : ℤ) + 2) (n10_hgt K p φ) E (List.replicate r p ++ g) ↔
      r ≤ K + 1 - φ ∧ isP ((K : ℤ) + 2) (n10_hgt K (!p) (K + 1 - φ - r)) E g := by
  cases p
  · simp only [isP, n10_hgt, Bool.false_eq_true, ↓reduceIte, okW_replicate_false,
      hEnd_replicate, stp, Bool.not_false]
    rw [show (K : ℤ) + 2 - φ + r * -1 = (K : ℤ) + 2 - φ - r by ring]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr' : r ≤ K + 1 - φ := by omega
      have e : ((K + 1 - φ - r : ℕ) : ℤ) + 1 = (K : ℤ) + 2 - φ - r := by omega
      rw [e]
      exact ⟨hr', h3, h4⟩
    · rintro ⟨hr', h3, h4⟩
      have e : ((K + 1 - φ - r : ℕ) : ℤ) + 1 = (K : ℤ) + 2 - φ - r := by omega
      rw [e] at h3 h4
      exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩
  · simp only [isP, n10_hgt, Bool.false_eq_true, ↓reduceIte, okW_replicate_true,
      hEnd_replicate, stp, Bool.not_true]
    rw [show (φ : ℤ) + 1 + r * 1 = (φ : ℤ) + 1 + r by ring]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr' : r ≤ K + 1 - φ := by omega
      have e : (K : ℤ) + 2 - ((K + 1 - φ - r : ℕ) : ℤ) = (φ : ℤ) + 1 + r := by omega
      rw [e]
      exact ⟨hr', h3, h4⟩
    · rintro ⟨hr', h3, h4⟩
      have e : (K : ℤ) + 2 - ((K + 1 - φ - r : ℕ) : ℤ) = (φ : ℤ) + 1 + r := by omega
      rw [e] at h3 h4
      exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h4⟩

/-- The last block. -/
lemma n10_isP_last (K : ℕ) (p : Bool) (φ φ' r : ℕ) (hφ : φ ≤ K) :
    ((∀ x ∈ [r], 1 ≤ x) ∧
      isP ((K : ℤ) + 2) (n10_hgt K p φ) (n10_hgt K (!p) φ') (blk p [r])) ↔
      (φ + φ' ≤ K ∧ r = K + 1 - φ - φ') := by
  have hb : blk p [r] = List.replicate r p ++ [] := by simp [blk]
  rw [hb]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [List.mem_singleton, forall_eq, nonpos_iff_eq_zero, one_ne_zero, false_and,
      false_iff]
    omega
  · rw [n10_isP_block K p φ r hφ _ _]
    simp only [List.mem_singleton, forall_eq, isP, okW, hEnd]
    cases p
    · simp only [n10_hgt, Bool.not_false, ↓reduceIte]
      constructor
      · rintro ⟨-, h1, -, h2⟩; omega
      · rintro ⟨h1, h2⟩
        refine ⟨hr, by omega, ⟨by omega, by omega⟩, by omega⟩
    · simp only [n10_hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨-, h1, -, h2⟩; omega
      · rintro ⟨h1, h2⟩
        refine ⟨hr, by omega, ⟨by omega, by omega⟩, by omega⟩

lemma n10_sum_reflect (n B N : ℕ) (hnB : n < B) (hnN : n ≤ N) (A : ℕ → F) (h0 : A 0 = 0)
    (hbig : ∀ r, n < r → A r = 0) :
    ∑ r ∈ range B, A r = ∑ x ∈ range N, if x < n then A (n - x) else 0 := by
  have h1 : ∑ r ∈ range B, A r = ∑ r ∈ range (n + 1), A r := by
    rw [← sum_range_add_sum_Ico _ (show n + 1 ≤ B by omega),
      sum_eq_zero (s := Ico (n + 1) B) fun r hr ↦ hbig r (by rw [mem_Ico] at hr; omega),
      add_zero]
  have h2 : ∑ x ∈ range N, (if x < n then A (n - x) else 0) = ∑ x ∈ range n, A (n - x) := by
    rw [← sum_range_add_sum_Ico _ hnN, sum_eq_zero (s := Ico n N) fun x hx ↦ by
      rw [mem_Ico] at hx; rw [ite_eq_right (by omega)], add_zero]
    exact sum_congr rfl fun x hx ↦ by rw [mem_range] at hx; rw [ite_eq_left hx]
  rw [h1, h2, sum_range_succ', h0, add_zero, ← sum_range_reflect (fun j ↦ A (j + 1)) n]
  exact sum_congr rfl fun x hx ↦ by rw [mem_range] at hx; congr 1; omega

/-- **The bijection between paths and frequency sequences**, in summed form: the block lists
`(r₀, …, r_m)`, all `r_j ≥ 1`, of the paths of `[1, K + 2]` from the extremum of frequency `φ`
(first letter `p`) to the extremum of frequency `φ′` are the lists
`(K + 1 − f_j − f_{j+1})_j` of the sequences `φ = f₀, f₁, …, f_m, f_{m+1} = φ′` with
`f_j + f_{j+1} ≤ K`. -/
theorem n10_core (K B : ℕ) (hB : K + 2 ≤ B) (m : ℕ) :
    ∀ (p : Bool) (φ φ' : ℕ) (Ψ : List ℕ → F), φ ≤ K → φ' ≤ K →
      n10_lsB B (m + 1) (fun rs ↦ if (∀ x ∈ rs, 1 ≤ x) ∧ isP ((K : ℤ) + 2) (n10_hgt K p φ)
          (n10_hgt K (nxt p (m + 1)) φ') (blk p rs) then Ψ rs else 0) =
        n10_lsB (K + 1) m (fun fs ↦
          if n10_gch K φ fs φ' then Ψ (n10_bl K φ fs φ') else 0) := by
  induction m with
  | zero =>
    intro p φ φ' Ψ hφ hφ'
    change ∑ r ∈ range B, (if (∀ x ∈ [r], 1 ≤ x) ∧ isP ((K : ℤ) + 2) (n10_hgt K p φ)
      (n10_hgt K (!p) φ') (blk p [r]) then Ψ [r] else 0) =
      if n10_gch K φ [] φ' then Ψ (n10_bl K φ [] φ') else 0
    simp only [n10_isP_last K p φ φ' _ hφ]
    by_cases h : φ + φ' ≤ K
    · rw [ite_eq_left (show n10_gch K φ [] φ' from h), sum_eq_single (K + 1 - φ - φ')]
      · rw [ite_eq_left ⟨h, rfl⟩]; rfl
      · intro r _ hr
        rw [ite_eq_right (fun h' ↦ hr h'.2)]
      · intro hr
        rw [mem_range] at hr; omega
    · rw [ite_eq_right (show ¬n10_gch K φ [] φ' from h)]
      exact sum_eq_zero fun r _ ↦ by rw [ite_eq_right (fun h' ↦ h h'.1)]
  | succ m ih =>
    intro p φ φ' Ψ hφ hφ'
    rw [n10_lsB_succ B (m + 1), n10_lsB_succ (K + 1) m]
    set A : ℕ → F := fun r ↦ if 1 ≤ r ∧ r ≤ K + 1 - φ then
      n10_lsB (K + 1) m (fun fs ↦ if n10_gch K (K + 1 - φ - r) fs φ' then
        Ψ (r :: n10_bl K (K + 1 - φ - r) fs φ') else 0) else 0 with hAdef
    have hA : ∀ r, n10_lsB B (m + 1) (fun rs ↦ if (∀ x ∈ r :: rs, 1 ≤ x) ∧
        isP ((K : ℤ) + 2) (n10_hgt K p φ) (n10_hgt K (nxt p (m + 1 + 1)) φ') (blk p (r :: rs))
        then Ψ (r :: rs) else 0) = A r := by
      intro r
      simp only [hAdef]
      by_cases hr : 1 ≤ r ∧ r ≤ K + 1 - φ
      · rw [ite_eq_left hr, ← ih (!p) (K + 1 - φ - r) φ' (fun rs ↦ Ψ (r :: rs)) (by omega) hφ']
        refine n10_lsB_congr _ _ fun rs _ _ ↦ if_congr ?_ rfl rfl
        rw [List.forall_mem_cons, show blk p (r :: rs) = List.replicate r p ++ blk (!p) rs from rfl,
          n10_isP_block K p φ r hφ _ _]
        tauto
      · rw [ite_eq_right hr]
        refine (n10_lsB_congr _ _ fun rs _ _ ↦ ?_).trans (n10_lsB_zero B (m + 1))
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        rw [List.forall_mem_cons] at h1
        rw [show blk p (r :: rs) = List.replicate r p ++ blk (!p) rs from rfl,
          n10_isP_block K p φ r hφ _ _] at h2
        exact hr ⟨h1.1, h2.1⟩
    simp only [hA]
    rw [n10_sum_reflect (K + 1 - φ) B (K + 1) (by omega) (by omega) A (by simp [hAdef])
      (fun r hr ↦ by simp only [hAdef]; rw [ite_eq_right (by omega)])]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_range] at hx
    by_cases hxn : x < K + 1 - φ
    · rw [ite_eq_left hxn]
      simp only [hAdef]
      rw [ite_eq_left (by omega), show K + 1 - φ - (K + 1 - φ - x) = x by omega]
      refine n10_lsB_congr _ _ fun fs _ _ ↦ if_congr ?_ rfl rfl
      exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩
    · rw [ite_eq_right hxn]
      refine ((n10_lsB_congr _ _ fun fs _ _ ↦ ?_).trans (n10_lsB_zero (K + 1) m)).symm
      rw [ite_eq_right (fun h : n10_gch K φ (x :: fs) φ' ↦ hxn (by have := h.1; omega))]

/-- The first block of the paths of `n10_S` is one step shorter. -/
lemma n10_first (K B : ℕ) (hB : K + 2 ≤ B) (a E : ℤ) (ha : 1 ≤ a ∧ a ≤ K + 1) (R : ℕ)
    (Ψ : List ℕ → F) :
    n10_lsB B (R + 1) (fun ρ ↦ if (∀ x ∈ ρ.tail, 1 ≤ x) ∧
        isP ((K : ℤ) + 2) a E (blk false ρ) then Ψ ρ else 0) =
      n10_lsB B (R + 1) (fun rs ↦ if (∀ x ∈ rs, 1 ≤ x) ∧
        isP ((K : ℤ) + 2) (a + 1) E (blk false rs) then Ψ (n10_predHead rs) else 0) := by
  rw [n10_lsB_succ, n10_lsB_succ]
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ']
  have hX : n10_lsB (B' + 1) R (fun rs ↦ if (∀ x ∈ (B' :: rs).tail, 1 ≤ x) ∧
      isP ((K : ℤ) + 2) a E (blk false (B' :: rs)) then Ψ (B' :: rs) else 0) = 0 := by
    refine (n10_lsB_congr _ _ fun rs _ _ ↦ ?_).trans (n10_lsB_zero _ R)
    rw [ite_eq_right]
    rintro ⟨-, h1, -⟩
    rw [show blk false (B' :: rs) = List.replicate B' false ++ blk true rs from rfl,
      okW_replicate_false] at h1
    omega
  have hY : n10_lsB (B' + 1) R (fun rs ↦ if (∀ x ∈ (0 : ℕ) :: rs, 1 ≤ x) ∧
      isP ((K : ℤ) + 2) (a + 1) E (blk false (0 :: rs)) then Ψ (n10_predHead (0 :: rs))
      else 0) = 0 := by
    refine (n10_lsB_congr _ _ fun rs _ _ ↦ ?_).trans (n10_lsB_zero _ R)
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    have := h1 0 (by simp)
    omega
  rw [hX, hY, add_zero, add_zero]
  refine sum_congr rfl fun r _ ↦ n10_lsB_congr _ _ fun rs _ _ ↦ ?_
  refine if_congr ?_ rfl rfl
  rw [List.forall_mem_cons, List.tail_cons,
    show blk false ((r + 1) :: rs) = false :: (List.replicate r false ++ blk true rs) from rfl,
    show blk false (r :: rs) = List.replicate r false ++ blk true rs from rfl]
  simp only [isP, okW, hEnd, stp, Bool.false_eq_true, ↓reduceIte]
  rw [show a + 1 + -1 = a by ring]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h1⟩, ⟨⟨by omega, by omega⟩, h2⟩, h3⟩
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- The path sum `n10_S` as a sum over frequency sequences. -/
theorem n10_S_eq_gordon_sum (t : F) (K a i' R C : ℕ) (ha : 1 ≤ a ∧ a ≤ K + 1)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1) :
    n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (R + 1)) (K + 1 - i')) R C =
      n10_lsB (K + 1) R (fun fs ↦ if n10_gch K (K + 1 - a) fs (K + 1 - i') then
        (if (n10_predHead (n10_bl K (K + 1 - a) fs (K + 1 - i'))).sum = C then
          t ^ cutS (n10_predHead (n10_bl K (K + 1 - a) fs (K + 1 - i'))) else 0) else 0) := by
  rw [n10_S_eq_lsum, n10_lsum_eq_lsB (C + K + 3) _ _ (by omega)]
  have h1 := n10_first (F := F) K (C + K + 3) (by omega) a
    (n10_hgt K (nxt false (R + 1)) (K + 1 - i')) ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
    R (fun ρ ↦ if ρ.sum = C then t ^ cutS ρ else 0)
  have h2 := n10_core (F := F) K (C + K + 3) (by omega) R false (K + 1 - a) (K + 1 - i')
    (fun ρ ↦ if (n10_predHead ρ).sum = C then t ^ cutS (n10_predHead ρ) else 0)
    (by omega) (by omega)
  have ha' : n10_hgt K false (K + 1 - a) = (a : ℤ) + 1 := by
    simp only [n10_hgt, Bool.false_eq_true, ↓reduceIte]; omega
  rw [ha'] at h2
  rw [← h2, ← h1]
  refine n10_lsB_congr _ _ fun ρ _ _ ↦ ?_
  split_ifs <;> rfl

/-! ## Sum and weight of the blocks -/

lemma n10_bl_length (K : ℕ) : ∀ (fs : List ℕ) (φ φ' : ℕ),
    (n10_bl K φ fs φ').length = fs.length + 1
  | [], _, _ => rfl
  | x :: xs, _, φ' => by simp [n10_bl, n10_bl_length K xs x φ']

lemma n10_bl_sum (K : ℕ) : ∀ (fs : List ℕ) (φ φ' : ℕ), n10_gch K φ fs φ' →
    ((n10_bl K φ fs φ').sum : ℤ) =
      ((fs.length : ℤ) + 1) * ((K : ℤ) + 1) - φ - φ' - 2 * (fs.sum : ℤ)
  | [], φ, φ', h => by
    simp only [n10_gch] at h
    simp only [n10_bl, List.sum_cons, List.sum_nil, List.length_nil]
    omega
  | x :: xs, φ, φ', h => by
    simp only [n10_gch] at h
    have e : ((K + 1 - φ - x : ℕ) : ℤ) = (K : ℤ) + 1 - φ - x := by omega
    simp only [n10_bl, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [n10_bl_sum K xs x φ' h.2, e]
    ring

/-- The blocks of a frequency sequence have sum at least their number. -/
lemma n10_bl_sum_ge (K : ℕ) : ∀ (fs : List ℕ) (φ φ' : ℕ), n10_gch K φ fs φ' →
    fs.length + 1 ≤ (n10_bl K φ fs φ').sum
  | [], φ, φ', h => by
    simp only [n10_gch] at h
    simp only [n10_bl, List.sum_cons, List.sum_nil, List.length_nil]
    omega
  | x :: xs, φ, φ', h => by
    simp only [n10_gch] at h
    have := n10_bl_sum_ge K xs x φ' h.2
    simp only [n10_bl, List.sum_cons, List.length_cons]
    omega

lemma n10_bl_cutS (K : ℕ) : ∀ (fs : List ℕ) (φ φ' : ℕ), n10_gch K φ fs φ' →
    (cutS (n10_bl K φ fs φ') : ℤ) + (fs.length : ℤ) * φ + (n10_rw fs : ℤ) =
      ((K : ℤ) + 1) * ((fs.length + 1).choose 2 : ℤ)
  | [], φ, φ', _ => by simp [n10_bl, cutS, n10_rw]
  | x :: xs, φ, φ', h => by
    simp only [n10_gch] at h
    have e : ((K + 1 - φ - x : ℕ) : ℤ) = (K : ℤ) + 1 - φ - x := by omega
    have ih := n10_bl_cutS K xs x φ' h.2
    have hc : (((xs.length + 1 + 1).choose 2 : ℕ) : ℤ) =
        (xs.length : ℤ) + 1 + ((xs.length + 1).choose 2 : ℕ) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring
    simp only [n10_bl, cutS, n10_rw, List.length_cons, n10_bl_length]
    push_cast
    rw [e, hc]
    linear_combination ih

lemma n10_rw_wsz : ∀ (fs : List ℕ) (j : ℕ),
    (n10_rw fs : ℤ) + 2 * (n10_wsz j fs : ℤ) =
      (2 * (fs.length : ℤ) + 2 * j - 1) * (fs.sum : ℤ)
  | [], _ => by simp [n10_rw, n10_wsz]
  | x :: xs, j => by
    have ih := n10_rw_wsz xs (j + 1)
    simp only [n10_rw, n10_wsz, List.length_cons, List.sum_cons]
    push_cast at ih ⊢
    linear_combination ih

lemma n10_predHead_bl (K : ℕ) (fs : List ℕ) (φ φ' : ℕ) (h : n10_gch K φ fs φ') :
    ((n10_predHead (n10_bl K φ fs φ')).sum : ℤ) = ((n10_bl K φ fs φ').sum : ℤ) - 1 ∧
      (cutS (n10_predHead (n10_bl K φ fs φ')) : ℤ) =
        (cutS (n10_bl K φ fs φ') : ℤ) - fs.length := by
  cases fs with
  | nil =>
    simp only [n10_gch] at h
    simp only [n10_bl, n10_predHead, List.sum_cons, List.sum_nil, cutS, List.length_nil]
    omega
  | cons x xs =>
    simp only [n10_gch] at h
    have e : ((K + 1 - φ - x - 1 : ℕ) : ℤ) = ((K + 1 - φ - x : ℕ) : ℤ) - 1 := by omega
    simp only [n10_bl, n10_predHead, List.sum_cons, cutS, List.length_cons, n10_bl_length]
    push_cast
    rw [e]
    constructor <;> ring

/-! ## The generating function of the frequency sequences -/

/-- The generating function, by size, of the sequences `f₁, …, f_M` with `f_j + f_{j+1} ≤ K`
(including `f₀ = φ`, `f_{M+1} = φ′`) and `f₁ + ⋯ + f_M = P`. -/
def n10_gl (q : F) (K φ φ' M P : ℕ) : F :=
  n10_lsB (K + 1) M (fun fs ↦ if n10_gch K φ fs φ' ∧ fs.sum = P then q ^ n10_wsz 1 fs else 0)

/-- No sequence with more parts than the blocks allow. -/
lemma n10_gl_zero (q : F) (K φ φ' M P : ℕ)
    (h : ((M : ℤ) + 1) * ((K : ℤ) + 1) - φ - φ' - 2 * P < M + 1) : n10_gl q K φ φ' M P = 0 := by
  refine (n10_lsB_congr _ _ fun fs hl _ ↦ ?_).trans (n10_lsB_zero (K + 1) M)
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  have h3 := n10_bl_sum K fs φ φ' h1
  have h4 := n10_bl_sum_ge K fs φ φ' h1
  rw [hl, h2] at h3
  rw [hl] at h4
  have h5 : ((M : ℤ) + 1) ≤ ((n10_bl K φ fs φ').sum : ℤ) := by exact_mod_cast h4
  linarith

/-- **The paths of `n10_S` are the frequency sequences**: for `1 ≤ a, i′ ≤ K + 1` the sum over
the paths of `C = a + i′ − K − 2 + R(K + 1) − 2P` steps with `R` turning vertices is
`t^{(K+1)R(R+1)/2 − R(K+2−a) − (2R+1)P}` times the generating function of the sequences with `P`
parts, at `q = t²`. -/
theorem n10_S_gordon (t : F) (ht : t ≠ 0) (K a i' R C P : ℕ) (ha : 1 ≤ a ∧ a ≤ K + 1)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1)
    (hC : (C : ℤ) = (a : ℤ) + i' - K - 2 + R * ((K : ℤ) + 1) - 2 * P) :
    n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (R + 1)) (K + 1 - i')) R C =
      t ^ (((K : ℤ) + 1) * ((R + 1).choose 2 : ℕ) - R * ((K : ℤ) + 2 - a) - (2 * R + 1) * P) *
        n10_gl (t ^ 2) K (K + 1 - a) (K + 1 - i') R P := by
  rw [n10_S_eq_gordon_sum t K a i' R C ha hi', n10_gl, ← n10_lsB_mul_left]
  refine n10_lsB_congr _ _ fun fs hl _ ↦ ?_
  by_cases hg : n10_gch K (K + 1 - a) fs (K + 1 - i')
  · have h1 := n10_bl_sum K fs _ _ hg
    have h2 := n10_predHead_bl K fs _ _ hg
    have h3 := n10_bl_cutS K fs _ _ hg
    have h4 := n10_rw_wsz fs 1
    have ea : ((K + 1 - a : ℕ) : ℤ) = (K : ℤ) + 1 - a := by omega
    have ei : ((K + 1 - i' : ℕ) : ℤ) = (K : ℤ) + 1 - i' := by omega
    rw [hl, ea, ei] at h1
    rw [hl, ea] at h3
    rw [hl] at h4
    rw [hl] at h2
    rw [ite_eq_left hg]
    have hsum : (n10_predHead (n10_bl K (K + 1 - a) fs (K + 1 - i'))).sum = C ↔ fs.sum = P := by
      constructor
      · intro h5
        have : ((n10_predHead (n10_bl K (K + 1 - a) fs (K + 1 - i'))).sum : ℤ) = C := by
          exact_mod_cast h5
        rw [h2.1, h1, hC] at this
        have : (fs.sum : ℤ) = P := by linarith
        exact_mod_cast this
      · intro hP
        have : ((n10_predHead (n10_bl K (K + 1 - a) fs (K + 1 - i'))).sum : ℤ) = C := by
          rw [h2.1, h1, hC, hP]; ring
        exact_mod_cast this
    by_cases hP : fs.sum = P
    · rw [ite_eq_left (hsum.2 hP),
        ite_eq_left (show n10_gch K (K + 1 - a) fs (K + 1 - i') ∧ fs.sum = P from ⟨hg, hP⟩)]
      rw [← pow_mul, ← zpow_natCast t (cutS _), ← zpow_natCast t (2 * _), ← zpow_add₀ ht]
      congr 1
      rw [h2.2]
      rw [hP] at h4
      push_cast at h4 ⊢
      linear_combination h3 - h4
    · rw [ite_eq_right (fun h ↦ hP (hsum.1 h)),
        ite_eq_right (fun h : n10_gch K (K + 1 - a) fs (K + 1 - i') ∧ fs.sum = P ↦ hP h.2),
        mul_zero]
  · rw [ite_eq_right hg,
      ite_eq_right (fun h : n10_gch K (K + 1 - a) fs (K + 1 - i') ∧ fs.sum = P ↦ hg h.1), mul_zero]

/-- The path sum vanishes if the number of steps is not of the form above. -/
theorem n10_S_gordon_zero (t : F) (K a i' R C : ℕ) (ha : 1 ≤ a ∧ a ≤ K + 1)
    (hi' : 1 ≤ i' ∧ i' ≤ K + 1)
    (hC : ∀ P : ℕ, (C : ℤ) ≠ (a : ℤ) + i' - K - 2 + R * ((K : ℤ) + 1) - 2 * P) :
    n10_S t ((K : ℤ) + 2) a (n10_hgt K (nxt false (R + 1)) (K + 1 - i')) R C = 0 := by
  rw [n10_S_eq_gordon_sum t K a i' R C ha hi']
  refine (n10_lsB_congr _ _ fun fs hl _ ↦ ?_).trans (n10_lsB_zero (K + 1) R)
  rw [ite_eq_right_iff]
  intro hg
  rw [ite_eq_right]
  intro h5
  have h1 := n10_bl_sum K fs _ _ hg
  have h2 := n10_predHead_bl K fs _ _ hg
  have ea : ((K + 1 - a : ℕ) : ℤ) = (K : ℤ) + 1 - a := by omega
  have ei : ((K + 1 - i' : ℕ) : ℤ) = (K : ℤ) + 1 - i' := by omega
  rw [hl, ea, ei] at h1
  have : ((n10_predHead (n10_bl K (K + 1 - a) fs (K + 1 - i'))).sum : ℤ) = C := by
    exact_mod_cast h5
  rw [h2.1, h1] at this
  exact hC fs.sum (by linarith)

end MockTheta.N10
