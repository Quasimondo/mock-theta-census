module

public import MockTheta.N73FObsM9
public import MockTheta.N73FObs
import Mathlib.Tactic

/-!
# v93 Observation M9: the coefficients of `2P₃` up to `Q³⁰⁰⁰` are at most `8` in absolute value

The coefficient of `Qⁿ` in `2P₃` is the box sum `n73f_c2 (2n) 100 60` for `n ≤ 3000`
(`n73f_coeff_c2`). The box is written as a list of the pairs (exponent, weight) of its
`24321` points. For each window `[600k, 600k + 600)`, `k ≤ 10`, the points of weight `0` or
outside the window are dropped, and the rest are inserted into a list sorted by the exponent,
adding the weights of equal exponents (`n77_ii_ins`; the sum of the weights at a given exponent is
unchanged, `n77_ii_S_build`). A kernel computation per window checks that the resulting list has
strictly increasing exponents and weights of absolute value at most `8`.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N73 MockTheta.ZS

/-! ### Weighted lists -/

/-- `S l m = Σ_{p ∈ l, p.1 = m} p.2`. -/
def n77_ii_S (l : List (ℕ × ℤ)) (m : ℕ) : ℤ := (l.map fun p ↦ if p.1 = m then p.2 else 0).sum

/-- Insert `p` into a list sorted by the first component, adding weights at equal keys. -/
def n77_ii_ins (p : ℕ × ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => [p]
  | q :: l => if p.1 < q.1 then p :: q :: l else if p.1 = q.1 then (q.1, p.2 + q.2) :: l
      else q :: n77_ii_ins p l

/-- Insert all elements. -/
def n77_ii_build (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := l.foldr n77_ii_ins []

lemma n77_ii_S_cons (p : ℕ × ℤ) (l : List (ℕ × ℤ)) (m : ℕ) :
    n77_ii_S (p :: l) m = (if p.1 = m then p.2 else 0) + n77_ii_S l m := by
  simp [n77_ii_S]

lemma n77_ii_S_ins (p : ℕ × ℤ) (l : List (ℕ × ℤ)) (m : ℕ) :
    n77_ii_S (n77_ii_ins p l) m = (if p.1 = m then p.2 else 0) + n77_ii_S l m := by
  induction l with
  | nil => simp [n77_ii_ins, n77_ii_S]
  | cons q l ih =>
    simp only [n77_ii_ins]
    split_ifs with h1 h2 <;> simp only [n77_ii_S_cons, ih] <;> split_ifs <;> omega

lemma n77_ii_S_build (l : List (ℕ × ℤ)) (m : ℕ) : n77_ii_S (n77_ii_build l) m = n77_ii_S l m := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [n77_ii_build, List.foldr_cons, ← n77_ii_build, n77_ii_S_ins, ih,
      n77_ii_S_cons]

lemma n77_ii_S_filter (l : List (ℕ × ℤ)) {m : ℕ} (hm : m ≤ 6000) :
    n77_ii_S (l.filter fun p ↦ p.2 != 0 && p.1 ≤ 6000) m = n77_ii_S l m := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [n77_ii_S_cons, n77_ii_S_cons, ih]
    · rw [n77_ii_S_cons, ih]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and_or,
        not_not, not_le] at h
      rcases h with h | h
      · simp [h]
      · have : p.1 ≠ m := by omega
        simp [this]

/-- With strictly increasing keys and weights bounded by `8`, every `S l m` is bounded by `8`. -/
lemma n77_ii_S_le (l : List (ℕ × ℤ)) (hs : (l.map Prod.fst).Pairwise (· < ·))
    (hb : ∀ p ∈ l, |p.2| ≤ 8) (m : ℕ) : |n77_ii_S l m| ≤ 8 := by
  induction l with
  | nil => simp [n77_ii_S]
  | cons p l ih =>
    rw [List.map_cons, List.pairwise_cons] at hs
    rw [n77_ii_S_cons]
    by_cases hm : p.1 = m
    · have h0 : n77_ii_S l m = 0 := by
        rw [n77_ii_S]
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        have := hs.1 q.1 (List.mem_map_of_mem hq)
        simp only [show ¬ q.1 = m by omega, ↓reduceIte]
      simp only [h0, add_zero, hm, ↓reduceIte]
      exact hb p (by simp)
    · simp only [hm, ↓reduceIte, zero_add]
      exact ih hs.2 fun q hq ↦ hb q (by simp [hq])

/-! ### The box as a list -/

lemma n77_ii_sum_Icc (a : ℕ) (g : ℤ → ℤ) :
    ∑ x ∈ Icc (-(a : ℤ)) a, g x =
      ((List.range (2 * a + 1)).map fun i : ℕ ↦ g ((i : ℤ) - a)).sum := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map, ← List.toFinset_range,
    List.sum_toFinset _ (List.nodup_range)]
  have : ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 := by omega
  rw [this]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  congr 1; ring

/-- The pair (exponent, weight) of a point. -/
def n77_ii_phi (q : ℤ × ℤ) : ℕ × ℤ := ((coneE 1 1 q.1 q.2).toNat, n73f_d q)

/-- The points of the box `|ν| ≤ 100`, `|n′| ≤ 60`. -/
def n77_ii_pts : List (ℕ × ℤ) :=
  (List.range 201).flatMap fun i : ℕ ↦ (List.range 121).map fun j : ℕ ↦
    n77_ii_phi ((i : ℤ) - 100, (j : ℤ) - 60)

lemma n77_ii_flatMap_S {α : Type*} (L : List α) (F : α → List (ℕ × ℤ)) (m : ℕ) :
    n77_ii_S (L.flatMap F) m = (L.map fun x ↦ n77_ii_S (F x) m).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons]
    simp only [n77_ii_S, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

lemma n77_ii_c2_eq (m : ℕ) : n73f_c2 m 100 60 = n77_ii_S n77_ii_pts m := by
  rw [n73f_c2, Finset.sum_product, n77_ii_pts, n77_ii_flatMap_S,
    show (100 : ℕ) = ((100 : ℕ) : ℤ).toNat from rfl]
  rw [show ((100 : ℕ) : ℤ).toNat = 100 from rfl, n77_ii_sum_Icc]
  congr 1

/-- The window `[600k, 600k + 600)` of exponents. -/
def n77_ii_win (k : ℕ) (p : ℕ × ℤ) : Bool := p.2 != 0 && 600 * k ≤ p.1 && p.1 < 600 * k + 600

lemma n77_ii_S_win (l : List (ℕ × ℤ)) {m k : ℕ} (hk : m / 600 = k) :
    n77_ii_S (l.filter (n77_ii_win k)) m = n77_ii_S l m := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · rw [n77_ii_S_cons, n77_ii_S_cons, ih]
    · rw [n77_ii_S_cons, ih]
      simp only [n77_ii_win, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
        not_and_or, not_not, not_le, not_lt] at h
      rcases h with (h | h) | h
      · simp [h]
      · have : p.1 ≠ m := by omega
        simp [this]
      · have : p.1 ≠ m := by omega
        simp [this]

/-- The kernel check on one window. -/
def n77_ii_checkW (k : ℕ) : Bool :=
  let R := n77_ii_build (n77_ii_pts.filter (n77_ii_win k))
  decide ((R.map Prod.fst).IsChain (· < ·)) && R.all fun p ↦ decide (|p.2| ≤ 8)

lemma n77_ii_c2_le_of {m : ℕ} (h : n77_ii_checkW (m / 600) = true) : |n73f_c2 m 100 60| ≤ 8 := by
  simp only [n77_ii_checkW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [n77_ii_c2_eq, ← n77_ii_S_win _ rfl, ← n77_ii_S_build]
  refine n77_ii_S_le _ ?_ h.2 m
  have h1 := h.1
  rw [List.isChain_iff_pairwise] at h1
  exact h1

lemma n77_ii_w0 : n77_ii_checkW 0 = true := by decide +kernel
lemma n77_ii_w1 : n77_ii_checkW 1 = true := by decide +kernel
lemma n77_ii_w2 : n77_ii_checkW 2 = true := by decide +kernel
lemma n77_ii_w3 : n77_ii_checkW 3 = true := by decide +kernel
lemma n77_ii_w4 : n77_ii_checkW 4 = true := by decide +kernel
lemma n77_ii_w5 : n77_ii_checkW 5 = true := by decide +kernel
lemma n77_ii_w6 : n77_ii_checkW 6 = true := by decide +kernel
lemma n77_ii_w7 : n77_ii_checkW 7 = true := by decide +kernel
lemma n77_ii_w8 : n77_ii_checkW 8 = true := by decide +kernel
lemma n77_ii_w9 : n77_ii_checkW 9 = true := by decide +kernel
lemma n77_ii_w10 : n77_ii_checkW 10 = true := by decide +kernel

/-- The bound `8` on the coefficients of `2P₃` up to `Q³⁰⁰⁰`. -/
theorem n77_ii_obsM9_bound : ∀ n : ℕ, n ≤ 3000 → ∃ c : ℤ,
    coeff (2 * n) (2 * Nminus 1 1 : ℂ⟦X⟧) = c ∧ |c| ≤ 8 := by
  intro n hn
  refine ⟨_, n73f_coeff_c2 (R₁ := 100) (R₂ := 60) (by omega) (by omega), n77_ii_c2_le_of ?_⟩
  have h : 2 * n / 600 ≤ 10 := by omega
  interval_cases h2 : 2 * n / 600
  exacts [n77_ii_w0, n77_ii_w1, n77_ii_w2, n77_ii_w3, n77_ii_w4, n77_ii_w5, n77_ii_w6,
    n77_ii_w7, n77_ii_w8, n77_ii_w9, n77_ii_w10]

/-- **v93 Observation M9.** `P₃(Q) = −Q⁻¹·Ĝ(−1/Q)` with
`Ĝ(−1/Q) = (Q)∞·{Σ_{a≥1} Q^{1−a}[½Σ_{b=a}^{a+2} + Σ_{b≥a+3}]Q^{ab}/(Q)_{a+b−1} − ½Q − ½Q/(1 − Q)}`;
`2P₃ = 1 − 2Q − 3Q² − 2Q³ − 2Q⁴ − Q⁶ + 2Q⁷ + 2Q⁹ + …`; the odd coefficients are at the exponents
`(t² − 1)/60`, `t ≡ ±1, ±11 mod 30`; the coefficients of `2P₃` up to `Q³⁰⁰⁰` are at most `8` in
absolute value.

Scope: in `ℂ[[s]]`, `Q = s²`, `P₃ = Nminus 1 1`; the identity in the form of `n73f_observationM9`
(times `2Q`, for every field with `2 ≠ 0` there, here over `ℂ`); the coefficients are integers and
vanish at odd powers of `s`; the odd positions are proved for all exponents (the text: up to
`Q³⁰⁰⁰`); the bound `8` by a kernel computation (`n77_ii_obsM9_bound`). The check "after division
by `(Q)∞`" is the verification of the identity, which is proved.
[formalises: v93 Observation M9] -/
theorem n77_ii_obsM9 :
    2 * X ^ 2 * (Nminus 1 1 : ℂ⟦X⟧) = -(2 * PQ * G1 - PQ * G2) ∧
    ((∀ m : ℕ, ∃ c : ℤ, coeff m (2 * Nminus 1 1 : ℂ⟦X⟧) = c) ∧
    (∀ n : ℕ, coeff (2 * n + 1) (2 * Nminus 1 1 : ℂ⟦X⟧) = 0) ∧
    (∀ i < 10, coeff (2 * i) (2 * Nminus 1 1 : ℂ⟦X⟧) =
      (([1, -2, -3, -2, -2, 0, -1, 2, 0, 2] : List ℤ).getD i 0 : ℂ)) ∧
    ∀ n : ℕ, ∃ c : ℤ, coeff (2 * n) (2 * Nminus 1 1 : ℂ⟦X⟧) = c ∧
      (Odd c ↔ ∃ t : ℕ, t ^ 2 = 60 * n + 1) ∧
      ∀ t : ℕ, t ^ 2 = 60 * n + 1 → t % 30 = 1 ∨ t % 30 = 11 ∨ t % 30 = 19 ∨ t % 30 = 29) ∧
    ∀ n : ℕ, n ≤ 3000 → ∃ c : ℤ, coeff (2 * n) (2 * Nminus 1 1 : ℂ⟦X⟧) = c ∧ |c| ≤ 8 :=
  ⟨n73f_observationM9 two_ne_zero, n73f_obsM9_odd, n77_ii_obsM9_bound⟩

end MockTheta.N77
