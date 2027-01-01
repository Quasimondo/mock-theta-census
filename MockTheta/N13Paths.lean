module

public import QSeries.Identities.MultisetSeries
import Mathlib.Tactic

/-!
# Bressoud paths by a transfer recursion, and their contraction (for v271 Observation M112)

A Bressoud path has steps NE, SE (only from a height `> 0`) and horizontal steps (only on the
axis). `n13_Z q ν π b f n p a h` is the generating function in `R⟦z⟧` of the tails of such paths:
`n` steps from the height `a` to the height `b`, all heights reached by a NE step at most `ν`,
exactly `h` horizontal steps, the peaks (a vertex after a NE and before a SE step) at heights at
most `π`; the previous step was NE iff `p`; if `f` the tail has to touch the axis. A tail is
counted with `q^{Σ x(peak)}·z^{number of peaks}`, the first vertex of the tail at `x = 0`
(so a tail that is moved one step to the right is `rescale q` of it).

* `n13_Z_split`: for `h = 0` the tails are those which touch the axis and those which do not, and
  the latter are the tails of `ν − 1` one unit lower.
* `n13_contract`: the contraction. Deleting all peaks (the NE step before and the SE step after)
  of a path with heights `≤ μ + 1` and `t` peaks gives a path of `n − 2t` steps with peaks
  `≤ μ`, and the path is recovered from the multiset of the positions where peaks are inserted;
  so the coefficient of `zᵗ` is `q^{t²}` times that of `G_c(z)·Z′(z)`, `G_c` the series of the
  multisets on the `c` admissible positions (`QSeries.Identities.multisetSeries`).
* `n13_T_rec`: the resulting recurrence in `ν` for the paths touching the axis.
-/

@[expose] public section

open Finset PowerSeries
open QSeries.Identities

namespace MockTheta.N13

variable {R : Type*} [CommRing R]

/-- The generating function of the tails of Bressoud paths: `n` steps from height `a` to height
`b`, NE steps only to heights `≤ ν`, peaks only at heights `≤ π`, `h` horizontal steps; `p` says
that the step before the tail is NE; `f` that the tail has to touch the axis. Weight
`q^{Σ x(peak)}·z^{peaks}`, the first vertex at `x = 0`. -/
noncomputable def n13_Z (q : R) (ν π b : ℕ) : Bool → ℕ → Bool → ℕ → ℕ → R⟦X⟧
  | f, 0, _, a, h => if a = b ∧ h = 0 ∧ (f = true → a = 0) then 1 else 0
  | f, n + 1, p, a, h =>
    (if a + 1 ≤ ν then rescale q (n13_Z q ν π b (f && decide (a ≠ 0)) n true (a + 1) h) else 0) +
    (if 0 < a ∧ (p = true → a ≤ π) then
      (if p = true then X else 1) * rescale q (n13_Z q ν π b f n false (a - 1) h) else 0) +
    (if a = 0 ∧ 0 < h then rescale q (n13_Z q ν π b false n false 0 (h - 1)) else 0)

variable (q : R) (ν π b : ℕ)

lemma n13_Z_zero (f p : Bool) (a h : ℕ) :
    n13_Z q ν π b f 0 p a h = if a = b ∧ h = 0 ∧ (f = true → a = 0) then 1 else 0 := by
  rw [n13_Z]

lemma n13_Z_succ (f p : Bool) (n a h : ℕ) :
    n13_Z q ν π b f (n + 1) p a h =
      (if a + 1 ≤ ν then rescale q (n13_Z q ν π b (f && decide (a ≠ 0)) n true (a + 1) h)
        else 0) +
      (if 0 < a ∧ (p = true → a ≤ π) then
        (if p = true then X else 1) * rescale q (n13_Z q ν π b f n false (a - 1) h) else 0) +
      (if a = 0 ∧ 0 < h then rescale q (n13_Z q ν π b false n false 0 (h - 1)) else 0) := by
  rw [n13_Z]

/-- On the axis the condition of touching it is void. -/
lemma n13_Z_flag_zero (f p : Bool) (n h : ℕ) :
    n13_Z q ν π b f n p 0 h = n13_Z q ν π b false n p 0 h := by
  cases n with
  | zero => simp [n13_Z_zero]
  | succ n => simp [n13_Z_succ]

/-- A tail with a horizontal step touches the axis. -/
lemma n13_Z_flag_pos (f p : Bool) (n a h : ℕ) (hh : 0 < h) :
    n13_Z q ν π b f n p a h = n13_Z q ν π b false n p a h := by
  induction n generalizing f p a h with
  | zero => simp [n13_Z_zero, hh.ne']
  | succ n ih =>
    rw [n13_Z_succ, n13_Z_succ, ih (f && decide (a ≠ 0)) true (a + 1) h hh,
      ih (false && decide (a ≠ 0)) true (a + 1) h hh, ih f false (a - 1) h hh]

/-- At the top height after a NE step a tail whose peaks are lower cannot go on. -/
lemma n13_Z_top (μ : ℕ) (f : Bool) (n h : ℕ) :
    n13_Z q (μ + 1) μ b f (n + 1) true (μ + 1) h = 0 := by
  simp [n13_Z_succ]

/-- **Touching the axis or not**, from a height `a + 1`: for `h = 0` the tails that do not touch
the axis are the tails between the heights `1` and `ν + 1`, that is those of `ν` one unit
lower. -/
lemma n13_Z_split_succ (n : ℕ) (p : Bool) (a : ℕ) :
    n13_Z q (ν + 1) (π + 1) b false n p (a + 1) 0 = n13_Z q (ν + 1) (π + 1) b true n p (a + 1) 0 +
      if 1 ≤ b then n13_Z q ν π (b - 1) false n p a 0 else 0 := by
  induction n generalizing p a with
  | zero =>
    simp only [n13_Z_zero]
    by_cases hb : 1 ≤ b
    · by_cases hab : a + 1 = b
      · subst hab
        simp
      · have : ¬ a = b - 1 := by omega
        simp [hab, this]
    · have : ¬ a + 1 = b := by omega
      simp [this, hb]
  | succ n ih =>
    have e1 : ∀ f : Bool, (f && decide (a + 1 ≠ 0)) = f := by intro f; simp
    have e2 : n13_Z q (ν + 1) (π + 1) b false n false a 0 =
        n13_Z q (ν + 1) (π + 1) b true n false a 0 +
          if 1 ≤ b ∧ 0 < a then n13_Z q ν π (b - 1) false n false (a - 1) 0 else 0 := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [n13_Z_flag_zero q _ _ b true]
        simp
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [ih false a]
        simp
    rw [n13_Z_succ, n13_Z_succ, e1, e1, ih true (a + 1), Nat.add_sub_cancel, e2]
    have c1 : (a + 1 + 1 ≤ ν + 1) = (a + 1 ≤ ν) := propext (by omega)
    have c2 : (0 < a + 1 ∧ (p = true → a + 1 ≤ π + 1)) = (p = true → a ≤ π) :=
      propext ⟨fun h hp ↦ by have := h.2 hp; omega, fun h ↦ ⟨by omega, fun hp ↦ by
        have := h hp; omega⟩⟩
    have c3 : ¬ (a + 1 = 0 ∧ 0 < 0) := by omega
    simp only [c1, c2]
    rw [ite_eq_right c3]
    have hD : (p = true → a ≤ π) = True ∨ (p = true → a ≤ π) = False := by
      by_cases hD : (p = true → a ≤ π)
      · exact Or.inl (eq_true hD)
      · exact Or.inr (eq_false hD)
    by_cases hb : 1 ≤ b
    · rw [ite_eq_left hb, ite_eq_left hb, n13_Z_succ, Bool.false_and,
        ite_eq_right (show ¬ (a = 0 ∧ 0 < 0) by omega)]
      by_cases hU : a + 1 ≤ ν <;> rcases hD with hD | hD <;> by_cases ha : 0 < a <;>
        simp only [hU, hD, ha, hb, ite_true, ite_false, and_self, and_true, and_false,
          map_add, mul_add, add_zero] <;> ring
    · simp only [hb, ite_false, add_zero, false_and]

/-- **Touching the axis or not**: for `h = 0` the tails that do not touch the axis are the tails
between the heights `1` and `ν + 1`. -/
lemma n13_Z_split (n : ℕ) (p : Bool) (a : ℕ) :
    n13_Z q (ν + 1) (π + 1) b false n p a 0 = n13_Z q (ν + 1) (π + 1) b true n p a 0 +
      if 1 ≤ a ∧ 1 ≤ b then n13_Z q ν π (b - 1) false n p (a - 1) 0 else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [n13_Z_flag_zero q _ _ b true]
    simp
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [n13_Z_split_succ]
    simp

/-! ## The contraction: the series of the contracted paths -/

/-- The tails that do not start with a SE step (heights `≤ ν`, no bound on the peaks). -/
noncomputable def n13_ZU (q : R) (ν b : ℕ) (f : Bool) : ℕ → ℕ → ℕ → R⟦X⟧
  | 0, a, h => if a = b ∧ h = 0 ∧ (f = true → a = 0) then 1 else 0
  | n + 1, a, h =>
    (if a + 1 ≤ ν then rescale q (n13_Z q ν ν b (f && decide (a ≠ 0)) n true (a + 1) h) else 0) +
    (if a = 0 ∧ 0 < h then rescale q (n13_Z q ν ν b false n false 0 (h - 1)) else 0)

lemma n13_Z_eq_ZU_zero (f p : Bool) (a h : ℕ) :
    n13_Z q ν ν b f 0 p a h = n13_ZU q ν b f 0 a h := by
  rw [n13_Z_zero, n13_ZU]

lemma n13_Z_eq_ZU_succ (f p : Bool) (n a h : ℕ) :
    n13_Z q ν ν b f (n + 1) p a h = n13_ZU q ν b f (n + 1) a h +
      if 0 < a ∧ (p = true → a ≤ ν) then
        (if p = true then X else 1) * rescale q (n13_Z q ν ν b f n false (a - 1) h) else 0 := by
  rw [n13_Z_succ, n13_ZU]
  ring

/-- `1` if the end `b` is at the top height `μ + 1`, else `0`. -/
def n13_be (μ b : ℕ) : ℕ := if b = μ + 1 then 1 else 0

lemma n13_be_le (μ b : ℕ) : n13_be μ b ≤ 1 := by
  rw [n13_be]; split_ifs <;> omega

/-- The series of the multisets of positions of the inserted peaks times the series of the
contracted tails (heights `≤ μ + 1`, peaks `≤ μ`): the positions at the height `μ + 1` (the
first one if `a = μ + 1`, the last one if `b = μ + 1`) are not admissible. -/
noncomputable def n13_C (q : R) (μ b : ℕ) (f : Bool) (n : ℕ) (p : Bool) (a h : ℕ) : R⟦X⟧ :=
  (if a = μ + 1 then rescale q (multisetSeries q (n - n13_be μ b))
    else multisetSeries q (n + 1 - n13_be μ b)) * n13_Z q (μ + 1) μ b f n p a h

variable (μ : ℕ)

lemma n13_C_flag (f : Bool) (n : ℕ) (p : Bool) (a h : ℕ) :
    n13_C q μ b (f && decide (a ≠ 0)) n p a h = n13_C q μ b f n p a h := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [n13_C, n13_C, n13_Z_flag_zero, n13_Z_flag_zero q _ _ b f]
  · rw [show (f && decide (a ≠ 0)) = f by simp [ha.ne']]

lemma n13_C_zero_p (f p : Bool) (a h : ℕ) : n13_C q μ b f 0 p a h = n13_C q μ b f 0 false a h := by
  rw [n13_C, n13_C, n13_Z_zero, n13_Z_zero]

/-- Away from the top height, or after a NE step, the factor is the series of the multisets on
`n + 1 − [b = μ + 1]` positions. -/
lemma n13_C_eq (f : Bool) (n : ℕ) (p : Bool) (a h : ℕ) (hp : a ≠ μ + 1 ∨ p = true) :
    n13_C q μ b f n p a h =
      multisetSeries q (n + 1 - n13_be μ b) * n13_Z q (μ + 1) μ b f n p a h := by
  by_cases ha : a = μ + 1
  · have hp' : p = true := by tauto
    subst ha hp'
    cases n with
    | zero =>
      rw [n13_C, ite_eq_left rfl, n13_Z_zero]
      by_cases hb : b = μ + 1
      · simp [n13_be, hb, multisetSeries_zero]
      · rw [ite_eq_right (fun h ↦ hb h.1.symm), mul_zero, mul_zero]
    | succ n => rw [n13_C, n13_Z_top, mul_zero, mul_zero]
  · rw [n13_C, ite_eq_right ha]

lemma n13_multisetSeries_succ (c : ℕ) :
    multisetSeries q (c + 1) = X * multisetSeries q (c + 1) + rescale q (multisetSeries q c) := by
  linear_combination one_sub_X_mul_multisetSeries q c

lemma n13_C_zero (f p : Bool) (a h : ℕ) (ha : a ≤ μ + 1) :
    n13_C q μ b f 0 p a h = (if a < μ + 1 then X * n13_C q μ b f 0 p a h else 0) +
      n13_Z q (μ + 1) μ b f 0 p a h := by
  rcases ha.lt_or_eq with hlt | rfl
  · rw [ite_eq_left hlt, n13_C, ite_eq_right hlt.ne]
    by_cases hb : b = μ + 1
    · rw [n13_Z_zero, ite_eq_right (fun h ↦ hlt.ne (h.1.trans hb)), mul_zero, mul_zero, add_zero]
    · have : n13_be μ b = 0 := by simp [n13_be, hb]
      rw [this]
      have h1 := n13_multisetSeries_succ q 0
      rw [multisetSeries_zero, map_one] at h1
      linear_combination n13_Z q (μ + 1) μ b f 0 p a h * h1
  · rw [ite_eq_right (lt_irrefl _), n13_C, ite_eq_left rfl, Nat.zero_sub, multisetSeries_zero,
      map_one, one_mul, zero_add]

lemma n13_C_succ_false (f : Bool) (n a h : ℕ) (ha : a ≤ μ + 1) :
    n13_C q μ b f (n + 1) false a h =
      (if a < μ + 1 then X * n13_C q μ b f (n + 1) false a h else 0) +
        ((if a + 1 ≤ μ + 1 then
            rescale q (n13_C q μ b (f && decide (a ≠ 0)) n true (a + 1) h) else 0) +
          (if 0 < a then rescale q (n13_C q μ b f n false (a - 1) h) else 0) +
          (if a = 0 ∧ 0 < h then rescale q (n13_C q μ b false n false 0 (h - 1)) else 0)) := by
  have hbe := n13_be_le μ b
  rcases ha.lt_or_eq with hlt | rfl
  · rw [ite_eq_left hlt, n13_C_eq q b μ _ n true (a + 1) h (Or.inr rfl),
      n13_C_eq q b μ _ n false (a - 1) h (Or.inl (by omega)),
      n13_C_eq q b μ _ n false 0 (h - 1) (Or.inl (by omega)),
      n13_C_eq q b μ _ (n + 1) false a h (Or.inl hlt.ne), n13_Z_succ,
      show n + 1 + 1 - n13_be μ b = n + 1 - n13_be μ b + 1 by omega]
    have hG := n13_multisetSeries_succ q (n + 1 - n13_be μ b)
    simp only [Bool.false_eq_true, false_imp_iff, and_true, ite_false, one_mul, map_mul]
    set G := multisetSeries q (n + 1 - n13_be μ b + 1)
    set G' := rescale q (multisetSeries q (n + 1 - n13_be μ b))
    have key : ∀ W : R⟦X⟧, G * W = X * (G * W) + G' * W := fun W ↦ by
      linear_combination W * hG
    conv_lhs => rw [key]
    split_ifs <;> ring
  · rw [ite_eq_right (lt_irrefl _), n13_C, ite_eq_left rfl, n13_Z_succ,
      n13_C_eq q b μ _ n false (μ + 1 - 1) h (Or.inl (by omega))]
    simp

lemma n13_C_succ_true (f : Bool) (n a h : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ μ + 1) :
    n13_C q μ b f (n + 1) true a h =
      (if a < μ + 1 then X * n13_C q μ b f (n + 1) false a h else 0) +
        (if a + 1 ≤ μ + 1 then rescale q (n13_C q μ b f n true (a + 1) h) else 0) := by
  have hbe := n13_be_le μ b
  rcases ha.lt_or_eq with hlt | rfl
  · have e1 : (f && decide (a ≠ 0)) = f := by
      have : a ≠ 0 := by omega
      simp [this]
    have c1 : 0 < a ∧ (true = true → a ≤ μ) := ⟨ha1, fun _ ↦ by omega⟩
    have c2 : 0 < a ∧ (false = true → a ≤ μ) := ⟨ha1, fun h ↦ by simp at h⟩
    have c3 : ¬ (a = 0 ∧ 0 < h) := by omega
    rw [ite_eq_left hlt, n13_C_eq q b μ _ n true (a + 1) h (Or.inr rfl),
      n13_C_eq q b μ _ (n + 1) false a h (Or.inl hlt.ne),
      n13_C_eq q b μ _ (n + 1) true a h (Or.inl hlt.ne), n13_Z_succ, n13_Z_succ, e1,
      show n + 1 + 1 - n13_be μ b = n + 1 - n13_be μ b + 1 by omega, ite_eq_left c1,
      ite_eq_left c2, ite_eq_right c3, ite_eq_left (show a + 1 ≤ μ + 1 by omega)]
    have hG := n13_multisetSeries_succ q (n + 1 - n13_be μ b)
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, map_mul, add_zero,
      show a + 1 ≤ μ + 1 from by omega]
    linear_combination rescale q (n13_Z q (μ + 1) μ b f n true (a + 1) h) * hG
  · rw [n13_C, n13_Z_top, mul_zero, ite_eq_right (lt_irrefl _), ite_eq_right (by omega), add_zero]

lemma n13_coeff_X_mul (t : ℕ) (F : R⟦X⟧) :
    coeff t (X * F) = if t = 0 then 0 else coeff (t - 1) F := by
  cases t <;> simp [coeff_succ_X_mul]

lemma n13_coeff_base (t : ℕ) (P : Prop) [Decidable P] :
    coeff t (if P then (1 : R⟦X⟧) else 0) = if P ∧ t = 0 then 1 else 0 := by
  split_ifs with h1 h2 h2 <;> simp_all [coeff_one]

lemma n13_C_coeff_false (f : Bool) (n a h t : ℕ) (ha : a ≤ μ + 1) (ht : 2 * t ≤ n + 1) :
    coeff t (n13_C q μ b f (n + 1 - 2 * t) false a h) =
      (if a < μ + 1 ∧ 1 ≤ t then coeff (t - 1) (n13_C q μ b f (n + 1 - 2 * t) false a h)
        else 0) +
      (if 2 * t ≤ n then q ^ t *
        ((if a + 1 ≤ μ + 1 then
            coeff t (n13_C q μ b (f && decide (a ≠ 0)) (n - 2 * t) true (a + 1) h) else 0) +
          (if 0 < a then coeff t (n13_C q μ b f (n - 2 * t) false (a - 1) h) else 0) +
          (if a = 0 ∧ 0 < h then coeff t (n13_C q μ b false (n - 2 * t) false 0 (h - 1)) else 0))
        else 0) := by
  by_cases h2 : 2 * t ≤ n
  · rw [ite_eq_left h2, show n + 1 - 2 * t = (n - 2 * t) + 1 by omega]
    conv_lhs => rw [n13_C_succ_false q b μ f _ a h ha]
    rw [map_add, map_add, map_add]
    congr 1
    · split_ifs with h3 h4 h4
      · rw [n13_coeff_X_mul, ite_eq_right (by omega)]
      · rw [n13_coeff_X_mul, ite_eq_left (by omega)]
      · omega
      · rw [map_zero]
    · rw [mul_add, mul_add]
      congr 1
      · congr 1
        · split_ifs
          · rw [coeff_rescale]
          · rw [map_zero, mul_zero]
        · split_ifs
          · rw [coeff_rescale]
          · rw [map_zero, mul_zero]
      · split_ifs
        · rw [coeff_rescale]
        · rw [map_zero, mul_zero]
  · have ht0 : n + 1 - 2 * t = 0 := by omega
    have ht1 : ¬ t = 0 := by omega
    rw [ite_eq_right h2, add_zero, ht0]
    conv_lhs => rw [n13_C_zero q b μ f false a h ha]
    rw [map_add, n13_Z_zero, n13_coeff_base, ite_eq_right
      (show ¬ ((a = b ∧ h = 0 ∧ (f = true → a = 0)) ∧ t = 0) from fun h ↦ ht1 h.2), add_zero]
    split_ifs with h3 h4 h4
    · rw [n13_coeff_X_mul, ite_eq_right ht1]
    · omega
    · omega
    · rw [map_zero]

lemma n13_C_coeff_true (f : Bool) (n a h t : ℕ) (ha1 : 1 ≤ a) (ha : a ≤ μ + 1)
    (ht : 2 * t ≤ n + 1) :
    coeff t (n13_C q μ b f (n + 1 - 2 * t) true a h) =
      (if a < μ + 1 ∧ 1 ≤ t then coeff (t - 1) (n13_C q μ b f (n + 1 - 2 * t) false a h)
        else 0) +
      (if 2 * t ≤ n then q ^ t *
        (if a + 1 ≤ μ + 1 then coeff t (n13_C q μ b f (n - 2 * t) true (a + 1) h) else 0)
        else 0) := by
  by_cases h2 : 2 * t ≤ n
  · rw [ite_eq_left h2, show n + 1 - 2 * t = (n - 2 * t) + 1 by omega]
    conv_lhs => rw [n13_C_succ_true q b μ f _ a h ha1 ha]
    rw [map_add]
    congr 1
    · split_ifs with h3 h4 h4
      · rw [n13_coeff_X_mul, ite_eq_right (by omega)]
      · rw [n13_coeff_X_mul, ite_eq_left (by omega)]
      · omega
      · rw [map_zero]
    · split_ifs
      · rw [coeff_rescale]
      · rw [map_zero, mul_zero]
  · have ht0 : n + 1 - 2 * t = 0 := by omega
    have ht1 : ¬ t = 0 := by omega
    rw [ite_eq_right h2, add_zero, ht0, n13_C_zero_p]
    conv_lhs => rw [n13_C_zero q b μ f false a h ha]
    rw [map_add, n13_Z_zero, n13_coeff_base, ite_eq_right
      (show ¬ ((a = b ∧ h = 0 ∧ (f = true → a = 0)) ∧ t = 0) from fun h ↦ ht1 h.2), add_zero]
    split_ifs with h3 h4 h4
    · rw [n13_coeff_X_mul, ite_eq_right ht1]
    · omega
    · omega
    · rw [map_zero]

/-- **The contraction.** For the tails with heights `≤ μ + 1`: the coefficient of `zᵗ` (`t`
peaks) is `q^{t²}` times the coefficient of `zᵗ` in the series of the multisets of positions
times the series of the contracted tails of `n − 2t` steps (peaks `≤ μ`); the same for the tails
after a NE step that do not start with a SE step. -/
theorem n13_contract (n : ℕ) :
    (∀ (f : Bool) (t a h : ℕ), a ≤ μ + 1 →
      coeff t (n13_Z q (μ + 1) (μ + 1) b f n false a h) =
        if 2 * t ≤ n then q ^ t ^ 2 * coeff t (n13_C q μ b f (n - 2 * t) false a h) else 0) ∧
    (∀ (f : Bool) (t a h : ℕ), 1 ≤ a → a ≤ μ + 1 →
      coeff t (n13_ZU q (μ + 1) b f n a h) =
        if 2 * t ≤ n then q ^ t ^ 2 * coeff t (n13_C q μ b f (n - 2 * t) true a h) else 0) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  cases n with
  | zero =>
    have base : ∀ (f p : Bool) (t a h : ℕ), a ≤ μ + 1 →
        coeff t (if a = b ∧ h = 0 ∧ (f = true → a = 0) then (1 : R⟦X⟧) else 0) =
          if 2 * t ≤ 0 then q ^ t ^ 2 * coeff t (n13_C q μ b f (0 - 2 * t) p a h) else 0 := by
      intro f p t a h ha
      cases t with
      | zero =>
        have h1 := congrArg (coeff 0) (n13_C_zero q b μ f p a h ha)
        rw [map_add, n13_Z_zero] at h1
        have h2 : coeff 0 (if a < μ + 1 then X * n13_C q μ b f 0 p a h else 0) = 0 := by
          split_ifs <;> simp
        rw [h2, zero_add] at h1
        simp [h1]
      | succ t =>
        rw [ite_eq_right (show ¬ 2 * (t + 1) ≤ 0 by omega), n13_coeff_base,
          ite_eq_right (fun h ↦ by omega)]
    exact ⟨fun f t a h ha ↦ by rw [n13_Z_zero]; exact base f false t a h ha,
      fun f t a h _ ha ↦ by rw [n13_ZU]; exact base f true t a h ha⟩
  | succ n₁ =>
    have star : ∀ (f : Bool) (t a h : ℕ), a + 1 ≤ μ + 1 →
        coeff t (n13_Z q (μ + 1) (μ + 1) b f n₁ true (a + 1) h) =
          (if 2 * t ≤ n₁ then
            q ^ t ^ 2 * coeff t (n13_C q μ b f (n₁ - 2 * t) true (a + 1) h) else 0) +
          (if 1 ≤ t ∧ 2 * t ≤ n₁ + 1 then q ^ (t - 1) * (q ^ (t - 1) ^ 2 *
            coeff (t - 1) (n13_C q μ b f (n₁ + 1 - 2 * t) false a h)) else 0) := by
      intro f t a h ha
      cases n₁ with
      | zero =>
        rw [n13_Z_eq_ZU_zero, (IH 0 (by omega)).2 f t (a + 1) h (by omega) ha,
          ite_eq_right (show ¬ (1 ≤ t ∧ 2 * t ≤ 0 + 1) by omega), add_zero]
      | succ n₂ =>
        rw [n13_Z_eq_ZU_succ, map_add, (IH (n₂ + 1) (by omega)).2 f t (a + 1) h (by omega) ha,
          ite_eq_left (show 0 < a + 1 ∧ (true = true → a + 1 ≤ μ + 1) from
            ⟨by omega, fun _ ↦ ha⟩), ite_eq_left (show true = true from rfl), n13_coeff_X_mul,
          Nat.add_sub_cancel]
        congr 1
        cases t with
        | zero => simp
        | succ t =>
          rw [ite_eq_right (show ¬ t + 1 = 0 by omega), Nat.add_sub_cancel, coeff_rescale,
            (IH n₂ (by omega)).1 f t a h (by omega)]
          by_cases h2 : 2 * t ≤ n₂
          · rw [ite_eq_left h2,
              ite_eq_left (show 1 ≤ t + 1 ∧ 2 * (t + 1) ≤ n₂ + 1 + 1 by omega),
              show n₂ + 1 + 1 - 2 * (t + 1) = n₂ - 2 * t by omega]
          · rw [ite_eq_right h2,
              ite_eq_right (show ¬ (1 ≤ t + 1 ∧ 2 * (t + 1) ≤ n₂ + 1 + 1) by omega), mul_zero]
    have hZU : ∀ (f : Bool) (t a h : ℕ), a ≤ μ + 1 →
        coeff t (n13_ZU q (μ + 1) b f (n₁ + 1) a h) =
          (if a + 1 ≤ μ + 1 then q ^ t *
            ((if 2 * t ≤ n₁ then q ^ t ^ 2 *
                coeff t (n13_C q μ b (f && decide (a ≠ 0)) (n₁ - 2 * t) true (a + 1) h) else 0) +
              (if 1 ≤ t ∧ 2 * t ≤ n₁ + 1 then q ^ (t - 1) * (q ^ (t - 1) ^ 2 *
                coeff (t - 1) (n13_C q μ b f (n₁ + 1 - 2 * t) false a h)) else 0)) else 0) +
          (if a = 0 ∧ 0 < h then q ^ t * (if 2 * t ≤ n₁ then q ^ t ^ 2 *
            coeff t (n13_C q μ b false (n₁ - 2 * t) false 0 (h - 1)) else 0) else 0) := by
      intro f t a h ha
      rw [n13_ZU, map_add]
      congr 1
      · by_cases h1 : a + 1 ≤ μ + 1
        · rw [ite_eq_left h1, ite_eq_left h1, coeff_rescale, star _ t a h h1, n13_C_flag]
        · rw [ite_eq_right h1, ite_eq_right h1, map_zero]
      · by_cases h1 : a = 0 ∧ 0 < h
        · rw [ite_eq_left h1, ite_eq_left h1, coeff_rescale,
            (IH n₁ (by omega)).1 false t 0 (h - 1) (by omega)]
        · rw [ite_eq_right h1, ite_eq_right h1, map_zero]
    constructor
    · intro f t a h ha
      rw [n13_Z_eq_ZU_succ, map_add, hZU f t a h ha]
      have hD : coeff t (if 0 < a ∧ (false = true → a ≤ μ + 1) then
          (if false = true then X else 1) *
            rescale q (n13_Z q (μ + 1) (μ + 1) b f n₁ false (a - 1) h) else 0) =
          if 0 < a then q ^ t * (if 2 * t ≤ n₁ then q ^ t ^ 2 *
            coeff t (n13_C q μ b f (n₁ - 2 * t) false (a - 1) h) else 0) else 0 := by
        by_cases h0 : 0 < a
        · rw [ite_eq_left (show 0 < a ∧ (false = true → a ≤ μ + 1) from
            ⟨h0, fun h ↦ by simp at h⟩), ite_eq_left h0,
            ite_eq_right (show ¬ (false = true) by simp), one_mul, coeff_rescale,
            (IH n₁ (by omega)).1 f t (a - 1) h (by omega)]
        · rw [ite_eq_right (show ¬ (0 < a ∧ (false = true → a ≤ μ + 1)) from fun h ↦ h0 h.1),
            ite_eq_right h0, map_zero]
      rw [hD]
      by_cases h1 : 2 * t ≤ n₁ + 1
      · rw [ite_eq_left h1, n13_C_coeff_false q b μ f n₁ a h t ha h1]
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · have e1 : (a < μ + 1 ∧ 1 ≤ 0) = False := eq_false (by omega)
          have e2 : (1 ≤ 0 ∧ 2 * 0 ≤ n₁ + 1) = False := eq_false (by omega)
          have e3 : (2 * 0 ≤ n₁) = True := eq_true (by omega)
          simp only [e1, e2, e3, ite_true, ite_false, pow_zero, one_mul, add_zero, zero_add,
            show (0 : ℕ) ^ 2 = 0 from rfl]
          ring
        · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          have e1 : (a < μ + 1 ∧ 1 ≤ t + 1) = (a + 1 ≤ μ + 1) := propext (by omega)
          have e2 : (1 ≤ t + 1 ∧ 2 * (t + 1) ≤ n₁ + 1) = True := eq_true ⟨by omega, h1⟩
          simp only [e1, e2, Nat.add_sub_cancel, ite_true]
          rcases Classical.propComplete (a + 1 ≤ μ + 1) with hU | hU <;>
            rcases Classical.propComplete (a = 0 ∧ 0 < h) with hH | hH <;>
            rcases Classical.propComplete (0 < a) with hDp | hDp <;>
            rcases Classical.propComplete (2 * (t + 1) ≤ n₁) with h2 | h2 <;>
            simp only [hU, hH, hDp, h2, ite_true, ite_false, add_zero, zero_add, mul_zero] <;>
            ring
      · rw [ite_eq_right h1]
        simp only [show ¬ 2 * t ≤ n₁ by omega, show ¬ (1 ≤ t ∧ 2 * t ≤ n₁ + 1) by omega,
          ite_false, add_zero, mul_zero, ite_self]
    · intro f t a h ha1 ha
      have e0 : (f && decide (a ≠ 0)) = f := by
        have : a ≠ 0 := by omega
        simp [this]
      rw [hZU f t a h ha, e0, ite_eq_right (show ¬ (a = 0 ∧ 0 < h) by omega), add_zero]
      by_cases h1 : 2 * t ≤ n₁ + 1
      · rw [ite_eq_left h1, n13_C_coeff_true q b μ f n₁ a h t ha1 ha h1]
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · have e1 : (a < μ + 1 ∧ 1 ≤ 0) = False := eq_false (by omega)
          have e2 : (1 ≤ 0 ∧ 2 * 0 ≤ n₁ + 1) = False := eq_false (by omega)
          have e3 : (2 * 0 ≤ n₁) = True := eq_true (by omega)
          simp only [e1, e2, e3, ite_true, ite_false, pow_zero, one_mul, add_zero, zero_add,
            show (0 : ℕ) ^ 2 = 0 from rfl]
        · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          have e1 : (a < μ + 1 ∧ 1 ≤ t + 1) = (a + 1 ≤ μ + 1) := propext (by omega)
          have e2 : (1 ≤ t + 1 ∧ 2 * (t + 1) ≤ n₁ + 1) = True := eq_true ⟨by omega, h1⟩
          simp only [e1, e2, Nat.add_sub_cancel, ite_true]
          rcases Classical.propComplete (a + 1 ≤ μ + 1) with hU | hU <;>
            rcases Classical.propComplete (2 * (t + 1) ≤ n₁) with h2 | h2 <;>
            simp only [hU, h2, ite_true, ite_false, add_zero, zero_add, mul_zero] <;> ring
      · rw [ite_eq_right h1]
        simp only [show ¬ 2 * t ≤ n₁ by omega, show ¬ (1 ≤ t ∧ 2 * t ≤ n₁ + 1) by omega,
          ite_false, add_zero, mul_zero, ite_self]

/-! ## The contracted paths as paths of `μ` -/

/-- A tail of the contracted kind that ends below the top cannot be at the top after a NE
step. -/
lemma n13_Z_top_low (hb : b ≤ μ) (f : Bool) (n h : ℕ) :
    n13_Z q (μ + 1) μ b f n true (μ + 1) h = 0 := by
  cases n with
  | zero => rw [n13_Z_zero, ite_eq_right (fun h ↦ by omega)]
  | succ n => exact n13_Z_top q b μ f n h

/-- Below the top at both ends the contracted tails are the tails of `μ`. -/
lemma n13_Z_low (hb : b ≤ μ) (f : Bool) (n : ℕ) (p : Bool) (a h : ℕ) (ha : a ≤ μ) :
    n13_Z q (μ + 1) μ b f n p a h = n13_Z q μ μ b f n p a h := by
  induction n generalizing f p a h with
  | zero => rw [n13_Z_zero, n13_Z_zero]
  | succ n ih =>
    rw [n13_Z_succ, n13_Z_succ, ih f false (a - 1) h (by omega),
      ih false false 0 (h - 1) (by omega)]
    congr 2
    rcases ha.lt_or_eq with hlt | rfl
    · rw [ite_eq_left (show a + 1 ≤ μ + 1 by omega), ite_eq_left (show a + 1 ≤ μ by omega),
        ih _ true (a + 1) h (by omega)]
    · rw [ite_eq_left (le_refl _), ite_eq_right (show ¬ a + 1 ≤ a by omega),
        n13_Z_top_low q b a hb, map_zero]

/-- A contracted tail that ends at the top ends with a NE step. -/
lemma n13_Z_strip_right (f : Bool) (n : ℕ) (p : Bool) (a h : ℕ) (ha : a ≤ μ) :
    n13_Z q (μ + 1) μ (μ + 1) f (n + 1) p a h = n13_Z q μ μ μ f n p a h := by
  induction n generalizing f p a h with
  | zero =>
    rw [n13_Z_succ, n13_Z_zero, n13_Z_zero, n13_Z_zero, n13_Z_zero,
      ite_eq_left (show a + 1 ≤ μ + 1 by omega),
      ite_eq_right (show ¬ (a - 1 = μ + 1 ∧ h = 0 ∧ (f = true → a - 1 = 0)) from
        fun h ↦ by omega),
      ite_eq_right (show ¬ ((0 : ℕ) = μ + 1 ∧ h - 1 = 0 ∧ (false = true → (0 : ℕ) = 0)) from
        fun h ↦ by omega)]
    simp only [map_zero, mul_zero, ite_self, add_zero]
    have e : (a + 1 = μ + 1 ∧ h = 0 ∧ ((f && decide (a ≠ 0)) = true → a + 1 = 0)) ↔
        (a = μ ∧ h = 0 ∧ (f = true → a = 0)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun hf ↦ ?_⟩
        by_contra h0
        have := h3 (by simp [hf, h0])
        omega
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun hf ↦ ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        exact absurd (h3 hf.1) hf.2
    by_cases hc : a = μ ∧ h = 0 ∧ (f = true → a = 0)
    · rw [ite_eq_left (e.2 hc), ite_eq_left hc, map_one]
    · rw [ite_eq_right (fun h ↦ hc (e.1 h)), ite_eq_right hc, map_zero]
  | succ n ih =>
    rw [n13_Z_succ]
    conv_rhs => rw [n13_Z_succ]
    rw [ih f false (a - 1) h (by omega), ih false false 0 (h - 1) (by omega)]
    congr 2
    rcases ha.lt_or_eq with hlt | rfl
    · rw [ite_eq_left (show a + 1 ≤ μ + 1 by omega), ite_eq_left (show a + 1 ≤ μ by omega),
        ih _ true (a + 1) h (by omega)]
    · rw [ite_eq_left (le_refl _), ite_eq_right (show ¬ a + 1 ≤ a by omega), n13_Z_top, map_zero]

/-- A contracted tail that starts at the top starts with a SE step. -/
lemma n13_Z_strip_left (f : Bool) (n h : ℕ) :
    n13_Z q (μ + 1) μ b f (n + 1) false (μ + 1) h =
      rescale q (n13_Z q (μ + 1) μ b f n false μ h) := by
  rw [n13_Z_succ, ite_eq_right (show ¬ μ + 1 + 1 ≤ μ + 1 by omega),
    ite_eq_left (show 0 < μ + 1 ∧ (false = true → μ + 1 ≤ μ) from
      ⟨by omega, fun h ↦ by simp at h⟩),
    ite_eq_right (show ¬ (false = true) by simp),
    ite_eq_right (show ¬ (μ + 1 = 0 ∧ 0 < h) by omega), Nat.add_sub_cancel]
  ring

/-! ## The paths that touch the axis: the recurrence in `ν` -/

/-- The generating function of the Bressoud paths of `L` steps from height `a` to height `b`
with heights `≤ ν` that touch the axis, with `h` horizontal steps and `t` peaks, by the sum of
the `x`-coordinates of the peaks. -/
noncomputable def n13_T (q : R) (ν a b L h t : ℕ) : R :=
  coeff t (n13_Z q ν ν b true L false a h)

/-- The coefficients of the contracted paths that touch the axis. -/
lemma n13_Zs_coeff (a n h t : ℕ) (ha : a ≤ μ + 1) (hb : b ≤ μ + 1) :
    coeff t (n13_Z q (μ + 1) μ b true n false a h) =
      if n13_be μ a + n13_be μ b ≤ n then q ^ (n13_be μ a * t) *
        n13_T q μ (min a μ) (min b μ) (n - n13_be μ a - n13_be μ b) h t else 0 := by
  rcases ha.lt_or_eq with hlt | rfl
  · have ea : n13_be μ a = 0 := by simp [n13_be]; omega
    have ea' : min a μ = a := by omega
    rw [ea, ea', zero_mul, pow_zero, one_mul, zero_add, Nat.sub_zero]
    rcases hb.lt_or_eq with hlt' | rfl
    · have eb : n13_be μ b = 0 := by simp [n13_be]; omega
      have eb' : min b μ = b := by omega
      rw [eb, eb', ite_eq_left (Nat.zero_le _), Nat.sub_zero, n13_T,
        n13_Z_low q b μ (by omega) _ _ _ _ _ (by omega)]
    · have eb : n13_be μ (μ + 1) = 1 := by simp [n13_be]
      have eb' : min (μ + 1) μ = μ := by omega
      rw [eb, eb']
      cases n with
      | zero =>
        rw [ite_eq_right (by omega), n13_Z_zero, ite_eq_right (fun h ↦ by omega), map_zero]
      | succ n =>
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, n13_T,
          n13_Z_strip_right q μ _ _ _ _ _ (by omega)]
  · have ea : n13_be μ (μ + 1) = 1 := by simp [n13_be]
    have ea' : min (μ + 1) μ = μ := by omega
    rw [ea, ea', one_mul]
    cases n with
    | zero =>
      rw [ite_eq_right (by omega), n13_Z_zero,
        ite_eq_right (show ¬ (μ + 1 = b ∧ h = 0 ∧ (true = true → μ + 1 = 0)) from
          fun h ↦ absurd (h.2.2 rfl) (by omega)), map_zero]
    | succ n =>
      rw [n13_Z_strip_left, coeff_rescale, Nat.add_sub_cancel]
      rcases hb.lt_or_eq with hlt' | rfl
      · have eb : n13_be μ b = 0 := by simp [n13_be]; omega
        have eb' : min b μ = b := by omega
        rw [eb, eb', ite_eq_left (by omega), Nat.sub_zero, n13_T,
          n13_Z_low q b μ (by omega) _ _ _ _ _ (le_refl _)]
      · have eb : n13_be μ (μ + 1) = 1 := by simp [n13_be]
        rw [eb, ea']
        cases n with
        | zero =>
          rw [ite_eq_right (by omega), n13_Z_zero, ite_eq_right (fun h ↦ by omega), map_zero,
            mul_zero]
        | succ n =>
          rw [ite_eq_left (by omega), Nat.add_sub_cancel, n13_T,
            n13_Z_strip_right q μ _ _ _ _ _ (le_refl _)]

/-- The coefficients of the series of the multisets of admissible positions. -/
lemma n13_G_coeff (a n j : ℕ) (hn : n13_be μ a + n13_be μ b ≤ n) :
    coeff j (if a = μ + 1 then rescale q (multisetSeries q (n - n13_be μ b))
      else multisetSeries q (n + 1 - n13_be μ b)) =
      q ^ (n13_be μ a * j) * qChoose q (j + (n - n13_be μ a - n13_be μ b)) j := by
  have hbe := n13_be_le μ b
  by_cases ha : a = μ + 1
  · have ea : n13_be μ a = 1 := by simp [n13_be, ha]
    rw [ea] at hn ⊢
    rw [ite_eq_left ha, coeff_rescale, coeff_multisetSeries,
      show n - n13_be μ b = (n - 1 - n13_be μ b) + 1 by omega, qMultichoose_succ, one_mul]
  · have ea : n13_be μ a = 0 := by simp [n13_be, ha]
    rw [ea] at hn ⊢
    rw [ite_eq_right ha, coeff_multisetSeries,
      show n + 1 - n13_be μ b = (n - 0 - n13_be μ b) + 1 by omega, qMultichoose_succ, zero_mul,
      pow_zero, one_mul]

/-- **The recurrence in `ν` for the paths that touch the axis**: a path with heights `≤ μ + 1`
and `t` peaks is contracted to a path of `m = L − 2t − [a = μ + 1] − [b = μ + 1]` steps with
heights `≤ μ` (after its first step if `a = μ + 1` and its last step if `b = μ + 1` are
removed) and `t′ ≤ t` peaks, with the weight `q^{t² + [a = μ+1]t}·[t − t′ + m; t − t′]`. -/
theorem n13_T_rec (a b L h t : ℕ) (ha : a ≤ μ + 1) (hb : b ≤ μ + 1) :
    n13_T q (μ + 1) a b L h t = ∑ t' ∈ range (t + 1),
      if 2 * t + n13_be μ a + n13_be μ b ≤ L then
        q ^ (t ^ 2 + n13_be μ a * t) *
          qChoose q (t - t' + (L - 2 * t - n13_be μ a - n13_be μ b)) (t - t') *
          n13_T q μ (min a μ) (min b μ) (L - 2 * t - n13_be μ a - n13_be μ b) h t' else 0 := by
  rw [n13_T, (n13_contract q b μ L).1 true t a h ha]
  by_cases h2 : 2 * t ≤ L
  · rw [ite_eq_left h2, n13_C, mul_comm (ite _ _ _), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun t' ht' ↦ ?_
    rw [mem_range] at ht'
    rw [n13_Zs_coeff q b μ a _ h t' ha hb]
    dsimp only
    by_cases h3 : n13_be μ a + n13_be μ b ≤ L - 2 * t
    · rw [ite_eq_left h3, ite_eq_left (show 2 * t + n13_be μ a + n13_be μ b ≤ L by omega),
        n13_G_coeff q b μ a _ _ h3,
        show n13_be μ a * t = n13_be μ a * t' + n13_be μ a * (t - t') by
          rw [← Nat.mul_add]; congr 1; omega]
      ring
    · rw [ite_eq_right h3, ite_eq_right (show ¬ 2 * t + n13_be μ a + n13_be μ b ≤ L by omega),
        zero_mul, mul_zero]
  · rw [ite_eq_right h2]
    exact (sum_eq_zero fun t' _ ↦ ite_eq_right (by omega)).symm

/-- For `ν = 0` a path is a row of horizontal steps. -/
lemma n13_Z_axis (f : Bool) (L : ℕ) (p : Bool) (h : ℕ) :
    n13_Z q 0 0 0 f L p 0 h = if h = L then 1 else 0 := by
  induction L generalizing f p h with
  | zero => simp [n13_Z_zero]
  | succ L ih =>
    rw [n13_Z_succ, ite_eq_right (show ¬ 0 + 1 ≤ 0 by omega),
      ite_eq_right (show ¬ (0 < 0 ∧ (p = true → 0 ≤ 0)) from fun h ↦ by omega), ih, zero_add,
      zero_add]
    by_cases hh : h = L + 1
    · rw [ite_eq_left (show 0 = 0 ∧ 0 < h by omega), ite_eq_left (show h - 1 = L by omega),
        ite_eq_left hh, map_one]
    · rw [ite_eq_right hh]
      by_cases h0 : 0 < h
      · rw [ite_eq_left ⟨rfl, h0⟩, ite_eq_right (show ¬ h - 1 = L by omega), map_zero]
      · rw [ite_eq_right (fun h ↦ h0 h.2)]

lemma n13_T_zero (L h t : ℕ) : n13_T q 0 0 0 L h t = if h = L ∧ t = 0 then 1 else 0 := by
  rw [n13_T, n13_Z_axis, n13_coeff_base]

/-! ## All paths -/

/-- The generating function of all Bressoud paths of `L` steps from height `a` to height `b`
with heights `≤ ν`, with `h` horizontal steps and `t` peaks. -/
noncomputable def n13_A (q : R) (ν a b L h t : ℕ) : R :=
  coeff t (n13_Z q ν ν b false L false a h)

lemma n13_A_pos (a L h t : ℕ) (hh : 0 < h) : n13_A q ν a b L h t = n13_T q ν a b L h t := by
  rw [n13_A, n13_T, n13_Z_flag_pos q ν ν b true _ _ _ _ hh]

lemma n13_A_axis (b L h t : ℕ) : n13_A q ν 0 b L h t = n13_T q ν 0 b L h t := by
  rw [n13_A, n13_T, n13_Z_flag_zero q ν ν b true]

lemma n13_A_succ (a L t : ℕ) :
    n13_A q (ν + 1) a b L 0 t = n13_T q (ν + 1) a b L 0 t +
      if 1 ≤ a ∧ 1 ≤ b then n13_A q ν (a - 1) (b - 1) L 0 t else 0 := by
  rw [n13_A, n13_T, n13_Z_split, map_add]
  congr 1
  split_ifs
  · rfl
  · rw [map_zero]

end MockTheta.N13
