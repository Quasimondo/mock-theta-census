module

public import MockTheta.N13Fermi
import Mathlib.Tactic

/-!
# v271 Observation M112: the summands of Berkovich and Paule and Bressoud's paths

Words in the steps `U` (NE), `D` (SE, only from a height `> 0`) and `H` (horizontal, only on the
axis) with heights `≤ ν` (`n13_ok`); a peak is a vertex after a `U` and before a `D`
(`n13_npk`), the weight is the sum of the `x`-coordinates of the peaks (`n13_wt`).

`n13_observationM112`: for all `ν ≥ 1`, `0 ≤ s, b ≤ ν`, `L`, `h`: (a) the summands of
`F̃_{s,b}(L; q)` with `m_ν = h` add up to the generating function of the paths from `(0, ν − s)`
to `(L, ν − b)` with `h` horizontal steps; (b) for `s = ν` or `b = ν`, the same with `N₁ = t`
and `t` peaks.

The proof is not a bijection but a recursion in `ν`: the transfer recursion `n13_Z` of the
paths, the removal of all peaks (`n13_contract`, `n13_T_rec`), and the sum over `n₁` on the
other side (`n13_tsum_FR`, `n13_tsum_FE`).
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N13

variable {R : Type*} [CommRing R]

/-! ## Words -/

/-- The steps of a Bressoud path: `U` = NE, `D` = SE, `H` = horizontal. -/
inductive n13_Step
  | U | D | H
  deriving DecidableEq

instance n13_instFintypeStep : Fintype n13_Step :=
  ⟨{.U, .D, .H}, fun c ↦ by cases c <;> decide⟩

/-- `w` is a Bressoud path from height `a` with heights `≤ ν`: `D` only from a height `> 0`,
`H` only on the axis. (With both ends at heights `≤ ν` this is the same as: no peak higher
than `ν`.) -/
def n13_ok (ν : ℕ) : ℕ → List n13_Step → Bool
  | _, [] => true
  | a, .U :: w => decide (a + 1 ≤ ν) && n13_ok ν (a + 1) w
  | a, .D :: w => decide (0 < a) && n13_ok ν (a - 1) w
  | a, .H :: w => decide (a = 0) && n13_ok ν a w

/-- The height of the last vertex of the path `w` from height `a`. -/
def n13_end : ℕ → List n13_Step → ℕ
  | a, [] => a
  | a, .U :: w => n13_end (a + 1) w
  | a, .D :: w => n13_end (a - 1) w
  | a, .H :: w => n13_end a w

/-- The number of horizontal steps. -/
def n13_nH : List n13_Step → ℕ
  | [] => 0
  | .U :: w => n13_nH w
  | .D :: w => n13_nH w
  | .H :: w => n13_nH w + 1

/-- The number of peaks (vertices after a `U` and before a `D`); `p` says that the step before
`w` is a `U`. -/
def n13_npk : Bool → List n13_Step → ℕ
  | _, [] => 0
  | _, .U :: w => n13_npk true w
  | p, .D :: w => (if p = true then 1 else 0) + n13_npk false w
  | _, .H :: w => n13_npk false w

/-- The sum of the `x`-coordinates of the peaks, for the first vertex at `x`; `p` says that the
step before `w` is a `U`. -/
def n13_wt : Bool → ℕ → List n13_Step → ℕ
  | _, _, [] => 0
  | _, x, .U :: w => n13_wt true (x + 1) w
  | p, x, .D :: w => (if p = true then x else 0) + n13_wt false (x + 1) w
  | _, x, .H :: w => n13_wt false (x + 1) w

lemma n13_wt_succ (p : Bool) (x : ℕ) (w : List n13_Step) :
    n13_wt p (x + 1) w = n13_wt p x w + n13_npk p w := by
  induction w generalizing p x with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | U => rw [n13_wt, n13_wt, n13_npk, ih]
    | D =>
      rw [n13_wt, n13_wt, n13_npk, ih]
      split_ifs <;> omega
    | H => rw [n13_wt, n13_wt, n13_npk, ih]

lemma n13_npk_le (p : Bool) (w : List n13_Step) : n13_npk p w ≤ w.length := by
  induction w generalizing p with
  | nil => exact le_refl _
  | cons c w ih =>
    cases c with
    | U => rw [n13_npk, List.length_cons]; exact (ih true).trans (Nat.le_succ _)
    | D =>
      rw [n13_npk, List.length_cons]
      have := ih false
      split_ifs <;> omega
    | H => rw [n13_npk, List.length_cons]; exact (ih false).trans (Nat.le_succ _)

/-! ## Sums over words -/

/-- The sum of `F` over the words of length `n`. -/
def n13_wsum {M : Type*} [AddCommMonoid M] : ℕ → (List n13_Step → M) → M
  | 0, F => F []
  | n + 1, F => n13_wsum n (fun w ↦ F (.U :: w)) + n13_wsum n (fun w ↦ F (.D :: w)) +
      n13_wsum n (fun w ↦ F (.H :: w))

lemma n13_wsum_map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N) (n : ℕ)
    (F : List n13_Step → M) : φ (n13_wsum n F) = n13_wsum n (fun w ↦ φ (F w)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [n13_wsum, map_add, ih]

lemma n13_wsum_zero {M : Type*} [AddCommMonoid M] (n : ℕ) :
    n13_wsum n (fun _ ↦ (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [n13_wsum, ih, add_zero]

lemma n13_sum_step {M : Type*} [AddCommMonoid M] (g : n13_Step → M) :
    ∑ c : n13_Step, g c = g .U + g .D + g .H := by
  rw [show (univ : Finset n13_Step) = {.U, .D, .H} from rfl]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- A sum over the words of length `n` as functions on `Fin n`. -/
lemma n13_sum_words {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List n13_Step → M) :
    ∑ w : Fin n → n13_Step, F (List.ofFn w) = n13_wsum n F := by
  induction n generalizing F with
  | zero => simp [n13_wsum]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ n13_Step).sum_comp, Fintype.sum_prod_type,
      n13_sum_step, n13_wsum, ← ih, ← ih, ← ih]
    simp [Fin.consEquiv, List.ofFn_succ]

/-! ## The transfer recursion is the sum over the words -/

variable (q : R) (ν b : ℕ)

/-- The term of the word `w` in `n13_Z`. -/
noncomputable def n13_wgf (p : Bool) (a h : ℕ) (w : List n13_Step) : R⟦X⟧ :=
  if n13_ok ν a w = true ∧ n13_end a w = b ∧ n13_nH w = h then
    C (q ^ n13_wt p 0 w) * X ^ n13_npk p w else 0

lemma n13_rescale_mono (c : R) (k : ℕ) :
    rescale q (C c * X ^ k : R⟦X⟧) = C (c * q ^ k) * X ^ k := by
  ext t
  rw [coeff_rescale, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [h, mul_comm]
  · rw [mul_zero]

lemma n13_wgf_U (p : Bool) (a h : ℕ) (w : List n13_Step) :
    n13_wgf q ν b p a h (.U :: w) =
      if a + 1 ≤ ν then rescale q (n13_wgf q ν b true (a + 1) h w) else 0 := by
  simp only [n13_wgf, n13_ok, n13_end, n13_nH, n13_wt, n13_npk, zero_add, n13_wt_succ true 0,
    Bool.and_eq_true, decide_eq_true_eq, pow_add]
  by_cases h1 : a + 1 ≤ ν
  · by_cases h2 : n13_ok ν (a + 1) w = true ∧ n13_end (a + 1) w = b ∧ n13_nH w = h
    · rw [ite_eq_left (show (a + 1 ≤ ν ∧ n13_ok ν (a + 1) w = true) ∧ n13_end (a + 1) w = b ∧
        n13_nH w = h from ⟨⟨h1, h2.1⟩, h2.2⟩), ite_eq_left h1, ite_eq_left h2, n13_rescale_mono]
    · rw [ite_eq_right (show ¬ ((a + 1 ≤ ν ∧ n13_ok ν (a + 1) w = true) ∧
        n13_end (a + 1) w = b ∧ n13_nH w = h) from fun h ↦ h2 ⟨h.1.2, h.2⟩), ite_eq_left h1,
        ite_eq_right h2, map_zero]
  · rw [ite_eq_right (show ¬ ((a + 1 ≤ ν ∧ n13_ok ν (a + 1) w = true) ∧
      n13_end (a + 1) w = b ∧ n13_nH w = h) from fun h ↦ h1 h.1.1), ite_eq_right h1]

lemma n13_wgf_D (p : Bool) (a h : ℕ) (w : List n13_Step) :
    n13_wgf q ν b p a h (.D :: w) =
      if 0 < a then (if p = true then X else 1) *
        rescale q (n13_wgf q ν b false (a - 1) h w) else 0 := by
  simp only [n13_wgf, n13_ok, n13_end, n13_nH, n13_wt, n13_npk, zero_add, n13_wt_succ false 0,
    Bool.and_eq_true, decide_eq_true_eq, pow_add]
  by_cases h1 : 0 < a
  · by_cases h2 : n13_ok ν (a - 1) w = true ∧ n13_end (a - 1) w = b ∧ n13_nH w = h
    · rw [ite_eq_left (show (0 < a ∧ n13_ok ν (a - 1) w = true) ∧ n13_end (a - 1) w = b ∧
        n13_nH w = h from ⟨⟨h1, h2.1⟩, h2.2⟩), ite_eq_left h1, ite_eq_left h2, n13_rescale_mono]
      cases p
      · simp
      · simp only [ite_true, pow_zero, one_mul, pow_one]
        ring
    · rw [ite_eq_right (show ¬ ((0 < a ∧ n13_ok ν (a - 1) w = true) ∧
        n13_end (a - 1) w = b ∧ n13_nH w = h) from fun h ↦ h2 ⟨h.1.2, h.2⟩), ite_eq_left h1,
        ite_eq_right h2, map_zero, mul_zero]
  · rw [ite_eq_right (show ¬ ((0 < a ∧ n13_ok ν (a - 1) w = true) ∧
      n13_end (a - 1) w = b ∧ n13_nH w = h) from fun h ↦ h1 h.1.1), ite_eq_right h1]

lemma n13_wgf_H (p : Bool) (a h : ℕ) (w : List n13_Step) :
    n13_wgf q ν b p a h (.H :: w) =
      if a = 0 ∧ 0 < h then rescale q (n13_wgf q ν b false 0 (h - 1) w) else 0 := by
  simp only [n13_wgf, n13_ok, n13_end, n13_nH, n13_wt, n13_npk, zero_add, n13_wt_succ false 0,
    Bool.and_eq_true, decide_eq_true_eq, pow_add]
  by_cases h1 : a = 0 ∧ 0 < h
  · by_cases h2 : n13_ok ν 0 w = true ∧ n13_end 0 w = b ∧ n13_nH w = h - 1
    · rw [ite_eq_left (show (a = 0 ∧ n13_ok ν a w = true) ∧ n13_end a w = b ∧
        n13_nH w + 1 = h from by
          obtain ⟨rfl, hh⟩ := h1
          exact ⟨⟨rfl, h2.1⟩, h2.2.1, by omega⟩), ite_eq_left h1, ite_eq_left h2,
        n13_rescale_mono]
    · rw [ite_eq_right (show ¬ ((a = 0 ∧ n13_ok ν a w = true) ∧ n13_end a w = b ∧
        n13_nH w + 1 = h) from fun h ↦ by
          obtain ⟨rfl, hh⟩ := h1
          exact h2 ⟨h.1.2, h.2.1, by omega⟩), ite_eq_left h1, ite_eq_right h2, map_zero]
  · rw [ite_eq_right (show ¬ ((a = 0 ∧ n13_ok ν a w = true) ∧ n13_end a w = b ∧
      n13_nH w + 1 = h) from fun h ↦ h1 ⟨h.1.1, by omega⟩), ite_eq_right h1]

/-- **The transfer recursion is the sum over the words.** -/
theorem n13_Z_eq_wsum (n : ℕ) (p : Bool) (a h : ℕ) (ha : a ≤ ν) :
    n13_Z q ν ν b false n p a h = n13_wsum n (n13_wgf q ν b p a h) := by
  induction n generalizing p a h with
  | zero =>
    rw [n13_Z_zero, n13_wsum, n13_wgf]
    simp [n13_ok, n13_end, n13_nH, n13_wt, n13_npk, eq_comm]
  | succ n ih =>
    rw [n13_Z_succ, n13_wsum]
    simp only [n13_wgf_U, n13_wgf_D, n13_wgf_H]
    have e : (0 < a ∧ (p = true → a ≤ ν)) = (0 < a) :=
      propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ ha⟩⟩
    simp only [e, Bool.false_and]
    congr 1
    · congr 1
      · by_cases h1 : a + 1 ≤ ν
        · simp only [h1, ite_true]
          rw [ih true (a + 1) h h1]
          exact n13_wsum_map (rescale q).toAddMonoidHom n _
        · simp only [h1, ite_false, n13_wsum_zero]
      · by_cases h1 : 0 < a
        · simp only [h1, ite_true]
          rw [ih false (a - 1) h (by omega)]
          exact n13_wsum_map ((AddMonoidHom.mulLeft (if p = true then (X : R⟦X⟧) else 1)).comp
            (rescale q).toAddMonoidHom) n _
        · simp only [h1, ite_false, n13_wsum_zero]
    · by_cases h1 : a = 0 ∧ 0 < h
      · simp only [h1, and_self, ite_true]
        rw [ih false 0 (h - 1) (by omega)]
        exact n13_wsum_map (rescale q).toAddMonoidHom n _
      · simp only [h1, ite_false, n13_wsum_zero]

/-- **All paths with `t` peaks**: the coefficient of `z^t` in the transfer recursion is the sum
of `q^{weight}` over the Bressoud paths from `(0, a)` to `(L, b)` with heights `≤ ν`, `h`
horizontal steps and `t` peaks. -/
theorem n13_A_eq_paths (a L h t : ℕ) (ha : a ≤ ν) :
    n13_A q ν a b L h t = ∑ w : Fin L → n13_Step,
      if n13_ok ν a (List.ofFn w) = true ∧ n13_end a (List.ofFn w) = b ∧
          n13_nH (List.ofFn w) = h ∧ n13_npk false (List.ofFn w) = t then
        q ^ n13_wt false 0 (List.ofFn w) else 0 := by
  rw [n13_A, n13_Z_eq_wsum q ν b L false a h ha,
    n13_sum_words L (fun w ↦ if n13_ok ν a w = true ∧ n13_end a w = b ∧ n13_nH w = h ∧
      n13_npk false w = t then q ^ n13_wt false 0 w else 0)]
  refine (n13_wsum_map (coeff t).toAddMonoidHom L _).trans ?_
  congr 1
  funext w
  change coeff t (n13_wgf q ν b false a h w) = _
  rw [n13_wgf]
  by_cases hc : n13_ok ν a w = true ∧ n13_end a w = b ∧ n13_nH w = h
  · rw [ite_eq_left hc, coeff_C_mul_X_pow]
    by_cases ht : t = n13_npk false w
    · rw [ite_eq_left ht, ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, ht.symm⟩]
    · rw [ite_eq_right ht, ite_eq_right (fun h ↦ ht h.2.2.2.symm)]
  · rw [ite_eq_right hc, map_zero, ite_eq_right (fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1⟩)]

/-- **All paths**, summed over the number of peaks. -/
theorem n13_A_sum_eq_paths (a L h : ℕ) (ha : a ≤ ν) :
    ∑ t ∈ range (L + 1), n13_A q ν a b L h t = ∑ w : Fin L → n13_Step,
      if n13_ok ν a (List.ofFn w) = true ∧ n13_end a (List.ofFn w) = b ∧
          n13_nH (List.ofFn w) = h then q ^ n13_wt false 0 (List.ofFn w) else 0 := by
  simp only [n13_A_eq_paths q ν b a L h _ ha]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  have hle : n13_npk false (List.ofFn w) ∈ range (L + 1) := by
    have := n13_npk_le false (List.ofFn w)
    rw [List.length_ofFn] at this
    exact mem_range.2 (by omega)
  by_cases hc : n13_ok ν a (List.ofFn w) = true ∧ n13_end a (List.ofFn w) = b ∧
      n13_nH (List.ofFn w) = h
  · rw [ite_eq_left hc, sum_eq_single_of_mem _ hle (fun t _ ht ↦
      ite_eq_right (fun h ↦ ht h.2.2.2.symm))]
    exact ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, rfl⟩
  · rw [ite_eq_right hc]
    exact sum_eq_zero fun t _ ↦ ite_eq_right (fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1⟩)

/-- A path that ends on the axis touches it. -/
lemma n13_Z_flag_end (π : ℕ) (f : Bool) (n : ℕ) (p : Bool) (a h : ℕ) :
    n13_Z q ν π 0 f n p a h = n13_Z q ν π 0 false n p a h := by
  induction n generalizing f p a h with
  | zero =>
    rw [n13_Z_zero, n13_Z_zero]
    by_cases ha : a = 0
    · subst ha
      simp
    · rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right (fun h ↦ ha h.1)]
  | succ n ih =>
    rw [n13_Z_succ, n13_Z_succ, ih (f && decide (a ≠ 0)), ih (false && decide (a ≠ 0)), ih f]

lemma n13_A_end (a L h t : ℕ) : n13_A q ν a 0 L h t = n13_T q ν a 0 L h t := by
  rw [n13_A, n13_T, n13_Z_flag_end q ν ν true]

/-! ## Sums over the tuples in a box -/

/-- The tuple `d` as a function on `ℕ` (`0` from `n` on). -/
def n13_ext {n : ℕ} (d : Fin n → ℤ) : ℕ → ℤ := fun r ↦ if h : r < n then d ⟨r, h⟩ else 0

/-- The tuples `(n₁, …, n_ν)` with `0 ≤ n_i ≤ B` for `i < ν` and `−1 ≤ n_ν ≤ B`. -/
def n13_box (ν B : ℕ) : Finset (Fin ν → ℤ) :=
  Fintype.piFinset fun i : Fin ν ↦ Icc (if (i : ℕ) + 1 = ν then (-1 : ℤ) else 0) (B : ℤ)

lemma n13_ext_cons {n : ℕ} (a : ℤ) (d : Fin n → ℤ) :
    n13_ext (Fin.cons a d : Fin (n + 1) → ℤ) = n13_cons a (n13_ext d) := by
  funext r
  cases r with
  | zero => simp [n13_ext, n13_cons]
  | succ r =>
    by_cases h : r < n
    · simp only [n13_ext, n13_cons, h, Nat.add_lt_add_iff_right, dite_true]
      exact Fin.cons_succ (α := fun _ ↦ ℤ) a d ⟨r, h⟩
    · simp [n13_ext, n13_cons, h]

lemma n13_ext_zero (d : Fin 0 → ℤ) : n13_ext d = fun _ ↦ 0 := by
  funext r
  simp [n13_ext]

lemma n13_sum_box_succ {n : ℕ} (S : Fin (n + 1) → Finset ℤ) (F : (ℕ → ℤ) → R) :
    ∑ d ∈ Fintype.piFinset S, F (n13_ext d) =
      ∑ a ∈ S 0, ∑ d ∈ Fintype.piFinset (fun i : Fin n ↦ S i.succ),
        F (n13_cons a (n13_ext d)) := by
  rw [← sum_product']
  refine sum_nbij' (fun d ↦ (d 0, Fin.tail d)) (fun p ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Fintype.mem_piFinset, mem_product] at hd ⊢
    exact ⟨hd 0, fun i ↦ hd i.succ⟩
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_product] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro d _
    exact Fin.cons_self_tail d
  · intro p _
    simp
  · intro d _
    rw [← n13_ext_cons, Fin.cons_self_tail]

lemma n13_tsum_last (B : ℕ) (x₀ : ℕ → ℤ) (n : ℕ) (F : (ℕ → ℤ) → R) :
    n13_tsum B x₀ (n + 1) F = ∑ c ∈ Icc (0 : ℤ) B, n13_tsum B (n13_cons c x₀) n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [n13_tsum]
    simp only [ih]
    rw [sum_comm]
    rfl

lemma n13_sum_box_aux (B n : ℕ) (F : (ℕ → ℤ) → R) :
    ∑ d ∈ n13_box (n + 1) B, F (n13_ext d) =
      ∑ c ∈ Icc (-1 : ℤ) B, n13_tsum B (n13_cons c fun _ ↦ 0) n F := by
  induction n generalizing F with
  | zero =>
    rw [n13_box, n13_sum_box_succ]
    refine sum_congr (by simp) fun a _ ↦ ?_
    rw [Fintype.piFinset_of_isEmpty, sum_unique_nonempty _ _ univ_nonempty, n13_ext_zero]
    rfl
  | succ n ih =>
    rw [n13_box, n13_sum_box_succ]
    have e1 : (fun i : Fin (n + 1) ↦ Icc (if ((i.succ : Fin (n + 1 + 1)) : ℕ) + 1 = n + 1 + 1
        then (-1 : ℤ) else 0) (B : ℤ)) =
        fun i : Fin (n + 1) ↦ Icc (if (i : ℕ) + 1 = n + 1 then (-1 : ℤ) else 0) (B : ℤ) := by
      funext i
      simp
    have e2 : Icc (if (((0 : Fin (n + 1 + 1)) : ℕ)) + 1 = n + 1 + 1 then (-1 : ℤ) else 0)
        (B : ℤ) = Icc 0 (B : ℤ) := by
      simp
    rw [e1, e2]
    have e3 : ∀ a : ℤ, ∑ d ∈ Fintype.piFinset (fun i : Fin (n + 1) ↦
        Icc (if (i : ℕ) + 1 = n + 1 then (-1 : ℤ) else 0) (B : ℤ)),
        F (n13_cons a (n13_ext d)) =
        ∑ c ∈ Icc (-1 : ℤ) B, n13_tsum B (n13_cons c fun _ ↦ 0) n (fun x ↦ F (n13_cons a x)) :=
      fun a ↦ ih (fun x ↦ F (n13_cons a x))
    simp only [e3]
    rw [sum_comm]
    rfl

/-- **A sum over the box**: the tuples with `n_ν = −1` and those with `n_ν ≥ 0`. -/
lemma n13_sum_box (B n : ℕ) (F : (ℕ → ℤ) → R) :
    ∑ d ∈ n13_box (n + 1) B, F (n13_ext d) =
      n13_tsum B (n13_cons (-1) fun _ ↦ 0) n F + n13_tsum B (fun _ ↦ 0) (n + 1) F := by
  rw [n13_sum_box_aux, n13_tsum_last]
  have e : Icc (-1 : ℤ) B = insert (-1) (Icc (0 : ℤ) B) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [e, sum_insert (by simp)]

/-- In the box `N₁ ≥ −1`. -/
lemma n13_NN_box (B n : ℕ) (d : Fin (n + 1) → ℤ) (hd : d ∈ n13_box (n + 1) B) :
    -1 ≤ n13_NN (n + 1) (n13_ext d) 0 := by
  rw [n13_box, Fintype.mem_piFinset] at hd
  rw [n13_NN, Nat.Ico_zero_eq_range, sum_range_succ]
  have h1 : 0 ≤ ∑ r ∈ range n, n13_ext d r := by
    refine sum_nonneg fun r hr ↦ ?_
    rw [mem_range] at hr
    have := hd ⟨r, by omega⟩
    rw [ite_eq_right (by simp; omega), mem_Icc] at this
    simp only [n13_ext, show r < n + 1 by omega, dite_true]
    exact this.1
  have h2 : -1 ≤ n13_ext d n := by
    have := hd ⟨n, by omega⟩
    rw [ite_eq_left rfl, mem_Icc] at this
    simp only [n13_ext, show n < n + 1 by omega, dite_true]
    exact this.1
  omega

/-- A summand with `N₁ > L` vanishes. -/
lemma n13_bpTerm_eq_zero (n s b L : ℕ) (x : ℕ → ℤ) (h : (L : ℤ) < n13_NN (n + 1) x 0) :
    n13_bpTerm q (n + 1) s b L x = 0 := by
  rw [n13_bpTerm, prod_range_succ', n13_gauss_neg q _ _ (by
    rw [n13_bpM, sum_range_one]
    push_cast
    omega), mul_zero, mul_zero]

/-- **The summands with `N₁ = t` and `m_ν = h`** in the box, for `t < B`. -/
theorem n13_sum_box_t (B h n s b : ℕ) (L t : ℤ) (ht : t + 1 ≤ B) :
    ∑ d ∈ n13_box (n + 1) B, (if n13_NN (n + 1) (n13_ext d) 0 = t ∧
      n13_bpM (n + 1) s b L (n13_ext d) n = h then n13_bpTerm q (n + 1) s b L (n13_ext d)
      else 0) = n13_FR q h (n + 1) s b L t + n13_FE q h n s b L t := by
  rw [n13_sum_box B n (fun x ↦ if n13_NN (n + 1) x 0 = t ∧ n13_bpM (n + 1) s b L x n = h then
    n13_bpTerm q (n + 1) s b L x else 0), add_comm]
  simp only [← n13_mfin_eq]
  rw [n13_tsum_FR q B h (n + 1) s b L t (by omega), n13_tsum_FE q B h n s b L t ht]

/-! ## Observation M112 -/

/-- **Observation M112 (a)** for `ν = n + 1`. -/
theorem n13_M112_a (n s b L h B : ℕ) (hs : s ≤ n + 1) (hb : b ≤ n + 1) (hB : L < B) :
    ∑ d ∈ n13_box (n + 1) B, (if n13_bpM (n + 1) s b L (n13_ext d) n = h then
      n13_bpTerm q (n + 1) s b L (n13_ext d) else 0) =
      ∑ w : Fin L → n13_Step, if n13_ok (n + 1) (n + 1 - s) (List.ofFn w) = true ∧
        n13_end (n + 1 - s) (List.ofFn w) = n + 1 - b ∧ n13_nH (List.ofFn w) = h then
        q ^ n13_wt false 0 (List.ofFn w) else 0 := by
  rw [← n13_A_sum_eq_paths q (n + 1) (n + 1 - b) (n + 1 - s) L h (by omega),
    n13_A_sum q (n + 1) (n + 1 - s) (n + 1 - b) L h (by omega) (by omega),
    ite_eq_right (show ¬ n + 1 = 0 by omega), Nat.add_sub_cancel,
    show n + 1 - (n + 1 - s) = s by omega, show n + 1 - (n + 1 - b) = b by omega,
    ← sum_add_distrib]
  have e : ∀ t ∈ Icc (-1 : ℤ) L, n13_FR q h (n + 1) s b L t + n13_FE q h n s b L t =
      ∑ d ∈ n13_box (n + 1) B, (if n13_NN (n + 1) (n13_ext d) 0 = t ∧
        n13_bpM (n + 1) s b L (n13_ext d) n = h then n13_bpTerm q (n + 1) s b L (n13_ext d)
        else 0) := fun t ht ↦ by
    rw [mem_Icc] at ht
    exact (n13_sum_box_t q B h n s b L t (by omega)).symm
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun d hd ↦ ?_
  have h1 := n13_NN_box B n d hd
  by_cases hN : n13_NN (n + 1) (n13_ext d) 0 ≤ L
  · rw [sum_eq_single_of_mem (n13_NN (n + 1) (n13_ext d) 0) (mem_Icc.2 ⟨h1, hN⟩)
      (fun t _ ht ↦ ite_eq_right (fun h ↦ ht h.1.symm))]
    by_cases hc : n13_bpM (n + 1) s b L (n13_ext d) n = h
    · rw [ite_eq_left hc, ite_eq_left ⟨rfl, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc h.2)]
  · rw [n13_bpTerm_eq_zero q n s b L _ (by omega)]
    simp

/-- **Observation M112 (b)** for `ν = n + 1`. -/
theorem n13_M112_b (n s b L h B t : ℕ) (hs : s ≤ n + 1) (hb : b ≤ n + 1) (hB : L < B)
    (hsb : s = n + 1 ∨ b = n + 1) :
    ∑ d ∈ n13_box (n + 1) B, (if n13_NN (n + 1) (n13_ext d) 0 = t ∧
      n13_bpM (n + 1) s b L (n13_ext d) n = h then n13_bpTerm q (n + 1) s b L (n13_ext d)
      else 0) =
      ∑ w : Fin L → n13_Step, if n13_ok (n + 1) (n + 1 - s) (List.ofFn w) = true ∧
        n13_end (n + 1 - s) (List.ofFn w) = n + 1 - b ∧ n13_nH (List.ofFn w) = h ∧
        n13_npk false (List.ofFn w) = t then q ^ n13_wt false 0 (List.ofFn w) else 0 := by
  rw [← n13_A_eq_paths q (n + 1) (n + 1 - b) (n + 1 - s) L h t (by omega)]
  have hAT : n13_A q (n + 1) (n + 1 - s) (n + 1 - b) L h t =
      n13_T q (n + 1) (n + 1 - s) (n + 1 - b) L h t := by
    rcases hsb with rfl | rfl
    · rw [Nat.sub_self]
      exact n13_A_axis q (n + 1) _ L h t
    · rw [Nat.sub_self]
      exact n13_A_end q (n + 1) _ L h t
  rw [hAT, n13_T_eq_FR q (n + 1) _ _ L h t (by omega) (by omega),
    show n + 1 - (n + 1 - s) = s by omega, show n + 1 - (n + 1 - b) = b by omega]
  by_cases ht : t ≤ L
  · rw [n13_sum_box_t q B h n s b L t (by omega), n13_FE_edge q h n s b L t hsb, add_zero]
  · rw [n13_FR_big q h n s b L t (by omega) (by omega)]
    refine sum_eq_zero fun d _ ↦ ?_
    by_cases hc : n13_NN (n + 1) (n13_ext d) 0 = t ∧ n13_bpM (n + 1) s b L (n13_ext d) n = h
    · rw [ite_eq_left hc, n13_bpTerm_eq_zero q n s b L _ (by rw [hc.1]; omega)]
    · rw [ite_eq_right hc]

/-- **Observation M112** (v271), for all parameters. Let `ν ≥ 1`, `0 ≤ s, b ≤ ν`, and for
`n = (n₁, …, n_ν)` with `n_i ≥ 0` (`i < ν`) and `n_ν ≥ −1` let
`q^{N₁²+⋯+N_ν²+N_{s+1}+⋯+N_ν}·Π_i [n_i + m_i; n_i]` be the summand of `F̃_{s,b}(L; q)` of
Berkovich and Paule, `N_i = n_i + ⋯ + n_ν`,
`m_i = L − 2(N₁ + ⋯ + N_i) − max(0, i − s) − max(0, i − b)`. A Bressoud path has steps NE, SE
(only from a height `> 0`) and horizontal (only on the axis) and heights `≤ ν`; a peak is a
vertex after a NE and before a SE step, the weight `w(p)` is the sum of the `x`-coordinates of
the peaks.

(a) The summands with `m_ν = h` add up to the sum of `q^{w(p)}` over the Bressoud paths from
`(0, ν − s)` to `(L, ν − b)` with exactly `h` horizontal steps.

(b) If `s = ν` or `b = ν`, the summands with `m_ν = h` and `N₁ = t` add up to the sum of
`q^{w(p)}` over those paths with `h` horizontal steps and `t` peaks.

Scope: the text only verifies these (`ν ≤ 3`, `L ≤ 7`); here they are proved for all `ν ≥ 1`,
`0 ≤ s, b ≤ ν`, `L, h, t ≥ 0`, over any commutative ring. The sum over `n` is the finite sum
over the `n` with all `n_i ≤ B` (`n13_box`), for any `B > L` (a summand with `N₁ > L` vanishes,
`n13_bpTerm_eq_zero`). The summand is `n13_bpTerm` (`x r = n_{r+1}`, `m_ν` is
`n13_bpM ν s b L x (ν − 1)`, `[n + m; n]` is `n13_gauss`); the paths are the words of length
`L` in `U`, `D`, `H` with `n13_ok` (every vertex at a height `≤ ν`, which with both ends at
heights `≤ ν` is the same as no peak higher than `ν`), `n13_wt` the weight, `n13_npk` the
number of peaks. The remark of the text that (b) fails with both ends above the axis is not
formalised. The proof is a recursion in `ν` (removal of all peaks), not Bressoud's bijection.

[formalises: v271 Observation M112] -/
theorem n13_observationM112 (ν s b L h B : ℕ) (hν : 1 ≤ ν) (hs : s ≤ ν) (hb : b ≤ ν)
    (hB : L < B) :
    (∑ d ∈ n13_box ν B, (if n13_bpM ν s b L (n13_ext d) (ν - 1) = h then
        n13_bpTerm q ν s b L (n13_ext d) else 0) =
      ∑ w : Fin L → n13_Step, if n13_ok ν (ν - s) (List.ofFn w) = true ∧
        n13_end (ν - s) (List.ofFn w) = ν - b ∧ n13_nH (List.ofFn w) = h then
        q ^ n13_wt false 0 (List.ofFn w) else 0) ∧
    ((s = ν ∨ b = ν) → ∀ t : ℕ,
      ∑ d ∈ n13_box ν B, (if n13_NN ν (n13_ext d) 0 = t ∧
        n13_bpM ν s b L (n13_ext d) (ν - 1) = h then n13_bpTerm q ν s b L (n13_ext d)
        else 0) =
      ∑ w : Fin L → n13_Step, if n13_ok ν (ν - s) (List.ofFn w) = true ∧
        n13_end (ν - s) (List.ofFn w) = ν - b ∧ n13_nH (List.ofFn w) = h ∧
        n13_npk false (List.ofFn w) = t then q ^ n13_wt false 0 (List.ofFn w) else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ⟨n13_M112_a q n s b L h B hs hb hB,
    fun hsb t ↦ n13_M112_b q n s b L h B t hs hb hB hsb⟩

end MockTheta.N13
