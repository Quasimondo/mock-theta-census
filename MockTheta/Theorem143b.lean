module

public import MockTheta.LemmaP120
import Mathlib.Tactic

/-!
# Theorem 143 (b) of v146: the cut of a path at the step `s`

A path `g = g′g″` of `s + κ` steps, cut at the vertex `s`, has
`W(g) − s·E(g) = (W(g′) − s·E(g′)) + W(g″)` (`W` the sum of the turning vertices, `E` their number,
the vertex `0` of `g″` has weight `0`). By reversing `g′` (the form (F) of Lemma P120) and by
`W(g″) + S(g″) = κ(κ−1)/2` (the form (B)) the sum over the paths factors as
`Σ_ρ Y_s(ℓ, ρ)·Y_κ(1, ρ)|_{t ↦ 1/t}` (`cut_sum`).
-/

@[expose] public section

open Finset

namespace MockTheta.Paths

variable {F : Type*} [Field F]

/-! ## Reversal -/

/-- The reversed path: the word read backwards with the steps exchanged. -/
def rev (g : List Bool) : List Bool := (g.reverse).map not

lemma rev_cons (x : Bool) (g : List Bool) : rev (x :: g) = rev g ++ [!x] := by
  simp [rev]

lemma rev_rev (g : List Bool) : rev (rev g) = g := by
  simp [rev, List.map_reverse, List.map_map, Function.comp_def]

lemma length_rev (g : List Bool) : (rev g).length = g.length := by simp [rev]

lemma rev_path (w : ℤ) (g : List Bool) : ∀ a : ℤ,
    (okW w (hEnd a g) (rev g) ↔ okW w a g) ∧ hEnd (hEnd a g) (rev g) = a := by
  induction g with
  | nil => intro a; simp [rev, hEnd]
  | cons x g ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (a + stp x)
    simp only [hEnd, rev_cons, okW_append, hEnd_append, h1, h2, okW]
    refine ⟨?_, by cases x <;> simp [stp]⟩
    have hs : a + stp x + stp (!x) = a := by cases x <;> simp [stp]
    rw [hs]
    constructor
    · rintro ⟨h3, -, h5⟩; exact ⟨h5, h3⟩
    · rintro ⟨h3, h4⟩; exact ⟨h4, okW_bounds h4, h3⟩

lemma isP_rev (w a b : ℤ) (g : List Bool) : isP w a b (rev g) ↔ isP w b a g := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := rev_path w (rev g) a
    rw [rev_rev, h2] at h3 h4
    exact ⟨h3.2 h1, h4⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := rev_path w g b
    rw [h2] at h3 h4
    exact ⟨h3.2 h1, h4⟩

lemma wsum_reverse (n : ℕ) (f : List Bool → F) :
    wsum n f = wsum n (fun g ↦ f g.reverse) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    conv_rhs => rw [wsum_succ_right]
    rw [wsum_add, wsum, ih (fun g ↦ f (true :: g)), ih (fun g ↦ f (false :: g))]
    simp

lemma wsum_rev (n : ℕ) (f : List Bool → F) : wsum n f = wsum n (fun g ↦ f (rev g)) := by
  rw [wsum_reverse, wsum_map_not]
  simp only [rev, List.map_reverse]

/-! ## The weights of the two pieces -/

lemma tW_zero_indep (p q : Bool) (g : List Bool) : tW p 0 g = tW q 0 g := by
  cases g with
  | nil => rfl
  | cons x g => simp only [tW]; split_ifs <;> rfl

lemma choose2_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [show 2 = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]; ring

lemma tW_one (x : Bool) (g : List Bool) : tW x 1 g = tW x 0 g + tE x g := by
  have := tW_shift x 0 1 g; simpa using this

lemma tW_map_not (g : List Bool) : ∀ (p : Bool) (v : ℕ), tW (!p) v (g.map not) = tW p v g := by
  induction g with
  | nil => intro p v; rfl
  | cons y g ih =>
    intro p v
    simp only [List.map_cons, tW, ih]
    cases y <;> cases p <;> rfl

/-- The form (F): `W(g) − s·E(g) + s(s+1)/2` is the straight weight `S` of the reversed path. -/
lemma tW_rev (τ : Bool) (g : List Bool) :
    (tW (!τ) 0 g : ℤ) - g.length * tE (!τ) g + (g.length + 1).choose 2 =
      sWt τ 1 (rev g) := by
  induction g generalizing τ with
  | nil => simp [tW, tE, rev, sWt]
  | cons x g ih =>
    have h := ih (!x)
    rw [Bool.not_not] at h
    rw [rev_cons, sWt_append, length_rev]
    push_cast
    rw [← h]
    simp only [tW, tE, List.length_cons, zero_add, tW_one, choose2_succ]
    cases x <;> cases τ <;> simp <;> ring

lemma tW_sWt (τ : Bool) (g : List Bool) : ∀ (x : Bool) (v : ℕ),
    (tW x (v + 1) g : ℤ) + sWt τ (v + 1) (x :: g) = g.length * ((v : ℤ) + 1) +
      g.length.choose 2 + (if g.getLastD x = τ then (v : ℤ) + 1 + g.length else 0) := by
  induction g with
  | nil =>
    intro x v; by_cases h : x = τ <;> simp [tW, sWt, h]
  | cons y g ih =>
    intro x v
    have h := ih y (v + 1)
    simp only [tW, sWt, List.getLastD_cons, List.length_cons, choose2_succ]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, zero_add] at h ⊢
      push_cast at h ⊢
      split_ifs at h ⊢ <;> linear_combination h
    · simp only [Ne.symm hxy, hxy, ↓reduceIte] at h ⊢
      push_cast at h ⊢
      split_ifs at h ⊢ <;> linear_combination h

/-- The form (B): for a path to the bottom, `W(g) + S(g) = κ(κ−1)/2`. -/
lemma tW_add_sWt_bot {w a : ℤ} {g : List Bool} (hg : isP w a 1 g) :
    tW false 0 g + sWt true 1 g = g.length.choose 2 := by
  cases g with
  | nil => simp [tW, sWt]
  | cons x h =>
    have hl := last_bot (x :: h) a x hg.1 hg.2
    simp only [reduceCtorEq, false_or, List.getLastD_cons] at hl
    have := tW_sWt true h x 0
    simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, Nat.cast_zero] at this
    have e : tW false 0 (x :: h) = tW x 1 h := by simp only [tW]; split_ifs <;> simp
    rw [e, List.length_cons, choose2_succ]
    have : (tW x 1 h : ℤ) + sWt true 1 (x :: h) = h.length.choose 2 + h.length := by linarith
    exact_mod_cast this

lemma wsum_mul_right (n : ℕ) (c : F) (f : List Bool → F) :
    wsum n (fun g ↦ f g * c) = wsum n f * c := by
  rw [mul_comm, ← wsum_mul_left]; simp only [mul_comm]

/-! ## The cut -/

/-- The paths of `s + κ` steps from `ℓ` to `E`, weighted by `t^{W − s·E}`, cut at the vertex `s`. -/
theorem cut_sum (t : F) (ht : t ≠ 0) (k : ℤ) (ℓ E : ℤ) (s κ : ℕ) :
    wsum (s + κ) (fun g ↦ if isP k ℓ E g then
        t ^ ((tW false 0 g : ℤ) - s * tE false g) else 0) =
      t ^ (-((s + 1).choose 2 : ℤ)) * ∑ ρ ∈ Icc 1 k, Ypath t k s ℓ ρ *
        wsum κ (fun g ↦ if isP k ρ E g then t ^ tW false 0 g else 0) := by
  rw [wsum_append]
  have split : ∀ g' : List Bool, g'.length = s → ∀ g'' : List Bool,
      (if isP k ℓ E (g' ++ g'') then t ^ ((tW false 0 (g' ++ g'') : ℤ) -
        s * tE false (g' ++ g'')) else 0) =
      ∑ ρ ∈ Icc 1 k, (if isP k ℓ ρ g' then t ^ ((tW false 0 g' : ℤ) - s * tE false g') else 0) *
        (if isP k ρ E g'' then t ^ tW false 0 g'' else 0) := by
    intro g' hg' g''
    have hw : ((tW false 0 (g' ++ g'') : ℤ) - s * tE false (g' ++ g'')) =
        ((tW false 0 g' : ℤ) - s * tE false g') + tW false 0 g'' := by
      rw [tW_append, tE_append, zero_add, hg', show s = 0 + s from (zero_add s).symm, tW_shift,
        tW_zero_indep _ false g'']
      push_cast; ring
    rw [hw]
    by_cases hp : isP k ℓ E (g' ++ g'')
    · have hp' := hp
      simp only [isP, okW_append, hEnd_append] at hp'
      have hρ := okW_end g' ℓ hp'.1.1
      rw [sum_eq_single (hEnd ℓ g')]
      · have h1 : isP k ℓ (hEnd ℓ g') g' := ⟨hp'.1.1, rfl⟩
        have h2 : isP k (hEnd ℓ g') E g'' := ⟨hp'.1.2, hp'.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_left_of_eq_true _ _ (eq_true h1), zpow_add₀ ht, zpow_natCast]
      · intro ρ _ hne
        rw [ite_eq_right_iff.2 fun h ↦ absurd h.2.symm hne, zero_mul]
      · intro h; exact absurd (mem_Icc.2 hρ) h
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hp]
      refine (sum_eq_zero fun ρ _ ↦ ?_).symm
      by_cases h1 : isP k ℓ ρ g'
      · by_cases h2 : isP k ρ E g''
        · exact absurd ⟨(okW_append _ _ _ _).2 ⟨h1.1, by rw [h1.2]; exact h2.1⟩,
            by rw [hEnd_append, h1.2, h2.2]⟩ hp
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h h1, zero_mul]
  refine (wsum_congr s fun g' hg' ↦ wsum_congr κ fun g'' _ ↦ split g' hg' g'').trans ?_
  simp only [wsum_sum]
  have hF : ∀ ρ : ℤ, wsum s (fun g' ↦ if isP k ℓ ρ g' then
      t ^ ((tW false 0 g' : ℤ) - s * tE false g') else 0) =
      t ^ (-((s + 1).choose 2 : ℤ)) * Ypath t k s ℓ ρ := by
    intro ρ
    rw [Ypath, ← wsum_mul_left, wsum_rev]
    refine wsum_congr s fun h hh ↦ ?_
    simp only [isP_rev]
    split_ifs
    · have := tW_rev true (rev h)
      rw [rev_rev, length_rev, hh, Bool.not_true] at this
      rw [← zpow_natCast, ← this, ← zpow_add₀ ht]; congr 1; ring
    · rw [mul_zero]
  rw [mul_sum]
  refine sum_congr rfl fun ρ _ ↦ ?_
  rw [← mul_assoc, ← hF ρ]
  simp only [wsum_mul_left]
  rw [wsum_mul_right]

/-- The form (B) of Lemma P120: the paths to the bottom with the turning weight `W`. -/
theorem formB (t : F) (ht : t ≠ 0) (k ρ : ℤ) (κ : ℕ) :
    wsum κ (fun g ↦ if isP k ρ 1 g then t ^ tW false 0 g else 0) =
      t ^ κ.choose 2 * Ypath t⁻¹ k κ 1 ρ := by
  rw [Ypath, ← wsum_mul_left]
  refine wsum_congr κ fun g hg ↦ ?_
  split_ifs with hp
  · have := tW_add_sWt_bot hp
    rw [hg] at this
    rw [inv_pow, ← this, pow_add]
    field_simp
  · rw [mul_zero]

/-- The form (B′): the paths to the top `k`, by the exchange of the two steps. -/
theorem formB' (t : F) (ht : t ≠ 0) (k ρ : ℤ) (κ : ℕ) :
    wsum κ (fun g ↦ if isP k ρ k g then t ^ tW false 0 g else 0) =
      t ^ κ.choose 2 * Ypath t⁻¹ k κ 1 (k + 1 - ρ) := by
  rw [← formB t ht, wsum_map_not]
  refine wsum_congr κ fun g _ ↦ ?_
  have h : isP k ρ k (g.map not) ↔ isP k (k + 1 - ρ) 1 g := by
    simp only [isP, okW_map_not, hEnd_map_not k g]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hw : tW false 0 (g.map not) = tW false 0 g := by
    rw [tW_zero_indep false (!true), tW_map_not, tW_zero_indep]
  simp only [h, hw]

/-! ## The sums over `m` -/

lemma nU_le_length (p : Bool) (g : List Bool) : nU p g ≤ g.length := by
  induction g generalizing p with
  | nil => simp [nU]
  | cons x g ih => simp only [nU, List.length_cons]; have := ih x; split_ifs <;> omega

/-- `Σ_m Q^{−ms}·(path sum with n(g) = m) = Σ_g Q^{W(g)/2 − s·n(g)}`. -/
lemma sum_pS (t : F) (ht : t ≠ 0) (w a E : ℤ) (s N : ℕ) :
    ∑ m ∈ range (N + 1), t ^ (-(2 * m * s : ℤ)) * pS t w a E m N =
      wsum N (fun g ↦ if isP w a E g then
        t ^ ((tW false 0 g : ℤ) - 2 * s * nU false g) else 0) := by
  simp only [pS, ← wsum_mul_left, ← wsum_sum]
  refine wsum_congr N fun g hg ↦ ?_
  by_cases hp : isP w a E g
  · simp only [hp, true_and, mul_ite, mul_zero, ↓reduceIte]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 (by have := nU_le_length false g; omega)),
      ← zpow_natCast, ← zpow_add₀ ht]
    congr 1; ring
  · simp [hp]

end MockTheta.Paths
