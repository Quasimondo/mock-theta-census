module

public import MockTheta.Theorem143
import Mathlib.Tactic

/-!
# Paths in a strip with a given number of turning vertices (for v271 Lemma P367)

`n10_S t w a E R C` is the sum of `t^{W(g)}` over the paths `g` of `C` steps in the strip `[1, w]`
from `a` to `E` with exactly `R` turning vertices (`tE false g = R`: the word is
`D^{r₀}U^{r₁}D^{r₂}⋯` with `R + 1` blocks, `r₀ ≥ 0` and `r_j ≥ 1` for `j ≥ 1`).

The contraction of v146 (Lemma P122, `Paths.contraction`) removes one step from every block after
the first. Here it is brought into the three forms used for the Gordon-type partitions:

* `n10_contraction_bot`: the paths that end at the bottom after a down-block (`R` even);
* `n10_contraction_top`: the paths that end at the top after an up-block (`R` odd);
* `n10_contraction_app`: the last block keeps its length (the contracted path gets the last letter
  back); this needs the count of the cuttings of a word whose last letter does not fit the parity
  of the number of blocks (`n10_cnt_odd`).
-/

@[expose] public section

open Finset

namespace MockTheta.N10

open MockTheta.Paths

variable {F : Type*} [Field F]

/-- The sum of `t^{W(g)}` over the paths of `C` steps in `[1, w]` from `a` to `E` with exactly `R`
turning vertices. -/
noncomputable def n10_S (t : F) (w a E : ℤ) (R C : ℕ) : F :=
  wsum C (fun g ↦ if isP w a E g ∧ tE false g = R then t ^ tW false 0 g else 0)

lemma n10_nxt_not (p : Bool) (n : ℕ) : nxt (!p) n = !(nxt p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [nxt]; exact ih (!p)

lemma n10_nxt_false (R : ℕ) : nxt false R = decide (R % 2 = 1) := by
  rcases Nat.even_or_odd' R with ⟨r, rfl | rfl⟩
  · rw [(nxt_two_mul false r).1]; simp
  · rw [(nxt_two_mul false r).2]; simp

lemma n10_nxt_true (R : ℕ) : nxt true R = decide (R % 2 = 0) := by
  rcases Nat.even_or_odd' R with ⟨r, rfl | rfl⟩
  · rw [(nxt_two_mul true r).1]; simp
  · rw [(nxt_two_mul true r).2]; simp

/-- The parity of the number of turning vertices is given by the last letter. -/
lemma n10_tE_parity (g : List Bool) (y : Bool) :
    tE false (g ++ [y]) % 2 = if y then 1 else 0 := by
  have h := tE_add_last false (g ++ [y])
  simp only [List.getLastD_concat, Bool.false_eq_true, ↓reduceIte, add_zero] at h
  cases y <;> simp at h ⊢ <;> omega

/-- A path has at least as many steps as turning vertices. -/
lemma n10_S_small (t : F) (w a E : ℤ) (R C : ℕ) (h : C < R) : n10_S t w a E R C = 0 := by
  rw [n10_S, wsum_congr _ (f' := fun _ ↦ 0) fun g hg ↦ ?_, wsum_zero]
  rw [ite_eq_right]
  rintro ⟨-, hT⟩
  have := tE_le_length false g
  omega

/-! ## Cuttings of a word whose last letter does not fit -/

/-- If `R − E(h)` is odd, every cutting of `h` into `R + 1` blocks has an empty last block. -/
lemma n10_cnt_odd (t : F) (h : List Bool) : ∀ (R : ℕ) (p : Bool) (d : ℤ),
    (R : ℤ) - tE p h = 2 * d + 1 → cnt t (R + 1) p h = t ^ h.length * cnt t R p h := by
  induction h with
  | nil => intro R p d _; simp [cnt_nil]
  | cons x h ih =>
    intro R
    induction R with
    | zero =>
      intro p d hd
      rw [cnt_cons, cnt_zero_cons, cnt_zero_cons, mul_zero, add_zero]
      split_ifs with hx
      · subst hx
        have hE : tE x (x :: h) = tE x h := by simp [tE]
        rw [hE] at hd
        rw [ih 0 x d hd]
        cases h with
        | nil => simp only [tE, Nat.cast_zero, sub_zero] at hd; omega
        | cons y h' => rw [cnt_zero_cons]; ring
      · rfl
    | succ R ihR =>
      intro p d hd
      rw [cnt_cons t (R + 1) p x h, cnt_cons t R p x h]
      by_cases hx : x = p
      · subst hx
        simp only [↓reduceIte]
        have hE : tE x (x :: h) = tE x h := by simp [tE]
        have hE' : tE (!x) (x :: h) = 1 + tE x h := by simp [tE]
        rw [hE] at hd
        rw [ih (R + 1) x d hd,
          ihR (!x) (d - 1) (by rw [hE']; push_cast at hd ⊢; linarith), List.length_cons]
        ring
      · have hx' : x = !p := by cases x <;> cases p <;> simp_all
        simp only [hx, ↓reduceIte, zero_add]
        refine ihR (!p) d ?_
        have : tE p (x :: h) = 1 + tE (!p) (x :: h) := by subst hx'; simp [tE]
        rw [this] at hd; push_cast at hd ⊢; linarith

/-- The cuttings of `h` into `R + 1` blocks, by the word `h·x` with the letter of the last block
put back: `Q^{W(hx)/2}·[C + 𝔡; 𝔡]` with `2𝔡 = R − E(hx)`, whether or not `h` ends with `x`. -/
lemma n10_cnt_append (t : F) (h : List Bool) (R : ℕ) (x : Bool) (d : ℤ)
    (hd : (R : ℤ) - tE false (h ++ [x]) = 2 * d) :
    cnt t (R + 1) false h = t ^ tW false 0 (h ++ [x]) * gG (t ^ 2) h.length d := by
  rw [tE_append] at hd
  rw [tW_append]
  simp only [tE, tW, zero_add, add_zero] at hd ⊢
  by_cases hx : x = h.getLastD false
  · simp only [hx, ↓reduceIte, add_zero] at hd ⊢
    exact cnt_eq t h (R + 1) false d (by push_cast; linarith)
  · simp only [hx, ↓reduceIte] at hd ⊢
    rw [n10_cnt_odd t h R false d (by push_cast at hd ⊢; linarith),
      cnt_eq t h R false d (by push_cast at hd ⊢; linarith)]
    ring

/-! ## Grouping by the number of turning vertices -/

lemma n10_sum_single (q W : F) (R C T : ℕ) (d : ℤ) (hd : (R : ℤ) - T = 2 * d) :
    ∑ j ∈ range (R / 2 + 1), gG q C (j : ℤ) * (if T = R - 2 * j then W else 0) =
      W * gG q C d := by
  rcases lt_or_ge d 0 with hneg | hpos
  · rw [gG, ite_eq_left hneg, mul_zero]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right (by omega), mul_zero]
  · obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e := ⟨d.toNat, by omega⟩
    rw [sum_eq_single e]
    · rw [ite_eq_left (by omega)]; ring
    · intro j hj hje
      rw [mem_range] at hj
      rw [ite_eq_right (by omega), mul_zero]
    · intro he
      rw [mem_range] at he
      omega

lemma n10_isP_append (w a E : ℤ) (h : List Bool) (x : Bool)
    (hE' : 1 ≤ E + stp x ∧ E + stp x ≤ w) (hE : 1 ≤ E ∧ E ≤ w) :
    isP w a (E + stp x) (h ++ [x]) ↔ isP w a E h := by
  simp only [isP, okW_append, hEnd_append, okW, hEnd]
  constructor
  · rintro ⟨⟨h1, -, -⟩, h3⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h2]
    exact ⟨⟨h1, hE, hE'⟩, rfl⟩

/-- **The contraction with the last block kept**: the paths of `[1, w+1]` with `R` turning
vertices are the paths `h·x` of `[1, w]` (`x` the letter of the last block) with the cuttings of
`h`. -/
theorem n10_contraction_app (t : F) (w a E : ℤ) (σ R C : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) (hE : 1 ≤ E ∧ E ≤ w)
    (hE' : 1 ≤ E + stp (nxt false R) ∧ E + stp (nxt false R) ≤ w) :
    n10_S t (w + 1) (a + σ) (E + off (nxt true R)) R (C + σ + R) =
      t ^ (R * σ + R.choose 2) * ∑ j ∈ range (R / 2 + 1),
        gG (t ^ 2) C (j : ℤ) * n10_S t w a (E + stp (nxt false R)) (R - 2 * j) (C + 1) := by
  rw [n10_S, contraction t w a E σ R C ha hσ1 hσ hE]
  congr 1
  simp only [n10_S, ← wsum_mul_left, ← wsum_sum]
  rw [wsum_succ_right]
  refine wsum_congr C fun h hl ↦ ?_
  have hxR : (if nxt false R then 1 else 0) = R % 2 := by
    rw [n10_nxt_false]
    rcases Nat.mod_two_eq_zero_or_one R with h0 | h0 <;> simp [h0]
  have key : ∀ y : Bool, (∑ j ∈ range (R / 2 + 1), gG (t ^ 2) C (j : ℤ) *
      (if isP w a (E + stp (nxt false R)) (h ++ [y]) ∧ tE false (h ++ [y]) = R - 2 * j then
        t ^ tW false 0 (h ++ [y]) else 0)) =
      if y = nxt false R then (if isP w a E h then cnt t (R + 1) false h else 0) else 0 := by
    intro y
    have hpar := n10_tE_parity h y
    split_ifs with hy hp
    · subst hy
      have hd : ∃ d : ℤ, (R : ℤ) - tE false (h ++ [nxt false R]) = 2 * d :=
        ⟨((R : ℤ) - tE false (h ++ [nxt false R])) / 2, by omega⟩
      obtain ⟨d, hd⟩ := hd
      rw [n10_cnt_append t h R _ d hd, hl, ← n10_sum_single _ _ R C _ d hd]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [(n10_isP_append w a E h _ hE' hE).2 hp, true_and]
    · subst hy
      refine sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right (fun h' ↦ hp ((n10_isP_append w a E h _ hE' hE).1 h'.1)), mul_zero]
    · refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [ite_eq_right, mul_zero]
      rintro ⟨-, hT⟩
      apply hy
      have : (if y then 1 else 0) = (if nxt false R then 1 else 0) := by omega
      revert this
      cases y <;> cases nxt false R <;> simp
  rw [key true, key false]
  cases nxt false R <;> simp

/-- **The contraction for the paths to the bottom**, `R` even. -/
theorem n10_contraction_bot (t : F) (w a : ℤ) (σ r C : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) :
    n10_S t (w + 1) (a + σ) 1 (2 * r) (C + σ + 2 * r) =
      t ^ (2 * r * σ + (2 * r).choose 2) * ∑ j ∈ range (r + 1),
        gG (t ^ 2) C (j : ℤ) * n10_S t w a 1 (2 * r - 2 * j) C := by
  have hE : (1 : ℤ) + off (nxt true (2 * r)) = 1 := by
    rw [(nxt_two_mul true r).1]; simp [off]
  have h1 := contraction t w a 1 σ (2 * r) C ha hσ1 hσ ⟨le_refl _, ha.1.trans ha.2⟩
  rw [hE] at h1
  rw [n10_S, h1]
  congr 1
  simp only [n10_S, ← wsum_mul_left, ← wsum_sum]
  refine wsum_congr C fun h hl ↦ ?_
  by_cases hp : isP w a 1 h
  · simp only [hp, true_and, ↓reduceIte]
    have hT := tE_bot hp
    have hd : ((2 * r : ℕ) : ℤ) - tE false h = 2 * ((r : ℤ) - nU false h) := by
      rw [hT]; push_cast; ring
    have h2 := n10_sum_single (t ^ 2) (t ^ tW false 0 h) (2 * r) C (tE false h) _ hd
    rw [show 2 * r / 2 + 1 = r + 1 by omega] at h2
    rw [h2, cnt_eq t h (2 * r + 1) false ((r : ℤ) - nU false h) (by push_cast at hd ⊢; linarith),
      hl]
  · simp [hp]

/-- **The contraction for the paths to the top**, `R` odd; the empty path of the smaller strip is
the cutting with all blocks empty. -/
theorem n10_contraction_top (t : F) (w a : ℤ) (σ r C : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) :
    n10_S t (w + 1) (a + σ) (w + 1) (2 * r + 1) (C + σ + (2 * r + 1)) =
      t ^ ((2 * r + 1) * σ + (2 * r + 1).choose 2) * (∑ j ∈ range (r + 1),
        gG (t ^ 2) C (j : ℤ) * n10_S t w a w (2 * r + 1 - 2 * j) C +
          if C = 0 ∧ a = w then 1 else 0) := by
  have hE : w + off (nxt true (2 * r + 1)) = w + 1 := by
    rw [(nxt_two_mul true r).2]; simp [off]
  have h1 := contraction t w a w σ (2 * r + 1) C ha hσ1 hσ ⟨ha.1.trans ha.2, le_refl _⟩
  rw [hE] at h1
  rw [n10_S, h1]
  congr 1
  have hx : (if C = 0 ∧ a = w then (1 : F) else 0) =
      wsum C (fun h ↦ if h = [] ∧ a = w then 1 else 0) := by
    cases C with
    | zero => simp [wsum]
    | succ C =>
      rw [ite_eq_right (by omega), wsum_congr _ (f' := fun _ ↦ 0) fun g hg ↦ ?_, wsum_zero]
      rw [ite_eq_right]
      rintro ⟨rfl, -⟩
      simp at hg
  rw [hx]
  simp only [n10_S, ← wsum_mul_left, ← wsum_sum, ← wsum_add]
  refine wsum_congr C fun h hl ↦ ?_
  by_cases hp : isP w a w h
  · simp only [hp, true_and, ↓reduceIte]
    rcases eq_or_ne h [] with rfl | hne
    · have haw : a = w := by simpa [isP, hEnd] using hp.2
      rw [cnt_nil, sum_eq_zero fun j hj ↦ ?_]
      · simp [haw]
      · rw [mem_range] at hj
        rw [ite_eq_right (by simp only [tE]; omega), mul_zero]
    · have hT := tE_top hp hne
      have hd : ((2 * r + 1 : ℕ) : ℤ) - tE false h = 2 * ((r : ℤ) + 1 - nU false h) := by
        have : (tE false h : ℤ) + 1 = 2 * nU false h := by exact_mod_cast hT
        push_cast; linarith
      have h2 := n10_sum_single (t ^ 2) (t ^ tW false 0 h) (2 * r + 1) C (tE false h) _ hd
      rw [show (2 * r + 1) / 2 + 1 = r + 1 by omega] at h2
      rw [h2, cnt_eq t h (2 * r + 1 + 1) false ((r : ℤ) + 1 - nU false h)
        (by push_cast at hd ⊢; linarith), hl, ite_eq_right (by simp [hne]), add_zero]
  · have : ¬(h = [] ∧ a = w) := by
      rintro ⟨rfl, rfl⟩
      exact hp ⟨⟨ha.1, le_refl _⟩, rfl⟩
    simp [hp, this]

/-! ## Paths from the top -/

/-- A path from the top of the strip starts with a down-step. -/
lemma n10_S_top_succ (t : F) (w E : ℤ) (R C : ℕ) (hw : 2 ≤ w) :
    n10_S t w w E R (C + 1) = t ^ R * n10_S t w (w - 1) E R C := by
  simp only [n10_S, wsum]
  rw [wsum_congr _ (f' := fun _ ↦ 0) fun g _ ↦ ?_, wsum_zero, zero_add, ← wsum_mul_left]
  · refine wsum_congr C fun g _ ↦ ?_
    have hiff : isP w w E (false :: g) ↔ isP w (w - 1) E g := by
      simp only [isP, okW, hEnd, stp, Bool.false_eq_true, ↓reduceIte]
      rw [show w + -1 = w - 1 by ring]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, le_refl _⟩, h1⟩, h2⟩
    have hT : tE false (false :: g) = tE false g := by simp [tE]
    have hW : tW false 0 (false :: g) = tW false 0 g + tE false g := by
      rw [tW_zero_cons]
    simp only [hiff, hT, hW]
    split_ifs with h
    · rw [pow_add, h.2]; ring
    · rw [mul_zero]
  · rw [ite_eq_right]
    rintro ⟨⟨h1, -⟩, -⟩
    have := first_false_of_top h1
    simp at this

lemma n10_S_top_zero (t : F) (w E : ℤ) (R : ℕ) (hw : 1 ≤ w) :
    n10_S t w w E R 0 = if E = w ∧ R = 0 then 1 else 0 := by
  simp only [n10_S, wsum, isP, okW, hEnd, tE, tW, pow_zero]
  by_cases h1 : w = E
  · subst h1
    by_cases h2 : R = 0 <;> simp [h2, hw, eq_comm]
  · have h1' : ¬E = w := fun h ↦ h1 h.symm
    simp [h1, h1']

end MockTheta.N10
