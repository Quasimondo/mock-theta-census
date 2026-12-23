module

public import MockTheta.LemmaP135
import Mathlib.Tactic

/-!
# Paths in a strip, cuttings and the contraction (v146, §2)

Words are lists of steps, `true = U` (up, `+1`) and `false = D` (down, `−1`). For a previous letter
`p` (the text's convention is `p = D`) the vertex `v` of a word is *turning* if its next letter
differs from the letter before it; `tW p v g` is the sum of the positions of the turning vertices
(the first vertex at position `v`), `tE p g` their number and `nU p g` the number of maximal runs
of `U`. `okW w a g` says that the walk from `a` stays in `[1, w]`, `hEnd a g` is its end.

`wsum n f` is the sum of `f` over all words of length `n`, `lsum R C f` the sum over the lists of
`R` natural numbers with sum `C`. `blk p r` is the word `p^{r₁}(¬p)^{r₂}p^{r₃}⋯` of a list of
block lengths (some possibly `0`), `cutS r` the sum of its cuts `r₁ + ⋯ + r_j`, `j < R`.

* Lemma P121 (`cnt_eq`): the cuttings of a word `h` into `R` blocks, weighted by `t^{Σ cuts}`, sum
  to `t^{W(h)}·[C + 𝔡; 𝔡]_{t²}` with `𝔡 = (R − 1 − E(h))/2`.
* Lemma P122 (`contraction`): the paths of a strip `[1, w+1]` with `R` factors correspond to the
  cuttings of the paths of `[1, w]`; with Lemma P121 the path sum of the larger strip is a sum over
  the paths of the smaller one with Gaussian binomial weights.
-/

@[expose] public section

open Finset

namespace MockTheta.Paths

/-! ## Words -/

/-- The height change of a step. -/
def stp (x : Bool) : ℤ := if x then 1 else -1

/-- The walk of `g` from `a` stays in `[1, w]` (all its heights, the first and the last). -/
def okW (w : ℤ) : ℤ → List Bool → Prop
  | a, [] => 1 ≤ a ∧ a ≤ w
  | a, x :: g => (1 ≤ a ∧ a ≤ w) ∧ okW w (a + stp x) g

instance decOkW (w : ℤ) : ∀ a g, Decidable (okW w a g)
  | a, [] => inferInstanceAs (Decidable (1 ≤ a ∧ a ≤ w))
  | a, x :: g =>
    have := decOkW w (a + stp x) g
    inferInstanceAs (Decidable ((1 ≤ a ∧ a ≤ w) ∧ okW w (a + stp x) g))

/-- The end of the walk of `g` from `a`. -/
def hEnd : ℤ → List Bool → ℤ
  | a, [] => a
  | a, x :: g => hEnd (a + stp x) g

/-- `g` is a path in `[1, w]` from `a` to `b`. -/
def isP (w a b : ℤ) (g : List Bool) : Prop := okW w a g ∧ hEnd a g = b

instance (w a b : ℤ) (g : List Bool) : Decidable (isP w a b g) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The sum of the positions of the turning vertices (previous letter `p`, first position `v`). -/
def tW : Bool → ℕ → List Bool → ℕ
  | _, _, [] => 0
  | p, v, x :: g => (if x = p then 0 else v) + tW x (v + 1) g

/-- The number of turning vertices. -/
def tE : Bool → List Bool → ℕ
  | _, [] => 0
  | p, x :: g => (if x = p then 0 else 1) + tE x g

/-- The number of maximal runs of `U`. -/
def nU : Bool → List Bool → ℕ
  | _, [] => 0
  | p, x :: g => (if x = true ∧ p = false then 1 else 0) + nU x g

lemma okW_bounds {w a : ℤ} {g : List Bool} (h : okW w a g) : 1 ≤ a ∧ a ≤ w := by
  cases g with
  | nil => exact h
  | cons x g => exact h.1

lemma tW_shift (p : Bool) (v c : ℕ) (g : List Bool) :
    tW p (v + c) g = tW p v g + c * tE p g := by
  induction g generalizing p v with
  | nil => simp [tW, tE]
  | cons x g ih =>
    simp only [tW, tE]
    rw [show v + c + 1 = (v + 1) + c by ring, ih]
    split_ifs <;> ring

lemma tW_zero_cons (p x : Bool) (g : List Bool) : tW p 0 (x :: g) = tW x 0 g + tE x g := by
  simp only [tW]
  rw [show (1 : ℕ) = 0 + 1 from rfl, tW_shift]
  split_ifs <;> ring

lemma okW_append (w a : ℤ) (g h : List Bool) :
    okW w a (g ++ h) ↔ okW w a g ∧ okW w (hEnd a g) h := by
  induction g generalizing a with
  | nil =>
    simp only [List.nil_append, okW, hEnd]
    exact ⟨fun h' ↦ ⟨okW_bounds h', h'⟩, fun h' ↦ h'.2⟩
  | cons x g ih =>
    simp only [List.cons_append, okW, hEnd, ih]
    tauto

lemma hEnd_append (a : ℤ) (g h : List Bool) : hEnd a (g ++ h) = hEnd (hEnd a g) h := by
  induction g generalizing a with
  | nil => rfl
  | cons x g ih => exact ih _

lemma tW_append (p : Bool) (v : ℕ) (g h : List Bool) :
    tW p v (g ++ h) = tW p v g + tW (g.getLastD p) (v + g.length) h := by
  induction g generalizing p v with
  | nil => simp [tW]
  | cons x g ih =>
    simp only [List.cons_append, tW, ih, List.getLastD_cons, List.length_cons]
    rw [show v + 1 + g.length = v + (g.length + 1) by ring]
    ring

lemma tE_append (p : Bool) (g h : List Bool) :
    tE p (g ++ h) = tE p g + tE (g.getLastD p) h := by
  induction g generalizing p with
  | nil => simp [tE]
  | cons x g ih =>
    simp only [List.cons_append, tE, ih, List.getLastD_cons]
    ring

lemma okW_replicate_false (w a : ℤ) (n : ℕ) (g : List Bool) :
    okW w a (List.replicate n false ++ g) ↔ (a ≤ w ∧ 1 ≤ a - n) ∧ okW w (a - n) g := by
  induction n generalizing a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, sub_zero]
    exact ⟨fun h ↦ ⟨⟨(okW_bounds h).2, (okW_bounds h).1⟩, h⟩, fun h ↦ h.2⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, okW, ih]
    simp only [stp, Bool.false_eq_true, ↓reduceIte, Nat.cast_succ]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      exact ⟨⟨h2, by linarith⟩, by rw [show a - (n + 1 : ℤ) = a + -1 - n by ring]; exact h5⟩
    · rintro ⟨⟨h1, h2⟩, h5⟩
      exact ⟨⟨by linarith, h1⟩, ⟨by linarith, by linarith⟩,
        by rw [show a + -1 - n = a - (n + 1 : ℤ) by ring]; exact h5⟩

lemma okW_replicate_true (w a : ℤ) (n : ℕ) (g : List Bool) :
    okW w a (List.replicate n true ++ g) ↔ (1 ≤ a ∧ a + n ≤ w) ∧ okW w (a + n) g := by
  induction n generalizing a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, add_zero]
    exact ⟨fun h ↦ ⟨okW_bounds h, h⟩, fun h ↦ h.2⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, okW, ih]
    simp only [stp, ↓reduceIte, Nat.cast_succ]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      exact ⟨⟨h1, by linarith⟩, by rw [show a + (n + 1 : ℤ) = a + 1 + n by ring]; exact h5⟩
    · rintro ⟨⟨h1, h2⟩, h5⟩
      exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩,
        by rw [show a + 1 + n = a + (n + 1 : ℤ) by ring]; exact h5⟩

lemma hEnd_replicate (a : ℤ) (x : Bool) (n : ℕ) (g : List Bool) :
    hEnd a (List.replicate n x ++ g) = hEnd (a + n * stp x) g := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, hEnd, ih]
    congr 1; push_cast; ring

/-! ## Sums over words and over lists of naturals -/

variable {F : Type*} [Field F]

/-- The sum of `f` over the words of length `n`. -/
def wsum : ℕ → (List Bool → F) → F
  | 0, f => f []
  | n + 1, f => wsum n (fun g ↦ f (true :: g)) + wsum n (fun g ↦ f (false :: g))

lemma wsum_add (n : ℕ) (f f' : List Bool → F) :
    wsum n (fun g ↦ f g + f' g) = wsum n f + wsum n f' := by
  induction n generalizing f f' with
  | zero => rfl
  | succ n ih => simp only [wsum, ih]; ring

lemma wsum_mul_left (n : ℕ) (c : F) (f : List Bool → F) :
    wsum n (fun g ↦ c * f g) = c * wsum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [wsum, ih]; ring

lemma wsum_zero (n : ℕ) : wsum n (fun _ ↦ (0 : F)) = 0 := by
  simpa using wsum_mul_left (F := F) n 0 (fun _ ↦ 0)

lemma wsum_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → List Bool → F) :
    wsum n (fun g ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, wsum n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [wsum, ih, sum_add_distrib]

lemma wsum_congr (n : ℕ) {f f' : List Bool → F} (h : ∀ g, g.length = n → f g = f' g) :
    wsum n f = wsum n f' := by
  induction n generalizing f f' with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [wsum]
    rw [ih fun g hg ↦ h _ (by simp [hg]), ih fun g hg ↦ h _ (by simp [hg])]

lemma wsum_append (a b : ℕ) (f : List Bool → F) :
    wsum (a + b) f = wsum a (fun g ↦ wsum b (fun h ↦ f (g ++ h))) := by
  induction a generalizing f with
  | zero => simp [wsum]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring]
    simp only [wsum, ih, List.cons_append]

lemma wsum_succ_right (n : ℕ) (f : List Bool → F) :
    wsum (n + 1) f = wsum n (fun g ↦ f (g ++ [true]) + f (g ++ [false])) := by
  rw [wsum_append]
  rfl

lemma wsum_ite_eq (n : ℕ) (x : List Bool) (hx : x.length = n) (c : F) :
    wsum n (fun g ↦ if g = x then c else 0) = c := by
  induction n generalizing x with
  | zero => simp [wsum, List.length_eq_zero_iff.1 hx]
  | succ n ih =>
    obtain ⟨y, x', rfl⟩ := List.exists_cons_of_length_eq_add_one hx
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
    simp only [wsum, List.cons.injEq]
    cases y
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, true_and, wsum_zero, zero_add]
      exact ih x' hx
    · simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, wsum_zero, add_zero]
      exact ih x' hx

/-- The sum of `f` over the lists of `R` natural numbers with sum `C`. -/
def lsum : ℕ → ℕ → (List ℕ → F) → F
  | 0, C, f => if C = 0 then f [] else 0
  | R + 1, C, f => ∑ r ∈ range (C + 1), lsum R (C - r) (fun rs ↦ f (r :: rs))

lemma lsum_add (R C : ℕ) (f f' : List ℕ → F) :
    lsum R C (fun r ↦ f r + f' r) = lsum R C f + lsum R C f' := by
  induction R generalizing C f f' with
  | zero => simp only [lsum]; split_ifs <;> simp
  | succ R ih => simp only [lsum, ih, sum_add_distrib]

lemma lsum_mul_left (R C : ℕ) (c : F) (f : List ℕ → F) :
    lsum R C (fun r ↦ c * f r) = c * lsum R C f := by
  induction R generalizing C f with
  | zero => simp only [lsum]; split_ifs <;> simp
  | succ R ih => simp only [lsum, ih, mul_sum]

lemma lsum_zero (R C : ℕ) : lsum R C (fun _ ↦ (0 : F)) = 0 := by
  simpa using lsum_mul_left (F := F) R C 0 (fun _ ↦ 0)

lemma lsum_congr (R C : ℕ) {f f' : List ℕ → F}
    (h : ∀ r, r.length = R → r.sum = C → f r = f' r) : lsum R C f = lsum R C f' := by
  induction R generalizing C f f' with
  | zero =>
    simp only [lsum]; split_ifs with hC
    · exact h [] rfl (by simp [hC])
    · rfl
  | succ R ih =>
    simp only [lsum]
    refine sum_congr rfl fun r hr ↦ ih _ fun rs h1 h2 ↦ h _ (by simp [h1]) ?_
    rw [mem_range] at hr
    simp [h2]; omega

lemma lsum_wsum (R C n : ℕ) (φ : List ℕ → List Bool → F) :
    lsum R C (fun r ↦ wsum n (φ r)) = wsum n (fun h ↦ lsum R C (fun r ↦ φ r h)) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => simp only [wsum, lsum_add, ih]

lemma lsum_zero_sum (R : ℕ) (f : List ℕ → F) : lsum R 0 f = f (List.replicate R 0) := by
  induction R generalizing f with
  | zero => simp [lsum]
  | succ R ih => simp [lsum, ih, List.replicate_succ]

/-! ## Blocks and cuts -/

/-- The word `p^{r₁}(¬p)^{r₂}p^{r₃}⋯` of a list of block lengths. -/
def blk : Bool → List ℕ → List Bool
  | _, [] => []
  | p, r :: rs => List.replicate r p ++ blk (!p) rs

/-- The sum of the cuts `t_j = r₁ + ⋯ + r_j`, `1 ≤ j < R`. -/
def cutS : List ℕ → ℕ
  | [] => 0
  | r :: rs => r * rs.length + cutS rs

lemma length_blk (p : Bool) (r : List ℕ) : (blk p r).length = r.sum := by
  induction r generalizing p with
  | nil => rfl
  | cons r rs ih => simp [blk, ih]

lemma blk_replicate_zero (p : Bool) (R : ℕ) : blk p (List.replicate R 0) = [] := by
  induction R generalizing p with
  | zero => rfl
  | succ R ih => simp [List.replicate_succ, blk, ih]

lemma cutS_replicate_zero (R : ℕ) : cutS (List.replicate R 0) = 0 := by
  induction R with
  | zero => rfl
  | succ R ih => simp [List.replicate_succ, cutS, ih]

/-- The fibres of `r ↦ blk p r`: a sum over block lists is a sum over words. -/
lemma lsum_blk (t : F) (R C : ℕ) (p : Bool) (G : List Bool → F) :
    lsum R C (fun r ↦ G (blk p r) * t ^ cutS r) =
      wsum C (fun h ↦ G h * lsum R C (fun r ↦ if blk p r = h then t ^ cutS r else 0)) := by
  rw [lsum_congr R C (f' := fun r ↦ wsum C (fun h ↦
    if blk p r = h then G h * t ^ cutS r else 0)) fun r _ hs ↦ ?_, lsum_wsum]
  · refine wsum_congr C fun h _ ↦ ?_
    rw [← lsum_mul_left]
    refine lsum_congr R C fun r _ _ ↦ ?_
    split_ifs <;> simp
  · rw [show (fun h ↦ if blk p r = h then G h * t ^ cutS r else 0) =
      (fun h ↦ if h = blk p r then G (blk p r) * t ^ cutS r else 0) from
      funext fun h ↦ by
        by_cases e : blk p r = h
        · subst e; simp
        · simp [e, Ne.symm e]]
    exact (wsum_ite_eq C _ (by rw [length_blk, hs]) _).symm

/-! ## Lemma P121: cuttings -/

/-- The Gaussian binomial `[C + d; d]` in `q`, zero for `d < 0`. -/
noncomputable def gG (q : F) (C : ℕ) (d : ℤ) : F :=
  if d < 0 then 0 else qChoose q (C + d.toNat) d.toNat

/-- The sum over the cuttings of `h` into `R` blocks (the first a power of `p`) of `t^{Σ cuts}`. -/
noncomputable def cnt (t : F) (R : ℕ) (p : Bool) (h : List Bool) : F :=
  lsum R h.length (fun r ↦ if blk p r = h then t ^ cutS r else 0)

lemma cnt_zero_nil (t : F) (p : Bool) : cnt t 0 p [] = 1 := by simp [cnt, lsum, blk, cutS]

lemma cnt_zero_cons (t : F) (p x : Bool) (h : List Bool) : cnt t 0 p (x :: h) = 0 := by
  simp [cnt, lsum]

lemma cnt_nil (t : F) (R : ℕ) (p : Bool) : cnt t R p [] = 1 := by
  rw [cnt, List.length_nil, lsum_zero_sum, blk_replicate_zero, cutS_replicate_zero]; simp

lemma cnt_cons (t : F) (R : ℕ) (p x : Bool) (h : List Bool) :
    cnt t (R + 1) p (x :: h) =
      (if x = p then t ^ R * cnt t (R + 1) p h else 0) + cnt t R (!p) (x :: h) := by
  simp only [cnt, lsum, List.length_cons]
  rw [sum_range_succ']
  congr 1
  swap
  · simp only [blk, List.replicate_zero, List.nil_append, cutS, zero_mul, zero_add,
      Nat.sub_zero]
  · split_ifs with hx
    · rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [show h.length + 1 - (j + 1) = h.length - j by omega, ← lsum_mul_left]
      refine lsum_congr _ _ fun rs hl _ ↦ ?_
      simp only [blk, List.replicate_succ, List.cons_append, List.cons.injEq, hx, true_and,
        cutS, hl]
      split_ifs <;> ring
    · refine (sum_congr rfl fun j _ ↦ ?_).trans (sum_const_zero)
      refine (lsum_congr _ _ fun rs _ _ ↦ ?_).trans (lsum_zero (F := F) R _)
      simp only [blk, List.replicate_succ, List.cons_append, List.cons.injEq]
      split_ifs with e
      · exact absurd e.1.symm hx
      · rfl

lemma qChoose_gG (q : F) (C : ℕ) (d : ℤ) (hd : 0 ≤ d) :
    gG q (C + 1) d = q ^ d.toNat * gG q C d + gG q (C + 1) (d - 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd
  · simp [gG, qChoose_zero]
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 1 := ⟨d.toNat - 1, by omega⟩
  simp only [gG, show ¬((e : ℤ) + 1 < 0) by omega, show ¬((e : ℤ) < 0) by omega,
    ↓reduceIte, add_sub_cancel_right, Int.toNat_natCast,
    show ((e : ℤ) + 1).toNat = e + 1 by omega]
  rw [show C + 1 + (e + 1) = (C + 1 + e) + 1 by ring, qChoose_succ_succ,
    show C + 1 + e = C + (e + 1) by ring]
  ring

/-- **Lemma P121** (v146): the cuttings of `h` into `R` blocks:
`Σ_r Q^{(t₁+⋯+t_{R−1})/2} = Q^{W(h)/2}·[C + 𝔡; C]`, `𝔡 = (R − 1 − E(h))/2`.

Scope: over any field, `Q = t²`; every word `h` (the empty one included) and every `R`, `𝔡` with
`R − 1 − E(h) = 2𝔡` (`[C + 𝔡; C] = 0` for `𝔡 < 0`); the cuttings are the lists of block lengths
(`cnt`, first block of the letter `p`). The bijection `r ↦ d` of the statement is
`K3.k3_cutEquiv` (`K3P121.lean`); the proof here is an induction on `h`.

[formalises: v146 Lemma P121 (the generating function of the cuttings)] -/
theorem cnt_eq (t : F) (h : List Bool) :
    ∀ (R : ℕ) (p : Bool) (d : ℤ), (R : ℤ) - 1 - tE p h = 2 * d →
      cnt t R p h = t ^ tW p 0 h * gG (t ^ 2) h.length d := by
  induction h with
  | nil =>
    intro R p d hd
    simp only [tE, Nat.cast_zero, sub_zero] at hd
    rw [cnt_nil, tW, pow_zero, one_mul, List.length_nil, gG,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_add, qChoose_self]
  | cons x h ih =>
    intro R
    induction R with
    | zero =>
      intro p d hd
      rw [cnt_zero_cons, gG, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), mul_zero]
    | succ R ihR =>
      intro p d hd
      rw [cnt_cons]
      by_cases hx : x = p
      · subst hx
        simp only [↓reduceIte]
        have hE : tE x (x :: h) = tE x h := by simp [tE]
        have hE' : tE (!x) (x :: h) = 1 + tE x h := by
          simp [tE]
        rw [hE] at hd
        rw [ih (R + 1) x d (by push_cast at hd ⊢; linarith),
          ihR (!x) (d - 1) (by rw [hE']; push_cast at hd ⊢; linarith),
          tW_zero_cons, tW_zero_cons, List.length_cons]
        by_cases hd0 : d < 0
        · simp [gG, hd0, show d - 1 < 0 by omega]
        push Not at hd0
        rw [qChoose_gG _ _ _ hd0, ← pow_mul,
          show R = tE x h + 2 * d.toNat by push_cast at hd; omega, pow_add, pow_add]
        ring
      · have hx' : x = !p := by cases x <;> cases p <;> simp_all
        simp only [hx, ↓reduceIte, zero_add]
        rw [ihR (!p) d ?_]
        · rw [tW_zero_cons, tW_zero_cons]
        · have : tE p (x :: h) = 1 + tE (!p) (x :: h) := by
            subst hx'; simp [tE]
          rw [this] at hd; push_cast at hd ⊢; linarith

/-! ## The number of turning vertices of a block word -/

lemma tE_replicate_append (p : Bool) (n : ℕ) (g : List Bool) :
    tE p (List.replicate n p ++ g) = tE p g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, tE, ih]

lemma tE_le_succ (p : Bool) (g : List Bool) : tE p g ≤ tE (!p) g + 1 := by
  cases g with
  | nil => simp [tE]
  | cons x g => simp only [tE]; split_ifs <;> simp_all <;> omega

/-- A block word with `R` blocks has at most `R − 1` turning vertices, with equality exactly if
all blocks after the first are non-empty. -/
lemma tE_blk (p : Bool) (r : ℕ) (rs : List ℕ) :
    tE p (blk p (r :: rs)) ≤ rs.length ∧
      (tE p (blk p (r :: rs)) = rs.length ↔ ∀ x ∈ rs, 1 ≤ x) := by
  induction h : rs.length using Nat.strong_induction_on generalizing p r rs with
  | _ n ih =>
    subst h
    rw [blk, tE_replicate_append]
    cases rs with
    | nil => simp [blk, tE]
    | cons s ss =>
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp only [blk, List.replicate_zero, List.nil_append, Bool.not_not, List.length_cons,
          List.mem_cons, forall_eq_or_imp, nonpos_iff_eq_zero, one_ne_zero, false_and,
          iff_false]
        cases ss with
        | nil => simp [blk, tE]
        | cons u us =>
          have := (ih us.length (by simp) p u us rfl).1
          simp only [List.length_cons] at this ⊢
          omega
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hih := ih ss.length (by simp) (!p) s' ss rfl
        have hnp : (!p) ≠ p := by cases p <;> decide
        rw [blk] at hih
        simp only [blk, Bool.not_not, List.replicate_succ, List.cons_append, tE, hnp,
          ↓reduceIte] at hih ⊢
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp, le_add_iff_nonneg_left,
          zero_le, true_and]
        constructor
        · omega
        · rw [← hih.2]; omega

/-! ## Shifting the blocks -/

lemma lsum_pos_small (R C : ℕ) (hC : C < R) (f : List ℕ → F) :
    lsum R C (fun xs ↦ if ∀ x ∈ xs, 1 ≤ x then f xs else 0) = 0 := by
  refine (lsum_congr R C fun xs hl hs ↦ ?_).trans (lsum_zero R C)
  rw [ite_eq_right_iff]
  intro h
  have := List.length_le_sum_of_one_le xs h
  omega

lemma lsum_pos_tail (R C : ℕ) (f : List ℕ → F) :
    lsum R (C + R) (fun xs ↦ if ∀ x ∈ xs, 1 ≤ x then f xs else 0) =
      lsum R C (fun xs ↦ f (xs.map (· + 1))) := by
  induction R generalizing C f with
  | zero => simp [lsum]
  | succ R ih =>
    simp only [lsum]
    rw [show C + (R + 1) + 1 = (C + R + 1) + 1 by ring, sum_range_succ']
    have h0 : lsum R (C + (R + 1) - 0)
        (fun rs : List ℕ ↦ if ∀ x ∈ (0 : ℕ) :: rs, 1 ≤ x then f (0 :: rs) else 0) = 0 :=
      (lsum_congr _ _ fun rs _ _ ↦ by simp).trans (lsum_zero _ _)
    rw [h0, add_zero, show C + R + 1 = (C + 1) + R by ring, sum_range_add]
    have h1 : ∑ y ∈ range R, lsum R (C + (R + 1) - (C + 1 + y + 1))
        (fun rs ↦ if ∀ x ∈ (C + 1 + y + 1) :: rs, 1 ≤ x then f ((C + 1 + y + 1) :: rs) else 0)
        = 0 := by
      refine sum_eq_zero fun y hy ↦ ?_
      rw [mem_range] at hy
      refine (lsum_congr _ _ fun rs _ _ ↦ ?_).trans (lsum_pos_small R
        (C + (R + 1) - (C + 1 + y + 1)) (by omega) (fun rs ↦ f ((C + 1 + y + 1) :: rs)))
      simp
    rw [h1, add_zero]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_range] at hx
    rw [show C + (R + 1) - (x + 1) = (C - x) + R by omega]
    refine (lsum_congr _ _ fun rs _ _ ↦ ?_).trans ((ih (C - x)
      (fun zs ↦ f ((x + 1) :: zs))).trans (lsum_congr _ _ fun rs _ _ ↦ ?_))
    · simp
    · simp

/-- The contraction on block lengths: `(r₁, r₂, …) ↦ (r₁ + σ, r₂ + 1, …)`. -/
def shiftL (σ : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => (r + σ) :: rs.map (· + 1)

lemma lsum_shift (R σ C : ℕ) (f : List ℕ → F) :
    lsum (R + 1) (C + σ + R)
        (fun ρ ↦ if σ ≤ ρ.headD 0 ∧ ∀ x ∈ ρ.tail, 1 ≤ x then f ρ else 0) =
      lsum (R + 1) C (fun r ↦ f (shiftL σ r)) := by
  simp only [lsum]
  rw [show C + σ + R + 1 = σ + (C + R + 1) by ring, sum_range_add]
  have h0 : ∑ x ∈ range σ, lsum R (C + σ + R - x)
      (fun rs ↦ if σ ≤ (x :: rs).headD 0 ∧ ∀ y ∈ (x :: rs).tail, 1 ≤ y then f (x :: rs) else 0)
      = 0 := by
    refine sum_eq_zero fun x hx ↦ ?_
    rw [mem_range] at hx
    refine (lsum_congr _ _ fun rs _ _ ↦ ?_).trans (lsum_zero _ _)
    split_ifs with h
    · simp only [List.headD_cons] at h; omega
    · rfl
  rw [h0, zero_add, show C + R + 1 = (C + 1) + R by ring, sum_range_add]
  have h1 : ∑ y ∈ range R, lsum R (C + σ + R - (σ + (C + 1 + y)))
      (fun rs ↦ if σ ≤ ((σ + (C + 1 + y)) :: rs).headD 0 ∧
        ∀ z ∈ ((σ + (C + 1 + y)) :: rs).tail, 1 ≤ z then f ((σ + (C + 1 + y)) :: rs) else 0)
      = 0 := by
    refine sum_eq_zero fun y hy ↦ ?_
    rw [mem_range] at hy
    refine (lsum_congr _ _ fun rs _ _ ↦ ?_).trans (lsum_pos_small R
      (C + σ + R - (σ + (C + 1 + y))) (by omega) (fun rs ↦ f ((σ + (C + 1 + y)) :: rs)))
    simp
  rw [h1, add_zero]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [mem_range] at hy
  rw [show C + σ + R - (σ + y) = (C - y) + R by omega]
  refine (lsum_congr _ _ fun rs _ _ ↦ ?_).trans ((lsum_pos_tail R (C - y)
    (fun zs ↦ f ((y + σ) :: zs))).trans (lsum_congr _ _ fun rs _ _ ↦ ?_))
  · simp [add_comm y σ]
  · simp [shiftL]

lemma cutS_map_succ (xs : List ℕ) :
    cutS (xs.map (· + 1)) = cutS xs + xs.length.choose 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, cutS, List.length_map, ih, List.length_cons,
      Nat.choose_succ_succ', Nat.choose_one_right]
    ring

lemma cutS_shiftL (σ r : ℕ) (rs : List ℕ) :
    cutS (shiftL σ (r :: rs)) = cutS (r :: rs) + rs.length * σ + rs.length.choose 2 := by
  simp only [shiftL, cutS, List.length_map, cutS_map_succ]
  ring

/-! ## Lemma P122: the contraction -/

/-- The offset of the larger strip before a block of letter `p` (`1` before a down-block). -/
def off (p : Bool) : ℤ := if p then 0 else 1

/-- The letter of the block after `n` further blocks. -/
def nxt : Bool → ℕ → Bool
  | p, 0 => p
  | p, n + 1 => nxt (!p) n

lemma ok_succ (w : ℤ) (E : ℤ) (hE : 1 ≤ E ∧ E ≤ w) (p : Bool) (rs : List ℕ) (H : ℤ) :
    (okW (w + 1) (H + off p) (blk p (rs.map (· + 1))) ∧
        hEnd (H + off p) (blk p (rs.map (· + 1))) = E + off (nxt p rs.length)) ↔
      (okW w H (blk p rs) ∧ hEnd H (blk p rs) = E) := by
  induction rs generalizing p H with
  | nil =>
    simp only [List.map_nil, blk, okW, hEnd, List.length_nil, nxt, add_left_inj]
    constructor
    · rintro ⟨-, rfl⟩; exact ⟨hE, rfl⟩
    · rintro ⟨-, rfl⟩; refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp only [off] <;> split_ifs <;> omega
  | cons s ss ih =>
    simp only [List.map_cons, blk, List.length_cons, nxt]
    cases p with
    | true =>
      have h := ih false (H + s)
      simp only [off, Bool.false_eq_true, ↓reduceIte] at h
      simp only [off, ↓reduceIte, add_zero, Bool.not_true, okW_replicate_true, hEnd_replicate,
        stp, mul_one]
      rw [show H + ((s + 1 : ℕ) : ℤ) = H + s + 1 by push_cast; ring]
      simp only [and_assoc]
      rw [h]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, h3⟩
    | false =>
      have h := ih true (H - s)
      simp only [off, ↓reduceIte, add_zero] at h
      simp only [off, Bool.false_eq_true, ↓reduceIte, Bool.not_false, okW_replicate_false,
        hEnd_replicate, stp, mul_neg, mul_one]
      rw [show H + 1 - ((s + 1 : ℕ) : ℤ) = H - s by push_cast; ring,
        show H + 1 + -((s + 1 : ℕ) : ℤ) = H - s by push_cast; ring,
        show H + -(s : ℤ) = H - s by ring]
      simp only [and_assoc]
      rw [h]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, h2, h3⟩

/-- **Lemma P122** (v146), (i) and (ii): the contracted word of a path of `[1, w+1]` from `a + σ`
(blocks `r₁ + σ, r₂ + 1, …`) is a path of `[1, w]` from `a` (blocks `r₁, r₂, …`). -/
lemma contr_path (w a E : ℤ) (σ : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1) (hσ : σ = 1 → a = w)
    (hE : 1 ≤ E ∧ E ≤ w) (r : ℕ) (rs : List ℕ) :
    isP (w + 1) (a + σ) (E + off (nxt true rs.length)) (blk false (shiftL σ (r :: rs))) ↔
      isP w a E (blk false (r :: rs)) := by
  have h := ok_succ w E hE true rs (a - r)
  simp only [off, ↓reduceIte, add_zero] at h
  simp only [isP, shiftL, blk, Bool.not_false, okW_replicate_false, hEnd_replicate, stp,
    Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, off]
  rw [show a + σ - ((r + σ : ℕ) : ℤ) = a - r by push_cast; ring,
    show a + σ + -((r + σ : ℕ) : ℤ) = a - r by push_cast; ring,
    show a + -(r : ℤ) = a - r by ring]
  simp only [and_assoc]
  rw [h]
  have : a + σ ≤ w + 1 := by
    rcases Nat.eq_zero_or_pos σ with h0 | h0
    · simp [h0]; linarith [ha.2]
    · have := hσ (by omega); subst this; omega
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨ha.2, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨this, h2, h3⟩

/-- With all blocks after the first non-empty, a path from the top `w + 1` (`σ = 1`) starts with a
non-empty down-block. -/
lemma head_ge (w a E : ℤ) (σ : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1) (hσ : σ = 1 → a = w)
    (hE : 1 ≤ E ∧ E ≤ w) (r : ℕ) (rs : List ℕ) (hrs : ∀ x ∈ rs, 1 ≤ x)
    (h : isP (w + 1) (a + σ) (E + off (nxt true rs.length)) (blk false (r :: rs))) : σ ≤ r := by
  by_contra hr
  have hσ1 : σ = 1 := by omega
  have hr0 : r = 0 := by omega
  subst hr0
  obtain rfl := hσ hσ1
  subst hσ1
  cases rs with
  | nil =>
    simp only [isP, blk, List.replicate_zero, List.append_nil, hEnd, List.length_nil, nxt, off,
      ↓reduceIte, add_zero] at h
    push_cast at h; omega
  | cons s ss =>
    have hs := hrs s (by simp)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [isP, blk, List.replicate_zero, List.nil_append, Bool.not_false,
      List.replicate_succ, List.cons_append, okW, stp, ↓reduceIte] at h
    have := okW_bounds h.1.2
    push_cast at this; omega

/-- **Lemmas P121 and P122** (v146) together: the path sum of the strip `[1, w+1]` over the paths
with `R′ + 1` factors is `t^{R′σ + R′(R′−1)/2}` times the sum over the paths of `[1, w]` with the
number of their cuttings into `R′ + 1` blocks.

Scope: over any field, `Q = t²`; `w ≥ 1`, `σ ∈ {0, 1}`, `1 ≤ a ≤ w`, `a = w` if `σ = 1`, , the end
`β′ = E` of `h` with `1 ≤ E ≤ w` and the end `β` of `g` equal to `E` or `E + 1` by the parity of
`R` (`off`, `nxt`; the text has `E = 1` and `E = w`). Lemma P122 (ii) and
(iii) in summed form: the weighted count over `𝒢` equals the weighted count over the pairs
`(h, r)`; the bijection and (i) are `K3.k3_conEquiv` and `K3.lemmaP122` (`K3P121.lean`).

[formalises: v146 Lemma P122 (ii and iii, summed over the paths)] -/
theorem contraction (t : F) (w a E : ℤ) (σ R' C : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) (hE : 1 ≤ E ∧ E ≤ w) :
    wsum (C + σ + R') (fun g ↦ if isP (w + 1) (a + σ) (E + off (nxt true R')) g ∧
        tE false g = R' then t ^ tW false 0 g else 0) =
      t ^ (R' * σ + R'.choose 2) *
        wsum C (fun h ↦ if isP w a E h then cnt t (R' + 1) false h else 0) := by
  set G : List Bool → F := fun g ↦
    if isP (w + 1) (a + σ) (E + off (nxt true R')) g ∧ tE false g = R' then 1 else 0 with hG
  have step1 : wsum (C + σ + R') (fun g ↦ if isP (w + 1) (a + σ) (E + off (nxt true R')) g ∧
      tE false g = R' then t ^ tW false 0 g else 0) =
      wsum (C + σ + R') (fun g ↦ G g * cnt t (R' + 1) false g) := by
    refine wsum_congr _ fun g _ ↦ ?_
    simp only [hG]
    split_ifs with h
    · rw [one_mul, cnt_eq t g (R' + 1) false 0 (by rw [h.2]; push_cast; ring), gG]
      simp
    · simp
  rw [step1, wsum_congr (C + σ + R') (f' := fun g ↦ G g * lsum (R' + 1) (C + σ + R')
    (fun r ↦ if blk false r = g then t ^ cutS r else 0)) fun g hg ↦ by rw [cnt, hg],
    ← lsum_blk]
  have step2 : lsum (R' + 1) (C + σ + R') (fun ρ ↦ G (blk false ρ) * t ^ cutS ρ) =
      lsum (R' + 1) (C + σ + R') (fun ρ ↦ if σ ≤ ρ.headD 0 ∧ ∀ x ∈ ρ.tail, 1 ≤ x then
        (if isP (w + 1) (a + σ) (E + off (nxt true R')) (blk false ρ) then 1 else 0) *
          t ^ cutS ρ else 0) := by
    refine lsum_congr _ _ fun ρ hl _ ↦ ?_
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hT := tE_blk false r rs
    simp only [hG, List.headD_cons, List.tail_cons, hl] at hT ⊢
    by_cases hpos : ∀ x ∈ rs, 1 ≤ x
    · by_cases hp : isP (w + 1) (a + σ) (E + off (nxt true R')) (blk false (r :: rs))
      · have := head_ge w a E σ ha hσ1 hσ hE r rs hpos (by rw [hl]; exact hp)
        rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨hp, hT.2.2 hpos⟩ : _ ∧ _))]
        split_ifs with h2
        · rfl
        · exact absurd ⟨this, hpos⟩ h2
      · simp [hp]
    · have : tE false (blk false (r :: rs)) ≠ R' := fun h ↦ hpos (hT.2.1 h)
      simp [this, hpos]
  have step3 : wsum C (fun h ↦ if isP w a E h then cnt t (R' + 1) false h else 0) =
      wsum C (fun h ↦ (if isP w a E h then (1 : F) else 0) *
        lsum (R' + 1) C (fun r ↦ if blk false r = h then t ^ cutS r else 0)) :=
    wsum_congr _ fun h hh ↦ by rw [cnt, hh]; split_ifs <;> simp
  rw [step2, lsum_shift, step3, ← lsum_blk, ← lsum_mul_left]
  refine lsum_congr _ _ fun r hl _ ↦ ?_
  obtain ⟨r₁, rs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
  subst hl
  simp only [contr_path w a E σ ha hσ1 hσ hE r₁ rs]
  rw [cutS_shiftL, pow_add, pow_add]
  split_ifs <;> ring

end MockTheta.Paths
