module

public import MockTheta.Paths
import Mathlib.Tactic

/-!
# Theorem 143 (a) of v146: the multiple sums of the rule are path sums

`PhiR q ℓ b i n C` is the `Φ_i(n, C)` of v146 §3 (at `q = Q`), defined by the recursion `(R)`:
`Φ₀(n, C) = δ_{n,0}δ_{C,0}` and

  `Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′}·Σ_{n≤n′} [n′ − n + C; C]·Φ_i(n, C)`,
  `C = C′ − 2n′ − χ_{i+1} + b`.

`pS t w a E n C` is the sum of `t^{W(h)}` (`t² = Q`) over the paths `h` of `C` steps in `[1, w]`
from `a` to `E` with `n(h) = n` runs of up-steps. The claim `(P_i)` of v146 is `phiR_paths0`
(`b = 0`, paths to `1`) and `phiR_paths1` (`b = 1`, paths to the top `i + 1`).
-/

@[expose] public section

open Finset

namespace MockTheta.Paths

variable {F : Type*} [Field F]

/-! ## Turning vertices, runs and the last step -/

lemma tE_le_length (p : Bool) (g : List Bool) : tE p g ≤ g.length := by
  induction g generalizing p with
  | nil => simp [tE]
  | cons x g ih => simp only [tE, List.length_cons]; have := ih x; split_ifs <;> omega

lemma tE_add_last (p : Bool) (g : List Bool) :
    tE p g + (if g.getLastD p then 1 else 0) = 2 * nU p g + (if p then 1 else 0) := by
  induction g generalizing p with
  | nil => simp [tE, nU]
  | cons x g ih =>
    simp only [tE, nU, List.getLastD_cons]
    have := ih x
    cases x <;> cases p <;> simp_all <;> omega

lemma last_bot {w : ℤ} (g : List Bool) : ∀ (a : ℤ) (p : Bool), okW w a g → hEnd a g = 1 →
    g = [] ∨ g.getLastD p = false := by
  induction g with
  | nil => intro a p _ _; exact Or.inl rfl
  | cons x g ih =>
    intro a p hok hE
    right
    rw [List.getLastD_cons]
    rcases ih (a + stp x) x hok.2 hE with rfl | h
    · have := hok.1
      simp only [hEnd] at hE
      cases x
      · rfl
      · simp only [stp, ↓reduceIte] at hE; omega
    · exact h

lemma last_top {w : ℤ} (g : List Bool) : ∀ (a : ℤ) (p : Bool), okW w a g → hEnd a g = w →
    g = [] ∨ g.getLastD p = true := by
  induction g with
  | nil => intro a p _ _; exact Or.inl rfl
  | cons x g ih =>
    intro a p hok hE
    right
    rw [List.getLastD_cons]
    rcases ih (a + stp x) x hok.2 hE with rfl | h
    · have := hok.1
      simp only [hEnd] at hE
      cases x
      · simp only [stp, Bool.false_eq_true, ↓reduceIte] at hE; omega
      · rfl
    · exact h

/-- A path that ends at the bottom has `E(h) = 2n(h)`. -/
lemma tE_bot {w a : ℤ} {g : List Bool} (h : isP w a 1 g) : tE false g = 2 * nU false g := by
  have h1 := tE_add_last false g
  rcases last_bot g a false h.1 h.2 with rfl | h2
  · simp [tE, nU]
  · simp only [h2, Bool.false_eq_true, ↓reduceIte, add_zero] at h1; exact h1

/-- A non-empty path that ends at the top has `E(h) = 2n(h) − 1`. -/
lemma tE_top {w a : ℤ} {g : List Bool} (h : isP w a w g) (hg : g ≠ []) :
    tE false g + 1 = 2 * nU false g := by
  have h1 := tE_add_last false g
  rcases last_top g a false h.1 h.2 with rfl | h2
  · exact absurd rfl hg
  · simp only [h2, ↓reduceIte] at h1; exact h1

lemma nU_nil (p : Bool) : nU p [] = 0 := rfl

lemma first_false_of_top {w : ℤ} {x : Bool} {g : List Bool} (h : okW w w (x :: g)) :
    x = false := by
  have := okW_bounds h.2
  cases x
  · rfl
  · exfalso; simp only [stp, ↓reduceIte] at this; omega

lemma nxt_two_mul (p : Bool) (n : ℕ) : nxt p (2 * n) = p ∧ nxt p (2 * n + 1) = !p := by
  induction n generalizing p with
  | zero => simp [nxt]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    refine ⟨?_, ?_⟩
    · change nxt (!p) (2 * n + 1) = p
      rw [(ih (!p)).2, Bool.not_not]
    · change nxt (!!p) (2 * n + 1) = !p
      rw [Bool.not_not, (ih p).2]

/-- A path of the larger strip with `R′ + 1` factors has at least `σ + R′` steps. -/
lemma len_ge (w a E : ℤ) (σ R' : ℕ) (hσ1 : σ ≤ 1) (hσ : σ = 1 → a = w)
    (hE : 1 ≤ E ∧ E ≤ w) (g : List Bool)
    (hg : isP (w + 1) (a + σ) (E + off (nxt true R')) g) (hT : tE false g = R') :
    σ + R' ≤ g.length := by
  rcases Nat.eq_zero_or_pos σ with h0 | h0
  · subst h0; have := tE_le_length false g; omega
  · have h1 : σ = 1 := by omega
    obtain rfl := hσ h1
    subst h1
    cases g with
    | nil =>
      exfalso
      simp only [tE] at hT
      subst hT
      simp only [isP, hEnd, nxt, off, ↓reduceIte, Nat.cast_one] at hg
      omega
    | cons x g =>
      simp only [Nat.cast_one] at hg
      have hx : x = false := first_false_of_top hg.1
      subst hx
      simp only [tE, ↓reduceIte, zero_add] at hT
      have := tE_le_length false g
      simp only [List.length_cons]; omega

/-! ## Path sums -/

/-- `Σ_h t^{W(h)}` over the paths `h` of `C` steps in `[1, w]` from `a` to `E` with `n(h) = n`. -/
noncomputable def pS (t : F) (w a E : ℤ) (n C : ℕ) : F :=
  wsum C (fun h ↦ if isP w a E h ∧ nU false h = n then t ^ tW false 0 h else 0)

lemma wsum_group (t : F) (w a E : ℤ) (C n' : ℕ) :
    wsum C (fun h ↦ if isP w a E h then t ^ tW false 0 h * gG (t ^ 2) C ((n' : ℤ) - nU false h)
      else 0) = ∑ n ∈ range (n' + 1), gG (t ^ 2) C ((n' : ℤ) - n) * pS t w a E n C := by
  simp only [pS, ← wsum_mul_left, ← wsum_sum]
  refine wsum_congr C fun h _ ↦ ?_
  by_cases hp : isP w a E h
  · simp only [hp, true_and, ↓reduceIte, mul_ite, mul_zero]
    rw [sum_ite_eq]
    split_ifs with hn
    · ring
    · rw [mem_range] at hn
      rw [gG, ite_eq_left (by omega)]; ring
  · simp [hp]

/-- The paths of the strip `[1, 1]` from `1`: only the empty one. -/
lemma pS_one (t : F) (E : ℤ) (n C : ℕ) :
    pS t 1 1 E n C = if n = 0 ∧ C = 0 ∧ E = 1 then 1 else 0 := by
  cases C with
  | zero =>
    simp only [pS, wsum, isP, okW, hEnd, nU, tW, pow_zero]
    by_cases hE : E = 1 <;> by_cases hn : n = 0 <;> simp [hE, hn, eq_comm]
  | succ C =>
    rw [ite_eq_right (by omega), pS, wsum_congr _ (f' := fun _ ↦ 0) fun g hg ↦ ?_, wsum_zero]
    obtain ⟨x, g', rfl⟩ := List.exists_cons_of_length_eq_add_one hg
    rw [ite_eq_right]
    rintro ⟨⟨⟨-, h2⟩, -⟩, -⟩
    have := okW_bounds h2
    cases x <;> simp [stp] at this

/-- The paths to the top with no up-run: only the empty one. -/
lemma pS_zero_top (t : F) (w a : ℤ) (ha : 1 ≤ a) (C : ℕ) :
    pS t w a w 0 C = if C = 0 ∧ a = w then 1 else 0 := by
  have hall : ∀ g : List Bool, nU false g = 0 → g = List.replicate g.length false := by
    intro g
    induction g with
    | nil => simp
    | cons x g ih =>
      cases x
      · simp only [nU, Bool.false_eq_true, false_and, ↓reduceIte, zero_add, List.length_cons,
          List.replicate_succ]
        intro h; rw [← ih h]
      · simp [nU]
  rw [pS]
  by_cases hC : C = 0
  · subst hC
    simp only [wsum, isP, okW, hEnd, nU, tW, pow_zero]
    by_cases haw : a = w
    · subst haw; simp [ha]
    · simp [haw]
  · rw [ite_eq_right (by tauto), wsum_congr _ (f' := fun _ ↦ 0) fun g hg ↦ ?_, wsum_zero]
    rw [ite_eq_right]
    rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := hall g h3
    rw [h4, ← List.append_nil (List.replicate _ _), hEnd_replicate] at h2
    have := okW_bounds h1
    simp only [hEnd, stp, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one] at h2
    omega

/-! ## The recursion (R) -/

/-- `χ_{i+1} = [ℓ > i + 1]`. -/
def chi (ℓ i : ℕ) : ℕ := if i + 1 < ℓ then 1 else 0

/-- `a_i = min(i + 1, ℓ)`, the start of the paths in the strip `[1, i + 1]`. -/
def aI (ℓ i : ℕ) : ℕ := min (i + 1) ℓ

/-- `Φ_i(n, C)` of v146 §3, by the recursion `(R)`; `q = Q`. -/
noncomputable def PhiR (q : F) (ℓ b : ℕ) : ℕ → ℕ → ℤ → F
  | 0, n, C => if n = 0 ∧ C = 0 then 1 else 0
  | i + 1, n', C' =>
    if C' - 2 * n' - chi ℓ i + b < 0 then 0 else
      q ^ (n' ^ 2 - n' + chi ℓ i * n') *
        ∑ n ∈ range (n' + 1), gG q (C' - 2 * n' - chi ℓ i + b).toNat ((n' : ℤ) - n) *
          PhiR q ℓ b i n (C' - 2 * n' - chi ℓ i + b)

lemma choose_even (n : ℕ) : (((2 * n).choose 2 : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 - n := by
  have h : (((2 * n).choose 2 : ℕ) : ℚ) = 2 * (n : ℚ) ^ 2 - n := by
    rw [Nat.cast_choose_two]; push_cast; ring
  exact_mod_cast h

lemma choose_odd (m : ℕ) : (((2 * m + 1).choose 2 : ℕ) : ℤ) = 2 * (m : ℤ) ^ 2 + m := by
  have h : (((2 * m + 1).choose 2 : ℕ) : ℚ) = 2 * (m : ℚ) ^ 2 + m := by
    rw [Nat.cast_choose_two]; push_cast; ring
  exact_mod_cast h

lemma exp_R (n' c : ℕ) :
    ((2 * (n' ^ 2 - n' + c * n') : ℕ) : ℤ) = 2 * n' ^ 2 - 2 * n' + 2 * c * n' := by
  have : n' ≤ n' ^ 2 := Nat.le_self_pow two_ne_zero n'
  push_cast [Nat.cast_sub this]; ring

/-- One step of `(P_i)` for `b = 0`: the contraction (Lemma P122) with the count of the cuttings
(Lemma P121). -/
lemma step0 (t : F) (w a : ℤ) (σ : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1) (hσ : σ = 1 → a = w)
    (n' C : ℕ) :
    pS t (w + 1) (a + σ) 1 n' (C + σ + 2 * n') =
      t ^ (2 * n' * σ + (2 * n').choose 2) *
        ∑ n ∈ range (n' + 1), gG (t ^ 2) C ((n' : ℤ) - n) * pS t w a 1 n C := by
  have hE : (1 : ℤ) + off (nxt true (2 * n')) = 1 := by
    rw [(nxt_two_mul true n').1]; simp [off]
  rw [← wsum_group, pS]
  rw [wsum_congr _ (f' := fun g ↦ if isP (w + 1) (a + σ) (1 + off (nxt true (2 * n'))) g ∧
    tE false g = 2 * n' then t ^ tW false 0 g else 0) fun g _ ↦ ?_]
  · rw [contraction t w a 1 σ (2 * n') C ha hσ1 hσ ⟨le_refl _, ha.1.trans ha.2⟩]
    congr 1
    refine wsum_congr C fun h hl ↦ ?_
    split_ifs with hp
    · rw [cnt_eq t h (2 * n' + 1) false ((n' : ℤ) - nU false h)
        (by rw [tE_bot hp]; push_cast; ring),
        hl]
    · rfl
  · rw [hE]
    by_cases hp : isP (w + 1) (a + σ) 1 g
    · rw [tE_bot hp]; simp only [hp, true_and]
      congr 1; apply propext; omega
    · simp [hp]

lemma step0_zero (t : F) (w a : ℤ) (σ : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) (n' C' : ℕ) (hC : C' < σ + 2 * n') :
    pS t (w + 1) (a + σ) 1 n' C' = 0 := by
  rw [pS, wsum_congr _ (f' := fun _ ↦ 0) fun g hg ↦ ?_, wsum_zero]
  rw [ite_eq_right]
  rintro ⟨hp, hn⟩
  have hT : tE false g = 2 * n' := by rw [tE_bot hp, hn]
  have hE : (1 : ℤ) + off (nxt true (2 * n')) = 1 := by
    rw [(nxt_two_mul true n').1]; simp [off]
  have := len_ge w a 1 σ (2 * n') hσ1 hσ ⟨le_refl _, ha.1.trans ha.2⟩ g (by rw [hE]; exact hp) hT
  omega

/-- **(P_i) of v146 for `b = 0`**: `Φ_i(n, C) = Q^{−(C−μ_i)/4}·Σ_h Q^{W(h)/2}` over the paths `h`
of `C` steps in `[1, i+1]` from `a_i` to `1` with `n(h) = n`, `μ_i = a_i − 1`; `Q = t²`. -/
theorem phiR_paths0 (t : F) (ht : t ≠ 0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i : ℕ) : ∀ (n C : ℕ),
    PhiR (t ^ 2) ℓ 0 i n C = t ^ (((aI ℓ i : ℤ) - 1 - C) / 2) * pS t (i + 1) (aI ℓ i) 1 n C := by
  induction i with
  | zero =>
    intro n C
    have h1 : aI ℓ 0 = 1 := by unfold aI; omega
    simp only [PhiR, h1, Nat.cast_one, Nat.cast_zero, zero_add, pS_one]
    by_cases hn : n = 0 <;> by_cases hC : C = 0 <;> simp [hn, hC]
  | succ i ih =>
    intro n' C'
    have hσ1 : chi ℓ i ≤ 1 := by unfold chi; split_ifs <;> omega
    have haI : aI ℓ (i + 1) = aI ℓ i + chi ℓ i := by unfold aI chi; split_ifs <;> omega
    have ha : 1 ≤ (aI ℓ i : ℤ) ∧ (aI ℓ i : ℤ) ≤ i + 1 := by
      have : 1 ≤ aI ℓ i ∧ aI ℓ i ≤ i + 1 := by unfold aI; omega
      exact_mod_cast this
    have hσ : chi ℓ i = 1 → (aI ℓ i : ℤ) = i + 1 := by
      intro h
      have : aI ℓ i = i + 1 := by unfold chi at h; unfold aI; split_ifs at h; omega
      exact_mod_cast this
    rw [PhiR, haI, show (((aI ℓ i + chi ℓ i : ℕ)) : ℤ) = (aI ℓ i : ℤ) + chi ℓ i by push_cast; ring,
      show ((i + 1 : ℕ) : ℤ) + 1 = ((i : ℤ) + 1) + 1 by push_cast; ring]
    split_ifs with hneg
    · rw [step0_zero t _ _ _ ha hσ1 hσ n' C' (by push_cast at hneg; omega), mul_zero]
    · obtain ⟨C, hC⟩ : ∃ C : ℕ, C' = C + chi ℓ i + 2 * n' :=
        ⟨C' - chi ℓ i - 2 * n', by push_cast at hneg; omega⟩
      subst hC
      rw [step0 t _ _ _ ha hσ1 hσ n' C]
      have hCC : ((C + chi ℓ i + 2 * n' : ℕ) : ℤ) - 2 * (n' : ℤ) - (chi ℓ i : ℤ) + ((0 : ℕ) : ℤ) =
          C := by push_cast; ring
      simp only [hCC, Int.toNat_natCast, ih]
      have key : (t ^ 2) ^ (n' ^ 2 - n' + chi ℓ i * n') * t ^ (((aI ℓ i : ℤ) - 1 - C) / 2) =
          t ^ (((aI ℓ i : ℤ) + chi ℓ i - 1 - ((C + chi ℓ i + 2 * n' : ℕ) : ℤ)) / 2) *
            t ^ (2 * n' * chi ℓ i + (2 * n').choose 2) := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_natCast t (2 * n' * chi ℓ i + _), ← zpow_add₀ ht,
          ← zpow_add₀ ht]
        congr 1
        have e1 : ((aI ℓ i : ℤ) + chi ℓ i - 1 - ((C + chi ℓ i + 2 * n' : ℕ) : ℤ)) / 2 =
            ((aI ℓ i : ℤ) - 1 - C) / 2 + (-n') := by
          push_cast
          rw [← Int.add_mul_ediv_right _ _ two_ne_zero]; congr 1; ring
        rw [e1, exp_R]
        push_cast
        rw [choose_even]
        ring
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      linear_combination (gG (t ^ 2) C ((n' : ℤ) - n) * pS t ((i : ℤ) + 1) (aI ℓ i) 1 n C) * key

/-- One step of `(P_i)` for `b = 1`, `n′ ≥ 1`. -/
lemma step1 (t : F) (w a : ℤ) (σ : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1) (hσ : σ = 1 → a = w)
    (m C : ℕ) :
    pS t (w + 1) (a + σ) (w + 1) (m + 1) (C + σ + (2 * m + 1)) =
      t ^ ((2 * m + 1) * σ + (2 * m + 1).choose 2) *
        ∑ n ∈ range (m + 1 + 1), gG (t ^ 2) C (((m + 1 : ℕ) : ℤ) - n) * pS t w a w n C := by
  have hE : w + off (nxt true (2 * m + 1)) = w + 1 := by
    rw [(nxt_two_mul true m).2]; simp [off]
  rw [← wsum_group, pS]
  rw [wsum_congr _ (f' := fun g ↦ if isP (w + 1) (a + σ) (w + off (nxt true (2 * m + 1))) g ∧
    tE false g = 2 * m + 1 then t ^ tW false 0 g else 0) fun g _ ↦ ?_]
  · rw [contraction t w a w σ (2 * m + 1) C ha hσ1 hσ ⟨ha.1.trans ha.2, le_refl _⟩]
    congr 1
    refine wsum_congr C fun h hl ↦ ?_
    split_ifs with hp
    · rcases eq_or_ne h [] with rfl | hne
      · simp only [List.length_nil] at hl
        subst hl
        rw [cnt_nil, tW, pow_zero, one_mul, nU_nil, gG, ite_eq_right (by omega)]
        simp [qChoose_self]
      · rw [cnt_eq t h (2 * m + 1 + 1) false (((m + 1 : ℕ) : ℤ) - nU false h)
          (by have := tE_top hp hne; push_cast; omega), hl]
    · rfl
  · rw [hE]
    by_cases hp : isP (w + 1) (a + σ) (w + 1) g
    · simp only [hp, true_and]
      rcases eq_or_ne g [] with rfl | hne
      · simp [tE, nU]
      · have := tE_top hp hne
        congr 1; apply propext; omega
    · simp [hp]

lemma step1_zero (t : F) (w a : ℤ) (σ : ℕ) (ha : 1 ≤ a ∧ a ≤ w) (hσ1 : σ ≤ 1)
    (hσ : σ = 1 → a = w) (m C' : ℕ) (hC : C' < σ + (2 * m + 1)) :
    pS t (w + 1) (a + σ) (w + 1) (m + 1) C' = 0 := by
  rw [pS, wsum_congr _ (f' := fun _ ↦ 0) fun g hg ↦ ?_, wsum_zero]
  rw [ite_eq_right]
  rintro ⟨hp, hn⟩
  have hne : g ≠ [] := by rintro rfl; simp [nU] at hn
  have hT : tE false g = 2 * m + 1 := by have := tE_top hp hne; omega
  have hE : w + off (nxt true (2 * m + 1)) = w + 1 := by
    rw [(nxt_two_mul true m).2]; simp [off]
  have := len_ge w a w σ (2 * m + 1) hσ1 hσ ⟨ha.1.trans ha.2, le_refl _⟩ g
    (by rw [hE]; exact hp) hT
  omega

/-- **(P_i) of v146 for `b = 1`**: `Φ_i(n, C) = Q^{(C−ν_i)/4}·Σ_h Q^{W(h)/2}` over the paths `h`
of `C` steps in `[1, i+1]` from `a_i` to `i + 1` with `n(h) = n`, `ν_i = i + 1 − a_i`. -/
theorem phiR_paths1 (t : F) (ht : t ≠ 0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i : ℕ) : ∀ (n C : ℕ),
    PhiR (t ^ 2) ℓ 1 i n C =
      t ^ (((C : ℤ) - (i + 1 - aI ℓ i)) / 2) * pS t (i + 1) (aI ℓ i) (i + 1) n C := by
  induction i with
  | zero =>
    intro n C
    have h1 : aI ℓ 0 = 1 := by unfold aI; omega
    simp only [PhiR, h1, Nat.cast_one, Nat.cast_zero, zero_add, pS_one]
    by_cases hn : n = 0 <;> by_cases hC : C = 0 <;> simp [hn, hC]
  | succ i ih =>
    intro n' C'
    have hσ1 : chi ℓ i ≤ 1 := by unfold chi; split_ifs <;> omega
    have haI : aI ℓ (i + 1) = aI ℓ i + chi ℓ i := by unfold aI chi; split_ifs <;> omega
    have ha : 1 ≤ (aI ℓ i : ℤ) ∧ (aI ℓ i : ℤ) ≤ i + 1 := by
      have : 1 ≤ aI ℓ i ∧ aI ℓ i ≤ i + 1 := by unfold aI; omega
      exact_mod_cast this
    have hσ : chi ℓ i = 1 → (aI ℓ i : ℤ) = i + 1 := by
      intro h
      have : aI ℓ i = i + 1 := by unfold chi at h; unfold aI; split_ifs at h; omega
      exact_mod_cast this
    rw [PhiR, haI, show (((aI ℓ i + chi ℓ i : ℕ)) : ℤ) = (aI ℓ i : ℤ) + chi ℓ i by push_cast; ring,
      show ((i + 1 : ℕ) : ℤ) + 1 = ((i : ℤ) + 1) + 1 by push_cast; ring]
    rcases n' with _ | m
    · -- `n′ = 0`: only the empty path
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero]
      rw [show (C' : ℤ) - chi ℓ i + 1 = ((C' + 1 - chi ℓ i : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (by omega : chi ℓ i ≤ C' + 1)]; ring]
      rw [ite_eq_right (by omega), Int.toNat_natCast]
      simp only [zero_add, range_one, sum_singleton, Nat.cast_zero]
      rw [ih, pS_zero_top _ _ _ ha.1,
        pS_zero_top _ _ _ (by omega)]
      simp only [sub_zero, gG, lt_self_iff_false, ↓reduceIte, Int.toNat_zero, add_zero,
        qChoose_zero, one_mul]
      by_cases h0 : chi ℓ i = 1
      · have ha' := hσ h0
        rw [h0, show C' + 1 - 1 = C' by omega]
        by_cases hC0 : C' = 0
        · subst hC0; simp [ha']
        · simp [hC0]
      · have h0' : chi ℓ i = 0 := by omega
        rw [h0', ite_eq_right (by omega), ite_eq_right (by push_cast; omega), mul_zero, mul_zero,
          mul_zero]
    · split_ifs with hneg
      · rw [step1_zero t _ _ _ ha hσ1 hσ m C' (by push_cast at hneg; omega), mul_zero]
      · obtain ⟨C, hC⟩ : ∃ C : ℕ, C' = C + chi ℓ i + (2 * m + 1) :=
          ⟨C' - chi ℓ i - (2 * m + 1), by push_cast at hneg; omega⟩
        subst hC
        rw [step1 t _ _ _ ha hσ1 hσ m C]
        have hCC : ((C + chi ℓ i + (2 * m + 1) : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) -
            (chi ℓ i : ℤ) + ((1 : ℕ) : ℤ) = C := by push_cast; ring
        simp only [hCC, Int.toNat_natCast, ih]
        have key : (t ^ 2) ^ ((m + 1) ^ 2 - (m + 1) + chi ℓ i * (m + 1)) *
            t ^ (((C : ℤ) - (i + 1 - aI ℓ i)) / 2) =
            t ^ ((((C + chi ℓ i + (2 * m + 1) : ℕ) : ℤ) - ((i : ℤ) + 1 + 1 -
              ((aI ℓ i : ℤ) + chi ℓ i))) / 2) *
              t ^ ((2 * m + 1) * chi ℓ i + (2 * m + 1).choose 2) := by
          rw [← pow_mul, ← zpow_natCast, ← zpow_natCast t ((2 * m + 1) * chi ℓ i + _),
            ← zpow_add₀ ht, ← zpow_add₀ ht]
          congr 1
          have e1 : (((C + chi ℓ i + (2 * m + 1) : ℕ) : ℤ) - ((i : ℤ) + 1 + 1 -
              ((aI ℓ i : ℤ) + chi ℓ i))) / 2 =
              ((C : ℤ) - (i + 1 - aI ℓ i)) / 2 + (chi ℓ i + m) := by
            push_cast
            rw [← Int.add_mul_ediv_right _ _ two_ne_zero]; congr 1; ring
          rw [e1, exp_R]
          push_cast
          rw [choose_odd]
          ring
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ ↦ ?_
        linear_combination (gG (t ^ 2) C (((m + 1 : ℕ) : ℤ) - n) *
          pS t ((i : ℤ) + 1) (aI ℓ i) ((i : ℤ) + 1) n C) * key

end MockTheta.Paths
