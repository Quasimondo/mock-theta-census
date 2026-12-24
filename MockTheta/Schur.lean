module

public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Lemmas P88 and P87 (v107): Schur's polynomial identities and the finite identity for Rogers'

With `[L; c]` the Gaussian binomial (`0` unless `0 ≤ c ≤ L`), `c_s(n) = n(5n+1)/2 − 2sn` and
`X_s(L) = Σ_{n∈ℤ} (−1)ⁿq^{c_s(n)}[L; ⌊(L−5n)/2⌋ + s]` (`s = 0, 1`), and with the sequences
`y_{κ+2} = y_{κ+1} + q^κ y_κ`, `D₀ = 0, D₁ = 1`, `e₀ = 1, e₁ = 0`:

  `D_κ = X₀(κ−1)`, `e_κ = X₁(κ−1)` for `κ ≥ 1`.

The proof is v107's: both sides satisfy `X(L+1) = X(L) + q^L X(L−1)`, by Pascal's rules
`(P1) [L; c] = [L−1; c] + q^{L−c}[L−1; c−1]` and `(P2) [L; c] = [L−1; c−1] + q^c[L−1; c]`
applied termwise. The cancellation of the contributions of `n = 2m` and `n = 2m ± 1` is written
as a telescoping sum over `ℤ`.

Lemma P87 is the same method with `3` in place of `5`: `P(N) = Σ_λ (−1)^λ q^{λ(3λ+1)/2}
[N; ⌊(N−3λ)/2⌋]` satisfies `P(N+1) = P(N)` (`lemmaP87_a`), and its four forms (R00)–(R11) follow by
pairing `λ = −2n, −2n−1`, the symmetry `[L; c] = [L; L−c]`, the consequence `(P3)` of Pascal's
rules and shifts of the summation index.

The identities are stated in a field `K` with `q ≠ 0` (exponents such as `q^{L−c}` are integer
powers); the sums over `ℤ` are finite sums (`finsum`).
-/

open Function

@[expose] public section

namespace MockTheta.V107

variable {K : Type*} [Field K] (q : K)

/-- `[L; c]` for `c ∈ ℤ`: `0` unless `0 ≤ c ≤ L`. -/
noncomputable def gb (L : ℕ) (c : ℤ) : K := if 0 ≤ c then qChoose q L c.toNat else 0

lemma gb_of_lt (L : ℕ) {c : ℤ} (h : c < 0 ∨ (L : ℤ) < c) : gb q L c = 0 := by
  unfold gb
  split_ifs with h0
  · exact qChoose_eq_zero_of_lt (q := q) (by omega)
  · rfl

lemma gb_zero (L : ℕ) : gb q L 0 = 1 := by simp [gb, qChoose_zero]

lemma gb_self (L : ℕ) : gb q L L = 1 := by simp [gb, qChoose_self]

/-- (P1) `[L+1; c] = [L; c] + q^{L+1−c}[L; c−1]` for every `c ∈ ℤ`. -/
lemma gb_P1 (L : ℕ) (c : ℤ) :
    gb q (L + 1) c = gb q L c + q ^ ((L : ℤ) + 1 - c) * gb q L (c - 1) := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [gb_of_lt q _ (Or.inl h), gb_of_lt q _ (Or.inl h), gb_of_lt q _ (Or.inl (by omega))]
    ring
  · rw [gb_zero, gb_zero, gb_of_lt q _ (Or.inl (by norm_num))]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = (k : ℤ) + 1 := ⟨(c - 1).toNat, by omega⟩
    simp only [gb, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega, show (0 : ℤ) ≤ (k : ℤ) + 1 - 1 by omega,
      ↓reduceIte, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show ((k : ℤ) + 1 - 1).toNat = k by omega]
    rw [qChoose_succ_succ']
    rcases le_or_gt k L with hk | hk
    · rw [show (L : ℤ) + 1 - ((k : ℤ) + 1) = ((L - k : ℕ) : ℤ) by omega, zpow_natCast]
      ring
    · rw [qChoose_eq_zero_of_lt (q := q) hk]
      ring

/-- (P2) `[L+1; c] = [L; c−1] + q^c[L; c]` for every `c ∈ ℤ`. -/
lemma gb_P2 (L : ℕ) (c : ℤ) : gb q (L + 1) c = gb q L (c - 1) + q ^ c * gb q L c := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [gb_of_lt q _ (Or.inl h), gb_of_lt q _ (Or.inl h), gb_of_lt q _ (Or.inl (by omega))]
    ring
  · rw [gb_zero, gb_zero, gb_of_lt q _ (Or.inl (by norm_num))]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = (k : ℤ) + 1 := ⟨(c - 1).toNat, by omega⟩
    simp only [gb, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega, show (0 : ℤ) ≤ (k : ℤ) + 1 - 1 by omega,
      ↓reduceIte, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show ((k : ℤ) + 1 - 1).toNat = k by omega]
    rw [qChoose_succ_succ, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-! ## Telescoping over `ℤ` -/

/-- If `g(2m+1) = −g(2m)` for all `m`, then `Σ_{n∈ℤ} g(n) = 0`. -/
lemma tele_A (g : ℤ → K) (hg : (support g).Finite) (h : ∀ m, g (2 * m + 1) = -g (2 * m)) :
    ∑ᶠ n, g n = 0 := by
  classical
  set k : ℤ → K := fun n ↦ if Even n then g n else 0 with hk
  have hks : (support k).Finite := hg.subset fun n hn ↦ by
    simp only [mem_support, hk] at hn ⊢
    split_ifs at hn
    · exact hn
    · exact absurd rfl hn
  have hks' : (support fun n ↦ k (n - 1)).Finite :=
    (hks.image (· + 1)).subset fun n hn ↦ ⟨n - 1, hn, by ring⟩
  have e : ∀ n, g n = k n - k (n - 1) := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · have ho : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr (even_two_mul m)
      simp [hk, ho]
    · have ho : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr (even_two_mul m)
      simp [hk, h, ho]
  have hs := finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := k)
  simp only [Equiv.subRight_apply] at hs
  rw [finsum_congr e, finsum_sub_distrib hks hks', hs, sub_self]

/-- If `g(2m−1) = −g(2m)` for all `m`, then `Σ_{n∈ℤ} g(n) = 0`. -/
lemma tele_B (g : ℤ → K) (hg : (support g).Finite) (h : ∀ m, g (2 * m - 1) = -g (2 * m)) :
    ∑ᶠ n, g n = 0 := by
  classical
  set k : ℤ → K := fun n ↦ if Even n then 0 else g n with hk
  have hks : (support k).Finite := hg.subset fun n hn ↦ by
    simp only [mem_support, hk] at hn ⊢
    split_ifs at hn
    · exact absurd rfl hn
    · exact hn
  have hks' : (support fun n ↦ k (n - 1)).Finite :=
    (hks.image (· + 1)).subset fun n hn ↦ ⟨n - 1, hn, by ring⟩
  have e : ∀ n, g n = k n - k (n - 1) := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · have ho : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr (even_two_mul m)
      simp [hk, h, ho]
    · have ho : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr (even_two_mul m)
      simp [hk, ho]
  have hs := finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := k)
  simp only [Equiv.subRight_apply] at hs
  rw [finsum_congr e, finsum_sub_distrib hks hks', hs, sub_self]

/-! ## The sums `X_s(L)` -/

/-- `c_s(n) = n(5n+1)/2 − 2sn`. -/
def cS (s : ℕ) (n : ℤ) : ℤ := n * (5 * n + 1) / 2 - 2 * s * n

/-- `⌊(L − 5n)/2⌋ + s`. -/
def idx (s L : ℕ) (n : ℤ) : ℤ := ((L : ℤ) - 5 * n) / 2 + s

/-- The terms `(−1)ⁿq^{c_s(n)}[L; ⌊(L−5n)/2⌋ + s]`. -/
noncomputable def T (s L : ℕ) (n : ℤ) : K := (-1) ^ n * q ^ cS s n * gb q L (idx s L n)

/-- `X_s(L) = Σ_{n∈ℤ} (−1)ⁿq^{c_s(n)}[L; ⌊(L−5n)/2⌋ + s]`. -/
noncomputable def XS (s L : ℕ) : K := ∑ᶠ n : ℤ, T q s L n

lemma cS_two (s : ℕ) (n : ℤ) : 2 * cS s n = n * (5 * n + 1) - 4 * s * n := by
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self n
  have ht : n * (5 * n + 1) = 2 * (r + 2 * n ^ 2) := by linear_combination hr
  rw [cS, ht, Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

lemma T_eq (s L : ℕ) (n c : ℤ) (h : idx s L n = c) :
    T q s L n = (-1) ^ n * q ^ cS s n * gb q L c := by
  rw [T, h]

lemma T_support (s L : ℕ) (hs : s ≤ 1) : (support (T q s L)).Finite := by
  refine (Set.finite_Icc (-(L : ℤ) - 2) (L + 2)).subset fun n hn ↦ ?_
  rw [mem_support] at hn
  by_contra hc
  simp only [Set.mem_Icc, not_and_or, not_le] at hc
  apply hn
  rw [T, gb_of_lt q L (by unfold idx; omega), mul_zero]

lemma neg_one_even (m : ℤ) : (-1 : K) ^ (2 * m) = 1 := Even.neg_one_zpow ⟨m, by ring⟩

lemma neg_one_odd (m : ℤ) : (-1 : K) ^ (2 * m + 1) = -1 := Odd.neg_one_zpow ⟨m, rfl⟩

lemma neg_one_odd' (m : ℤ) : (-1 : K) ^ (2 * m - 1) = -1 := Odd.neg_one_zpow ⟨m - 1, by ring⟩

/-- `X_s(L+2) = X_s(L+1) + q^{L+1}X_s(L)`. -/
theorem XS_rec (hq : q ≠ 0) (s : ℕ) (hs : s ≤ 1) (L : ℕ) :
    XS q s (L + 2) = XS q s (L + 1) + q ^ (L + 1) * XS q s L := by
  have hfin := fun M ↦ T_support q s M hs
  set g : ℤ → K := fun n ↦ T q s (L + 2) n - T q s (L + 1) n - q ^ (L + 1) * T q s L n with hg
  have hmul : (support fun n ↦ q ^ (L + 1) * T q s L n).Finite :=
    (hfin L).subset fun n hn ↦ right_ne_zero_of_mul hn
  have hsub : (support fun n ↦ T q s (L + 2) n - T q s (L + 1) n).Finite :=
    ((hfin _).union (hfin _)).subset (support_sub _ _)
  have hgs : (support g).Finite := (hsub.union hmul).subset (support_sub _ _)
  have hsum : XS q s (L + 2) - XS q s (L + 1) - q ^ (L + 1) * XS q s L = ∑ᶠ n, g n := by
    rw [XS, XS, XS, mul_finsum' _ _ (hfin L), ← finsum_sub_distrib (hfin _) (hfin _),
      ← finsum_sub_distrib hsub hmul]
  have h0 : ∑ᶠ n, g n = 0 := by
    rcases Nat.even_or_odd' L with ⟨j, rfl | rfl⟩
    · -- `L + 1 = 2j + 1`: case B of v107.
      refine tele_B g hgs fun m ↦ ?_
      obtain ⟨a, ha⟩ : ∃ a : ℤ, a = j - 5 * m + s := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, b = j - 5 * m + 3 + s := ⟨_, rfl⟩
      simp only [hg]
      rw [T_eq q s _ (2 * m) (a + 1) (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m) a (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m) a (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m - 1) b (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m - 1) b (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m - 1) (b - 1) (by unfold idx; push_cast; omega),
        neg_one_even, neg_one_odd']
      have hA1 : gb q (2 * j + 2) (a + 1) =
          gb q (2 * j + 1) a + q ^ (a + 1) * gb q (2 * j + 1) (a + 1) := by
        have := gb_P2 q (2 * j + 1) (a + 1)
        rwa [add_sub_cancel_right] at this
      have hA2 : gb q (2 * j + 1) (a + 1) =
          gb q (2 * j) (a + 1) + q ^ (((2 * j : ℕ) : ℤ) + 1 - (a + 1)) * gb q (2 * j) a := by
        have := gb_P1 q (2 * j) (a + 1)
        rwa [add_sub_cancel_right] at this
      have hB1 : gb q (2 * j + 2) b =
          gb q (2 * j + 1) b + q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - b) * gb q (2 * j + 1) (b - 1) :=
        gb_P1 q (2 * j + 1) b
      have hB2 : gb q (2 * j + 1) (b - 1) =
          gb q (2 * j) (a + 1) + q ^ (b - 1) * gb q (2 * j) (b - 1) := by
        have := gb_P2 q (2 * j) (b - 1)
        rwa [show b - 1 - 1 = a + 1 by omega] at this
      have F1 : q ^ (a + 1) * q ^ (((2 * j : ℕ) : ℤ) + 1 - (a + 1)) = q ^ (2 * j + 1) := by
        rw [← zpow_add₀ hq, ← zpow_natCast]; congr 1; push_cast; ring
      have F2 : q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - b) * q ^ (b - 1) = q ^ (2 * j + 1) := by
        rw [← zpow_add₀ hq, ← zpow_natCast]; congr 1; push_cast; ring
      have F3 : q ^ cS s (2 * m - 1) * q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - b) =
          q ^ cS s (2 * m) * q ^ (a + 1) := by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        have h1 := cS_two s (2 * m - 1)
        have h2 := cS_two s (2 * m)
        have : 2 * (cS s (2 * m - 1) + (((2 * j + 1 : ℕ) : ℤ) + 1 - b)) =
            2 * (cS s (2 * m) + (a + 1)) := by
          push_cast
          linear_combination h1 - h2 - 2 * hb - 2 * ha
        omega
      linear_combination q ^ cS s (2 * m) * hA1 +
        q ^ cS s (2 * m) * q ^ (a + 1) * hA2 +
        q ^ cS s (2 * m) * gb q (2 * j) a * F1 -
        q ^ cS s (2 * m - 1) * hB1 -
        q ^ cS s (2 * m - 1) * q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - b) * hB2 -
        q ^ cS s (2 * m - 1) * gb q (2 * j) (b - 1) * F2 -
        gb q (2 * j) (a + 1) * F3
    · -- `L + 1 = 2j + 2`: case A of v107.
      refine tele_A g hgs fun m ↦ ?_
      obtain ⟨a, ha⟩ : ∃ a : ℤ, a = j + 1 - 5 * m + s := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, b = j - 5 * m - 2 + s := ⟨_, rfl⟩
      simp only [hg]
      rw [T_eq q s _ (2 * m) a (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m) a (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m) (a - 1) (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m + 1) (b + 1) (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m + 1) b (by unfold idx; push_cast; omega),
        T_eq q s _ (2 * m + 1) b (by unfold idx; push_cast; omega),
        neg_one_even, neg_one_odd]
      have hA1 : gb q (2 * j + 1 + 2) a = gb q (2 * j + 1 + 1) a +
          q ^ (((2 * j + 1 + 1 : ℕ) : ℤ) + 1 - a) * gb q (2 * j + 1 + 1) (a - 1) :=
        gb_P1 q (2 * j + 1 + 1) a
      have hA2 : gb q (2 * j + 1 + 1) (a - 1) =
          gb q (2 * j + 1) (b + 1) + q ^ (a - 1) * gb q (2 * j + 1) (a - 1) := by
        have := gb_P2 q (2 * j + 1) (a - 1)
        rwa [show a - 1 - 1 = b + 1 by omega] at this
      have hB1 : gb q (2 * j + 1 + 2) (b + 1) =
          gb q (2 * j + 1 + 1) b + q ^ (b + 1) * gb q (2 * j + 1 + 1) (b + 1) := by
        have := gb_P2 q (2 * j + 1 + 1) (b + 1)
        rwa [add_sub_cancel_right] at this
      have hB2 : gb q (2 * j + 1 + 1) (b + 1) = gb q (2 * j + 1) (b + 1) +
          q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - (b + 1)) * gb q (2 * j + 1) b := by
        have := gb_P1 q (2 * j + 1) (b + 1)
        rwa [add_sub_cancel_right] at this
      have F1 : q ^ (((2 * j + 1 + 1 : ℕ) : ℤ) + 1 - a) * q ^ (a - 1) = q ^ (2 * j + 1 + 1) := by
        rw [← zpow_add₀ hq, ← zpow_natCast]; congr 1; push_cast; ring
      have F2 : q ^ (b + 1) * q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - (b + 1)) = q ^ (2 * j + 1 + 1) := by
        rw [← zpow_add₀ hq, ← zpow_natCast]; congr 1; push_cast; ring
      have F3 : q ^ cS s (2 * m) * q ^ (((2 * j + 1 + 1 : ℕ) : ℤ) + 1 - a) =
          q ^ cS s (2 * m + 1) * q ^ (b + 1) := by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        have h1 := cS_two s (2 * m)
        have h2 := cS_two s (2 * m + 1)
        have : 2 * (cS s (2 * m) + (((2 * j + 1 + 1 : ℕ) : ℤ) + 1 - a)) =
            2 * (cS s (2 * m + 1) + (b + 1)) := by
          push_cast
          linear_combination h1 - h2 - 2 * ha - 2 * hb
        omega
      linear_combination q ^ cS s (2 * m) * hA1 +
        q ^ cS s (2 * m) * q ^ (((2 * j + 1 + 1 : ℕ) : ℤ) + 1 - a) * hA2 +
        q ^ cS s (2 * m) * gb q (2 * j + 1) (a - 1) * F1 -
        q ^ cS s (2 * m + 1) * hB1 -
        q ^ cS s (2 * m + 1) * q ^ (b + 1) * hB2 -
        q ^ cS s (2 * m + 1) * gb q (2 * j + 1) b * F2 +
        gb q (2 * j + 1) (b + 1) * F3
  linear_combination hsum + h0

lemma XS_single (s L : ℕ) (h : ∀ n : ℤ, n ≠ 0 → idx s L n < 0 ∨ (L : ℤ) < idx s L n) :
    XS q s L = q ^ cS s 0 * gb q L (idx s L 0) := by
  rw [XS, finsum_eq_single _ 0 fun n hn ↦ by rw [T, gb_of_lt q L (h n hn), mul_zero], T,
    zpow_zero, one_mul]

lemma XS_zero_zero : XS q 0 0 = 1 := by
  rw [XS_single q 0 0 (fun n hn ↦ by unfold idx; omega)]
  simp [cS, idx, gb_zero]

lemma XS_zero_one : XS q 0 1 = 1 := by
  rw [XS_single q 0 1 (fun n hn ↦ by unfold idx; omega)]
  simp [cS, idx, gb_zero]

lemma XS_one_zero : XS q 1 0 = 0 := by
  rw [XS_single q 1 0 (fun n hn ↦ by unfold idx; omega)]
  rw [gb_of_lt q 0 (by unfold idx; norm_num), mul_zero]

lemma XS_one_one : XS q 1 1 = 1 := by
  rw [XS_single q 1 1 (fun n hn ↦ by unfold idx; omega)]
  have : idx 1 1 0 = ((1 : ℕ) : ℤ) := by unfold idx; norm_num
  rw [this, gb_self]
  simp [cS]

/-- The sequence `y₀, y₁, y_{κ+2} = y_{κ+1} + q^κ y_κ`. -/
def ySeq (y₀ y₁ : K) : ℕ → K
  | 0 => y₀
  | 1 => y₁
  | κ + 2 => ySeq y₀ y₁ (κ + 1) + q ^ κ * ySeq y₀ y₁ κ

lemma ySeq_eq_XS (hq : q ≠ 0) (s : ℕ) (hs : s ≤ 1) (y₀ y₁ : K) (h1 : y₁ = XS q s 0)
    (h2 : y₁ + y₀ = XS q s 1) (κ : ℕ) :
    ySeq q y₀ y₁ (κ + 1) = XS q s κ ∧ ySeq q y₀ y₁ (κ + 2) = XS q s (κ + 1) := by
  induction κ with
  | zero =>
    refine ⟨h1, ?_⟩
    simp only [ySeq, pow_zero, one_mul]
    exact h2
  | succ κ ih =>
    refine ⟨ih.2, ?_⟩
    rw [show κ + 1 + 2 = (κ + 1) + 2 from rfl, ySeq, ih.2, ih.1, XS_rec q hq s hs κ]

/-- **Lemma P88** (v107), Schur's polynomial identities: with `y_{κ+2} = y_{κ+1} + q^κ y_κ`,
`D₀ = 0, D₁ = 1` and `e₀ = 1, e₁ = 0`, for `κ ≥ 1`
`D_κ = Σ_n (−1)ⁿq^{n(5n+1)/2}[κ−1; ⌊(κ−1−5n)/2⌋]` and
`e_κ = Σ_n (−1)ⁿq^{n(5n−3)/2}[κ−1; ⌊(κ−1−5n)/2⌋ + 1]`.

Scope: in a field `K` with `q ≠ 0` (the identities are polynomial identities in `q`; the
version in `ℤ[q]` follows by taking `K = ℚ(q)`, which is not formalised); the sums over `n ∈ ℤ`
are finite sums (`finsum`); `[L; c]` is `gb`, `0` unless `0 ≤ c ≤ L`; the exponent
`n(5n−3)/2` is written `c₁(n) = n(5n+1)/2 − 2n` as in v107's proof.

[formalises: v107 Lemma P88] -/
theorem lemmaP88 (hq : q ≠ 0) (κ : ℕ) :
    ySeq q 0 1 (κ + 1) = XS q 0 κ ∧ ySeq q 1 0 (κ + 1) = XS q 1 κ :=
  ⟨(ySeq_eq_XS q hq 0 (by norm_num) 0 1 (XS_zero_zero q).symm
      (by rw [XS_zero_one, add_zero]) κ).1,
    (ySeq_eq_XS q hq 1 le_rfl 1 0 (XS_one_zero q).symm
      (by rw [XS_one_one, zero_add]) κ).1⟩

/-! ## Lemma P87 (a) -/

/-- `λ(3λ+1)/2`. -/
def cP (l : ℤ) : ℤ := l * (3 * l + 1) / 2

/-- `⌊(N − 3λ)/2⌋`. -/
def idxP (N : ℕ) (l : ℤ) : ℤ := ((N : ℤ) - 3 * l) / 2

/-- The terms `(−1)^λ q^{λ(3λ+1)/2}[N; ⌊(N−3λ)/2⌋]`. -/
noncomputable def TP (N : ℕ) (l : ℤ) : K := (-1) ^ l * q ^ cP l * gb q N (idxP N l)

/-- `P(N) = Σ_λ (−1)^λ q^{λ(3λ+1)/2}[N; ⌊(N−3λ)/2⌋]`. -/
noncomputable def PP (N : ℕ) : K := ∑ᶠ l : ℤ, TP q N l

lemma cP_two (l : ℤ) : 2 * cP l = l * (3 * l + 1) := by
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self l
  have ht : l * (3 * l + 1) = 2 * (r + l ^ 2) := by linear_combination hr
  rw [cP, ht, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma TP_eq (N : ℕ) (l c : ℤ) (h : idxP N l = c) :
    TP q N l = (-1) ^ l * q ^ cP l * gb q N c := by
  rw [TP, h]

lemma TP_support (N : ℕ) : (support (TP q N)).Finite := by
  refine (Set.finite_Icc (-(N : ℤ) - 2) (N + 2)).subset fun n hn ↦ ?_
  rw [mem_support] at hn
  by_contra hc
  simp only [Set.mem_Icc, not_and_or, not_le] at hc
  apply hn
  rw [TP, gb_of_lt q N (by unfold idxP; omega), mul_zero]

/-- `P(N+1) = P(N)`. -/
theorem PP_succ (hq : q ≠ 0) (N : ℕ) : PP q (N + 1) = PP q N := by
  set g : ℤ → K := fun l ↦ TP q (N + 1) l - TP q N l with hg
  have hgs : (support g).Finite :=
    ((TP_support q _).union (TP_support q _)).subset (support_sub _ _)
  have hsum : PP q (N + 1) - PP q N = ∑ᶠ l, g l := by
    rw [PP, PP, ← finsum_sub_distrib (TP_support q _) (TP_support q _)]
  have h0 : ∑ᶠ l, g l = 0 := by
    rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
    · refine tele_A g hgs fun m ↦ ?_
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = j - 3 * m := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : ℤ, d = j - 3 * m - 1 := ⟨_, rfl⟩
      simp only [hg]
      rw [TP_eq q _ (2 * m) c (by unfold idxP; push_cast; omega),
        TP_eq q _ (2 * m) c (by unfold idxP; push_cast; omega),
        TP_eq q _ (2 * m + 1) d (by unfold idxP; push_cast; omega),
        TP_eq q _ (2 * m + 1) (d - 1) (by unfold idxP; push_cast; omega),
        neg_one_even, neg_one_odd]
      have h1 : gb q (2 * j + 1) c =
          gb q (2 * j) c + q ^ (((2 * j : ℕ) : ℤ) + 1 - c) * gb q (2 * j) d := by
        have := gb_P1 q (2 * j) c
        rwa [show c - 1 = d by omega] at this
      have h2 : gb q (2 * j + 1) d = gb q (2 * j) (d - 1) + q ^ d * gb q (2 * j) d :=
        gb_P2 q (2 * j) d
      have F : q ^ cP (2 * m) * q ^ (((2 * j : ℕ) : ℤ) + 1 - c) = q ^ cP (2 * m + 1) * q ^ d := by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        have e1 := cP_two (2 * m)
        have e2 := cP_two (2 * m + 1)
        have : 2 * (cP (2 * m) + (((2 * j : ℕ) : ℤ) + 1 - c)) = 2 * (cP (2 * m + 1) + d) := by
          push_cast
          linear_combination e1 - e2 - 2 * hc - 2 * hd
        omega
      linear_combination q ^ cP (2 * m) * h1 - q ^ cP (2 * m + 1) * h2 + gb q (2 * j) d * F
    · refine tele_B g hgs fun m ↦ ?_
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = j + 1 - 3 * m := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d : ℤ, d = j - 3 * m + 2 := ⟨_, rfl⟩
      simp only [hg]
      rw [TP_eq q _ (2 * m) c (by unfold idxP; push_cast; omega),
        TP_eq q _ (2 * m) (c - 1) (by unfold idxP; push_cast; omega),
        TP_eq q _ (2 * m - 1) d (by unfold idxP; push_cast; omega),
        TP_eq q _ (2 * m - 1) d (by unfold idxP; push_cast; omega),
        neg_one_even, neg_one_odd']
      have h1 : gb q (2 * j + 1 + 1) d =
          gb q (2 * j + 1) d + q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - d) * gb q (2 * j + 1) c := by
        have := gb_P1 q (2 * j + 1) d
        rwa [show d - 1 = c by omega] at this
      have h2 : gb q (2 * j + 1 + 1) c = gb q (2 * j + 1) (c - 1) + q ^ c * gb q (2 * j + 1) c :=
        gb_P2 q (2 * j + 1) c
      have F : q ^ cP (2 * m - 1) * q ^ (((2 * j + 1 : ℕ) : ℤ) + 1 - d) =
          q ^ cP (2 * m) * q ^ c := by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        have e1 := cP_two (2 * m - 1)
        have e2 := cP_two (2 * m)
        have : 2 * (cP (2 * m - 1) + (((2 * j + 1 : ℕ) : ℤ) + 1 - d)) = 2 * (cP (2 * m) + c) := by
          push_cast
          linear_combination e1 - e2 - 2 * hd - 2 * hc
        omega
      linear_combination -q ^ cP (2 * m - 1) * h1 + q ^ cP (2 * m) * h2 - gb q (2 * j + 1) c * F
  linear_combination hsum + h0

lemma PP_zero : PP q 0 = 1 := by
  rw [PP, finsum_eq_single _ 0 fun n hn ↦ by
    rw [TP, gb_of_lt q 0 (by unfold idxP; omega), mul_zero], TP_eq q 0 0 0 (by simp [idxP])]
  simp [cP, gb_zero]

/-- **Lemma P87 (a)** (v107): `P(N) = Σ_λ (−1)^λ q^{λ(3λ+1)/2}[N; ⌊(N−3λ)/2⌋] = 1` for
`N ≥ 0`. -/
theorem lemmaP87_a (hq : q ≠ 0) (N : ℕ) : PP q N = 1 := by
  induction N with
  | zero => exact PP_zero q
  | succ N ih => rw [PP_succ q hq, ih]

/-! ## Lemma P87 (b) -/

lemma gb_symm (L : ℕ) (c d : ℤ) (h : c + d = L) : gb q L c = gb q L d := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [gb_of_lt q L (Or.inl hc), gb_of_lt q L (Or.inr (by omega))]
  rcases lt_or_ge (L : ℤ) c with hc' | hc'
  · rw [gb_of_lt q L (Or.inr hc'), gb_of_lt q L (Or.inl (by omega))]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = k := ⟨c.toNat, by omega⟩
  obtain rfl : d = ((L - k : ℕ) : ℤ) := by omega
  simp only [gb, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  exact (qChoose_symm (q := q) (by omega)).symm

/-- (P3) `[L+1; m] − [L+1; m−1] = q^m[L; m] − q^{L+2−m}[L; m−2]`. -/
lemma gb_P3 (L : ℕ) (m : ℤ) :
    gb q (L + 1) m - gb q (L + 1) (m - 1) =
      q ^ m * gb q L m - q ^ ((L : ℤ) + 2 - m) * gb q L (m - 2) := by
  have h1 := gb_P2 q L m
  have h2 := gb_P1 q L (m - 1)
  rw [show (L : ℤ) + 1 - (m - 1) = (L : ℤ) + 2 - m by ring, show m - 1 - 1 = m - 2 by ring] at h2
  linear_combination h1 - h2

lemma supp_gb (L : ℕ) (c : ℤ → K) (i : ℤ → ℤ) (B : ℤ)
    (h : ∀ n, 0 ≤ i n → i n ≤ L → -B ≤ n ∧ n ≤ B) :
    (support fun n ↦ c n * gb q L (i n)).Finite := by
  refine (Set.finite_Icc (-B) B).subset fun n hn ↦ ?_
  rw [mem_support] at hn
  by_contra hc
  apply hn
  have : i n < 0 ∨ (L : ℤ) < i n := by
    by_contra hc'
    push Not at hc'
    exact hc (Set.mem_Icc.mpr (h n hc'.1 hc'.2))
  rw [gb_of_lt q L this, mul_zero]

/-- `Σ_λ f(λ) = Σ_n (f(−2n) + f(−2n−1))`. -/
lemma finsum_split (f : ℤ → K) (hf : (support f).Finite) :
    ∑ᶠ l, f l = ∑ᶠ n, (f (-2 * n) + f (-2 * n - 1)) := by
  have hE : Injective fun n : ℤ ↦ -2 * n := fun a b h ↦ by simp only at h; omega
  have hO : Injective fun n : ℤ ↦ -2 * n - 1 := fun a b h ↦ by simp only at h; omega
  have hU : Set.range (fun n : ℤ ↦ -2 * n) ∪ Set.range (fun n : ℤ ↦ -2 * n - 1) = Set.univ := by
    ext l
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' l
    · exact Or.inl ⟨-m, by ring⟩
    · exact Or.inr ⟨-m - 1, by ring⟩
  have hD : Disjoint (Set.range fun n : ℤ ↦ -2 * n) (Set.range fun n : ℤ ↦ -2 * n - 1) :=
    Set.disjoint_left.mpr fun l ⟨a, ha⟩ ⟨b, hb⟩ ↦ by simp only at ha hb; omega
  rw [← finsum_mem_univ, ← hU, finsum_mem_union' hD (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range hE, finsum_mem_range hO,
    finsum_add_distrib (hf.preimage hE.injOn) (hf.preimage hO.injOn)]

lemma fs_shift (a b : ℤ → K) (ha : (support a).Finite) (hb : (support b).Finite) (k : ℤ) :
    ∑ᶠ n, (a n - b n) = ∑ᶠ n, (a (n + k) - b n) := by
  have ha' : (support fun n ↦ a (n + k)).Finite :=
    (ha.image (· - k)).subset fun n hn ↦ ⟨n + k, hn, by ring⟩
  rw [finsum_sub_distrib ha hb, finsum_sub_distrib ha' hb]
  congr 1
  exact (finsum_comp_equiv (Equiv.addRight k) (f := a)).symm

lemma cP_neg_even (n : ℤ) : cP (-2 * n) = 6 * n ^ 2 - n := by
  have := cP_two (-2 * n)
  linarith

lemma cP_neg_odd (n : ℤ) : cP (-2 * n - 1) = 6 * n ^ 2 + 5 * n + 1 := by
  have := cP_two (-2 * n - 1)
  linarith

lemma neg_one_neg_even (n : ℤ) : (-1 : K) ^ (-2 * n) = 1 := Even.neg_one_zpow ⟨-n, by ring⟩

lemma neg_one_neg_odd (n : ℤ) : (-1 : K) ^ (-2 * n - 1) = -1 := Odd.neg_one_zpow ⟨-n - 1, by ring⟩

/-- (R00) of Lemma P87 (b). -/
theorem lemmaP87_R00 (hq : q ≠ 0) (j : ℕ) :
    ∑ᶠ n : ℤ, (q ^ (6 * n ^ 2 - n) * gb q (2 * j) (j - 3 * n) -
      q ^ (6 * n ^ 2 + 5 * n + 1) * gb q (2 * j) (j - 3 * n - 1)) = 1 := by
  rw [← lemmaP87_a q hq (2 * j), PP, finsum_split _ (TP_support q _)]
  refine finsum_congr fun n ↦ ?_
  rw [TP_eq q _ (-2 * n) (j + 3 * n) (by unfold idxP; push_cast; omega),
    TP_eq q _ (-2 * n - 1) (j + 3 * n + 1) (by unfold idxP; push_cast; omega),
    neg_one_neg_even, neg_one_neg_odd, cP_neg_even, cP_neg_odd,
    gb_symm q _ (j + 3 * n) (j - 3 * n) (by push_cast; ring),
    gb_symm q _ (j + 3 * n + 1) (j - 3 * n - 1) (by push_cast; ring)]
  ring

/-- (R01) of Lemma P87 (b). -/
theorem lemmaP87_R01 (hq : q ≠ 0) (j : ℕ) :
    ∑ᶠ n : ℤ, (q ^ (6 * n ^ 2 - n) * gb q (2 * j + 1) (j - 3 * n + 1) -
      q ^ (6 * n ^ 2 + 5 * n + 1) * gb q (2 * j + 1) (j - 3 * n - 1)) = 1 := by
  rw [← lemmaP87_a q hq (2 * j + 1), PP, finsum_split _ (TP_support q _)]
  refine finsum_congr fun n ↦ ?_
  rw [TP_eq q _ (-2 * n) (j + 3 * n) (by unfold idxP; push_cast; omega),
    TP_eq q _ (-2 * n - 1) (j + 3 * n + 2) (by unfold idxP; push_cast; omega),
    neg_one_neg_even, neg_one_neg_odd, cP_neg_even, cP_neg_odd,
    gb_symm q _ (j + 3 * n) (j - 3 * n + 1) (by push_cast; ring),
    gb_symm q _ (j + 3 * n + 2) (j - 3 * n - 1) (by push_cast; ring)]
  ring

/-- (R10) of Lemma P87 (b). -/
theorem lemmaP87_R10 (hq : q ≠ 0) (j : ℕ) :
    ∑ᶠ n : ℤ, q ^ (6 * n ^ 2 + 2 * n) * (gb q (2 * j) (j - 3 * n) - gb q (2 * j) (j - 3 * n - 1)) =
      q ^ j := by
  rcases j with _ | j
  · rw [finsum_eq_single _ 0 fun n hn ↦ by
      rw [gb_of_lt q _ (by push_cast; omega), gb_of_lt q _ (by push_cast; omega), sub_self,
        mul_zero]]
    simp [gb_zero, gb_of_lt q 0 (Or.inl (by norm_num : (-1 : ℤ) < 0))]
  have hs : (support fun n : ℤ ↦ q ^ (6 * n ^ 2 - n) * gb q (2 * j + 1) (j - 3 * n + 1) -
      q ^ (6 * n ^ 2 + 5 * n + 1) * gb q (2 * j + 1) (j - 3 * n - 1)).Finite :=
    ((supp_gb q _ _ _ ((2 * j + 1 : ℕ) + j + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega).union
      (supp_gb q _ _ _ ((2 * j + 1 : ℕ) + j + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega)).subset
      (support_sub _ _)
  rw [← mul_one (q ^ (j + 1)), ← lemmaP87_R01 q hq j, mul_finsum' _ _ hs]
  refine finsum_congr fun n ↦ ?_
  have h := gb_P3 q (2 * j + 1) ((j : ℤ) + 1 - 3 * n)
  have e : gb q (2 * (j + 1)) (((j + 1 : ℕ) : ℤ) - 3 * n) -
      gb q (2 * (j + 1)) (((j + 1 : ℕ) : ℤ) - 3 * n - 1) =
      q ^ ((j : ℤ) + 1 - 3 * n) * gb q (2 * j + 1) (j - 3 * n + 1) -
        q ^ (((2 * j + 1 : ℕ) : ℤ) + 2 - ((j : ℤ) + 1 - 3 * n)) *
          gb q (2 * j + 1) (j - 3 * n - 1) := by
    push_cast
    rw [show (j : ℤ) - 3 * n + 1 = (j : ℤ) + 1 - 3 * n by ring,
      show (j : ℤ) - 3 * n - 1 = (j : ℤ) + 1 - 3 * n - 2 by ring]
    exact h
  rw [e]
  have F1 : q ^ (6 * n ^ 2 + 2 * n) * q ^ ((j : ℤ) + 1 - 3 * n) =
      q ^ (j + 1) * q ^ (6 * n ^ 2 - n) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  have F2 : q ^ (6 * n ^ 2 + 2 * n) * q ^ (((2 * j + 1 : ℕ) : ℤ) + 2 - ((j : ℤ) + 1 - 3 * n)) =
      q ^ (j + 1) * q ^ (6 * n ^ 2 + 5 * n + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  linear_combination gb q (2 * j + 1) (j - 3 * n + 1) * F1 -
    gb q (2 * j + 1) (j - 3 * n - 1) * F2

/-- (R11) of Lemma P87 (b). -/
theorem lemmaP87_R11 (hq : q ≠ 0) (j : ℕ) :
    ∑ᶠ n : ℤ, (q ^ (6 * n ^ 2 - 4 * n) * gb q (2 * j + 1) (j - 3 * n + 1) -
      q ^ (6 * n ^ 2 + 8 * n + 2) * gb q (2 * j + 1) (j - 3 * n - 1)) = q ^ j := by
  rw [fs_shift _ _ (supp_gb q _ _ _ ((2 * j + 1 : ℕ) + j + 3) fun n h1 h2 ↦ by
      push_cast at h2 ⊢; omega)
    (supp_gb q _ _ _ ((2 * j + 1 : ℕ) + j + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega) 1]
  have hs := lemmaP87_R00 q hq j
  rw [fs_shift _ _ (supp_gb q _ _ _ ((2 * j : ℕ) + j + 3) fun n h1 h2 ↦ by
      push_cast at h2 ⊢; omega)
    (supp_gb q _ _ _ ((2 * j : ℕ) + j + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega) 1] at hs
  have hsupp : (support fun n : ℤ ↦ q ^ (6 * (n + 1) ^ 2 - (n + 1)) *
      gb q (2 * j) (j - 3 * (n + 1)) - q ^ (6 * n ^ 2 + 5 * n + 1) *
        gb q (2 * j) (j - 3 * n - 1)).Finite :=
    ((supp_gb q _ _ _ ((2 * j : ℕ) + j + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega).union
      (supp_gb q _ _ _ ((2 * j : ℕ) + j + 3) fun n h1 h2 ↦ by push_cast at h2 ⊢; omega)).subset
      (support_sub _ _)
  rw [← mul_one (q ^ j), ← hs, mul_finsum' _ _ hsupp]
  refine finsum_congr fun n ↦ ?_
  have h := gb_P3 q (2 * j) ((j : ℤ) - 3 * n - 1)
  rw [show (j : ℤ) - 3 * n - 1 - 1 = j - 3 * (n + 1) + 1 by ring,
    show (j : ℤ) - 3 * n - 1 - 2 = j - 3 * (n + 1) by ring] at h
  have F1 : q ^ (6 * n ^ 2 + 8 * n + 2) * q ^ ((j : ℤ) - 3 * n - 1) =
      q ^ j * q ^ (6 * n ^ 2 + 5 * n + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
  have F2 : q ^ (6 * n ^ 2 + 8 * n + 2) * q ^ (((2 * j : ℕ) : ℤ) + 2 - ((j : ℤ) - 3 * n - 1)) =
      q ^ j * q ^ (6 * (n + 1) ^ 2 - (n + 1)) := by
    rw [← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; push_cast; ring
  rw [show 6 * (n + 1) ^ 2 - 4 * (n + 1) = 6 * n ^ 2 + 8 * n + 2 by ring]
  linear_combination -q ^ (6 * n ^ 2 + 8 * n + 2) * h -
    gb q (2 * j) (j - 3 * n - 1) * F1 + gb q (2 * j) (j - 3 * (n + 1)) * F2

/-- **Lemma P87** (v107): (a) `P(N) = Σ_λ (−1)^λ q^{λ(3λ+1)/2}[N; ⌊(N−3λ)/2⌋] = 1` for `N ≥ 0`;
(b) for `j ≥ 0`, (R00) `1 = Σ_n (q^{6n²−n}[2j; j−3n] − q^{6n²+5n+1}[2j; j−3n−1])`,
(R01) `1 = Σ_n (q^{6n²−n}[2j+1; j−3n+1] − q^{6n²+5n+1}[2j+1; j−3n−1])`,
(R10) `q^j = Σ_n q^{6n²+2n}([2j; j−3n] − [2j; j−3n−1])`,
(R11) `q^j = Σ_n (q^{6n²−4n}[2j+1; j−3n+1] − q^{6n²+8n+2}[2j+1; j−3n−1])`.

Scope: in a field `K` with `q ≠ 0` (polynomial identities in `q`; the version in `ℤ[q]` follows
by taking `K = ℚ(q)`, which is not formalised); sums over `ℤ` are finite sums (`finsum`), with
the exponents as integer powers; `[L; c]` is `gb`, `0` unless `0 ≤ c ≤ L`.

[formalises: v107 Lemma P87] -/
theorem lemmaP87 (hq : q ≠ 0) :
    (∀ N, PP q N = 1) ∧ (∀ j, type_of% (lemmaP87_R00 q hq j)) ∧
      (∀ j, type_of% (lemmaP87_R01 q hq j)) ∧ (∀ j, type_of% (lemmaP87_R10 q hq j)) ∧
      (∀ j, type_of% (lemmaP87_R11 q hq j)) :=
  ⟨lemmaP87_a q hq, lemmaP87_R00 q hq, lemmaP87_R01 q hq, lemmaP87_R10 q hq, lemmaP87_R11 q hq⟩

end MockTheta.V107
