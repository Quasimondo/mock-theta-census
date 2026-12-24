module

public import MockTheta.N13Paths
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# The finite Andrews–Gordon sums of Berkovich and Paule as a recursion in `ν`
(for v271 Observation M112)

For `ν ≥ 1`, `0 ≤ s, b ≤ ν` and `n = (n₁, …, n_ν)` the summand of `F̃_{s,b}(L; q)` of Berkovich
and Paule (arXiv:math/0102073, (3.3)–(3.7)) is

  `q^{N₁²+⋯+N_ν²+N_{s+1}+⋯+N_ν}·Π_{i=1}^{ν} [n_i + m_i; n_i]`, `N_i = n_i + ⋯ + n_ν`,
  `m_i = L − 2(N₁ + ⋯ + N_i) − max(0, i − s) − max(0, i − b)`,

with `[n + m; n] = (q^{n+1})_m/(q)_m` for `m ≥ 0` and `0` for `m < 0`; the sum is over
`n_i ≥ 0` (`i < ν`) and `n_ν ≥ −1` (`n13_bpTerm`, `n13_bpM`, `n13_gauss`, with `x r = n_{r+1}`).

Summing over `n₁` first: the summands with `N₁ = t` and `m_ν = h` and `n_ν ≥ 0` satisfy the
recursion `n13_FR` in `ν`, the same as the paths that touch the axis (`n13_T_eq_FR`, from
`n13_T_rec`); those with `n_ν = −1` satisfy `n13_FE`, and they are the summands of `ν − 1`
(`n13_FE_succ`: `(n₁, …, n_{ν−1}, −1) ↦ (n₁, …, n_{ν−1} − 1)`).
-/

@[expose] public section

open Finset PowerSeries
open QSeries.Identities

namespace MockTheta.N13

variable {R : Type*} [CommRing R]

/-! ## The definitions -/

/-- `[n + m; n]` of Berkovich and Paule, (1.7): `(q^{n+1})_m/(q)_m` for `m ≥ 0`, and `0` for
`m < 0`; for `n ≥ 0` this is the Gaussian binomial, for `n = −1` it is `1` if `m = 0` and `0`
otherwise. (Only `n ≥ −1` occurs.) -/
def n13_gauss (q : R) (n m : ℤ) : R :=
  if m < 0 then 0 else if n < 0 then (if m = 0 then 1 else 0)
    else qChoose q (n.toNat + m.toNat) n.toNat

/-- `N_{j+1} = n_{j+1} + ⋯ + n_ν`, for `x r = n_{r+1}`. -/
def n13_NN (ν : ℕ) (x : ℕ → ℤ) (j : ℕ) : ℤ := ∑ r ∈ Ico j ν, x r

/-- `m_{j+1} = L − 2(N₁ + ⋯ + N_{j+1}) − max(0, j + 1 − s) − max(0, j + 1 − b)`. -/
def n13_bpM (ν s b : ℕ) (L : ℤ) (x : ℕ → ℤ) (j : ℕ) : ℤ :=
  L - 2 * ∑ r ∈ range (j + 1), n13_NN ν x r - max 0 ((j : ℤ) + 1 - s) - max 0 ((j : ℤ) + 1 - b)

/-- The summand of `n` (`x r = n_{r+1}`) in `F̃_{s,b}(L; q)` of Berkovich and Paule:
`q^{N₁²+⋯+N_ν²+N_{s+1}+⋯+N_ν}·Π_i [n_i + m_i; n_i]`. (The exponent is `≥ 0` for integers `n_i`,
see `n13_exp_eq`.) -/
def n13_bpTerm (q : R) (ν s b : ℕ) (L : ℤ) (x : ℕ → ℤ) : R :=
  q ^ (∑ j ∈ range ν, n13_NN ν x j ^ 2 + ∑ j ∈ Ico s ν, n13_NN ν x j).toNat *
    ∏ j ∈ range ν, n13_gauss q (x j) (n13_bpM ν s b L x j)

/-- `m₁` for `N₁ = t`. -/
def n13_m1 (s b : ℕ) (L t : ℤ) : ℤ :=
  L - 2 * t - (if s = 0 then 1 else 0) - (if b = 0 then 1 else 0)

/-- `q^{N₁² + [s = 0]N₁}` for `N₁ = t`. -/
def n13_cf (q : R) (s : ℕ) (t : ℤ) : R := q ^ (t ^ 2 + if s = 0 then t else 0).toNat

/-- The summands with all `n_i ≥ 0`, `N₁ = t` and `m_ν = h`, summed over `n₁` first. -/
def n13_FR (q : R) (h : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → R
  | 0, _, _, L, t => if L = h ∧ t = 0 then 1 else 0
  | ν + 1, s, b, L, t => ∑ t' ∈ Icc 0 t, n13_cf q s t *
      n13_gauss q (t - t') (n13_m1 s b L t) * n13_FR q h ν (s - 1) (b - 1) (n13_m1 s b L t) t'

/-- The summands of `ν + 1` with `n_{ν+1} = −1`, `N₁ = t` and `m_{ν+1} = h`, summed over `n₁`
first. -/
def n13_FE (q : R) (h : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → R
  | 0, s, b, L, t => if t = -1 ∧ n13_m1 s b L (-1) = h then
      n13_cf q s (-1) * n13_gauss q (-1) (n13_m1 s b L (-1)) else 0
  | ν + 1, s, b, L, t => ∑ t' ∈ Icc (-1) t, n13_cf q s t *
      n13_gauss q (t - t') (n13_m1 s b L t) * n13_FE q h ν (s - 1) (b - 1) (n13_m1 s b L t) t'

variable (q : R)

lemma n13_FR_step (h ν s b : ℕ) (L t : ℤ) :
    n13_FR q h (ν + 1) s b L t = ∑ t' ∈ Icc 0 t, n13_cf q s t *
      n13_gauss q (t - t') (n13_m1 s b L t) *
        n13_FR q h ν (s - 1) (b - 1) (n13_m1 s b L t) t' := by
  rw [n13_FR]

lemma n13_FE_step (h ν s b : ℕ) (L t : ℤ) :
    n13_FE q h (ν + 1) s b L t = ∑ t' ∈ Icc (-1) t, n13_cf q s t *
      n13_gauss q (t - t') (n13_m1 s b L t) *
        n13_FE q h ν (s - 1) (b - 1) (n13_m1 s b L t) t' := by
  rw [n13_FE]

/-! ## The Gaussian binomials -/

lemma n13_gauss_neg (n m : ℤ) (hm : m < 0) : n13_gauss q n m = 0 := by
  rw [n13_gauss, ite_eq_left hm]

lemma n13_gauss_nat (n m : ℕ) : n13_gauss q n m = qChoose q (n + m) n := by
  rw [n13_gauss, ite_eq_right (by omega), ite_eq_right (by omega), Int.toNat_natCast,
    Int.toNat_natCast]

lemma n13_gauss_zero_right (n : ℤ) : n13_gauss q n 0 = 1 := by
  rw [n13_gauss, ite_eq_right (by omega)]
  by_cases hn : n < 0
  · rw [ite_eq_left hn, ite_eq_left rfl]
  · rw [ite_eq_right hn, Int.toNat_zero, add_zero, qChoose_self]

lemma n13_gauss_neg_one (m : ℤ) : n13_gauss q (-1) m = if m = 0 then 1 else 0 := by
  rw [n13_gauss]
  split_ifs <;> first | rfl | omega

/-! ## Simple properties of the recursions -/

lemma n13_FR_neg (h ν s b : ℕ) (L t : ℤ) (ht : t < 0) : n13_FR q h ν s b L t = 0 := by
  cases ν with
  | zero => rw [n13_FR, ite_eq_right (by omega)]
  | succ ν => rw [n13_FR, Icc_eq_empty (by omega), sum_empty]

lemma n13_FE_neg (h ν s b : ℕ) (L t : ℤ) (ht : t < -1) : n13_FE q h ν s b L t = 0 := by
  cases ν with
  | zero => rw [n13_FE, ite_eq_right (by omega)]
  | succ ν => rw [n13_FE, Icc_eq_empty (by omega), sum_empty]

/-- A summand with `n_ν = −1` has `m_ν = 0`. -/
lemma n13_FE_pos (h : ℕ) (hh : h ≠ 0) (ν s b : ℕ) (L t : ℤ) : n13_FE q h ν s b L t = 0 := by
  induction ν generalizing s b L t with
  | zero =>
    rw [n13_FE]
    split_ifs with h1
    · rw [n13_gauss_neg_one, ite_eq_right (by omega), mul_zero]
    · rfl
  | succ ν ih =>
    rw [n13_FE]
    exact sum_eq_zero fun t' _ ↦ by rw [ih, mul_zero]

lemma n13_sum_Icc_nat (t : ℕ) (f : ℤ → R) :
    ∑ t' ∈ Icc (0 : ℤ) t, f t' = ∑ k ∈ range (t + 1), f k := by
  refine sum_nbij' (fun z ↦ z.toNat) (fun k ↦ (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro z hz; rw [mem_Icc] at hz; exact mem_range.2 (by omega)
  · intro k hk; rw [mem_range] at hk; exact mem_Icc.2 (by omega)
  · intro z hz; rw [mem_Icc] at hz; omega
  · intro k _; omega
  · intro z hz
    rw [mem_Icc] at hz
    rw [Int.toNat_of_nonneg hz.1]

/-! ## The paths that touch the axis -/

/-- **The paths that touch the axis and the summands with `n_ν ≥ 0`**: the generating function
of the Bressoud paths from `(0, a)` to `(L, b)` with heights `≤ ν` that touch the axis, with `h`
horizontal steps and `t` peaks, satisfies the recursion of the summands with `N₁ = t` and
`m_ν = h` of `F̃_{ν−a,ν−b}(L)`. -/
theorem n13_T_eq_FR (ν a b L h t : ℕ) (ha : a ≤ ν) (hb : b ≤ ν) :
    n13_T q ν a b L h t = n13_FR q h ν (ν - a) (ν - b) L t := by
  induction ν generalizing a b L t with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [n13_T_zero, n13_FR]
    by_cases hc : h = L ∧ t = 0
    · rw [ite_eq_left hc, ite_eq_left (by omega)]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]
  | succ μ ih =>
    rw [n13_T_rec q μ a b L h t ha hb, n13_FR, n13_sum_Icc_nat]
    refine sum_congr rfl fun t' ht' ↦ ?_
    rw [mem_range] at ht'
    have hbe := n13_be_le μ a
    have hbe' := n13_be_le μ b
    have e1 : (if μ + 1 - a = 0 then (1 : ℤ) else 0) = n13_be μ a := by
      rw [n13_be]; split_ifs <;> first | rfl | omega
    have e2 : (if μ + 1 - b = 0 then (1 : ℤ) else 0) = n13_be μ b := by
      rw [n13_be]; split_ifs <;> first | rfl | omega
    have em : n13_m1 (μ + 1 - a) (μ + 1 - b) L t =
        (L : ℤ) - 2 * t - n13_be μ a - n13_be μ b := by
      rw [n13_m1, e1, e2]
    by_cases hc : 2 * t + n13_be μ a + n13_be μ b ≤ L
    · have em' : n13_m1 (μ + 1 - a) (μ + 1 - b) L t =
          ((L - 2 * t - n13_be μ a - n13_be μ b : ℕ) : ℤ) := by
        rw [em]; omega
      rw [ite_eq_left hc, em', show (t : ℤ) - t' = ((t - t' : ℕ) : ℤ) by omega,
        n13_gauss_nat, ih (min a μ) (min b μ) _ t' (by omega) (by omega),
        show μ - min a μ = μ + 1 - a - 1 by omega, show μ - min b μ = μ + 1 - b - 1 by omega]
      congr 2
      rw [n13_cf]
      congr 1
      have e3 : (if μ + 1 - a = 0 then (t : ℤ) else 0) = ((n13_be μ a * t : ℕ) : ℤ) := by
        rw [n13_be]; split_ifs <;> omega
      rw [e3]
      have : ((t : ℤ) ^ 2 + ((n13_be μ a * t : ℕ) : ℤ)) = ((t ^ 2 + n13_be μ a * t : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    · rw [ite_eq_right hc, n13_gauss_neg q _ _ (by rw [em]; omega), mul_zero, zero_mul]

/-! ## The summands with `n_ν = −1` -/

lemma n13_sum_Icc_neg_one (t : ℤ) (f : ℤ → R) (h0 : f (-1) = 0) :
    ∑ t' ∈ Icc (-1) t, f t' = ∑ t' ∈ Icc 0 t, f t' := by
  refine (sum_subset (Icc_subset_Icc_left (by norm_num)) fun x hx hx' ↦ ?_).symm
  rw [mem_Icc] at hx hx'
  obtain rfl : x = -1 := by omega
  exact h0

lemma n13_FE_zero (s b : ℕ) (L t : ℤ) :
    n13_FE q 0 0 s b L t =
      if t = -1 ∧ n13_m1 s b L (-1) = 0 then n13_cf q s (-1) else 0 := by
  rw [n13_FE, Nat.cast_zero]
  by_cases hc : t = -1 ∧ n13_m1 s b L (-1) = 0
  · rw [ite_eq_left hc, ite_eq_left hc, hc.2, n13_gauss_zero_right, mul_one]
  · rw [ite_eq_right hc, ite_eq_right hc]

lemma n13_FR_one (s b : ℕ) (L t : ℤ) :
    n13_FR q 0 1 s b L t = if 0 ≤ t ∧ n13_m1 s b L t = 0 then n13_cf q s t else 0 := by
  rw [n13_FR]
  by_cases ht : 0 ≤ t
  · rw [sum_eq_single 0]
    · rw [n13_FR, Nat.cast_zero, sub_zero]
      by_cases hm : n13_m1 s b L t = 0
      · rw [ite_eq_left ⟨hm, rfl⟩, ite_eq_left ⟨ht, hm⟩, hm, n13_gauss_zero_right, mul_one,
          mul_one]
      · rw [ite_eq_right (fun h ↦ hm h.1), ite_eq_right (fun h ↦ hm h.2), mul_zero]
    · intro t' _ ht'
      rw [n13_FR, ite_eq_right (fun h ↦ ht' h.2), mul_zero]
    · intro h
      exact absurd (mem_Icc.2 ⟨le_refl _, ht⟩) h
  · rw [Icc_eq_empty (by omega), sum_empty, ite_eq_right (fun h ↦ ht h.1)]

/-- **The summands with `n_ν = −1` are the summands of `ν − 1`** (for `ν ≥ 2`, with the same
`s`, `b`, `L`, `N₁`; they vanish unless `s, b < ν`): the tuple `(n₁, …, n_{ν−1}, −1)` has the
term of `(n₁, …, n_{ν−2}, n_{ν−1} − 1)`. -/
theorem n13_FE_succ (ν s b : ℕ) (L t : ℤ) :
    n13_FE q 0 (ν + 1) s b L t =
      if s < ν + 2 ∧ b < ν + 2 then n13_FR q 0 (ν + 1) s b L t + n13_FE q 0 ν s b L t
      else 0 := by
  induction ν generalizing s b L t with
  | zero =>
    rw [n13_FE_step, n13_FR_one]
    simp only [n13_FE_zero]
    set m := n13_m1 s b L t with hm
    have hL : ∑ t' ∈ Icc (-1) t, n13_cf q s t * n13_gauss q (t - t') m *
        (if t' = -1 ∧ n13_m1 (s - 1) (b - 1) m (-1) = 0 then n13_cf q (s - 1) (-1) else 0) =
        if -1 ≤ t ∧ n13_m1 (s - 1) (b - 1) m (-1) = 0 then
          n13_cf q s t * n13_gauss q (t + 1) m * n13_cf q (s - 1) (-1) else 0 := by
      by_cases ht : -1 ≤ t
      · rw [sum_eq_single (-1)]
        · rw [sub_neg_eq_add]
          by_cases hc : n13_m1 (s - 1) (b - 1) m (-1) = 0
          · rw [ite_eq_left ⟨rfl, hc⟩, ite_eq_left ⟨ht, hc⟩]
          · rw [ite_eq_right (fun h ↦ hc h.2), ite_eq_right (fun h ↦ hc h.2), mul_zero]
        · intro t' _ ht'
          rw [ite_eq_right (fun h ↦ ht' h.1), mul_zero]
        · intro h
          exact absurd (mem_Icc.2 ⟨le_refl _, ht⟩) h
      · rw [Icc_eq_empty (by omega), sum_empty, ite_eq_right (fun h ↦ ht h.1)]
    rw [hL]
    by_cases hsb : s < 0 + 2 ∧ b < 0 + 2
    · have e1 : s - 1 = 0 := by omega
      have e2 : b - 1 = 0 := by omega
      have e3 : n13_m1 (s - 1) (b - 1) m (-1) = m := by
        rw [n13_m1, e1, e2]; simp only [ite_true]; ring
      have e4 : n13_cf q 0 (-1) = 1 := by simp [n13_cf]
      rw [ite_eq_left hsb, e3, e1, e4, mul_one]
      by_cases hm0 : m = 0
      · rw [hm0, n13_gauss_zero_right, mul_one]
        rcases lt_trichotomy t (-1) with ht | rfl | ht
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            add_zero]
        · rw [ite_eq_left ⟨le_refl _, rfl⟩, ite_eq_right (by omega),
            ite_eq_left ⟨rfl, hm ▸ hm0⟩, zero_add]
        · rw [ite_eq_left ⟨by omega, rfl⟩, ite_eq_left ⟨by omega, rfl⟩,
            ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right (fun h ↦ hm0 h.2), ite_eq_right (fun h ↦ hm0 h.2)]
        by_cases ht : t = -1
        · subst ht
          rw [ite_eq_right (fun h ↦ hm0 (hm ▸ h.2)), add_zero]
        · rw [ite_eq_right (fun h ↦ ht h.1), add_zero]
    · rw [ite_eq_right hsb]
      by_cases hc : -1 ≤ t ∧ n13_m1 (s - 1) (b - 1) m (-1) = 0
      · rw [ite_eq_left hc, n13_gauss_neg q _ _ (by
          have := hc.2
          rw [n13_m1] at this
          split_ifs at this <;> omega), mul_zero, zero_mul]
      · rw [ite_eq_right hc]
  | succ ν ih =>
    rw [n13_FE_step]
    have hL : ∀ t' : ℤ, n13_FE q 0 (ν + 1) (s - 1) (b - 1) (n13_m1 s b L t) t' =
        if s - 1 < ν + 2 ∧ b - 1 < ν + 2 then
          n13_FR q 0 (ν + 1) (s - 1) (b - 1) (n13_m1 s b L t) t' +
            n13_FE q 0 ν (s - 1) (b - 1) (n13_m1 s b L t) t' else 0 := fun t' ↦ ih _ _ _ _
    simp only [hL]
    by_cases hsb : s < ν + 1 + 2 ∧ b < ν + 1 + 2
    · rw [ite_eq_left hsb, n13_FR_step, ← n13_sum_Icc_neg_one _ _ (by
        rw [n13_FR_neg q _ _ _ _ _ _ (by norm_num), mul_zero]), n13_FE_step q 0 ν,
        ← sum_add_distrib]
      refine sum_congr rfl fun t' _ ↦ ?_
      rw [ite_eq_left (by omega), mul_add]
    · rw [ite_eq_right hsb]
      refine sum_eq_zero fun t' _ ↦ ?_
      rw [ite_eq_right (by omega), mul_zero]

/-- With `s = ν` or `b = ν` no summand with `n_ν = −1` and `m_ν = h` is non-zero. -/
lemma n13_FE_edge (h μ s b L : ℕ) (t : ℤ) (hsb : s = μ + 1 ∨ b = μ + 1) :
    n13_FE q h μ s b L t = 0 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · cases μ with
    | zero =>
      rw [n13_FE_zero, ite_eq_right]
      intro hc
      have h1 := hc.2
      rw [n13_m1] at h1
      split_ifs at h1 <;> omega
    | succ μ => rw [n13_FE_succ, ite_eq_right (show ¬ (s < μ + 2 ∧ b < μ + 2) by omega)]
  · exact n13_FE_pos q h hh.ne' _ _ _ _ _

/-- A summand with `N₁ > L` vanishes. -/
lemma n13_FR_big (h ν s b : ℕ) (L t : ℤ) (hL : 0 ≤ L) (ht : L < t) :
    n13_FR q h (ν + 1) s b L t = 0 := by
  rw [n13_FR_step]
  refine sum_eq_zero fun t' _ ↦ ?_
  rw [n13_gauss_neg q _ _ (by rw [n13_m1]; split_ifs <;> omega), mul_zero, zero_mul]

/-! ## Sums over tuples -/

/-- The tuple `(a, x₀, x₁, …)`. -/
def n13_cons (a : ℤ) (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => a
  | r + 1 => x r

/-- The sum of `F` over the tuples `(a₁, …, a_ν, x₀(0), x₀(1), …)` with `0 ≤ a_i ≤ B`. -/
def n13_tsum (B : ℕ) (x₀ : ℕ → ℤ) : ℕ → ((ℕ → ℤ) → R) → R
  | 0, F => F x₀
  | ν + 1, F => ∑ a ∈ Icc (0 : ℤ) B, n13_tsum B x₀ ν (fun x ↦ F (n13_cons a x))

lemma n13_tsum_congr (B : ℕ) (x₀ : ℕ → ℤ) (ν : ℕ) {F F' : (ℕ → ℤ) → R} (h : ∀ x, F x = F' x) :
    n13_tsum B x₀ ν F = n13_tsum B x₀ ν F' := by
  rw [show F = F' from funext h]

lemma n13_tsum_mul_left (B : ℕ) (x₀ : ℕ → ℤ) (ν : ℕ) (c : R) (F : (ℕ → ℤ) → R) :
    n13_tsum B x₀ ν (fun x ↦ c * F x) = c * n13_tsum B x₀ ν F := by
  induction ν generalizing F with
  | zero => rfl
  | succ ν ih => simp only [n13_tsum, ih, mul_sum]

lemma n13_tsum_add (B : ℕ) (x₀ : ℕ → ℤ) (ν : ℕ) (F F' : (ℕ → ℤ) → R) :
    n13_tsum B x₀ ν (fun x ↦ F x + F' x) = n13_tsum B x₀ ν F + n13_tsum B x₀ ν F' := by
  induction ν generalizing F F' with
  | zero => rfl
  | succ ν ih => simp only [n13_tsum, ih, sum_add_distrib]

lemma n13_tsum_sum {ι : Type*} (S : Finset ι) (B : ℕ) (x₀ : ℕ → ℤ) (ν : ℕ)
    (F : ι → (ℕ → ℤ) → R) :
    n13_tsum B x₀ ν (fun x ↦ ∑ i ∈ S, F i x) = ∑ i ∈ S, n13_tsum B x₀ ν (F i) := by
  induction ν generalizing F with
  | zero => rfl
  | succ ν ih =>
    simp only [n13_tsum, ih]
    exact sum_comm

lemma n13_NN_cons_zero (n : ℕ) (a : ℤ) (x : ℕ → ℤ) :
    n13_NN (n + 1) (n13_cons a x) 0 = a + n13_NN n x 0 := by
  rw [n13_NN, n13_NN, Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, sum_range_succ', add_comm]
  rfl

lemma n13_NN_cons_succ (n : ℕ) (a : ℤ) (x : ℕ → ℤ) (j : ℕ) :
    n13_NN (n + 1) (n13_cons a x) (j + 1) = n13_NN n x j := by
  rw [n13_NN, n13_NN, ← sum_Ico_add' (fun r ↦ n13_cons a x r) j n 1]
  rfl

lemma n13_max_pred (j : ℤ) (s : ℕ) :
    max 0 (j + 1 - s) = (if s = 0 then 1 else 0) + max 0 (j - ((s - 1 : ℕ) : ℤ)) ∨ j < 0 := by
  by_cases hj : j < 0
  · exact Or.inr hj
  · left
    split_ifs with h0
    · subst h0
      simp only [Nat.cast_zero, sub_zero, Nat.zero_sub]
      omega
    · omega

lemma n13_bpM_cons_zero (n s b : ℕ) (L a : ℤ) (x : ℕ → ℤ) :
    n13_bpM (n + 1) s b L (n13_cons a x) 0 = n13_m1 s b L (a + n13_NN n x 0) := by
  rw [n13_bpM, n13_m1, zero_add, sum_range_one, n13_NN_cons_zero, Nat.cast_zero, zero_add]
  have h1 : max (0 : ℤ) (1 - s) = if s = 0 then 1 else 0 := by split_ifs <;> omega
  have h2 : max (0 : ℤ) (1 - b) = if b = 0 then 1 else 0 := by split_ifs <;> omega
  rw [h1, h2]

lemma n13_bpM_cons_succ (n s b : ℕ) (L a : ℤ) (x : ℕ → ℤ) (j : ℕ) :
    n13_bpM (n + 1) s b L (n13_cons a x) (j + 1) =
      n13_bpM n (s - 1) (b - 1) (n13_m1 s b L (a + n13_NN n x 0)) x j := by
  rw [n13_bpM, n13_bpM, n13_m1, sum_range_succ', n13_NN_cons_zero]
  simp only [n13_NN_cons_succ]
  have h1 := (n13_max_pred ((j : ℤ) + 1) s).resolve_right (by omega)
  have h2 := (n13_max_pred ((j : ℤ) + 1) b).resolve_right (by omega)
  push_cast
  rw [h1, h2]
  ring

/-- `m_ν` (and `L` for `ν = 0`). -/
def n13_mfin (n s b : ℕ) (L : ℤ) (x : ℕ → ℤ) : ℤ :=
  L - 2 * ∑ r ∈ range n, n13_NN n x r - max 0 ((n : ℤ) - s) - max 0 ((n : ℤ) - b)

lemma n13_mfin_eq (n s b : ℕ) (L : ℤ) (x : ℕ → ℤ) :
    n13_mfin (n + 1) s b L x = n13_bpM (n + 1) s b L x n := by
  rw [n13_mfin, n13_bpM]
  push_cast
  rfl

lemma n13_mfin_cons (n s b : ℕ) (L a : ℤ) (x : ℕ → ℤ) :
    n13_mfin (n + 1) s b L (n13_cons a x) =
      n13_mfin n (s - 1) (b - 1) (n13_m1 s b L (a + n13_NN n x 0)) x := by
  rw [n13_mfin, n13_mfin, n13_m1, sum_range_succ', n13_NN_cons_zero]
  simp only [n13_NN_cons_succ]
  have h1 := (n13_max_pred (n : ℤ) s).resolve_right (by omega)
  have h2 := (n13_max_pred (n : ℤ) b).resolve_right (by omega)
  push_cast
  rw [h1, h2]
  ring

/-- The exponent `N₁² + ⋯ + N_ν² + N_{s+1} + ⋯ + N_ν` is a sum of the non-negative integers
`N_j² + [j > s]·N_j`. -/
lemma n13_exp_eq (n s : ℕ) (y : ℕ → ℤ) :
    (∑ j ∈ range n, y j ^ 2 + ∑ j ∈ Ico s n, y j).toNat =
      ∑ j ∈ range n, (y j ^ 2 + if s ≤ j then y j else 0).toNat := by
  have h1 : ∑ j ∈ Ico s n, y j = ∑ j ∈ range n, if s ≤ j then y j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_Ico, mem_filter, mem_range]
    tauto
  have h2 : ∀ j, 0 ≤ y j ^ 2 + if s ≤ j then y j else 0 := by
    intro j
    split_ifs
    · nlinarith [sq_nonneg (y j), sq_nonneg (y j + 1), sq_nonneg (2 * y j + 1),
        Int.emod_two_eq_zero_or_one (y j), mul_self_nonneg (y j),
        (show 0 ≤ y j * (y j + 1) from by
          rcases le_or_gt 0 (y j) with h | h
          · exact mul_nonneg h (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))]
    · positivity
  rw [h1, ← sum_add_distrib]
  have h3 : ∑ j ∈ range n, (y j ^ 2 + if s ≤ j then y j else 0) =
      ((∑ j ∈ range n, (y j ^ 2 + if s ≤ j then y j else 0).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun j _ ↦ (Int.toNat_of_nonneg (h2 j)).symm
  rw [h3, Int.toNat_natCast]

/-- **The summand of `(a, x)`**: `q^{N₁² + [s = 0]N₁}·[a + m₁; a]` times the summand of `x` for
`ν − 1`, `s − 1`, `b − 1` and `L = m₁`. -/
lemma n13_bpTerm_cons (n s b : ℕ) (L a : ℤ) (x : ℕ → ℤ) :
    n13_bpTerm q (n + 1) s b L (n13_cons a x) =
      n13_cf q s (a + n13_NN n x 0) * n13_gauss q a (n13_m1 s b L (a + n13_NN n x 0)) *
        n13_bpTerm q n (s - 1) (b - 1) (n13_m1 s b L (a + n13_NN n x 0)) x := by
  rw [n13_bpTerm, n13_bpTerm, n13_exp_eq, n13_exp_eq, sum_range_succ', prod_range_succ',
    n13_NN_cons_zero, n13_bpM_cons_zero, pow_add, n13_cf]
  simp only [n13_NN_cons_succ, n13_bpM_cons_succ]
  have h1 : ∀ j : ℕ, (s ≤ j + 1) = (s - 1 ≤ j) := fun j ↦ propext (by omega)
  have h2 : (s ≤ 0) = (s = 0) := propext (by omega)
  simp only [h1, h2]
  rw [show n13_cons a x 0 = a from rfl]
  simp only [show ∀ j, n13_cons a x (j + 1) = x j from fun j ↦ rfl]
  ring

/-- Summing over the first entry first. -/
lemma n13_tsum_step (B : ℕ) (x₀ : ℕ → ℤ) (ν n s b : ℕ) (L t : ℤ) (h : ℕ) :
    n13_tsum B x₀ (ν + 1) (fun x ↦ if n13_NN (n + 1) x 0 = t ∧ n13_mfin (n + 1) s b L x = h then
      n13_bpTerm q (n + 1) s b L x else 0) =
      ∑ a ∈ Icc (0 : ℤ) B, n13_cf q s t * n13_gauss q a (n13_m1 s b L t) *
        n13_tsum B x₀ ν (fun x ↦ if n13_NN n x 0 = t - a ∧
          n13_mfin n (s - 1) (b - 1) (n13_m1 s b L t) x = h then
          n13_bpTerm q n (s - 1) (b - 1) (n13_m1 s b L t) x else 0) := by
  rw [n13_tsum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← n13_tsum_mul_left]
  refine n13_tsum_congr B x₀ ν fun x ↦ ?_
  rw [n13_NN_cons_zero, n13_mfin_cons, n13_bpTerm_cons]
  by_cases hN : a + n13_NN n x 0 = t
  · rw [hN]
    by_cases hm : n13_mfin n (s - 1) (b - 1) (n13_m1 s b L t) x = h
    · rw [ite_eq_left ⟨rfl, hm⟩, ite_eq_left ⟨by omega, hm⟩]
    · rw [ite_eq_right (fun h ↦ hm h.2), ite_eq_right (fun h ↦ hm h.2), mul_zero]
  · rw [ite_eq_right (fun h ↦ hN h.1), ite_eq_right (fun h ↦ hN (by omega)), mul_zero]

lemma n13_sum_reflect (B : ℕ) (t lo : ℤ) (g : ℤ → R) (hlo : t - B ≤ lo)
    (hg : ∀ t' < lo, g t' = 0) :
    ∑ a ∈ Icc (0 : ℤ) B, g (t - a) = ∑ t' ∈ Icc lo t, g t' := by
  have h1 : ∑ a ∈ Icc (0 : ℤ) B, g (t - a) = ∑ t' ∈ Icc (t - B) t, g t' := by
    refine sum_nbij' (fun a ↦ t - a) (fun t' ↦ t - t') ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [mem_Icc] at ha ⊢; omega
    · intro t' ht'; rw [mem_Icc] at ht' ⊢; omega
    · intro a _; ring
    · intro t' _; ring
    · intro a _; rfl
  rw [h1]
  refine (sum_subset (Icc_subset_Icc_left hlo) fun x hx hx' ↦ ?_).symm
  rw [mem_Icc] at hx hx'
  exact hg x (by omega)

/-- **The summands with all `n_i ≥ 0` as a sum over tuples**: those with `N₁ = t` and
`m_ν = h`. -/
theorem n13_tsum_FR (B h ν s b : ℕ) (L t : ℤ) (ht : t ≤ B) :
    n13_tsum B (fun _ ↦ 0) ν (fun x ↦ if n13_NN ν x 0 = t ∧ n13_mfin ν s b L x = h then
      n13_bpTerm q ν s b L x else 0) = n13_FR q h ν s b L t := by
  induction ν generalizing s b L t with
  | zero =>
    rw [n13_tsum, n13_FR]
    have h1 : n13_NN 0 (fun _ ↦ 0) 0 = 0 := by simp [n13_NN]
    have h2 : n13_mfin 0 s b L (fun _ ↦ 0) = L := by
      simp only [n13_mfin, range_zero, sum_empty, mul_zero, sub_zero, Nat.cast_zero, zero_sub]
      omega
    have h3 : n13_bpTerm q 0 s b L (fun _ ↦ 0) = 1 := by simp [n13_bpTerm]
    rw [h1, h2, h3]
    by_cases hc : L = h ∧ t = 0
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.2.symm, hc.1⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ⟨h.2, h.1.symm⟩)]
  | succ ν ih =>
    rw [n13_tsum_step, n13_FR_step]
    have h1 : ∀ a ∈ Icc (0 : ℤ) B, n13_cf q s t * n13_gauss q a (n13_m1 s b L t) *
        n13_tsum B (fun _ ↦ 0) ν (fun x ↦ if n13_NN ν x 0 = t - a ∧
          n13_mfin ν (s - 1) (b - 1) (n13_m1 s b L t) x = h then
          n13_bpTerm q ν (s - 1) (b - 1) (n13_m1 s b L t) x else 0) =
        (fun t' ↦ n13_cf q s t * n13_gauss q (t - t') (n13_m1 s b L t) *
          n13_FR q h ν (s - 1) (b - 1) (n13_m1 s b L t) t') (t - a) := by
      intro a ha
      rw [mem_Icc] at ha
      rw [ih _ _ _ _ (by omega)]
      simp only [sub_sub_cancel]
    rw [sum_congr rfl h1]
    exact n13_sum_reflect B t 0 (fun t' ↦ n13_cf q s t *
      n13_gauss q (t - t') (n13_m1 s b L t) *
        n13_FR q h ν (s - 1) (b - 1) (n13_m1 s b L t) t') (by omega) fun t' ht' ↦ by
      rw [n13_FR_neg q h ν _ _ _ t' ht', mul_zero]

/-- **The summands with `n_ν = −1` as a sum over tuples** (`ν + 1` entries, the last one
`−1`): those with `N₁ = t` and `m_{ν+1} = h`. -/
theorem n13_tsum_FE (B h ν s b : ℕ) (L t : ℤ) (ht : t + 1 ≤ B) :
    n13_tsum B (n13_cons (-1) fun _ ↦ 0) ν
      (fun x ↦ if n13_NN (ν + 1) x 0 = t ∧ n13_mfin (ν + 1) s b L x = h then
        n13_bpTerm q (ν + 1) s b L x else 0) = n13_FE q h ν s b L t := by
  induction ν generalizing s b L t with
  | zero =>
    rw [n13_tsum, n13_FE, n13_NN_cons_zero, n13_mfin_cons, n13_bpTerm_cons]
    have h1 : n13_NN 0 (fun _ ↦ 0) 0 = 0 := by simp [n13_NN]
    have h2 : ∀ L' : ℤ, n13_mfin 0 (s - 1) (b - 1) L' (fun _ ↦ 0) = L' := by
      intro L'
      simp only [n13_mfin, range_zero, sum_empty, mul_zero, sub_zero, Nat.cast_zero, zero_sub]
      omega
    have h3 : ∀ L' : ℤ, n13_bpTerm q 0 (s - 1) (b - 1) L' (fun _ ↦ 0) = 1 := by
      intro L'; simp [n13_bpTerm]
    rw [h1, h2, h3, add_zero, mul_one]
    by_cases hc : t = -1 ∧ n13_m1 s b L (-1) = h
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1.symm, hc.2⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ⟨h.1.symm, h.2⟩)]
  | succ ν ih =>
    rw [n13_tsum_step, n13_FE_step]
    have h1 : ∀ a ∈ Icc (0 : ℤ) B, n13_cf q s t * n13_gauss q a (n13_m1 s b L t) *
        n13_tsum B (n13_cons (-1) fun _ ↦ 0) ν (fun x ↦ if n13_NN (ν + 1) x 0 = t - a ∧
          n13_mfin (ν + 1) (s - 1) (b - 1) (n13_m1 s b L t) x = h then
          n13_bpTerm q (ν + 1) (s - 1) (b - 1) (n13_m1 s b L t) x else 0) =
        (fun t' ↦ n13_cf q s t * n13_gauss q (t - t') (n13_m1 s b L t) *
          n13_FE q h ν (s - 1) (b - 1) (n13_m1 s b L t) t') (t - a) := by
      intro a ha
      rw [mem_Icc] at ha
      rw [ih _ _ _ _ (by omega)]
      simp only [sub_sub_cancel]
    rw [sum_congr rfl h1]
    exact n13_sum_reflect B t (-1) (fun t' ↦ n13_cf q s t *
      n13_gauss q (t - t') (n13_m1 s b L t) *
        n13_FE q h ν (s - 1) (b - 1) (n13_m1 s b L t) t') (by omega) fun t' ht' ↦ by
      rw [n13_FE_neg q h ν _ _ _ t' ht', mul_zero]

/-! ## All paths and all summands, summed over the number of peaks -/

lemma n13_T_sum (ν a b L h : ℕ) (ha : a ≤ ν) (hb : b ≤ ν) :
    ∑ t ∈ range (L + 1), n13_T q ν a b L h t =
      ∑ t ∈ Icc (-1 : ℤ) L, n13_FR q h ν (ν - a) (ν - b) L t := by
  rw [n13_sum_Icc_neg_one _ _ (n13_FR_neg q _ _ _ _ _ _ (by norm_num)), n13_sum_Icc_nat]
  exact sum_congr rfl fun t _ ↦ n13_T_eq_FR q ν a b L h t ha hb

/-- The summands with `n_ν = −1`, summed over `N₁`, are all the summands of `ν − 1` (none if
`s = ν` or `b = ν`). -/
lemma n13_FE_sum (μ s b L : ℕ) :
    ∑ t ∈ Icc (-1 : ℤ) L, n13_FE q 0 μ s b L t =
      if s < μ + 1 ∧ b < μ + 1 then ∑ t ∈ Icc (-1 : ℤ) L, n13_FR q 0 μ s b L t +
        (if μ = 0 then 0 else ∑ t ∈ Icc (-1 : ℤ) L, n13_FE q 0 (μ - 1) s b L t) else 0 := by
  cases μ with
  | zero =>
    simp only [n13_FE_zero, ite_true]
    rw [sum_eq_single (-1) (fun t _ ht ↦ ite_eq_right (fun h ↦ ht h.1))
      (fun h ↦ absurd (mem_Icc.2 ⟨le_refl _, by omega⟩) h), add_zero]
    by_cases hc : s < 0 + 1 ∧ b < 0 + 1
    · obtain rfl : s = 0 := by omega
      obtain rfl : b = 0 := by omega
      rw [ite_eq_left hc, sum_eq_single 0 (fun t _ ht ↦ by
        rw [n13_FR, ite_eq_right (fun h ↦ ht h.2)])
        (fun h ↦ absurd (mem_Icc.2 ⟨by norm_num, by omega⟩) h), n13_FR]
      have e : n13_m1 0 0 L (-1) = L := by simp only [n13_m1, ite_true]; ring
      rw [e]
      by_cases hL : L = 0
      · subst hL
        simp [n13_cf]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_right]
      intro h
      have h1 := h.2
      rw [n13_m1] at h1
      split_ifs at h1 <;> omega
  | succ μ =>
    simp only [n13_FE_succ, Nat.add_sub_cancel]
    rw [ite_eq_right (show ¬ μ + 1 = 0 by omega)]
    by_cases hc : s < μ + 2 ∧ b < μ + 2
    · simp only [hc, and_self, ite_true]
      rw [sum_add_distrib]
    · rw [ite_eq_right (show ¬ (s < μ + 1 + 1 ∧ b < μ + 1 + 1) from hc)]
      exact sum_eq_zero fun t _ ↦ ite_eq_right hc

/-- **All paths and all summands**: the generating function of all Bressoud paths from `(0, a)`
to `(L, b)` with heights `≤ ν` and `h` horizontal steps is the sum of the summands with
`m_ν = h`, those with `n_ν ≥ 0` (`n13_FR`) and those with `n_ν = −1` (`n13_FE`). -/
theorem n13_A_sum (ν a b L h : ℕ) (ha : a ≤ ν) (hb : b ≤ ν) :
    ∑ t ∈ range (L + 1), n13_A q ν a b L h t =
      ∑ t ∈ Icc (-1 : ℤ) L, n13_FR q h ν (ν - a) (ν - b) L t +
        if ν = 0 then 0 else ∑ t ∈ Icc (-1 : ℤ) L, n13_FE q h (ν - 1) (ν - a) (ν - b) L t := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · induction ν generalizing a b with
    | zero =>
      obtain rfl : a = 0 := by omega
      rw [ite_eq_left rfl, add_zero, ← n13_T_sum q 0 0 b L 0 ha hb]
      exact sum_congr rfl fun t _ ↦ n13_A_axis q 0 b L 0 t
    | succ μ ih =>
      simp only [n13_A_succ, sum_add_distrib]
      rw [n13_T_sum q (μ + 1) a b L 0 ha hb, ite_eq_right (show ¬ μ + 1 = 0 by omega),
        Nat.add_sub_cancel, n13_FE_sum]
      congr 1
      by_cases hc : 1 ≤ a ∧ 1 ≤ b
      · simp only [hc, and_self, ite_true]
        rw [ite_eq_left (show μ + 1 - a < μ + 1 ∧ μ + 1 - b < μ + 1 by omega),
          ih (a - 1) (b - 1) (by omega) (by omega),
          show μ - (a - 1) = μ + 1 - a by omega, show μ - (b - 1) = μ + 1 - b by omega]
      · rw [ite_eq_right (show ¬ (μ + 1 - a < μ + 1 ∧ μ + 1 - b < μ + 1) by omega)]
        simp only [hc, ite_false, sum_const_zero]
  · rw [← n13_T_sum q ν a b L h ha hb]
    have e : (if ν = 0 then (0 : R) else
        ∑ t ∈ Icc (-1 : ℤ) L, n13_FE q h (ν - 1) (ν - a) (ν - b) L t) = 0 := by
      split_ifs
      · rfl
      · exact sum_eq_zero fun t _ ↦ n13_FE_pos q h hh.ne' _ _ _ _ _
    rw [e, add_zero]
    exact sum_congr rfl fun t _ ↦ n13_A_pos q ν b a L h t hh

end MockTheta.N13
