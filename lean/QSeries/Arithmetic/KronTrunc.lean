module

import Mathlib.Tactic
import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Truncated power series in `ℕ` as single natural numbers (Kronecker packing)

A coefficient function `c : ℕ → ℕ` truncated at `N` is packed as `enc B N c = Σ_{n<N} c(n)·Bⁿ`.
When all coefficients are below `B` the packing is injective with digits `c(n)` (`enc_digit`), and
multiplication by a sparse series `Σ_{j<J} B^{e(j)}` followed by reduction modulo `B^N` packs the
truncated product, as long as the product coefficients stay below `B` (`enc_mul_mod`). With
`e(j) = kj` and the closed form of the geometric sum (`geom_pow`) this computes `c/(1 − x^k)`
modulo `x^N` with two big-number operations, which the Lean kernel evaluates with GMP; the digits
of a packed number are listed by a divide-and-conquer split (`digs`, `digs_getD`).
-/

@[expose] public section

open Finset

namespace QSeries.KronTrunc

/-- `Σ_{n<N} c(n)·Bⁿ`. -/
def enc (B N : ℕ) (c : ℕ → ℕ) : ℕ := ∑ n ∈ range N, c n * B ^ n

lemma enc_lt {B N : ℕ} {c : ℕ → ℕ} (h : ∀ n < N, c n < B) : enc B N c < B ^ N := by
  induction N with
  | zero => simp [enc]
  | succ N ih =>
    rw [enc, sum_range_succ, ← enc, pow_succ]
    have h1 := ih fun n hn ↦ h n (by omega)
    have h2 := h N (by omega)
    have h3 : c N * B ^ N ≤ (B - 1) * B ^ N := Nat.mul_le_mul_right _ (by omega)
    have h4 : (B - 1) * B ^ N + B ^ N = B ^ N * B := by
      rw [mul_comm (B ^ N) B, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega

lemma enc_add (B N : ℕ) (c d : ℕ → ℕ) : enc B N c + enc B N d = enc B N (fun n ↦ c n + d n) := by
  simp only [enc, ← sum_add_distrib, add_mul]

/-- The digits: `⌊enc/Bⁿ⌋ mod B = c(n)` for `n < N` when all `c(i) < B`. -/
lemma enc_digit {B N n : ℕ} {c : ℕ → ℕ} (h : ∀ i < N, c i < B) (hn : n < N) :
    enc B N c / B ^ n % B = c n := by
  have hB : 0 < B := (Nat.zero_le _).trans_lt (h n hn)
  obtain ⟨r, rfl⟩ : ∃ r, N = n + 1 + r := ⟨N - n - 1, by omega⟩
  have e : enc B (n + 1 + r) c = enc B n c +
      B ^ n * (c n + B * enc B r (fun i ↦ c (n + 1 + i))) := by
    simp only [enc]
    rw [sum_range_add, sum_range_succ]
    simp only [mul_add, Finset.mul_sum, add_assoc]
    congr 2
    · ring
    · exact sum_congr rfl fun i _ ↦ by ring
  have hlow : enc B n c < B ^ n := enc_lt fun i hi ↦ h i (by omega)
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hB n), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h n (by omega))]

/-- One sparse factor `B^a` modulo `B^N`: `(Σ_{n<N} c(n)B^{n+a}) ≡ Σ_{m<N} [a ≤ m] c(m − a)B^m`. -/
lemma shift_mod (B N a : ℕ) (c : ℕ → ℕ) :
    (∑ n ∈ range N, c n * B ^ (n + a)) % B ^ N =
      (∑ m ∈ range N, (if a ≤ m then c (m - a) else 0) * B ^ m) % B ^ N := by
  rcases le_or_gt a N with ha | ha
  · obtain ⟨r, rfl⟩ : ∃ r, N = r + a := ⟨N - a, by omega⟩
    rw [sum_range_add, add_comm r a, sum_range_add]
    have h0 : ∑ m ∈ range a, (if a ≤ m then c (m - a) else 0) * B ^ m = 0 :=
      sum_eq_zero fun m hm ↦ by simp at hm; simp [show ¬ a ≤ m by omega]
    have h1 : ∑ i ∈ range r, (if a ≤ a + i then c (a + i - a) else 0) * B ^ (a + i) =
        ∑ n ∈ range r, c n * B ^ (n + a) :=
      sum_congr rfl fun i _ ↦ by simp [add_comm a i]
    have h2 : B ^ (a + r) ∣ ∑ i ∈ range a, c (r + i) * B ^ (r + i + a) :=
      dvd_sum fun i _ ↦ Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    obtain ⟨Y, hY⟩ := h2
    rw [h0, h1, zero_add, hY, Nat.add_mul_mod_self_left]
  · have h0 : ∑ m ∈ range N, (if a ≤ m then c (m - a) else 0) * B ^ m = 0 :=
      sum_eq_zero fun m hm ↦ by simp at hm; simp [show ¬ a ≤ m by omega]
    have h2 : B ^ N ∣ ∑ n ∈ range N, c n * B ^ (n + a) :=
      dvd_sum fun i _ ↦ Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
    obtain ⟨Y, hY⟩ := h2
    rw [h0, hY, Nat.mul_mod_right, Nat.zero_mod]

/-- **Truncated sparse products**: if the coefficients `d(m) = Σ_{j<J} [e(j) ≤ m] c(m − e(j))`
are below `B` for `m < N`, then `(enc c · Σ_{j<J} B^{e(j)}) mod B^N = enc d`. -/
theorem enc_mul_mod {B N J : ℕ} (c e : ℕ → ℕ)
    (h : ∀ m < N, ∑ j ∈ range J, (if e j ≤ m then c (m - e j) else 0) < B) :
    (enc B N c * ∑ j ∈ range J, B ^ e j) % B ^ N =
      enc B N (fun m ↦ ∑ j ∈ range J, if e j ≤ m then c (m - e j) else 0) := by
  have e1 : enc B N c * ∑ j ∈ range J, B ^ e j =
      ∑ j ∈ range J, ∑ n ∈ range N, c n * B ^ (n + e j) := by
    rw [enc, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun n _ ↦ ?_
    rw [pow_add]; ring
  have e2 : enc B N (fun m ↦ ∑ j ∈ range J, if e j ≤ m then c (m - e j) else 0) =
      ∑ j ∈ range J, ∑ m ∈ range N, (if e j ≤ m then c (m - e j) else 0) * B ^ m := by
    rw [enc, sum_comm]
    exact sum_congr rfl fun m _ ↦ by rw [sum_mul]
  rw [e1, Finset.sum_nat_mod, sum_congr rfl fun j _ ↦ shift_mod B N (e j) c, ← Finset.sum_nat_mod,
    ← e2, Nat.mod_eq_of_lt (enc_lt h)]

/-- `Σ_{j<J} (B^k)^j = ((B^k)^J − 1)/(B^k − 1)` for `B^k ≥ 2`. -/
lemma geom_pow {B k J : ℕ} (h : 2 ≤ B ^ k) :
    ∑ j ∈ range J, B ^ (k * j) = ((B ^ k) ^ J - 1) / (B ^ k - 1) := by
  rw [← Nat.geomSum_eq h]
  exact sum_congr rfl fun j _ ↦ by rw [pow_mul]

/-- The digits of `x` in base `B`, `len` of them, split in halves (`fuel` levels). -/
def digs (B : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, x => [x % B]
  | fuel + 1, len, x =>
    if len ≤ 1 then [x % B] else
    digs B fuel (len / 2) (x % B ^ (len / 2)) ++ digs B fuel (len - len / 2) (x / B ^ (len / 2))

lemma digs_length (B : ℕ) : ∀ (fuel len x : ℕ), 1 ≤ len → len ≤ 2 ^ fuel →
    (digs B fuel len x).length = len
  | 0, len, x, h1, h2 => by simp [digs]; simp at h2; omega
  | fuel + 1, len, x, h1, h2 => by
    rw [digs]
    split_ifs with h
    · simp; omega
    · rw [List.length_append, digs_length B fuel _ _ (by omega) (by rw [pow_succ] at h2; omega),
        digs_length B fuel _ _ (by omega) (by rw [pow_succ] at h2; omega)]
      omega

lemma mod_pow_div_mod {B x h i : ℕ} (hi : i < h) : x % B ^ h / B ^ i % B = x / B ^ i % B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rcases i with _ | i
    · simp [zero_pow (show h ≠ 0 by omega)]
    · simp
  obtain ⟨r, rfl⟩ : ∃ r, h = i + 1 + r := ⟨h - i - 1, by omega⟩
  have hx : x = x % B ^ (i + 1 + r) + B ^ i * (B * (B ^ r * (x / B ^ (i + 1 + r)))) := by
    conv_lhs => rw [← Nat.mod_add_div x (B ^ (i + 1 + r))]
    congr 1; ring
  conv_rhs => rw [hx]
  rw [Nat.add_mul_div_left _ _ (pow_pos hB i), Nat.add_mul_mod_self_left]

lemma digs_getD (B : ℕ) : ∀ (fuel len x : ℕ), 1 ≤ len → len ≤ 2 ^ fuel → ∀ i < len,
    (digs B fuel len x).getD i 0 = x / B ^ i % B
  | 0, len, x, h1, h2, i, hi => by
    simp at h2
    obtain rfl : i = 0 := by omega
    simp [digs]
  | fuel + 1, len, x, h1, h2, i, hi => by
    rw [digs]
    split_ifs with h
    · obtain rfl : i = 0 := by omega
      simp
    · have hl := digs_length B fuel (len / 2) (x % B ^ (len / 2)) (by omega)
        (by rw [pow_succ] at h2; omega)
      rcases lt_or_ge i (len / 2) with hi2 | hi2
      · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hi2),
          digs_getD B fuel _ _ (by omega) (by rw [pow_succ] at h2; omega) i hi2,
          mod_pow_div_mod hi2]
      · rw [List.getD_append_right _ _ _ _ (by rw [hl]; exact hi2), hl,
          digs_getD B fuel _ _ (by omega) (by rw [pow_succ] at h2; omega) _ (by omega),
          Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hi2]

end QSeries.KronTrunc
