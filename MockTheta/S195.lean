module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# v195 Lemma P202: the polynomials `Ω(M)`

In `K[[Q]]` (`Q = X`), `Ω(M) = Σ_{m=1}^{2M} Q^{m(2M+1−m)/2}` with the oriented sum of v195: for
`M = n ≥ 0` it is `Σ_{m<2n} Q^{(m+1)(2n−m)/2}` (`rk_Ωn`), for `M = −r < 0` it is
`−Σ_{m=1−2r}^{0} Q^{m(1−2r−m)/2} = −Σ_{i<2r} Q^{i(2r−1−i)/2}` (`m = −i`, `rk_Ωneg`). The proof is
that of v195: the shift `m ↦ m − 1` with the two end terms `1`, and for (ii) the split into even
and odd `m`, the odd ones reflected.
-/

@[expose] public section

open PowerSeries Finset

namespace MockTheta.RK

variable {K : Type*} [Field K]

/-- `Ω(n) = Σ_{m<2n} Q^{(m+1)(2n−m)/2}` for `n ≥ 0`. -/
noncomputable def rk_Ωn (n : ℕ) : K⟦X⟧ := ∑ m ∈ range (2 * n), X ^ ((m + 1) * (2 * n - m) / 2)

/-- `Ω(−r) = −Σ_{i<2r} Q^{i(2r−1−i)/2}`. -/
noncomputable def rk_Ωneg (r : ℕ) : K⟦X⟧ :=
  -∑ i ∈ range (2 * r), X ^ (i * (2 * r - 1 - i) / 2)

/-- `Ω(M)` of v195 for `M ∈ ℤ`. -/
noncomputable def rk_Ω (M : ℤ) : K⟦X⟧ := if 0 ≤ M then rk_Ωn M.toNat else rk_Ωneg (-M).toNat

/-- `S_N = Σ_{d=1}^{N} Q^{(N+1−d)(2d−1)}` (here `d ↦ d + 1`). -/
noncomputable def rk_S195 (N : ℕ) : K⟦X⟧ := ∑ d ∈ range N, X ^ ((N - d) * (2 * d + 1))

/-- `Σ_{m<2n+2} Q^{m(2n+1−m)/2} = Ω(n) + 2`: the end terms are `1`. -/
lemma rk_Ω_split (n : ℕ) :
    ∑ m ∈ range (2 * n + 2), (X : K⟦X⟧) ^ (m * (2 * n + 1 - m) / 2) = rk_Ωn n + 2 := by
  rw [sum_range_succ, sum_range_succ', rk_Ωn]
  have e : ∀ k ∈ range (2 * n), (X : K⟦X⟧) ^ ((k + 1) * (2 * n + 1 - (k + 1)) / 2) =
      X ^ ((k + 1) * (2 * n - k) / 2) := fun k _ ↦ by
    rw [show 2 * n + 1 - (k + 1) = 2 * n - k by omega]
  rw [sum_congr rfl e]
  simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, zero_mul]
  ring

lemma rk_exp_shift (n m : ℕ) (hm : m < 2 * n + 2) :
    (m + 1) * (2 * (n + 1) - m) / 2 = n + 1 + m * (2 * n + 1 - m) / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, m + k = 2 * n + 1 := ⟨2 * n + 1 - m, by omega⟩
  rw [show 2 * (n + 1) - m = k + 1 by omega, show 2 * n + 1 - m = k by omega,
    show (m + 1) * (k + 1) = m * k + (n + 1) * 2 by nlinarith, Nat.add_mul_div_right _ _ two_pos,
    add_comm]

/-- `Ω(n + 1) = Q^{n+1}(Ω(n) + 2)`. -/
lemma rk_Ωn_succ (n : ℕ) : (rk_Ωn (n + 1) : K⟦X⟧) = X ^ (n + 1) * (rk_Ωn n + 2) := by
  rw [← rk_Ω_split, mul_sum, rk_Ωn, show 2 * (n + 1) = 2 * n + 2 by ring]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [← pow_add, ← rk_exp_shift n m (mem_range.1 hm), show 2 * n + 2 = 2 * (n + 1) by ring]

/-- `Ω(−r) = −2 − Ω(r − 1)`, at `r = s + 1`. -/
lemma rk_Ωneg_succ (s : ℕ) : (rk_Ωneg (s + 1) : K⟦X⟧) = -2 - rk_Ωn s := by
  rw [rk_Ωneg, show 2 * (s + 1) - 1 = 2 * s + 1 by omega, show 2 * (s + 1) = 2 * s + 2 by ring,
    rk_Ω_split]
  ring

lemma rk_Ω_nat (n : ℕ) : (rk_Ω n : K⟦X⟧) = rk_Ωn n := by simp [rk_Ω]

lemma rk_Ω_neg (r : ℕ) (hr : 0 < r) : (rk_Ω (-(r : ℤ)) : K⟦X⟧) = rk_Ωneg r := by
  have h : ¬ (0 : ℤ) ≤ -(r : ℤ) := by omega
  simp only [rk_Ω, h, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma rk_Ωn_zero : (rk_Ωn 0 : K⟦X⟧) = 0 := by simp [rk_Ωn]

/-- `Σ_{m<2n} f(m) = Σ_{d<n} (f(2d) + f(2d + 1))`. -/
lemma rk_sum_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ range (2 * n), f m = ∑ d ∈ range n, (f (2 * d) + f (2 * d + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- `Ω(n) = 2S_n`. -/
lemma rk_Ωn_eq_two_S (n : ℕ) : (rk_Ωn n : K⟦X⟧) = 2 * rk_S195 n := by
  have hE : ∑ d ∈ range n, (X : K⟦X⟧) ^ ((2 * d + 1) * (2 * n - 2 * d) / 2) = rk_S195 n := by
    refine sum_congr rfl fun d hd ↦ ?_
    have := mem_range.1 hd
    rw [show 2 * n - 2 * d = 2 * (n - d) by omega, show (2 * d + 1) * (2 * (n - d)) =
      2 * ((n - d) * (2 * d + 1)) by ring, Nat.mul_div_cancel_left _ two_pos]
  have hO : ∑ d ∈ range n, (X : K⟦X⟧) ^ ((2 * d + 1 + 1) * (2 * n - (2 * d + 1)) / 2) =
      rk_S195 n := by
    rw [rk_S195, ← sum_range_reflect]
    refine sum_congr rfl fun d hd ↦ ?_
    have := mem_range.1 hd
    congr 1
    rw [show 2 * (n - 1 - d) + 1 + 1 = 2 * (n - d) by omega,
      show 2 * n - (2 * (n - 1 - d) + 1) = 2 * d + 1 by omega, mul_assoc,
      Nat.mul_div_cancel_left _ two_pos]
  rw [rk_Ωn, rk_sum_even_odd (fun m ↦ (X : K⟦X⟧) ^ ((m + 1) * (2 * n - m) / 2)),
    sum_add_distrib, hE, hO, two_mul]

lemma rk_X_pow_dvd_S (n : ℕ) : (X : K⟦X⟧) ^ n ∣ rk_S195 n :=
  dvd_sum fun d hd ↦ pow_dvd_pow _ (by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hd)
    rw [show d + u + 1 - d = u + 1 by omega]; nlinarith)

lemma rk_coeff_S (n : ℕ) (hn : 1 ≤ n) : coeff n (rk_S195 n : K⟦X⟧) = 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [rk_S195, sum_range_succ', map_add, map_sum]
  simp only [Nat.sub_zero, mul_zero, zero_add, mul_one, coeff_X_pow_self]
  rw [sum_eq_zero fun d hd ↦ ?_, zero_add]
  have := mem_range.1 hd
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt this
  rw [coeff_X_pow, ite_eq_right_iff]
  intro h
  exfalso
  rw [hu, show d + u + 1 + 1 - (d + 1) = u + 1 by omega] at h
  nlinarith

/-- **Lemma P202** (v195): (i) `Ω(M + 1) = Q^{M+1}(Ω(M) + 2)` for every integer `M`; (ii)
`Ω(M) = 2S_M` for `M ≥ 1`, `Ω(0) = 0`, and `Ω(M)` has order `M` (`Q^M ∣ Ω(M)`, coefficient `2`
at `Q^M`); (iii) `Ω(−r) = −2 − Ω(r − 1)` for `r ≥ 1`.

[formalises: v195 Lemma P202]

Scope: in `K[[Q]]`, `K` any field (over `ℚ` the coefficient `2` is the order statement). In (i),
`Q^{M+1}` is moved to the other side when `M + 1 < 0`. `Ω` with the oriented sums written out
as in the module docstring (`rk_Ω`); `S_N` is `rk_S195`. -/
theorem lemmaP202 :
    (∀ M : ℤ, (0 ≤ M + 1 → rk_Ω (M + 1) = (X : K⟦X⟧) ^ (M + 1).toNat * (rk_Ω M + 2)) ∧
      (M + 1 ≤ 0 → (X : K⟦X⟧) ^ (-(M + 1)).toNat * rk_Ω (M + 1) = rk_Ω M + 2)) ∧
    ((∀ M : ℕ, 1 ≤ M → (rk_Ω M : K⟦X⟧) = 2 * rk_S195 M) ∧ rk_Ω (0 : ℤ) = (0 : K⟦X⟧) ∧
      ∀ M : ℕ, (X : K⟦X⟧) ^ M ∣ rk_Ω M ∧ (1 ≤ M → coeff M (rk_Ω M : K⟦X⟧) = 2)) ∧
    ∀ r : ℕ, 1 ≤ r → (rk_Ω (-(r : ℤ)) : K⟦X⟧) = -2 - rk_Ω ((r : ℤ) - 1) := by
  refine ⟨fun M ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun M _ ↦ ?_, ?_, fun M ↦ ⟨?_, fun hM ↦ ?_⟩⟩,
    fun r hr ↦ ?_⟩
  · -- (i), `M + 1 ≥ 0`
    rcases (show M = -1 ∨ 0 ≤ M by omega) with rfl | hM
    · norm_num [rk_Ω, rk_Ωn_zero, rk_Ωneg, sum_range_succ]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hM
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, rk_Ω_nat, rk_Ω_nat,
        Int.toNat_natCast, rk_Ωn_succ]
  · -- (i), `M + 1 ≤ 0`
    obtain ⟨r, hr⟩ := Int.exists_eq_neg_ofNat (show M + 1 ≤ 0 from h)
    have hM : M = -((r + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hr, neg_neg, Int.toNat_natCast, hM, rk_Ω_neg (r + 1) (by omega), rk_Ωneg_succ]
    rcases r with _ | s
    · norm_num [rk_Ω, rk_Ωn_zero, rk_Ωneg, sum_range_succ]
    · rw [rk_Ω_neg (s + 1) (by omega), rk_Ωneg_succ, rk_Ωn_succ]; ring
  · rw [rk_Ω_nat, rk_Ωn_eq_two_S]
  · exact rk_Ω_nat (K := K) 0 |>.trans rk_Ωn_zero
  · rw [rk_Ω_nat, rk_Ωn_eq_two_S]; exact (rk_X_pow_dvd_S M).mul_left _
  · rw [rk_Ω_nat, rk_Ωn_eq_two_S, show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm,
      coeff_C_mul, rk_coeff_S M hM, mul_one]
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [rk_Ω_neg _ (by omega), rk_Ωneg_succ, show ((s + 1 : ℕ) : ℤ) - 1 = s by push_cast; ring,
      rk_Ω_nat]

end MockTheta.RK
