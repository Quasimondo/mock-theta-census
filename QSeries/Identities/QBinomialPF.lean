module

public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Finite partial fractions of `wᵐ/(w; q)_{N+1}` and two Bailey pairs

Over a field `F`, for `q` with `(q; q)_k ≠ 0` for all `k`:

* `sum_qBinomial_div`: the finite `q`-binomial theorem in the form
  `Σ_{k≤N} (−1)ᵏq^{k(k−1)/2}xᵏ/((q)_k(q)_{N−k}) = (x; q)_N/(q)_N`;
* `sum_inv_qPochhammer_pf`: the partial fraction expansion
  `Σ_{k≤N} (−1)ᵏq^{k(k+1)/2}/((q)_k(q)_{N−k}(1 − wqᵏ)) = 1/(w; q)_{N+1}`;
* `sum_pow_div_qPochhammer_pf`: for `m ≤ N`, `q ≠ 0`,
  `Σ_{k≤N} (−1)ᵏq^{k(k+1)/2}q^{(N−k)m}/((q)_k(q)_{N−k}(1 − wqᵏ)) = (wq^N)ᵐ/(w; q)_{N+1}`;
* `bailey_pair_neg_one`: the Bailey pair relative to `a = 1` with `β_n = 1/(−q; q)_n²`
  (the case `a → 1`, `b = c = −1` of the pair that belongs to the `₆φ₅` sum; it is the case
  `N = 2n`, `m = n`, `w = −q^{−n}` of the partial fractions):
  `1/(q)_n² + Σ_{r=1}^{n} 4(−1)ʳq^{r(r+1)/2}/((1 + qʳ)(q)_{n−r}(q)_{n+r}) = 1/(−q; q)_n²`;
* `bailey_pair_odd`: the Bailey pair relative to `a = q²` in the base `q²` with
  `β_n = 1/(q; q²)_{n+1}²` (the case `N = 2n + 1`, `m = n + 1`, `w = q^{−2n−1}` in the base `q²`):
  `Σ_{r≤n} (−1)ʳq^{r(r+1)}(1 + q^{2r+1})/((1 − q^{2r+1})(q²; q²)_{n−r}(q²; q²)_{n+r+1})
  = 1/(q; q²)_{n+1}²`.

With Bailey's lemma (`ρ₂ → ∞`) and the `₁φ₁` sum (`QSeries.Analytic.hasSum_onePhiOne`) these give
the Lambert series of McIntosh's second-order mock theta functions `μ`, `A`, `B`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities

variable {F : Type*} [Field F] {q : F}

/-- `2·C(m+1, 2) = m(m+1)`. -/
theorem two_mul_choose_succ_two (m : ℕ) : 2 * (m + 1).choose 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

/-- The finite `q`-binomial theorem, divided by `(q; q)_N`:
`Σ_{k≤N} (−1)ᵏq^{k(k−1)/2}xᵏ/((q)_k(q)_{N−k}) = (x; q)_N/(q)_N`. -/
theorem sum_qBinomial_div (hq : ∀ k, (q; q)_k ≠ 0) (x : F) (N : ℕ) :
    ∑ k ∈ range (N + 1), (-1) ^ k * q ^ k.choose 2 * x ^ k / ((q; q)_k * (q; q)_(N - k)) =
      (x; q)_N / (q; q)_N := by
  rw [qPochhammer_eq_sum_qChoose, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) hkN
  have h1 := hq k
  have h2 := hq (N - k)
  rw [neg_pow x k, div_eq_div_iff (mul_ne_zero h1 h2) (hq N), ← h]
  ring

/-- `Σ_{k≤M} (−1)ᵏq^{k(k+1)/2}/((q)_k(q)_{M−k}) = 1`. -/
theorem sum_tri_div_eq_one (hq : ∀ k, (q; q)_k ≠ 0) (M : ℕ) :
    ∑ k ∈ range (M + 1), (-1) ^ k * q ^ (k + 1).choose 2 / ((q; q)_k * (q; q)_(M - k)) = 1 := by
  have h := sum_qBinomial_div hq q M
  rw [div_self (hq M)] at h
  refine (sum_congr rfl fun k _ ↦ ?_).trans h
  rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
  ring

/-- **Partial fractions of `1/(w; q)_{N+1}`**:
`Σ_{k≤N} (−1)ᵏq^{k(k+1)/2}/((q)_k(q)_{N−k}(1 − wqᵏ)) = 1/(w; q)_{N+1}`. -/
theorem sum_inv_qPochhammer_pf (hq : ∀ k, (q; q)_k ≠ 0) {w : F} (hw : ∀ k, 1 - w * q ^ k ≠ 0)
    (N : ℕ) :
    ∑ k ∈ range (N + 1),
        (-1) ^ k * q ^ (k + 1).choose 2 / ((q; q)_k * (q; q)_(N - k) * (1 - w * q ^ k)) =
      1 / (w; q)_(N + 1) := by
  induction N with
  | zero => simp [qPochhammer_one]
  | succ N ih =>
    have hc := hw (N + 1)
    have key : ∀ k ∈ range (N + 1),
        (-1) ^ k * q ^ (k + 1).choose 2 / ((q; q)_k * (q; q)_(N + 1 - k) * (1 - w * q ^ k)) =
          ((-1) ^ k * q ^ (k + 1).choose 2 / ((q; q)_k * (q; q)_(N - k) * (1 - w * q ^ k)) +
            (-1) ^ k * q ^ (k + 1).choose 2 / ((q; q)_k * (q; q)_(N + 1 - k)) -
            (-1) ^ k * q ^ (k + 1).choose 2 / ((q; q)_k * (q; q)_(N - k))) /
              (1 - w * q ^ (N + 1)) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1 := hq k
      have h2 := hq (N - k)
      have h3 := hq (N + 1 - k)
      have h4 := hw k
      have e : (q; q)_(N + 1 - k) = (q; q)_(N - k) * (1 - q * q ^ (N - k)) := by
        rw [Nat.succ_sub hkN, qPochhammer_succ']
      have e2 : q ^ (N + 1) = q * q ^ (N - k) * q ^ k := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkN, pow_succ']
      rw [e] at h3 ⊢
      have h5 : 1 - q * q ^ (N - k) ≠ 0 := right_ne_zero_of_mul h3
      rw [eq_div_iff hc, e2]
      field_simp
      ring
    have s1 := sum_tri_div_eq_one hq (N + 1)
    have s0 := sum_tri_div_eq_one hq N
    rw [sum_range_succ, Nat.sub_self, qPochhammer_zero, mul_one] at s1
    have s1' : ∑ x ∈ range (N + 1),
        (-1) ^ x * q ^ (x + 1).choose 2 / ((q; q)_x * (q; q)_(N + 1 - x)) =
        1 - (-1) ^ (N + 1) * q ^ (N + 1 + 1).choose 2 / (q; q)_(N + 1) := by
      linear_combination s1
    rw [sum_range_succ, sum_congr rfl key, ← sum_div, sum_sub_distrib, sum_add_distrib, ih,
      qPochhammer_succ' (n := N + 1), s0, s1', Nat.sub_self, qPochhammer_zero, mul_one]
    have h7 : (w; q)_(N + 1) ≠ 0 := by
      rw [qPochhammer, prod_ne_zero_iff]; exact fun k _ ↦ hw k
    have h8 := hq (N + 1)
    field_simp
    ring

/-- **Partial fractions of `wᵐ/(w; q)_{N+1}`** for `m ≤ N`:
`Σ_{k≤N} (−1)ᵏq^{k(k+1)/2}q^{(N−k)m}/((q)_k(q)_{N−k}(1 − wqᵏ)) = (wq^N)ᵐ/(w; q)_{N+1}`. -/
theorem sum_pow_div_qPochhammer_pf (hq0 : q ≠ 0) (hq : ∀ k, (q; q)_k ≠ 0) {w : F}
    (hw : ∀ k, 1 - w * q ^ k ≠ 0) (N : ℕ) {m : ℕ} (hm : m ≤ N) :
    ∑ k ∈ range (N + 1), (-1) ^ k * q ^ (k + 1).choose 2 * q ^ ((N - k) * m) /
        ((q; q)_k * (q; q)_(N - k) * (1 - w * q ^ k)) =
      (w * q ^ N) ^ m / (w; q)_(N + 1) := by
  induction m with
  | zero =>
    simpa using sum_inv_qPochhammer_pf hq hw N
  | succ m ih =>
    have hmN : m < N := hm
    -- the vanishing sum
    have hz : ∑ k ∈ range (N + 1), (-1) ^ k * q ^ (k + 1).choose 2 * q ^ ((N - k) * (m + 1)) /
        ((q; q)_k * (q; q)_(N - k)) = 0 := by
      have h := sum_qBinomial_div hq (q ^ m)⁻¹ N
      have h0 : ((q ^ m)⁻¹; q)_N = 0 := by
        rw [qPochhammer]
        exact prod_eq_zero (mem_range.mpr hmN) (by
          rw [inv_mul_cancel₀ (pow_ne_zero m hq0), sub_self])
      rw [h0, zero_div] at h
      have h' := congrArg (fun x ↦ q ^ (N * (m + 1)) * x) h
      simp only [mul_zero, mul_sum] at h'
      refine (sum_congr rfl fun k hk ↦ ?_).trans h'
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have e : q ^ (k + 1).choose 2 * q ^ ((N - k) * (m + 1)) =
          q ^ (N * (m + 1)) * (q ^ k.choose 2 * (q ^ m)⁻¹ ^ k) := by
        have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
        rw [inv_pow, ← pow_mul, Nat.choose_succ_succ, Nat.choose_one_right]
        have e1 : q ^ (N * (m + 1)) = q ^ ((N - k) * (m + 1)) * q ^ k * q ^ (m * k) := by
          rw [← pow_add, ← pow_add]
          congr 1
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkN
          rw [Nat.add_sub_cancel_left]
          ring
        rw [e1, pow_add]
        have : q ^ (m * k) ≠ 0 := pow_ne_zero _ hq0
        field_simp
      rw [mul_assoc, e]
      ring
    have ih' := ih hmN.le
    have key : ∀ k ∈ range (N + 1),
        (-1) ^ k * q ^ (k + 1).choose 2 * q ^ ((N - k) * (m + 1)) /
          ((q; q)_k * (q; q)_(N - k) * (1 - w * q ^ k)) =
        w * q ^ N * ((-1) ^ k * q ^ (k + 1).choose 2 * q ^ ((N - k) * m) /
          ((q; q)_k * (q; q)_(N - k) * (1 - w * q ^ k))) +
        (-1) ^ k * q ^ (k + 1).choose 2 * q ^ ((N - k) * (m + 1)) /
          ((q; q)_k * (q; q)_(N - k)) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1 := hq k
      have h2 := hq (N - k)
      have h4 := hw k
      have e2 : q ^ N = q ^ (N - k) * q ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkN]
      rw [mul_add, pow_add, mul_one, e2]
      field_simp
      ring
    rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, ih', hz, add_zero, pow_succ]
    ring

/-! ### The Bailey pair with `β_n = 1/(−q; q)_n²` -/

/-- The exponent of `q` in the term `k = n + r` of the partial fractions. -/
theorem bailey_exp_upper (r s : ℕ) :
    (r + s + r + 1).choose 2 + s * (r + s) =
      (r + s + 1).choose 2 + (r + s) ^ 2 + (r + 1).choose 2 := by
  have h1 := two_mul_choose_succ_two (r + s + r)
  have h2 := two_mul_choose_succ_two (r + s)
  have h3 := two_mul_choose_succ_two r
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  zify at h1 h2 h3 ⊢
  linear_combination h1 - h2 - h3

/-- The exponent of `q` in the term `k = n − r` of the partial fractions. -/
theorem bailey_exp_lower (r s : ℕ) :
    (s + 1).choose 2 + (r + s + r) * (r + s) + r =
      (r + s + 1).choose 2 + (r + s) ^ 2 + (r + 1).choose 2 := by
  have h1 := two_mul_choose_succ_two s
  have h2 := two_mul_choose_succ_two (r + s)
  have h3 := two_mul_choose_succ_two r
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  zify at h1 h2 h3 ⊢
  linear_combination h1 - h2 - h3

/-- `∏_{l<n} q^{l+1} = q^{n(n+1)/2}`. -/
theorem prod_range_pow_succ (q : F) (n : ℕ) :
    ∏ l ∈ range n, q ^ (l + 1) = q ^ (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, ← pow_add, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right,
      add_comm]

/-- `(−q^{−n}; q)_n·q^{n(n+1)/2} = (−q; q)_n`. -/
theorem qPochhammer_neg_inv_pow (hq0 : q ≠ 0) (n : ℕ) :
    (-(q ^ n)⁻¹; q)_n * q ^ (n + 1).choose 2 = (-q; q)_n := by
  have e1 : ∏ l ∈ range n, q ^ (n - l) = q ^ (n + 1).choose 2 := by
    rw [← prod_range_pow_succ, ← prod_range_reflect]
    refine prod_congr rfl fun l hl ↦ ?_
    have := mem_range.mp hl
    congr 1; omega
  have e2 : ∏ l ∈ range n, (1 + q ^ (n - l)) = (-q; q)_n := by
    rw [qPochhammer, ← prod_range_reflect]
    refine prod_congr rfl fun l hl ↦ ?_
    have := mem_range.mp hl
    rw [show n - (n - 1 - l) = l + 1 by omega, pow_succ]
    ring
  rw [← e1, ← e2, qPochhammer, ← prod_mul_distrib]
  refine prod_congr rfl fun l hl ↦ ?_
  have hl' := (mem_range.mp hl).le
  have e : q ^ n = q ^ (n - l) * q ^ l := by rw [← pow_add, Nat.sub_add_cancel hl']
  have h1 : q ^ (n - l) ≠ 0 := pow_ne_zero _ hq0
  have h2 : q ^ l ≠ 0 := pow_ne_zero _ hq0
  rw [e]
  field_simp
  ring

/-- **A Bailey pair relative to `a = 1`** with `β_n = 1/(−q; q)_n²`, `α₀ = 1`,
`α_r = 4(−1)ʳq^{r(r+1)/2}/(1 + qʳ)` (`r ≥ 1`):
`1/(q)_n² + Σ_{r=1}^{n} 4(−1)ʳq^{r(r+1)/2}/((1 + qʳ)(q)_{n−r}(q)_{n+r}) = 1/(−q; q)_n²`. -/
theorem bailey_pair_neg_one (hq0 : q ≠ 0) (hq : ∀ k, (q; q)_k ≠ 0) (hp : ∀ k, 1 + q ^ k ≠ 0)
    (n : ℕ) :
    1 / (q; q)_n ^ 2 + ∑ r ∈ range n, 4 * (-1) ^ (r + 1) * q ^ (r + 2).choose 2 /
        ((1 + q ^ (r + 1)) * (q; q)_(n - (r + 1)) * (q; q)_(n + (r + 1))) =
      1 / (-q; q)_n ^ 2 := by
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hw : ∀ k, 1 - -(q ^ n)⁻¹ * q ^ k ≠ 0 := by
    intro k
    rcases le_total n k with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : 1 - -(q ^ n)⁻¹ * q ^ (n + j) = 1 + q ^ j := by
        rw [pow_add]; field_simp; ring
      rw [e]; exact hp j
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk : q ^ k ≠ 0 := pow_ne_zero k hq0
      have hj : q ^ j ≠ 0 := pow_ne_zero j hq0
      have e : 1 - -(q ^ (k + j))⁻¹ * q ^ k = (1 + q ^ j) / q ^ j := by
        rw [pow_add]; field_simp; ring
      rw [e]; exact div_ne_zero (hp j) hj
  have main := sum_pow_div_qPochhammer_pf hq0 hq hw (2 * n) (m := n) (by omega)
  -- the common value of the terms `k = n + r` and `k = n − r`
  obtain ⟨V, hV⟩ : ∃ V : ℕ → F, ∀ r, V r = (-1) ^ (n - r) *
      q ^ ((n + 1).choose 2 + n ^ 2 + (r + 1).choose 2) /
        ((q; q)_(n + r) * (q; q)_(n - r) * (1 + q ^ r)) := ⟨_, fun _ ↦ rfl⟩
  have hup : ∀ r ∈ range (n + 1),
      (-1) ^ (n + r) * q ^ (n + r + 1).choose 2 * q ^ ((2 * n - (n + r)) * n) /
        ((q; q)_(n + r) * (q; q)_(2 * n - (n + r)) * (1 - -(q ^ n)⁻¹ * q ^ (n + r))) = V r := by
    intro r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hr))
    have hrs : q ^ (r + s) ≠ 0 := pow_ne_zero _ hq0
    have e1 : 2 * (r + s) - (r + s + r) = s := by omega
    have e2 : 1 - -(q ^ (r + s))⁻¹ * q ^ (r + s + r) = 1 + q ^ r := by
      rw [pow_add (q) (r + s) r]; field_simp; ring
    have e3 : (-1 : F) ^ (r + s + r) = (-1) ^ s := by
      rw [show r + s + r = s + 2 * r by ring, pow_add, pow_mul]; norm_num
    rw [hV]
    simp only [e1, e2, e3, Nat.add_sub_cancel_left]
    rw [mul_assoc, ← pow_add, bailey_exp_upper]
  have hlow : ∀ j ∈ range n,
      (-1) ^ (n - 1 - j) * q ^ (n - 1 - j + 1).choose 2 * q ^ ((2 * n - (n - 1 - j)) * n) /
        ((q; q)_(n - 1 - j) * (q; q)_(2 * n - (n - 1 - j)) *
          (1 - -(q ^ n)⁻¹ * q ^ (n - 1 - j))) = V (j + 1) := by
    intro j hj
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n from mem_range.mp hj)
    have hs : q ^ s ≠ 0 := pow_ne_zero _ hq0
    have hr : q ^ (j + 1) ≠ 0 := pow_ne_zero _ hq0
    have hpr := hp (j + 1)
    have e0 : j + 1 + s - 1 - j = s := by omega
    have e1 : 2 * (j + 1 + s) - s = j + 1 + s + (j + 1) := by omega
    have e2 : 1 - -(q ^ (j + 1 + s))⁻¹ * q ^ s = (1 + q ^ (j + 1)) / q ^ (j + 1) := by
      rw [pow_add (q) (j + 1) s]; field_simp; ring
    rw [hV]
    simp only [e0, e1, e2, Nat.add_sub_cancel_left]
    rw [← bailey_exp_lower (j + 1) s, pow_add q _ (j + 1), pow_add q ((s + 1).choose 2)]
    field_simp
  rw [show 2 * n + 1 = n + (n + 1) by ring, sum_range_add, ← sum_range_reflect,
    sum_congr rfl hlow, sum_congr rfl hup, sum_range_succ'] at main
  -- the right side
  have hW0 : (-(q ^ n)⁻¹; q)_(n + (n + 1)) = (-(q ^ n)⁻¹; q)_n * (2 * (-q; q)_n) := by
    rw [qPochhammer_add' n (n + 1), show -(q ^ n)⁻¹ * q ^ n = -1 by field_simp,
      qPochhammer_succ, show (-1 : F) * q = -q by ring]
    ring
  have hW : (-(q ^ n)⁻¹; q)_(n + (n + 1)) * q ^ (n + 1).choose 2 = 2 * (-q; q)_n ^ 2 := by
    rw [hW0]
    linear_combination (2 * (-q; q)_n) * qPochhammer_neg_inv_pow hq0 n
  have hN : (-q; q)_n ≠ 0 := by
    rw [qPochhammer, prod_ne_zero_iff]
    intro l _
    have := hp (l + 1)
    rwa [show 1 - -q * q ^ l = 1 + q ^ (l + 1) by rw [pow_succ]; ring]
  have hW' : (-(q ^ n)⁻¹; q)_(n + (n + 1)) = 2 * (-q; q)_n ^ 2 / q ^ (n + 1).choose 2 := by
    rw [eq_div_iff (pow_ne_zero _ hq0), hW]
  have hR : (-(q ^ n)⁻¹ * q ^ (2 * n)) ^ n = (-1) ^ n * q ^ n ^ 2 := by
    rw [show -(q ^ n)⁻¹ * q ^ (2 * n) = -q ^ n by rw [two_mul, pow_add]; field_simp,
      neg_pow, ← pow_mul, sq]
  rw [hW', hR] at main
  -- the terms
  have h2 : (2 : F) ≠ 0 := by
    have := hp 0
    rwa [pow_zero, one_add_one_eq_two] at this
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hV0 : V 0 = (-1) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) / (2 * (q; q)_n ^ 2) := by
    rw [hV, Nat.sub_zero, add_zero, pow_zero, one_add_one_eq_two, Nat.choose_succ_self, add_zero]
    ring
  have hVs : ∀ j ∈ range n, V (j + 1) = (-1) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) / 4 *
      (4 * (-1) ^ (j + 1) * q ^ (j + 2).choose 2 /
        ((1 + q ^ (j + 1)) * (q; q)_(n - (j + 1)) * (q; q)_(n + (j + 1)))) := by
    intro j hj
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n from mem_range.mp hj)
    have e3 : (-1 : F) ^ (j + 1 + s) * (-1) ^ (j + 1) = (-1) ^ s := by
      rw [← pow_add, show j + 1 + s + (j + 1) = s + 2 * (j + 1) by ring, pow_add, pow_mul]
      norm_num
    have h1 := hq (j + 1 + s + (j + 1))
    have h2 := hq s
    have h3 := hp (j + 1)
    rw [hV]
    simp only [Nat.add_sub_cancel_left]
    rw [← e3, pow_add q _ ((j + 1 + 1).choose 2)]
    field_simp
  rw [sum_congr rfl hVs, hV0, ← mul_sum] at main
  have hK : (-1 : F) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
  have hqq := hq n
  refine mul_left_cancel₀ hK ?_
  rw [pow_add] at main hK ⊢
  have hc : q ^ (n + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
  linear_combination (norm := (field_simp; ring)) 2 * main

/-! ### The Bailey pair with `β_n = 1/(q; q²)_{n+1}²` -/

/-- The exponent of `q²` in the term `k = n + 1 + r` of the partial fractions. -/
theorem bailey_odd_exp_upper (r s : ℕ) :
    (r + s + 1 + r + 1).choose 2 + s * (r + s + 1) =
      (r + s + 2).choose 2 + (r + s) * (r + s + 1) + (r + 1).choose 2 := by
  have h1 := two_mul_choose_succ_two (r + s + 1 + r)
  have h2 := two_mul_choose_succ_two (r + s + 1)
  have h3 := two_mul_choose_succ_two r
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  zify at h1 h2 h3 ⊢
  linear_combination h1 - h2 - h3

/-- The exponent of `q²` in the term `k = n − r` of the partial fractions. -/
theorem bailey_odd_exp_lower (r s : ℕ) :
    (s + 1).choose 2 + (r + s + r + 1) * (r + s + 1) =
      (r + s + 2).choose 2 + (r + s) * (r + s + 1) + (r + 1).choose 2 := by
  have h1 := two_mul_choose_succ_two s
  have h2 := two_mul_choose_succ_two (r + s + 1)
  have h3 := two_mul_choose_succ_two r
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  zify at h1 h2 h3 ⊢
  linear_combination h1 - h2 - h3

/-- `∏_{l<N} q^{2l+1} = q^{N²}`. -/
theorem prod_range_pow_odd (q : F) (N : ℕ) : ∏ l ∈ range N, q ^ (2 * l + 1) = q ^ N ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [prod_range_succ, ih, ← pow_add]; congr 1; ring

/-- `(q·q^{−2N}; q²)_N·q^{N²} = (−1)^N·(q; q²)_N`. -/
theorem qPochhammer_inv_sq_pow (hq0 : q ≠ 0) (N : ℕ) :
    (q * ((q ^ 2) ^ N)⁻¹; q ^ 2)_N * q ^ N ^ 2 = (-1) ^ N * (q; q ^ 2)_N := by
  have e1 : ∏ l ∈ range N, q ^ (2 * (N - 1 - l) + 1) = q ^ N ^ 2 := by
    rw [← prod_range_pow_odd, prod_range_reflect (fun l ↦ q ^ (2 * l + 1))]
  have e2 : ∏ l ∈ range N, (-(1 - q * (q ^ 2) ^ (N - 1 - l))) = (-1) ^ N * (q; q ^ 2)_N := by
    rw [prod_neg, card_range, qPochhammer,
      prod_range_reflect (fun l ↦ 1 - q * (q ^ 2) ^ l)]
  rw [← e1, ← e2, qPochhammer, ← prod_mul_distrib]
  refine prod_congr rfl fun l hl ↦ ?_
  have hl' := mem_range.mp hl
  have e : (q ^ 2) ^ N = (q ^ 2) ^ (N - 1 - l) * q ^ 2 * (q ^ 2) ^ l := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have h1 : (q ^ 2) ^ (N - 1 - l) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hq0)
  have h2 : (q ^ 2) ^ l ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hq0)
  rw [e, pow_succ q (2 * (N - 1 - l)), pow_mul q 2 (N - 1 - l)]
  field_simp
  ring

/-- **A Bailey pair relative to `a = q²`** (base `q²`) with `β_n = 1/(q; q²)_{n+1}²` (up to the
factor `(1 − q)²`; the case `a = q²`, `b = c = q` of the pair that belongs to the `₆φ₅` sum):
`Σ_{r≤n} (−1)ʳq^{r(r+1)}(1 + q^{2r+1})/((1 − q^{2r+1})(q²; q²)_{n−r}(q²; q²)_{n+r+1})
= 1/(q; q²)_{n+1}²`. -/
theorem bailey_pair_odd (hq0 : q ≠ 0) (hq : ∀ k, (q ^ 2; q ^ 2)_k ≠ 0)
    (ho : ∀ k : ℕ, 1 - q ^ (2 * k + 1) ≠ 0) (n : ℕ) :
    ∑ r ∈ range (n + 1), (-1) ^ r * (q ^ 2) ^ (r + 1).choose 2 * (1 + q ^ (2 * r + 1)) /
        ((1 - q ^ (2 * r + 1)) * (q ^ 2; q ^ 2)_(n - r) * (q ^ 2; q ^ 2)_(n + r + 1)) =
      1 / (q; q ^ 2)_(n + 1) ^ 2 := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hw : ∀ k, 1 - q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ k ≠ 0 := by
    intro k
    rcases le_or_gt (n + 1) k with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hn : (q ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ hQ0
      have e : 1 - q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (n + 1 + j) = 1 - q ^ (2 * j + 1) := by
        rw [pow_add (q ^ 2) (n + 1) j, pow_succ q (2 * j), pow_mul q 2 j]; field_simp
      rw [e]; exact ho j
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h
      have hk : (q ^ 2) ^ k ≠ 0 := pow_ne_zero _ hQ0
      have hj' : (q ^ 2) ^ (j + 1) ≠ 0 := pow_ne_zero _ hQ0
      have e : 1 - q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ k =
          -(q * (1 - q ^ (2 * j + 1))) / (q ^ 2) ^ (j + 1) := by
        rw [show n + 1 = k + (j + 1) by omega, pow_add (q ^ 2) k (j + 1), pow_succ q (2 * j),
          pow_mul, pow_succ (q ^ 2) j]
        field_simp
        ring
      rw [e]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hq0 (ho j))) hj'
  have main := sum_pow_div_qPochhammer_pf hQ0 hq hw (2 * n + 1) (m := n + 1) (by omega)
  obtain ⟨V, hV⟩ : ∃ V : ℕ → F, ∀ r, V r = (-1) ^ (n + 1 + r) *
      (q ^ 2) ^ ((n + 2).choose 2 + n * (n + 1) + (r + 1).choose 2) /
        ((q ^ 2; q ^ 2)_(n + r + 1) * (q ^ 2; q ^ 2)_(n - r) * (1 - q ^ (2 * r + 1))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hup : ∀ r ∈ range (n + 1),
      (-1) ^ (n + 1 + r) * (q ^ 2) ^ (n + 1 + r + 1).choose 2 *
          (q ^ 2) ^ ((2 * n + 1 - (n + 1 + r)) * (n + 1)) /
        ((q ^ 2; q ^ 2)_(n + 1 + r) * (q ^ 2; q ^ 2)_(2 * n + 1 - (n + 1 + r)) *
          (1 - q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (n + 1 + r))) = V r := by
    intro r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hr))
    have hn : (q ^ 2) ^ (r + s + 1) ≠ 0 := pow_ne_zero _ hQ0
    have e1 : 2 * (r + s) + 1 - (r + s + 1 + r) = s := by omega
    have e2 : 1 - q * ((q ^ 2) ^ (r + s + 1))⁻¹ * (q ^ 2) ^ (r + s + 1 + r) =
        1 - q ^ (2 * r + 1) := by
      rw [pow_add (q ^ 2) (r + s + 1) r, pow_succ q (2 * r), pow_mul q 2 r]; field_simp
    rw [hV]
    simp only [e1, e2, Nat.add_sub_cancel_left]
    rw [mul_assoc, ← pow_add, bailey_odd_exp_upper, show r + s + r + 1 = r + s + 1 + r by ring]
  have hlow : ∀ j ∈ range (n + 1),
      (-1) ^ (n + 1 - 1 - j) * (q ^ 2) ^ (n + 1 - 1 - j + 1).choose 2 *
          (q ^ 2) ^ ((2 * n + 1 - (n + 1 - 1 - j)) * (n + 1)) /
        ((q ^ 2; q ^ 2)_(n + 1 - 1 - j) * (q ^ 2; q ^ 2)_(2 * n + 1 - (n + 1 - 1 - j)) *
          (1 - q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (n + 1 - 1 - j))) =
        q ^ (2 * j + 1) * V j := by
    intro j hj
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))
    have hs : (q ^ 2) ^ s ≠ 0 := pow_ne_zero _ hQ0
    have hj1 : (q ^ 2) ^ (j + 1) ≠ 0 := pow_ne_zero _ hQ0
    have hoj := ho j
    have e0 : j + s + 1 - 1 - j = s := by omega
    have e1 : 2 * (j + s) + 1 - s = j + s + j + 1 := by omega
    have e2 : 1 - q * ((q ^ 2) ^ (j + s + 1))⁻¹ * (q ^ 2) ^ s =
        -(q * (1 - q ^ (2 * j + 1))) / (q ^ 2) ^ (j + 1) := by
      rw [show j + s + 1 = s + (j + 1) by ring, pow_add (q ^ 2) s (j + 1), pow_succ q (2 * j),
        pow_mul, pow_succ (q ^ 2) j]
      field_simp
      ring
    have e3 : (-1 : F) ^ (j + s + 1 + j) = -(-1) ^ s := by
      rw [show j + s + 1 + j = s + 1 + 2 * j by ring, pow_add, pow_mul, pow_succ]; norm_num
    rw [hV]
    simp only [e0, e1, e2, e3, Nat.add_sub_cancel_left]
    rw [← bailey_odd_exp_lower j s, pow_add (q ^ 2) ((s + 1).choose 2), pow_succ q (2 * j),
      pow_mul q 2 j, pow_succ (q ^ 2) j]
    field_simp
  rw [show 2 * n + 1 + 1 = n + 1 + (n + 1) by ring, sum_range_add, ← sum_range_reflect,
    sum_congr rfl hlow, sum_congr rfl hup, ← sum_add_distrib] at main
  -- the right side
  have hn : (q ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ hQ0
  have hW0 : (q * ((q ^ 2) ^ (n + 1))⁻¹; q ^ 2)_(n + 1 + (n + 1)) =
      (q * ((q ^ 2) ^ (n + 1))⁻¹; q ^ 2)_(n + 1) * (q; q ^ 2)_(n + 1) := by
    rw [qPochhammer_add' (n + 1) (n + 1),
      show q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (n + 1) = q by field_simp]
  have hW1 := qPochhammer_inv_sq_pow hq0 (n + 1)
  have hO : (q; q ^ 2)_(n + 1) ≠ 0 := by
    rw [qPochhammer, prod_ne_zero_iff]
    intro l _
    have := ho l
    rwa [show 1 - q * (q ^ 2) ^ l = 1 - q ^ (2 * l + 1) by
      rw [pow_succ q (2 * l), pow_mul q 2 l]; ring]
  have hqn : q ^ (n + 1) ^ 2 ≠ 0 := pow_ne_zero _ hq0
  have hW : (q * ((q ^ 2) ^ (n + 1))⁻¹; q ^ 2)_(n + 1 + (n + 1)) =
      (-1) ^ (n + 1) * (q; q ^ 2)_(n + 1) ^ 2 / q ^ (n + 1) ^ 2 := by
    rw [hW0, eq_div_iff hqn]
    linear_combination (q; q ^ 2)_(n + 1) * hW1
  have hR : (q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (2 * n + 1)) ^ (n + 1) * q ^ (n + 1) ^ 2 =
      (q ^ 2) ^ ((n + 2).choose 2 + n * (n + 1)) := by
    have e : q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
      rw [show 2 * n + 1 = n + (n + 1) by ring, pow_add (q ^ 2) n (n + 1)]; field_simp
    rw [e, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    nlinarith [two_mul_choose_succ_two (n + 1)]
  rw [hW] at main
  have hK : (-1 : F) ^ (n + 1) * (q ^ 2) ^ ((n + 2).choose 2 + n * (n + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hQ0)
  have hs1 : ((-1 : F) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have hVs : ∀ r ∈ range (n + 1), q ^ (2 * r + 1) * V r + V r =
      (-1) ^ (n + 1) * (q ^ 2) ^ ((n + 2).choose 2 + n * (n + 1)) *
        ((-1) ^ r * (q ^ 2) ^ (r + 1).choose 2 * (1 + q ^ (2 * r + 1)) /
          ((1 - q ^ (2 * r + 1)) * (q ^ 2; q ^ 2)_(n - r) * (q ^ 2; q ^ 2)_(n + r + 1))) := by
    intro r _
    have h1 := hq (n + r + 1)
    have h2 := hq (n - r)
    have h3 := ho r
    rw [hV, pow_add (-1 : F) (n + 1) r, pow_add (q ^ 2) _ ((r + 1).choose 2)]
    field_simp
    ring
  rw [sum_congr rfl hVs, ← mul_sum] at main
  refine mul_left_cancel₀ hK ?_
  rw [main, ← hR]
  generalize (q * ((q ^ 2) ^ (n + 1))⁻¹ * (q ^ 2) ^ (2 * n + 1)) ^ (n + 1) = T
  generalize (-1 : F) ^ (n + 1) = s at hs1 ⊢
  generalize q ^ (n + 1) ^ 2 = Y at hqn
  generalize (q; q ^ 2)_(n + 1) = O at hO
  have hs : s ≠ 0 := fun h ↦ by rw [h, zero_mul] at hs1; exact zero_ne_one hs1
  linear_combination (norm := (field_simp; ring)) (-(T * Y / (s * O ^ 2))) * hs1

end QSeries.Identities
