module

public import MockTheta.N57BP160
import Mathlib.Tactic

/-!
# v167 Lemma P161: the terms of `f₀` at `q = −1`

At `q = −e^{−t}`, `0 < t ≤ 1`, with `a_n = |T_n(0)|`, `x_n = e^{−nt}`: the sign identity
`T_n(e) = (−1)^{n(1+e/2)}a_n x_n^{e/2}`; the two-sided bound
`(t/2e)^{1/2}e^{h(nt)/t} ≤ a_n ≤ (4/t)e^{h(nt)/t}`; the ratio `a_{2p+1}/a_{2p} = e^t R(x_{2p+1})`;
`h″ ≤ −2` and `h(u) ≤ π²/60 − (u − u*)²`; and the tail bound away from `u* = (log φ)/2`.
The analytic work is in `MockTheta.N57BP160`.
-/

@[expose] public section

open Real Set Filter Topology Finset

noncomputable section

namespace MockTheta.N57

open MockTheta.V189

/-- `R(y) = y²/(1 − y)`. -/
def n57b_R (y : ℝ) : ℝ := y ^ 2 / (1 - y)

/-- `h″(u) = −2 − e^{−2u}/(1 − e^{−2u})`. -/
def n57b_h2 (u : ℝ) : ℝ := -2 - exp (-2 * u) / (1 - exp (-2 * u))

/-! ### (a) -/

lemma n57b_T_zero {t : ℝ} (ht : 0 < t) (n : ℕ) : n57b_T t 0 n = (-1) ^ n * n57b_a t n := by
  rw [n57b_T_eq ht]; simp

lemma n57b_T_one {t : ℝ} (ht : 0 < t) (n : ℕ) : n57b_T t 1 n = n57b_a t n * n57b_x t n := by
  rw [n57b_T_eq ht, show (n : ℤ) * (1 + 1) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    pow_mul]; simp

lemma n57b_a_le_geom {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    n57b_a t n ≤ 4 / t * exp (π ^ 2 / (24 * t)) * exp (-t) ^ n := by
  refine (n57b_a_upper ht ht1 n).trans ?_
  rw [mul_assoc]
  gcongr
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.2
  have h := n57b_h_le_sq (n * t)
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  rw [div_le_iff₀ ht]
  have : π ^ 2 / (24 * t) * t = π ^ 2 / 24 := by field_simp
  have hm : (n : ℝ) * t ^ 2 ≤ (n : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg t)
  have e : (n * t) ^ 2 = (n : ℝ) ^ 2 * t ^ 2 := by ring
  have e2 : (π ^ 2 / (24 * t) + n * -t) * t = π ^ 2 / (24 * t) * t - n * t ^ 2 := by ring
  rw [e2]; linarith

lemma n57b_summable_a {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : Summable (n57b_a t) := by
  refine Summable.of_nonneg_of_le (fun n ↦ (n57b_a_pos ht n).le) (n57b_a_le_geom ht ht1) ?_
  exact (summable_geometric_of_lt_one (exp_pos _).le (n57b_exp_neg_lt_one ht)).mul_left _

lemma n57b_summable_T {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {k : ℤ} (hk : 0 ≤ k) :
    Summable (n57b_T t k) :=
  Summable.of_norm_bounded (n57b_summable_a ht ht1) fun n ↦ by
    rw [Real.norm_eq_abs]; exact n57b_abs_T_le ht hk n

/-! ### (c) -/

lemma n57b_ratio {t : ℝ} (ht : 0 < t) (p : ℕ) :
    n57b_a t (2 * p + 1) / n57b_a t (2 * p) = exp t * n57b_R (n57b_x t (2 * p + 1)) := by
  have hP := n57b_poch_pos ht (2 * p)
  have hfac : n57b_poch t (2 * p + 1) =
      n57b_poch t (2 * p) * (1 - exp (-((2 * p + 1 : ℕ) * t))) := by
    rw [← n57b_one_add_q_odd]; exact prod_range_succ _ _
  have hx : exp (-((2 * p + 1 : ℕ) * t)) < 1 :=
    n57b_exp_neg_lt_one (by positivity)
  have h1 : 0 < 1 - exp (-((2 * p + 1 : ℕ) * t)) := by linarith
  have e1 : exp (-(((2 * p + 1 : ℕ) : ℝ) ^ 2 * t)) =
      exp (-(((2 * p : ℕ) : ℝ) ^ 2 * t)) * exp (-((4 * p + 1) * t)) := by
    rw [← exp_add]; push_cast; ring_nf
  have e2 : exp t * exp (-((2 * p + 1 : ℕ) * t)) ^ 2 = exp (-((4 * p + 1) * t)) := by
    rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
  have hA := exp_pos (-(((2 * p : ℕ) : ℝ) ^ 2 * t))
  rw [n57b_a_eq ht, n57b_a_eq ht, hfac, n57b_R, n57b_x, e1, ← mul_div_assoc, e2]
  field_simp

/-! ### (d) -/

lemma n57b_hasDerivAt_h1 {u : ℝ} (hu : 0 < u) : HasDerivAt n57b_h1 (n57b_h2 u) u := by
  have hy : exp (-2 * u) < 1 := by
    have := n57b_exp_neg_lt_one (by linarith : 0 < 2 * u); rwa [← neg_mul] at this
  have h1 : HasDerivAt (fun u : ℝ ↦ exp (-2 * u)) (exp (-2 * u) * (-2)) u := by
    simpa using ((hasDerivAt_id u).const_mul (-2)).exp
  have h2 := ((h1.const_sub 1).log (by linarith)).div_const 2
  have h3 := ((hasDerivAt_id u).const_mul (-2)).sub h2
  refine h3.congr_deriv ?_
  rw [n57b_h2]; field_simp

lemma n57b_h2_le {u : ℝ} (hu : 0 < u) : n57b_h2 u ≤ -2 := by
  have hy : exp (-2 * u) < 1 := by
    have := n57b_exp_neg_lt_one (by linarith : 0 < 2 * u); rwa [← neg_mul] at this
  have : 0 ≤ exp (-2 * u) / (1 - exp (-2 * u)) := div_nonneg (exp_pos _).le (by linarith)
  rw [n57b_h2]; linarith

/-! ### (e) -/

lemma n57b_geom_right {t a c : ℝ} (ht : 0 < t) (ha : 0 < a) (S : Finset ℕ)
    (hS : ∀ n ∈ S, c < n * t) :
    ∑ n ∈ S, exp (-a * (n * t - c) / t) ≤ (1 - exp (-a))⁻¹ := by
  set n0 := ⌈c / t⌉₊
  have hr0 : 0 ≤ exp (-a) := (exp_pos _).le
  have hr1 : exp (-a) < 1 := n57b_exp_neg_lt_one ha
  have hn0 : c ≤ n0 * t := by
    have := Nat.le_ceil (c / t); rwa [div_le_iff₀ ht] at this
  have hge : ∀ n ∈ S, n0 ≤ n := fun n hn ↦ by
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ ht]; exact (hS n hn).le
  calc ∑ n ∈ S, exp (-a * (n * t - c) / t) ≤ ∑ n ∈ S, exp (-a) ^ (n - n0) := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [← exp_nat_mul]
        apply exp_le_exp.2
        rw [Nat.cast_sub (hge n hn), div_le_iff₀ ht]
        nlinarith
    _ = ∑ k ∈ S.image (· - n0), exp (-a) ^ k := by
        rw [sum_image]
        intro x hx y hy hxy
        have := hge x hx; have := hge y hy
        simp only at hxy; omega
    _ ≤ ∑' k : ℕ, exp (-a) ^ k :=
        (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ ↦ pow_nonneg hr0 k
    _ = (1 - exp (-a))⁻¹ := tsum_geometric_of_lt_one hr0 hr1

lemma n57b_geom_left {t a c : ℝ} (ht : 0 < t) (ha : 0 < a) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n * t < c) :
    ∑ n ∈ S, exp (-a * (c - n * t) / t) ≤ (1 - exp (-a))⁻¹ := by
  set n1 := ⌊c / t⌋₊
  have hr0 : 0 ≤ exp (-a) := (exp_pos _).le
  have hr1 : exp (-a) < 1 := n57b_exp_neg_lt_one ha
  have hle : ∀ n ∈ S, n ≤ n1 := fun n hn ↦ by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ ht]; exact (hS n hn).le
  have hn1 : ∀ n ∈ S, n1 * t ≤ c := fun n hn ↦ by
    have h0 : 0 ≤ c / t := div_nonneg (by linarith [hS n hn, n57b_cast_mul_nonneg ht n]) ht.le
    have := Nat.floor_le h0; rwa [le_div_iff₀ ht] at this
  calc ∑ n ∈ S, exp (-a * (c - n * t) / t) ≤ ∑ n ∈ S, exp (-a) ^ (n1 - n) := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [← exp_nat_mul]
        apply exp_le_exp.2
        have := hn1 n hn
        rw [Nat.cast_sub (hle n hn), div_le_iff₀ ht]
        nlinarith
    _ = ∑ k ∈ S.image (n1 - ·), exp (-a) ^ k := by
        rw [sum_image]
        intro x hx y hy hxy
        have := hle x hx; have := hle y hy
        simp only at hxy; omega
    _ ≤ ∑' k : ℕ, exp (-a) ^ k :=
        (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun k _ ↦ pow_nonneg hr0 k
    _ = (1 - exp (-a))⁻¹ := tsum_geometric_of_lt_one hr0 hr1

lemma n57b_a_le_gauss {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    n57b_a t n ≤ 4 / t * exp ((π ^ 2 / 60 - (n * t - n57b_us) ^ 2) / t) := by
  refine (n57b_a_upper ht ht1 n).trans ?_
  gcongr
  exact n57b_h_le_quad (n57b_cast_mul_nonneg ht n)

lemma n57b_gauss_split {t : ℝ} (ε x : ℝ) (ht : 0 < t) :
    exp ((π ^ 2 / 60 - x ^ 2) / t) ≤
      exp ((π ^ 2 / 60 - ε ^ 2) / t) * exp (-(2 * ε) * (x - ε) / t) := by
  rw [← exp_add]
  apply exp_le_exp.2
  rw [← add_div, div_le_div_iff_of_pos_right ht]
  nlinarith [sq_nonneg (x - ε)]

lemma n57b_tail {t ε : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (S : Finset ℕ) (hS : ∀ n ∈ S, ε < |n * t - n57b_us|) :
    ∑ n ∈ S, n57b_a t n ≤ 8 / (ε * t) * exp ((π ^ 2 / 60 - ε ^ 2) / t) := by
  set E := exp ((π ^ 2 / 60 - ε ^ 2) / t)
  set K := 4 / t * E
  have hK : 0 ≤ K := by positivity
  set w : ℕ → ℝ := fun n ↦ if n57b_us < n * t
    then exp (-(2 * ε) * (n * t - (n57b_us + ε)) / t)
    else exp (-(2 * ε) * ((n57b_us - ε) - n * t) / t)
  have hterm : ∀ n ∈ S, n57b_a t n ≤ K * w n := by
    intro n hn
    have h1 := n57b_a_le_gauss ht ht1 n
    have hx := hS n hn
    have e : (n * t - n57b_us) ^ 2 = |n * t - n57b_us| ^ 2 := (sq_abs _).symm
    rw [e] at h1
    have h2 := n57b_gauss_split ε |n * t - n57b_us| ht
    have h3 : n57b_a t n ≤ K * exp (-(2 * ε) * (|n * t - n57b_us| - ε) / t) := by
      refine h1.trans ?_
      simp only [K, mul_assoc]
      gcongr
    refine h3.trans (le_of_eq ?_)
    simp only [w]
    split_ifs with h
    · rw [abs_of_pos (by linarith)]; ring_nf
    · rw [abs_of_nonpos (by linarith)]; ring_nf
  have hr : 0 < 2 * ε := by linarith
  have hsplit := sum_filter_add_sum_filter_not S (fun n : ℕ ↦ n57b_us < n * t) w
  have hR : ∑ n ∈ S.filter (fun n : ℕ ↦ n57b_us < n * t), w n ≤ (1 - exp (-(2 * ε)))⁻¹ := by
    refine le_trans (le_of_eq (sum_congr rfl fun n hn ↦ ?_))
      (n57b_geom_right (c := n57b_us + ε) ht hr _ fun n hn ↦ ?_)
    · simp only [w, (mem_filter.1 hn).2, ite_true]
    · obtain ⟨hn, h⟩ := mem_filter.1 hn
      have := hS n hn
      rw [abs_of_pos (by linarith)] at this; linarith
  have hL : ∑ n ∈ S.filter (fun n : ℕ ↦ ¬ n57b_us < n * t), w n ≤ (1 - exp (-(2 * ε)))⁻¹ := by
    refine le_trans (le_of_eq (sum_congr rfl fun n hn ↦ ?_))
      (n57b_geom_left (c := n57b_us - ε) ht hr _ fun n hn ↦ ?_)
    · simp only [w, (mem_filter.1 hn).2, ite_false]
    · obtain ⟨hn, h⟩ := mem_filter.1 hn
      have := hS n hn
      rw [abs_of_nonpos (by linarith)] at this; linarith
  have hgeo : (1 - exp (-(2 * ε)))⁻¹ ≤ 1 / ε := by
    have := n57b_one_sub_exp_neg_ge hr (by linarith)
    rw [← one_div]; exact one_div_le_one_div_of_le hε (by linarith)
  calc ∑ n ∈ S, n57b_a t n ≤ ∑ n ∈ S, K * w n := sum_le_sum hterm
    _ = K * (∑ n ∈ S, w n) := by rw [mul_sum]
    _ ≤ K * (2 / ε) := by
        gcongr
        rw [← hsplit]
        have : (2 : ℝ) / ε = 1 / ε + 1 / ε := by ring
        linarith
    _ = 8 / (ε * t) * E := by simp only [K]; field_simp; ring

/-! ### Lemma P161 -/

/-- **Lemma P161** of v167.

[formalises: v167 Lemma P161]

Scope: `q = −e^{−t}`, `0 < t ≤ 1`; `e = 2k` with `k : ℤ` in (a) (`x_n^{e/2}` is the integer power
`x_n ^ k`); `T_n(e) = n57b_T t k n`, `a_n = n57b_a t n`, `x_n = n57b_x t n`, `h = n57b_h`,
`u* = n57b_us`, `R = n57b_R`. (a) also gives `f₀ = Σ (−1)ⁿa_n` and `f₁ = Σ a_n x_n > 0` as `tsum`
identities, with summability of `T_n(0)`, `T_n(2)`. (b) holds for all `n ≥ 0` (including
`n = 0`, where `h(0) = 0`). (d): `h′ = n57b_h1`, `h″ = n57b_h2 ≤ −2` on `u > 0`, `h′(u*) = 0`,
`h(u*) = π²/60`, and `h(u) ≤ π²/60 − (u − u*)²` for all `u ≥ 0` (including `u = 0`). (e) for
`0 < ε ≤ ½`, as a bound for every finite set of `n` with `|nt − u*| > ε` and for the `tsum` of
these terms. -/
theorem n57b_lemmaP161 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    -- (a)
    ((∀ (k : ℤ) (n : ℕ), n57b_T t k n = (-1) ^ ((n : ℤ) * (1 + k)) * n57b_a t n * n57b_x t n ^ k) ∧
      Summable (n57b_T t 0) ∧ Summable (n57b_T t 1) ∧
      ∑' n, n57b_T t 0 n = ∑' n, (-1) ^ n * n57b_a t n ∧
      ∑' n, n57b_T t 1 n = ∑' n, n57b_a t n * n57b_x t n ∧ 0 < ∑' n, n57b_T t 1 n) ∧
    -- (b)
    (∀ n : ℕ, √(t / (2 * exp 1)) * exp (n57b_h (n * t) / t) ≤ n57b_a t n ∧
      n57b_a t n ≤ 4 / t * exp (n57b_h (n * t) / t)) ∧
    -- (c)
    (∀ p : ℕ, n57b_a t (2 * p + 1) / n57b_a t (2 * p) = exp t * n57b_R (n57b_x t (2 * p + 1))) ∧
    -- (d)
    ((∀ u : ℝ, 0 < u → HasDerivAt n57b_h (n57b_h1 u) u ∧ HasDerivAt n57b_h1 (n57b_h2 u) u ∧
        n57b_h2 u ≤ -2) ∧
      n57b_h1 n57b_us = 0 ∧ n57b_h n57b_us = π ^ 2 / 60 ∧
      ∀ u : ℝ, 0 ≤ u → n57b_h u ≤ π ^ 2 / 60 - (u - n57b_us) ^ 2) ∧
    -- (e)
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (∀ S : Finset ℕ, (∀ n ∈ S, ε < |n * t - n57b_us|) →
        ∑ n ∈ S, n57b_a t n ≤ 8 / (ε * t) * exp ((π ^ 2 / 60 - ε ^ 2) / t)) ∧
      ∑' n : ℕ, (if ε < |n * t - n57b_us| then n57b_a t n else 0) ≤
        8 / (ε * t) * exp ((π ^ 2 / 60 - ε ^ 2) / t)) := by
  refine ⟨⟨fun k n ↦ n57b_T_eq ht k n, n57b_summable_T ht ht1 le_rfl,
    n57b_summable_T ht ht1 zero_le_one, tsum_congr fun n ↦ n57b_T_zero ht n,
    tsum_congr fun n ↦ n57b_T_one ht n, ?_⟩,
    fun n ↦ ⟨n57b_a_lower ht ht1 n, n57b_a_upper ht ht1 n⟩, n57b_ratio ht,
    ⟨fun u hu ↦ ⟨n57b_hasDerivAt_h hu, n57b_hasDerivAt_h1 hu, n57b_h2_le hu⟩, n57b_h1_us,
      n57b_h_us, fun u hu ↦ n57b_h_le_quad hu⟩, fun ε hε hε1 ↦ ⟨n57b_tail ht ht1 hε hε1, ?_⟩⟩
  · refine (n57b_summable_T ht ht1 zero_le_one).tsum_pos (fun n ↦ ?_) 0 ?_
    · rw [n57b_T_one ht]; exact mul_nonneg (n57b_a_pos ht n).le (exp_pos _).le
    · rw [n57b_T_one ht]; exact mul_pos (n57b_a_pos ht 0) (exp_pos _)
  · refine tsum_le_of_sum_le' (by positivity) fun s ↦ ?_
    rw [← sum_filter]
    exact n57b_tail ht ht1 hε hε1 _ fun n hn ↦ (mem_filter.1 hn).2

end MockTheta.N57
