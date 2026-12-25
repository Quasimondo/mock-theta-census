module

public import QSeries.Analytic.EulerSwap
public import QSeries.Identities.RogersSzegoEval
import Mathlib.Tactic

/-!
# Six series of Rogers for the Rogers–Ramanujan functions

For `‖q‖ < 1` in a complete normed field, with `G(q) = Σ_n q^{n²}/(q; q)_n` and
`H(q) = Σ_n q^{n²+n}/(q; q)_n`:

* `rogers_sum_pow_four_G`, `rogers_sum_pow_four_H`:
  `(−q²; q²)_∞ Σ_n q^{n²}/(q⁴; q⁴)_n = G(q)`, `(−q²; q²)_∞ Σ_n q^{n²+2n}/(q⁴; q⁴)_n = H(q)`;
* `rogers_sum_even_G4`, `rogers_sum_odd_H4`:
  `(q; q²)_∞ Σ_m q^{m²}/(q; q)_{2m} = G(q⁴)`, `(q; q²)_∞ Σ_m q^{m²+2m}/(q; q)_{2m+1} = H(q⁴)`;
* `rogers_sum_even_Gneg`, `rogers_sum_odd_Hneg`:
  `(q; q²)_∞ Σ_m q^{m²+m}/(q; q)_{2m} = G(−q)`, `(q; q²)_∞ Σ_m q^{m²+m}/(q; q)_{2m+1} = H(−q)`.

All six come from one rearrangement (`hasSum_euler_antidiagonal`): Euler's expansion of
`(c; Q)_∞/(c; Q)_n = (cQⁿ; Q)_∞` turns `(c; Q)_∞ Σ_n a_n/((Q; Q)_n (c; Q)_n)` into
`Σ_N (Q; Q)_N⁻¹ Σ_{j ≤ N} [N; j]_Q a_{N−j} (−c)^j Q^{j(j−1)/2 + (N−j)j}`, and the inner sum is a
Rogers–Szegő polynomial at `−1` (Gauss) or at `±Q^{1/2}`
(`QSeries.Identities.rogersSzego_neg_one`, `rogersSzego_sq`).

The identities go back to Rogers and are in Slater's list (L. J. Slater, *Further identities of
the Rogers–Ramanujan type*, Proc. London Math. Soc. 54 (1952)); attribution quoted from memory,
the numbers in the list were not looked up. The proofs here are self-contained.
-/

@[expose] public section

namespace QSeries.Modular

open Filter Topology Finset QSeries.Identities QSeries.Analytic
open scoped QTheory

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
lemma qPochhammer_ne_zero_of_norm_lt {a q : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) :
    (a; q)_n ≠ 0 := by
  rw [qPochhammer, Finset.prod_ne_zero_iff]
  intro i _ h
  have h1 : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq)).trans_lt ha
  rw [sub_eq_zero] at h
  rw [← h, norm_one] at h1
  exact lt_irrefl _ h1

omit [CompleteSpace 𝕜] in
lemma summable_norm_pow_of_le {q : 𝕜} (hq : ‖q‖ < 1) {e : ℕ → ℕ} (he : ∀ n, n ≤ e n) :
    Summable fun n ↦ ‖q ^ e n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (he n))
    (summable_geometric_of_lt_one (norm_nonneg q) hq)

lemma two_mul_choose_two_add (j : ℕ) : 2 * j.choose 2 + j = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [choose_two_succ']; linarith

/-- **Euler's expansion along antidiagonals**: for `‖Q‖ < 1`, `(c; Q)_n ≠ 0` and `Σ ‖a_n‖ < ∞`,
`(c; Q)_∞ Σ_n a_n/((Q; Q)_n (c; Q)_n) = Σ_N (Q; Q)_N⁻¹ Σ_{j ≤ N} [N; j]_Q b_{N,j}` with
`b_{j+k,j} = a_k (−c)^j Q^{j(j−1)/2 + kj}`. -/
theorem hasSum_euler_antidiagonal {Q c : 𝕜} (hQ : ‖Q‖ < 1) (hc : ∀ n, (c; Q)_n ≠ 0)
    {a : ℕ → 𝕜} (ha : Summable fun n ↦ ‖a n‖) {b : ℕ → ℕ → 𝕜}
    (hb : ∀ j k, a k * (-c) ^ j * Q ^ (j.choose 2 + k * j) = b (j + k) j) :
    HasSum (fun N : ℕ ↦ (∑ j ∈ range (N + 1), qChoose Q N j * b N j) / (Q; Q)_N)
      ((c; Q)_∞ * ∑' n, a n / ((Q; Q)_n * (c; Q)_n)) := by
  let T : ℕ × ℕ → 𝕜 := fun z ↦ a z.2 / (Q; Q)_z.2 * (eulerCoeff Q z.1 * (c * Q ^ z.2) ^ z.1)
  have hδ := qPochhammerInf_norm_pos hQ
  have hs : Summable fun z : ℕ × ℕ ↦ ‖T z‖ := by
    have h1 : Summable fun n : ℕ ↦ ‖a n‖ / qPochhammerInf ‖Q‖ ‖Q‖ := ha.div_const _
    have h2 : Summable fun k : ℕ ↦ ‖Q‖ ^ k.choose 2 * ‖c‖ ^ k / qPochhammerInf ‖Q‖ ‖Q‖ :=
      (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg Q) hQ ‖c‖).div_const _
    refine (h2.mul_of_nonneg h1 (fun _ ↦ div_nonneg (by positivity) hδ.le)
      fun _ ↦ div_nonneg (by positivity) hδ.le).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun z ↦ ?_
    change ‖a z.2 / (Q; Q)_z.2 * (eulerCoeff Q z.1 * (c * Q ^ z.2) ^ z.1)‖ ≤ _
    rw [norm_mul, mul_comm]
    refine mul_le_mul (norm_eulerCoeff_mul_le hQ ?_ z.1) ?_ (norm_nonneg _)
      (div_nonneg (by positivity) hδ.le)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg Q) hQ.le)
    · rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hδ
        (qPochhammerInf_norm_le_norm_qPochhammer hQ _)
  have hsT : Summable T := hs.of_norm
  have hA : HasSum (fun n ↦ (c; Q)_∞ * (a n / ((Q; Q)_n * (c; Q)_n))) (∑' z, T z) := by
    have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsT.hasSum
    refine h.prod_fiberwise fun n ↦ ?_
    have h3 := (hasSum_qPochhammerInf_euler' hQ (c * Q ^ n)).mul_left (a n / (Q; Q)_n)
    have e : (c; Q)_∞ * (a n / ((Q; Q)_n * (c; Q)_n)) = a n / (Q; Q)_n * (c * Q ^ n; Q)_∞ := by
      rw [qPochhammerInf_eq_qPochhammer_mul c hQ n]
      have := hc n
      have := qPochhammer_self_ne_zero hQ n
      field_simp
    rw [e]
    exact h3
  have hB : HasSum (fun N ↦ ∑ z ∈ antidiagonal N, T z) (∑' z, T z) := by
    have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hsT.hasSum
    refine h.sigma (g := fun N ↦ ∑ z ∈ antidiagonal N, T z) fun N ↦ ?_
    have h4 := hasSum_fintype (fun z : antidiagonal N ↦ T z)
    rwa [Finset.sum_coe_sort (antidiagonal N) T] at h4
  rw [← hA.tsum_eq, tsum_mul_left] at hB
  refine hB.congr_fun fun N ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := by have := mem_range.1 hj; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj'
  have hQN := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at hQN
  have h1 := qPochhammer_self_ne_zero hQ j
  have h2 := qPochhammer_self_ne_zero hQ k
  have h3 := qPochhammer_self_ne_zero hQ (j + k)
  rw [← hb j k, div_eq_iff h3, ← hQN]
  simp only [T, Nat.add_sub_cancel_left, eulerCoeff]
  rw [mul_pow, ← pow_mul, neg_pow c, pow_add]
  field_simp

/-! ### Auxiliary rearrangements -/

omit [CompleteSpace 𝕜] in
lemma hasSum_even_of_odd_eq_zero {f : ℕ → 𝕜} {S : 𝕜} (h : HasSum f S)
    (h0 : ∀ M, f (2 * M + 1) = 0) : HasSum (fun M ↦ f (2 * M)) S := by
  have hinj : Function.Injective (fun M : ℕ ↦ 2 * M) := mul_right_injective₀ two_ne_zero
  refine (hinj.hasSum_iff fun x hx ↦ ?_).mpr h
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact absurd ⟨M, rfl⟩ hx
  · exact h0 M

omit [CompleteSpace 𝕜] in
lemma even_k_sq_add (k : ℕ) : Even (k ^ 2 + k) := by
  rw [sq, ← Nat.mul_succ]; exact Nat.even_mul_succ_self k

omit [CompleteSpace 𝕜] in
lemma qPochhammerInf_mul_tsum_even {q : 𝕜} (t : ℕ → 𝕜) :
    (q; q ^ 2)_∞ * ∑' m : ℕ, t m / (q; q)_(2 * m) =
      (q; q ^ 2)_∞ * ∑' m : ℕ, t m / ((q ^ 2; q ^ 2)_m * (q; q ^ 2)_m) := by
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [qPochhammer_two_mul, ← sq, mul_comm]

lemma qPochhammerInf_mul_tsum_odd {q : 𝕜} (hq : ‖q‖ < 1) (t : ℕ → 𝕜) :
    (q; q ^ 2)_∞ * ∑' m : ℕ, t m / (q; q)_(2 * m + 1) =
      (q ^ 3; q ^ 2)_∞ * ∑' m : ℕ, t m / ((q ^ 2; q ^ 2)_m * (q ^ 3; q ^ 2)_m) := by
  have h1 : (1 : 𝕜) - q ≠ 0 := fun h ↦ by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at hq; exact lt_irrefl _ hq
  rw [qPochhammerInf_eq_one_sub_mul q (norm_sq_lt_one hq), ← pow_succ', mul_assoc,
    ← tsum_mul_left (a := (q ^ (2 + 1); q ^ 2)_∞), ← tsum_mul_left (a := (q ^ 3; q ^ 2)_∞),
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [qPochhammer_succ, qPochhammer_two_mul, ← sq, ← pow_succ]
  have h2 : (q ^ 2; q ^ 2)_m ≠ 0 := qPochhammer_self_ne_zero (norm_sq_lt_one hq) m
  rcases eq_or_ne ((q ^ (2 + 1); q ^ 2)_m) 0 with h3 | h3
  · rw [h3]; simp
  · field_simp

/-! ### The sums over `(q⁴; q⁴)_n` -/

/-- `(−q²; q²)_∞ Σ_n q^{n²}/(q⁴; q⁴)_n = Σ_n q^{n²}/(q; q)_n`. -/
theorem rogers_sum_pow_four_G {q : 𝕜} (hq : ‖q‖ < 1) :
    (-q ^ 2; q ^ 2)_∞ * ∑' n : ℕ, q ^ n ^ 2 / (q ^ 4; q ^ 4)_n =
      ∑' n : ℕ, q ^ n ^ 2 / (q; q)_n := by
  have hQ := norm_sq_lt_one hq
  have hc : ‖-q ^ 2‖ < 1 := by rwa [norm_neg]
  have h := hasSum_euler_antidiagonal hQ (c := -q ^ 2)
    (qPochhammer_ne_zero_of_norm_lt hc hQ.le) (a := fun n ↦ q ^ n ^ 2)
    (summable_norm_pow_of_le hq fun n ↦ Nat.le_self_pow two_ne_zero n)
    (b := fun N j ↦ q ^ N ^ 2 * q ^ j) fun j k ↦ by
      rw [neg_neg, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := two_mul_choose_two_add j
      nlinarith
  have e1 : ∀ n : ℕ, q ^ n ^ 2 / ((q ^ 2; q ^ 2)_n * (-q ^ 2; q ^ 2)_n) =
      q ^ n ^ 2 / (q ^ 4; q ^ 4)_n := fun n ↦ by
    rw [qPochhammer_mul_neg, ← pow_mul]
  simp only [e1] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun N ↦ ?_
  have e2 : ∑ j ∈ range (N + 1), qChoose (q ^ 2) N j * (q ^ N ^ 2 * q ^ j) =
      q ^ N ^ 2 * rogersSzego (q ^ 2) N q := by
    rw [rogersSzego, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have h1 : (-q; q)_N ≠ 0 := qPochhammer_ne_zero_of_norm_lt (by rwa [norm_neg]) hq.le N
  have h2 := qPochhammer_self_ne_zero hq N
  rw [e2, rogersSzego_sq, ← qPochhammer_mul_neg q q N]
  field_simp

/-- `(−q²; q²)_∞ Σ_n q^{n²+2n}/(q⁴; q⁴)_n = Σ_n q^{n²+n}/(q; q)_n`. -/
theorem rogers_sum_pow_four_H {q : 𝕜} (hq : ‖q‖ < 1) :
    (-q ^ 2; q ^ 2)_∞ * ∑' n : ℕ, q ^ (n ^ 2 + 2 * n) / (q ^ 4; q ^ 4)_n =
      ∑' n : ℕ, q ^ (n ^ 2 + n) / (q; q)_n := by
  have hQ := norm_sq_lt_one hq
  have hc : ‖-q ^ 2‖ < 1 := by rwa [norm_neg]
  have h := hasSum_euler_antidiagonal hQ (c := -q ^ 2)
    (qPochhammer_ne_zero_of_norm_lt hc hQ.le) (a := fun n ↦ q ^ (n ^ 2 + 2 * n))
    (summable_norm_pow_of_le hq fun n ↦ le_add_left (by omega))
    (b := fun N j ↦ q ^ (N ^ 2 + N) * q ^ (N - j)) fun j k ↦ by
      rw [Nat.add_sub_cancel_left, neg_neg, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        ← pow_add]
      congr 1
      have := two_mul_choose_two_add j
      nlinarith
  have e1 : ∀ n : ℕ, q ^ (n ^ 2 + 2 * n) / ((q ^ 2; q ^ 2)_n * (-q ^ 2; q ^ 2)_n) =
      q ^ (n ^ 2 + 2 * n) / (q ^ 4; q ^ 4)_n := fun n ↦ by
    rw [qPochhammer_mul_neg, ← pow_mul]
  simp only [e1] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun N ↦ ?_
  have e2 : ∑ j ∈ range (N + 1), qChoose (q ^ 2) N j * (q ^ (N ^ 2 + N) * q ^ (N - j)) =
      q ^ (N ^ 2 + N) * rogersSzego (q ^ 2) N q := by
    rw [← rogersSzego_reflect, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have h1 : (-q; q)_N ≠ 0 := qPochhammer_ne_zero_of_norm_lt (by rwa [norm_neg]) hq.le N
  have h2 := qPochhammer_self_ne_zero hq N
  rw [e2, rogersSzego_sq, ← qPochhammer_mul_neg q q N]
  field_simp

/-! ### The sums over `(q; q)_{2m}` and `(q; q)_{2m+1}` -/

omit [CompleteSpace 𝕜] in
lemma rogers_even_term {q : 𝕜} (hq : ‖q‖ < 1) (e : ℕ) (M : ℕ) :
    q ^ (4 * e) * rogersSzego (q ^ 2) (2 * M) (-1) / (q ^ 2; q ^ 2)_(2 * M) =
      (q ^ 4) ^ e / (q ^ 4; q ^ 4)_M := by
  have h4 : (q ^ 2) ^ 2 = q ^ 4 := by rw [← pow_mul]
  have h5 : q ^ 2 * q ^ 2 = q ^ 4 := by rw [← pow_add]
  have hn4 : ‖q ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : (q ^ 2; q ^ 4)_M ≠ 0 := qPochhammer_ne_zero_of_norm_lt (norm_sq_lt_one hq) hn4 M
  rw [rogersSzego_neg_one_even, qPochhammer_two_mul, h4, h5, pow_mul]
  field_simp

/-- `(q; q²)_∞ Σ_m q^{m²}/(q; q)_{2m} = Σ_n q^{4n²}/(q⁴; q⁴)_n`. -/
theorem rogers_sum_even_G4 {q : 𝕜} (hq : ‖q‖ < 1) :
    (q; q ^ 2)_∞ * ∑' m : ℕ, q ^ m ^ 2 / (q; q)_(2 * m) =
      ∑' n : ℕ, (q ^ 4) ^ n ^ 2 / (q ^ 4; q ^ 4)_n := by
  have hQ := norm_sq_lt_one hq
  have h := hasSum_euler_antidiagonal hQ (c := q)
    (qPochhammer_ne_zero_of_norm_lt hq hQ.le) (a := fun n ↦ q ^ n ^ 2)
    (summable_norm_pow_of_le hq fun n ↦ Nat.le_self_pow two_ne_zero n)
    (b := fun N j ↦ q ^ N ^ 2 * (-1) ^ j) fun j k ↦ by
      have e : q ^ k ^ 2 * q ^ j * (q ^ 2) ^ (j.choose 2 + k * j) = q ^ (j + k) ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have := two_mul_choose_two_add j
        nlinarith
      rw [← e, neg_pow q j]; ring
  rw [qPochhammerInf_mul_tsum_even, ← (hasSum_even_of_odd_eq_zero h fun M ↦ ?_).tsum_eq]
  · refine tsum_congr fun M ↦ ?_
    have e2 : ∑ j ∈ range (2 * M + 1), qChoose (q ^ 2) (2 * M) j * (q ^ (2 * M) ^ 2 * (-1) ^ j) =
        q ^ (4 * M ^ 2) * rogersSzego (q ^ 2) (2 * M) (-1) := by
      rw [rogersSzego, Finset.mul_sum, show 4 * M ^ 2 = (2 * M) ^ 2 by ring]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e2, rogers_even_term hq]
  · have e2 : ∑ j ∈ range (2 * M + 1 + 1),
        qChoose (q ^ 2) (2 * M + 1) j * (q ^ (2 * M + 1) ^ 2 * (-1) ^ j) =
        q ^ (2 * M + 1) ^ 2 * rogersSzego (q ^ 2) (2 * M + 1) (-1) := by
      rw [rogersSzego, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    rw [e2, rogersSzego_neg_one_odd, mul_zero, zero_div]

/-- `(q; q²)_∞ Σ_m q^{m²+2m}/(q; q)_{2m+1} = Σ_n q^{4(n²+n)}/(q⁴; q⁴)_n`. -/
theorem rogers_sum_odd_H4 {q : 𝕜} (hq : ‖q‖ < 1) :
    (q; q ^ 2)_∞ * ∑' m : ℕ, q ^ (m ^ 2 + 2 * m) / (q; q)_(2 * m + 1) =
      ∑' n : ℕ, (q ^ 4) ^ (n ^ 2 + n) / (q ^ 4; q ^ 4)_n := by
  have hQ := norm_sq_lt_one hq
  have hc : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := hasSum_euler_antidiagonal hQ (c := q ^ 3)
    (qPochhammer_ne_zero_of_norm_lt hc hQ.le) (a := fun n ↦ q ^ (n ^ 2 + 2 * n))
    (summable_norm_pow_of_le hq fun n ↦ le_add_left (by omega))
    (b := fun N j ↦ q ^ (N ^ 2 + 2 * N) * (-1) ^ j) fun j k ↦ by
      have e : q ^ (k ^ 2 + 2 * k) * (q ^ 3) ^ j * (q ^ 2) ^ (j.choose 2 + k * j) =
          q ^ ((j + k) ^ 2 + 2 * (j + k)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have := two_mul_choose_two_add j
        nlinarith
      rw [← e, neg_pow (q ^ 3) j]; ring
  rw [qPochhammerInf_mul_tsum_odd hq, ← (hasSum_even_of_odd_eq_zero h fun M ↦ ?_).tsum_eq]
  · refine tsum_congr fun M ↦ ?_
    have e2 : ∑ j ∈ range (2 * M + 1),
        qChoose (q ^ 2) (2 * M) j * (q ^ ((2 * M) ^ 2 + 2 * (2 * M)) * (-1) ^ j) =
        q ^ (4 * (M ^ 2 + M)) * rogersSzego (q ^ 2) (2 * M) (-1) := by
      rw [rogersSzego, Finset.mul_sum,
        show 4 * (M ^ 2 + M) = (2 * M) ^ 2 + 2 * (2 * M) by ring]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e2, rogers_even_term hq]
  · have e2 : ∑ j ∈ range (2 * M + 1 + 1), qChoose (q ^ 2) (2 * M + 1) j *
          (q ^ ((2 * M + 1) ^ 2 + 2 * (2 * M + 1)) * (-1) ^ j) =
        q ^ ((2 * M + 1) ^ 2 + 2 * (2 * M + 1)) * rogersSzego (q ^ 2) (2 * M + 1) (-1) := by
      rw [rogersSzego, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    rw [e2, rogersSzego_neg_one_odd, mul_zero, zero_div]

omit [CompleteSpace 𝕜] in
lemma rogers_neg_term {q : 𝕜} (hq : ‖q‖ < 1) (y : 𝕜) (N : ℕ) :
    y * rogersSzego (q ^ 2) N (-q) / (q ^ 2; q ^ 2)_N = y / (-q; -q)_N := by
  have e1 := rogersSzego_sq (-q) N
  rw [neg_sq, neg_neg] at e1
  have e2 := qPochhammer_mul_neg (-q) (-q) N
  rw [neg_neg, neg_sq] at e2
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have h1 : (q; -q)_N ≠ 0 := qPochhammer_ne_zero_of_norm_lt hq hq'.le N
  have h2 := qPochhammer_self_ne_zero hq' N
  rw [e1, ← e2]
  field_simp

/-- `(q; q²)_∞ Σ_m q^{m²+m}/(q; q)_{2m} = Σ_n (−q)^{n²}/(−q; −q)_n`. -/
theorem rogers_sum_even_Gneg {q : 𝕜} (hq : ‖q‖ < 1) :
    (q; q ^ 2)_∞ * ∑' m : ℕ, q ^ (m ^ 2 + m) / (q; q)_(2 * m) =
      ∑' n : ℕ, (-q) ^ n ^ 2 / (-q; -q)_n := by
  have hQ := norm_sq_lt_one hq
  have h := hasSum_euler_antidiagonal hQ (c := q)
    (qPochhammer_ne_zero_of_norm_lt hq hQ.le) (a := fun n ↦ q ^ (n ^ 2 + n))
    (summable_norm_pow_of_le hq fun n ↦ Nat.le_add_left _ _)
    (b := fun N j ↦ (-q) ^ N ^ 2 * (-q) ^ (N - j)) fun j k ↦ by
      have e1 : q ^ (k ^ 2 + k) = (-q) ^ (k ^ 2 + k) := ((even_k_sq_add k).neg_pow q).symm
      have e2 : q ^ 2 = (-q) ^ 2 := (neg_sq q).symm
      rw [Nat.add_sub_cancel_left, e1, e2, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := two_mul_choose_two_add j
      nlinarith
  rw [qPochhammerInf_mul_tsum_even, ← h.tsum_eq]
  refine tsum_congr fun N ↦ ?_
  have e2 : ∑ j ∈ range (N + 1), qChoose (q ^ 2) N j * ((-q) ^ N ^ 2 * (-q) ^ (N - j)) =
      (-q) ^ N ^ 2 * rogersSzego (q ^ 2) N (-q) := by
    rw [← rogersSzego_reflect, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [e2, rogers_neg_term hq]

/-- `(q; q²)_∞ Σ_m q^{m²+m}/(q; q)_{2m+1} = Σ_n (−q)^{n²+n}/(−q; −q)_n`. -/
theorem rogers_sum_odd_Hneg {q : 𝕜} (hq : ‖q‖ < 1) :
    (q; q ^ 2)_∞ * ∑' m : ℕ, q ^ (m ^ 2 + m) / (q; q)_(2 * m + 1) =
      ∑' n : ℕ, (-q) ^ (n ^ 2 + n) / (-q; -q)_n := by
  have hQ := norm_sq_lt_one hq
  have hc : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := hasSum_euler_antidiagonal hQ (c := q ^ 3)
    (qPochhammer_ne_zero_of_norm_lt hc hQ.le) (a := fun n ↦ q ^ (n ^ 2 + n))
    (summable_norm_pow_of_le hq fun n ↦ Nat.le_add_left _ _)
    (b := fun N j ↦ (-q) ^ (N ^ 2 + N) * (-q) ^ j) fun j k ↦ by
      have e1 : q ^ (k ^ 2 + k) = (-q) ^ (k ^ 2 + k) := ((even_k_sq_add k).neg_pow q).symm
      have e2 : q ^ 2 = (-q) ^ 2 := (neg_sq q).symm
      have e3 : -q ^ 3 = (-q) ^ 3 := (Odd.neg_pow (by decide) q).symm
      rw [e1, e2, e3, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := two_mul_choose_two_add j
      nlinarith
  rw [qPochhammerInf_mul_tsum_odd hq, ← h.tsum_eq]
  refine tsum_congr fun N ↦ ?_
  have e2 : ∑ j ∈ range (N + 1), qChoose (q ^ 2) N j * ((-q) ^ (N ^ 2 + N) * (-q) ^ j) =
      (-q) ^ (N ^ 2 + N) * rogersSzego (q ^ 2) N (-q) := by
    rw [rogersSzego, Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [e2, rogers_neg_term hq]

end QSeries.Modular
