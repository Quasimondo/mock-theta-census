module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# The series `Σ c_k(p)·p^{k²+k}(p; p²)_k` as `p → 1` in a Stolz angle

Let `S = {p : ‖p‖ < 1, ‖1 − p‖ ≤ (3/2)(1 − ‖p‖)}`. For coefficients `c_k` with `‖c_k(p)‖ ≤ 1`
on the unit disc, `c_0 = 1` and each `c_k` continuous at `1`:

* `norm_stolz_term_le`: for `p ∈ S` with `1 − ‖p‖ ≤ 1/100`,
  `‖p^{k²+k}(p; p²)_k‖ ≤ 10e²·e^{−k/5}` for every `k`, where `(p; p²)_k = Π_{i<k}(1 − p^{2i+1})`;
* `tendsto_stolz_sum`: `Σ_k c_k(p)p^{k²+k}(p; p²)_k → 1` as `p → 1` in `S`.

The proof is Lemma R2 of addendum v20 of the mock theta census (`W(p) → 1`, `W₃(p) → 1`): with
`δ = 1 − ‖p‖` and `j₁ = ⌊1/(3δ)⌋`, the first `j₁` factors are at most `(2i + 1)·(3/2)δ`, whose
product is at most `j₁!/j₁^{j₁} ≤ e√j₁·e^{−j₁}` (Stirling), and the others are at most
`1 + ‖p‖^{2i+1}`, whose product is at most `exp(‖p‖^{2j₁+1}/(1 − ‖p‖²)) ≤ exp(0.275/δ)`. Since
`1/3 · 39/40 = 0.325 > 0.275`, the product beats `e^{−δk²}` by `e^{−1/(20δ)}`, and
`δk² + 1/(20δ) ≥ k/5`.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- The Stolz-type region `‖p‖ < 1`, `‖1 − p‖ ≤ (3/2)(1 − ‖p‖)` of Lemma R2 of v20. -/
def stolzSet : Set ℂ := {p | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}

/-- `‖1 − pᵐ‖ ≤ m‖1 − p‖` for `‖p‖ ≤ 1`. -/
theorem norm_one_sub_pow_le {p : ℂ} (hp : ‖p‖ ≤ 1) (m : ℕ) : ‖1 - p ^ m‖ ≤ m * ‖1 - p‖ := by
  rw [← mul_neg_geom_sum, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ i ∈ range m, p ^ i‖ ≤ ∑ i ∈ range m, ‖p ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range m, (1 : ℝ) := sum_le_sum fun i _ ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp
    _ = m := by simp

/-- Stirling's upper bound: `k!/k^k ≤ e√k·e^{−k}` for `k ≥ 1`. -/
theorem factorial_div_pow_self_le {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) / (k : ℝ) ^ k ≤ Real.exp 1 * √k * Real.exp (-k) := by
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, show k - 1 + 1 = k by omega,
    Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs2 : √(2 * (k : ℝ)) = √2 * √k := by rw [Real.sqrt_mul (by norm_num)]
  have hsq2 : (0 : ℝ) < √2 := by positivity
  have hD : 0 < √(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  rw [div_le_iff₀ hD] at hanti
  have hpow : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k * Real.exp (-k) := by
    rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg, mul_one, div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  calc (k.factorial : ℝ) ≤ Real.exp 1 / √2 * (√(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) :=
        hanti
    _ = Real.exp 1 * √k * Real.exp (-k) * (k : ℝ) ^ k := by
        rw [hs2, hpow]; field_simp

/-- `√x ≤ 10·e^{x/40}` for `x ≥ 0`. -/
theorem sqrt_le_ten_mul_exp {x : ℝ} (hx : 0 ≤ x) : √x ≤ 10 * Real.exp (x / 40) := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := x / 20) (by positivity)
  have h1 : x ≤ 100 * Real.exp (x / 20) := by nlinarith
  have h2 : Real.exp (x / 20) = Real.exp (x / 40) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.sqrt_le_left (by positivity)]
  rw [h2] at h1; nlinarith

/-- **The first factors.** If `‖p‖ ≤ 1`, `‖1 − p‖ ≤ a` and `2ka ≤ 1`, `k ≥ 1`, then
`Π_{i<k}‖1 − p^{2i+1}‖ ≤ 10e·e^{−(39/40)k}`. -/
theorem prod_first_factors_le {p : ℂ} (hp : ‖p‖ ≤ 1) {a : ℝ} (ha : ‖1 - p‖ ≤ a) {k : ℕ}
    (hk : 1 ≤ k) (hka : 2 * k * a ≤ 1) :
    ∏ i ∈ range k, ‖1 - p ^ (2 * i + 1)‖ ≤ 10 * Real.exp 1 * Real.exp (-(39 / 40 * k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  calc ∏ i ∈ range k, ‖1 - p ^ (2 * i + 1)‖ ≤ ∏ i ∈ range k, (((i : ℝ) + 1) / k) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        refine (norm_one_sub_pow_le hp _).trans ?_
        have hi : (0 : ℝ) ≤ i := i.cast_nonneg
        rw [le_div_iff₀ hk0]
        push_cast
        have : ((2 : ℝ) * i + 1) * ‖1 - p‖ ≤ (2 * i + 1) * a :=
          mul_le_mul_of_nonneg_left ha (by positivity)
        nlinarith
    _ = (k.factorial : ℝ) / (k : ℝ) ^ k := by
        rw [prod_div_distrib, prod_const, card_range]
        congr 1
        rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
    _ ≤ Real.exp 1 * √k * Real.exp (-k) := factorial_div_pow_self_le hk
    _ ≤ Real.exp 1 * (10 * Real.exp (k / 40)) * Real.exp (-k) := by
        gcongr; exact sqrt_le_ten_mul_exp hk0.le
    _ = 10 * Real.exp 1 * Real.exp (-(39 / 40 * k)) := by
        rw [mul_assoc (Real.exp 1), mul_assoc 10, ← Real.exp_add]; ring_nf

/-- `rⁿ ≤ e^{−(1−r)n}` for `0 ≤ r`. -/
theorem pow_le_exp_neg_mul_real {r : ℝ} (h0 : 0 ≤ r) (n : ℕ) :
    r ^ n ≤ Real.exp (-((1 - r) * n)) := by
  have h : r ≤ Real.exp (-(1 - r)) := by
    have := Real.add_one_le_exp (-(1 - r)); linarith
  calc r ^ n ≤ Real.exp (-(1 - r)) ^ n := pow_le_pow_left₀ h0 h n
    _ = Real.exp (-((1 - r) * n)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The numerical constant: `e^{−197/300}·(100/199) ≤ 11/40`. -/
theorem stolz_const_le : Real.exp (-(197 / 300)) * (100 / 199) ≤ 11 / 40 := by
  have hq := Real.quadratic_le_exp_of_nonneg (x := 197 / 300) (by norm_num)
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp (197 / 300) := Real.exp_pos _
  rw [inv_mul_eq_div, div_le_iff₀ hpos]
  nlinarith

/-- **The dominating bound.** For `‖p‖ < 1`, `δ = 1 − ‖p‖ ≤ 1/100` and `‖1 − p‖ ≤ (3/2)δ`:
`‖p^{k²+k}·Π_{i<k}(1 − p^{2i+1})‖ ≤ 10e²·e^{−k/5}` for every `k`. -/
theorem norm_stolz_term_le {p : ℂ} (hp1 : ‖p‖ < 1) (hδ : 1 - ‖p‖ ≤ 1 / 100)
    (hS : ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)) (k : ℕ) :
    ‖p ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p ^ (2 * i + 1))‖ ≤
      10 * Real.exp 2 * Real.exp (-(k / 5)) := by
  set r := ‖p‖ with hr
  set δ := 1 - r with hδdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hδ0 : 0 < δ := by linarith
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [norm_mul, norm_prod, norm_pow]
  have hpk : r ^ (k ^ 2 + k) ≤ Real.exp (-(δ * k ^ 2)) := by
    refine (pow_le_exp_neg_mul_real hr0 _).trans (Real.exp_le_exp.2 ?_)
    push_cast; nlinarith
  have hpk1 : r ^ (k ^ 2 + k) ≤ 1 := pow_le_one₀ hr0 hp1.le
  set j₁ := ⌊1 / (3 * δ)⌋₊ with hj₁
  have hj₁le : (j₁ : ℝ) ≤ 1 / (3 * δ) := Nat.floor_le (by positivity)
  have hj₁gt : 1 / (3 * δ) - 1 < j₁ := by
    have := Nat.lt_floor_add_one (1 / (3 * δ)); linarith
  have hj₁1 : 1 ≤ j₁ := by
    rw [hj₁, Nat.one_le_floor_iff, le_div_iff₀ (by positivity)]; linarith
  have h3δj : 3 * δ * j₁ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hj₁le (by positivity : (0 : ℝ) ≤ 3 * δ)
    rwa [mul_one_div_cancel (by positivity)] at this
  rcases le_or_gt k j₁ with hkj | hkj
  · -- few factors: all of them small
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [range_zero, prod_empty, mul_one, CharP.cast_eq_zero, zero_div, neg_zero,
        Real.exp_zero]
      calc r ^ (0 ^ 2 + 0) ≤ 1 := hpk1
        _ ≤ 10 * Real.exp 2 := by rw [he2]; nlinarith
    have hP := prod_first_factors_le hp1.le hS hkpos (a := 3 / 2 * δ) (by
      have : (k : ℝ) ≤ j₁ := by exact_mod_cast hkj
      nlinarith)
    calc r ^ (k ^ 2 + k) * ∏ i ∈ range k, ‖1 - p ^ (2 * i + 1)‖ ≤
          1 * (10 * Real.exp 1 * Real.exp (-(39 / 40 * k))) := by
          gcongr
      _ ≤ 10 * Real.exp 2 * Real.exp (-(k / 5)) := by
          rw [one_mul, he2]
          have : Real.exp (-(39 / 40 * k)) ≤ Real.exp (-(k / 5)) :=
            Real.exp_le_exp.2 (by nlinarith)
          have h10 : 0 ≤ 10 * Real.exp 1 := by positivity
          calc 10 * Real.exp 1 * Real.exp (-(39 / 40 * k)) ≤
                10 * Real.exp 1 * Real.exp (-(k / 5)) := mul_le_mul_of_nonneg_left this h10
            _ ≤ 10 * (Real.exp 1 * Real.exp 1) * Real.exp (-(k / 5)) := by
                rw [← mul_assoc]; gcongr; nlinarith
  · -- many factors: split at `j₁`
    rw [← prod_range_mul_prod_Ico _ hkj.le]
    have hP1 := prod_first_factors_le hp1.le hS hj₁1 (a := 3 / 2 * δ) (by nlinarith)
    have hP2 : ∏ i ∈ Ico j₁ k, ‖1 - p ^ (2 * i + 1)‖ ≤ Real.exp (11 / 40 / δ) := by
      calc ∏ i ∈ Ico j₁ k, ‖1 - p ^ (2 * i + 1)‖ ≤ ∏ i ∈ Ico j₁ k, Real.exp (r ^ (2 * i + 1)) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            refine (norm_sub_le _ _).trans ?_
            rw [norm_one, norm_pow]
            have := Real.add_one_le_exp (r ^ (2 * i + 1)); linarith
        _ = Real.exp (∑ i ∈ Ico j₁ k, r ^ (2 * i + 1)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (11 / 40 / δ) := by
            refine Real.exp_le_exp.2 ?_
            have hr2 : r ^ 2 < 1 := by nlinarith
            have hgs := geom_sum_Ico_le_of_lt_one (m := j₁) (n := k) (sq_nonneg r) hr2
            have e : ∑ i ∈ Ico j₁ k, r ^ (2 * i + 1) = r * ∑ i ∈ Ico j₁ k, (r ^ 2) ^ i := by
              rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; rw [← pow_mul]; ring
            rw [e]
            have h1r : 1 - r ^ 2 = δ * (2 - δ) := by rw [hδdef]; ring
            have h1r' : 199 / 100 * δ ≤ 1 - r ^ 2 := by rw [h1r]; nlinarith
            have hpow : r * (r ^ 2) ^ j₁ ≤ Real.exp (-(197 / 300)) := by
              rw [← pow_mul, ← pow_succ']
              refine (pow_le_exp_neg_mul_real hr0 _).trans (Real.exp_le_exp.2 ?_)
              push_cast
              have : δ * (2 * j₁ + 1) ≥ 2 / 3 - δ := by
                have h' : δ * (1 / (3 * δ)) = 1 / 3 := by field_simp
                nlinarith
              nlinarith
            calc r * ∑ i ∈ Ico j₁ k, (r ^ 2) ^ i ≤ r * ((r ^ 2) ^ j₁ / (1 - r ^ 2)) :=
                  mul_le_mul_of_nonneg_left hgs hr0
              _ = r * (r ^ 2) ^ j₁ / (1 - r ^ 2) := by ring
              _ ≤ Real.exp (-(197 / 300)) / (199 / 100 * δ) := by
                  gcongr
              _ = Real.exp (-(197 / 300)) * (100 / 199) / δ := by field_simp
              _ ≤ 11 / 40 / δ := by gcongr; exact stolz_const_le
    have hj₁e : Real.exp (-(39 / 40 * j₁)) ≤ Real.exp (39 / 40) * Real.exp (-(13 / 40 / δ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 13 / 40 / δ = 39 / 40 * (1 / (3 * δ)) := by field_simp; ring
      rw [this]; nlinarith
    have hAMGM : -(δ * k ^ 2) - 1 / 20 / δ ≤ -(k / 5) := by
      have h' : δ * (1 / 20 / δ) = 1 / 20 := by field_simp
      have : 0 ≤ δ * (δ * k ^ 2 + 1 / 20 / δ - k / 5) := by nlinarith [sq_nonneg (δ * k - 1 / 10)]
      have := (mul_nonneg_iff_of_pos_left hδ0).1 this
      linarith
    have h3940 : Real.exp (39 / 40) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    calc r ^ (k ^ 2 + k) * ((∏ i ∈ range j₁, ‖1 - p ^ (2 * i + 1)‖) *
          ∏ i ∈ Ico j₁ k, ‖1 - p ^ (2 * i + 1)‖) ≤
          Real.exp (-(δ * k ^ 2)) * ((10 * Real.exp 1 * (Real.exp (39 / 40) *
            Real.exp (-(13 / 40 / δ)))) * Real.exp (11 / 40 / δ)) := by
          gcongr
          exact hP1.trans (mul_le_mul_of_nonneg_left hj₁e (by positivity))
      _ = 10 * Real.exp 1 * Real.exp (39 / 40) *
            Real.exp (-(δ * k ^ 2) - 13 / 40 / δ + 11 / 40 / δ) := by
          rw [Real.exp_add, Real.exp_sub]; simp only [Real.exp_neg]; field_simp
      _ ≤ 10 * Real.exp 1 * Real.exp 1 * Real.exp (-(k / 5)) := by
          gcongr
          have : -(δ * k ^ 2) - 13 / 40 / δ + 11 / 40 / δ = -(δ * k ^ 2) - 1 / 20 / δ := by ring
          rw [this]; exact hAMGM
      _ = 10 * Real.exp 2 * Real.exp (-(k / 5)) := by rw [he2]; ring

/-- **The limit at `p = 1` in the Stolz region** (Lemma R2 of v20, generic form). If
`‖c_k(p)‖ ≤ 1` for `‖p‖ < 1`, `c_0(p) = 1`, and each `c_k` is continuous at `1`, then
`Σ_k c_k(p)·p^{k²+k}·Π_{i<k}(1 − p^{2i+1}) → 1` as `p → 1` in `stolzSet`. -/
theorem tendsto_stolz_sum (c : ℕ → ℂ → ℂ) (hc : ∀ k p, ‖p‖ < 1 → ‖c k p‖ ≤ 1)
    (hc0 : ∀ p, c 0 p = 1) (hcc : ∀ k, ContinuousAt (c k) 1) :
    Tendsto (fun p ↦ ∑' k, c k p * p ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p ^ (2 * i + 1)))
      (𝓝[stolzSet] 1) (𝓝 1) := by
  have hlim : ∑' k : ℕ, c k 1 * (1 : ℂ) ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - (1 : ℂ) ^ (2 * i + 1))
      = 1 := by
    rw [tsum_eq_single 0 fun k hk ↦ ?_]
    · simp [hc0]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [prod_range_succ']; simp
  have key : Tendsto (fun p ↦ ∑' k, c k p * p ^ (k ^ 2 + k) *
      ∏ i ∈ range k, (1 - p ^ (2 * i + 1))) (𝓝[stolzSet] 1)
      (𝓝 (∑' k : ℕ, c k 1 * (1 : ℂ) ^ (k ^ 2 + k) *
        ∏ i ∈ range k, (1 - (1 : ℂ) ^ (2 * i + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun k ↦ 10 * Real.exp 2 * Real.exp (-1 / 5) ^ k)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _) (fun k ↦ ?_) ?_
    · have : ContinuousAt (fun p : ℂ ↦ c k p * p ^ (k ^ 2 + k) *
          ∏ i ∈ range k, (1 - p ^ (2 * i + 1))) 1 :=
        ((hcc k).mul (by fun_prop)).mul
          (continuous_finsetProd _ fun i _ ↦ by fun_prop).continuousAt
      exact tendsto_nhdsWithin_of_tendsto_nhds this.tendsto
    · have hball : ∀ᶠ p in 𝓝[stolzSet] (1 : ℂ), ‖1 - p‖ < 1 / 100 := by
        refine nhdsWithin_le_nhds ?_
        have : Metric.ball (1 : ℂ) (1 / 100) ∈ 𝓝 (1 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
        filter_upwards [this] with p hp
        rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hp
      filter_upwards [hball, self_mem_nhdsWithin] with p hp ⟨hp1, hpS⟩ k
      have hδ : 1 - ‖p‖ ≤ 1 / 100 := by
        have := norm_sub_norm_le (1 : ℂ) p; rw [norm_one] at this; linarith
      rw [mul_assoc, norm_mul]
      have hpow : Real.exp (-(k / 5 : ℝ)) = Real.exp (-1 / 5) ^ k := by
        rw [← Real.exp_nat_mul]; ring_nf
      calc ‖c k p‖ * ‖p ^ (k ^ 2 + k) * ∏ i ∈ range k, (1 - p ^ (2 * i + 1))‖ ≤
            1 * (10 * Real.exp 2 * Real.exp (-(k / 5 : ℝ))) := by
            gcongr
            · exact hc k p hp1
            · exact norm_stolz_term_le hp1 hδ hpS k
        _ = _ := by rw [one_mul, hpow]
  rwa [hlim] at key

end QSeries.Analytic
