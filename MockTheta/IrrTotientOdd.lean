module

public import MockTheta.IrrTotient
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The odd totient sums of v239 §3 (for Theorem 252, `σ*(1/b)`)

* `ν_d(k) = ⌊(2k + d − 1)/(2d)⌋`, for odd `d` the number of odd multiples of `d` in `[1, 2k − 1]`
  (v239 writes `⌊k/d + 1/2⌋`), and `Σ_{d odd} ν_d(k) φ(d) = k²` (from
  `Σ_{d | n} φ(d) = n` over the odd `n ≤ 2k − 1`);
* `Σ_{d ≤ n, d odd} φ(d) / n² → 2/π²` (v239 uses `2x²/π² + O(x log x)`; only the main term is
  needed): from `φ(2m) = 2φ(m) − [m odd] φ(m)`,
  `Φ_odd(n) = Φ(n) − 2Φ(⌊n/2⌋) + Φ_odd(⌊n/2⌋)`; unrolled, `Φ_odd(n) − 2n²/π²` is a sum of
  `e(⌊n/2^j⌋)` with `e(m) = o(m²)`, `|e(m)| ≤ 4m²`, and dominated convergence with `Φ(n)/n² → 3/π²`.
-/

@[expose] public section

open Finset Filter Topology Real

namespace MockTheta.V239

/-- `ν_d(k)`: the number of odd multiples of `d` in `[1, 2k − 1]` (for odd `d`). -/
def nuO (d k : ℕ) : ℕ := (2 * k + d - 1) / (2 * d)

lemma nuO_succ {d : ℕ} (hd : Odd d) (k : ℕ) :
    nuO d (k + 1) = nuO d k + if d ∣ 2 * k + 1 then 1 else 0 := by
  have hd1 : 1 ≤ d := hd.pos
  unfold nuO
  rw [show 2 * (k + 1) + d - 1 = 2 * k + d - 1 + 1 + 1 by omega, Nat.succ_div, Nat.succ_div]
  have h1 : ¬ 2 * d ∣ 2 * k + d - 1 + 1 := by
    intro h
    have := dvd_trans (dvd_mul_right 2 d) h
    obtain ⟨r, hr⟩ := hd
    omega
  have h2 : 2 * d ∣ 2 * k + d - 1 + 1 + 1 ↔ d ∣ 2 * k + 1 := by
    rw [show 2 * k + d - 1 + 1 + 1 = 2 * k + 1 + d by omega]
    constructor
    · intro h
      have := Nat.dvd_sub (dvd_trans (dvd_mul_left d 2) h) (dvd_refl d)
      simpa using this
    · rintro ⟨t, ht⟩
      have ho : Odd (d * t) := by rw [← ht]; exact odd_two_mul_add_one k
      obtain ⟨s, hs⟩ := (Nat.odd_mul.1 ho).2
      exact ⟨s + 1, by rw [ht, hs]; ring⟩
  rw [ite_eq_right h1, add_zero]
  simp only [h2]

lemma nuO_eq_zero {d k : ℕ} (h : 2 * k < d) : nuO d k = 0 :=
  Nat.div_eq_of_lt (by omega)

/-- `Σ_{d odd} ν_d(k) φ(d) = k²`. -/
lemma sum_nuO_totient (k : ℕ) :
    ∑ d ∈ (Icc 1 (2 * k)).filter Odd, nuO d k * d.totient = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : ∑ d ∈ (Icc 1 (2 * k)).filter Odd, nuO d k * d.totient =
        ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd, nuO d k * d.totient := by
      refine sum_subset (fun d hd ↦ ?_) fun d hd hd' ↦ ?_
      · simp only [mem_filter, mem_Icc] at hd ⊢
        exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
      · simp only [mem_filter, mem_Icc] at hd hd'
        have : ¬ d ≤ 2 * k := fun h ↦ hd' ⟨⟨hd.1.1, h⟩, hd.2⟩
        rw [nuO_eq_zero (by omega), zero_mul]
    have hdiv : ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd,
        (if d ∣ 2 * k + 1 then d.totient else 0) = 2 * k + 1 := by
      rw [← sum_filter]
      have hset : ((Icc 1 (2 * (k + 1))).filter Odd).filter (· ∣ 2 * k + 1) =
          (2 * k + 1).divisors := by
        ext d
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨-, h4⟩; exact ⟨h4, by omega⟩
        · rintro ⟨h4, -⟩
          have := Nat.le_of_dvd (by omega) h4
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h4 (by omega), by omega⟩,
            Odd.of_dvd_nat (odd_two_mul_add_one k) h4⟩, h4⟩
      rw [hset, Nat.sum_totient]
    calc ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd, nuO d (k + 1) * d.totient
        = ∑ d ∈ (Icc 1 (2 * (k + 1))).filter Odd,
            (nuO d k * d.totient + if d ∣ 2 * k + 1 then d.totient else 0) :=
          sum_congr rfl fun d hd ↦ by
            rw [nuO_succ (mem_filter.1 hd).2 k, add_mul]
            split_ifs <;> simp
      _ = k ^ 2 + (2 * k + 1) := by rw [sum_add_distrib, ← hsub, ih, hdiv]
      _ = (k + 1) ^ 2 := by ring

/-- `Φ_odd(n) = Σ_{d ≤ n, d odd} φ(d)`. -/
noncomputable def PhiO (n : ℕ) : ℝ := ∑ d ∈ (Icc 1 n).filter Odd, (d.totient : ℝ)

/-- `Φ(n) = Σ_{d ≤ n} φ(d)`. -/
noncomputable def PhiAll (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, (d.totient : ℝ)

lemma totient_two_mul_real (m : ℕ) :
    ((2 * m).totient : ℝ) = 2 * m.totient - if Odd m then (m.totient : ℝ) else 0 := by
  rcases Nat.even_or_odd m with h | h
  · rw [ite_eq_right (Nat.not_odd_iff_even.2 h), sub_zero,
      Nat.totient_mul_of_dvd (even_iff_two_dvd.1 h)]
    push_cast; ring
  · rw [ite_eq_left h, Nat.totient_mul (Nat.coprime_two_left.2 h), Nat.totient_two]
    push_cast; ring

lemma PhiO_rec (n : ℕ) : PhiO n = PhiAll n - 2 * PhiAll (n / 2) + PhiO (n / 2) := by
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 n) Odd fun d ↦ (d.totient : ℝ)
  have himg : (Icc 1 n).filter (fun d ↦ ¬ Odd d) = (Icc 1 (n / 2)).image (2 * ·) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image, Nat.not_odd_iff_even]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨by omega, by omega⟩, by ring⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, even_two_mul m⟩
  have heven : ∑ d ∈ (Icc 1 n).filter (fun d ↦ ¬ Odd d), (d.totient : ℝ) =
      2 * PhiAll (n / 2) - PhiO (n / 2) := by
    rw [himg, sum_image fun a _ b _ h ↦ by simpa using h]
    simp only [totient_two_mul_real, sum_sub_distrib, ← mul_sum, PhiAll, PhiO, sum_filter]
  rw [PhiAll, ← hsplit, heven]
  unfold PhiO
  ring

lemma PhiAll_zero : PhiAll 0 = 0 := by simp [PhiAll]

lemma PhiO_zero : PhiO 0 = 0 := by simp [PhiO]

lemma PhiAll_nonneg (n : ℕ) : 0 ≤ PhiAll n := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

lemma PhiAll_le (n : ℕ) : PhiAll n ≤ (n : ℝ) ^ 2 := by
  have h : ∀ d ∈ Icc 1 n, (d.totient : ℝ) ≤ n := fun d hd ↦ by
    have := (Nat.totient_le d).trans (mem_Icc.1 hd).2
    exact_mod_cast this
  calc PhiAll n ≤ ∑ _d ∈ Icc 1 n, (n : ℝ) := sum_le_sum h
    _ = (n : ℝ) ^ 2 := by simp; ring

/-- `e(m) = Φ(m) − 2Φ(⌊m/2⌋) − (2/π²)(m² − ⌊m/2⌋²)`. -/
noncomputable def errO (m : ℕ) : ℝ :=
  PhiAll m - 2 * PhiAll (m / 2) - 2 / π ^ 2 * ((m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2)

lemma errO_zero : errO 0 = 0 := by simp [errO, PhiAll_zero]

lemma two_div_pi_sq_le : 2 / π ^ 2 ≤ 1 := by
  have := pi_gt_three
  rw [div_le_one (by positivity)]; nlinarith

lemma abs_errO_le (m : ℕ) : |errO m| ≤ 4 * (m : ℝ) ^ 2 := by
  have h1 := PhiAll_le m; have h2 := PhiAll_le (m / 2)
  have h3 := PhiAll_nonneg m; have h4 := PhiAll_nonneg (m / 2)
  have hm : ((m / 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.div_le_self m 2
  have hm2 : ((m / 2 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
  have hc := two_div_pi_sq_le
  have hc0 : 0 ≤ 2 / π ^ 2 := by positivity
  have hd0 : 0 ≤ (m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2 := by linarith
  have hd1 : 2 / π ^ 2 * ((m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((m / 2 : ℕ) : ℝ)]
  have hd2 : 0 ≤ 2 / π ^ 2 * ((m : ℝ) ^ 2 - ((m / 2 : ℕ) : ℝ) ^ 2) := mul_nonneg hc0 hd0
  rw [errO, abs_le]; constructor <;> linarith

lemma div_sq_eq_mul (x a b : ℝ) (h : a = 0 → x = 0) :
    x / b ^ 2 = x / a ^ 2 * (a / b) ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [h rfl]
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · field_simp

lemma tendsto_errO : Tendsto (fun m : ℕ ↦ errO m / (m : ℝ) ^ 2) atTop (𝓝 0) := by
  have hΦ : Tendsto (fun m : ℕ ↦ PhiAll m / (m : ℝ) ^ 2) atTop (𝓝 (3 / π ^ 2)) :=
    tendsto_sum_totient
  have hu : Tendsto (fun m : ℕ ↦ ((m / 2 : ℕ) : ℝ) / m) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_div_div (a := 2) (by norm_num)
  have hΦ2 : Tendsto (fun m : ℕ ↦ PhiAll (m / 2) / ((m / 2 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (3 / π ^ 2)) := hΦ.comp (Nat.tendsto_div_const_atTop (by norm_num))
  have hlim := (hΦ.sub ((hΦ2.mul (hu.pow 2)).const_mul 2)).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (hu.pow 2)).const_mul (2 / π ^ 2))
  have e : 3 / π ^ 2 - 2 * (3 / π ^ 2 * (1 / 2) ^ 2) - 2 / π ^ 2 * (1 - (1 / 2) ^ 2) = 0 := by
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [errO, sub_div, sub_div, mul_div_assoc,
    div_sq_eq_mul (PhiAll (m / 2)) ((m / 2 : ℕ) : ℝ) (m : ℝ) fun h ↦ by
      rw [show m / 2 = 0 by exact_mod_cast h, PhiAll_zero]]
  field_simp

/-- `Σ_{d ≤ n, d odd} φ(d) / n² → 2/π²`. -/
theorem tendsto_PhiO : Tendsto (fun n : ℕ ↦ PhiO n / (n : ℝ) ^ 2) atTop (𝓝 (2 / π ^ 2)) := by
  set h : ℕ → ℝ := fun n ↦ PhiO n - 2 / π ^ 2 * (n : ℝ) ^ 2
  have hrec : ∀ n, h n = errO n + h (n / 2) := fun n ↦ by
    simp only [h, errO]; rw [PhiO_rec n]; ring
  have hunroll : ∀ J n, h n = ∑ j ∈ range J, errO (n / 2 ^ j) + h (n / 2 ^ J) := by
    intro J
    induction J with
    | zero => intro n; simp
    | succ J ih =>
      intro n
      rw [ih n, hrec (n / 2 ^ J), sum_range_succ, Nat.div_div_eq_div_mul, ← pow_succ]
      ring
  have hz : ∀ n j, n < j → n / 2 ^ j = 0 := fun n j hj ↦
    Nat.div_eq_of_lt ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) hj))
  have hsum : ∀ n, h n = ∑ j ∈ range (n + 1), errO (n / 2 ^ j) := fun n ↦ by
    rw [hunroll (n + 1) n, hz n (n + 1) (by omega)]
    simp [h, PhiO_zero]
  set F : ℕ → ℕ → ℝ := fun n j ↦ errO (n / 2 ^ j) / (n : ℝ) ^ 2
  have hF : ∀ n, ∑' j, F n j = h n / (n : ℝ) ^ 2 := by
    intro n
    rw [tsum_eq_sum (s := range (n + 1)) fun j hj ↦ by
      simp only [F]
      rw [hz n j (by simp only [mem_range] at hj; omega), errO_zero, zero_div], hsum n, sum_div]
  have hlim : Tendsto (fun n ↦ ∑' j, F n j) atTop (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ ↦ 4 * (1 / 4 : ℝ) ^ j)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4) (fun j ↦ ?_) ?_
    · have hpos : 0 < 2 ^ j := by positivity
      have hu := tendsto_div_div hpos
      have he := tendsto_errO.comp (Nat.tendsto_div_const_atTop hpos.ne')
      have := he.mul (hu.pow 2)
      rw [zero_mul] at this
      refine this.congr fun n ↦ ?_
      simp only [Function.comp_apply, F]
      rw [div_sq_eq_mul (errO (n / 2 ^ j)) ((n / 2 ^ j : ℕ) : ℝ) (n : ℝ) fun h0 ↦ by
        rw [show n / 2 ^ j = 0 by exact_mod_cast h0, errO_zero]]
    · refine Eventually.of_forall fun n j ↦ ?_
      simp only [F, norm_div, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hm : ((n / 2 ^ j : ℕ) : ℝ) * 2 ^ j ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n (2 ^ j)
      have hm2 : ((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 4 ^ j ≤ (n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hm 2
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul] at this
        norm_num at this
        exact this
      rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2), div_le_iff₀ (by positivity)]
      have := abs_errO_le (n / 2 ^ j)
      have e : (1 / 4 : ℝ) ^ j * 4 ^ j = 1 := by rw [← mul_pow]; norm_num
      calc |errO (n / 2 ^ j)| ≤ 4 * ((n / 2 ^ j : ℕ) : ℝ) ^ 2 := this
        _ = 4 * (1 / 4 : ℝ) ^ j * (((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 4 ^ j) := by
            rw [show 4 * (1 / 4 : ℝ) ^ j * (((n / 2 ^ j : ℕ) : ℝ) ^ 2 * 4 ^ j) =
              4 * ((n / 2 ^ j : ℕ) : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ j * 4 ^ j) by ring, e, mul_one]
        _ ≤ 4 * (1 / 4 : ℝ) ^ j * (n : ℝ) ^ 2 := by gcongr
  rw [tsum_zero] at hlim
  have := hlim.add_const (2 / π ^ 2)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hF]
  simp only [h]
  field_simp
  ring

end MockTheta.V239
