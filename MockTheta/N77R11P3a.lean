module

public import MockTheta.N77R10T322
public import MockTheta.N74KP102
public import QSeries.Analytic.RootPochTwoSided
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tools for v281 Lemma P391 (3)

On the sector `|arg t| ≤ 45°`, `z = t/|t|`, `p = e(h/k)e^{−t}` (`k` odd, `gcd(h, k) = 1`):

* `n77_r11_norm_one_sub_exp_le`: `|1 − e^{−w}| ≤ |w|` for `Re w ≥ 0`;
* `n77_r11_g_ge`: `g₁(z, b) = −∫₀^b log|1 − e^{−uz}| du ≥ 1/4` for `b ≥ 1/2`, `Re z ≥ 7/10`;
* `n77_r11_gap`: `|1 − ωe^{−s}| ≥ c > 0` for the `k`-th roots `ω = ζ^{2j} ≠ 1` and all `s` with
  `|Im s| ≤ Re s` (compactness);
* `n77_r11_log_poch_le`: `log|(p; p²)_n| ≤ (1/k)·log|Π_{i<n}(1 − e^{−(2i+1)kt})| +
  (2/c)·log(1/(1 − |p|))` uniformly in `n`, from the series of `−log(1 − ·)`: the terms with
  `k ∣ d` give the product at the real cusp, the others are bounded by the gap.
-/

open Complex Finset Filter Topology QSeries.Modular MockTheta.N74 MeasureTheory
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-! ### Elementary bounds -/

/-- `|1 − e^{−w}| ≤ |w|` for `Re w ≥ 0`. -/
lemma n77_r11_norm_one_sub_exp_le {w : ℂ} (hw : 0 ≤ w.re) : ‖1 - cexp (-w)‖ ≤ ‖w‖ := by
  have hs : Convex ℝ {v : ℂ | 0 ≤ v.re} := convex_halfSpace_ge (f := Complex.reLm)
    Complex.reLm.isLinear 0
  have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun v : ℂ ↦ cexp (-v)) (C := 1)
    (fun v _ ↦ by fun_prop) (fun v hv ↦ by
      have : deriv (fun v : ℂ ↦ cexp (-v)) v = -cexp (-v) := by
        have := ((hasDerivAt_id v).neg.cexp)
        simpa using this.deriv
      rw [this, norm_neg, Complex.norm_exp, neg_re, Real.exp_le_one_iff]
      simp only [Set.mem_ofPred_eq] at hv; linarith)
    (show (0 : ℂ) ∈ {v : ℂ | 0 ≤ v.re} by simp) hw
  simpa [norm_sub_rev] using h

/-- `|1 − e^{−w}| ≤ |w| + |w|²` for `|w| ≤ 1`. -/
lemma n77_r11_norm_one_sub_exp_le_sq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖1 - cexp (-w)‖ ≤ ‖w‖ + ‖w‖ ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h
  have : 1 - cexp (-w) = -(cexp (-w) - 1 - -w) + w := by ring
  rw [this]
  calc _ ≤ ‖-(cexp (-w) - 1 - -w)‖ + ‖w‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_neg]; linarith

/-! ### The integral `g₁` -/

/-- **`g₁(z, b) ≥ 1/4` for `b ≥ 1/2`**, `|z| = 1`, `Re z ≥ 7/10`. -/
lemma n77_r11_g_ge {z : ℂ} (hz1 : ‖z‖ = 1) (hz : 7 / 10 ≤ z.re) {b : ℝ} (hb : 1 / 2 ≤ b) :
    1 / 4 ≤ n74_k_gη 1 z b := by
  have hz0 : 0 < z.re := by linarith
  set f : ℝ → ℝ := fun u ↦ Real.log ‖1 - 1 * cexp (-(u * z))‖ with hf
  have hfi : ∀ b, 0 ≤ b → IntervalIntegrable f volume 0 b := fun b hb ↦
    n74_k_intble_re (by simp) hz0 hb
  -- pointwise bounds
  have hpos : ∀ u : ℝ, 0 < u → 0 < ‖1 - 1 * cexp (-(u * z))‖ := fun u hu ↦ by
    rw [norm_pos_iff]
    exact slitPlane_ne_zero (n74_k_slit (n74_k_norm_w_lt (by simp) hz0 hu))
  have hlog : ∀ u : ℝ, 0 < u → f u ≤ Real.log u := fun u hu ↦ by
    simp only [hf]
    apply Real.log_le_log (hpos u hu)
    rw [one_mul]
    have h1 := n77_r11_norm_one_sub_exp_le (w := u * z) (by
      rw [show (u : ℂ) * z = (u : ℂ) * z from rfl, Complex.re_ofReal_mul]; positivity)
    rwa [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg hu.le] at h1
  have hexp : ∀ u : ℝ, 0 < u → f u ≤ Real.exp (-(7 / 10 * u)) := fun u hu ↦ by
    simp only [hf, one_mul]
    have hn : ‖1 - cexp (-(u * z))‖ ≤ 1 + Real.exp (-(7 / 10 * u)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_exp]
      gcongr
      simp only [neg_re, Complex.re_ofReal_mul]
      nlinarith
    calc Real.log ‖1 - cexp (-(u * z))‖ ≤ Real.log (1 + Real.exp (-(7 / 10 * u))) :=
          Real.log_le_log (by simpa using hpos u hu) hn
      _ ≤ _ := by have := Real.log_le_sub_one_of_pos (by positivity :
            0 < 1 + Real.exp (-(7 / 10 * u))); linarith
  have hb0 : 0 ≤ b := by linarith
  rw [n74_k_gη]
  -- `∫₀^b f ≤ −1/4`
  suffices H : ∫ u in (0 : ℝ)..b, f u ≤ -(1 / 4) by simp only [hf] at H; linarith
  rcases le_or_gt b 1 with hb1 | hb1
  · calc ∫ u in (0 : ℝ)..b, f u ≤ ∫ u in (0 : ℝ)..b, Real.log u :=
          intervalIntegral.integral_mono_on_of_le_Ioo hb0 (hfi b hb0)
            intervalIntegral.intervalIntegrable_log'
            (fun u hu ↦ hlog u hu.1)
      _ = b * Real.log b - b := by rw [integral_log]; simp
      _ ≤ -(1 / 4) := by
          have : Real.log b ≤ 0 := Real.log_nonpos hb0 hb1
          nlinarith
  · have hi1b : IntervalIntegrable f volume 1 b := (hfi 1 zero_le_one).symm.trans (hfi b hb0)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 1 zero_le_one) hi1b]
    have h1 : ∫ u in (0 : ℝ)..1, f u ≤ -1 := by
      calc ∫ u in (0 : ℝ)..1, f u ≤ ∫ u in (0 : ℝ)..1, Real.log u :=
            intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hfi 1 zero_le_one)
              intervalIntegral.intervalIntegrable_log' (fun u hu ↦ hlog u hu.1)
        _ = -1 := by rw [integral_log]; simp
    have h2 : ∫ u in (1 : ℝ)..b, f u ≤ ∫ u in (1 : ℝ)..b, Real.exp (-(7 / 10 * u)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hb1.le hi1b
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(7 / 10 * u))).intervalIntegrable _ _)
        (fun u hu ↦ hexp u (by linarith [hu.1]))
    have h3 : ∫ u in (1 : ℝ)..b, Real.exp (-(7 / 10 * u)) ≤ 5 / 7 := by
      have e : ∫ u in (1 : ℝ)..b, Real.exp (-(7 / 10 * u)) =
          (-(10 / 7) * Real.exp (-(7 / 10 * b))) - (-(10 / 7) * Real.exp (-(7 / 10 * 1))) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u ↦ -(10 / 7) * Real.exp (-(7 / 10 * u))) (fun u _ ↦ ?_)
          ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(7 / 10 * u))).intervalIntegrable _ _)
        have := (((hasDerivAt_id u).const_mul (7 / 10)).neg.exp.const_mul (-(10 / 7)))
        convert this using 1
        · funext y; simp
        · simp only [Pi.neg_apply, id]; ring
      rw [e]
      have h7 : Real.exp (-(7 / 10)) ≤ 1 / 2 := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_le_exp, one_div,
          Real.log_inv]
        have := Real.log_two_lt_d9; linarith
      have := Real.exp_pos (-(7 / 10 * b))
      rw [mul_one]; linarith
    linarith

/-! ### The gap at the roots of unity -/

/-- `|1 − ωe^{−s}| ≥ c > 0` on the sector `|Im s| ≤ Re s` for `|ω| = 1`, `ω ≠ 1`. -/
lemma n77_r11_gap1 {ω : ℂ} (hω1 : ‖ω‖ = 1) (hω : ω ≠ 1) :
    ∃ c > 0, ∀ s : ℂ, |s.im| ≤ s.re → c ≤ ‖1 - ω * cexp (-s)‖ := by
  set K : Set ℂ := {s | |s.im| ≤ s.re ∧ s.re ≤ 1}
  have hKc : IsClosed K :=
    (isClosed_le (continuous_abs.comp Complex.continuous_im) Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun s hs ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨h1, h2⟩ := hs
    have := Complex.norm_le_abs_re_add_abs_im s
    have : |s.re| ≤ 1 := abs_le.2 ⟨by linarith [abs_nonneg s.im], h2⟩
    linarith
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn ⟨0, by simp [K]⟩
    (f := fun s ↦ ‖1 - ω * cexp (-s)‖) (by fun_prop)
  have hpos : 0 < ‖1 - ω * cexp (-s₀)‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro he
    have h1 : ‖ω * cexp (-s₀)‖ = 1 := by rw [← he, norm_one]
    rw [norm_mul, hω1, one_mul, Complex.norm_exp, neg_re, Real.exp_eq_one_iff] at h1
    have hre : s₀.re = 0 := by linarith
    have him : s₀.im = 0 := abs_nonpos_iff.1 (hre ▸ hs₀.1)
    have : s₀ = 0 := Complex.ext hre him
    rw [this, neg_zero, Complex.exp_zero, mul_one] at he
    exact hω he.symm
  refine ⟨min ‖1 - ω * cexp (-s₀)‖ (1 - Real.exp (-1)), lt_min hpos (by
    have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0); linarith), fun s hs ↦ ?_⟩
  rcases le_or_gt s.re 1 with h1 | h1
  · exact (min_le_left _ _).trans (hmin ⟨hs, h1⟩)
  · refine (min_le_right _ _).trans ?_
    have := norm_sub_norm_le 1 (ω * cexp (-s))
    rw [norm_one, norm_mul, hω1, one_mul, Complex.norm_exp, neg_re] at this
    have : Real.exp (-s.re) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma n77_r11_qOf_eq_one {m : ℤ} {k : ℕ} (hk : k ≠ 0) (h : qOf ((m : ℂ) / k) = 1) :
    (k : ℤ) ∣ m := by
  rw [qOf, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp at hn
  exact ⟨n, by exact_mod_cast hn⟩

/-- `ζ^{2d} ≠ 1` for `k ∤ d`, `ζ = e(h/k)`, `k` odd, `gcd(h, k) = 1`. -/
lemma n77_r11_zeta_pow_ne {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {d : ℕ}
    (hd : ¬ k ∣ d) : qOf ((h : ℂ) / k) ^ (2 * d) ≠ 1 := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  intro he
  rw [qOf_div_pow] at he
  have h1 := n77_r11_qOf_eq_one hk0 he
  have h2 : (k : ℤ) ∣ (2 * d : ℕ) := by
    have : IsCoprime (k : ℤ) h := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hc
    exact this.dvd_of_dvd_mul_left (by exact_mod_cast h1)
  have h3 : k ∣ 2 * d := by exact_mod_cast h2
  exact hd ((Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.Coprime.symm ((Nat.coprime_two_left).2 hk)) h3))

lemma n77_r11_re_nat_mul (m : ℕ) (t : ℂ) : ((m : ℂ) * t).re = m * t.re := by
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]

lemma n77_r11_sec_nat (m : ℕ) {t : ℂ} (ht : |t.im| ≤ t.re) :
    |((m : ℂ) * t).im| ≤ ((m : ℂ) * t).re := by
  rw [n77_r11_re_nat_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

/-- **The gap**, uniformly over the `k`-th roots `ζ^{2d} ≠ 1`. -/
lemma n77_r11_gap {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ c > 0, ∀ d : ℕ, ¬ k ∣ d → ∀ s : ℂ, |s.im| ≤ s.re →
      c ≤ ‖1 - qOf ((h : ℂ) / k) ^ (2 * d) * cexp (-s)‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  set ζ := qOf ((h : ℂ) / k)
  have hζ1 : ‖ζ‖ = 1 := by
    change ‖qOf ((h : ℂ) / k)‖ = 1
    rw [show ((h : ℂ) / k) = (((h : ℝ) / k : ℝ) : ℂ) by push_cast; ring]
    exact norm_qOf_ofReal _
  have hζk : ζ ^ k = 1 := by
    rw [qOf_pow, show (k : ℂ) * ((h : ℂ) / k) = (h : ℂ) by field_simp]; exact qOf_int h
  have H : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ (¬ k ∣ j → ∀ s : ℂ, |s.im| ≤ s.re →
      c ≤ ‖1 - ζ ^ (2 * j) * cexp (-s)‖) := by
    intro j
    by_cases hj : k ∣ j
    · exact ⟨1, one_pos, fun h' ↦ absurd hj h'⟩
    · obtain ⟨c, hc0, hc⟩ := n77_r11_gap1 (ω := ζ ^ (2 * j)) (by rw [norm_pow, hζ1, one_pow])
        (n77_r11_zeta_pow_ne hk hc hj)
      exact ⟨c, hc0, fun _ ↦ hc⟩
  choose c hc0 hcb using H
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image (range k) c ⟨0, by simp; omega⟩
  refine ⟨c j₀, hc0 j₀, fun d hd s hs ↦ ?_⟩
  have hmod : ζ ^ (2 * d) = ζ ^ (2 * (d % k)) := by
    have e : 2 * d = 2 * (d % k) + k * (2 * (d / k)) := by linarith [Nat.mod_add_div d k]
    rw [e, pow_add, pow_mul ζ k, hζk, one_pow, mul_one]
  rw [hmod]
  exact (hj₀ (d % k) (by simp only [mem_range]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hk0))).trans
    (hcb (d % k) (by rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod, ← Nat.dvd_iff_mod_eq_zero]) s hs)

/-! ### The series of `log|Π(1 − aᵢ)|` -/

lemma n77_r11_hasSum_log (a : ℕ → ℂ) (n : ℕ) (ha : ∀ i ∈ range n, ‖a i‖ < 1) :
    HasSum (fun d : ℕ ↦ ((∑ i ∈ range n, a i ^ d) / d).re)
      (-Real.log ‖∏ i ∈ range n, (1 - a i)‖) := by
  have h1 : HasSum (fun d : ℕ ↦ ∑ i ∈ range n, a i ^ d / d)
      (∑ i ∈ range n, -Complex.log (1 - a i)) :=
    hasSum_sum fun i hi ↦ hasSum_taylorSeries_neg_log (ha i hi)
  have h2 := Complex.reCLM.hasSum h1
  simp only [Complex.reCLM_apply] at h2
  have hne : ∀ i ∈ range n, ‖1 - a i‖ ≠ 0 := fun i hi ↦ by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro he; have := ha i hi; rw [← he, norm_one] at this; exact lt_irrefl _ this
  convert h2 using 1
  · funext d; rw [sum_div]
  · rw [Complex.re_sum, norm_prod, Real.log_prod hne, ← sum_neg_distrib]
    congr 1; funext i
    rw [Complex.neg_re, Complex.log_re]

/-! ### `log|(p; p²)_n|` against the real cusp -/

/-- **`log|(p; p²)_n| ≤ (1/k)log|Π_{i<n}(1 − e^{−(2i+1)kt})| + (2/c)log(1/(1 − |p|))`**, uniformly
in `n` and in the sector. -/
lemma n77_r11_log_poch_le {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ c > 0, ∀ t : ℂ, n77_r10_Sec t → ∀ n : ℕ,
      Real.log ‖qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) n‖ ≤
        Real.log ‖∏ i ∈ range n, (1 - cexp (-((((2 * i + 1) * k : ℕ) : ℂ) * t)))‖ / k +
          2 / c * (-Real.log (1 - ‖cuspQ h k t‖)) := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨c, hc0, hgap⟩ := n77_r11_gap hk hc
  refine ⟨c, hc0, fun t ht n ↦ ?_⟩
  have hre := n77_r10_Sec_re ht
  set ζ := qOf ((h : ℂ) / k) with hζ
  have hζk : ζ ^ k = 1 := by
    rw [hζ, qOf_pow, show (k : ℂ) * ((h : ℂ) / k) = (h : ℂ) by field_simp]; exact qOf_int h
  set p := cuspQ h k t with hpdef
  have hp1 : ‖p‖ < 1 := norm_cuspQ_lt_one h k hre
  set a : ℕ → ℂ := fun i ↦ p * (p ^ 2) ^ i with ha
  set a' : ℕ → ℂ := fun i ↦ cexp (-((((2 * i + 1) * k : ℕ) : ℂ) * t)) with ha'
  have hapow : ∀ i d : ℕ, a i ^ d = p ^ d * (p ^ (2 * d)) ^ i := fun i d ↦ by
    simp only [ha]; ring
  have hF := n77_r11_hasSum_log a n (fun i _ ↦ by
    simp only [ha]; rw [norm_mul, norm_pow, norm_pow]
    have hle : (‖p‖ ^ 2) ^ i ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hp1.le)
    calc ‖p‖ * (‖p‖ ^ 2) ^ i ≤ ‖p‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hp1)
  have hF' := n77_r11_hasSum_log a' n (fun i _ ↦ by
    simp only [ha']; rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_re, n77_r11_re_nat_mul]
    have : (0 : ℝ) < ((2 * i + 1) * k : ℕ) := by positivity
    nlinarith)
  have hq : qPochhammer p (p ^ 2) n = ∏ i ∈ range n, (1 - a i) := rfl
  rw [hq]
  set L := Real.log ‖∏ i ∈ range n, (1 - a i)‖
  set L' := Real.log ‖∏ i ∈ range n, (1 - a' i)‖
  set F : ℕ → ℝ := fun d ↦ ((∑ i ∈ range n, a i ^ d) / d).re with hFdef
  set G : ℕ → ℝ := fun d ↦ if k ∣ d then F d else 0 with hGdef
  have hkey : ∀ d : ℕ, F (k * d) = ((∑ i ∈ range n, a' i ^ d) / d).re / k := fun d ↦ by
    simp only [hFdef]
    have e : ∀ i, a i ^ (k * d) = a' i ^ d := fun i ↦ by
      simp only [ha, ha']
      rw [show p * (p ^ 2) ^ i = p ^ (2 * i + 1) by ring, ← pow_mul, hpdef, cuspQ_pow,
        show (2 * i + 1) * (k * d) = k * ((2 * i + 1) * d) by ring, pow_mul, hζk, one_pow,
        one_mul, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp only [e]
    rw [show (((k * d : ℕ) : ℂ)) = (d : ℂ) * ((k : ℝ) : ℂ) by push_cast; ring, ← div_div,
      Complex.div_ofReal_re]
  have hG : HasSum G (-L' / k) := by
    have h1 : HasSum (fun d ↦ G (k * d)) (-L' / k) := by
      have := hF'.div_const (k : ℝ)
      convert this using 1
      funext d
      simp only [hGdef, dvd_mul_right, ite_true, hkey]
    refine (Function.Injective.hasSum_iff (g := fun d ↦ k * d)
      (fun x y hxy ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) hxy) ?_).1 h1
    intro x hx
    have hnd : ¬ k ∣ x := by rintro ⟨y, rfl⟩; exact hx ⟨y, rfl⟩
    simp only [hGdef, hnd, ite_false]
  have hH := hF.sub hG
  set B : ℕ → ℝ := fun d ↦ 2 / c * (‖p‖ ^ d / d) with hBdef
  have hB : HasSum B (2 / c * (-Real.log (1 - ‖p‖))) := by
    have h1 := Complex.reCLM.hasSum (hasSum_taylorSeries_neg_log (z := (‖p‖ : ℂ))
      (by rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]))
    simp only [Complex.reCLM_apply] at h1
    have h2 : (-Complex.log (1 - (‖p‖ : ℂ))).re = -Real.log (1 - ‖p‖) := by
      rw [Complex.neg_re, show (1 : ℂ) - (‖p‖ : ℂ) = ((1 - ‖p‖ : ℝ) : ℂ) by push_cast; ring,
        Complex.log_ofReal_re]
    rw [h2] at h1
    refine (h1.mul_left (2 / c)).congr_fun ?_
    intro d
    simp only [hBdef]
    congr 1
    rw [show ((‖p‖ : ℂ) ^ d / (d : ℂ)) = (((‖p‖ ^ d / d : ℝ)) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hbd : ∀ d : ℕ, -(F d - G d) ≤ B d := by
    intro d
    simp only [hGdef]
    split_ifs with hd
    · simp only [sub_self, neg_zero, hBdef]; positivity
    · rw [sub_zero]
      have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero k)
      have hgd : c ≤ ‖1 - p ^ (2 * d)‖ := by
        have := hgap d hd (((2 * d : ℕ) : ℂ) * t) (n77_r11_sec_nat _ ht.2)
        rwa [hpdef, cuspQ_pow]
      have hx1 : p ^ (2 * d) ≠ 1 := by
        intro he; rw [he, sub_self, norm_zero] at hgd; linarith
      have hsum : ∑ i ∈ range n, a i ^ d =
          p ^ d * ((p ^ (2 * d)) ^ n - 1) / (p ^ (2 * d) - 1) := by
        simp only [hapow, ← mul_sum, geom_sum_eq hx1]; ring
      have h1 : ‖(p ^ (2 * d)) ^ n - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow, norm_pow]
        have : (‖p‖ ^ (2 * d)) ^ n ≤ 1 := pow_le_one₀ (by positivity)
          (pow_le_one₀ (norm_nonneg _) hp1.le)
        linarith
      have h2 : c ≤ ‖p ^ (2 * d) - 1‖ := by rwa [← norm_neg, neg_sub]
      have hnorm : ‖∑ i ∈ range n, a i ^ d‖ ≤ ‖p‖ ^ d * (2 / c) := by
        rw [hsum, norm_div, norm_mul, norm_pow, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (hc0.trans_le h2) hc0]
        nlinarith
      calc -F d ≤ |F d| := neg_le_abs _
        _ ≤ ‖(∑ i ∈ range n, a i ^ d) / d‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i ∈ range n, a i ^ d‖ / d := by rw [norm_div, Complex.norm_natCast]
        _ ≤ ‖p‖ ^ d * (2 / c) / d := by gcongr
        _ = B d := by simp only [hBdef]; ring
  have := hasSum_le hbd hH.neg hB
  have e2 : -(-L - -L' / k) = L - L' / k := by ring
  rw [e2] at this
  simp only [a', L'] at this ⊢
  push_cast at this ⊢
  linarith

end MockTheta.N77
