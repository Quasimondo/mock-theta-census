module

public import MockTheta.Z8P300d
public import QSeries.Analytic.MidpointCauchy
public import QSeries.Analytic.RealBounds
import Mathlib.Tactic

/-!
# v231 Theorem 241 at `z = 1`: the sum over the blocks against an integral

`F(x) = Σ_{r<m} f_r(x)` (`z8_F`). With `T = m²t`, `X = Tx`:
`|f_r(x)| ≤ K·e^{Re U(X)/T}` for `Re X ≥ 0`, `|Im X| ≤ 1` (Lemma P300 (b)), and
`Re U(a + iy) ≤ π²/60 − (a − log φ)²/2 + 2y²`. In place of the summation formula P301 the
proof at `α = 0` compares `Σ_{1≤j≤J} F(j)` with `∫_{1/2}^{J+1/2} F` by the midpoint rule, the
second derivative bounded by Cauchy's estimate on discs of radius `T^{−1/2}` (radius `½` near
`x = 0`): the error is `O(T^{1/2}e^{π²/(60T)})`. The terms with `jT ≥ 2` are `O(e^{−j/4})`, and
the block `j = 0` is `O(1)`.
-/

@[expose] public section

open Complex Finset Metric
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 MockTheta.V189 QSeries.Analytic

/-- `F(x) = Σ_{r<m} f_r(x)`. -/
def z8_F (m : ℕ) (ζ : ℂ) (t : ℝ) (x : ℂ) : ℂ := ∑ r ∈ range m, z8_f m ζ t r x

lemma z8_differentiableOn_F {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) : DifferentiableOn ℂ (z8_F m ζ t) (z8_Om m) := by
  have : z8_F m ζ t = fun x ↦ ∑ r ∈ range m, z8_f m ζ t r x := rfl
  rw [this]
  exact DifferentiableOn.fun_sum fun r _ ↦ z8_differentiableOn_f hm hζ ht r

/-- `Re U(X) ≤ π²/60 − (Re X − log φ)²/2 + 2(Im X)²` for `|Im X| ≤ 1`. -/
lemma z8_re_U_bound {X : ℂ} (hX : |X.im| ≤ 1) :
    (z8_U X).re ≤ π ^ 2 / 60 - (X.re - z8_Xs) ^ 2 / 2 + 2 * X.im ^ 2 := by
  have h1 := z8_re_U_le X.re X.im hX
  rw [Complex.re_add_im] at h1
  have h2 := z8_re_U_real_le X.re
  linarith

lemma z8_U_zero : z8_U 0 = 0 := by
  have h1 : ‖-cexp (-(0 : ℂ))‖ ≤ 1 := by simp
  have h2 : -cexp (-(0 : ℂ)) ≠ 1 := by norm_num
  rw [z8_U, Li2c_eq_Li2 h1 h2]
  simp [z8_Li2_neg_one]

lemma z8_tri_succ' (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  obtain ⟨a, ha⟩ := Nat.even_mul_succ_self n
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [this, ha]; omega

lemma z8_T_cast (m : ℕ) (t : ℝ) : (m : ℂ) ^ 2 * t = (((m : ℝ) ^ 2 * t : ℝ) : ℂ) := by push_cast; rfl

/-- Lemma P300 (b) as a bound: `|f_r(x)| ≤ K e^{Re U(X)/T}`. -/
theorem z8_bound_f {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ r, r < m → ∀ x : ℂ,
      0 ≤ ((m : ℂ) ^ 2 * t * x).re → |((m : ℂ) ^ 2 * t * x).im| ≤ 1 →
      ‖z8_f m ζ t r x‖ ≤ K * Real.exp ((z8_U ((m : ℂ) ^ 2 * t * x)).re / ((m : ℝ) ^ 2 * t)) := by
  obtain ⟨C₁, hC₁⟩ := z8_P300b hodd hζ
  obtain ⟨Ca, hCa⟩ := z8_a_bound hodd hζ
  refine ⟨(|Ca| + 1) * Real.exp 1, 1 / (|C₁| + 1), by positivity, by positivity,
    fun t ht ht1 r hr x hXre hXim ↦ ?_⟩
  obtain ⟨E, hE, hf⟩ := hC₁ t ht r hr x hXre hXim
  rw [hf, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)).re =
      (z8_U ((m : ℂ) ^ 2 * t * x)).re / ((m : ℝ) ^ 2 * t) := by
    rw [z8_T_cast, Complex.div_ofReal_re]
  rw [h1]
  have h2 := hCa r hr _ hXre hXim
  have h3 : Real.exp E.re ≤ Real.exp 1 := by
    gcongr
    refine (Complex.re_le_norm E).trans (hE.trans ?_)
    rw [le_div_iff₀ (by positivity)] at ht1
    nlinarith [le_abs_self C₁, abs_nonneg C₁]
  have h4 : ‖z8_a m ζ r ((m : ℂ) ^ 2 * t * x)‖ ≤ |Ca| + 1 := by
    linarith [le_abs_self Ca]
  calc Real.exp _ * ‖z8_a m ζ r ((m : ℂ) ^ 2 * t * x)‖ * Real.exp E.re ≤
        Real.exp _ * (|Ca| + 1) * Real.exp 1 := by gcongr
    _ = _ := by ring

/-- The bound for `F = Σ_r f_r` at `x = w` in terms of `Re w`, `Im w`. -/
theorem z8_bound_F {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ w : ℂ, 0 ≤ w.re →
      (m : ℝ) ^ 2 * t * |w.im| ≤ 1 →
      ‖z8_F m ζ t w‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * w.re - z8_Xs) ^ 2 / 2 +
        2 * ((m : ℝ) ^ 2 * t * w.im) ^ 2) / ((m : ℝ) ^ 2 * t)) := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z8_bound_f hodd hζ
  refine ⟨m * K, t₁, by have := hodd.pos; positivity, ht₁, fun t ht ht1 w hw hwi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by have := hodd.pos; positivity
  have hX : (m : ℂ) ^ 2 * t * w = (T : ℂ) * w := by rw [hT]; push_cast; ring
  have hre : ((m : ℂ) ^ 2 * t * w).re = T * w.re := by rw [hX, re_ofReal_mul]
  have him : ((m : ℂ) ^ 2 * t * w).im = T * w.im := by rw [hX, im_ofReal_mul]
  have hXim : |((m : ℂ) ^ 2 * t * w).im| ≤ 1 := by
    rw [him, abs_mul, abs_of_pos hT0]; exact hwi
  have hXre : 0 ≤ ((m : ℂ) ^ 2 * t * w).re := by rw [hre]; positivity
  have hU := z8_re_U_bound hXim
  rw [hre, him] at hU
  calc ‖z8_F m ζ t w‖ ≤ ∑ r ∈ range m, ‖z8_f m ζ t r w‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range m, K * Real.exp ((π ^ 2 / 60 - (T * w.re - z8_Xs) ^ 2 / 2 +
          2 * (T * w.im) ^ 2) / T) := by
        refine sum_le_sum fun r hr ↦ (hb t ht ht1 r (mem_range.1 hr) w hXre hXim).trans ?_
        gcongr
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- `|B|/s − 4 ≤ A²/(2s²)` when `|A − B| ≤ 2s`. -/
lemma z8_aux_sq {s A B : ℝ} (hs : 0 < s) (h : |A - B| ≤ 2 * s) :
    |B| / s - 4 ≤ A ^ 2 / (2 * s ^ 2) := by
  have h0 : 0 ≤ A ^ 2 / (2 * s ^ 2) := by positivity
  rcases le_or_gt |B| (2 * s) with hB | hB
  · have : |B| / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
    linarith
  · have hA : |B| - 2 * s ≤ |A| := by
      have := abs_sub_abs_le_abs_sub B A
      rw [abs_sub_comm] at this; linarith
    have hA2 : (|B| - 2 * s) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs A]; exact pow_le_pow_left₀ (by linarith) hA 2
    set e := (|B| - 2 * s) / s
    have he : |B| / s = e + 2 := by simp only [e]; field_simp; ring
    have h1 : e ^ 2 / 2 ≤ A ^ 2 / (2 * s ^ 2) := by
      simp only [e]; rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      calc (|B| - 2 * s) ^ 2 / (s ^ 2 * 2) * (2 * s ^ 2) = (|B| - 2 * s) ^ 2 := by field_simp
        _ ≤ A ^ 2 := hA2
    nlinarith [sq_nonneg (e - 1)]

/-- Region `jT ≥ 1/8`: the midpoint error on `[j − ½, j + ½]`, radius `T^{−1/2}`. -/
theorem z8_mid_B {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {K t₁ : ℝ}
    (hK : 0 < K)
    (hb : ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ w : ℂ, 0 ≤ w.re → (m : ℝ) ^ 2 * t * |w.im| ≤ 1 →
      ‖z8_F m ζ t w‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * w.re - z8_Xs) ^ 2 / 2 +
        2 * ((m : ℝ) ^ 2 * t * w.im) ^ 2) / ((m : ℝ) ^ 2 * t)))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁) (hT : (m : ℝ) ^ 2 * t ≤ 1 / 400) {j : ℕ}
    (hj : 1 / 8 ≤ (m : ℝ) ^ 2 * t * j) :
    ‖(∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), z8_F m ζ t x) - z8_F m ζ t j‖ ≤
      (m : ℝ) ^ 2 * t * (K * Real.exp 7) * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) *
        Real.exp (-(√((m : ℝ) ^ 2 * t) * |(j : ℝ) - z8_Xs / ((m : ℝ) ^ 2 * t)|)) := by
  have hm := hodd.pos
  set T := (m : ℝ) ^ 2 * t with hTdef
  have hT0 : 0 < T := by positivity
  set s := √T with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hT0
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0.le
  have hs1 : s ≤ 1 / 20 := by
    rw [hsdef, show (1 / 20 : ℝ) = √(1 / 400) by
      rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  set M := K * Real.exp 7 * Real.exp (π ^ 2 / 60 / T) * Real.exp (-(s * |(j : ℝ) - z8_Xs / T|))
  have hjr : 1 / s + 1 / 2 ≤ j := by
    have h1 : 1 / (8 * T) ≤ j := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1 / s + 1 / 2 ≤ 1 / (8 * T) := by
      rw [← hs2, div_add_div _ _ hs0.ne' (by norm_num), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
  have key := norm_integral_sub_le_midpoint (z8_isOpen_Om m)
    (z8_differentiableOn_F hm hζ.pow_eq_one ht) (c := j) (r := 1 / s) (M := M)
    (by positivity) ?_ ?_
  · refine key.trans_eq ?_
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, hs2]
    simp only [M]; ring
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_re_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re, abs_le] at this
    change -(1 / (2 * (m : ℝ))) < w.re
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - j)).trans hw
    have him := (Complex.abs_im_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re] at hre
    rw [sub_im, natCast_im, sub_zero] at him
    have hwre : 0 ≤ w.re := by rw [abs_le] at hre; linarith
    have hTim : T * |w.im| ≤ s + s ^ 2 / 2 := by
      calc T * |w.im| ≤ T * (1 / s + 1 / 2) := by gcongr
        _ = s + s ^ 2 / 2 := by rw [← hs2]; field_simp
    have hTim1 : T * |w.im| ≤ 1 := by nlinarith
    refine (hb t ht ht1 w hwre hTim1).trans ?_
    simp only [M]
    rw [← hTdef, mul_assoc K, mul_assoc K]
    gcongr K * ?_
    rw [← Real.exp_add, ← Real.exp_add]
    gcongr
    -- the exponent
    have e1 : 2 * (T * w.im) ^ 2 / T ≤ 3 := by
      have : (T * w.im) ^ 2 ≤ (s + s ^ 2 / 2) ^ 2 := by
        rw [← sq_abs, abs_mul, abs_of_pos hT0]
        exact pow_le_pow_left₀ (by positivity) hTim 2
      have h' : (s + s ^ 2 / 2) ^ 2 ≤ 3 / 2 * T := by rw [← hs2]; nlinarith
      rw [div_le_iff₀ hT0]
      linarith
    have e2 : |T * j - z8_Xs| / s - 4 ≤ (T * w.re - z8_Xs) ^ 2 / (2 * s ^ 2) := by
      refine z8_aux_sq hs0 ?_
      have : |T * w.re - T * j| ≤ s + s ^ 2 / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos hT0]
        calc T * |w.re - j| ≤ T * (1 / s + 1 / 2) := by gcongr
          _ = s + s ^ 2 / 2 := by rw [← hs2]; field_simp
      calc |T * w.re - z8_Xs - (T * j - z8_Xs)| = |T * w.re - T * j| := by ring_nf
        _ ≤ 2 * s := by nlinarith
    have e3 : |T * j - z8_Xs| / s = s * |(j : ℝ) - z8_Xs / T| := by
      rw [show T * j - z8_Xs = T * ((j : ℝ) - z8_Xs / T) by field_simp, abs_mul,
        abs_of_pos hT0, ← hs2]
      field_simp
    rw [e3, hs2] at e2
    have e4 : (π ^ 2 / 60 - (T * w.re - z8_Xs) ^ 2 / 2 + 2 * (T * w.im) ^ 2) / T =
        π ^ 2 / 60 / T - (T * w.re - z8_Xs) ^ 2 / (2 * T) + 2 * (T * w.im) ^ 2 / T := by
      field_simp
    rw [e4]
    linarith

/-- Region `jT ≤ 1/8`, `j ≥ 1`: the midpoint error, radius `½`. -/
theorem z8_mid_A {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {K t₁ : ℝ}
    (hK : 0 < K)
    (hb : ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ w : ℂ, 0 ≤ w.re → (m : ℝ) ^ 2 * t * |w.im| ≤ 1 →
      ‖z8_F m ζ t w‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * w.re - z8_Xs) ^ 2 / 2 +
        2 * ((m : ℝ) ^ 2 * t * w.im) ^ 2) / ((m : ℝ) ^ 2 * t)))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁) (hT : (m : ℝ) ^ 2 * t ≤ 1 / 400) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : (m : ℝ) ^ 2 * t * j ≤ 1 / 8) :
    ‖(∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), z8_F m ζ t x) - z8_F m ζ t j‖ ≤
      4 * (K * Real.exp 1) * Real.exp ((π ^ 2 / 60 - 1 / 32) / ((m : ℝ) ^ 2 * t)) := by
  have hm := hodd.pos
  set T := (m : ℝ) ^ 2 * t with hTdef
  have hT0 : 0 < T := by positivity
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have key := norm_integral_sub_le_midpoint (z8_isOpen_Om m)
    (z8_differentiableOn_F hm hζ.pow_eq_one ht) (c := j) (r := 1 / 2)
    (M := K * Real.exp 1 * Real.exp ((π ^ 2 / 60 - 1 / 32) / T)) (by norm_num) ?_ ?_
  · refine key.trans_eq ?_; ring
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_re_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re, abs_le] at this
    change -(1 / (2 * (m : ℝ))) < w.re
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - j)).trans hw
    have him := (Complex.abs_im_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re, abs_le] at hre
    rw [sub_im, natCast_im, sub_zero] at him
    have hwre : 0 ≤ w.re := by linarith
    have hTim : T * |w.im| ≤ T := by nlinarith
    refine (hb t ht ht1 w hwre (by linarith)).trans ?_
    rw [mul_assoc K]
    gcongr K * ?_
    rw [← Real.exp_add]
    gcongr
    have hX := z8_Xs_bounds
    have h1 : T * w.re ≤ 1 / 8 + T := by nlinarith
    have h2 : 0 ≤ T * w.re := by positivity
    have h3 : 1 / 16 ≤ (T * w.re - z8_Xs) ^ 2 := by nlinarith
    have h4 : (T * w.im) ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hT0]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    rw [← hTdef, div_le_iff₀ hT0, add_mul, div_mul_cancel₀ _ hT0.ne']
    nlinarith

lemma z8_norm_q {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t) :
    ‖ζ * cexp (-(t : ℂ))‖ < 1 := by
  have h1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ hm.ne'
  rw [norm_mul, h1, one_mul, Complex.norm_exp, neg_re, ofReal_re, Real.exp_lt_one_iff]
  linarith

/-- The terms `q^{n(n+1)/2}(−q;q)_n` are summable for `|q| < 1` (ratio test). -/
lemma z8_summable_terms {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * pochN q n := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hev := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : q ^ ((n + 1) * (n + 1 + 1) / 2) * pochN q (n + 1) =
      (q ^ (n + 1) * (1 + q ^ (n + 1))) * (q ^ (n * (n + 1) / 2) * pochN q n) := by
    rw [MockTheta.Z8.z8_tri_succ', pow_add, pochN, prod_range_succ, ← pochN]; ring
  rw [h1, norm_mul]
  gcongr
  have h2 : ‖q ^ (n + 1)‖ < 1 / 4 := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_succ n)).trans_lt (hN n hn)
  have h3 : ‖1 + q ^ (n + 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith
  rw [norm_mul]
  nlinarith [norm_nonneg (q ^ (n + 1))]

/-- Summation in blocks of `m`: `F(1; q) = Σ_{j ≥ 0} F(j)`. -/
theorem z8_hasSum_blocks {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) : HasSum (fun j : ℕ ↦ z8_F m ζ t j) (Fz 1 (ζ * cexp (-(t : ℂ)))) := by
  have hm := hodd.pos
  have : NeZero m := ⟨hm.ne'⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hs := z8_summable_terms (z8_norm_q hm hζ ht)
  have h1 : HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * pochN q n) (Fz 1 q) := by
    have : Fz 1 q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) * pochN q n := by simp [Fz]
    rw [this]; exact hs.hasSum
  replace h1 := (Nat.divModEquiv m).symm.hasSum_iff.mpr h1
  refine h1.prod_fiberwise fun j ↦ ?_
  have : z8_F m ζ t j = ∑ r : Fin m, (fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * pochN q n)
      ((Nat.divModEquiv m).symm (j, r)) := by
    rw [z8_F, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [z8_f_nat hodd hζ ht r.2 j]
    rfl
  rw [this]
  exact hasSum_fintype _

end MockTheta.Z8
