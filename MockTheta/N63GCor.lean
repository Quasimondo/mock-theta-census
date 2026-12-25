module

public import MockTheta.N63GGrow
public import MockTheta.N63GDec
public import MockTheta.N56T283
public import MockTheta.N51T15
public import MockTheta.N63D3
import Mathlib.Tactic

/-!
# v255 Corollary 115, v248 Corollary 112 and v252 Theorem 279 (3)

Notation of v254 §0 and `N53Base.lean`: `0 < a < 1`, `z = e^{2πia}`, `W = W(a) = N46.n46_W a`
(`Im W > 0`), `Π(a, X) = N53.n53_Pi a X`, `t = −2πi/X`, `P = N33.n33_P x` at `x = 1/X`,
`c_k^{int}(W; 0) = n63_g_cint N (Log W) k` and

  `s_k(W) = Σ_{i≤k} (1/6)^i/i!·c_{k−i}^{int}(W; 0)`  (`n63_g_s N W k`),

the coefficients of `s(W; t) = e^{t/6}Σ_k c_k^{int}(W; 0)t^k` (v248 Corollary 112).

* `n63_g_exp_mul`: `|e^{t/6}Σ_{k<N} c_k t^k − Σ_{k<N} s_k t^k| ≤ C|t|^N` for `|t| ≤ 1`;
* `n63_g_s_zero`, `n63_g_s_one`: `s₀ = 1`, `s₁ = (W + 1)(20W² + 9W + 2)/(12(2W + 1)³)`;
* `n63_g_core`: for `|Z| ≤ 1`, `|Y| ≤ 3` and real `X ≥ X₀`,
  `|−iPe^{−πia}I((a−1)/b) + iPe^{−πia}Z·I(a/b) + iPe^{−πia}Y·J(a/b) − Π·Σ_{k<N} s_k t^k|
  ≤ K·X^{−N}·|Π|` (`n63_g_grow`, `N51.n51_main15_eq`, v19 Theorem 7 `N51.n51_PI_bound`, Lemma J
  `N43.n43_lemmaJ`, and `|Π| = c·X^{1/2}e^{κ}`);
* `n63_g_cor115` (tagged): v255 Corollary 115 (odd `X`, `S_X = n50_t282_S X z`, decomposition
  `N53.n53_t284_one`);
* `n63_g_cor112` (tagged): v248 Corollary 112 (even `X = 2M`, `F = N51.n51_F a M`, v22 Theorem 14
  `N51.n51_thm14`);
* `n63_g_thm279_three` (tagged): v252 Theorem 279 (3), with `N63D3`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N46
  MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56

/-- `s_k(W) = Σ_{i≤k} (1/6)^i/i!·c_{k−i}^{int}(W; 0)`. -/
def n63_g_s (N : ℕ) (W : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), (1 / 6 : ℂ) ^ i / (i ! : ℂ) * n63_g_cint N (Complex.log W) (k - i)

/-! ### The factor `e^{t/6}` -/

/-- The Cauchy product, truncated. -/
lemma n63_g_cauchy (N : ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), g i (n - i) =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, if i + k < N then g i k else 0 := by
  have h1 : ∀ i k, (if i + k < N then g i k else 0) =
      ∑ n ∈ Finset.range N, if i + k = n then g i k else 0 := fun i k ↦ by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  simp only [h1]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  have h2 : ∀ i ∈ Finset.range N, (∑ k ∈ Finset.range N, if i + k = n then g i k else 0) =
      if i ≤ n then g i (n - i) else 0 := by
    intro i _
    by_cases hin : i ≤ n
    · rw [if_pos hin, Finset.sum_eq_single (n - i)]
      · rw [if_pos (by omega)]
      · intro k _ hk; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [if_neg hin]; exact Finset.sum_eq_zero fun k _ ↦ if_neg (by omega)
  rw [Finset.sum_comm, Finset.sum_congr rfl h2, ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- `|e^{t/6}Σ_{k<N} c_k t^k − Σ_{k<N} (Σ_{i≤k} (1/6)^i/i!·c_{k−i})t^k| ≤ C|t|^N`, `|t| ≤ 1`. -/
theorem n63_g_exp_mul (N : ℕ) (c : ℕ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖cexp (t / 6) * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
        (∑ i ∈ Finset.range (k + 1), (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c (k - i)) * t ^ k‖ ≤
        C * ‖t‖ ^ N := by
  set Sc : ℝ := ∑ k ∈ Finset.range N, ‖c k‖ with hSc
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Real.exp 1 * Sc + N * Sc, by positivity, fun t ht ↦ ?_⟩
  set E := ∑ i ∈ Finset.range N, (t / 6) ^ i / (i ! : ℂ) with hE
  have hT : ∀ k ∈ Finset.range N, ‖c k * t ^ k‖ ≤ ‖c k‖ := fun k _ ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  have hsum : ‖∑ k ∈ Finset.range N, c k * t ^ k‖ ≤ Sc :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hT)
  have h6 : ‖t / 6‖ ≤ ‖t‖ := by
    rw [norm_div]; simp only [Complex.norm_ofNat]; linarith [norm_nonneg t]
  have hexp : ‖cexp (t / 6) - E‖ ≤ ‖t‖ ^ N * Real.exp 1 := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp (t / 6) N).trans ?_
    gcongr; exact h6.trans ht
  -- the product of the truncations
  have hprod : E * ∑ k ∈ Finset.range N, c k * t ^ k = ∑ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N, (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c k * t ^ (i + k) := by
    rw [hE, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, pow_add]; simp only [one_div, inv_pow]; ring
  have hs : ∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1),
      (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c (k - i)) * t ^ k = ∑ i ∈ Finset.range N,
      ∑ k ∈ Finset.range N, if i + k < N then
        (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c k * t ^ (i + k) else 0 := by
    rw [← n63_g_cauchy N (fun i k ↦ (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c k * t ^ (i + k))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show i + (n - i) = n by omega]
  have hdiff : E * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1), (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c (k - i)) * t ^ k =
      ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, if i + k < N then 0 else
        (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c k * t ^ (i + k) := by
    rw [hprod, hs, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hbd : ‖E * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1), (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c (k - i)) * t ^ k‖ ≤
      N * Sc * ‖t‖ ^ N := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hi : ∀ i ∈ Finset.range N, ‖∑ k ∈ Finset.range N, if i + k < N then (0 : ℂ) else
        (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c k * t ^ (i + k)‖ ≤ Sc * ‖t‖ ^ N := by
      intro i _
      refine (norm_sum_le _ _).trans ?_
      rw [hSc, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hik
      · rw [norm_zero]; positivity
      · rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast]
        have h1 : ‖(1 / 6 : ℂ)‖ ^ i / (i ! : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast Nat.factorial_pos i)]
          have : ‖(1 / 6 : ℂ)‖ ≤ 1 := by norm_num
          calc ‖(1 / 6 : ℂ)‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) this
            _ ≤ _ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i)
        have h2 : ‖t‖ ^ (i + k) ≤ ‖t‖ ^ N :=
          pow_le_pow_of_le_one (norm_nonneg _) ht (by omega)
        calc ‖(1 / 6 : ℂ)‖ ^ i / (i ! : ℝ) * ‖c k‖ * ‖t‖ ^ (i + k) ≤ 1 * ‖c k‖ * ‖t‖ ^ N := by
              gcongr
          _ = _ := by ring
    refine (Finset.sum_le_sum hi).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring_nf; exact le_rfl
  have e : cexp (t / 6) * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
      (∑ i ∈ Finset.range (k + 1), (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c (k - i)) * t ^ k =
      (cexp (t / 6) - E) * ∑ k ∈ Finset.range N, c k * t ^ k +
      (E * ∑ k ∈ Finset.range N, c k * t ^ k - ∑ k ∈ Finset.range N,
        (∑ i ∈ Finset.range (k + 1), (1 / 6 : ℂ) ^ i / (i ! : ℂ) * c (k - i)) * t ^ k) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ ‖t‖ ^ N * Real.exp 1 * Sc + N * Sc * ‖t‖ ^ N := by
        gcongr
    _ = _ := by ring

lemma n63_g_cint_zero {N : ℕ} (hN : 1 ≤ N) (w : ℂ) : n63_g_cint N w 0 = 1 := by
  rw [n63_g_cint, lao_coeff_zero hN]
  have hA0 : n63_g_amp N 0 = fun _ ↦ 1 := funext (n63_g_amp_zero hN)
  simp [hA0]

lemma n63_g_s_zero {N : ℕ} (hN : 1 ≤ N) (W : ℂ) : n63_g_s N W 0 = 1 := by
  simp [n63_g_s, n63_g_cint_zero hN]

/-- `s₁ = c₁^{int}(W; 0) + 1/6 = (W + 1)(20W² + 9W + 2)/(12(2W + 1)³)` (v248 Corollary 112). -/
lemma n63_g_s_one {N : ℕ} (hN : 2 ≤ N) {W : ℂ} (hW0 : 0 < W.re ∨ W.im ≠ 0)
    (hW2 : 2 * W + 1 ≠ 0) :
    n63_g_s N W 1 = (W + 1) * (20 * W ^ 2 + 9 * W + 2) / (12 * (2 * W + 1) ^ 3) := by
  have h1 := (n63_g_thm271_two hN hW0 hW2).1
  have h0 := n63_g_cint_zero (N := N) (by omega) (Complex.log W)
  simp only [n63_g_s, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_zero, Nat.sub_self, pow_one,
    Nat.factorial_one, h1, h0]
  have h2' : W * 2 + 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-! ### The core estimate -/

lemma n63_g_M13_eq {a : ℝ} {W : ℂ} {x : ℝ} (hx : 0 < x) : n51_M13 a W x = n63_g_Mgrow a W x := by
  simp only [n51_M13, n63_g_Mgrow, n29_b_real hx, n51_V13, n51_gV, n51_t]

set_option maxHeartbeats 1000000 in
-- four terms estimated separately against `|Main|`
/-- **The core estimate**: for `|Z| ≤ 1`, `|Y| ≤ 3` and `0 < x ≤ x₀`, with `t = −2πix`,
`|−iPe^{−πia}I((a−1)/b) + iPe^{−πia}Z·I(a/b) + iPe^{−πia}Y·J(a/b) − Main·Σ_{k<N} s_k t^k|
≤ K·x^N·|Main|`, `Main = N51.n51_Main15 a W x`, `W = W(a)`. -/
theorem n63_g_core {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ K x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ → ∀ Z Y : ℂ, ‖Z‖ ≤ 1 → ‖Y‖ ≤ 3 →
      ‖-I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a - 1) / z9_b x) +
        I * n33_P x * cexp (-(π * I * a)) * Z * n29_FI (π / 18) x (a / z9_b x) +
        I * n33_P x * cexp (-(π * I * a)) * Y * n29_FJ (π / 18) x (a / z9_b x) -
        n51_Main15 a (n46_W a) x *
          ∑ k ∈ Finset.range N, n63_g_s N (n46_W a) k * (n51_t x) ^ k‖ ≤
        K * x ^ N * ‖n51_Main15 a (n46_W a) x‖ := by
  have hpi := Real.pi_pos
  set W := n46_W a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n46_W_eq]; congr 1; ring
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  obtain ⟨C1, x1, hx1, h1⟩ := n63_g_grow ha0 ha1 hW hWi (δ := π / 18) (by positivity)
    (by linarith) hN
  obtain ⟨C2, x2, hx2, h2⟩ := n51_PI_bound ha0 ha1 hW hWi
  obtain ⟨Cs, hCs0, hCs⟩ := n63_g_exp_mul N (fun k ↦ n63_g_cint N (Complex.log W) k)
  set Vol := n53_Vol a with hVol
  have hV : 0 < Vol := n53_vv_Vol_pos ha0 ha1
  set Q : ℝ := (N ! : ℝ) * (1 / (Vol / (2 * π))) ^ N with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h1i : 0 < (1 + W).im := by simp only [add_im, one_im, zero_add]; exact hWi
  have n1 : 1 + W ≠ 0 := fun h ↦ by rw [h] at h1i; simp at h1i
  have hW0 : W ≠ 0 := fun h ↦ by rw [h] at hWi; simp at hWi
  have n2 : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  set c := ‖1 + W‖ * Real.sqrt ‖W‖ / Real.sqrt (2 * ‖1 + 2 * W‖) with hc
  have hc0 : 0 < c := by
    have : 0 < ‖1 + 2 * W‖ := norm_pos_iff.2 n2
    have : 0 < ‖W‖ := norm_pos_iff.2 hW0
    have : 0 < ‖1 + W‖ := norm_pos_iff.2 n1
    positivity
  have hs : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  set J0 : ℝ := 3 * (1 / (2 * Real.sqrt 2 * Real.sin (π * a))) with hJ0
  have hJ00 : 0 ≤ J0 := by positivity
  refine ⟨|C1| + Cs * (2 * π) ^ N + |C2| * Q / c + J0 * Q / c,
    min (min x1 x2) (1 / (2 * π)), lt_min (lt_min hx1 hx2) (by positivity),
    fun x hx hxx Z Y hZ hY ↦ ?_⟩
  have hxa : x ≤ x1 := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxb : x ≤ x2 := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxp : x ≤ 1 / (2 * π) := hxx.trans (min_le_right _ _)
  have hx1' : x ≤ 1 := hxp.trans (by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three])
  have hmain := n51_main15_eq ha0 ha1 hW hWi hx
  rw [n63_g_M13_eq hx] at hmain
  set P := n33_P x
  set e := cexp (-(π * I * a)) with hedef
  set J := n29_FJ (π / 18) x (a / z9_b x)
  set I1 := n29_FI (π / 18) x ((a - 1) / z9_b x)
  set I2 := n29_FI (π / 18) x (a / z9_b x)
  set M13 := n63_g_Mgrow a W x
  set Mn := n51_Main15 a W x
  set t := n51_t x with ht
  set Sc := ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * t ^ k
  set Ss := ∑ k ∈ Finset.range N, n63_g_s N W k * t ^ k
  have he : ‖e‖ = 1 := by
    rw [hedef, show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hE6 : ‖cexp (t / 6)‖ = 1 := n51_norm_exp_t6 x
  have htn : ‖t‖ = 2 * π * x := n51_gm_t_norm hx
  have ht1 : ‖t‖ ≤ 1 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxp; linarith
  have hPM : ‖P * M13‖ = ‖Mn‖ := by
    have := congrArg norm hmain
    rw [norm_mul, norm_mul, norm_mul, norm_mul, he, hE6, norm_neg, norm_I] at this
    rw [norm_mul]; linarith
  -- `|Main| = c·√(1/x)·e^{Vol/(2πx)}`
  set F := Real.exp (Vol / (2 * π) * (1 / x)) with hF
  have hMn : ‖Mn‖ = c * Real.sqrt (1 / x) * F := by
    have := n51_norm_Main15 a hWi (X := 1 / x) (by positivity)
    rw [one_div_one_div, hWdef, n56_V13_im, neg_neg] at this
    exact this
  have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
  have hsq1 : 1 ≤ Real.sqrt (1 / x) := by
    rw [Real.one_le_sqrt]; rw [le_div_iff₀ hx]; linarith
  have hEQ : Real.exp (-(Vol / (2 * π) / x)) ≤ Q * x ^ N := by
    have := lao_exp_neg_le (a := Vol / (2 * π)) (T := x) (by positivity) hx N
    rw [hQ]; linarith
  have hEF : Real.exp (-(Vol / (2 * π) / x)) * F = 1 := by
    rw [hF, ← Real.exp_add]; rw [show -(Vol / (2 * π) / x) + Vol / (2 * π) * (1 / x) = 0 by ring]
    exact Real.exp_zero
  -- the four terms
  have dec : -I * P * e * I1 + I * P * e * Z * I2 + I * P * e * Y * J - Mn * Ss =
      (-I * P * e) * (I1 - M13 * Sc) + Mn * (cexp (t / 6) * Sc - Ss) +
      I * e * Z * (P * I2) + I * e * Y * (P * J) := by
    linear_combination Sc * hmain
  rw [dec]
  have T1 : ‖(-I * P * e) * (I1 - M13 * Sc)‖ ≤ |C1| * x ^ N * ‖Mn‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_I, he, ← hPM, norm_mul]
    have := h1 x hx hxa
    calc 1 * ‖P‖ * 1 * ‖I1 - M13 * Sc‖ ≤ ‖P‖ * (C1 * x ^ N * ‖M13‖) := by
          rw [one_mul, mul_one]; gcongr; exact this
      _ ≤ ‖P‖ * (|C1| * x ^ N * ‖M13‖) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  have T2 : ‖Mn * (cexp (t / 6) * Sc - Ss)‖ ≤ Cs * (2 * π) ^ N * x ^ N * ‖Mn‖ := by
    rw [norm_mul]
    have := hCs t ht1
    rw [htn, mul_pow] at this
    calc ‖Mn‖ * ‖cexp (t / 6) * Sc - Ss‖ ≤ ‖Mn‖ * (Cs * ((2 * π) ^ N * x ^ N)) := by
          gcongr; exact this
      _ = _ := by ring
  have hI2 := h2 x hx hxb
  have hImV : (n51_V13 a (Complex.log W)).im / (2 * π * x) = -(Vol / (2 * π) / x) := by
    rw [hWdef, n56_V13_im, ← hVol]; field_simp
  rw [hImV] at hI2
  have T3 : ‖I * e * Z * (P * I2)‖ ≤ |C2| * Q / c * x ^ N * ‖Mn‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, he]
    calc 1 * 1 * ‖Z‖ * ‖P * I2‖ ≤ 1 * 1 * 1 * (C2 * Real.sqrt (1 / x) *
          Real.exp (-(Vol / (2 * π) / x))) := by gcongr
      _ ≤ |C2| * Real.sqrt (1 / x) * (Q * x ^ N) := by
          rw [one_mul, one_mul, one_mul]
          gcongr
          · exact le_abs_self _
      _ ≤ |C2| * Real.sqrt (1 / x) * (Q * x ^ N) * F := le_mul_of_one_le_right (by positivity) hF1
      _ = |C2| * Q / c * x ^ N * ‖Mn‖ := by rw [hMn]; field_simp
  have hJ := (n43_lemmaJ hx (δ := π / 18) (by positivity) (by linarith) ha0 ha1).2.2
  have T4 : ‖I * e * Y * (P * J)‖ ≤ J0 * Q / c * x ^ N * ‖Mn‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, he]
    calc 1 * 1 * ‖Y‖ * ‖P * J‖ ≤ 1 * 1 * 3 * (1 / (2 * Real.sqrt 2 * Real.sin (π * a))) := by
          gcongr
      _ = J0 * (Real.exp (-(Vol / (2 * π) / x)) * F) := by rw [hEF, hJ0]; ring
      _ ≤ J0 * (Q * x ^ N * F) := by gcongr
      _ ≤ J0 * (Q * x ^ N * F) * Real.sqrt (1 / x) := le_mul_of_one_le_right (by positivity) hsq1
      _ = J0 * Q / c * x ^ N * ‖Mn‖ := by rw [hMn]; field_simp
  calc _ ≤ ‖(-I * P * e) * (I1 - M13 * Sc)‖ + ‖Mn * (cexp (t / 6) * Sc - Ss)‖ +
        ‖I * e * Z * (P * I2)‖ + ‖I * e * Y * (P * J)‖ := norm_add₄_le
    _ ≤ |C1| * x ^ N * ‖Mn‖ + Cs * (2 * π) ^ N * x ^ N * ‖Mn‖ +
        |C2| * Q / c * x ^ N * ‖Mn‖ + J0 * Q / c * x ^ N * ‖Mn‖ := by gcongr
    _ = _ := by ring

end MockTheta.N63
