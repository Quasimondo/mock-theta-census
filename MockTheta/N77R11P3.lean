module

public import MockTheta.N77R11P3a
public import QSeries.Analytic.OddRootPochhammer
public import QSeries.Analytic.CubeRootPochhammer
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# v281 Lemma P391 (3): the uniform tail bound at odd cusps

`Σ_{n<N} |p^{n+M}(p; p²)_{n+M}| ≤ C|t|` (`M = (k + 1)/2`) for `p = e(h/k)e^{−t}`, `k` odd,
`gcd(h, k) = 1`, `|arg t| ≤ 45°`, `|t|` small, uniformly in `N`.

* Small `m` (`2k|t|m ≤ 1/2`): blocks of `k` factors. Block `0` (and any initial piece of at
  least `M` factors) is `O(|t|)`, since at `t = 0` it contains the factor `1 − ζ^k = 0`; block
  `i ≥ 1` is within `4k²2^k|t|` of `1 − e^{−2k²it}`, so at most `7/8`.
* Large `m`: `n77_r11_log_poch_le` compares with the real cusp, where `n74_k_P102_fin` and
  `n77_r11_g_ge` give `|(p; p²)_m| ≤ exp(−|t|^{−1}/(8k²) + A log(1/|t|) + B)`.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

lemma n77_r11_zeta_prim {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    IsPrimitiveRoot (qOf ((h : ℂ) / k)) k := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [qOf_pow, show (k : ℂ) * ((h : ℂ) / k) = (h : ℂ) by field_simp]; exact qOf_int h
  · rw [qOf_div_pow] at hl
    have h1 := n77_r11_qOf_eq_one hk0 hl
    have hcop : IsCoprime (k : ℤ) h := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hc
    have h2 : (k : ℤ) ∣ (l : ℤ) := hcop.dvd_of_dvd_mul_left (by exact_mod_cast h1)
    exact_mod_cast h2

/-- **Small `m`**: `|(p; p²)_m| ≤ 4k²2^k|t|·2^k·(8/7)·(7/8)^{⌊m/k⌋}` for `M ≤ m`,
`2k|t|m ≤ 1/2`, if `4k²2^k|t| ≤ 1/8`. -/
lemma n77_r11_small {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {t : ℂ}
    (ht : |t.im| ≤ t.re) (hT : 4 * (k : ℝ) ^ 2 * 2 ^ k * ‖t‖ ≤ 1 / 8) {m : ℕ}
    (hM : (k + 1) / 2 ≤ m) (hm : 2 * k * ‖t‖ * m ≤ 1 / 2) :
    ‖qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) m‖ ≤
      4 * (k : ℝ) ^ 2 * 2 ^ k * ‖t‖ * 2 ^ k * (8 / 7) * (7 / 8) ^ (m / k) := by
  have hk0 : 0 < k := hk.pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  obtain ⟨a, ha⟩ := hk
  set ζ := qOf ((h : ℂ) / k) with hζdef
  have hζ : IsPrimitiveRoot ζ k := n77_r11_zeta_prim ⟨a, ha⟩ hc
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hk0.ne'
  set p := cuspQ h k t with hpdef
  have hp : p = ζ * cexp (-t) := rfl
  have hp1 : ‖p‖ ≤ 1 := by
    rw [hpdef, norm_cuspQ, Real.exp_le_one_iff]; linarith [abs_nonneg t.im]
  set T := ‖t‖ with hTdef
  have hT0 : 0 ≤ T := norm_nonneg _
  set D : ℝ := 4 * (k : ℝ) ^ 2 * 2 ^ k * T with hD
  have h2k1 : (2 : ℝ) * k ≤ 4 * (k : ℝ) ^ 2 * 2 ^ k := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have h2k : 2 * (k : ℝ) * T ≤ 1 := by nlinarith
  -- an initial piece of `r ∈ [M, k]` factors
  have hF : ∀ r, (k + 1) / 2 ≤ r → r ≤ k → ‖∏ j ∈ range r, (1 - p ^ (2 * j + 1))‖ ≤ D := by
    intro r hr1 hr2
    have h1 := norm_prod_one_sub_pow_mul_sub_le hζn hp hp1 h2k (V := 1) (by simp) hr2
    have h0 : ∏ j ∈ range r, (1 - ζ ^ (2 * j + 1) * 1) = 0 := by
      refine prod_eq_zero (i := a) (mem_range.2 (by omega)) ?_
      rw [mul_one, show 2 * a + 1 = k by omega, hζ.pow_eq_one, sub_self]
    simp only [mul_one] at h1 h0
    rw [h0, sub_zero, norm_one, mul_one] at h1
    exact h1
  -- block `i ≥ 1`
  have hB : ∀ i : ℕ, 2 * (k : ℝ) * k * i * T ≤ 1 / 2 →
      ‖∏ j ∈ range k, (1 - p ^ (2 * j + 1) * p ^ (2 * k * i))‖ ≤ 7 / 8 := by
    intro i hi
    have hV : ‖p ^ (2 * k * i)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp1
    have h1 := norm_prod_one_sub_pow_mul_sub_le hζn hp hp1 h2k hV le_rfl
    rw [prod_one_sub_pow_two_mul_add_one_mul hζ ⟨a, ha⟩] at h1
    have hVk : (p ^ (2 * k * i)) ^ k = cexp (-(((2 * k * i * k : ℕ) : ℂ) * t)) := by
      rw [← pow_mul, hpdef, cuspQ_pow, show 2 * k * i * k = k * (2 * k * i) by ring, pow_mul,
        ← hζdef, hζ.pow_eq_one, one_pow, one_mul]
    rw [hVk] at h1
    have hw : ‖((2 * k * i * k : ℕ) : ℂ) * t‖ = 2 * k * k * i * T := by
      rw [norm_mul, Complex.norm_natCast]; push_cast; ring
    have h2 := n77_r11_norm_one_sub_exp_le_sq (w := ((2 * k * i * k : ℕ) : ℂ) * t)
      (by rw [hw]; linarith)
    rw [hw] at h2
    have h3 : D * ‖p ^ (2 * k * i)‖ ≤ 1 / 8 := by
      calc D * ‖p ^ (2 * k * i)‖ ≤ D * 1 := by gcongr
        _ ≤ 1 / 8 := by rw [mul_one]; exact hT
    calc _ ≤ ‖∏ j ∈ range k, (1 - p ^ (2 * j + 1) * p ^ (2 * k * i)) -
            (1 - cexp (-(((2 * k * i * k : ℕ) : ℂ) * t)))‖ +
          ‖1 - cexp (-(((2 * k * i * k : ℕ) : ℂ) * t))‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 / 8 + (1 / 2 + (1 / 2) ^ 2) := by
          gcongr
          · exact h1.trans h3
          · refine h2.trans ?_
            have h0 : 0 ≤ 2 * (k : ℝ) * k * i * T := by positivity
            nlinarith
      _ = 7 / 8 := by norm_num
  rw [qPochhammer_self_sq_eq_prod]
  have hD0 : 0 ≤ D := by positivity
  have h2pow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rcases Nat.eq_zero_or_pos (m / k) with hJ | hJ
  · -- fewer than `k` factors
    have hmk : m < k := by
      by_contra hcon; push Not at hcon
      have := Nat.div_pos hcon hk0; omega
    rw [hJ, pow_zero, mul_one]
    refine (hF m hM hmk.le).trans ?_
    calc D = D * 1 * 1 := by ring
      _ ≤ D * 2 ^ k * (8 / 7) := by gcongr; norm_num
  · obtain ⟨J, hJ'⟩ : ∃ J, m / k = J + 1 := ⟨m / k - 1, by omega⟩
    have hmJ : k * (J + 1) ≤ m := hJ' ▸ Nat.mul_div_le m k
    have hm' : m = k * (J + 1) + m % k := by rw [← hJ']; exact (Nat.div_add_mod m k).symm
    conv_lhs => rw [hm']
    rw [prod_range_mul_add_eq_prod_blocks, prod_range_succ']
    have e : ∀ i j : ℕ, 1 - p ^ (2 * (k * i + j) + 1) = 1 - p ^ (2 * j + 1) * p ^ (2 * k * i) :=
      fun i j ↦ by ring
    simp only [e, mul_zero, zero_add]
    rw [norm_mul, norm_mul, hJ']
    have h1 : ‖∏ j ∈ range k, (1 - p ^ (2 * j + 1))‖ ≤ D := hF k (by omega) le_rfl
    have h2 : ‖∏ i ∈ range J, ∏ j ∈ range k, (1 - p ^ (2 * j + 1) * p ^ (2 * k * (i + 1)))‖ ≤
        (7 / 8) ^ J := by
      rw [norm_prod]
      calc ∏ i ∈ range J, ‖∏ j ∈ range k, (1 - p ^ (2 * j + 1) * p ^ (2 * k * (i + 1)))‖
          ≤ ∏ _i ∈ range J, (7 / 8 : ℝ) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ hB (i + 1) ?_
            have hi' : k * (i + 1) ≤ m := (Nat.mul_le_mul_left k (by
              simp only [mem_range] at hi; omega)).trans hmJ
            have hi'' : (k : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi'
            push_cast at hi'' ⊢
            have h5 := mul_le_mul_of_nonneg_left hi'' (by positivity : (0 : ℝ) ≤ 2 * k * T)
            calc 2 * (k : ℝ) * k * (i + 1) * T = 2 * k * T * (k * (i + 1)) := by ring
              _ ≤ 2 * k * T * m := h5
              _ ≤ 1 / 2 := hm
        _ = (7 / 8) ^ J := by rw [prod_const, card_range]
    have h3 : ‖∏ j ∈ range (m % k), (1 - p ^ (2 * j + 1) * p ^ (2 * k * (J + 1)))‖ ≤ 2 ^ k := by
      refine (norm_prod_one_sub_pow_mul_le hp1 (by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp1) _).trans ?_
      exact pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ hk0).le
    calc ‖∏ i ∈ range J, ∏ j ∈ range k, (1 - p ^ (2 * j + 1) * p ^ (2 * k * (i + 1)))‖ *
          ‖∏ j ∈ range k, (1 - p ^ (2 * j + 1))‖ *
          ‖∏ j ∈ range (m % k), (1 - p ^ (2 * j + 1) * p ^ (2 * k * (J + 1)))‖
        ≤ (7 / 8) ^ J * D * 2 ^ k := by gcongr
      _ = D * 2 ^ k * (8 / 7) * (7 / 8) ^ (J + 1) := by rw [pow_succ]; ring

/-- `Σ_{m<L} (7/8)^{⌊m/k⌋} ≤ 8k`. -/
lemma n77_r11_sum_div_le {k : ℕ} (hk : 0 < k) (L : ℕ) :
    ∑ m ∈ range L, (7 / 8 : ℝ) ^ (m / k) ≤ 8 * k := by
  calc ∑ m ∈ range L, (7 / 8 : ℝ) ^ (m / k) ≤ ∑ m ∈ range (k * L), (7 / 8 : ℝ) ^ (m / k) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_mul_of_pos_left L hk))
          fun _ _ _ ↦ by positivity
    _ = k * ∑ J ∈ range L, (7 / 8 : ℝ) ^ J := sum_range_mul_div hk (fun J ↦ (7 / 8 : ℝ) ^ J) L
    _ ≤ k * ((7 / 8) ^ 0 / (1 - 7 / 8)) := by
        gcongr
        rw [← Nat.Ico_zero_eq_range]
        exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 8 * k := by norm_num; ring

/-- `7/10 ≤ Re t/|t|` on the sector. -/
lemma n77_r11_re_ge {t : ℂ} (ht : |t.im| ≤ t.re) : 7 / 10 * ‖t‖ ≤ t.re := by
  have hre : 0 ≤ t.re := (abs_nonneg _).trans ht
  have h1 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : t.im ^ 2 ≤ t.re ^ 2 := by
    rw [← sq_abs t.im]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h3 : (7 / 10 * ‖t‖) ^ 2 ≤ t.re ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hre (by norm_num)).1 h3

/-- The real-cusp product in the variables of `n74_k_P102_fin` (`z = t/|t|`, `h = 2k|t|`). -/
lemma n77_r11_prod_eq {k : ℕ} {t : ℂ} (ht : t ≠ 0) (m : ℕ) :
    ∏ i ∈ range m, (1 - cexp (-((((2 * i + 1) * k : ℕ) : ℂ) * t))) =
      ∏ j ∈ range m, (1 - 1 * n74_k_E (t / ‖t‖) ((j + 1 / 2) * (2 * k * ‖t‖))) := by
  have hT : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ht
  refine prod_congr rfl fun j _ ↦ ?_
  rw [one_mul, n74_k_E]
  congr 3
  push_cast
  field_simp

/-- **Large `m`**: if `|t| ≤ 1`, `2k|t| ≤ 1/2` and `2k|t|m ≥ 1/2`, then
`|(p; p²)_m| ≤ exp(−x/(8k²) + A log x + B)`, `x = 1/|t|`. -/
lemma n77_r11_large {h : ℤ} {k : ℕ} (hk0 : 0 < k) {c : ℝ} (hc0 : 0 < c)
    (hlog : ∀ t : ℂ, n77_r10_Sec t → ∀ n : ℕ,
      Real.log ‖qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) n‖ ≤
        Real.log ‖∏ i ∈ range n, (1 - cexp (-((((2 * i + 1) * k : ℕ) : ℂ) * t)))‖ / k +
          2 / c * (-Real.log (1 - ‖cuspQ h k t‖)))
    {t : ℂ} (ht : n77_r10_Sec t) (hT1 : ‖t‖ < 1) (hTk : 2 * k * ‖t‖ ≤ 1 / 2) {m : ℕ}
    (hm : 1 / 2 < 2 * k * ‖t‖ * m) :
    ‖qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) m‖ ≤
      Real.exp (-(1 / (8 * k ^ 2)) * (1 / ‖t‖) +
        (2 * (10 + 1 / (1 - Real.exp (-(7 / 20)))) + 2 / c) * Real.log (1 / ‖t‖) +
        (2 * (10 + 1 / (1 - Real.exp (-(7 / 20)))) +
          (4 / ((1 - Real.exp (-(7 / 10))) * (7 / 10)) + 4) + 2 / c * Real.log 4)) := by
  set T := ‖t‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 ht.1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  set x := 1 / T with hx
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ hT0]; linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  set K0 : ℝ := 10 + 1 / (1 - Real.exp (-(7 / 20))) with hK0
  set E0 : ℝ := 4 / ((1 - Real.exp (-(7 / 10))) * (7 / 10)) + 4 with hE0
  have he20 : Real.exp (-(7 / 20)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he10 : Real.exp (-(7 / 10)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hK0pos : 0 < K0 := by
    have : 0 < 1 / (1 - Real.exp (-(7 / 20))) := by apply div_pos one_pos; linarith
    linarith
  have hE0pos : 0 < E0 := by
    have : 0 < 4 / ((1 - Real.exp (-(7 / 10))) * (7 / 10)) := by
      apply div_pos (by norm_num); apply mul_pos (by linarith) (by norm_num)
    linarith
  -- the real cusp
  set z := t / (T : ℂ) with hz
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  have hz1 : ‖z‖ = 1 := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0.le, div_self hT0.ne']
  have hzre : 7 / 10 ≤ z.re := by
    rw [hz, Complex.div_ofReal_re, le_div_iff₀ hT0]; exact n77_r11_re_ge ht.2
  have hzre0 : 0 < z.re := by linarith
  set hh : ℝ := 2 * k * T with hhdef
  have hh0 : 0 < hh := by positivity
  have hP := n74_k_P102_fin (η := 1) (by simp) hz1 hzre0 (σ := 1 / 2) (by norm_num)
    (by norm_num) hh0 hTk m
  rw [← n77_r11_prod_eq ht.1 m] at hP
  set L1 := Real.log ‖∏ i ∈ range m, (1 - cexp (-((((2 * i + 1) * k : ℕ) : ℂ) * t)))‖
  have hg : 1 / 4 ≤ n74_k_gη 1 z (m * hh) := n77_r11_g_ge hz1 hzre (by
    rw [hhdef]; linarith [show (m : ℝ) * (2 * k * T) = 2 * k * T * m by ring])
  have hK : n74_k_K z ≤ K0 := by
    rw [n74_k_K, hK0]
    have h1 : Real.exp (-(z.re * (1 / 2))) ≤ Real.exp (-(7 / 20)) :=
      Real.exp_le_exp.2 (by linarith)
    gcongr
  have hE : 4 / ((1 - Real.exp (-z.re)) * z.re) + 4 ≤ E0 := by
    rw [hE0]
    have h1 : Real.exp (-z.re) ≤ Real.exp (-(7 / 10)) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 - Real.exp (-(7 / 10))) * (7 / 10) ≤ (1 - Real.exp (-z.re)) * z.re :=
      mul_le_mul (by linarith) hzre (by norm_num) (by linarith)
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
      (mul_pos (by linarith) (by norm_num)) h2
    linarith
  have hlogh : Real.log (1 / hh) ≤ Real.log x := by
    apply Real.log_le_log (by positivity)
    rw [hx, hhdef]
    apply one_div_le_one_div_of_le hT0
    nlinarith
  have hloghpos : 0 ≤ Real.log (1 / hh) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hh0]; linarith
  have hL1 : L1 ≤ 2 * K0 * (1 + Real.log x) + E0 - x / (8 * k) := by
    have h1 := (abs_le.1 hP).2
    have h2 : 2 * n74_k_K z * (1 + Real.log (1 / hh)) ≤ 2 * K0 * (1 + Real.log x) := by
      have : 0 ≤ n74_k_K z := by
        rw [n74_k_K]
        have : Real.exp (-(z.re * (1 / 2))) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
        have : 0 < 1 / (1 - Real.exp (-(z.re * (1 / 2)))) := by apply div_pos one_pos; linarith
        linarith
      gcongr
    have h3 : x / (8 * k) ≤ n74_k_gη 1 z (m * hh) / hh := by
      have e : x / (8 * k) = (1 / 4) / hh := by rw [hx, hhdef]; field_simp; ring
      rw [e]; exact div_le_div_of_nonneg_right hg hh0.le
    linarith only [h1, h2, h3, hE]
  -- `1 − |p| ≥ |t|/4`
  have hre := n77_r11_re_ge ht.2
  have hreT : t.re ≤ T := Complex.re_le_norm t
  have hp : ‖cuspQ h k t‖ = Real.exp (-t.re) := norm_cuspQ h k t
  have h1p : T / 4 ≤ 1 - ‖cuspQ h k t‖ := by
    rw [hp]
    have h1 : 1 + t.re ≤ Real.exp t.re := by linarith [Real.add_one_le_exp t.re]
    have h2 : Real.exp (-t.re) * Real.exp t.re = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-t.re) := Real.exp_pos _
    nlinarith
  have hlp : -Real.log (1 - ‖cuspQ h k t‖) ≤ Real.log 4 + Real.log x := by
    have h1 : Real.log (T / 4) ≤ Real.log (1 - ‖cuspQ h k t‖) := Real.log_le_log (by positivity) h1p
    have h2 : Real.log (T / 4) = -Real.log 4 - Real.log x := by
      rw [hx, Real.log_div hT0.ne' (by norm_num), one_div, Real.log_inv]; ring
    linarith
  have hmain := hlog t ht m
  set Q := Real.log ‖qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) m‖
  have hQ : Q ≤ -(1 / (8 * k ^ 2)) * x + (2 * K0 + 2 / c) * Real.log x +
      (2 * K0 + E0 + 2 / c * Real.log 4) := by
    have h1 : L1 / k ≤ 2 * K0 * (1 + Real.log x) + E0 - x / (8 * k ^ 2) := by
      have hpos : 0 ≤ 2 * K0 * (1 + Real.log x) + E0 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have e : (2 * K0 * (1 + Real.log x) + E0 - x / (8 * k ^ 2)) * k =
          (2 * K0 * (1 + Real.log x) + E0) * k - x / (8 * k) := by field_simp
      rw [e]
      have h5 := mul_le_mul_of_nonneg_left hkR hpos
      linarith
    have h2 : 2 / c * (-Real.log (1 - ‖cuspQ h k t‖)) ≤ 2 / c * (Real.log 4 + Real.log x) :=
      mul_le_mul_of_nonneg_left hlp (by positivity)
    calc Q ≤ _ := hmain
      _ ≤ (2 * K0 * (1 + Real.log x) + E0 - x / (8 * k ^ 2)) +
          2 / c * (Real.log 4 + Real.log x) := add_le_add h1 h2
      _ = _ := by ring
  rcases (norm_nonneg (qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) m)).lt_or_eq with hpos | h0
  · exact (Real.log_le_iff_le_exp hpos).1 hQ
  · rw [← h0]; exact (Real.exp_pos _).le

/-- **v281 Lemma P391 (3)**: for odd `k`, `gcd(h, k) = 1`, `p = e(h/k)e^{−t}` and
`M = (k + 1)/2`, there are `C, δ > 0` with
`Σ_{n<N} |p^{n+M}(p; p²)_{n+M}| ≤ C|t|` for all `N` and all `t` with `|arg t| ≤ 45°`,
`0 < |t| < δ`.
[formalises: v281 Lemma P391 (3)] -/
theorem n77_r11_P391_three {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ N : ℕ,
      ∑ n ∈ range N, ‖cuspQ h k t ^ (n + (k + 1) / 2) *
        qPochhammer (cuspQ h k t) (cuspQ h k t ^ 2) (n + (k + 1) / 2)‖ ≤ C * ‖t‖ := by
  have hk0 : 0 < k := hk.pos
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  obtain ⟨c, hc0, hlog⟩ := n77_r11_log_poch_le hk hc
  set a : ℝ := 1 / (8 * k ^ 2) with hadef
  set A : ℝ := 2 * (10 + 1 / (1 - Real.exp (-(7 / 20)))) + 2 / c with hAdef
  set B : ℝ := 2 * (10 + 1 / (1 - Real.exp (-(7 / 20)))) +
    (4 / ((1 - Real.exp (-(7 / 10))) * (7 / 10)) + 4) + 2 / c * Real.log 4 with hBdef
  have ha : 0 < a := by positivity
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A + 2) a ha
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 hlim).2 (1 / (4 * Real.exp B)) (by positivity))
  set D0 : ℝ := 4 * (k : ℝ) ^ 2 * 2 ^ k * 2 ^ k * (8 / 7) * (8 * k) with hD0
  refine ⟨D0 + 1, min (min 1 (1 / (4 * k))) (min (1 / (32 * k ^ 2 * 2 ^ k)) (1 / max X0 1)),
    by positivity, ?_⟩
  intro t ht hT N
  set T := ‖t‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 ht.1
  have hT1 : T < 1 := hT.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hTk' : T < 1 / (4 * k) := hT.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hTD' : T < 1 / (32 * k ^ 2 * 2 ^ k) :=
    hT.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hTX' : T < 1 / max X0 1 := hT.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hTk : 2 * k * T ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hTk'; linarith
  have hTD : 4 * (k : ℝ) ^ 2 * 2 ^ k * T ≤ 1 / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hTD'; linarith
  set x := 1 / T with hx
  have hxX : max X0 1 < x := by
    rw [hx, lt_div_iff₀ hT0]; rw [lt_div_iff₀ (by positivity)] at hTX'; linarith
  have hx0 : 0 < x := by positivity
  set p := cuspQ h k t with hpdef
  have hre := n77_r11_re_ge ht.2
  have hreT : t.re ≤ T := Complex.re_le_norm t
  have hpn : ‖p‖ = Real.exp (-t.re) := norm_cuspQ h k t
  have hp1 : ‖p‖ < 1 := by rw [hpn, Real.exp_lt_one_iff]; linarith
  have h1p : T / 4 ≤ 1 - ‖p‖ := by
    rw [hpn]
    have h1 : 1 + t.re ≤ Real.exp t.re := by linarith [Real.add_one_le_exp t.re]
    have h2 : Real.exp (-t.re) * Real.exp t.re = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-t.re) := Real.exp_pos _
    nlinarith
  set F := Real.exp (-a * x + A * Real.log x + B) with hF
  set S : ℕ → ℝ := fun m ↦ 4 * (k : ℝ) ^ 2 * 2 ^ k * T * 2 ^ k * (8 / 7) * (7 / 8) ^ (m / k)
    with hS
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦ by positivity
  have hterm : ∀ m, (k + 1) / 2 ≤ m →
      ‖p ^ m * qPochhammer p (p ^ 2) m‖ ≤ S m + ‖p‖ ^ m * F := by
    intro m hm
    rw [norm_mul, norm_pow]
    have hpm0 : 0 ≤ ‖p‖ ^ m := by positivity
    have hpm1 : ‖p‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hp1.le
    by_cases hsm : 2 * k * T * m ≤ 1 / 2
    · have h1 := n77_r11_small hk hc ht.2 hTD hm hsm
      have h2 : 0 ≤ ‖p‖ ^ m * F := by positivity
      calc ‖p‖ ^ m * ‖qPochhammer p (p ^ 2) m‖ ≤ 1 * S m :=
            mul_le_mul hpm1 h1 (norm_nonneg _) zero_le_one
        _ ≤ S m + ‖p‖ ^ m * F := by linarith
    · push Not at hsm
      have h1 : ‖qPochhammer p (p ^ 2) m‖ ≤ F := n77_r11_large hk0 hc0 hlog ht hT1 hTk hsm
      have := hS0 m
      calc ‖p‖ ^ m * ‖qPochhammer p (p ^ 2) m‖ ≤ ‖p‖ ^ m * F :=
            mul_le_mul_of_nonneg_left h1 hpm0
        _ ≤ S m + ‖p‖ ^ m * F := by linarith
  set M := (k + 1) / 2 with hM
  have hsumS : ∑ n ∈ range N, S (n + M) ≤ D0 * T := by
    have h1 : ∑ n ∈ range N, S (n + M) ≤ ∑ m ∈ range (M + N), S m := by
      rw [sum_range_add]
      have : ∑ n ∈ range N, S (n + M) = ∑ n ∈ range N, S (M + n) :=
        sum_congr rfl fun n _ ↦ by rw [add_comm]
      rw [this]
      linarith [sum_nonneg fun m (_ : m ∈ range M) ↦ hS0 m]
    have h2 : ∑ m ∈ range (M + N), S m = 4 * (k : ℝ) ^ 2 * 2 ^ k * T * 2 ^ k * (8 / 7) *
        ∑ m ∈ range (M + N), (7 / 8 : ℝ) ^ (m / k) := by rw [mul_sum]
    have h3 := n77_r11_sum_div_le hk0 (M + N)
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 4 * (k : ℝ) ^ 2 * 2 ^ k * T * 2 ^ k * (8 / 7) * (8 * k) := by gcongr
      _ = D0 * T := by rw [hD0]; ring
  have hsumP : ∑ n ∈ range N, ‖p‖ ^ (n + M) ≤ 4 / T := by
    calc ∑ n ∈ range N, ‖p‖ ^ (n + M) ≤ ∑ n ∈ range N, ‖p‖ ^ n :=
          sum_le_sum fun n _ ↦ pow_le_pow_of_le_one (norm_nonneg _) hp1.le (by omega)
      _ ≤ ‖p‖ ^ 0 / (1 - ‖p‖) := by
          rw [← Nat.Ico_zero_eq_range]
          exact geom_sum_Ico_le_of_lt_one (norm_nonneg _) hp1
      _ ≤ 4 / T := by
          rw [pow_zero, div_le_div_iff₀ (by linarith) hT0]; linarith
  have hFx : F * x ^ 2 = Real.exp B * (x ^ (A + 2) * Real.exp (-a * x)) := by
    have hx2 : x ^ 2 = Real.exp (Real.log x * 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx0]; norm_num
    rw [hx2, Real.rpow_def_of_pos hx0, hF, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hFT : F * (4 / T) ≤ T := by
    have h1 := hX0 x (le_max_left _ _ |>.trans hxX.le)
    have h2 : 4 * (F * x ^ 2) ≤ 1 := by
      rw [hFx]
      have := Real.exp_pos B
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith
    have e : F * (4 / T) = 4 * (F * x ^ 2) * T := by rw [hx]; field_simp
    rw [e]
    nlinarith
  calc ∑ n ∈ range N, ‖p ^ (n + M) * qPochhammer p (p ^ 2) (n + M)‖
      ≤ ∑ n ∈ range N, (S (n + M) + ‖p‖ ^ (n + M) * F) :=
        sum_le_sum fun n _ ↦ hterm (n + M) (by omega)
    _ = ∑ n ∈ range N, S (n + M) + F * ∑ n ∈ range N, ‖p‖ ^ (n + M) := by
        rw [sum_add_distrib, mul_sum]; congr 1; exact sum_congr rfl fun n _ ↦ by ring
    _ ≤ D0 * T + F * (4 / T) := by
        gcongr
    _ ≤ (D0 + 1) * T := by linarith

end MockTheta.N77
