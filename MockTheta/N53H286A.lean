module

public import MockTheta.N50P347
public import MockTheta.N50P349
import Mathlib.Tactic

/-!
# v257 Theorem 286, part A: the dual sum `H(θ, c; τ)`, its summand and the uniform bounds

Notation of v257 §1–§3. For `K ≥ 0`, `𝒯_K = {τ : Re τ > 0, |Im τ| ≤ K|τ|²}` (`n53_h_T K`), and
for `Re τ > 0`, `θ ∈ ℝ`, `c ∈ ℂ`

  `H(θ, c; τ) = Σ_{k≥0} e^{iθk − τ(k² + ck)}·Π_{j<k}(1 + e^{−(2j+1)τ})`  (`n53_h_H`).

The summand is `f(k)` for the meromorphic function `f = n50_p348_f θ c τ` of Lemma P348
(`n53_h_f_nat`). We write `t = |τ|` and `u° = t(κ + ½)` (the "real-scaled" point of v257 §3).
"For `τ` small in `𝒯_K`" means eventually along the filter `𝓝[𝒯_K] 0`.

* `n53_h_summable`: the series `H` converges absolutely for `Re τ > 0`;
* `n53_h_f_eq`, `n53_h_f_diff`: on the open set `U′ = {Re τκ > −1/20, |Im τκ| < 1.25} ∪
  {Re τκ > ½}` the summand is `exp(iθκ − τ(κ² + cκ) + Σ_m F_m(κ))`, and it is holomorphic there;
* `n53_h_cmp`: **(3.1)**, the upper half: for `|u°| ≤ R`, `Re u° ≥ 0`, `|Im u°| ≤ 1.2`,
  `|f(κ)| ≤ exp(Re S_θ(u°)/t + C)`, `C = C(K, R, c, θ)`, for `τ` small in `𝒯_K`;
* `n53_h_tail`: **(3.2)** in the form `|f(κ)| ≤ exp(−t·(Re κ)²/4)` for `Re κ ≥ 5/t`,
  `|Im κ| ≤ 1.2/t`, `|θ| ≤ π`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N45 MockTheta.N50

/-- `𝒯_K = {τ : Re τ > 0, |Im τ| ≤ K|τ|²}` (v257 §1). -/
def n53_h_T (K : ℝ) : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ K * ‖τ‖ ^ 2}

/-- The summand `e^{iθk − τ(k² + ck)}·Π_{j<k}(1 + e^{−(2j+1)τ})` of `H(θ, c; τ)`. -/
def n53_h_term (θ : ℝ) (c τ : ℂ) (k : ℕ) : ℂ :=
  cexp (I * θ * k - τ * (k ^ 2 + c * k)) *
    ∏ j ∈ Finset.range k, (1 + cexp (-((2 * j + 1) * τ)))

/-- The dual sum `H(θ, c; τ) = Σ_{k≥0} e^{iθk − τ(k² + ck)}·Π_{j<k}(1 + e^{−(2j+1)τ})`. -/
def n53_h_H (θ : ℝ) (c τ : ℂ) : ℂ := ∑' k : ℕ, n53_h_term θ c τ k

/-! ### The filter `𝓝[𝒯_K] 0` -/

lemma n53_h_ev_T (K : ℝ) : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), τ ∈ n53_h_T K :=
  self_mem_nhdsWithin

lemma n53_h_ev_small (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖τ‖ < ε :=
  nhdsWithin_le_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds _ hε)
    fun τ h ↦ mem_ball_zero_iff.1 h)

lemma n53_h_T_ne {K : ℝ} {τ : ℂ} (h : τ ∈ n53_h_T K) : τ ≠ 0 := fun h0 ↦ by
  rw [h0] at h; exact lt_irrefl _ h.1

lemma n53_h_norm_pos {K : ℝ} {τ : ℂ} (h : τ ∈ n53_h_T K) : 0 < ‖τ‖ :=
  norm_pos_iff.2 (n53_h_T_ne h)

/-- `t = |τ| → 0⁺` along `𝓝[𝒯_K] 0`. -/
lemma n53_h_tendsto_norm (K : ℝ) :
    Tendsto (fun τ : ℂ ↦ ‖τ‖) (𝓝[n53_h_T K] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_norm (E := ℂ)).tendsto 0
    rw [norm_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [n53_h_ev_T K] with τ h
    exact n53_h_norm_pos h

lemma n53_h_tendsto_zero (K : ℝ) : Tendsto (fun τ : ℂ ↦ τ) (𝓝[n53_h_T K] 0) (𝓝 0) :=
  nhdsWithin_le_nhds

/-- The standing hypotheses of Lemma P348, eventually. -/
lemma n53_h_ev_good {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
    0 < τ.re ∧ |τ.im| ≤ K * ‖τ‖ ^ 2 ∧ ‖τ‖ ≤ 1 / 20 ∧ K * ‖τ‖ ≤ 1 / 20 := by
  have hε : (0 : ℝ) < 1 / (20 * (K + 1)) := by positivity
  filter_upwards [n53_h_ev_T K, n53_h_ev_small K (by norm_num : (0 : ℝ) < 1 / 20),
    n53_h_ev_small K hε] with τ hT h1 h2
  refine ⟨hT.1, hT.2, h1.le, ?_⟩
  have : K * ‖τ‖ ≤ K * (1 / (20 * (K + 1))) := mul_le_mul_of_nonneg_left h2.le hK
  refine this.trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `|τ − t| ≤ 2|Im τ|` for `Re τ > 0`, `t = |τ|`. -/
lemma n53_h_norm_sub (τ : ℂ) (hτ : 0 < τ.re) : ‖τ - (‖τ‖ : ℂ)‖ ≤ 2 * |τ.im| := by
  have hn : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : τ.re ≤ ‖τ‖ := re_le_norm τ
  have hd : ‖τ‖ - τ.re ≤ |τ.im| := by
    rcases eq_or_lt_of_le hre with h | h
    · rw [h, sub_self]; exact abs_nonneg _
    have hpos : 0 < ‖τ‖ + τ.re := by linarith
    have e : ‖τ‖ - τ.re = τ.im ^ 2 / (‖τ‖ + τ.re) := by
      field_simp; nlinarith
    rw [e, div_le_iff₀ hpos]
    have h1 : |τ.im| ≤ ‖τ‖ := abs_im_le_norm τ
    have h2 : τ.im ^ 2 = |τ.im| * |τ.im| := by rw [← sq_abs]; ring
    rw [h2]
    nlinarith [abs_nonneg τ.im]
  have e2 : τ - (‖τ‖ : ℂ) = ((τ.re - ‖τ‖ : ℝ) : ℂ) + (τ.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-! ### The summand at the integers -/

lemma n53_h_norm_a (τ : ℂ) (n : ℕ) : ‖cexp (-((2 * n + 1) * τ))‖ = Real.exp (-((2 * n + 1) * τ.re))
    := by
  rw [Complex.norm_exp]; congr 1; simp

lemma n53_h_norm_a_lt {τ : ℂ} (hτ : 0 < τ.re) (n : ℕ) : ‖cexp (-((2 * n + 1) * τ))‖ < 1 := by
  rw [n53_h_norm_a, Real.exp_lt_one_iff]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma n53_h_one_add_a_ne {τ : ℂ} (hτ : 0 < τ.re) (n : ℕ) : 1 + cexp (-((2 * n + 1) * τ)) ≠ 0 :=
  fun h ↦ by
    have := n53_h_norm_a_lt hτ n
    rw [show cexp (-((2 * n + 1) * τ)) = -1 by linear_combination h, norm_neg, norm_one] at this
    exact lt_irrefl _ this

lemma n53_h_a_tendsto {τ : ℂ} (hτ : 0 < τ.re) :
    Tendsto (fun n : ℕ ↦ cexp (-((2 * n + 1) * τ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [n53_h_norm_a]
  refine Real.tendsto_exp_atBot.comp ?_
  have : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) * τ.re) atTop atTop :=
    Tendsto.atTop_mul_const hτ (tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
  exact tendsto_neg_atTop_atBot.comp this

/-- At `κ = k ∈ ℕ` the summand of Lemma P348 is the summand of `H`. -/
theorem n53_h_f_nat {K : ℝ} (θ : ℝ) (c : ℂ) {τ : ℂ} (hτ : 0 < τ.re)
    (hIm : |τ.im| ≤ K * ‖τ‖ ^ 2) (h1 : ‖τ‖ ≤ 1 / 20) (h2 : K * ‖τ‖ ≤ 1 / 20) (k : ℕ) :
    n50_p348_f θ c τ k = n53_h_term θ c τ k := by
  have hu : (-1 / 20 ≤ (τ * k).re ∧ |(τ * k).im| ≤ 1.25) ∨ 1 / 2 ≤ (τ * k).re := by
    obtain ⟨hi, -⟩ := n50_p348_tau hτ hIm h2
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hre : (τ * k).re = τ.re * k := by simp
    have him : (τ * k).im = τ.im * k := by simp
    by_cases h : 1 / 2 ≤ τ.re * k
    · right; rw [hre]; exact h
    left
    rw [hre, him, abs_mul, abs_of_nonneg hk]
    push Not at h
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hi hk]
  obtain ⟨-, hm, -⟩ := n50_lemmaP348 θ c hτ hIm h1 h2 hu
  set a : ℕ → ℂ := fun n ↦ cexp (-((2 * n + 1) * τ)) with ha
  have hfac : ∀ m : ℕ, n50_p348_fac τ k m = (1 + a m) / (1 + a (m + k)) := by
    intro m
    simp only [n50_p348_fac, ha, ← Complex.exp_add]
    congr 3
    push_cast; ring
  have hne : ∀ n : ℕ, 1 + a n ≠ 0 := fun n ↦ n53_h_one_add_a_ne hτ n
  have hpart : ∀ N : ℕ, ∏ m ∈ Finset.range N, n50_p348_fac τ k m =
      (∏ m ∈ Finset.range k, (1 + a m)) / ∏ m ∈ Finset.range k, (1 + a (N + m)) := by
    intro N
    simp_rw [hfac]
    rw [Finset.prod_div_distrib]
    have e1 := Finset.prod_range_add (fun m ↦ 1 + a m) N k
    have e2 := Finset.prod_range_add (fun m ↦ 1 + a m) k N
    rw [add_comm k N] at e2
    have hp1 : ∏ m ∈ Finset.range N, (1 + a (m + k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun m _ ↦ hne _
    have hp2 : ∏ m ∈ Finset.range k, (1 + a (N + m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun m _ ↦ hne _
    rw [div_eq_div_iff hp1 hp2]
    have e3 : ∏ m ∈ Finset.range N, (1 + a (m + k)) = ∏ m ∈ Finset.range N, (1 + a (k + m)) :=
      Finset.prod_congr rfl fun m _ ↦ by rw [add_comm m k]
    rw [e3, ← e2, e1]
  have hlim : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, n50_p348_fac τ k m) atTop
      (𝓝 (∏ m ∈ Finset.range k, (1 + a m))) := by
    simp_rw [hpart]
    have : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range k, (1 + a (N + m))) atTop (𝓝 1) := by
      have := tendsto_finsetProd (Finset.range k) (f := fun m N ↦ 1 + a (N + m))
        (a := fun _ ↦ (1 : ℂ)) fun m _ ↦ by
          have h := (n53_h_a_tendsto hτ).comp (tendsto_add_atTop_nat m)
          have h2 := (tendsto_const_nhds (x := (1 : ℂ))).add h
          rw [add_zero] at h2
          exact h2
      simpa using this
    have h := (tendsto_const_nhds (x := ∏ m ∈ Finset.range k, (1 + a m))).div this one_ne_zero
    rw [div_one] at h
    exact h
  have heq := tendsto_nhds_unique hm.hasProd.tendsto_prod_nat hlim
  rw [n50_p348_f, heq, n53_h_term]

/-- The series `H` converges absolutely for `Re τ > 0`. -/
theorem n53_h_summable (θ : ℝ) (c : ℂ) {τ : ℂ} (hτ : 0 < τ.re) :
    Summable (n53_h_term θ c τ) := by
  set b := ‖τ‖ * ‖c‖ with hb
  have hbound : ∀ k : ℕ, ‖n53_h_term θ c τ k‖ ≤
      Real.exp (-(τ.re * k ^ 2) + (b + Real.log 2) * k) := by
    intro k
    rw [n53_h_term, norm_mul, Complex.norm_exp]
    have hre : (I * θ * k - τ * (k ^ 2 + c * k)).re = -(τ.re * k ^ 2) - (τ * c * k).re := by
      simp [Complex.mul_re, sq]; ring
    have h1 : -(τ * c * k).re ≤ b * k := by
      have := neg_le_abs (τ * c * k).re
      refine this.trans ((abs_re_le_norm _).trans (le_of_eq ?_))
      rw [norm_mul, norm_mul, Complex.norm_natCast, hb]
    have h2 : ‖∏ j ∈ Finset.range k, (1 + cexp (-((2 * j + 1) * τ)))‖ ≤ 2 ^ k := by
      refine (Finset.norm_prod_le _ _).trans ?_
      calc ∏ j ∈ Finset.range k, ‖1 + cexp (-((2 * (j : ℂ) + 1) * τ))‖
          ≤ ∏ _j ∈ Finset.range k, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
              refine (norm_add_le _ _).trans ?_
              rw [norm_one]; linarith [n53_h_norm_a_lt hτ j]
        _ = 2 ^ k := by simp
    have e2 : (2 : ℝ) ^ k = Real.exp (Real.log 2 * k) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h3 : Real.exp (I * θ * k - τ * (k ^ 2 + c * k)).re ≤
        Real.exp (-(τ.re * k ^ 2) + b * k) := by
      rw [Real.exp_le_exp, hre]; linarith
    calc Real.exp (I * θ * k - τ * (k ^ 2 + c * k)).re *
          ‖∏ j ∈ Finset.range k, (1 + cexp (-((2 * j + 1) * τ)))‖
        ≤ Real.exp (-(τ.re * k ^ 2) + b * k) * 2 ^ k :=
          mul_le_mul h3 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(τ.re * k ^ 2) + (b + Real.log 2) * k) := by
          rw [e2, ← Real.exp_add]; ring_nf
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  filter_upwards [eventually_ge_atTop ⌈(b + 2) / τ.re⌉₊] with k hk
  refine (hbound k).trans ?_
  have hk' : (b + 2) / τ.re ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  rw [div_le_iff₀ hτ] at hk'
  have e : (1 / 2 : ℝ) ^ k = Real.exp (-(Real.log 2 * k)) := by
    rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  rw [e, Real.exp_le_exp]
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-! ### Elementary bounds -/

lemma n53_h_exp_tenth : Real.exp 0.1 ≤ 1.2 := by
  have e1 : Real.exp (-0.1) * Real.exp 0.1 = 1 := by rw [← Real.exp_add]; norm_num
  have h01 := Real.add_one_le_exp (-0.1)
  nlinarith [Real.exp_pos 0.1]

/-- `|Log z| ≤ 1.2 + π` for `½ ≤ |z| ≤ 2.2`. -/
lemma n53_h_norm_log_bound {z : ℂ} (h1 : 1 / 2 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2.2) :
    ‖Complex.log z‖ ≤ 1.2 + π := by
  have hz0 : 0 < ‖z‖ := by linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have hl1 : Real.log ‖z‖ ≤ 1.2 := (Real.log_le_sub_one_of_pos hz0).trans (by linarith)
  have hl2 : -1 ≤ Real.log ‖z‖ := by
    have := Real.one_sub_inv_le_log_of_pos hz0
    have : (‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hz0 (by norm_num)]; linarith
    linarith
  exact add_le_add (abs_le.2 ⟨by linarith, hl1⟩) (abs_arg_le_pi _)

/-- `|Log(1 + w)| ≤ 9|w|` for `|w| ≤ 1.2` and `|1 + w| ≥ ½`. -/
lemma n53_h_norm_log_le {w : ℂ} (hw : ‖w‖ ≤ 1.2) (h1 : 1 / 2 ≤ ‖1 + w‖) :
    ‖Complex.log (1 + w)‖ ≤ 9 * ‖w‖ := by
  by_cases hs : ‖w‖ ≤ 1 / 2
  · have := norm_log_one_add_half_le_self hs; nlinarith [norm_nonneg w]
  push Not at hs
  have hz2 : ‖1 + w‖ ≤ 2.2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have := n53_h_norm_log_bound h1 hz2
  nlinarith [Real.pi_lt_d2]

/-- `e^{−2u} = e^{a + bi}` with `a = −2 Re u`, `b = −2 Im u`. -/
lemma n53_h_exp_two (u : ℂ) :
    cexp (-2 * u) = cexp (((-2 * u.re : ℝ) : ℂ) + ((-2 * u.im : ℝ) : ℂ) * I) := by
  congr 1; apply Complex.ext <;> simp

/-- On `{Re u ≥ −1/20, |Im u| ≤ 1.25}`: `1 + e^{−2u}` is in the slit plane, has modulus in
`[½, 2.2]`, and `|S_θ′(u)| ≤ 2|u| + 2π + 2` for `|θ| ≤ π`. -/
lemma n53_h_S1_bound {θ : ℝ} (hθ : |θ| ≤ π) {u : ℂ} (h1 : -1 / 20 ≤ u.re)
    (h2 : |u.im| ≤ 1.25) :
    1 + cexp (-2 * u) ∈ slitPlane ∧ 1 / 2 ≤ ‖1 + cexp (-2 * u)‖ ∧
      ‖1 + cexp (-2 * u)‖ ≤ 2.2 ∧ ‖n50_p347_S1 θ u‖ ≤ 2 * ‖u‖ + 2 * π + 2 := by
  have hb : |(-2 * u.im)| ≤ 5 * π / 6 := by
    rw [abs_mul]; norm_num; nlinarith [Real.pi_gt_d2]
  obtain ⟨hs, hl⟩ := n50_p348_one_add_exp (Or.inr hb)
  rw [← n53_h_exp_two] at hs hl
  have hn : ‖cexp (-2 * u)‖ ≤ 1.2 := by
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.2 ?_).trans n53_h_exp_tenth
    simp; linarith
  have hu2 : ‖1 + cexp (-2 * u)‖ ≤ 2.2 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  refine ⟨hs, hl, hu2, ?_⟩
  have hlog := n53_h_norm_log_bound hl hu2
  rw [n50_p347_S1]
  refine (norm_add_le _ _).trans ?_
  have : ‖-2 * u + I * θ‖ ≤ 2 * ‖u‖ + |θ| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  linarith

/-- `S_θ(0) = 0`. -/
lemma n53_h_S_zero (θ : ℝ) : n50_p348_S θ 0 = 0 := by
  rw [n50_p348_S]; simp [N46.n46_Li2c_neg_one]

/-- `L = S_θ′(0) = log 2 + iθ`. -/
def n53_h_L (θ : ℝ) : ℂ := (Real.log 2 : ℂ) + I * θ

lemma n53_h_S1_zero (θ : ℝ) : n50_p347_S1 θ 0 = n53_h_L θ := by
  rw [n50_p347_S1, n53_h_L]
  simp only [mul_zero, Complex.exp_zero, zero_add]
  rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  ring

/-! ### Holomorphy of the summand -/

/-- `F_m(κ) = Log(1 + e^{−(2m+1)τ}) − Log(1 + e^{−2τκ}e^{−(2m+1)τ})`. -/
def n53_h_Fm (τ κ : ℂ) (m : ℕ) : ℂ :=
  Complex.log (1 + cexp (-((2 * m + 1) * τ))) -
    Complex.log (1 + cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ)))

/-- The open set `U′ = {Re τκ > −1/20, |Im τκ| < 1.25} ∪ {Re τκ > ½}`. -/
def n53_h_U (τ : ℂ) : Set ℂ :=
  {κ | -1 / 20 < (τ * κ).re ∧ |(τ * κ).im| < 1.25} ∪ {κ | 1 / 2 < (τ * κ).re}

lemma n53_h_U_open (τ : ℂ) : IsOpen (n53_h_U τ) := by
  have c1 : Continuous fun κ : ℂ ↦ (τ * κ).re := by fun_prop
  have c2 : Continuous fun κ : ℂ ↦ |(τ * κ).im| := by fun_prop
  exact ((isOpen_lt continuous_const c1).inter (isOpen_lt c2 continuous_const)).union
    (isOpen_lt continuous_const c1)

lemma n53_h_mem_U {τ κ : ℂ} (h : κ ∈ n53_h_U τ) :
    (-1 / 20 ≤ (τ * κ).re ∧ |(τ * κ).im| ≤ 1.25) ∨ 1 / 2 ≤ (τ * κ).re :=
  h.imp (fun h ↦ ⟨h.1.le, h.2.le⟩) (fun h ↦ h.le)

section good

variable {K : ℝ} {τ : ℂ} (hτ : 0 < τ.re) (hIm : |τ.im| ≤ K * ‖τ‖ ^ 2) (h1 : ‖τ‖ ≤ 1 / 20)
  (h2 : K * ‖τ‖ ≤ 1 / 20)
include hτ hIm h2

lemma n53_h_lower_k {κ : ℂ} (hκ : κ ∈ n53_h_U τ) (m : ℕ) :
    1 + cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ)) ∈ slitPlane ∧
      1 / 2 ≤ ‖1 + cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ))‖ := by
  have h := n50_p348_lower hτ hIm h2 (n53_h_mem_U hκ) (t := 2 * m + 1) (by positivity)
  rwa [show -2 * (τ * κ) = -2 * τ * κ by ring, ← n50_p348_exp_odd] at h

lemma n53_h_lower_one (m : ℕ) :
    1 + cexp (-((2 * m + 1) * τ)) ∈ slitPlane ∧ 1 / 2 ≤ ‖1 + cexp (-((2 * m + 1) * τ))‖ := by
  have h := n50_p348_lower (u := 0) hτ hIm h2 (Or.inl ⟨by norm_num, by norm_num⟩)
    (t := 2 * m + 1) (by positivity)
  rwa [mul_zero, Complex.exp_zero, one_mul, ← n50_p348_exp_odd] at h

lemma n53_h_norm_y {κ : ℂ} (hκ : κ ∈ n53_h_U τ) : ‖cexp (-2 * τ * κ)‖ ≤ 1.2 := by
  rw [Complex.norm_exp]
  refine (Real.exp_le_exp.2 ?_).trans n53_h_exp_tenth
  have : (-2 * τ * κ).re = -2 * (τ * κ).re := by
    rw [show -2 * τ * κ = -2 * (τ * κ) by ring]; simp
  rw [this]
  rcases n53_h_mem_U hκ with ⟨h, -⟩ | h <;> linarith

lemma n53_h_Fm_bound {κ : ℂ} (hκ : κ ∈ n53_h_U τ) (m : ℕ) :
    ‖n53_h_Fm τ κ m‖ ≤ 20 * Real.exp (-(2 * τ.re)) ^ m := by
  have ha : ‖cexp (-((2 * m + 1) * τ))‖ ≤ Real.exp (-(2 * τ.re)) ^ m := by
    rw [n53_h_norm_a, ← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith
  have hr : 0 ≤ Real.exp (-(2 * τ.re)) ^ m := by positivity
  have hr1 : Real.exp (-(2 * τ.re)) ^ m ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have hy := n53_h_norm_y hτ hIm h2 hκ
  have hya : ‖cexp (-2 * τ * κ) * cexp (-((2 * m + 1) * τ))‖ ≤
      1.2 * Real.exp (-(2 * τ.re)) ^ m := by
    rw [norm_mul]; exact mul_le_mul hy ha (norm_nonneg _) (by norm_num)
  have e1 := n53_h_norm_log_le (ha.trans (by linarith)) (n53_h_lower_one hτ hIm h2 m).2
  have e2 := n53_h_norm_log_le (hya.trans (by nlinarith)) (n53_h_lower_k hτ hIm h2 hκ m).2
  rw [n53_h_Fm]
  refine (norm_sub_le _ _).trans ?_
  nlinarith

lemma n53_h_Fm_diff (m : ℕ) : DifferentiableOn ℂ (fun κ ↦ n53_h_Fm τ κ m) (n53_h_U τ) :=
  fun κ hκ ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_const _).sub (DifferentiableAt.clog ?_
      (n53_h_lower_k hτ hIm h2 hκ m).1)
    fun_prop

lemma n53_h_Fm_summable {κ : ℂ} (hκ : κ ∈ n53_h_U τ) : Summable (n53_h_Fm τ κ) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith))).mul_left 20) (n53_h_Fm_bound hτ hIm h2 hκ)

/-- On `U′`: `f(κ) = exp(iθκ − τ(κ² + cκ) + Σ_m F_m(κ))`. -/
theorem n53_h_f_eq (θ : ℝ) (c : ℂ) {κ : ℂ} (hκ : κ ∈ n53_h_U τ) :
    n50_p348_f θ c τ κ =
      cexp (I * θ * κ - τ * (κ ^ 2 + c * κ) + ∑' m, n53_h_Fm τ κ m) := by
  have hp := (n53_h_Fm_summable hτ hIm h2 hκ).hasSum.cexp
  have hfac : (cexp ∘ n53_h_Fm τ κ) = n50_p348_fac τ κ := by
    funext m
    simp only [Function.comp, n53_h_Fm, n50_p348_fac]
    rw [Complex.exp_sub, Complex.exp_log (slitPlane_ne_zero (n53_h_lower_one hτ hIm h2 m).1),
      Complex.exp_log (slitPlane_ne_zero (n53_h_lower_k hτ hIm h2 hκ m).1)]
  rw [hfac] at hp
  rw [n50_p348_f, hp.tprod_eq, ← Complex.exp_add]

/-- The summand is holomorphic on `U′`. -/
theorem n53_h_f_diff (θ : ℝ) (c : ℂ) :
    DifferentiableOn ℂ (n50_p348_f θ c τ) (n53_h_U τ) := by
  have hts : DifferentiableOn ℂ (fun κ ↦ ∑' m, n53_h_Fm τ κ m) (n53_h_U τ) :=
    differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left 20) (n53_h_Fm_diff hτ hIm h2)
      (n53_h_U_open τ) fun m κ hκ ↦ n53_h_Fm_bound hτ hIm h2 hκ m
  have hd : DifferentiableOn ℂ
      (fun κ ↦ cexp (I * θ * κ - τ * (κ ^ 2 + c * κ) + ∑' m, n53_h_Fm τ κ m)) (n53_h_U τ) :=
    (DifferentiableOn.add (by fun_prop) hts).cexp
  exact hd.congr fun κ hκ ↦ n53_h_f_eq hτ hIm h2 θ c hκ

end good

/-- The half-strip `{Re κ ≥ −½, |Im κ| ≤ 1.2/|τ|}` lies in `U′` for `|τ|, K|τ| ≤ 1/100`. -/
lemma n53_h_strip {K : ℝ} {τ : ℂ} (hτ : 0 < τ.re) (hIm : |τ.im| ≤ K * ‖τ‖ ^ 2)
    (h1 : ‖τ‖ ≤ 1 / 100) (h2 : K * ‖τ‖ ≤ 1 / 100) {κ : ℂ} (hre : -1 / 2 ≤ κ.re)
    (him : |κ.im| ≤ 1.2 / ‖τ‖) : κ ∈ n53_h_U τ := by
  obtain ⟨hi, -⟩ := n50_p348_tau hτ hIm (by linarith)
  have ht : 0 < ‖τ‖ := lt_of_lt_of_le hτ (re_le_norm τ)
  have hret : τ.re ≤ ‖τ‖ := re_le_norm τ
  have hy : ‖τ‖ * |κ.im| ≤ 1.2 := by rwa [le_div_iff₀ ht, mul_comm] at him
  have hiy : |τ.im * κ.im| ≤ 0.012 := by
    rw [abs_mul]
    calc |τ.im| * |κ.im| ≤ K * ‖τ‖ ^ 2 * |κ.im| := mul_le_mul_of_nonneg_right hIm (abs_nonneg _)
      _ = (K * ‖τ‖) * (‖τ‖ * |κ.im|) := by ring
      _ ≤ 1 / 100 * 1.2 := by
          have hK : 0 ≤ K * ‖τ‖ := by
            by_contra h; push Not at h
            have : |τ.im| < 0 := by nlinarith
            linarith [abs_nonneg τ.im]
          exact mul_le_mul h2 hy (by positivity) (by norm_num)
      _ = 0.012 := by norm_num
  have hre' : (τ * κ).re = τ.re * κ.re - τ.im * κ.im := by simp
  have him' : (τ * κ).im = τ.re * κ.im + τ.im * κ.re := by simp
  by_cases hbig : 1 / 2 < (τ * κ).re
  · exact Or.inr hbig
  push Not at hbig
  left
  rw [abs_le] at hiy hi
  refine ⟨by rw [hre']; nlinarith, ?_⟩
  rw [him']
  have hry : |τ.re * κ.im| ≤ 1.2 := by
    rw [abs_mul, abs_of_pos hτ]; nlinarith [abs_nonneg κ.im]
  have hxr : τ.re * κ.re ≤ 0.512 := by rw [hre'] at hbig; linarith
  have hix : |τ.im * κ.re| ≤ 0.026 := by
    rw [abs_mul]
    rcases le_total 0 κ.re with h0 | h0
    · rw [abs_of_nonneg h0]
      have : |τ.im| ≤ 0.0501 * τ.re := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    · rw [abs_of_nonpos h0]
      have : |τ.im| ≤ 0.0501 * τ.re := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
  calc |τ.re * κ.im + τ.im * κ.re| ≤ |τ.re * κ.im| + |τ.im * κ.re| := abs_add_le _ _
    _ < 1.25 := by linarith

/-! ### (3.1): comparison with the real scale -/

/-- **(3.1)**, the upper bound: for `u° = |τ|(κ + ½)` with `Re u° ≥ 0`, `|Im u°| ≤ 1.2`,
`|u°| ≤ R`, `|f(κ)| ≤ exp(Re S_θ(u°)/|τ| + C)` for `τ` small in `𝒯_K`. -/
theorem n53_h_cmp {K : ℝ} (hK : 0 ≤ K) {R : ℝ} (hR : 0 ≤ R) {θ : ℝ} (hθ : |θ| ≤ π) (c : ℂ) :
    ∃ C : ℝ, ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ κ : ℂ,
      0 ≤ ((‖τ‖ : ℂ) * (κ + 1 / 2)).re → |((‖τ‖ : ℂ) * (κ + 1 / 2)).im| ≤ 1.2 →
      ‖(‖τ‖ : ℂ) * (κ + 1 / 2)‖ ≤ R →
      ‖n50_p348_f θ c τ κ‖ ≤
        Real.exp ((n50_p348_S θ ((‖τ‖ : ℂ) * (κ + 1 / 2))).re / ‖τ‖ + C) := by
  set M₁ := 2 * (R + 1) + 2 * π + 2 with hM₁
  set D := 2 * K * R + K + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have hM0 : 0 ≤ M₁ := by rw [hM₁]; nlinarith [Real.pi_pos]
  refine ⟨M₁ * D + 2 * K * R * M₁ + ‖c‖ * (R + 1) + 1, ?_⟩
  have hεD : (0 : ℝ) < 1 / (20 * D) := by positivity
  filter_upwards [n53_h_ev_good hK, n53_h_ev_small K hεD] with τ ⟨hτ, hIm, h1, h2⟩ hsm κ hre
    him hR'
  set t := ‖τ‖ with ht_def
  have ht : 0 < t := lt_of_lt_of_le hτ (re_le_norm τ)
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set u0 := (t : ℂ) * (κ + 1 / 2) with hu0
  set u := τ * κ with hu
  set W : Set ℂ := {w | -1 / 20 ≤ w.re} ∩ ({w | w.im ≤ 1.25} ∩ {w | -1.25 ≤ w.im}) ∩
    Metric.closedBall 0 (R + 1) with hW
  have hWc : Convex ℝ W := ((convex_halfSpace_re_ge _).inter ((convex_halfSpace_im_le _).inter
    (convex_halfSpace_im_ge _))).inter (convex_closedBall _ _)
  have hmemW : ∀ w : ℂ, -1 / 20 ≤ w.re → |w.im| ≤ 1.25 → ‖w‖ ≤ R + 1 → w ∈ W :=
    fun w a b d ↦ ⟨⟨a, (abs_le.1 b).2, (abs_le.1 b).1⟩, mem_closedBall_zero_iff.2 d⟩
  have hWp : ∀ w ∈ W, -1 / 20 ≤ w.re ∧ |w.im| ≤ 1.25 ∧ ‖w‖ ≤ R + 1 := fun w hw ↦
    ⟨hw.1.1, abs_le.2 ⟨hw.1.2.2, hw.1.2.1⟩, mem_closedBall_zero_iff.1 hw.2⟩
  have hderiv : ∀ w ∈ W, HasDerivWithinAt (n50_p348_S θ) (n50_p347_S1 θ w) W w := fun w hw ↦
    (n50_p347_hasDerivAt_S θ (n53_h_S1_bound hθ (hWp w hw).1
      (hWp w hw).2.1).1).hasDerivWithinAt
  have hbd : ∀ w ∈ W, ‖n50_p347_S1 θ w‖ ≤ M₁ := fun w hw ↦ by
    have h3 := (n53_h_S1_bound hθ (hWp w hw).1 (hWp w hw).2.1).2.2.2
    have h4 := (hWp w hw).2.2
    rw [hM₁]; linarith
  -- distances
  have hκn : ‖κ‖ ≤ R / t + 1 / 2 := by
    have e : κ = u0 / t - 1 / 2 := by rw [hu0]; field_simp; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    gcongr
  have hτt : ‖τ - (t : ℂ)‖ ≤ 2 * K * t ^ 2 := (n53_h_norm_sub τ hτ).trans (by linarith)
  have hKt : K * t ≤ K := by nlinarith
  have hdist : ‖u - u0‖ ≤ t * D := by
    have e : u - u0 = (τ - t) * κ - t / 2 := by rw [hu, hu0]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_two]
    calc ‖τ - (t : ℂ)‖ * ‖κ‖ + t / 2 ≤ 2 * K * t ^ 2 * (R / t + 1 / 2) + t / 2 := by
          gcongr
      _ = t * (2 * K * R + K * t + 1 / 2) := by field_simp
      _ ≤ t * D := by rw [hD]; gcongr; linarith
  have htD : t * D ≤ 1 / 20 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 20 * D)).1 hsm
    nlinarith
  -- membership
  have hu0W : u0 ∈ W := hmemW u0 (by linarith) (by linarith) (by linarith)
  have hre_d : |u.re - u0.re| ≤ t * D :=
    (abs_re_le_norm (u - u0)).trans hdist |>.trans' (by rw [sub_re])
  have him_d : |u.im - u0.im| ≤ t * D :=
    (abs_im_le_norm (u - u0)).trans hdist |>.trans' (by rw [sub_im])
  have hun : ‖u‖ ≤ R + 1 := by
    have := norm_sub_norm_le u u0; linarith
  have huW : u ∈ W := by
    refine hmemW u ?_ ?_ hun
    · have := (abs_le.1 hre_d).1; linarith
    · have := abs_sub_abs_le_abs_sub u.im u0.im; linarith
  -- Lemma P348
  have hU : (-1 / 20 ≤ u.re ∧ |u.im| ≤ 1.25) ∨ 1 / 2 ≤ u.re :=
    Or.inl ⟨(hWp u huW).1, (hWp u huW).2.1⟩
  obtain ⟨-, -, E, hE, hf⟩ := n50_lemmaP348 θ c hτ hIm h1 h2 hU
  rw [hf, Complex.norm_exp, Real.exp_le_exp]
  -- the mean value inequality
  have hmv := hWc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hu0W huW
  have h0W : (0 : ℂ) ∈ W := hmemW 0 (by norm_num) (by norm_num) (by simp; linarith)
  have hS0 : ‖n50_p348_S θ u0‖ ≤ M₁ * R := by
    have := hWc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd h0W hu0W
    rw [n53_h_S_zero, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hR' hM0)
  have hinv : ‖1 / τ - 1 / (t : ℂ)‖ ≤ 2 * K := by
    have e : 1 / τ - 1 / (t : ℂ) = ((t : ℂ) - τ) / (τ * t) := by field_simp
    rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_sub_rev,
      div_le_iff₀ (by positivity)]
    calc ‖τ - (t : ℂ)‖ ≤ 2 * K * t ^ 2 := hτt
      _ = 2 * K * (t * t) := by ring
  have key : (n50_p348_S θ u / τ).re ≤
      (n50_p348_S θ u0).re / t + (M₁ * D + 2 * K * R * M₁) := by
    have e : n50_p348_S θ u / τ = n50_p348_S θ u0 / t +
        ((n50_p348_S θ u - n50_p348_S θ u0) / τ + n50_p348_S θ u0 * (1 / τ - 1 / t)) := by
      field_simp; ring
    rw [e, add_re, div_ofReal_re]
    have hn1 : ‖(n50_p348_S θ u - n50_p348_S θ u0) / τ‖ ≤ M₁ * D := by
      rw [norm_div, div_le_iff₀ ht]
      calc ‖n50_p348_S θ u - n50_p348_S θ u0‖ ≤ M₁ * ‖u - u0‖ := hmv
        _ ≤ M₁ * (t * D) := mul_le_mul_of_nonneg_left hdist hM0
        _ = M₁ * D * t := by ring
    have hn2 : ‖n50_p348_S θ u0 * (1 / τ - 1 / t)‖ ≤ 2 * K * R * M₁ := by
      rw [norm_mul]
      calc ‖n50_p348_S θ u0‖ * ‖1 / τ - 1 / (t : ℂ)‖ ≤ (M₁ * R) * (2 * K) :=
            mul_le_mul hS0 hinv (norm_nonneg _) (by positivity)
        _ = 2 * K * R * M₁ := by ring
    have := (re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hn1 hn2))
    linarith
  have hcu : (-(c * u)).re ≤ ‖c‖ * (R + 1) := by
    refine (re_le_norm _).trans ?_
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left hun (norm_nonneg _)
  have hEre : E.re ≤ 1 := (re_le_norm E).trans (by linarith)
  have e2 : (n50_p348_S θ u / τ - c * u + E).re =
      (n50_p348_S θ u / τ).re + (-(c * u)).re + E.re := by
    simp only [sub_eq_add_neg, add_re]
  rw [e2]
  linarith

/-! ### (3.2): the Gaussian tail -/

/-- The arithmetic at the end of the proof of `n53_h_tail`. -/
lemma n53_h_tail_arith {t X re yy imxy thy q cu e K cn : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (htX : 5 ≤ t * X) (hX0 : 0 < X) (hre : t ≤ 1.0013 * re) (hB : re * yy ≤ 1.44 / t)
    (hC : imxy ≤ 2.4 * K * t * X) (hD : -thy ≤ 1.2 * π / t) (hq : q ≤ π ^ 2 / 8 / t)
    (hcu : cu ≤ cn * t * X + 1.2 * cn) (he : e ≤ 3 * t) (hc1 : (2.4 * K + cn) * t ≤ 2.24)
    (hc2 : t * (1.2 * cn + 3) ≤ 1) (hcn : 0 ≤ cn) :
    -(re * X ^ 2) + re * yy + imxy + -thy + q + cu + e ≤ -(t * X ^ 2 / 4) := by
  have hA : t * X ^ 2 ≤ 1.0013 * (re * X ^ 2) := by
    have := mul_le_mul_of_nonneg_right hre (sq_nonneg X); linarith
  have hP1 : 25 / t ≤ t * X ^ 2 := by
    rw [div_le_iff₀ ht]
    have := mul_le_mul htX htX (by norm_num) (by linarith)
    linarith
  have hP2 : 5 * X ≤ t * X ^ 2 := by
    have := mul_le_mul_of_nonneg_right htX hX0.le
    linarith
  have hpi := Real.pi_lt_d2
  have hpi2 : π ^ 2 / 8 ≤ 1.25 := by
    have := pow_le_pow_left₀ Real.pi_pos.le hpi.le 2
    norm_num at this
    linarith
  have hct : 1.2 * cn + 3 * t ≤ 1 / t := by
    rw [le_div_iff₀ ht]
    have := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 3 * t)
    linarith
  have h1t : 1.44 / t + 1.2 * π / t + π ^ 2 / 8 / t ≤ 6.5 / t := by
    have hnum : 1.44 + 1.2 * π + π ^ 2 / 8 ≤ 6.5 := by linarith
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right hnum ht.le
  have h7 : 7.5 / t = 6.5 / t + 1 / t := by ring
  have h9 : (2.4 * K + cn) * t * X ≤ 2.24 * X := mul_le_mul_of_nonneg_right hc1 hX0.le
  have h10 : -(re * X ^ 2) ≤ -(t * X ^ 2) / 1.0013 := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by norm_num)]; linarith
  clear h7
  set s := 1 / t with hs
  have e1 : 1.44 / t = 1.44 * s := by rw [hs]; ring
  have e2 : 1.2 * π / t = 1.2 * π * s := by rw [hs]; ring
  have e3 : π ^ 2 / 8 / t = π ^ 2 / 8 * s := by rw [hs]; ring
  have e4 : 25 / t = 25 * s := by rw [hs]; ring
  have e5 : 6.5 / t = 6.5 * s := by rw [hs]; ring
  rw [e1] at hB h1t; rw [e2] at hD h1t; rw [e3] at hq h1t; rw [e4] at hP1; rw [e5] at h1t
  linarith

/-- **(3.2)**: for `Re κ ≥ 5/|τ|`, `|Im κ| ≤ 1.2/|τ|` and `|θ| ≤ π`,
`|f(κ)| ≤ exp(−|τ|·(Re κ)²/4)` for `τ` small in `𝒯_K`. -/
theorem n53_h_tail {K : ℝ} (hK : 0 ≤ K) {θ : ℝ} (hθ : |θ| ≤ π) (c : ℂ) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ κ : ℂ, 5 / ‖τ‖ ≤ κ.re → |κ.im| ≤ 1.2 / ‖τ‖ →
      ‖n50_p348_f θ c τ κ‖ ≤ Real.exp (-(‖τ‖ * κ.re ^ 2 / 4)) := by
  have hε1 : (0 : ℝ) < 2.24 / (2.4 * K + ‖c‖ + 1) := by positivity
  have hε2 : (0 : ℝ) < 1 / (1.2 * ‖c‖ + 3) := by positivity
  filter_upwards [n53_h_ev_good hK, n53_h_ev_small K hε1, n53_h_ev_small K hε2] with τ
    ⟨hτ, hIm, h1, h2⟩ hs1 hs2 κ hX hy
  set t := ‖τ‖ with ht_def
  set X := κ.re with hX_def
  set y := κ.im with hy_def
  have ht : 0 < t := lt_of_lt_of_le hτ (re_le_norm τ)
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  obtain ⟨hi, hre⟩ := n50_p348_tau hτ hIm h2
  rw [← ht_def] at hre
  have htX : 5 ≤ t * X := by rwa [div_le_iff₀ ht, mul_comm] at hX
  have hX0 : 0 < X := by nlinarith
  have hty : t * |y| ≤ 1.2 := by rwa [le_div_iff₀ ht, mul_comm] at hy
  have hc1 : (2.4 * K + ‖c‖) * t ≤ 2.24 := by
    rw [lt_div_iff₀ (by positivity)] at hs1; linarith
  have hc2 : t * (1.2 * ‖c‖ + 3) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hs2; linarith
  have hKt : 0 ≤ K * t := by positivity
  have hiy : |τ.im * y| ≤ 1.2 * K * t := by
    rw [abs_mul]
    calc |τ.im| * |y| ≤ K * t ^ 2 * |y| := mul_le_mul_of_nonneg_right hIm (abs_nonneg _)
      _ = K * t * (t * |y|) := by ring
      _ ≤ K * t * 1.2 := mul_le_mul_of_nonneg_left hty hKt
      _ = 1.2 * K * t := by ring
  have hure : (τ * κ).re = τ.re * X - τ.im * y := by simp [hX_def, hy_def]
  have hu : 1 / 2 ≤ (τ * κ).re := by
    rw [hure]
    have : t * X ≤ 1.0013 * (τ.re * X) := by nlinarith
    have := (abs_le.1 hiy).2
    nlinarith
  obtain ⟨-, -, E, hE, hf⟩ := n50_lemmaP348 θ c hτ hIm h1 h2 (Or.inr hu)
  rw [hf, Complex.norm_exp, Real.exp_le_exp]
  set Q := Li2c (-cexp (-2 * (τ * κ))) + ((π ^ 2 / 12 : ℝ) : ℂ) with hQ
  have hS : n50_p348_S θ (τ * κ) / τ = -(τ * κ ^ 2) + I * θ * κ + Q / (2 * τ) := by
    rw [n50_p348_S, hQ]; field_simp
  have hQn : ‖Q‖ ≤ π ^ 2 / 4 := by
    have hw : ‖-cexp (-2 * (τ * κ))‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simp; nlinarith
    have hw1 : -cexp (-2 * (τ * κ)) ≠ 1 := fun h ↦ by
      have h' : ‖-cexp (-2 * (τ * κ))‖ < 1 := by
        rw [norm_neg, Complex.norm_exp, Real.exp_lt_one_iff]; simp; nlinarith
      rw [h, norm_one] at h'; exact lt_irrefl _ h'
    rw [hQ]
    refine (norm_add_le _ _).trans ?_
    rw [Li2c_eq_Li2 hw hw1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := N46.n46_norm_Li2_le hw
    linarith
  have hQre : (Q / (2 * τ)).re ≤ π ^ 2 / 8 / t := by
    refine (re_le_norm _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_two, div_le_div_iff₀ (by positivity) ht]
    nlinarith
  have hq1 : (-(τ * κ ^ 2)).re = -(τ.re * X ^ 2) + τ.re * y ^ 2 + 2 * τ.im * X * y := by
    simp [hX_def, hy_def, sq]; ring
  have hq2 : (I * θ * κ).re = -(θ * y) := by simp [hy_def]
  have hcu : (-(c * (τ * κ))).re ≤ ‖c‖ * t * X + 1.2 * ‖c‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_neg, norm_mul, norm_mul]
    have hk : ‖κ‖ ≤ X + |y| := by
      refine (Complex.norm_le_abs_re_add_abs_im κ).trans ?_
      rw [abs_of_pos hX0]
    calc ‖c‖ * (‖τ‖ * ‖κ‖) ≤ ‖c‖ * (t * (X + |y|)) := by gcongr
      _ = ‖c‖ * t * X + ‖c‖ * (t * |y|) := by ring
      _ ≤ ‖c‖ * t * X + ‖c‖ * 1.2 := by gcongr
      _ = ‖c‖ * t * X + 1.2 * ‖c‖ := by ring
  have hEre : E.re ≤ 3 * t := (re_le_norm E).trans hE
  have e2 : (n50_p348_S θ (τ * κ) / τ - c * (τ * κ) + E).re =
      (-(τ * κ ^ 2)).re + (I * θ * κ).re + (Q / (2 * τ)).re + (-(c * (τ * κ))).re + E.re := by
    rw [hS]; simp only [sub_eq_add_neg, add_re]
  rw [e2, hq1, hq2]
  -- the individual terms
  have hret : τ.re ≤ t := re_le_norm τ
  have hB : τ.re * y ^ 2 ≤ 1.44 / t := by
    rw [le_div_iff₀ ht]
    have h3 : (t * |y|) * (t * |y|) ≤ 1.2 * 1.2 :=
      mul_le_mul hty hty (by positivity) (by norm_num)
    have h4 : τ.re * y ^ 2 * t ≤ t * y ^ 2 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hret (sq_nonneg y)) ht.le
    have h5 : t * y ^ 2 * t = (t * |y|) * (t * |y|) := by
      rw [← sq_abs y]; ring
    linarith
  have hC : 2 * τ.im * X * y ≤ 2.4 * K * t * X := by
    have h5 : 2 * τ.im * X * y = 2 * X * (τ.im * y) := by ring
    have h6 : 2 * X * (τ.im * y) ≤ 2 * X * (1.2 * K * t) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hiy) (by linarith)
    linarith
  have hD : -(θ * y) ≤ 1.2 * π / t := by
    rw [le_div_iff₀ ht]
    have h6 : |θ * y| * t ≤ π * 1.2 := by
      rw [abs_mul]
      calc |θ| * |y| * t = |θ| * (t * |y|) := by ring
        _ ≤ π * 1.2 := mul_le_mul hθ hty (by positivity) Real.pi_pos.le
    have := mul_le_mul_of_nonneg_right (neg_le_abs (θ * y)) ht.le
    linarith
  exact n53_h_tail_arith ht (by linarith) htX hX0 hre hB hC hD hQre hcu hEre hc1 hc2
    (norm_nonneg c)

/-! ### The pointwise limit -/

/-- For fixed `κ ≠ 0`, `f(κ) → e^{Lκ}` as `τ → 0` in `𝒯_K`, `L = log 2 + iθ` (v257 §5). -/
theorem n53_h_f_tendsto {K : ℝ} (hK : 0 ≤ K) (θ : ℝ) (c : ℂ) {κ : ℂ} (hκ : κ ≠ 0) :
    Tendsto (fun τ ↦ n50_p348_f θ c τ κ) (𝓝[n53_h_T K] 0) (𝓝 (cexp (n53_h_L θ * κ))) := by
  set l := 𝓝[n53_h_T K] (0 : ℂ) with hl
  set g : ℂ → ℂ := fun τ ↦ n50_p348_S θ (τ * κ) / τ - c * (τ * κ) with hg
  have hS : HasDerivAt (n50_p348_S θ) (n53_h_L θ) 0 := by
    have h := n50_p347_hasDerivAt_S θ (u := 0) (by
      rw [mul_zero, Complex.exp_zero]; exact Or.inl (by norm_num))
    rwa [n53_h_S1_zero] at h
  have hsl := hasDerivAt_iff_tendsto_slope.1 hS
  have hmap : Tendsto (fun τ : ℂ ↦ τ * κ) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (n53_h_tendsto_zero K).mul_const κ; rwa [zero_mul] at this
    · filter_upwards [n53_h_ev_T K] with τ hT
      exact mul_ne_zero (n53_h_T_ne hT) hκ
  have hg_lim : Tendsto g l (𝓝 (n53_h_L θ * κ)) := by
    have h1 := (hsl.comp hmap).mul_const κ
    have h2 := ((n53_h_tendsto_zero K).mul_const κ).const_mul c
    rw [zero_mul, mul_zero] at h2
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [n53_h_ev_T K] with τ hT
    have hτ0 := n53_h_T_ne hT
    simp only [Function.comp, slope_def_field, hg]
    rw [n53_h_S_zero, sub_zero, sub_zero]
    field_simp
  have hexp := hg_lim.cexp
  have hb : ∀ᶠ τ in l, ‖n50_p348_f θ c τ κ - cexp (g τ)‖ ≤ ‖cexp (g τ)‖ * (6 * ‖τ‖) := by
    have hε : (0 : ℝ) < 1 / (20 * (‖κ‖ + 1)) := by positivity
    filter_upwards [n53_h_ev_good hK, n53_h_ev_small K hε] with τ ⟨hτ, hIm, h1, h2⟩ hs
    have hn : ‖τ * κ‖ ≤ 1 / 20 := by
      rw [norm_mul]
      rw [lt_div_iff₀ (by positivity)] at hs
      nlinarith [norm_nonneg τ, norm_nonneg κ]
    have hu : (-1 / 20 ≤ (τ * κ).re ∧ |(τ * κ).im| ≤ 1.25) ∨ 1 / 2 ≤ (τ * κ).re := by
      left
      have a1 := abs_re_le_norm (τ * κ)
      have a2 := abs_im_le_norm (τ * κ)
      exact ⟨by linarith [neg_abs_le (τ * κ).re], by linarith⟩
    obtain ⟨-, -, E, hE, hf⟩ := n50_lemmaP348 θ c hτ hIm h1 h2 hu
    have e : n50_p348_f θ c τ κ - cexp (g τ) = cexp (g τ) * (cexp E - 1) := by
      rw [hf, Complex.exp_add]; simp only [hg]; ring
    rw [e, norm_mul]
    gcongr
    exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)
  have h0 : Tendsto (fun τ ↦ n50_p348_f θ c τ κ - cexp (g τ)) l (𝓝 0) := by
    refine squeeze_zero_norm' hb ?_
    have hn : Tendsto (fun τ : ℂ ↦ ‖τ‖) l (𝓝 0) := by
      have := (continuous_norm.tendsto (0 : ℂ)).comp (n53_h_tendsto_zero K)
      rwa [norm_zero] at this
    have := hexp.norm.mul (hn.const_mul 6)
    rwa [mul_zero, mul_zero] at this
  have := h0.add hexp
  rwa [zero_add, show (fun τ ↦ n50_p348_f θ c τ κ - cexp (g τ) + cexp (g τ)) =
    fun τ ↦ n50_p348_f θ c τ κ from funext fun τ ↦ by ring] at this

/-! ### The Abel–Plana decomposition -/

/-- **The decomposition of `H`** by Lemma P349, with `Γ₀ = Γ(h)` for any `|h| ≤ π/(3|τ|)` and
`Γ_± = Γ(±π/(3|τ|))` (heights in the `κ`-plane), for `τ` small in `𝒯_K` and `|θ| ≤ π`. -/
theorem n53_h_decomp {K : ℝ} (hK : 0 ≤ K) {θ : ℝ} (hθ : |θ| ≤ π) (c : ℂ) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ h : ℝ, |h| ≤ π / 3 / ‖τ‖ →
      n53_h_H θ c τ = n50_p349_path (n50_p348_f θ c τ) h +
        n50_p349_path (fun κ ↦ n50_p348_f θ c τ κ * n50_p349_kp κ) (π / 3 / ‖τ‖) +
        n50_p349_path (fun κ ↦ n50_p348_f θ c τ κ * n50_p349_km κ) (-(π / 3 / ‖τ‖)) := by
  have hε : (0 : ℝ) < 1 / (100 * (K + 1)) := by positivity
  filter_upwards [n53_h_ev_good hK, n53_h_ev_small K (by norm_num : (0 : ℝ) < 1 / 100),
    n53_h_ev_small K hε, n53_h_tail hK hθ c] with τ ⟨hτ, hIm, h1, h2⟩ hs1 hs2 htail h hh
  set t := ‖τ‖ with ht_def
  have ht : 0 < t := lt_of_lt_of_le hτ (re_le_norm τ)
  have h2' : K * t ≤ 1 / 100 := by
    have : K * t ≤ K * (1 / (100 * (K + 1))) := mul_le_mul_of_nonneg_left hs2.le hK
    refine this.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set M := π / 3 / t with hM_def
  have hM : 0 < M := by positivity
  have hM12 : M ≤ 1.2 / t :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) ht.le
  have hR : ∀ x : ℂ, -1 / 2 ≤ x.re → |x.im| ≤ M → x ∈ n53_h_U τ := fun x a b ↦
    n53_h_strip hτ hIm hs1.le h2' a (b.trans hM12)
  have hf := n53_h_f_diff hτ hIm h2 θ c
  -- the compact part
  set x₀ := 5 / t + 1 / 2 with hx₀
  set Rect := (fun p : ℝ × ℝ ↦ ((-1 / 2 + p.1 : ℝ) : ℂ) + p.2 * I) ''
    (Icc 0 x₀ ×ˢ Icc (-M) M) with hRect
  have hRc : IsCompact Rect := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hRsub : Rect ⊆ n53_h_U τ := by
    rintro _ ⟨p, ⟨⟨hp1, -⟩, hp2⟩, rfl⟩
    exact hR _ (by simp; linarith) (by simp; exact abs_le.2 ⟨hp2.1, hp2.2⟩)
  obtain ⟨C₀, hC₀⟩ := hRc.exists_bound_of_continuousOn (hf.continuousOn.mono hRsub)
  set A := max C₀ 0 * Real.exp (5 / 8 * x₀) + Real.exp (5 / 16) with hA
  have hA0 : 0 ≤ max C₀ 0 * Real.exp (5 / 8 * x₀) := by positivity
  set B : ℝ → ℝ := fun x ↦ A * Real.exp (-(5 / 8) * x) with hB_def
  have hB : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, |y| ≤ M →
      ‖n50_p348_f θ c τ (((-1 / 2 + x : ℝ) : ℂ) + y * I)‖ ≤ B x := by
    intro x hx y hy
    by_cases hxx : x ≤ x₀
    · have h3 := hC₀ _ ⟨(x, y), ⟨⟨hx, hxx⟩, abs_le.1 hy⟩, rfl⟩
      have e1 : 1 ≤ Real.exp (5 / 8 * x₀) * Real.exp (-(5 / 8) * x) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have h4 : max C₀ 0 ≤ max C₀ 0 * Real.exp (5 / 8 * x₀) * Real.exp (-(5 / 8) * x) := by
        rw [mul_assoc]; exact le_mul_of_one_le_right (le_max_right _ _) e1
      simp only [hB_def, hA, add_mul]
      have := le_max_left C₀ 0
      nlinarith [Real.exp_pos (5 / 16), Real.exp_pos (-(5 / 8) * x)]
    · push Not at hxx
      have hre : 5 / t ≤ (((-1 / 2 + x : ℝ) : ℂ) + y * I).re := by simp; linarith
      have him : |(((-1 / 2 + x : ℝ) : ℂ) + y * I).im| ≤ 1.2 / t := by simp; linarith
      refine (htail _ hre him).trans ?_
      set X := (((-1 / 2 + x : ℝ) : ℂ) + y * I).re with hX
      have hX' : X = -1 / 2 + x := by simp [hX]
      have htX : 5 ≤ t * X := by rwa [div_le_iff₀ ht, mul_comm] at hre
      have h5 : 5 * X ≤ t * X ^ 2 := by
        have := mul_le_mul_of_nonneg_right htX (by nlinarith : (0 : ℝ) ≤ X); nlinarith
      have h6 : Real.exp (-(t * X ^ 2 / 4)) ≤ Real.exp (5 / 16) * Real.exp (-(5 / 8) * x) := by
        rw [← Real.exp_add, Real.exp_le_exp]; rw [hX'] at h5; nlinarith
      simp only [hB_def, hA, add_mul]
      have : 0 ≤ max C₀ 0 * Real.exp (5 / 8 * x₀) * Real.exp (-(5 / 8) * x) := by positivity
      linarith
  have hBi : IntegrableOn B (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 5 / 8)).const_mul A
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (by norm_num : -(5 / 8 : ℝ) < 0))).const_mul A
    rw [mul_zero] at this
    exact this
  have hP := n50_lemmaP349 (n53_h_U_open τ) hf hM le_rfl hh hR hB hBi hB0
  have hH : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, n50_p348_f θ c τ k) atTop
      (𝓝 (n53_h_H θ c τ)) := by
    have := (n53_h_summable θ c hτ).hasSum.tendsto_sum_nat
    refine this.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    exact (n53_h_f_nat θ c hτ hIm h1 h2 k).symm
  exact tendsto_nhds_unique hH hP

end MockTheta.N53
