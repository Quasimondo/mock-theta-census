module

public import MockTheta.N77AD2Thm336
public import QSeries.Analytic.PeriodicGaussLimit
import Mathlib.Tactic

/-!
# v288 Corollary 157: the radial limits at `q → 1` that need no modular transformation

For `t → 0⁺`:

* `F(e^{−t}) → L(0, χ₆) = −1` (`n77_ad2_F_tendsto`), from
  `QSeries.Analytic.tendsto_periodic_gauss` (period `6`);
* `𝒞₁⋆(e^{+t}) = ½ + (3/2)F(e^{−t}) → −1` and `𝒞₂⋆(e^{+t}) = 3/2 − (3/2)F(e^{−t}) → 3`
  (Theorem 336 (2));
* `𝒞₂(e^{−t}) → 3` (`n77_ad2_C2_tendsto_in`): the `n`-th term is
  `∏_{k<n} aᵏ(1 + a^{k+1})/(1 + a^{k+1} + a^{2k+2})`, `a = e^{−t}`, which tends to `(2/3)ⁿ` and is
  at most `(7/6)(6/7)ⁿ` (Tannery).

Text error: the text's proof of (1) uses `(1 − q^{2k})/(1 − q^{3k}) < 2/3`; in fact
`(1 + x)/(1 + x + x²) > 2/3` for `0 < x < 1` (`3(1 + x) − 2(1 + x + x²) = (1 − x)(1 + 2x)`), so the
domination by `(2/3)ⁿ` fails; the domination used here is `(7/6)(6/7)ⁿ`.
-/

@[expose] public section

open Finset Filter Topology Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-! ### `F(e^{−t}) → −1` -/

/-- `σ_k = (−1)^{k+1}((k+1)/3)`. -/
def n77_ad2_sig (k : ℕ) : ℂ := (-1) ^ (k + 1) * n77_ad1_chi3 (k + 1)

lemma n77_ad2_chi3_add3 (n : ℕ) : n77_ad1_chi3 (n + 3) = n77_ad1_chi3 n := by
  simp [n77_ad1_chi3, Nat.add_mod_right]

lemma n77_ad2_sig_per (k : ℕ) : n77_ad2_sig (k + 6) = n77_ad2_sig k := by
  rw [n77_ad2_sig, n77_ad2_sig, show k + 6 + 1 = k + 1 + 3 + 3 by ring, n77_ad2_chi3_add3,
    n77_ad2_chi3_add3, pow_add, pow_add]
  norm_num

lemma n77_ad2_F_eq {t : ℝ} (ht : 0 < t) :
    n77_ad1_F (rexp (-t) : ℂ) = ∑' k : ℕ, n77_ad2_sig k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  have hterm : ∀ n : ℕ, (-1) ^ n * n77_ad1_chi3 n * ((rexp (-t) : ℝ) : ℂ) ^ (n ^ 2) =
      (-1) ^ n * n77_ad1_chi3 n * cexp (-(t : ℂ) * (n : ℂ) ^ 2) := by
    intro n
    rw [ofReal_exp, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hs : Summable fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * ((rexp (-t) : ℝ) : ℂ) ^ (n ^ 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos (-t)).le
      (by rw [Real.exp_lt_one_iff]; linarith)) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hchi : ‖n77_ad1_chi3 n‖ ≤ 1 := by
      unfold n77_ad1_chi3; split_ifs <;> simp
    have h1 : rexp (-t) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    calc ‖n77_ad1_chi3 n‖ * rexp (-t) ^ (n ^ 2) ≤ 1 * rexp (-t) ^ n :=
          mul_le_mul hchi (pow_le_pow_of_le_one (Real.exp_pos _).le h1 (by nlinarith))
            (pow_nonneg (Real.exp_pos _).le _) zero_le_one
      _ = _ := one_mul _
  rw [n77_ad1_F, hs.tsum_eq_zero_add]
  simp only [n77_ad1_chi3, Nat.zero_mod, zero_ne_one, OfNat.zero_ne_ofNat, ite_false,
    mul_zero, zero_mul, zero_add]
  refine tsum_congr fun k ↦ ?_
  have := hterm (k + 1)
  simp only [n77_ad1_chi3] at this
  rw [this, n77_ad2_sig, n77_ad1_chi3]
  push_cast
  ring

/-- `F(e^{−t}) → L(0, χ₆) = −1` as `t → 0⁺`. -/
theorem n77_ad2_F_tendsto :
    Tendsto (fun t : ℝ ↦ n77_ad1_F (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 (-1)) := by
  have hmean : ∑ r ∈ range 6, n77_ad2_sig r = 0 := by
    simp [Finset.sum_range_succ, n77_ad2_sig, n77_ad1_chi3]
    norm_num
  have hval : -(1 / ((6 : ℕ) : ℂ)) * ∑ r ∈ range 6, (r : ℂ) * n77_ad2_sig r = -1 := by
    simp [Finset.sum_range_succ, n77_ad2_sig, n77_ad1_chi3]
    norm_num
  have hE0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hEs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (t : ℂ).re ∧ ‖(t : ℂ)‖ ≤ 2 * (t : ℂ).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [ofReal_re, norm_real, Real.norm_of_nonneg ht'.le]
    exact ⟨ht', by linarith⟩
  have h := QSeries.Analytic.tendsto_periodic_gauss (by norm_num : 0 < 6) n77_ad2_sig_per
    hmean hE0 hEs
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (n77_ad2_F_eq ht).symm

/-- `𝒞₁⋆(e^{+t}) → −1` and `𝒞₂⋆(e^{+t}) → 3` as `t → 0⁺`, for either root `ω`. -/
theorem n77_ad2_Cstar_tendsto_out {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    Tendsto (fun t : ℝ ↦ n77_ad1_C1star ω ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) := by
  have hF := n77_ad2_F_tendsto
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      n77_ad1_C1star ω ((rexp (-t) : ℂ))⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F (rexp (-t) : ℂ) ∧
      n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F (rexp (-t) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hq0 : ((rexp (-t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have hq : ‖((rexp (-t) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    obtain ⟨-, -, h3, h4⟩ := n77_ad2_thm336_two hq0 hq hω
    exact ⟨h3, h4⟩
  constructor
  · have := (hF.const_mul (3 / 2)).const_add (1 / 2)
    rw [show (1 / 2 : ℂ) + 3 / 2 * -1 = -1 by norm_num] at this
    exact this.congr' (ev.mono fun t h ↦ h.1.symm)
  · have := (hF.const_mul (3 / 2)).const_sub (3 / 2)
    rw [show (3 / 2 : ℂ) - 3 / 2 * -1 = 3 by norm_num] at this
    exact this.congr' (ev.mono fun t h ↦ h.2.symm)

/-! ### `𝒞₂(e^{−t}) → 3` -/

/-- `r(x) = (1 + x)/(1 + x + x²)`. -/
def n77_ad2_r (x : ℝ) : ℝ := (1 + x) / (1 + x + x ^ 2)

/-- The `n`-th term of `𝒞₂(a)` for real `a`, as a product. -/
def n77_ad2_T (a : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, a ^ k * n77_ad2_r (a ^ (k + 1))

lemma n77_ad2_term_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (a : ℂ) ^ n.choose 2 * ((a : ℂ) ^ 2; (a : ℂ) ^ 2)_n / ((a : ℂ) ^ 3; (a : ℂ) ^ 3)_n =
      (n77_ad2_T a n : ℂ) := by
  have hreal : (a : ℂ) ^ n.choose 2 * ((a : ℂ) ^ 2; (a : ℂ) ^ 2)_n /
      ((a : ℂ) ^ 3; (a : ℂ) ^ 3)_n =
        ((a ^ n.choose 2 * (a ^ 2; a ^ 2)_n / (a ^ 3; a ^ 3)_n : ℝ) : ℂ) := by
    simp [qPochhammer]
  rw [hreal]
  congr 1
  clear hreal
  induction n with
  | zero => simp [qPochhammer, n77_ad2_T]
  | succ n ih =>
    have hx0 : 0 < a ^ (n + 1) := pow_pos ha0 _
    have hx1 : a ^ (n + 1) < 1 := pow_lt_one₀ ha0.le ha1 (by omega)
    have hD : ∀ m : ℕ, (a ^ 3; a ^ 3)_m ≠ 0 := by
      intro m
      unfold qPochhammer
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      have : a ^ 3 * (a ^ 3) ^ k < 1 := by
        rw [← pow_mul, ← pow_add]; exact pow_lt_one₀ ha0.le ha1 (by omega)
      linarith
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [n77_ad2_T, Finset.prod_range_succ, ← n77_ad2_T, ← ih, hc]
    unfold qPochhammer
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have e2 : a ^ 2 * (a ^ 2) ^ n = (a ^ (n + 1)) ^ 2 := by ring
    have e3 : a ^ 3 * (a ^ 3) ^ n = (a ^ (n + 1)) ^ 3 := by ring
    rw [e2, e3]
    have hD' := hD n
    unfold qPochhammer at hD'
    have h4 : 1 + a ^ (n + 1) + (a ^ (n + 1)) ^ 2 ≠ 0 := by positivity
    have h5 : 1 - a ^ (n + 1) ≠ 0 := by linarith
    rw [n77_ad2_r, pow_add]
    generalize a ^ (n + 1) = x at h4 h5 ⊢
    generalize ∏ i ∈ range n, (1 - a ^ 3 * (a ^ 3) ^ i) = P3 at hD' ⊢
    generalize ∏ i ∈ range n, (1 - a ^ 2 * (a ^ 2) ^ i) = P2
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      show 1 - x ^ 3 = (1 - x) * (1 + x + x ^ 2) by ring]
    field_simp

lemma n77_ad2_r_le_one {x : ℝ} (hx : 0 ≤ x) : n77_ad2_r x ≤ 1 := by
  rw [n77_ad2_r, div_le_one (by positivity)]; nlinarith

lemma n77_ad2_r_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ n77_ad2_r x := by
  rw [n77_ad2_r]; positivity

lemma n77_ad2_r_le {x : ℝ} (hx : 1 / 2 ≤ x) : n77_ad2_r x ≤ 6 / 7 := by
  rw [n77_ad2_r, div_le_iff₀ (by positivity)]; nlinarith

lemma n77_ad2_factor_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k * n77_ad2_r (a ^ (k + 1)) ≤ 6 / 7 := by
  have hy0 : 0 ≤ a ^ k := (pow_pos ha0 k).le
  have hy1 : a ^ k ≤ 1 := pow_le_one₀ ha0.le ha1.le
  have hx0 : 0 ≤ a ^ (k + 1) := (pow_pos ha0 _).le
  rcases le_or_gt (1 / 2) (a ^ (k + 1)) with h | h
  · calc a ^ k * n77_ad2_r (a ^ (k + 1)) ≤ 1 * (6 / 7) :=
          mul_le_mul hy1 (n77_ad2_r_le h) (n77_ad2_r_nonneg hx0) zero_le_one
      _ = 6 / 7 := one_mul _
  · have hsq : (a ^ k) ^ 2 ≤ a ^ (k + 1) := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one ha0.le ha1.le (by omega)
    have hy : a ^ k < 6 / 7 := by nlinarith
    calc a ^ k * n77_ad2_r (a ^ (k + 1)) ≤ a ^ k * 1 :=
          mul_le_mul_of_nonneg_left (n77_ad2_r_le_one hx0) hy0
      _ ≤ 6 / 7 := by linarith

lemma n77_ad2_T_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    0 ≤ n77_ad2_T a n ∧ n77_ad2_T a n ≤ 7 / 6 * (6 / 7) ^ n := by
  induction n with
  | zero => simp [n77_ad2_T]; norm_num
  | succ n ih =>
    rw [n77_ad2_T, Finset.prod_range_succ, ← n77_ad2_T]
    have hg0 : 0 ≤ a ^ n * n77_ad2_r (a ^ (n + 1)) :=
      mul_nonneg (pow_pos ha0 n).le (n77_ad2_r_nonneg (pow_pos ha0 _).le)
    refine ⟨mul_nonneg ih.1 hg0, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [n77_ad2_T]
      have := n77_ad2_r_le_one (pow_pos ha0 1).le
      simp at this
      linarith
    · calc n77_ad2_T a n * (a ^ n * n77_ad2_r (a ^ (n + 1)))
          ≤ (7 / 6 * (6 / 7) ^ n) * (6 / 7) :=
            mul_le_mul ih.2 (n77_ad2_factor_le ha0 ha1 hn) hg0 (by positivity)
        _ = 7 / 6 * (6 / 7) ^ (n + 1) := by ring

lemma n77_ad2_T_tendsto (n : ℕ) :
    Tendsto (fun a : ℝ ↦ n77_ad2_T a n) (𝓝[<] 1) (𝓝 ((2 / 3) ^ n)) := by
  have hc : Tendsto (fun a : ℝ ↦ n77_ad2_T a n) (𝓝 1) (𝓝 (n77_ad2_T 1 n)) := by
    unfold n77_ad2_T
    refine tendsto_finsetProd _ fun k _ ↦ ?_
    have hr : ContinuousAt (fun a : ℝ ↦ a ^ k * n77_ad2_r (a ^ (k + 1))) 1 := by
      unfold n77_ad2_r
      refine (continuousAt_id.pow k).mul ?_
      exact (continuousAt_const.add (continuousAt_id.pow _)).div
        ((continuousAt_const.add (continuousAt_id.pow _)).add ((continuousAt_id.pow _).pow 2))
        (by norm_num)
    exact hr.tendsto
  have h1 : n77_ad2_T 1 n = (2 / 3) ^ n := by
    simp [n77_ad2_T, n77_ad2_r, div_pow]; norm_num
  rw [← h1]
  exact hc.mono_left nhdsWithin_le_nhds

/-- `𝒞₂(a) → 3` as `a → 1⁻`. -/
theorem n77_ad2_C2_tendsto_one :
    Tendsto (fun a : ℝ ↦ n77_ad1_C2 (a : ℂ)) (𝓝[<] 1) (𝓝 3) := by
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a ∧ a < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha using ha
  have hg : ∑' n : ℕ, (((2 / 3 : ℝ) ^ n : ℝ) : ℂ) = 3 := by
    rw [← ofReal_tsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← hg]
  have hT := tendsto_tsum_of_dominated_convergence (f := fun a n ↦ (n77_ad2_T a n : ℂ))
    (g := fun n ↦ (((2 / 3 : ℝ) ^ n : ℝ) : ℂ)) (bound := fun n ↦ 7 / 6 * (6 / 7 : ℝ) ^ n)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    (fun n ↦ (continuous_ofReal.tendsto _).comp (n77_ad2_T_tendsto n))
    (hev.mono fun a ha n ↦ by
      rw [norm_real, Real.norm_of_nonneg (n77_ad2_T_bound ha.1 ha.2 n).1]
      exact (n77_ad2_T_bound ha.1 ha.2 n).2)
  refine hT.congr' (hev.mono fun a ha ↦ ?_)
  simp only [n77_ad1_C2]
  exact tsum_congr fun n ↦ (n77_ad2_term_eq ha.1 ha.2 n).symm

/-- `𝒞₂(e^{−t}) → 3` as `t → 0⁺`. -/
theorem n77_ad2_C2_tendsto_in :
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 3) := by
  refine n77_ad2_C2_tendsto_one.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((Real.continuous_exp.comp continuous_neg).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Function.comp_def, neg_zero, Real.exp_zero] at this
    exact this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < t := ht; linarith)

/-- **v288 Corollary 157**, the radial limits reachable without a modular transformation:
as `t → 0⁺`, `𝒞₂(e^{−t}) → 3`, `F(e^{−t}) → L(0, χ₆) = −1`, `𝒞₁⋆(e^{+t}) → −1` and
`𝒞₂⋆(e^{+t}) → 3` (`e^{+t}` is `(e^{−t})⁻¹`; `ω` either root of `ω² + ω + 1 = 0`).

Scope: of (1), the limit of `𝒞₂(e^{−t})` and the leading term of `𝒞₂⋆(e^{+t})`; of (3), the
limit of `𝒞₁⋆(e^{+t})`. Not covered: `𝒞₂(e^{+t}) → 3`, the all-orders expansions, the
exponential estimates of the obstructions and of `𝒞̂₂` (these need Dedekind's `η`-transformation
and Zwegers Theorem 1.11), all of (2), and the growth rates in (3).
[formalises: v288 Corollary 157 (1 and 3, radial limits of C2 inside and of the star series)] -/
theorem n77_ad2_cor157_limits {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 3) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_F (rexp (-t) : ℂ)) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C1star ω ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun t : ℝ ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) :=
  ⟨n77_ad2_C2_tendsto_in, n77_ad2_F_tendsto, (n77_ad2_Cstar_tendsto_out hω).1,
    (n77_ad2_Cstar_tendsto_out hω).2⟩

end MockTheta.N77
