module

public import MockTheta.N75B3Minus
public import MockTheta.N75B1C86
public import MockTheta.N75B2C84
public import MockTheta.N71ZFinal
public import MockTheta.N71HP250
public import MockTheta.N71FFinal
public import MockTheta.N71DPer
import Mathlib.Tactic

/-!
# v220 Theorem 233: `−2p(n) = C_J(n) + O(e^{0.4999√n})`, and Corollary 85 (a)

`p(n)` are the coefficients of `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}` (`n75_b1_P`; the
hypothesis `n75_b3_coeff p n75_b1_P` says that `p` is this sequence). Cauchy's formula for `−2P`
on the circle `|q| = e^{−t}`, `t = t_n = √V/(4√n)` (`n75_b3_cauchy`), is split into the arc
`|θ − π| ≤ Λt`, `Λ = √224`, and the rest:

* on the arc, `−2P = θ₄·𝒪 − v₁(−q)` by (L1) (`n75_b1_L1`); the integral of `θ₄·𝒪` is the sector
  at `q = −1` of Theorem 231 of v218 (`N71.n71_f_arc_minus`), which is
  `C_J(n) + O(t^{−k}e^{x*/t})` with `x* = V/16 + 4V/65` (`n75_b3_minus`, the proof of v218 with
  the sharper exponents of `MockTheta/N75B3Expo.lean`); `|v₁(−q)| ≤ Ct^{−C}e^{0.03/t}` (Lemma P276
  (a), `|σ| ≤ Λ < 30`);
* on the rest, `|θ − π| ≥ Λt ≥ 10t`, so `|P| ≤ exp(0.058/t + Ct^{−1/2}log(1/t))` (Lemma P276
  (b)), and `V/16 + 0.058 < x*`.

With `x*/t_n = (1/4 + 16/65)√V·√n ≤ 0.49986√n` every error is `O(e^{0.4999√n})`. The text uses
the arc `|θ − π| ≤ 10t`; here the arc of v218's formalisation (`Λ = √224`) is used, on which
`|v₁(−q)|` is bounded by Lemma P276 (a) as well. Corollary 85 (a) follows with the identity (L1)
for the coefficients (`n75_b3_L1_seq`, from (L1) for the functions and the uniqueness of the
coefficients by Cauchy's formula).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.V221 MockTheta.N60 MockTheta.N71

/-- `a` is the sequence of the coefficients of `f` on the unit disc:
`f(q) = Σ_k a(k)qᵏ` for `|q| < 1`. -/
def n75_b3_coeff (a : ℕ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k ↦ (a k : ℂ) * q ^ k) (f q)

lemma n75_b3_norm_q (t θ : ℝ) : ‖cexp (-((t : ℂ) - θ * I))‖ = Real.exp (-t) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma n75_b3_norm_e (t θ : ℝ) (n : ℕ) :
    ‖cexp (n * ((t : ℂ) - θ * I))‖ = Real.exp (n * t) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- **Cauchy's formula** for a power series on the circle `|q| = e^{−t}`: the integrand is
continuous and `a(n) = (1/2π)∫ f(e^{−t+iθ})e^{n(t−iθ)}dθ` over any period. -/
lemma n75_b3_cauchy {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k ↦ a k * q ^ k) (f q)) {t : ℝ} (ht : 0 < t)
    (x : ℝ) (n : ℕ) :
    Continuous (fun θ : ℝ ↦ f (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I))) ∧
    a n = (2 * π)⁻¹ * ∫ θ in x..x + 2 * π,
      f (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I)) := by
  set r := Real.exp (-(t / 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs := hf (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, ‖a k * (r : ℂ) ^ k‖ ≤ M := by
    obtain ⟨M, hM⟩ := hs.summable.tendsto_atTop_zero.norm.bddAbove_range
    exact ⟨M, fun k ↦ hM ⟨k, rfl⟩⟩
  have hq1 : ∀ θ : ℝ, ‖cexp (-((t : ℂ) - θ * I))‖ < 1 := fun θ ↦ by
    rw [n75_b3_norm_q]; exact Real.exp_lt_one_iff.2 (by linarith)
  set F : ℕ → ℝ → ℂ := fun k θ ↦
    a k * cexp (-((t : ℂ) - θ * I)) ^ k * cexp (n * ((t : ℂ) - θ * I))
  set u : ℕ → ℝ := fun k ↦ M * r ^ k * Real.exp (n * t)
  have hnF : ∀ k θ, ‖F k θ‖ ≤ u k := by
    intro k θ
    have hq : ‖cexp (-((t : ℂ) - θ * I))‖ = r ^ 2 := by
      rw [n75_b3_norm_q, hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : ‖a k‖ * r ^ k ≤ M := by
      have := hM k
      rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at this
    simp only [F, u, norm_mul, norm_pow, hq, n75_b3_norm_e]
    calc ‖a k‖ * (r ^ 2) ^ k * Real.exp (n * t) = (‖a k‖ * r ^ k) * r ^ k * Real.exp (n * t) := by
          ring
      _ ≤ M * r ^ k * Real.exp (n * t) := by gcongr
  have hu : Summable u := ((summable_geometric_of_lt_one hr0.le hr1).mul_left M).mul_right _
  have hF : ∀ θ : ℝ, HasSum (fun k ↦ F k θ)
      (f (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I))) := fun θ ↦
    (hf _ (hq1 θ)).mul_right _
  have hFc : ∀ k, Continuous (F k) := fun k ↦ by simp only [F]; fun_prop
  refine ⟨(continuous_tsum hFc hu hnF).congr fun θ ↦ (hF θ).tsum_eq, ?_⟩
  have hsI := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := x) (b := x + 2 * π) (F := F) (fun k _ ↦ u k)
    (fun k ↦ (hFc k).aestronglyMeasurable) (fun k ↦ Eventually.of_forall fun θ _ ↦ hnF k θ)
    (Eventually.of_forall fun _ _ ↦ hu) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ hF θ)
  have hk : ∀ k, ∫ θ in x..x + 2 * π, F k θ = if k = n then 2 * π * a n else 0 := by
    intro k
    have e : ∀ θ : ℝ, F k θ = a k * cexp (((n : ℂ) - k) * t) *
        cexp ((((k : ℤ) - n : ℤ) : ℂ) * I * θ) := fun θ ↦ by
      simp only [F, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_period]
    split_ifs with h1 h2 h2
    · subst h2; simp; ring
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · simp
  rw [← hsI.tsum_eq,
    tsum_eq_single n (fun k hk' ↦ by rw [hk k, ite_eq_right_iff.2 fun h ↦ absurd h hk']),
    hk n, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
  have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  field_simp

/-! ### (L1) for the coefficients -/

lemma n75_b3_th4_eq (q : ℂ) : th4 q = N14.n14_phi (-q) := by
  rw [th4, N14.n14_phi]
  refine tsum_congr fun k ↦ ?_
  rw [neg_pow q, n60d_neg_one_pow_sq]

/-- `θ₄(q)𝒪(q)q^{−n} = F(θ)` on the circle, `q = e^{−t+iθ}` (`N60.n60d_F`). -/
lemma n75_b3_F_eq {t : ℝ} (ht : 0 < t) (n : ℕ) (θ : ℝ) :
    th4 (cexp (-((t : ℂ) - θ * I))) * oeF (cexp (-((t : ℂ) - θ * I))) *
      cexp (n * ((t : ℂ) - θ * I)) = n60d_F t n θ := by
  rw [n60d_F, cI, n75_b3_th4_eq, n71_d_oeF_eq_gc (by simpa using ht)]; ring

/-- **(L1) for the coefficients**: if `p`, `V₁` are the coefficients of `P`, `v₁` and (L1) holds
for the functions, then `−2p(n) = c(n) − (−1)ⁿV₁(n)` (`n75_b2_L1`). -/
theorem n75_b3_L1_seq (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) : n75_b2_L1 V1 p := by
  intro n
  have hv' : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun k ↦ ((-1) ^ k * V1 k : ℝ) * q ^ k)
      (n75_b1_v1 (-q)) := fun q hq ↦ by
    have := hv (-q) (by rwa [norm_neg])
    refine this.congr_fun fun k ↦ ?_
    push_cast; rw [neg_pow]; ring
  obtain ⟨hcP, hP⟩ := n75_b3_cauchy hp one_pos 0 n
  obtain ⟨hcV, hV⟩ := n75_b3_cauchy hv' one_pos 0 n
  have hc := n60d_c_eq_integral one_pos 0 n
  have e : ∀ θ : ℝ, N14.n14_phi (-cexp (-(((1 : ℝ) : ℂ) - θ * I))) *
      gc 1 (((1 : ℝ) : ℂ) - θ * I) * cexp (n * (((1 : ℝ) : ℂ) - θ * I)) =
      n75_b1_v1 (-cexp (-(((1 : ℝ) : ℂ) - θ * I))) * cexp (n * (((1 : ℝ) : ℂ) - θ * I)) -
        2 * (n75_b1_P (cexp (-(((1 : ℝ) : ℂ) - θ * I))) *
          cexp (n * (((1 : ℝ) : ℂ) - θ * I))) := fun θ ↦ by
    have h1 := n75_b3_F_eq one_pos n θ
    rw [n60d_F, cI] at h1
    rw [← mul_assoc] at h1
    rw [← h1, hL1 _ (by rw [n75_b3_norm_q]; exact Real.exp_lt_one_iff.2 (by norm_num))]
    ring
  simp_rw [e] at hc
  rw [intervalIntegral.integral_sub (hcV.intervalIntegrable _ _)
    ((hcP.const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hc
  have h2 : ((-2 * p n : ℝ) : ℂ) = ((N55.n55_c n - (-1) ^ n * V1 n : ℝ) : ℂ) := by
    push_cast at hP hV hc ⊢
    linear_combination (-2) * hP - hc + hV
  exact_mod_cast h2

/-! ### Small exponents -/

/-- For `δ > 0` and any `C`, eventually `C·t^{−1/2}·log(1/t) ≤ δ/t`. -/
lemma n75_b3_small (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε →
    C * (√t)⁻¹ * Real.log (1 / t) ≤ δ / t := by
  set c : ℝ := δ / 4 / (|C| + 1)
  have hc : 0 < c := by positivity
  refine ⟨min 1 (c ^ 4), by positivity, fun t ht htε ↦ ?_⟩
  set w := √(√t) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (Real.sqrt_pos.2 ht)
  have hw2 : w ^ 2 = √t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hw4 : w ^ 4 = t := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw2, Real.sq_sqrt ht.le]
  have ht1 : t ≤ 1 := htε.trans (min_le_left _ _)
  have hwc : w ≤ c := by
    have h : w ^ 4 ≤ c ^ 4 := hw4 ▸ htε.trans (min_le_right _ _)
    exact le_of_pow_le_pow_left₀ (by norm_num) hc.le h
  -- `log(1/t) = 4·log(1/w) ≤ 4/w`
  have hlog : Real.log (1 / t) ≤ 4 / w := by
    have e : Real.log (1 / t) = 4 * Real.log (1 / w) := by
      rw [← hw4, one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / w by positivity)
    rw [e, show 4 / w = 4 * (1 / w) by ring]
    nlinarith
  have hl0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have hst : (√t)⁻¹ = 1 / w ^ 2 := by rw [hw2, one_div]
  calc C * (√t)⁻¹ * Real.log (1 / t) ≤ |C| * (1 / w ^ 2) * (4 / w) := by
        rw [hst]; gcongr; exact le_abs_self C
    _ = 4 * |C| * w / w ^ 4 := by field_simp
    _ ≤ δ / w ^ 4 := by
        gcongr
        have : |C| * w ≤ |C| * c := by gcongr
        have h2 : |C| * c ≤ δ / 4 := by
          simp only [c]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg C]
        nlinarith
    _ = δ / t := by rw [hw4]

/-- `t^{−k}e^{x*/t} ≤ A·e^{0.4999√n}` for `t = t_n = √V/(4√n)`. -/
lemma n75_b3_absorb233 (k : ℕ) : ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
    (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) ≤ A * Real.exp (0.4999 * √(n : ℝ)) := by
  set δ : ℝ := 0.00004
  refine ⟨4 ^ k * (k.factorial / δ ^ k), fun n hn ↦ ?_⟩
  set t := n71_f_t n
  have ht := n71_f_t_pos hn
  set x := √(n : ℝ)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hs : x = √Vcl / (4 * t) := n71_f_sqrt_n hn
  have hsV := n71_f_s_lo
  have hsV2 := n71_f_s_hi
  have hs0 : √Vcl ≠ 0 := by positivity
  have h1t : 1 / t = 4 * x / √Vcl := by
    rw [hs]; field_simp
  have h1t' : 1 / t ≤ 4 * x := by
    rw [h1t]; exact div_le_self (by positivity) (by linarith)
  have hxs : n75_b3_xs / t ≤ (0.4999 - δ) * x := by
    rw [div_eq_mul_one_div, h1t, n75_b3_xs_s]
    have e : √Vcl ^ 2 * (1 / 16 + 8 / (2 * (1 + 8 ^ 2))) * (4 * x / √Vcl) =
        √Vcl * (4 * (1 / 16 + 8 / (2 * (1 + 8 ^ 2)))) * x := by
      field_simp
    rw [e]
    simp only [δ]
    nlinarith
  have hpow : x ^ k ≤ k.factorial / δ ^ k * Real.exp (δ * x) := by
    have h := Real.pow_div_factorial_le_exp (δ * x) (by positivity) k
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (δ * x)]
  calc (1 / t) ^ k * Real.exp (n75_b3_xs / t) ≤ (4 * x) ^ k * Real.exp ((0.4999 - δ) * x) := by
        gcongr
    _ = 4 ^ k * x ^ k * Real.exp ((0.4999 - δ) * x) := by rw [mul_pow]
    _ ≤ 4 ^ k * (k.factorial / δ ^ k * Real.exp (δ * x)) * Real.exp ((0.4999 - δ) * x) := by
        gcongr
    _ = 4 ^ k * (k.factorial / δ ^ k) * Real.exp (0.4999 * x) := by
        rw [show (0.4999 : ℝ) * x = δ * x + (0.4999 - δ) * x by ring, Real.exp_add]; ring

/-! ### Theorem 233 -/

lemma n75_b3_rpow_le {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    C * t ^ (-C) ≤ |C| * (1 / t) ^ ⌈|C|⌉₊ := by
  have h1 : t ^ (-C) ≤ t ^ (-(⌈|C|⌉₊ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [Nat.le_ceil |C|, le_abs_self C])
  have h2 : t ^ (-(⌈|C|⌉₊ : ℝ)) = (1 / t) ^ ⌈|C|⌉₊ := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, one_div_pow, one_div]
  rw [h2] at h1
  calc C * t ^ (-C) ≤ |C| * t ^ (-C) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (1 / t) ^ ⌈|C|⌉₊ := by gcongr

/-- `−e^{−(t − iθ)} = e^{−τ}` with `τ = t(1 + iσ)`, `σ = (π − θ)/t`. -/
lemma n75_b3_neg_q {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    -cexp (-((t : ℂ) - θ * I)) = cexp (-((t : ℂ) * (1 + ((π - θ) / t : ℝ) * I))) := by
  have e : -((t : ℂ) * (1 + ((π - θ) / t : ℝ) * I)) = -((t : ℂ) - θ * I) - π * I := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast; field_simp; ring
  rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]; ring

/-- The core of Theorem 233: `|−2p(n) − C_J(n)| ≤ C·t^{−k}·e^{x*/t}`, `t = t_n`, for large `n`. -/
theorem n75_b3_core (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) (hL1 : n75_b1_L1) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - n71_f_C n| ≤ C * ((1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n)) := by
  obtain ⟨C₁, k₁, N₁, h₁⟩ := n75_b3_minus n71_z_P271b n71_z_P271a n71_h_H250
    n71_f_H267b1_holds n71_f_H267b2_holds
  obtain ⟨C₂, h₂⟩ := n75_b1_P276a
  obtain ⟨t₃, ht₃, C₃, h₃⟩ := n75_b1_P276b
  have hδ : 0 < n75_b3_xs - Vcl / 16 - 0.058 := by
    have := n71_f_V_ge; rw [n75_b3_xs_eq]; linarith
  obtain ⟨ε, hε, hεs⟩ := n75_b3_small C₃ hδ
  set k₂ : ℕ := ⌈|C₂|⌉₊
  set k := max k₁ k₂
  obtain ⟨N₀, hN₀⟩ := n71_f_eventually_t (ε := min (min ε t₃) (1 / 15)) (by positivity)
  refine ⟨2 * |C₁| + |C₂| + 2, k, max N₀ N₁, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_left hn)
  have hnN₁ : N₁ ≤ n := le_of_max_le_right hn
  set t := n71_f_t n with htdef
  have ht := n71_f_t_pos hn1
  have htε' : t ≤ ε := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht3 : t ≤ t₃ := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht15 : t ≤ 1 / 15 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hnt := n71_f_nt hn1
  have hΛ15 : √224 ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hΛ10 : 10 ≤ √224 := Real.le_sqrt_of_sq_le (by norm_num)
  have hπ := Real.pi_gt_three
  have hΛt0 : 0 ≤ √224 * t := by positivity
  have hΛt2 : √224 * t ≤ 15 * t := by nlinarith
  have hΛt3 : 10 * t ≤ √224 * t := by nlinarith
  set X := Real.exp (n75_b3_xs / t) with hXdef
  have hX0 : 0 < X := Real.exp_pos _
  have hk1 : (1 / t) ^ k₁ ≤ (1 / t) ^ k := pow_le_pow_right₀ h1t (le_max_left _ _)
  have hk2 : (1 / t) ^ k₂ ≤ (1 / t) ^ k := pow_le_pow_right₀ h1t (le_max_right _ _)
  have hk0 : 1 ≤ (1 / t) ^ k := one_le_pow₀ h1t
  obtain ⟨hgc, hpn⟩ := n75_b3_cauchy hp ht (π - √224 * t) n
  set g : ℝ → ℂ := fun θ ↦ n75_b1_P (cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I))
    with hgdef
  have hFc := n60d_continuous_F ht n
  set Vt : ℝ → ℂ := fun θ ↦ n60d_F t n θ + 2 * g θ with hVtdef
  have hVc : Continuous Vt := hFc.add (continuous_const.mul hgc)
  set a := π - √224 * t
  set b := π + √224 * t
  set gA := ∫ θ in a..b, g θ
  set gR := ∫ θ in b..a + 2 * π, g θ
  set FA := ∫ θ in a..b, n60d_F t n θ
  set VA := ∫ θ in a..b, Vt θ
  have hsplit : ∫ θ in a..a + 2 * π, g θ = gA + gR :=
    (intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)).symm
  have harc : -2 * gA = FA - VA := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hFc.intervalIntegrable _ _) (hVc.intervalIntegrable _ _)]
    congr 1; funext θ; simp only [Vt]; ring
  rw [hsplit] at hpn
  have hF := n71_f_arc_minus ht n (√224)
  set G := ∫ σ in (-√224)..√224, n60d_G3 t n σ
  set Sm := ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j
  set Z := ((t / (2 * π) : ℝ) : ℂ) * G - ((√π : ℝ) : ℂ) * (n60d_s : ℂ) * Sm
  have hZ : ‖Z‖ ≤ C₁ * (1 / t) ^ k₁ * X := h₁ n hnN₁
  -- the identity
  have hπ0 : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hFA : (2 * π : ℂ)⁻¹ * FA =
      (((-1) ^ n * (((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * G)).re : ℝ) : ℂ) := by
    simp only [FA, a, b]; rw [hF, ← htdef]; push_cast; field_simp
  have hre : (((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * G)).re -
      √π * ((1 + I) * (n60d_s : ℂ) * Sm).re = ((1 + I) * Z).re := by
    rw [show (1 + I) * Z = ((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * G) -
      ((√π : ℝ) : ℂ) * ((1 + I) * (n60d_s : ℂ) * Sm) by simp only [Z]; ring,
      Complex.sub_re]
    simp only [Complex.re_ofReal_mul]
  have hid : (((-2 * p n - n71_f_C n : ℝ)) : ℂ) = (((-1) ^ n * ((1 + I) * Z).re : ℝ) : ℂ) -
      (2 * π : ℂ)⁻¹ * VA - 2 * ((2 * π : ℂ)⁻¹ * gR) := by
    have hC : (n71_f_C n : ℂ) = (((-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) * Sm).re : ℝ) : ℂ) := by
      rfl
    rw [← hre]
    push_cast at hpn hFA hC ⊢
    rw [hC]
    linear_combination (-2) * hpn + hFA + (2 * (π : ℂ))⁻¹ * harc
  -- the three bounds
  have hA : |(-1) ^ n * ((1 + I) * Z).re| ≤ 2 * |C₁| * (1 / t) ^ k * X := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h2 : ‖(1 + I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    calc ‖(1 + I : ℂ)‖ * ‖Z‖ ≤ 2 * (|C₁| * (1 / t) ^ k * X) := by
          gcongr
          exact hZ.trans (by gcongr; exact le_abs_self C₁)
      _ = 2 * |C₁| * (1 / t) ^ k * X := by ring
  have hVpt : ∀ θ ∈ Set.uIcc a b, ‖Vt θ‖ ≤ |C₂| * (1 / t) ^ k * X := by
    intro θ hθ
    rw [Set.uIcc_of_le (by simp only [a, b]; linarith)] at hθ
    have hq : ‖cexp (-((t : ℂ) - θ * I))‖ < 1 := by
      rw [n75_b3_norm_q]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hv : Vt θ = n75_b1_v1 (-cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I)) := by
      simp only [Vt, g]
      rw [← n75_b3_F_eq ht n θ, hL1 _ hq]; ring
    rw [hv, norm_mul, n75_b3_norm_e, n75_b3_neg_q ht]
    have hσ : |(π - θ) / t| ≤ 30 := by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
      simp only [a, b] at hθ
      constructor <;> linarith [hθ.1, hθ.2]
    have hv2 := h₂ t ((π - θ) / t) ht (by linarith) hσ
    have hE : Real.exp (0.03 / t) * Real.exp (n * t) ≤ X := by
      rw [← Real.exp_add, hnt]; refine Real.exp_le_exp.2 ?_
      rw [show 0.03 / t + Vcl / (16 * t) = (Vcl / 16 + 0.03) / t by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [n75_b3_E2]) ht.le
    calc ‖n75_b1_v1 (cexp (-((t : ℂ) * (1 + ((π - θ) / t : ℝ) * I))))‖ * Real.exp (n * t)
        ≤ C₂ * t ^ (-C₂) * Real.exp (0.03 / t) * Real.exp (n * t) := by gcongr
      _ ≤ |C₂| * (1 / t) ^ k₂ * Real.exp (0.03 / t) * Real.exp (n * t) := by
          gcongr ?_ * _ * _; exact n75_b3_rpow_le ht ht1
      _ = |C₂| * (1 / t) ^ k₂ * (Real.exp (0.03 / t) * Real.exp (n * t)) := by ring
      _ ≤ |C₂| * (1 / t) ^ k * X := by gcongr
  have hB : ‖(2 * π : ℂ)⁻¹ * VA‖ ≤ |C₂| * (1 / t) ^ k * X := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun θ hθ ↦ hVpt θ (Set.uIoc_subset_uIcc hθ))
    rw [norm_mul, norm_inv, show ‖(2 * π : ℂ)‖ = 2 * π by
      rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le] ]
    have hab : |b - a| ≤ 2 * π := by
      rw [abs_of_nonneg (by simp only [a, b]; linarith)]; simp only [a, b]; linarith
    have h0 : 0 ≤ |C₂| * (1 / t) ^ k * X := by positivity
    calc (2 * π)⁻¹ * ‖VA‖ ≤ (2 * π)⁻¹ * (|C₂| * (1 / t) ^ k * X * |b - a|) := by gcongr
      _ ≤ (2 * π)⁻¹ * (|C₂| * (1 / t) ^ k * X * (2 * π)) := by gcongr
      _ = _ := by field_simp
  have hgpt : ∀ θ ∈ Set.uIcc b (a + 2 * π), ‖g θ‖ ≤ X := by
    intro θ hθ
    rw [Set.uIcc_of_le (by simp only [a, b]; linarith)] at hθ
    have hd : ∀ j : ℤ, 10 * t ≤ |θ - π - 2 * π * j| := by
      intro j
      have := n71_f_dist (y := θ - π) (p := 2 * π) (d := √224 * t) (by positivity) 0
        (by simp only [b] at hθ; push_cast; linarith [hθ.1])
        (by simp only [a] at hθ; push_cast; linarith [hθ.2]) j
      linarith
    have hP := h₃ t θ ht ht3 hd
    have e : cexp (-((t : ℂ) - θ * I)) = cexp (-t + θ * I) := by congr 1; ring
    simp only [g]
    rw [norm_mul, n75_b3_norm_e, e]
    have hs := hεs t ht htε'
    calc ‖n75_b1_P (cexp (-t + θ * I))‖ * Real.exp (n * t) ≤
        Real.exp (0.058 / t + C₃ * (√t)⁻¹ * Real.log (1 / t)) * Real.exp (n * t) := by gcongr
      _ ≤ X := by
          rw [← Real.exp_add, hnt]; refine Real.exp_le_exp.2 ?_
          have e2 : (n75_b3_xs - Vcl / 16 - 0.058) / t = n75_b3_xs / t - Vcl / (16 * t) -
              0.058 / t := by field_simp
          linarith
  have hD : ‖(2 * π : ℂ)⁻¹ * gR‖ ≤ X := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a + 2 * π)
      (fun θ hθ ↦ hgpt θ (Set.uIoc_subset_uIcc hθ))
    rw [norm_mul, norm_inv, show ‖(2 * π : ℂ)‖ = 2 * π by
      rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le] ]
    have hab : |a + 2 * π - b| ≤ 2 * π := by
      rw [abs_of_nonneg (by simp only [a, b]; linarith)]; simp only [a, b]; linarith
    calc (2 * π)⁻¹ * ‖gR‖ ≤ (2 * π)⁻¹ * (X * |a + 2 * π - b|) := by gcongr
      _ ≤ (2 * π)⁻¹ * (X * (2 * π)) := by gcongr
      _ = X := by field_simp
  -- assembling
  have hn : |-2 * p n - n71_f_C n| = ‖(((-2 * p n - n71_f_C n : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hid]
  have hA' : ‖((((-1) ^ n * ((1 + I) * Z).re : ℝ)) : ℂ)‖ ≤ 2 * |C₁| * (1 / t) ^ k * X := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hA
  calc ‖((((-1) ^ n * ((1 + I) * Z).re : ℝ)) : ℂ) - (2 * π : ℂ)⁻¹ * VA -
        2 * ((2 * π : ℂ)⁻¹ * gR)‖
      ≤ ‖((((-1) ^ n * ((1 + I) * Z).re : ℝ)) : ℂ)‖ + ‖(2 * π : ℂ)⁻¹ * VA‖ +
          2 * ‖(2 * π : ℂ)⁻¹ * gR‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
        gcongr
        exact norm_sub_le _ _
    _ ≤ 2 * |C₁| * (1 / t) ^ k * X + |C₂| * (1 / t) ^ k * X + 2 * ((1 / t) ^ k * X) := by
        gcongr
        exact hD.trans (le_mul_of_one_le_left hX0.le hk0)
    _ = (2 * |C₁| + |C₂| + 2) * ((1 / t) ^ k * X) := by ring

/-- **Theorem 233** of v220: with `J = ⌊√n/2⌋`, `−2p(n) = C_J(n) + O(e^{0.4999√n})`, for the
coefficients `p(n)` of `P`, given (L1).

Scope: `p` is the sequence of coefficients of `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}`
(`n75_b1_P`; hypothesis `n75_b3_coeff p n75_b1_P`, a definition of `p`); (L1)
`θ₄(q)𝒪(q) = v₁(−q) − 2P(q)` for `|q| < 1` is the hypothesis `n75_b1_L1` (literature, Andrews);
the statement is `n75_b2_T233 p`. The arc at `q = −1` has the width `√224·t` of v218's
formalisation instead of `10t` (v₁ is bounded there by Lemma P276 (a) as well), and the proof of
Theorem 231 for that sector is redone with the exponent `x* = V/16 + 4V/65`.
[formalises: v220 Theorem 233 (given L1)] -/
theorem n75_b3_T233 (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) (hL1 : n75_b1_L1) :
    n75_b2_T233 p := by
  obtain ⟨C, k, N, hC⟩ := n75_b3_core p hp hL1
  obtain ⟨A, hA⟩ := n75_b3_absorb233 k
  refine ⟨|C| * A, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  refine (hC n (le_of_max_le_left hn)).trans ?_
  have h0 : 0 ≤ (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) :=
    mul_nonneg (pow_nonneg (by have := n71_f_t_pos hn1; positivity) _) (Real.exp_pos _).le
  calc C * ((1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n))
      ≤ |C| * ((1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n)) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * (A * Real.exp (0.4999 * √(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hA n hn1) (abs_nonneg C)
    _ = _ := by ring

/-- **Corollary 85 (a)** of v220, given (L1): `c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n})`.

Scope: `p`, `V₁` are the coefficients of `P`, `v₁` (hypotheses `n75_b3_coeff`); (L1) for the
functions is `n75_b1_L1` and gives (L1) for the coefficients (`n75_b3_L1_seq`); Theorem 233 is
`n75_b3_T233`; then `N75.n75_b2_C85a`.
[formalises: v220 Corollary 85 (a, given L1)] -/
theorem n75_b3_C85a (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_b2_C85a V1 p (n75_b3_L1_seq V1 p hp hv hL1) (n75_b3_T233 p hp hL1)

end MockTheta.N75
