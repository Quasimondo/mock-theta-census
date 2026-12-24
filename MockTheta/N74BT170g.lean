module

public import MockTheta.N74BT170f
import Mathlib.Tactic

/-!
# v174 Theorem 170, part 7: the stationarity equations and the value at `ζ = −1`

At the interior maximiser `aU* + bV* = −log(1 − e^{−U*})`, `bU* + cV* = −log(1 − e^{−V*})`, so
`(x₁^a x₂^b)^N = 1 − x₁^N` (`(∗)` of the text). At `N = 2` this gives
`x₁^a x₂^b/(1 − x₁) = r₁ = ((1 + x₁)/(1 − x₁))^{1/2}`, and
`Ξ_f(−1) = 1 + σ₁r₁ + σ₂r₂ + (−1)^b σ₁σ₂r₁r₂`, which vanishes exactly when `b` is odd,
`σ₁ = σ₂ = 1` and `(r₁ − 1)(r₂ − 1) = 2`. Also: two-sided exponential bounds give
`t·log|F| → μ/K`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- The first-order condition in `U` at an interior maximiser. -/
lemma n74_b_He_stat {a b c : ℤ} {U₀ V₀ : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 ≤ V₀)
    (hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He a b c U V ≤ n74_b_He a b c U₀ V₀) :
    n74_b_gA U₀ = a * U₀ + b * V₀ := by
  have hd : HasDerivAt (fun U ↦ n74_b_He a b c U V₀) (-(a * U₀ + b * V₀) + n74_b_gA U₀) U₀ := by
    have hQ : HasDerivAt (fun U ↦ n74_b_Q a b c U V₀) (a * U₀ + b * V₀) U₀ := by
      have h1 := ((hasDerivAt_id U₀).pow 2).const_mul (a : ℝ)
      have h2 := (hasDerivAt_id U₀).const_mul (2 * (b : ℝ) * V₀)
      have h3 := ((h1.add h2).add_const ((c : ℝ) * V₀ ^ 2)).div_const 2
      convert h3 using 1
      · funext U; simp only [n74_b_Q, id, Pi.pow_apply, Pi.add_apply]; ring
      · simp only [id]; push_cast; ring
    have := (hQ.neg.add (n74_b_hasDerivAt_A hU₀)).add_const (n57c_A V₀)
    convert this using 1
    funext U; simp only [Pi.add_apply, Pi.neg_apply, n74_b_He]
  have hloc : IsLocalMax (fun U ↦ n74_b_He a b c U V₀) U₀ := by
    filter_upwards [Ioi_mem_nhds hU₀] with U hU
    exact hmax U V₀ (le_of_lt hU) hV₀
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- The stationarity equations at `(U*, V*)`. -/
lemma n74_b_pstar_stat {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    n74_b_gA (n74_b_pstar a b c).1 = a * (n74_b_pstar a b c).1 + b * (n74_b_pstar a b c).2 ∧
    n74_b_gA (n74_b_pstar a b c).2 = b * (n74_b_pstar a b c).1 + c * (n74_b_pstar a b c).2 := by
  obtain ⟨h1, h2, h3⟩ := n74_b_pstar_spec ha hc hb
  have hmax : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He a b c U V ≤
      n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 := fun U V hU hV ↦ by
    have := h3 U V hU hV
    have := n74_b_Q_nonneg ha hc hb (U - (n74_b_pstar a b c).1) (V - (n74_b_pstar a b c).2)
    linarith
  refine ⟨n74_b_He_stat h1 h2.le hmax, ?_⟩
  have := n74_b_He_stat (a := c) (b := b) (c := a) h2 h1.le fun V U hV hU ↦ by
    have := hmax U V hU hV
    rwa [n74_b_He_swap a b c U V, n74_b_He_swap a b c (n74_b_pstar a b c).1
      (n74_b_pstar a b c).2] at this
  linarith

/-- `x^m x'^n/(1 − x) = ((1 + x)/(1 − x))^{1/2}` from `(x^m x'^n)² = 1 − x²`. -/
lemma n74_b_r_eq {x w : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hw : 0 < w) (h : w ^ 2 = 1 - x ^ 2) :
    w / (1 - x) = Real.sqrt ((1 + x) / (1 - x)) := by
  have h1 : 0 < 1 - x := by linarith
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  nlinarith

/-- `r = ((1 + x)/(1 − x))^{1/2} > 1` for `0 < x < 1`. -/
lemma n74_b_r_gt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 1 < Real.sqrt ((1 + x) / (1 - x)) := by
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by linarith)]; linarith

/-- `r_i` at `N = 2`. -/
def n74_b_r1 (a b c : ℤ) : ℝ :=
  Real.sqrt ((1 + n74_b_x1 1 a b c) / (1 - n74_b_x1 1 a b c))

/-- `r_2` at `N = 2`. -/
def n74_b_r2 (a b c : ℤ) : ℝ :=
  Real.sqrt ((1 + n74_b_x2 1 a b c) / (1 - n74_b_x2 1 a b c))

lemma n74_b_x_pow_two (U : ℝ) : Real.exp (-(U / ((2 * 1 : ℕ) : ℝ))) ^ 2 = Real.exp (-U) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma n74_b_x_zpow (U : ℝ) (m : ℤ) :
    Real.exp (-(U / ((2 * 1 : ℕ) : ℝ))) ^ m = Real.exp (-(m * U / 2)) := by
  rw [← Real.rpow_intCast, ← Real.exp_mul]; congr 1; push_cast; ring

/-- The two quotients at `N = 2`: `x₁^a x₂^b/(1 − x₁) = r₁`, `x₁^b x₂^c/(1 − x₂) = r₂`. -/
lemma n74_b_quot_r {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) :
    n74_b_x1 1 a b c ^ a * n74_b_x2 1 a b c ^ b / (1 - n74_b_x1 1 a b c) = n74_b_r1 a b c ∧
    n74_b_x1 1 a b c ^ b * n74_b_x2 1 a b c ^ c / (1 - n74_b_x2 1 a b c) = n74_b_r2 a b c := by
  obtain ⟨hU, hV, -⟩ := n74_b_pstar_spec ha hc hb
  obtain ⟨s1, s2⟩ := n74_b_pstar_stat ha hc hb
  set U := (n74_b_pstar a b c).1
  set V := (n74_b_pstar a b c).2
  have hx : ∀ W : ℝ, 0 < W → 0 < Real.exp (-(W / ((2 * 1 : ℕ) : ℝ))) ∧
      Real.exp (-(W / ((2 * 1 : ℕ) : ℝ))) < 1 := fun W hW ↦
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by
      have : 0 < W / ((2 * 1 : ℕ) : ℝ) := by positivity
      linarith)⟩
  have key : ∀ W g : ℝ, 0 < W → -Real.log (1 - Real.exp (-W)) = g →
      Real.exp (-g) = 1 - Real.exp (-W) := by
    intro W g hW hg
    rw [← hg, neg_neg, Real.exp_log (n74_b_one_sub_exp_pos hW)]
  have k1 := key U _ hU s1
  have k2 := key V _ hV s2
  unfold n74_b_r1 n74_b_r2 n74_b_x1 n74_b_x2
  constructor
  · refine n74_b_r_eq (hx U hU).1 (hx U hU).2 (by positivity) ?_
    rw [n74_b_x_zpow, n74_b_x_zpow, n74_b_x_pow_two, ← Real.exp_add, ← Real.exp_nat_mul]
    rw [← k1]; congr 1; push_cast; ring
  · refine n74_b_r_eq (hx V hV).1 (hx V hV).2 (by positivity) ?_
    rw [n74_b_x_zpow, n74_b_x_zpow, n74_b_x_pow_two, ← Real.exp_add, ← Real.exp_nat_mul]
    rw [← k2]; congr 1; push_cast; ring

/-- **The value at `ζ = −1`.** -/
lemma n74_b_Xif_neg_one {s₁ s₂ : ℂ} {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (hae : Even a) (hce : Even c) (k l : ℤ) :
    n74_b_Xif 1 (-1) s₁ s₂ a b c k l =
      1 + s₁ * (-1) ^ ((a + 2 * k) / 2) * n74_b_r1 a b c +
        s₂ * (-1) ^ ((c + 2 * l) / 2) * n74_b_r2 a b c +
        (-1) ^ b * (s₁ * (-1) ^ ((a + 2 * k) / 2)) * (s₂ * (-1) ^ ((c + 2 * l) / 2)) *
          n74_b_r1 a b c * n74_b_r2 a b c := by
  obtain ⟨q1, q2⟩ := n74_b_quot_r ha hc hb
  obtain ⟨α, hα⟩ := hae
  obtain ⟨γ, hγ⟩ := hce
  have hx1lt : n74_b_x1 1 a b c < 1 := Real.exp_lt_one_iff.2 (by
    have := (n74_b_pstar_spec ha hc hb).1
    have : 0 < (n74_b_pstar a b c).1 / ((2 * 1 : ℕ) : ℝ) := by positivity
    linarith)
  have hx2lt : n74_b_x2 1 a b c < 1 := Real.exp_lt_one_iff.2 (by
    have := (n74_b_pstar_spec ha hc hb).2.1
    have : 0 < (n74_b_pstar a b c).2 / ((2 * 1 : ℕ) : ℝ) := by positivity
    linarith)
  have hx1 : (1 : ℂ) - n74_b_x1 1 a b c ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - n74_b_x1 1 a b c ≠ 0 by linarith)
  have hx2 : (1 : ℂ) - n74_b_x2 1 a b c ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - n74_b_x2 1 a b c ≠ 0 by linarith)
  have hx1r : n74_b_x1 1 a b c ≠ 0 := (Real.exp_pos _).ne'
  have hx2r : n74_b_x2 1 a b c ≠ 0 := (Real.exp_pos _).ne'
  have c1 : ((n74_b_r1 a b c : ℝ) : ℂ) =
      (n74_b_x1 1 a b c : ℂ) ^ a * (n74_b_x2 1 a b c : ℂ) ^ b / (1 - n74_b_x1 1 a b c) := by
    rw [← q1]; push_cast; rfl
  have c2 : ((n74_b_r2 a b c : ℝ) : ℂ) =
      (n74_b_x1 1 a b c : ℂ) ^ b * (n74_b_x2 1 a b c : ℂ) ^ c / (1 - n74_b_x2 1 a b c) := by
    rw [← q2]; push_cast; rfl
  rw [c1, c2]
  unfold n74_b_Xif
  simp only [show 2 * 1 = 2 from rfl, show range 2 = {0, 1} from rfl,
    sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by simp), sum_singleton, qPochhammer,
    prod_range_zero, prod_range_one, pow_zero, pow_one, mul_one, Nat.cast_zero, Nat.cast_one]
  have e10 : kf_E a b c (2 * k) (2 * l) 1 0 = (a + 2 * k) / 2 := by
    unfold kf_E; congr 1; ring
  have e01 : kf_E a b c (2 * k) (2 * l) 0 1 = (c + 2 * l) / 2 := by
    unfold kf_E; congr 1; ring
  have e11 : kf_E a b c (2 * k) (2 * l) 1 1 = (a + 2 * k) / 2 + b + (c + 2 * l) / 2 := by
    unfold kf_E; omega
  have e00 : kf_E a b c (2 * k) (2 * l) 0 0 = 0 := by unfold kf_E; simp
  have hx1' : (n74_b_x1 1 a b c : ℂ) ≠ 0 := by exact_mod_cast hx1r
  have hx2' : (n74_b_x2 1 a b c : ℂ) ≠ 0 := by exact_mod_cast hx2r
  have hm1 : (-1 : ℂ) ≠ 0 := by norm_num
  rw [e10, e01, e11, e00]
  simp only [add_zero, zero_add, mul_zero, zpow_zero, mul_one, one_mul, neg_neg,
    neg_mul, zpow_add₀ hx1', zpow_add₀ hx2', zpow_add₀ hm1]
  field_simp
  ring

lemma n74_b_iff_of_eq {X : ℂ} {y : ℝ} (h : X = (y : ℂ)) : X = 0 ↔ y = 0 := by
  rw [h, Complex.ofReal_eq_zero]

/-- `Ξ_f(−1) = 0` exactly when `b` is odd, `σ₁ = σ₂ = 1` and `(r₁ − 1)(r₂ − 1) = 2`
(for `σ_i = ±1`, `r_i > 1`). -/
lemma n74_b_zero_iff {σ₁ σ₂ : ℂ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (b : ℤ)
    {r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    1 + σ₁ * r₁ + σ₂ * r₂ + (-1) ^ b * σ₁ * σ₂ * r₁ * r₂ = 0 ↔
      Odd b ∧ σ₁ = 1 ∧ σ₂ = 1 ∧ (r₁ - 1) * (r₂ - 1) = 2 := by
  have hn1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases Int.even_or_odd b with hb | hb
  · have hn : ¬ Odd b := Int.not_odd_iff_even.2 hb
    simp only [hn, false_and, iff_false]
    rw [hb.neg_one_zpow]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rw [n74_b_iff_of_eq (y := (1 + r₁) * (1 + r₂)) (by push_cast; ring)]; nlinarith
    · rw [n74_b_iff_of_eq (y := (1 + r₁) * (1 - r₂)) (by push_cast; ring)]; nlinarith
    · rw [n74_b_iff_of_eq (y := (1 - r₁) * (1 + r₂)) (by push_cast; ring)]; nlinarith
    · rw [n74_b_iff_of_eq (y := (1 - r₁) * (1 - r₂)) (by push_cast; ring)]; nlinarith
  · simp only [hb, true_and]
    rw [hb.neg_one_zpow]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rw [n74_b_iff_of_eq (y := 2 - (r₁ - 1) * (r₂ - 1)) (by push_cast; ring)]
      simp only [true_and]; constructor <;> intro h <;> linarith
    · rw [n74_b_iff_of_eq (y := (1 + r₁) + r₂ * (r₁ - 1)) (by push_cast; ring)]
      simp only [hn1, false_and, and_false, iff_false]; intro h; nlinarith
    · rw [n74_b_iff_of_eq (y := (1 + r₂) + r₁ * (r₂ - 1)) (by push_cast; ring)]
      simp only [hn1, false_and, and_false, iff_false]; intro h; nlinarith
    · rw [n74_b_iff_of_eq (y := 1 - r₁ - r₂ - r₁ * r₂) (by push_cast; ring)]
      simp only [hn1, false_and, and_false, iff_false]; intro h; nlinarith

/-- Two-sided exponential bounds give `t·log|F| → μ/K`. -/
lemma n74_b_tlog {F : ℝ → ℂ} {c₁ C₂ μ K : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hK : 0 < K)
    (hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), c₁ * t ^ 2 * Real.exp (μ / (K * t)) ≤ ‖F t‖)
    (hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖F t‖ ≤ C₂ / t ^ 4 * Real.exp (μ / (K * t))) :
    Tendsto (fun t ↦ t * Real.log ‖F t‖) (𝓝[>] 0) (𝓝 (μ / K)) := by
  have hml : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hlo : Tendsto (fun t : ℝ ↦ t * Real.log c₁ + 2 * (t * Real.log t) + μ / K) (𝓝[>] 0)
      (𝓝 (μ / K)) := by
    convert ((h0.mul_const (Real.log c₁)).add (hml.const_mul 2)).add_const (μ / K) using 2
    simp
  have hhi : Tendsto (fun t : ℝ ↦ t * Real.log C₂ - 4 * (t * Real.log t) + μ / K) (𝓝[>] 0)
      (𝓝 (μ / K)) := by
    convert ((h0.mul_const (Real.log C₂)).sub (hml.const_mul 4)).add_const (μ / K) using 2
    simp
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hlow, hpos] with t h ht
    have hp : 0 < c₁ * t ^ 2 * Real.exp (μ / (K * t)) := by positivity
    have := Real.log_le_log hp h
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hc₁.ne' (by positivity),
      Real.log_exp, Real.log_pow] at this
    have e : t * (μ / (K * t)) = μ / K := by field_simp
    have := mul_le_mul_of_nonneg_left this ht.le
    push_cast at this
    nlinarith
  · filter_upwards [hup, hpos, hlow] with t h ht hl
    have hp : 0 < ‖F t‖ := lt_of_lt_of_le (by positivity) hl
    have := Real.log_le_log hp h
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div hC₂.ne' (by positivity),
      Real.log_exp, Real.log_pow] at this
    have e : t * (μ / (K * t)) = μ / K := by field_simp
    have := mul_le_mul_of_nonneg_left this ht.le
    push_cast at this
    nlinarith

end MockTheta.N74
