module

public import MockTheta.N77M9Rem
public import MockTheta.N63EThm
import Mathlib.Tactic

/-!
# v276 Theorem 307 (1), (2): the all-orders Gevrey-1 expansion at real `x = 1/X`

Real `X`, `x = 1/X`, `b = √x`, `t = −2πix`, `z = e^{2πia}`, `P = N33.n33_P x`,
`J(u) = n29_FJ (π/18) x u`, `I(u) = n29_FI (π/18) x u` (as in `N63.n63_e_thm296`), `c_k(z)` the
coefficients of the formal trivial series in `t` (`n77_m9_c`, Lemma P376).

* `n77_m9_H_F`: on `Γ_θ`, `H_m(s) = i·C₀·e^{−πim}·2πb·F_m(2πx·s)` with `F_m = N63.n63_e_F`;
* `n77_m9_H_bound_r`: `|H_m(r·e^{−iθ})| ≤ 0.761·e^{63π+2}·e^{−πη|r|}` from
  `N63.n63_e_F_line_bound` (the bound of the proofs of v262 Theorem 294 and v263 Theorem 296);
* `n77_m9_H_FJ_r`: `e^{t/8}∫_Γ H_a = i·P·e^{−πia}·J(a/b)` (`δ`-line version);
* `n77_m9_real_core`: the unified estimate on `Γ_θ` uniformly in `m ∈ [m₀, m₁]`;
* `n77_m9_thm307_one`, `n77_m9_thm307_two` (tagged).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N45
  MockTheta.N46 MockTheta.N53 MockTheta.N62 MockTheta.N63 MockTheta.N69

lemma n77_m9_arg_real {x : ℝ} (hx : 0 < x) : arg (x : ℂ) = 0 :=
  Complex.arg_ofReal_of_nonneg hx.le

lemma n77_m9_t_real (x : ℝ) : n62_s_t x = ((-(2 * π * x) : ℝ) : ℂ) * I := by
  rw [n62_s_t]; push_cast; ring

/-- `|C₀| = 1/√2` at real `x > 0`. -/
lemma n77_m9_C0_norm {x : ℝ} (hx : 0 < x) : ‖n62_s_C0 x‖ = 1 / √2 := by
  have hpi := Real.pi_pos
  have e : π ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 =
      ((π / (24 * x) - π * x / 12 : ℝ) : ℂ) * I := by
    rw [n62_s_t]
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [n62_s_C0, e, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

lemma n77_m9_exp_t8_norm (x : ℝ) : ‖cexp (n62_s_t x / 8)‖ = 1 := by
  rw [n77_m9_t_real, show ((-(2 * π * x) : ℝ) : ℂ) * I / 8 = ((-(2 * π * x) / 8 : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma n77_m9_eg_real {x : ℝ} (hx : 0 < x) (θ : ℝ) : n62_s_eg x θ = cexp (-(θ * I)) := by
  rw [n62_s_eg, n62_s_gam, n77_m9_arg_real hx, zero_div, zero_add]

/-- On `Γ_θ`: `H_m(r·e^{−iθ}) = i·C₀·e^{−πim}·2πb·F_m(2πxr·e^{−iθ})`. -/
lemma n77_m9_H_F {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 2)
    (m r : ℝ) :
    n77_m9_H x m (r * cexp (-(θ * I))) =
      I * n62_s_C0 x * cexp (-(π * I * m)) * ((2 * π * Real.sqrt x : ℝ) : ℂ) *
        n63_e_F x m (((2 * π * x * r : ℝ) : ℂ) * cexp (-(θ * I))) := by
  have hpi := Real.pi_pos
  have hb := n29_b_real hx
  have hβ : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hβ0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hβ2 : (Real.sqrt x : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  have hre : 0 < (x : ℂ).re := by simpa using hx
  have hargb : arg (z9_b x) = 0 := by rw [hb]; exact Complex.arg_ofReal_of_nonneg hβ.le
  have hg := n29_good_line hre hθ0 (by rw [hargb, abs_zero, sub_zero]; exact hθ)
    (Real.sqrt x * r)
  have hy : z9_b x * (r * cexp (-(θ * I))) = ((Real.sqrt x * r : ℝ) : ℂ) * cexp (-(θ * I)) := by
    rw [hb]; push_cast; ring
  rw [← hy] at hg
  have hinv : (1 / 2 : ℝ) < ((x : ℂ)⁻¹).re := by
    rw [← ofReal_inv, ofReal_re, lt_inv_comm₀ (by norm_num) hx]; linarith
  have hPsi := n34_e_iPhi_eq_Psi hre (c := 1 / 2) (by norm_num) (by norm_num) hinv hg
  unfold n77_m9_H n63_e_F n53_p345_f
  rw [hPsi, n63_e_c_half hx hx1]
  set e := cexp (-(θ * I))
  have e2 : ((2 * π * x * r : ℝ) : ℂ) * e / (2 * π * z9_b x) = z9_b x * (r * e) := by
    rw [hb]; push_cast; field_simp; rw [← hβ2]; ring
  have e3 : ((x⁻¹ : ℝ) : ℂ) * (((2 * π * x * r : ℝ) : ℂ) * e) = 2 * π * (r * e) := by
    push_cast; field_simp
  have e1 : (-((((2 * π * x * r : ℝ) : ℂ) * e) ^ 2 / 2) -
      2 * π * I * m * (((2 * π * x * r : ℝ) : ℂ) * e)) / (-2 * π * I * x) =
      n62_s_t x * (r * e) ^ 2 / 2 + 2 * π * m * (r * e) := by
    rw [n62_s_t]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [e1, e2, e3, hb]
  have : ((2 * π * Real.sqrt x : ℝ) : ℂ) * (2 * π * (Real.sqrt x : ℂ))⁻¹ = 1 := by
    push_cast; field_simp
  rw [div_eq_mul_inv]
  linear_combination (I * n62_s_C0 x * cexp (-(π * I * m)) *
    cexp (n62_s_t x * (r * e) ^ 2 / 2 + 2 * π * m * (r * e)) *
    n29_Psi (x : ℂ) (1 / 2) ((Real.sqrt x : ℂ) * (r * e)) * (1 + cexp (2 * π * (r * e)))⁻¹) *
    (-this)

/-- The constant of `n77_m9_H_bound_r`. -/
def n77_m9_CH : ℝ := 1 / √2 * (1.075 * Real.exp (63 * π + 2))

lemma n77_m9_CH_pos : 0 < n77_m9_CH := by unfold n77_m9_CH; positivity

/-- **The integrand bound at real `x = 1/X`** (from the proofs of v262 Theorem 294 and v263
Theorem 296): `|H_m(r·e^{−iθ})| ≤ C_H·e^{−πη|r|}`. -/
theorem n77_m9_H_bound_r {θ m₀ m₁ m X : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hL : 0 < m₀ * Real.cos θ - n45_gamma * Real.sin θ) (hm0 : m₀ ≤ m) (hm1 : m ≤ m₁)
    (hX : 4 ≤ X) (hXη : 2 ≤ n63_e_eta θ m₀ m₁ * X) (r : ℝ) :
    ‖n77_m9_H ((X⁻¹ : ℝ) : ℂ) m (r * cexp (-(θ * I)))‖ ≤
      n77_m9_CH * Real.exp (-(π * n63_e_eta θ m₀ m₁ * |r|)) := by
  have hpi := Real.pi_pos
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX
  have hX0 : 0 < X := by linarith
  rw [n77_m9_H_F hx (by linarith) hθ0 (by linarith) m r]
  have hB := n63_e_F_line_bound hθ0 hθ hL hm0 hm1 hX hXη (2 * π * r)
  have hw : ((2 * π * r / X : ℝ) : ℂ) = ((2 * π * X⁻¹ * r : ℝ) : ℂ) := by
    congr 1; field_simp
  rw [hw] at hB
  rw [mul_assoc, norm_mul, norm_mul, norm_mul, Complex.norm_I, n77_m9_C0_norm hx,
    Complex.norm_exp, one_mul]
  have hre : (-(π * I * (m : ℂ))).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hB
  unfold n77_m9_CH
  calc 1 / √2 * ‖((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) *
        n63_e_F X⁻¹ m (((2 * π * X⁻¹ * r : ℝ) : ℂ) * cexp (-(θ * I)))‖
      ≤ 1 / √2 * (1.075 * Real.exp (63 * π + 2) *
          Real.exp (-(n63_e_eta θ m₀ m₁ / 2 * (2 * π * |r|)))) := by gcongr
    _ = _ := by rw [← mul_assoc]; congr 2; ring

/-- `e^{t/8}∫_Γ H_a = i·P·e^{−πia}·J(a/b)` with `J = n29_FJ δ x`, for `Re x > 0`. -/
lemma n77_m9_H_FJ_r {x : ℂ} {δ : ℝ} (h : n62_s_adm x δ) (a : ℝ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      I * n33_P x * cexp (-(π * I * a)) * n29_FJ δ x ((a : ℂ) / z9_b x) := by
  have hb := n62_s_b_ne h
  have hL : cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      I * cexp (-(π * I * a)) * n33_P x *
        ∫ r : ℝ, n62_s_f x ((a : ℂ) / z9_b x) (n62_s_pt x δ 0 r) * cexp (-(δ * I)) := by
    rw [n62_s_cov h (n62_s_f x ((a : ℂ) / z9_b x)), ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    have := n77_m9_Pbf_r h a r
    linear_combination (-(n62_s_eg x δ)) * this
  have hpt0 : ∀ r : ℝ, n62_s_pt x δ 0 r = (r : ℂ) * cexp (-(δ * I)) := fun r ↦ by
    simp [n62_s_pt]
  simp_rw [hpt0] at hL
  rw [hL, n62_s_FJ_eq h]
  ring

/-- **The unified estimate at real `x = 1/X` on `Γ_θ`**, uniformly in `m ∈ [m₀, m₁]`:
`|i·P·e^{−πim}·J_θ(m/b) − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ`, `z = e^{2πim}`, `J_θ = n29_FJ θ x`. -/
theorem n77_m9_real_core {θ m₀ m₁ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hL : 0 < m₀ * Real.cos θ - n45_gamma * Real.sin θ)
    (hR : 0 < (1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ) :
    ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ m : ℝ, m₀ ≤ m → m ≤ m₁ →
      ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * m)) *
          n29_FJ θ ((X⁻¹ : ℝ) : ℂ) ((m : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * m)) *
          n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K := by
  have hpi := Real.pi_pos
  set η := n63_e_eta θ m₀ m₁
  have hη : 0 < η := lt_min hL hR
  set κ := π * η
  have hκ : 0 < κ := by positivity
  obtain ⟨hc0, hc25, -, -, -⟩ := n77_m9_c1_props (d := 1) one_pos le_rfl hκ
  set c₁ := n77_m9_c1 1 κ
  set C := n77_m9_CH
  refine ⟨(1 * (4 * C / κ)) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2), 10 / c₁,
    max 4 (max (2 / η) (8 * π / c₁)), by have := n77_m9_CH_pos; positivity, by positivity,
    lt_max_of_lt_left (by norm_num),
    fun X hX m hm0 hm1 K ↦ ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hXη : 2 / η ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXc : 8 * π / c₁ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX0 : 0 < X := by linarith
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  set x : ℂ := ((X⁻¹ : ℝ) : ℂ) with hxdef
  have hxne : x ≠ 0 := by rw [hxdef]; exact_mod_cast hx.ne'
  have harg : arg x = 0 := n77_m9_arg_real hx
  have htn : ‖n62_s_t x‖ = 2 * π * X⁻¹ := by
    rw [n62_s_norm_t, hxdef, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have ht1 : ‖n62_s_t x‖ ≤ c₁ / 4 := by
    rw [htn, ← div_eq_mul_inv, div_le_iff₀ hX0]
    rw [div_le_iff₀ hc0] at hXc
    linarith
  have hcθ := n46_cos_ge hθ0 hθ
  have hs2 : (1.4 : ℝ) ≤ √2 := by
    rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hα : 1 ≤ π * |Real.cos (arg x / 2 - θ)| - c₁ := by
    rw [harg, zero_div, zero_sub, Real.cos_neg, abs_of_pos (by linarith)]
    have := Real.pi_gt_three
    nlinarith
  have hadm : n62_s_adm x θ := by
    refine ⟨by simpa [hxdef] using hx, ?_, ?_, hθ0, ?_, ?_⟩
    · rw [hxdef, ← ofReal_inv, ofReal_re, inv_inv]; linarith
    · rw [hxdef, Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx4
    · rw [harg]; simp; linarith
    · rw [harg, zero_div, zero_sub, abs_neg, abs_of_pos hθ0]; linarith
  have heg : n62_s_eg x θ = cexp (-(θ * I)) := n77_m9_eg_real hx θ
  have hH : ∀ r : ℝ, ‖n77_m9_H x m (r * n62_s_eg x θ)‖ ≤ C * Real.exp (-(κ * |r|)) :=
    fun r ↦ by
      rw [heg]
      have := n77_m9_H_bound_r hθ0 hθ hL hm0 hm1 hX4
        (by rw [div_le_iff₀ hη] at hXη; linarith) r
      refine this.trans (le_of_eq ?_)
      simp only [κ, C, η]
  set N := ⌊c₁ / ‖n62_s_t x‖⌋₊
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; positivity
  have hN : (N : ℝ) * ‖n62_s_t x‖ ≤ c₁ := by
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rwa [le_div_iff₀ htp] at this
  have hcond : n69_a_cond x θ N := by
    unfold n69_a_cond
    rw [harg, zero_div, zero_add, zero_sub, Real.cos_neg]
    have hc : 0 < Real.cos θ := by linarith
    have h1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ < π := by
      have := Real.pi_gt_three; nlinarith
    exact mul_lt_mul_of_pos_right h1 hc
  have hS := n77_m9_shift_r hadm hcond m
  rw [n77_m9_H_FJ_r hadm m] at hS
  have hz : ‖cexp (2 * π * I * m)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hζ : ‖(cexp (2 * π * I * m))⁻¹ ^ N * cexp (n62_s_t x / 8)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul, hxdef,
      n77_m9_exp_t8_norm]
  have := n77_m9_unified hxne hz one_pos le_rfl hκ zero_le_one hH ht1 hα hζ
    (hS.trans (by ring)) K
  simpa [htn] using this

/-- **v276 Theorem 307 (1)**: for every `0 < a₁` there are `A, B, X₀ > 0` with
`|i·P·e^{−πia}·J(a/b) − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for all `a ∈ [a₁, 1]`, real `X ≥ X₀`
and `K ≥ 0`.

Scope: real `X ≥ X₀`, `x = 1/X`, `t = −2πix`, `z = e^{2πia}`, `J = n29_FJ (π/18) x` (as in
`N63.n63_e_thm296`), `c_k(z) = n77_m9_c k z` (the coefficients in `t`); `a₁ ≤ 1` is not needed.
The integrand bound on `Γ_θ`, `θ = min(π/4, a₁/2)`, is that of the proof of v263 Theorem 296
(`N63.n63_e_F_line_bound`); `c₁ = min(1/25, κ/(2L), 2/(5L))` with `d = 1` and `B = 10/c₁`
replace the text's `c₁` and `B = B₁`.
[formalises: v276 Theorem 307 (1)] -/
theorem n77_m9_thm307_one {a₁ : ℝ} (ha₁ : 0 < a₁) :
    ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, a₁ ≤ a → a ≤ 1 →
      ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
          n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
          n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K := by
  have hpi := Real.pi_pos
  set θ := min (π / 4) (a₁ / 2) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ : θ ≤ π / 4 := min_le_left _ _
  have hγ0 : 0 < n45_gamma := div_pos (Real.log_pos one_lt_two) (by positivity)
  have hγ := n45_gamma_lt_half
  have hc := n46_cos_ge hθ0 hθ
  have hsθ : Real.sin θ ≤ a₁ / 2 := (Real.sin_le hθ0.le).trans (min_le_right _ _)
  have hsn := n46_sin_pos hθ0 hθ
  have hs2 : (1 / 2 : ℝ) < √2 / 2 := by
    have : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hL : 0 < a₁ * Real.cos θ - n45_gamma * Real.sin θ := by
    have h1 : n45_gamma * Real.sin θ ≤ 1 / 2 * (a₁ / 2) :=
      mul_le_mul hγ.le hsθ hsn.le (by norm_num)
    have h2 : a₁ * (1 / 2) < a₁ * Real.cos θ := mul_lt_mul_of_pos_left (by linarith) ha₁
    linarith
  have hR : 0 < (1 - 1) * Real.cos θ + n45_gamma * Real.sin θ := by
    rw [sub_self, zero_mul, zero_add]; positivity
  obtain ⟨A, B, X₀, hA, hB, hX₀, hcore⟩ := n77_m9_real_core hθ0 hθ hL hR
  refine ⟨A, B, max 4 X₀, hA, hB, lt_max_of_lt_left (by norm_num), fun X hX a ha1 ha2 K ↦ ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  have hJ : n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) =
      n29_FJ θ ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) := by
    rw [n63_e_J_line hx a, n63_e_J_line hx a]
    exact (n63_e_rotate hx hx4 a (by positivity) (by linarith) hθ0 hθ).2
  rw [hJ]
  exact hcore X ((le_max_right _ _).trans hX) a ha1 ha2 K

/-- **v276 Theorem 307 (2)**: for every `a₁ < γ₀ = log 2/(2π)` there are `A, B, X₀ > 0` with
`|i·P·e^{−πia}·(J(a/b) − I(a/b)) − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for all `a ∈ [0, a₁]`,
real `X ≥ X₀` and `K ≥ 0`.

Scope: notation of `n77_m9_thm307_one`, `I = n29_FI (π/18) x`; `a = 0` is included and `0 < a₁`
is not needed. `J − I = −J_{π/4}((a+1)/b)` (v256 Lemma P345, `N63.n63_e_JmI_line`), the bound on
`Γ_{45°}` is that of the proof of v262 Theorem 294 (`N63.n63_e_F_line_bound` with `m = a + 1`).
[formalises: v276 Theorem 307 (2)] -/
theorem n77_m9_thm307_two {a₁ : ℝ} (ha₁ : a₁ < n45_gamma) :
    ∃ A B X₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, 0 ≤ a → a ≤ a₁ →
      ∀ K : ℕ, ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
          (n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
            n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ))) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) *
          n62_s_t ((X⁻¹ : ℝ) : ℂ) ^ k‖ ≤ A * K ! * (B * ‖n62_s_t ((X⁻¹ : ℝ) : ℂ)‖) ^ K := by
  have hpi := Real.pi_pos
  have hθ0 : (0 : ℝ) < π / 4 := by positivity
  have hθ : π / 4 ≤ π / 4 := le_rfl
  have hγ := n45_gamma_lt_half
  have hcs : Real.cos (π / 4) = Real.sin (π / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsn := n46_sin_pos hθ0 hθ
  have hL : 0 < 1 * Real.cos (π / 4) - n45_gamma * Real.sin (π / 4) := by
    rw [hcs]; nlinarith
  have hR : 0 < (1 - (1 + a₁)) * Real.cos (π / 4) + n45_gamma * Real.sin (π / 4) := by
    rw [hcs]; nlinarith
  obtain ⟨A, B, X₀, hA, hB, hX₀, hcore⟩ := n77_m9_real_core hθ0 hθ hL hR
  refine ⟨A, B, max 4 X₀, hA, hB, lt_max_of_lt_left (by norm_num), fun X hX a ha1 ha2 K ↦ ?_⟩
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  have hJI : n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
      n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) =
      -n29_FJ (π / 4) ((X⁻¹ : ℝ) : ℂ) (((a + 1 : ℝ) : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) := by
    rw [n63_e_JmI_line hx (by positivity) (by linarith) a, n63_e_J_line hx (a + 1)]
    rw [(n63_e_rotate hx hx4 (a + 1) (by positivity) (by linarith) hθ0 hθ).2]
  have hph : cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) = -cexp (-(π * I * a)) := by
    rw [show -(π * I * ((a + 1 : ℝ) : ℂ)) = -(π * I * a) + -(π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring
  have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
    rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h := hcore X ((le_max_right _ _).trans hX) (a + 1) (by linarith) (by linarith) K
  rw [hph, hz] at h
  rw [hJI]
  convert h using 3
  ring

end MockTheta.N77
