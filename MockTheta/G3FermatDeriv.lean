module

public import MockTheta.G3Fermat
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic

/-!
# The g₃ paper: the tangent derivative of the Fermat-curve identity (v242 Lemma P326 (b), (1.2))

Derivatives of `T_m` and `P_m` along a path, the tangent derivative of `lemmaP326_a` at a point
`(X₀, X₀^{−1})` with `X₀^m = e^{±iπ/3}`, the Laurent coefficients `R, C₀` of `G_m(X₀e^u)` and
the identity (1.2).
-/

@[expose] public section

open Finset Polynomial Filter Topology
open scoped QTheory

namespace MockTheta.G3

noncomputable section

variable {m : ℕ} {q : ℂ}

/-! ### Derivatives along a path -/

lemma g3_poch_hasDerivAt (q : ℂ) (r : ℕ) {a : ℂ → ℂ} {a' t : ℂ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun t ↦ (a t; q)_r) (a' * (g3_pp q r).derivative.eval (a t)) t := by
  have h := ((g3_pp q r).hasDerivAt (a t)).comp t ha
  rw [mul_comm] at h
  convert h using 1
  funext t; simp [g3_pp_eval]

/-- `∂T_m/∂x₁`. -/
def g3_T2x (m : ℕ) (q x₁ x₂ : ℂ) : ℂ :=
  ∑ r ∈ range m, q ^ r * (g3_pp q r).derivative.eval x₁ * (q * x₂; q)_r

/-- `∂T_m/∂x₂`. -/
def g3_T2y (m : ℕ) (q x₁ x₂ : ℂ) : ℂ :=
  ∑ r ∈ range m, q ^ r * (x₁; q)_r * (q * (g3_pp q r).derivative.eval (q * x₂))

lemma g3_T2_hasDerivAt {a b : ℂ → ℂ} {a' b' t : ℂ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t ↦ g3_T2 m q (a t) (b t))
      (a' * g3_T2x m q (a t) (b t) + b' * g3_T2y m q (a t) (b t)) t := by
  have h : ∀ r ∈ range m, HasDerivAt (fun t ↦ q ^ r * (a t; q)_r * (q * b t; q)_r)
      (q ^ r * (a' * (g3_pp q r).derivative.eval (a t)) * (q * b t; q)_r +
        q ^ r * (a t; q)_r * (q * b' * (g3_pp q r).derivative.eval (q * b t))) t :=
    fun r _ ↦ ((g3_poch_hasDerivAt q r ha).const_mul (q ^ r)).mul
      (g3_poch_hasDerivAt q r (hb.const_mul q))
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  simp only [g3_T2x, g3_T2y, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ by ring

/-- Logarithmic derivative of a finite product of nonvanishing functions. -/
lemma g3_prod_hasDerivAt {ι : Type*} (s : Finset ι) (f f' : ι → ℂ → ℂ) {t : ℂ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) (h0 : ∀ i ∈ s, f i t ≠ 0) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) ((∏ i ∈ s, f i t) * ∑ i ∈ s, f' i t / f i t) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | insert a s ha ih =>
    have ih := ih (fun i hi ↦ h i (mem_insert_of_mem hi)) (fun i hi ↦ h0 i (mem_insert_of_mem hi))
    have hf := (h a (mem_insert_self a s)).mul ih
    have ha0 := h0 a (mem_insert_self a s)
    simp only [prod_insert ha, sum_insert ha]
    refine hf.congr_deriv ?_
    field_simp

/-- `∂P_m` along a path, as `P_m` times a logarithmic derivative. -/
lemma g3_P2_hasDerivAt {a b : ℂ → ℂ} {a' b' t : ℂ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t)
    (h0 : ∀ i ∈ range m, 1 - a t * q ^ i ≠ 0 ∧ 1 - b t * q ^ (i + 1) ≠ 0) :
    HasDerivAt (fun t ↦ g3_P2 m q (a t) (b t)) (g3_P2 m q (a t) (b t) *
      ∑ i ∈ range m, -(i * (a' * q ^ i) / (1 - a t * q ^ i) +
        (i + 1) * (b' * q ^ (i + 1)) / (1 - b t * q ^ (i + 1)))) t := by
  set f : ℕ → ℂ → ℂ := fun i t ↦ (1 - a t * q ^ i) ^ i * (1 - b t * q ^ (i + 1)) ^ (i + 1)
  set f' : ℕ → ℂ → ℂ := fun i t ↦
    (i * (1 - a t * q ^ i) ^ (i - 1) * -(a' * q ^ i)) * (1 - b t * q ^ (i + 1)) ^ (i + 1) +
      (1 - a t * q ^ i) ^ i *
        ((↑(i + 1) : ℂ) * (1 - b t * q ^ (i + 1)) ^ (i + 1 - 1) * -(b' * q ^ (i + 1)))
  have hd : ∀ i ∈ range m, HasDerivAt (f i) (f' i t) t := fun i _ ↦ by
    have h1 := ((ha.mul_const (q ^ i)).const_sub 1).pow i
    have h2 := ((hb.mul_const (q ^ (i + 1))).const_sub 1).pow (i + 1)
    have := h1.mul h2
    refine this.congr_deriv ?_
    simp only [f', Pi.pow_apply]
  have hne : ∀ i ∈ range m, f i t ≠ 0 := fun i hi ↦
    mul_ne_zero (pow_ne_zero _ (h0 i hi).1) (pow_ne_zero _ (h0 i hi).2)
  have := g3_prod_hasDerivAt (range m) f f' hd hne
  refine this.congr_deriv ?_
  rw [show g3_P2 m q (a t) (b t) = ∏ i ∈ range m, f i t from rfl]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have h1 := (h0 i hi).1
  have h2 := (h0 i hi).2
  simp only [f, f']
  rcases i with _ | i
  · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add, Nat.zero_sub, pow_one]
    field_simp
    ring
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-! ### A path on the curve through `(X₀, X₀^{−1})` with tangent `(1, ω)` -/

/-- `ρ(u) = ω² e^{mu}/(ωe^{mu} − 1)`, so that `x₂(u) = X₀^{−1} ρ(u)^{1/m}` puts
`(X₀e^u, x₂(u))` on the curve. -/
def g3_rho (m : ℕ) (ω u : ℂ) : ℂ := ω ^ 2 * Complex.exp (m * u) / (ω * Complex.exp (m * u) - 1)

/-- The second coordinate of the path. -/
def g3_x2 (m : ℕ) (X₀ u : ℂ) : ℂ := X₀⁻¹ * g3_rho m (X₀ ^ m) u ^ ((m : ℂ)⁻¹)

variable {ω : ℂ}

lemma g3_ω_ne_one (hω : ω ^ 2 - ω + 1 = 0) : ω ≠ 1 := by
  rintro rfl; norm_num at hω

lemma g3_ω_ne_zero (hω : ω ^ 2 - ω + 1 = 0) : ω ≠ 0 := by
  rintro rfl; norm_num at hω

lemma g3_rho_zero (hω : ω ^ 2 - ω + 1 = 0) : g3_rho m ω 0 = 1 := by
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.2 (g3_ω_ne_one hω)
  simp only [g3_rho, mul_zero, Complex.exp_zero, mul_one]
  rw [div_eq_one_iff_eq h1]; linear_combination hω

lemma g3_rho_hasDerivAt (hω : ω ^ 2 - ω + 1 = 0) :
    HasDerivAt (g3_rho m ω) (m * ω) 0 := by
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.2 (g3_ω_ne_one hω)
  have he : HasDerivAt (fun u : ℂ ↦ Complex.exp (m * u)) (m * 1) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (m : ℂ)).cexp
    simpa [mul_comm] using this
  have hd := (he.const_mul (ω ^ 2)).div ((he.const_mul ω).sub_const 1)
    (by simpa using h1)
  refine hd.congr_deriv ?_
  simp only [mul_zero, Complex.exp_zero, mul_one]
  field_simp
  linear_combination (-(m : ℂ) * ω) * hω

lemma g3_x2_zero {X₀ : ℂ} (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    g3_x2 m X₀ 0 = X₀⁻¹ := by
  rw [g3_x2, g3_rho_zero hω, Complex.one_cpow, mul_one]

lemma g3_x2_hasDerivAt (hm : 0 < m) {X₀ : ℂ} (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    HasDerivAt (g3_x2 m X₀) (X₀⁻¹ * X₀ ^ m) 0 := by
  have hρ := (g3_rho_hasDerivAt (m := m) hω).cpow_const (c := (m : ℂ)⁻¹)
    (by rw [g3_rho_zero hω]; exact Complex.one_mem_slitPlane)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine (hρ.const_mul X₀⁻¹).congr_deriv ?_
  rw [g3_rho_zero hω, Complex.one_cpow]
  field_simp

lemma g3_x2_pow (hm : 0 < m) (X₀ u : ℂ) :
    g3_x2 m X₀ u ^ m = (X₀ ^ m)⁻¹ * g3_rho m (X₀ ^ m) u := by
  rw [g3_x2, mul_pow, inv_pow, Complex.cpow_nat_inv_pow _ hm.ne']

lemma g3_path_curve (hm : 0 < m) {X₀ u : ℂ} (hX : X₀ ≠ 0)
    (hu : X₀ ^ m * Complex.exp (m * u) - 1 ≠ 0) :
    (1 - (X₀ * Complex.exp u) ^ m) * (1 - g3_x2 m X₀ u ^ m) = 1 := by
  have hXm : X₀ ^ m ≠ 0 := pow_ne_zero _ hX
  rw [g3_x2_pow hm, g3_rho, mul_pow, ← Complex.exp_nat_mul]
  field_simp
  ring

/-! ### The tangent derivative of the product identity -/

lemma g3_Cm_ne_zero (hm : 0 < m) (hq : IsPrimitiveRoot q m) : g3_Cm m q ≠ 0 := by
  rw [← norm_ne_zero_iff, g3_Cm_norm hm hq]
  exact (Real.rpow_pos_of_pos (by exact_mod_cast hm) _).ne'

lemma g3_root_ne_one {ω : ℂ} (hω : ω ^ 2 - ω + 1 = 0) {z : ℂ} (hz : z ^ m = ω) : 1 - z ≠ 0 := by
  rintro h; rw [← sub_eq_zero.1 h, one_pow] at hz
  exact g3_ω_ne_one hω hz.symm

/-- **Tangent identity.** Differentiating `lemmaP326_a` at `(X₀, X₀^{−1})` along the curve, in
the tangent direction `(x₁, ωx₂)` (`ω = X₀^m`, `ω² − ω + 1 = 0`):
`m (x₁∂₁T + ω x₂∂₂T) = T (Σ_i (i z_i/(1−z_i) + ω (i+1) w_i/(1−w_i)) + α + βω)` with
`z_i = X₀q^i`, `w_i = X₀^{−1}q^{i+1}`, `α = m(m−3)/2`, `β = m(m+1)/2`. -/
lemma g3_tangent (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ}
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    g3_T2 m q X₀ X₀⁻¹ ≠ 0 ∧
    (m : ℂ) * (X₀ * g3_T2x m q X₀ X₀⁻¹ + X₀⁻¹ * X₀ ^ m * g3_T2y m q X₀ X₀⁻¹) =
      g3_T2 m q X₀ X₀⁻¹ * (∑ i ∈ range m, (i * (X₀ * q ^ i) / (1 - X₀ * q ^ i) +
        X₀ ^ m * ((i + 1) * (X₀⁻¹ * q ^ (i + 1)) / (1 - X₀⁻¹ * q ^ (i + 1)))) +
        (((m : ℤ) * (m - 3) / 2 : ℤ) : ℂ) + ((m * (m + 1) / 2 : ℕ) : ℂ) * X₀ ^ m) := by
  set ω := X₀ ^ m with hωdef
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hωdef; rw [hωdef] at hω; norm_num at hω
  have hω0 := g3_ω_ne_zero hω
  set α : ℤ := (m : ℤ) * (m - 3) / 2
  set β : ℕ := m * (m + 1) / 2
  set a : ℂ → ℂ := fun u ↦ X₀ * Complex.exp u
  set b : ℂ → ℂ := g3_x2 m X₀
  have ha : HasDerivAt a X₀ 0 := by
    have := (Complex.hasDerivAt_exp 0).const_mul X₀; simpa [a] using this
  have hb := g3_x2_hasDerivAt hm hω
  have ha0 : a 0 = X₀ := by simp [a]
  have hb0 : b 0 = X₀⁻¹ := g3_x2_zero hω
  -- the identity at the point
  have hC0 : (1 - X₀ ^ m) * (1 - X₀⁻¹ ^ m) = 1 := by
    rw [inv_pow, ← hωdef]; field_simp; linear_combination -hω
  have hid0 := g3_fermat_identity hm hq hX0 (inv_ne_zero hX0) hC0
  have hK : g3_Cm m q * X₀ ^ α * X₀⁻¹ ^ β ≠ 0 :=
    mul_ne_zero (mul_ne_zero (g3_Cm_ne_zero hm hq) (zpow_ne_zero _ hX0))
      (pow_ne_zero _ (inv_ne_zero hX0))
  rw [← hid0] at hK
  have hT0 : g3_T2 m q X₀ X₀⁻¹ ≠ 0 := fun h ↦ hK (by rw [h, zero_pow hm.ne', zero_mul])
  have hP0 : g3_P2 m q X₀ X₀⁻¹ ≠ 0 := right_ne_zero_of_mul hK
  refine ⟨hT0, ?_⟩
  -- the identity along the path
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), ω * Complex.exp (m * u) - 1 ≠ 0 := by
    have hc : ContinuousAt (fun u : ℂ ↦ ω * Complex.exp (m * u) - 1) 0 := by fun_prop
    exact hc.eventually_ne (by simpa using sub_ne_zero.2 (g3_ω_ne_one hω))
  have heq : (fun u ↦ g3_T2 m q (a u) (b u) ^ m * g3_P2 m q (a u) (b u)) =ᶠ[𝓝 0]
      fun u ↦ g3_Cm m q * a u ^ α * b u ^ β := by
    filter_upwards [hev] with u hu
    have ha' : a u ≠ 0 := mul_ne_zero hX0 (Complex.exp_ne_zero u)
    have hb' : b u ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero hX0) ?_
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; left
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hω0) (Complex.exp_ne_zero _)) hu
    exact g3_fermat_identity hm hq ha' hb' (g3_path_curve hm hX0 hu)
  -- derivatives of both sides
  have h0 : ∀ i ∈ range m, 1 - a 0 * q ^ i ≠ 0 ∧ 1 - b 0 * q ^ (i + 1) ≠ 0 := fun i _ ↦ by
    rw [ha0, hb0]
    refine ⟨g3_root_ne_one (m := m) hω ?_, ?_⟩
    · rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hq.pow_eq_one, one_pow, mul_one]
    · have := g3_root_ne_one (m := m) (z := X₀⁻¹ * q ^ (i + 1))
        (ω := ω⁻¹) (by field_simp; linear_combination hω) (by
          rw [mul_pow, ← pow_mul, mul_comm (i + 1), pow_mul, hq.pow_eq_one, one_pow, mul_one,
            inv_pow])
      exact this
  have hL := ((g3_T2_hasDerivAt (m := m) (q := q) ha hb).pow m).mul (g3_P2_hasDerivAt ha hb h0)
  have hR := ((hasDerivAt_zpow α (a 0) (Or.inl (by rw [ha0]; exact hX0))).comp 0 ha |>.const_mul
    (g3_Cm m q)).mul ((hasDerivAt_pow β (b 0)).comp 0 hb)
  have hR' := hR.congr_of_eventuallyEq heq
  have hu := hL.unique hR'
  rw [ha0, hb0] at hu
  simp only [Function.comp, Pi.pow_apply] at hu
  rw [g3_x2_zero hω] at hu
  simp only [ha0, hb0, a] at hu
  rw [← hωdef] at hu
  set T := g3_T2 m q X₀ X₀⁻¹
  set P := g3_P2 m q X₀ X₀⁻¹
  set dT := X₀ * g3_T2x m q X₀ X₀⁻¹ + X₀⁻¹ * ω * g3_T2y m q X₀ X₀⁻¹
  set S := ∑ i ∈ range m, (i * (X₀ * q ^ i) / (1 - X₀ * q ^ i) +
        ω * ((i + 1) * (X₀⁻¹ * q ^ (i + 1)) / (1 - X₀⁻¹ * q ^ (i + 1))))
  have hS : ∑ i ∈ range m, -(i * (X₀ * q ^ i) / (1 - X₀ * q ^ i) +
      (i + 1) * (X₀⁻¹ * ω * q ^ (i + 1)) / (1 - X₀⁻¹ * q ^ (i + 1))) = -S := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [hS] at hu
  have hβ0 : β ≠ 0 := (Nat.div_pos (by nlinarith) two_pos).ne'
  have e1 : X₀ ^ (α - 1) * X₀ = X₀ ^ α := by rw [zpow_sub_one₀ hX0, inv_mul_cancel_right₀ hX0]
  have e2 : X₀⁻¹ ^ (β - 1) * X₀⁻¹ = X₀⁻¹ ^ β := pow_sub_one_mul hβ0 _
  have hu2 : m * T ^ (m - 1) * dT * P + T ^ m * (P * -S) =
      T ^ m * P * α + T ^ m * P * β * ω := by
    rw [hid0]
    linear_combination hu + (g3_Cm m q * α * X₀⁻¹ ^ β) * e1 +
      (g3_Cm m q * X₀ ^ α * β * ω) * e2
  have hTm : T ^ m = T ^ (m - 1) * T := by rw [← pow_succ, Nat.sub_add_cancel hm]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m - 1) hT0) hP0)
  linear_combination hu2 + (P * (S + α + β * ω)) * hTm

/-! ### Laurent coefficients at a simple pole of the form `H(u)/(1 − e^{−mu})` -/

lemma g3_exp_taylor2_tendsto :
    Tendsto (fun v : ℂ ↦ (v - 1 + Complex.exp (-v)) / v ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ v in 𝓝[≠] (0 : ℂ), ‖(v - 1 + Complex.exp (-v)) / v ^ 2 - 1 / 2‖ ≤ ‖v‖ := by
    have h1 : ∀ᶠ v in 𝓝[≠] (0 : ℂ), ‖v‖ ≤ 1 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with v hv
      simpa using hv
    filter_upwards [h1, self_mem_nhdsWithin] with v hv hv0
    have hv0 : v ≠ 0 := hv0
    have hn : ‖-v‖ ≤ 1 := by rwa [norm_neg]
    have he := Complex.exp_bound hn (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, norm_neg] at he
    norm_num at he
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hv0)
    have : (v - 1 + Complex.exp (-v)) / v ^ 2 - 1 / 2 =
        (Complex.exp (-v) - (1 + -v + v ^ 2 / 2)) / v ^ 2 := by
      field_simp; ring
    rw [this, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ ‖v‖ ^ 3 * (4 / 18) := by
          convert he using 2; ring_nf
      _ ≤ ‖v‖ * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, pow_nonneg (norm_nonneg v) 2]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hb ?_
  have : Tendsto (fun v : ℂ ↦ ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ))
  exact this.mono_left nhdsWithin_le_nhds

lemma g3_one_sub_exp_hasDerivAt (c : ℂ) :
    HasDerivAt (fun u : ℂ ↦ 1 - Complex.exp (-(c * u))) c 0 := by
  have := (((hasDerivAt_id (0 : ℂ)).const_mul c).neg.cexp).const_sub 1
  refine this.congr_deriv ?_
  simp

lemma g3_slope_inv_tendsto {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun u : ℂ ↦ u / (1 - Complex.exp (-(c * u)))) (𝓝[≠] 0) (𝓝 c⁻¹) := by
  have h := (g3_one_sub_exp_hasDerivAt c).tendsto_slope.inv₀ hc
  refine h.congr' (Eventually.of_forall fun u ↦ ?_)
  simp [slope_def_field, inv_div]

lemma g3_bern_tendsto :
    Tendsto (fun v : ℂ ↦ 1 / (1 - Complex.exp (-v)) - 1 / v) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h := g3_exp_taylor2_tendsto.mul (g3_slope_inv_tendsto (c := 1) one_ne_zero)
  rw [inv_one, mul_one] at h
  refine h.congr' ?_
  have hne := (g3_one_sub_exp_hasDerivAt 1).eventually_ne (c := 0) one_ne_zero
  filter_upwards [hne, self_mem_nhdsWithin] with v hv hv0
  have hv0 : v ≠ 0 := hv0
  simp only [one_mul] at hv ⊢
  field_simp
  ring

/-- If `G(u) = H(u)/(1 − e^{−cu})` near `0` (`u ≠ 0`) with `H` differentiable at `0`, then
`G(u) − (H(0)/c)/u → H'(0)/c + H(0)/2`. -/
lemma g3_laurent_tendsto {c : ℂ} (hc : c ≠ 0) {G H : ℂ → ℂ} {H' : ℂ} (hH : HasDerivAt H H' 0)
    (hG : ∀ᶠ u in 𝓝[≠] (0 : ℂ), G u = H u / (1 - Complex.exp (-(c * u)))) :
    Tendsto (fun u ↦ G u - H 0 / c / u) (𝓝[≠] 0) (𝓝 (H' / c + H 0 / 2)) := by
  have h1 := hH.tendsto_slope.mul (g3_slope_inv_tendsto hc)
  have hcu : Tendsto (fun u : ℂ ↦ c * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun u : ℂ ↦ c * u) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_ne_zero hc hu
  have h2 := (g3_bern_tendsto.comp hcu).const_mul (H 0)
  have h := h1.add h2
  rw [← div_eq_mul_inv, mul_one_div] at h
  refine h.congr' ?_
  have hne := (g3_one_sub_exp_hasDerivAt c).eventually_ne (c := 0) hc
  filter_upwards [hne, self_mem_nhdsWithin, hG] with u hu hu0 hGu
  have hu0 : u ≠ 0 := hu0
  simp only [Function.comp, slope_def_field, sub_zero, hGu] at hu ⊢
  field_simp
  ring

/-- Uniqueness of the coefficients `R, C₀` in `G(u) = R/u + C₀ + o(1)`. -/
lemma g3_laurent_unique {G : ℂ → ℂ} {R C₀ R' C₀' : ℂ}
    (h : Tendsto (fun u ↦ G u - R / u) (𝓝[≠] 0) (𝓝 C₀))
    (h' : Tendsto (fun u ↦ G u - R' / u) (𝓝[≠] 0) (𝓝 C₀')) : R = R' ∧ C₀ = C₀' := by
  have hd := (h'.sub h)
  have hu : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 0)
  have hm := hu.mul hd
  rw [zero_mul] at hm
  have hRR : R - R' = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hm
    filter_upwards [self_mem_nhdsWithin] with u hu0
    have hu0 : u ≠ 0 := hu0
    field_simp; ring
  have hR : R = R' := sub_eq_zero.1 hRR
  subst hR
  exact ⟨rfl, tendsto_nhds_unique h h'⟩

/-! ### Sums over the roots of `x^m = ω` -/

lemma g3_sum_inv_one_sub (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ}
    (h1 : ∀ i ∈ range m, 1 - X₀ * q ^ i ≠ 0) :
    ∑ i ∈ range m, 1 / (1 - X₀ * q ^ i) = m / (1 - X₀ ^ m) := by
  have hpoly := X_pow_sub_C_eq_prod hq hm (rfl : X₀ ^ m = X₀ ^ m)
  have hfun : ∀ y : ℂ, y ^ m - X₀ ^ m = ∏ i ∈ range m, (y - q ^ i * X₀) := fun y ↦ by
    have := congrArg (Polynomial.eval y) hpoly
    simpa [Polynomial.eval_prod] using this
  have h0 : ∀ i ∈ range m, (fun y : ℂ ↦ y - q ^ i * X₀) 1 ≠ 0 := fun i hi ↦ by
    simpa [mul_comm] using h1 i hi
  have hd := g3_prod_hasDerivAt (range m) (fun i y ↦ y - q ^ i * X₀) (fun _ _ ↦ 1)
    (fun i _ ↦ (hasDerivAt_id 1).sub_const _) h0
  have hd' : HasDerivAt (fun y : ℂ ↦ y ^ m - X₀ ^ m) (m * 1 ^ (m - 1)) 1 :=
    (hasDerivAt_pow m 1).sub_const _
  have hfe : (fun y : ℂ ↦ y ^ m - X₀ ^ m) = fun y ↦ ∏ i ∈ range m, (y - q ^ i * X₀) := funext hfun
  rw [hfe] at hd'
  have hu := hd'.unique hd
  rw [← hfun 1, one_pow, one_pow, mul_one] at hu
  have hne : 1 - X₀ ^ m ≠ 0 := by
    rw [← one_pow m, hfun 1]; exact prod_ne_zero_iff.2 h0
  rw [hu, mul_div_cancel_left₀ _ hne]
  exact sum_congr rfl fun i _ ↦ by ring

/-- `s_A = Σ_i (X₀q^i/(1 − X₀q^i) − X₀^{−1}q^{i+1}/(1 − X₀^{−1}q^{i+1}))`. -/
def g3_sA (m : ℕ) (q X₀ : ℂ) : ℂ :=
  ∑ i ∈ range m, (X₀ * q ^ i / (1 - X₀ * q ^ i) - X₀⁻¹ * q ^ (i + 1) / (1 - X₀⁻¹ * q ^ (i + 1)))

/-- `s_B = Σ_i (i X₀q^i/(1 − X₀q^i) + (i+1) X₀^{−1}q^{i+1}/(1 − X₀^{−1}q^{i+1}))`. -/
def g3_sB (m : ℕ) (q X₀ : ℂ) : ℂ :=
  ∑ i ∈ range m, (i * (X₀ * q ^ i) / (1 - X₀ * q ^ i) +
    (i + 1) * (X₀⁻¹ * q ^ (i + 1)) / (1 - X₀⁻¹ * q ^ (i + 1)))

lemma g3_roots_ne (hq : IsPrimitiveRoot q m) {X₀ : ℂ} (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    ∀ i ∈ range m, 1 - X₀ * q ^ i ≠ 0 ∧ 1 - X₀⁻¹ * q ^ (i + 1) ≠ 0 := fun i _ ↦ by
  refine ⟨g3_root_ne_one (m := m) hω ?_, ?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  · exact g3_root_ne_one (m := m) (z := X₀⁻¹ * q ^ (i + 1)) (ω := (X₀ ^ m)⁻¹)
      (by have := g3_ω_ne_zero hω; field_simp; linear_combination hω) (by
        rw [mul_pow, ← pow_mul, mul_comm (i + 1), pow_mul, hq.pow_eq_one, one_pow, mul_one,
          inv_pow])

/-- The pairing `i ↔ m − 1 − i`: `Σ (i+1) w_i/(1 − w_i) = Σ i/(1 − z_i) − m Σ 1/(1 − z_i)`. -/
lemma g3_pair_sum (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ} (hX : X₀ ≠ 0)
    (hz : ∀ i ∈ range m, 1 - X₀ * q ^ i ≠ 0) :
    ∑ i ∈ range m, (i + 1) * (X₀⁻¹ * q ^ (i + 1)) / (1 - X₀⁻¹ * q ^ (i + 1)) =
      ∑ i ∈ range m, (i : ℂ) / (1 - X₀ * q ^ i) - m * ∑ i ∈ range m, 1 / (1 - X₀ * q ^ i) := by
  rw [← sum_range_reflect, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  have hz' := hz i hi
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have e1 : m - 1 - i + 1 = m - i := by omega
  have e2 : ((m - 1 - i : ℕ) : ℂ) + 1 = m - i := by
    rw [← Nat.cast_add_one, e1, Nat.cast_sub hi'.le]
  have e3 : X₀⁻¹ * q ^ (m - i) = (X₀ * q ^ i)⁻¹ := by
    have : q ^ (m - i) * q ^ i = 1 := by rw [← pow_add, Nat.sub_add_cancel hi'.le, hq.pow_eq_one]
    field_simp
    linear_combination this
  have hzi : X₀ * q ^ i ≠ 0 := mul_ne_zero hX (pow_ne_zero _ hq0)
  rw [e2, e1, e3]
  have h1 : 1 - (X₀ * q ^ i)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, inv_ne_one]; exact fun h ↦ hz' (by rw [h, sub_self])
  field_simp
  have h2 : X₀ * q ^ i - 1 ≠ 0 := fun h ↦ hz' (by linear_combination -h)
  field_simp
  ring

/-! ### The `Y`-derivative of `S_fwd + S_tail` at `Y = 1` -/

lemma g3_Δ2_hasDerivAt {a b : ℂ → ℂ} {a' b' t : ℂ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t ↦ g3_Δ2 m (a t) (b t))
      (-(m * a t ^ (m - 1) * a') * (1 - b t ^ m) + (1 - a t ^ m) * -(m * b t ^ (m - 1) * b')) t :=
  ((ha.pow m).const_sub 1).mul ((hb.pow m).const_sub 1)

lemma g3_ω_inv (hω : ω ^ 2 - ω + 1 = 0) : ω⁻¹ = 1 - ω := by
  have := g3_ω_ne_zero hω
  field_simp; linear_combination hω

/-- `S_fwd + S_tail` is differentiable at `Y = 1`. -/
lemma g3_Ssum_differentiableAt (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ}
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    DifferentiableAt ℂ (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) 1 := by
  set ω := X₀ ^ m with hωdef
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hωdef; rw [hωdef] at hω; norm_num at hω
  have hω0 := g3_ω_ne_zero hω
  have hωi := g3_ω_inv hω
  have hΔ1 : g3_Δ2 m X₀ X₀⁻¹ = 1 := by
    rw [g3_Δ2, inv_pow, ← hωdef, hωi]; linear_combination -hω
  have h11 := lemmaP326_b_11 hm hq hX0 one_ne_zero
  simp only [mul_one, inv_one] at h11
  have hS1 : g3_Sfwd m q X₀ 1 = g3_T2 m q X₀ X₀⁻¹ := by
    rw [h11.1 (by rw [hΔ1]; exact one_ne_zero), hΔ1, div_one, one_mul]
  -- the right-hand sides of (1.1)
  set F : ℂ → ℂ := fun Y ↦ Y⁻¹ * g3_T2 m q (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) /
      g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) +
    ((1 - g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) / X₀ - Y * g3_T2 m q (X₀ * Y) (X₀⁻¹ * Y))
  have hcont : ContinuousAt (fun Y : ℂ ↦ g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) 1 := by
    simp only [g3_Δ2]; fun_prop
  have hev : (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) =ᶠ[𝓝 1] F := by
    filter_upwards [hcont.eventually_ne (by simp only [mul_one]; rw [hΔ1]; exact one_ne_zero),
      continuousAt_id.eventually_ne one_ne_zero] with Y hY hY0
    have h := lemmaP326_b_11 hm hq hX0 (Y := Y) hY0
    simp only [F]; rw [h.1 hY, h.2]
  -- derivatives
  have hi : HasDerivAt (fun Y : ℂ ↦ Y⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)
  have ha1 := hi.const_mul X₀
  have hb1 := hi.const_mul X₀⁻¹
  have ha2 := (hasDerivAt_id (1 : ℂ)).const_mul X₀
  have hb2 := (hasDerivAt_id (1 : ℂ)).const_mul X₀⁻¹
  have hT1 := g3_T2_hasDerivAt (m := m) (q := q) ha1 hb1
  have hT2 := g3_T2_hasDerivAt (m := m) (q := q) ha2 hb2
  have hD1 := g3_Δ2_hasDerivAt (m := m) ha1 hb1
  have hD2 := g3_Δ2_hasDerivAt (m := m) ha2 hb2
  simp only [inv_one, mul_one, id, mul_neg] at hT1 hT2 hD1 hD2
  have hF := ((hi.mul hT1).div hD1
    (by simp only [inv_one, mul_one]; rw [hΔ1]; exact one_ne_zero)).add
    ((hD2.const_sub 1).div_const X₀ |>.sub ((hasDerivAt_id (1 : ℂ)).mul hT2))
  simp only [Pi.mul_apply, inv_one, mul_one, one_mul, id, hΔ1] at hF
  exact (hF.congr_of_eventuallyEq hev).differentiableAt

/-- `S_fwd(1) = T₀` and `(Y d/dY)(S_fwd + S_tail)(1) = (m − 2)T₀ − 2 D₊T_m − m/X₀`. -/
lemma g3_S_deriv (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ}
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    g3_Sfwd m q X₀ 1 = g3_T2 m q X₀ X₀⁻¹ ∧
    deriv (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) 1 =
      (m - 2) * g3_T2 m q X₀ X₀⁻¹ -
        2 * (X₀ * g3_T2x m q X₀ X₀⁻¹ + X₀⁻¹ * g3_T2y m q X₀ X₀⁻¹) - m / X₀ := by
  set ω := X₀ ^ m with hωdef
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hωdef; rw [hωdef] at hω; norm_num at hω
  have hω0 := g3_ω_ne_zero hω
  have hωi := g3_ω_inv hω
  have hΔ1 : g3_Δ2 m X₀ X₀⁻¹ = 1 := by
    rw [g3_Δ2, inv_pow, ← hωdef, hωi]; linear_combination -hω
  have h11 := lemmaP326_b_11 hm hq hX0 one_ne_zero
  simp only [mul_one, inv_one] at h11
  have hS1 : g3_Sfwd m q X₀ 1 = g3_T2 m q X₀ X₀⁻¹ := by
    rw [h11.1 (by rw [hΔ1]; exact one_ne_zero), hΔ1, div_one, one_mul]
  refine ⟨hS1, ?_⟩
  -- the right-hand sides of (1.1)
  set F : ℂ → ℂ := fun Y ↦ Y⁻¹ * g3_T2 m q (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) /
      g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) +
    ((1 - g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) / X₀ - Y * g3_T2 m q (X₀ * Y) (X₀⁻¹ * Y))
  have hcont : ContinuousAt (fun Y : ℂ ↦ g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) 1 := by
    simp only [g3_Δ2]; fun_prop
  have hev : (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) =ᶠ[𝓝 1] F := by
    filter_upwards [hcont.eventually_ne (by simp only [mul_one]; rw [hΔ1]; exact one_ne_zero),
      continuousAt_id.eventually_ne one_ne_zero] with Y hY hY0
    have h := lemmaP326_b_11 hm hq hX0 (Y := Y) hY0
    simp only [F]; rw [h.1 hY, h.2]
  -- derivatives
  have hi : HasDerivAt (fun Y : ℂ ↦ Y⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)
  have ha1 := hi.const_mul X₀
  have hb1 := hi.const_mul X₀⁻¹
  have ha2 := (hasDerivAt_id (1 : ℂ)).const_mul X₀
  have hb2 := (hasDerivAt_id (1 : ℂ)).const_mul X₀⁻¹
  have hT1 := g3_T2_hasDerivAt (m := m) (q := q) ha1 hb1
  have hT2 := g3_T2_hasDerivAt (m := m) (q := q) ha2 hb2
  have hD1 := g3_Δ2_hasDerivAt (m := m) ha1 hb1
  have hD2 := g3_Δ2_hasDerivAt (m := m) ha2 hb2
  simp only [inv_one, mul_one, id, mul_neg] at hT1 hT2 hD1 hD2
  have hF := ((hi.mul hT1).div hD1
    (by simp only [inv_one, mul_one]; rw [hΔ1]; exact one_ne_zero)).add
    ((hD2.const_sub 1).div_const X₀ |>.sub ((hasDerivAt_id (1 : ℂ)).mul hT2))
  simp only [Pi.mul_apply, inv_one, mul_one, one_mul, id, hΔ1] at hF
  rw [(hF.congr_of_eventuallyEq hev).deriv]
  have e1 : (m : ℂ) * X₀ ^ (m - 1) * X₀ = m * ω := by rw [mul_assoc, pow_sub_one_mul hm.ne']
  have e2 : (m : ℂ) * X₀⁻¹ ^ (m - 1) * X₀⁻¹ = m * (1 - ω) := by
    rw [mul_assoc, pow_sub_one_mul hm.ne', inv_pow, ← hωdef, hωi]
  have e3 : X₀⁻¹ ^ m = 1 - ω := by rw [inv_pow, ← hωdef, hωi]
  rw [e1, e2, e3, ← hωdef]
  have hω' : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0 := by rw [← hωdef]; exact hω
  field_simp
  linear_combination (2 * m * (1 - X₀ * g3_T2 m q X₀ (1 / X₀))) * hω'
/-! ### The Laurent coefficients `R, C₀` of `G_m(X₀e^u)` -/

/-- `G_m(X₀e^u) = R/u + C₀ + o(1)` with `R = H₀/m`, `C₀ = H₁/m + H₀/2`, where
`H₀ = −T₀/(2ω − 1)` and `H₁ = −D₋T_m/(2ω − 1) + mωT₀/(2ω − 1)²`. -/
lemma g3_G_laurent (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ}
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) -
        (-g3_T2 m q X₀ X₀⁻¹ / (2 * X₀ ^ m - 1)) / m / u) (𝓝[≠] 0)
      (𝓝 ((-(X₀ * g3_T2x m q X₀ X₀⁻¹ - X₀⁻¹ * g3_T2y m q X₀ X₀⁻¹) / (2 * X₀ ^ m - 1) +
          m * X₀ ^ m * g3_T2 m q X₀ X₀⁻¹ / (2 * X₀ ^ m - 1) ^ 2) / m +
        (-g3_T2 m q X₀ X₀⁻¹ / (2 * X₀ ^ m - 1)) / 2)) := by
  set ω := X₀ ^ m with hωdef
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hωdef; rw [hωdef] at hω; norm_num at hω
  have hω0 := g3_ω_ne_zero hω
  have hωi := g3_ω_inv hω
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hδ : 2 * ω - 1 ≠ 0 := fun h ↦ by
    have : (2 * ω - 1) ^ 2 = -3 := by linear_combination 4 * hω
    rw [h] at this; norm_num at this
  set N : ℂ → ℂ := fun u ↦ g3_T2 m q (X₀ * Complex.exp u) (X₀⁻¹ * Complex.exp (-u))
  set Dn : ℂ → ℂ := fun u ↦ ω * Complex.exp (m * u) - (1 - ω)
  set H : ℂ → ℂ := fun u ↦ -N u / Dn u
  have ha : HasDerivAt (fun u ↦ X₀ * Complex.exp u) X₀ 0 := by
    simpa using (Complex.hasDerivAt_exp 0).const_mul X₀
  have hb : HasDerivAt (fun u ↦ X₀⁻¹ * Complex.exp (-u)) (-X₀⁻¹) 0 := by
    simpa using ((hasDerivAt_neg (0 : ℂ)).cexp).const_mul X₀⁻¹
  have hN := g3_T2_hasDerivAt (m := m) (q := q) ha hb
  simp only [Complex.exp_zero, neg_zero, mul_one] at hN
  have hD : HasDerivAt Dn (ω * m) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).const_mul (m : ℂ)).cexp.const_mul ω).sub_const (1 - ω)
    simpa [Dn] using this
  have hD0 : Dn 0 = 2 * ω - 1 := by simp [Dn]; ring
  have hH1 := (hN.neg.div hD (by rw [hD0]; exact hδ))
  have hN0 : N 0 = g3_T2 m q X₀ X₀⁻¹ := by simp [N]
  simp only [Pi.neg_apply, Complex.exp_zero, neg_zero, mul_one, hD0] at hH1
  have hH : HasDerivAt H _ 0 := hH1
  have hH0 : H 0 = -g3_T2 m q X₀ X₀⁻¹ / (2 * ω - 1) := by simp only [H, hN0, hD0]
  -- `G = H/(1 − e^{−mu})` near `0`
  have h3 := (g3_one_sub_exp_hasDerivAt (-(3 * m : ℂ))).eventually_ne (c := 0)
    (neg_ne_zero.2 (mul_ne_zero three_ne_zero hm0))
  have hG : ∀ᶠ u in 𝓝[≠] (0 : ℂ), g3_G m q (X₀ * Complex.exp u) =
      H u / (1 - Complex.exp (-(m * u))) := by
    filter_upwards [h3] with u hu
    set x := X₀ * Complex.exp u
    have hx : x ≠ 0 := mul_ne_zero hX0 (Complex.exp_ne_zero u)
    have hxm : x ^ m = ω * Complex.exp (m * u) := by
      rw [mul_pow, Complex.exp_nat_mul]
    have hem : Complex.exp (m * u) * Complex.exp (-(m * u)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hω3 : ω ^ 3 = -1 := by linear_combination (ω + 1) * hω
    have h3x : 1 + x ^ (3 * m) ≠ 0 := by
      rw [mul_comm 3, pow_mul, hxm, mul_pow, hω3, ← Complex.exp_nat_mul]
      convert hu using 1; push_cast; ring_nf
    obtain ⟨e1, e2, -⟩ := theorem250_pt hm hq hx h3x
    rw [e1, e2, g3_FSch]
    have hxi : x⁻¹ = X₀⁻¹ * Complex.exp (-u) := by
      rw [mul_inv, Complex.exp_neg]
    have hT : g3_T m q x = N u := by
      simp only [g3_T, N, g3_T2, div_eq_mul_inv, ← hxi]; rfl
    have hden : 1 - x ^ m - x⁻¹ ^ m = -((1 - Complex.exp (-(m * u))) * Dn u) := by
      rw [inv_pow, hxm, mul_inv, hωi, ← Complex.exp_neg]
      simp only [Dn]
      linear_combination (-ω) * hem
    rw [hT, hden]
    simp only [H, div_eq_mul_inv, mul_inv, inv_neg]
    ring
  have hL := g3_laurent_tendsto hm0 hH hG
  rw [hH0] at hL
  refine hL.congr' (Eventually.of_forall fun u ↦ rfl) |>.trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

/-! ### Identity (1.2) -/

lemma g3_eq12 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ : ℂ}
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) (A : ℤ) {B : ℤ} (hB : B ≠ 0) {R C₀ : ℂ}
    (hRC : Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀)) :
    (1 / 2) * (-1 / X₀ - (7 / 3 + 2 * (g3_sB m q X₀ * B + g3_sA m q X₀ * A) / (m ^ 2 * B)) *
        g3_Sfwd m q X₀ 1 -
      1 / m * (1 * deriv (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) 1)) =
      C₀ + 3 * (1 / 2 - A / B) * R := by
  obtain ⟨hT0, htan⟩ := g3_tangent hm hq hω
  obtain ⟨hS1, hDv⟩ := g3_S_deriv hm hq hω
  obtain ⟨hR, hC⟩ := g3_laurent_unique hRC (g3_G_laurent hm hq hω)
  rw [hS1, hDv, hR, hC]
  set ω := X₀ ^ m with hωdef
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hωdef; rw [hωdef] at hω; norm_num at hω
  have hω0 := g3_ω_ne_zero hω
  have hωi := g3_ω_inv hω
  have hω1 : 1 - ω ≠ 0 := sub_ne_zero.2 (g3_ω_ne_one hω).symm
  have hω1' : ω - 1 ≠ 0 := sub_ne_zero.2 (g3_ω_ne_one hω)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  have hδ : 2 * ω - 1 ≠ 0 := fun h ↦ by
    have : (2 * ω - 1) ^ 2 = -3 := by linear_combination 4 * hω
    rw [h] at this; norm_num at this
  have hroots := g3_roots_ne hq hω
  have hz : ∀ i ∈ range m, 1 - X₀ * q ^ i ≠ 0 := fun i hi ↦ (hroots i hi).1
  have hw : ∀ i ∈ range m, 1 - X₀⁻¹ * q * q ^ i ≠ 0 := fun i hi ↦ by
    rw [mul_assoc, ← pow_succ']; exact (hroots i hi).2
  -- the sums
  have hS1z := g3_sum_inv_one_sub hm hq hz
  have hS1w := g3_sum_inv_one_sub hm hq hw
  rw [mul_pow, hq.pow_eq_one, mul_one, inv_pow, ← hωdef, hωi] at hS1w
  have hS1w' : ∑ i ∈ range m, 1 / (1 - X₀⁻¹ * q ^ (i + 1)) = m / ω := by
    rw [show ∑ i ∈ range m, 1 / (1 - X₀⁻¹ * q ^ (i + 1)) =
        ∑ i ∈ range m, 1 / (1 - X₀⁻¹ * q * q ^ i) from
      sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_succ'], hS1w]
    congr 1; ring
  set U := ∑ i ∈ range m, (i : ℂ) / (1 - X₀ * q ^ i)
  have hpair := g3_pair_sum hm hq hX0 hz
  rw [hS1z] at hpair
  have hsumi : ∑ i ∈ range m, (i : ℂ) = m * (m - 1) / 2 := by
    have h := Finset.sum_range_id_mul_two m
    have h' : ((∑ i ∈ range m, i : ℕ) : ℂ) * 2 = m * (m - 1 : ℕ) := by exact_mod_cast h
    rw [Nat.cast_sum, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h'
    linear_combination h' / 2
  have hZ : ∑ i ∈ range m, i * (X₀ * q ^ i) / (1 - X₀ * q ^ i) = U - m * (m - 1) / 2 := by
    rw [← hsumi, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have := hz i hi
    field_simp; ring
  have hsA : g3_sA m q X₀ = m / (1 - ω) - m / ω := by
    have e : g3_sA m q X₀ = ∑ i ∈ range m, 1 / (1 - X₀ * q ^ i) -
        ∑ i ∈ range m, 1 / (1 - X₀⁻¹ * q ^ (i + 1)) := by
      rw [g3_sA, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have key : ∀ z : ℂ, 1 - z ≠ 0 → z / (1 - z) = 1 / (1 - z) - 1 := fun z hz ↦ by
        field_simp; ring
      rw [key _ (hroots i hi).1, key _ (hroots i hi).2]; ring
    rw [e, hS1z, hS1w']
  have hsB : g3_sB m q X₀ = (U - m * (m - 1) / 2) + (U - m * (m / (1 - ω))) := by
    rw [g3_sB, sum_add_distrib, hZ, hpair]
  have hS : ∑ i ∈ range m, (i * (X₀ * q ^ i) / (1 - X₀ * q ^ i) +
      X₀ ^ m * ((i + 1) * (X₀⁻¹ * q ^ (i + 1)) / (1 - X₀⁻¹ * q ^ (i + 1)))) =
      (U - m * (m - 1) / 2) + ω * (U - m * (m / (1 - ω))) := by
    rw [sum_add_distrib, ← mul_sum, hZ, hpair]
  rw [hS] at htan
  have hα : (((m : ℤ) * (m - 3) / 2 : ℤ) : ℂ) = m * (m - 3) / 2 := by
    have hd : (2 : ℤ) ∣ (m : ℤ) * (m - 3) := by
      have := (Int.even_mul_succ_self ((m : ℤ) - 3)).two_dvd
      have e : (m : ℤ) * (m - 3) = ((m : ℤ) - 3) * ((m : ℤ) - 3 + 1) + 2 * ((m : ℤ) - 3) := by ring
      rw [e]; exact dvd_add this (dvd_mul_right _ _)
    rw [Int.cast_div hd (by norm_num)]; push_cast; ring
  have hβ : ((m * (m + 1) / 2 : ℕ) : ℂ) = m * (m + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self m).two_dvd (by norm_num)]; push_cast; ring
  rw [hα, hβ] at htan
  set T0 := g3_T2 m q X₀ X₀⁻¹
  set r := X₀⁻¹ * g3_T2y m q X₀ X₀⁻¹
  have htan' : (m : ℂ) * (X₀ * g3_T2x m q X₀ X₀⁻¹ + ω * r) = T0 * ((U - m * (m - 1) / 2) +
      ω * (U - m * (m / (1 - ω))) + m * (m - 3) / 2 + m * (m + 1) / 2 * ω) := by
    rw [← htan]; ring
  rw [hsA, hsB]
  set A' : ℂ := (A : ℂ)
  set B' : ℂ := (B : ℂ)
  linear_combination (norm := (field_simp; ring))
    (2 * ω / (m ^ 2 * (2 * ω - 1))) * htan' -
    (-6*A'*T0*m*ω + 3*A'*T0*m - 12*B'*T0*U*ω^3 + 18*B'*T0*U*ω^2 - 6*B'*T0*U*ω -
      6*B'*T0*m^2*ω^3 + 5*B'*T0*m^2*ω^2 - 2*B'*T0*m^2*ω - 6*B'*T0*m*ω^3 + 9*B'*T0*m*ω^2 -
      3*B'*T0*m*ω + 12*B'*m*r*ω^3 - 18*B'*m*r*ω^2 + 6*B'*m*r*ω) /
      (3 * B' * m ^ 2 * ω * (ω - 1) * (2 * ω - 1) ^ 2) * hω

lemma g3_hω_of_sigma {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {X₀ : ℂ}
    (hX : X₀ ^ m = 1 / 2 + σ * (Real.sqrt 3 / 2 * Complex.I)) :
    (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0 := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [hX]
  linear_combination ((Real.sqrt 3 : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 4) * Complex.I_sq -
    ((Real.sqrt 3 : ℂ) ^ 2 / 4) * hσ2 - (1 / 4) * hs

/-- **Identity (1.2).** Let `X₀^m = 1/2 + σ i√3/2` (`σ = ±1`), so `Δ_m(X₀, X₀^{−1}) = 1`.
The Laurent expansion `G_m(X₀e^u; q₀) = R/u + C₀ + o(1)` (`u → 0`, `u ≠ 0`) exists, and for every
such `R, C₀`, every `A ∈ ℤ` and `B ∈ ℤ_{>0}`, identity (1.2) holds, with
`Y d/dY (S_fwd + S_tail)|_{Y=1}` written as `deriv … 1`.

Scope: `G_m` is `g3_G` (`G_{k'}` of v238, equal to `−T_m(x, 1/x)/(1 − Δ_m)` off its poles by
Theorem 250); the paper's `O(u)` remainder is weakened to `o(1)` in the hypothesis, which makes the
statement stronger, and existence is proved with `o(1)`.

[formalises: v242 Lemma P326 (b, identity (1.2))] -/
theorem lemmaP326_b_12 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {X₀ : ℂ} (hX : X₀ ^ m = 1 / 2 + σ * (Real.sqrt 3 / 2 * Complex.I)) :
    g3_Δ2 m X₀ X₀⁻¹ = 1 ∧
    (∃ R C₀ : ℂ, Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀)) ∧
    ∀ (A B : ℤ), 0 < B → ∀ R C₀ : ℂ,
      Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀) →
      (1 / 2) * (-1 / X₀ - (7 / 3 + 2 * (g3_sB m q X₀ * B + g3_sA m q X₀ * A) / (m ^ 2 * B)) *
          g3_Sfwd m q X₀ 1 -
        1 / m * (1 * deriv (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) 1)) =
        C₀ + 3 * (1 / 2 - A / B) * R := by
  have hω := g3_hω_of_sigma hσ hX
  refine ⟨?_, ⟨_, _, g3_G_laurent hm hq hω⟩, fun A B hB R C₀ hRC ↦ g3_eq12 hm hq hω A hB.ne' hRC⟩
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; norm_num at hω
  have hω0 := g3_ω_ne_zero hω
  rw [g3_Δ2, inv_pow, g3_ω_inv hω]; linear_combination -hω

/-- **Lemma P326 (b)**: the identities (1.1) for every `Y ≠ 0` (the first one where
`Δ_m(X₀Y, X₀^{−1}Y) ≠ 0`), `Δ_m(X₀, X₀^{−1}) = 1`, and (1.2).

Scope: as in `lemmaP326_b_11` and `lemmaP326_b_12`.

[formalises: v242 Lemma P326 (b)] -/
theorem lemmaP326_b (hm : 0 < m) (hq : IsPrimitiveRoot q m) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {X₀ : ℂ} (hX : X₀ ^ m = 1 / 2 + σ * (Real.sqrt 3 / 2 * Complex.I)) :
    (∀ Y : ℂ, Y ≠ 0 →
      (g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y) ≠ 0 →
        g3_Sfwd m q X₀ Y = Y⁻¹ * g3_T2 m q (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) /
          g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹)) ∧
      g3_Stail m q X₀ Y = (1 - g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) / X₀ -
        Y * g3_T2 m q (X₀ * Y) (X₀⁻¹ * Y)) ∧
    g3_Δ2 m X₀ X₀⁻¹ = 1 ∧
    (∃ R C₀ : ℂ, Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀)) ∧
    ∀ (A B : ℤ), 0 < B → ∀ R C₀ : ℂ,
      Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀) →
      (1 / 2) * (-1 / X₀ - (7 / 3 + 2 * (g3_sB m q X₀ * B + g3_sA m q X₀ * A) / (m ^ 2 * B)) *
          g3_Sfwd m q X₀ 1 -
        1 / m * (1 * deriv (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) 1)) =
        C₀ + 3 * (1 / 2 - A / B) * R := by
  have hω := g3_hω_of_sigma hσ hX
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; norm_num at hω
  exact ⟨fun Y hY ↦ lemmaP326_b_11 hm hq hX0 hY, lemmaP326_b_12 hm hq hσ hX⟩

/-- **Lemma P326**: (a) and (b).

Scope: as in `lemmaP326_a` and `lemmaP326_b`.

[formalises: v242 Lemma P326] -/
theorem lemmaP326 (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    (∀ x₁ x₂ : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1 →
      g3_T2 m q x₁ x₂ ^ m * g3_P2 m q x₁ x₂ =
        (-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) *
          (∏ i ∈ Ico 1 m, (1 - q ^ i) ^ i) * x₁ ^ ((m : ℤ) * (m - 3) / 2) *
            x₂ ^ (m * (m + 1) / 2)) ∧
    ‖(-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) *
        ∏ i ∈ Ico 1 m, (1 - q ^ i) ^ i‖ = (m : ℝ) ^ ((m : ℝ) / 2) ∧
    ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ X₀ : ℂ, X₀ ^ m = 1 / 2 + σ * (Real.sqrt 3 / 2 * Complex.I) →
    (∀ Y : ℂ, Y ≠ 0 →
      (g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y) ≠ 0 →
        g3_Sfwd m q X₀ Y = Y⁻¹ * g3_T2 m q (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) /
          g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹)) ∧
      g3_Stail m q X₀ Y = (1 - g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) / X₀ -
        Y * g3_T2 m q (X₀ * Y) (X₀⁻¹ * Y)) ∧
    g3_Δ2 m X₀ X₀⁻¹ = 1 ∧
    (∃ R C₀ : ℂ, Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀)) ∧
    ∀ (A B : ℤ), 0 < B → ∀ R C₀ : ℂ,
      Tendsto (fun u ↦ g3_G m q (X₀ * Complex.exp u) - R / u) (𝓝[≠] 0) (𝓝 C₀) →
      (1 / 2) * (-1 / X₀ - (7 / 3 + 2 * (g3_sB m q X₀ * B + g3_sA m q X₀ * A) / (m ^ 2 * B)) *
          g3_Sfwd m q X₀ 1 -
        1 / m * (1 * deriv (fun Y ↦ g3_Sfwd m q X₀ Y + g3_Stail m q X₀ Y) 1)) =
        C₀ + 3 * (1 / 2 - A / B) * R := by
  have hC : ∀ x₁ x₂ : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1 → _ :=
    fun x₁ x₂ h₁ h₂ hc ↦ (lemmaP326_a hm hq h₁ h₂ hc).1
  refine ⟨hC, ?_, fun σ hσ X₀ hX ↦ lemmaP326_b hm hq hσ hX⟩
  rw [← g3_Cm_eq]; exact g3_Cm_norm hm hq

end

end MockTheta.G3
