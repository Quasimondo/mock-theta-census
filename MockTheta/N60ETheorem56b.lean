module

public import MockTheta.N60ETheorem56a
public import QSeries.Analytic.WronskianZero
import Mathlib.Tactic

/-!
# v68 Theorem 56 (iii): the vector law of `Ξ` has no freedom

`n60e_theorem56_iii_gen`: let `v₁` have the shape `q^{71/120}·ps(q)`, `v₂` the shape
`q^{−1/120}·ps(q)`, and `v(τ) = (−iτ)^{−1/2}·M·v(−1/τ)` with a constant matrix
`M = [a, b; c, d]`, `b ≠ 0`, `c ≠ 0`. Then `v = 0`.

Proof (Proposition W of v68 for `d = 2`, `k = ½`): the Wronskian `W = v₁v₂′ − v₂v₁′` satisfies
`W(τ) = (−iτ)^{−1}·det M·τ^{−2}·W(−1/τ)`, hence `W(−1/τ) = −i·det M·τ³·W(τ)`, and it has the
shape `q^{7/12}·ps(q)`. Since `3 < 12·7/12`, `W = 0`
(`QSeries.Modular.eq_zero_of_projInv_levelOne`). So `v₁ = k·v₂` where `v₂ ≢ 0`
(`QSeries.Analytic.eq_const_mul_of_wronskian_eq_zero`); the `T`-multipliers `e^{2πi·71/120}` and
`e^{−2πi/120}` differ, so `v₁ = 0`, and the law gives `v₂ = 0`.
-/

@[expose] public section

open Complex Set Filter Metric Asymptotics QSeries.Modular
open scoped Real Manifold Topology MatrixGroups ModularForm

noncomputable section

namespace MockTheta.N60

lemma n60e_upper_open : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

lemma n60e_neg_inv_neg_inv {z : ℂ} (hz : z ≠ 0) : -1 / (-1 / z) = z := by field_simp

lemma n60e_hasDerivAt_neg_inv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -1 / w) ((z ^ 2)⁻¹) z := by
  have := (hasDerivAt_inv hz).neg
  convert this using 1
  · funext w; simp [neg_div]
  · ring

lemma n60e_differentiableAt_c {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (-I * w) ^ (-(1 / 2) : ℂ)) z := by
  refine DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) ?_
  refine Or.inl ?_
  simpa using hz

/-- The Wronskian law: `W(z) = ((−iz)^{−1/2})²·det M·z^{−2}·W(−1/z)`. -/
lemma n60e_wronskian_law {v₁ v₂ : ℂ → ℂ} (hd₁ : DifferentiableOn ℂ v₁ {z : ℂ | 0 < z.im})
    (hd₂ : DifferentiableOn ℂ v₂ {z : ℂ | 0 < z.im}) {a b c d : ℂ}
    (hlaw₁ : ∀ τ : ℂ, 0 < τ.im →
      v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * (a * v₁ (-1 / τ) + b * v₂ (-1 / τ)))
    (hlaw₂ : ∀ τ : ℂ, 0 < τ.im →
      v₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * (c * v₁ (-1 / τ) + d * v₂ (-1 / τ)))
    {z : ℂ} (hz : 0 < z.im) :
    v₁ z * deriv v₂ z - v₂ z * deriv v₁ z = ((-I * z) ^ (-(1 / 2) : ℂ)) ^ 2 * (a * d - b * c) *
      (z ^ 2)⁻¹ * (v₁ (-1 / z) * deriv v₂ (-1 / z) - v₂ (-1 / z) * deriv v₁ (-1 / z)) := by
  have hz0 : z ≠ 0 := n60e_ne_zero hz
  have hw := n60e_neg_inv_im hz
  set C : ℂ → ℂ := fun w ↦ (-I * w) ^ (-(1 / 2) : ℂ) with hC
  have hCd : HasDerivAt C (deriv C z) z := (n60e_differentiableAt_c hz).hasDerivAt
  have hφ := n60e_hasDerivAt_neg_inv hz0
  have hu₁ : HasDerivAt (fun w ↦ v₁ (-1 / w)) (deriv v₁ (-1 / z) * (z ^ 2)⁻¹) z :=
    (hd₁.differentiableAt (n60e_upper_open.mem_nhds hw)).hasDerivAt.comp z hφ
  have hu₂ : HasDerivAt (fun w ↦ v₂ (-1 / w)) (deriv v₂ (-1 / z) * (z ^ 2)⁻¹) z :=
    (hd₂.differentiableAt (n60e_upper_open.mem_nhds hw)).hasDerivAt.comp z hφ
  have hA : HasDerivAt (fun w ↦ C w * (a * v₁ (-1 / w) + b * v₂ (-1 / w)))
      (deriv C z * (a * v₁ (-1 / z) + b * v₂ (-1 / z)) + C z * (a * (deriv v₁ (-1 / z) *
        (z ^ 2)⁻¹) + b * (deriv v₂ (-1 / z) * (z ^ 2)⁻¹))) z :=
    hCd.mul ((hu₁.const_mul a).add (hu₂.const_mul b))
  have hB : HasDerivAt (fun w ↦ C w * (c * v₁ (-1 / w) + d * v₂ (-1 / w)))
      (deriv C z * (c * v₁ (-1 / z) + d * v₂ (-1 / z)) + C z * (c * (deriv v₁ (-1 / z) *
        (z ^ 2)⁻¹) + d * (deriv v₂ (-1 / z) * (z ^ 2)⁻¹))) z :=
    hCd.mul ((hu₁.const_mul c).add (hu₂.const_mul d))
  have ev₁ : v₁ =ᶠ[𝓝 z] fun w ↦ C w * (a * v₁ (-1 / w) + b * v₂ (-1 / w)) := by
    filter_upwards [n60e_upper_open.mem_nhds hz] with w hw' using hlaw₁ w hw'
  have ev₂ : v₂ =ᶠ[𝓝 z] fun w ↦ C w * (c * v₁ (-1 / w) + d * v₂ (-1 / w)) := by
    filter_upwards [n60e_upper_open.mem_nhds hz] with w hw' using hlaw₂ w hw'
  rw [ev₁.deriv_eq, ev₂.deriv_eq, hA.deriv, hB.deriv, hlaw₁ z hz, hlaw₂ z hz]
  ring

/-- `e^{2πi·71/120} ≠ e^{−2πi/120}`. -/
lemma n60e_phase_ne :
    cexp (2 * π * I * ((71 / 120 : ℝ) : ℂ) * 1) ≠ cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ) * 1) := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : (2 * π * I) * ((3 / 5 : ℂ) - n) = 0 := by push_cast at hn; linear_combination hn
  have h3 : (3 / 5 : ℂ) = n := by
    have := (mul_eq_zero.1 h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : (n : ℝ) = 3 / 5 := by
    have := congrArg Complex.re h3; simp at this; linarith
  have h5 : (0 : ℝ) < n := by rw [h4]; norm_num
  have h6 : (n : ℝ) < 1 := by rw [h4]; norm_num
  have h7 : 0 < n := by exact_mod_cast h5
  have h8 : n < 1 := by exact_mod_cast h6
  omega

/-- **Theorem 56 (iii)**, homogeneous form, for any matrix `[a, b; c, d]` with `b, c ≠ 0`. -/
theorem n60e_theorem56_iii_gen {v₁ v₂ : ℂ → ℂ} (h₁ : n60e_Shape (71 / 120) 1 v₁)
    (h₂ : n60e_Shape (-1 / 120) 1 v₂) {a b c d : ℂ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hlaw₁ : ∀ τ : ℂ, 0 < τ.im →
      v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * (a * v₁ (-1 / τ) + b * v₂ (-1 / τ)))
    (hlaw₂ : ∀ τ : ℂ, 0 < τ.im →
      v₂ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * (c * v₁ (-1 / τ) + d * v₂ (-1 / τ))) :
    (∀ τ : ℂ, 0 < τ.im → v₁ τ = 0) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = 0) := by
  have hd₁ := h₁.differentiableOn one_pos
  have hd₂ := h₂.differentiableOn one_pos
  set W : ℂ → ℂ := fun z ↦ v₁ z * deriv v₂ z - v₂ z * deriv v₁ z with hWdef
  have hWs : n60e_Shape (7 / 12) 1 W := by
    refine n60e_Shape.sub ((h₁.mul (h₂.deriv one_pos)).congr_l (by norm_num))
      ((h₂.mul (h₁.deriv one_pos)).congr_l (by norm_num))
  have hWlaw : ∀ z : ℂ, 0 < z.im →
      W z = ((-I * z) ^ (-(1 / 2) : ℂ)) ^ 2 * (a * d - b * c) * (z ^ 2)⁻¹ * W (-1 / z) :=
    fun z hz ↦ n60e_wronskian_law hd₁ hd₂ hlaw₁ hlaw₂ hz
  set Wh : UpperHalfPlane → ℂ := fun τ ↦ W τ with hWh
  have hT : ∃ e : ℂ, Wh ∣[((3 : ℕ) : ℤ)] ModularGroup.T = e • Wh := by
    refine ⟨cexp (2 * π * I * ((7 / 12 : ℝ) : ℂ) * ((1 : ℕ) : ℂ)), funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply, n60e_denom_T, one_zpow, mul_one]
    simp only [hWh, Pi.smul_apply, smul_eq_mul]
    rw [n60e_coe_T_smul]
    have := hWs.add_period one_pos τ.im_pos
    rw [Nat.cast_one] at this
    rw [this, Nat.cast_one]
  have hS : ∃ e : ℂ, Wh ∣[((3 : ℕ) : ℤ)] ModularGroup.S = e • Wh := by
    refine ⟨-I * (a * d - b * c), funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
    simp only [hWh, Pi.smul_apply, smul_eq_mul]
    rw [n60e_coe_S_smul]
    set t : ℂ := (τ : ℂ)
    have ht : 0 < t.im := τ.im_pos
    have ht0 : t ≠ 0 := n60e_ne_zero ht
    rw [hWlaw _ (n60e_neg_inv_im ht), n60e_neg_inv_neg_inv ht0, n60e_cpow_neg_half_sq,
      zpow_neg, zpow_natCast]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hhol : MDiff Wh := n60e_mdiff_of (hWs.differentiableOn one_pos)
  have hdec : Wh =O[UpperHalfPlane.atImInfty] fun τ ↦
      Real.exp (-(2 * π * τ.im * (7 / 12))) := by
    obtain ⟨M, -, hM⟩ := hWs.bound one_pos
    refine IsBigO.of_bound M ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ hτ
    have hτ1 : 1 ≤ (τ : ℂ).im := hτ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := hM τ hτ1
    convert this using 3
    simp only [UpperHalfPlane.coe_im]; ring
  have hW0 := eq_zero_of_projInv_levelOne hhol hS hT hdec (by norm_num)
  have hW : ∀ z ∈ {z : ℂ | 0 < z.im}, v₁ z * deriv v₂ z - v₂ z * deriv v₁ z = 0 := by
    intro z hz
    have := congrFun hW0 ⟨z, hz⟩
    simpa [hWh, hWdef] using this
  -- the law turns the vanishing of one component into the vanishing of the other
  have hC0 : ∀ z : ℂ, 0 < z.im → (-I * z) ^ (-(1 / 2) : ℂ) ≠ 0 := fun z hz h ↦
    n60e_negI_mul_ne_zero hz ((cpow_eq_zero_iff _ _).1 h).1
  have hfrom₁ : (∀ z : ℂ, 0 < z.im → v₁ z = 0) → ∀ z : ℂ, 0 < z.im → v₂ z = 0 := by
    intro h z hz
    have hz' := n60e_neg_inv_im hz
    have := hlaw₁ (-1 / z) hz'
    rw [n60e_neg_inv_neg_inv (n60e_ne_zero hz), h _ hz', h _ hz, mul_zero, zero_add] at this
    have := (mul_eq_zero.1 this.symm).resolve_left (hC0 _ hz')
    exact (mul_eq_zero.1 this).resolve_left hb
  have hfrom₂ : (∀ z : ℂ, 0 < z.im → v₂ z = 0) → ∀ z : ℂ, 0 < z.im → v₁ z = 0 := by
    intro h z hz
    have hz' := n60e_neg_inv_im hz
    have := hlaw₂ (-1 / z) hz'
    rw [n60e_neg_inv_neg_inv (n60e_ne_zero hz), h _ hz', h _ hz, mul_zero, add_zero] at this
    have := (mul_eq_zero.1 this.symm).resolve_left (hC0 _ hz')
    exact (mul_eq_zero.1 this).resolve_left hc
  by_cases h0 : ∀ z : ℂ, 0 < z.im → v₂ z = 0
  · exact ⟨hfrom₂ h0, h0⟩
  push Not at h0
  obtain ⟨z₀, hz₀, hv₀⟩ := h0
  have hk := QSeries.Analytic.eq_const_mul_of_wronskian_eq_zero n60e_upper_open
    (convex_halfSpace_im_gt 0).isPreconnected hd₁ hd₂ hW hz₀ hv₀
  set k := v₁ z₀ / v₂ z₀
  have hp₁ : ∀ z : ℂ, 0 < z.im → v₁ (z + 1) = cexp (2 * π * I * ((71 / 120 : ℝ) : ℂ) * 1) * v₁ z :=
    fun z hz ↦ by have := h₁.add_period one_pos hz; rwa [Nat.cast_one] at this
  have hp₂ : ∀ z : ℂ, 0 < z.im → v₂ (z + 1) = cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ) * 1) * v₂ z :=
    fun z hz ↦ by have := h₂.add_period one_pos hz; rwa [Nat.cast_one] at this
  have h1 : ∀ z : ℂ, 0 < z.im → v₁ z = 0 := by
    intro z hz
    have hz1 : 0 < (z + 1).im := by simpa using hz
    have e := hp₁ z hz
    rw [hk _ hz1, hk _ hz, hp₂ z hz] at e
    have e2 : (cexp (2 * π * I * ((71 / 120 : ℝ) : ℂ) * 1) -
        cexp (2 * π * I * ((-1 / 120 : ℝ) : ℂ) * 1)) * (k * v₂ z) = 0 := by
      linear_combination -e
    rw [hk _ hz]
    exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 n60e_phase_ne)
  exact ⟨h1, hfrom₁ h1⟩

end MockTheta.N60
