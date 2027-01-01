module

public import MockTheta.N60EShape
import Mathlib.Tactic

/-!
# v68 Theorem 56 (i) and (ii): laws without freedom on `SL(2, ℤ)` and `Γ₀(2)`

* `n60e_theorem56_i`: a function `y` of the shape `q^{−1/8}·ps(q)` with
  `y(τ) = −(−iτ)^{−1/2}·y(−1/τ)` vanishes. Proof: `h = y·η³` is a level-one modular form of
  weight `2` (`y(τ + 1) = e^{−πi/4}y(τ)`, `η(τ + 1)³ = e^{πi/4}η(τ)³`,
  `h(−1/τ) = −((−iτ)^{1/2})⁴·h(τ) = τ²·h(τ)`, bounded at `i∞`), and there are none but `0`
  (`ModularForm.levelOne_weight_two_rank_zero`); `η` has no zeros. The text uses the valence
  formula with the order `−1/8 + n` at `∞` instead.
* `n60e_theorem56_ii`: `v₁` of the shape `q^{−1/24}·ps(q)`, `v₂` of the shape `q^{1/3}·ps(q^{1/2})`
  and `v₁(τ) = (−iτ)^{−1/2}·v₂(−1/τ)` force `v₁ = v₂ = 0`. Proof (instead of the valence formula
  on `Γ₀(2)`): `Q = (v₁(τ)·v₂(τ)·v₂(τ + 1))²` transforms under `S` and `T` with constant
  multipliers in weight `3` (the three factors are permuted, as the cosets of `Γ₀(2)`), and
  `Q = O(e^{−2π·(5/4)·Im τ})` since `2·(−1/24 + 1/3 + 1/3) = 5/4 > 3/12`; so `Q = 0`
  (`QSeries.Modular.eq_zero_of_projInv_levelOne`), and one factor vanishes identically.
-/

@[expose] public section

open Complex Set Filter Metric Asymptotics QSeries.Modular
open scoped Real Manifold Topology MatrixGroups ModularForm

noncomputable section

namespace MockTheta.N60

/-- `((−iτ)^{1/2})² = −iτ`. -/
lemma n60e_cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [← cpow_nat_mul]; norm_num

lemma n60e_cpow_neg_half_sq (x : ℂ) : (x ^ (-(1 / 2) : ℂ)) ^ 2 = x⁻¹ := by
  rw [← cpow_nat_mul]; norm_num; exact cpow_neg_one x

lemma n60e_cpow_half_mul_neg (x : ℂ) (hx : x ≠ 0) :
    x ^ (1 / 2 : ℂ) * x ^ (-(1 / 2) : ℂ) = 1 := by
  rw [← cpow_add _ _ hx]; norm_num

lemma n60e_negI_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 := by
  refine mul_ne_zero (neg_ne_zero.2 I_ne_zero) fun h ↦ ?_
  rw [h, zero_im] at hτ; exact lt_irrefl _ hτ

lemma n60e_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := fun h ↦ by
  rw [h, zero_im] at hτ; exact lt_irrefl _ hτ

lemma n60e_neg_inv_im {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : 0 < Complex.normSq τ := Complex.normSq_pos.2 (n60e_ne_zero hτ)
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [div_im]; simp; ring
  rw [this]; positivity

lemma n60e_coe_S_smul (τ : UpperHalfPlane) :
    ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, inv_neg]

lemma n60e_coe_T_smul (τ : UpperHalfPlane) :
    ((ModularGroup.T • τ : UpperHalfPlane) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring

lemma n60e_denom_T (τ : UpperHalfPlane) : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
  simp [UpperHalfPlane.denom, ModularGroup.T]

/-! ### (i) -/

/-- **Theorem 56 (i)**, homogeneous form: `y` of the shape `q^{−1/8}·ps(q)` with
`y(τ) = −(−iτ)^{−1/2}·y(−1/τ)` vanishes on `Im τ > 0`. -/
theorem n60e_theorem56_i {y : ℂ → ℂ} (hy : n60e_Shape (-1 / 8) 1 y)
    (hlaw : ∀ τ : ℂ, 0 < τ.im → y τ = -((-I * τ) ^ (-(1 / 2) : ℂ)) * y (-1 / τ)) :
    ∀ τ : ℂ, 0 < τ.im → y τ = 0 := by
  set h : UpperHalfPlane → ℂ := fun τ ↦ y τ * ModularForm.eta τ ^ 3 with hh
  -- the law in the other direction
  have hlaw' : ∀ τ : ℂ, 0 < τ.im → y (-1 / τ) = -((-I * τ) ^ (1 / 2 : ℂ)) * y τ := by
    intro τ hτ
    rw [hlaw τ hτ]
    linear_combination (-(y (-1 / τ))) * n60e_cpow_half_mul_neg _ (n60e_negI_mul_ne_zero hτ)
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    funext τ
    rw [ModularForm.SL_slash_apply, n60e_denom_T, one_zpow, mul_one]
    simp only [hh]
    rw [n60e_coe_T_smul]
    have h1 := hy.add_period one_pos τ.im_pos
    rw [Nat.cast_one] at h1
    rw [h1, eta_add_one τ.im_pos, mul_pow, ← Complex.exp_nat_mul]
    have e : cexp (2 * π * I * ((-1 / 8 : ℝ) : ℂ) * 1) *
        cexp (((3 : ℕ) : ℂ) * (π * I / 12)) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    linear_combination (y τ * ModularForm.eta τ ^ 3) * e
  have hS : h ∣[(2 : ℤ)] ModularGroup.S = h := by
    funext τ
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
    simp only [hh]
    rw [n60e_coe_S_smul, hlaw' _ τ.im_pos, eta_neg_inv τ.im_pos]
    have hτ0 : (τ : ℂ) ≠ 0 := n60e_ne_zero τ.im_pos
    have h4 : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, n60e_cpow_half_sq]; ring_nf; rw [I_sq]; ring
    have h4' : ((-(I * τ)) ^ (1 / 2 : ℂ)) ^ 4 = -(τ : ℂ) ^ 2 := by rw [← neg_mul]; exact h4
    rw [zpow_neg, zpow_two]
    field_simp
    linear_combination (-(y τ) * ModularForm.eta τ ^ 3) * h4'
  have hhol : MDiff h := by
    refine n60e_mdiff_of (f := fun z ↦ y z * ModularForm.eta z ^ 3) ?_
    refine (hy.differentiableOn one_pos).mul (DifferentiableOn.pow ?_ 3)
    intro z hz
    exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty h := by
    obtain ⟨M, hM0, hM⟩ := hy.bound one_pos
    refine UpperHalfPlane.isBoundedAtImInfty_iff.2 ⟨M * Real.exp 2 ^ 3, 1, fun τ hτ ↦ ?_⟩
    simp only [hh]
    have h1 := hM τ hτ
    have h2 := norm_eta_le (w := (τ : ℂ)) hτ
    rw [norm_mul, norm_pow]
    calc ‖y τ‖ * ‖ModularForm.eta τ‖ ^ 3
        ≤ (M * Real.exp (-(2 * π * (-1 / 8 : ℝ) * (τ : ℂ).im))) *
          (Real.exp 2 * Real.exp (-(π * (τ : ℂ).im / 12))) ^ 3 := by gcongr
      _ = M * Real.exp 2 ^ 3 := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul (-(π * (τ : ℂ).im / 12))]
          rw [show M * Real.exp (-(2 * π * (-1 / 8 : ℝ) * (τ : ℂ).im)) *
            (Real.exp (((3 : ℕ) : ℝ) * 2) * Real.exp (((3 : ℕ) : ℝ) * -(π * (τ : ℂ).im / 12))) =
            M * Real.exp (((3 : ℕ) : ℝ) * 2) * (Real.exp (-(2 * π * (-1 / 8 : ℝ) * (τ : ℂ).im)) *
              Real.exp (((3 : ℕ) : ℝ) * -(π * (τ : ℂ).im / 12))) by ring, ← Real.exp_add]
          rw [show -(2 * π * (-1 / 8 : ℝ) * (τ : ℂ).im) + ((3 : ℕ) : ℝ) *
            -(π * (τ : ℂ).im / 12) = 0 by push_cast; ring, Real.exp_zero, mul_one]
  let F := levelOneOf h 2 (SlashInvariantForm.slash_action_generators_SL2Z hS hT) hhol hbdd
  have hF : F = 0 := rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero F
  intro τ hτ
  have := congrArg (fun G : ModularForm 𝒮ℒ 2 ↦ (G : UpperHalfPlane → ℂ) ⟨τ, hτ⟩) hF
  change y τ * ModularForm.eta τ ^ 3 = 0 at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (ModularForm.eta_ne_zero hτ))

/-! ### (ii) -/

/-- **Theorem 56 (ii)**, homogeneous form. -/
theorem n60e_theorem56_ii {v₁ v₂ : ℂ → ℂ} (h₁ : n60e_Shape (-1 / 24) 1 v₁)
    (h₂ : n60e_Shape (1 / 3) 2 v₂)
    (hlaw : ∀ τ : ℂ, 0 < τ.im → v₁ τ = (-I * τ) ^ (-(1 / 2) : ℂ) * v₂ (-1 / τ)) :
    (∀ τ : ℂ, 0 < τ.im → v₁ τ = 0) ∧ (∀ τ : ℂ, 0 < τ.im → v₂ τ = 0) := by
  -- the squared law
  have hsq : ∀ z : ℂ, 0 < z.im → v₂ (-1 / z) ^ 2 = (-I * z) * v₁ z ^ 2 := by
    intro z hz
    rw [hlaw z hz, mul_pow, n60e_cpow_neg_half_sq, ← mul_assoc,
      mul_inv_cancel₀ (n60e_negI_mul_ne_zero hz), one_mul]
  set e₁ := cexp (2 * π * I * ((-1 / 24 : ℝ) : ℂ) * 1) with he₁
  set e₂ := cexp (2 * π * I * ((1 / 3 : ℝ) : ℂ) * 2) with he₂
  have he₁0 : e₁ ≠ 0 := Complex.exp_ne_zero _
  have he₂0 : e₂ ≠ 0 := Complex.exp_ne_zero _
  have hp₁ : ∀ z : ℂ, 0 < z.im → v₁ (z + 1) = e₁ * v₁ z := fun z hz ↦ by
    have := h₁.add_period one_pos hz; rwa [Nat.cast_one] at this
  have hp₂ : ∀ z : ℂ, 0 < z.im → v₂ (z + 2) = e₂ * v₂ z := fun z hz ↦ by
    have := h₂.add_period two_pos hz; rwa [Nat.cast_ofNat] at this
  set P : ℂ → ℂ := fun z ↦ v₁ z * v₂ z * v₂ (z + 1) with hP
  set Q : UpperHalfPlane → ℂ := fun τ ↦ P τ ^ 2 with hQ
  have hd₁ := h₁.differentiableOn one_pos
  have hd₂ := h₂.differentiableOn two_pos
  have hd₂' : DifferentiableOn ℂ (fun z ↦ v₂ (z + 1)) {z : ℂ | 0 < z.im} :=
    hd₂.comp (by fun_prop) fun z hz ↦ by simpa using hz
  have hT : ∃ c : ℂ, Q ∣[((3 : ℕ) : ℤ)] ModularGroup.T = c • Q := by
    refine ⟨e₁ ^ 2 * e₂ ^ 2, funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply, n60e_denom_T, one_zpow, mul_one]
    simp only [hQ, hP, Pi.smul_apply, smul_eq_mul]
    rw [n60e_coe_T_smul, show (τ : ℂ) + 1 + 1 = τ + 2 by ring, hp₁ _ τ.im_pos, hp₂ _ τ.im_pos]
    ring
  have hS : ∃ c : ℂ, Q ∣[((3 : ℕ) : ℤ)] ModularGroup.S = c • Q := by
    refine ⟨-(e₁ ^ 2 * e₂ ^ 2)⁻¹, funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
    simp only [hQ, hP, Pi.smul_apply, smul_eq_mul]
    rw [n60e_coe_S_smul]
    set t : ℂ := (τ : ℂ) with ht
    have hτ : 0 < t.im := τ.im_pos
    have ht0 : t ≠ 0 := n60e_ne_zero hτ
    have h1t : (1 : ℂ) - t ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    -- (a) `v₁(−1/t)² = −it·v₂(t)²`
    have ha : v₁ (-1 / t) ^ 2 = (-I * t) * v₂ t ^ 2 := by
      have := hsq (-1 / t) (n60e_neg_inv_im hτ)
      rw [show -1 / (-1 / t) = t by field_simp] at this
      have hz : -I * (-1 / t) ≠ 0 := n60e_negI_mul_ne_zero (n60e_neg_inv_im hτ)
      have e : (-I * t) * (-I * (-1 / t)) = 1 := by field_simp; rw [I_sq]; ring
      rw [this, ← mul_assoc, e, one_mul]
    -- (b) `v₂(−1/t)² = −it·v₁(t)²`
    have hb := hsq t hτ
    -- (c) `v₂(1 − 1/t)²`
    set w : ℂ := t / (1 - t) with hw
    have hwim : 0 < w.im := by
      have hn : 0 < Complex.normSq (1 - t) := Complex.normSq_pos.2 h1t
      have : (t / (1 - t)).im = t.im / Complex.normSq (1 - t) := by
        rw [div_im, sub_re, one_re, sub_im, one_im]; field_simp; ring
      rw [hw, this]; positivity
    set u : ℂ := w + 1 with hu
    have huim : 0 < u.im := by simpa [hu] using hwim
    have hu' : -1 / u = t - 1 := by rw [hu, hw]; field_simp; ring
    have hc1 : v₂ (-1 / w) ^ 2 = (-I * w) * v₁ w ^ 2 := hsq w hwim
    have hc2 : v₂ (-1 / u) ^ 2 = (-I * u) * v₁ u ^ 2 := hsq u huim
    have hc3 : v₁ u = e₁ * v₁ w := hp₁ w hwim
    have htm : 0 < (t - 1).im := by simpa using hτ
    have hc4 : v₂ (t + 1) = e₂ * v₂ (t - 1) := by
      rw [show t + 1 = t - 1 + 2 by ring]; exact hp₂ _ htm
    rw [hu'] at hc2
    have hwt : -1 / w = -1 / t + 1 := by rw [hw]; field_simp; ring
    rw [hwt] at hc1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ha, hb, hc1]
    -- now eliminate `v₁ w` via `hc2`, `hc3`, `hc4`
    have hu0 : -I * u ≠ 0 := n60e_negI_mul_ne_zero huim
    have hvw : v₁ w ^ 2 = (e₁ ^ 2)⁻¹ * (-I * u)⁻¹ * (e₂ ^ 2)⁻¹ * v₂ (t + 1) ^ 2 := by
      rw [hc4, mul_pow, hc2, hc3]
      field_simp
      rw [mul_div_assoc, div_self (n60e_ne_zero huim), mul_one]
    have hwu : (-I * w) * (-I * u)⁻¹ = t := by
      rw [hu, hw]; field_simp; ring
    have key : -I * w * ((e₁ ^ 2)⁻¹ * (-I * u)⁻¹ * (e₂ ^ 2)⁻¹ * v₂ (t + 1) ^ 2) =
        t * (e₁ ^ 2)⁻¹ * (e₂ ^ 2)⁻¹ * v₂ (t + 1) ^ 2 := by rw [← hwu]; ring
    rw [hvw, key, zpow_neg, zpow_natCast]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hhol : MDiff Q := by
    refine n60e_mdiff_of (f := fun z ↦ P z ^ 2) ?_
    exact ((hd₁.mul hd₂).mul hd₂').pow 2
  have hdec : Q =O[UpperHalfPlane.atImInfty] fun τ ↦
      Real.exp (-(2 * π * τ.im * (5 / 4))) := by
    obtain ⟨M₁, hM₁0, hM₁⟩ := h₁.bound one_pos
    obtain ⟨M₂, hM₂0, hM₂⟩ := h₂.bound two_pos
    refine IsBigO.of_bound ((M₁ * M₂ * M₂) ^ 2) ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ hτ
    have hτ1 : 1 ≤ (τ : ℂ).im := hτ
    simp only [hQ, hP, norm_pow, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have a1 := hM₁ τ hτ1
    have a2 := hM₂ τ hτ1
    have a3 := hM₂ ((τ : ℂ) + 1) (by simpa using hτ1)
    simp only [add_im, one_im, add_zero] at a3
    have hprod : ‖v₁ τ‖ * ‖v₂ τ‖ * ‖v₂ ((τ : ℂ) + 1)‖ ≤
        M₁ * M₂ * M₂ * Real.exp (-(2 * π * (τ : ℂ).im * (5 / 8))) := by
      calc ‖v₁ τ‖ * ‖v₂ τ‖ * ‖v₂ ((τ : ℂ) + 1)‖
          ≤ (M₁ * Real.exp (-(2 * π * (-1 / 24 : ℝ) * (τ : ℂ).im))) *
            (M₂ * Real.exp (-(2 * π * (1 / 3 : ℝ) * (τ : ℂ).im))) *
            (M₂ * Real.exp (-(2 * π * (1 / 3 : ℝ) * (τ : ℂ).im))) := by gcongr
        _ = _ := by
          rw [show (M₁ * Real.exp (-(2 * π * (-1 / 24 : ℝ) * (τ : ℂ).im))) *
            (M₂ * Real.exp (-(2 * π * (1 / 3 : ℝ) * (τ : ℂ).im))) *
            (M₂ * Real.exp (-(2 * π * (1 / 3 : ℝ) * (τ : ℂ).im))) = M₁ * M₂ * M₂ *
            (Real.exp (-(2 * π * (-1 / 24 : ℝ) * (τ : ℂ).im)) *
            Real.exp (-(2 * π * (1 / 3 : ℝ) * (τ : ℂ).im)) *
            Real.exp (-(2 * π * (1 / 3 : ℝ) * (τ : ℂ).im))) by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
    have hpos : 0 ≤ ‖v₁ τ‖ * ‖v₂ τ‖ * ‖v₂ ((τ : ℂ) + 1)‖ := by positivity
    calc (‖v₁ τ‖ * ‖v₂ τ‖ * ‖v₂ ((τ : ℂ) + 1)‖) ^ 2
        ≤ (M₁ * M₂ * M₂ * Real.exp (-(2 * π * (τ : ℂ).im * (5 / 8)))) ^ 2 :=
          pow_le_pow_left₀ hpos hprod 2
      _ = (M₁ * M₂ * M₂) ^ 2 * Real.exp (-(2 * π * (τ : ℂ).im * (5 / 4))) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hQ0 := eq_zero_of_projInv_levelOne hhol hS hT hdec (by norm_num)
  have hP0 : ∀ z : ℂ, 0 < z.im → (v₁ z * v₂ z) * v₂ (z + 1) = 0 := by
    intro z hz
    have := congrFun hQ0 ⟨z, hz⟩
    simpa [hQ, hP] using this
  -- one factor vanishes
  have hv₂ : (∀ z : ℂ, 0 < z.im → v₂ z = 0) → ∀ z : ℂ, 0 < z.im → v₁ z = 0 := by
    intro h z hz
    rw [hlaw z hz, h _ (n60e_neg_inv_im hz), mul_zero]
  have hv₁ : (∀ z : ℂ, 0 < z.im → v₁ z = 0) → ∀ z : ℂ, 0 < z.im → v₂ z = 0 := by
    intro h z hz
    have hz' := n60e_neg_inv_im hz
    have := hlaw (-1 / z) hz'
    rw [h _ hz', show -1 / (-1 / z) = z by field_simp [n60e_ne_zero hz]] at this
    have hc : (-I * (-1 / z)) ^ (-(1 / 2) : ℂ) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ n60e_negI_mul_ne_zero hz' h.1
    exact ((mul_eq_zero.1 this.symm).resolve_left hc)
  rcases n60e_mul_eq_zero (hd₁.mul hd₂) hd₂' hP0 with h12 | h3
  · rcases n60e_mul_eq_zero hd₁ hd₂ h12 with h1 | h2
    · exact ⟨h1, hv₁ h1⟩
    · exact ⟨hv₂ h2, h2⟩
  · have h2 : ∀ z : ℂ, 0 < z.im → v₂ z = 0 := by
      intro z hz
      have := h3 (z - 1) (by simpa using hz)
      rwa [sub_add_cancel] at this
    exact ⟨hv₂ h2, h2⟩

end MockTheta.N60
