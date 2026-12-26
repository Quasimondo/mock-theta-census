module

public import MockTheta.N77B9Lap
public import MockTheta.RecipeR
import Mathlib.Tactic

/-!
# v231 Observation M96 (b): the coefficients `c₀`, `c₁` of the Laplace window (`m = 1`)

For the window of `N77B9Lap` (`Ψ(v) = V_α(X* + v) − V_α(X*)`, `β = (1 + 2w)/(1 + w)`,
`𝔞₀ = 𝔞(X* + v)`, `𝔞₁ = 𝔞₀g₁`), the coefficients of Lemma P190 are
`c₀ = 𝔞(X*)` (`n77_b9_c0`) and

`c₁ = c₀·(g₁ + (b₁² + b₂)/(2β) + 3(χ₃b₁ + χ₄)/β² + 15χ₃²/(2β³))`

with, at `e^{−X*} = w`: `χ₃ = U‴(X*)/6`, `χ₄ = U⁗(X*)/24`, `U‴ = w/(1 + w)²`,
`U⁗ = −w(1 − w)/(1 + w)³`, `b₁ = 𝔞′/𝔞 = −½ − w/(2(1 + w))`, `b₂ = w/(2(1 + w)²)`,
`g₁ = −w/(12(1 + w))`; so `c₁/c₀ + 1/24 = (1 + w)(20w² + 9w + 2)/(12(1 + 2w)³)`
(`n77_b9_c1`). The Taylor coefficients are computed with the map `V190.tay` and
`coeff (p + 1) (tay f) = coeff p (tay f′)/(p + 1)`.
-/

@[expose] public section

open Complex Finset Set Filter Topology PowerSeries
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.V190 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-! ### Derivatives of the functions of `e^{−X}` -/

/-- `q(X) = e^{−X}/(1 + e^{−X})`. -/
def n77_b9_q (X : ℂ) : ℂ := cexp (-X) / (1 + cexp (-X))

/-- `U‴(X) = e^{−X}/(1 + e^{−X})²`. -/
def n77_b9_U3 (X : ℂ) : ℂ := cexp (-X) / (1 + cexp (-X)) ^ 2

/-- `U⁗(X) = −e^{−X}(1 − e^{−X})/(1 + e^{−X})³`. -/
def n77_b9_U4 (X : ℂ) : ℂ := -(cexp (-X) * (1 - cexp (-X))) / (1 + cexp (-X)) ^ 3

/-- `b₁(X) = −½ − q(X)/2`, the logarithmic derivative of `𝔞`. -/
def n77_b9_b1 (X : ℂ) : ℂ := -(1 / 2) - n77_b9_q X / 2

lemma n77_b9_hasDerivAt_q {X : ℂ} (hX : X ∈ z10_St) :
    HasDerivAt n77_b9_q (-n77_b9_U3 X) X := by
  have h0 := z10_one_add_ne hX
  have h1 : HasDerivAt (fun X : ℂ ↦ cexp (-X)) (-cexp (-X)) X := by
    simpa using (hasDerivAt_id X).fun_neg.cexp
  have h2 : HasDerivAt (fun X : ℂ ↦ 1 + cexp (-X)) (-cexp (-X)) X := h1.const_add 1
  refine (h1.div h2 h0).congr_deriv ?_
  rw [n77_b9_U3]; field_simp; ring

lemma n77_b9_hasDerivAt_U2 {X : ℂ} (hX : X ∈ z10_St) : HasDerivAt z8_U2 (n77_b9_U3 X) X := by
  have h : z8_U2 = fun X ↦ -1 - n77_b9_q X := by funext X; simp [z8_U2, n77_b9_q]
  rw [h]
  simpa using (n77_b9_hasDerivAt_q hX).const_sub (-1)

lemma n77_b9_hasDerivAt_U3 {X : ℂ} (hX : X ∈ z10_St) : HasDerivAt n77_b9_U3 (n77_b9_U4 X) X := by
  have h0 := z10_one_add_ne hX
  have h1 : HasDerivAt (fun X : ℂ ↦ cexp (-X)) (-cexp (-X)) X := by
    simpa using (hasDerivAt_id X).fun_neg.cexp
  have h2' := (h1.const_add 1).mul (h1.const_add 1)
  have h2 : HasDerivAt (fun X : ℂ ↦ (1 + cexp (-X)) ^ 2) (2 * (1 + cexp (-X)) * -cexp (-X)) X := by
    convert h2' using 1
    · funext X; simp only [Pi.mul_apply]; ring
    · ring
  refine (h1.div h2 (pow_ne_zero 2 h0)).congr_deriv ?_
  rw [n77_b9_U4]; field_simp; ring

lemma n77_b9_hasDerivAt_b1 {X : ℂ} (hX : X ∈ z10_St) :
    HasDerivAt n77_b9_b1 (n77_b9_U3 X / 2) X := by
  have := ((n77_b9_hasDerivAt_q hX).div_const 2).const_sub (-(1 / 2))
  refine this.congr_deriv ?_
  ring

lemma n77_b9_a_eq (X : ℂ) :
    z8_a 1 1 0 X = cexp (-X / 2 + Complex.log (1 + cexp (-X)) / 2 - Real.log 2 / 2) := by
  rw [z8_a, n77_b9_B_eq]; simp

lemma n77_b9_hasDerivAt_a {X : ℂ} (hX : X ∈ z10_St) :
    HasDerivAt (z8_a 1 1 0) (z8_a 1 1 0 X * n77_b9_b1 X) X := by
  have h0 := z10_one_add_ne hX
  have h1 : HasDerivAt (fun X : ℂ ↦ 1 + cexp (-X)) (-cexp (-X)) X := by
    simpa using ((hasDerivAt_id X).fun_neg.cexp).const_add 1
  have h2 := h1.clog (z10_slit hX)
  have h3 : HasDerivAt (fun X : ℂ ↦ -X / 2 + Complex.log (1 + cexp (-X)) / 2 - Real.log 2 / 2)
      (-1 / 2 + -cexp (-X) / (1 + cexp (-X)) / 2) X := by
    have := (((hasDerivAt_id X).neg.div_const 2).add (h2.div_const 2)).sub_const
      ((Real.log 2 : ℂ) / 2)
    simpa using this
  have h4 := h3.cexp
  have e : z8_a 1 1 0 = fun X ↦
      cexp (-X / 2 + Complex.log (1 + cexp (-X)) / 2 - Real.log 2 / 2) := by
    funext X; exact n77_b9_a_eq X
  rw [e]
  refine h4.congr_deriv ?_
  simp only [n77_b9_b1, n77_b9_q]
  ring

/-! ### Taylor coefficients -/

lemma n77_b9_coeff_zero (f : ℂ → ℂ) : coeff 0 (tay f) = f 0 := by
  rw [coeff_tay]; simp

/-- One step: if `f′ = g` near `0`, `coeff (p + 1) (tay f) = coeff p (tay g)/(p + 1)`. -/
lemma n77_b9_coeff_step {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hd : ∀ v ∈ U, HasDerivAt f (g v) v) (p : ℕ) :
    coeff (p + 1) (tay f) = coeff p (tay g) / ((p : ℂ) + 1) := by
  rw [coeff_tay_succ]
  congr 2
  refine tay_congr ?_
  filter_upwards [hU.mem_nhds h0] with v hv using (hd v hv).deriv

/-- Coefficients of products with a series of order `≥ 3`. -/
lemma n77_b9_ps {χ A B : ℂ⟦X⟧} (h0 : coeff 0 χ = 0) (h1 : coeff 1 χ = 0) (h2 : coeff 2 χ = 0) :
    coeff 2 (χ * B) = 0 ∧ coeff 4 (χ ^ 2 * B) = 0 ∧
      coeff 4 (χ * A) = coeff 3 χ * coeff 1 A + coeff 4 χ * coeff 0 A ∧
      coeff 6 (χ ^ 2 * A) = coeff 3 χ ^ 2 * coeff 0 A := by
  have hd : (X : ℂ⟦X⟧) ^ 3 ∣ χ := by
    rw [X_pow_dvd_iff]; intro m hm
    interval_cases m <;> assumption
  obtain ⟨ψ, rfl⟩ := hd
  have e3 : coeff 3 ((X : ℂ⟦X⟧) ^ 3 * ψ) = coeff 0 ψ := by
    rw [coeff_X_pow_mul']; simp
  have e4 : coeff 4 ((X : ℂ⟦X⟧) ^ 3 * ψ) = coeff 1 ψ := by
    rw [coeff_X_pow_mul']; simp
  rw [e3, e4]
  have hsq : ((X : ℂ⟦X⟧) ^ 3 * ψ) ^ 2 = X ^ 6 * ψ ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, coeff_X_pow_mul']; simp
  · rw [hsq, mul_assoc, coeff_X_pow_mul']; simp
  · rw [mul_assoc, coeff_X_pow_mul']
    simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  · rw [hsq, mul_assoc, coeff_X_pow_mul']
    simp [coeff_mul, sq]

/-- `lapIdx 1` explicitly. -/
lemma n77_b9_lapIdx_one :
    lapIdx 1 = {(0, 0, 1), (0, 1, 2), (0, 2, 3), (1, 0, 0), (1, 1, 1), (1, 2, 2)} := by
  decide

lemma n77_b9_lapIdx_zero : lapIdx 0 = {(0, 0, 0)} := by decide

/-- `c₀ = 𝔞₀(0)`. -/
lemma n77_b9_lapCoef_zero (Ψ : ℂ → ℂ) (β : ℂ) (𝔞 : ℕ → ℂ → ℂ) : lapCoef Ψ β 𝔞 0 = 𝔞 0 0 := by
  rw [lapCoef, n77_b9_lapIdx_zero, Finset.sum_singleton]
  simp [lapTerm, qc, tcoef]

/-- `c₁` from the Taylor coefficients, for `χ` of order `≥ 3`. -/
lemma n77_b9_lapCoef_one {Ψ : ℂ → ℂ} {β : ℂ} {𝔞 : ℕ → ℂ → ℂ} (hΨ : AnalyticAt ℂ Ψ 0)
    (h𝔞0 : AnalyticAt ℂ (𝔞 0) 0) (h𝔞1 : AnalyticAt ℂ (𝔞 1) 0)
    (h0 : coeff 0 (tay (chi Ψ β)) = 0) (h1 : coeff 1 (tay (chi Ψ β)) = 0)
    (h2 : coeff 2 (tay (chi Ψ β)) = 0) :
    lapCoef Ψ β 𝔞 1 = coeff 0 (tay (𝔞 1)) + coeff 2 (tay (𝔞 0)) / β +
      3 * (coeff 3 (tay (chi Ψ β)) * coeff 1 (tay (𝔞 0)) +
        coeff 4 (tay (chi Ψ β)) * coeff 0 (tay (𝔞 0))) / β ^ 2 +
      15 / 2 * coeff 3 (tay (chi Ψ β)) ^ 2 * coeff 0 (tay (𝔞 0)) / β ^ 3 := by
  have hc := analyticAt_chi (β := β) hΨ
  have ht : ∀ k l p, AnalyticAt ℂ (𝔞 k) 0 → qc Ψ β 𝔞 k l p =
      coeff p (tay (chi Ψ β) ^ l * tay (𝔞 k)) / l.factorial := fun k l p hk ↦ by
    rw [qc, tcoef, ← coeff_tay, tay_mul (f := fun v ↦ chi Ψ β v ^ l) (hc.pow l) hk, tay_pow hc]
  obtain ⟨p1, p2, p3, p4⟩ := n77_b9_ps (A := tay (𝔞 0)) (B := tay (𝔞 1)) h0 h1 h2
  rw [lapCoef, n77_b9_lapIdx_one]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [lapTerm]
  simp only [ht _ _ _ h𝔞0, ht _ _ _ h𝔞1, pow_zero, one_mul, pow_one, p1, p2, p3, p4]
  norm_num [Nat.doubleFactorial]
  ring

/-- `c₁(w) = (1 + w)(20w² + 9w + 2)/(12(1 + 2w)³)`. -/
def n77_b9_c1f (w : ℂ) : ℂ := (1 + w) * (20 * w ^ 2 + 9 * w + 2) / (12 * (1 + 2 * w) ^ 3)

set_option maxHeartbeats 800000 in
-- one long computation of Taylor coefficients
/-- **The coefficients of the window**: `c₀ = 𝔞(X*)`, `c₁ = 𝔞(X*)(c₁(w) − 1/24)`. -/
theorem n77_b9_coefs {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    lapCoef (z10_Ψ α (z10_Xs w)) ((1 + 2 * w) / (1 + w)) (n77_b9_am (z10_Xs w)) 0 =
      z8_a 1 1 0 (z10_Xs w) ∧
    lapCoef (z10_Ψ α (z10_Xs w)) ((1 + 2 * w) / (1 + w)) (n77_b9_am (z10_Xs w)) 1 =
      z8_a 1 1 0 (z10_Xs w) * (n77_b9_c1f w - 1 / 24) := by
  obtain ⟨hs0, -, hy3, -, -, hew⟩ := z10_Xs_facts hα hw hw1
  obtain ⟨-, -, -, h1w, hre2, -⟩ := z10_w_facts hw hw1
  have h1w0 : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1w; linarith
  have h2w0 : 1 + 2 * w ≠ 0 := fun h ↦ by rw [h] at hre2; simp at hre2
  set Xs := z10_Xs w with hXsd
  set β := (1 + 2 * w) / (1 + w) with hβd
  have hy₀π : |Xs.im| < π := by linarith [Real.pi_pos]
  refine ⟨by rw [n77_b9_lapCoef_zero]; simp [n77_b9_am], ?_⟩
  -- the open sets
  set S : Set ℂ := {v | Xs + v ∈ z10_St} with hS
  have hSo : IsOpen S := z10_isOpen_St.preimage (continuous_const.add continuous_id)
  have hS0 : (0 : ℂ) ∈ S := by change |(Xs + 0).im| < π; simpa using hy₀π
  set S' : Set ℂ := {v | 0 < (Xs + v).re} with hS'
  have hS'o : IsOpen S' := isOpen_lt continuous_const (continuous_re.comp
    (continuous_const.add continuous_id))
  have hS'0 : (0 : ℂ) ∈ S' := by change 0 < (Xs + 0).re; simpa using hs0
  have hΨd : ∀ v ∈ S, HasDerivAt (z10_Ψ α Xs) (2 * π * I * α + z8_U1 (Xs + v)) v :=
    fun v hv ↦ (HasDerivAt.comp_const_add Xs v (z10_hasDerivAt_V α hv)).sub_const _
  have hΨa : AnalyticAt ℂ (z10_Ψ α Xs) 0 :=
    DifferentiableOn.analyticAt (fun v hv ↦ (hΨd v hv).differentiableAt
      |>.differentiableWithinAt) (hSo.mem_nhds hS0)
  have hama : ∀ k, AnalyticAt ℂ (n77_b9_am Xs k) 0 := fun k ↦
    DifferentiableOn.analyticAt (fun v hv ↦ (n77_b9_differentiableAt_am Xs k hv)
      |>.differentiableWithinAt) (hS'o.mem_nhds hS'0)
  -- the derivatives of `χ`
  have hχd : ∀ v ∈ S, HasDerivAt (chi (z10_Ψ α Xs) β)
      (2 * π * I * α + z8_U1 (Xs + v) + β * v) v := fun v hv ↦ by
    have h := (hΨd v hv).add (((hasDerivAt_pow 2 v).const_mul β).div_const 2)
    refine (h.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun u ↦ by simp [chi]
  have hφ1 : ∀ v ∈ S, HasDerivAt (fun v ↦ 2 * π * I * α + z8_U1 (Xs + v) + β * v)
      (z8_U2 (Xs + v) + β) v := fun v hv ↦ by
    have h := ((HasDerivAt.comp_const_add Xs v (z10_hasDerivAt_U1 hv)).const_add
      (2 * π * I * α)).fun_add ((hasDerivAt_id' v).const_mul β)
    simpa using h
  have hφ2 : ∀ v ∈ S, HasDerivAt (fun v ↦ z8_U2 (Xs + v) + β) (n77_b9_U3 (Xs + v)) v :=
    fun v hv ↦ (HasDerivAt.comp_const_add Xs v (n77_b9_hasDerivAt_U2 hv)).add_const β
  have hφ3 : ∀ v ∈ S, HasDerivAt (fun v ↦ n77_b9_U3 (Xs + v)) (n77_b9_U4 (Xs + v)) v :=
    fun v hv ↦ HasDerivAt.comp_const_add Xs v (n77_b9_hasDerivAt_U3 hv)
  have s1 := n77_b9_coeff_step hSo hS0 hχd
  have s2 := n77_b9_coeff_step hSo hS0 hφ1
  have s3 := n77_b9_coeff_step hSo hS0 hφ2
  have s4 := n77_b9_coeff_step hSo hS0 hφ3
  have hU1 : z8_U1 Xs = -(2 * π * I * α) := z10_U1_Xs hα hw hw1
  have hU2 : z8_U2 Xs = -β := z10_U2_Xs hα hw hw1
  have c0 : coeff 0 (tay (chi (z10_Ψ α Xs) β)) = 0 := by
    rw [n77_b9_coeff_zero]; simp [chi, z10_Ψ]
  have c1 : coeff 1 (tay (chi (z10_Ψ α Xs) β)) = 0 := by
    rw [s1 0, n77_b9_coeff_zero]; simp [hU1]
  have c2 : coeff 2 (tay (chi (z10_Ψ α Xs) β)) = 0 := by
    rw [s1 1, s2 0, n77_b9_coeff_zero]; simp [hU2]
  have c3 : coeff 3 (tay (chi (z10_Ψ α Xs) β)) = n77_b9_U3 Xs / 6 := by
    rw [s1 2, s2 1, s3 0, n77_b9_coeff_zero]; simp; ring
  have c4 : coeff 4 (tay (chi (z10_Ψ α Xs) β)) = n77_b9_U4 Xs / 24 := by
    rw [s1 3, s2 2, s3 1, s4 0, n77_b9_coeff_zero]; simp; ring
  -- the derivatives of `𝔞₀`
  have had : ∀ v ∈ S, HasDerivAt (n77_b9_am Xs 0)
      (z8_a 1 1 0 (Xs + v) * n77_b9_b1 (Xs + v)) v :=
    fun v hv ↦ HasDerivAt.comp_const_add Xs v (n77_b9_hasDerivAt_a hv)
  have had2 : ∀ v ∈ S, HasDerivAt (fun v ↦ z8_a 1 1 0 (Xs + v) * n77_b9_b1 (Xs + v))
      (z8_a 1 1 0 (Xs + v) * n77_b9_b1 (Xs + v) * n77_b9_b1 (Xs + v) +
        z8_a 1 1 0 (Xs + v) * (n77_b9_U3 (Xs + v) / 2)) v := fun v hv ↦
    (HasDerivAt.comp_const_add Xs v (n77_b9_hasDerivAt_a hv)).mul
      (HasDerivAt.comp_const_add Xs v (n77_b9_hasDerivAt_b1 hv))
  have t1 := n77_b9_coeff_step hSo hS0 had
  have t2 := n77_b9_coeff_step hSo hS0 had2
  have a0 : coeff 0 (tay (n77_b9_am Xs 0)) = z8_a 1 1 0 Xs := by
    rw [n77_b9_coeff_zero]; simp [n77_b9_am]
  have a1 : coeff 1 (tay (n77_b9_am Xs 0)) = z8_a 1 1 0 Xs * n77_b9_b1 Xs := by
    rw [t1 0, n77_b9_coeff_zero]; simp
  have a2 : coeff 2 (tay (n77_b9_am Xs 0)) = (z8_a 1 1 0 Xs * n77_b9_b1 Xs * n77_b9_b1 Xs +
      z8_a 1 1 0 Xs * (n77_b9_U3 Xs / 2)) / 2 := by
    rw [t1 1, t2 0, n77_b9_coeff_zero]; simp; ring
  have b0 : coeff 0 (tay (n77_b9_am Xs 1)) = z8_a 1 1 0 Xs * n77_b9_g1 Xs := by
    rw [n77_b9_coeff_zero]; simp [n77_b9_am]
  rw [n77_b9_lapCoef_one hΨa (hama 0) (hama 1) c0 c1 c2, c3, c4, a0, a1, a2, b0]
  simp only [n77_b9_U3, n77_b9_U4, n77_b9_b1, n77_b9_q, n77_b9_g1, hew, n77_b9_c1f, hβd]
  rw [sub_neg_eq_add]
  generalize z8_a 1 1 0 Xs = A
  generalize hp : 1 + w = p at *
  generalize hr : 1 + 2 * w = r at *
  have hw : w = p - 1 := by rw [← hp]; ring
  subst hw
  have hr' : r = 2 * p - 1 := by rw [← hr]; ring
  field_simp
  subst hr'
  ring

end MockTheta.N77
