module

public import MockTheta.N63ECore
public import MockTheta.N33PropE
import Mathlib.Tactic

/-!
# v262 Theorem 294, v263 Theorem 296, v256 Theorem 285 (1): the kernel term at real `x = 1/X`

Real `X`, `x = 1/X`, `b = √x` (`z9_b x`), `t = −2πix`, `z = e^{2πia}`, `P = N33.n33_P x`,
`γ = log 2/(2π)`, `I(u) = n29_FI (π/18) x u`, `J(u) = n29_FJ (π/18) x u` (the integrals of v12
along `L = e^{−iδ}ℝ`, `δ = 10°`, at real `x`).

* `n63_e_P_div`: `P·(2πb)^{−1}·e^{−iπX/24}·X^{−1} = e^{t/6}/(2√2π)`;
* `n63_e_thm296` (tagged): v263 Theorem 296, `|iPe^{−πia}J(a/b) − 1/(1 − 2z)| ≤ C/X` for
  `a₁ ≤ a ≤ 1` and real `X ≥ X₀`: `J` on the line `ℓ_θ`, `θ = min(π/4, a₁/2)`
  (`n63_e_J_line`, `n63_e_rotate`), the endpoint asymptotics `n63_e_core` with `m = a`, and
  v262 Lemma P356 (`i·e^{−πia}/(2√2 sin(π(a − iγ))) = 1/(1 − 2z)`);
* `n63_e_thm294` (tagged): v262 Theorem 294, `|iPe^{−πia}(J(a/b) − I(a/b)) − 1/(1 − 2z)| ≤ C/X`
  for `0 ≤ a ≤ a₁ < γ`: v256 Lemma P345 (`J − I = −∫ F_{a+1}`), `ℓ = ℓ_{π/4}`, `n63_e_core` with
  `m = a + 1`;
* `n63_e_thm285_one` (tagged): v256 Theorem 285 (1), `J(a/b) − I(a/b) = L₁·(1 + O_C(1/X))` with
  `L₁ = (2πb)^{−1}·e^{−iπX/24}·(2√2πi/X)`, uniformly in `0 < c ≤ C`, `a = c/X`.
-/

@[expose] public section

open Complex Set MeasureTheory QSeries.Analytic QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N53

/-- `P/(2πb·e^{iπX/24}·X) = e^{t/6}/(2√2π)`, `t/6 = −πi/(3X)`. -/
lemma n63_e_P_div {X : ℝ} (hX : 0 < X) :
    n33_P ((X⁻¹ : ℝ) : ℂ) / (((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X) =
      cexp (-(π * I / (3 * X))) / (2 * (√2 : ℝ) * π) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hs := Real.sqrt_pos.2 (inv_pos.2 hX)
  have hs' : (Real.sqrt X⁻¹ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have hsq : (Real.sqrt X⁻¹ : ℂ) * (Real.sqrt X⁻¹ : ℂ) * X = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_pos.2 hX).le]; push_cast; field_simp
  have e1 : qOf (-((X⁻¹ : ℝ) : ℂ) / 6) = cexp (-(π * I / (3 * X))) := by
    unfold qOf; congr 1; push_cast; field_simp; ring
  have e2 : qOf (1 / (48 * ((X⁻¹ : ℝ) : ℂ))) = cexp (π * I * X / 24) := by
    unfold qOf; congr 1; push_cast; field_simp; ring
  rw [n33_P, e1, e2, n29_b_real (inv_pos.2 hX)]
  have hc : cexp (π * I * X / 24) ≠ 0 := Complex.exp_ne_zero _
  push_cast
  field_simp
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  field_simp

/-- `|π/sin(π(a − iγ))| ≤ 2√2π` and `i·e^{−πia}/(2√2π)·π/sin(π(a − iγ)) = 1/(1 − 2z)`. -/
lemma n63_e_S (a : ℝ) :
    ‖(π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))‖ ≤ 2 * √2 * π ∧
    I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π) *
        ((π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))) =
      1 / (1 - 2 * cexp (2 * π * I * a)) := by
  have hpi := Real.pi_pos
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hkv := n45_kernel_value a
  rw [← n45_sin_gamma] at hkv
  set sn := Complex.sin (π * ((a : ℂ) - n45_gamma * I))
  have hz : ‖cexp (2 * π * a * I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have h12 : 1 ≤ ‖1 - 2 * cexp (2 * π * a * I)‖ := by
    have := norm_sub_norm_le (2 * cexp (2 * π * a * I)) 1
    rw [norm_mul, hz, Complex.norm_two, norm_one, norm_sub_rev] at this; linarith
  have hnI : ‖I * cexp (-(π * a * I))‖ = 1 := by
    rw [norm_mul, Complex.norm_I, Complex.norm_exp]; simp
  have hsn : sn ≠ 0 := by
    intro h0
    rw [h0, mul_zero, div_zero] at hkv
    have := congrArg norm hkv
    rw [norm_zero, norm_div, norm_one] at this
    have : 0 < 1 / ‖1 - 2 * cexp (2 * π * a * I)‖ := by positivity
    linarith
  have hn := congrArg norm hkv
  rw [norm_div, norm_div, hnI, norm_one, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hn
  have hsn' : 0 < ‖sn‖ := norm_pos_iff.2 hsn
  have hsnb : 1 / (2 * √2) ≤ ‖sn‖ := by
    have h1 : 2 * √2 * ‖sn‖ = ‖1 - 2 * cexp (2 * π * a * I)‖ := by
      field_simp at hn; linarith
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, div_le_iff₀ hsn']
    have : 1 ≤ 2 * √2 * ‖sn‖ := by rw [div_le_iff₀ (by positivity)] at hsnb; linarith
    nlinarith
  · rw [show (π : ℂ) * I * a = π * a * I by ring, show (2 : ℂ) * π * I * a = 2 * π * a * I by ring,
      ← hkv]
    field_simp

/-- The last step of Theorems 294 and 296. -/
lemma n63_e_final {X C a : ℝ} (hX : 4 ≤ X) {Z S : ℂ} (hZ : ‖Z - S‖ ≤ C / X)
    (hS : ‖S‖ ≤ 2 * √2 * π) :
    ‖I * cexp (-(π * I * a)) * (cexp (-(π * I / (3 * X))) / (2 * (√2 : ℝ) * π)) * Z -
        I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π) * S‖ ≤
      (C / (2 * √2 * π) + 2 * π * (2 * √2 * π) / (3 * (2 * √2 * π))) / X := by
  have hpi := Real.pi_pos
  have hX0 : 0 < X := by linarith
  have hs2 : 0 < 2 * √2 * π := by positivity
  set q := cexp (-(π * I / (3 * X)))
  have hq : ‖q - 1‖ ≤ 2 * (π / (3 * X)) := by
    have hn : ‖-(π * I / (3 * X))‖ = π / (3 * X) := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, show (3 : ℂ) * X = ((3 * X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : π / (3 * X) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Real.pi_lt_four]
    have := Complex.norm_exp_sub_one_le (x := -(π * I / (3 * X))) (by rw [hn]; exact h1)
    rwa [hn] at this
  have hq1 : ‖q‖ = 1 := by
    have : (-(π * I / (3 * X)) : ℂ) = ((-(π / (3 * X)) : ℝ) : ℂ) * I := by push_cast; ring
    simp only [q]; rw [this, Complex.norm_exp_ofReal_mul_I]
  have hnI : ‖I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π)‖ = 1 / (2 * √2 * π) := by
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_exp,
      show (2 * ((√2 : ℝ) : ℂ) * π) = ((2 * √2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hs2.le]
    simp
  have e : I * cexp (-(π * I * a)) * (q / (2 * (√2 : ℝ) * π)) * Z -
      I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π) * S =
      I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π) * (q * (Z - S) + (q - 1) * S) := by ring
  rw [e, norm_mul, hnI]
  calc 1 / (2 * √2 * π) * ‖q * (Z - S) + (q - 1) * S‖ ≤
      1 / (2 * √2 * π) * (C / X + 2 * (π / (3 * X)) * (2 * √2 * π)) := by
        gcongr
        calc ‖q * (Z - S) + (q - 1) * S‖ ≤ ‖q * (Z - S)‖ + ‖(q - 1) * S‖ := norm_add_le _ _
          _ ≤ C / X + 2 * (π / (3 * X)) * (2 * √2 * π) := by
            rw [norm_mul, norm_mul, hq1, one_mul]
            gcongr
    _ = _ := by field_simp

/-- `J = ∫_{ℓ_θ} F_a` and the endpoint asymptotics give
`iPe^{−πia}J = i·e^{−πia}·(e^{t/6}/(2√2π))·Z` with `Z = 2πb·e^{iπX/24}·X·∫_{ℓ_θ} F_a`. -/
lemma n63_e_PJ {X : ℝ} (hX : 0 < X) (a : ℝ) (K : ℂ) :
    I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) * K =
      I * cexp (-(π * I * a)) * (cexp (-(π * I / (3 * X))) / (2 * (√2 : ℝ) * π)) *
        (((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X * K) := by
  rw [← n63_e_P_div hX]
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hs := Real.sqrt_pos.2 (inv_pos.2 hX)
  have hW : ((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) hX'
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * π * Real.sqrt X⁻¹).ne'
  generalize ((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X = W at hW ⊢
  generalize n33_P ((X⁻¹ : ℝ) : ℂ) = P
  field_simp

/-- **v263 Theorem 296**: for every `0 < a₁` there are `X₀`, `C` with
`|i·P·e^{−πia}·J(a/b) − 1/(1 − 2z)| ≤ C/X` for all real `X ≥ X₀` and `a₁ ≤ a ≤ 1`.

Scope: real `X ≥ X₀`, `x = 1/X`, `J = n29_FJ (π/18) x` (the kernel integral of v12 along
`L = e^{−10°i}ℝ`, defined for every real `a`, so `a = 1` is included without the continuity
statement of v24), `P = n33_P x`, `z = e^{2πia}`; `a₁ ≤ 1` is not needed. The bounds of v16 Lemma
D outside the strip are replaced by the functional equation of `Ψ` (`n63_e_Psi_left`,
`n63_e_Psi_right`); `θ = min(π/4, a₁/2)` and the cut-off `|s| ≤ s₀X` replace the text's `θ` and
`(log X)²`.
[formalises: v263 Theorem 296] -/
theorem n63_e_thm296 {a₁ : ℝ} (ha₁ : 0 < a₁) :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, a₁ ≤ a → a ≤ 1 →
      ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
          n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
        1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / X := by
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
  obtain ⟨X₀, C, hX₀, hC, hcore⟩ := n63_e_core hθ0 hθ hL hR
  refine ⟨X₀, C / (2 * √2 * π) + 2 * π * (2 * √2 * π) / (3 * (2 * √2 * π)), by linarith,
    by positivity, fun X hX a ha1 ha2 ↦ ?_⟩
  have hX4 : 4 ≤ X := hX₀.trans hX
  have hX0 : 0 < X := by linarith
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  have hJ : n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) =
      ∫ r : ℝ, n63_e_F X⁻¹ a (r * cexp (-(θ * I))) * cexp (-(θ * I)) := by
    rw [n63_e_J_line hx a]
    exact (n63_e_rotate hx hx4 a (by positivity) (by linarith) hθ0 hθ).2
  rw [hJ, n63_e_PJ hX0, ← (n63_e_S a).2]
  exact n63_e_final hX4 (hcore X hX a ha1 ha2) (n63_e_S a).1

/-- **v262 Theorem 294**: for `a₁ < γ = log 2/(2π)` there are `X₀`, `C` with
`|i·P·e^{−πia}·(J(a/b) − I(a/b)) − 1/(1 − 2z)| ≤ C/X` for all real `X ≥ X₀` and `0 ≤ a ≤ a₁`.

Scope: real `X ≥ X₀`, `x = 1/X`, `I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x`, `P = n33_P x`,
`z = e^{2πia}`; `a = 0` is included and `0 < a₁` is not needed. The bounds of v16 Lemma D outside
the strip are replaced by the functional equation of `Ψ` (`n63_e_Psi_left`, `n63_e_Psi_right`),
the cut-off `(log X)²/X` by `|w| ≤ s₀`.
[formalises: v262 Theorem 294] -/
theorem n63_e_thm294 {a₁ : ℝ} (ha₁ : a₁ < n45_gamma) :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧ ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, 0 ≤ a → a ≤ a₁ →
      ‖I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
          (n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
            n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ))) -
        1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / X := by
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
  obtain ⟨X₀, C, hX₀, hC, hcore⟩ := n63_e_core hθ0 hθ hL hR
  refine ⟨X₀, C / (2 * √2 * π) + 2 * π * (2 * √2 * π) / (3 * (2 * √2 * π)), by linarith,
    by positivity, fun X hX a ha1 ha2 ↦ ?_⟩
  have hX4 : 4 ≤ X := hX₀.trans hX
  have hX0 : 0 < X := by linarith
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  have hJI : n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
      n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) =
      -∫ r : ℝ, n63_e_F X⁻¹ (a + 1) (r * cexp (-((π / 4 : ℝ) * I))) *
        cexp (-((π / 4 : ℝ) * I)) := by
    rw [n63_e_JmI_line hx (by positivity) (by linarith) a]
    rw [(n63_e_rotate hx hx4 (a + 1) (by positivity) (by linarith) hθ0 hθ).2]
  have hS1 : (π : ℂ) / Complex.sin (π * (((a + 1 : ℝ) : ℂ) - n45_gamma * I)) =
      -((π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))) := by
    rw [show (π : ℂ) * (((a + 1 : ℝ) : ℂ) - n45_gamma * I) =
      π * ((a : ℂ) - n45_gamma * I) + π by push_cast; ring, Complex.sin_add_pi, div_neg]
  have hZ := hcore X hX (a + 1) (by linarith) (by linarith)
  rw [hS1] at hZ
  rw [hJI, mul_neg, n63_e_PJ hX0, ← (n63_e_S a).2]
  set Z := ((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X *
    ∫ r : ℝ, n63_e_F X⁻¹ (a + 1) (r * cexp (-((π / 4 : ℝ) * I))) * cexp (-((π / 4 : ℝ) * I))
  set S := (π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))
  have hZ' : ‖-Z - S‖ ≤ C / X := by
    rw [show -Z - S = -(Z - -S) by ring, norm_neg]; exact hZ
  have h := n63_e_final (a := a) hX4 hZ' (n63_e_S a).1
  rw [show I * cexp (-(π * I * a)) * (cexp (-(π * I / (3 * X))) / (2 * (√2 : ℝ) * π)) * -Z =
    -(I * cexp (-(π * I * a)) * (cexp (-(π * I / (3 * X))) / (2 * (√2 : ℝ) * π)) * Z) by ring]
    at h
  exact h

/-- `|2√2πi − π/sin(π(a − iγ))| ≤ 8√2π²a` for `0 ≤ a ≤ 2/π`. -/
lemma n63_e_S_zero {a : ℝ} (ha0 : 0 ≤ a) (ha : π * a ≤ 2) :
    ‖2 * (√2 : ℝ) * π * I - (π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))‖ ≤
      8 * √2 * π ^ 2 * a := by
  have hpi := Real.pi_pos
  have hsg := n45_sin_gamma a
  set D := 3 * Complex.sin (π * a) - I * Complex.cos (π * a) with hD
  have hDr : D = ((3 * Real.sin (π * a) : ℝ) : ℂ) - I * ((Real.cos (π * a) : ℝ) : ℂ) := by
    rw [hD]; push_cast; ring
  have hD1 : 1 ≤ ‖D‖ := by
    have h : ‖D‖ ^ 2 = 9 * Real.sin (π * a) ^ 2 + Real.cos (π * a) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hDr]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
      ring
    have h2 := Real.sin_sq_add_cos_sq (π * a)
    nlinarith [norm_nonneg D, sq_nonneg (Real.sin (π * a))]
  have hD0 : D ≠ 0 := fun h ↦ by rw [h, norm_zero] at hD1; linarith
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have hsin : Complex.sin (π * ((a : ℂ) - n45_gamma * I)) = D / (2 * (√2 : ℝ)) := by
    rw [← hsg]; field_simp
  rw [hsin]
  have e : 2 * (√2 : ℝ) * π * I - (π : ℂ) / (D / (2 * (√2 : ℝ))) =
      2 * (√2 : ℝ) * π * (I * D - 1) / D := by field_simp
  have hn2 : ‖2 * ((√2 : ℝ) : ℂ) * π‖ = 2 * √2 * π := by
    rw [show (2 * ((√2 : ℝ) : ℂ) * π) = ((2 * √2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e, norm_div, norm_mul, hn2]
  have hnum : ‖I * D - 1‖ ≤ 4 * (π * a) := by
    have e2 : I * D - 1 =
        ((Real.cos (π * a) - 1 : ℝ) : ℂ) + I * ((3 * Real.sin (π * a) : ℝ) : ℂ) := by
      rw [hDr]; push_cast; ring_nf; rw [I_sq]; ring
    rw [e2]
    have h3 : |Real.sin (π * a)| ≤ π * a := by
      have := Real.abs_sin_le_abs (x := π * a)
      rwa [abs_of_nonneg (show 0 ≤ π * a by positivity)] at this
    have h4 : |Real.cos (π * a) - 1| ≤ π * a := by
      have := Real.one_sub_sq_div_two_le_cos (x := π * a)
      have := Real.cos_le_one (π * a)
      rw [abs_of_nonpos (by linarith)]
      have := mul_nonneg (by positivity : 0 ≤ π * a) (by linarith : 0 ≤ 2 - π * a)
      nlinarith
    calc ‖((Real.cos (π * a) - 1 : ℝ) : ℂ) + I * ((3 * Real.sin (π * a) : ℝ) : ℂ)‖ ≤
        ‖((Real.cos (π * a) - 1 : ℝ) : ℂ)‖ + ‖I * ((3 * Real.sin (π * a) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |Real.cos (π * a) - 1| + 3 * |Real.sin (π * a)| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ 4 * (π * a) := by linarith
  have hD0' : 0 < ‖D‖ := by linarith
  rw [div_le_iff₀ hD0']
  have hs : 0 < √2 := by positivity
  calc 2 * √2 * π * ‖I * D - 1‖ ≤ 2 * √2 * π * (4 * (π * a)) := by gcongr
    _ = 8 * √2 * π ^ 2 * a * 1 := by ring
    _ ≤ 8 * √2 * π ^ 2 * a * ‖D‖ := by gcongr

/-- **v256 Theorem 285 (1)**: for `C₀ > 0` there are `X₀`, `K` with
`|J(a/b) − I(a/b) − L₁| ≤ (K/X)·|L₁|`, `L₁ = (2πb)^{−1}·e^{−iπX/24}·(2√2πi/X)`, for all real
`X ≥ X₀` and `0 < c ≤ C₀`, `a = c/X`; that is `J − I = L₁·(1 + O_{C₀}(1/X))`.

Scope: real `X ≥ X₀` (both parities; the text: integers), `x = 1/X`, `b = √x`,
`I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x`; the relative error is stated as
`|J − I − L₁| ≤ (K/X)|L₁|`. The same bounds as in `n63_e_thm294`; items (2), (3) of the theorem
(the saddle of `I(a/b)`) are not formalised here.
[formalises: v256 Theorem 285 (1)] -/
theorem n63_e_thm285_one {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C₀ →
      ‖(n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) (((c / X : ℝ) : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
          n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) (((c / X : ℝ) : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ))) -
        (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * cexp (-(π * I * X / 24)) *
          (2 * (√2 : ℝ) * π * I / X)‖ ≤
      K / X * ‖(2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * cexp (-(π * I * X / 24)) *
          (2 * (√2 : ℝ) * π * I / X)‖ := by
  have hpi := Real.pi_pos
  have hθ0 : (0 : ℝ) < π / 4 := by positivity
  have hθ : π / 4 ≤ π / 4 := le_rfl
  have hγ := n45_gamma_lt_half
  have hγ0 : 0 < n45_gamma := div_pos (Real.log_pos one_lt_two) (by positivity)
  set a₁ := n45_gamma / 2 with ha₁def
  have hcs : Real.cos (π / 4) = Real.sin (π / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsn := n46_sin_pos hθ0 hθ
  have hL : 0 < 1 * Real.cos (π / 4) - n45_gamma * Real.sin (π / 4) := by
    rw [hcs]; nlinarith
  have hR : 0 < (1 - (1 + a₁)) * Real.cos (π / 4) + n45_gamma * Real.sin (π / 4) := by
    rw [hcs, ha₁def]; nlinarith
  obtain ⟨X₀, C, hX₀, hC, hcore⟩ := n63_e_core hθ0 hθ hL hR
  have hs2 : 0 < 2 * √2 * π := by positivity
  refine ⟨max X₀ (C₀ / a₁), (C + 8 * √2 * π ^ 2 * C₀) / (2 * √2 * π),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), by positivity, fun X hX c hc0 hc1 ↦ ?_⟩
  have hX4 : 4 ≤ X := hX₀.trans ((le_max_left _ _).trans hX)
  have hX0 : 0 < X := by linarith
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX4
  set a := c / X with hadef
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ a₁ := by
    have h1 : C₀ / a₁ ≤ X := (le_max_right _ _).trans hX
    rw [div_le_iff₀ (by positivity)] at h1
    rw [hadef, div_le_iff₀ hX0]; nlinarith
  have hJI : n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
      n29_FI (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) =
      -∫ r : ℝ, n63_e_F X⁻¹ (a + 1) (r * cexp (-((π / 4 : ℝ) * I))) *
        cexp (-((π / 4 : ℝ) * I)) := by
    rw [n63_e_JmI_line hx (by positivity) (by linarith) a]
    rw [(n63_e_rotate hx hx4 (a + 1) (by positivity) (by linarith) hθ0 hθ).2]
  have hS1 : (π : ℂ) / Complex.sin (π * (((a + 1 : ℝ) : ℂ) - n45_gamma * I)) =
      -((π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))) := by
    rw [show (π : ℂ) * (((a + 1 : ℝ) : ℂ) - n45_gamma * I) =
      π * ((a : ℂ) - n45_gamma * I) + π by push_cast; ring, Complex.sin_add_pi, div_neg]
  have hZ := hcore X ((le_max_left _ _).trans hX) (a + 1) (by linarith) (by linarith)
  rw [hS1] at hZ
  set K := ∫ r : ℝ, n63_e_F X⁻¹ (a + 1) (r * cexp (-((π / 4 : ℝ) * I))) *
    cexp (-((π / 4 : ℝ) * I))
  set W : ℂ := ((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * cexp (π * I * X / 24) * X with hW
  set S := (π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hsq := Real.sqrt_pos.2 hx
  have hW0 : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) hX'
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * π * Real.sqrt X⁻¹).ne'
  have hL1 : (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * cexp (-(π * I * X / 24)) *
      (2 * (√2 : ℝ) * π * I / X) = 2 * (√2 : ℝ) * π * I / W := by
    rw [hW, n29_b_real hx]
    have hc : cexp (π * I * X / 24) * cexp (-(π * I * X / 24)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hs' : (Real.sqrt X⁻¹ : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcast : ((c / X : ℝ) : ℂ) = (a : ℂ) := rfl
  rw [hcast, hJI, hL1]
  have hSz := n63_e_S_zero ha0 (by
    have : a₁ ≤ 1 / 4 := by simp only [a₁]; linarith
    nlinarith [Real.pi_lt_four])
  have hKW : -K - 2 * (√2 : ℝ) * π * I / W =
      -((W * K - -S) + (2 * (√2 : ℝ) * π * I - S)) / W := by
    field_simp; ring
  have hn2 : ‖2 * (√2 : ℝ) * π * I‖ = 2 * √2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, show (2 * ((√2 : ℝ) : ℂ) * π) =
      ((2 * √2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hs2.le]
  rw [hKW, norm_div, norm_neg, norm_div, hn2]
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW0
  have hsum : ‖(W * K - -S) + (2 * (√2 : ℝ) * π * I - S)‖ ≤ (C + 8 * √2 * π ^ 2 * C₀) / X := by
    have hSz' : ‖2 * (√2 : ℝ) * π * I - S‖ ≤ 8 * √2 * π ^ 2 * C₀ / X := by
      refine hSz.trans ?_
      rw [hadef, mul_div_assoc']
      gcongr
    calc ‖(W * K - -S) + (2 * (√2 : ℝ) * π * I - S)‖ ≤
        ‖W * K - -S‖ + ‖2 * (√2 : ℝ) * π * I - S‖ := norm_add_le _ _
      _ ≤ C / X + 8 * √2 * π ^ 2 * C₀ / X := add_le_add hZ hSz'
      _ = _ := by ring
  calc ‖(W * K - -S) + (2 * (√2 : ℝ) * π * I - S)‖ / ‖W‖ ≤
      (C + 8 * √2 * π ^ 2 * C₀) / X / ‖W‖ := by gcongr
    _ = (C + 8 * √2 * π ^ 2 * C₀) / (2 * √2 * π) / X * (2 * √2 * π / ‖W‖) := by
        field_simp

end MockTheta.N63
