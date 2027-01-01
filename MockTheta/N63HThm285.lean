module

public import MockTheta.N63HSaddle
public import MockTheta.N63EThm
public import MockTheta.N63CT279One
public import MockTheta.N63D1
import Mathlib.Tactic

/-!
# v256 Theorem 285: the kernel integral in the boundary layer `a = c/X`

Natural `X ≥ 1`, `x = 1/X` (`n46_xX X`), `b = √x` (`z9_b x`), `a = c/X`, `P = n33_P x`,
`I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x` (the integrals of v12 along `L = e^{−10°i}ℝ`),
`φ = (1 + √5)/2`, `κ_e = (2√5/φ)^{1/2}`, and

* `L₁ = (2πb)^{−1}·e^{−iπX/24}·(2√2πi/X)` (`n63_h_L1`, Theorem 285 (1), `n63_e_thm285_one`),
* `M₂ = (2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}` (`n63_h_M2`),
* `K₃ = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}` (`n63_h_K3`), with `L₁ = K₃·M₂` (`n63_h_L1_eq`).

Main results:
* `n63_h_thm285_two` (tagged): `I(a/b) = M₂·(1 + O_C(1/X))`, from `E₀ = L₀(1 + O(1/X))`
  (`N63.n63_c_all`) and `M_dec = M₂(1 + O_C(1/X))` (`N63.n63_h_Mdec`);
* `n63_h_thm285_three` (tagged): `J/I − 1 = K₃·(1 + O_C(1/X))`;
* `n63_h_thm285` (tagged): the whole of Theorem 285, items (1)–(3) with one `X₀`, `K`.
-/

@[expose] public section

open Complex Set
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N51 MockTheta.N53

/-- `L₁ = (2πb)^{−1}·e^{−iπX/24}·(2√2πi/X)`, `b = z9_b (1/X)`. -/
def n63_h_L1 (X : ℝ) : ℂ :=
  (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * cexp (-(π * I * X / 24)) * (2 * (√2 : ℝ) * π * I / X)

/-- `K₃ = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}`, `κ_e = (2√5/φ)^{1/2}`. -/
def n63_h_K3 (c X : ℝ) : ℂ :=
  ((Real.sqrt (2 * √5 / φ) : ℝ) : ℂ) * ((φ ^ c : ℝ) : ℂ) *
    cexp (I * (3 * π / 4 - π * X / 120)) * (((Real.sqrt X)⁻¹ : ℝ) : ℂ)

lemma n63_h_b_ne {X : ℝ} (hX : 0 < X) : (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ)) ≠ 0 := by
  rw [n29_b_real (inv_pos.2 hX)]
  have : 0 < Real.sqrt X⁻¹ := Real.sqrt_pos.2 (inv_pos.2 hX)
  have hpi := Real.pi_pos
  exact_mod_cast (by positivity : (0 : ℝ) < 2 * π * Real.sqrt X⁻¹).ne'

lemma n63_h_M2_ne (c : ℝ) {X : ℝ} (hX : 0 < X) : n63_h_M2 c X ≠ 0 := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have h1 : (0 : ℝ) < φ ^ (-c) := Real.rpow_pos_of_pos hφ0 _
  have h2 : (0 : ℝ) < 2 * π / Real.sqrt X := div_pos (by positivity) (Real.sqrt_pos.2 hX)
  have h3 : (0 : ℝ) < Real.sqrt (φ / √5) := Real.sqrt_pos.2 (by positivity)
  unfold n63_h_M2
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (inv_ne_zero (n63_h_b_ne hX)) ?_) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) ?_) ?_
  · exact_mod_cast h1.ne'
  · exact_mod_cast h2.ne'
  · exact_mod_cast h3.ne'

lemma n63_h_norm_K3 (c X : ℝ) :
    ‖n63_h_K3 c X‖ = Real.sqrt (2 * √5 / φ) * φ ^ c * (Real.sqrt X)⁻¹ := by
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  unfold n63_h_K3
  rw [show I * (3 * (π : ℂ) / 4 - π * X / 120) = ((3 * π / 4 - π * X / 120 : ℝ) : ℂ) * I by
    push_cast; ring, norm_mul, norm_mul, norm_mul, n63_c_norm_unit, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hφ0 _).le,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  ring

/-- `L₁ = K₃·M₂`. -/
lemma n63_h_L1_eq (c : ℝ) {X : ℝ} (hX : 0 < X) : n63_h_L1 X = n63_h_K3 c X * n63_h_M2 c X := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have h5p : 0 < √5 := by positivity
  have hsX := Real.sqrt_pos.2 hX
  have hr : Real.sqrt (2 * √5 / φ) * φ ^ c * (Real.sqrt X)⁻¹ * (φ ^ (-c)) *
      (2 * π / Real.sqrt X) * Real.sqrt (φ / √5) = √2 * (2 * π) / X := by
    have e1 : Real.sqrt (2 * √5 / φ) * Real.sqrt (φ / √5) = √2 := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have e2 : φ ^ c * φ ^ (-c) = 1 := by
      rw [Real.rpow_neg hφ0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hφ0 _).ne']
    have e3 : (Real.sqrt X)⁻¹ * (2 * π / Real.sqrt X) = 2 * π / X := by
      rw [inv_mul_eq_div, div_div, ← sq, Real.sq_sqrt hX.le]
    calc _ = (Real.sqrt (2 * √5 / φ) * Real.sqrt (φ / √5)) * (φ ^ c * φ ^ (-c)) *
          ((Real.sqrt X)⁻¹ * (2 * π / Real.sqrt X)) := by ring
      _ = _ := by rw [e1, e2, e3]; ring
  have he : cexp (I * (3 * π / 4 - π * X / 120)) * cexp (-(π * I * X / 30)) *
      cexp (-(π * I / 4)) = I * cexp (-(π * I * X / 24)) := by
    rw [← Complex.exp_add, ← Complex.exp_add,
      show I * cexp (-(π * I * X / 24)) = cexp (π / 2 * I + -(π * I * X / 24)) by
        rw [Complex.exp_add, exp_pi_div_two_mul_I]]
    congr 1; ring
  have key : n63_h_K3 c X * n63_h_M2 c X = (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ *
      (((Real.sqrt (2 * √5 / φ) * φ ^ c * (Real.sqrt X)⁻¹ * (φ ^ (-c)) *
        (2 * π / Real.sqrt X) * Real.sqrt (φ / √5)) : ℝ) : ℂ) *
      (cexp (I * (3 * π / 4 - π * X / 120)) * cexp (-(π * I * X / 30)) *
        cexp (-(π * I / 4))) := by
    unfold n63_h_K3 n63_h_M2
    simp only [Complex.ofReal_mul]
    ring
  rw [key, hr, he, n63_h_L1]
  push_cast
  ring

/-- Quotients with relative errors: if `|A − L| ≤ e|L|`, `|B − M| ≤ f|M|`, `f ≤ ½`, `L = KM`,
`M ≠ 0`, then `B ≠ 0` and `|A/B − K| ≤ 2(e + f)|K|`. -/
lemma n63_h_ratio {A B L M K : ℂ} {e f : ℝ} (he : 0 ≤ e) (hf0 : 0 ≤ f)
    (hA : ‖A - L‖ ≤ e * ‖L‖) (hB : ‖B - M‖ ≤ f * ‖M‖)
    (hf : f ≤ 1 / 2) (hL : L = K * M) (hM : M ≠ 0) :
    B ≠ 0 ∧ ‖A / B - K‖ ≤ 2 * (e + f) * ‖K‖ := by
  have hMp := norm_pos_iff.2 hM
  have hBl : ‖M‖ / 2 ≤ ‖B‖ := by
    have := norm_sub_norm_le M B
    rw [norm_sub_rev] at this
    nlinarith
  have hB0 : B ≠ 0 := fun h ↦ by rw [h, norm_zero] at hBl; linarith
  have hBp := norm_pos_iff.2 hB0
  refine ⟨hB0, ?_⟩
  have e1 : A / B - K = ((A - L) - K * (B - M)) / B := by
    rw [hL]; field_simp; ring
  rw [e1, norm_div, div_le_iff₀ hBp]
  have hK : 0 ≤ (e + f) * ‖K‖ := by positivity
  calc ‖(A - L) - K * (B - M)‖ ≤ ‖A - L‖ + ‖K‖ * ‖B - M‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
    _ ≤ e * ‖L‖ + ‖K‖ * (f * ‖M‖) := by gcongr
    _ = (e + f) * ‖K‖ * ‖M‖ := by rw [hL, norm_mul]; ring
    _ ≤ (e + f) * ‖K‖ * (2 * ‖B‖) := by gcongr; linarith
    _ = 2 * (e + f) * ‖K‖ * ‖B‖ := by ring

/-- `I(a/b) = M_dec·(1 + r)` from `E₀ = L₀(1 + r)`. -/
lemma n63_h_I_eq {X : ℕ} (hX : 0 < X) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {r : ℂ}
    (hE : I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_L0 a X * (1 + r)) :
    n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_Mdec a (n46_xX X) * (1 + r) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  set pre := I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X
  have hL0 : n63_c_L0 a X = pre * n63_c_Mdec a (n46_xX X) := rfl
  have hL0ne : n63_c_L0 a X ≠ 0 := by
    intro h
    have hn := n63_c_L0_norm h0 h1 hX
    rw [h, norm_zero] at hn
    have := norm_pos_iff.2 (n53_Pi_ne h0 h1 hX0)
    have := n63_c_Tdec_pos a X
    nlinarith
  have hpre : pre ≠ 0 := left_ne_zero_of_mul (hL0 ▸ hL0ne)
  refine mul_left_cancel₀ hpre ?_
  rw [← mul_assoc, ← hL0]
  exact hE

/-- **v256 Theorem 285 (2)**: for `C > 0` there are `X₀`, `K` with `|I(a/b) − M₂| ≤ (K/X)|M₂|`,
`M₂ = (2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}`, for all natural `X ≥ X₀`
and `0 < c ≤ C`, `a = c/X`.

Scope: natural `X ≥ X₀` (both parities, as in the text), `x = 1/X`, `b = √x`,
`I = n29_FI (π/18) x` (the integral of v12 along `L = e^{−10°i}ℝ`); the relative error is stated
as `|I − M₂| ≤ (K/X)|M₂|`. Proof as in the text: `E₀ = L₀(1 + O(1/X))` uniformly on `(0, 1)`
(v255 Theorem 284 (2) and v252 Theorem 279 (2), `n63_c_all`), and the saddle expression at
`w₁(c/X)` equals `M₂(1 + O(c²/X))` (`n63_h_Mdec`: `|w₁ − w*| ≤ 8a`, `V_a′(w₁) = 0`,
`G₀(w*) = −π²/15` by Landen).
[formalises: v256 Theorem 285 (2)] -/
theorem n63_h_thm285_two {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      ‖n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) - n63_h_M2 c X‖ ≤
        K / X * ‖n63_h_M2 c X‖ := by
  obtain ⟨C₀, hC₀, hall⟩ := n63_c_all
  obtain ⟨X₁, K₁, hX₁, hK₁, hM⟩ := n63_h_Mdec hC
  refine ⟨X₁ + C + 1, K₁ * (1 + C₀) + C₀, by positivity, by positivity,
    fun X hX c hc0 hc1 ↦ ?_⟩
  have hX0 : (0 : ℝ) < X := by linarith
  have hXn : 0 < X := by exact_mod_cast hX0
  have hX1 : (1 : ℝ) ≤ X := by linarith
  set a := c / (X : ℝ) with ha
  have ha0 : 0 < a := div_pos hc0 hX0
  have ha1 : a < 1 := (div_lt_one hX0).2 (by linarith)
  obtain ⟨-, -, r, hr, hE⟩ := hall X hXn a ha0 ha1
  have hI := n63_h_I_eq hXn ha0 ha1 hE
  have hMd : ‖n63_c_Mdec a (n46_xX X) - n63_h_M2 c X‖ ≤ K₁ / X * ‖n63_h_M2 c X‖ :=
    hM X (by linarith) c hc0 hc1
  rw [hI]
  set M := n63_h_M2 c X
  have hCX : C₀ / X ≤ C₀ := div_le_self hC₀ hX1
  have hr1 : ‖1 + r‖ ≤ 1 + C₀ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  calc ‖n63_c_Mdec a (n46_xX X) * (1 + r) - M‖ =
        ‖(n63_c_Mdec a (n46_xX X) - M) * (1 + r) + M * r‖ := by ring_nf
    _ ≤ K₁ / X * ‖M‖ * (1 + C₀) + ‖M‖ * (C₀ / X) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
    _ = (K₁ * (1 + C₀) + C₀) / X * ‖M‖ := by ring

/-- **v256 Theorem 285 (3)**: for `C > 0` there are `X₀`, `K` with `I(a/b) ≠ 0` and
`|J(a/b)/I(a/b) − 1 − K₃| ≤ (K/X)|K₃|`, `K₃ = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}`,
`κ_e = (2√5/φ)^{1/2}`, for all natural `X ≥ X₀` and `0 < c ≤ C`, `a = c/X`.

Scope: natural `X ≥ X₀` (both parities), `x = 1/X`, `I`, `J` as in `n63_h_thm285_two`; the
relative error is stated as `|J/I − 1 − K₃| ≤ (K/X)|K₃|`. Proof: divide item (1)
(`n63_e_thm285_one`) by item (2) (`n63_h_thm285_two`); `L₁ = K₃·M₂` (`n63_h_L1_eq`).
[formalises: v256 Theorem 285 (3)] -/
theorem n63_h_thm285_three {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) ≠ 0 ∧
      ‖n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) /
          n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) - 1 -
        n63_h_K3 c X‖ ≤ K / X * ‖n63_h_K3 c X‖ := by
  obtain ⟨X₁, K₁, hX₁, hK₁, h1⟩ := n63_e_thm285_one hC
  obtain ⟨X₂, K₂, hX₂, hK₂, h2⟩ := n63_h_thm285_two hC
  refine ⟨X₁ + X₂ + 2 * K₂, 2 * (K₁ + K₂), by positivity, by positivity,
    fun X hX c hc0 hc1 ↦ ?_⟩
  have hX0 : (0 : ℝ) < X := by linarith
  have hA := h1 X (by linarith) c hc0 hc1
  have hB := h2 X (by linarith) c hc0 hc1
  have hf : K₂ / X ≤ 1 / 2 := by
    rw [div_le_iff₀ hX0]; linarith
  obtain ⟨hI0, hq⟩ := n63_h_ratio (by positivity) (by positivity) hA hB hf (n63_h_L1_eq c hX0)
    (n63_h_M2_ne c hX0)
  refine ⟨hI0, ?_⟩
  set J := n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X))
  set Ii := n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X))
  have e : J / Ii - 1 = (J - Ii) / Ii := by field_simp
  rw [e]
  refine hq.trans (le_of_eq ?_)
  ring

/-- **v256 Theorem 285**: for every `C > 0` there are `X₀`, `K` such that for all natural
`X ≥ X₀` and `0 < c ≤ C`, `a = c/X`:
(1) `|J(a/b) − I(a/b) − L₁| ≤ (K/X)|L₁|`, `L₁ = (2πb)^{−1}·e^{−iπX/24}·(2√2πi/X)`;
(2) `|I(a/b) − M₂| ≤ (K/X)|M₂|`,
`M₂ = (2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}`;
(3) `I(a/b) ≠ 0` and `|J/I − 1 − K₃| ≤ (K/X)|K₃|`, `K₃ = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}`.

Scope: natural `X ≥ X₀` of either parity (as in the text), `x = 1/X`, `b = √x`,
`I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x`; `1 + O_C(1/X)` is stated through relative errors
`≤ K/X`. Item (1) holds for real `X` (`n63_e_thm285_one`).
[formalises: v256 Theorem 285] -/
theorem n63_h_thm285 {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      ‖(n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) -
          n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X))) - n63_h_L1 X‖ ≤
        K / X * ‖n63_h_L1 X‖ ∧
      ‖n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) - n63_h_M2 c X‖ ≤
        K / X * ‖n63_h_M2 c X‖ ∧
      n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) ≠ 0 ∧
      ‖n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) /
          n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) - 1 -
        n63_h_K3 c X‖ ≤ K / X * ‖n63_h_K3 c X‖ := by
  obtain ⟨X₁, K₁, hX₁, hK₁, h1⟩ := n63_e_thm285_one hC
  obtain ⟨X₂, K₂, hX₂, hK₂, h2⟩ := n63_h_thm285_two hC
  obtain ⟨X₃, K₃, hX₃, hK₃, h3⟩ := n63_h_thm285_three hC
  refine ⟨X₁ + X₂ + X₃, K₁ + K₂ + K₃, by positivity, by positivity,
    fun X hX c hc0 hc1 ↦ ?_⟩
  have hX0 : (0 : ℝ) < X := by linarith
  have hk : ∀ k : ℝ, 0 ≤ k → k ≤ K₁ + K₂ + K₃ → ∀ y : ℝ, 0 ≤ y →
      k / X * y ≤ (K₁ + K₂ + K₃) / X * y := fun k _ hk y hy ↦ by gcongr
  obtain ⟨h3a, h3b⟩ := h3 X (by linarith) c hc0 hc1
  refine ⟨(h1 X (by linarith) c hc0 hc1).trans (hk _ hK₁.le (by linarith) _ (norm_nonneg _)),
    (h2 X (by linarith) c hc0 hc1).trans (hk _ hK₂.le (by linarith) _ (norm_nonneg _)), h3a,
    h3b.trans (hk _ hK₃.le (by linarith) _ (norm_nonneg _))⟩

end MockTheta.N63
