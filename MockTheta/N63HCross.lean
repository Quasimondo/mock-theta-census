module

public import MockTheta.N63HC118
public import MockTheta.N63D3
import Mathlib.Tactic

/-!
# v262 Corollary 128, Theorem 295, Corollary 129: the three-term formula near `z = 1`

Notation of `N63HC118`: natural `X`, `x = 1/X`, `z = e^{2πia}`, `P = n33_P x`, `I`, `J` the
integrals of v12 at `x`, `Π = n53_Pi a X`, `κ = n53_kappa a X`, `T_dec = |W|e^{−2κ}`
(`n53_Tdec a X`), `E₀ = n63_c_E0 a X = iPe^{−πia}z^X I(a/b)`, `Π(1 + ρ₊) = n63_c_Rp a X`,
`γ = log 2/(2π)` (`n45_gamma`), `S_X = n50_t282_S X`, `F` the finite sum of v22 Theorem 14 at
`X = 2M`.

* `n63_h_Pi_lower`: `|Π| ≥ √X·e^κ/10` on `(0, 1)`;
* `n63_h_cor128` (tagged): `iPe^{−πia}J(a/b) = 1/(1 − 2z) + z^{−X}E₀ + O(1/X)` on `(0, a₁]`, and
  `→ 1/(1 − 2z)` with rate `1/X` for fixed `0 < a < γ`;
* `n63_h_thm295` (tagged): the three-term formulas at even and odd `X`;
* `n63_h_cor129` (tagged): the volume rule through the crossover.
-/

@[expose] public section

open Complex Set Finset Filter Topology
open scoped Real goldenRatio QTheory

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N47 MockTheta.N50 MockTheta.N53

lemma n63_h_gamma_bounds : 0.1 < n45_gamma ∧ n45_gamma < 0.12 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  rw [n45_gamma]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- `|Π| ≥ √X·e^κ/10` for `0 < a < 1`. -/
lemma n63_h_Pi_lower {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℝ} (hX : 0 < X) :
    Real.sqrt X * Real.exp (n53_kappa a X) / 10 ≤ ‖n53_Pi a X‖ := by
  rw [n53_norm_Pi a hX]
  have hW2 := n53_l_norm_W_le a
  have hWh := n53_l_norm_W_ge a
  have hWn := n46_norm_W_mul a
  have h2W : ‖1 + 2 * n46_W a‖ ≤ 5 := by
    calc ‖1 + 2 * n46_W a‖ ≤ ‖(1 : ℂ)‖ + ‖2 * n46_W a‖ := norm_add_le _ _
      _ ≤ 5 := by rw [norm_one, norm_mul, Complex.norm_two]; linarith
  have h2W0 : 0 < ‖1 + 2 * n46_W a‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have h1W : 1 / 2 ≤ ‖1 + n46_W a‖ := by
    rw [div_le_iff₀ two_pos]; nlinarith [norm_nonneg (1 + n46_W a)]
  have hsW : 0.7 ≤ Real.sqrt ‖n46_W a‖ := by
    rw [Real.le_sqrt (by norm_num) (norm_nonneg _)]; linarith
  have hsX : Real.sqrt X / 3.2 ≤ Real.sqrt (X / (2 * ‖1 + 2 * n46_W a‖)) := by
    have h10 : Real.sqrt 10 ≤ 3.2 := by
      rw [show (3.2 : ℝ) = Real.sqrt (3.2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc Real.sqrt X / 3.2 ≤ Real.sqrt X / Real.sqrt 10 := by
          gcongr
      _ = Real.sqrt (X / 10) := (Real.sqrt_div' X (by norm_num)).symm
      _ ≤ _ := by gcongr; linarith
  have he := Real.exp_pos (n53_kappa a X)
  have hs := Real.sqrt_nonneg X
  calc Real.sqrt X * Real.exp (n53_kappa a X) / 10
      ≤ 1 / 2 * 0.7 * (Real.sqrt X / 3.2) * Real.exp (n53_kappa a X) := by
        have : 0 ≤ Real.sqrt X * Real.exp (n53_kappa a X) := by positivity
        have e : 1 / 2 * 0.7 * (Real.sqrt X / 3.2) * Real.exp (n53_kappa a X) =
          0.109375 * (Real.sqrt X * Real.exp (n53_kappa a X)) := by ring
        rw [e]; linarith
    _ ≤ _ := by gcongr

/-- `1/|Π| ≤ 10·e^{−κ}/√X`. -/
lemma n63_h_Pi_inv {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℝ} (hX : 0 < X) :
    1 / ‖n53_Pi a X‖ ≤ 10 * Real.exp (-n53_kappa a X) / Real.sqrt X := by
  have h := n63_h_Pi_lower h0 h1 hX
  have hs := Real.sqrt_pos.2 hX
  have he := Real.exp_pos (n53_kappa a X)
  have hp : 0 < Real.sqrt X * Real.exp (n53_kappa a X) / 10 := by positivity
  rw [div_le_div_iff₀ (by linarith) hs, Real.exp_neg]
  have : 10 * (Real.exp (n53_kappa a X))⁻¹ * ‖n53_Pi a X‖ ≥
      10 * (Real.exp (n53_kappa a X))⁻¹ * (Real.sqrt X * Real.exp (n53_kappa a X) / 10) := by
    gcongr
  have e : 10 * (Real.exp (n53_kappa a X))⁻¹ * (Real.sqrt X * Real.exp (n53_kappa a X) / 10) =
      Real.sqrt X := by field_simp
  linarith

/-- `|1/(1 − 2z)| ≤ 1`. -/
lemma n63_h_tau_le (a : ℝ) : ‖1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ 1 := by
  have hz : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [show (2 * π * I * a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
      n63_c_norm_unit]
  have h12 : 1 ≤ ‖1 - 2 * cexp (2 * π * I * a)‖ := by
    have := norm_sub_norm_le (2 * cexp (2 * π * I * a)) 1
    rw [norm_mul, hz, Complex.norm_two, norm_one, norm_sub_rev] at this; linarith
  rw [norm_div, norm_one]
  exact div_le_one_of_le₀ h12 (by linarith)

lemma n63_h_norm_z (a : ℝ) : ‖cexp (2 * π * I * a)‖ = 1 := by
  rw [show (2 * π * I * a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring, n63_c_norm_unit]

lemma n63_h_one_sub_two_zX (a : ℝ) (X : ℕ) : ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ ≤ 3 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_pow, n63_h_norm_z, one_pow, Complex.norm_two]; norm_num

/-- Theorem 294 at natural `X`, with `z^{−X}E₀ = iPe^{−πia}I(a/b)`. -/
lemma n63_h_294 {a₁ : ℝ} (ha₁ : a₁ < n45_gamma) :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ →
      ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
        1 / (1 - 2 * cexp (2 * π * I * a)) - (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X‖ ≤
      C / X := by
  obtain ⟨X₀, C, hX₀, hC, h⟩ := n63_e_thm294 ha₁
  refine ⟨X₀, C, hX₀, hC, fun X hX a h0 h1 ↦ ?_⟩
  have hz : cexp (2 * π * I * a) ^ X ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have e : I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
        n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
      1 / (1 - 2 * cexp (2 * π * I * a)) - (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X =
      I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
          n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))) -
      1 / (1 - 2 * cexp (2 * π * I * a)) := by
    unfold n63_c_E0; field_simp; ring
  rw [e]
  exact h X hX a h0.le h1

/-- **v262 Corollary 128**: (1) for `a₁ < γ` there are `X₀`, `C` with
`|iPe^{−πia}J(a/b) − 1/(1 − 2z) − z^{−X}E₀| ≤ C/X` and `| |E₀| − |Π|T_dec | ≤ (C/X)|Π|T_dec`
(`T_dec = |W|e^{−2κ}`) for all natural `X ≥ X₀` and `0 < a ≤ a₁`; (2) for fixed `0 < a < γ`:
`|iPe^{−πia}J(a/b) − 1/(1 − 2z)| ≤ C/X` for all natural `X ≥ X₀`.

Scope: natural `X` of either parity, `x = 1/X`, the integrals of v12 at `x`; `0 < a₁` is not
needed. Proof as in the text: Theorem 294 (`n63_e_thm294`), `ρ₂` from v255 Theorem 284 (2)
(`n63_c_rho2_abs`), and for fixed `a`, `|Π|T_dec = A_a·√X·e^{−κ}` with `κ = X·Vol(a)/(2π)`.
[formalises: v262 Corollary 128] -/
theorem n63_h_cor128 {a₁ : ℝ} (ha₁ : a₁ < n45_gamma) :
    (∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ →
      ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
        1 / (1 - 2 * cexp (2 * π * I * a)) - (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X‖ ≤
        C / X ∧
      |‖n63_c_E0 a X‖ - ‖n53_Pi a X‖ * n53_Tdec a X| ≤ C / X * (‖n53_Pi a X‖ * n53_Tdec a X)) ∧
    (∀ a : ℝ, 0 < a → a < n45_gamma → ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
        1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / X) := by
  have hγ := n63_h_gamma_bounds
  obtain ⟨C₀, hC₀, hρ⟩ := n63_c_rho2_abs
  refine ⟨?_, fun a h0 h1 ↦ ?_⟩
  · obtain ⟨X₀, C, hX₀, hC, h⟩ := n63_h_294 ha₁
    refine ⟨X₀ + 1, C + C₀, by positivity, by positivity, fun X hX a h0 h1 ↦ ⟨?_, ?_⟩⟩
    · exact (h X (by linarith) a h0 h1).trans (by gcongr; linarith)
    · have hX0 : (0 : ℝ) < X := by linarith
      have hXn : 0 < X := by exact_mod_cast hX0
      refine (hρ X hXn a h0 (by linarith)).trans ?_
      have : 0 ≤ ‖n53_Pi a X‖ * n53_Tdec a X := by
        have := n63_c_Tdec_pos a X; positivity
      gcongr; linarith
  · obtain ⟨X₀, C, hX₀, hC, h⟩ := n63_h_294 (a₁ := a) h1
    have ha1 : a < 1 := by linarith
    set v := n53_Vol a
    have hv : 0 < v := n53_vv_Vol_pos h0 ha1
    set s := v / (2 * π)
    have hs : 0 < s := by positivity
    set D := ‖1 + 2 * n46_W a‖
    have hD : 0 < D := norm_pos_iff.2 (n46_one_add_two_W_ne a)
    set A := ‖1 + n46_W a‖ * Real.sqrt ‖n46_W a‖ * Real.sqrt (1 / (2 * D)) * ‖n46_W a‖
    have hA : 0 ≤ A := by positivity
    refine ⟨X₀ + 1, C + (1 + C₀) * A * (2 / s ^ 2), by positivity, by positivity,
      fun X hX ↦ ?_⟩
    have hX0 : (0 : ℝ) < X := by linarith
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    have hz : ‖(cexp (2 * π * I * a) ^ X)⁻¹‖ = 1 := by
      rw [norm_inv, norm_pow, n63_h_norm_z, one_pow, inv_one]
    -- `|Π|T_dec = A·√X·e^{−κ}`
    have hPT : ‖n53_Pi a X‖ * n53_Tdec a X = A * (Real.sqrt X * Real.exp (-n53_kappa a X)) := by
      rw [n53_norm_Pi a hX0, n53_Tdec, show X / (2 * D) = X * (1 / (2 * D)) by ring,
        Real.sqrt_mul hX0.le]
      have e : Real.exp (-(2 * n53_kappa a X)) =
          Real.exp (-n53_kappa a X) * Real.exp (-n53_kappa a X) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      have := Real.exp_pos (n53_kappa a X)
      rw [Real.exp_neg]
      field_simp
      simp only [A]
    have hk : n53_kappa a X = s * X := by
      simp only [n53_kappa, s, v]; ring
    -- `√X·e^{−sX} ≤ (2/s²)/X`
    have hexp : Real.sqrt X * Real.exp (-n53_kappa a X) ≤ 2 / s ^ 2 / X := by
      rw [hk]
      have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ s * X)
      have hsX : Real.sqrt X ≤ X := by
        have h1 : 1 ≤ Real.sqrt X := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; gcongr
        calc Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := le_mul_of_one_le_right (by linarith) h1
          _ = X := Real.mul_self_sqrt hX0.le
      have hE : (s * X) ^ 2 / 2 ≤ Real.exp (s * X) := by nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hX0]
      have hrhs : 2 / s ^ 2 * Real.exp (s * X) ≥ 2 / s ^ 2 * ((s * X) ^ 2 / 2) := by gcongr
      have e : 2 / s ^ 2 * ((s * X) ^ 2 / 2) = X * X := by field_simp
      nlinarith
    have hE0 : ‖n63_c_E0 a X‖ ≤ (1 + C₀) * (A * (2 / s ^ 2 / X)) := by
      have h2 := (abs_le.1 (hρ X hXn a h0 ha1)).2
      have hCX : C₀ / X ≤ C₀ := div_le_self hC₀ hX1
      have h3 : 0 ≤ ‖n53_Pi a X‖ * n53_Tdec a X := by
        have := n63_c_Tdec_pos a X; positivity
      calc ‖n63_c_E0 a X‖ ≤ (1 + C₀ / X) * (‖n53_Pi a X‖ * n53_Tdec a X) := by linarith
        _ ≤ (1 + C₀) * (A * (2 / s ^ 2 / X)) := by
            rw [hPT]; gcongr
    have hJ := h X (by linarith) a h0 le_rfl
    calc _ = ‖(I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
          1 / (1 - 2 * cexp (2 * π * I * a)) - (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X) +
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X‖ := by ring_nf
      _ ≤ C / X + 1 * ((1 + C₀) * (A * (2 / s ^ 2 / X))) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, hz]
          gcongr
      _ = (C + (1 + C₀) * A * (2 / s ^ 2)) / X := by ring

/-- **v262 Theorem 295**: for `a₁ < γ` there are `X₀`, `C` such that for `0 < a ≤ a₁`:
(1) even `X = 2M ≥ X₀`: `|F − Π(1 + ρ₊) − z^{−X}E₀ − 1/(1 − 2z)| ≤ C/X`;
(2) odd `X ≥ X₀`: `|S_X − Π(1 + ρ₊) − z^{−X}E₀ − (1 − 2z^X)/(1 − 2z)| ≤ C/X`;
and for all natural `X ≥ X₀`: `|ρ₊| ≤ C/X`, `| |E₀| − |Π|T_dec | ≤ (C/X)|Π|T_dec`.

Scope: `Π(1 + ρ₊) = n63_c_Rp a X`, `E₀ = n63_c_E0 a X` (so `z^{−X}E₀ = iPe^{−πia}I(a/b)`),
`S_X = n50_t282_S X`, `F` the finite sum of v22 Theorem 14 at `X = 2M`; `γ < 0.12 < 0.15`, so the
bounds on `(0, 0.15]` apply. Proof as in the text (Corollary 128, v252 Lemma P342 (2),
v255 Theorem 284).
[formalises: v262 Theorem 295] -/
theorem n63_h_thm295 {a₁ : ℝ} (ha₁ : a₁ < n45_gamma) :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0 < a → a ≤ a₁ →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) - n63_c_Rp a (2 * M) -
          (cexp (2 * π * I * a) ^ (2 * M))⁻¹ * n63_c_E0 a (2 * M) -
          1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / (2 * M : ℕ)) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ →
        ‖n50_t282_S X (cexp (2 * π * I * a)) - n63_c_Rp a X -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / X) ∧
      (∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ →
        ‖n63_c_Rp a X - n53_Pi a X‖ ≤ C / X * ‖n53_Pi a X‖ ∧
        |‖n63_c_E0 a X‖ - ‖n53_Pi a X‖ * n53_Tdec a X| ≤
          C / X * (‖n53_Pi a X‖ * n53_Tdec a X)) := by
  have hγ := n63_h_gamma_bounds
  obtain ⟨⟨X₀, C, hX₀, hC, h⟩, -⟩ := n63_h_cor128 ha₁
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  obtain ⟨C₄, -, h284⟩ := n63_c_t284
  refine ⟨X₀, 3 * C + C₀, hX₀, by positivity, fun M hX a h0 h1 ↦ ?_,
    fun X hXo hX a h0 h1 ↦ ?_, fun X hX a h0 h1 ↦ ⟨?_, ?_⟩⟩
  · have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith
    have hM : 0 < M := by
      have : 0 < 2 * M := by exact_mod_cast hX0
      omega
    rw [n63_c_F_eq hM (by linarith)]
    refine le_trans (le_of_eq ?_) ((h (2 * M) hX a h0 h1).1.trans (by gcongr; linarith))
    congr 1; ring
  · have hX0 : (0 : ℝ) < X := by linarith
    obtain ⟨⟨-, hS, -⟩, -⟩ := h284 X hXo a h0 (by linarith)
    have hz : cexp (2 * π * I * a) ^ X ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have e : n50_t282_S X (cexp (2 * π * I * a)) - n63_c_Rp a X -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) / (1 - 2 * cexp (2 * π * I * a)) =
        (1 - 2 * cexp (2 * π * I * a) ^ X) *
          (I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) -
          1 / (1 - 2 * cexp (2 * π * I * a)) - (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X) := by
      rw [hS]; unfold n63_c_EJ; field_simp; ring
    rw [e, norm_mul]
    calc _ ≤ 3 * (C / X) := by
          gcongr
          · exact n63_h_one_sub_two_zX a X
          · exact (h X hX a h0 h1).1
      _ ≤ (3 * C + C₀) / X := by rw [mul_div_assoc']; gcongr; linarith
  · have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    refine ((h2 X hXn a h0 (by linarith)).2.2 (by linarith)).trans ?_
    gcongr; linarith
  · refine (h X hX a h0 h1).2.trans ?_
    have hX0 : (0 : ℝ) < X := by linarith
    have : 0 ≤ ‖n53_Pi a X‖ * n53_Tdec a X := by
      have := n63_c_Tdec_pos a X; positivity
    gcongr; linarith

/-- The relative form of a three-term formula. -/
lemma n63_h_rel {Y R E τ PV : ℂ} {C T q X : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hX : 1 ≤ X) (hPV : PV ≠ 0) (herr : ‖Y - R - E - τ‖ ≤ C / X)
    (hR : ‖R - PV‖ ≤ C / X * ‖PV‖) (hE : ‖E‖ ≤ (1 + C) * T * ‖PV‖) (hτ : ‖τ‖ ≤ 3)
    (hinv : 1 / ‖PV‖ ≤ 10 * q / Real.sqrt X) :
    ‖Y / PV - 1 - (R / PV - 1) - E / PV - τ / PV‖ ≤ 10 * C * q / (X * Real.sqrt X) ∧
    ‖Y / PV - 1‖ ≤ (12 * C + 31) * (1 / X + T + q / Real.sqrt X) := by
  have hX0 : 0 < X := by linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hs1 : 1 ≤ Real.sqrt X := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; gcongr
  have hPn := norm_pos_iff.2 hPV
  have e1 : Y / PV - 1 - (R / PV - 1) - E / PV - τ / PV = (Y - R - E - τ) / PV := by
    field_simp; ring
  have h1 : ‖(Y - R - E - τ) / PV‖ ≤ 10 * C * q / (X * Real.sqrt X) := by
    rw [norm_div, div_eq_mul_one_div]
    calc ‖Y - R - E - τ‖ * (1 / ‖PV‖) ≤ C / X * (10 * q / Real.sqrt X) := by gcongr
      _ = 10 * C * q / (X * Real.sqrt X) := by field_simp
  refine ⟨e1 ▸ h1, ?_⟩
  have hRr : ‖R / PV - 1‖ ≤ C / X := by
    rw [div_sub_one hPV, norm_div, div_le_iff₀ hPn]; exact hR
  have hEr : ‖E / PV‖ ≤ (1 + C) * T := by
    rw [norm_div, div_le_iff₀ hPn]; exact hE
  have hτr : ‖τ / PV‖ ≤ 30 * q / Real.sqrt X := by
    rw [norm_div, div_eq_mul_one_div]
    calc ‖τ‖ * (1 / ‖PV‖) ≤ 3 * (10 * q / Real.sqrt X) := by gcongr
      _ = 30 * q / Real.sqrt X := by ring
  have h1' : 10 * C * q / (X * Real.sqrt X) ≤ 10 * C * q / Real.sqrt X := by
    gcongr; nlinarith
  have e2 : Y / PV - 1 = (R / PV - 1) + E / PV + τ / PV + (Y - R - E - τ) / PV := by
    rw [← e1]; ring
  rw [e2]
  have hqs : 0 ≤ q / Real.sqrt X := by positivity
  have hX1 : 0 ≤ 1 / X := by positivity
  calc ‖(R / PV - 1) + E / PV + τ / PV + (Y - R - E - τ) / PV‖
      ≤ ‖R / PV - 1‖ + ‖E / PV‖ + ‖τ / PV‖ + ‖(Y - R - E - τ) / PV‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ C / X + (1 + C) * T + 30 * q / Real.sqrt X + 10 * C * q / Real.sqrt X := by
        linarith
    _ = C * (1 / X) + (1 + C) * T + (30 + 10 * C) * (q / Real.sqrt X) := by ring
    _ ≤ (12 * C + 31) * (1 / X) + (12 * C + 31) * T + (12 * C + 31) * (q / Real.sqrt X) := by
        have a1 := mul_le_mul_of_nonneg_right (by linarith : C ≤ 12 * C + 31) hX1
        have a2 := mul_le_mul_of_nonneg_right (by linarith : 1 + C ≤ 12 * C + 31) hT
        have a3 := mul_le_mul_of_nonneg_right (by linarith : 30 + 10 * C ≤ 12 * C + 31) hqs
        linarith
    _ = _ := by ring

/-- The crossover point `a = c/X`, `c = log X/(2·log φ) + u`. -/
def n63_h_ac (u : ℝ) (X : ℕ) : ℝ := (Real.log X / (2 * Real.log φ) + u) / X

/-- `log X ≤ 2√X`. -/
lemma n63_h_log_le {X : ℝ} (hX : 0 < X) : Real.log X ≤ 2 * Real.sqrt X := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hX)
  rw [Real.log_sqrt hX.le] at h
  linarith

/-- The position of `c = log X/(2l) + u` for large `X` (`l = log φ`). -/
lemma n63_h_cpos {a₁ l U u X : ℝ} (ha₀ : 0 < a₁) (hl : 0 < l) (hU : 0 ≤ U) (hu : |u| ≤ U)
    (h1 : Real.exp (2 * l * (U + 1)) ≤ X) (h2 : 4 / (l * a₁) ^ 2 ≤ X) (h3 : 2 * U / a₁ ≤ X) :
    1 ≤ Real.log X / (2 * l) + u ∧ Real.log X / (2 * l) + u ≤ Real.sqrt X / l + U ∧
      Real.sqrt X / l + U ≤ a₁ * X := by
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) h1
  have hsX := Real.sqrt_pos.2 hX0
  have hu1 := (abs_le.1 hu).1
  have hu2 := (abs_le.1 hu).2
  refine ⟨?_, ?_, ?_⟩
  · have hlog1 : 2 * l * (U + 1) ≤ Real.log X := by
      rw [← Real.exp_le_exp, Real.exp_log hX0]; exact h1
    have : U + 1 ≤ Real.log X / (2 * l) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · have hlogs := n63_h_log_le hX0
    have : Real.log X / (2 * l) ≤ Real.sqrt X / l := by
      rw [div_le_div_iff₀ (by positivity) hl]; nlinarith
    linarith
  · have hsq : 2 / (l * a₁) ≤ Real.sqrt X := by
      rw [show 2 / (l * a₁) = Real.sqrt ((2 / (l * a₁)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      gcongr
      have : (2 / (l * a₁)) ^ 2 = 4 / (l * a₁) ^ 2 := by ring
      linarith
    have hXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
    have hq : 2 ≤ l * a₁ * Real.sqrt X := by
      rw [div_le_iff₀ (by positivity)] at hsq; linarith
    have h4 := mul_le_mul_of_nonneg_right hq hsX.le
    have h5 : l * a₁ * Real.sqrt X * Real.sqrt X = l * a₁ * X := by rw [mul_assoc, hXX]
    have h6 : Real.sqrt X / l ≤ a₁ * X / 2 := by rw [div_le_iff₀ hl]; linarith
    have h7 : U ≤ a₁ * X / 2 := by rw [div_le_iff₀ ha₀] at h3; linarith
    linarith

/-- `T_dec(c/X, X) ≤ φ^{1+2U}·e^{k(2/l² + 2U²)}/X` for `c = log X/(2l) + u` in the crossover. -/
lemma n63_h_Tdec_cross {U u X : ℝ} (hU : 0 ≤ U) (hu : |u| ≤ U) (hX1 : 1 ≤ X)
    (hc1 : 1 ≤ Real.log X / (2 * Real.log φ) + u)
    (hc2 : Real.log X / (2 * Real.log φ) + u ≤ Real.sqrt X / Real.log φ + U)
    (hcX : Real.log X / (2 * Real.log φ) + u < X) :
    n53_Tdec ((Real.log X / (2 * Real.log φ) + u) / X) X ≤
      φ ^ (1 + 2 * U) * Real.exp (4 * π / 3 * (2 / Real.log φ ^ 2 + 2 * U ^ 2)) / X := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  have hl : 0 < Real.log φ := Real.log_pos hφ1
  have hX0 : 0 < X := by linarith
  generalize hcd : Real.log X / (2 * Real.log φ) + u = c at hc1 hc2 hcX
  generalize hld : Real.log φ = l at hl hc2 hcd
  have hT := (n63_d_Tdec_bounds (by linarith : 0 < c) hX0 hcX).2
  have hcc : c ^ 2 / X ≤ 2 / l ^ 2 + 2 * U ^ 2 := by
    rw [div_le_iff₀ hX0]
    have h1 : c ^ 2 ≤ (Real.sqrt X / l + U) ^ 2 := by gcongr
    have h2 : (Real.sqrt X / l + U) ^ 2 ≤ 2 * (Real.sqrt X / l) ^ 2 + 2 * U ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt X / l - U)]
    have h3 : (Real.sqrt X / l) ^ 2 = X / l ^ 2 := by
      rw [div_pow, Real.sq_sqrt hX0.le]
    have h4 : 2 * U ^ 2 ≤ 2 * U ^ 2 * X := by nlinarith [sq_nonneg U]
    have h5 : 2 * (X / l ^ 2) = 2 / l ^ 2 * X := by ring
    nlinarith
  have hEb : Real.exp (4 * π / 3 * c ^ 2 / X) ≤ Real.exp (4 * π / 3 * (2 / l ^ 2 + 2 * U ^ 2)) := by
    have h1 : 4 * π / 3 * c ^ 2 / X = 4 * π / 3 * (c ^ 2 / X) := by ring
    rw [h1]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcc (by positivity))
  have hcl : l * c = Real.log X / 2 + l * u := by
    rw [← hcd]; field_simp
  have hpow : φ ^ (1 - 2 * c) = φ ^ (1 - 2 * u) / X := by
    rw [Real.rpow_def_of_pos hφ0, Real.rpow_def_of_pos hφ0, hld,
      show l * (1 - 2 * c) = l * (1 - 2 * u) - Real.log X by linear_combination (-2) * hcl,
      Real.exp_sub, Real.exp_log hX0]
  have hpu : φ ^ (1 - 2 * u) ≤ φ ^ (1 + 2 * U) :=
    Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith [(abs_le.1 hu).1])
  calc n53_Tdec (c / X) X ≤ φ ^ (1 - 2 * c) * Real.exp (4 * π / 3 * c ^ 2 / X) := hT
    _ ≤ φ ^ (1 + 2 * U) / X * Real.exp (4 * π / 3 * (2 / l ^ 2 + 2 * U ^ 2)) := by
        rw [hpow]; gcongr
    _ = _ := by ring

/-- `e^{−κ} ≤ (2B)^{1/2}/√X` if `T_dec ≤ B/X`. -/
lemma n63_h_kappa_of_T {a X B : ℝ} (hX : 0 < X) (hB : 0 ≤ B) (h : n53_Tdec a X ≤ B / X) :
    Real.exp (-n53_kappa a X) ≤ Real.sqrt (2 * B) / Real.sqrt X := by
  have hW := n53_l_norm_W_ge a
  have h2 : Real.exp (-n53_kappa a X) ^ 2 ≤ 2 * B / X := by
    rw [← Real.exp_nat_mul]
    have e : ((2 : ℕ) : ℝ) * -n53_kappa a X = -(2 * n53_kappa a X) := by push_cast; ring
    rw [e]
    unfold n53_Tdec at h
    have he := Real.exp_pos (-(2 * n53_kappa a X))
    rw [mul_div_assoc]
    nlinarith
  rw [← Real.sqrt_div' _ hX.le, Real.le_sqrt (Real.exp_pos _).le (by positivity)]
  exact h2

/-- In the crossover: `a ∈ (0, a₁]`, `T_dec ≤ B/X` and `e^{−κ} ≤ (2B)^{1/2}/√X`. -/
lemma n63_h_cross_bounds {a₁ : ℝ} (ha₀ : 0 < a₁) (ha₁ : a₁ < 1) {U : ℝ} (hU : 0 ≤ U) :
    ∃ X₁ B : ℝ, 0 < X₁ ∧ 0 < B ∧ ∀ X : ℕ, X₁ ≤ X → ∀ u : ℝ, |u| ≤ U →
      (0 < n63_h_ac u X ∧ n63_h_ac u X ≤ a₁) ∧ n53_Tdec (n63_h_ac u X) X ≤ B / X ∧
      Real.exp (-n53_kappa (n63_h_ac u X) X) ≤ Real.sqrt (2 * B) / Real.sqrt X := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hl : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hB : 0 < φ ^ (1 + 2 * U) * Real.exp (4 * π / 3 * (2 / Real.log φ ^ 2 + 2 * U ^ 2)) := by
    have := Real.rpow_pos_of_pos hφ0 (1 + 2 * U); positivity
  refine ⟨Real.exp (2 * Real.log φ * (U + 1)) + 4 / (Real.log φ * a₁) ^ 2 + 2 * U / a₁ + 1,
    _, by positivity, hB, fun X hX u hu ↦ ?_⟩
  have p1 : 0 ≤ 4 / (Real.log φ * a₁) ^ 2 := by positivity
  have p2 : 0 ≤ 2 * U / a₁ := by positivity
  have p3 := Real.exp_pos (2 * Real.log φ * (U + 1))
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨c1, c2, c3⟩ := n63_h_cpos (X := (X : ℝ)) ha₀ hl hU hu (by linarith) (by linarith)
    (by linarith)
  have hcX : Real.log X / (2 * Real.log φ) + u < X := by nlinarith
  have hT := n63_h_Tdec_cross hU hu (by linarith) c1 c2 hcX
  have hac : n63_h_ac u X = (Real.log X / (2 * Real.log φ) + u) / X := rfl
  rw [hac]
  refine ⟨⟨div_pos (by linarith) hX0, by rw [div_le_iff₀ hX0]; linarith⟩, hT,
    n63_h_kappa_of_T hX0 hB.le hT⟩

/-- `X/|Π| = (X·T_dec)^{1/2}·(2|1 + 2W|)^{1/2}/(|1 + W|·|W|)`. -/
lemma n63_h_X_div_Pi (a : ℝ) {X : ℝ} (hX : 0 < X) :
    X / ‖n53_Pi a X‖ = Real.sqrt (X * n53_Tdec a X) * Real.sqrt (2 * ‖1 + 2 * n46_W a‖) /
      (‖1 + n46_W a‖ * ‖n46_W a‖) := by
  have hW0 : 0 < ‖n46_W a‖ := by linarith [n53_l_norm_W_ge a]
  have hWn := n46_norm_W_mul a
  have h1W : 0 < ‖1 + n46_W a‖ := by
    by_contra h; push Not at h
    have : ‖1 + n46_W a‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hWn; exact zero_ne_one hWn
  have hD : 0 < ‖1 + 2 * n46_W a‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have hT : n53_Tdec a X = ‖n46_W a‖ * Real.exp (-n53_kappa a X) ^ 2 := by
    rw [n53_Tdec, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hsT : Real.sqrt (X * n53_Tdec a X) =
      Real.sqrt X * Real.sqrt ‖n46_W a‖ * Real.exp (-n53_kappa a X) := by
    rw [hT, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_mul hX.le]
  rw [n53_norm_Pi a hX, hsT, Real.sqrt_div' _ (by positivity), Real.exp_neg]
  have hsX := Real.sqrt_pos.2 hX
  have hsW := Real.sqrt_pos.2 hW0
  have hs2 := Real.sqrt_pos.2 (by positivity : 0 < 2 * ‖1 + 2 * n46_W a‖)
  have hXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX.le
  have hWW : Real.sqrt ‖n46_W a‖ * Real.sqrt ‖n46_W a‖ = ‖n46_W a‖ := Real.mul_self_sqrt hW0.le
  have he := Real.exp_pos (n53_kappa a X)
  generalize Real.exp (n53_kappa a X) = E at *
  generalize Real.sqrt X = sx at *
  generalize Real.sqrt ‖n46_W a‖ = sw at *
  generalize Real.sqrt (2 * ‖1 + 2 * n46_W a‖) = sd at *
  rw [← hXX, ← hWW]
  field_simp

/-- The leading orders in the crossover: `X·T_dec → φ^{1−2u}`, `X/|Π| → κ_e·φ^{1−u}`. -/
lemma n63_h_cross_lim (u : ℝ) :
    Tendsto (fun X : ℕ ↦ (X : ℝ) * n53_Tdec (n63_h_ac u X) X) atTop (𝓝 (φ ^ (1 - 2 * u))) ∧
    Tendsto (fun X : ℕ ↦ (X : ℝ) / ‖n53_Pi (n63_h_ac u X) X‖) atTop
      (𝓝 (Real.sqrt (2 * √5 / φ) * φ ^ (1 - u))) := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  set l := Real.log φ
  have hl : 0 < l := Real.log_pos hφ1
  set k := 4 * π / 3
  -- `c_X = log X/(2l) + u`; `c_X²/X → 0`
  have hlog2 : Tendsto (fun X : ℕ ↦ Real.log X ^ 2 / X) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine h.congr fun X ↦ ?_
    simp
  have hinv : Tendsto (fun X : ℕ ↦ (1 : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc2 : Tendsto (fun X : ℕ ↦ (Real.log X / (2 * l) + u) ^ 2 / X) atTop (𝓝 0) := by
    have e : ∀ X : ℕ, (Real.log X / (2 * l) + u) ^ 2 / X =
        1 / (4 * l ^ 2) * (Real.log X ^ 2 / X) + u / l * (Real.log X / X) + u ^ 2 * (1 / X) := by
      intro X; field_simp; ring
    have hlog1 : Tendsto (fun X : ℕ ↦ Real.log X / X) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      refine h.congr fun X ↦ ?_
      simp
    simp_rw [e]
    have := ((hlog2.const_mul (1 / (4 * l ^ 2))).add (hlog1.const_mul (u / l))).add
      (hinv.const_mul (u ^ 2))
    simpa using this
  -- eventually `c_X ≥ 1`, `c_X < X`
  have hev : ∀ᶠ X : ℕ in atTop, 1 ≤ (X : ℝ) ∧ 1 ≤ Real.log X / (2 * l) + u ∧
      Real.log X / (2 * l) + u < X := by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * l * (|u| + 1)) + 4 / (l * (1 / 2)) ^ 2 +
      2 * |u| / (1 / 2) + 1)
    filter_upwards [eventually_ge_atTop N] with X hX
    have hXN : (N : ℝ) ≤ X := by exact_mod_cast hX
    have p1 : 0 ≤ 4 / (l * (1 / 2)) ^ 2 := by positivity
    have p2 : 0 ≤ 2 * |u| / (1 / 2) := by positivity
    have p3 := Real.exp_pos (2 * l * (|u| + 1))
    obtain ⟨c1, -, c3⟩ := n63_h_cpos (X := (X : ℝ)) (a₁ := 1 / 2) (by norm_num) hl
      (abs_nonneg u) le_rfl (by linarith) (by linarith) (by linarith)
    have c2 := (n63_h_cpos (X := (X : ℝ)) (a₁ := 1 / 2) (by norm_num) hl
      (abs_nonneg u) le_rfl (by linarith) (by linarith) (by linarith)).2.1
    have hX0 : (0 : ℝ) < X := by linarith
    exact ⟨by linarith, c1, by nlinarith⟩
  -- `X·T_dec → φ^{1−2u}`
  have hT : Tendsto (fun X : ℕ ↦ (X : ℝ) * n53_Tdec (n63_h_ac u X) X) atTop
      (𝓝 (φ ^ (1 - 2 * u))) := by
    have hup : Tendsto (fun X : ℕ ↦ φ ^ (1 - 2 * u) *
        Real.exp (k * ((Real.log X / (2 * l) + u) ^ 2 / X))) atTop (𝓝 (φ ^ (1 - 2 * u))) := by
      have := ((Real.continuous_exp.tendsto _).comp (hc2.const_mul k)).const_mul
        (φ ^ (1 - 2 * u))
      simpa using this
    have hlow : Tendsto (fun X : ℕ ↦ φ ^ (1 - 2 * u) *
        Real.exp (-(k * ((Real.log X / (2 * l) + u) ^ 2 / X)))) atTop
        (𝓝 (φ ^ (1 - 2 * u))) := by
      have := ((Real.continuous_exp.tendsto _).comp (hc2.const_mul k).neg).const_mul
        (φ ^ (1 - 2 * u))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hev] with X ⟨hX1, hc1, hcX⟩
      have hX0 : (0 : ℝ) < X := by linarith
      have hb := (n63_d_Tdec_bounds (by linarith) hX0 hcX).1
      have hcl : l * (Real.log X / (2 * l) + u) = Real.log X / 2 + l * u := by field_simp
      have hpow : φ ^ (1 - 2 * (Real.log X / (2 * l) + u)) = φ ^ (1 - 2 * u) / X := by
        rw [Real.rpow_def_of_pos hφ0, Real.rpow_def_of_pos hφ0,
          show l * (1 - 2 * (Real.log X / (2 * l) + u)) = l * (1 - 2 * u) - Real.log X by
            linear_combination (-2) * hcl, Real.exp_sub, Real.exp_log hX0]
      rw [hpow] at hb
      have hcc : k * (Real.log X / (2 * l) + u) / X ≤
          k * ((Real.log X / (2 * l) + u) ^ 2 / X) := by
        rw [mul_div_assoc]
        gcongr
        nlinarith
      have he : Real.exp (-(k * ((Real.log X / (2 * l) + u) ^ 2 / X))) ≤
          Real.exp (-(4 * π / 3 * (Real.log X / (2 * l) + u) / X)) := by
        apply Real.exp_le_exp.2; simp only [k] at hcc ⊢; linarith
      change _ ≤ (X : ℝ) * n53_Tdec ((Real.log X / (2 * l) + u) / X) X
      have hpos : 0 < φ ^ (1 - 2 * u) := Real.rpow_pos_of_pos hφ0 _
      calc φ ^ (1 - 2 * u) * Real.exp (-(k * ((Real.log X / (2 * l) + u) ^ 2 / X)))
          ≤ φ ^ (1 - 2 * u) * Real.exp (-(4 * π / 3 * (Real.log X / (2 * l) + u) / X)) := by
            gcongr
        _ = X * (φ ^ (1 - 2 * u) / X *
              Real.exp (-(4 * π / 3 * (Real.log X / (2 * l) + u) / X))) := by field_simp
        _ ≤ _ := by gcongr
    · filter_upwards [hev] with X ⟨hX1, hc1, hcX⟩
      have hX0 : (0 : ℝ) < X := by linarith
      have hb := (n63_d_Tdec_bounds (by linarith) hX0 hcX).2
      have hcl : l * (Real.log X / (2 * l) + u) = Real.log X / 2 + l * u := by field_simp
      have hpow : φ ^ (1 - 2 * (Real.log X / (2 * l) + u)) = φ ^ (1 - 2 * u) / X := by
        rw [Real.rpow_def_of_pos hφ0, Real.rpow_def_of_pos hφ0,
          show l * (1 - 2 * (Real.log X / (2 * l) + u)) = l * (1 - 2 * u) - Real.log X by
            linear_combination (-2) * hcl, Real.exp_sub, Real.exp_log hX0]
      rw [hpow] at hb
      change (X : ℝ) * n53_Tdec ((Real.log X / (2 * l) + u) / X) X ≤ _
      calc (X : ℝ) * n53_Tdec ((Real.log X / (2 * l) + u) / X) X
          ≤ X * (φ ^ (1 - 2 * u) / X *
              Real.exp (4 * π / 3 * (Real.log X / (2 * l) + u) ^ 2 / X)) := by gcongr
        _ = _ := by simp only [k]; field_simp
  refine ⟨hT, ?_⟩
  -- `W(a_X) → −φ`
  have ha : Tendsto (fun X : ℕ ↦ n63_h_ac u X) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hlog1 : Tendsto (fun X : ℕ ↦ Real.log X / X) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
        refine h.congr fun X ↦ ?_
        simp
      have := (hlog1.const_mul (1 / (2 * l))).add (hinv.const_mul u)
      simp only [mul_zero, add_zero] at this
      refine this.congr fun X ↦ ?_
      change _ = (Real.log X / (2 * l) + u) / X
      field_simp
    · filter_upwards [hev] with X hXc
      obtain ⟨hX1, hc1, -⟩ := hXc
      exact div_pos (by linarith) (by linarith)
  have hW := n63_d_W_tendsto_zero.comp ha
  have hn1 : Tendsto (fun X : ℕ ↦ ‖1 + n46_W (n63_h_ac u X)‖) atTop (𝓝 ‖1 + -(φ : ℂ)‖) :=
    ((tendsto_const_nhds.add hW).norm)
  have hn2 : Tendsto (fun X : ℕ ↦ ‖n46_W (n63_h_ac u X)‖) atTop (𝓝 ‖-(φ : ℂ)‖) := hW.norm
  have hn3 : Tendsto (fun X : ℕ ↦ ‖1 + 2 * n46_W (n63_h_ac u X)‖) atTop
      (𝓝 ‖1 + 2 * -(φ : ℂ)‖) := (tendsto_const_nhds.add (hW.const_mul 2)).norm
  have v1 : ‖1 + -(φ : ℂ)‖ = φ - 1 := by
    rw [show 1 + -(φ : ℂ) = ((1 - φ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have v2 : ‖-(φ : ℂ)‖ = φ := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hφ0.le]
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφd : φ = (1 + √5) / 2 := rfl
  have v3 : ‖1 + 2 * -(φ : ℂ)‖ = √5 := by
    rw [show 1 + 2 * -(φ : ℂ) = ((1 - 2 * φ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith), hφd]; ring
  rw [v1] at hn1; rw [v2] at hn2; rw [v3] at hn3
  have hden : (φ - 1) * φ ≠ 0 := by
    have : 0 < (φ - 1) * φ := by nlinarith
    exact this.ne'
  have hlim := (((Real.continuous_sqrt.tendsto _).comp hT).mul
    ((Real.continuous_sqrt.tendsto _).comp (hn3.const_mul 2))).div (hn1.mul hn2) hden
  have hval : Real.sqrt (φ ^ (1 - 2 * u)) * Real.sqrt (2 * √5) / ((φ - 1) * φ) =
      Real.sqrt (2 * √5 / φ) * φ ^ (1 - u) := by
    have hg2 : φ * φ = φ + 1 := by rw [hφd]; nlinarith
    have hφφ : (φ - 1) * φ = 1 := by linarith
    rw [hφφ, div_one, Real.sqrt_div' _ hφ0.le]
    have hsq : Real.sqrt (φ ^ (1 - 2 * u)) = φ ^ (1 - u) / Real.sqrt φ := by
      rw [eq_div_iff (Real.sqrt_pos.2 hφ0).ne', ← Real.sqrt_sq (Real.rpow_pos_of_pos hφ0
        (1 - u)).le, ← Real.sqrt_mul (Real.rpow_pos_of_pos hφ0 _).le, ← Real.rpow_natCast,
        ← Real.rpow_mul hφ0.le, ← Real.rpow_add_one hφ0.ne']
      congr 2; push_cast; ring
    rw [hsq]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with X hXc
  obtain ⟨hX1, -, -⟩ := hXc
  rw [n63_h_X_div_Pi _ (by linarith)]
  rfl

/-- **v262 Corollary 129**: for `0 < a₁ < γ` there are `X₀`, `C` such that, with `Y = F` at
even `X = 2M ≥ X₀` (`τ = 1/(1 − 2z)`) and `Y = S_X` at odd `X ≥ X₀` (`τ = (1 − 2z^X)/(1 − 2z)`),
for all `0 < a ≤ a₁`:
(1) `|Y/Π − 1 − ρ₊ − z^{−X}E₀/Π − τ/Π| ≤ C·e^{−κ}/(X·√X)`;
(2) `|Y/Π − 1| ≤ C·(1/X + |W|e^{−2κ} + e^{−κ}/√X)`;
(3) at `a = c/X`, `c = log X/(2·log φ) + u` (`n63_h_ac u X`): for `|u| ≤ U` and `X ≥ X₁(U)`,
`a ∈ (0, a₁]` and `|ρ₊|`, `|z^{−X}E₀/Π|`, `3/|Π|` are `≤ K/X`, with
`| |z^{−X}E₀/Π| − |W|e^{−2κ} | ≤ (K/X)|W|e^{−2κ}`; and for fixed `u`, `X·|W|e^{−2κ} → φ^{1−2u}`,
`X/|Π| → κ_e·φ^{1−u}`, `κ_e = (2√5/φ)^{1/2}`.

Scope: notation of `n63_h_thm295`; `ρ₊ = Π(1 + ρ₊)/Π − 1` with `Π(1 + ρ₊) = n63_c_Rp a X`;
`|τ| ≤ 3` gives the bound `|τ/Π| ≤ 3/|Π|` of (3). The leading orders of (3), stated in the text
with `≈`, are formalised as limits for fixed `u` (no rate).
[formalises: v262 Corollary 129] -/
theorem n63_h_cor129 {a₁ : ℝ} (ha₀ : 0 < a₁) (ha₁ : a₁ < n45_gamma) :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0 < a → a ≤ a₁ →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi a (2 * M : ℕ) - 1 -
          (n63_c_Rp a (2 * M) / n53_Pi a (2 * M : ℕ) - 1) -
          (cexp (2 * π * I * a) ^ (2 * M))⁻¹ * n63_c_E0 a (2 * M) / n53_Pi a (2 * M : ℕ) -
          1 / (1 - 2 * cexp (2 * π * I * a)) / n53_Pi a (2 * M : ℕ)‖ ≤
          C * Real.exp (-n53_kappa a (2 * M : ℕ)) /
            ((2 * M : ℕ) * Real.sqrt (2 * M : ℕ)) ∧
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi a (2 * M : ℕ) - 1‖ ≤
          C * (1 / (2 * M : ℕ) + n53_Tdec a (2 * M : ℕ) +
            Real.exp (-n53_kappa a (2 * M : ℕ)) / Real.sqrt (2 * M : ℕ))) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ →
        ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1 -
          (n63_c_Rp a X / n53_Pi a X - 1) -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X / n53_Pi a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) / (1 - 2 * cexp (2 * π * I * a)) / n53_Pi a X‖ ≤
          C * Real.exp (-n53_kappa a X) / (X * Real.sqrt X) ∧
        ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
          C * (1 / X + n53_Tdec a X + Real.exp (-n53_kappa a X) / Real.sqrt X)) ∧
      (∀ U : ℝ, 0 ≤ U → ∃ X₁ K : ℝ, 0 < X₁ ∧ 0 < K ∧ ∀ X : ℕ, X₁ ≤ X → ∀ u : ℝ, |u| ≤ U →
        (0 < n63_h_ac u X ∧ n63_h_ac u X ≤ a₁) ∧
        ‖n63_c_Rp (n63_h_ac u X) X / n53_Pi (n63_h_ac u X) X - 1‖ ≤ K / X ∧
        ‖(cexp (2 * π * I * n63_h_ac u X) ^ X)⁻¹ * n63_c_E0 (n63_h_ac u X) X /
          n53_Pi (n63_h_ac u X) X‖ ≤ K / X ∧
        |‖(cexp (2 * π * I * n63_h_ac u X) ^ X)⁻¹ * n63_c_E0 (n63_h_ac u X) X /
          n53_Pi (n63_h_ac u X) X‖ - n53_Tdec (n63_h_ac u X) X| ≤
          K / X * n53_Tdec (n63_h_ac u X) X ∧
        3 / ‖n53_Pi (n63_h_ac u X) X‖ ≤ K / X) ∧
      (∀ u : ℝ,
        Tendsto (fun X : ℕ ↦ (X : ℝ) * n53_Tdec (n63_h_ac u X) X) atTop
          (𝓝 (φ ^ (1 - 2 * u))) ∧
        Tendsto (fun X : ℕ ↦ (X : ℝ) / ‖n53_Pi (n63_h_ac u X) X‖) atTop
          (𝓝 (Real.sqrt (2 * √5 / φ) * φ ^ (1 - u)))) := by
  have hγ := n63_h_gamma_bounds
  obtain ⟨X₀, C, hX₀, hC, hE, hO, hB⟩ := n63_h_thm295 ha₁
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  obtain ⟨C₂, hC₂, hρ2⟩ := n63_h_E0_div
  -- the common step
  have step : ∀ X : ℕ, X₀ + 1 ≤ X → ∀ a : ℝ, 0 < a → a ≤ a₁ → ∀ Y τ : ℂ, ‖τ‖ ≤ 3 →
      ‖Y - n63_c_Rp a X - (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X - τ‖ ≤ C / X →
      ‖Y / n53_Pi a X - 1 - (n63_c_Rp a X / n53_Pi a X - 1) -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X / n53_Pi a X - τ / n53_Pi a X‖ ≤
        (12 * C + 31) * Real.exp (-n53_kappa a X) / (X * Real.sqrt X) ∧
      ‖Y / n53_Pi a X - 1‖ ≤
        (12 * C + 31) * (1 / X + n53_Tdec a X + Real.exp (-n53_kappa a X) / Real.sqrt X) := by
    intro X hX a h0 h1 Y τ hτ herr
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hX0 : (0 : ℝ) < X := by linarith
    have ha1 : a < 1 := by linarith
    obtain ⟨hR, hE0⟩ := hB X (by linarith) a h0 h1
    have hPm := n53_Pi_ne h0 ha1 hX0
    have hz : ‖(cexp (2 * π * I * a) ^ X)⁻¹‖ = 1 := by
      rw [norm_inv, norm_pow, n63_h_norm_z, one_pow, inv_one]
    have hEn : ‖(cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X‖ ≤
        (1 + C) * n53_Tdec a X * ‖n53_Pi a X‖ := by
      rw [norm_mul, hz, one_mul]
      have := (abs_le.1 hE0).2
      have hCX : C / X ≤ C := div_le_self hC.le hX1
      have : 0 ≤ ‖n53_Pi a X‖ * n53_Tdec a X := by
        have := n63_c_Tdec_pos a X; positivity
      nlinarith
    obtain ⟨r1, r2⟩ := n63_h_rel hC.le (n63_c_Tdec_pos a X).le (Real.exp_pos _).le hX1 hPm
      herr hR hEn hτ (n63_h_Pi_inv h0 ha1 hX0)
    refine ⟨r1.trans ?_, ?_⟩
    · have : 0 ≤ Real.exp (-n53_kappa a X) / (X * Real.sqrt X) := by positivity
      rw [mul_div_assoc, mul_div_assoc]
      gcongr; linarith
    · simpa [mul_div_assoc] using r2
  refine ⟨X₀ + 1, 12 * C + 31, by positivity, by positivity, fun M hX a h0 h1 ↦ ?_,
    fun X hXo hX a h0 h1 ↦ ?_, fun U hU ↦ ?_, fun u ↦ n63_h_cross_lim u⟩
  · have := step (2 * M) hX a h0 h1 _ _ (by linarith [n63_h_tau_le a])
      (hE M (by linarith) a h0 h1)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
  · have hτ : ‖(1 - 2 * cexp (2 * π * I * a) ^ X) / (1 - 2 * cexp (2 * π * I * a))‖ ≤ 3 := by
      rw [div_eq_mul_one_div, norm_mul]
      have := n63_h_tau_le a
      have := n63_h_one_sub_two_zX a X
      nlinarith [norm_nonneg (1 - 2 * cexp (2 * π * I * a) ^ X),
        norm_nonneg (1 / (1 - 2 * cexp (2 * π * I * a)))]
    exact step X hX a h0 h1 _ _ hτ (hO X hXo (by linarith) a h0 h1)
  · obtain ⟨X₁, B, hX₁, hB0, hcb⟩ := n63_h_cross_bounds ha₀ (by linarith) hU
    refine ⟨X₁ + 1, C₀ + C₂ + (1 + C₂) * B + 30 * Real.sqrt (2 * B), by positivity,
      by positivity, fun X hX u hu ↦ ?_⟩
    obtain ⟨⟨ha0, ha1⟩, hT, hk⟩ := hcb X (by linarith) u hu
    set a := n63_h_ac u X
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    have ha1' : a < 1 := by linarith
    have hPm := n53_Pi_ne ha0 ha1' hX0
    have hPn := norm_pos_iff.2 hPm
    have hz : ‖(cexp (2 * π * I * a) ^ X)⁻¹‖ = 1 := by
      rw [norm_inv, norm_pow, n63_h_norm_z, one_pow, inv_one]
    have hEq : ‖(cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X / n53_Pi a X‖ =
        ‖n63_c_E0 a X / n53_Pi a X‖ := by
      rw [mul_div_assoc, norm_mul, hz, one_mul]
    have hr2 := hρ2 X hXn a ha0 ha1'
    have hT0 := (n63_c_Tdec_pos a X).le
    set K := C₀ + C₂ + (1 + C₂) * B + 30 * Real.sqrt (2 * B)
    have hsB : 0 ≤ Real.sqrt (2 * B) := Real.sqrt_nonneg _
    refine ⟨⟨ha0, ha1⟩, ?_, ?_, ?_, ?_⟩
    · have hρ := (h2 X hXn a ha0 ha1').2.2 (by linarith)
      rw [div_sub_one hPm, norm_div, div_le_iff₀ hPn]
      refine hρ.trans ?_
      gcongr; simp only [K]; nlinarith
    · rw [hEq]
      have h3 := (abs_le.1 hr2).2
      have hCX : C₂ / X ≤ C₂ := div_le_self hC₂ hX1
      calc ‖n63_c_E0 a X / n53_Pi a X‖ ≤ (1 + C₂) * n53_Tdec a X := by nlinarith
        _ ≤ (1 + C₂) * (B / X) := by gcongr
        _ = (1 + C₂) * B / X := by ring
        _ ≤ K / X := by gcongr; simp only [K]; nlinarith
    · rw [hEq]
      refine hr2.trans ?_
      gcongr; simp only [K]; nlinarith
    · have hi := n63_h_Pi_inv ha0 ha1' hX0
      have hsX := Real.sqrt_pos.2 hX0
      have hXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
      calc 3 / ‖n53_Pi a X‖ = 3 * (1 / ‖n53_Pi a X‖) := by ring
        _ ≤ 3 * (10 * Real.exp (-n53_kappa a X) / Real.sqrt X) := by gcongr
        _ ≤ 3 * (10 * (Real.sqrt (2 * B) / Real.sqrt X) / Real.sqrt X) := by gcongr
        _ = 30 * Real.sqrt (2 * B) / (Real.sqrt X * Real.sqrt X) := by field_simp; ring
        _ = 30 * Real.sqrt (2 * B) / X := by rw [hXX]
        _ ≤ K / X := by gcongr; simp only [K]; nlinarith

end MockTheta.N63
