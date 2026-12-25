module

public import MockTheta.N63HCross
import Mathlib.Tactic

/-!
# v263 Theorem 297, Corollaries 130 and 131: the other side of `z = 1` and the whole circle

Notation of `N63HCross`: natural `X`, `x = 1/X`, `z = e^{2πia}`, `P = n33_P x`, `J` the kernel
integral of v12 at `x`, `Π = n53_Pi a X`, `κ = n53_kappa a X`, `T_dec = |W|e^{−2κ}`,
`E = E₀ = n63_c_E0 a X = iPe^{−πia}z^X I(a/b)`, `Π(1 + ρ₁) = n63_c_R1 a X`,
`Π(1 + ρ₊) = n63_c_Rp a X`, `S_X = n50_t282_S X`, `F` the finite sum of v22 Theorem 14 at
`X = 2M`.

* `n63_h_thm297` (tagged): the three-term formulas on `[0.15, 1)`;
* `n63_h_cor130` (tagged): `|Y/Π − 1| ≤ C(1/X + T_dec + X^{−1/2}e^{−κ})` on all of `(0, 1)`;
* `n63_h_cor131` (tagged): the layer `a = 1 − c/X`.
-/

@[expose] public section

open Complex Set Finset
open scoped Real goldenRatio QTheory

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N47 MockTheta.N50 MockTheta.N53

lemma n63_h_exp_even (M : ℕ) : cexp (-(π * I * ((2 * M : ℕ) : ℂ))) = 1 := by
  rw [show -(π * I * ((2 * M : ℕ) : ℂ)) = ((-(M : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- At even `X = 2M`: `F = Π(1 + ρ₁) + E₀ + iPe^{−πia}J(a/b)`. -/
lemma n63_h_F_eq_R1 {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : a ≤ 1) :
    ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      n63_c_R1 a (2 * M) + n63_c_E0 a (2 * M) + I * n33_P (n46_xX (2 * M)) *
        cexp (-(π * I * a)) * n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M))) := by
  rw [n63_c_F_eq hM ha, n63_c_R1_eq (by omega) a]
  rw [n63_h_exp_even M]; ring

/-- **v263 Theorem 297**: there are `X₀`, `C` such that for `0.15 ≤ a < 1`:
(1) even `X = 2M ≥ X₀`: `|F − Π(1 + ρ₁) − E − 1/(1 − 2z)| ≤ C/X`;
(2) odd `X ≥ X₀`: `|S_X − Π(1 + ρ₁) − E − (1 − 2z^X)/(1 − 2z)| ≤ C/X`;
and for all natural `X ≥ X₀`: `|ρ₁| ≤ C/X`, `| |E| − |Π|T_dec | ≤ (C/X)|Π|T_dec`.

Scope: `Π(1 + ρ₁) = n63_c_R1 a X`, `E = n63_c_E0 a X`, `S_X = n50_t282_S X`, `F` the finite sum
of v22 Theorem 14 at `X = 2M` (the decomposition at even `X` from v252 Lemma P342 (2) and
`Π(1 + ρ₊) = Π(1 + ρ₁) + E` at even `X`). Proof as in the text (Theorem 296 with `a₁ = 0.15`,
v255 Theorem 284).
[formalises: v263 Theorem 297] -/
theorem n63_h_thm297 :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0.15 ≤ a → a < 1 →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) - n63_c_R1 a (2 * M) - n63_c_E0 a (2 * M) -
          1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / (2 * M : ℕ)) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0.15 ≤ a → a < 1 →
        ‖n50_t282_S X (cexp (2 * π * I * a)) - n63_c_R1 a X - n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / X) ∧
      (∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0.15 ≤ a → a < 1 →
        ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C / X * ‖n53_Pi a X‖ ∧
        |‖n63_c_E0 a X‖ - ‖n53_Pi a X‖ * n53_Tdec a X| ≤
          C / X * (‖n53_Pi a X‖ * n53_Tdec a X)) := by
  obtain ⟨X₀, C, hX₀, hC, h⟩ := n63_e_thm296 (a₁ := 0.15) (by norm_num)
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  obtain ⟨C₄, -, h284⟩ := n63_c_t284
  obtain ⟨C₂, hC₂, hρ⟩ := n63_c_rho2_abs
  refine ⟨X₀, 3 * C + C₀ + C₂, hX₀, by positivity, fun M hX a h0 h1 ↦ ?_,
    fun X hXo hX a h0 h1 ↦ ?_, fun X hX a h0 h1 ↦ ⟨?_, ?_⟩⟩
  · have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith
    have hM : 0 < M := by
      have : 0 < 2 * M := by exact_mod_cast hX0
      omega
    rw [n63_h_F_eq_R1 hM h1.le]
    have hJ := h (2 * M : ℕ) hX a h0 h1.le
    refine le_trans (le_of_eq ?_) (hJ.trans (by gcongr; linarith))
    congr 1; ring
  · have hX0 : (0 : ℝ) < X := by linarith
    obtain ⟨⟨hS, -, -⟩, -⟩ := h284 X hXo a (by linarith) h1
    have hJ := h X hX a h0 h1.le
    have e : n50_t282_S X (cexp (2 * π * I * a)) - n63_c_R1 a X - n63_c_E0 a X -
          (1 - 2 * cexp (2 * π * I * a) ^ X) / (1 - 2 * cexp (2 * π * I * a)) =
        (1 - 2 * cexp (2 * π * I * a) ^ X) *
          (I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
            n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ)) -
          1 / (1 - 2 * cexp (2 * π * I * a))) := by
      rw [hS]; unfold n63_c_EJ; simp only [n46_xX]; ring
    rw [e, norm_mul]
    calc _ ≤ 3 * (C / X) := by
          gcongr
          exact n63_h_one_sub_two_zX a X
      _ ≤ (3 * C + C₀ + C₂) / X := by rw [mul_div_assoc']; gcongr; linarith
  · have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    refine ((h2 X hXn a (by linarith) h1).2.1 h0).trans ?_
    gcongr; linarith
  · have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    refine (hρ X hXn a (by linarith) h1).trans ?_
    have : 0 ≤ ‖n53_Pi a X‖ * n53_Tdec a X := by
      have := n63_c_Tdec_pos a X; positivity
    gcongr; linarith

/-- `|iPe^{−πia}J(a/b)| ≤ 2 + |E₀|` on `(0, 1]` for all `X ≥ X₀` (Theorems 294 and 296). -/
lemma n63_h_J_le : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))‖ ≤ 2 + ‖n63_c_E0 a X‖ := by
  have hγ := n63_h_gamma_bounds
  obtain ⟨X₁, C₁, hX₁, hC₁, h1⟩ := n63_h_294 (a₁ := 0.1) hγ.1
  obtain ⟨X₂, C₂, hX₂, hC₂, h2⟩ := n63_e_thm296 (a₁ := 0.1) (by norm_num)
  refine ⟨X₁ + X₂ + C₁ + C₂, by positivity, fun X hX a h0 ha ↦ ?_⟩
  have hX0 : (0 : ℝ) < X := by linarith
  have hτ := n63_h_tau_le a
  rcases le_or_gt a 0.1 with hs | hs
  · have hJ := h1 X (by linarith) a h0 hs
    have hz : ‖(cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X‖ = ‖n63_c_E0 a X‖ := by
      rw [norm_mul, norm_inv, norm_pow, n63_h_norm_z, one_pow, inv_one, one_mul]
    have hCX : C₁ / X ≤ 1 := by rw [div_le_one hX0]; linarith
    set A := I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))
    calc ‖A‖ = ‖(A - 1 / (1 - 2 * cexp (2 * π * I * a)) -
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X) + 1 / (1 - 2 * cexp (2 * π * I * a)) +
          (cexp (2 * π * I * a) ^ X)⁻¹ * n63_c_E0 a X‖ := by ring_nf
      _ ≤ C₁ / X + 1 + ‖n63_c_E0 a X‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [hz]
          gcongr
          exact (norm_add_le _ _).trans (by gcongr)
      _ ≤ 2 + ‖n63_c_E0 a X‖ := by linarith
  · have hJ := h2 X (by linarith) a hs.le ha
    have hCX : C₂ / X ≤ 1 := by rw [div_le_one hX0]; linarith
    set A := I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))
    have hJ' : ‖A - 1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C₂ / X := hJ
    calc ‖A‖ = ‖(A - 1 / (1 - 2 * cexp (2 * π * I * a))) +
          1 / (1 - 2 * cexp (2 * π * I * a))‖ := by ring_nf
      _ ≤ C₂ / X + 1 := (norm_add_le _ _).trans (by gcongr)
      _ ≤ 2 + ‖n63_c_E0 a X‖ := by linarith [norm_nonneg (n63_c_E0 a X)]

/-- The relative bound from `|Y − Π| ≤ (C₀/X)|Π| + 5|E₀| + 6`. -/
lemma n63_h_rel2 {Y PV : ℂ} {C₀ E T q X : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 ≤ T) (hq : 0 ≤ q)
    (hX : 1 ≤ X) (hPV : PV ≠ 0) (hE : E ≤ (1 + C₀) * T * ‖PV‖)
    (h : ‖Y - PV‖ ≤ C₀ / X * ‖PV‖ + 5 * E + 6) (hinv : 1 / ‖PV‖ ≤ 10 * q / Real.sqrt X) :
    ‖Y / PV - 1‖ ≤ (6 * C₀ + 65) * (1 / X + T + q / Real.sqrt X) := by
  have hX0 : 0 < X := by linarith
  have hPn := norm_pos_iff.2 hPV
  rw [div_sub_one hPV, norm_div, div_le_iff₀ hPn]
  have h6 : 6 ≤ 60 * q / Real.sqrt X * ‖PV‖ := by
    have := (div_le_iff₀ hPn).1 hinv
    have e : 60 * q / Real.sqrt X * ‖PV‖ = 6 * (10 * q / Real.sqrt X * ‖PV‖) := by ring
    linarith
  have hX1 : 0 ≤ 1 / X := by positivity
  have hqs : 0 ≤ q / Real.sqrt X := by positivity
  have a1 := mul_le_mul_of_nonneg_right (by linarith : C₀ ≤ 6 * C₀ + 65) hX1
  have a2 := mul_le_mul_of_nonneg_right (by linarith : 5 * (1 + C₀) ≤ 6 * C₀ + 65) hT
  have a3 := mul_le_mul_of_nonneg_right (by linarith : (60 : ℝ) ≤ 6 * C₀ + 65) hqs
  have hsum : C₀ * (1 / X) + 5 * (1 + C₀) * T + 60 * (q / Real.sqrt X) ≤
      (6 * C₀ + 65) * (1 / X + T + q / Real.sqrt X) := by nlinarith
  have hP0 := hPn.le
  calc ‖Y - PV‖ ≤ C₀ / X * ‖PV‖ + 5 * E + 6 := h
    _ ≤ C₀ / X * ‖PV‖ + 5 * ((1 + C₀) * T * ‖PV‖) + 60 * q / Real.sqrt X * ‖PV‖ := by
        linarith
    _ = (C₀ * (1 / X) + 5 * (1 + C₀) * T + 60 * (q / Real.sqrt X)) * ‖PV‖ := by ring
    _ ≤ _ := by gcongr

/-- **v263 Corollary 130**: there are absolute `C`, `X₀` with
`|Y/Π − 1| ≤ C·(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ})` for all `0 < a < 1`, with `Y = F` at even
`X = 2M ≥ X₀` and `Y = S_X` at odd `X ≥ X₀`.

Scope: notation of `n63_h_thm297`. The proof combines, as in the text, the exact decompositions
(v252 Lemma P342 (2), v255 Theorem 284 (1)) with `|ρ₊| ≤ C₀/X` on `(0, 0.15]`, `|ρ₁| ≤ C₀/X` on
`[0.15, 1)`, `|E₀| ≤ (1 + C₀)|Π|T_dec`, `1/|Π| ≤ 10e^{−κ}/√X`, and the kernel bound
`|iPe^{−πia}J| ≤ 2 + |E₀|` from Theorems 294 (on `(0, 0.1]`) and 296 (on `[0.1, 1]`) in place of
Theorems 295 and 297.
[formalises: v263 Corollary 130] -/
theorem n63_h_cor130 :
    ∃ X₀ C : ℝ, 0 < X₀ ∧ 0 < C ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ a : ℝ, 0 < a → a < 1 →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi a (2 * M : ℕ) - 1‖ ≤
          C * (1 / (2 * M : ℕ) + n53_Tdec a (2 * M : ℕ) +
            Real.exp (-n53_kappa a (2 * M : ℕ)) / Real.sqrt (2 * M : ℕ))) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a : ℝ, 0 < a → a < 1 →
        ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
          C * (1 / X + n53_Tdec a X + Real.exp (-n53_kappa a X) / Real.sqrt X)) := by
  obtain ⟨X₁, hX₁, hJ⟩ := n63_h_J_le
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  obtain ⟨C₄, -, h284⟩ := n63_c_t284
  -- the common bound
  have key : ∀ X : ℕ, X₁ + 1 ≤ X → ∀ a : ℝ, 0 < a → a < 1 → ∀ Y : ℂ,
      ‖Y - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖ + 5 * ‖n63_c_E0 a X‖ + 6 →
      ‖Y / n53_Pi a X - 1‖ ≤
        (6 * C₀ + 65) * (1 / X + n53_Tdec a X + Real.exp (-n53_kappa a X) / Real.sqrt X) := by
    intro X hX a h0 h1 Y hY
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    obtain ⟨⟨hL, r, hE, -, hr⟩, -, -⟩ := h2 X hXn a h0 h1
    have hEn : ‖n63_c_E0 a X‖ ≤ (1 + C₀) * n53_Tdec a X * ‖n53_Pi a X‖ := by
      rw [hE, norm_mul, hL]
      have : ‖1 + r‖ ≤ 1 + C₀ := (norm_add_le _ _).trans (by
        rw [norm_one]; linarith [div_le_self hC₀ hX1])
      have hT := n63_c_Tdec_pos a X
      have hP := norm_nonneg (n53_Pi a X)
      calc ‖n53_Pi a X‖ * n53_Tdec a X * ‖1 + r‖ ≤ ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀) := by
            gcongr
        _ = _ := by ring
    exact n63_h_rel2 hC₀ (n63_c_Tdec_pos a X).le (Real.exp_pos _).le hX1
      (n53_Pi_ne h0 h1 hX0) hEn hY (n63_h_Pi_inv h0 h1 hX0)
  refine ⟨X₁ + 1, 6 * C₀ + 65, by positivity, by positivity, fun M hX a h0 h1 ↦ ?_,
    fun X hXo hX a h0 h1 ↦ ?_⟩
  · have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith
    have hXn : 0 < 2 * M := by exact_mod_cast hX0
    have hM : 0 < M := by omega
    obtain ⟨-, hR1, hRp⟩ := h2 (2 * M) hXn a h0 h1
    have hJa := hJ (2 * M) (by linarith) a h0 h1.le
    refine key (2 * M) hX a h0 h1 _ ?_
    rcases le_or_gt a 0.15 with hs | hs
    · rw [n63_c_F_eq hM h1.le]
      have := hRp hs
      calc _ = ‖(n63_c_Rp a (2 * M) - n53_Pi a (2 * M : ℕ)) + I * n33_P (n46_xX (2 * M)) *
            cexp (-(π * I * a)) *
              n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M)))‖ := by ring_nf
        _ ≤ _ := by
            refine (norm_add_le _ _).trans ?_
            have := norm_nonneg (n63_c_E0 a (2 * M))
            linarith
    · rw [n63_h_F_eq_R1 hM h1.le]
      have := hR1 hs.le
      calc _ = ‖(n63_c_R1 a (2 * M) - n53_Pi a (2 * M : ℕ)) + n63_c_E0 a (2 * M) +
            I * n33_P (n46_xX (2 * M)) * cexp (-(π * I * a)) *
              n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M)))‖ := by ring_nf
        _ ≤ _ := by
            refine (norm_add_le _ _).trans ?_
            refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
            have := norm_nonneg (n63_c_E0 a (2 * M))
            linarith
  · have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    obtain ⟨-, hR1, hRp⟩ := h2 X hXn a h0 h1
    obtain ⟨⟨hS1, hS2, -⟩, -⟩ := h284 X hXo a h0 h1
    have hJa := hJ X (by linarith) a h0 h1.le
    have h3 := n63_h_one_sub_two_zX a X
    set A := I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))
    have hEJ : ‖n63_c_EJ a X‖ ≤ 3 * (2 + ‖n63_c_E0 a X‖) := by
      have e : n63_c_EJ a X = (1 - 2 * cexp (2 * π * I * a) ^ X) * A := by
        simp only [A]; unfold n63_c_EJ; ring
      rw [e, norm_mul]
      exact mul_le_mul h3 hJa (norm_nonneg _) (by norm_num)
    have hE0 := norm_nonneg (n63_c_E0 a X)
    refine key X hX a h0 h1 _ ?_
    rcases le_or_gt a 0.15 with hs | hs
    · rw [hS2]
      have := hRp hs
      calc _ = ‖(n63_c_Rp a X - n53_Pi a X) + 2 * n63_c_E0 a X + n63_c_EJ a X‖ := by ring_nf
        _ ≤ ‖n63_c_Rp a X - n53_Pi a X‖ + 2 * ‖n63_c_E0 a X‖ + ‖n63_c_EJ a X‖ := by
            refine (norm_add_le _ _).trans ?_
            refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
            rw [norm_mul, Complex.norm_two]
        _ ≤ _ := by linarith
    · rw [hS1]
      have := hR1 hs.le
      calc _ = ‖(n63_c_R1 a X - n53_Pi a X) + n63_c_E0 a X + n63_c_EJ a X‖ := by ring_nf
        _ ≤ ‖n63_c_R1 a X - n53_Pi a X‖ + ‖n63_c_E0 a X‖ + ‖n63_c_EJ a X‖ := by
            refine (norm_add_le _ _).trans ?_
            exact add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by linarith

/-- **v263 Corollary 131**: for `C > 0` there are `X₀`, `K` such that at `a = 1 − c/X`,
`0 < c ≤ C`: `| |E/Π| − φ^{−1−2c} | ≤ K/X` for all natural `X ≥ X₀`, and
`| |Y/Π − 1| − φ^{−1−2c} | ≤ K·X^{−1/2}` with `Y = S_X` at odd `X ≥ X₀` and `Y = F` at even
`X = 2M ≥ X₀`.

Scope: notation of `n63_h_thm297`; `|E/Π|` from v255 Theorem 284 (2) at both parities with the
layer value `T_dec(1 − c/X, X) = φ^{−1−2c} + O(1/X)` (`n63_d_Tdec_layer_one`, which uses the
symmetry `W(1 − a) = −1 − conj W(a)`, `Vol(1 − a) = Vol(a)` of the text), and
`Y/Π − 1 = ρ₁ + E/Π + O(X^{−1/2})` from the exact decompositions, `|ρ₁| ≤ C₀/X` and Theorem 296.
[formalises: v263 Corollary 131] -/
theorem n63_h_cor131 {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧
      (∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
        |‖n63_c_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - φ ^ (-1 - 2 * c)| ≤ K / X) ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
        |‖n50_t282_S X (cexp (2 * π * I * ((1 - c / X : ℝ) : ℂ))) /
            n53_Pi (1 - c / X) X - 1‖ - φ ^ (-1 - 2 * c)| ≤ K / Real.sqrt X) ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ c : ℝ, 0 < c → c ≤ C →
        |‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * ((1 - c / (2 * M : ℕ) : ℝ) : ℂ)) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) /
            n53_Pi (1 - c / (2 * M : ℕ)) (2 * M : ℕ) - 1‖ - φ ^ (-1 - 2 * c)| ≤
          K / Real.sqrt (2 * M : ℕ)) := by
  obtain ⟨K₁, hK₁, N₁, hL⟩ := n63_h_layer_one hC
  obtain ⟨X₂, C₂, hX₂, hC₂, hJ⟩ := n63_e_thm296 (a₁ := 0.15) (by norm_num)
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  obtain ⟨C₄, -, h284⟩ := n63_c_t284
  set K := K₁ + 60 + C₀
  -- the common estimate
  have est : ∀ X : ℕ, (N₁ : ℝ) + X₂ + C₂ + 2 * C + 1 ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      ∀ V : ℂ, ‖V‖ ≤ 6 →
      (0.15 ≤ 1 - c / X ∧ 1 - c / X < 1) ∧
      |‖n63_c_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - φ ^ (-1 - 2 * c)| ≤ K / X ∧
      |‖n63_c_E0 (1 - c / X) X / n53_Pi (1 - c / X) X + V / n53_Pi (1 - c / X) X +
          (n63_c_R1 (1 - c / X) X / n53_Pi (1 - c / X) X - 1)‖ - φ ^ (-1 - 2 * c)| ≤
        K / Real.sqrt X := by
    intro X hX c hc0 hc1 V hV
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := by exact_mod_cast hX0
    have hN : N₁ ≤ X := by
      have : (N₁ : ℝ) ≤ X := by linarith
      exact_mod_cast this
    set a := 1 - c / (X : ℝ)
    have hcX : c / X ≤ 0.85 := by rw [div_le_iff₀ hX0]; linarith
    have ha15 : 0.15 ≤ a := by simp only [a]; linarith
    have ha1 : a < 1 := by have := div_pos hc0 hX0; simp only [a]; linarith
    have ha0 : 0 < a := by linarith
    have hPm := n53_Pi_ne ha0 ha1 hX0
    have hPn := norm_pos_iff.2 hPm
    have hLc := hL c hc0 hc1 X hN
    have hKX : K₁ / X ≤ K / X := by gcongr; simp only [K]; linarith
    refine ⟨⟨ha15, ha1⟩, hLc.trans hKX, ?_⟩
    have h3 := n63_h_abs3 (n63_c_E0 a X / n53_Pi a X) (V / n53_Pi a X)
      (n63_c_R1 a X / n53_Pi a X - 1) (φ ^ (-1 - 2 * c))
    have hρ : ‖n63_c_R1 a X / n53_Pi a X - 1‖ ≤ C₀ / X := by
      rw [div_sub_one hPm, norm_div, div_le_iff₀ hPn]
      exact (h2 X hXn a ha0 ha1).2.1 ha15
    have hκ : Real.exp (-n53_kappa a X) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      have := n53_vv_Vol_pos ha0 ha1
      unfold n53_kappa; positivity
    have hv : ‖V / n53_Pi a X‖ ≤ 60 / Real.sqrt X := by
      rw [norm_div, div_eq_mul_one_div]
      calc ‖V‖ * (1 / ‖n53_Pi a X‖) ≤ 6 * (10 * Real.exp (-n53_kappa a X) / Real.sqrt X) :=
            mul_le_mul hV (n63_h_Pi_inv ha0 ha1 hX0) (by positivity) (by norm_num)
        _ ≤ 6 * (10 * 1 / Real.sqrt X) := by gcongr
        _ = 60 / Real.sqrt X := by ring
    have s1 := n63_h_inv_le_sqrt hX1 K₁ hK₁
    have s2 := n63_h_inv_le_sqrt hX1 C₀ hC₀
    calc _ ≤ K₁ / X + 60 / Real.sqrt X + C₀ / X := by linarith
      _ ≤ K₁ / Real.sqrt X + 60 / Real.sqrt X + C₀ / Real.sqrt X := by linarith
      _ = K / Real.sqrt X := by simp only [K]; ring
  refine ⟨N₁ + X₂ + C₂ + 2 * C + 1, K, by positivity, by positivity,
    fun X hX c hc0 hc1 ↦ (est X hX c hc0 hc1 0 (by simp)).2.1, fun X hXo hX c hc0 hc1 ↦ ?_,
    fun M hX c hc0 hc1 ↦ ?_⟩
  · have hX0 : (0 : ℝ) < X := by linarith
    obtain ⟨⟨ha15, ha1⟩, -⟩ := est X hX c hc0 hc1 0 (by simp)
    set a := 1 - c / (X : ℝ)
    obtain ⟨⟨hS, -, -⟩, -⟩ := h284 X hXo a (by linarith) ha1
    have hJa := hJ X (by linarith) a ha15 ha1.le
    have hτ := n63_h_tau_le a
    have hCX : C₂ / X ≤ 1 := by rw [div_le_one hX0]; linarith
    set A := I * n33_P ((X⁻¹ : ℝ) : ℂ) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) ((a : ℂ) / z9_b ((X⁻¹ : ℝ) : ℂ))
    have hA : ‖A‖ ≤ 2 := by
      calc ‖A‖ = ‖(A - 1 / (1 - 2 * cexp (2 * π * I * a))) +
            1 / (1 - 2 * cexp (2 * π * I * a))‖ := by ring_nf
        _ ≤ C₂ / X + 1 := (norm_add_le _ _).trans (by gcongr)
        _ ≤ 2 := by linarith
    have hEJ : ‖n63_c_EJ a X‖ ≤ 6 := by
      have e : n63_c_EJ a X = (1 - 2 * cexp (2 * π * I * a) ^ X) * A := by
        simp only [A]; unfold n63_c_EJ; simp only [n46_xX]; ring
      rw [e, norm_mul]
      calc _ ≤ 3 * 2 := mul_le_mul (n63_h_one_sub_two_zX a X) hA (norm_nonneg _) (by norm_num)
        _ = 6 := by norm_num
    have h := (est X hX c hc0 hc1 _ hEJ).2.2
    have hPm := n53_Pi_ne (by linarith : 0 < a) ha1 hX0
    have e : n50_t282_S X (cexp (2 * π * I * (a : ℂ))) / n53_Pi a X - 1 =
        n63_c_E0 a X / n53_Pi a X + n63_c_EJ a X / n53_Pi a X +
          (n63_c_R1 a X / n53_Pi a X - 1) := by
      rw [hS]; field_simp; ring
    rw [e]; exact h
  · have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith
    have hXn : 0 < 2 * M := by exact_mod_cast hX0
    have hM : 0 < M := by omega
    obtain ⟨⟨ha15, ha1⟩, -⟩ := est (2 * M) hX c hc0 hc1 0 (by simp)
    set a := 1 - c / ((2 * M : ℕ) : ℝ)
    have hJa := hJ (2 * M : ℕ) (by linarith) a ha15 ha1.le
    have hτ := n63_h_tau_le a
    have hCX : C₂ / ((2 * M : ℕ) : ℝ) ≤ 1 := by rw [div_le_one hX0]; linarith
    have hF := n63_h_F_eq_R1 hM ha1.le (a := a)
    set A := I * n33_P (n46_xX (2 * M)) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M)))
    have hA : ‖A‖ ≤ 6 := by
      have hJa' : ‖A - 1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C₂ / ((2 * M : ℕ) : ℝ) := hJa
      calc ‖A‖ = ‖(A - 1 / (1 - 2 * cexp (2 * π * I * a))) +
            1 / (1 - 2 * cexp (2 * π * I * a))‖ := by ring_nf
        _ ≤ C₂ / ((2 * M : ℕ) : ℝ) + 1 := (norm_add_le _ _).trans (by gcongr)
        _ ≤ 6 := by linarith
    have h := (est (2 * M) hX c hc0 hc1 _ hA).2.2
    have hPm := n53_Pi_ne (by linarith : 0 < a) ha1 hX0
    have e : (∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * (a : ℂ)) ^ n * (-n47_q0 (2 * M); n47_q0 (2 * M))_n) /
          n53_Pi a (2 * M : ℕ) - 1 =
        n63_c_E0 a (2 * M) / n53_Pi a (2 * M : ℕ) + A / n53_Pi a (2 * M : ℕ) +
          (n63_c_R1 a (2 * M) / n53_Pi a (2 * M : ℕ) - 1) := by
      rw [hF]; field_simp; ring
    rw [e]; exact h

end MockTheta.N63
