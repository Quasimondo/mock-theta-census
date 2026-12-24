module

public import MockTheta.N63CT279
public import MockTheta.N53P342
import Mathlib.Tactic

/-!
# v252 Theorem 279 (1): the uniform volume rule at even `X`

Notation of `N63CThm`, `N53P342`: `X = 2M` even, `x = 1/X` (`N47.n47_x0 M`), `q = e^{2πi/X}`
(`N47.n47_q0 X`), `z = e^{2πia}`, `F(z; q) = Σ_{n<M} q^{n(n+1)/2}zⁿ(−q; q)_n` (the finite sum of
v22 Theorem 14), `Π = n53_Pi a X`, `T_J = n53_TJ a X`, `T_dec = n53_Tdec a X`.

* `n63_c_F_eq`: `F = Π(1 + ρ₊) + E_J` with `E_J = iPe^{−πia}J(a/b)` (Lemma P342 (2));
* `n63_c_t279_one`: **v252 Theorem 279 (1)**: `|F/Π − 1| ≤ C/X + T_J + C′T_dec` on `(0, 1)` and
  `|F/Π − 1| ≤ C/X + T_J` on `(0, 0.15]`, for all even `X ≥ 2`.
-/

@[expose] public section

open Complex Set Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N46
  MockTheta.N47 MockTheta.N49 MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56

lemma n63_c_x0_eq (M : ℕ) : n47_x0 M = ((n46_xX (2 * M) : ℝ) : ℂ) := by
  rw [n47_x0, n46_xX, one_div]; push_cast; ring

/-- `F = Π(1 + ρ₊) + iPe^{−πia}J(a/b)` at `X = 2M`. -/
lemma n63_c_F_eq {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : a ≤ 1) :
    ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      n63_c_Rp a (2 * M) + I * n33_P (n46_xX (2 * M)) * cexp (-(π * I * a)) *
        n29_FJ (π / 18) (n46_xX (2 * M)) (a / z9_b (n46_xX (2 * M))) := by
  rw [(n53_p342_two hM ha).2, n63_c_x0_eq, n63_c_Rp]; ring

/-- `|iPe^{−πia}J(a/b)| ≤ T_J·|Π|` (v23 Lemma J). -/
lemma n63_c_EJ_le {X : ℕ} (hX : 0 < X) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
        n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))‖ ≤ n53_TJ a X * ‖n53_Pi a X‖ := by
  have hpi := Real.pi_pos
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hJ := (n43_lemmaJ hx (δ := π / 18) (by positivity) (by linarith) h0 h1).2.2
  rw [n53_TJ_mul_norm_Pi h0 h1 hXr]
  rw [show I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = (I * cexp (-(π * I * a))) *
      (n33_P (n46_xX X) * n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))) by ring,
    norm_mul, norm_mul, Complex.norm_I, n63_c_norm_e, one_mul, one_mul]
  exact hJ

/-- Scope: `X = 2M` with `M ≥ 1`, `F` the finite sum of v22 Theorem 14 (as in
`N53.n53_p342_two`), `Π = n53_Pi a X`, `T_J = n53_TJ a X`, `T_dec = n53_Tdec a X`, the state
integrals at `x = 1/X`; `C`, `C′` absolute (`C′ = C`). Proof as in the text: `F = Π(1 + ρ₊) + E_J`
(Lemma P342 (2)), `|E_J| ≤ T_J|Π|` (v23 Lemma J), `|ρ₊| ≤ C₀/X` on `(0, 0.15]` and
`|ρ₊| ≤ |ρ₁| + (1 + C₀/X)T_dec` on `[0.15, 1)` (Theorem 279 (2) and its proof).
[formalises: v252 Theorem 279 (1)] -/
theorem n63_c_t279_one :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ M : ℕ, 0 < M → ∀ a : ℝ, 0 < a → a < 1 →
      ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi a (2 * M : ℕ) - 1‖ ≤
        C / (2 * M : ℕ) + n53_TJ a (2 * M : ℕ) + C' * n53_Tdec a (2 * M : ℕ) ∧
      (a ≤ 0.15 →
        ‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi a (2 * M : ℕ) - 1‖ ≤
        C / (2 * M : ℕ) + n53_TJ a (2 * M : ℕ)) := by
  obtain ⟨C₀, hC₀, h⟩ := n63_c_all
  refine ⟨C₀ + 1, C₀ + 1, by positivity, by positivity, fun M hM a h0 h1 ↦ ?_⟩
  have hX : 0 < 2 * M := by omega
  set X := 2 * M with hXd
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hPi := norm_pos_iff.2 (n53_Pi_ne h0 h1 hXr)
  obtain ⟨b1, b2, r, hr, hE⟩ := h X hX a h0 h1
  have hE' : n63_c_E0 a X = n63_c_L0 a X * (1 + r) := hE
  have hJ := n63_c_EJ_le hX h0 h1
  rw [n63_c_F_eq hM h1.le]
  set EJ := I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
    n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))
  have e : (n63_c_Rp a X + EJ) / n53_Pi a X - 1 =
      ((n63_c_Rp a X - n53_Pi a X) + EJ) / n53_Pi a X := by
    rw [div_sub_one (n53_Pi_ne h0 h1 hXr)]; congr 1; ring
  have hTJ : 0 ≤ n53_TJ a X := by
    have := n53_TJ_mul_norm_Pi h0 h1 hXr
    have hs : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    have : 0 < n53_TJ a X * ‖n53_Pi a X‖ := by rw [this]; positivity
    exact (pos_of_mul_pos_left this hPi.le).le
  have hT0 := (n63_c_Tdec_pos a X).le
  have hCX : C₀ / X ≤ (C₀ + 1) / X := by gcongr; linarith
  have hCX0 : 0 ≤ C₀ / X := by positivity
  -- `|ρ₊|` on all of `(0, 1)`
  have hρp : ‖n63_c_Rp a X - n53_Pi a X‖ ≤
      ((C₀ + 1) / X + (if a ≤ 0.15 then 0 else (C₀ + 1) * n53_Tdec a X)) * ‖n53_Pi a X‖ := by
    split_ifs with ha
    · refine (b2 ha).trans ?_
      gcongr; linarith
    · push Not at ha
      have hR1 : ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖ := b1 (by linarith)
      have hR := n63_c_R1_eq hX a
      have hs1 : ‖cexp (-(π * I * X))‖ = 1 := by
        rw [show -((π : ℂ) * I * X) = ((-(π * X)) : ℝ) * I by push_cast; ring, n63_c_norm_unit]
      have hE0 : ‖n63_c_E0 a X‖ ≤ ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀) := by
        rw [hE', norm_mul, n63_c_L0_norm h0 h1 hX]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have : C₀ / X ≤ C₀ := div_le_self hC₀ (by exact_mod_cast hX)
        linarith
      rw [show n63_c_Rp a X - n53_Pi a X = (n63_c_R1 a X - n53_Pi a X) +
        cexp (-(π * I * X)) * n63_c_E0 a X by rw [hR]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hs1, one_mul]
      have : C₀ / X * ‖n53_Pi a X‖ ≤ (C₀ + 1) / X * ‖n53_Pi a X‖ := by gcongr
      have h3 : ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀) =
          (C₀ + 1) * n53_Tdec a X * ‖n53_Pi a X‖ := by ring
      have h4 : ((C₀ + 1) / X + (C₀ + 1) * n53_Tdec a X) * ‖n53_Pi a X‖ =
          (C₀ + 1) / X * ‖n53_Pi a X‖ + (C₀ + 1) * n53_Tdec a X * ‖n53_Pi a X‖ := by ring
      linarith
  have htot : ‖(n63_c_Rp a X - n53_Pi a X) + EJ‖ ≤
      ((C₀ + 1) / X + (if a ≤ 0.15 then 0 else (C₀ + 1) * n53_Tdec a X) + n53_TJ a X) *
        ‖n53_Pi a X‖ := by
    refine (norm_add_le _ _).trans ((add_le_add hρp hJ).trans (le_of_eq ?_))
    ring
  refine ⟨?_, fun ha ↦ ?_⟩ <;> rw [e, norm_div, div_le_iff₀ hPi] <;> refine htot.trans ?_
  · refine mul_le_mul_of_nonneg_right ?_ hPi.le
    have : 0 ≤ (C₀ + 1) * n53_Tdec a X := by positivity
    split_ifs <;> linarith
  · refine mul_le_mul_of_nonneg_right ?_ hPi.le
    rw [if_pos ha]; linarith

end MockTheta.N63
