module

public import MockTheta.N63CThm
import Mathlib.Tactic

/-!
# v252 Theorem 279 (2)

Notation of `N63CThm`: `X ≥ 1` natural, `Π(1 + ρ₁) = n63_c_R1 a X`, `E₀ = n63_c_E0 a X`
(`E_dec` of v252 §3), `L₀ = n63_c_L0 a X`, `T_dec = n53_Tdec a X`, `Vol = n53_Vol`.

* `n63_c_rho1_small`: `|ρ₁| ≤ C₀/X + (1 + C₀/X)T_dec` on `(0, 0.15]` (from
  `Π(1 + ρ₁) = Π(1 + ρ₊) − e^{−πiX}E₀`);
* `n63_c_Tdec_vol`: `T_dec ≤ 2π/(X·v)` if `Vol(a) ≥ v > 0`;
* `n63_c_Vol_small`, `n63_c_Vol_tendsto`: `Vol(a) → 0`, `1/Vol(a) → ∞` as `a → 0⁺`;
* `n63_c_t279_two`: **v252 Theorem 279 (2)**, including the divergence
  `sup_{X even} X|ρ₁(a, X)| = Θ(1/Vol(a)) → ∞`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N49
  MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56

/-- `T_dec ≤ 2π/(Xv)` if `Vol(a) ≥ v > 0`. -/
lemma n63_c_Tdec_vol {a : ℝ} {X : ℕ} (hX : 0 < X) {v : ℝ} (hv : 0 < v) (hV : v ≤ n53_Vol a) :
    n53_Tdec a X ≤ 2 * π / (X * v) := by
  have hpi := Real.pi_pos
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rw [n53_Tdec, n53_kappa]
  have hy : 0 < X * v / π := by positivity
  calc ‖n46_W a‖ * Real.exp (-(2 * (X * n53_Vol a / (2 * π))))
      ≤ 2 * Real.exp (-(X * v / π)) := by
        gcongr
        · exact n53_l_norm_W_le a
        · rw [show 2 * (X * n53_Vol a / (2 * π)) = X * n53_Vol a / π by field_simp]
          gcongr
    _ ≤ 2 * (1 / (X * v / π)) := by gcongr; exact n63_c_exp_neg_le hy
    _ = 2 * π / (X * v) := by field_simp

lemma n63_c_Tdec_le_two {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (X : ℕ) : n53_Tdec a X ≤ 2 := by
  have hpi := Real.pi_pos
  have hV := n53_vv_Vol_pos h0 h1
  rw [n53_Tdec, n53_kappa]
  have h2 : Real.exp (-(2 * (X * n53_Vol a / (2 * π)))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  calc ‖n46_W a‖ * Real.exp (-(2 * (X * n53_Vol a / (2 * π)))) ≤ 2 * 1 := by
        gcongr
        · exact n53_l_norm_W_le a
    _ = 2 := by ring

/-- `|ρ₁| ≤ C₀/X + (1 + C₀/X)T_dec` on `(0, 0.15]`, from the estimates of `n63_c_all`. -/
lemma n63_c_rho1_small {C₀ : ℝ} {X : ℕ} (hX : 0 < X) {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (hp : ‖n63_c_Rp a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖) {r : ℂ} (hr : ‖r‖ ≤ C₀ / X)
    (hE : n63_c_E0 a X = n63_c_L0 a X * (1 + r)) :
    ‖n63_c_R1 a X - n53_Pi a X‖ ≤ (C₀ / X + (1 + C₀ / X) * n53_Tdec a X) * ‖n53_Pi a X‖ := by
  have hs1 : ‖cexp (-(π * I * X))‖ = 1 := by
    rw [show -((π : ℂ) * I * X) = ((-(π * X)) : ℝ) * I by push_cast; ring, n63_c_norm_unit]
  have hE0 : ‖n63_c_E0 a X‖ ≤ ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀ / X) := by
    rw [hE, norm_mul, n63_c_L0_norm h0 h1 hX]
    have hT := n63_c_Tdec_pos a X
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  rw [n63_c_R1_eq hX, show n63_c_Rp a X - cexp (-(π * I * X)) * n63_c_E0 a X - n53_Pi a X =
    (n63_c_Rp a X - n53_Pi a X) - cexp (-(π * I * X)) * n63_c_E0 a X by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hs1, one_mul]
  calc ‖n63_c_Rp a X - n53_Pi a X‖ + ‖n63_c_E0 a X‖ ≤
      C₀ / X * ‖n53_Pi a X‖ + ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀ / X) := add_le_add hp hE0
    _ = _ := by ring

/-- `Vol(a) < ε` near `0`. -/
lemma n63_c_Vol_small {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ ≤ 0.15 ∧ ∀ a : ℝ, 0 < a → a < a₁ → n53_Vol a < ε := by
  have hc := n53_vv_Volc_continuousOn 0 ⟨le_rfl, zero_le_one⟩
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨min δ 0.15, lt_min hδ (by norm_num), min_le_right _ _, fun a h0 h1 ↦ ?_⟩
  have h1' : a < 0.15 := lt_of_lt_of_le h1 (min_le_right _ _)
  have h1'' : a < δ := lt_of_lt_of_le h1 (min_le_left _ _)
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
  have hd : dist a 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact h1''
  have := h ha hd
  rw [n53_vv_Volc_zero, Real.dist_eq, sub_zero, n53_vv_Volc_eq ⟨h0, by linarith⟩] at this
  exact (le_abs_self _).trans_lt this

/-- `1/Vol(a) → ∞` as `a → 0⁺`. -/
lemma n63_c_Vol_tendsto : Tendsto (fun a ↦ 1 / n53_Vol a) (𝓝[>] 0) atTop := by
  have h1 : Tendsto n53_Vol (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨a₁, ha₁, ha₁', h⟩ := n63_c_Vol_small hε
      filter_upwards [Ioo_mem_nhdsGT ha₁] with a ha
      rw [Real.dist_eq, sub_zero, abs_of_pos (n53_vv_Vol_pos ha.1 (by linarith [ha.2]))]
      exact h a ha.1 ha.2
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
      exact n53_vv_Vol_pos ha.1 ha.2
  have := tendsto_inv_nhdsGT_zero.comp h1
  simpa [one_div, Function.comp_def] using this

/-- Scope: `X` is any natural number `≥ 1` (the text: even `X ≥ 2`; the estimates do not use the
parity, and the relation `Π(1 + ρ₁) = Π(1 + ρ₊) − e^{−πiX}E₀` holds at both parities, with
`e^{−πiX} = 1` for even `X` as in Lemma P342 (2)). `Π(1 + ρ₁) = n63_c_R1 a X`; `ρ₂` is
`|E₀|/(|Π|T_dec) − 1` (modulus form) and `ρ₂ᶜ` the complex remainder `E₀ = L₀(1 + ρ₂ᶜ)`.
"`sup_{X even} X|ρ₁(a, X)| = Θ(1/Vol(a))`" is stated as: `X|ρ₁| ≤ C/Vol(a)` for all `X` and
`a ∈ (0, 1)`, and for `0 < a < a₁` some even `X ≥ 2` has `X|ρ₁| ≥ c/Vol(a)`; with
`1/Vol(a) → ∞` as `a → 0⁺`.
[formalises: v252 Theorem 279 (2)] -/
theorem n63_c_t279_two :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 → ∃ ρ₂c : ℂ,
        n63_c_E0 a X = n63_c_L0 a X * (1 + ρ₂c) ∧ ‖ρ₂c‖ ≤ C₀ / X ∧
        |‖n63_c_E0 a X‖ / (‖n53_Pi a X‖ * n53_Tdec a X) - 1| ≤ C₀ / X) ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0.15 ≤ a → a < 1 →
        ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖) ∧
      (∀ a₀ : ℝ, 0 < a₀ → ∃ C : ℝ, ∀ X : ℕ, 0 < X → ∀ a : ℝ, a₀ ≤ a → a < 1 →
        ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C / X * ‖n53_Pi a X‖) ∧
      (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a ≤ 0.15 →
        ‖n63_c_R1 a X - n53_Pi a X‖ ≤ (C₀ / X + (1 + C₀ / X) * n53_Tdec a X) * ‖n53_Pi a X‖) ∧
      (∃ c C : ℝ, 0 < c ∧
        (∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
          ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C / (X * n53_Vol a) * ‖n53_Pi a X‖) ∧
        ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a : ℝ, 0 < a → a < a₁ → ∃ X : ℕ, Even X ∧ 2 ≤ X ∧
          c / (X * n53_Vol a) * ‖n53_Pi a X‖ ≤ ‖n63_c_R1 a X - n53_Pi a X‖) ∧
      Tendsto (fun a ↦ 1 / n53_Vol a) (𝓝[>] 0) atTop := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  obtain ⟨C₀, hC₀, h⟩ := n63_c_all
  have hCl := n53_vv_Cl2_pos
  -- the three estimates in the notation of this file
  have hR1 : ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0.01 ≤ a → a < 1 →
      ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖ := fun X hX a h0 h1 ↦
    (h X hX a (by linarith) h1).1 h0
  have hRp : ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a ≤ 0.15 →
      ‖n63_c_Rp a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖ := fun X hX a h0 h1 ↦
    (h X hX a h0 (by linarith)).2.1 h1
  have hE : ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 → ∃ r : ℂ, ‖r‖ ≤ C₀ / X ∧
      n63_c_E0 a X = n63_c_L0 a X * (1 + r) := fun X hX a h0 h1 ↦ (h X hX a h0 h1).2.2
  have hsm : ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a ≤ 0.15 →
      ‖n63_c_R1 a X - n53_Pi a X‖ ≤ (C₀ / X + (1 + C₀ / X) * n53_Tdec a X) * ‖n53_Pi a X‖ := by
    intro X hX a h0 h1
    obtain ⟨r, hr, hEr⟩ := hE X hX a h0 (by linarith)
    exact n63_c_rho1_small hX h0 (by linarith) (hRp X hX a h0 h1) hr hEr
  refine ⟨C₀, hC₀, fun X hX a h0 h1 ↦ ?_, fun X hX a h0 h1 ↦ hR1 X hX a (by linarith) h1,
    fun a₀ ha₀ ↦ ?_, hsm, ?_, n63_c_Vol_tendsto⟩
  · obtain ⟨r, hr, hEr⟩ := hE X hX a h0 h1
    exact ⟨r, hEr, hr, (n63_c_rho2_le h0 h1 hX hEr).trans hr⟩
  · -- `[a₀, 1)`
    refine ⟨C₀ + (1 + C₀) * (π / min a₀ 0.01), fun X hX a h0 h1 ↦ ?_⟩
    have hXr : (0 : ℝ) < X := by exact_mod_cast hX
    have hm : 0 < min a₀ 0.01 := lt_min ha₀ (by norm_num)
    have hPi0 := norm_nonneg (n53_Pi a X)
    have hK0 : 0 ≤ (1 + C₀) * (π / min a₀ 0.01) := by positivity
    rcases le_total 0.01 a with ha | ha
    · refine (hR1 X hX a ha h1).trans ?_
      gcongr; linarith
    · have ha0 : 0 < a := lt_of_lt_of_le ha₀ h0
      have hv : 2 * min a₀ 0.01 ≤ n53_Vol a := by
        have := n53_vv_Vol_lower ha0 h1
        have hmin : min a₀ 0.01 ≤ min a (1 - a) :=
          le_min ((min_le_left _ _).trans h0) ((min_le_right _ _).trans (by linarith))
        nlinarith
      have hT := n63_c_Tdec_vol hX (by positivity) hv
      refine (hsm X hX a ha0 (by linarith)).trans ?_
      gcongr
      have hCX : C₀ / X ≤ C₀ := div_le_self hC₀ (by exact_mod_cast hX)
      have hT0 := (n63_c_Tdec_pos a X).le
      calc C₀ / X + (1 + C₀ / X) * n53_Tdec a X ≤ C₀ / X + (1 + C₀) * (2 * π / (X * (2 *
            min a₀ 0.01))) := by gcongr
        _ = (C₀ + (1 + C₀) * (π / min a₀ 0.01)) / X := by field_simp
  · -- the divergence
    set c' : ℝ := π * Real.exp (-2) / 2 with hc'
    have hc'0 : 0 < c' := by positivity
    refine ⟨c' / 2, C₀ * Cl2 (π / 3) + 2 * π * (1 + C₀), by positivity, ?_, ?_⟩
    · intro X hX a h0 h1
      have hXr : (0 : ℝ) < X := by exact_mod_cast hX
      have hV0 := n53_vv_Vol_pos h0 h1
      have hV1 := n53_vv_Vol_le_half h0 h1
      have hPi0 := norm_nonneg (n53_Pi a X)
      have hXV : 0 < (X : ℝ) * n53_Vol a := by positivity
      have hge : C₀ / X ≤ C₀ * Cl2 (π / 3) / (X * n53_Vol a) := by
        rw [div_le_div_iff₀ hXr hXV]
        have : C₀ * (X * n53_Vol a) ≤ C₀ * Cl2 (π / 3) * X := by
          rw [mul_comm (X : ℝ), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV1 hC₀) hXr.le
        linarith
      have hsum : C₀ * Cl2 (π / 3) / (X * n53_Vol a) + 2 * π * (1 + C₀) / (X * n53_Vol a) =
          (C₀ * Cl2 (π / 3) + 2 * π * (1 + C₀)) / (X * n53_Vol a) := by ring
      have hpos2 : 0 ≤ 2 * π * (1 + C₀) / (X * n53_Vol a) := by positivity
      rcases le_total 0.01 a with ha | ha
      · refine (hR1 X hX a ha h1).trans (mul_le_mul_of_nonneg_right ?_ hPi0)
        linarith
      · refine (hsm X hX a h0 (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ hPi0)
        have hT := n63_c_Tdec_vol hX hV0 le_rfl
        have hCX : C₀ / X ≤ C₀ := div_le_self hC₀ (by exact_mod_cast hX)
        have hT0 := (n63_c_Tdec_pos a X).le
        calc C₀ / X + (1 + C₀ / X) * n53_Tdec a X ≤
            C₀ * Cl2 (π / 3) / (X * n53_Vol a) + (1 + C₀) * (2 * π / (X * n53_Vol a)) := by
              gcongr
          _ = _ := by rw [← hsum]; ring
    · set ε := min 1 (c' / (6 * C₀ + 1)) with hε
      have hε0 : 0 < ε := lt_min one_pos (by positivity)
      obtain ⟨a₁, ha₁, ha₁', hsmall⟩ := n63_c_Vol_small hε0
      refine ⟨a₁, ha₁, fun a h0 h1 ↦ ?_⟩
      have ha1 : a < 1 := by linarith
      have ha15 : a ≤ 0.15 := by linarith
      set V := n53_Vol a with hVd
      have hV0 : 0 < V := n53_vv_Vol_pos h0 ha1
      have hVε := hsmall a h0 h1
      have hV1 : V ≤ 1 := (hVε.trans_le (min_le_left _ _)).le
      have hVc : V * (6 * C₀ + 1) ≤ c' := by
        have := hVε.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at this; linarith
      set n := ⌈π / (2 * V)⌉₊ with hn
      have hn1 : π / (2 * V) ≤ n := Nat.le_ceil _
      have hn2 : (n : ℝ) < π / (2 * V) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hnpos : 0 < n := Nat.ceil_pos.2 (by positivity)
      refine ⟨2 * n, even_two_mul n, by omega, ?_⟩
      have hX : 0 < 2 * n := by omega
      set X := 2 * n with hXd
      have hXr : ((X : ℕ) : ℝ) = 2 * n := by rw [hXd]; push_cast; ring
      have hXlo : π / V ≤ X := by
        rw [hXr]; have : π / V = 2 * (π / (2 * V)) := by field_simp
        linarith
      have hXhi : (X : ℝ) ≤ π / V + 2 := by
        rw [hXr]; have : π / V = 2 * (π / (2 * V)) := by field_simp
        linarith
      have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
      have hPi := norm_pos_iff.2 (n53_Pi_ne h0 ha1 hX0)
      -- `X·T_dec ≥ c'/V`
      have hT : c' / V ≤ X * n53_Tdec a X := by
        rw [n53_Tdec, n53_kappa, ← hVd]
        have hk : 2 * (X * V / (2 * π)) ≤ 2 := by
          have : (X : ℝ) * V ≤ π + 2 * V := by
            have := mul_le_mul_of_nonneg_right hXhi hV0.le
            rw [add_mul, div_mul_cancel₀ _ hV0.ne'] at this; exact this
          rw [show 2 * (X * V / (2 * π)) = X * V / π by field_simp, div_le_iff₀ hpi]
          linarith
        have he : Real.exp (-2) ≤ Real.exp (-(2 * (X * V / (2 * π)))) :=
          Real.exp_le_exp.2 (by linarith)
        have hW := n53_l_norm_W_ge a
        have hXV : π ≤ X * V := by
          have := mul_le_mul_of_nonneg_right hXlo hV0.le
          rwa [div_mul_cancel₀ _ hV0.ne'] at this
        rw [hc', div_le_iff₀ hV0]
        have h3 : 0 ≤ Real.exp (-2) := (Real.exp_pos _).le
        calc π * Real.exp (-2) / 2 ≤ X * V * (1 / 2) * Real.exp (-2) := by nlinarith
          _ ≤ X * V * ‖n46_W a‖ * Real.exp (-(2 * (X * V / (2 * π)))) := by
              have : 0 ≤ (X : ℝ) * V := by positivity
              gcongr
          _ = _ := by ring
      -- the lower bound for `|ρ₁|`
      obtain ⟨r, hr, hEr⟩ := hE X hX a h0 ha1
      have hp := hRp X hX a h0 ha15
      have hs1 : ‖cexp (-(π * I * X))‖ = 1 := by
        rw [show -((π : ℂ) * I * X) = ((-(π * X)) : ℝ) * I by push_cast; ring, n63_c_norm_unit]
      have hTd := n63_c_Tdec_le_two h0 ha1 X
      have hT0 := n63_c_Tdec_pos a X
      have hE0 : ‖n53_Pi a X‖ * n53_Tdec a X * (1 - C₀ / X) ≤ ‖n63_c_E0 a X‖ := by
        rw [hEr, norm_mul, n63_c_L0_norm h0 ha1 hX]
        have : 1 - C₀ / X ≤ ‖1 + r‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-r)
          rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
        gcongr
      have hlow : ‖n53_Pi a X‖ * (n53_Tdec a X - 3 * C₀ / X) ≤ ‖n63_c_R1 a X - n53_Pi a X‖ := by
        rw [n63_c_R1_eq hX, show n63_c_Rp a X - cexp (-(π * I * X)) * n63_c_E0 a X -
          n53_Pi a X = -(cexp (-(π * I * X)) * n63_c_E0 a X - (n63_c_Rp a X - n53_Pi a X)) by
          ring, norm_neg]
        have h2 := norm_sub_norm_le (cexp (-(π * I * X)) * n63_c_E0 a X)
          (n63_c_Rp a X - n53_Pi a X)
        rw [norm_mul, hs1, one_mul] at h2
        have h4 : 0 ≤ C₀ / X := by positivity
        have h5 : n53_Tdec a X * (C₀ / X) ≤ 2 * (C₀ / X) := by gcongr
        have h6 : ‖n53_Pi a X‖ * (n53_Tdec a X - 3 * C₀ / X) ≤
            ‖n53_Pi a X‖ * n53_Tdec a X * (1 - C₀ / X) - C₀ / X * ‖n53_Pi a X‖ := by
          have : n53_Tdec a X - 3 * C₀ / X ≤ n53_Tdec a X * (1 - C₀ / X) - C₀ / X := by
            have e : 3 * C₀ / X = 3 * (C₀ / X) := by ring
            rw [e]; nlinarith
          have := mul_le_mul_of_nonneg_left this (norm_nonneg (n53_Pi a X))
          linarith
        linarith
      refine le_trans ?_ hlow
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hPi.le
      -- `c'/(2XV) ≤ T_dec − 3C₀/X`
      have hXV : 0 < (X : ℝ) * V := by positivity
      rw [div_le_iff₀ hXV]
      have h3C : 3 * C₀ ≤ c' / 2 / V := by
        rw [le_div_iff₀ hV0]; nlinarith
      have hcv : c' / V = 2 * (c' / 2 / V) := by field_simp
      have h9 : c' / 2 / V ≤ X * n53_Tdec a X - 3 * C₀ := by linarith
      have h8 : (n53_Tdec a X - 3 * C₀ / X) * (X * V) = (X * n53_Tdec a X - 3 * C₀) * V := by
        field_simp
      rw [h8]
      calc c' / 2 = c' / 2 / V * V := by field_simp
        _ ≤ (X * n53_Tdec a X - 3 * C₀) * V := mul_le_mul_of_nonneg_right h9 hV0.le

end MockTheta.N63
