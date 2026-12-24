module

public import MockTheta.N63CUnif
public import MockTheta.N33EGlobal
import Mathlib.Tactic

/-!
# v252 Theorem 279 (2), v255 Theorem 284 (2): small `X` and the estimates for every `X ≥ 1`

Notation of `N63CUnif`. For fixed `x > 0`, `a ↦ I((a + k)/b)` is continuous (`N33.n33_holo`,
`N33.n33_eq`), so bounded on `[0, 1]`; `|M₁₃|` and `|M_dec|` are bounded below on `(0, 1)`
(`|1 + W| ≥ ½`, `|1 + 2W| ≤ 5`, `|W| ≥ ½`, `0 < Vol ≤ Cl₂(π/3)`). With `|P·M₁₃| = |Π|`,
`|L₀| = |P|·|M_dec|` this bounds the relative errors for each `X`; finitely many `X < X₀` are
absorbed in the constant.

* `n63_c_small`: for every `X ≥ 1` there is `B` with `|ρ₁|, |ρ₊|, |ρ₂ᶜ| ≤ B` on `(0, 1)`;
* `n63_c_all`: **the uniform estimates for every `X ≥ 1`**: one `C₀ ≥ 0` with, for all
  natural `X ≥ 1`: `|ρ₁| ≤ C₀/X` on `[0.01, 1)`, `|ρ₊| ≤ C₀/X` on `(0, 0.15]`, and
  `E₀ = L₀(1 + ρ₂ᶜ)` with `|ρ₂ᶜ| ≤ C₀/X` on `(0, 1)`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N56 QSeries.Analytic

/-- `a ↦ I((a + k)/b)` is bounded on `[0, 1]`. -/
lemma n63_c_FI_bdd {x : ℝ} (hx : 0 < x) (k : ℂ) :
    ∃ B : ℝ, ∀ a ∈ Icc (0 : ℝ) 1, ‖n29_FI (π / 18) x ((a + k) / z9_b x)‖ ≤ B := by
  have hpi := Real.pi_pos
  have hxs : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have harg : |arg (z9_b (x : ℂ))| = 0 := by
    rw [n29_b_real hx, Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), abs_zero]
  have heq : ∀ u : ℂ, n29_FI (π / 18) x u = n33_FI x u := fun u ↦
    (n33_eq hxs (by positivity) (by rw [harg]; linarith) u).1
  have hc : Continuous fun a : ℝ ↦ n33_FI x ((a + k) / z9_b x) := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (slitPlane ×ˢ univ) :=
      n33_holo.1.continuousOn
    exact h1.comp_continuous (f := fun a : ℝ ↦ ((x : ℂ), ((a : ℂ) + k) / z9_b x)) (by fun_prop)
      (fun a ↦ ⟨hxs, mem_univ _⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun a ha ↦ by rw [heq]; exact hB a ha⟩

/-- Lower bounds for `|M₁₃|`, `|M_dec|` at fixed `x`. -/
lemma n63_c_M_lower {x : ℝ} (hx : 0 < x) :
    ∃ m : ℝ, 0 < m ∧ ∀ a : ℝ, 0 < a → a < 1 →
      m ≤ ‖n51_M13 a (n46_W a) x‖ ∧ m ≤ ‖n63_c_Mdec a x‖ := by
  have hpi := Real.pi_pos
  set m := 1 / (2 * π * Real.sqrt x) * Real.sqrt (2 * π * (2 * π * x) * (1 / 2) / 5) *
    Real.exp (-(Cl2 (π / 3) / (2 * π * x))) with hmd
  have hs := Real.sqrt_pos.2 hx
  have hm : 0 < m := by
    have : 0 < Real.sqrt (2 * π * (2 * π * x) * (1 / 2) / 5) := Real.sqrt_pos.2 (by positivity)
    positivity
  refine ⟨m, hm, fun a h0 h1 ↦ ?_⟩
  have hW2 := n53_l_norm_W_le a
  have hWh := n53_l_norm_W_ge a
  have hWn := n46_norm_W_mul a
  have h2W : ‖1 + 2 * n46_W a‖ ≤ 5 := by
    calc ‖1 + 2 * n46_W a‖ ≤ ‖(1 : ℂ)‖ + ‖2 * n46_W a‖ := norm_add_le _ _
      _ ≤ 5 := by rw [norm_one, norm_mul, Complex.norm_two]; linarith
  have h2W0 : 0 < ‖1 + 2 * n46_W a‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have h1W : 1 / 2 ≤ ‖1 + n46_W a‖ := by
    rw [div_le_iff₀ two_pos]; nlinarith [norm_nonneg (1 + n46_W a)]
  have hV0 := n53_vv_Vol_pos h0 h1
  have hV1 := n53_vv_Vol_le_half h0 h1
  have hq : ∀ y : ℝ, 1 / 2 ≤ y → 2 * π * (2 * π * x) * (1 / 2) / 5 ≤
      2 * π * (2 * π * x) * y / ‖1 + 2 * n46_W a‖ := by
    intro y hy
    rw [div_le_div_iff₀ (by norm_num) h2W0]
    have : 0 ≤ 2 * π * (2 * π * x) := by positivity
    nlinarith [mul_le_mul hy h2W (by positivity) (by linarith)]
  have hC := n53_vv_Cl2_pos
  have hc1 : 0 ≤ Cl2 (π / 3) / (2 * π * x) := by positivity
  have hc2 : 0 ≤ n53_Vol a / (2 * π * x) := by positivity
  constructor
  · rw [n63_c_norm_M13 hx, hmd]
    gcongr
    linarith
  · rw [n63_c_norm_Mdec h0 h1 hx, hmd]
    gcongr

/-- **Each fixed `X`**: bounded relative errors. -/
theorem n63_c_small {X : ℕ} (hX : 0 < X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a → a < 1 →
      ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        B * ‖n53_Pi a X‖ ∧
      ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        B * ‖n53_Pi a X‖ ∧
      ∃ r : ℂ, ‖r‖ ≤ B ∧
        I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_L0 a X * (1 + r) := by
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  set x := n46_xX X
  obtain ⟨Bm, hBm⟩ := n63_c_FI_bdd hx (-1)
  obtain ⟨Bp, hBp⟩ := n63_c_FI_bdd hx 1
  obtain ⟨B0, hB0⟩ := n63_c_FI_bdd hx 0
  obtain ⟨m, hm, hml⟩ := n63_c_M_lower hx
  set B := (|Bm| + |Bp| + |B0|) / m + 1
  have hB0' : 0 ≤ (|Bm| + |Bp| + |B0|) / m := by positivity
  refine ⟨B, by positivity, fun a h0 h1 ↦ ?_⟩
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  obtain ⟨hm1, hm2⟩ := hml a h0 h1
  have hn := (n63_c_PM13 h0 h1 hX).2
  have hPi0 := norm_nonneg (n53_Pi a X)
  have hPn := norm_nonneg (n33_P x)
  -- `‖P‖·‖I‖ ≤ (B − 1)‖Π‖` if `‖I‖ ≤ |Bm| + |Bp| + |B0|`
  have key : ∀ J : ℂ, ‖J‖ ≤ |Bm| + |Bp| + |B0| →
      ‖n33_P x‖ * ‖J‖ ≤ (|Bm| + |Bp| + |B0|) / m * ‖n53_Pi a X‖ := by
    intro J hJ
    rw [← hn]
    have h2 : ‖J‖ ≤ (|Bm| + |Bp| + |B0|) / m * ‖n51_M13 a (n46_W a) x‖ := by
      refine hJ.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hm1 (by positivity)
    calc ‖n33_P x‖ * ‖J‖ ≤ ‖n33_P x‖ * ((|Bm| + |Bp| + |B0|) / m * ‖n51_M13 a (n46_W a) x‖) :=
          mul_le_mul_of_nonneg_left h2 hPn
      _ = _ := by ring
  have hsplit : ∀ J : ℂ, ‖J‖ ≤ |Bm| + |Bp| + |B0| → ∀ u : ℂ, ‖u‖ = 1 →
      ‖-I * n33_P x * u * J - n53_Pi a X‖ ≤ B * ‖n53_Pi a X‖ := by
    intro J hJ u hu
    calc ‖-I * n33_P x * u * J - n53_Pi a X‖ ≤ ‖-I * n33_P x * u * J‖ + ‖n53_Pi a X‖ :=
          norm_sub_le _ _
      _ = ‖n33_P x‖ * ‖J‖ + ‖n53_Pi a X‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, hu]; ring
      _ ≤ (|Bm| + |Bp| + |B0|) / m * ‖n53_Pi a X‖ + ‖n53_Pi a X‖ := by
          linarith [key J hJ]
      _ = B * ‖n53_Pi a X‖ := by ring
  have hJm : ‖n29_FI (π / 18) x ((a - 1) / z9_b x)‖ ≤ |Bm| + |Bp| + |B0| := by
    have := hBm a ha
    rw [show ((a : ℂ) + -1) = a - 1 by ring] at this
    linarith [le_abs_self Bm, abs_nonneg Bp, abs_nonneg B0]
  have hJp : ‖n29_FI (π / 18) x ((a + 1) / z9_b x)‖ ≤ |Bm| + |Bp| + |B0| := by
    linarith [hBp a ha, le_abs_self Bp, abs_nonneg Bm, abs_nonneg B0]
  have hJ0 : ‖n29_FI (π / 18) x (a / z9_b x)‖ ≤ |Bm| + |Bp| + |B0| := by
    have := hB0 a ha
    rw [add_zero] at this
    linarith [le_abs_self B0, abs_nonneg Bm, abs_nonneg Bp]
  refine ⟨?_, ?_, ?_⟩
  · have := hsplit _ hJm (cexp (-(π * I * a))) (n63_c_norm_e a)
    exact this
  · have := hsplit (cexp (2 * π * I * a) ^ X * n29_FI (π / 18) x ((a + 1) / z9_b x))
      (by rw [norm_mul, n63_c_norm_z, one_mul]; exact hJp) (cexp (-(π * I * a)))
      (n63_c_norm_e a)
    rw [show -I * n33_P x * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
        n29_FI (π / 18) x ((a + 1) / z9_b x) = -I * n33_P x * cexp (-(π * I * a)) *
        (cexp (2 * π * I * a) ^ X * n29_FI (π / 18) x ((a + 1) / z9_b x)) by ring]
    exact this
  · have hM0 := n63_c_Mdec_ne h0 h1 hx
    refine ⟨n29_FI (π / 18) x (a / z9_b x) / n63_c_Mdec a x - 1, ?_, ?_⟩
    · calc ‖n29_FI (π / 18) x (a / z9_b x) / n63_c_Mdec a x - 1‖ ≤
          ‖n29_FI (π / 18) x (a / z9_b x) / n63_c_Mdec a x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ (|Bm| + |Bp| + |B0|) / m + 1 := by
          rw [norm_one, norm_div]
          have hMp : 0 < ‖n63_c_Mdec a x‖ := hm.trans_le hm2
          have : ‖n29_FI (π / 18) x (a / z9_b x)‖ / ‖n63_c_Mdec a x‖ ≤ (|Bm| + |Bp| + |B0|) / m :=
            div_le_div₀ (by positivity) hJ0 hm hm2
          linarith
    · rw [n63_c_L0]; field_simp; ring

/-- **The uniform estimates for every `X ≥ 1`.** -/
theorem n63_c_all :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
      (0.01 ≤ a → ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        C₀ / X * ‖n53_Pi a X‖) ∧
      (a ≤ 0.15 → ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        C₀ / X * ‖n53_Pi a X‖) ∧
      ∃ r : ℂ, ‖r‖ ≤ C₀ / X ∧
        I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_L0 a X * (1 + r) := by
  obtain ⟨C₁, hC₁, X₁, h₁⟩ := n63_c_unif_rho1
  obtain ⟨Cp, hCp, Xp, hp⟩ := n63_c_unif_rhop
  obtain ⟨C₂, hC₂, X₂, h₂⟩ := n63_c_unif_rho2
  set X₀ := max X₁ (max Xp X₂)
  have hsm : ∀ X : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (0 < X → ∀ a : ℝ, 0 < a → a < 1 →
      ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
          n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        B * ‖n53_Pi a X‖ ∧
      ‖-I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) - n53_Pi a X‖ ≤
        B * ‖n53_Pi a X‖ ∧
      ∃ r : ℂ, ‖r‖ ≤ B ∧
        I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
          n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) = n63_c_L0 a X * (1 + r)) := by
    intro X
    rcases Nat.eq_zero_or_pos X with h | h
    · exact ⟨0, le_rfl, fun h' ↦ absurd h' (by omega)⟩
    · obtain ⟨B, hB, hb⟩ := n63_c_small h
      exact ⟨B, hB, fun _ ↦ hb⟩
  choose B hB0 hB using hsm
  set Cs := ∑ X ∈ Finset.range X₀, (X : ℝ) * B X
  have hCs : ∀ X < X₀, (X : ℝ) * B X ≤ Cs := fun X hX ↦
    Finset.single_le_sum (f := fun X : ℕ ↦ (X : ℝ) * B X)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (hB0 i)) (Finset.mem_range.2 hX)
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) (hB0 i)
  set C₀ := C₁ + Cp + C₂ + Cs with hC0d
  refine ⟨C₀, by positivity, fun X hX a h0 h1 ↦ ?_⟩
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hle : ∀ c : ℝ, c ≤ C₀ → c / X ≤ C₀ / X := fun c hc ↦ by gcongr
  rcases lt_or_ge X X₀ with hs | hl
  · obtain ⟨b1, b2, r, hr, hE⟩ := hB X hX a h0 h1
    have hBX : B X ≤ C₀ / X := by
      rw [le_div_iff₀ hXr, mul_comm]
      have := hCs X hs
      linarith
    have hPi0 := norm_nonneg (n53_Pi a X)
    refine ⟨fun _ ↦ b1.trans (by gcongr), fun _ ↦ b2.trans (by gcongr), r, hr.trans hBX, hE⟩
  · have hX1 : X₁ ≤ X := (le_max_left _ _).trans hl
    have hXp : Xp ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
    have hX2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
    have hPi0 := norm_nonneg (n53_Pi a X)
    refine ⟨fun ha ↦ (h₁ X hX1 a ha h1).trans ?_, fun ha ↦ (hp X hXp a h0 ha).trans ?_, ?_⟩
    · gcongr; rw [hC0d]; linarith
    · gcongr; rw [hC0d]; linarith
    · obtain ⟨r, hr, hE⟩ := h₂ X hX2 a h0 h1
      exact ⟨r, hr.trans (hle _ (by rw [hC0d]; linarith)), hE⟩

end MockTheta.N63
