module

public import MockTheta.N56T288
public import MockTheta.N56T283
public import MockTheta.N53T284B
public import MockTheta.N50T282
public import MockTheta.N51T10
import Mathlib.Tactic

/-!
# Uniform amplitude of `i·P·e^{−πia}·c_X(a)` (auxiliary for v258 Corollary 120)

Notation of v258 §0: `X` odd, `x = 1/X` (`N50.n50_t282_x0 X`), `P = N33.n33_P x`,
`c_X(a) = N56.n56_cX (π/18) X a`, `Π(a, X) = N53.n53_Pi a X`.

* `n59_amp_unif`: for `0 < a₁ ≤ a₂ < 1` there are `C`, `X₀` with
  `i·P·e^{−πia}·c_X(a) = Π(a, X)·(1 + e)`, `|e| ≤ C/X`, for all `X ≥ X₀` and `a ∈ [a₁, a₂]`.

Proof as in v258 (proof of Corollary 120): `c_X(a) = −I((a−1)/b)·(1 + ρ)` (`N56.n56_thm288`,
`|ρ| ≤ 2φe^{−m_K·X/π} < 1`), `|I((a−1)/b) − M| ≤ K·x·|M|` uniformly (`N56.n56_thm13_unif`),
`−i·P·e^{−πia}·M = Π·e^{t/6}` (`N51.n51_main15_eq`, `N56.n56_Pi_eq`) and `|e^{t/6} − 1| ≤ πx`.
-/

@[expose] public section

open Complex Set
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56

/-- `e^{−y} ≤ 1/y` for `y > 0`. -/
lemma n59_exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, le_div_iff₀ hy, inv_mul_le_iff₀ (Real.exp_pos y)]
  linarith [Real.add_one_le_exp y]

/-- Uniform amplitude: `i·P·e^{−πia}·c_X(a) = Π(a, X)·(1 + e)` with `|e| ≤ C/X` for all
`X ≥ X₀` and `a ∈ [a₁, a₂] ⊂ (0, 1)` (v258, proof of Corollary 120). -/
theorem n59_amp_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) (h12 : a₁ ≤ a₂) :
    ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X → ∀ a ∈ Set.Icc a₁ a₂,
      ∃ e : ℂ, ‖e‖ ≤ C / X ∧
        I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) * N56.n56_cX (π / 18) X a =
          n53_Pi a X * (1 + e) := by
  have hpi := Real.pi_pos
  have hg1 := Real.one_lt_goldenRatio
  obtain ⟨mK, hmK, -, hmin, X₁, h288⟩ := n56_thm288 h0 h1 h12
  obtain ⟨x₁, hx₁, K, h13⟩ := n56_thm13_unif h0 h1
  set Cr : ℝ := π + |K| with hCr
  set Cρ : ℝ := 2 * φ * π / mK with hCρ
  have hCr0 : 0 ≤ Cr := by positivity
  set X₀ : ℕ := max X₁ (⌈1 / x₁⌉₊ + 1) with hX₀
  refine ⟨2 * Cr + Cρ, X₀, fun X hX hXX a ha ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hXX
  have hX2 : ⌈1 / x₁⌉₊ + 1 ≤ X := (le_max_right _ _).trans hXX
  have hXpos : (0 : ℝ) < X := by
    have : 0 < X := by omega
    exact_mod_cast this
  set x : ℝ := 1 / X with hxdef
  have hx : 0 < x := by positivity
  have hxx : x ≤ x₁ := by
    have hc : (1 / x₁ : ℝ) ≤ ⌈1 / x₁⌉₊ := Nat.le_ceil _
    have hc2 : ((⌈1 / x₁⌉₊ + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX2
    push_cast at hc2
    rw [hxdef, div_le_iff₀ hXpos]
    rw [div_le_iff₀ hx₁] at hc
    nlinarith
  obtain ⟨ρ, hcX, -, hρ, -, hρ1, -, -⟩ := h288 X hX hX1 a ha (π / 18) (by positivity)
    (by linarith)
  -- `ρ` bound
  have hρ2 : ‖ρ‖ ≤ Cρ / X := by
    refine hρ.trans ?_
    have hy : 0 < mK * X / π := by positivity
    have := n59_exp_neg_le hy
    calc 2 * φ * Real.exp (-(n53_Vol a * X / π))
        ≤ 2 * φ * Real.exp (-(mK * X / π)) := by
          gcongr; exact hmin a ha
      _ ≤ 2 * φ * (1 / (mK * X / π)) := by gcongr
      _ = Cρ / X := by rw [hCρ]; field_simp
  have hρlt : ‖ρ‖ < 1 := lt_of_le_of_lt (hρ.trans (by
    gcongr; exact hmin a ha)) hρ1
  -- the main-term identity
  set W := n46_W a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n46_W_eq]; congr 1; ring
  have hWi : 0 < W.im := n46_W_im_pos ha0 ha1
  have hmain := n51_main15_eq ha0 ha1 hW hWi hx
  have hPi : n53_Pi a X = n51_Main15 a W x := n56_Pi_eq ha0 ha1 X
  have hPi0 : n51_Main15 a W x ≠ 0 := hPi ▸ n53_Pi_ne ha0 ha1 hXpos
  have hb := h13 a ha (π / 18) (by positivity) (by linarith) x hx hxx
  have eM : n51_M13 a W x = 1 / (2 * π * z9_b x) * (-I) *
      (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) := by
    rw [n51_M13, n29_b_real hx, n51_V13, n51_gV, n51_t]
  rw [← eM] at hb
  have hcast : n50_t282_x0 X = (x : ℂ) := rfl
  rw [hcast, hcX, hPi]
  set P := n33_P x
  set E := cexp (-(π * I * a)) with hEdef
  set I1 := n29_FI (π / 18) ((1 / X : ℝ) : ℂ) ((a - 1) / z9_b ((1 / X : ℝ) : ℂ))
  have hI1 : I1 = n29_FI (π / 18) x ((a - 1) / z9_b x) := rfl
  set M13 := n51_M13 a W x
  set Mn := n51_Main15 a W x
  set c6 := cexp (n51_t x / 6)
  have hE : ‖E‖ = 1 := by
    rw [hEdef, show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hE6 : ‖c6‖ = 1 := n51_norm_exp_t6 x
  have hE6s : ‖c6 - 1‖ ≤ π * x := by
    refine (n51_norm_exp_t6_sub x).trans ?_
    rw [abs_of_pos hx]; nlinarith
  have hPM : ‖P * M13‖ = ‖Mn‖ := by
    have := congrArg norm hmain
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hE, hE6, norm_neg, norm_I] at this
    rw [norm_mul]; linarith
  set r : ℂ := (c6 - 1) + (-I * P * E * (I1 - M13)) / Mn with hr
  have hr1 : -I * P * E * I1 = Mn * (1 + r) := by
    rw [hr]; field_simp
    linear_combination hmain
  have hrb : ‖r‖ ≤ Cr / X := by
    have h2 : ‖(-I * P * E * (I1 - M13)) / Mn‖ ≤ |K| * x := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hPi0), norm_mul, norm_mul, norm_mul, hE,
        norm_neg, norm_I, ← hPM]
      calc 1 * ‖P‖ * 1 * ‖I1 - M13‖ = ‖P‖ * ‖I1 - M13‖ := by ring
        _ ≤ ‖P‖ * (K * x * ‖M13‖) := by gcongr
        _ ≤ ‖P‖ * (|K| * x * ‖M13‖) := by gcongr; exact le_abs_self K
        _ = |K| * x * ‖P * M13‖ := by rw [norm_mul]; ring
    calc ‖r‖ ≤ ‖c6 - 1‖ + ‖(-I * P * E * (I1 - M13)) / Mn‖ := norm_add_le _ _
      _ ≤ π * x + |K| * x := add_le_add hE6s h2
      _ = Cr / X := by rw [hCr, hxdef]; ring
  refine ⟨r + ρ + r * ρ, ?_, ?_⟩
  · have hrρ : ‖r * ρ‖ ≤ Cr / X := by
      rw [norm_mul]
      calc ‖r‖ * ‖ρ‖ ≤ Cr / X * 1 := by gcongr
        _ = Cr / X := mul_one _
    calc ‖r + ρ + r * ρ‖ ≤ ‖r‖ + ‖ρ‖ + ‖r * ρ‖ := norm_add₃_le
      _ ≤ Cr / X + Cρ / X + Cr / X := by gcongr
      _ = (2 * Cr + Cρ) / X := by ring
  · linear_combination (1 + ρ) * hr1
end MockTheta.N59
