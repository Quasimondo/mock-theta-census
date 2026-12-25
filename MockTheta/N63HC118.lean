module

public import MockTheta.N63HThm285
import Mathlib.Tactic

/-!
# v256 Corollaries 117 and 118: the kernel term and the volume rule in the layer `a = c/X`

Notation of `N63HThm285`: natural `X`, `x = 1/X`, `a = c/X`, `P = n33_P x`, `I`, `J` the
integrals of v12 at `x`, `Π = n53_Pi a X`, `E₀ = n63_c_E0 a X` (`= iPe^{−πia}z^X I(a/b)`),
`Π(1 + ρ₊) = n63_c_Rp a X`, `δ = J(a/b)/I(a/b) − 1` (Theorem 285 (3): `δ = K₃(1 + O(1/X))`),
`κ_e = (2√5/φ)^{1/2}`, `S_X = n50_t282_S X`, and at `X = 2M` the finite sum
`F = Σ_{n<M} q^{n(n+1)/2}zⁿ(−q; q)_n` of v22 Theorem 14 (as in `N63.n63_c_t279_one`).

* `n63_h_layer`, `n63_h_layer_one`: `|E₀/Π| = φ^{1−2c} + O(1/X)` at `a = c/X` and
  `|E₀/Π| = φ^{−1−2c} + O(1/X)` at `a = 1 − c/X`, for all natural `X` (both parities);
* `n63_h_cor117` (tagged): `|P(J − I)|/|Π| = κ_e·φ^{1−c}·X^{−1/2}·(1 + O_C(1/X))`;
* `n63_h_cor118` (tagged): the exact layer forms of `S_X/Π − 1` (odd `X`) and `F/Π − 1`
  (even `X`) and `| |Y/Π − 1| − φ^{1−2c} | ≤ K·X^{−1/2}`.
-/

@[expose] public section

open Complex Set Finset
open scoped Real goldenRatio QTheory

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N47
  MockTheta.N50 MockTheta.N53

/-- `| |E₀/Π| − T_dec | ≤ (C₀/X)·T_dec` for every `X ≥ 1` and `0 < a < 1`. -/
lemma n63_h_E0_div : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
    |‖n63_c_E0 a X / n53_Pi a X‖ - n53_Tdec a X| ≤ C₀ / X * n53_Tdec a X := by
  obtain ⟨C₀, hC₀, h⟩ := n63_c_rho2_abs
  refine ⟨C₀, hC₀, fun X hX a h0 h1 ↦ ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hPn : 0 < ‖n53_Pi a X‖ := norm_pos_iff.2 (n53_Pi_ne h0 h1 hX0)
  have hr := h X hX a h0 h1
  rw [norm_div]
  have e : ‖n63_c_E0 a X‖ / ‖n53_Pi a X‖ - n53_Tdec a X =
      (‖n63_c_E0 a X‖ - ‖n53_Pi a X‖ * n53_Tdec a X) / ‖n53_Pi a X‖ := by field_simp
  rw [e, abs_div, abs_of_pos hPn, div_le_iff₀ hPn]
  calc _ ≤ C₀ / X * (‖n53_Pi a X‖ * n53_Tdec a X) := hr
    _ = _ := by ring

/-- `|E₀/Π| = φ^{1−2c} + O(1/X)` uniformly for `0 < c ≤ C`, natural `X` of either parity. -/
lemma n63_h_layer {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ X₀ : ℕ, ∀ c : ℝ, 0 < c → c ≤ C → ∀ X : ℕ, X₀ ≤ X →
      |‖n63_c_E0 (c / X) X / n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)| ≤ K / X := by
  obtain ⟨K₁, hK₁⟩ := n63_d_Tdec_layer hC
  obtain ⟨C₀, hC₀, h⟩ := n63_h_E0_div
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  set B : ℝ := φ + |K₁|
  obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
  refine ⟨|K₁| + C₀ * B, by positivity, N, fun c hc hcC X hX ↦ ?_⟩
  have hXR : C + 1 < (X : ℝ) := hN.trans_le (by exact_mod_cast hX)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hXn : 0 < X := by exact_mod_cast hX0
  have hcX : c < X := by linarith
  have ha0 : 0 < c / X := div_pos hc hX0
  have ha1 : c / X < 1 := (div_lt_one hX0).2 hcX
  have hT := hK₁ c X hc hcC hX1 hcX
  have hTd0 : 0 ≤ n53_Tdec (c / X) X := by unfold n53_Tdec; positivity
  have hTB : n53_Tdec (c / X) X ≤ B := by
    have h1 := (abs_le.1 hT).2
    have hP1 : φ ^ (1 - 2 * c) ≤ φ := by
      calc φ ^ (1 - 2 * c) ≤ φ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
        _ = φ := Real.rpow_one φ
    have h2 : K₁ / X ≤ |K₁| := by
      calc K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
        _ ≤ |K₁| := div_le_self (abs_nonneg _) hX1
    linarith
  have hr := h X hXn (c / X) ha0 ha1
  have hK1X : K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
  have hCB : C₀ / X * n53_Tdec (c / X) X ≤ C₀ * B / X := by
    rw [div_mul_eq_mul_div, mul_comm C₀ B, mul_comm C₀ (n53_Tdec _ _)]
    gcongr
  calc |‖n63_c_E0 (c / X) X / n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)|
      ≤ |‖n63_c_E0 (c / X) X / n53_Pi (c / X) X‖ - n53_Tdec (c / X) X| +
          |n53_Tdec (c / X) X - φ ^ (1 - 2 * c)| := abs_sub_le _ _ _
    _ ≤ C₀ * B / X + |K₁| / X := by linarith
    _ = (|K₁| + C₀ * B) / X := by ring

/-- `|E₀/Π| = φ^{−1−2c} + O(1/X)` at `a = 1 − c/X`, uniformly for `0 < c ≤ C`, natural `X` of
either parity. -/
lemma n63_h_layer_one {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ X₀ : ℕ, ∀ c : ℝ, 0 < c → c ≤ C → ∀ X : ℕ, X₀ ≤ X →
      |‖n63_c_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - φ ^ (-1 - 2 * c)| ≤ K / X := by
  obtain ⟨K₁, hK₁⟩ := n63_d_Tdec_layer_one hC
  obtain ⟨C₀, hC₀, h⟩ := n63_h_E0_div
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  set B : ℝ := φ + |K₁|
  obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
  refine ⟨|K₁| + C₀ * B, by positivity, N, fun c hc hcC X hX ↦ ?_⟩
  have hXR : C + 1 < (X : ℝ) := hN.trans_le (by exact_mod_cast hX)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hXn : 0 < X := by exact_mod_cast hX0
  have hcX : c < X := by linarith
  have ha0 : 0 < 1 - c / X := by have := (div_lt_one hX0).2 hcX; linarith
  have ha1 : 1 - c / X < 1 := by have := div_pos hc hX0; linarith
  have hT := hK₁ c X hc hcC hX1 hcX
  have hTd0 : 0 ≤ n53_Tdec (1 - c / X) X := by unfold n53_Tdec; positivity
  have hTB : n53_Tdec (1 - c / X) X ≤ B := by
    have h1 := (abs_le.1 hT).2
    have hP1 : φ ^ (-1 - 2 * c) ≤ φ := by
      calc φ ^ (-1 - 2 * c) ≤ φ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
        _ = φ := Real.rpow_one φ
    have h2 : K₁ / X ≤ |K₁| := by
      calc K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
        _ ≤ |K₁| := div_le_self (abs_nonneg _) hX1
    linarith
  have hr := h X hXn (1 - c / X) ha0 ha1
  have hK1X : K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
  have hCB : C₀ / X * n53_Tdec (1 - c / X) X ≤ C₀ * B / X := by
    rw [div_mul_eq_mul_div, mul_comm C₀ B, mul_comm C₀ (n53_Tdec _ _)]
    gcongr
  calc |‖n63_c_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - φ ^ (-1 - 2 * c)|
      ≤ |‖n63_c_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - n53_Tdec (1 - c / X) X| +
          |n53_Tdec (1 - c / X) X - φ ^ (-1 - 2 * c)| := abs_sub_le _ _ _
    _ ≤ C₀ * B / X + |K₁| / X := by linarith
    _ = (|K₁| + C₀ * B) / X := by ring

/-- The data of the layer: `I ≠ 0`, `δ = K₃(1 + O(1/X))`, `|E₀/Π| = φ^{1−2c} + O(1/X)`,
`|ρ₊| = O(1/X)`, with `a = c/X ≤ 0.15` and `K/X ≤ 1`. -/
lemma n63_h_data {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      (0 < c / X ∧ c / X < 1 ∧ c / X ≤ 0.15 ∧ 1 ≤ (X : ℝ) ∧ K / X ≤ 1) ∧
      n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) ≠ 0 ∧
      ‖n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) /
          n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) - 1 -
        n63_h_K3 c X‖ ≤ K / X * ‖n63_h_K3 c X‖ ∧
      |‖n63_c_E0 (c / X) X / n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)| ≤ K / X ∧
      ‖n63_c_Rp (c / X) X / n53_Pi (c / X) X - 1‖ ≤ K / X := by
  obtain ⟨X₃, K₃, hX₃, hK₃, h3⟩ := n63_h_thm285_three hC
  obtain ⟨K₁, hK₁, N₁, hL⟩ := n63_h_layer hC
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  set K := K₃ + K₁ + C₀ + 1
  refine ⟨X₃ + N₁ + 7 * C + K + 1, K, by positivity, by positivity,
    fun X hX c hc0 hc1 ↦ ?_⟩
  have hX0 : (0 : ℝ) < X := by linarith
  have hXn : 0 < X := by exact_mod_cast hX0
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have ha0 : 0 < c / X := div_pos hc0 hX0
  have ha15 : c / X ≤ 0.15 := by rw [div_le_iff₀ hX0]; linarith
  have ha1 : c / X < 1 := by linarith
  have hk : ∀ k : ℝ, 0 ≤ k → k ≤ K → k / X ≤ K / X := fun k _ hk ↦ by gcongr
  obtain ⟨h3a, h3b⟩ := h3 X (by linarith) c hc0 hc1
  have hN : N₁ ≤ X := by
    have : (N₁ : ℝ) ≤ X := by linarith
    exact_mod_cast this
  refine ⟨⟨ha0, ha1, ha15, hX1, by rw [div_le_one hX0]; linarith⟩, h3a,
    h3b.trans (by gcongr; linarith), (hL c hc0 hc1 X hN).trans (hk _ hK₁ (by linarith)), ?_⟩
  have hPm := n53_Pi_ne ha0 ha1 hX0
  have hρ := (h2 X hXn (c / X) ha0 ha1).2.2 ha15
  rw [div_sub_one hPm, norm_div, div_le_iff₀ (norm_pos_iff.2 hPm)]
  exact hρ.trans (by gcongr; linarith)

/-- `1/X ≤ X^{−1/2}` for `X ≥ 1`. -/
lemma n63_h_inv_le_sqrt {X : ℝ} (hX : 1 ≤ X) (K : ℝ) (hK : 0 ≤ K) :
    K / X ≤ K / Real.sqrt X := by
  have hs : 1 ≤ Real.sqrt X := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; gcongr
  have : Real.sqrt X ≤ X := by
    calc Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := le_mul_of_one_le_right (by linarith) hs
      _ = X := Real.mul_self_sqrt (by linarith)
  exact div_le_div_of_nonneg_left hK (by linarith) this

/-- **v256 Corollary 117**: for `C > 0` there are `X₀`, `K` with
`| |P·(J(a/b) − I(a/b))|/|Π| − κ_e·φ^{1−c}·X^{−1/2} | ≤ (K/X)·κ_e·φ^{1−c}·X^{−1/2}`,
`κ_e = (2√5/φ)^{1/2}`, for all natural `X ≥ X₀` and `0 < c ≤ C`, `a = c/X`.

Scope: natural `X ≥ X₀` of either parity (as in the text), `x = 1/X`, `P = n33_P x`, `I`, `J` the
integrals of v12 at `x`, `Π = n53_Pi a X`; `1 + O_C(1/X)` is a relative error `≤ K/X`. Proof as
in the text: `|P·I| = |E₀|`, `|E₀/Π| = φ^{1−2c} + O(1/X)` (`n63_h_layer`, from v255 Theorem 284
(2) at both parities) and `|δ|` from Theorem 285 (3).
[formalises: v256 Corollary 117] -/
theorem n63_h_cor117 {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      |‖n33_P (n46_xX X) *
          (n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) -
            n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)))‖ /
          ‖n53_Pi (c / X) X‖ - Real.sqrt (2 * √5 / φ) * φ ^ (1 - c) * (Real.sqrt X)⁻¹| ≤
        K / X * (Real.sqrt (2 * √5 / φ) * φ ^ (1 - c) * (Real.sqrt X)⁻¹) := by
  obtain ⟨X₀, K, hX₀, hK, hd⟩ := n63_h_data hC
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  set m := φ ^ (1 - 2 * C)
  have hm : 0 < m := Real.rpow_pos_of_pos hφ0 _
  refine ⟨X₀, 2 * K / m + K, hX₀, by positivity, fun X hX c hc0 hc1 ↦ ?_⟩
  obtain ⟨⟨ha0, ha1, -, hX1, hKX⟩, hI0, hδ, hα, -⟩ := hd X hX c hc0 hc1
  have hX0 : (0 : ℝ) < X := by linarith
  set a := c / (X : ℝ)
  set J := n29_FJ (π / 18) (n46_xX X) ((a : ℂ) / z9_b (n46_xX X))
  set Ii := n29_FI (π / 18) (n46_xX X) ((a : ℂ) / z9_b (n46_xX X))
  set P := n33_P (n46_xX X)
  set PV := n53_Pi a X
  have hPm := n53_Pi_ne ha0 ha1 hX0
  have hPn := norm_pos_iff.2 hPm
  set δ := J / Ii - 1
  set α := ‖n63_c_E0 a X / PV‖
  set Bn := ‖n63_h_K3 c X‖
  have hBn : Bn = Real.sqrt (2 * √5 / φ) * φ ^ c * (Real.sqrt X)⁻¹ := n63_h_norm_K3 c X
  have hBn0 : 0 ≤ Bn := norm_nonneg _
  -- `|P(J − I)|/|Π| = α·|δ|`
  have hE : ‖n63_c_E0 a X‖ = ‖P‖ * ‖Ii‖ := by
    unfold n63_c_E0
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, n63_c_norm_e, n63_c_norm_z]
    ring
  have hJI : J - Ii = Ii * δ := by simp only [δ]; field_simp
  have hlhs : ‖P * (J - Ii)‖ / ‖PV‖ = α * ‖δ‖ := by
    simp only [α]
    rw [hJI, norm_div, hE, norm_mul, norm_mul]
    field_simp
  -- `|δ| = Bn(1 + O(1/X))`
  have hδ1 : |‖δ‖ - Bn| ≤ K / X * Bn := (abs_norm_sub_norm_le _ _).trans hδ
  have hδ2 : ‖δ‖ ≤ 2 * Bn := by
    have := (abs_le.1 hδ1).2
    nlinarith
  -- the target
  have hT : Real.sqrt (2 * √5 / φ) * φ ^ (1 - c) * (Real.sqrt X)⁻¹ = φ ^ (1 - 2 * c) * Bn := by
    rw [hBn, show (1 - c) = (1 - 2 * c) + c by ring, Real.rpow_add hφ0]
    ring
  have hpc : m ≤ φ ^ (1 - 2 * c) := Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
  rw [hlhs, hT]
  have hpc0 : 0 < φ ^ (1 - 2 * c) := hm.trans_le hpc
  calc |α * ‖δ‖ - φ ^ (1 - 2 * c) * Bn|
      = |(α - φ ^ (1 - 2 * c)) * ‖δ‖ + φ ^ (1 - 2 * c) * (‖δ‖ - Bn)| := by ring_nf
    _ ≤ |α - φ ^ (1 - 2 * c)| * ‖δ‖ + φ ^ (1 - 2 * c) * |‖δ‖ - Bn| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_norm, abs_of_pos hpc0]
    _ ≤ K / X * (2 * Bn) + φ ^ (1 - 2 * c) * (K / X * Bn) := by gcongr
    _ ≤ (2 * K / m + K) / X * (φ ^ (1 - 2 * c) * Bn) := by
        have h1 : K / X * (2 * Bn) ≤ 2 * K / m / X * (φ ^ (1 - 2 * c) * Bn) := by
          have : 2 * K / m / X * (φ ^ (1 - 2 * c) * Bn) =
              K / X * (2 * Bn) * (φ ^ (1 - 2 * c) / m) := by field_simp
          rw [this]
          have : 1 ≤ φ ^ (1 - 2 * c) / m := by rw [le_div_iff₀ hm]; linarith
          have : 0 ≤ K / X * (2 * Bn) := by positivity
          nlinarith
        have h2 : (2 * K / m + K) / X * (φ ^ (1 - 2 * c) * Bn) =
            2 * K / m / X * (φ ^ (1 - 2 * c) * Bn) + φ ^ (1 - 2 * c) * (K / X * Bn) := by ring
        linarith

/-- `z^X = e^{2πic}` at `a = c/X`. -/
lemma n63_h_zX (c : ℝ) {X : ℕ} (hX : 0 < X) :
    cexp (2 * π * I * ((c / X : ℝ) : ℂ)) ^ X = cexp (2 * π * I * c) := by
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hX)
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

lemma n63_h_abs3 (u v ρ : ℂ) (T : ℝ) : |‖u + v + ρ‖ - T| ≤ |‖u‖ - T| + ‖v‖ + ‖ρ‖ := by
  have h1 : |‖u + v + ρ‖ - ‖u‖| ≤ ‖v‖ + ‖ρ‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show u + v + ρ - u = v + ρ by ring]; exact norm_add_le _ _
  calc |‖u + v + ρ‖ - T| ≤ |‖u + v + ρ‖ - ‖u‖| + |‖u‖ - T| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **v256 Corollary 118**: for `C > 0` there are `X₀`, `K` such that, with `a = c/X`,
`0 < c ≤ C`, `δ = J(a/b)/I(a/b) − 1` (Theorem 285 (3)) and `ρ₊ = Π(1 + ρ₊)/Π − 1`:
(1) for odd `X ≥ X₀`: `I(a/b) ≠ 0` and
`S_X/Π − 1 = (E₀/Π)·[e^{−2πic} + (e^{−2πic} − 2)·δ] + ρ₊`, `|ρ₊| ≤ K/X`;
(2) for even `X = 2M ≥ X₀`: `I(a/b) ≠ 0` and `F/Π − 1 = (E₀/Π)·e^{−2πic}·(1 + δ) + ρ₊`,
`|ρ₊| ≤ K/X`;
(3) in both cases `| |Y/Π − 1| − φ^{1−2c} | ≤ K·X^{−1/2}` (`Y = S_X`, resp. `F`).

Scope: `S_X = n50_t282_S X` at odd `X`, `F` the finite sum of v22 Theorem 14 at `X = 2M` (as in
`n63_c_t279_one`), `E₀ = n63_c_E0 a X`, `Π(1 + ρ₊) = n63_c_Rp a X`, the integrals of v12 at
`x = 1/X`; the identities (1), (2) are exact for `X ≥ X₀` (where `I(a/b) ≠ 0`), `δ` is the exact
quotient, and its asymptotics is `n63_h_thm285_three`. Proof as in the text (v255 Theorem 284 (1),
v252 Lemma P342 (2), `n63_h_layer`, Theorem 285 (3)).
[formalises: v256 Corollary 118] -/
theorem n63_h_cor118 {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧
      (∀ X : ℕ, Odd X → X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
        n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) ≠ 0 ∧
        n50_t282_S X (cexp (2 * π * I * ((c / X : ℝ) : ℂ))) / n53_Pi (c / X) X - 1 =
          n63_c_E0 (c / X) X / n53_Pi (c / X) X *
            (cexp (-(2 * π * I * c)) + (cexp (-(2 * π * I * c)) - 2) *
              (n29_FJ (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) /
                n29_FI (π / 18) (n46_xX X) (((c / X : ℝ) : ℂ) / z9_b (n46_xX X)) - 1)) +
          (n63_c_Rp (c / X) X / n53_Pi (c / X) X - 1) ∧
        ‖n63_c_Rp (c / X) X / n53_Pi (c / X) X - 1‖ ≤ K / X ∧
        |‖n50_t282_S X (cexp (2 * π * I * ((c / X : ℝ) : ℂ))) / n53_Pi (c / X) X - 1‖ -
          φ ^ (1 - 2 * c)| ≤ K / Real.sqrt X) ∧
      (∀ M : ℕ, X₀ ≤ (2 * M : ℕ) → ∀ c : ℝ, 0 < c → c ≤ C →
        n29_FI (π / 18) (n46_xX (2 * M))
          (((c / (2 * M : ℕ) : ℝ) : ℂ) / z9_b (n46_xX (2 * M))) ≠ 0 ∧
        (∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * ((c / (2 * M : ℕ) : ℝ) : ℂ)) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi (c / (2 * M : ℕ)) (2 * M : ℕ) - 1 =
          n63_c_E0 (c / (2 * M : ℕ)) (2 * M) / n53_Pi (c / (2 * M : ℕ)) (2 * M : ℕ) *
            cexp (-(2 * π * I * c)) *
            (1 + (n29_FJ (π / 18) (n46_xX (2 * M))
                (((c / (2 * M : ℕ) : ℝ) : ℂ) / z9_b (n46_xX (2 * M))) /
              n29_FI (π / 18) (n46_xX (2 * M))
                (((c / (2 * M : ℕ) : ℝ) : ℂ) / z9_b (n46_xX (2 * M))) - 1)) +
          (n63_c_Rp (c / (2 * M : ℕ)) (2 * M) / n53_Pi (c / (2 * M : ℕ)) (2 * M : ℕ) - 1) ∧
        ‖n63_c_Rp (c / (2 * M : ℕ)) (2 * M) / n53_Pi (c / (2 * M : ℕ)) (2 * M : ℕ) - 1‖ ≤
          K / (2 * M : ℕ) ∧
        |‖(∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * ((c / (2 * M : ℕ) : ℝ) : ℂ)) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / n53_Pi (c / (2 * M : ℕ)) (2 * M : ℕ) - 1‖ -
          φ ^ (1 - 2 * c)| ≤ K / Real.sqrt (2 * M : ℕ)) := by
  obtain ⟨X₀, K, hX₀, hK, hd⟩ := n63_h_data hC
  obtain ⟨C₄, -, h284⟩ := n63_c_t284
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  set ke := Real.sqrt (2 * √5 / φ)
  have hke : 0 ≤ ke := Real.sqrt_nonneg _
  set G := ke * φ ^ C
  have hG : 0 ≤ G := by have := Real.rpow_pos_of_pos hφ0 C; positivity
  set K' := 3 * K + 6 * (φ + 1) * G
  have hK'K : K ≤ K' := by have : 0 ≤ 6 * (φ + 1) * G := by positivity
                           linarith
  -- the common estimate (3)
  have est : ∀ X : ℕ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C → ∀ (w δ ρ α m : ℂ),
      ‖w‖ = 1 → ‖m‖ ≤ 3 → ‖ρ‖ ≤ K / X →
      |‖α‖ - φ ^ (1 - 2 * c)| ≤ K / X → ‖δ - n63_h_K3 c X‖ ≤ K / X * ‖n63_h_K3 c X‖ →
      |‖α * w + α * m * δ + ρ‖ - φ ^ (1 - 2 * c)| ≤ K' / Real.sqrt X := by
    intro X hX c hc0 hc1 w δ ρ α m hw hm hρ hα hδ
    obtain ⟨⟨-, -, -, hX1, hKX⟩, -⟩ := hd X hX c hc0 hc1
    have hX0 : (0 : ℝ) < X := by linarith
    have hs := Real.sqrt_pos.2 hX0
    set Bn := ‖n63_h_K3 c X‖
    have hBn : Bn ≤ G / Real.sqrt X := by
      simp only [Bn]
      rw [n63_h_norm_K3, ← div_eq_mul_inv]
      change _ ≤ ke * φ ^ C / Real.sqrt X
      gcongr
      exact hφ1.le
    have hδ2 : ‖δ‖ ≤ 2 * Bn := by
      have := norm_le_norm_add_norm_sub' δ (n63_h_K3 c X)
      have h1 : K / X * Bn ≤ Bn := by
        have := norm_nonneg (n63_h_K3 c X)
        nlinarith
      linarith
    have hα1 : ‖α‖ ≤ φ + 1 := by
      have := (abs_le.1 hα).2
      have : φ ^ (1 - 2 * c) ≤ φ := by
        calc φ ^ (1 - 2 * c) ≤ φ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
          _ = φ := Real.rpow_one φ
      linarith
    have h3 := n63_h_abs3 (α * w) (α * m * δ) ρ (φ ^ (1 - 2 * c))
    rw [norm_mul α w, hw, mul_one] at h3
    have hv : ‖α * m * δ‖ ≤ 6 * (φ + 1) * G / Real.sqrt X := by
      rw [norm_mul, norm_mul]
      calc ‖α‖ * ‖m‖ * ‖δ‖ ≤ (φ + 1) * 3 * (2 * (G / Real.sqrt X)) := by
            gcongr
            exact hδ2.trans (by gcongr)
        _ = 6 * (φ + 1) * G / Real.sqrt X := by ring
    have hKs := n63_h_inv_le_sqrt hX1 K hK.le
    calc _ ≤ K / X + 6 * (φ + 1) * G / Real.sqrt X + K / X := by linarith
      _ ≤ K / Real.sqrt X + 6 * (φ + 1) * G / Real.sqrt X + K / Real.sqrt X := by linarith
      _ ≤ K' / Real.sqrt X := by
          rw [← add_div, ← add_div]; gcongr; simp only [K']; linarith
  refine ⟨X₀, K', hX₀, by positivity, fun X hXo hX c hc0 hc1 ↦ ?_,
    fun M hX c hc0 hc1 ↦ ?_⟩
  · obtain ⟨⟨ha0, ha1, -, hX1, -⟩, hI0, hδ, hα, hρ⟩ := hd X hX c hc0 hc1
    have hX0 : (0 : ℝ) < X := by linarith
    have hXn : 0 < X := hXo.pos
    obtain ⟨⟨-, hS, -⟩, -⟩ := h284 X hXo (c / X) ha0 ha1
    set a := c / (X : ℝ)
    set PV := n53_Pi a X
    have hPm : PV ≠ 0 := n53_Pi_ne ha0 ha1 hX0
    set J := n29_FJ (π / 18) (n46_xX X) ((a : ℂ) / z9_b (n46_xX X))
    set Ii := n29_FI (π / 18) (n46_xX X) ((a : ℂ) / z9_b (n46_xX X))
    have hz := n63_h_zX c hXn
    have hz0 : cexp (2 * π * I * c) ≠ 0 := Complex.exp_ne_zero _
    have hw : cexp (-(2 * π * I * c)) = (cexp (2 * π * I * a) ^ X)⁻¹ := by
      rw [hz, Complex.exp_neg]
    have hid : n50_t282_S X (cexp (2 * π * I * (a : ℂ))) / PV - 1 =
        n63_c_E0 a X / PV * (cexp (-(2 * π * I * c)) + (cexp (-(2 * π * I * c)) - 2) *
          (J / Ii - 1)) + (n63_c_Rp a X / PV - 1) := by
      rw [hS, hw]
      unfold n63_c_E0 n63_c_EJ
      have hzX : cexp (2 * π * I * a) ^ X ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      field_simp
      ring
    refine ⟨hI0, hid, hρ.trans (by gcongr), ?_⟩
    rw [hid, show n63_c_E0 a X / PV * (cexp (-(2 * π * I * c)) + (cexp (-(2 * π * I * c)) - 2) *
        (J / Ii - 1)) = n63_c_E0 a X / PV * cexp (-(2 * π * I * c)) + n63_c_E0 a X / PV *
          (cexp (-(2 * π * I * c)) - 2) * (J / Ii - 1) by ring]
    refine est X hX c hc0 hc1 (cexp (-(2 * π * I * c))) (J / Ii - 1) (n63_c_Rp a X / PV - 1)
      (n63_c_E0 a X / PV) (cexp (-(2 * π * I * c)) - 2) ?_ ?_ hρ hα hδ
    · rw [show -(2 * (π : ℂ) * I * c) = ((-(2 * π * c)) : ℝ) * I by push_cast; ring,
        n63_c_norm_unit]
    · have : ‖cexp (-(2 * π * I * c))‖ = 1 := by
        rw [show -(2 * (π : ℂ) * I * c) = ((-(2 * π * c)) : ℝ) * I by push_cast; ring,
          n63_c_norm_unit]
      refine (norm_sub_le _ _).trans ?_
      rw [this, Complex.norm_two]; norm_num
  · obtain ⟨⟨ha0, ha1, -, hX1, -⟩, hI0, hδ, hα, hρ⟩ := hd (2 * M) hX c hc0 hc1
    have hX0 : (0 : ℝ) < (2 * M : ℕ) := by linarith
    have hXn : 0 < 2 * M := by exact_mod_cast hX0
    have hM : 0 < M := by omega
    set a := c / ((2 * M : ℕ) : ℝ)
    set PV := n53_Pi a (2 * M : ℕ)
    have hPm : PV ≠ 0 := n53_Pi_ne ha0 ha1 hX0
    set J := n29_FJ (π / 18) (n46_xX (2 * M)) ((a : ℂ) / z9_b (n46_xX (2 * M)))
    set Ii := n29_FI (π / 18) (n46_xX (2 * M)) ((a : ℂ) / z9_b (n46_xX (2 * M)))
    have hz := n63_h_zX c hXn
    have hw : cexp (-(2 * π * I * c)) = (cexp (2 * π * I * a) ^ (2 * M))⁻¹ := by
      rw [hz, Complex.exp_neg]
    have hF := n63_c_F_eq hM ha1.le (a := a)
    have hid : (∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * (a : ℂ)) ^ n * (-n47_q0 (2 * M); n47_q0 (2 * M))_n) / PV - 1 =
          n63_c_E0 a (2 * M) / PV * cexp (-(2 * π * I * c)) * (1 + (J / Ii - 1)) +
          (n63_c_Rp a (2 * M) / PV - 1) := by
      have hc : (∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
            cexp (2 * π * I * (a : ℂ)) ^ n * (-n47_q0 (2 * M); n47_q0 (2 * M))_n) =
          ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
            (-n47_q0 (2 * M); n47_q0 (2 * M))_n := rfl
      rw [hc, hF, hw]
      unfold n63_c_E0
      have hzX : cexp (2 * π * I * a) ^ (2 * M) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      field_simp
      ring
    refine ⟨hI0, hid, hρ.trans (by gcongr), ?_⟩
    rw [hid, show n63_c_E0 a (2 * M) / PV * cexp (-(2 * π * I * c)) * (1 + (J / Ii - 1)) =
        n63_c_E0 a (2 * M) / PV * cexp (-(2 * π * I * c)) +
          n63_c_E0 a (2 * M) / PV * cexp (-(2 * π * I * c)) * (J / Ii - 1) by ring]
    have hn : ‖cexp (-(2 * π * I * c))‖ = 1 := by
      rw [show -(2 * (π : ℂ) * I * c) = ((-(2 * π * c)) : ℝ) * I by push_cast; ring,
        n63_c_norm_unit]
    exact est (2 * M) hX c hc0 hc1 (cexp (-(2 * π * I * c))) (J / Ii - 1)
      (n63_c_Rp a (2 * M) / PV - 1) (n63_c_E0 a (2 * M) / PV) (cexp (-(2 * π * I * c)))
      hn (by rw [hn]; norm_num) hρ hα hδ

end MockTheta.N63
