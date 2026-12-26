module

public import MockTheta.N77K9MBulk
public import MockTheta.N77K9MHead
public import MockTheta.N74MMid
public import MockTheta.N74MP102
import Mathlib.Tactic

/-!
# v121 Theorem 124 for `G(ε)` on the ray `α = 3/2`: the bulk off the band

On the ray `x = ρ·e^{iε}, ε = π/2 − 3/2` (`n77_k9_xr`): the rows `rh ≥ 0.4` outside the band
`3.3 < rh < 5` by Lemma P102 (i) and Lemma P103 (I) off the band (`n77_k9_m_row_le`,
`h^{−2C}·e^{0.98/h}·q^r/(1 − q)`, `q = e^{−10⁻⁶h}`), which is small after multiplication by
`|exp(i·Cl₂/t)| = exp(−Cl₂·cos ε/h)` since `Cl₂·cos ε ≥ 1.01·sin(3/2) ≥ 1.0069 > 0.98`
(`n77_k9_m_eC_le`, `n77_k9_m_bulk_small` for a general gap `g` and rate `γ`). Unlike on the ray
`α = 7/5` (`MockTheta.N77A9MT124`) the rows in the band are not covered here: there the bound by
absolute values fails (`sup Λ = 1.2348 > 1.0124`).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- The row sums in the bulk off the band: for `rh ≥ 0.4` with `rh ≤ 3.3` or `rh ≥ 5`,
`|ε^r c_r a_{−r−1}| ≤ h^{−2C}·e^{0.98/h}·q^r/(1 − q)`, `q = e^{−10⁻⁶h}`. -/
theorem n77_k9_m_row_le {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) {ε : ℂ}
    (hε : ‖ε‖ = 1) {r : ℕ} (hr : 0.4 ≤ r * (2 * π * ρ))
    (hband : r * (2 * π * ρ) ≤ 3.3 ∨ 5 ≤ r * (2 * π * ρ)) :
    ‖ε ^ r * n74_d_c (n74_d_p (n77_k9_xr ρ)) r * n74_d_a (n74_d_p (n77_k9_xr ρ)) (-(r : ℤ) - 1)‖ ≤
      Real.exp (2 * n74_k_C n77_k9_k_z * Real.log (1 / (2 * π * ρ))) *
        Real.exp (0.98 / (2 * π * ρ)) * Real.exp (-(0.000001 * (2 * π * ρ))) ^ r *
          (1 - Real.exp (-(0.000001 * (2 * π * ρ))))⁻¹ := by
  have hpi := Real.pi_pos
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  set p := n74_d_p (n77_k9_xr ρ)
  have hp : ‖p‖ < 1 := by
    rw [n77_k9_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
    have := n77_k9_k_s_pos; positivity
  have hp0 : p ≠ 0 := by
    rw [← norm_pos_iff, n77_k9_m_p_norm_xr]; exact Real.exp_pos _
  set q := Real.exp (-(0.000001 * h))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  set E := Real.exp (2 * n74_k_C n77_k9_k_z * Real.log (1 / h)) * Real.exp (0.98 / h)
  have hE : 0 ≤ E := by positivity
  have hrow : HasSum (fun n : ℕ ↦ n74_d_TD ε p (r, n))
      (ε ^ r * n74_d_c p r * n74_d_a p (-(r : ℤ) - 1)) := by
    rw [n74_d_a]
    have := (hasSum_cω hp (p ^ ((-(r : ℤ) - 1) + 1))).mul_left (ε ^ r * n74_d_c p r)
    refine this.congr_fun fun n ↦ ?_
    exact (n74_d_TD_eq hp0 hp r n).symm
  have hg : HasSum (fun n : ℕ ↦ E * q ^ r * q ^ n) (E * q ^ r * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  refine hrow.norm_le_of_bounded hg fun n ↦ ?_
  refine (n77_k9_m_TD_Lam hρ hh1 hε r n).trans ?_
  have hb : (0 : ℝ) ≤ n * h := by positivity
  have hL := n77_k9_m_Lam_decay hr hb hband
  have hr2 : (r : ℝ) ≤ r ^ 2 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h0
      nlinarith
  have hn2 : (n : ℝ) ≤ n ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
      nlinarith
  have hexp : Real.exp (n77_k9_k_Lam (r * h) (n * h) / h) ≤
      Real.exp (0.98 / h) * q ^ r * q ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp, div_le_iff₀ hh0]
    have e : (0.98 / h + r * -(0.000001 * h) + n * -(0.000001 * h)) * h =
        0.98 - 0.000001 * (r * h ^ 2 + n * h ^ 2) := by field_simp; ring
    rw [e]
    have : r * h ^ 2 + n * h ^ 2 ≤ (r * h) ^ 2 + (n * h) ^ 2 := by
      have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
    linarith
  calc _ ≤ Real.exp (2 * n74_k_C n77_k9_k_z * Real.log (1 / h)) *
        (Real.exp (0.98 / h) * q ^ r * q ^ n) := by gcongr
    _ = E * q ^ r * q ^ n := by ring

/-- `h^{−2C}·exp(−g/h)·(1 − e^{−γh})^{−2} → 0` as `h = 2πρ → 0⁺` (`g > 0`, `0 < γ ≤ 1`). -/
theorem n77_k9_m_bulk_small (C : ℝ) {g γ η : ℝ} (hg : 0 < g) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 < η) : ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
    Real.exp (2 * C * Real.log (1 / (2 * π * ρ))) * Real.exp (-(g / (2 * π * ρ))) *
      ((1 - Real.exp (-(γ * (2 * π * ρ))))⁻¹) ^ 2 < η := by
  have hpi := Real.pi_pos
  have hf := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * C + 2) g hg
  have hpos : 0 < η / (4 / γ ^ 2) := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hf).2 _ hpos)
  set X₁ := max X₀ 1
  refine ⟨1 / (2 * π * X₁), by positivity, fun ρ hρ hρδ ↦ ?_⟩
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hX1 : 1 ≤ X₁ := le_max_right _ _
  have hhX : h < 1 / X₁ := by
    rw [lt_div_iff₀ (by positivity)] at hρδ ⊢
    rw [hh]; nlinarith
  set X := 1 / h with hX
  have hX0 : 0 < X := by positivity
  have hXX : X₁ < X := by
    rw [hX, lt_div_iff₀ hh0]; rw [lt_div_iff₀ (by positivity)] at hhX; linarith
  have hXb := hX₀ X (le_trans (le_max_left _ _) hXX.le)
  -- `(1 − q)^{−1} ≤ (2/γ)·X`
  have hγh : γ * h ≤ 1 := by
    have : h < 1 := hhX.trans_le (by rw [div_le_one (by positivity)]; exact hX1)
    nlinarith
  have hq : (1 - Real.exp (-(γ * h)))⁻¹ ≤ 2 / γ * X := by
    have h1 := Real.add_one_le_exp (γ * h)
    have hgh : 0 < γ * h := by positivity
    have h2 : Real.exp (-(γ * h)) ≤ 1 / (1 + γ * h) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have h3 : γ * h / (1 + γ * h) ≤ 1 - Real.exp (-(γ * h)) := by
      have : 1 - 1 / (1 + γ * h) = γ * h / (1 + γ * h) := by field_simp; ring
      linarith
    have h4 : 0 < γ * h / (1 + γ * h) := by positivity
    calc (1 - Real.exp (-(γ * h)))⁻¹ ≤ (γ * h / (1 + γ * h))⁻¹ := inv_anti₀ h4 h3
      _ = (1 + γ * h) / (γ * h) := by rw [inv_div]
      _ ≤ 2 / (γ * h) := by gcongr; linarith
      _ = 2 / γ * X := by rw [hX]; field_simp
  have hq0 : 0 ≤ (1 - Real.exp (-(γ * h)))⁻¹ := by
    have : Real.exp (-(γ * h)) < 1 := by
      rw [Real.exp_lt_one_iff]; have : 0 < γ * h := by positivity
      linarith
    exact inv_nonneg.2 (by linarith)
  have hrp : Real.exp (2 * C * Real.log X) = X ^ (2 * C) := by
    rw [Real.rpow_def_of_pos hX0, mul_comm]
  have hexp : Real.exp (-(g / h)) = Real.exp (-g * X) := by
    congr 1; rw [hX]; ring
  have hpow : X ^ (2 * C) * X ^ 2 = X ^ (2 * C + 2) := by
    rw [Real.rpow_add hX0, Real.rpow_two]
  calc Real.exp (2 * C * Real.log X) * Real.exp (-(g / h)) *
        ((1 - Real.exp (-(γ * h)))⁻¹) ^ 2
      ≤ X ^ (2 * C) * Real.exp (-g * X) * (2 / γ * X) ^ 2 := by
        rw [hrp, hexp]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 2) (by positivity)
    _ = 4 / γ ^ 2 * (X ^ (2 * C + 2) * Real.exp (-g * X)) := by
        rw [← hpow]; ring
    _ < 4 / γ ^ 2 * (η / (4 / γ ^ 2)) := by gcongr
    _ = η := by
        have hγ : γ ≠ 0 := hγ0.ne'
        field_simp

lemma n77_k9_m_xr_re_im {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ (n77_k9_xr ρ).re ∧ 0 ≤ (n77_k9_xr ρ).im := by
  have hs := n77_k9_k_s_pos
  have hs6 := n77_k9_sin32_pos
  rw [n77_k9_xr, n77_k9_m_cexp_eps]
  generalize Real.sin (3 / 2) = c at hs6
  constructor <;> simp <;> positivity

/-- `‖exp(i·Cl₂/t)‖ ≤ exp(−1.0069/h)` on the ray. -/
lemma n77_k9_m_eC_le {ρ : ℝ} (hρ : 0 < ρ) :
    ‖n74_d_eC (n77_k9_xr ρ)‖ ≤ Real.exp (-(1.0069 / (2 * π * ρ))) := by
  have hpi := Real.pi_pos
  rw [n74_d_eC_norm (n77_k9_xr_ne hρ), n77_k9_m_arg_xr hρ, n77_k9_m_norm_xr hρ, n77_k9_cos_eps,
    Real.exp_le_exp, neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hCl := n74_d_Cl2_gt
  have hs := n77_k9_sin32_ge
  have h1 : (1.01 : ℝ) * 0.997 ≤ Cl2 (π / 3) * Real.sin (3 / 2) :=
    mul_le_mul hCl hs (by norm_num) (by linarith)
  linarith

end MockTheta.N77
