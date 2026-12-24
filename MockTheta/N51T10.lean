module

public import MockTheta.N51T10Pre
public import MockTheta.N47T9
import Mathlib.Tactic

/-!
# v20 Theorem 10 from v19 Theorem 6 at real `x` (reduction)

`n51_thm10_of`: if the state integrals at real `x` have the asymptotics of Theorem 6 of v19,
`I(−1/(2b)) = Mg·(1 + O(x))`, `I(1/(2b)) = Md·(1 + O(x))` (for ψ₀\*:
`I(b − 1/(2b)) = e^{2πi/3}Mg·(1 + O(x))`, `I(b + 1/(2b)) = e^{−2πi/3}Md·(1 + O(x))`), then
Theorem 9 of v20 and Lemma J of v23 give, as `X = 2M → ∞`,
`ψ₁*(e^{2πi/X}) = Lead·(1 + O(1/X))` and `ψ₀*(e^{2πi/X}) = e^{2πi/3}·Lead·(1 + O(1/X))`.
-/

@[expose] public section

open Complex Finset Filter
open scoped QTheory Real

noncomputable section

namespace MockTheta.N51

open MockTheta.N33 MockTheta.N29 MockTheta.N47 MockTheta.N43 MockTheta.Z9 QSeries.Modular

lemma n51_Cl_ge : 1 ≤ n51_Cl := by
  rw [n51_Cl, ← MockTheta.V210.Vcl_eq]; exact MockTheta.V210.Vcl_ge

lemma n51_norm_exp_t6_sub (x : ℝ) : ‖cexp (n51_t x / 6) - 1‖ ≤ π / 3 * |x| := by
  have e : n51_t x / 6 = I * ((-(π * x / 3)) : ℝ) := by rw [n51_t]; push_cast; ring
  rw [e]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(π * x / 3))).trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  norm_num; ring_nf; rfl

/-- `x·|Lead(x)| ≥ 3^{−1/4}/(2π)` for `0 < x ≤ 1/2`. -/
lemma n51_x_Lead_ge {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) :
    (3 : ℝ) ^ (-(1 / 4) : ℝ) / (2 * π) ≤ x * ‖n51_Lead x‖ := by
  have hpi := Real.pi_pos
  rw [n51_norm_Lead]
  have h1 : 1 ≤ Real.sqrt (1 / (2 * x)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]; linarith
  have h2 : n51_Cl / (2 * π * x) ≤ Real.exp (n51_Cl / (2 * π * x)) := by
    have := Real.add_one_le_exp (n51_Cl / (2 * π * x)); linarith
  have h3 : 1 / (2 * π) ≤ x * (n51_Cl / (2 * π * x)) := by
    rw [show x * (n51_Cl / (2 * π * x)) = n51_Cl / (2 * π) by field_simp]
    gcongr; exact n51_Cl_ge
  have h4 : 1 / (2 * π) ≤ x * Real.exp (n51_Cl / (2 * π * x)) :=
    h3.trans (mul_le_mul_of_nonneg_left h2 hx.le)
  have h3p : (0 : ℝ) < (3 : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
  calc (3 : ℝ) ^ (-(1 / 4) : ℝ) / (2 * π) = (3 : ℝ) ^ (-(1 / 4) : ℝ) * 1 * (1 / (2 * π)) := by
        ring
    _ ≤ (3 : ℝ) ^ (-(1 / 4) : ℝ) * Real.sqrt (1 / (2 * x)) *
        (x * Real.exp (n51_Cl / (2 * π * x))) := by gcongr
    _ = _ := by ring

/-- `e^{−Cl/(πx)} ≤ πx`. -/
lemma n51_exp_neg_Cl_le {x : ℝ} (hx : 0 < x) : Real.exp (-(n51_Cl / (π * x))) ≤ π * x := by
  have hpi := Real.pi_pos
  have hy : 0 < n51_Cl / (π * x) := div_pos (by linarith [n51_Cl_ge]) (by positivity)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  have := Real.add_one_le_exp (n51_Cl / (π * x))
  have h1 : 1 / (π * x) ≤ n51_Cl / (π * x) := by gcongr; exact n51_Cl_ge
  rw [show (π * x)⁻¹ = 1 / (π * x) by ring]; linarith

/-- The algebra of Theorem 10: if `S = P·(J + I₊ − I₋)` with `|P·J| ≤ B`,
`|I₋ − c₋·Mg| ≤ Cx|Mg|`, `|I₊ − c₊·Md| ≤ Cx|Md|`, `|c₋| = |c₊| = 1`, then
`|S − c₋·Lead| ≤ Kx·|Lead|` for `0 < x ≤ 1/2`, with `K` depending on `B`, `C` only. -/
lemma n51_t10_core {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → ∀ (S Pj Ip Im cm cp : ℂ), ‖cm‖ = 1 → ‖cp‖ = 1 →
      S = Pj + n33_P x * Ip - n33_P x * Im → ‖Pj‖ ≤ B →
      ‖Im - cm * n51_Mg x‖ ≤ C * x * ‖n51_Mg x‖ → ‖Ip - cp * n51_Md x‖ ≤ C * x * ‖n51_Md x‖ →
      ‖S - cm * n51_Lead x‖ ≤ K * x * ‖n51_Lead x‖ := by
  have hpi := Real.pi_pos
  set k0 : ℝ := (3 : ℝ) ^ (-(1 / 4) : ℝ) / (2 * π) with hk0
  have hk0p : 0 < k0 := by positivity
  refine ⟨B / k0 + π + C * π * (1 / 2) + π / 3 + C, fun x hx hx2 S Pj Ip Im cm cp hcm hcp hS hPj
    hIm hIp ↦ ?_⟩
  set L := n51_Lead x
  set E6 := cexp (n51_t x / 6)
  have hPMg := n51_PMg hx
  have hPMd := n51_PMd hx
  have hE6 : ‖E6‖ = 1 := n51_norm_exp_t6 x
  have hE := n51_norm_exp_two_Cl x
  have hLx := n51_x_Lead_ge hx hx2
  have hLn : 0 ≤ ‖L‖ := norm_nonneg _
  have hPMgn : ‖n33_P x * n51_Mg x‖ = ‖L‖ := by
    rw [hPMg, norm_mul, norm_neg, hE6, mul_one]
  have hPMdn : ‖n33_P x * n51_Md x‖ = ‖L‖ * Real.exp (-(n51_Cl / (π * x))) := by
    rw [hPMd, norm_mul, norm_mul, norm_mul, norm_neg, hE6, hE, mul_one]
    have : ‖cexp (π * I / 6)‖ = 1 := by
      rw [show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    rw [this, mul_one]
  have hexp := n51_exp_neg_Cl_le hx
  -- decomposition
  have e : S - cm * L = Pj + n33_P x * (Ip - cp * n51_Md x) + cp * (n33_P x * n51_Md x) -
      n33_P x * (Im - cm * n51_Mg x) + cm * L * (E6 - 1) := by
    rw [hS]; linear_combination (-cm) * hPMg
  rw [e]
  have b1 : ‖Pj‖ ≤ B / k0 * x * ‖L‖ := by
    have h1 : B ≤ B / k0 * (x * ‖L‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk0p]
      exact mul_le_mul_of_nonneg_left hLx hB
    calc ‖Pj‖ ≤ B / k0 * (x * ‖L‖) := hPj.trans h1
      _ = _ := by ring
  have b2 : ‖n33_P x * (Ip - cp * n51_Md x)‖ ≤ C * π * (1 / 2) * x * ‖L‖ := by
    rw [norm_mul]
    calc ‖n33_P x‖ * ‖Ip - cp * n51_Md x‖ ≤ ‖n33_P x‖ * (C * x * ‖n51_Md x‖) := by gcongr
      _ = C * x * ‖n33_P x * n51_Md x‖ := by rw [norm_mul]; ring
      _ = C * x * (‖L‖ * Real.exp (-(n51_Cl / (π * x)))) := by rw [hPMdn]
      _ ≤ C * x * (‖L‖ * (π * x)) := by gcongr
      _ ≤ C * x * (‖L‖ * (π * (1 / 2))) := by gcongr
      _ = _ := by ring
  have b3 : ‖cp * (n33_P x * n51_Md x)‖ ≤ π * x * ‖L‖ := by
    rw [norm_mul, hcp, one_mul, hPMdn]
    calc ‖L‖ * Real.exp (-(n51_Cl / (π * x))) ≤ ‖L‖ * (π * x) := by gcongr
      _ = _ := by ring
  have b4 : ‖n33_P x * (Im - cm * n51_Mg x)‖ ≤ C * x * ‖L‖ := by
    rw [norm_mul]
    calc ‖n33_P x‖ * ‖Im - cm * n51_Mg x‖ ≤ ‖n33_P x‖ * (C * x * ‖n51_Mg x‖) := by gcongr
      _ = C * x * ‖n33_P x * n51_Mg x‖ := by rw [norm_mul]; ring
      _ = _ := by rw [hPMgn]
  have b5 : ‖cm * L * (E6 - 1)‖ ≤ π / 3 * x * ‖L‖ := by
    rw [norm_mul, norm_mul, hcm, one_mul]
    have := n51_norm_exp_t6_sub x
    rw [abs_of_pos hx] at this
    calc ‖L‖ * ‖E6 - 1‖ ≤ ‖L‖ * (π / 3 * x) := by gcongr
      _ = _ := by ring
  calc ‖Pj + n33_P x * (Ip - cp * n51_Md x) + cp * (n33_P x * n51_Md x) -
        n33_P x * (Im - cm * n51_Mg x) + cm * L * (E6 - 1)‖
      ≤ ‖Pj‖ + ‖n33_P x * (Ip - cp * n51_Md x)‖ + ‖cp * (n33_P x * n51_Md x)‖ +
        ‖n33_P x * (Im - cm * n51_Mg x)‖ + ‖cm * L * (E6 - 1)‖ := by
        have h1 := norm_add_le (Pj + n33_P x * (Ip - cp * n51_Md x) +
          cp * (n33_P x * n51_Md x) - n33_P x * (Im - cm * n51_Mg x)) (cm * L * (E6 - 1))
        have h2 := norm_sub_le (Pj + n33_P x * (Ip - cp * n51_Md x) +
          cp * (n33_P x * n51_Md x)) (n33_P x * (Im - cm * n51_Mg x))
        have h3 := norm_add_le (Pj + n33_P x * (Ip - cp * n51_Md x))
          (cp * (n33_P x * n51_Md x))
        have h4 := norm_add_le Pj (n33_P x * (Ip - cp * n51_Md x))
        linarith
    _ ≤ B / k0 * x * ‖L‖ + C * π * (1 / 2) * x * ‖L‖ + π * x * ‖L‖ + C * x * ‖L‖ +
        π / 3 * x * ‖L‖ := by gcongr
    _ = _ := by ring

/-- `|P·J(1/(2b))| ≤ 1` and `|P·J(b + 1/(2b))| ≤ 1` at real `0 < x ≤ 1/4` (Lemma J of v23). -/
lemma n51_PJ_bounds {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) :
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x))‖ ≤ 1 ∧
    ‖n33_P x * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x))‖ ≤ 1 := by
  have hpi := Real.pi_pos
  have hδ : (0 : ℝ) < π / 18 := by positivity
  have hδ2 : π / 18 < π / 2 := by linarith
  have hb := n29_b_real hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h22 : 1 ≤ 2 * Real.sqrt 2 := by
    have : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  constructor
  · have h := (n43_lemmaJ hx hδ hδ2 (a := 1 / 2) (by norm_num) (by norm_num)).2.2
    rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, mul_one] at h
    have e : ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by push_cast; ring
    rw [e] at h
    refine h.trans ?_
    rw [div_le_one (by positivity)]; exact h22
  · have h := (n43_lemmaJ hx hδ hδ2 (a := 1 / 2 + x) (by positivity) (by linarith)).2.2
    have e : ((1 / 2 + x : ℝ) : ℂ) / z9_b x = z9_b x + 1 / (2 * z9_b x) := by
      rw [hb]
      have hs0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hs2 : (Real.sqrt x : ℂ) ^ 2 = x := by rw [← ofReal_pow, Real.sq_sqrt hx.le]
      push_cast; field_simp; rw [hs2]; ring
    rw [e] at h
    refine h.trans ?_
    have hsin : Real.sqrt 2 / 2 ≤ Real.sin (π * (1 / 2 + x)) := by
      rw [show π * (1 / 2 + x) = π / 2 + π * x by ring, Real.sin_add, Real.sin_pi_div_two,
        Real.cos_pi_div_two, zero_mul, add_zero, one_mul, ← Real.cos_pi_div_four]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by nlinarith)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2p : 0 < Real.sqrt 2 := by positivity
    rw [div_le_one (by nlinarith)]
    nlinarith

/-- `e^{πi/X}` factor: `|e^{πix} − 1| ≤ πx`. -/
lemma n51_norm_exp_pix_sub (x : ℝ) (hx : 0 ≤ x) : ‖cexp (π * I * x) - 1‖ ≤ π * x := by
  have e : (π : ℂ) * I * x = I * ((π * x : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := π * x)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Theorem 9 of v20 at `x = 1/(2M)` written with the real point `x`. -/
lemma n51_thm9_cast {M : ℕ} (hM : 0 < M) :
    ∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      n33_P ((1 / (2 * M) : ℝ) : ℂ) * n29_FJ (π / 18) ((1 / (2 * M) : ℝ) : ℂ)
        (1 / (2 * z9_b ((1 / (2 * M) : ℝ) : ℂ))) +
      n33_P ((1 / (2 * M) : ℝ) : ℂ) * n29_FI (π / 18) ((1 / (2 * M) : ℝ) : ℂ)
        (1 / (2 * z9_b ((1 / (2 * M) : ℝ) : ℂ))) -
      n33_P ((1 / (2 * M) : ℝ) : ℂ) * n29_FI (π / 18) ((1 / (2 * M) : ℝ) : ℂ)
        (-(1 / (2 * z9_b ((1 / (2 * M) : ℝ) : ℂ)))) ∧
    ∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      cexp (π * I * ((1 / (2 * M) : ℝ) : ℂ)) * (n33_P ((1 / (2 * M) : ℝ) : ℂ) *
        (n29_FJ (π / 18) ((1 / (2 * M) : ℝ) : ℂ)
          (z9_b ((1 / (2 * M) : ℝ) : ℂ) + 1 / (2 * z9_b ((1 / (2 * M) : ℝ) : ℂ))) +
        n29_FI (π / 18) ((1 / (2 * M) : ℝ) : ℂ)
          (z9_b ((1 / (2 * M) : ℝ) : ℂ) + 1 / (2 * z9_b ((1 / (2 * M) : ℝ) : ℂ))) -
        n29_FI (π / 18) ((1 / (2 * M) : ℝ) : ℂ)
          (z9_b ((1 / (2 * M) : ℝ) : ℂ) - 1 / (2 * z9_b ((1 / (2 * M) : ℝ) : ℂ))))) := by
  obtain ⟨h1, h0⟩ := n47_thm9 hM
  refine ⟨by rw [h1]; simp only [n47_x0]; ring, ?_⟩
  rw [h0]
  have e : (π : ℂ) * I / (2 * M) = π * I * ((1 / (2 * M) : ℝ) : ℂ) := by push_cast; ring
  rw [e]; simp only [n47_x0]; ring

/-- **Theorem 10 of v20, given Theorem 6 of v19 at real `x`.** -/
theorem n51_thm10_of
    (hg : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x (-(1 / (2 * z9_b x))) - n51_Mg x‖ ≤ C * x * ‖n51_Mg x‖)
    (hd : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x (1 / (2 * z9_b x)) - n51_Md x‖ ≤ C * x * ‖n51_Md x‖)
    (hg0 : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) * n51_Mg x‖ ≤
        C * x * ‖n51_Mg x‖)
    (hd0 : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) * n51_Md x‖ ≤
        C * x * ‖n51_Md x‖) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ‖∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n - n51_Lead (1 / (2 * M))‖ ≤
        K / (2 * M) * ‖n51_Lead (1 / (2 * M))‖ ∧
      ‖∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n - cexp (2 * π * I / 3) * n51_Lead (1 / (2 * M))‖ ≤
        K / (2 * M) * ‖n51_Lead (1 / (2 * M))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C1, x1, hx1, h1⟩ := hg
  obtain ⟨C2, x2, hx2, h2⟩ := hd
  obtain ⟨C3, x3, hx3, h3⟩ := hg0
  obtain ⟨C4, x4, hx4, h4⟩ := hd0
  set C := max (max |C1| |C2|) (max |C3| |C4|) with hCdef
  have hC : 0 ≤ C := le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
  have hC1 : C1 ≤ C := (le_abs_self _).trans (le_max_of_le_left (le_max_left _ _))
  have hC2 : C2 ≤ C := (le_abs_self _).trans (le_max_of_le_left (le_max_right _ _))
  have hC3 : C3 ≤ C := (le_abs_self _).trans (le_max_of_le_right (le_max_left _ _))
  have hC4 : C4 ≤ C := (le_abs_self _).trans (le_max_of_le_right (le_max_right _ _))
  obtain ⟨K, hK⟩ := n51_t10_core zero_le_one hC
  set xm := min (min x1 x2) (min (min x3 x4) (1 / 4)) with hxm
  have hxm0 : 0 < xm := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (2 * xm))
  refine ⟨K + π * (1 + K), M₀ + 1, fun M hM ↦ ?_⟩
  have hM0 : (0 : ℝ) < M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    linarith
  have hMr : (M₀ : ℝ) + 1 ≤ M := by exact_mod_cast hM
  set x : ℝ := 1 / (2 * M) with hxdef
  have hx : 0 < x := by positivity
  have hxle : x ≤ xm := by
    rw [hxdef, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hM₀
    nlinarith
  have hxa : x ≤ x1 := hxle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxb : x ≤ x2 := hxle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxc : x ≤ x3 :=
    hxle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hxd : x ≤ x4 :=
    hxle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx4' : x ≤ 1 / 4 := hxle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx2' : x ≤ 1 / 2 := by linarith
  have hcast : n47_x0 M = (x : ℂ) := rfl
  obtain ⟨T1, T0⟩ := n51_thm9_cast (show 0 < M by omega)
  have hPJ := n51_PJ_bounds hx hx4'
  have hu1 : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hu2 : ‖cexp (-(2 * π * I / 3))‖ = 1 := by
    rw [show -(2 * (π : ℂ) * I / 3) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hmono : ∀ (Cj : ℝ) (y : ℂ), Cj ≤ C → Cj * x * ‖y‖ ≤ C * x * ‖y‖ := fun Cj y h ↦ by
    gcongr
  rw [← hxdef] at T1 T0
  have hKx' : (K + π * (1 + K)) / (2 * M) = (K + π * (1 + K)) * x := by rw [hxdef]; ring
  rw [hKx']
  have hLpos : 0 < ‖n51_Lead x‖ := by
    have := n51_x_Lead_ge hx hx2'
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(1 / 4) : ℝ) / (2 * π) := by positivity
    nlinarith [norm_nonneg (n51_Lead x)]
  constructor
  · have g1 : ‖n29_FI (π / 18) x (-(1 / (2 * z9_b x))) - 1 * n51_Mg x‖ ≤
        C * x * ‖n51_Mg x‖ := by rw [one_mul]; exact (h1 x hx hxa).trans (hmono _ _ hC1)
    have g2 : ‖n29_FI (π / 18) x (1 / (2 * z9_b x)) - 1 * n51_Md x‖ ≤
        C * x * ‖n51_Md x‖ := by rw [one_mul]; exact (h2 x hx hxb).trans (hmono _ _ hC2)
    have hc := hK x hx hx2' _ _ _ _ 1 1 (by simp) (by simp) T1 hPJ.1 g1 g2
    rw [one_mul] at hc
    have hK0 : 0 ≤ K := by
      by_contra hneg; push Not at hneg
      have : K * x * ‖n51_Lead x‖ < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hx) hLpos
      linarith [norm_nonneg (∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n - n51_Lead x)]
    refine hc.trans ?_
    have : 0 ≤ π * (1 + K) * x * ‖n51_Lead x‖ := by positivity
    nlinarith
  · set S := n33_P x * (n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) +
      n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
      n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x))) with hS
    have hc := hK x hx hx2' S _ _ _ _ _ hu1 hu2 (by rw [hS]; ring) hPJ.2
      ((h3 x hx hxc).trans (hmono _ _ hC3)) ((h4 x hx hxd).trans (hmono _ _ hC4))
    rw [T0]
    have hL0 : 0 ≤ ‖n51_Lead x‖ := norm_nonneg _
    have hSn : ‖S‖ ≤ (1 + K * x) * ‖n51_Lead x‖ := by
      have := norm_sub_norm_le S (cexp (2 * π * I / 3) * n51_Lead x)
      rw [norm_mul (cexp (2 * π * I / 3)) (n51_Lead x), hu1, one_mul] at this
      nlinarith
    have hK0 : 0 ≤ K := by
      have h0 : 0 ≤ K * x * ‖n51_Lead x‖ := (norm_nonneg _).trans hc
      by_contra hneg; push Not at hneg
      have : K * x * ‖n51_Lead x‖ < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hx) hLpos
      linarith
    have e : cexp (π * I * x) * S - cexp (2 * π * I / 3) * n51_Lead x =
        (S - cexp (2 * π * I / 3) * n51_Lead x) + (cexp (π * I * x) - 1) * S := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have he := n51_norm_exp_pix_sub x hx.le
    have hKx1 : K * x ≤ K := by
      have : x ≤ 1 := by linarith
      nlinarith
    calc ‖S - cexp (2 * π * I / 3) * n51_Lead x‖ + ‖cexp (π * I * x) - 1‖ * ‖S‖
        ≤ K * x * ‖n51_Lead x‖ + π * x * ((1 + K * x) * ‖n51_Lead x‖) := by gcongr
      _ ≤ K * x * ‖n51_Lead x‖ + π * x * ((1 + K) * ‖n51_Lead x‖) := by gcongr
      _ = (K + π * (1 + K)) * x * ‖n51_Lead x‖ := by ring

end MockTheta.N51
