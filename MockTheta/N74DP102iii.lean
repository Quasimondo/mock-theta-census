module

public import MockTheta.N74DG
import Mathlib.Tactic

/-!
# v121 Lemma P102 (iii) for `G(±1)`: `|G(±1)| ≤ C·|t|^{−1}·e^{π²/(6|t|)}` on the radius

Notation of `MockTheta.N74DG`: on the radius `arg x = π/2`, `p = −p₀`, `p₀ = e^{−ρ/2}`,
`ρ = |t|`. The double series of `G(ε)` has the terms `ε^r·p^{e(r,s)}/((p³; p²)_r(p²; p²)_s)` with
`e(r, s) = r² + r + s(s+1)/2 − rs ≥ (r² + s²)/8`; with `(ρ/16)k² ≥ (√ρ/4)k − 1/4` the double sum
of `p₀^{e(r,s)}` is at most `e^{1/2}/(1 − e^{−√ρ/4})² ≤ 64·e^{1/2}/ρ`, and `(Q; Q)_s ≥
e^{−π²/(6ρ)}` (`n74_d_qq_ge`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C

lemma n74_d_e_ge_sq (r s : ℕ) : ((r : ℝ) ^ 2 + (s : ℝ) ^ 2) / 8 ≤ (n74_d_e r s : ℝ) := by
  have h := n74_d_choose_two s
  have h2 := n74_d_e_add r s
  have h3 : ((n74_d_e r s : ℕ) : ℝ) + r * s = r ^ 2 + r + ((s + 1).choose 2 : ℕ) := by
    exact_mod_cast h2
  have h4 : 2 * (((s + 1).choose 2 : ℕ) : ℝ) = s * (s + 1) := by exact_mod_cast h
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith [sq_nonneg (7 * (r : ℝ) - 4 * s)]

/-- `p₀^{e(r,s)} ≤ e^{1/2}·q^r·q^s` with `p₀ = e^{−ρ/2}`, `q = e^{−√ρ/4}`. -/
lemma n74_d_pe_le {ρ : ℝ} (hρ : 0 < ρ) (r s : ℕ) :
    Real.exp (-(ρ / 2)) ^ n74_d_e r s ≤
      Real.exp (1 / 2) * (Real.exp (-(√ρ / 4)) ^ r * Real.exp (-(√ρ / 4)) ^ s) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add]
  apply Real.exp_le_exp.2
  have he := n74_d_e_ge_sq r s
  set u := √ρ
  have hu : u ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rw [← hu]
  have h1 : u ^ 2 * (((r : ℝ) ^ 2 + (s : ℝ) ^ 2) / 8) ≤ u ^ 2 * (n74_d_e r s : ℝ) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  nlinarith [sq_nonneg (u * r / 4 - 1 / 2), sq_nonneg (u * s / 4 - 1 / 2)]

/-- **The sharper bound on the radius**: at `p = −p₀`, `p₀ = e^{−ρ/2}`, `|ε| ≤ 1`:
`|G(ε)| ≤ e^{1/2}·e^{π²/(6ρ)}/(1 − e^{−√ρ/4})²`. -/
theorem n74_d_G_radius2 {ε : ℂ} (hε : ‖ε‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖n74_d_G ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤
      Real.exp (1 / 2) * Real.exp (π ^ 2 / (6 * ρ)) / (1 - Real.exp (-(√ρ / 4))) ^ 2 := by
  set p₀ := Real.exp (-(ρ / 2))
  have hp0 : 0 < p₀ := Real.exp_pos _
  have hp1 : p₀ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpn : ‖(-(p₀ : ℂ))‖ = p₀ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have hpl : ‖(-(p₀ : ℂ))‖ < 1 := by rw [hpn]; exact hp1
  have hpne : (-(p₀ : ℂ)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; linarith
  set q := Real.exp (-(√ρ / 4))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by have := Real.sqrt_pos.2 hρ; linarith)
  have hQ : p₀ ^ 2 = Real.exp (-ρ) := by
    simp only [p₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set E := Real.exp (π ^ 2 / (6 * ρ))
  have hb : ∀ i : ℕ × ℕ, ‖n74_d_TD ε (-(p₀ : ℂ)) i‖ ≤
      E * Real.exp (1 / 2) * (q ^ i.1 * q ^ i.2) := by
    intro i
    rw [n74_d_TD, n74_d_qp3_real, n74_d_qq_real, norm_div, norm_mul, norm_mul, norm_pow,
      norm_pow, hpn, Complex.norm_real, Complex.norm_real]
    have hq := n74_d_qq_ge hρ i.2
    rw [← hQ] at hq
    have hq0' : 0 < ∏ j ∈ range i.2, (1 - (p₀ ^ 2) ^ (j + 1)) := lt_of_lt_of_le (by positivity) hq
    have h3 : 1 ≤ ∏ j ∈ range i.1, (1 + p₀ ^ (2 * j + 3)) := by
      calc (1 : ℝ) = ∏ j ∈ range i.1, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
          have := pow_pos hp0 (2 * j + 3); linarith
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hq0'.le]
    have hE : E * Real.exp (-(π ^ 2 / (6 * ρ))) = 1 := by
      simp only [E]; rw [← Real.exp_add]; simp
    have hnum : ‖ε‖ ^ i.1 * p₀ ^ n74_d_e i.1 i.2 ≤ Real.exp (1 / 2) * (q ^ i.1 * q ^ i.2) := by
      calc ‖ε‖ ^ i.1 * p₀ ^ n74_d_e i.1 i.2 ≤ 1 * p₀ ^ n74_d_e i.1 i.2 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hε
        _ ≤ _ := by rw [one_mul]; exact n74_d_pe_le hρ i.1 i.2
    rw [div_le_iff₀ (by positivity)]
    set B := Real.exp (1 / 2) * (q ^ i.1 * q ^ i.2)
    calc ‖ε‖ ^ i.1 * p₀ ^ n74_d_e i.1 i.2 ≤ B := hnum
      _ = E * B * Real.exp (-(π ^ 2 / (6 * ρ))) := by
          rw [mul_comm E, mul_assoc, hE, mul_one]
      _ ≤ E * B * ((∏ j ∈ range i.1, (1 + p₀ ^ (2 * j + 3))) *
          ∏ j ∈ range i.2, (1 - (p₀ ^ 2) ^ (j + 1))) := by
          gcongr
          calc Real.exp (-(π ^ 2 / (6 * ρ))) = 1 * Real.exp (-(π ^ 2 / (6 * ρ))) := by ring
            _ ≤ _ := mul_le_mul h3 hq (by positivity) (by linarith)
      _ = E * Real.exp (1 / 2) * (q ^ i.1 * q ^ i.2) * ((∏ j ∈ range i.1,
          (1 + p₀ ^ (2 * j + 3))) * ∏ j ∈ range i.2, (1 - (p₀ ^ 2) ^ (j + 1))) := by
          simp only [B]; ring
  have hsum : HasSum (fun i : ℕ × ℕ ↦ E * Real.exp (1 / 2) * (q ^ i.1 * q ^ i.2))
      (Real.exp (1 / 2) * E / (1 - q) ^ 2) := by
    have hg := hasSum_geometric_of_lt_one hq0 hq1
    have h2 := (hg.mul hg (n74_d_summable_prod hq0 hq1)).mul_left (E * Real.exp (1 / 2))
    convert h2 using 1
    have : 1 - q ≠ 0 := by linarith
    field_simp
  rw [n74_d_G_eq hε hpne hpl, n74_d_GD]
  exact tsum_of_norm_bounded hsum hb

/-- **v121 Lemma P102 (iii) for `G`**: on the radius `arg x = π/2` (`p = −p₀`,
`p₀ = e^{−|t|/2}`), for `ε = ±1`, `|G(ε)| ≤ C·|t|^{−1}·e^{π²/(6|t|)}`.

Scope: `ρ = |t| ∈ (0, 1]`, `C = 64·e^{1/2}`, and `|ε| ≤ 1` in place of `ε = ±1`. Not formalised
here: the bound `|G′(ε)| ≤ C·|t|^{−2}·e^{11π²/(60|t|)}` of (iii), whose exponent rests on the
value of the dilogarithm at `(3 − √5)/2`; `MockTheta.N74DG` proves the weaker
`|G′(ε)| ≤ 2(1 − e^{−|t|/2})^{−2}·e^{2/|t|}` (`n74_d_Gp_radius`), which suffices for Corollary 14.
[formalises: v121 Lemma P102 (iii, the bound for G)] -/
theorem n74_d_lemmaP102_iii_G : ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ‖n74_d_G ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤ C * ρ⁻¹ * Real.exp (π ^ 2 / (6 * ρ)) := by
  refine ⟨64 * Real.exp (1 / 2), fun ε hε ρ hρ hρ1 ↦ (n74_d_G_radius2 hε hρ).trans ?_⟩
  have hs : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hs1 : √ρ ≤ 1 := Real.sqrt_le_one.2 hρ1
  have h1 := n74_d_one_sub_exp_ge (u := √ρ / 4) (by positivity)
  have h2 : 1 / 2 ≤ Real.exp (-(√ρ / 4 / 2)) := by
    have := Real.add_one_le_exp (-(√ρ / 4 / 2)); linarith
  have h3 : √ρ / 8 ≤ 1 - Real.exp (-(√ρ / 4)) := by nlinarith
  have h4 : ρ / 64 ≤ (1 - Real.exp (-(√ρ / 4))) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    rw [div_pow, Real.sq_sqrt hρ.le] at this
    linarith
  rw [div_le_iff₀ (by nlinarith)]
  calc Real.exp (1 / 2) * Real.exp (π ^ 2 / (6 * ρ))
      = 64 * Real.exp (1 / 2) * ρ⁻¹ * Real.exp (π ^ 2 / (6 * ρ)) * (ρ / 64) := by
        field_simp
    _ ≤ _ := by gcongr

end MockTheta.N74
