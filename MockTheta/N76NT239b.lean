module

public import MockTheta.N76NT239a
import Mathlib.Tactic

/-!
# v229 Theorem 239 (a): `|𝔯_J|, |𝔯′_J| ≤ C(e^{−γ₀𝗄} + J𝔐_J(𝗄))`, given Lemma P297

The proof of Lemma P243 (b) of v210 on the ray of the direction `ψ₀` (as in Lemma P287 (b) of
v225 and `N71.n71_e_P271_b`): with `τ′ = τ/ω = ρe^{i(φ − ψ₀)}` the Laplace integral of Lemma
P297 is `ω^{1/2}` times the `mainI` at `τ′` of the `BD` `n76_nl_bd ω`, and `Re(1/τ′) = 𝗄`; the
bounds `BD.DJ_bound2`, `BD.X_bound` (`MinusP247`) hold with `𝗄` in place of `ϰ`. The
coefficients are those of Lemma P247 (a) of v211 with Theorem 226 of v213 (`n71_e_coeff`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N71 MockTheta.N75 MockTheta.V189
open V211 (BD)

lemma n76_nl_sq_ge : 1 ≤ √(2 / √3) := by
  rw [Real.one_le_sqrt, one_le_div (Real.sqrt_pos.2 (by norm_num))]
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma n76_nl_div_sq_le (z : ℂ) : ‖z / ((√(2 / √3) : ℝ) : ℂ)‖ ≤ ‖z‖ := by
  have h := n76_nl_sq_ge
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact div_le_self (norm_nonneg _) h

/-- `|K₋e^{−iV/(2τ)}| ≤ C·e^{−γ₀𝗄}` on `𝒰₀` (Theorem 237 (b)). -/
lemma n76_nl_Km_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ →
    φ < π / 2 → ‖n76_Km (ρ * cexp (φ * I)) * cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I))))‖ ≤
      C * Real.exp (-(0.39 * n76_nl_k ρ φ)) := by
  have hpi := Real.pi_pos
  obtain ⟨Cb, hCb⟩ := n76_T237b_full
  refine ⟨|Cb|, abs_nonneg _, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  have hφ0 : π / 12 ≤ φ := n76_nl_psi_ge.trans hφ1
  have hKm := hCb ρ φ hρ hρ2 hφ0 hφ2
  have hV : 1 ≤ Vcl := V210.Vcl_ge
  have hsin : Real.sin n76_nl_psi ≤ Real.sin φ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [n76_nl_psi_pos]) hφ2.le hφ1
  have hs := n76_nl_sin_psi
  have hcos := Real.cos_le_one (φ - n76_nl_psi)
  rw [norm_mul, n76_gt_norm_V hρ]
  calc ‖n76_Km (ρ * cexp (φ * I))‖ * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))
      ≤ (|Cb| * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) *
        Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
        gcongr; exact hKm.trans (by gcongr; exact le_abs_self _)
    _ = |Cb| * Real.exp (-(Vcl * Real.sin φ / ρ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    _ ≤ |Cb| * Real.exp (-(0.39 * n76_nl_k ρ φ)) := by
        gcongr
        rw [n76_nl_k, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hρ.le
        nlinarith

/-- `𝔯_J = 𝔯′_J − iK₋/((2/√3)^{1/2}e^{iV/(2τ)})`. -/
lemma n76_nl_r_eq (J : ℕ) (τ : ℂ) : n76_nl_r J τ = n76_nl_r2 J τ -
    I * (n76_Km τ * cexp (-(I * Vcl) / (2 * τ))) / ((√(2 / √3) : ℝ) : ℂ) := by
  have hE := n76_iv_Ep_Em (τ := τ)
  have hq : ((√(2 / √3) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (by linarith [n76_nl_sq_ge])
  have hE0 : cexp (I * Vcl / (2 * τ)) ≠ 0 := Complex.exp_ne_zero _
  rw [eq_inv_of_mul_eq_one_right hE, n76_nl_r, n76_nl_r2]
  field_simp
  ring

/-- **Theorem 239 (a)** of v229: for `τ ∈ 𝒰₀` and every `J ≥ 1`,
`|𝔯_J|, |𝔯′_J| ≤ C(e^{−γ₀𝗄} + J·𝔐_J(𝗄))` with `C` independent of `J` and `τ`.

Scope: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `ψ₀ ≤ φ < π/2`, `ψ₀ = arctan(5/2)`, `𝗄 = cos(φ − ψ₀)/ρ`,
`γ₀ = 0.39`, `𝔐_J = n76_nl_MJ` (the sup over real `j` of the text), `β_j = V190.bP j`.
Hypotheses that differ: Lemma P297 is the hypothesis `n76_nl_P297` (with `𝔟_i = n75_c2_b` of
Lemma P282 of v222); Lemma P247 (a) of v211 with Theorem 226 of v213 are used as formalised.

[formalises: v229 Theorem 239 (a, given Lemma P297)] -/
theorem n76_T239a (hP : n76_nl_P297) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, ∀ J : ℕ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ → φ < π / 2 →
      1 ≤ J →
      ‖n76_nl_r J (ρ * cexp (φ * I))‖ ≤
        C * (Real.exp (-(0.39 * n76_nl_k ρ φ)) + J * n76_nl_MJ J (n76_nl_k ρ φ)) ∧
      ‖n76_nl_r2 J (ρ * cexp (φ * I))‖ ≤
        C * (Real.exp (-(0.39 * n76_nl_k ρ φ)) + J * n76_nl_MJ J (n76_nl_k ρ φ)) := by
  have hpi := Real.pi_pos
  obtain ⟨C2, hC2⟩ := hP
  obtain ⟨Cb, hCb0, hCb⟩ := n76_nl_Km_small
  obtain ⟨K, hK⟩ := n75_c2_P282.2.1
  set Kb := max K 0
  have hK0 : 0 ≤ Kb := le_max_right _ _
  set ω := n76_nl_om
  have hω := n76_nl_norm_om
  set Bω := n76_nl_bd ω hω
  set B1 := n76_nl_bd 1 norm_one
  have hKbω : ∀ x ∈ closedBall (0 : ℂ) Bω.ρ, ‖Bω.b x‖ ≤ Kb := fun x hx ↦ by
    refine (hK _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_mul, hω, one_mul]
    exact mem_closedBall_zero_iff.1 hx
  have hKb1 : ∀ x ∈ closedBall (0 : ℂ) B1.ρ, ‖B1.b x‖ ≤ Kb := fun x hx ↦ by
    refine (hK _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_mul, norm_one, one_mul]
    exact mem_closedBall_zero_iff.1 hx
  have hbjω := n71_e_bj_le Bω hKbω
  have hbj1 := n71_e_bj_le B1 hKb1
  set CX := 4 * (‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π) * Real.exp (0.48 / 8)
  have hCX : 0 ≤ CX := by positivity
  set e16 := Real.exp (1 / 16)
  have he16 : 0 < e16 := Real.exp_pos _
  set C0 := CX + 120 * e16 * Kb + e16 * |C2|
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0 + Cb, by positivity, fun ρ φ J hρ hρ2 hφ1 hφ2 hJ ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτdef
  set τ' : ℂ := ρ * cexp (((φ - n76_nl_psi : ℝ) : ℂ) * I)
  set κ := n76_nl_k ρ φ with hκdef
  have hκ : 0 < κ := n76_nl_k_pos hρ hφ1 hφ2.le
  have hρκ : ρ * κ = Real.cos (φ - n76_nl_psi) := n76_nl_rk hρ
  have hcos := n76_nl_cos_ge hφ1 hφ2.le
  have hcos1 := Real.cos_le_one (φ - n76_nl_psi)
  have hnτ : ‖τ‖ = ρ := n76_gc_norm_tau hρ hτdef
  have hτ0 : τ ≠ 0 := by rw [← norm_pos_iff, hnτ]; exact hρ
  have hτ're : 0 < τ'.re := n76_nl_tp_re hρ hφ1 hφ2.le
  have hκ' : (1 / τ').re = κ := n76_nl_tp_inv_re hρ
  obtain ⟨ε, hform, hε⟩ := hC2 ρ φ hρ hρ2 hφ1 hφ2
  rw [← hτdef] at hform
  -- the decomposition
  have hlap : n76_nl_lap τ = ω ^ (1 / 2 : ℂ) * Bω.mainI τ' := n76_nl_lap_eq hρ
  have hmain : Bω.mainI τ' = Bω.DJ τ' J + ∑ j ∈ Finset.range J,
      Bω.bj j * (τ' ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) := by
    rw [BD.DJ]; ring
  have hS1 : ω ^ (1 / 2 : ℂ) * ∑ j ∈ Finset.range J,
      Bω.bj j * (τ' ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) =
      ∑ j ∈ Finset.range J,
        B1.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n76_nl_bd_bj ω hω j, ← n76_nl_pow_id hρ hφ1 hφ2 j]
    ring
  have hPsum : n76_cz0 τ * ∑ j ∈ Finset.range J,
      B1.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) =
      cexp (τ / 8) * ∑ i ∈ Finset.range J, B1.cB i * τ ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := V210.cpow_combine hτ0 j
    simp only [n76_cz0, BD.cB]
    linear_combination (cexp (τ / 8) * B1.bj j * Real.Gamma ((j : ℝ) + 1 / 2)) * this
  set E := cexp (I * Vcl / (2 * τ))
  set sq := ((√(2 / √3) : ℝ) : ℂ)
  have hsq0 : sq ≠ 0 := ofReal_ne_zero.2 (by linarith [n76_nl_sq_ge])
  have hsq : sq * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j =
      ∑ k ∈ Finset.range J, B1.dK k * τ ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← n76_nl_bd_coeff k]; ring
  set X := cexp (τ / 8) * (∑ i ∈ Finset.range J, B1.cB i * τ ^ i) -
    ∑ k ∈ Finset.range J, B1.dK k * τ ^ k
  set W := X + n76_cz0 τ * (ω ^ (1 / 2 : ℂ) * Bω.DJ τ' J + ε)
  have hid : n76_Kp τ + I * n76_Km τ = sq * E * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j +
      E * W := by
    rw [hform, hlap, hmain]
    simp only [W, X]
    linear_combination n76_cz0 τ * E * hS1 + E * hPsum - E * hsq
  have hr2 : n76_nl_r2 J τ = W / sq := by
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    rw [n76_nl_r2, hid]
    field_simp
    ring
  -- the pieces
  set M := n76_nl_MJ J κ
  have hM0 : 0 ≤ M := Bω.MJ_nonneg (J := J) hκ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set Ex := Real.exp (-(0.39 * κ))
  have hEx : 0 ≤ Ex := (Real.exp_pos _).le
  have hX : ‖X‖ ≤ CX * J * M := by
    have hτ2 : ‖τ‖ ≤ 2 := by rw [hnτ]; linarith
    have hτκ : ‖τ‖ * κ ≤ 1 := by rw [hnτ, hρκ]; exact hcos1
    have h := B1.X_bound hK0 hbj1 hτ2 hκ hτκ hJ
    exact h
  set A := (Real.sqrt (2 * π * ρ))⁻¹
  have hc0 : ‖n76_cz0 τ‖ ≤ A * e16 := n76_gt_norm_c0 hρ hρ2
  have hA0 : 0 ≤ A := by positivity
  have hs2 : 0 < Real.sqrt (2 * π * ρ) := Real.sqrt_pos.2 (by positivity)
  have hsk : 0 < √κ := Real.sqrt_pos.2 hκ
  have hk1 : 1 ≤ κ := by
    rw [hκdef, n76_nl_k, le_div_iff₀ hρ]; linarith
  have hprod : 1 ≤ Real.sqrt (2 * π * ρ) * √κ := by
    rw [← Real.sqrt_mul (by positivity), Real.one_le_sqrt]
    have : 2 * π * ρ * κ = 2 * π * (ρ * κ) := by ring
    rw [this, hρκ]; nlinarith [Real.pi_gt_three]
  have hq1 : A * κ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hκ.le, ← Real.sqrt_eq_rpow, ← mul_inv]
    exact inv_le_one_of_one_le₀ hprod
  have hq2 : A / κ ≤ 1 := by
    rw [div_le_one hκ]
    have hsk1 : √κ ≤ κ := by
      rw [Real.sqrt_le_left hκ.le]; nlinarith
    have : 1 ≤ Real.sqrt (2 * π * ρ) * κ := hprod.trans (by gcongr)
    calc A ≤ A * (Real.sqrt (2 * π * ρ) * κ) := le_mul_of_one_le_right hA0 this
      _ = κ := by simp only [A]; field_simp
  have hq3 : A * ρ ≤ 1 := by
    have : ρ ≤ Real.sqrt (2 * π * ρ) := by
      rw [Real.le_sqrt hρ.le (by positivity)]; nlinarith [Real.pi_gt_three]
    calc A * ρ ≤ A * Real.sqrt (2 * π * ρ) := by gcongr
      _ = 1 := by simp only [A]; field_simp
  have hD := Bω.DJ_bound2 hK0 hKbω hbjω hτ're J
  rw [hκ', n76_nl_bd_MJ] at hD
  have hG : Bω.G ≤ 6 := by
    change (1 - 0.39 / 0.48)⁻¹ ≤ 6
    norm_num
  have hG0 : 0 ≤ Bω.G := Bω.G_pos.le
  have hs1 : (√Bω.s1)⁻¹ ≤ 2 := by
    change (√0.39)⁻¹ ≤ 2
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num),
      Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hs10 : 0 ≤ (√Bω.s1)⁻¹ := by positivity
  set g := Bω.G with hgdef
  set s := (√Bω.s1)⁻¹ with hsdef
  have hs1v : Bω.s1 = 0.39 := rfl
  rw [hs1v] at hD
  clear_value g s
  have hKD : ‖n76_cz0 τ‖ * ‖Bω.DJ τ' J‖ ≤ 120 * e16 * Kb * (Ex + J * M) := by
    have hkh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
    calc ‖n76_cz0 τ‖ * ‖Bω.DJ τ' J‖ ≤ (A * e16) *
          (Kb * (g + J) * M * κ ^ (-(1 / 2 : ℝ)) +
            10 * g * Kb * s * Ex / κ) :=
          mul_le_mul hc0 hD (norm_nonneg _) (by positivity)
      _ = e16 * (Kb * (g + J) * M * (A * κ ^ (-(1 / 2 : ℝ))) +
            10 * g * Kb * s * Ex * (A / κ)) := by ring
      _ ≤ e16 * (Kb * (6 + J) * M * 1 + 10 * 6 * Kb * 2 * Ex * 1) := by gcongr
      _ ≤ 120 * e16 * Kb * (Ex + J * M) := by
          have h7 : (6 + (J : ℝ)) ≤ 120 * J := by linarith
          have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg he16.le hK0) hM0)
          have e1 : e16 * (Kb * (6 + J) * M * 1 + 10 * 6 * Kb * 2 * Ex * 1) =
              e16 * Kb * M * (6 + J) + 120 * e16 * Kb * Ex := by ring
          have e2 : 120 * e16 * Kb * (Ex + J * M) =
              e16 * Kb * M * (120 * J) + 120 * e16 * Kb * Ex := by ring
          rw [e1, e2]; linarith
  have hKe : ‖n76_cz0 τ‖ * ‖ε‖ ≤ e16 * |C2| * Ex := by
    calc ‖n76_cz0 τ‖ * ‖ε‖ ≤ (A * e16) * (|C2| * ρ * Ex) :=
          mul_le_mul hc0 (hε.trans (by gcongr; exact le_abs_self _)) (norm_nonneg _)
            (by positivity)
      _ = e16 * |C2| * Ex * (A * ρ) := by ring
      _ ≤ e16 * |C2| * Ex * 1 := by gcongr
      _ = _ := mul_one _
  have hW : ‖W‖ ≤ C0 * (Ex + J * M) := by
    have h1 : ‖W‖ ≤ ‖X‖ + (‖n76_cz0 τ‖ * ‖Bω.DJ τ' J‖ + ‖n76_cz0 τ‖ * ‖ε‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, n76_nl_norm_om_half, one_mul]
    have hJM : 0 ≤ (J : ℝ) * M := by positivity
    calc ‖W‖ ≤ CX * J * M + (120 * e16 * Kb * (Ex + J * M) + e16 * |C2| * Ex) := by
          linarith
      _ ≤ C0 * (Ex + J * M) := by
          have e : C0 * (Ex + J * M) - (CX * J * M + (120 * e16 * Kb * (Ex + J * M) +
              e16 * |C2| * Ex)) = CX * Ex + e16 * |C2| * (J * M) := by simp only [C0]; ring
          have := mul_nonneg hCX hEx
          have := mul_nonneg (mul_nonneg he16.le (abs_nonneg C2)) hJM
          linarith
  have hr2b : ‖n76_nl_r2 J τ‖ ≤ C0 * (Ex + J * M) := by
    rw [hr2]; exact (n76_nl_div_sq_le W).trans hW
  have hEJ : 0 ≤ Ex + J * M := by positivity
  have hCC : C0 * (Ex + J * M) ≤ (C0 + Cb) * (Ex + J * M) := by
    have := mul_nonneg hCb0 hEJ
    linarith
  refine ⟨?_, hr2b.trans hCC⟩
  rw [n76_nl_r_eq]
  have hKm := hCb ρ φ hρ hρ2 hφ1 hφ2
  rw [← hτdef] at hKm
  calc ‖n76_nl_r2 J τ - I * (n76_Km τ * cexp (-(I * Vcl) / (2 * τ))) / sq‖
      ≤ ‖n76_nl_r2 J τ‖ + ‖I * (n76_Km τ * cexp (-(I * Vcl) / (2 * τ))) / sq‖ :=
        norm_sub_le _ _
    _ ≤ C0 * (Ex + J * M) + Cb * Ex := by
        refine add_le_add hr2b ((n76_nl_div_sq_le _).trans ?_)
        rw [norm_mul, norm_I, one_mul]; exact hKm
    _ ≤ (C0 + Cb) * (Ex + J * M) := by
        have := mul_nonneg hCb0 (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hM0)
        have e : (C0 + Cb) * (Ex + J * M) = C0 * (Ex + J * M) + Cb * Ex + Cb * (J * M) := by
          ring
        linarith

end MockTheta.N76
