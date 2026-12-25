module

public import MockTheta.N75C2T235
public import MockTheta.N76SDefs
import Mathlib.Tactic

/-!
# v225 Lemma P287 (a) and (b): the remainder with factorials for `0.35 ≤ σ ≤ 20`

* `n77_e_P286 b`: the statement of Lemma P286 of v225 for a function `b` (in place of `𝔟_i`):
  for `0 < t ≤ t₀`, `0.35 ≤ σ ≤ 20`, `τ = t(1 + iσ)`, `γ = γ(σ)` of v225 (`n76_ss_gam`):
  `g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}b(ξ) dξ + ε]`,
  `|ε| ≤ C·t^{−k}e^{−γ/|τ|}`;
* (a) is Theorem 235 (a) of v222 (`N75.n75_c2_T235_a`);
* (b) by the proof of Theorem 235 (b) of v222 (`N75.n75_c2_T235_b_of`, the proof of Lemma P243 (b)
  of v210 on the ray), with the new constants: `|τ| ≤ 21t`, `0.0007 ≤ γ < 0.3975`, so
  `γ/R ≤ 0.83` (`R = 0.48`) and `γ^{−1/2} ≤ 40`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76
open V211 (BD A1)

/-- The statement of Lemma P286 of v225 for a function `b` (in place of `𝔟_i`). -/
def n77_e_P286 (b : ℂ → ℂ) : Prop :=
  ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 → ∃ ε : ℂ,
    V189.gc I (n71_tau t σ) = (2 * π * n71_tau t σ) ^ (-(1 / 2 : ℂ)) *
        cexp (n71_tau t σ / 8) * cexp (A1 / n71_tau t σ) *
        (n71_e_lap b (n76_ss_gam σ) (n71_tau t σ) + ε) ∧
      ‖ε‖ ≤ C / t ^ k * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖))

/-- `𝔐_J = sup{Γ(x + ½)·(r/R)^x : min(J, 0.9γ(σ)/r) ≤ x ≤ J}`, `R = 0.48`, `γ` of v225. -/
def n77_e_MJ (J : ℕ) (r σ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (r / 0.48) ^ x) ''
    Icc (min (J : ℝ) (0.9 * n76_ss_gam σ / r)) J)

lemma n77_e_MJ_eq (B : BD) (hρ : B.ρ = 0.48) {σ : ℝ} (hs : B.s1 = n76_ss_gam σ) {r : ℝ}
    (hr : 0 < r) (J : ℕ) : B.MJ J (1 / (r : ℂ)).re = n77_e_MJ J r σ := by
  have hk : (1 / (r : ℂ)).re = 1 / r := by
    rw [← ofReal_one, ← ofReal_div, ofReal_re]
  rw [BD.MJ, n77_e_MJ, hk, hρ, hs]
  have e1 : 0.9 * n76_ss_gam σ * (1 / r) = 0.9 * n76_ss_gam σ / r := by ring
  rw [e1]
  congr 1
  refine image_congr fun x _ ↦ ?_
  congr 1
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  congr 1
  field_simp

lemma n77_e_gam_ge (σ : ℝ) : 0.0007 ≤ n76_ss_gam σ := by
  rw [n76_ss_gam]
  have h1 : 1 ≤ √(1 + σ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have h2 := le_max_left (0 : ℝ) (V210.Vcl * σ / (2 * (1 + σ ^ 2)) - V210.Vcl / 36)
  nlinarith

lemma n77_e_norm_tau_bounds {t σ : ℝ} (ht : 0 < t) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 20) :
    t ≤ ‖n71_tau t σ‖ ∧ ‖n71_tau t σ‖ ≤ 21 * t := by
  rw [n71_e_norm_tau ht]
  have h1 : 1 ≤ ‖(1 : ℂ) + σ * I‖ := by
    have := Complex.re_le_norm ((1 : ℂ) + σ * I)
    simpa using this
  have h2 : ‖(1 : ℂ) + σ * I‖ ≤ 21 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hσ0]
    linarith
  constructor <;> nlinarith

/-- The ray integral as `ω^{1/2}` times the real Laplace integral of `x ↦ 𝔟_i(ωx)` at `|τ|`. -/
lemma n77_e_lap_eq {τ : ℂ} (hτ : τ ≠ 0) (s : ℝ) (hs : 0 < s) (hsR : s < 0.48) :
    n71_e_lap n75_c2_b s τ = (τ / (‖τ‖ : ℂ)) ^ (1 / 2 : ℂ) *
      (n75_c2_bdR s hs hsR (τ / (‖τ‖ : ℂ)) (n71_e_norm_omega hτ)).mainI (‖τ‖ : ℂ) := by
  have hr0 : (‖τ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_pos_iff.2 hτ).ne'
  rw [n71_e_lap, BD.mainI]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change _ = cexp (-(x : ℂ) / (‖τ‖ : ℂ)) * (((√x)⁻¹ : ℝ) : ℂ) *
    n75_c2_b (τ / (‖τ‖ : ℂ) * x)
  have e : -((x : ℂ) * (τ / (‖τ‖ : ℂ))) / τ = -(x : ℂ) / (‖τ‖ : ℂ) := by field_simp
  rw [e, mul_comm (x : ℂ)]

lemma n77_e_bj_rot (s s' : ℝ) (hs : 0 < s) (hsR : s < 0.48) (hs' : 0 < s')
    (hsR' : s' < 0.48) {ω : ℂ} (hω : ‖ω‖ = 1) (j : ℕ) :
    (n75_c2_bdR s hs hsR ω hω).bj j = ω ^ j * (n75_c2_bdR s' hs' hsR' 1 norm_one).bj j := by
  change iteratedDeriv j (fun x ↦ n75_c2_b (ω * x)) 0 / j.factorial =
    ω ^ j * (iteratedDeriv j (fun x ↦ n75_c2_b (1 * x)) 0 / j.factorial)
  have h : iteratedDeriv j (fun x ↦ n75_c2_b (ω * x)) 0 = ω ^ j * iteratedDeriv j n75_c2_b 0 :=
    n75_c2_BI.n71_e_iteratedDeriv_rot hω j
  simp only [one_mul]
  change _ = ω ^ j * (iteratedDeriv j n75_c2_b 0 / j.factorial)
  rw [h]
  ring

/-- The final count of the proof of (b), with abstract quantities (the constants of v225). -/
lemma n77_e_assemble {X P Ω D ε : ℂ} {CX e Kb C2 t G s' M κ Ex : ℝ} {J k : ℕ}
    (hΩ : ‖Ω‖ = 1) (ht : 0 < t) (ht1 : t ≤ 1) (hK0 : 0 ≤ Kb) (hCX : 0 ≤ CX) (he : 0 ≤ e)
    (hG : G ≤ 10) (hs'0 : 0 ≤ s') (hs' : s' ≤ 40) (hM : 0 ≤ M) (hJ : 1 ≤ (J : ℝ))
    (hEx : 0 ≤ Ex) (hκ : 0 < κ) (hX : ‖X‖ ≤ CX * (Ex + J * M)) (hP : ‖P‖ ≤ e * (√t)⁻¹)
    (hD : ‖D‖ ≤ Kb * (G + J) * M * κ ^ (-(1 / 2 : ℝ)) + 10 * G * Kb * s' * Ex / κ)
    (hq1 : (√t)⁻¹ * κ ^ (-(1 / 2 : ℝ)) ≤ 5) (hq2 : (√t)⁻¹ / κ ≤ 21)
    (hε : ‖ε‖ ≤ C2 / t ^ k * Ex) :
    ‖X + P * (Ω * D + ε)‖ ≤ (CX + 85000 * e * Kb + e * |C2|) / t ^ (k + 1) * (Ex + J * M) := by
  set W := Ex + J * M
  have hJM : 0 ≤ (J : ℝ) * M := mul_nonneg (by linarith) hM
  have hW0 : 0 ≤ W := by positivity
  have hW1 : Ex ≤ W := by simp only [W]; linarith
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsi : 0 ≤ (√t)⁻¹ := by positivity
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hq1n : 0 ≤ (√t)⁻¹ * κ ^ (-(1 / 2 : ℝ)) := by positivity
  have hq2n : 0 ≤ (√t)⁻¹ / κ := by positivity
  have hb1 : (√t)⁻¹ * ‖D‖ ≤ 85000 * Kb * W := by
    refine (mul_le_mul_of_nonneg_left hD hsi).trans ?_
    have ea : (√t)⁻¹ * (Kb * (G + J) * M * κ ^ (-(1 / 2 : ℝ)) + 10 * G * Kb * s' * Ex / κ) =
        Kb * (G + J) * M * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          10 * G * Kb * s' * Ex * ((√t)⁻¹ / κ) := by ring
    rw [ea]
    have hGJ : G + J ≤ 11 * J := by linarith
    calc Kb * (G + J) * M * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          10 * G * Kb * s' * Ex * ((√t)⁻¹ / κ)
        ≤ Kb * (11 * J) * M * 5 + 10 * 10 * Kb * 40 * Ex * 21 := by gcongr
      _ ≤ 85000 * Kb * W := by
          simp only [W]
          nlinarith [mul_nonneg hK0 hJM, mul_nonneg hK0 hEx]
  have hPD : ‖P‖ * ‖Ω * D‖ ≤ 85000 * e * Kb * W := by
    rw [norm_mul Ω, hΩ, one_mul]
    calc ‖P‖ * ‖D‖ ≤ e * (√t)⁻¹ * ‖D‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = e * ((√t)⁻¹ * ‖D‖) := by ring
      _ ≤ e * (85000 * Kb * W) := mul_le_mul_of_nonneg_left hb1 he
      _ = _ := by ring
  have htk : 0 < t ^ k := by positivity
  have hsqt : (√t)⁻¹ ≤ 1 / t := by
    rw [one_div]
    refine inv_anti₀ ht ?_
    calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 ht1)
          (Real.sqrt_nonneg _)
      _ = √t := mul_one _
  have hPe : ‖P‖ * ‖ε‖ ≤ e * |C2| / t ^ (k + 1) * W := by
    have hC : ‖ε‖ ≤ |C2| / t ^ k * Ex :=
      hε.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) htk.le)
        hEx)
    calc ‖P‖ * ‖ε‖ ≤ (e * (√t)⁻¹) * (|C2| / t ^ k * Ex) :=
          mul_le_mul hP hC (norm_nonneg _) (by positivity)
      _ ≤ (e * (1 / t)) * (|C2| / t ^ k * Ex) := by gcongr
      _ = e * |C2| / t ^ (k + 1) * Ex := by rw [pow_succ]; field_simp
      _ ≤ e * |C2| / t ^ (k + 1) * W := by gcongr
  have ht1' : 1 ≤ 1 / t ^ (k + 1) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ ht.le ht1
  have h0 : ‖X + P * (Ω * D + ε)‖ ≤ ‖X‖ + (‖P‖ * ‖Ω * D‖ + ‖P‖ * ‖ε‖) := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  have hA0 : 0 ≤ (CX + 85000 * e * Kb) * W := by positivity
  have hT : (CX + 85000 * e * Kb) * W ≤ (CX + 85000 * e * Kb) / t ^ (k + 1) * W := by
    have := mul_le_mul_of_nonneg_left ht1' hA0
    calc (CX + 85000 * e * Kb) * W = (CX + 85000 * e * Kb) * W * 1 := by ring
      _ ≤ (CX + 85000 * e * Kb) * W * (1 / t ^ (k + 1)) := this
      _ = _ := by ring
  have e2 : (CX + 85000 * e * Kb + e * |C2|) / t ^ (k + 1) * W =
      (CX + 85000 * e * Kb) / t ^ (k + 1) * W + e * |C2| / t ^ (k + 1) * W := by ring
  rw [e2]
  have h3 : ‖X‖ + ‖P‖ * ‖Ω * D‖ ≤ (CX + 85000 * e * Kb) * W := by
    have : (CX + 85000 * e * Kb) * W = CX * W + 85000 * e * Kb * W := by ring
    linarith
  linarith

/-- Lemma P287 (b) given the statement of Lemma P286 for `𝔟_i` of Lemma P282 of v222. -/
theorem n77_e_P287_b_of (hP : n77_e_P286 n75_c2_b) :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.35 ≤ σ → σ ≤ 20 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) + J * n77_e_MJ J ‖n71_tau t σ‖ σ) := by
  obtain ⟨t₁, ht₁, C2, k, hC2⟩ := hP
  have hsub : closedBall (0 : ℂ) 0.48 ⊆ ball 0 0.482 := closedBall_subset_ball (by norm_num)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 0.48).exists_bound_of_continuousOn
    (n75_c2_b_diff.continuousOn.mono hsub)
  set Kb := max K 0
  have hK0 : 0 ≤ Kb := le_max_right _ _
  have hKb : ∀ x ∈ closedBall (0 : ℂ) 0.48, ‖n75_c2_b x‖ ≤ Kb := fun x hx ↦
    (hK x hx).trans (le_max_left _ _)
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  set CX := 4 * (c2 * Kb * √π) * Real.exp (0.48 / 8)
  set e := Real.exp 1
  have he0 : 0 < e := Real.exp_pos 1
  have hCX : 0 ≤ CX := by positivity
  refine ⟨min t₁ (1 / 20), lt_min ht₁ (by norm_num), CX + 85000 * e * Kb + e * |C2|, k + 1,
    fun t σ J ht ht0 hσ0 hσ1 hJ ↦ ?_⟩
  have htt1 : t ≤ t₁ := ht0.trans (min_le_left _ _)
  have ht5 : t ≤ 1 / 20 := ht0.trans (min_le_right _ _)
  obtain ⟨ε, hform, hε⟩ := hC2 t σ ht htt1 hσ0 hσ1
  set τ := n71_tau t σ with hτdef
  set γ := n76_ss_gam σ with hγdef
  have hγ0' : 0.0007 ≤ γ := n77_e_gam_ge σ
  have hγ0 : 0 < γ := by linarith
  have hγR : γ < 0.3975 := n76_ss_gam_lt hσ0 hσ1
  have hγR' : γ < 0.48 := by linarith
  obtain ⟨hTlo, hThi⟩ := n77_e_norm_tau_bounds ht (by linarith) hσ1
  set T := ‖τ‖ with hTdef
  have hT0 : 0 < T := ht.trans_le hTlo
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 hT0
  have hω := n71_e_norm_omega hτ0
  set ω : ℂ := τ / (T : ℂ) with hωdef
  set Bω := n75_c2_bdR γ hγ0 hγR' ω hω
  set B0 := n75_c2_bdR γ hγ0 hγR' 1 norm_one
  have hKbω : ∀ x ∈ closedBall (0 : ℂ) Bω.ρ, ‖Bω.b x‖ ≤ Kb := fun x hx ↦ by
    refine hKb _ ?_
    rw [mem_closedBall_zero_iff, norm_mul, hω, one_mul]
    exact mem_closedBall_zero_iff.1 hx
  have hKb0 : ∀ x ∈ closedBall (0 : ℂ) B0.ρ, ‖B0.b x‖ ≤ Kb := fun x hx ↦ by
    change ‖n75_c2_b (1 * x)‖ ≤ Kb
    rw [one_mul]
    exact hKb _ hx
  have hbjω := n71_e_bj_le Bω hKbω
  have hbj0 := n71_e_bj_le B0 hKb0
  set τ' : ℂ := (T : ℂ)
  have hτ're : 0 < τ'.re := by simp [τ', hT0]
  set κ := (1 / τ').re
  have hκ : κ = 1 / T := by simp only [κ, τ']; rw [← ofReal_one, ← ofReal_div, ofReal_re]
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hlap : n71_e_lap n75_c2_b γ τ = ω ^ (1 / 2 : ℂ) * Bω.mainI τ' :=
    n77_e_lap_eq hτ0 γ hγ0 hγR'
  have hmain : Bω.mainI τ' = Bω.DJ τ' J + ∑ j ∈ Finset.range J,
      Bω.bj j * (τ' ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) := by
    rw [BD.DJ]; ring
  have hrot : ∀ j, Bω.bj j = ω ^ j * B0.bj j := fun j ↦
    n77_e_bj_rot γ γ hγ0 hγR' hγ0 hγR' hω j
  have hS1 : ω ^ (1 / 2 : ℂ) * ∑ j ∈ Finset.range J,
      Bω.bj j * (τ' ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) =
      ∑ j ∈ Finset.range J,
        B0.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrot j, ← n71_e_pow_id hτ0 j]
    ring
  set P := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  have hPsum : P * ∑ j ∈ Finset.range J,
      B0.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) =
      cexp (τ / 8) * ∑ i ∈ Finset.range J, B0.cB i * τ ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := V210.cpow_combine hτ0 j
    simp only [P, BD.cB]
    linear_combination (cexp (τ / 8) * B0.bj j * Real.Gamma ((j : ℝ) + 1 / 2)) * this
  set E := cexp (A1 / τ)
  set sq := ((√(2 / √3) : ℝ) : ℂ)
  have hsq : sq * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j =
      ∑ k ∈ Finset.range J, B0.dK k * τ ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← n75_c2_coeff γ hγ0 hγR' k]; ring
  set X := cexp (τ / 8) * (∑ i ∈ Finset.range J, B0.cB i * τ ^ i) -
    ∑ k ∈ Finset.range J, B0.dK k * τ ^ k
  have hid : V189.gc I τ - sq * E * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j =
      E * (X + P * (ω ^ (1 / 2 : ℂ) * Bω.DJ τ' J + ε)) := by
    rw [hform, hlap, hmain]
    linear_combination (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * cexp (A1 / τ) * hS1 +
      cexp (A1 / τ) * hPsum - cexp (A1 / τ) * hsq
  rw [hid, norm_mul]
  set M := n77_e_MJ J T σ
  have hMω : Bω.MJ J κ = M := n77_e_MJ_eq Bω rfl rfl hT0 J
  have hM0 : B0.MJ J κ = M := n77_e_MJ_eq B0 rfl rfl hT0 J
  have hMnn : 0 ≤ M := hMω ▸ Bω.MJ_nonneg hκ0
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hEk : 0 ≤ Real.exp (-(γ / T)) := (Real.exp_pos _).le
  have hX : ‖X‖ ≤ CX * (Real.exp (-(γ / T)) + J * M) := by
    have hτ2 : ‖τ‖ ≤ 2 := by linarith
    have hτκ : ‖τ‖ * κ ≤ 1 := by rw [hκ, ← hTdef]; field_simp; rfl
    have h := B0.X_bound hK0 hbj0 hτ2 hκ0 hτκ hJ
    rw [hM0] at h
    have h' : ‖X‖ ≤ CX * (J * M) := by
      refine h.trans (le_of_eq ?_); rw [show B0.ρ = 0.48 from rfl]; simp only [CX]; ring
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hCX)
  have hP : ‖P‖ ≤ e * (√t)⁻¹ := V210.norm_pref_le ht (by linarith)
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hD := Bω.DJ_bound2 hK0 hKbω hbjω hτ're J
  have hs1κ : Bω.s1 * κ = γ / T := by
    rw [show Bω.s1 = γ from rfl, hκ]; ring
  rw [hMω, hs1κ] at hD
  have hG : Bω.G ≤ 10 := by
    change (1 - γ / 0.48)⁻¹ ≤ 10
    have h9 : γ / 0.48 ≤ 0.9 := by rw [div_le_iff₀ (by norm_num)]; linarith
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num; linarith
  have hs' : (√Bω.s1)⁻¹ ≤ 40 := by
    change (√γ)⁻¹ ≤ 40
    rw [inv_le_comm₀ (Real.sqrt_pos.2 hγ0) (by norm_num), Real.le_sqrt (by norm_num) hγ0.le]
    linarith
  have hq1 : (√t)⁻¹ * κ ^ (-(1 / 2 : ℝ)) ≤ 5 := by
    have hk2 : κ ^ (-(1 / 2 : ℝ)) = √T := by
      rw [hκ, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), one_div,
        Real.inv_rpow hT0.le, inv_inv]
    rw [hk2, inv_mul_le_iff₀ hst]
    have h9 : √T ≤ √(25 * t) := Real.sqrt_le_sqrt (by linarith)
    have h3 : √25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), h3] at h9
    linarith
  have hq2 : (√t)⁻¹ / κ ≤ 21 := by
    rw [hκ, div_div_eq_mul_div, div_one, inv_mul_le_iff₀ hst]
    have h1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h2 : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
    nlinarith
  have hA := n77_e_assemble (X := X) (P := P) (D := Bω.DJ τ' J) (ε := ε) (k := k)
    (n71_e_norm_cpow_half hω) ht (by linarith) hK0 hCX he0.le hG
    (by positivity) hs' hMnn hJ1 hEk hκ0 hX hP hD hq1 hq2 hε
  exact (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (by ring)

end MockTheta.N77
