module

public import MockTheta.N75C2P282
public import MockTheta.N71EP271b
public import MockTheta.N71GP270Tag
public import MockTheta.N71HP250
import Mathlib.Tactic

/-!
# v222 Theorem 235: the radius `R = 0.48`

With `𝔟_i` of Lemma P282 (`n75_c2_b`, holomorphic on `|ξ| < 0.482`):

* (a) `|b_j| ≤ K·j!·0.48^{−j}`, from the identity of formal series of Lemma P247 (a) of v211
  (`N71.n71_e_bP_bound`) with `ρ = 0.48`;
* (b) the remainder bound of Lemma P271 (b) of v218 with `R = 0.48`: the proof of
  `N71.n71_e_P271_b` with `ρ = 0.48`, where `(1 − γ/R)^{−1} ≤ 10` still holds (`γ ≤ 0.345`);
  Lemma P270 of v218 for this `𝔟_i` comes from `N71.n71_gp_P270`, since on `|ξ| < 0.3855` the
  `𝔟_i` of Lemma P282 is `n71_e_bM n71_b_M` (`n75_c2_b_eq_bM`, Lemma P281 (b));
* (c) the remainder bound of Lemma P250 (c) of v212 with `R = 0.48` (`σ₁ = 0.2`, `κ₀ = 0.157`):
  `V211.BD.P247_b` with `ρ = 0.48` and the Laplace form `N71.n71_h_HForm` of Lemma P250 (b).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.N71
open V211 (BD A1)

/-- The `BD` of `ξ ↦ 𝔟_i(ωξ)` (`|ω| = 1`) with `σ₁ = s`, `ρ = 0.48`, `ρ′ = 0.482`. -/
def n75_c2_bdR (s : ℝ) (hs : 0 < s) (hsR : s < 0.48) (ω : ℂ) (hω : ‖ω‖ = 1) : BD where
  b x := n75_c2_b (ω * x)
  s1 := s
  ρ := 0.48
  ρ' := 0.482
  hs1 := hs
  hs1ρ := hsR
  hρ' := by norm_num
  diff := n75_c2_BI.diff.comp (differentiableOn_id.const_mul ω) (n75_c2_BI.n71_e_mapsTo hω)

/-- The coefficients against Lemma P192 (a) of v190 (Lemma P247 (a) of v211). -/
lemma n75_c2_coeff (s : ℝ) (hs : 0 < s) (hsR : s < 0.48) (j : ℕ) :
    ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = (n75_c2_bdR s hs hsR 1 norm_one).dK j :=
  n75_c2_BI.n71_e_coeff 0.1 (by norm_num) (by norm_num) j

/-- **Theorem 235 (a)** of v222: `|b_j| ≤ K·j!·R^{−j}` with `R = 0.48`.

Scope: `b_j = V190.bP j` are the coefficients of Lemma P192 (a) of v190, which are the `β_j` of
the note by Theorem 226 of v213 (`Theorem226.lean`, Corollary 75). The function `𝔟_i` is that of
Lemma P282 (`n75_c2_b`); the identity of formal series is Lemma P247 (a) of v211 as formalised
(`SaddleData.bd.coeff_eq`, through `N71.n71_e_coeff`). Not formalised: nothing.
[formalises: v222 Theorem 235 (a)] -/
theorem n75_c2_T235_a : ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.48) ^ j := by
  obtain ⟨K, hK⟩ := n71_e_bP_bound (n75_c2_bdR 0.1 (by norm_num) (by norm_num) 1 norm_one)
    (n75_c2_coeff 0.1 (by norm_num) (by norm_num))
  refine ⟨K, fun j ↦ ?_⟩
  have := hK j
  rwa [show (n75_c2_bdR 0.1 (by norm_num) (by norm_num) 1 norm_one).ρ = 0.48 from rfl,
    ← one_div] at this

/-! ### (b) -/

/-- `𝔐_J = sup{Γ(x + ½)·(r/R)^x : min(J, 0.9γ(σ)/r) ≤ x ≤ J}` with `R = 0.48`, `r = |τ|`. -/
def n75_c2_MJ (J : ℕ) (r σ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (r / 0.48) ^ x) ''
    Icc (min (J : ℝ) (0.9 * n71_gam σ / r)) J)

lemma n75_c2_MJ_eq (B : BD) (hρ : B.ρ = 0.48) {σ : ℝ} (hs : B.s1 = n71_gam σ) {r : ℝ}
    (hr : 0 < r) (J : ℕ) : B.MJ J (1 / (r : ℂ)).re = n75_c2_MJ J r σ := by
  have hk : (1 / (r : ℂ)).re = 1 / r := by
    rw [← ofReal_one, ← ofReal_div, ofReal_re]
  rw [BD.MJ, n75_c2_MJ, hk, hρ, hs]
  have e1 : 0.9 * n71_gam σ * (1 / r) = 0.9 * n71_gam σ / r := by ring
  rw [e1]
  congr 1
  refine image_congr fun x _ ↦ ?_
  congr 1
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  congr 1
  field_simp

/-- Theorem 235 (b) given Lemma P270 of v218 for `𝔟_i` (`n71_e_P270 n75_c2_b`). -/
theorem n75_c2_T235_b_of (hP : n71_e_P270 n75_c2_b) :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n75_c2_MJ J ‖n71_tau t σ‖ σ) := by
  set H := n75_c2_BI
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
  refine ⟨min t₁ (1 / 5), lt_min ht₁ (by norm_num), CX + 7200 * e * Kb + e * |C2|, k + 1,
    fun t σ J ht ht0 hσ0 hσ1 hJ ↦ ?_⟩
  have htt1 : t ≤ t₁ := ht0.trans (min_le_left _ _)
  have ht5 : t ≤ 1 / 5 := ht0.trans (min_le_right _ _)
  obtain ⟨ε, hform, hε⟩ := hC2 t σ ht htt1 hσ0 hσ1
  set τ := n71_tau t σ with hτdef
  set γ := n71_gam σ with hγdef
  have hγ0 : 0 < γ := n71_e_gam_pos σ
  have hγR : γ < 0.385 := n71_e_gam_lt σ
  have hγ345 : γ ≤ 0.345 := n71_e_gam_le σ
  have hγR' : γ < 0.48 := by linarith
  have hγ02 : 0.02 ≤ γ := n71_e_gam_ge σ
  obtain ⟨hTlo, hThi⟩ := n71_e_norm_tau_bounds ht (by linarith) hσ1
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
  -- the decomposition
  have hlap : n71_e_lap n75_c2_b γ τ = ω ^ (1 / 2 : ℂ) * Bω.mainI τ' :=
    n71_e_lap_eq H hτ0 γ hγ0 hγR
  have hmain : Bω.mainI τ' = Bω.DJ τ' J + ∑ j ∈ Finset.range J,
      Bω.bj j * (τ' ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2)) := by
    rw [BD.DJ]; ring
  have hrot : ∀ j, Bω.bj j = ω ^ j * B0.bj j := fun j ↦
    H.n71_e_bj_rot γ γ hγ0 hγR hγ0 hγR hω j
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
  -- the pieces
  set M := n75_c2_MJ J T σ
  have hMω : Bω.MJ J κ = M := n75_c2_MJ_eq Bω rfl rfl hT0 J
  have hM0 : B0.MJ J κ = M := n75_c2_MJ_eq B0 rfl rfl hT0 J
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
  have hs' : (√Bω.s1)⁻¹ ≤ 8 := by
    change (√γ)⁻¹ ≤ 8
    rw [inv_le_comm₀ (Real.sqrt_pos.2 hγ0) (by norm_num), Real.le_sqrt (by norm_num) hγ0.le]
    linarith
  have hq1 : (√t)⁻¹ * κ ^ (-(1 / 2 : ℝ)) ≤ 3 := by
    have hk2 : κ ^ (-(1 / 2 : ℝ)) = √T := by
      rw [hκ, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), one_div,
        Real.inv_rpow hT0.le, inv_inv]
    rw [hk2, inv_mul_le_iff₀ hst]
    have h9 : √T ≤ √(9 * t) := Real.sqrt_le_sqrt hThi
    have h3 : √9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), h3] at h9
    linarith
  have hq2 : (√t)⁻¹ / κ ≤ 9 := by
    rw [hκ, div_div_eq_mul_div, div_one, inv_mul_le_iff₀ hst]
    have h1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h2 : t = √t * √t := (Real.mul_self_sqrt ht.le).symm
    nlinarith
  have hA := n71_e_assemble (X := X) (P := P) (D := Bω.DJ τ' J) (ε := ε) (k := k)
    (n71_e_norm_cpow_half hω) ht (by linarith) hK0 hCX he0.le hG
    (by positivity) hs' hMnn hJ1 hEk hκ0 hX hP hD hq1 hq2 hε
  exact (mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans_eq (by ring)

/-! ### (c) -/

/-- The `BD` of (c): `𝔟_i` with `σ₁ = 0.2`, `ρ = 0.48`. -/
def n75_c2_bdC : BD := n75_c2_bdR 0.2 (by norm_num) (by norm_num) 1 norm_one

/-- Theorem 235 (c) given the Laplace form `n75_c2_bdC.HForm t₀ 0.157` (Lemma P250 (b)). -/
theorem n75_c2_T235_c_of {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1 / 2)
    (hF : n75_c2_bdC.HForm t₀ 0.157) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
          cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
          (Real.exp (-(0.157 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n75_c2_bdC.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨C, hC⟩ := n75_c2_bdC.P247_b ht₀ ht₀1 (by norm_num) hF
  refine ⟨C, fun t σ J ht ht0 hσ0 hσ hJ ↦ ?_⟩
  have h := hC t σ J ht ht0 hσ0 hσ hJ
  have hm : min (0.157 : ℝ) n75_c2_bdC.s1 = 0.157 := by
    rw [show n75_c2_bdC.s1 = 0.2 from rfl]; norm_num
  rwa [hm] at h

/-! ### `𝔟_i` of Lemma P282 against the `𝔟_i` of v212/v218 -/

lemma n75_c2_lap_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 0.3855) (τ : ℂ) :
    n71_e_lap n75_c2_b γ τ = n71_e_lap (n71_e_bM n71_b_M) γ τ := by
  simp only [n71_e_lap]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hγ0] at hx
  have hω : ‖τ / (‖τ‖ : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  rw [n75_c2_b_eq_bM]
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
  nlinarith [hx.1, hx.2, norm_nonneg (τ / (‖τ‖ : ℂ))]

/-- Lemma P270 of v218 for the `𝔟_i` of Lemma P282 (from `N71.n71_gp_P270`). -/
theorem n75_c2_P270 : n71_e_P270 n75_c2_b := by
  obtain ⟨t₀, ht₀, C, k, h⟩ := n71_gp_P270
  refine ⟨t₀, ht₀, C, k, fun t σ ht h1 h2 h3 ↦ ?_⟩
  obtain ⟨ε, he, hε⟩ := h t σ ht h1 h2 h3
  refine ⟨ε, ?_, hε⟩
  rw [n75_c2_lap_eq (n71_e_gam_pos σ).le (by linarith [n71_e_gam_lt σ])]
  exact he

lemma n75_c2_mainI_eq (τ : ℂ) : n75_c2_bdC.mainI τ = n71_h_B.mainI τ := by
  change (∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n75_c2_b (1 * x)) =
    ∫ x in (0 : ℝ)..0.2, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n71_e_bM n71_b_M x
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hx
  simp only [one_mul]
  rw [n75_c2_b_eq_bM]
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]
  linarith [hx.2]

/-- The Laplace form of Lemma P250 (b) of v212 for the `𝔟_i` of Lemma P282 (`κ₀ = 0.158`). -/
lemma n75_c2_HForm : n75_c2_bdC.HForm (1 / 50) 0.158 := by
  obtain ⟨C, hC⟩ := n71_h_HForm
  refine ⟨C, fun t σ ht h1 h2 h3 ↦ ?_⟩
  obtain ⟨ε, he, hε⟩ := hC t σ ht h1 h2 h3
  exact ⟨ε, by rw [n75_c2_mainI_eq]; exact he, hε⟩

/-- The same with `κ₀ = 0.157` (the constant of the text). -/
lemma n75_c2_HForm157 : n75_c2_bdC.HForm (1 / 50) 0.157 := by
  obtain ⟨C, hC⟩ := n75_c2_HForm
  refine ⟨max C 0, fun t σ ht h1 h2 h3 ↦ ?_⟩
  obtain ⟨ε, he, hε⟩ := hC t σ ht h1 h2 h3
  refine ⟨ε, he, hε.trans ?_⟩
  have hx : 0 < 1 / (t * (1 + σ ^ 2)) := by positivity
  have he1 : Real.exp (-(0.158 * (1 / (t * (1 + σ ^ 2))))) ≤
      Real.exp (-(0.157 * (1 / (t * (1 + σ ^ 2))))) := Real.exp_le_exp.2 (by nlinarith)
  calc C / t * Real.exp (-(0.158 * (1 / (t * (1 + σ ^ 2)))))
      ≤ max C 0 / t * Real.exp (-(0.158 * (1 / (t * (1 + σ ^ 2))))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)
          (Real.exp_pos _).le
    _ ≤ max C 0 / t * Real.exp (-(0.157 * (1 / (t * (1 + σ ^ 2))))) :=
        mul_le_mul_of_nonneg_left he1 (div_nonneg (le_max_right _ _) ht.le)

/-! ### Theorem 235 -/

/-- **Theorem 235 (b)** of v222: for `0 < t ≤ t₀`, `0.4 ≤ σ ≤ 8`, `τ = t(1 + iσ)` and `J ≥ 1`:
`|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C·t^{−k}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J)`,
`𝔐_J = max{Γ(x + ½)(|τ|/R)^x : min(J, 0.9γ/|τ|) ≤ x ≤ J}`, `R = 0.48` (`n75_c2_MJ`).

Scope: `b_j = V190.bP j` (the `β_j` by Theorem 226 of v213), `𝔟_i` that of Lemma P282; Lemma
P270 of v218 for it is `N71.n71_gp_P270` transported by `n75_c2_b_eq_bM` (`n75_c2_P270`). The
power `t^{−k}` is the `t^{−C}` of the text; `𝔐_J` is a supremum over real `x` (as in
`N71.n71_MJ`). Not formalised: nothing.
[formalises: v222 Theorem 235 (b)] -/
theorem n75_c2_T235_b :
    ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n75_c2_MJ J ‖n71_tau t σ‖ σ) :=
  n75_c2_T235_b_of n75_c2_P270

/-- **Theorem 235 (c)** of v222: for `0 < t ≤ t₀`, `0 ≤ σ ≤ √15`, `τ = t(1 + iσ)`, `ϰ = Re(1/τ)`
and `J ≥ 1`: `|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤
C·t^{−2}·|e^{A₁/τ}|·(e^{−κ₀ϰ} + J·𝔐_J(ϰ))` with `κ₀ = 0.157` and `𝔐_J(ϰ)` the supremum of
`Γ(x + ½)(Rϰ)^{−x}` over `min(J, 0.18ϰ) ≤ x ≤ J`, `R = 0.48` (`n75_c2_bdC.MJ`).

Scope: `b_j = V190.bP j`, `𝔟_i` that of Lemma P282 (`n75_c2_bdC.b`, `σ₁ = 0.2`); the Laplace
form of Lemma P250 (b) of v212 is `N71.n71_h_HForm` transported by `n75_c2_b_eq_bM`, with
`t₀ = 1/50`. The power `t^{−2}` is the `t^{−C}` of the text. Not formalised: nothing.
[formalises: v222 Theorem 235 (c)] -/
theorem n75_c2_T235_c :
    ∃ t₀ > (0 : ℝ), ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
          cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
          (Real.exp (-(0.157 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n75_c2_bdC.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨C, hC⟩ := n75_c2_T235_c_of (t₀ := 1 / 50) (by norm_num) (by norm_num) n75_c2_HForm157
  exact ⟨1 / 50, by norm_num, C, hC⟩

/-- **Theorem 235** of v222, all parts: (a) `n75_c2_T235_a`, (b) `n75_c2_T235_b`,
(c) `n75_c2_T235_c`, with their scope notes (`R = 0.48`, `𝔟_i` of Lemma P282).
[formalises: v222 Theorem 235] -/
theorem n75_c2_T235 :
    (∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.48) ^ j) ∧
    (∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, ∀ J : ℕ, 0 < t → t ≤ t₀ → 0.4 ≤ σ → σ ≤ 8 →
      1 ≤ J →
      ‖V189.gc I (n71_tau t σ) - ((√(2 / √3) : ℝ) : ℂ) * cexp (A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖ ≤
        C / t ^ k * ‖cexp (A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n75_c2_MJ J ‖n71_tau t σ‖ σ)) ∧
    (∃ t₀ > (0 : ℝ), ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
          cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
          (Real.exp (-(0.157 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n75_c2_bdC.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re)) :=
  ⟨n75_c2_T235_a, n75_c2_T235_b, n75_c2_T235_c⟩

end MockTheta.N75
