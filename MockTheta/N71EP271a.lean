module

public import MockTheta.N71Defs
public import MockTheta.MinusP247
import Mathlib.Tactic

/-!
# v218, Lemma P271: the data of `𝔟_i` on `|ξ| < ρ′`, `ρ′ > 0.385`, and part (a)

* `n71_e_BI`: the function `𝔟_i` of Lemma P246 of v211, holomorphic on a disc `|ξ| < ρ′` with
  `ρ′ > R = 0.385` (Lemma P269 (a) of v218 with Lemma P248 (b) of v212), given as a function
  whose germ at `0` is that of the soft `𝔟_i = SaddleData.bd.b` of `MinusP247` (helper B);
* `n71_e_BI.bdR γ ω`: the `BD` of `ξ ↦ 𝔟_i(ωξ)` (`|ω| = 1`) with `σ₁ = γ` and `ρ = R`, whose Taylor
  coefficients are `ω^j·𝔟_{i,j}`;
* Lemma P271 (a): `|b_j| ≤ K·j!·R^{−j}`, from the identity of formal series of Lemma P247 (a)
  of v211 (`SaddleData.bd.coeff_eq`) and the Cauchy estimates on `|ξ| = R`;
* `γ(σ) ≤ 0.345` for all `σ` (the text: `γ ≤ 0.334` for `0.4 ≤ σ ≤ 8`), and `γ ≥ 0.02`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N71

open V211 (BD SaddleData A1)

/-- The data of `𝔟_i` on `|ξ| < ρ′` with `ρ′ > 0.385` (Lemma P269 (a) of v218): a holomorphic
function there whose germ at `0` is that of the soft `𝔟_i` of `MinusP247` (`SaddleData.bd.b`,
the function of Lemma P246 of v211 on a small disc). -/
structure n71_e_BI where
  b : ℂ → ℂ
  ρ' : ℝ
  hρ' : 0.385 < ρ'
  diff : DifferentiableOn ℂ b (ball 0 ρ')
  germ : ∃ D : SaddleData, b =ᶠ[𝓝 0] D.bd.b

namespace n71_e_BI

variable (H : n71_e_BI)

lemma n71_e_mapsTo {ω : ℂ} (hω : ‖ω‖ = 1) :
    MapsTo (fun x : ℂ ↦ ω * x) (ball (0 : ℂ) H.ρ') (ball 0 H.ρ') := fun x hx ↦ by
  simpa [mem_ball_zero_iff, norm_mul, hω] using hx

/-- The `BD` of `ξ ↦ 𝔟_i(ωξ)` with `σ₁ = s`, `ρ = 0.385`, `ρ′ = H.ρ′`. -/
def bdR (s : ℝ) (hs : 0 < s) (hsR : s < 0.385) (ω : ℂ) (hω : ‖ω‖ = 1) : BD where
  b x := H.b (ω * x)
  s1 := s
  ρ := 0.385
  ρ' := H.ρ'
  hs1 := hs
  hs1ρ := hsR
  hρ' := H.hρ'
  diff := H.diff.comp (differentiableOn_id.const_mul ω) (H.n71_e_mapsTo hω)

lemma n71_e_bdR_b (s : ℝ) (hs : 0 < s) (hsR : s < 0.385) {ω : ℂ} (hω : ‖ω‖ = 1) (x : ℂ) :
    (H.bdR s hs hsR ω hω).b x = H.b (ω * x) := rfl

lemma n71_e_bdR_ρ (s : ℝ) (hs : 0 < s) (hsR : s < 0.385) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (H.bdR s hs hsR ω hω).ρ = 0.385 := rfl

lemma n71_e_bdR_s1 (s : ℝ) (hs : 0 < s) (hsR : s < 0.385) {ω : ℂ} (hω : ‖ω‖ = 1) :
    (H.bdR s hs hsR ω hω).s1 = s := rfl

/-- `iteratedDeriv j (ξ ↦ 𝔟(ωξ)) 0 = ω^j·iteratedDeriv j 𝔟 0`. -/
lemma n71_e_iteratedDeriv_rot {ω : ℂ} (hω : ‖ω‖ = 1) (j : ℕ) :
    iteratedDeriv j (fun x ↦ H.b (ω * x)) 0 = ω ^ j * iteratedDeriv j H.b 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) H.ρ' := mem_ball_self (by linarith [H.hρ'])
  have hcd : ContDiffOn ℂ j H.b (ball 0 H.ρ') := H.diff.contDiffOn isOpen_ball
  have h := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hcd ω
    (H.n71_e_mapsTo hω)
  rw [mul_zero, smul_eq_mul] at h
  rw [← iteratedDerivWithin_of_isOpen isOpen_ball h0, h,
    iteratedDerivWithin_of_isOpen isOpen_ball h0]

/-- The Taylor coefficients of `ξ ↦ 𝔟(ωξ)` are `ω^j` times those of `𝔟`. -/
lemma n71_e_bj_rot (s s' : ℝ) (hs : 0 < s) (hsR : s < 0.385) (hs' : 0 < s')
    (hsR' : s' < 0.385) {ω : ℂ} (hω : ‖ω‖ = 1) (j : ℕ) :
    (H.bdR s hs hsR ω hω).bj j = ω ^ j * (H.bdR s' hs' hsR' 1 norm_one).bj j := by
  simp only [BD.bj, bdR, one_mul]
  rw [H.n71_e_iteratedDeriv_rot hω j]
  ring

/-- The Taylor coefficients of `𝔟` are those of the soft `𝔟_i` of `MinusP247`. -/
lemma n71_e_bj_germ (s : ℝ) (hs : 0 < s) (hsR : s < 0.385) {D : SaddleData}
    (hD : H.b =ᶠ[𝓝 0] D.bd.b) (j : ℕ) :
    (H.bdR s hs hsR 1 norm_one).bj j = D.bd.bj j := by
  simp only [BD.bj, bdR, one_mul]
  congr 1
  have h1 : H.b =ᶠ[𝓝[univ] (0 : ℂ)] D.bd.b := by rwa [nhdsWithin_univ]
  have h := h1.iteratedDerivWithin_eq hD.eq_of_nhds (n := j)
  simpa only [iteratedDerivWithin_univ] using h

end n71_e_BI

/-- The Cauchy estimates with a given bound: `|𝔟_j| ≤ K_b·ρ^{−j}` if `|𝔟| ≤ K_b` on `|ξ| ≤ ρ`. -/
lemma n71_e_bj_le (B : BD) {Kb : ℝ} (hK : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb) (j : ℕ) :
    ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j := by
  have hsub : closedBall (0 : ℂ) B.ρ ⊆ ball 0 B.ρ' := closedBall_subset_ball B.hρ'
  have hdc : DiffContOnCl ℂ B.b (ball 0 B.ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ B.ρ_pos.ne']; exact B.diff.mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j B.ρ_pos hdc
    (C := Kb) fun z hz ↦ hK z (sphere_subset_closedBall hz)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [BD.bj, norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  refine h.trans (le_of_eq ?_)
  rw [inv_pow]; field_simp

/-- The bound of Lemma P247 (a) of v211 from the identity of the coefficients. -/
lemma n71_e_bP_bound (B : BD) (hc : ∀ j : ℕ, ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = B.dK j) :
    ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j := by
  obtain ⟨Kb, hK0, -, hbj⟩ := B.bj_bound
  set q := √(2 / √3)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  have hρ := B.ρ_pos
  refine ⟨q⁻¹ * (c2 * Kb * √π * Real.exp (B.ρ / 8)), fun j ↦ ?_⟩
  have hd : ‖B.dK j‖ ≤ c2 * Kb * √π * Real.exp (B.ρ / 8) * (j.factorial * B.ρ⁻¹ ^ j) := by
    rw [BD.dK]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), ‖B.cB i * ((1 / 8 : ℂ) ^ (j - i) /
        (j - i).factorial)‖ ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
          ((B.ρ / 8) ^ (j - i) / (j - i).factorial) := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hn8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
      rw [hn8]
      have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hij
      have hρ' : B.ρ⁻¹ ^ i = B.ρ⁻¹ ^ j * B.ρ ^ (j - i) := by
        have hρ0 := hρ.ne'
        rw [inv_pow, inv_pow, ← Nat.add_sub_cancel' hij, pow_add, Nat.add_sub_cancel_left]
        field_simp
      calc ‖B.cB i‖ * ((1 / 8) ^ (j - i) / (j - i).factorial)
          ≤ c2 * Kb * √π * (i.factorial * B.ρ⁻¹ ^ i) *
              ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr; exact B.cB_bound hK0 hbj i
        _ ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ i) *
            ((1 / 8) ^ (j - i) / (j - i).factorial) := by gcongr
        _ = c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
            ((B.ρ / 8) ^ (j - i) / (j - i).factorial) := by
            rw [hρ']; simp only [div_pow, one_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range (j + 1), (B.ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ) ≤
        Real.exp (B.ρ / 8) := by
      rw [Finset.sum_range_reflect (fun m ↦ (B.ρ / 8) ^ m / (m.factorial : ℝ)) (j + 1)
        |>.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
          simp only [Nat.add_sub_cancel] ) |>.symm]
      exact Real.sum_le_exp_of_nonneg (by positivity) _
    have h0 : 0 ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) := by positivity
    calc c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
          ∑ i ∈ Finset.range (j + 1), (B.ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ)
        ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) * Real.exp (B.ρ / 8) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = _ := by ring
  have hn : ‖V190.bP j‖ = q⁻¹ * ‖B.dK j‖ := by
    rw [← hc j, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le,
      inv_mul_cancel_left₀ hq.ne']
  rw [hn]
  calc q⁻¹ * ‖B.dK j‖ ≤ q⁻¹ * (c2 * Kb * √π * Real.exp (B.ρ / 8) *
        (j.factorial * B.ρ⁻¹ ^ j)) := by gcongr
    _ = _ := by ring

namespace n71_e_BI

variable (H : n71_e_BI)

/-- The coefficients `b_j` of Lemma P192 (a) of v190 against the Taylor coefficients of `𝔟`
(Lemma P247 (a) of v211): `(2/√3)^{1/2}b_j = Σ_{i+m=j} c_i/(8^m m!)`. -/
lemma n71_e_coeff (s : ℝ) (hs : 0 < s) (hsR : s < 0.385) (j : ℕ) :
    ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = (H.bdR s hs hsR 1 norm_one).dK j := by
  obtain ⟨D, hD⟩ := H.germ
  obtain ⟨t₀, κ₀, ht₀, -, hκ₀, hF⟩ := D.hForm
  rw [D.bd.coeff_eq ht₀ hκ₀ hF j]
  simp only [BD.dK, BD.cB, H.n71_e_bj_germ s hs hsR hD]

end n71_e_BI

/-- **Lemma P271 (a)** of v218: `|b_j| ≤ K·j!·R^{−j}` with `R = 0.385`.

Scope: `b_j = V190.bP j` are the coefficients of Lemma P192 (a) of v190, which are the `β_j` of
the note by Theorem 226 of v213 (`Theorem226.lean`). The hypothesis `H : n71_e_BI` stands for
Lemma P269 (a) of v218 (`𝔟_i` holomorphic on `|ξ| < ρ′` with `ρ′ > 0.385`). The identity of
formal series is Lemma P247 (a) of v211 as formalised (`SaddleData.bd.coeff_eq`).
[formalises: v218 Lemma P271 (a, given Lemma P269)] -/
theorem n71_e_P271_a (H : n71_e_BI) :
    ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j := by
  obtain ⟨K, hK⟩ := n71_e_bP_bound (H.bdR 0.1 (by norm_num) (by norm_num) 1 norm_one)
    (H.n71_e_coeff 0.1 (by norm_num) (by norm_num))
  refine ⟨K, fun j ↦ ?_⟩
  have := hK j
  rwa [n71_e_BI.n71_e_bdR_ρ, ← one_div] at this

/-! ### `0.02 ≤ γ(σ) ≤ 0.345` -/

lemma n71_e_gam_ge (σ : ℝ) : 0.02 ≤ n71_gam σ := by
  unfold n71_gam; linarith [le_max_left 0 (V210.Vcl * σ / (2 * √(1 + σ ^ 2)) -
    V210.Vcl * √(1 + σ ^ 2) / 16)]

lemma n71_e_gam_pos (σ : ℝ) : 0 < n71_gam σ := by linarith [n71_e_gam_ge σ]

/-- `σ/(2m) − m/16 ≤ 0.32` with `m = (1 + σ²)^{1/2}`. -/
lemma n71_e_h_le (σ : ℝ) : σ / (2 * √(1 + σ ^ 2)) - √(1 + σ ^ 2) / 16 ≤ 0.32 := by
  set m := √(1 + σ ^ 2)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm2 : m ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have h5 : (1 + 2 * σ) ^ 2 ≤ 5 * m ^ 2 := by rw [hm2]; nlinarith [sq_nonneg (σ - 2)]
  have hs5 : √5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlin : 1 + 2 * σ ≤ 2.2361 * m := by
    have h1 : 1 + 2 * σ ≤ √5 * m := by
      have := Real.sqrt_le_sqrt h5
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num), Real.sqrt_sq hm0.le] at this
      |> fun h ↦ (le_abs_self _).trans h
    nlinarith
  rw [div_sub_div _ _ (by positivity) (by norm_num), div_le_iff₀ (by positivity)]
  nlinarith

lemma n71_e_gam_le (σ : ℝ) : n71_gam σ ≤ 0.345 := by
  unfold n71_gam
  have hV := V210.Vcl_le'
  have hV0 : 0 ≤ V210.Vcl := by linarith [V210.Vcl_ge]
  have h := mul_le_mul_of_nonneg_left (n71_e_h_le σ) hV0
  have e : V210.Vcl * σ / (2 * √(1 + σ ^ 2)) - V210.Vcl * √(1 + σ ^ 2) / 16 =
      V210.Vcl * (σ / (2 * √(1 + σ ^ 2)) - √(1 + σ ^ 2) / 16) := by ring
  have : max 0 (V210.Vcl * σ / (2 * √(1 + σ ^ 2)) - V210.Vcl * √(1 + σ ^ 2) / 16) ≤ 0.325 :=
    max_le (by norm_num) (by rw [e]; nlinarith)
  linarith

lemma n71_e_gam_lt (σ : ℝ) : n71_gam σ < 0.385 := by linarith [n71_e_gam_le σ]

end MockTheta.N71
