module

public import MockTheta.N75B3Sec6
public import MockTheta.N75GHank
import Mathlib.Tactic

/-!
# v221 Theorem 234 for every `J`: the sector at `ζ = e^{iπ/3}`

On the circle `t = t₆ = √V/(6√n)` the integral over the sector `|σ| ≤ λ = √15`, `τ = t(1 + iσ)`,
of `−2P(ζe^{−τ})e^{nτ}` is `√π·(−i/√3)·Σ_{j<J}[d⁻_j𝔅_j(B, n) + d⁺_j𝔅_j(−B, n)] + O(t^{J+1}e^{x})`,
`B = −iV/18`, `x = √(Vn)/3` (`n75_t_sec6`): Corollary 87 (b) of v221 for `J` (`n75_b1_C87b`,
given (L1)), the Laplace bound for the terms with `ε`, and for each `j` the two halves of the
Hankel contour (`N75.n75_g_one`, `N75.n75_g_one_minus` with `α = V/18`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44 MockTheta.N48
  MockTheta.N69

/-- `−B = iV/18`. -/
def n75_t_Bp : ℂ := I * ((Vcl / 18 : ℝ) : ℂ)

lemma n75_t_B6_eq : n75_b3_B6 = -(I * ((Vcl / 18 : ℝ) : ℂ)) := by
  rw [n75_b3_B6]; push_cast; ring

/-- `d⁻_j` (Theorem 229 of v216, `σ ≤ 0`). -/
def n75_t_dm (j : ℕ) : ℂ := n44_d6m n48_ccm263 n48_bm263 j

/-- `d⁺_j` (Theorem 229 of v216, `σ ≥ 0`). -/
def n75_t_dp (j : ℕ) : ℂ := n44_d6p n48_ccp263 n48_bp263 j

/-- `(π/τ)^{1/2}·τ^j·e^{A/τ}·e^{nτ} = √π·τ^{j−1/2}e^{A/τ+nτ}` for `Re τ > 0`. -/
lemma n75_t_cpow_eq {t σ : ℝ} (ht : 0 < t) (A : ℂ) (n : ℝ) (j : ℕ) :
    (π / n44_tau t σ) ^ (1 / 2 : ℂ) * n44_tau t σ ^ j * (cexp (A / n44_tau t σ) *
      cexp (n * n44_tau t σ)) = ((√π : ℝ) : ℂ) * n60d_g A n j (n44_tau t σ) := by
  set τ := n44_tau t σ
  have hτ : τ ≠ 0 := n75_b3_tau_ne ht
  have hre : 0 < τ.re := by simp only [τ, n44_tau_re]; exact ht
  have harg : |arg τ| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hπ := Real.pi_pos
  have hargπ : arg τ ≠ π := by
    intro h; rw [h, abs_of_pos hπ] at harg; linarith
  have hinv : arg τ⁻¹ = -arg τ := by rw [arg_inv, if_neg hargπ]
  have hpi : arg (π : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hπ.le
  have hm : (π : ℂ) / τ = (π : ℂ) * τ⁻¹ := div_eq_mul_inv _ _
  have hmem : arg (π : ℂ) + arg τ⁻¹ ∈ Set.Ioc (-π) π := by
    rw [hpi, hinv, zero_add]; constructor <;> linarith [abs_lt.1 harg]
  rw [hm, Complex.mul_cpow hmem, Complex.inv_cpow _ _ hargπ, n60d_g]
  have hsq : (π : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hπ.le]; push_cast; ring_nf
  have hj : τ ^ ((j : ℂ) - 1 / 2) = τ ^ j * (τ ^ (1 / 2 : ℂ))⁻¹ := by
    rw [Complex.cpow_sub _ _ hτ, Complex.cpow_natCast, div_eq_mul_inv]
  rw [hsq, hj, Complex.exp_add]
  ring

lemma n75_t_norm_K : ‖((√π : ℝ) : ℂ) * (-I / √3)‖ ≤ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : √π ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩
  have h2 := n75_b3_norm_i3
  calc √π * ‖(-I / √3 : ℂ)‖ ≤ 2 * 1 := by gcongr
    _ = 2 := by ring

/-- **Absorption** at the scale `t^{J+1}e^{x}`: for `e < V/18`,
`t₆^{−k}e^{e/t₆} ≤ A·t₆^{J+1}e^{x}`. -/
lemma n75_t_absorb (k J : ℕ) {e : ℝ} (he : e < Vcl / 18) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n →
    (1 / n75_b2_t6 n) ^ k * Real.exp (e / n75_b2_t6 n) ≤
      A * (n75_b2_t6 n ^ (J + 1) * Real.exp (n75_b2_x6 n)) := by
  obtain ⟨A, hA⟩ := n75_b3_absorb6 (k + (J + 1)) he
  have hA0 : 0 ≤ A := by
    have h := hA 1 le_rfl
    have h0 : 0 < (1 / n75_b2_t6 1) ^ (k + (J + 1)) * Real.exp (e / n75_b2_t6 1) := by
      have := n75_b3_t6_pos (n := 1) le_rfl; positivity
    have h1 : 0 < ((1 : ℕ) : ℝ)⁻¹ * Real.exp (n75_b2_x6 1) := by positivity
    by_contra hneg; push Not at hneg
    nlinarith
  refine ⟨A, hA0, fun n hn ↦ ?_⟩
  have ht := n75_b3_t6_pos hn
  set t := n75_b2_t6 n
  have h := hA n hn
  have hn1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have h2 : (1 / t) ^ (k + (J + 1)) * Real.exp (e / t) ≤ A * Real.exp (n75_b2_x6 n) :=
    h.trans (mul_le_mul_of_nonneg_left (by
      calc (n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n) ≤ 1 * Real.exp (n75_b2_x6 n) := by gcongr
        _ = _ := one_mul _) hA0)
  have hone : t ^ (J + 1) * (1 / t) ^ (J + 1) = 1 := by
    rw [← mul_pow, mul_one_div_cancel ht.ne', one_pow]
  have e1 : (1 / t) ^ k * Real.exp (e / t) =
      t ^ (J + 1) * ((1 / t) ^ (k + (J + 1)) * Real.exp (e / t)) := by
    rw [pow_add]; linear_combination (-(1 / t) ^ k * Real.exp (e / t)) * hone
  rw [e1]
  calc t ^ (J + 1) * ((1 / t) ^ (k + (J + 1)) * Real.exp (e / t))
      ≤ t ^ (J + 1) * (A * Real.exp (n75_b2_x6 n)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 3200000 in
/-- **The sector at `ζ = e^{iπ/3}`** for every `J ≥ 1`, given (L1): on `t = t₆`,
`(t/2π)∫_{−λ}^{λ} −2P(ζe^{−τ})e^{nτ}dσ =
√π·(−i/√3)·Σ_{j<J}[d⁻_j𝔅_j(B, n) + d⁺_j𝔅_j(−B, n)] + O(t^{J+1}e^{x})`. -/
theorem n75_t_sec6 (hL1 : n75_b1_L1) (J : ℕ) (hJ : 1 ≤ J) : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Continuous (fun σ : ℝ ↦ n75_b1_P (n44_z6 * cexp (-n44_tau (n75_b2_t6 n) σ))) →
    ‖((n75_b2_t6 n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√15)..√15,
        -2 * n75_b1_P (n44_z6 * cexp (-n44_tau (n75_b2_t6 n) σ)) *
          cexp (n * n44_tau (n75_b2_t6 n) σ)) -
      ((√π : ℝ) : ℂ) * (-I / √3) * ∑ j ∈ range J,
        (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j)‖ ≤
      C * (n75_b2_t6 n ^ (J + 1) * Real.exp (n75_b2_x6 n)) := by
  obtain ⟨t₀, C₁, ht₀, hC⟩ := n75_b1_C87b hL1 J hJ
  set c1 := |C₁| with hc1
  have hc10 : 0 ≤ c1 := abs_nonneg _
  set k₂ := ⌈|C₁|⌉₊
  have hV := n71_f_Vpos
  have hVg := n71_f_V_ge
  have hVl := Vcl_le'
  obtain ⟨hl1, hl2⟩ := n75_b3_sqrt15
  have hl0 : 0 < √15 := by linarith
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  obtain ⟨A2, hA20, hA2⟩ := n75_t_absorb k₂ J (e := Vcl / 36 + Vcl / 72) (by linarith)
  have he3 : Vcl / 36 + Vcl / 18 / √15 < Vcl / 18 := by
    have : Vcl / 18 / √15 < Vcl / 36 := by
      rw [div_lt_iff₀ hl0]; nlinarith
    linarith
  obtain ⟨A3, hA30, hA3⟩ := n75_t_absorb 1 J he3
  -- `n − j/(4t) ≥ 1` for `j < J` once `t` is small
  set t₁ : ℝ := Vcl / (36 * ((J : ℝ) / 4 + 1)) with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  obtain ⟨N, hN⟩ := n75_b3_t6_small (ε := min (min t₀ (1 / 16)) t₁) (by positivity)
  set Km := ∑ j ∈ range J, ‖n75_t_dm j‖
  set Kp := ∑ j ∈ range J, ‖n75_t_dp j‖
  have hKm : 0 ≤ Km := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hKp : 0 ≤ Kp := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨720 * c1 * 4 ^ J * Vcl + 8 * c1 * A2 + 2 * (Km + Kp) * 2 * A3, N, fun n hn hcont ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN n hn
  have ht := n75_b3_t6_pos hn1
  have hnt := n75_b1_nt6 hn1
  set t := n75_b2_t6 n with htdef
  have ht0 : t ≤ t₀ := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht16 : t ≤ 1 / 16 := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htt₁ : t ≤ t₁ := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hsqt : √t * √t = t := Real.mul_self_sqrt ht.le
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set a := Vcl / (18 * t) with ha
  have ha0 : 0 < a := by positivity
  set X := t ^ (J + 1) * Real.exp (n75_b2_x6 n) with hX
  have hX0 : 0 ≤ X := by positivity
  have hl4 : ∀ j ∈ range J, 1 ≤ (n : ℝ) - j / (4 * t) := by
    intro j hj
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.1 hj).le
    have h1 : (n : ℝ) = Vcl / (36 * t) / t := by
      rw [← hnt]; field_simp
    have h2 : (J : ℝ) / 4 + 1 ≤ Vcl / (36 * t) := by
      rw [le_div_iff₀ (by positivity)]
      have := htt₁
      rw [ht₁, le_div_iff₀ (by positivity)] at this
      linarith
    have h3 : (j : ℝ) / (4 * t) ≤ (J : ℝ) / 4 / t := by
      rw [div_div, mul_comm 4 t]
      exact div_le_div_of_nonneg_right hjJ (by positivity)
    have h4 : 1 / t ≤ (Vcl / (36 * t) - (J : ℝ) / 4) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    have h5 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    rw [h1]
    have e : Vcl / (36 * t) / t - (J : ℝ) / 4 / t = (Vcl / (36 * t) - (J : ℝ) / 4) / t := by
      ring
    linarith
  set Q : ℝ → ℂ := fun σ ↦ -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) *
    cexp (n * n44_tau t σ) with hQ
  set K : ℂ := ((√π : ℝ) : ℂ) * (-I / √3) with hK
  set Gm : ℕ → ℝ → ℂ := fun j σ ↦ n60d_g n75_b3_B6 n j (n44_tau t σ) with hGm
  set Gp : ℕ → ℝ → ℂ := fun j σ ↦ n60d_g n75_t_Bp n j (n44_tau t σ) with hGp
  set Sm : ℝ → ℂ := fun σ ↦ ∑ j ∈ range J, K * n75_t_dm j * Gm j σ with hSm
  set Sp : ℝ → ℂ := fun σ ↦ ∑ j ∈ range J, K * n75_t_dp j * Gp j σ with hSp
  set Y := Real.exp (Vcl / (72 * t))
  set bnd : ℝ → ℝ := fun σ ↦ Real.exp (n * t) * (2 / √t * Real.exp (a * |σ| / (1 + σ ^ 2)) *
    (c1 * (4 * t) ^ J) + c1 * t ^ (-C₁) * Y) with hbnd
  have hent : Continuous fun σ : ℝ ↦ cexp (n * n44_tau t σ) := by
    simp only [n44_tau]; fun_prop
  have hQc : Continuous Q := (continuous_const.mul hcont).mul hent
  have hGc : ∀ (A : ℂ) (j : ℕ), Continuous fun σ ↦ n60d_g A n j (n44_tau t σ) := by
    intro A j
    have h := (n60d_continuous_g_vert A n j ht).comp
      (by fun_prop : Continuous fun σ : ℝ ↦ t * σ)
    refine h.congr fun σ ↦ ?_
    simp only [Function.comp, n44_tau]; congr 1; push_cast; ring
  have hSmc : Continuous Sm := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (hGc _ j)
  have hSpc : Continuous Sp := continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (hGc _ j)
  have hbc : Continuous bnd := by
    have : Continuous fun σ : ℝ ↦ Real.exp (a * |σ| / (1 + σ ^ 2)) := Real.continuous_exp.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun σ ↦ by positivity)
    simp only [bnd]; fun_prop
  have hEle : ∀ E : ℂ, ‖E‖ ≤ C₁ * t ^ (-C₁) * Real.exp (Vcl / (72 * t)) →
      ‖E‖ ≤ c1 * t ^ (-C₁) * Y := fun E h ↦ h.trans (by
    gcongr; exact le_abs_self _)
  have hεle : ∀ σ : ℝ, |σ| ≤ √15 → ∀ ε : ℂ, ‖ε‖ ≤ C₁ * ‖n44_tau t σ‖ ^ J →
      ‖ε‖ ≤ c1 * (4 * t) ^ J := fun σ hσ ε h ↦ h.trans (by
    calc C₁ * ‖n44_tau t σ‖ ^ J ≤ c1 * ‖n44_tau t σ‖ ^ J := by gcongr; exact le_abs_self _
      _ ≤ c1 * (4 * t) ^ J := by gcongr; exact n75_b3_tau_le ht hσ)
  -- the sums of main terms
  have hsumeq : ∀ (σ : ℝ) (A : ℂ) (d : ℕ → ℂ),
      ∑ j ∈ range J, K * d j * n60d_g A n j (n44_tau t σ) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) *
          (cexp (A / n44_tau t σ) * ∑ j ∈ range J, d j * n44_tau t σ ^ j) *
          cexp (n * n44_tau t σ) := by
    intro σ A d
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := n75_t_cpow_eq (σ := σ) ht A n j
    simp only [Complex.ofReal_natCast] at h
    simp only [K]
    rw [show ((√π : ℝ) : ℂ) * (-I / √3) * d j * n60d_g A n j (n44_tau t σ) =
      (-I / √3) * d j * (((√π : ℝ) : ℂ) * n60d_g A n j (n44_tau t σ)) by ring, ← h]
    ring
  -- the pointwise bounds
  have hpos : ∀ σ ∈ Icc 0 √15, ‖Q σ - Sp σ‖ ≤ bnd σ := by
    intro σ hσ
    obtain ⟨ε, E, he, hε, hE⟩ := (hC t σ ht ht0).1 hσ.1 hσ.2
    have hσa : |σ| ≤ √15 := by rw [abs_of_nonneg hσ.1]; exact hσ.2
    have hS := hsumeq σ n75_t_Bp n75_t_dp
    have hA : n75_t_Bp / n44_tau t σ = I * Vcl / (18 * n44_tau t σ) := by
      rw [n75_t_Bp]; push_cast; ring
    rw [hA] at hS
    have hq : Q σ - Sp σ = ((π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) *
        (cexp (I * Vcl / (18 * n44_tau t σ)) * ε) + E) * cexp (n * n44_tau t σ) := by
      simp only [Q, Sp, Gp]; rw [hS, he]
      simp only [n75_t_dp]; ring
    rw [hq]
    refine (norm_mul_le _ _).trans ?_
    rw [n75_b3_norm_entN]
    simp only [bnd]
    rw [mul_comm (Real.exp _)]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ (hEle E hE))
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_mul, n75_b3_norm_ep ht hσ.1]
    calc ‖(π / n44_tau t σ) ^ (1 / 2 : ℂ)‖ * ‖(-I / √3 : ℂ)‖ *
          (Real.exp (a * |σ| / (1 + σ ^ 2)) * ‖ε‖)
        ≤ 2 / √t * 1 * (Real.exp (a * |σ| / (1 + σ ^ 2)) * (c1 * (4 * t) ^ J)) := by
          gcongr
          · exact n75_b3_norm_R ht
          · exact n75_b3_norm_i3
          · exact hεle σ hσa ε hε
      _ = _ := by ring
  have hneg : ∀ σ ∈ Icc (-√15) 0, ‖Q σ - Sm σ‖ ≤ bnd σ := by
    intro σ hσ
    obtain ⟨ε, E, he, hε, hE⟩ := (hC t σ ht ht0).2 hσ.1 hσ.2
    have hσa : |σ| ≤ √15 := by rw [abs_of_nonpos hσ.2]; linarith [hσ.1]
    have hS := hsumeq σ n75_b3_B6 n75_t_dm
    have hA : n75_b3_B6 / n44_tau t σ = -(I * Vcl) / (18 * n44_tau t σ) := by
      rw [n75_b3_B6, div_div]
    rw [hA] at hS
    have hq : Q σ - Sm σ = ((π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) *
        (cexp (-(I * Vcl) / (18 * n44_tau t σ)) * ε) + E) * cexp (n * n44_tau t σ) := by
      simp only [Q, Sm, Gm]; rw [hS, he]
      simp only [n75_t_dm]; ring
    rw [hq]
    refine (norm_mul_le _ _).trans ?_
    rw [n75_b3_norm_entN]
    simp only [bnd]
    rw [mul_comm (Real.exp _)]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ (hEle E hE))
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_mul, n75_b3_norm_em ht hσ.2]
    calc ‖(π / n44_tau t σ) ^ (1 / 2 : ℂ)‖ * ‖(-I / √3 : ℂ)‖ *
          (Real.exp (a * |σ| / (1 + σ ^ 2)) * ‖ε‖)
        ≤ 2 / √t * 1 * (Real.exp (a * |σ| / (1 + σ ^ 2)) * (c1 * (4 * t) ^ J)) := by
          gcongr
          · exact n75_b3_norm_R ht
          · exact n75_b3_norm_i3
          · exact hεle σ hσa ε hε
      _ = _ := by ring
  -- the integrals
  have hQi := fun a b ↦ hQc.intervalIntegrable (μ := volume) a b
  have hbi := fun a b ↦ hbc.intervalIntegrable (μ := volume) a b
  have hGi : ∀ (A : ℂ) (j : ℕ) (a b : ℝ),
      IntervalIntegrable (fun σ ↦ n60d_g A n j (n44_tau t σ)) volume a b :=
    fun A j a b ↦ (hGc A j).intervalIntegrable a b
  set I1 := ∫ σ in (-√15)..0, (Q σ - Sm σ)
  set I2 := ∫ σ in (0 : ℝ)..√15, (Q σ - Sp σ)
  set IGm : ℕ → ℂ := fun j ↦ ∫ σ in (-√15)..0, Gm j σ
  set IGp : ℕ → ℂ := fun j ↦ ∫ σ in (0 : ℝ)..√15, Gp j σ
  have hSmi : ∫ σ in (-√15)..0, Sm σ = ∑ j ∈ range J, K * n75_t_dm j * IGm j := by
    simp only [Sm, IGm]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hGi _ j _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hSpi : ∫ σ in (0 : ℝ)..√15, Sp σ = ∑ j ∈ range J, K * n75_t_dp j * IGp j := by
    simp only [Sp, IGp]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hGi _ j _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hsplit : ∫ σ in (-√15)..√15, Q σ = I1 + (∑ j ∈ range J, K * n75_t_dm j * IGm j) + I2 +
      ∑ j ∈ range J, K * n75_t_dp j * IGp j := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hQi _ 0) (hQi 0 _), ← hSmi, ← hSpi]
    simp only [I1, I2]
    rw [intervalIntegral.integral_sub (hQi _ _) (hSmc.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hQi _ _) (hSpc.intervalIntegrable _ _)]
    ring
  have hI1 : ‖I1‖ ≤ ∫ σ in (-√15)..0, bnd σ :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun σ hσ ↦ hneg σ ⟨hσ.1.le, hσ.2⟩) (hbi _ _)
  have hI2 : ‖I2‖ ≤ ∫ σ in (0 : ℝ)..√15, bnd σ :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun σ hσ ↦ hpos σ ⟨hσ.1.le, hσ.2⟩) (hbi _ _)
  have hlap := n75_b3_laplace ha0
  have hlap2 : 2 * √(π / (a / 32)) ≤ 90 * √t := by
    have e : π / (a / 32) = (576 * π / Vcl) * t := by simp only [a]; field_simp; ring
    rw [e, Real.sqrt_mul (by positivity)]
    have : √(576 * π / Vcl) ≤ 45 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hV]; nlinarith
    nlinarith
  have hexp_int : Continuous fun σ : ℝ ↦ Real.exp (a * |σ| / (1 + σ ^ 2)) :=
    Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop) fun σ ↦ by positivity)
  set c₁' := Real.exp (n * t) * (2 / √t * (c1 * (4 * t) ^ J))
  set c₂' := Real.exp (n * t) * (c1 * t ^ (-C₁) * Y)
  have hbeq : bnd = fun σ ↦ c₁' * Real.exp (a * |σ| / (1 + σ ^ 2)) + c₂' := by
    funext σ; simp only [bnd, c₁', c₂']; ring
  have hbint : ∫ σ in (-√15)..√15, bnd σ =
      c₁' * (∫ σ in (-√15)..√15, Real.exp (a * |σ| / (1 + σ ^ 2))) + c₂' * (2 * √15) := by
    rw [hbeq, intervalIntegral.integral_add ((hexp_int.intervalIntegrable _ _).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  -- the Hankel parts
  set c : ℂ := ((t / (2 * π) : ℝ) : ℂ)
  have hc : ‖c‖ = t / (2 * π) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set Hb : ℝ := (2 * π)⁻¹ * (2 * Real.exp 1 + 1) *
    (1 * Real.exp (n * t + Vcl / 18 / (√15 * t)) / √t) with hHb
  have hHm : ∀ j ∈ range J, ‖c * IGm j - n60d_B n75_b3_B6 n j‖ ≤ Hb := by
    intro j hj
    have h := n75_g_one_minus (α := Vcl / 18) (n := n) (by positivity) ht ht1 (hl4 j hj)
    rw [← n75_t_B6_eq] at h
    refine h.trans ?_
    simp only [Hb]
    gcongr
    exact pow_le_one₀ (by positivity) (by linarith)
  have hHp : ∀ j ∈ range J, ‖c * IGp j - n60d_B n75_t_Bp n j‖ ≤ Hb := by
    intro j hj
    have h := n75_g_one (α := Vcl / 18) (n := n) (by positivity) ht ht1 (hl4 j hj)
    rw [← n75_t_Bp] at h
    refine h.trans ?_
    simp only [Hb]
    gcongr
    exact pow_le_one₀ (by positivity) (by linarith)
  have hKn : ‖K‖ ≤ 2 := n75_t_norm_K
  have hid : c * (I1 + (∑ j ∈ range J, K * n75_t_dm j * IGm j) + I2 +
      ∑ j ∈ range J, K * n75_t_dp j * IGp j) -
      K * ∑ j ∈ range J, (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j) =
      c * (I1 + I2) + (∑ j ∈ range J, K * n75_t_dm j * (c * IGm j - n60d_B n75_b3_B6 n j)) +
        ∑ j ∈ range J, K * n75_t_dp j * (c * IGp j - n60d_B n75_t_Bp n j) := by
    have e1 : ∑ j ∈ range J, K * n75_t_dm j * (c * IGm j - n60d_B n75_b3_B6 n j) =
        c * (∑ j ∈ range J, K * n75_t_dm j * IGm j) -
          ∑ j ∈ range J, K * (n75_t_dm j * n60d_B n75_b3_B6 n j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have e2 : ∑ j ∈ range J, K * n75_t_dp j * (c * IGp j - n60d_B n75_t_Bp n j) =
        c * (∑ j ∈ range J, K * n75_t_dp j * IGp j) -
          ∑ j ∈ range J, K * (n75_t_dp j * n60d_B n75_t_Bp n j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have e3 : K * ∑ j ∈ range J, (n75_t_dm j * n60d_B n75_b3_B6 n j +
        n75_t_dp j * n60d_B n75_t_Bp n j) =
        ∑ j ∈ range J, K * (n75_t_dm j * n60d_B n75_b3_B6 n j) +
          ∑ j ∈ range J, K * (n75_t_dp j * n60d_B n75_t_Bp n j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e1, e2, e3]; ring
  rw [hsplit, hid]
  have hsum : ‖I1‖ + ‖I2‖ ≤ c₁' * (90 * √t * Real.exp (a / 2)) + c₂' * (2 * √15) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hbi (-√15) 0) (hbi 0 √15)
    have hc1' : 0 ≤ c₁' := by positivity
    have := hlap.trans (by gcongr : 2 * √(π / (a / 32)) * Real.exp (a / 2) ≤
      90 * √t * Real.exp (a / 2))
    nlinarith
  -- the error terms
  have hx : (n : ℝ) * t + a / 2 = n75_b2_x6 n := by
    rw [hnt, n75_b3_x6 hn1, ← htdef]; simp only [a]; field_simp; ring
  have hT1 : t / (2 * π) * (c₁' * (90 * √t * Real.exp (a / 2))) ≤ 720 * c1 * 4 ^ J * Vcl * X := by
    have h : 2 / √t * (c1 * (4 * t) ^ J) * (90 * √t) = 180 * c1 * 4 ^ J * t ^ J := by
      rw [mul_pow]; field_simp; ring
    have e : t / (2 * π) * (c₁' * (90 * √t * Real.exp (a / 2))) =
        90 / π * c1 * 4 ^ J * (t ^ (J + 1) * Real.exp ((n : ℝ) * t + a / 2)) := by
      simp only [c₁']
      rw [Real.exp_add]
      calc t / (2 * π) * (Real.exp (n * t) * (2 / √t * (c1 * (4 * t) ^ J)) *
            (90 * √t * Real.exp (a / 2)))
          = t / (2 * π) * Real.exp (n * t) * Real.exp (a / 2) *
              (2 / √t * (c1 * (4 * t) ^ J) * (90 * √t)) := by ring
        _ = _ := by rw [h, pow_succ]; field_simp; ring
    rw [e, hx]
    have h90 : 90 / π ≤ 720 * Vcl := by
      rw [div_le_iff₀ Real.pi_pos]; nlinarith
    have h0 : 0 ≤ c1 * 4 ^ J * X := by positivity
    calc 90 / π * c1 * 4 ^ J * (t ^ (J + 1) * Real.exp (n75_b2_x6 n))
        = 90 / π * (c1 * 4 ^ J * X) := by rw [hX]; ring
      _ ≤ 720 * Vcl * (c1 * 4 ^ J * X) := mul_le_mul_of_nonneg_right h90 h0
      _ = _ := by ring
  have hT2 : t / (2 * π) * (c₂' * (2 * √15)) ≤ 8 * c1 * A2 * X := by
    have hk := n75_b3_rpowle (C := C₁) ht ht1
    have he : Real.exp (n * t) * Y = Real.exp ((Vcl / 36 + Vcl / 72) / t) := by
      simp only [Y]; rw [← Real.exp_add, hnt]; congr 1; field_simp
    have hA := hA2 n hn1
    have htp : t / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc t / (2 * π) * (c₂' * (2 * √15))
        = t / (2 * π) * (2 * √15) * c1 * t ^ (-C₁) * (Real.exp (n * t) * Y) := by
          simp only [c₂']; ring
      _ ≤ 1 * 8 * c1 * (1 / t) ^ k₂ * (Real.exp (n * t) * Y) := by
          have h8 : t / (2 * π) * (2 * √15) ≤ 1 * 8 :=
            mul_le_mul htp (by linarith) (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h8 hc10) hk
            (Real.rpow_nonneg ht.le _) (by positivity)) (by positivity)
      _ = 8 * c1 * ((1 / t) ^ k₂ * Real.exp ((Vcl / 36 + Vcl / 72) / t)) := by rw [he]; ring
      _ ≤ 8 * c1 * (A2 * X) := by gcongr
      _ = _ := by ring
  have hT3 : Hb ≤ 2 * (A3 * X) := by
    have hA := hA3 n hn1
    have he : (n : ℝ) * t + Vcl / 18 / (√15 * t) = (Vcl / 36 + Vcl / 18 / √15) / t := by
      rw [hnt]; field_simp
    have hs1 : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
    have hst : t ≤ √t := calc t = √t * √t := hsqt.symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left hs1 hsq.le
      _ = √t := mul_one _
    have h2 : (2 * π)⁻¹ * (2 * Real.exp 1 + 1) ≤ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      have := Real.exp_one_lt_d9; linarith
    have h3 : 1 / √t ≤ 1 / t := one_div_le_one_div_of_le ht hst
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
    simp only [Hb]
    rw [he, pow_one]
    calc (2 * π)⁻¹ * (2 * Real.exp 1 + 1) *
          (1 * Real.exp ((Vcl / 36 + Vcl / 18 / √15) / t) / √t)
        = (2 * π)⁻¹ * (2 * Real.exp 1 + 1) * (1 / √t) *
            Real.exp ((Vcl / 36 + Vcl / 18 / √15) / t) := by ring
      _ ≤ 2 * (1 / t) * Real.exp ((Vcl / 36 + Vcl / 18 / √15) / t) := by gcongr
      _ = _ := by ring
  have hsumH : ∀ (d : ℕ → ℂ) (D : ℕ → ℂ), (∀ j ∈ range J, ‖D j‖ ≤ Hb) →
      ‖∑ j ∈ range J, K * d j * D j‖ ≤ 2 * (∑ j ∈ range J, ‖d j‖) * Hb := by
    intro d D hD
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [norm_mul, norm_mul]
    have := hD j hj
    have hHb0 : 0 ≤ Hb := (norm_nonneg _).trans this
    gcongr
  have hHb0 : 0 ≤ Hb := by simp only [Hb]; positivity
  -- assembling
  calc ‖c * (I1 + I2) + (∑ j ∈ range J, K * n75_t_dm j * (c * IGm j - n60d_B n75_b3_B6 n j)) +
        ∑ j ∈ range J, K * n75_t_dp j * (c * IGp j - n60d_B n75_t_Bp n j)‖
      ≤ ‖c‖ * (‖I1‖ + ‖I2‖) + 2 * Km * Hb + 2 * Kp * Hb := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
          (hsumH _ _ hHm))) (hsumH _ _ hHp))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ t / (2 * π) * (c₁' * (90 * √t * Real.exp (a / 2)) + c₂' * (2 * √15)) +
        2 * (Km + Kp) * (2 * (A3 * X)) := by
        rw [hc]
        have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ t / (2 * π))
        have h2 : 2 * (Km + Kp) * Hb ≤ 2 * (Km + Kp) * (2 * (A3 * X)) :=
          mul_le_mul_of_nonneg_left hT3 (by positivity)
        nlinarith
    _ ≤ 720 * c1 * 4 ^ J * Vcl * X + 8 * c1 * A2 * X + 2 * (Km + Kp) * 2 * A3 * X := by
        rw [mul_add]
        have : 0 ≤ (Km + Kp) * (A3 * X) := by positivity
        nlinarith
    _ = _ := by ring

end MockTheta.N75
