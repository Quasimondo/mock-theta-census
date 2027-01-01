module

public import MockTheta.N77AG3Id
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1): `G(−1; e^{−τ}) = (2/√5)^{1/2}e^{−π²/(20τ)}(Σ_{j<J} α_j(−τ)^j + O(|τ|^J))`

Assembly. Lemma P184 on the line `ℝ + it/2` (`V189.gc_eq_integral_line`, `c = −1`), the tails
`|v| ≥ π/2` (`N77AG3Line`), Cauchy's theorem on `[−π/2, π/2] × [−L, t/2]` and the vertical sides
(`N77AG3Rect`), Laplace's method on the bottom side (`N77AG3Lap`) and the coefficients
`c_j/a₁(0) = (−1)^jα_j` (`N77AG3Id`). The constant is
`(2πτ)^{−1/2}(2πτ/β)^{1/2}a₁(0) = (φβ)^{−1/2} = (2/√5)^{1/2}`, `β = √5/(2φ)`, `a₁(0) = φ^{−1/2}`;
the tails and the vertical sides are `O(t^{−2}e^{−1/(16t)}) = O(t^J)` after division by
`e^{−π²/(20τ)}`.
-/

@[expose] public section

open Complex Set Filter Topology Finset MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69 MockTheta.V190

/-- `t^{−2}e^{−1/(16t)} ≤ (J + 2)!·16^{J+2}·t^J`. -/
lemma n77_ag3_exp_poly {t : ℝ} (ht : 0 < t) (J : ℕ) :
    Real.exp (-(1 / (16 * t))) / t ^ 2 ≤ (J + 2).factorial * 16 ^ (J + 2) * t ^ J := by
  set x := 1 / (16 * t)
  have hx : 0 ≤ x := by positivity
  have h := Real.pow_div_factorial_le_exp x hx (J + 2)
  have hf : (0 : ℝ) < (J + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hxp : 0 < x ^ (J + 2) := by positivity
  have h1 : Real.exp (-x) ≤ (J + 2).factorial / x ^ (J + 2) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h
  have hx2 : (J + 2).factorial / x ^ (J + 2) = (J + 2).factorial * 16 ^ (J + 2) * t ^ (J + 2) := by
    simp only [x]; rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-x) ≤ (J + 2).factorial * 16 ^ (J + 2) * t ^ (J + 2) := hx2 ▸ h1
    _ = _ := by ring

/-- `(2πτ)^{−1/2}·(2πτ/β)^{1/2}·a₁(0) = (2/√5)^{1/2}`. -/
lemma n77_ag3_main_const {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2 : ℂ)) * (z / n77_ag3_beta) ^ (1 / 2 : ℂ) * n77_ag3_a1 0 =
      ((√(2 / √5) : ℝ) : ℂ) := by
  have hφ := Real.goldenRatio_pos
  set b : ℝ := √5 / (2 * Real.goldenRatio) with hb
  have hb0 : 0 < b := by positivity
  have hβ : n77_ag3_beta = (b : ℂ) := by rw [n77_ag3_beta_eq, hb]; push_cast; ring
  have hzb : z / n77_ag3_beta = ((b⁻¹ : ℝ) : ℂ) * z := by
    rw [hβ]; push_cast; field_simp
  have hzb0 : ((b⁻¹ : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast (inv_pos.2 hb0).ne') hz
  rw [hzb, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hzb0,
    Complex.log_ofReal_mul (inv_pos.2 hb0) hz, n77_ag3_a1_zero, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  have hφb : Real.goldenRatio * b = √5 / 2 := by simp only [hb]; field_simp
  have e : Complex.log z * -(1 / 2) + (((Real.log b⁻¹ : ℝ) : ℂ) + Complex.log z) * (1 / 2) +
      ((-(n77_ab2_L / 2) : ℝ) : ℂ) = (((Real.log (2 / √5)) / 2 : ℝ) : ℂ) := by
    have : Real.log (2 / √5) = Real.log b⁻¹ - n77_ab2_L := by
      rw [n77_ab2_L, ← Real.log_div (by positivity) hφ.ne']
      congr 1
      rw [← one_div, div_div, mul_comm b, hφb, one_div_div]
    rw [this]; push_cast; ring
  rw [e, ← Complex.ofReal_exp, Real.sqrt_eq_rpow (2 / √5), Real.rpow_def_of_pos (by positivity)]
  congr 2; ring

/-- The tails after multiplication by `e^{π²/(20τ)}`. -/
lemma n77_ag3_tail_int {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ 1) :
    ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) *
        ((∫ v : ℝ, n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I)) -
          ∫ v in (-(π / 2))..(π / 2),
            n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I))‖ ≤
      4 * n77_ag3_K1 * Real.exp 10 * √(π / (1 / 160)) / t * Real.exp (-(1 / (16 * t))) := by
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set f : ℝ → ℂ := fun v ↦ n77_ag3_F τ (v + ((t / 2 : ℝ) : ℂ) * I)
  set E := cexp (π ^ 2 / (20 * τ))
  have hi : Integrable f := n77_ag3_top_int ht ht2 hσ
  have hp := Real.pi_pos
  have hsplit : (∫ v, f v) - ∫ v in (-(π / 2))..(π / 2), f v =
      ∫ v in (Icc (-(π / 2)) (π / 2))ᶜ, f v := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl measurableSet_Icc hi]
    ring
  rw [hsplit, ← integral_const_mul]
  set c := 4 / t * n77_ag3_K1 * Real.exp 10 * Real.exp (-(1 / (16 * t)))
  have hg : Integrable fun v : ℝ ↦ c * Real.exp (-(1 / 160) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hpt : ∀ v ∈ (Icc (-(π / 2)) (π / 2))ᶜ, ‖E * f v‖ ≤
      c * Real.exp (-(1 / 160) * v ^ 2) := by
    intro v hv
    have hv' : π / 2 ≤ |v| := by
      simp only [mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact n77_ag3_tail_le ht ht2 hσ hv'
  have hc0 : 0 ≤ c := by have := n77_ag3_K1_pos; positivity
  calc ‖∫ v in (Icc (-(π / 2)) (π / 2))ᶜ, E * f v‖
      ≤ ∫ v in (Icc (-(π / 2)) (π / 2))ᶜ, c * Real.exp (-(1 / 160) * v ^ 2) :=
        norm_integral_le_of_norm_le hg.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpt)
    _ ≤ ∫ v, c * Real.exp (-(1 / 160) * v ^ 2) :=
        setIntegral_le_integral hg (ae_of_all _ fun _ ↦ by positivity)
    _ = c * √(π / (1 / 160)) := by rw [integral_const_mul, integral_gaussian]
    _ = _ := by simp only [c]; field_simp

/-- The vertical sides after multiplication by `e^{π²/(20τ)}`. -/
lemma n77_ag3_vert_int {K : ℝ} (hK : ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 → ∀ x0 y : ℝ,
    (x0 = π / 2 ∨ x0 = -(π / 2)) → -n77_ab2_L ≤ y → y ≤ 1 / 40 →
    ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) *
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) ((x0 : ℂ) + (y : ℂ) * I)‖ ≤
      K * Real.exp (-(1 / (8 * t))))
    {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 20) (hσ : |σ| ≤ 1) (x0 : ℝ)
    (hx0 : x0 = π / 2 ∨ x0 = -(π / 2)) :
    ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) * (∫ y in (-n77_ab2_L)..(t / 2),
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) ((x0 : ℂ) + (y : ℂ) * I))‖ ≤
      |K| * Real.exp (-(1 / (16 * t))) := by
  rw [← intervalIntegral.integral_const_mul]
  have hL := n77_ab2_L_lt
  have hL0 := n77_ab2_L_pos
  have hb : ∀ y ∈ Ι (-n77_ab2_L) (t / 2), ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) *
      n77_ag3_F ((t : ℂ) * (1 + σ * I)) ((x0 : ℂ) + (y : ℂ) * I)‖ ≤
      |K| * Real.exp (-(1 / (16 * t))) := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    refine (hK t σ ht hσ x0 y hx0 hy.1.le (by linarith [hy.2])).trans ?_
    refine mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  have : |t / 2 - -n77_ab2_L| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  calc |K| * Real.exp (-(1 / (16 * t))) * |t / 2 - -n77_ab2_L|
      ≤ |K| * Real.exp (-(1 / (16 * t))) * 1 := by gcongr
    _ = _ := by ring

/-- **Theorem 328 (1)** with the coefficients `c_j/c₀` of Lemma P190 (`n77_ag3_aG`). -/
theorem n77_ag3_T328a_lap (J : ℕ) : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → |σ| ≤ 1 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
      gc (-1) ((t : ℂ) * (1 + σ * I)) = cexp (-(π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I))))) *
        (((√(2 / √5) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range J, n77_ag3_aG j * ((t : ℂ) * (1 + σ * I)) ^ j + ε)) := by
  obtain ⟨CL, hCL⟩ := n77_ag3_lap J
  obtain ⟨KV, hKV⟩ := n77_ag3_vert_le
  set s0 : ℝ := √(2 / √5)
  have hs0 : 0 < s0 := Real.sqrt_pos.2 (by positivity)
  set Kt := 4 * n77_ag3_K1 * Real.exp 10 * √(π / (1 / 160))
  have hKt : 0 ≤ Kt := by have := n77_ag3_K1_pos; positivity
  set M := Real.exp 1 * (Kt + 2 * |KV|)
  set C0 := (|CL| * 2 ^ J + M * ((J + 2).factorial * 16 ^ (J + 2))) / (√(2 * π) * s0)
  refine ⟨C0, fun t σ ht ht20 hσ ↦ ?_⟩
  have ht2 : t ≤ 1 / 2 := by linarith
  have ht1 : t ≤ 1 := by linarith
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτre : 0 < τ.re := by simp [τ, ht]
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_re] at hτre; exact lt_irrefl _ hτre
  have hT := n77_ag3_T_mem ht ht20 hσ
  obtain ⟨-, -, -, hn2t⟩ := n77_ab2_tau_facts ht hσ
  have hnt : t ≤ ‖τ‖ := by have := Complex.re_le_norm τ; simpa [τ] using this
  set f : ℝ → ℂ := fun v ↦ n77_ag3_F τ (v + ((t / 2 : ℝ) : ℂ) * I)
  set E := cexp (π ^ 2 / (20 * τ))
  set Tail := (∫ v, f v) - ∫ v in (-(π / 2))..(π / 2), f v
  set VR := ∫ y in (-n77_ab2_L)..(t / 2), n77_ag3_F τ (((π / 2 : ℝ) : ℂ) + (y : ℂ) * I)
  set VL := ∫ y in (-n77_ab2_L)..(t / 2), n77_ag3_F τ (((-(π / 2) : ℝ) : ℂ) + (y : ℂ) * I)
  set Bot := ∫ x in (-(π / 2))..(π / 2), n77_ag3_F τ (n77_ag3_zB x)
  set Lap := ∫ v in (-(π / 2))..(π / 2), n77_ag3_A v τ * cexp (n77_ag3_Psi v / τ)
  have hg : gc (-1) τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * ∫ v, f v :=
    gc_eq_integral_line (c := -1) (by simp) hτre (L := t / 2) (by positivity)
  have hcau : (∫ v in (-(π / 2))..(π / 2), f v) = Bot + I * VR - I * VL :=
    n77_ag3_cauchy ht hσ
  have hLap : Lap = E * cexp (τ / 8) * Bot := by
    simp only [Lap, Bot, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ (n77_ag3_main_eq v hτ0).symm
  set P := (2 * π * τ / n77_ag3_beta) ^ (1 / 2 : ℂ)
  set S := ∑ j ∈ Finset.range J, n77_ag3_aG j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef n77_ag3_Psi n77_ag3_beta n77_ag3_aB j * τ ^ j =
      n77_ag3_a1 0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n77_ag3_aG]; field_simp [n77_ag3_a1_zero_ne]
  have hL := hCL τ hT
  rw [hS] at hL
  set E2 := Lap - P * (n77_ag3_a1 0 * S)
  set E1 := cexp (τ / 8) * (E * Tail + I * (E * VR) - I * (E * VL))
  have hz : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hm := n77_ag3_main_const hz
  have hEE : cexp (-(π ^ 2 / (20 * τ))) * E = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hs0c : ((s0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  refine ⟨(2 * π * τ) ^ (-(1 / 2 : ℂ)) * (E1 + E2) / (s0 : ℂ), ?_, ?_⟩
  · -- the bound
    have h8 : ‖cexp (τ / 8)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (by rw [Complex.div_ofNat_re]; simp [τ]; linarith)
    have hTl := n77_ag3_tail_int ht ht2 hσ
    have hVR := n77_ag3_vert_int hKV ht ht20 hσ (π / 2) (Or.inl rfl)
    have hVL := n77_ag3_vert_int hKV ht ht20 hσ (-(π / 2)) (Or.inr rfl)
    have hx := Real.exp_pos (-(1 / (16 * t)))
    have hE1 : ‖E1‖ ≤ M / t * Real.exp (-(1 / (16 * t))) := by
      have h1 : ‖E * Tail + I * (E * VR) - I * (E * VL)‖ ≤
          Kt / t * Real.exp (-(1 / (16 * t))) + 2 * (|KV| * Real.exp (-(1 / (16 * t)))) := by
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        rw [norm_mul I, norm_mul I, Complex.norm_I, one_mul, one_mul]
        have : Kt / t * Real.exp (-(1 / (16 * t))) =
            4 * n77_ag3_K1 * Real.exp 10 * √(π / (1 / 160)) / t * Real.exp (-(1 / (16 * t))) :=
          rfl
        linarith
      have h2 : 2 * (|KV| * Real.exp (-(1 / (16 * t)))) ≤
          2 * |KV| / t * Real.exp (-(1 / (16 * t))) := by
        rw [show 2 * |KV| / t * Real.exp (-(1 / (16 * t))) =
          (2 * (|KV| * Real.exp (-(1 / (16 * t))))) / t by ring]
        exact le_div_self (by positivity) ht ht1
      calc ‖E1‖ = ‖cexp (τ / 8)‖ * ‖E * Tail + I * (E * VR) - I * (E * VL)‖ := norm_mul _ _
        _ ≤ Real.exp 1 * (Kt / t * Real.exp (-(1 / (16 * t))) +
            2 * |KV| / t * Real.exp (-(1 / (16 * t)))) := by
          gcongr; linarith
        _ = _ := by simp only [M]; ring
    have hcp : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ = (√(2 * π) * √‖τ‖)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hs0n : ‖((s0 : ℝ) : ℂ)‖ = s0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hsT : 0 < √‖τ‖ := Real.sqrt_pos.2 (by linarith)
    have hst : √t ≤ √‖τ‖ := Real.sqrt_le_sqrt hnt
    have hts : t ≤ √t := by
      rw [Real.le_sqrt ht.le ht.le]; nlinarith
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have hA : ‖E1‖ / √‖τ‖ ≤ M * ((J + 2).factorial * 16 ^ (J + 2)) * t ^ J := by
      have hM : 0 ≤ M := by positivity
      have h3 := n77_ag3_exp_poly ht J
      calc ‖E1‖ / √‖τ‖ ≤ (M / t * Real.exp (-(1 / (16 * t)))) / t := by
            gcongr; exact hts.trans hst
        _ = M * (Real.exp (-(1 / (16 * t))) / t ^ 2) := by field_simp
        _ ≤ M * ((J + 2).factorial * 16 ^ (J + 2) * t ^ J) := by gcongr
        _ = _ := by ring
    have hB : ‖E2‖ / √‖τ‖ ≤ |CL| * 2 ^ J * t ^ J := by
      rw [div_le_iff₀ hsT]
      calc ‖E2‖ ≤ CL * (‖τ‖ ^ J * √‖τ‖) := hL
        _ ≤ |CL| * ((2 * t) ^ J * √‖τ‖) := by
          gcongr
          · exact le_abs_self CL
        _ = _ := by ring
    calc ‖(2 * π * τ) ^ (-(1 / 2 : ℂ)) * (E1 + E2) / (s0 : ℂ)‖
        = (‖E1 + E2‖ / √‖τ‖) / (√(2 * π) * s0) := by
          rw [norm_div, norm_mul, hcp, hs0n]; field_simp
      _ ≤ (‖E1‖ / √‖τ‖ + ‖E2‖ / √‖τ‖) / (√(2 * π) * s0) := by
          gcongr; rw [← add_div]; gcongr; exact norm_add_le _ _
      _ ≤ (M * ((J + 2).factorial * 16 ^ (J + 2)) * t ^ J + |CL| * 2 ^ J * t ^ J) /
            (√(2 * π) * s0) := by gcongr
      _ = C0 * t ^ J := by simp only [C0]; field_simp; ring
  · -- the identity
    have hint : (∫ v, f v) = Tail + (Bot + I * VR - I * VL) := by
      rw [← hcau]; simp only [Tail]; ring
    have hBot : cexp (τ / 8) * Bot = cexp (-(π ^ 2 / (20 * τ))) * Lap := by
      rw [hLap, ← mul_assoc, ← mul_assoc, hEE, one_mul]
    have hkey : cexp (τ / 8) * ∫ v, f v =
        cexp (-(π ^ 2 / (20 * τ))) * (E1 + E2 + P * (n77_ag3_a1 0 * S)) := by
      rw [hint, show E1 + E2 + P * (n77_ag3_a1 0 * S) = E1 + Lap by simp only [E2]; ring]
      have : cexp (τ / 8) * (Tail + (Bot + I * VR - I * VL)) =
          cexp (τ / 8) * Bot + cexp (-(π ^ 2 / (20 * τ))) * E * (cexp (τ / 8) *
            (Tail + I * VR - I * VL)) := by rw [hEE]; ring
      rw [this, hBot]; simp only [E1]; ring
    have key : ((s0 : ℝ) : ℂ) * (S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * (E1 + E2) / (s0 : ℂ)) =
        (s0 : ℂ) * S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * (E1 + E2) := by field_simp
    rw [hg, mul_assoc, hkey, key]
    simp only [P] at hm ⊢
    linear_combination (cexp (-(π ^ 2 / (20 * τ))) * S) * hm

/-- **Theorem 328 (1)** of v285.

Scope: `τ = t(1 + iσ)`, `G(−1; e^{−τ}) = gc (−1) τ` the series `Σ_m (−1)^m e^{−τm(m+1)/2}/(Q; Q)_m`
of Lemma P184; `t₀ = 1/20` for every `J ≥ 0` and the error `≤ C·t^J` (equivalent to `C|τ|^J`,
`t ≤ |τ| ≤ 2t`); `α_j = V213.alphaN j` (`= a_j`, Corollary 75). The proof is that of the text with
the integral of Lemma P184 on the line `ℝ + it/2` (variable `ũ = u + iτ/2`) moved to
`[−π/2, π/2] − iL`; the identification `a_j(−φ) = (−1)^jα_j` is done by the duality of Corollary 76
for the recipe (R) at `y₀ = φ` and `y₀ = −1/φ` instead of a Galois conjugation.
[formalises: v285 Theorem 328 (1)] -/
theorem n77_ag3_T328a (J : ℕ) : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → |σ| ≤ 1 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
      gc (-1) ((t : ℂ) * (1 + σ * I)) = ((√(2 / √5) : ℝ) : ℂ) *
        cexp (-(π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I))))) *
          (∑ j ∈ Finset.range J, MockTheta.V213.alphaN j * (-((t : ℂ) * (1 + σ * I))) ^ j + ε) := by
  obtain ⟨C, hC⟩ := n77_ag3_T328a_lap J
  refine ⟨C, fun t σ ht ht2 hσ ↦ ?_⟩
  obtain ⟨ε, hε, he⟩ := hC t σ ht ht2 hσ
  refine ⟨ε, hε, ?_⟩
  rw [he]
  have hs : ∑ j ∈ Finset.range J, n77_ag3_aG j * ((t : ℂ) * (1 + σ * I)) ^ j =
      ∑ j ∈ Finset.range J, MockTheta.V213.alphaN j * (-((t : ℂ) * (1 + σ * I))) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [n77_ag3_aG_eq, neg_pow ((t : ℂ) * (1 + σ * I))]; ring
  rw [hs]; ring

/-- **Theorem 328** of v285 (both parts).

Scope: part (1) is `n77_ag3_T328a` (`|σ| ≤ 1`, `t ≤ 1/20`, error `C·t^J`), part (2) is
`N77.n77_ab1_T328b` (`|σ| ≤ Λ`, `t ≤ 1/2`, the power `t^{−2}`); see their scopes.
[formalises: v285 Theorem 328] -/
theorem n77_ag3_T328 :
    (∀ J : ℕ, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → |σ| ≤ 1 →
      ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
        gc (-1) ((t : ℂ) * (1 + σ * I)) = ((√(2 / √5) : ℝ) : ℂ) *
          cexp (-(π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I))))) *
            (∑ j ∈ Finset.range J, MockTheta.V213.alphaN j * (-((t : ℂ) * (1 + σ * I))) ^ j +
              ε)) ∧
    ∀ Λ : ℝ, ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
      ‖gc (-1) (MockTheta.N71.n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.053 / t) :=
  ⟨n77_ag3_T328a, n77_ab1_T328b⟩

end MockTheta.N77
