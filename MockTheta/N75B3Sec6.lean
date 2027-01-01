module

public import MockTheta.N75B3Hank6
public import MockTheta.N75B1C87
public import MockTheta.N69DC79
import Mathlib.Tactic

/-!
# v221 Theorem 234: the sector at `ζ = e^{iπ/3}`

On the circle `t = t₆ = √V/(6√n)` (`n75_b2_t6`), the integral over the sector `|σ| ≤ λ = √15`,
`τ = t(1 + iσ)`, of `−2P(ζe^{−τ})e^{nτ}` is `√π·(−i/√3)·d⁻₀·𝔅₀(B, n) + O(n^{−1}e^{x})`,
`B = −iV/18`, `x = √(Vn)/3` (`n75_b3_sec6`): Corollary 87 (b) of v221 with `J = 1`
(`n75_b1_C87b`, given (L1)), `d⁺₀ = 0` (Corollary 79 of v216, `N69.n69_d_dp0`), the Laplace bound
for the terms with `ε` and the lower half of the Hankel contour (`MockTheta/N75B3Hank6.lean`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44 MockTheta.N48
  MockTheta.N69

/-! ### The circle `t = t₆` -/

lemma n75_b3_t6_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n75_b2_t6 n := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.sqrt_pos.2 (by positivity)

lemma n75_b3_t6_sq {n : ℕ} (hn : 1 ≤ n) : n75_b2_t6 n ^ 2 = Vcl / (36 * n) := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.sq_sqrt (by positivity)

/-- `n⁻¹ = 36t₆²/V`. -/
lemma n75_b3_ninv {n : ℕ} (hn : 1 ≤ n) : (n : ℝ)⁻¹ = 36 * n75_b2_t6 n ^ 2 / Vcl := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [n75_b3_t6_sq hn]; field_simp

/-- `x = √(Vn)/3 = V/(18t₆)`. -/
lemma n75_b3_x6 {n : ℕ} (hn : 1 ≤ n) : n75_b2_x6 n = Vcl / (18 * n75_b2_t6 n) := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := n75_b3_t6_pos hn
  have hsq := n75_b3_t6_sq hn
  have hx0 : 0 ≤ n75_b2_x6 n := by rw [n75_b2_x6]; positivity
  have hx : n75_b2_x6 n ^ 2 = Vcl * n / 9 := by
    rw [n75_b2_x6, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hy : (Vcl / (18 * n75_b2_t6 n)) ^ 2 = Vcl * n / 9 := by
    rw [div_pow, mul_pow, hsq]; field_simp; ring
  exact (pow_left_inj₀ hx0 (by positivity) two_ne_zero).1 (hx.trans hy.symm)

lemma n75_b3_t6_small {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ n75_b2_t6 n ≤ ε := by
  have hV := n71_f_Vpos
  refine ⟨⌈Vcl / (36 * ε ^ 2)⌉₊ + 1, fun n hn ↦ ⟨by omega, ?_⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : Vcl / (36 * ε ^ 2) ≤ n := by
    have := Nat.le_ceil (Vcl / (36 * ε ^ 2))
    have h2 : (⌈Vcl / (36 * ε ^ 2)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  rw [n75_b2_t6, Real.sqrt_le_left hε.le, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

/-- **Absorption**: for `e < V/18`, `t₆^{−k}e^{e/t₆} ≤ A·n^{−1}e^{x}`. -/
lemma n75_b3_absorb6 (k : ℕ) {e : ℝ} (he : e < Vcl / 18) : ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
    (1 / n75_b2_t6 n) ^ k * Real.exp (e / n75_b2_t6 n) ≤
      A * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n)) := by
  have hV := n71_f_Vpos
  set δ := Vcl / 18 - e
  have hδ : 0 < δ := by simp only [δ]; linarith
  refine ⟨(k + 2).factorial / δ ^ (k + 2) * (Vcl / 36), fun n hn ↦ ?_⟩
  have ht := n75_b3_t6_pos hn
  set t := n75_b2_t6 n
  set u := 1 / t
  have hu : 0 < u := by positivity
  have hpow : u ^ (k + 2) ≤ (k + 2).factorial / δ ^ (k + 2) * Real.exp (δ * u) := by
    have h := Real.pow_div_factorial_le_exp (δ * u) (by positivity) (k + 2)
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (δ * u)]
  rw [n75_b3_ninv hn, n75_b3_x6 hn]
  have e1 : e / t = e * u := by simp only [u]; ring
  have e2 : Vcl / (18 * t) = (e + δ) * u := by simp only [u, δ]; field_simp; ring
  have e3 : 36 * t ^ 2 / Vcl = 36 / Vcl / u ^ 2 := by simp only [u]; field_simp
  rw [e1, e2, e3, add_mul, Real.exp_add]
  have key : u ^ k * Real.exp (e * u) * u ^ 2 ≤
      (k + 2).factorial / δ ^ (k + 2) * Real.exp (δ * u) * Real.exp (e * u) := by
    calc u ^ k * Real.exp (e * u) * u ^ 2 = u ^ (k + 2) * Real.exp (e * u) := by ring
      _ ≤ _ := by gcongr
  rw [show (k + 2).factorial / δ ^ (k + 2) * (Vcl / 36) *
      (36 / Vcl / u ^ 2 * (Real.exp (e * u) * Real.exp (δ * u))) =
      ((k + 2).factorial / δ ^ (k + 2) * Real.exp (δ * u) * Real.exp (e * u)) / u ^ 2 by
    field_simp, le_div_iff₀ (by positivity)]
  exact key

/-! ### Pointwise facts on the sector -/

lemma n75_b3_rpowle {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ (-C) ≤ (1 / t) ^ ⌈|C|⌉₊ := by
  have h1 : t ^ (-C) ≤ t ^ (-(⌈|C|⌉₊ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [Nat.le_ceil |C|, le_abs_self C])
  have h2 : t ^ (-(⌈|C|⌉₊ : ℝ)) = (1 / t) ^ ⌈|C|⌉₊ := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, one_div_pow, one_div]
  rwa [h2] at h1

lemma n75_b3_tau_ne {t σ : ℝ} (ht : 0 < t) : n44_tau t σ ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [n44_tau_re] at this; simp at this; linarith

lemma n75_b3_tau_le {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ √15) : ‖n44_tau t σ‖ ≤ 4 * t := by
  rw [n44_tau, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
  gcongr
  have h15 : σ ^ 2 ≤ 15 := by
    have := sq_abs σ ▸ (pow_le_pow_left₀ (abs_nonneg σ) hσ 2)
    rwa [Real.sq_sqrt (by norm_num)] at this
  have : ‖(1 : ℂ) + σ * I‖ ^ 2 ≤ 4 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) this

/-- `Re(iV/(18τ)) = (V/(18t))·σ/(1 + σ²)`. -/
lemma n75_b3_re_e6 {t σ : ℝ} (ht : 0 < t) :
    (I * Vcl / (18 * n44_tau t σ)).re = Vcl / (18 * t) * σ / (1 + σ ^ 2) := by
  have h1 : 0 < 1 + σ ^ 2 := by positivity
  have hz : (1 : ℂ) + σ * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : I * Vcl / (18 * n44_tau t σ) = ((Vcl / (18 * t) : ℝ) : ℂ) * (I / (1 + σ * I)) := by
    rw [n44_tau]; push_cast; field_simp
  have e2 : (I / (1 + σ * I)).re = σ / (1 + σ ^ 2) := by
    rw [Complex.div_re]; simp [normSq_apply]; field_simp
  rw [e, Complex.re_ofReal_mul, e2]; ring

lemma n75_b3_norm_ep {t σ : ℝ} (ht : 0 < t) (hσ : 0 ≤ σ) :
    ‖cexp (I * Vcl / (18 * n44_tau t σ))‖ = Real.exp (Vcl / (18 * t) * |σ| / (1 + σ ^ 2)) := by
  rw [Complex.norm_exp, n75_b3_re_e6 ht, abs_of_nonneg hσ]

lemma n75_b3_norm_em {t σ : ℝ} (ht : 0 < t) (hσ : σ ≤ 0) :
    ‖cexp (-(I * Vcl) / (18 * n44_tau t σ))‖ =
      Real.exp (Vcl / (18 * t) * |σ| / (1 + σ ^ 2)) := by
  rw [Complex.norm_exp, neg_div, Complex.neg_re, n75_b3_re_e6 ht, abs_of_nonpos hσ]
  congr 1; ring

lemma n75_b3_norm_ent {t σ : ℝ} (n : ℝ) : ‖cexp (n * n44_tau t σ)‖ = Real.exp (n * t) := by
  rw [Complex.norm_exp]; congr 1; simp [n44_tau]

lemma n75_b3_norm_entN {t σ : ℝ} (n : ℕ) : ‖cexp (n * n44_tau t σ)‖ = Real.exp (n * t) := by
  rw [Complex.norm_exp]; congr 1; simp [n44_tau]

/-- `(π/τ)^{1/2}·e^{B/τ}·e^{nτ} = √π·τ^{−1/2}e^{B/τ+nτ}` for `Re τ > 0`. -/
lemma n75_b3_cpow_eq {t σ : ℝ} (ht : 0 < t) (n : ℝ) :
    (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
      cexp (n * n44_tau t σ)) = ((√π : ℝ) : ℂ) * n60d_g n75_b3_B6 n 0 (n44_tau t σ) := by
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
  have hneg : τ ^ (((0 : ℕ) : ℂ) - 1 / 2) = (τ ^ (1 / 2 : ℂ))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; push_cast; ring
  rw [hsq, hneg, Complex.exp_add, n75_b3_B6]
  have e : -(I * Vcl) / 18 / τ = -(I * Vcl) / (18 * τ) := by rw [div_div]
  rw [e]; ring

/-! ### The sector -/

/-- `d⁻₀`, the leading coefficient of `𝒪(ζe^{−τ})` for `σ ≤ 0` (Theorem 229 of v216). -/
def n75_b3_d6 : ℂ := n44_d6m n48_ccm263 n48_bm263 0

lemma n75_b3_sqrt15 : 3.87 ≤ √15 ∧ √15 ≤ 3.88 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

lemma n75_b3_norm_R {t σ : ℝ} (ht : 0 < t) : ‖(π / n44_tau t σ) ^ (1 / 2 : ℂ)‖ ≤ 2 / √t := by
  have h := n75_b1_norm_sqrt t σ ht
  rwa [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h

lemma n75_b3_norm_i3 : ‖(-I / √3 : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_neg, norm_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_one (Real.sqrt_pos.2 (by norm_num))]
  exact Real.le_sqrt_of_sq_le (by norm_num)

set_option maxHeartbeats 1600000 in
/-- **The sector at `ζ = e^{iπ/3}`**, given (L1): on `t = t₆`,
`(t/2π)∫_{−λ}^{λ} −2P(ζe^{−τ})e^{nτ}dσ = √π·(−i/√3)·d⁻₀·𝔅₀(B, n) + O(n^{−1}e^{x})`. -/
theorem n75_b3_sec6 (hL1 : n75_b1_L1) : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Continuous (fun σ : ℝ ↦ n75_b1_P (n44_z6 * cexp (-n44_tau (n75_b2_t6 n) σ))) →
    ‖((n75_b2_t6 n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√15)..√15,
        -2 * n75_b1_P (n44_z6 * cexp (-n44_tau (n75_b2_t6 n) σ)) *
          cexp (n * n44_tau (n75_b2_t6 n) σ)) -
      ((√π : ℝ) : ℂ) * (-I / √3) * n75_b3_d6 * n60d_B n75_b3_B6 n 0‖ ≤
      C * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n)) := by
  obtain ⟨t₀, C₁, ht₀, hC⟩ := n75_b1_C87b hL1 1 le_rfl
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
  obtain ⟨A2, hA2⟩ := n75_b3_absorb6 k₂ (e := Vcl / 36 + Vcl / 72) (by linarith)
  have he3 : Vcl / 36 + Vcl / (18 * √15) < Vcl / 18 := by
    have : Vcl / (18 * √15) < Vcl / 36 := div_lt_div_of_pos_left hV (by norm_num) (by linarith)
    linarith
  obtain ⟨A3, hA3⟩ := n75_b3_absorb6 1 he3
  obtain ⟨N, hN⟩ := n75_b3_t6_small (ε := min t₀ (1 / 16)) (by positivity)
  set d6 := n75_b3_d6
  refine ⟨720 * c1 * Vcl + 8 * c1 * A2 + 2 * ‖d6‖ * A3, N, fun n hn hcont ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN n hn
  have ht := n75_b3_t6_pos hn1
  have hnt := n75_b1_nt6 hn1
  set t := n75_b2_t6 n with htdef
  have ht0 : t ≤ t₀ := htε.trans (min_le_left _ _)
  have ht16 : t ≤ 1 / 16 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hsq : 0 < √t := Real.sqrt_pos.2 ht
  have hsqt : √t * √t = t := Real.mul_self_sqrt ht.le
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set a := Vcl / (18 * t) with ha
  have ha0 : 0 < a := by positivity
  set X := (n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n) with hX
  set Q : ℝ → ℂ := fun σ ↦ -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) *
    cexp (n * n44_tau t σ) with hQ
  set G : ℝ → ℂ := fun σ ↦ n60d_g n75_b3_B6 n 0 (n44_tau t σ) with hG
  set K : ℂ := ((√π : ℝ) : ℂ) * (-I / √3) * d6 with hK
  set Y := Real.exp (Vcl / (72 * t))
  set bnd : ℝ → ℝ := fun σ ↦ Real.exp (n * t) * (2 / √t * Real.exp (a * |σ| / (1 + σ ^ 2)) *
    (c1 * (4 * t)) + c1 * t ^ (-C₁) * Y) with hbnd
  have hent : Continuous fun σ : ℝ ↦ cexp (n * n44_tau t σ) := by
    simp only [n44_tau]; fun_prop
  have hQc : Continuous Q := (continuous_const.mul hcont).mul hent
  have hGc : Continuous G := by
    have h := (n60d_continuous_g_vert n75_b3_B6 n 0 ht).comp
      (by fun_prop : Continuous fun σ : ℝ ↦ t * σ)
    refine h.congr fun σ ↦ ?_
    simp only [Function.comp, G, n44_tau]; congr 1; push_cast; ring
  have hbc : Continuous bnd := by
    have : Continuous fun σ : ℝ ↦ Real.exp (a * |σ| / (1 + σ ^ 2)) := Real.continuous_exp.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun σ ↦ by positivity)
    simp only [bnd]; fun_prop
  have hEle : ∀ E : ℂ, ‖E‖ ≤ C₁ * t ^ (-C₁) * Real.exp (Vcl / (72 * t)) →
      ‖E‖ ≤ c1 * t ^ (-C₁) * Y := fun E h ↦ h.trans (by
    gcongr; exact le_abs_self _)
  have hεle : ∀ σ : ℝ, |σ| ≤ √15 → ∀ ε : ℂ, ‖ε‖ ≤ C₁ * ‖n44_tau t σ‖ ^ 1 →
      ‖ε‖ ≤ c1 * (4 * t) := fun σ hσ ε h ↦ h.trans (by
    rw [pow_one]
    calc C₁ * ‖n44_tau t σ‖ ≤ c1 * ‖n44_tau t σ‖ := by gcongr; exact le_abs_self _
      _ ≤ c1 * (4 * t) := by gcongr; exact n75_b3_tau_le ht hσ)
  -- the pointwise bounds
  have hpos : ∀ σ ∈ Icc 0 √15, ‖Q σ‖ ≤ bnd σ := by
    intro σ hσ
    obtain ⟨ε, E, he, hε, hE⟩ := (hC t σ ht ht0).1 hσ.1 hσ.2
    simp only [Finset.sum_range_one, pow_zero, mul_one, n69_d_dp0, zero_add] at he
    have hσa : |σ| ≤ √15 := by rw [abs_of_nonneg hσ.1]; exact hσ.2
    have hq : Q σ = ((π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) *
        (cexp (I * Vcl / (18 * n44_tau t σ)) * ε) + E) * cexp (n * n44_tau t σ) := by
      simp only [Q]; rw [he]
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
        ≤ 2 / √t * 1 * (Real.exp (a * |σ| / (1 + σ ^ 2)) * (c1 * (4 * t))) := by
          gcongr
          · exact n75_b3_norm_R ht
          · exact n75_b3_norm_i3
          · exact hεle σ hσa ε hε
      _ = _ := by ring
  have hneg : ∀ σ ∈ Icc (-√15) 0, ‖Q σ - K * G σ‖ ≤ bnd σ := by
    intro σ hσ
    obtain ⟨ε, E, he, hε, hE⟩ := (hC t σ ht ht0).2 hσ.1 hσ.2
    simp only [Finset.sum_range_one, pow_zero, mul_one] at he
    have hσa : |σ| ≤ √15 := by rw [abs_of_nonpos hσ.2]; linarith [hσ.1]
    have hcp := n75_b3_cpow_eq (σ := σ) ht n
    push_cast at hcp
    rw [show n44_d6m n48_ccm263 n48_bm263 0 = d6 from rfl] at he
    have hq : Q σ - K * G σ = ((π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) *
        (cexp (-(I * Vcl) / (18 * n44_tau t σ)) * ε) + E) * cexp (n * n44_tau t σ) := by
      simp only [Q, K, G]; rw [he]; linear_combination (-I / √3 * d6) * hcp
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
        ≤ 2 / √t * 1 * (Real.exp (a * |σ| / (1 + σ ^ 2)) * (c1 * (4 * t))) := by
          gcongr
          · exact n75_b3_norm_R ht
          · exact n75_b3_norm_i3
          · exact hεle σ hσa ε hε
      _ = _ := by ring
  -- the integrals
  have hQi := fun a b ↦ hQc.intervalIntegrable (μ := volume) a b
  have hGi := fun a b ↦ hGc.intervalIntegrable (μ := volume) a b
  have hbi := fun a b ↦ hbc.intervalIntegrable (μ := volume) a b
  set I1 := ∫ σ in (-√15)..0, (Q σ - K * G σ)
  set I2 := ∫ σ in (0 : ℝ)..√15, Q σ
  set IG := ∫ σ in (-√15)..0, G σ
  have hsplit : ∫ σ in (-√15)..√15, Q σ = I1 + K * IG + I2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hQi _ 0) (hQi 0 _)]
    simp only [I1, IG]
    rw [intervalIntegral.integral_sub (hQi _ _) ((hGi _ _).const_mul K),
      intervalIntegral.integral_const_mul]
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
  set c₁' := Real.exp (n * t) * (2 / √t * (c1 * (4 * t)))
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
  -- the Hankel part
  have hH := n75_b3_hank6 ht hn1r
  have hIG : IG = ∫ σ in (-√15 : ℝ)..0, n60d_g n75_b3_B6 n 0 ((t : ℂ) * (1 + σ * I)) := rfl
  rw [← hIG] at hH
  set B0 := n60d_B n75_b3_B6 n 0
  set c : ℂ := ((t / (2 * π) : ℝ) : ℂ)
  have hc : ‖c‖ = t / (2 * π) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hid : c * (I1 + K * IG + I2) - K * B0 = c * (I1 + I2) + K * (c * IG - B0) := by ring
  rw [hsplit, hid]
  have hsum : ‖I1‖ + ‖I2‖ ≤ c₁' * (90 * √t * Real.exp (a / 2)) + c₂' * (2 * √15) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hbi (-√15) 0) (hbi 0 √15)
    have hc1' : 0 ≤ c₁' := by positivity
    have := hlap.trans (by gcongr : 2 * √(π / (a / 32)) * Real.exp (a / 2) ≤
      90 * √t * Real.exp (a / 2))
    nlinarith
  have hK : ‖K‖ ≤ 2 * ‖d6‖ := by
    simp only [K]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : √π ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have h2 := n75_b3_norm_i3
    calc √π * ‖(-I / √3 : ℂ)‖ * ‖d6‖ ≤ 2 * 1 * ‖d6‖ := by gcongr
      _ = _ := by ring
  -- the three error terms
  have hx : (n : ℝ) * t + a / 2 = n75_b2_x6 n := by
    rw [hnt, n75_b3_x6 hn1, ← htdef]; simp only [a]; field_simp; ring
  have ht2 : t ^ 2 = Vcl / 36 * (n : ℝ)⁻¹ := by
    rw [n75_b3_ninv hn1, ← htdef]; field_simp
  have hT1 : t / (2 * π) * (c₁' * (90 * √t * Real.exp (a / 2))) ≤ 720 * c1 * Vcl * X := by
    have h : 2 / √t * (c1 * (4 * t)) * (90 * √t) = 720 * c1 * t := by field_simp; ring
    have e : t / (2 * π) * (c₁' * (90 * √t * Real.exp (a / 2))) =
        360 / π * c1 * (t ^ 2 * Real.exp ((n : ℝ) * t + a / 2)) := by
      simp only [c₁']
      rw [Real.exp_add]
      calc t / (2 * π) * (Real.exp (n * t) * (2 / √t * (c1 * (4 * t))) *
            (90 * √t * Real.exp (a / 2)))
          = t / (2 * π) * Real.exp (n * t) * Real.exp (a / 2) *
              (2 / √t * (c1 * (4 * t)) * (90 * √t)) := by ring
        _ = _ := by rw [h]; field_simp; ring
    rw [e, hx, ht2]
    have hX0 : 0 ≤ X := mul_nonneg (inv_nonneg.2 (by positivity)) (Real.exp_pos _).le
    have : 360 / π * c1 * (Vcl / 36 * (n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n)) =
        (10 / π) * (c1 * Vcl * X) := by
      rw [hX]; field_simp; ring
    rw [this]
    have h10 : 10 / π ≤ 720 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have h0 : 0 ≤ c1 * Vcl * X := mul_nonneg (mul_nonneg hc10 hV.le) hX0
    calc 10 / π * (c1 * Vcl * X) ≤ 720 * (c1 * Vcl * X) := mul_le_mul_of_nonneg_right h10 h0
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
  have hT3 : ‖K‖ * ((2 * π)⁻¹ * ((2 + t) * Real.exp (n * t + Vcl / (18 * √15 * t)) / √t)) ≤
      2 * ‖d6‖ * A3 * X := by
    have hA := hA3 n hn1
    have he : (n : ℝ) * t + Vcl / (18 * √15 * t) = (Vcl / 36 + Vcl / (18 * √15)) / t := by
      rw [hnt]; field_simp
    have hs1 : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht1
    have hst : t ≤ √t := calc t = √t * √t := hsqt.symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left hs1 hsq.le
      _ = √t := mul_one _
    have h1 : (2 * π)⁻¹ * ((2 + t) * Real.exp (n * t + Vcl / (18 * √15 * t)) / √t) ≤
        (1 / t) ^ 1 * Real.exp ((Vcl / 36 + Vcl / (18 * √15)) / t) := by
      rw [he, pow_one]
      have h2 : (2 * π)⁻¹ * (2 + t) ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity)]; linarith
      have h3 : 1 / √t ≤ 1 / t := one_div_le_one_div_of_le ht hst
      calc (2 * π)⁻¹ * ((2 + t) * Real.exp ((Vcl / 36 + Vcl / (18 * √15)) / t) / √t)
          = (2 * π)⁻¹ * (2 + t) * (1 / √t) *
              Real.exp ((Vcl / 36 + Vcl / (18 * √15)) / t) := by ring
        _ ≤ 1 * (1 / t) * Real.exp ((Vcl / 36 + Vcl / (18 * √15)) / t) := by gcongr
        _ = _ := by ring
    calc ‖K‖ * ((2 * π)⁻¹ * ((2 + t) * Real.exp (n * t + Vcl / (18 * √15 * t)) / √t))
        ≤ (2 * ‖d6‖) * ((1 / t) ^ 1 * Real.exp ((Vcl / 36 + Vcl / (18 * √15)) / t)) := by
          gcongr
      _ ≤ (2 * ‖d6‖) * (A3 * X) := by gcongr
      _ = _ := by ring
  -- assembling
  calc ‖c * (I1 + I2) + K * (c * IG - B0)‖ ≤ ‖c‖ * (‖I1‖ + ‖I2‖) + ‖K‖ * ‖c * IG - B0‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) le_rfl
    _ ≤ t / (2 * π) * (c₁' * (90 * √t * Real.exp (a / 2)) + c₂' * (2 * √15)) +
        ‖K‖ * ((2 * π)⁻¹ * ((2 + t) * Real.exp (n * t + Vcl / (18 * √15 * t)) / √t)) := by
        rw [hc]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
          (mul_le_mul_of_nonneg_left hH (norm_nonneg _))
    _ ≤ 720 * c1 * Vcl * X + 8 * c1 * A2 * X + 2 * ‖d6‖ * A3 * X := by
        rw [mul_add]; linarith
    _ = _ := by ring

end MockTheta.N75
