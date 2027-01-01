module

public import MockTheta.N77AB3Minus3
import Mathlib.Tactic

/-!
# v285 Theorem 329: the asymptotic of `g(n)`

`g(n)` are the coefficients of `G(−1; q) = Σ g(n)qⁿ` (`V224.zf_g`). With `t = t_n = √(V/(16n))`,
`J = J(n) = ⌊√n/2⌋`, `𝔅_j(A, n) = Σ_m A^{m+j+1}nᵐ/(m!(m+j+1)!) = (A/n)^{(j+1)/2}I_{j+1}(2√(An))`
(`Z7.z7_bess`):

* `n77_ab3_W J n = W̃_J(n) = Re[(1 − i)(2/√3)^{1/2}Σ_{j<J} β_j𝔅_j(A₁, n)]`;
* `n77_ab3_F4 n = F̃₄(n) = 2Re{i^{−n}[−ia₊𝔅₀(iV/8, n) + a₋𝔅₀(−iV/8, n)]}`;
* `n77_ab3_T329`: `g(n) = (−1)ⁿW̃_J(n) + F̃₄(n) + O(n^{−5/4}e^{√(Vn)/2})`.

The circle `|q| = e^{−t}` is split as in the text (`N77AB3Frame`): rest of the circle (Lemma P403
(3)), `q = 1` (Theorem 328 (2)), `q = −1` (`n77_ab3_sector_minus`, with Lemma P284 (c) and
`g_{−i}(τ̄) = conj g_i(τ)`), `q = ±i` (`n77_ab3_sector_i` and its conjugate).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory Metric
open scoped Interval ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.Z7 MockTheta.N71 MockTheta.V224

/-- `W̃_J(n) = Re[(1 − i)(2/√3)^{1/2}Σ_{j<J} β_j𝔅_j(A₁, n)]`. -/
def n77_ab3_W (J n : ℕ) : ℝ :=
  ((1 - I) * ((√(2 / √3) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range J, V190.bP j * z7_bess V211.A1 n j).re

/-- `F̃₄(n) = 2Re{i^{−n}[−ia₊𝔅₀(iV/8, n) + a₋𝔅₀(−iV/8, n)]}`, `ia₊ = d⁺₀`, `a₋ = d⁻₀`. -/
def n77_ab3_F4 (n : ℕ) : ℝ :=
  2 * ((-I) ^ n * (-N48.n48_dp227 0 * z7_bess (I * ((Vcl / 8 : ℝ) : ℂ)) n 0 +
    N48.n48_dm227 0 * z7_bess (-(I * ((Vcl / 8 : ℝ) : ℂ))) n 0)).re

lemma n77_ab3_iint_conj {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral.integral_of_le hab]; exact integral_conj

lemma n77_ab3_iint_conj_neg {f : ℝ → ℂ} {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ σ in (-μ)..μ, conj (f (-σ)) = conj (∫ σ in (-μ)..μ, f σ) := by
  rw [n77_ab3_iint_conj (by linarith), intervalIntegral.integral_comp_neg, neg_neg]

lemma n77_ab3_T_eq (t : ℝ) (X : ℂ) :
    (2 * π : ℂ)⁻¹ * ((t : ℂ) * X) = ((t / (2 * π) : ℝ) : ℂ) * X := by
  push_cast; ring

lemma n77_ab3_add_conj_sub (x y : ℂ) :
    ‖(x + conj x) - (y + conj y)‖ ≤ 2 * ‖x - y‖ := by
  have : (x + conj x) - (y + conj y) = (x - y) + conj (x - y) := by
    simp only [map_sub]; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_conj]; ring

/-- `n^{−5/4}e^{√(Vn)/2}` in the variable `t = t_n`. -/
lemma n77_ab3_unit {n : ℕ} (hn : 1 ≤ n) :
    √(n71_f_t n) * n71_f_t n ^ 2 * Real.exp (Vcl / (8 * n71_f_t n)) =
      (Vcl / 16) ^ (5 / 4 : ℝ) * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := n71_f_t_pos hn
  have hw : Vcl / (8 * n71_f_t n) = N44.n44_wn n := by
    have h : n71_f_t n * √(Vcl * n) = Vcl / 4 := by
      rw [n71_f_t, ← Real.sqrt_mul (by positivity),
        show Vcl / (16 * n) * (Vcl * n) = (Vcl / 4) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [N44.n44_wn, div_eq_div_iff (by positivity) (by norm_num)]
    linarith
  rw [hw, ← mul_assoc]
  congr 1
  have e1 : √(n71_f_t n) * n71_f_t n ^ 2 = (Vcl / (16 * n)) ^ (5 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, n71_f_t, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    norm_num
  rw [e1, show Vcl / (16 * n) = Vcl / 16 * (n : ℝ)⁻¹ by field_simp,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hn0.le,
    Real.rpow_neg hn0.le]

/-- The circle method in the variable `t = t_n`. -/
theorem n77_ab3_T329_t : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖(zf_g n : ℂ) - (((-1) ^ n * n77_ab3_W (n71_f_J n) n + n77_ab3_F4 n : ℝ) : ℂ)‖ ≤
      K * (√(n71_f_t n) * n71_f_t n ^ 2 * Real.exp (Vcl / (8 * n71_f_t n))) := by
  obtain ⟨Ki, Ni, hi⟩ := n77_ab3_sector_i
  obtain ⟨Cm, km, Nm, hm⟩ := n77_ab3_sector_minus
  obtain ⟨C1, h1⟩ := n77_ab1_T328b √224
  obtain ⟨t₀, ht₀, Cr, hr⟩ := n77_ab3_rest_bound
  obtain ⟨ε, hε, hl⟩ := n71_f_lower Cr
  obtain ⟨Am, hAm⟩ := n77_ab3_absorb km
  obtain ⟨A2, hA2⟩ := n77_ab3_absorb 2
  obtain ⟨A0, hA0⟩ := n77_ab3_absorb 0
  obtain ⟨N₀, hN₀⟩ := n77_ab3_eventually_t
    (lt_min (lt_min ht₀ hε) (by norm_num : (0 : ℝ) < 1 / 20))
  refine ⟨|A0| + 30 * |C1| * |A2| + 2 * (|Cm| * |Am|) + 2 * Ki, max (max Ni Nm) N₀,
    fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_right hn)
  have hiN := hi n (le_of_max_le_left (le_of_max_le_left hn))
  have hmN := hm n (le_of_max_le_right (le_of_max_le_left hn))
  set J := n71_f_J n
  have ht := n71_f_t_pos hn1
  have hnt : (n : ℝ) * n71_f_t n = Vcl / (16 * n71_f_t n) := n71_f_nt hn1
  generalize n71_f_t n = t at ht htε hnt hiN hmN ⊢
  have ht0 : t ≤ t₀ := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htl0 : t ≤ ε := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht20 : t ≤ 1 / 20 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have hΛ15 : √224 ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl4 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have htl : (√224 + √15) * t ≤ π / 2 := by
    have : (√224 + √15) * t ≤ 19 * (1 / 20) := by
      gcongr; linarith
    linarith [Real.pi_gt_three]
  set U := √t * t ^ 2 * Real.exp (Vcl / (8 * t))
  have hU0 : 0 ≤ U := by positivity
  set X := Real.exp (0.1265 / t)
  -- the rest of the circle
  have hrest : ∀ θ, θ ∈ Icc (√224 * t) (π / 2 - √15 * t) ∪ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
      Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪ Icc (3 * π / 2 + √15 * t) (2 * π - √224 * t) →
      ‖n77_ab3_F t n θ‖ ≤ X := fun θ hθ ↦ by
    refine (hr n t θ ht ht0 htl hθ).trans (Real.exp_le_exp.2 ?_)
    have hlow := hl t ht htl0
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at hlow
    have hE1 := n71_f_E1
    have : π ^ 2 / (180 * t) + 0.0065 / t + Vcl / (16 * t) ≤ 0.1265 / t := by
      rw [show π ^ 2 / (180 * t) + 0.0065 / t + Vcl / (16 * t) =
        (π ^ 2 / 180 + Vcl / 16 + 0.0065) / t by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    rw [hnt]; linarith
  have hsplit := n77_ab3_split (n := n) ht htl hrest
  -- the four sector integrals
  -- `q = 1`
  set Y1 := ∫ σ in (-√224)..√224, gc (-1) (n71_tau t σ) * cexp (n * n71_tau t σ)
  have e1 : (∫ θ in (-(√224 * t))..(√224 * t), n77_ab3_F t n θ) = (t : ℂ) * Y1 := by
    have := n77_ab3_sector_sub ht n 0 √224
    rw [show (0 : ℝ) - √224 * t = -(√224 * t) by ring, zero_add] at this
    rw [this]; congr 1
    exact intervalIntegral.integral_congr fun σ _ ↦ n77_ab3_F_one t n σ
  -- `q = i`
  set Yi := ∫ σ in (-√15)..√15,
    Gs (-1) (I * cexp (-N44.n44_tau t σ)) * cexp (n * N44.n44_tau t σ)
  have e2 : (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n77_ab3_F t n θ) =
      (t : ℂ) * ((-I) ^ n * Yi) := by
    rw [n77_ab3_sector_sub ht n (π / 2) √15]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun σ _ ↦ n77_ab3_F_i ht n σ
  have e4 : (∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n77_ab3_F t n θ) =
      (t : ℂ) * conj ((-I) ^ n * Yi) := by
    rw [n77_ab3_sector_sub ht n (3 * π / 2) √15]; congr 1
    have hc : ∀ σ, n77_ab3_F t n (3 * π / 2 - t * σ) =
        conj (n77_ab3_F t n (π / 2 - t * -σ)) := fun σ ↦ n77_ab3_F_negi ht n σ
    simp_rw [hc]
    rw [n77_ab3_iint_conj_neg (f := fun σ ↦ n77_ab3_F t n (π / 2 - t * σ))
      (Real.sqrt_nonneg _)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun σ _ ↦ n77_ab3_F_i ht n σ
  -- `q = −1`
  set Ym := ∫ σ in (-√224)..√224, gc I (n71_tau t σ) * cexp (n * n71_tau t σ)
  have hcm : Continuous fun σ : ℝ ↦ gc I (n71_tau t σ) * cexp (n * n71_tau t σ) :=
    continuous_gc_line (c := I) (by simp) ht n
  have hcm' : Continuous fun σ : ℝ ↦
      (1 + I) / 2 * gc (-I) ((t : ℂ) * (1 + σ * I)) * cexp (n * ((t : ℂ) * (1 + σ * I))) := by
    refine ((continuous_const (y := (1 + I) / 2)).mul
      (continuous_gc_line (c := -I) (by simp) ht n)).congr fun σ ↦ ?_
    simp only [Pi.mul_apply]; ring
  have e3 : (∫ θ in (π - √224 * t)..(π + √224 * t), n77_ab3_F t n θ) =
      (t : ℂ) * ((-1) ^ n * ((1 - I) / 2 * Ym + conj ((1 - I) / 2 * Ym))) := by
    rw [n77_ab3_sector_sub ht n π √224]; congr 1
    rw [intervalIntegral.integral_congr fun σ _ ↦ n77_ab3_F_minus ht n σ,
      intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_add ?_ (hcm'.intervalIntegrable _ _)]
    · congr 1
      · rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun σ _ ↦ by simp only [n71_tau]; ring
      · rw [map_mul, ← n77_ab3_iint_conj_neg (Real.sqrt_nonneg _),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun σ _ ↦ ?_
        simp only [n71_tau, map_mul, ← Complex.exp_conj, ← gc_conj]
        simp [mul_assoc, map_ofNat]
    · refine Continuous.intervalIntegrable ?_ _ _
      refine ((continuous_const (y := (1 - I) / 2)).mul hcm).congr fun σ ↦ ?_
      simp only [Pi.mul_apply, n71_tau]; ring
  -- the models
  set Mi := -N48.n48_dp227 0 * z7_bess (I * ((Vcl / 8 : ℝ) : ℂ)) n 0 +
    N48.n48_dm227 0 * z7_bess (-(I * ((Vcl / 8 : ℝ) : ℂ))) n 0
  set Sm := ((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * z7_bess V211.A1 n j
  set T : ℂ := ((t / (2 * π) : ℝ) : ℂ)
  have hT : ‖T‖ ≤ 1 := by
    simp only [T]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hTc : ∀ z : ℂ, conj (T * z) = T * conj z := fun z ↦ by
    rw [map_mul, Complex.conj_ofReal]
  -- `q = 1`
  have hY1 : ‖T * Y1‖ ≤ 30 * |C1| * ((1 / t) ^ 2 * X) := by
    have hb : ‖Y1‖ ≤ |C1| * (1 / t) ^ 2 * X * (√224 - -√224) :=
      n77_ab3_int_le_const (by linarith [Real.sqrt_nonneg 224]) fun σ h h' ↦ by
        have hg := h1 t σ ht (by linarith) (abs_le.2 ⟨h, h'⟩)
        rw [norm_mul, Complex.norm_exp]
        have hre : ((n : ℂ) * n71_tau t σ).re = n * t := by simp [n71_tau]
        rw [hre, hnt]
        have e : Real.exp (0.053 / t) * Real.exp (Vcl / (16 * t)) ≤ X := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          rw [show 0.053 / t + Vcl / (16 * t) = (0.053 + Vcl / 16) / t by field_simp]
          exact div_le_div_of_nonneg_right (by linarith) ht.le
        calc ‖gc (-1) (n71_tau t σ)‖ * Real.exp (Vcl / (16 * t))
            ≤ |C1| * (1 / t) ^ 2 * Real.exp (0.053 / t) * Real.exp (Vcl / (16 * t)) := by
              gcongr
              refine hg.trans ?_
              rw [div_eq_mul_one_div C1, ← one_div_pow]
              gcongr; exact le_abs_self _
          _ = |C1| * (1 / t) ^ 2 * (Real.exp (0.053 / t) * Real.exp (Vcl / (16 * t))) := by
              ring
          _ ≤ |C1| * (1 / t) ^ 2 * X := by gcongr
    rw [norm_mul]
    have h0 : 0 ≤ |C1| * (1 / t) ^ 2 * X := by positivity
    calc ‖T‖ * ‖Y1‖ ≤ 1 * (|C1| * (1 / t) ^ 2 * X * (√224 - -√224)) :=
          mul_le_mul hT hb (norm_nonneg _) zero_le_one
      _ ≤ 1 * (|C1| * (1 / t) ^ 2 * X * 30) := by gcongr; linarith
      _ = 30 * |C1| * ((1 / t) ^ 2 * X) := by ring
  -- the identity
  set y := (1 - I) / 2 * (T * Ym)
  set y0 := (1 - I) / 2 * Sm
  set x := (-I) ^ n * (T * Yi)
  set x0 := (-I) ^ n * Mi
  have hsum : (2 * π : ℂ)⁻¹ *
      ((∫ θ in (-(√224 * t))..(√224 * t), n77_ab3_F t n θ) +
        (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n77_ab3_F t n θ) +
        (∫ θ in (π - √224 * t)..(π + √224 * t), n77_ab3_F t n θ) +
        ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n77_ab3_F t n θ) =
      T * Y1 + (-1) ^ n * (y + conj y) + (x + conj x) := by
    rw [e1, e2, e3, e4, mul_add, mul_add, mul_add, n77_ab3_T_eq, n77_ab3_T_eq, n77_ab3_T_eq,
      n77_ab3_T_eq]
    simp only [y, x, T, map_mul, Complex.conj_ofReal]
    ring
  have hre2 : ∀ z : ℂ, z + conj z = ((2 * z.re : ℝ) : ℂ) := fun z ↦ by
    apply Complex.ext <;> simp; ring
  have hmod : (((-1) ^ n * n77_ab3_W J n + n77_ab3_F4 n : ℝ) : ℂ) =
      (-1) ^ n * (y0 + conj y0) + (x0 + conj x0) := by
    rw [hre2, hre2]
    have hW : n77_ab3_W J n = 2 * y0.re := by
      simp only [n77_ab3_W, y0, Sm]
      rw [show (1 - I) * ((√(2 / √3) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range J, V190.bP j * z7_bess V211.A1 n j =
        2 * ((1 - I) / 2 * (((√(2 / √3) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range J, V190.bP j * z7_bess V211.A1 n j)) by ring]
      simp
    have hF : n77_ab3_F4 n = 2 * x0.re := rfl
    rw [hW, hF]; push_cast; ring
  have hid : (zf_g n : ℂ) - (((-1) ^ n * n77_ab3_W J n + n77_ab3_F4 n : ℝ) : ℂ) =
      ((zf_g n : ℂ) - (2 * π : ℂ)⁻¹ *
      ((∫ θ in (-(√224 * t))..(√224 * t), n77_ab3_F t n θ) +
        (∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n77_ab3_F t n θ) +
        (∫ θ in (π - √224 * t)..(π + √224 * t), n77_ab3_F t n θ) +
        ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n77_ab3_F t n θ)) +
      T * Y1 + (-1) ^ n * ((y + conj y) - (y0 + conj y0)) + ((x + conj x) - (x0 + conj x0)) := by
    rw [hsum, hmod]; ring
  -- the bounds
  have hy : ‖y - y0‖ ≤ |Cm| * ((1 / t) ^ km * X) := by
    have e : y - y0 = (1 - I) / 2 * (T * Ym - Sm) := by simp only [y, y0]; ring
    have h12 : ‖(1 - I) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
      refine (norm_sub_le _ _).trans ?_; simp; norm_num
    rw [e, norm_mul]
    calc ‖(1 - I) / 2‖ * ‖T * Ym - Sm‖ ≤ 1 * (Cm * (1 / t) ^ km * X) :=
          mul_le_mul h12 hmN (norm_nonneg _) zero_le_one
      _ ≤ |Cm| * ((1 / t) ^ km * X) := by
          rw [one_mul, mul_assoc]; gcongr; exact le_abs_self _
  have hx : ‖x - x0‖ ≤ Ki * U := by
    have e : x - x0 = (-I) ^ n * (T * Yi - Mi) := by simp only [x, x0]; ring
    rw [e, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    exact hiN
  have hX := hA0 t ht ht1
  have hX2 := hA2 t ht ht1
  have hXm := hAm t ht ht1
  rw [pow_zero, one_mul] at hX
  rw [hid]
  have hpm : ‖((-1 : ℂ)) ^ n‖ = 1 := by simp
  calc _ ≤ X + 30 * |C1| * ((1 / t) ^ 2 * X) + 2 * (|Cm| * ((1 / t) ^ km * X)) +
        2 * (Ki * U) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hsplit hY1)) ?_)) ?_)
        · rw [norm_mul, hpm, one_mul]
          exact (n77_ab3_add_conj_sub _ _).trans (by gcongr)
        · exact (n77_ab3_add_conj_sub _ _).trans (by gcongr)
    _ ≤ |A0| * U + 30 * |C1| * (|A2| * U) + 2 * (|Cm| * (|Am| * U)) + 2 * (Ki * U) := by
        have a0 : X ≤ |A0| * U := hX.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hU0)
        have a2 : (1 / t) ^ 2 * X ≤ |A2| * U :=
          hX2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hU0)
        have am : (1 / t) ^ km * X ≤ |Am| * U :=
          hXm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hU0)
        have c1 : 0 ≤ 30 * |C1| := by positivity
        have c2 : 0 ≤ |Cm| := abs_nonneg _
        have := mul_le_mul_of_nonneg_left a2 c1
        have := mul_le_mul_of_nonneg_left am c2
        linarith
    _ = _ := by ring

/-- **v285 Theorem 329** (asymptotic of `g(n)`, the coefficients of `G(−1; q) = v₅(q)`): with
`J = J(n) = ⌊√n/2⌋`, for large `n`,
`|g(n) − (−1)ⁿW̃_J(n) − F̃₄(n)| ≤ K·n^{−5/4}e^{√(Vn)/2}`,
`W̃_J(n) = Re[(1 − i)(2/√3)^{1/2}Σ_{j<J} β_jB_j(A₁, n)]` (`n77_ab3_W`) and
`F̃₄(n) = 2Re{i^{−n}[−ia₊B₀(iV/8, n) + a₋B₀(−iV/8, n)]}` (`n77_ab3_F4`).

Scope: `B_j(A, n) = (A/n)^{(j+1)/2}I_{j+1}(2√(An))` is taken as its power series
`Σ_m A^{m+j+1}nᵐ/(m!(m+j+1)!)` (`Z7.z7_bess`); `β_j = V190.bP j`, `ia₊ = N48.n48_dp227 0`,
`a₋ = N48.n48_dm227 0`. The second display of the theorem, the leading form
`F̃₄(n) = K₄n^{−3/4}e^w[…](1 + O(n^{−1/2}))`, is not formalised. The sector at `q = −1` is
bounded with exponent `0.1265` (that of v232 Theorem 243) instead of `0.12589`.
[formalises: v285 Theorem 329 (without the leading form of F4)] -/
theorem n77_ab3_T329 : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(zf_g n : ℝ) - ((-1) ^ n * n77_ab3_W (n71_f_J n) n + n77_ab3_F4 n)| ≤
      K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (√(Vcl * n) / 2)) := by
  obtain ⟨K, N, hK⟩ := n77_ab3_T329_t
  refine ⟨K * (Vcl / 16) ^ (5 / 4 : ℝ), max N 1, fun n hn ↦ ?_⟩
  have h := hK n (le_of_max_le_left hn)
  rw [n77_ab3_unit (le_of_max_le_right hn), N44.n44_wn] at h
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  linarith

end MockTheta.N77
