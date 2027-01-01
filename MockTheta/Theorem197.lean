module

public import MockTheta.Corollary73
public import MockTheta.Theorem198
public import MockTheta.LemmaP192a
import Mathlib.Tactic

/-!
# v190: Theorem 197, the parity term to every order

For every `J`: `OE(n) = M*(n) + (−1)ⁿW_J(n) + O(n^{−3/4−J/2}e^{√(Vn)})` with
`W_J(n) = Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} b_j𝔅_j(iV/2, n)]`.

By Theorem 195 (`theorem195`), `OE(n) = M*(n) + (−1)ⁿW*(n) + O(e^{0.912√n})` and
`W*(n) = Re[(t/2π)(1 + i)𝒥]`, `𝒥 = ∫_{−λ}^{λ} g_i(τ)e^{nτ}dσ` on `τ = t(1 + iσ)`, `t = t_n`.
Against the model `(2/√3)^{1/2}Σ_{j<J} b_je^{A₁/τ+nτ}τ^j`, `A₁ = iV/2`: for `σ ≤ 0` both are
`O(t^{−2}e^{3V/(8t)})` (Lemma P189 (b)); for `σ ≥ 0` the difference is
`(2/√3)^{1/2}e^{A₁/τ+nτ}ε` by Lemma P192 (a), with `|e^{A₁/τ+nτ}| ≤ e^{V/(2t)}e^{−(V/(64t))(σ−1)²}`,
so it contributes `O(t^{J+1/2}e^{V/(2t)})`; the model terms over the segment are the `𝔅_j` up to
`O(e^{0.75√(Vn)})` (Lemma P194 (b)).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-- `A₁ = iV/2`. -/
def AV : ℂ := I * (Vcl / 2 : ℝ)

lemma AV_div (τ : ℂ) : AV / τ = I * Vcl / (2 * τ) := by
  rw [AV]; push_cast; ring

/-- The integrand of `𝒥` minus the model, on `τ = t(1 + iσ)`. -/
def Dseg (J : ℕ) (t : ℝ) (n : ℕ) (σ : ℝ) : ℂ :=
  GJ t n σ - ((√(2 / √3) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range J, V190.bP j * bI AV n j ((t : ℂ) * (1 + σ * I))

lemma continuous_Dseg (J : ℕ) {t : ℝ} (ht : 0 < t) (n : ℕ) : Continuous (Dseg J t n) :=
  (continuous_gc_line (c := I) (by simp) ht n).sub (continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_bI_line AV n j ht)))

lemma norm_line_le {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ √15) :
    ‖(t : ℂ) * (1 + σ * I)‖ ≤ 5 * t := by
  have h15 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [mul_re, ofReal_re, add_re, one_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
    sub_zero, add_zero, mul_im, add_im, one_im, zero_add, zero_mul]
  rw [abs_of_pos ht, abs_mul, abs_of_pos ht]
  nlinarith [abs_nonneg σ]

lemma norm_bI_line {t σ : ℝ} (ht : 0 < t) {n : ℕ} (hn : (n : ℝ) * t ^ 2 = Vcl / 4) (j : ℕ) :
    ‖bI AV n j ((t : ℂ) * (1 + σ * I))‖ =
      Real.exp (Vcl * σ / (2 * t * (1 + σ ^ 2)) + Vcl / (4 * t)) *
        ‖(t : ℂ) * (1 + σ * I)‖ ^ j := by
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  rw [bI, norm_mul, norm_pow, Complex.norm_exp, add_re, AV_div, re_IV_div ht]
  congr 3
  rw [← hnt]; simp

/-- `Re(A₁/τ + nτ) ≤ V/(2t) − (V/(64t))(σ − 1)²` for `0 ≤ σ ≤ λ`. -/
lemma expo_seg {t σ : ℝ} (ht : 0 < t) (hσ : σ ^ 2 ≤ 15) :
    Vcl * σ / (2 * t * (1 + σ ^ 2)) + Vcl / (4 * t) ≤
      Vcl / (2 * t) - Vcl / (64 * t) * (σ - 1) ^ 2 := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hD : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have e : Vcl / (2 * t) - Vcl / (64 * t) * (σ - 1) ^ 2 -
      (Vcl * σ / (2 * t * (1 + σ ^ 2)) + Vcl / (4 * t)) =
      Vcl * (σ - 1) ^ 2 * (16 - (1 + σ ^ 2)) / (64 * t * (1 + σ ^ 2)) := by
    field_simp; ring
  have : 0 ≤ Vcl * (σ - 1) ^ 2 * (16 - (1 + σ ^ 2)) / (64 * t * (1 + σ ^ 2)) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  linarith

/-- `∫_0^λ e^{−c(σ−1)²}dσ ≤ √(π/c)`. -/
lemma gauss_shift {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : 0 ≤ L) :
    ∫ σ in (0 : ℝ)..L, Real.exp (-c * (σ - 1) ^ 2) ≤ √(π / c) := by
  have hi : Integrable fun σ : ℝ ↦ Real.exp (-c * (σ - 1) ^ 2) :=
    (integrable_exp_neg_mul_sq hc).comp_sub_right 1
  rw [intervalIntegral.integral_of_le hL, ← integral_gaussian c]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans
    (le_of_eq ?_)
  exact integral_sub_right_eq_self (fun σ ↦ Real.exp (-c * σ ^ 2)) 1

/-- The segment integral against the model: `O(t^J√t·e^{V/(2t)})`. -/
lemma seg_bound (J : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 20 → ∀ n : ℕ,
    (n : ℝ) * t ^ 2 = Vcl / 4 →
    ‖∫ σ in (-lamB)..lamB, Dseg J t n σ‖ ≤ K * (t ^ J * √t) * Real.exp (Vcl / (2 * t)) := by
  obtain ⟨Cb, hCb⟩ := V189.lemmaP189_b
  obtain ⟨Ca, hCa⟩ := V190.lemmaP192_a J
  have hV1 := Vcl_ge
  have hV : (0 : ℝ) < Vcl := by linarith
  have h15 : (2 : ℝ) ≤ √15 := Real.le_sqrt_of_sq_le (by norm_num)
  have h15' : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl : lamB = √15 := rfl
  set s : ℝ := √(2 / √3)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  set SB := ∑ j ∈ Finset.range J, ‖V190.bP j‖
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set Kn := (|Cb| + s * SB) * 4 * ((J + 3).factorial * (8 / Vcl) ^ (J + 3))
  set Kp := s * |Ca| * √(64 * π / Vcl)
  refine ⟨Kn + Kp, fun t ht ht20 n hn ↦ ?_⟩
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by field_simp; linarith
  have ht1 : t ≤ 1 := by linarith
  have hsqt : t ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hi : ∀ a b : ℝ, IntervalIntegrable (Dseg J t n) volume a b := fun a b ↦
    (continuous_Dseg J ht n).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _)]
  -- `σ ≤ 0`
  have hneg : ‖∫ σ in (-lamB)..0, Dseg J t n σ‖ ≤ Kn * (t ^ J * √t) * Real.exp (Vcl / (2 * t)) := by
    have hb : ∀ σ ∈ Ι (-lamB) 0, ‖Dseg J t n σ‖ ≤
        (|Cb| + s * SB) / t ^ 2 * Real.exp (3 * Vcl / (8 * t)) := by
      intro σ hσ
      rw [uIoc_of_le (by rw [hl]; linarith)] at hσ
      have hσ1 : -√15 ≤ σ := by have := hσ.1; rw [hl] at this; linarith
      have hσa : |σ| ≤ √15 := abs_le.2 ⟨hσ1, by linarith [hσ.2]⟩
      have hτ1 : ‖(t : ℂ) * (1 + σ * I)‖ ≤ 1 := (norm_line_le ht hσa).trans (by linarith)
      have h1 : ‖GJ t n σ‖ ≤ |Cb| / t ^ 2 * Real.exp (3 * Vcl / (8 * t)) := by
        rw [norm_GJ, hnt]
        calc ‖V189.gc I ((t : ℂ) * (1 + σ * I))‖ * Real.exp (Vcl / (4 * t))
            ≤ |Cb| / t ^ 2 * Real.exp (Vcl / (8 * t)) * Real.exp (Vcl / (4 * t)) := by
              gcongr
              refine (hCb t σ ht (by linarith) hσ1 hσ.2).trans ?_
              gcongr; exact le_abs_self Cb
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
      have h2 : ‖((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * bI AV n j
          ((t : ℂ) * (1 + σ * I))‖ ≤ s * SB * Real.exp (3 * Vcl / (8 * t)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_assoc]
        gcongr
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_bI_line ht hn]
        gcongr
        calc Real.exp (Vcl * σ / (2 * t * (1 + σ ^ 2)) + Vcl / (4 * t)) *
              ‖(t : ℂ) * (1 + σ * I)‖ ^ j ≤ Real.exp (3 * Vcl / (8 * t)) * 1 := by
              gcongr
              · have : Vcl * σ / (2 * t * (1 + σ ^ 2)) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by nlinarith [hσ.2]) (by positivity)
                have : Vcl / (4 * t) ≤ 3 * Vcl / (8 * t) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
                linarith
              · exact pow_le_one₀ (norm_nonneg _) hτ1
          _ = _ := mul_one _
      have ht2 : 1 ≤ 1 / t ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      rw [Dseg]
      refine (norm_sub_le _ _).trans ?_
      have : s * SB * Real.exp (3 * Vcl / (8 * t)) ≤
          s * SB / t ^ 2 * Real.exp (3 * Vcl / (8 * t)) := by
        rw [div_eq_mul_one_div (s * SB)]
        have : 0 ≤ s * SB * Real.exp (3 * Vcl / (8 * t)) := by positivity
        nlinarith
      calc _ ≤ |Cb| / t ^ 2 * Real.exp (3 * Vcl / (8 * t)) +
            s * SB / t ^ 2 * Real.exp (3 * Vcl / (8 * t)) := by linarith
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [show (0 : ℝ) - -lamB = lamB by ring, abs_of_pos (a := lamB) (by rw [hl]; positivity)]
    have he := V190.expNeg_le (c := Vcl / 8) (T := t) (by positivity) ht (J + 3)
    have e1 : Real.exp (3 * Vcl / (8 * t)) =
        Real.exp (-(Vcl / 8 / t)) * Real.exp (Vcl / (2 * t)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hl4 : lamB ≤ 4 := by rw [hl]; exact h15'
    have hK0 : 0 ≤ |Cb| + s * SB := by positivity
    calc (|Cb| + s * SB) / t ^ 2 * Real.exp (3 * Vcl / (8 * t)) * lamB
        ≤ (|Cb| + s * SB) / t ^ 2 * ((J + 3).factorial * (t / (Vcl / 8)) ^ (J + 3) *
            Real.exp (Vcl / (2 * t))) * 4 := by rw [e1]; gcongr; rw [hl]; positivity
      _ = Kn * (t ^ J * t) * Real.exp (Vcl / (2 * t)) := by
          simp only [Kn]; field_simp; ring
      _ ≤ Kn * (t ^ J * √t) * Real.exp (Vcl / (2 * t)) := by
          have : 0 ≤ Kn := by simp only [Kn]; positivity
          gcongr
  -- `σ ≥ 0`
  have hpos : ‖∫ σ in (0 : ℝ)..lamB, Dseg J t n σ‖ ≤
      Kp * (t ^ J * √t) * Real.exp (Vcl / (2 * t)) := by
    set c := Vcl / (64 * t)
    have hc : 0 < c := by positivity
    set g : ℝ → ℝ := fun σ ↦ s * |Ca| * t ^ J * Real.exp (Vcl / (2 * t)) *
      Real.exp (-c * (σ - 1) ^ 2)
    have hb : ∀ σ ∈ Ioc (0 : ℝ) lamB, ‖Dseg J t n σ‖ ≤ g σ := by
      intro σ hσ
      have hσ2 : σ ≤ √15 := hσ.2
      have hσsq : σ ^ 2 ≤ 15 := by
        have := mul_le_mul hσ2 hσ2 hσ.1.le (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt (by norm_num)] at this; nlinarith
      obtain ⟨ε, hε, he⟩ := hCa t σ ht ht20 hσ.1.le hσ2
      set τ : ℂ := (t : ℂ) * (1 + σ * I)
      have hsum : ∑ j ∈ Finset.range J, V190.bP j * bI AV n j τ =
          cexp (I * Vcl / (2 * τ)) * cexp (n * τ) * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [bI, AV_div, Complex.exp_add]; push_cast; ring
      have hD : Dseg J t n σ = ((s : ℝ) : ℂ) * cexp (I * Vcl / (2 * τ) + n * τ) * ε := by
        rw [Dseg, GJ, he, hsum, Complex.exp_add]; ring
      rw [hD, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Complex.norm_exp, add_re, re_IV_div ht]
      have h3 : (n * τ).re = Vcl / (4 * t) := by rw [← hnt]; simp [τ]
      rw [h3]
      have h4 := expo_seg ht hσsq
      have h5 : ‖ε‖ ≤ |Ca| * t ^ J := hε.trans (by gcongr; exact le_abs_self Ca)
      calc s * Real.exp (Vcl * σ / (2 * t * (1 + σ ^ 2)) + Vcl / (4 * t)) * ‖ε‖
          ≤ s * Real.exp (Vcl / (2 * t) - c * (σ - 1) ^ 2) * (|Ca| * t ^ J) := by gcongr
        _ = g σ := by
            simp only [g]; rw [sub_eq_add_neg, Real.exp_add]; ring_nf
    have hgc : Continuous g := by simp only [g]; fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le (by rw [hl]; positivity)
      (ae_of_all _ hb) (hgc.intervalIntegrable _ _)).trans ?_
    have hG := gauss_shift hc (L := lamB) (by rw [hl]; positivity)
    rw [show (fun σ ↦ g σ) = fun σ ↦ (s * |Ca| * t ^ J * Real.exp (Vcl / (2 * t))) *
      Real.exp (-c * (σ - 1) ^ 2) from rfl, intervalIntegral.integral_const_mul]
    have hsq : √(π / c) = √(64 * π / Vcl) * √t := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; simp only [c]; field_simp
    calc s * |Ca| * t ^ J * Real.exp (Vcl / (2 * t)) *
          ∫ σ in (0 : ℝ)..lamB, Real.exp (-c * (σ - 1) ^ 2)
        ≤ s * |Ca| * t ^ J * Real.exp (Vcl / (2 * t)) * √(π / c) := by gcongr
      _ = Kp * (t ^ J * √t) * Real.exp (Vcl / (2 * t)) := by rw [hsq]; simp only [Kp]; ring
  calc ‖(∫ σ in (-lamB)..0, Dseg J t n σ) + ∫ σ in (0 : ℝ)..lamB, Dseg J t n σ‖
      ≤ ‖∫ σ in (-lamB)..0, Dseg J t n σ‖ + ‖∫ σ in (0 : ℝ)..lamB, Dseg J t n σ‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

lemma tn_le_twentieth {n : ℝ} (hn : 200 ≤ n) : tn Vcl n ≤ 1 / 20 := by
  have hV := Vcl_le
  have hn0 : 0 < n := by linarith
  rw [tn, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
  nlinarith

/-- `e^{a√(Vn)} ≤ C·n^p·e^{√(Vn)}` from `n^{−p} ≤ C·e^{(1−a)√n}`. -/
lemma absorb_exp {a p C x n : ℝ} (hn : 1 ≤ n) (hx : √n ≤ x) (ha : a ≤ 1)
    (hC : n ^ (-p) ≤ C * Real.exp ((1 - a) * √n)) :
    Real.exp (a * x) ≤ C * n ^ p * Real.exp x := by
  have hn0 : 0 < n := by linarith
  have hp : n ^ p * n ^ (-p) = 1 := by
    rw [← Real.rpow_add hn0]; simp
  have h1 : Real.exp ((1 - a) * √n) * Real.exp (a * x) ≤ Real.exp x := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  have hnp : 0 < n ^ p := Real.rpow_pos_of_pos hn0 p
  calc Real.exp (a * x) = n ^ p * n ^ (-p) * Real.exp (a * x) := by rw [hp, one_mul]
    _ ≤ n ^ p * (C * Real.exp ((1 - a) * √n)) * Real.exp (a * x) := by gcongr
    _ = C * n ^ p * (Real.exp ((1 - a) * √n) * Real.exp (a * x)) := by ring
    _ ≤ C * n ^ p * Real.exp x := by
        have hC0 : 0 ≤ C := by
          have := (Real.rpow_pos_of_pos hn0 (-p)).le.trans hC
          exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
        gcongr

/-- **Theorem 197** of v190.

[formalises: v190 Theorem 197]

Scope: for every `J`, with `OE` the coefficients of `𝒪(q)` (`V189.OE`, Theorem 195),
`M*(n)` the arc integral at `q = 1` (`Mstar`, Theorem 221) and
`W_J(n) = Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} b_j𝔅_j(iV/2, n)]` (`WJ`), `𝔅_j` the circle integral of
Theorem 221 (not the Bessel series), `b_j` the coefficients of Lemma P192 (a) (`V190.bP`):
`|OE(n) − M*(n) − (−1)ⁿW_J(n)| ≤ C·n^{−3/4−J/2}·e^{√(Vn)}` for `n ≥ N`. The proof is the text's:
Theorem 195, the segment split at `σ = 0` (Lemma P189 (b) for `σ ≤ 0`, Lemma P192 (a) and a
Gaussian integral for `σ ≥ 0`, `seg_bound`), and Lemma P194 (b) for the model terms, with the
exponents `0.75` and `0.912` absorbed. -/
theorem theorem197 (J : ℕ) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (WJ V190.bP J n : ℂ)‖ ≤
      C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n)) := by
  obtain ⟨-, ⟨C5, N5, h5⟩, -⟩ := theorem195
  obtain ⟨K, hK⟩ := seg_bound J
  set p : ℝ := -(3 / 4) - J / 2 with hpdef
  obtain ⟨Ca, hCa0, hCa⟩ := rpow_le_exp_sqrt (δ := 1 - 0.912) (by norm_num) (-p)
  obtain ⟨Cb, hCb0, hCb⟩ := rpow_le_exp_sqrt (δ := 1 - 0.75) (by norm_num) (-p)
  set s : ℝ := √(2 / √3)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  set S := ∑ j ∈ Finset.range J, ‖V190.bP j‖ * 4 ^ (j + 1)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hV1 := Vcl_ge
  have hV2 := Vcl_le
  have hV : (0 : ℝ) < Vcl := by linarith
  refine ⟨|C5| * Ca + 2 * (|K| / (2 * π) + s * S * Cb), max N5 200, fun n hn ↦ ?_⟩
  have hn5 : N5 ≤ n := le_trans (le_max_left _ _) hn
  have hn200 : (200 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hnN : 1 ≤ n := by exact_mod_cast hn1
  set t := tn Vcl n with htdef
  have ht : 0 < t := tn_pos hV hn0
  have ht20 : t ≤ 1 / 20 := tn_le_twentieth hn200
  have htn : (n : ℝ) * t ^ 2 = Vcl / 4 := tn_sq hV hn0
  have hsq : √(n : ℝ) ≤ √(Vcl * n) :=
    Real.sqrt_le_sqrt (by nlinarith)
  set x := √(Vcl * (n : ℝ))
  have hxt : x = Vcl / (2 * t) := sqrt_Vn hV hn0
  -- `W* − W_J`
  set Ij : ℕ → ℂ := fun j ↦ ∫ σ in (-lamB)..lamB, bI AV n j ((t : ℂ) * (1 + σ * I))
  set Ej : ℕ → ℂ := fun j ↦ ((t / (2 * π) : ℝ) : ℂ) * Ij j - Bj (I * (Vcl / 2 : ℝ)) n j
  have hEj : ∀ j, ‖Ej j‖ ≤ 4 ^ (j + 1) * Real.exp (0.75 * x) := fun j ↦ by
    have h : ‖(2 * π * I)⁻¹ * (Ij j * ((t : ℂ) * I)) - Bj (I * (Vcl / 2 : ℝ)) n j‖ ≤
        4 ^ (j + 1) * Real.exp (0.75 * x) := by
      have := lemmaP194_b j hnN
      rwa [intervalIntegral.integral_mul_const] at this
    have e : (2 * π * I)⁻¹ * (Ij j * ((t : ℂ) * I)) = ((t / (2 * π) : ℝ) : ℂ) * Ij j := by
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp
    rw [e] at h
    exact h
  set Dint := ∫ σ in (-lamB)..lamB, Dseg J t n σ
  have hDint : Dint = Jint t n - ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Ij j := by
    have hc : IntervalIntegrable (GJ t n) volume (-lamB) lamB :=
      (continuous_gc_line (c := I) (by simp) ht n).intervalIntegrable _ _
    have hb : ∀ j, IntervalIntegrable (fun σ : ℝ ↦ V190.bP j * bI AV n j
        ((t : ℂ) * (1 + σ * I))) volume (-lamB) lamB := fun j ↦
      (continuous_const.mul (continuous_bI_line AV n j ht)).intervalIntegrable _ _
    have hsum : IntervalIntegrable (fun σ : ℝ ↦ ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J,
        V190.bP j * bI AV n j ((t : ℂ) * (1 + σ * I))) volume (-lamB) lamB :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_bI_line AV n j ht))).intervalIntegrable _ _
    simp only [Dint, Dseg]
    rw [intervalIntegral.integral_sub hc hsum, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun j _ ↦ hb j]
    simp only [intervalIntegral.integral_const_mul, Ij]
    rfl
  have hWJ : (Wstar Vcl n : ℂ) - (WJ V190.bP J n : ℂ) =
      (((((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * Jint t n)) -
        (1 + I) * ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J,
          V190.bP j * Bj (I * (Vcl / 2 : ℝ)) n j).re : ℂ) := by
    rw [Wstar_eq hV (by exact_mod_cast hnN), WJ, ← htdef, Complex.sub_re]; push_cast; ring
  have hkey : ((t / (2 * π) : ℝ) : ℂ) * ((1 + I) * Jint t n) -
      (1 + I) * ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Bj (I * (Vcl / 2 : ℝ)) n j =
      (1 + I) * (((t / (2 * π) : ℝ) : ℂ) * Dint +
        ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Ej j) := by
    rw [hDint]
    have e : ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Ej j =
        ((t / (2 * π) : ℝ) : ℂ) * (((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Ij j) -
          ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * Bj (I * (Vcl / 2 : ℝ)) n j := by
      simp only [Ej]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]; ring
  have hseg := hK t ht ht20 n htn
  rw [← hxt] at hseg
  have hW : ‖(Wstar Vcl n : ℂ) - (WJ V190.bP J n : ℂ)‖ ≤
      2 * (t / (2 * π) * (|K| * (t ^ J * √t) * Real.exp x) + s * (S * Real.exp (0.75 * x))) := by
    rw [hWJ, Complex.norm_real, Real.norm_eq_abs, hkey]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h1I : ‖(1 : ℂ) + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    have hin : ‖((t / (2 * π) : ℝ) : ℂ) * Dint + ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J,
        V190.bP j * Ej j‖ ≤ t / (2 * π) * (|K| * (t ^ J * √t) * Real.exp x) +
          s * (S * Real.exp (0.75 * x)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact hseg.trans (by gcongr; exact le_abs_self K)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        gcongr
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, mul_assoc]
        gcongr
        exact hEj j
    exact mul_le_mul h1I hin (norm_nonneg _) (by norm_num)
  -- the powers
  have htp : t ^ (J + 1) * √t ≤ (n : ℝ) ^ p :=
    pow_tail_le ht hn0 (tn_le_inv_sqrt (by linarith) hn0) J
  have hseg' : t / (2 * π) * (|K| * (t ^ J * √t) * Real.exp x) ≤
      |K| / (2 * π) * (n : ℝ) ^ p * Real.exp x := by
    calc t / (2 * π) * (|K| * (t ^ J * √t) * Real.exp x) =
        |K| / (2 * π) * (t ^ (J + 1) * √t) * Real.exp x := by ring
      _ ≤ _ := by gcongr
  have h75 := absorb_exp (a := 0.75) hn1 hsq (by norm_num) (hCb n hn1)
  have h912 := absorb_exp (a := 0.912) hn1 hsq (by norm_num) (hCa n hn1)
  have h912' : Real.exp (0.912 * √(n : ℝ)) ≤ Ca * (n : ℝ) ^ p * Real.exp x := by
    refine (Real.exp_le_exp.2 ?_).trans h912
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h5n := h5 n hn5
  have hnp : 0 ≤ (n : ℝ) ^ p := (Real.rpow_pos_of_pos hn0 p).le
  have hsplit : (V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (WJ V190.bP J n : ℂ) =
      ((V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n) +
        (-1) ^ n * ((Wstar Vcl n : ℂ) - (WJ V190.bP J n : ℂ)) := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hC5 : C5 * Real.exp (0.912 * √(n : ℝ)) ≤ |C5| * (Ca * (n : ℝ) ^ p * Real.exp x) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C5) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h912' (abs_nonneg _))
  have hmod : s * (S * Real.exp (0.75 * x)) ≤ s * S * Cb * (n : ℝ) ^ p * Real.exp x := by
    calc s * (S * Real.exp (0.75 * x)) ≤ s * (S * (Cb * (n : ℝ) ^ p * Real.exp x)) := by
          gcongr
      _ = _ := by ring
  have hfin : ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n‖ +
      ‖(Wstar Vcl n : ℂ) - (WJ V190.bP J n : ℂ)‖ ≤
      |C5| * (Ca * (n : ℝ) ^ p * Real.exp x) +
        2 * (|K| / (2 * π) * (n : ℝ) ^ p * Real.exp x + s * S * Cb * (n : ℝ) ^ p * Real.exp x) :=
    add_le_add (h5n.trans hC5) (hW.trans (by gcongr))
  refine hfin.trans (le_of_eq ?_)
  ring

/-- Theorem 197 in the form of the hypothesis `Hyp197` of Corollary 73. -/
theorem hyp197 : Hyp197 (fun n ↦ (V189.OE n : ℝ)) V190.bP :=
  ⟨isOE_OE, fun J _ ↦ by simpa using theorem197 J⟩

end MockTheta.V210
