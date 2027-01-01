module

public import MockTheta.N71A2P267
public import MockTheta.N52CBP283
public import MockTheta.N48T227
public import MockTheta.N48T229
public import MockTheta.N71FMinusPt
public import MockTheta.N71DT230cd
public import MockTheta.N75B2Defs
import Mathlib.Tactic

/-!
# v223 Corollary 89: the side where the exponential is small, with Lemma P283

Lemma P283 of v223 (`N52.n52_cb_P283`, the constant `0.0265`) in the place of Lemma P266 of v217
(`0.035`) in three proofs:

* (a) the proof of Lemma P267 (b) of v217 (`N71.n71_a2_P267b2`): `|g_i(τ)| ≤ C·t^{−2}e^{0.0265/t}`
  for `−Λ ≤ σ ≤ 0`, and by conjugation `|g_{−i}(τ)| ≤ C·t^{−2}e^{0.0265/t}` for `0 ≤ σ ≤ Λ`;
* (b) the proofs of Lemma P259 (b) of v215 and Lemma P263 (b) of v216 (`N48.n48_P259b`,
  `N48.n48_P263b`, with `Φ⁽²⁾_i(u) = Φ_i(2u)/4`, `Φ⁽³⁾_i(u) = Φ_i(3u)/9`), and then those of
  Theorems 227, 229 (`N44.n44_T227`, `N44.n44_T229`, generalised here to any exponent `e`):
  the error terms `𝔈` are `O(t^{−C}e^{0.0265/(4t)})` and `O(t^{−C}e^{0.0265/(9t)})`;
* (c) with `|θ₄(−e^{−τ})| = |θ₃(e^{−τ})| ≤ 4√π/t` (Lemma P198): on the arc `|σ| ≤ Λ` at
  `q = −1`, `|θ₃(e^{−τ})g_{∓i}(τ)|e^{V/(36t)} ≤ C·t^{−3}e^{(V/36 + 0.0265)/t}`, and
  `V/36 + 0.0265 < V/18`.
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.V216 MockTheta.N44 MockTheta.N48
  MockTheta.N71 MockTheta.N52

/-! ### (a): `g_{±i}` -/

/-- Lemma P267 (b) of v217 for `−Λ ≤ σ ≤ 0` with Lemma P283: `|g_i(τ)| ≤ C·t^{−2}e^{0.0265/t}`. -/
theorem n75_b1_gI_le (Λ : ℝ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → -Λ ≤ σ → σ ≤ 0 →
    ‖gc I (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.0265 / t) := by
  set D : ℝ := (1 + Λ ^ 2) / 2
  have hD : 0 < D := by positivity
  set A : ℝ := 0.11 + Λ * V210.Vcl / 2
  obtain ⟨C, hC⟩ := n71_a2_star_bound Λ (κ := 3 / 16 / D) (K := A / D) (by positivity)
  refine ⟨C, fun t σ ht ht2 hσ1 hσ2 ↦ ?_⟩
  have hσ : |σ| ≤ Λ := abs_le.2 ⟨hσ1, by linarith⟩
  refine hC I t σ 0.0265 (by simp) ht ht2 hσ fun v ↦ ?_
  change ((PhiI v) / _).re ≤ _
  rw [re_div_sector _ ht]
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  have hdD : t * (1 + σ ^ 2) ≤ D := by simp only [D]; nlinarith
  have hb := n52_cb_P283 v (-σ) (by linarith)
  have hE : (PhiI v).re + σ * (PhiI v).im ≤ 0.0265 * (1 + σ ^ 2) := by
    rw [neg_sq] at hb; linarith
  obtain ⟨hre, -, hIm, -⟩ := lemmaP187_a
  have hr := hre v
  obtain ⟨-, him⟩ := hIm v
  have hl := (abs_le.1 him).1
  have hG : (PhiI v).re + σ * (PhiI v).im ≤ A - 3 / 16 * v ^ 2 := by
    have hp := Real.pi_lt_d4
    have h1 : -(3 / 8) * (v + π / 6) ^ 2 ≤ -(3 / 16) * v ^ 2 + (3 / 8) * (π / 6) ^ 2 := by
      nlinarith [sq_nonneg (v + 2 * (π / 6))]
    have h2 : σ * (PhiI v).im ≤ -σ * (V210.Vcl / 2) := by nlinarith
    have h3 : -σ * (V210.Vcl / 2) ≤ Λ * V210.Vcl / 2 := by
      have := V210.Vcl_ge; nlinarith
    have h4 : (3 / 8) * (π / 6) ^ 2 ≤ 0.11 := by nlinarith [Real.pi_pos]
    simp only [A]; linarith
  exact n71_a2_split ht (by positivity) hdD (by norm_num) hE hG

/-- **Corollary 89 (a)** of v223: for every `Λ` there is `C` such that for `0 < t ≤ ½`:
`|g_i(τ)| ≤ C·t^{−2}·e^{0.0265/t}` for `−Λ ≤ σ ≤ 0`, and `|g_{−i}(τ)| ≤ C·t^{−2}·e^{0.0265/t}` for
`0 ≤ σ ≤ Λ` (`τ = t(1 + iσ)`).

Scope: `g_{±i} = gc (±i)` (the series), `t₀ = ½`, the power `t^{−2}` (the text: `t^{−C}`); the proof
is that of the text (Lemma P267 (b) of v217 with Lemma P283, and `g_{−i}(τ) = conj g_i(τ̄)`).
[formalises: v223 Corollary 89 (a)] -/
theorem n75_b1_C89a (Λ : ℝ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 →
    (-Λ ≤ σ → σ ≤ 0 → ‖gc I (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.0265 / t)) ∧
    (0 ≤ σ → σ ≤ Λ → ‖gc (-I) (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.0265 / t)) := by
  obtain ⟨C, hC⟩ := n75_b1_gI_le Λ
  refine ⟨C, fun t σ ht ht2 ↦ ⟨hC t σ ht ht2, fun h0 h1 ↦ ?_⟩⟩
  have hgm : gc (-I) (n71_tau t σ) = starRingEnd ℂ (gc I (n71_tau t (-σ))) := by
    rw [← gc_conj, Complex.conj_I, ← n71_d_conj_tau, Complex.conj_conj]
  rw [hgm, Complex.norm_conj]
  exact hC t (-σ) ht ht2 (by linarith) (by linarith)

/-! ### (b): the error terms of Theorems 227 and 229 -/

lemma n75_b1_P283_two (x s : ℝ) (hs : 0 ≤ s) :
    (n48_Phi 2 I x).re - s * (n48_Phi 2 I x).im ≤ (1 + s ^ 2) * (0.0265 / 4) := by
  have := n52_cb_P283 (2 * x) s hs
  rw [n48_bPhi_I2_real, Complex.div_ofNat_re, Complex.div_ofNat_im]
  nlinarith

lemma n75_b1_P283_three (x s : ℝ) (hs : 0 ≤ s) :
    (n48_Phi 3 I x).re - s * (n48_Phi 3 I x).im ≤ (1 + s ^ 2) * (0.0265 / 9) := by
  have := n52_cb_P283 (3 * x) s hs
  rw [n48_bPhi_I3_real, Complex.div_ofNat_re, Complex.div_ofNat_im]
  nlinarith

/-- Lemma P259 (b) of v215 with Lemma P283: `|G_{±z}(τ)| ≤ C·t^{−C}e^{0.0265/(4t)}`. -/
theorem n75_b1_G259 : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
    ‖Gx (-1) zq (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 4 / t) ∧
    ‖Gx (-1) (-zq) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 4 / t) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 2) two_pos n48_prim_neg_one
    (by norm_num) (κ := 3 / 128) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, fun t σ ht htt h1 h2 ↦ ?_⟩
  have hσ : |σ| ≤ √15 := abs_le.2 ⟨h1, by linarith [Real.sqrt_nonneg 15]⟩
  have hσ2 := n48_bsigma hσ
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  obtain ⟨hre, -, hIm, -⟩ := n48_P258a
  have key : ∀ c : ℂ, c ^ 2 = I → ‖c‖ = 1 → ‖Gx (-1) c (n44_tau t σ)‖ ≤
      max C p * t ^ (-max C p) * Real.exp (0.0265 / 4 / t) := fun c hc2 hc ↦ by
    refine (hS c t σ (0.0265 / 4) hc ht htt hσ fun x ↦ ?_).trans
      (n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity))
    rw [hc2, n48_bre_div _ ht]
    have hb := n75_b1_P283_two x (-σ) (by linarith)
    rw [neg_sq] at hb
    have hl := (abs_le.1 (hIm x).2).1
    have hr := hre x
    have hX : (n48_Phi 2 I x).re + σ * (n48_Phi 2 I x).im ≤ -(3 / 16) * x ^ 2 + 1 := by
      have e1 : -(3 / 8) * (x + π / 12) ^ 2 ≤ -(3 / 16) * x ^ 2 + (3 / 8) * (π / 12) ^ 2 := by
        nlinarith [sq_nonneg (x + 2 * (π / 12))]
      have e2 : σ * (n48_Phi 2 I x).im ≤ -σ * (V210.Vcl / 8) := by nlinarith
      have e3 : -σ * (V210.Vcl / 8) ≤ 0.5 := by nlinarith
      have e4 : (3 / 8) * (π / 12) ^ 2 ≤ 0.1 := by nlinarith [Real.pi_pos]
      linarith
    have := n48_bExpo (x := x) (E := 0.0265 / 4) ht (by linarith) hσ2 (by norm_num)
      (by rw [show (n48_Phi 2 I x).re + σ * (n48_Phi 2 I x).im = (n48_Phi 2 I x).re -
        -σ * (n48_Phi 2 I x).im by ring]; exact hb.trans_eq (by ring)) hX
    linarith
  exact ⟨key zq zq_sq norm_zq, key (-zq) (by rw [neg_sq, zq_sq]) (by rw [norm_neg, norm_zq])⟩

/-- Lemma P263 (b) of v216 with Lemma P283, for one `ξ`: exponent `0.0265/(9t)`. -/
lemma n75_b1_G263_one {ξ : ℂ} (hP : n48_Prim 3 ξ) (hξ : ξ ^ 3 = 1) (hξn : ‖ξ‖ = 1) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    -√15 ≤ σ → σ ≤ 0 →
    ‖Gx ξ (-I * ξ ^ k) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 9 / t) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 3) three_pos hP hξ
    (κ := 3 / 128) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, ht₀2, hC.trans (le_max_left _ _), fun k t σ ht htt h1 h2 ↦ ?_⟩
  have hσ : |σ| ≤ √15 := abs_le.2 ⟨h1, by linarith [Real.sqrt_nonneg 15]⟩
  have hσ2 := n48_bsigma hσ
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  obtain ⟨hre, -, hIm, -, -, -, -, -⟩ := n48_P262a
  refine (hS _ t σ (0.0265 / 9) (n48_bc_norm hξn k) ht htt hσ fun x ↦ ?_).trans
    (n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity))
  rw [n48_bc_cube hξ k, n48_bre_div _ ht]
  have hb := n75_b1_P283_three x (-σ) (by linarith)
  rw [neg_sq] at hb
  have hl := (abs_le.1 (hIm x).2).1
  have hr := hre x
  have hX : (n48_Phi 3 I x).re + σ * (n48_Phi 3 I x).im ≤ -(3 / 16) * x ^ 2 + 1 := by
    have e1 : -(3 / 8) * (x + π / 18) ^ 2 ≤ -(3 / 16) * x ^ 2 + (3 / 8) * (π / 18) ^ 2 := by
      nlinarith [sq_nonneg (x + 2 * (π / 18))]
    have e2 : σ * (n48_Phi 3 I x).im ≤ -σ * (V210.Vcl / 18) := by nlinarith
    have e3 : -σ * (V210.Vcl / 18) ≤ 0.5 := by nlinarith
    have e4 : (3 / 8) * (π / 18) ^ 2 ≤ 0.1 := by nlinarith [Real.pi_pos]
    linarith
  have := n48_bExpo (x := x) (E := 0.0265 / 9) ht (by linarith) hσ2 (by norm_num)
    (by rw [show (n48_Phi 3 I x).re + σ * (n48_Phi 3 I x).im = (n48_Phi 3 I x).re -
      -σ * (n48_Phi 3 I x).im by ring]; exact hb.trans_eq (by ring)) hX
  linarith

/-- Lemma P263 (b) of v216 with Lemma P283: the six functions, exponent `0.0265/(9t)`. -/
theorem n75_b1_G263 : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    -√15 ≤ σ → σ ≤ 0 →
    ‖Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 9 / t) ∧
    ‖Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ)‖ ≤
      C * t ^ (-C) * Real.exp (0.0265 / 9 / t) := by
  obtain ⟨t₁, C₁, ht₁, ht₁2, hC₁, h1⟩ := n75_b1_G263_one n48_prim_om V216.om_cube V216.norm_om
  obtain ⟨t₂, C₂, ht₂, ht₂2, hC₂, h2⟩ :=
    n75_b1_G263_one n48_prim_om2 n48_bom2_cube n48_bnorm_om2
  refine ⟨min t₁ t₂, max C₁ C₂, lt_min ht₁ ht₂, fun k t σ ht htt hσ1 hσ2 ↦ ⟨?_, ?_⟩⟩
  · have : t ≤ 1 := by linarith [min_le_left t₁ t₂]
    exact (h1 k t σ ht (htt.trans (min_le_left _ _)) hσ1 hσ2).trans
      (n48_bMono ht this hC₁ (le_max_left _ _) (Real.exp_pos _).le)
  · have : t ≤ 1 := by linarith [min_le_right t₁ t₂]
    exact (h2 k t σ ht (htt.trans (min_le_right _ _)) hσ1 hσ2).trans
      (n48_bMono ht this hC₂ (le_max_right _ _) (Real.exp_pos _).le)

/-- Theorem 227 of v215 (parts (a), (b)) for any exponent `e` of the error term: the proof of
`N44.n44_T227` with the bound of Lemma P259 (b) as `e^{e/t}`. -/
theorem n75_b1_T227e {bp bm : ℕ → ℂ} (Ha : n44_Hyp259a bp bm) {e : ℝ}
    (Hb : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
      ‖Gx (-1) zq (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t) ∧
      ‖Gx (-1) (-zq) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t)) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n44_dp bp bm j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (e / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_dm bp bm j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (e / t))) := by
  intro J hJ
  obtain ⟨t₁, C₁, ht₁, h₁⟩ := Ha J hJ
  obtain ⟨t₂, C₂, ht₂, h₂⟩ := Hb
  set cp := n44_cc n44_w6
  set cm := n44_cc (-n44_w6)
  set A := (‖cp‖ + ‖cm‖) * |C₁|
  set D := max A |C₂|
  refine ⟨min (min t₁ t₂) 1, D, lt_min (lt_min ht₁ ht₂) one_pos, fun t σ ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htt₁ : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₂ : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hAD : A ≤ D := le_max_left _ _
  have hCD : |C₂| ≤ D := le_max_right _ _
  have hA0 : 0 ≤ A := by positivity
  have hE : ∀ x y : ℂ, ‖x‖ ≤ C₂ * t ^ (-C₂) * Real.exp (e / t) →
      ‖y‖ ≤ C₂ * t ^ (-C₂) * Real.exp (e / t) →
      ‖(x + y) / 2‖ ≤ D * t ^ (-D) * Real.exp (e / t) := fun x y hx hy ↦ by
    have hm := mul_le_mul_of_nonneg_right (n44_rpow_mono ht ht1 hCD)
      (Real.exp_pos (e / t)).le
    rw [norm_div, RCLike.norm_ofNat]
    have := norm_add_le x y
    linarith
  have hε : ∀ εp εm : ℂ, ‖εp‖ ≤ C₁ * ‖n44_tau t σ‖ ^ J → ‖εm‖ ≤ C₁ * ‖n44_tau t σ‖ ^ J →
      ‖cp * εp + cm * εm‖ ≤ D * ‖n44_tau t σ‖ ^ J := fun εp εm hp hm ↦ by
    have h0 : 0 ≤ ‖n44_tau t σ‖ ^ J := by positivity
    have hp' : ‖εp‖ ≤ |C₁| * ‖n44_tau t σ‖ ^ J :=
      hp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    have hm' : ‖εm‖ ≤ |C₁| * ‖n44_tau t σ‖ ^ J :=
      hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    calc ‖cp * εp + cm * εm‖ ≤ ‖cp‖ * ‖εp‖ + ‖cm‖ * ‖εm‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖cp‖ * (|C₁| * ‖n44_tau t σ‖ ^ J) + ‖cm‖ * (|C₁| * ‖n44_tau t σ‖ ^ J) :=
          add_le_add (mul_le_mul_of_nonneg_left hp' (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hm' (norm_nonneg _))
      _ = A * ‖n44_tau t σ‖ ^ J := by ring
      _ ≤ D * ‖n44_tau t σ‖ ^ J := mul_le_mul_of_nonneg_right hAD h0
  have hnt : ‖n44_tau t (-σ)‖ = ‖n44_tau t σ‖ := by rw [← n44_conj_tau, Complex.norm_conj]
  constructor
  · intro h0 hl
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ := h₁ t σ ht htt₁ h0 hl
    obtain ⟨b1, b2⟩ := h₂ t (-σ) ht htt₂ (by linarith) (by linarith)
    refine ⟨zq / 2 * (cp * εp - cm * εm), (starRingEnd ℂ (Gx (-1) (-zq) (n44_tau t (-σ))) +
      starRingEnd ℂ (Gx (-1) zq (n44_tau t (-σ)))) / 2, ?_, ?_, ?_⟩
    · rw [n44_oe_split ht, hp, hm, n44_sum_dp]; ring
    · rw [norm_mul, norm_div, norm_zq, RCLike.norm_ofNat, sub_eq_add_neg, ← neg_mul]
      have := hε εp (-εm) hεp (by rwa [norm_neg])
      rw [show cp * εp + -cm * εm = cp * εp + cm * -εm by ring]
      nlinarith [norm_nonneg (cp * εp + cm * -εm)]
    · exact hE _ _ (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj])
  · intro hl h0
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ := h₁ t (-σ) ht htt₁ (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := h₂ t σ ht htt₂ hl h0
    rw [hnt] at hεp hεm
    refine ⟨starRingEnd ℂ (cp * εp + cm * εm) / 2,
      zq / 2 * (Gx (-1) zq (n44_tau t σ) - Gx (-1) (-zq) (n44_tau t σ)), ?_, ?_, ?_⟩
    · rw [n44_oe_split ht, hp, hm, n44_sum_dm, ← n44_conj_exp_tau]
      simp only [map_add, map_mul]; ring
    · rw [norm_div, Complex.norm_conj, RCLike.norm_ofNat]
      have := hε εp εm hεp hεm
      nlinarith [norm_nonneg (cp * εp + cm * εm)]
    · rw [show zq / 2 * (Gx (-1) zq (n44_tau t σ) - Gx (-1) (-zq) (n44_tau t σ)) =
        (zq * Gx (-1) zq (n44_tau t σ) + (-zq) * Gx (-1) (-zq) (n44_tau t σ)) / 2 by ring]
      exact hE _ _ (by rw [norm_mul, norm_zq, one_mul]; exact b1)
        (by rw [norm_mul, norm_neg, norm_zq, one_mul]; exact b2)

/-- Lemma P263 of v216 (as `N44.n44_Hyp263`) with the bound of (b) as `e^{e/t}`. -/
def n75_b1_Hyp263e (e : ℝ) (ccp : Fin 3 → ℂ) (bp : Fin 3 → ℕ → ℂ) (ccm : Fin 3 → ℂ)
    (bm : Fin 3 → ℕ → ℂ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    (0 ≤ σ → σ ≤ √15 →
      (∃ ε : ℂ, Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ) = cexp (I * Vcl / (18 * n44_tau t σ)) *
        ccp k * (∑ j ∈ range J, bp k j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
      (∃ ε : ℂ, Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ) =
        cexp (I * Vcl / (18 * n44_tau t σ)) * ccm k *
          (∑ j ∈ range J, bm k j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J)) ∧
    (-√15 ≤ σ → σ ≤ 0 →
      ‖Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t) ∧
      ‖Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ)‖ ≤
        C * t ^ (-C) * Real.exp (e / t))

lemma n75_b1_hyp263e_of {ccp ccm : Fin 3 → ℂ} {bp bm : Fin 3 → ℕ → ℂ}
    (H : n44_Hyp263 ccp bp ccm bm) {e : ℝ}
    (Hb : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
      ‖Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t) ∧
      ‖Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t)) :
    n75_b1_Hyp263e e ccp bp ccm bm := by
  intro J hJ
  obtain ⟨t₀, C, ht₀, h⟩ := H J hJ
  obtain ⟨t₁, C₁, ht₁, hb⟩ := Hb
  refine ⟨min (min t₀ t₁) 1, max |C| |C₁|, by positivity, fun k t σ ht htt ↦
    ⟨fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩⟩
  · obtain ⟨⟨ε, he, hε⟩, ⟨ε2, he2, hε2⟩⟩ :=
      (h k t σ ht (htt.trans ((min_le_left _ _).trans (min_le_left _ _)))).1 h0 h1
    have hD : C ≤ max |C| |C₁| := (le_abs_self _).trans (le_max_left _ _)
    exact ⟨⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩,
      ⟨ε2, he2, hε2.trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩⟩
  · have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
    obtain ⟨b1, b2⟩ := hb k t σ ht (htt.trans ((min_le_left _ _).trans (min_le_right _ _))) h0 h1
    have hm := n44_rpow_mono ht ht1 (le_max_right |C| |C₁|)
    have he := (Real.exp_pos (e / t)).le
    exact ⟨b1.trans (mul_le_mul_of_nonneg_right hm he),
      b2.trans (mul_le_mul_of_nonneg_right hm he)⟩

/-- Theorem 229 of v216 (parts (a), (b)) for any exponent `e` of the error term: the proof of
`N44.n44_T229` with the hypothesis `n75_b1_Hyp263e`. -/
theorem n75_b1_T229e {ccp ccm : Fin 3 → ℂ} {bp bm : Fin 3 → ℕ → ℂ} {e : ℝ}
    (H : n75_b1_Hyp263e e ccp bp ccm bm) :
    ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6p ccp bp j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (e / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6m ccm bm j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (e / t)) := by
  obtain ⟨hp1, hm1⟩ := n44_norm_half_pm
  have hsum_p : ∀ (J : ℕ) (τ : ℂ), ∑ j ∈ range J, n44_d6p ccp bp j * τ ^ j =
      (1 - I) / 2 * ∑ j ∈ range J, (∑ k, a6 k * ccp k * bp k j) * τ ^ j := fun J τ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [n44_d6p]; ring
  have hsum_m : ∀ (J : ℕ) (τ : ℂ), ∑ j ∈ range J, n44_d6m ccm bm j * τ ^ j =
      (1 + I) / 2 * ∑ j ∈ range J,
        (∑ k, a6 k * starRingEnd ℂ (ccm k) * starRingEnd ℂ (bm k j)) * τ ^ j := fun J τ ↦ by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    simp only [n44_d6m, map_mul]; ring_nf
  intro J hJ
  obtain ⟨t₀, C, ht₀, h⟩ := H J hJ
  set A1 := (∑ k, ‖a6 k‖ * ‖ccp k‖ + ∑ k, ‖a6 k‖ * ‖ccm k‖) * |C|
  set A2 := (∑ k, ‖a6 k‖) * |C|
  set D := max (max A1 A2) |C|
  refine ⟨min t₀ 1, D, lt_min ht₀ one_pos, fun t σ ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have h0 : 0 ≤ ‖n44_tau t σ‖ ^ J := by positivity
  have hnt : ‖n44_tau t (-σ)‖ = ‖n44_tau t σ‖ := by rw [← n44_conj_tau, Complex.norm_conj]
  have hA1 : A1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hs1 : 0 ≤ ∑ k, ‖a6 k‖ * ‖ccp k‖ := by positivity
  have hs2 : 0 ≤ ∑ k, ‖a6 k‖ * ‖ccm k‖ := by positivity
  have hE : ∀ G : Fin 3 → ℂ, (∀ k, ‖G k‖ ≤ C * t ^ (-C) * Real.exp (e / t)) →
      ∀ s : ℂ, ‖s‖ ≤ 1 → ‖s * ∑ k, a6 k * G k‖ ≤ D * t ^ (-D) * Real.exp (e / t) := by
    intro G hG s hs
    refine n44_bound_half hs ((n44_norm_comb2 a6 G hG).trans ?_)
    have he := Real.exp_pos (e / t)
    have hr := n44_rpow_abs (C := C) ht ht1
    have hp : 0 < t ^ (-|C|) := Real.rpow_pos_of_pos ht _
    have hs0 : 0 ≤ ∑ k, ‖a6 k‖ := by positivity
    have h3 : A2 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
    have h4 : t ^ (-|C|) ≤ t ^ (-D) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [le_max_right (max A1 A2) |C|])
    calc (∑ k, ‖a6 k‖) * (C * t ^ (-C) * Real.exp (e / t)) ≤
          (∑ k, ‖a6 k‖) * (|C| * t ^ (-|C|) * Real.exp (e / t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr he.le) hs0
      _ = A2 * t ^ (-|C|) * Real.exp (e / t) := by ring
      _ ≤ D * t ^ (-D) * Real.exp (e / t) := by
          refine mul_le_mul_of_nonneg_right ?_ he.le
          exact mul_le_mul h3 h4 hp.le ((by positivity : (0 : ℝ) ≤ A2).trans h3)
  constructor
  · intro hσ hl
    choose εk hεk using fun k ↦ ((h k t σ ht ht0).1 hσ hl).1
    refine ⟨(1 - I) / 2 * ∑ k, a6 k * ccp k * εk k,
      (1 + I) / 2 * ∑ k : Fin 3, a6 k *
        starRingEnd ℂ (Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t (-σ))), ?_, ?_, ?_⟩
    · rw [n44_oe6_split ht, n44_lin_exp a6 ccp bp (fun k ↦ (hεk k).1), hsum_p]; ring
    · refine n44_bound_half hm1 ((n44_norm_comb a6 ccp εk h0 fun k ↦ (hεk k).2).trans ?_)
      refine mul_le_mul_of_nonneg_right ((le_trans ?_ hA1)) h0
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg C)
    · refine hE _ (fun k ↦ ?_) _ hp1
      rw [Complex.norm_conj]
      exact ((h k t (-σ) ht ht0).2 (by linarith) (by linarith)).2
  · intro hl hσ
    choose εk hεk using fun k ↦ ((h k t (-σ) ht ht0).1 (by linarith) (by linarith)).2
    refine ⟨(1 + I) / 2 * ∑ k, a6 k * starRingEnd ℂ (ccm k) * starRingEnd ℂ (εk k),
      (1 - I) / 2 * ∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ), ?_, ?_, ?_⟩
    · rw [n44_oe6_split ht, n44_lin_exp a6 (fun k ↦ starRingEnd ℂ (ccm k))
        (fun k j ↦ starRingEnd ℂ (bm k j)) (fun k ↦ n44_conj_G (hεk k).1), hsum_m]; ring
    · refine n44_bound_half hp1 ((n44_norm_comb a6 _ _ h0 (C := C) fun k ↦ ?_).trans ?_)
      · rw [Complex.norm_conj, ← hnt]; exact (hεk k).2
      · simp only [Complex.norm_conj]
        refine mul_le_mul_of_nonneg_right ((le_trans ?_ hA1)) h0
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg C)
    · exact hE _ (fun k ↦ ((h k t σ ht ht0).2 hl hσ).1) _ hm1

/-- **Corollary 89 (b)** of v223: the error terms `𝔈` of Theorem 227 of v215 and of Theorem 229
of v216 satisfy `|𝔈| ≤ C·t^{−C}·e^{0.0265/(4t)}` and `|𝔈| ≤ C·t^{−C}·e^{0.0265/(9t)}`: parts (a),
(b) of both theorems with these error bounds.

Scope: the coefficients `d^±_j` are those of `N48.n48_T227` and `N48.n48_T229`; the proof is that
of the text (Lemma P283 in the proofs of Lemmas P259 (b), P263 (b), then the proofs of the two
theorems, generalised in `n75_b1_T227e`, `n75_b1_T229e`); `λ = √15`.
[formalises: v223 Corollary 89 (b)] -/
theorem n75_b1_C89b :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n48_dp227 j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 4 / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n48_dm227 j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 4 / t))) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 9 / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.0265 / 9 / t))) :=
  ⟨n75_b1_T227e n48_P259a.1 n75_b1_G259,
    n75_b1_T229e (n75_b1_hyp263e_of n48_P263.1 n75_b1_G263)⟩

/-! ### (c): the arc at `q = −1` on the circle of the sixth roots -/

/-- `V/36 + 0.0265 < V/18`. -/
lemma n75_b1_C89_expo : Vcl / 36 + 0.0265 < Vcl / 18 := by
  have := n71_f_V_ge; linarith

/-- `n·t = V/(36t)` for `t = √V/(6√n)` (`n75_b2_t6`), `n ≥ 1`. -/
lemma n75_b1_nt6 {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * n75_b2_t6 n = Vcl / (36 * n75_b2_t6 n) := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < n75_b2_t6 n := Real.sqrt_pos.2 (by positivity)
  have hsq : n75_b2_t6 n ^ 2 = Vcl / (36 * n) := Real.sq_sqrt (by positivity)
  rw [eq_div_iff (by positivity)]
  have : (n : ℝ) * n75_b2_t6 n * (36 * n75_b2_t6 n) = 36 * n * n75_b2_t6 n ^ 2 := by ring
  rw [this, hsq]; field_simp

/-- **Corollary 89 (c)** of v223: for every `Λ` there are `t₀`, `C` such that for `0 < t ≤ t₀`,
`|σ| ≤ Λ`, `τ = t(1 + iσ)`: the part of `𝒪(−e^{−τ})` with the small exponential (`g_i` for
`σ ≤ 0`, `g_{−i}` for `σ ≥ 0`), times `θ₄(−e^{−τ}) = θ₃(e^{−τ})` and `e^{V/(36t)}` (which is
`e^{nt}` on the circle `t = √V/(6√n)`, `n75_b1_nt6`), is at most
`C·t^{−3}·e^{(V/36 + 0.0265)/t}`; and `V/36 + 0.0265 < V/18`.

Scope: `θ₃(e^{−τ}) = N14.n14_phi (e^{−τ})`, `g_{±i} = gc (±i)`; the power `t^{−3}` (the text:
`t^{−C}`); the proof is that of the text ((a) and Lemma P198).
[formalises: v223 Corollary 89 (c)] -/
theorem n75_b1_C89c (Λ : ℝ) : ∃ t₀ C : ℝ, 0 < t₀ ∧ (∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ Λ →
    (σ ≤ 0 → ‖N14.n14_phi (cexp (-n71_tau t σ)) * gc I (n71_tau t σ)‖ *
      Real.exp (Vcl / (36 * t)) ≤ C / t ^ 3 * Real.exp ((Vcl / 36 + 0.0265) / t)) ∧
    (0 ≤ σ → ‖N14.n14_phi (cexp (-n71_tau t σ)) * gc (-I) (n71_tau t σ)‖ *
      Real.exp (Vcl / (36 * t)) ≤ C / t ^ 3 * Real.exp ((Vcl / 36 + 0.0265) / t))) ∧
    Vcl / 36 + 0.0265 < Vcl / 18 := by
  obtain ⟨C, hC⟩ := n75_b1_C89a Λ
  refine ⟨min (1 / 2) (1 / (1 + Λ ^ 2)), 4 * √π * |C|, by positivity,
    fun t σ ht htt hσ ↦ ?_, n75_b1_C89_expo⟩
  have ht2 : t ≤ 1 / 2 := htt.trans (min_le_left _ _)
  have hs : t * (1 + σ ^ 2) ≤ 1 := by
    have h1 : t ≤ 1 / (1 + Λ ^ 2) := htt.trans (min_le_right _ _)
    have h2 : σ ^ 2 ≤ Λ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have h3 := n71_f_theta3_le ht (by linarith) hs
  have hE : Real.exp (0.0265 / t) * Real.exp (Vcl / (36 * t)) =
      Real.exp ((Vcl / 36 + 0.0265) / t) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have key : ∀ g : ℂ, ‖g‖ ≤ C / t ^ 2 * Real.exp (0.0265 / t) →
      ‖N14.n14_phi (cexp (-n71_tau t σ)) * g‖ * Real.exp (Vcl / (36 * t)) ≤
        4 * √π * |C| / t ^ 3 * Real.exp ((Vcl / 36 + 0.0265) / t) := fun g hg ↦ by
    have hg' : ‖g‖ ≤ |C| / t ^ 2 * Real.exp (0.0265 / t) :=
      hg.trans (by gcongr; exact le_abs_self C)
    rw [norm_mul, ← hE]
    have h3' : ‖N14.n14_phi (cexp (-n71_tau t σ))‖ ≤ 4 * √π * (1 / t) := h3
    calc ‖N14.n14_phi (cexp (-n71_tau t σ))‖ * ‖g‖ * Real.exp (Vcl / (36 * t))
        ≤ 4 * √π * (1 / t) * (|C| / t ^ 2 * Real.exp (0.0265 / t)) *
          Real.exp (Vcl / (36 * t)) := by gcongr
      _ = _ := by field_simp
  exact ⟨fun h0 ↦ key _ ((hC t σ ht ht2).1 (by linarith [(abs_le.1 hσ).1]) h0),
    fun h0 ↦ key _ ((hC t σ ht ht2).2 h0 (by linarith [(abs_le.1 hσ).2]))⟩

/-- **Corollary 89** of v223, all three parts (`n75_b1_C89a`, `n75_b1_C89b`, `n75_b1_C89c`).

Scope: as the three parts; nothing of the statement is left out.
[formalises: v223 Corollary 89] -/
theorem n75_b1_C89 (Λ : ℝ) : type_of% (n75_b1_C89a Λ) ∧ type_of% n75_b1_C89b ∧
    type_of% (n75_b1_C89c Λ) :=
  ⟨n75_b1_C89a Λ, n75_b1_C89b, n75_b1_C89c Λ⟩

end MockTheta.N75
