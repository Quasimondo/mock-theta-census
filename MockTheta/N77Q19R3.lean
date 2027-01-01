module

public import MockTheta.N77Q19R
import Mathlib.Tactic

/-!
# v280 Lemma P386 (3) under the text's hypotheses

Notation of `MockTheta.N77Q19R`.  The text's hypotheses (`ε ∈ [−60°, 0°]`, `0 < γ₀ < 88.5°`,
`−45° ≤ ψ_R < 0`, `sin(2ψ_R − ε) < 0`, `Im w_c > −(π − 0.9)`, `Re w ≥ 0.8` where
`Im w = −(π − ½)` on `R₂`) give `n77_q19_BG` with `X₀ = ½`, `K₁ = 6 + 6r_c`, `θ_m = max(γ₀, 60°)`
and `u_c` the crossing parameter (`n77_q19_BG_of`).

* `n77_q19_seg`: the segments `[0, ω_j]`, `w ∈ W`, stay at distance `≥ X₀ − c₁` from `iπ(2ℤ + 1)`;
* `n77_q19_P386_three` (tagged): Lemma P386 (3) whole.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62
  MockTheta.N66 MockTheta.N69

/-- The crossing parameter `u_c`: `Im(r_cE(θ₁) + u_cE(ψ)) = −(π − ½)`. -/
abbrev n77_q19_uc (θ1 ψ rc : ℝ) : ℝ := (π - 1 / 2 + rc * Real.sin θ1) / (-Real.sin ψ)

/-- The angle `θ_m = max(γ₀, 60°)`. -/
abbrev n77_q19_th (γ0 : ℝ) : ℝ := max γ0 (π / 3)

/-- `−sin ψ ≤ cos ψ` for `−45° ≤ ψ ≤ 0`. -/
lemma n77_q19_sin_cos {ψ : ℝ} (h1 : -(π / 4) ≤ ψ) (h2 : ψ ≤ 0) : -Real.sin ψ ≤ Real.cos ψ := by
  have hpi := Real.pi_pos
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := ψ + π / 4) (by linarith) (by linarith)
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  have hs : 0 < √2 / 2 := by positivity
  nlinarith

/-- **The text's hypotheses of Lemma P386 (3) give `n77_q19_BG`.** -/
theorem n77_q19_BG_of {γ0 ψ rc : ℝ} (hγ0 : 0 < γ0) (hγ0' : γ0 < 177 / 2 * π / 180) (hrc : 0 < rc)
    (hψ1 : -(π / 4) ≤ ψ) (hψ2 : ψ < 0) {x : ℂ} (he1 : -(π / 3) ≤ arg x) (he2 : arg x ≤ 0)
    (hq : Real.sin (2 * ψ - arg x) < 0)
    (hc : -(π - 9 / 10) < rc * Real.sin (arg x - γ0))
    (hst : ∀ u : ℝ, 0 ≤ u → rc * Real.sin (arg x - γ0) + u * Real.sin ψ = -(π - 1 / 2) →
      4 / 5 ≤ rc * Real.cos (arg x - γ0) + u * Real.cos ψ) :
    n77_q19_BG x γ0 ψ rc (n77_q19_uc (arg x - γ0) ψ rc) (1 / 2) (6 + 6 * rc) (n77_q19_th γ0) := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hsψ : Real.sin ψ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hψ2 (by linarith)
  have hcψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsθ : Real.sin (arg x - γ0) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hscψ := n77_q19_sin_cos hψ1 hψ2.le
  have hnum : 0 ≤ π - 1 / 2 + rc * Real.sin (arg x - γ0) := by linarith
  have huc : n77_q19_uc (arg x - γ0) ψ rc * Real.sin ψ =
      -(π - 1 / 2 + rc * Real.sin (arg x - γ0)) := by
    unfold n77_q19_uc; rw [div_neg, neg_mul, div_mul_cancel₀ _ hsψ.ne]
  have huc0 : 0 ≤ n77_q19_uc (arg x - γ0) ψ rc := div_nonneg hnum (by linarith)
  have h2ψ : 2 * ψ - arg x < 0 := by
    by_contra h; push Not at h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    linarith
  refine ⟨⟨hsθ.le, hsψ, hcψ, hrc, huc0, by norm_num, by norm_num,
    by linarith, ?_, by nlinarith⟩, ?_, ?_, ?_, ?_, ?_, hq, by positivity, by nlinarith,
    by nlinarith⟩
  · have := hst _ huc0 (by linarith)
    linarith
  · rw [abs_of_pos hγ0]; exact le_max_left _ _
  · refine (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_max_right _ _)
  · exact max_lt (by linarith) (by linarith)
  · exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  · exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- **The segments `[0, ω_j]` on the swept region** (`N|t| ≤ c₁`) stay at distance `≥ X₀ − c₁` from
`iπ(2ℤ + 1)`. -/
theorem n77_q19_seg {θ1 ψ rc uc X0 : ℝ} (hg : n77_q12_BRg θ1 ψ rc uc X0) {x : ℂ} {N : ℕ}
    {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁) {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u)
    {s : ℂ} (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ)
    (j : ℕ) (hj : j < N) (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (m : ℤ) :
    X0 - c₁ ≤ ‖(σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
      I * π * (2 * m + 1)‖ := by
  have hw' : I * n62_s_t x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ := by
    rw [n62_s_its, hs]
  have hτ : ‖n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤ c₁ := by
    rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    nlinarith [norm_nonneg (n62_s_t x)]
  have hG := n77_q12_good_W hg (c := σ * c) (u := σ * u) (by nlinarith [hσ.1])
    (by nlinarith [hσ.1, hσ.2]) (by nlinarith [hσ.1])
  have hdist := n77_q12_dist_good hg.2.2.2.2.2.2.1 hG m
  have e : (σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
      I * π * (2 * m + 1) =
      ((((σ * c) * rc : ℝ) : ℂ) * n77_q12_E θ1 + ((σ * u : ℝ) : ℂ) * n77_q12_E ψ -
        I * π * (2 * m + 1)) + (σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) := by
    rw [hw']; push_cast; ring
  rw [e]
  have h2 : ‖(σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))‖ ≤ c₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    nlinarith [hσ.2, norm_nonneg (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))]
  have := norm_sub_norm_le (((((σ * c) * rc : ℝ) : ℂ) * n77_q12_E θ1 +
    ((σ * u : ℝ) : ℂ) * n77_q12_E ψ - I * π * (2 * m + 1)))
    (-((σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

/-- `e^{w}` on the swept region: `|e^{w}| ≤ e^{|t|(cr_c + u)/|t|}`. -/
lemma n77_q19_E_W {x : ℂ} (hx0 : x ≠ 0) {θ1 ψ rc : ℝ} (hrc : 0 ≤ rc) (c u : ℝ) (hc0 : 0 ≤ c)
    (_hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ) :
    DifferentiableAt ℂ (fun s ↦ cexp (I * n62_s_t x * s)) s ∧
      ‖cexp (I * n62_s_t x * s)‖ ≤
        1 * Real.exp (‖n62_s_t x‖ * (c * rc + u) / ‖n62_s_t x‖) := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  refine ⟨by fun_prop, ?_⟩
  rw [one_mul, mul_div_cancel_left₀ _ htn.ne', Complex.norm_exp, n62_s_its, hs]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  exact n77_q16_lin_normR (mul_nonneg hc0 hrc) hu _ _

/-- `D_N` on the swept region in the form of `n77_q19_homG`. -/
lemma n77_q19_D_W {θ1 ψ rc uc X0 : ℝ} (hg : n77_q12_BRg θ1 ψ rc uc X0) {x : ℂ} (hx0 : x ≠ 0)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ X0 - c₁) (c u : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ) :
    DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N) s ∧
      ‖n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
          Real.exp (n77_m9_L d * c₁ * (c * rc + u) / ‖n62_s_t x‖) := by
  obtain ⟨h1, h2⟩ := n77_q12_D_W hg hx0 hd0 hd1 hN hdX hc0 hc1 hu hs
  refine ⟨h2, h1.trans (le_of_eq ?_)⟩
  rw [← Real.exp_add, mul_div_assoc]

/-- `cexp (2πi(a + 1)) = cexp (2πia)`. -/
lemma n77_q19_exp_succ (a : ℝ) :
    cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * (a : ℂ)) := by
  rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * (a : ℂ) + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `H̃⁽⁰⁾_{1/2}·D_N`: the factor `e^{w}D_N` on the swept region. -/
lemma n77_q19_ED_W {θ1 ψ rc uc X0 : ℝ} (hg : n77_q12_BRg θ1 ψ rc uc X0) {x : ℂ} (hx0 : x ≠ 0)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ X0 - c₁) (c u : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E θ1 + (u : ℂ) * n77_q12_E ψ) :
    DifferentiableAt ℂ (fun s ↦ cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) s ∧
      ‖cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
        (1 * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N))) *
          Real.exp ((‖n62_s_t x‖ + n77_m9_L d * c₁) * (c * rc + u) / ‖n62_s_t x‖) := by
  obtain ⟨e1, e2⟩ := n77_q19_E_W hx0 hg.2.2.2.1.le c u hc0 hc1 hu s hs
  obtain ⟨d1, d2⟩ := n77_q19_D_W hg hx0 hd0 hd1 hN hdX c u hc0 hc1 hu s hs
  refine ⟨e1.mul d1, ?_⟩
  rw [norm_mul]
  refine (mul_le_mul e2 d2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div, ← add_mul]

set_option maxHeartbeats 1600000 in
-- the whole lemma assembles all parts in one declaration
/-- **v280 Lemma P386 (3)**: let `−60° ≤ ε₁ ≤ ε₂ ≤ 0°`, `0 < γ₀ < 88.5°`, `0 < r_c ≤ 2.15`,
`−45° ≤ ψ_R < 0`, `c_s, δ_q > 0`.  There are `C_U, x₀ > 0` such that for `0 < |x| ≤ x₀`
(`|t| = 2π|x|`), `ε = arg x ∈ [ε₁, ε₂]` with `cos(ψ_R − ε) ≥ c_s`, `sin(2ψ_R − ε) ≤ −δ_q`,
`Im w_c > −(π − 0.9)` and `Re w ≥ 0.8` at the point of `R₂` where `Im w = −(π − ½)`:
(a) `Re s > 0`, `|arg s| ≤ max(γ₀, arccos c_s)` on `R₁ ∪ R₂ ∖ {0}`;
(b) `∫_{Γ_{γ_L} ∪ R₁ ∪ R₂} = ∫_{Γ_{γ_L, ε − ψ_R}}` for `H̃_a` and `H̃⁽⁰⁾_{1/2}`; the shift
identity of (1)(a) on `Γ_{γ_L} ∪ R₁ ∪ R₂` for `H̃_a` and `H̃⁽⁰⁾_{1/2}` whenever
`(N − ½)|t| cos γ_L < π cos α_L` and `N|t| < ½`; for `N|t| ≤ c₁` every segment `[0, ω_j]`,
`w ∈ R₁ ∪ R₂` (indeed `w ∈ W`), stays at distance `≥ ½ − c₁` from `iπ(2ℤ + 1)`;
(c) on `R₁ ∪ R₂`, `|H̃_a(s)| ≤ C_U exp((Re(ie^{−iε}G_⋆(w)) + 2πa Re(we^{−iε}))/|t|)`, with
`G_⋆ = G` where `|Im w| ≤ π − ½` and `G_⋆ = G₊` where `Re w ≥ ½`.
Scope: `H̃_a = H_{a+1}`, `H̃⁽⁰⁾_{1/2} = H_{3/2}e^{w}`; `R₁ ∪ R₂` is `w = c r_cE(ε − γ₀) + uE(ψ_R)`
with `u = 0 ∨ c = 1`; the bent integral is `n77_q19_IBR` (the homotopy holds for every `δ_L`, the
shift identity for `|α_L|, |γ_L| ≤ 89°`); the `G₊` case is stated where `Re w ≥ ½` (every point of
`R₁ ∪ R₂` with `Im w < −(π − ½)` has `Re w ≥ 0.8`); `r_c ≤ 2.15` is not needed.
[formalises: v280 Lemma P386 (3)] -/
theorem n77_q19_P386_three {e1 e2 γ0 rc ψ cs δq : ℝ} (he1 : -(π / 3) ≤ e1) (he12 : e1 ≤ e2)
    (he2 : e2 ≤ 0) (hγ0 : 0 < γ0) (hγ0' : γ0 < 177 / 2 * π / 180) (hrc : 0 < rc)
    (_hrc' : rc ≤ 43 / 20) (hψ1 : -(π / 4) ≤ ψ) (hψ2 : ψ < 0) (hcs : 0 < cs) (hδq : 0 < δq) :
    ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → e1 ≤ arg x → arg x ≤ e2 →
      cs ≤ Real.cos (ψ - arg x) → Real.sin (2 * ψ - arg x) ≤ -δq →
      -(π - 9 / 10) < rc * Real.sin (arg x - γ0) →
      (∀ u : ℝ, 0 ≤ u → rc * Real.sin (arg x - γ0) + u * Real.sin ψ = -(π - 1 / 2) →
        4 / 5 ≤ rc * Real.cos (arg x - γ0) + u * Real.cos ψ) →
      (∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → (0 < c ∨ 0 < u) → ∀ s : ℂ,
        2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ →
        0 < s.re ∧ |arg s| ≤ max γ0 (Real.arccos cs)) ∧
      (∀ δL a : ℝ,
        n77_q19_IBR (n77_m9_H x (a + 1)) x γ0 ψ rc δL =
          n77_q10_IV (n77_m9_H x (a + 1)) x δL (arg x / 2 - ψ) ∧
        n77_q19_IBR (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s)) x γ0 ψ rc
            δL =
          n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s)) x δL
            (arg x / 2 - ψ)) ∧
      (∀ δL : ℝ, 0 < δL → |arg x / 2 - δL| ≤ 89 * π / 180 → |arg x / 2 + δL| ≤ 89 * π / 180 →
        ∀ (a : ℝ) (N : ℕ), n69_a_cond x δL N → N * ‖n62_s_t x‖ < 1 / 2 →
        (cexp (n62_s_t x / 8) * n77_q19_IBR (n77_m9_H x (a + 1)) x γ0 ψ rc δL =
          ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
            (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
              n77_q19_IBR (fun s ↦ n77_m9_H x (a + 1) s *
                n43_D (n62_s_t x) (I * n62_s_t x * s) N) x γ0 ψ rc δL) ∧
        (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
            n77_q19_IBR (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s)) x γ0 ψ
              rc δL =
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
            (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
              n77_q19_IBR (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s) *
                n43_D (n62_s_t x) (I * n62_s_t x * s) N) x γ0 ψ rc δL)) ∧
      (∀ (N : ℕ) (c₁ c u : ℝ), N * ‖n62_s_t x‖ ≤ c₁ → 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
        2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ →
        ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, 1 / 2 - c₁ ≤
          ‖(σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
            I * π * (2 * m + 1)‖) ∧
      (∀ a c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → (u = 0 ∨ c = 1) → ∀ s : ℂ,
        2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γ0) + (u : ℂ) * n77_q12_E ψ →
        (-(π - 1 / 2) ≤ (2 * π * x * s).im → ‖n77_m9_H x (a + 1) s‖ ≤
          C * Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖)) ∧
        (1 / 2 ≤ (2 * π * x * s).re → ‖n77_m9_H x (a + 1) s‖ ≤
          C * Real.exp (n77_q9_psiR (arg x) a (2 * π * x * s) / ‖n62_s_t x‖))) := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex n77_q18_par
  set K1 := 6 + 6 * rc with hK1
  set θm := n77_q19_th γ0 with hθmd
  have hθm : θm < π / 2 := max_lt (by linarith) (by linarith)
  have hθc : 0 < Real.cos θm :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [le_max_left γ0 (π / 3)], hθm⟩
  have hcK := n77_m9_cK_pos hθc
  have hsψ : Real.sin ψ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hψ2 (by linarith)
  have hscψ := n77_q19_sin_cos hψ1 hψ2.le
  set Ucap := (π - 1 / 2) / (-Real.sin ψ) with hUcap
  set KS := Real.exp (1 + 42 * π * Real.exp ((rc + Ucap) / 2) / (1 / 2)) * n77_m9_cK θm
    with hKS
  set KR := 2 * Real.exp (1 + 63 * π) * n77_m9_cK θm with hKR
  have hKS0 : 0 < KS := by positivity
  have hKR0 : 0 < KR := by positivity
  refine ⟨KS + KR, min (min x0 (1 / 4)) (1 / (16 * (K1 + 2))), by positivity,
    lt_min (lt_min hx0 (by norm_num)) (by positivity),
    fun x hx hxs h1 h2 hcs' hq' hc hst ↦ ?_⟩
  have hx1 : ‖x‖ ≤ x0 := hxs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxK : ‖x‖ ≤ 1 / (16 * (K1 + 2)) := hxs.trans (min_le_right _ _)
  have hq : Real.sin (2 * ψ - arg x) < 0 := by linarith
  have harg : |arg x| ≤ π / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hneg : arg x ≤ 0 := h2.trans he2
  have hε : |arg x| ≤ 175 * π / 180 := harg.trans (by linarith)
  have hB := n77_q19_BG_of hγ0 hγ0' hrc hψ1 hψ2 (he1.trans h1) hneg hq hc hst
  have hX : n77_q12_XS x (1 / 2) K1 := by
    refine ⟨hx, hx4, harg, hneg, ?_⟩
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    rw [le_div_iff₀ (by positivity)] at hxK
    linarith
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx)
  have h2ψ : 2 * ψ - arg x < 0 := by
    by_contra h; push Not at h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    linarith
  -- the homotopy for `H̃_a` and `H̃⁽⁰⁾_{1/2}`
  have hom1 : ∀ δL a : ℝ, n77_q19_IBR (n77_m9_H x (a + 1)) x γ0 ψ rc δL =
      n77_q10_IV (n77_m9_H x (a + 1)) x δL (arg x / 2 - ψ) := by
    intro δL a
    have e : n77_m9_H x (a + 1) = fun s ↦ n77_m9_H x (a + 1) s * (fun _ : ℂ ↦ (1 : ℂ)) s := by
      funext s; simp
    rw [e]
    exact n77_q19_homG hB hX a zero_le_one le_rfl
      (fun c u _ _ _ s _ ↦ ⟨differentiableAt_const _, by simp⟩) δL
  have hom0 : ∀ δL : ℝ,
      n77_q19_IBR (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s)) x γ0 ψ rc δL =
        n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s)) x δL
          (arg x / 2 - ψ) := fun δL ↦
    n77_q19_homG hB hX (1 / 2) (G := fun s ↦ cexp (I * n62_s_t x * s)) zero_le_one
      (norm_nonneg _) (fun c u hc0 hc1 hu s hs ↦ n77_q19_E_W hx hrc.le c u hc0 hc1 hu s hs) δL
  refine ⟨?_, fun δL a ↦ ⟨hom1 δL a, hom0 δL⟩, ?_, ?_, ?_⟩
  · -- (a)
    intro c u hc0 hc1 hu hcu s hs
    set θ' := max γ0 (Real.arccos cs) with hθ'
    have hθ'2 : θ' < π / 2 := max_lt (by linarith) (Real.arccos_lt_pi_div_two.2 hcs)
    have hθ'0 : 0 ≤ θ' := le_max_of_le_left hγ0.le
    have hψε : |ψ - arg x| ≤ Real.arccos cs := by
      have hab : |ψ - arg x| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
      rw [← Real.arccos_cos (abs_nonneg _) hab, Real.cos_abs]
      exact Real.arccos_le_arccos hcs'
    have hcone := n77_q12_cone_s hx (mul_nonneg hc0 hrc.le) hu
      (by rw [abs_of_pos hγ0]; exact le_max_left _ _) (hψε.trans (le_max_right _ _)) hθ'2.le hs
    have hcγ : 0 < Real.cos γ0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hre : 0 < ((2 * π * x * s) * n77_q12_E (-arg x)).re := by
      rw [hs, add_mul, mul_assoc, mul_assoc, n77_q12_E_mul, n77_q12_E_mul, n77_q12_lin_re,
        show arg x - γ0 + -arg x = -γ0 by ring, show ψ + -arg x = ψ - arg x by ring,
        Real.cos_neg]
      rcases hcu with h | h
      · have := mul_pos (mul_pos h hrc) hcγ
        nlinarith [mul_nonneg hu (hcs.le.trans hcs')]
      · nlinarith [mul_nonneg (mul_nonneg hc0 hrc.le) hcγ.le, mul_pos h (hcs.trans_le hcs')]
    have hs0 : s ≠ 0 := by rintro rfl; simp at hre
    have hsn := norm_pos_iff.2 hs0
    have hcθ : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'2⟩
    refine ⟨by nlinarith, ?_⟩
    by_contra hlt; push Not at hlt
    have hlt2 := Real.cos_lt_cos_of_nonneg_of_le_pi hθ'0 (abs_arg_le_pi s) hlt
    rw [Real.cos_abs, Complex.cos_arg hs0, div_lt_iff₀ hsn] at hlt2
    linarith
  · -- (b), the shift identity
    intro δL hL1 hL2 hL3 a N hcL hNt
    have hR1 : 0 < arg x / 2 - ψ := by linarith
    have hR2 : |arg x / 2 - (arg x / 2 - ψ)| ≤ 89 * π / 180 := by
      rw [show arg x / 2 - (arg x / 2 - ψ) = ψ by ring]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have hR3 : |arg x / 2 + (arg x / 2 - ψ)| ≤ 89 * π / 180 := by
      rw [show arg x / 2 + (arg x / 2 - ψ) = arg x - ψ by ring]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hcR : n69_a_cond x (arg x / 2 - ψ) N := by
      unfold n69_a_cond
      rw [show arg x / 2 + (arg x / 2 - ψ) = arg x - ψ by ring,
        show arg x / 2 - (arg x / 2 - ψ) = ψ by ring]
      have hcψ : 1 / 2 ≤ Real.cos ψ := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (abs_le.2 ⟨by linarith, by linarith⟩)
      have hc1 := Real.cos_le_one (arg x - ψ)
      have hc0 : 0 < Real.cos (arg x - ψ) := by
        rw [← Real.cos_neg, neg_sub]; linarith
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; push_cast; nlinarith
      · have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have := mul_le_mul_of_nonneg_left hc1
          (mul_nonneg (by linarith) (norm_nonneg _) : (0 : ℝ) ≤ ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖)
        nlinarith
    set c₁ := (N : ℝ) * ‖n62_s_t x‖ with hc₁
    have hc₁0 : 0 ≤ c₁ := by positivity
    set d := min 1 (1 / 2 - c₁) with hd
    have hd0 : 0 < d := lt_min one_pos (by linarith)
    have hd1 : d ≤ 1 := min_le_left _ _
    have hdX : d ≤ 1 / 2 - c₁ := min_le_right _ _
    have hL := (n77_m9_L_pos hd0 hd1).le
    have hHD : n77_q19_IBR (fun s ↦ n77_m9_H x (a + 1) s *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) x γ0 ψ rc δL =
        n77_q10_IV (fun s ↦ n77_m9_H x (a + 1) s *
          n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL (arg x / 2 - ψ) :=
      n77_q19_homG hB hX a (G := fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        (Real.exp_pos _).le (mul_nonneg hL hc₁0) (n77_q19_D_W hB.1 hx hd0 hd1 le_rfl hdX) δL
    have hHED0 : n77_q19_IBR (fun s ↦ n77_m9_H x (1 / 2 + 1) s *
        (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)) x γ0 ψ rc δL =
        n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2 + 1) s *
          (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)) x δL
            (arg x / 2 - ψ) :=
      n77_q19_homG hB hX (1 / 2)
        (G := fun s ↦ cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        (by positivity) (by positivity) (n77_q19_ED_W hB.1 hx hd0 hd1 le_rfl hdX) δL
    have e2 : (fun s ↦ n77_m9_H x (1 / 2 + 1) s * cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) = fun s ↦ n77_m9_H x (1 / 2 + 1) s *
          (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N) := by
      funext s; ring
    refine ⟨?_, ?_⟩
    · rw [hom1, hHD, ← n77_q19_exp_succ a]
      exact n77_q17_shiftV n77_q18_par hC0 hΦ hx hx1 hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 (a + 1)
        hcL hcR
    · rw [hom0, e2, hHED0, ← e2]
      exact n77_q18_shift0 n77_q18_par hC0 hΦ hx hx1 hx4 hε hL1 hL2 hL3 hR1 hR2 hR3
        n77_q18_half1 hcL hcR
  · -- (b), the segments
    intro N c₁ c u hN hc0 hc1 hu s hs j hj σ hσ m
    exact n77_q19_seg hB.1 hN hc0 hc1 hu hs j hj σ hσ m
  · -- (c)
    intro a c u hc0 hc1 hu hcu s hs
    have huc0 := hB.1.2.2.2.2.1
    refine ⟨fun him ↦ ?_, fun hre ↦ ?_⟩
    · have huc : u ≤ n77_q19_uc (arg x - γ0) ψ rc := by
        rcases hcu with h | h
        · rw [h]; exact huc0
        · subst h
          rw [hs, n77_q12_lin_im] at him
          have e : n77_q19_uc (arg x - γ0) ψ rc * (-Real.sin ψ) =
              π - 1 / 2 + rc * Real.sin (arg x - γ0) := by
            unfold n77_q19_uc; rw [div_mul_cancel₀ _ (by linarith)]
          refine le_of_mul_le_mul_right ?_ (by linarith : 0 < -Real.sin ψ)
          rw [e]; nlinarith
      have hH := n77_q12_H_strip hB.1 hx hx4 harg hneg rfl hB.2.1 hB.2.2.1 hB.2.2.2.1 hc0 hc1
        hu huc hs him a
      refine hH.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have hu1 : n77_q19_uc (arg x - γ0) ψ rc ≤ Ucap := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : rc * Real.sin (arg x - γ0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hrc.le hB.1.1
        linarith
      have : Real.exp (1 + 42 * π * Real.exp ((rc + n77_q19_uc (arg x - γ0) ψ rc) / 2) /
          (1 / 2)) * n77_m9_cK θm ≤ KS := by
        rw [hKS]; gcongr
      linarith
    · have hK : -(2 * π * x * s).im ≤ K1 * (2 * π * x * s).re := by
        have hre' := hre
        rw [hs, n77_q12_lin_re] at hre'
        rw [hs, n77_q12_lin_im, n77_q12_lin_re]
        have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
        have hcr1 : c * rc ≤ rc := by
          have := mul_le_mul_of_nonneg_right hc1 hrc.le; linarith
        have i1 : -(c * rc * Real.sin (arg x - γ0)) ≤ c * rc := by
          nlinarith [Real.neg_one_le_sin (arg x - γ0)]
        have i2 : -(u * Real.sin ψ) ≤ u * Real.cos ψ := by
          nlinarith [mul_le_mul_of_nonneg_left hscψ hu]
        have i3 : -(c * rc) ≤ c * rc * Real.cos (arg x - γ0) := by
          nlinarith [Real.neg_one_le_cos (arg x - γ0)]
        have i4 := mul_le_mul_of_nonneg_left hre' hrc.le
        rw [hK1]
        nlinarith
      have hH := n77_q19_Hright hB hX a hc0 hc1 hu hs hre hK
      refine hH.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      linarith

end MockTheta.N77
