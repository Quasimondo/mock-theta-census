module

public import MockTheta.N77Q18V
public import MockTheta.N77Q14BLR
import Mathlib.Tactic

/-!
# v280 Lemma P386 (2): the one-bend left contour on any closed range in `(95°, 175°)`

Notation of `MockTheta.N77Q14BL`: `t = −2πix`, `ε = arg x`, `w = 2πxs = its`, `E(θ) = e^{iθ}`,
`L₁: w = −ρE(α₁)` (`0 ≤ ρ ≤ r_c`), `L₂: w = −r_cE(α₁) − uE(α₂)` (`u ≥ 0`), the swept region
`W_L = {−c r_cE(α₁) − uE(α₂) : c ∈ [0, 1], u ≥ 0}`.

The chain `n77_q14_GL`/`n77_q14_H_W` had `Im x ≥ |x|/4` and `μ = 1/20` built in; here both are
parameters (`n77_q18_GLs s₀ μ`), with `s₀ = min(sin ε₁, sin ε₂)` and `μ = min(s₀, cos α₁)` from the
text's hypotheses (`n77_q18_GLs_of`).

* `n77_q18_H_W`: `|H_a(s)| ≤ K_W(μ, s₀)c_K(θ_m)e^{ψ_L(ε, a, w)/|t|}` on `W_L`;
* `n77_q18_P386_twoc` (tagged): Lemma P386 (2)(c);
* `n77_q18_transL`: the translation of the ray `−uE(α₂)` to `L₁ ∪ L₂` for an integrand holomorphic
  on `W_L` with a Gaussian bound there; `n77_q18_homL`: the homotopy of (2)(b) for `H_a` and
  `H_{1/2}e^{w}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62
  MockTheta.N66 MockTheta.N69

/-- The geometric hypotheses of the one-bend left contour with parameters `s₀`, `μ`. -/
def n77_q18_GLs (s0 μ : ℝ) (x : ℂ) (α1 α2 rc θm : ℝ) : Prop :=
  n77_q14_Xh s0 x ∧ 0 < μ ∧ μ ≤ s0 ∧ 0 ≤ α2 ∧ α2 ≤ α1 ∧ α1 < π / 2 ∧ 0 < rc ∧
    |α1 - arg x| ≤ θm ∧ |α2 - arg x| ≤ θm ∧ θm < π / 2 ∧ Real.sin (2 * α2 - arg x) < 0 ∧
    μ * Real.sin α1 ≤ Real.cos α1 ∧ μ * Real.sin α2 ≤ Real.cos α2

/-- The constant `K_B = K_W(μ, s₀)c_K(θ_m)`. -/
def n77_q18_KB (s0 μ θm : ℝ) : ℝ := n77_m9_WK μ s0 * n77_m9_cK θm

lemma n77_q18_KB_pos {s0 μ θm : ℝ} (hθ : 0 < Real.cos θm) : 0 < n77_q18_KB s0 μ θm := by
  unfold n77_q18_KB n77_m9_WK; have := n77_m9_cK_pos hθ; positivity

lemma n77_q18_GLs_cos {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ}
    (hg : n77_q18_GLs s0 μ x α1 α2 rc θm) : 0 < Real.cos θm := by
  obtain ⟨-, -, -, -, -, -, -, h1, -, hθ, -⟩ := hg
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg _).trans h1, Real.pi_pos], hθ⟩

lemma n77_q18_GLs_re {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ}
    (hg : n77_q18_GLs s0 μ x α1 α2 rc θm) {c u : ℝ} (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    (2 * π * x * s).re ≤ 0 := by
  obtain ⟨-, -, -, h0, h12, h1, hrc, -⟩ := hg
  have hpi := Real.pi_pos
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  rw [hs, n77_q12_lin_re]
  have := Real.cos_nonneg_of_mem_Icc (x := α1) ⟨by linarith, h1.le⟩
  have := Real.cos_nonneg_of_mem_Icc (x := α2) ⟨by linarith, by linarith⟩
  nlinarith

/-- **`H_a` on the swept region**: `|H_a(s)| ≤ K_B e^{ψ_L(ε, a, w)/|t|}`. -/
theorem n77_q18_H_W {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q18_GLs s0 μ x α1 α2 rc θm)
    {c u : ℝ} (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (a : ℝ) :
    ‖n77_m9_H x a s‖ ≤
      n77_q18_KB s0 μ θm * Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖) := by
  have hθc := n77_q18_GLs_cos hg
  have hre := n77_q18_GLs_re hg hc0 hu hs
  obtain ⟨hx, hμ, hμs, h0, h12, h1, hrc, hθ1, hθ2, hθ, -, hμ1, hμ2⟩ := hg
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcone := n77_q14_cone_s hx.1 hcr hu hθ1 hθ2 hθ.le hs
  have hc := n77_q14_cone hcr hu h0 h12 h1.le hμ.le hμ1 hμ2
    (n77_q14_t_cone hx hμ.le hμs)
  rw [← hs] at hc
  have h := n77_q14_H_pt hx hμ hθc hcone hc hre a
  rw [n77_q14_psiL_eq hre] at h
  exact h

/-- **`H_a` is holomorphic on the swept region.** -/
theorem n77_q18_H_diffW {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ}
    (hg : n77_q18_GLs s0 μ x α1 α2 rc θm) {c u : ℝ} (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (a : ℝ) : DifferentiableAt ℂ (n77_m9_H x a) s := by
  have hθc := n77_q18_GLs_cos hg
  have hre := n77_q18_GLs_re hg hc0 hu hs
  obtain ⟨hx, -, -, -, -, -, hrc, hθ1, hθ2, hθ, -⟩ := hg
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcone := n77_q14_cone_s hx.1 hcr hu hθ1 hθ2 hθ.le hs
  have hres : s.re ≠ 0 ∨ s = 0 := by
    rcases eq_or_ne s 0 with h | h
    · exact Or.inr h
    · left; have := norm_pos_iff.2 h; nlinarith
  exact n77_q14_H_diff hx.1 (n77_q14_Xh_im hx) hre hres a

/-- `min(sin e₁, sin e₂) ≤ sin θ` for `0 ≤ e₁ ≤ θ ≤ e₂ ≤ π`. -/
lemma n77_q18_sin_min {e1 e2 θ : ℝ} (h0 : 0 ≤ e1) (h1 : e1 ≤ θ) (h2 : θ ≤ e2) (h3 : e2 ≤ π) :
    min (Real.sin e1) (Real.sin e2) ≤ Real.sin θ := by
  have hpi := Real.pi_pos
  rcases le_total θ (π / 2) with h | h
  · exact (min_le_left _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1)
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub e2, ← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- `s₀ = min(sin ε₁, sin ε₂)`. -/
abbrev n77_q18_s0 (e1 e2 : ℝ) : ℝ := min (Real.sin e1) (Real.sin e2)

/-- `μ = min(s₀, cos α₁)`. -/
abbrev n77_q18_mu (e1 e2 α1 : ℝ) : ℝ := min (n77_q18_s0 e1 e2) (Real.cos α1)

/-- `θ_m = 88°`. -/
abbrev n77_q18_th : ℝ := 88 * π / 180

lemma n77_q18_th_lt : n77_q18_th < π / 2 := by unfold n77_q18_th; linarith [Real.pi_pos]

lemma n77_q18_th_pos : 0 < n77_q18_th := by unfold n77_q18_th; linarith [Real.pi_pos]

lemma n77_q18_s0_pos {e1 e2 : ℝ} (he1 : 95 * π / 180 < e1) (he12 : e1 ≤ e2)
    (he2 : e2 < 175 * π / 180) : 0 < n77_q18_s0 e1 e2 := by
  have hpi := Real.pi_pos
  exact lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- **The text's hypotheses of Lemma P386 (2) give `n77_q18_GLs`.** -/
theorem n77_q18_GLs_of {e1 e2 α1 α2 rc : ℝ} (he1 : 95 * π / 180 < e1)
    (he2 : e2 < 175 * π / 180) (ha2 : 0 < α2) (ha12 : α2 < α1) (ha1 : α1 < 89 * π / 180)
    (hrc : 0 < rc) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ n77_q18_s0 e1 e2 / 200)
    (hε1 : e1 ≤ arg x) (hε2 : arg x ≤ e2) (hg1 : 0 < arg x - α1)
    (_hg1' : arg x - α1 < n77_q18_th) (hg2 : α2 < arg x - α2) (hg2' : arg x - α2 < n77_q18_th) :
    n77_q18_GLs (n77_q18_s0 e1 e2) (n77_q18_mu e1 e2 α1) x α1 α2 rc n77_q18_th := by
  have hpi := Real.pi_pos
  have hs0 := n77_q18_s0_pos he1 (hε1.trans hε2) he2
  have := n77_q18_th_lt
  have hc1 : 0 < Real.cos α1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc12 : Real.cos α1 ≤ Real.cos α2 :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha2.le (by linarith) ha12.le
  have hs1 : n77_q18_s0 e1 e2 ≤ 1 := (min_le_left _ _).trans (Real.sin_le_one _)
  have hsin := n77_q18_sin_min (θ := arg x) (by linarith) hε1 hε2 (by linarith)
  have hmu : 0 < n77_q18_mu e1 e2 α1 := lt_min hs0 hc1
  have hmc : n77_q18_mu e1 e2 α1 ≤ Real.cos α1 := min_le_right _ _
  refine ⟨⟨hx0, hs0, hs1, hxs, ?_⟩, hmu, min_le_left _ _, ha2.le, ha12.le, by linarith, hrc,
    ?_, ?_, by linarith, ?_, ?_, ?_⟩
  · rw [← Complex.norm_mul_sin_arg x]
    exact mul_comm (n77_q18_s0 e1 e2) ‖x‖ ▸ mul_le_mul_of_nonneg_left hsin (norm_nonneg x)
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  · have := Real.sin_le_one α1
    nlinarith
  · have := Real.sin_le_one α2
    nlinarith

/-- **v280 Lemma P386 (2)(c)**: for `95° < ε₁`, `ε₂ < 175°`, `0 < α₂ < α₁ < 89°`, `r_c > 0` there
are `C_U, x₀ > 0` depending only on `(α₁, ε₁, ε₂)` such that for `0 < |x| ≤ x₀` (`|t| = 2π|x|`),
`ε = arg x ∈ [ε₁, ε₂]` with `γ₁ = ε − α₁ ∈ (0°, 88°)`, `α₂ < γ₂ = ε − α₂ < 88°`, every real `a`
and every `s` with `w = its` on `L₁ ∪ L₂` (indeed on the whole swept region `W_L`):
`|H_a(s)| ≤ C_U exp((Re(ie^{−iε}G(w)) + 2πa Re(we^{−iε}))/|t|)`,
`G(w) = −w²/2 + Li₂(−e^w) + π²/12`.
Scope: the exponent is `n77_q9_psiL ε a w`; `L₁ ∪ L₂` is the set `w = −c r_cE(α₁) − uE(α₂)`
with `c ∈ [0, 1]`, `u ≥ 0`, `u = 0 ∨ c = 1`; the bound is proved for all `(c, u)`.
[formalises: v280 Lemma P386 (2c)] -/
theorem n77_q18_P386_twoc {e1 e2 α1 α2 rc : ℝ} (he1 : 95 * π / 180 < e1) (he12 : e1 ≤ e2)
    (he2 : e2 < 175 * π / 180) (ha2 : 0 < α2) (ha12 : α2 < α1) (ha1 : α1 < 89 * π / 180)
    (hrc : 0 < rc) :
    ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → e1 ≤ arg x → arg x ≤ e2 →
      0 < arg x - α1 → arg x - α1 < 88 * π / 180 → α2 < arg x - α2 →
      arg x - α2 < 88 * π / 180 → ∀ a c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      ‖n77_m9_H x a s‖ ≤
        C * Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  have hθ : 0 < Real.cos n77_q18_th :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q18_th_pos], n77_q18_th_lt⟩
  refine ⟨n77_q18_KB (n77_q18_s0 e1 e2) (n77_q18_mu e1 e2 α1) n77_q18_th,
    n77_q18_s0 e1 e2 / 200, n77_q18_KB_pos hθ, by have := n77_q18_s0_pos he1 he12 he2; positivity,
    fun x hx0 hxs h1 h2 g1 g1' g2 g2' a c u hc0 _ hu s hs ↦ ?_⟩
  exact n77_q18_H_W (n77_q18_GLs_of he1 he2 ha2 ha12 ha1 hrc hx0 hxs h1 h2 g1 g1' g2 g2') hc0
    hu hs a

/-! ### The homotopy of (2)(b) -/

/-- The direction `v_s = −E(α₂ − ε)` of `L₂` in the `s`-plane. -/
abbrev n77_q18_vs (x : ℂ) (α2 : ℝ) : ℂ := -n77_q12_E (α2 - arg x)

/-- The corner `p = (r_c/|t|)(−E(α₁ − ε))` of `L₁ ∪ L₂` in the `s`-plane (`w = −r_cE(α₁)`). -/
abbrev n77_q18_p (x : ℂ) (α1 rc : ℝ) : ℂ :=
  ((rc / ‖n62_s_t x‖ : ℝ) : ℂ) * -n77_q12_E (α1 - arg x)

/-- The integral over `Γ_L^{bent} ∪ Γ_{γ_R}`: the right half of `Γ_{δ_R}` minus the outward
integral over `L₁ ∪ L₂` (the orientation of `n77_q10_IV`). -/
def n77_q18_IBL (f : ℂ → ℂ) (x : ℂ) (α1 α2 rc δR : ℝ) : ℂ :=
  (∫ r in Ioi (0 : ℝ), f (r * n62_s_eg x δR) * n62_s_eg x δR) -
    (segInt f 0 (n77_q18_p x α1 rc) +
      ∫ r in Ioi (0 : ℝ), f (n77_q18_p x α1 rc + r * n77_q18_vs x α2) * n77_q18_vs x α2)

lemma n77_q18_ioi_int {g : ℝ → ℂ} (hc : ∀ r : ℝ, 0 ≤ r → ContinuousAt g r) {A R0 : ℝ}
    (hb : ∀ r : ℝ, R0 ≤ r → ‖g r‖ ≤ A * Real.exp (-r)) : IntegrableOn g (Ioi 0) := by
  set R1 := max R0 0
  have h1 : IntegrableOn g (Ioc 0 R1) :=
    (ContinuousOn.integrableOn_Icc (fun r hr ↦ (hc r hr.1).continuousWithinAt)).mono_set
      Ioc_subset_Icc_self
  have h2 : IntegrableOn g (Ioi R1) := by
    have hint : IntegrableOn (fun r : ℝ ↦ A * Real.exp (-1 * r)) (Ioi R1) :=
      (exp_neg_integrableOn_Ioi R1 one_pos).const_mul A
    refine Integrable.mono' hint ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun r hr ↦ ?_))
    · exact ContinuousOn.aestronglyMeasurable (fun r hr ↦
        (hc r ((le_max_right _ _).trans (le_of_lt hr))).continuousWithinAt) measurableSet_Ioi
    · rw [neg_one_mul]; exact hb r ((le_max_left _ _).trans (le_of_lt hr))
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_right R0 0)]
  exact h1.union h2

/-- **Translating the ray `−uE(α₂)` to `L₁ ∪ L₂`** for an integrand holomorphic on the swept
region with `|f| ≤ Ke^{Q(u)/|t|}`, `Q(u) ≤ −u` for `u ≥ U`. -/
theorem n77_q18_transL {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (hrc : 0 < rc) {f : ℂ → ℂ}
    {K U : ℝ} (hK : 0 ≤ K) {Q : ℝ → ℝ} (hQ : ∀ u : ℝ, U ≤ u → Q u ≤ -u)
    (hW : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ f s ∧ ‖f s‖ ≤ K * Real.exp (Q u / ‖n62_s_t x‖)) :
    IntegrableOn (fun r : ℝ ↦ f (r * n77_q18_vs x α2) * n77_q18_vs x α2) (Ioi 0) ∧
    IntegrableOn (fun r : ℝ ↦ f (n77_q18_p x α1 rc + r * n77_q18_vs x α2) * n77_q18_vs x α2)
      (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), f (r * n77_q18_vs x α2) * n77_q18_vs x α2 =
      segInt f 0 (n77_q18_p x α1 rc) +
        ∫ r in Ioi (0 : ℝ), f (n77_q18_p x α1 rc + r * n77_q18_vs x α2) * n77_q18_vs x α2 := by
  have hpi := Real.pi_pos
  have hspt := n77_q14_spt hx0 α1 α2 rc
  set T := ‖n62_s_t x‖ with hT
  have htn : 0 < T := norm_pos_iff.2 (n62_s_t_ne hx0)
  set vs := n77_q18_vs x α2 with hvs
  set p := n77_q18_p x α1 rc with hp
  have hvsn : ‖vs‖ = 1 := by rw [hvs, norm_neg, n77_q12_E_norm]
  have hpn : ‖p‖ = rc / T := by
    rw [hp, norm_mul, norm_neg, n77_q12_E_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_one]
  have hWp : ∀ A c : ℝ, 0 ≤ A → 0 ≤ c → c ≤ 1 →
      DifferentiableAt ℂ f ((A : ℂ) * vs + (c : ℂ) * p) ∧
        ‖f ((A : ℂ) * vs + (c : ℂ) * p)‖ ≤ K * Real.exp (Q (T * A) / T) := by
    intro A c hA hc0 hc1
    have e : (A : ℂ) * vs + (c : ℂ) * p =
        (A : ℂ) * -n77_q12_E (α2 - arg x) + ((c * (rc / T) : ℝ) : ℂ) * -n77_q12_E (α1 - arg x) := by
      simp only [hvs, hp, n77_q18_vs, n77_q18_p]; push_cast; ring
    rw [e]
    exact hW c (T * A) hc0 hc1 (by positivity) _ (hspt A c)
  have hexp : ∀ A : ℝ, U / T ≤ A → K * Real.exp (Q (T * A) / T) ≤ K * Real.exp (-A) := by
    intro A hA
    have hU : U ≤ T * A := by rwa [div_le_iff₀' htn] at hA
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    rw [div_le_iff₀ htn]; have := hQ _ hU; nlinarith
  have hd : ∀ A : ℝ, 0 ≤ A → ∀ c ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f (0 + A * vs + c * p) := by
    intro A hA c hc
    rw [zero_add]; exact (hWp A c hA hc.1 hc.2).1
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)) atTop
      (𝓝 0) := by
    have hb : ∀ R : ℝ, max (U / T) 0 ≤ R →
        ‖segInt f (0 + R * vs) (0 + R * vs + (1 : ℝ) * p)‖ ≤ K * Real.exp (-R) * (rc / T) := by
      intro R hR
      have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
      refine (norm_segInt_le (B := K * Real.exp (-R)) fun τ hτ ↦ ?_).trans (le_of_eq ?_)
      · have e : 0 + R * vs + τ * (0 + R * vs + (1 : ℝ) * p - (0 + R * vs)) =
            (R : ℂ) * vs + (τ : ℂ) * p := by push_cast; ring
        rw [e]
        exact (hWp R τ hR0 hτ.1 hτ.2).2.trans (hexp R ((le_max_left _ _).trans hR))
      · rw [show (0 : ℂ) + R * vs + (1 : ℝ) * p - (0 + R * vs) = p by push_cast; ring, hpn]
    refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨max (U / T) 0, hb⟩) ?_
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
    have := this.mul_const (rc / T)
    simpa using this
  have hi0 : IntegrableOn (fun r : ℝ ↦ f (r * vs) * vs) (Ioi 0) := by
    refine n77_q18_ioi_int (A := K) (R0 := max (U / T) 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h := (hWp r 0 hr le_rfl zero_le_one).1
      simp only [ofReal_zero, zero_mul, add_zero] at h
      exact (h.continuousAt.comp (f := fun r : ℝ ↦ (r : ℂ) * vs) (by fun_prop)).mul
        continuousAt_const
    · have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
      have h := (hWp r 0 hr0 le_rfl zero_le_one).2
      simp only [ofReal_zero, zero_mul, add_zero] at h
      rw [norm_mul, hvsn, mul_one]
      exact h.trans (hexp r ((le_max_left _ _).trans hr))
  have e1 : ∀ r : ℝ, p + (r : ℂ) * vs = (r : ℂ) * vs + ((1 : ℝ) : ℂ) * p := fun r ↦ by
    push_cast; ring
  have hi1 : IntegrableOn (fun r : ℝ ↦ f (p + r * vs) * vs) (Ioi 0) := by
    refine n77_q18_ioi_int (A := K) (R0 := max (U / T) 0) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h := (hWp r 1 hr zero_le_one le_rfl).1
      rw [← e1] at h
      exact (h.continuousAt.comp (f := fun r : ℝ ↦ p + (r : ℂ) * vs) (by fun_prop)).mul
        continuousAt_const
    · have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
      have h := (hWp r 1 hr0 zero_le_one le_rfl).2
      rw [← e1] at h
      rw [norm_mul, hvsn, mul_one]
      exact h.trans (hexp r ((le_max_left _ _).trans hr))
  have htr := integral_ray_translate (f := f) (y₀ := 0) (v := vs) (w := p) (h := 1) zero_le_one
    hd hfar (by simpa using hi0) (by simpa using hi1)
  simp only [zero_add, ofReal_one, one_mul] at htr
  exact ⟨hi0, hi1, htr⟩

/-- **`H_a·G` on the swept region** for `G` holomorphic there with `|G| ≤ Be^{M(cr_c + u)/|t|}`:
holomorphy and `|H_a G| ≤ K_B B e^{Q(u)/|t|}`, `Q = n77_q14_Q ε α₂ a r_c (2M)`. -/
theorem n77_q18_fW {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q18_GLs s0 μ x α1 α2 rc θm)
    (a : ℝ) {G : ℂ → ℂ} {B M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖))
    (c u : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    DifferentiableAt ℂ (fun s ↦ n77_m9_H x a s * G s) s ∧
      ‖n77_m9_H x a s * G s‖ ≤ n77_q18_KB s0 μ θm * B *
        Real.exp (n77_q14_Q (arg x) α2 a rc (2 * M) u / ‖n62_s_t x‖) := by
  have hpi := Real.pi_pos
  obtain ⟨hGd, hGb⟩ := hG c u hc0 hc1 hu s hs
  refine ⟨(n77_q18_H_diffW hg hc0 hu hs a).mul hGd, ?_⟩
  have hH := n77_q18_H_W hg hc0 hu hs a
  have hre := n77_q18_GLs_re hg hc0 hu hs
  have hKB := (n77_q18_KB_pos (s0 := s0) (μ := μ) (n77_q18_GLs_cos hg)).le
  obtain ⟨hx, -, -, -, -, -, hrc, -⟩ := hg
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx.1)
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcr1 : c * rc ≤ rc := by have := mul_le_mul_of_nonneg_right hc1 hrc.le; linarith
  have hw0 : ‖((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1‖ ≤ rc := by
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hcr]; linarith
  have hsw : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 - (u : ℂ) * n77_q12_E α2 := by
    rw [hs]; push_cast; ring
  have hfar := n77_q14_farL (ε := arg x) (a := a) hu hw0 (by rw [← hsw]; exact hre)
  rw [← hsw] at hfar
  have hB : 0 ≤ B := by
    by_contra hneg
    have : B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (Real.exp_pos _)
    linarith [norm_nonneg (G s)]
  rw [norm_mul]
  calc _ ≤ (n77_q18_KB s0 μ θm * Real.exp ((Real.sin (2 * α2 - arg x) / 2 * u ^ 2 +
        (rc + 2 * π * |a|) * u + rc ^ 2 / 2 + 2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖)) *
        (B * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖)) := by
        refine mul_le_mul (hH.trans ?_) hGb (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (div_le_div_of_nonneg_right hfar htn.le)) hKB
    _ ≤ _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hKB hB)
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ htn.le
        unfold n77_q14_Q
        nlinarith

/-- `|e^{w}| ≤ 1` on the swept region. -/
lemma n77_q18_E_W {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q18_GLs s0 μ x α1 α2 rc θm)
    (c u : ℝ) (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    DifferentiableAt ℂ (fun s ↦ cexp (I * n62_s_t x * s)) s ∧
      ‖cexp (I * n62_s_t x * s)‖ ≤ 1 * Real.exp (0 * (c * rc + u) / ‖n62_s_t x‖) := by
  refine ⟨by fun_prop, ?_⟩
  rw [zero_mul, zero_div, Real.exp_zero, mul_one, Complex.norm_exp, n62_s_its]
  exact Real.exp_le_one_iff.2 (n77_q18_GLs_re hg hc0 hu hs)

/-- The bent integral equals the V-integral over `Γ_{γ₂, γ_R}` (`δ₂ = arg x/2 − α₂`) for every
integrand obeying the hypotheses of `n77_q18_transL`. -/
theorem n77_q18_IBL_eq {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (hrc : 0 < rc) {f : ℂ → ℂ}
    {K U : ℝ} (hK : 0 ≤ K) {Q : ℝ → ℝ} (hQ : ∀ u : ℝ, U ≤ u → Q u ≤ -u)
    (hW : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ f s ∧ ‖f s‖ ≤ K * Real.exp (Q u / ‖n62_s_t x‖)) (δR : ℝ) :
    n77_q18_IBL f x α1 α2 rc δR = n77_q10_IV f x (arg x / 2 - α2) δR := by
  have h := (n77_q18_transL hx0 hrc hK hQ hW).2.2
  rw [n77_q18_IBL, n77_q10_IV, n77_q12_eg_psi, ← h]

/-- **The homotopy of v280 Lemma P386 (2)(b)** for `H_a` and `H_c e^{w}` (`c` real; `c = ½` is
`H^{(0)}_{1/2}`): `∫_{Γ_L^{bent} ∪ Γ_{γ_R}} = ∫_{Γ_{γ₂, γ_R}}`. -/
theorem n77_q18_homL {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q18_GLs s0 μ x α1 α2 rc θm)
    (a δR : ℝ) :
    n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR = n77_q10_IV (n77_m9_H x a) x (arg x / 2 - α2) δR ∧
    n77_q18_IBL (fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
      n77_q10_IV (fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s)) x (arg x / 2 - α2) δR := by
  have hx0 := hg.1.1
  have hrc := hg.2.2.2.2.2.2.1
  have hsin := hg.2.2.2.2.2.2.2.2.2.2.1
  have hKB := (n77_q18_KB_pos (s0 := s0) (μ := μ) (n77_q18_GLs_cos hg)).le
  have hQ := fun u (hu : n77_q14_Uth a rc (2 * 0) (Real.sin (2 * α2 - arg x) / 2) ≤ u) ↦
    (n77_q14_U_props (ε := arg x) (α2 := α2) (a := a) hsin hrc.le (by norm_num) hu).2
  refine ⟨?_, n77_q18_IBL_eq hx0 hrc (mul_nonneg hKB zero_le_one) hQ
    (fun c u hc0 hc1 hu s hs ↦ n77_q18_fW hg a le_rfl (n77_q18_E_W hg) c u hc0 hc1 hu s hs) δR⟩
  have h1 : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) s ∧
        ‖(1 : ℂ)‖ ≤ 1 * Real.exp (0 * (c * rc + u) / ‖n62_s_t x‖) := fun c u _ _ _ s _ ↦
    ⟨differentiableAt_const _, by simp⟩
  have e : n77_m9_H x a = fun s ↦ n77_m9_H x a s * (fun _ : ℂ ↦ (1 : ℂ)) s := by
    funext s; simp
  rw [e]
  exact n77_q18_IBL_eq hx0 hrc (mul_nonneg hKB zero_le_one) hQ
    (fun c u hc0 hc1 hu s hs ↦ n77_q18_fW hg a le_rfl h1 c u hc0 hc1 hu s hs) δR

/-! ### `D_N` on the swept region under the text's condition on `N` -/

/-- **The endpoints `w + τt` avoid the poles**: for `w = −pE(α₁) − qE(α₂)` (`p, q ≥ 0`,
`0 ≤ α₂ ≤ α₁ ≤ π/2`), `0 ≤ τ ≤ B`, `cos(ε − α₁) ≥ 0`: the distance of `w + τt` to `iπ(2m + 1)`
is `≥ min(π cos α₁ − B|t| cos(ε − α₁), π − B|t||cos ε|)`. -/
theorem n77_q18_endpt {x : ℂ} {α1 α2 p q τ B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ α2)
    (h12 : α2 ≤ α1) (h1 : α1 ≤ π / 2) (hτ : 0 ≤ τ) (hτB : τ ≤ B)
    (hcg : 0 ≤ Real.cos (arg x - α1)) (m : ℤ) :
    min (π * Real.cos α1 - B * ‖n62_s_t x‖ * Real.cos (arg x - α1))
        (π - B * ‖n62_s_t x‖ * |Real.cos (arg x)|) ≤
      ‖((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 + τ * n62_s_t x -
        I * π * (2 * m + 1)‖ := by
  have hpi := Real.pi_pos
  set v := ((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 + τ * n62_s_t x -
    I * π * (2 * m + 1) with hv
  have hT : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have hxre := Complex.norm_mul_cos_arg x
  have hxim := Complex.norm_mul_sin_arg x
  have hvre : v.re = -p * Real.cos α1 - q * Real.cos α2 + τ * (2 * π * x.im) := by
    simp [hv, n62_s_t]; ring
  have hvim : v.im = -p * Real.sin α1 - q * Real.sin α2 - τ * (2 * π * x.re) -
      π * (2 * m + 1) := by
    simp [hv, n62_s_t]; ring
  have hs1 : 0 ≤ Real.sin α1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin α2 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc1 : 0 ≤ Real.cos α1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hnx := norm_nonneg x
  rcases le_or_gt 0 m with hm | hm
  · -- poles above: compare imaginary parts
    refine (min_le_right _ _).trans ?_
    have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have h := Complex.abs_im_le_norm v
    have hre : -(τ * (2 * π * x.re)) ≤ B * (2 * π * ‖x‖) * |Real.cos (arg x)| := by
      rw [← hxre]
      have := neg_abs_le (Real.cos (arg x))
      have h2 : 0 ≤ τ * (2 * π * ‖x‖) := by positivity
      have h3 : τ * (2 * π * ‖x‖) * |Real.cos (arg x)| ≤ B * (2 * π * ‖x‖) * |Real.cos (arg x)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτB (by positivity)) (abs_nonneg _)
      nlinarith [abs_nonneg (Real.cos (arg x))]
    rw [hT]
    have : π - B * (2 * π * ‖x‖) * |Real.cos (arg x)| ≤ -v.im := by
      rw [hvim]; nlinarith [mul_nonneg hp hs1, mul_nonneg hq hs2]
    linarith [neg_abs_le v.im, abs_nonneg v.im]
  · -- poles below: the component along `ie^{iα₁}`
    refine (min_le_left _ _).trans ?_
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have h := Complex.abs_im_le_norm (v * n77_q12_E (-α1))
    rw [norm_mul, n77_q12_E_norm, mul_one] at h
    have him : (v * n77_q12_E (-α1)).im = v.im * Real.cos α1 - v.re * Real.sin α1 := by
      simp [Complex.mul_im, Real.cos_neg, Real.sin_neg]; ring
    have hsub : Real.sin α1 * Real.cos α2 - Real.cos α1 * Real.sin α2 = Real.sin (α1 - α2) :=
      (Real.sin_sub α1 α2).symm
    have hsd : 0 ≤ Real.sin (α1 - α2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcg' : Real.cos (arg x - α1) = Real.cos (arg x) * Real.cos α1 +
        Real.sin (arg x) * Real.sin α1 := Real.cos_sub _ _
    have key : (v * n77_q12_E (-α1)).im = q * Real.sin (α1 - α2) -
        τ * (2 * π * ‖x‖) * Real.cos (arg x - α1) - π * (2 * m + 1) * Real.cos α1 := by
      rw [him, hvre, hvim, ← hsub, hcg', ← hxre, ← hxim]; ring
    have hτc : τ * (2 * π * ‖x‖) * Real.cos (arg x - α1) ≤
        B * (2 * π * ‖x‖) * Real.cos (arg x - α1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτB (by positivity)) hcg
    rw [hT]
    have : π * Real.cos α1 - B * (2 * π * ‖x‖) * Real.cos (arg x - α1) ≤
        (v * n77_q12_E (-α1)).im := by
      rw [key]; nlinarith [mul_nonneg hq hsd, mul_nonneg hpi.le hc1]
    linarith [le_abs_self (v * n77_q12_E (-α1)).im]

/-- `|g(e^{−ω})| ≤ e^{2|ω|}/c₃(d)` when `ω` has distance `≥ d` from `iπ(2ℤ + 1)`. -/
lemma n77_q18_g_crude {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {ω : ℂ}
    (h : ∀ m : ℤ, d ≤ ‖ω - I * π * (2 * m + 1)‖) :
    ‖n43_g (cexp (-ω))‖ ≤ Real.exp (2 * ‖ω‖) / n77_m9_c3 d := by
  have hc3 := n77_m9_c3_pos hd0 hd1
  have hlow : n77_m9_c3 d ≤ ‖1 + cexp (-ω)‖ := n77_m9_one_add_exp_ge hd0 hd1 fun m ↦ by
    have := h (-m - 1)
    have e : -ω - I * π * (2 * m + 1) = -(ω - I * π * (2 * ((-m - 1 : ℤ) : ℝ) + 1)) := by
      push_cast; ring
    rw [e, norm_neg]; exact this
  unfold n43_g
  rw [norm_div, norm_pow, Complex.norm_exp]
  have h1 : Real.exp (-ω).re ^ 2 ≤ Real.exp (2 * ‖ω‖) := by
    rw [← Real.exp_nat_mul]; push_cast
    exact Real.exp_le_exp.2 (by
      have := Complex.abs_re_le_norm ω; rw [neg_re]; linarith [neg_abs_le ω.re])
  exact div_le_div₀ (Real.exp_pos _).le h1 hc3 hlow

/-- **`D_N` on the swept region** under `(N − ½)|t| cos γ₁ < π cos α₁` and
`(N − ½)|t||cos ε| < π`: holomorphic, with `|D_N| ≤ (e^{2N|t|}/c₃(d))ᴺ e^{2N(c r_c + u)}`. -/
theorem n77_q18_D_W {x : ℂ} (hx0 : x ≠ 0) {α1 α2 rc : ℝ} (h0 : 0 ≤ α2) (h12 : α2 ≤ α1)
    (h1 : α1 ≤ π / 2) (hrc : 0 ≤ rc) (hcg : 0 ≤ Real.cos (arg x - α1)) {N : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hd : d ≤ min (π * Real.cos α1 - ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1))
      (π - ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * |Real.cos (arg x)|))
    (c u : ℝ) (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) (hu : 0 ≤ u) (s : ℂ)
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N) s ∧
      ‖n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
        (Real.exp (2 * (N * ‖n62_s_t x‖)) / n77_m9_c3 d) ^ N *
          Real.exp (2 * (N * ‖n62_s_t x‖) * (c * rc + u) / ‖n62_s_t x‖) := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc
  set w := I * n62_s_t x * s with hw
  have hw' : w = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 := by
    rw [hw, n62_s_its, hs]
  have hpt : ∀ j < N, ∀ m : ℤ, d ≤ ‖w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2) -
      I * π * (2 * m + 1)‖ := by
    intro j hj m
    have hjN : (j : ℝ) + 1 / 2 ≤ (N : ℝ) - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      linarith
    have h := n77_q18_endpt (x := x) (p := c * rc) (q := u) (τ := (j : ℝ) + 1 / 2) hcr hu h0
      h12 h1 (by positivity) hjN hcg m
    have e : w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2) - I * π * (2 * m + 1) =
        ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 +
          (((j : ℝ) + 1 / 2 : ℝ) : ℂ) * n62_s_t x - I * π * (2 * m + 1) := by
      rw [hw']; push_cast; ring
    rw [e]; exact hd.trans h
  refine ⟨?_, ?_⟩
  · have hD := n77_q11_D_diff (t := n62_s_t x) (w₀ := w) (N := N) hd0 hpt
    exact hD.comp s (differentiableAt_id.const_mul (I * n62_s_t x))
  · have hwn : ‖w‖ ≤ c * rc + u := by
      rw [hw']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
        abs_of_nonneg hcr, abs_of_nonneg hu]
      simp
    have hc3 := n77_m9_c3_pos hd0 hd1
    have hfac : ∀ j ∈ Finset.range N, ‖n43_g (cexp (-(w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2))))‖ ≤
        Real.exp (2 * (N * ‖n62_s_t x‖)) / n77_m9_c3 d * Real.exp (2 * (c * rc + u)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine (n77_q18_g_crude hd0 hd1 (fun m ↦ by
        have := hpt j hj m; rwa [sub_eq_add_neg, ← sub_eq_add_neg] at this)).trans ?_
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hc3.le
      have h1 : ‖n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤ N * ‖n62_s_t x‖ := by
        rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : (j : ℝ) + 1 / 2 ≤ N := by
          have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
          linarith
        nlinarith [norm_nonneg (n62_s_t x)]
      have := norm_add_le w (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))
      linarith
    unfold n43_D
    rw [norm_prod]
    calc _ ≤ ∏ _j ∈ Finset.range N, Real.exp (2 * (N * ‖n62_s_t x‖)) / n77_m9_c3 d *
          Real.exp (2 * (c * rc + u)) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      _ = _ := by
        rw [Finset.prod_const, Finset.card_range, mul_pow, ← Real.exp_nat_mul]
        congr 2
        field_simp

/-! ### The shift identity on `Γ_L^{bent} ∪ Γ_{γ_R}` -/

/-- `H_a·G` with `G = D_N` (or `e^{w}D_N`) satisfies the hypotheses of `n77_q18_transL`. -/
lemma n77_q18_UQ {ε α2 a rc M : ℝ} (hq : Real.sin (2 * α2 - ε) < 0) (hrc : 0 ≤ rc) (hM : 0 ≤ M) :
    ∀ u : ℝ, n77_q14_Uth a rc (2 * M) (Real.sin (2 * α2 - ε) / 2) ≤ u →
      n77_q14_Q ε α2 a rc (2 * M) u ≤ -u := fun _ hu ↦
  (n77_q14_U_props hq hrc (by linarith) hu).2

/-- **The shift identity on the one-bend left contour** `Γ_L^{bent} ∪ Γ_{γ_R}` for `H_a` and for
`H^{(0)}_{1/2} = H_{1/2}e^{w}`, under `(N − ½)|t| cos γ₁ < π cos α₁`, the condition on the right
ray, and `(N − ½)|t||cos ε| < π`. -/
theorem n77_q18_shiftL {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {s0 μ : ℝ} {x : ℂ} {α1 α2 rc θm : ℝ}
    (hg : n77_q18_GLs s0 μ x α1 α2 rc θm) (hxs : ‖x‖ ≤ x0) (hx4 : ‖x‖ ≤ 1 / 4)
    (hε : |arg x| ≤ εm) (hγ1 : 0 ≤ arg x - α1) (h21 : α2 < arg x / 2) (h22 : |α2| ≤ αm)
    (h23 : |arg x - α2| ≤ γm) {δR : ℝ} (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℝ) {N : ℕ}
    (hc1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) < π * Real.cos α1)
    (hcR : n69_a_cond x δR N)
    (hce : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * |Real.cos (arg x)| < π) :
    (cexp (n62_s_t x / 8) * n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q18_IBL (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x α1 α2 rc δR) ∧
    (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
        n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
            n43_D (n62_s_t x) (I * n62_s_t x * s) N) x α1 α2 rc δR) := by
  have hpi := Real.pi_pos
  have hg0 := hg
  obtain ⟨hx, -, -, h0, h12, h1, hrc, hθ1, hθ2, hθ, hsin, -⟩ := hg0
  have hx0 := hx.1
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hKB := (n77_q18_KB_pos (s0 := s0) (μ := μ) (n77_q18_GLs_cos hg)).le
  -- the condition at `δ₂ = arg x/2 − α₂`
  have hL1 : 0 < arg x / 2 - α2 := by linarith
  have hL2 : |arg x / 2 - (arg x / 2 - α2)| ≤ αm := by
    rw [show arg x / 2 - (arg x / 2 - α2) = α2 by ring]; exact h22
  have hL3 : |arg x / 2 + (arg x / 2 - α2)| ≤ γm := by
    rw [show arg x / 2 + (arg x / 2 - α2) = arg x - α2 by ring]; exact h23
  have hcg1 : 0 ≤ Real.cos (arg x - α1) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith, by have := (abs_le.1 hθ1).1; linarith⟩
  have hcL : n69_a_cond x (arg x / 2 - α2) N := by
    unfold n69_a_cond
    rw [show arg x / 2 + (arg x / 2 - α2) = arg x - α2 by ring,
      show arg x / 2 - (arg x / 2 - α2) = α2 by ring]
    have hc21 : Real.cos (arg x - α2) ≤ Real.cos (arg x - α1) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hγ1 (by have := (abs_le.1 hθ2).1; linarith)
        (by linarith)
    have hc12 : Real.cos α1 ≤ Real.cos α2 :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h12
    have hcg2 : 0 ≤ Real.cos (arg x - α2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith, by have := (abs_le.1 hθ2).1; linarith⟩
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have := Real.cos_pos_of_mem_Ioo (x := α2) ⟨by linarith, by linarith⟩
      push_cast; nlinarith
    · have : (1 / 2 : ℝ) ≤ N - 1 / 2 := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have h3 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α2) ≤
          ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) :=
        mul_le_mul_of_nonneg_left hc21 (by positivity)
      nlinarith
  -- `D_N` on the swept region
  set A1 := π * Real.cos α1 - ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1)
  set A2 := π - ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * |Real.cos (arg x)|
  set d := min 1 (min A1 A2)
  have hd0 : 0 < d := lt_min one_pos (lt_min (by simp only [A1]; linarith)
    (by simp only [A2]; linarith))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdA : d ≤ min A1 A2 := min_le_right _ _
  set M := 2 * (N * ‖n62_s_t x‖)
  have hM : 0 ≤ M := by positivity
  set BD := (Real.exp (2 * (N * ‖n62_s_t x‖)) / n77_m9_c3 d) ^ N
  have hD := n77_q18_D_W hx0 h0 h12 h1.le hrc.le hcg1 hd0 hd1 hdA (N := N)
  have hED : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
      2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
      DifferentiableAt ℂ (fun s ↦ cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) s ∧
      ‖cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
        (1 * BD) * Real.exp ((0 + M) * (c * rc + u) / ‖n62_s_t x‖) := by
    intro c u hc0 hc1' hu s hs
    obtain ⟨e1, e2⟩ := n77_q18_E_W hg c u hc0 hc1' hu s hs
    obtain ⟨d1, d2⟩ := hD c u hc0 hc1' hu s hs
    refine ⟨e1.mul d1, ?_⟩
    rw [norm_mul]
    calc _ ≤ (1 * Real.exp (0 * (c * rc + u) / ‖n62_s_t x‖)) *
          (BD * Real.exp (M * (c * rc + u) / ‖n62_s_t x‖)) :=
          mul_le_mul e2 d2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div, ← add_mul]
  have hBD : 0 ≤ BD := pow_nonneg (div_nonneg (Real.exp_pos _).le (n77_m9_c3_pos hd0 hd1).le) N
  obtain ⟨hHa, hHE⟩ := n77_q18_homL hg a δR
  obtain ⟨-, hHE2⟩ := n77_q18_homL hg (1 / 2) δR
  have hD1 : n77_q18_IBL (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
      x α1 α2 rc δR = n77_q10_IV (fun s ↦ n77_m9_H x a s *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) x (arg x / 2 - α2) δR :=
    n77_q18_IBL_eq hx0 hrc (mul_nonneg hKB hBD) (n77_q18_UQ (a := a) hsin hrc.le hM)
      (fun c u hc0 hc1' hu s hs ↦ n77_q18_fW hg a hM hD c u hc0 hc1' hu s hs) δR
  have e2 : (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
      n43_D (n62_s_t x) (I * n62_s_t x * s) N) = fun s ↦ n77_m9_H x (1 / 2) s *
        (cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N) := by
    funext s; ring
  have hD2 : n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
      n43_D (n62_s_t x) (I * n62_s_t x * s) N) x α1 α2 rc δR =
      n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
        n43_D (n62_s_t x) (I * n62_s_t x * s) N) x (arg x / 2 - α2) δR := by
    rw [e2]
    exact n77_q18_IBL_eq hx0 hrc (mul_nonneg hKB (mul_nonneg zero_le_one hBD))
      (n77_q18_UQ (a := 1 / 2) hsin hrc.le (by linarith))
      (fun c u hc0 hc1' hu s hs ↦ n77_q18_fW hg (1 / 2) (by linarith) hED c u hc0 hc1' hu s hs)
      δR
  refine ⟨?_, ?_⟩
  · rw [hHa, hD1]
    exact n77_q17_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 a hcL hcR
  · rw [hHE2, hD2]
    exact n77_q18_shift0 hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 n77_q18_half hcL hcR

/-- **The segments `[0, ω_j]` on the swept region** (`N|t| ≤ c₁`) stay at distance
`≥ π cos α₁ − c₁` from `iπ(2ℤ + 1)`. -/
theorem n77_q18_segL {α1 α2 rc : ℝ} (h0 : 0 ≤ α2) (h12 : α2 ≤ α1) (h1 : α1 ≤ π / 2)
    (hrc : 0 ≤ rc) {x : ℂ} {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁) {c u : ℝ}
    (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (j : ℕ) (hj : j < N) (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (m : ℤ) :
    π * Real.cos α1 - c₁ ≤ ‖(σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
      I * π * (2 * m + 1)‖ := by
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc
  have hw' : I * n62_s_t x * s =
      ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 := by
    rw [n62_s_its, hs]
  have hτ : ‖n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤ c₁ := by
    rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    nlinarith [norm_nonneg (n62_s_t x)]
  have hdist := n77_q14_dist (p := σ * (c * rc)) (q := σ * u) (mul_nonneg hσ.1 hcr)
    (mul_nonneg hσ.1 hu) h0 h12 h1 m
  have e : (σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
      I * π * (2 * m + 1) =
      ((((-(σ * (c * rc))) : ℝ) : ℂ) * n77_q12_E α1 + ((-(σ * u) : ℝ) : ℂ) * n77_q12_E α2 -
        I * π * (2 * m + 1)) + (σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) := by
    rw [hw']; push_cast; ring
  rw [e]
  have h2 : ‖(σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))‖ ≤ c₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    nlinarith [hσ.2, norm_nonneg (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))]
  have := norm_sub_norm_le (((((-(σ * (c * rc))) : ℝ) : ℂ) * n77_q12_E α1 +
    ((-(σ * u) : ℝ) : ℂ) * n77_q12_E α2 - I * π * (2 * m + 1)))
    (-((σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))))
  rw [sub_neg_eq_add, norm_neg] at this
  linarith

/-- The box `α_max = γ_max = 89°`, `ε_max = 175°`. -/
lemma n77_q18_par : n77_q10_Par (89 * π / 180) (89 * π / 180) (175 * π / 180) := by
  have hpi := Real.pi_pos
  refine ⟨by positivity, by linarith, by positivity, by linarith, by positivity, by linarith⟩

/-- **v280 Lemma P386 (2)(b)**, with the extra condition `(N − ½)|t||cos ε| < π` for the shift
identity: for `95° < ε₁ ≤ ε₂ < 175°`, `0 < α₂ < α₁ < 89°`, `r_c > 0` there is `x₀ > 0` such that
for `0 < |x| ≤ x₀`, `ε = arg x ∈ [ε₁, ε₂]` with `γ₁ = ε − α₁ ∈ (0°, 88°)`, `α₂ < γ₂ = ε − α₂ < 88°`,
every straight right ray `Γ_{γ_R}` with `|α_R|, |γ_R| ≤ 89°`, `α_R < γ_R`, and every real `a`:
`∫_{Γ_L^{bent} ∪ Γ_{γ_R}} = ∫_{Γ_{γ₂,γ_R}}` for `H_a` and `H^{(0)}_{1/2} = H_{1/2}e^{w}`; for every
`N` with `(N − ½)|t| cos γ₁ < π cos α₁`, `(N − ½)|t| cos γ_R < π cos α_R` and
`(N − ½)|t||cos ε| < π` the shift identity of (1)(a) holds on `Γ_L^{bent} ∪ Γ_{γ_R}` for `H_a` and
`H^{(0)}_{1/2}`; and for `N|t| ≤ c₁` every segment `[0, ω_j]`, `w ∈ Γ_L^{bent}`, stays at distance
`≥ π cos α₁ − c₁` from `iπ(2ℤ + 1)`.
Scope: the bent integral is `n77_q18_IBL` (right half of `Γ_{δ_R}` minus the outward integral over
`L₁ ∪ L₂`), the V-integral `n77_q10_IV`; `|x| ≤ 1/4`; the extra condition `(N − ½)|t||cos ε| < π`
(not in the text) keeps the poles `iπ(2m + 1) − t(j + ½)` of `D_N` off the swept region, where
`H_a` vanishes (true for `N|t| ≤ c₁ < 3`, the case used in Lemma P387 and Theorem 316).
[formalises: v280 Lemma P386 (2b when also (N − ½)|t||cos ε| < π)] -/
theorem n77_q18_P386_twob {e1 e2 α1 α2 rc : ℝ} (he1 : 95 * π / 180 < e1) (he12 : e1 ≤ e2)
    (he2 : e2 < 175 * π / 180) (ha2 : 0 < α2) (ha12 : α2 < α1) (ha1 : α1 < 89 * π / 180)
    (hrc : 0 < rc) :
    ∃ x0 : ℝ, 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → e1 ≤ arg x → arg x ≤ e2 →
      0 < arg x - α1 → arg x - α1 < 88 * π / 180 → α2 < arg x - α2 →
      arg x - α2 < 88 * π / 180 → ∀ δR : ℝ, 0 < δR → |arg x / 2 - δR| ≤ 89 * π / 180 →
      |arg x / 2 + δR| ≤ 89 * π / 180 → ∀ a : ℝ,
      n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR =
        n77_q10_IV (n77_m9_H x a) x (arg x / 2 - α2) δR ∧
      n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
        n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x
          (arg x / 2 - α2) δR ∧
      (∀ N : ℕ, ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x - α1) < π * Real.cos α1 →
        n69_a_cond x δR N → ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * |Real.cos (arg x)| < π →
        (cexp (n62_s_t x / 8) * n77_q18_IBL (n77_m9_H x a) x α1 α2 rc δR =
          ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
            (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
              n77_q18_IBL (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
                x α1 α2 rc δR) ∧
        (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
            n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x α1 α2 rc δR =
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
            (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
              n77_q18_IBL (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
                n43_D (n62_s_t x) (I * n62_s_t x * s) N) x α1 α2 rc δR)) ∧
      (∀ (N : ℕ) (c₁ c u : ℝ), N * ‖n62_s_t x‖ ≤ c₁ → 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
        2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 →
        ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, π * Real.cos α1 - c₁ ≤
          ‖(σ : ℂ) * (I * n62_s_t x * s + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
            I * π * (2 * m + 1)‖) := by
  have hpi := Real.pi_pos
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex n77_q18_par
  have hs0 := n77_q18_s0_pos he1 he12 he2
  refine ⟨min (min x0 (1 / 4)) (n77_q18_s0 e1 e2 / 200),
    lt_min (lt_min hx0 (by norm_num)) (by positivity),
    fun x hx hxs h1 h2 g1 g1' g2 g2' δR hR1 hR2 hR3 a ↦ ?_⟩
  have hx1 : ‖x‖ ≤ x0 := hxs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxs0 : ‖x‖ ≤ n77_q18_s0 e1 e2 / 200 := hxs.trans (min_le_right _ _)
  have hg := n77_q18_GLs_of he1 he2 ha2 ha12 ha1 hrc hx hxs0 h1 h2 g1 g1' g2 g2'
  have hε : |arg x| ≤ 175 * π / 180 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨hH, hHE⟩ := n77_q18_homL hg a δR
  obtain ⟨-, hHE2⟩ := n77_q18_homL hg (1 / 2) δR
  refine ⟨hH, hHE2, fun N hc1 hcR hce ↦ ?_, fun N c₁ c u hN hc0 _ hu s hs j hj σ hσ m ↦ ?_⟩
  · exact n77_q18_shiftL n77_q18_par hC0 hΦ hg hx1 hx4 hε g1.le (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
      hR1 hR2 hR3 a hc1 hcR hce
  · exact n77_q18_segL ha2.le ha12.le (by linarith) hrc.le hN hc0 hu hs j hj σ hσ m

end MockTheta.N77
