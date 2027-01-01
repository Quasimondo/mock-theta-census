module

public import MockTheta.N71GP270Defs
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 3: the left end point `x⁻` and `|f| ≤ 0.3752` on `[x_♭, x₀]`

On `(−π/2, x₀]`, `f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂))` (fact (i)): the real part is
strictly decreasing and the imaginary part non-increasing in `x` (`Cl₂` increases on `[0, π/3]`).
So `g(x) = Re(e^{−iφ}f(x)) = (Re f(x) + σ·Im f(x))/m` (`m = (1 + σ²)^{1/2}`) is strictly
decreasing on `[x_♭, x₀]`, with `g(x_♭) ≥ γ + 0.016` by (e1) and `g(x₀) = 0 < γ`. Hence
`x⁻ = n71_gp_xm σ` (a chosen point of `[x_♭, x₀]` with `g = γ`) lies in `(x_♭, x₀)`, it is the
only real `x < x₀` with `g(x) = γ` (for `x ≤ x_♭` fact (iv) gives `g ≥ γ + 0.016`), and
`g ≥ γ` on `(−∞, x⁻]` (`n71_gp2a_xm_spec`). Both parts of `f(x)` are nonnegative and decrease
in `x` on `[x_♭, x₀]`, so `|f(x)| ≤ |f(x_♭)| ≤ 0.3752` there (`n71_gp2a_norm_le`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

lemma n71_gp2a_gam_pos (σ : ℝ) : 0.02 ≤ n71_gam σ := by
  rw [n71_gam]; linarith [le_max_left 0 (V210.Vcl * σ / (2 * √(1 + σ ^ 2)) -
    V210.Vcl * √(1 + σ ^ 2) / 16)]

/-- `g(x)` for real `x` with `−π/2 < x < 3π/2`, by fact (i). -/
lemma n71_gp2a_g_real (σ : ℝ) {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    n71_gp_g σ x = 1 / √(1 + σ ^ 2) * (3 / 8 * (x + π / 6) ^ 2) +
      σ / √(1 + σ ^ 2) * ((V210.Vcl - Cl2 (x + π / 2)) / 2) := by
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im h1 h2
  rw [n71_gp_g_eq, hre, him]

lemma n71_gp2a_x0_lt : n71_gp_xb < n71_gp_x0 := by
  have := Real.pi_gt_three; rw [n71_gp_xb, n71_gp_x0]; linarith

/-- `g` is strictly decreasing on `[x_♭, x₀]` (`σ ≥ 0`). -/
lemma n71_gp2a_g_anti {σ : ℝ} (hσ : 0 ≤ σ) :
    StrictAntiOn (fun x : ℝ ↦ n71_gp_g σ x) (Icc n71_gp_xb n71_gp_x0) := by
  intro a ha b hb hab
  have hp := Real.pi_gt_three
  simp only [n71_gp_xb, n71_gp_x0, mem_Icc] at ha hb
  simp only
  rw [n71_gp2a_g_real σ (by linarith) (by linarith), n71_gp2a_g_real σ (by linarith)
    (by linarith)]
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < 1 / √(1 + σ ^ 2) := by positivity
  have hs : 0 ≤ σ / √(1 + σ ^ 2) := div_nonneg hσ hm.le
  have hsq : (b + π / 6) ^ 2 < (a + π / 6) ^ 2 := by nlinarith
  have hCl : Cl2 (a + π / 2) ≤ Cl2 (b + π / 2) :=
    Cl2_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have e1 := mul_lt_mul_of_pos_left hsq hc
  have e2 := mul_le_mul_of_nonneg_left (show (V210.Vcl - Cl2 (b + π / 2)) / 2 ≤
    (V210.Vcl - Cl2 (a + π / 2)) / 2 by linarith) hs
  nlinarith

lemma n71_gp2a_g_cont (σ : ℝ) :
    ContinuousOn (fun x : ℝ ↦ n71_gp_g σ x) (Icc n71_gp_xb n71_gp_x0) := by
  have hp := Real.pi_gt_three
  have hc : Continuous (fun x : ℝ ↦ 1 / √(1 + σ ^ 2) * (3 / 8 * (x + π / 6) ^ 2) +
      σ / √(1 + σ ^ 2) * ((V210.Vcl - Cl2 (x + π / 2)) / 2)) := by
    have := continuous_Cl2
    fun_prop
  refine hc.continuousOn.congr fun x hx ↦ ?_
  simp only [n71_gp_xb, n71_gp_x0, mem_Icc] at hx
  exact n71_gp2a_g_real σ (by linarith) (by linarith)

lemma n71_gp2a_g_x0 (σ : ℝ) : n71_gp_g σ n71_gp_x0 = 0 := by
  have hp := Real.pi_gt_three
  rw [n71_gp2a_g_real σ (by rw [n71_gp_x0]; linarith) (by rw [n71_gp_x0]; linarith), n71_gp_x0,
    show -(π / 6) + π / 2 = π / 3 by ring, ← V210.Vcl_eq]
  ring

lemma n71_gp2a_g_xb (hE : n71_c2_E1) {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) :
    n71_gam σ + 0.016 ≤ n71_gp_g σ n71_gp_xb := hE σ ⟨hσ0, hσ1⟩

/-- `x⁻` has `g(x⁻) = γ` and lies in `[x_♭, x₀]`. -/
lemma n71_gp2a_xm_mem (hE : n71_c2_E1) {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) :
    n71_gp_xm σ ∈ Icc n71_gp_xb n71_gp_x0 ∧ n71_gp_g σ (n71_gp_xm σ) = n71_gam σ := by
  have hex : ∃ x ∈ Icc n71_gp_xb n71_gp_x0, n71_gp_g σ x = n71_gam σ := by
    have h1 := n71_gp2a_g_xb hE hσ0 hσ1
    have h2 := n71_gp2a_g_x0 σ
    have hγ := n71_gp2a_gam_pos σ
    exact intermediate_value_Icc' n71_gp2a_x0_lt.le (n71_gp2a_g_cont σ)
      ⟨by rw [h2]; linarith, by linarith⟩
  unfold n71_gp_xm
  split_ifs
  exact hex.choose_spec

/-- **`x⁻` (Lemma P270, step 3)**: `x_♭ < x⁻ < x₀`, `g(x⁻) = γ`, `g ≥ γ` on `(−∞, x⁻]`, and
`x⁻` is the only real `x ∈ (−1.42, x₀)` with `g(x) = γ` (`0.4 ≤ σ ≤ 8`, given (e1)). -/
theorem n71_gp2a_xm_spec (hE : n71_c2_E1) {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) :
    n71_gp_xb < n71_gp_xm σ ∧ n71_gp_xm σ < n71_gp_x0 ∧ n71_gp_g σ (n71_gp_xm σ) = n71_gam σ ∧
    (∀ x : ℝ, x ≤ n71_gp_xm σ → n71_gam σ ≤ n71_gp_g σ x) ∧
    (∀ x : ℝ, -1.42 < x → x < n71_gp_x0 → n71_gp_g σ x = n71_gam σ → x = n71_gp_xm σ) := by
  obtain ⟨hmem, hg⟩ := n71_gp2a_xm_mem hE hσ0 hσ1
  have hγ := n71_gp2a_gam_pos σ
  have hb := n71_gp2a_g_xb hE hσ0 hσ1
  have hiv : ∀ x : ℝ, x ≤ n71_gp_xb → n71_gam σ + 0.016 ≤ n71_gp_g σ x := fun x hx ↦
    n71_c2_fact_iv hE x hx σ ⟨hσ0, hσ1⟩
  have hanti := n71_gp2a_g_anti (σ := σ) (by linarith)
  have hne_b : n71_gp_xm σ ≠ n71_gp_xb := by
    intro h; rw [h] at hg; linarith
  have hne_0 : n71_gp_xm σ ≠ n71_gp_x0 := by
    intro h; rw [h, n71_gp2a_g_x0] at hg; linarith
  refine ⟨lt_of_le_of_ne hmem.1 hne_b.symm, lt_of_le_of_ne hmem.2 hne_0, hg, fun x hx ↦ ?_,
    fun x _ hx0 hgx ↦ ?_⟩
  · rcases le_or_gt x n71_gp_xb with h | h
    · linarith [hiv x h]
    · rw [← hg]
      exact hanti.antitoneOn ⟨h.le, hx.trans hmem.2⟩ hmem hx
  · rcases le_or_gt x n71_gp_xb with h | h
    · linarith [hiv x h]
    · exact hanti.injOn ⟨h.le, hx0.le⟩ hmem (hgx.trans hg.symm)

/-- **`|f| ≤ 0.3752` on `[x_♭, x₀]`** (Lemma P270, step 5), given the first clause of Lemma
P269 (b): both parts of `f(x)` are nonnegative and decrease in `x` there. -/
theorem n71_gp2a_norm_le (hB : n71_gp_HypB) {x : ℝ} (h1 : n71_gp_xb ≤ x) (h2 : x ≤ n71_gp_x0) :
    ‖n71_fi x‖ ≤ 0.3752 := by
  have hp := Real.pi_gt_three
  rw [n71_gp_xb] at h1; rw [n71_gp_x0] at h2
  refine le_trans ?_ hB
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  obtain ⟨hre', him'⟩ := n71_c2_fi_re_im (x := n71_gp_xb) (by rw [n71_gp_xb]; linarith)
    (by rw [n71_gp_xb]; linarith)
  rw [n71_gp_xb] at hre' him'
  have hCl : Cl2 (-(π / 2) + 0.19 + π / 2) ≤ Cl2 (x + π / 2) :=
    Cl2_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hCl2 : Cl2 (x + π / 2) ≤ V210.Vcl := by
    rw [V210.Vcl_eq]
    exact Cl2_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hr0 : 0 ≤ (n71_fi x).re := by rw [hre]; positivity
  have hi0 : 0 ≤ (n71_fi x).im := by rw [him]; linarith
  have hr : (n71_fi x).re ≤ (n71_fi n71_gp_xb).re := by
    rw [hre, n71_gp_xb, hre']; nlinarith
  have hi : (n71_fi x).im ≤ (n71_fi n71_gp_xb).im := by
    rw [him, n71_gp_xb, him']; linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith

end MockTheta.N71
