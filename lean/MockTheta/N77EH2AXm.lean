module

public import MockTheta.N77EHReal
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 3: the left end point `x⁻` and `|f| ≤ 0.4790` on `[x_♭, x₀]`

On `(−π/2, x₀]`, `f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂))` (fact (i)): the real part is
strictly decreasing and the imaginary part non-increasing in `x` (`Cl₂` increases on `[0, π/3]`).
So `g(x) = Re(e^{−iφ}f(x)) = (Re f(x) + σ·Im f(x))/m` (`m = (1 + σ²)^{1/2}`) is strictly
decreasing on `[x_♭, x₀]`, with `g(x_♭) ≥ γ + 0.016` by (e1) and `g(x₀) = 0 < γ`. Hence
`x⁻ = n77_e_xm σ` (a chosen point of `[x_♭, x₀]` with `g = γ`) lies in `(x_♭, x₀)`, it is the
only real `x < x₀` with `g(x) = γ` (for `x ≤ x_♭` fact (iv) gives `g ≥ γ + 0.016`), and
`g ≥ γ` on `(−∞, x⁻]` (`n77_e_hgp2a_xm_spec`). Both parts of `f(x)` are nonnegative and decrease
in `x` on `[x_♭, x₀]`, so `|f(x)| ≤ |f(x_♭)| ≤ 0.4790` there (`n77_e_hgp2a_norm_le`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

open MockTheta.V189

/-- `((x_♭ : ℝ) : ℂ) = −1.47`. -/
lemma n77_e_hxb_cast : ((n77_e_xb : ℝ) : ℂ) = (-1.47 : ℂ) := by
  rw [n77_e_xb]; push_cast; ring

/-- The bound for `x ≤ −π/2`, from (e6) and (e7). -/
lemma n77_e_hfar_bound {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) {R J : ℝ}
    (hR : π ^ 2 / 24 ≤ R) (hJ : 0 ≤ J) (hRJ : V210.Vcl / 2 ≤ J ∨ 6.5 ≤ R) :
    n76_ss_gam σ + 0.016 ≤ 1 / √(1 + σ ^ 2) * R + σ / √(1 + σ ^ 2) * J := by
  have hp := Real.pi_gt_d6
  have hm0 : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < 1 / √(1 + σ ^ 2) := by positivity
  have hs : 0 ≤ σ / √(1 + σ ^ 2) := div_nonneg (by linarith) hm0.le
  have e6 := n77_e_e6 hσ0 hσ1
  have e7 := n77_e_e7 hσ0 hσ1
  rw [Real.cos_arctan, Real.sin_arctan] at e6
  rw [Real.cos_arctan] at e7
  have hR0 : 0.411 ≤ R := le_trans (by nlinarith) hR
  rcases hRJ with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hR0 hc.le, mul_le_mul_of_nonneg_left h hs]
  · have : 6.5 * (1 / √(1 + σ ^ 2)) ≤ 1 / √(1 + σ ^ 2) * R := by nlinarith
    have : 0 ≤ σ / √(1 + σ ^ 2) * J := mul_nonneg hs hJ
    nlinarith

/-- `g(x)` for real `x` with `−π/2 < x < 3π/2`, by fact (i). -/
lemma n77_e_hgp2a_g_real (σ : ℝ) {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    n71_gp_g σ x = 1 / √(1 + σ ^ 2) * (3 / 8 * (x + π / 6) ^ 2) +
      σ / √(1 + σ ^ 2) * ((V210.Vcl - Cl2 (x + π / 2)) / 2) := by
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im h1 h2
  rw [n71_gp_g_eq, hre, him]

lemma n77_e_hgp2a_x0_lt : n77_e_xb < n71_gp_x0 := by
  have := Real.pi_lt_d2; rw [n77_e_xb, n71_gp_x0]; linarith

/-- `g` is strictly decreasing on `[x_♭, x₀]` (`σ ≥ 0`). -/
lemma n77_e_hgp2a_g_anti {σ : ℝ} (hσ : 0 ≤ σ) :
    StrictAntiOn (fun x : ℝ ↦ n71_gp_g σ x) (Icc n77_e_xb n71_gp_x0) := by
  intro a ha b hb hab
  have hp := Real.pi_gt_three
  simp only [n77_e_xb, n71_gp_x0, mem_Icc] at ha hb
  simp only
  rw [n77_e_hgp2a_g_real σ (by linarith) (by linarith), n77_e_hgp2a_g_real σ (by linarith)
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

lemma n77_e_hgp2a_g_cont (σ : ℝ) :
    ContinuousOn (fun x : ℝ ↦ n71_gp_g σ x) (Icc n77_e_xb n71_gp_x0) := by
  have hp := Real.pi_gt_three
  have hc : Continuous (fun x : ℝ ↦ 1 / √(1 + σ ^ 2) * (3 / 8 * (x + π / 6) ^ 2) +
      σ / √(1 + σ ^ 2) * ((V210.Vcl - Cl2 (x + π / 2)) / 2)) := by
    have := continuous_Cl2
    fun_prop
  refine hc.continuousOn.congr fun x hx ↦ ?_
  simp only [n77_e_xb, n71_gp_x0, mem_Icc] at hx
  exact n77_e_hgp2a_g_real σ (by linarith) (by linarith)

lemma n77_e_hgp2a_g_x0 (σ : ℝ) : n71_gp_g σ n71_gp_x0 = 0 := by
  have hp := Real.pi_gt_three
  rw [n77_e_hgp2a_g_real σ (by rw [n71_gp_x0]; linarith) (by rw [n71_gp_x0]; linarith), n71_gp_x0,
    show -(π / 6) + π / 2 = π / 3 by ring, ← V210.Vcl_eq]
  ring

lemma n77_e_hgp2a_g_xb {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    n76_ss_gam σ + 0.03 ≤ n71_gp_g σ n77_e_xb := by
  rw [n71_gp_g, n77_e_hxb_cast]; exact n77_e_e1 hσ0 hσ1

/-- Fact (iv): for real `x ≤ x_♭` and `0.35 ≤ σ ≤ 20`, `g(x) ≥ γ(σ) + 0.016`. -/
theorem n77_e_hfact_iv : ∀ x : ℝ, x ≤ n77_e_xb → ∀ σ ∈ Icc (0.35 : ℝ) 20,
    n76_ss_gam σ + 0.016 ≤ n71_gp_g σ x := by
  intro x hx σ hσ
  have hp := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  rw [n77_e_xb] at hx
  rw [n71_gp_g, n71_c2_rot_arctan]
  rcases le_or_gt x (-(π / 2)) with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := n71_c2_far x h
    refine n77_e_hfar_bound hσ.1 hσ.2 h1 h2 ?_
    rcases le_or_gt (-(3 * π / 2)) x with h' | h'
    · exact Or.inl (h3 h')
    · exact Or.inr (h4 h'.le)
  · have hE' := n77_e_hgp2a_g_xb hσ.1 hσ.2
    rw [n71_gp_g, n71_c2_rot_arctan, n77_e_xb] at hE'
    obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) h (by linarith)
    obtain ⟨hre', him'⟩ := n71_c2_fi_re_im (x := -1.47) (by linarith) (by linarith)
    have hc : 0 < 1 / √(1 + σ ^ 2) := by positivity
    have hs : 0 ≤ σ / √(1 + σ ^ 2) := div_nonneg (by linarith [hσ.1]) (Real.sqrt_nonneg _)
    have hR : (n71_fi ((-1.47 : ℝ) : ℂ)).re ≤ (n71_fi x).re := by
      rw [hre, hre']; nlinarith
    have hJ : (n71_fi ((-1.47 : ℝ) : ℂ)).im ≤ (n71_fi x).im := by
      rw [him, him']
      have := Cl2_monotoneOn (a := x + π / 2) (b := -1.47 + π / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hR hc.le, mul_le_mul_of_nonneg_left hJ hs]

/-- `x⁻` has `g(x⁻) = γ` and lies in `[x_♭, x₀]`. -/
lemma n77_e_hgp2a_xm_mem {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    n77_e_xm σ ∈ Icc n77_e_xb n71_gp_x0 ∧ n71_gp_g σ (n77_e_xm σ) = n76_ss_gam σ := by
  have hex : ∃ x ∈ Icc n77_e_xb n71_gp_x0, n71_gp_g σ x = n76_ss_gam σ := by
    have h1 := n77_e_hgp2a_g_xb hσ0 hσ1
    have h2 := n77_e_hgp2a_g_x0 σ
    have hγ := n77_e_hgam_pos σ
    exact intermediate_value_Icc' n77_e_hgp2a_x0_lt.le (n77_e_hgp2a_g_cont σ)
      ⟨by rw [h2]; linarith, by linarith⟩
  unfold n77_e_xm
  split_ifs
  exact hex.choose_spec

/-- **`x⁻` (Lemma P286, step 3)**: `x_♭ < x⁻ < x₀`, `g(x⁻) = γ`, `g ≥ γ` on `(−∞, x⁻]`, and
`x⁻` is the only real `x ∈ (−1.54, x₀)` with `g(x) = γ` (`0.35 ≤ σ ≤ 20`, given (e1)). -/
theorem n77_e_hgp2a_xm_spec {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    n77_e_xb < n77_e_xm σ ∧ n77_e_xm σ < n71_gp_x0 ∧ n71_gp_g σ (n77_e_xm σ) = n76_ss_gam σ ∧
    (∀ x : ℝ, x ≤ n77_e_xm σ → n76_ss_gam σ ≤ n71_gp_g σ x) ∧
    (∀ x : ℝ, -1.54 < x → x < n71_gp_x0 → n71_gp_g σ x = n76_ss_gam σ → x = n77_e_xm σ) := by
  obtain ⟨hmem, hg⟩ := n77_e_hgp2a_xm_mem hσ0 hσ1
  have hγ := n77_e_hgam_pos σ
  have hb := n77_e_hgp2a_g_xb hσ0 hσ1
  have hiv : ∀ x : ℝ, x ≤ n77_e_xb → n76_ss_gam σ + 0.016 ≤ n71_gp_g σ x := fun x hx ↦
    by have := n77_e_hfact_iv x hx σ ⟨hσ0, hσ1⟩; linarith
  have hanti := n77_e_hgp2a_g_anti (σ := σ) (by linarith)
  have hne_b : n77_e_xm σ ≠ n77_e_xb := by
    intro h; rw [h] at hg; linarith
  have hne_0 : n77_e_xm σ ≠ n71_gp_x0 := by
    intro h; rw [h, n77_e_hgp2a_g_x0] at hg; linarith
  refine ⟨lt_of_le_of_ne hmem.1 hne_b.symm, lt_of_le_of_ne hmem.2 hne_0, hg, fun x hx ↦ ?_,
    fun x _ hx0 hgx ↦ ?_⟩
  · rcases le_or_gt x n77_e_xb with h | h
    · linarith [hiv x h]
    · rw [← hg]
      exact hanti.antitoneOn ⟨h.le, hx.trans hmem.2⟩ hmem hx
  · rcases le_or_gt x n77_e_xb with h | h
    · linarith [hiv x h]
    · exact hanti.injOn ⟨h.le, hx0.le⟩ hmem (hgx.trans hg.symm)

/-- **`|f| ≤ 0.4790` on `[x_♭, x₀]`** (Lemma P286, step 5), by Lemma P285 (b): both parts of
`f(x)` are nonnegative and decrease in `x` there. -/
theorem n77_e_hgp2a_norm_le {x : ℝ} (h1 : n77_e_xb ≤ x) (h2 : x ≤ n71_gp_x0) :
    ‖n71_fi x‖ ≤ 0.4790 := by
  have hp := Real.pi_gt_three
  rw [n77_e_xb] at h1; rw [n71_gp_x0] at h2
  have hB : ‖n71_fi ((n77_e_xb : ℝ) : ℂ)‖ ≤ 0.4790 := by
    rw [n77_e_hxb_cast]; exact n76_lemP285_b.2.2.2.2.1
  refine le_trans ?_ hB
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  obtain ⟨hre', him'⟩ := n71_c2_fi_re_im (x := n77_e_xb) (by rw [n77_e_xb]; linarith)
    (by rw [n77_e_xb]; linarith)
  rw [n77_e_xb] at hre' him'
  have hCl : Cl2 (-1.47 + π / 2) ≤ Cl2 (x + π / 2) :=
    Cl2_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hCl2 : Cl2 (x + π / 2) ≤ V210.Vcl := by
    rw [V210.Vcl_eq]
    exact Cl2_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hr0 : 0 ≤ (n71_fi x).re := by rw [hre]; positivity
  have hi0 : 0 ≤ (n71_fi x).im := by rw [him]; linarith
  have hr : (n71_fi x).re ≤ (n71_fi n77_e_xb).re := by
    rw [hre, n77_e_xb, hre']; nlinarith
  have hi : (n71_fi x).im ≤ (n71_fi n77_e_xb).im := by
    rw [him, n77_e_xb, him']; linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith

end MockTheta.N77
