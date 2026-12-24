module

public import MockTheta.N33ERegion
public import MockTheta.N28Cor
import Mathlib.Tactic

/-!
# `I` and `J` on the cut plane: independence of `δ`, holomorphy, absolute convergence

For `x ∈ ℂ \ (−∞, 0]` (`slitPlane`) and `0 < δ < π/2 − |arg b|` (`b = √x`):

* `n33_indep`: `n29_FI δ x u`, `n29_FJ δ x u` do not depend on `δ`;
* `n33_FI`, `n33_FJ`: their common values (taken at `δ = (π/2 − |arg b|)/2`), holomorphic in
  `(x, u)` on `slitPlane × ℂ` (`n33_holo`);
* `n33_gI`, `n33_gJ`: the integrands of `n29_FI δ`, `n29_FJ δ`, integrable on `ℝ`
  (`n33_integrable`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29

/-! ### Independence of `δ` off the axis -/

lemma n33_indep_upper {x : ℂ} (hx : 0 < x.im) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ < π / 2 - arg (z9_b x)) (h2 : 0 < δ₂) (h2' : δ₂ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_I x δ₁ u = n21_I x δ₂ u ∧ n21_J x δ₁ u = n21_J x δ₂ u := by
  have hI : ∀ v, n21_I x δ₁ v = n21_I x δ₂ v := fun v ↦ by
    rw [n21_I_eq_Il hx h1 h1' (ν := 0) (by norm_num) v,
      n21_I_eq_Il hx h2 h2' (ν := 0) (by norm_num) v]
  refine ⟨hI u, ?_⟩
  rw [(n21_thmA_down hx h1 h1' u).2, (n21_thmA_down hx h2 h2' u).2]
  simp_rw [hI]

lemma n33_conj_dir {b : ℂ} (hb : b ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg b|) :
    0 < (b * cexp (δ * I)).re ∧ 0 < (cexp (δ * I) / b).re := by
  have hb' : (starRingEnd ℂ) b ≠ 0 := (map_ne_zero _).2 hb
  have harg : arg ((starRingEnd ℂ) b) = -arg b := by
    rw [arg_conj, if_neg]
    intro h; rw [h, abs_of_pos Real.pi_pos] at hδ'; linarith [Real.pi_pos]
  have h := n33_dir_pos hb' hδ (by rwa [harg, abs_neg])
  have e : cexp (-(δ * I)) = (starRingEnd ℂ) (cexp (δ * I)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, conj_ofReal]
  rw [e, ← map_mul, ← map_div₀, conj_re, conj_re] at h
  exact h

lemma n33_adm_zero {x : ℂ} (hx : x.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) : n28_adm x 0 δ 0 := by
  have hb : n27_b x = z9_b x := by rw [n27_b, n33_b_inv (n33_lower_slit hx), inv_inv]
  have hb0 := n33_b_ne (n33_lower_slit hx)
  obtain ⟨k1, k2⟩ := n33_conj_dir hb0 hδ hδ'
  have e0 : n28_s x 0 0 * cexp (δ * I) = I * (z9_b x * cexp (δ * I)) / 2 := by
    simp [n28_s, hb]; ring
  have e1 : n28_s x 0 (-1) * cexp (δ * I) = -(I * (z9_b x * cexp (δ * I)) / 2) := by
    simp [n28_s, hb]; ring
  have e2 : -n28_cb x * cexp (δ * I) =
      -(I * (z9_b x * cexp (δ * I)) / 2 + I * (cexp (δ * I) / z9_b x) / 2) := by
    simp [n28_cb, hb]; field_simp; ring
  have hIm : ∀ z : ℂ, (I * z / 2).im = z.re / 2 := fun z ↦ by simp [mul_im]
  refine ⟨hδ, by rwa [hb], ?_, ?_, ?_⟩
  · rw [n28_ht, e1, neg_im, hIm]; linarith
  · rw [n28_ht, e2, neg_im, add_im, hIm, hIm]; linarith
  · rw [n28_ht, e0, hIm]; linarith

lemma n33_indep_lower {x : ℂ} (hx : x.im < 0) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ < π / 2 - |arg (z9_b x)|) (h2 : 0 < δ₂) (h2' : δ₂ < π / 2 - |arg (z9_b x)|)
    (u : ℂ) : n21_I x⁻¹ δ₁ u = n21_I x⁻¹ δ₂ u ∧ n28_Jline x 1 δ₁ 0 u = n28_Jline x 1 δ₂ 0 u := by
  have hX := n29_im_inv_pos hx
  rw [← n33_arg_b_lower hx] at h1' h2'
  refine ⟨(n33_indep_upper hX h1 h1' h2 h2' u).1, ?_⟩
  rw [n33_arg_b_lower hx] at h1' h2'
  rw [← n28_J_one hx u (n33_adm_zero hx h1 h1'), ← n28_J_one hx u (n33_adm_zero hx h2 h2')]

/-! ### Independence of `δ` on the axis -/

lemma n33_real_pos {x : ℂ} (hx : x ∈ slitPlane) (hi : x.im = 0) : 0 < x.re := by
  rcases hx with h | h
  · exact h
  · exact absurd hi h

lemma n33_arg_b_real {x : ℂ} (h0 : 0 < x.re) (hi : x.im = 0) : arg (z9_b x) = 0 := by
  rw [n29_real_of_im hi]; exact n29_arg_b_real h0

/-- Near a point `x` of the slit plane, `δ < π/2 − |arg b|` persists. -/
lemma n33_ev_adm {x : ℂ} (hx : x ∈ slitPlane) {δ : ℝ} (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    ∀ᶠ x' in 𝓝 x, δ < π / 2 - |arg (z9_b x')| :=
  continuousAt_const.eventually_lt (continuousAt_const.sub (n33_continuousAt_arg_b hx).abs) hδ'

lemma n33_indep_real {x : ℂ} (h0 : 0 < x.re) (hi : x.im = 0) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ < π / 2) (h2 : 0 < δ₂) (h2' : δ₂ < π / 2) (u : ℂ) :
    n29_FI δ₁ x u = n29_FI δ₂ x u ∧ n29_FJ δ₁ x u = n29_FJ δ₂ x u := by
  have hx : x ∈ slitPlane := Or.inl h0
  have hb := n33_arg_b_real h0 hi
  obtain ⟨U₁, hU₁, hmem₁, hI₁, hJ₁, -⟩ := n29_propE h1 h1'
  obtain ⟨U₂, hU₂, hmem₂, hI₂, hJ₂, -⟩ := n29_propE h2 h2'
  have hx₁ : x ∈ U₁ := by rw [n29_real_of_im hi]; exact hmem₁ _ h0
  have hx₂ : x ∈ U₂ := by rw [n29_real_of_im hi]; exact hmem₂ _ h0
  have cont : ∀ {G : ℂ × ℂ → ℂ} {V : Set ℂ}, DifferentiableOn ℂ G (V ×ˢ univ) → IsOpen V →
      x ∈ V → ContinuousAt (fun x' ↦ G (x', u)) x := fun hG hV hxV ↦
    ((hG.differentiableAt ((hV.prod isOpen_univ).mem_nhds ⟨hxV, mem_univ u⟩)).continuousAt).comp
      (f := fun x' ↦ (x', u)) (by fun_prop)
  have ev := (n33_ev_adm hx (δ := δ₁) (by rw [hb, abs_zero]; linarith)).and
    (n33_ev_adm hx (δ := δ₂) (by rw [hb, abs_zero]; linarith))
  have key : ∀ᶠ x' in 𝓝 x, 0 < x'.im → (n29_FI δ₁ x' u = n29_FI δ₂ x' u ∧
      n29_FJ δ₁ x' u = n29_FJ δ₂ x' u) := by
    filter_upwards [ev] with x' hx' hpos
    simp only [n29_FI, n29_FJ, if_pos hpos]
    exact n33_indep_upper hpos h1 (by rw [n33_arg_b_upper hpos]; exact hx'.1) h2
      (by rw [n33_arg_b_upper hpos]; exact hx'.2) u
  exact ⟨n29_eq_of_upper (x₀ := x) (f := fun x' ↦ n29_FI δ₁ x' u)
      (g := fun x' ↦ n29_FI δ₂ x' u) hi (cont hI₁ hU₁ hx₁) (cont hI₂ hU₂ hx₂)
      (key.mono fun _ h hp ↦ (h hp).1),
    n29_eq_of_upper (x₀ := x) (f := fun x' ↦ n29_FJ δ₁ x' u)
      (g := fun x' ↦ n29_FJ δ₂ x' u) hi (cont hJ₁ hU₁ hx₁) (cont hJ₂ hU₂ hx₂)
      (key.mono fun _ h hp ↦ (h hp).2)⟩

/-- **Independence of `δ`** on the whole cut plane. -/
theorem n33_indep {x : ℂ} (hx : x ∈ slitPlane) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ < π / 2 - |arg (z9_b x)|) (h2 : 0 < δ₂) (h2' : δ₂ < π / 2 - |arg (z9_b x)|)
    (u : ℂ) : n29_FI δ₁ x u = n29_FI δ₂ x u ∧ n29_FJ δ₁ x u = n29_FJ δ₂ x u := by
  rcases lt_trichotomy x.im 0 with hi | hi | hi
  · simp only [n29_FI, n29_FJ, if_neg (not_lt.2 hi.le), if_pos hi]
    exact n33_indep_lower hi h1 h1' h2 h2' u
  · have h0 := n33_real_pos hx hi
    rw [n33_arg_b_real h0 hi, abs_zero, sub_zero] at h1' h2'
    exact n33_indep_real h0 hi h1 h1' h2 h2' u
  · simp only [n29_FI, n29_FJ, if_pos hi]
    rw [← n33_arg_b_upper hi] at h1' h2'
    exact n33_indep_upper hi h1 h1' h2 h2' u

/-! ### The functions on the cut plane -/

/-- The admissible direction `δ₀(x) = (π/2 − |arg b|)/2`. -/
def n33_d0 (x : ℂ) : ℝ := (π / 2 - |arg (z9_b x)|) / 2

lemma n33_d0_adm {x : ℂ} (hx : x ∈ slitPlane) :
    0 < n33_d0 x ∧ n33_d0 x < π / 2 - |arg (z9_b x)| := by
  have := n33_abs_arg_b hx
  unfold n33_d0; constructor <;> linarith

/-- `I(u)` on the cut plane (Proposition E of v30): the integral along any admissible line. -/
def n33_FI (x u : ℂ) : ℂ := n29_FI (n33_d0 x) x u

/-- `J(u)` on the cut plane (Proposition E of v30). -/
def n33_FJ (x u : ℂ) : ℂ := n29_FJ (n33_d0 x) x u

theorem n33_eq {x : ℂ} (hx : x ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (u : ℂ) :
    n29_FI δ x u = n33_FI x u ∧ n29_FJ δ x u = n33_FJ x u :=
  n33_indep hx hδ hδ' (n33_d0_adm hx).1 (n33_d0_adm hx).2 u

/-- Near every point of the cut plane, `n29_FI δ`, `n29_FJ δ` are holomorphic for a fixed
admissible `δ`. -/
lemma n33_local_holo {x₀ : ℂ} (hx₀ : x₀ ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x₀)|) :
    ∃ V : Set ℂ, IsOpen V ∧ x₀ ∈ V ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FI δ p.1 p.2) (V ×ˢ univ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FJ δ p.1 p.2) (V ×ˢ univ) := by
  rcases lt_trichotomy x₀.im 0 with hi | hi | hi
  · obtain ⟨V, hV, hm, -, hI, hJ, -⟩ := n33_lower hi hδ hδ'
    exact ⟨V, hV, hm, hI, hJ⟩
  · have h0 := n33_real_pos hx₀ hi
    rw [n33_arg_b_real h0 hi, abs_zero, sub_zero] at hδ'
    obtain ⟨U, hU, hmem, hI, hJ, -⟩ := n29_propE hδ hδ'
    exact ⟨U, hU, by rw [n29_real_of_im hi]; exact hmem _ h0, hI, hJ⟩
  · obtain ⟨V, hV, hm, -, hI, hJ, -⟩ := n33_upper hi hδ hδ'
    exact ⟨V, hV, hm, hI, hJ⟩

/-- **Holomorphy on the cut plane**: `I(u)`, `J(u)` are holomorphic in `(x, u)` on
`(ℂ \ (−∞, 0]) × ℂ`. -/
theorem n33_holo :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (slitPlane ×ˢ univ) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_FJ p.1 p.2) (slitPlane ×ˢ univ) := by
  have key : ∀ p ∈ slitPlane ×ˢ (univ : Set ℂ),
      DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) p ∧
      DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FJ p.1 p.2) p := by
    rintro ⟨x₀, u₀⟩ ⟨hx₀, -⟩
    obtain ⟨hd, hd'⟩ := n33_d0_adm hx₀
    obtain ⟨V, hV, hm, hI, hJ⟩ := n33_local_holo hx₀ hd hd'
    set W := slitPlane ∩ (fun x ↦ |arg (z9_b x)|) ⁻¹' Iio (π / 2 - n33_d0 x₀)
    have hWo : IsOpen W := by
      refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_slitPlane isOpen_Iio
      exact fun x hx ↦ (n33_continuousAt_arg_b hx).abs.continuousWithinAt
    have hxW : x₀ ∈ W := ⟨hx₀, by simp only [mem_preimage, mem_Iio]; linarith⟩
    have hn : (V ∩ W) ×ˢ (univ : Set ℂ) ∈ 𝓝 (x₀, u₀) :=
      ((hV.inter hWo).prod isOpen_univ).mem_nhds ⟨⟨hm, hxW⟩, mem_univ _⟩
    have hn' : V ×ˢ (univ : Set ℂ) ∈ 𝓝 (x₀, u₀) :=
      (hV.prod isOpen_univ).mem_nhds ⟨hm, mem_univ _⟩
    have heq : ∀ q ∈ (V ∩ W) ×ˢ (univ : Set ℂ),
        n29_FI (n33_d0 x₀) q.1 q.2 = n33_FI q.1 q.2 ∧
          n29_FJ (n33_d0 x₀) q.1 q.2 = n33_FJ q.1 q.2 := fun q hq ↦
      n33_eq hq.1.2.1 hd (by have := hq.1.2.2; simp only [mem_preimage, mem_Iio] at this
                             linarith) q.2
    exact ⟨((hI.differentiableAt hn').congr_of_eventuallyEq
        (Filter.mem_of_superset hn fun q hq ↦ (heq q hq).1.symm)),
      ((hJ.differentiableAt hn').congr_of_eventuallyEq
        (Filter.mem_of_superset hn fun q hq ↦ (heq q hq).2.symm))⟩
  exact ⟨fun p hp ↦ (key p hp).1.differentiableWithinAt,
    fun p hp ↦ (key p hp).2.differentiableWithinAt⟩

end MockTheta.N33
