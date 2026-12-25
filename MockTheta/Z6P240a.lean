module

public import MockTheta.Z6P240aEdge
public import MockTheta.Z6P240aT0
public import MockTheta.Z6P240aT1
public import MockTheta.Z6P240aT2
public import MockTheta.Z6P240aT3
public import MockTheta.LemmaP242
import Mathlib.Tactic

/-!
# v210, Lemma P240 (a)

`f = A₀ − Φ` is analytic on the upper half-plane, a neighbourhood of `Ḡ`; `|f′| ≤ 6` on `Ḡ`;
`|f| > 0.27` on `∂G`; and `u₀ = i·log φ` is the only zero of `f` in `Ḡ`, a double zero.

The zeros are excluded without the argument principle: by the quadtree certificate
(`z6_t0_ok`–`z6_t3_ok`) on the half `Re u ≥ 0`, by the Taylor bound near `u₀` (`z6_disc`), and
by the symmetry `f(−ū) = \overline{f(u)}` on the half `Re u ≤ 0`.
-/

@[expose] public section

open Complex Metric Real Set
open scoped ComplexConjugate

namespace MockTheta.Z6

open MockTheta.Ball MockTheta.V210

/-- The whole quadtree on `[0, 0.8] × [0.005, 1.3]`. -/
def z6_tree : z6_QT := .n z6_t0 z6_t1 z6_t2 z6_t3

lemma z6_tree_ok : z6_treeOK z6_tree 0 (z6_X8 + 1) (z6_Y0 - 1) (z6_Y13 + 1) = true := by
  rw [z6_tree, z6_treeOK, z6_t0_ok, z6_t1_ok, z6_t2_ok, z6_t3_ok]; rfl

lemma z6_neg_conj_mem {u : ℂ} (hu : u ∈ z6_Gbar) : -conj u ∈ z6_Gbar := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  simp only [z6_Gbar, mem_ofPred_eq, neg_re, conj_re, neg_im, conj_im, neg_neg]
  exact ⟨by linarith, by linarith, h3, h4⟩

lemma z6_neg_conj_u0 : -conj u0 = u0 := by rw [conj_u0, neg_neg]

/-- No zero of `f` in `Ḡ ∩ {Re u ≥ 0}` other than `u₀`. -/
lemma z6_ne_zero_right {u : ℂ} (hu : u ∈ z6_Gbar) (hre : 0 ≤ u.re) (hne : u ≠ u0) :
    fF u ≠ 0 := by
  have hS := S_pos
  obtain ⟨c1, c2, c3, c4, c5, c6, -, -⟩ := z6_consts
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine z6_tree_spec z6_tree z6_tree_ok (by push_cast; positivity) ?_ ?_ ?_
    ⟨h1, h2, h3, h4⟩ hne
  · push_cast; nlinarith
  · push_cast; nlinarith
  · push_cast; nlinarith

/-- No zero of `f` in `Ḡ` other than `u₀`. -/
lemma z6_ne_zero {u : ℂ} (hu : u ∈ z6_Gbar) (hne : u ≠ u0) : fF u ≠ 0 := by
  rcases le_total 0 u.re with hre | hre
  · exact z6_ne_zero_right hu hre hne
  · have hv := z6_ne_zero_right (z6_neg_conj_mem hu) (by simp; linarith) (fun h ↦ hne (by
      rw [← z6_neg_conj_u0, ← h]; simp))
    rw [fF_neg_conj] at hv
    exact fun h ↦ hv (by rw [h, map_zero])

/-- `|f| > 0.27` on `Ḡ \ G`, the half `Re u ≥ 0`. -/
lemma z6_bdry_right {u : ℂ} (hu : u ∈ z6_Gbar) (hG : u ∉ Gset) (hre : 0 ≤ u.re) :
    0.27 < ‖fF u‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  simp only [Gset, mem_ofPred_eq, not_and_or, not_lt] at hG
  rcases hG with h | h | h
  · rw [abs_of_nonneg hre] at h
    exact z6_right_spec z6_rightL_ok ⟨h1, h2, h3, h4⟩ (le_antisymm h2 h)
  · exact z6_bot_spec z6_botL_ok ⟨h1, h2, h3, h4⟩ hre (le_antisymm h h3)
  · exact z6_top_spec z6_topL_ok ⟨h1, h2, h3, h4⟩ hre (le_antisymm h4 h)

/-- `|f| > 0.27` on `Ḡ \ G`. -/
lemma z6_bdry {u : ℂ} (hu : u ∈ z6_Gbar) (hG : u ∉ Gset) : 0.27 < ‖fF u‖ := by
  rcases le_total 0 u.re with hre | hre
  · exact z6_bdry_right hu hG hre
  · have hv := z6_bdry_right (z6_neg_conj_mem hu) (by
      simpa [Gset, abs_neg] using hG) (by simp; linarith)
    rwa [fF_neg_conj, Complex.norm_conj] at hv

/-- `Ḡ` is the closure of `G`. -/
lemma z6_closure : closure Gset = z6_Gbar := by
  have e : Gset = Ioo (-0.8) 0.8 ×ℂ Ioo 0.005 1.3 := by
    ext u
    simp only [Gset, mem_ofPred_eq, mem_reProdIm, mem_Ioo, abs_lt]
  have e2 : z6_Gbar = Icc (-0.8) 0.8 ×ℂ Icc 0.005 1.3 := by
    ext u
    simp only [z6_Gbar, mem_ofPred_eq, mem_reProdIm, mem_Icc, and_assoc]
  rw [e, e2, closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num)]

lemma z6_isOpen : IsOpen Gset := by
  have e : Gset = Ioo (-0.8) 0.8 ×ℂ Ioo 0.005 1.3 := by
    ext u
    simp only [Gset, mem_ofPred_eq, mem_reProdIm, mem_Ioo, abs_lt]
  rw [e]; exact isOpen_Ioo.reProdIm isOpen_Ioo

lemma z6_u0_mem : u0 ∈ Gset := by
  have h := z6_log_gold
  have h2 : Real.log goldenRatio < 1 := by
    rw [Real.log_lt_iff_lt_exp goldenRatio_pos]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith [goldenRatio_lt_two]
  simp only [Gset, mem_ofPred_eq, u0_im]
  refine ⟨by simp [u0]; norm_num, by linarith, by linarith⟩

/-- **v210, Lemma P240 (a).** `f = A₀ − Φ` is analytic on the upper half-plane, a neighbourhood
of `Ḡ = closure G`, with derivative `f′ = fD`; `|f′| ≤ 6` on `Ḡ`; `|f| > 0.27` on the boundary
`∂G = Ḡ \ G`; `u₀ = i·log φ` is the only zero of `f` in `Ḡ`; and it is a double zero:
`f(u₀) = f′(u₀) = 0`, `f″(u₀) = 1 + φ⁻¹/(2(1 − φ⁻¹)) ≠ 0`.

Scope: as stated in v210 (with `Ḡ` the closed rectangle `[−0.8, 0.8] × [0.005, 1.3]`); the
zero count is by exclusion (a certified quadtree in ball arithmetic and a Taylor bound on
`|u − u₀| ≤ 0.2`) in place of the argument principle, and gives the stronger statement that `u₀`
is the only zero in `Ḡ`.

[formalises: v210 Lemma P240 (a)] -/
theorem lemmaP240a :
    IsOpen {u : ℂ | 0 < u.im} ∧ closure Gset ⊆ {u : ℂ | 0 < u.im} ∧
      AnalyticOnNhd ℂ fF {u : ℂ | 0 < u.im} ∧
      (∀ u, 0 < u.im → HasDerivAt fF (Ball.fD u) u) ∧
      (∀ u ∈ closure Gset, ‖Ball.fD u‖ ≤ 6) ∧
      frontier Gset = closure Gset \ Gset ∧ (∀ u ∈ frontier Gset, 0.27 < ‖fF u‖) ∧
      u0 ∈ Gset ∧ (∀ u ∈ closure Gset, fF u = 0 ↔ u = u0) ∧
      fF u0 = 0 ∧ Ball.fD u0 = 0 ∧
      HasDerivAt Ball.fD (1 + goldenRatio⁻¹ / (2 * (1 - goldenRatio⁻¹)) : ℝ) u0 ∧
      (1 + goldenRatio⁻¹ / (2 * (1 - goldenRatio⁻¹)) : ℝ) ≠ 0 := by
  have hopen : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const continuous_im
  obtain ⟨hb1, hb2⟩ := z6_gold
  refine ⟨hopen, ?_, ?_, fun u hu ↦ hasDerivAt_fF hu, ?_, ?_, ?_, z6_u0_mem, ?_, fF_u0, fD_u0,
    ?_, ?_⟩
  · rw [z6_closure]; exact fun u hu ↦ z6_im_pos hu
  · have hd : DifferentiableOn ℂ fF {u : ℂ | 0 < u.im} := fun u hu ↦
      (hasDerivAt_fF hu).differentiableAt.differentiableWithinAt
    exact hd.analyticOnNhd hopen
  · rw [z6_closure]; exact fun u hu ↦ z6_norm_fD_le hu
  · rw [frontier, z6_isOpen.interior_eq]
  · rw [frontier, z6_isOpen.interior_eq, z6_closure]
    exact fun u hu ↦ z6_bdry hu.1 hu.2
  · rw [z6_closure]
    intro u hu
    refine ⟨fun h ↦ by_contra fun hne ↦ z6_ne_zero hu hne h, fun h ↦ h ▸ fF_u0⟩
  · have h := hasDerivAt_fD u0_im_pos
    rw [exp_I_u0] at h
    convert h using 1
    push_cast; ring
  · have : 0 < 1 - goldenRatio⁻¹ := by linarith
    positivity

end MockTheta.Z6
