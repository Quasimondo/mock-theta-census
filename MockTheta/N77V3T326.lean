module

public import MockTheta.N77V3P397
import Mathlib.Tactic

/-!
# v283 Theorem 326 beyond `Re t > 0`, given the continuation of `B_j`

`M₁ = n77_v3_M1`, `M₀ = n77_v3_M0` (cut-plane `J`, holomorphic on the `x`-cut plane), `t = −2πix`
(`N16.n16_t x`). The region `{Re x > 0} ∪ {Im x > 0}` is `−90° < arg x < 180°`, i.e.
`−180° < arg t < 90°`: the component of the intersection of the `x`- and `t`-cut planes that
contains `Re t > 0` and the ray `t = −i|t|` (`x > 0`).

* `n77_v3_dom_conn`: this region is preconnected;
* `n77_v3_t326_of` (tagged): for any `B₀`, `B₁` holomorphic on the `t`-cut plane and equal to
  `(60t/π)^{1/2}L(1/5, 10t)`, `(60t/π)^{1/2}L(2/5, 10t)` on `Re t > 0`, `M_j(x) = B_j(t)` on the
  region (identity theorem from `Re t > 0`, where it is `N21.n21_thm17`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N16 MockTheta.N21

/-- The region `{Re x > 0} ∪ {Im x > 0}` (`−90° < arg x < 180°`). -/
def n77_v3_dom : Set ℂ := {x : ℂ | 0 < x.re} ∪ {x : ℂ | 0 < x.im}

lemma n77_v3_dom_open : IsOpen n77_v3_dom :=
  (isOpen_lt continuous_const continuous_re).union (isOpen_lt continuous_const continuous_im)

lemma n77_v3_dom_conn : IsPreconnected n77_v3_dom := by
  have h1 : Convex ℝ {x : ℂ | 0 < x.re} := convex_halfSpace_gt reLm.isLinear 0
  have h2 : Convex ℝ {x : ℂ | 0 < x.im} := convex_halfSpace_gt imLm.isLinear 0
  exact h1.isPreconnected.union (1 + I) (by simp) (by simp) h2.isPreconnected

lemma n77_v3_dom_slit {x : ℂ} (hx : x ∈ n77_v3_dom) : x ∈ slitPlane := by
  rcases hx with h | h
  · exact Or.inl h
  · exact Or.inr h.ne'

lemma n77_v3_t_re (x : ℂ) : (n16_t x).re = 2 * π * x.im := by simp [n16_t]

lemma n77_v3_t_im (x : ℂ) : (n16_t x).im = -(2 * π * x.re) := by simp [n16_t]

lemma n77_v3_dom_tslit {x : ℂ} (hx : x ∈ n77_v3_dom) : n16_t x ∈ slitPlane := by
  have hpi := Real.pi_pos
  rcases hx with h | h
  · refine Or.inr ?_
    rw [n77_v3_t_im]; have : 0 < 2 * π * x.re := mul_pos (by positivity) h
    linarith
  · refine Or.inl ?_
    rw [n77_v3_t_re]; exact mul_pos (by positivity) h

/-- **v283 Theorem 326 on `−180° < arg t < 90°`**, given the continuation of `B_j`: if `B₀`, `B₁`
are holomorphic on the `t`-cut plane `ℂ \ (−∞, 0]` and equal to the Mordell integrals
`B₀(t) = (60t/π)^{1/2}L(1/5, 10t)`, `B₁(t) = (60t/π)^{1/2}L(2/5, 10t)` on `Re t > 0`, then
`M₀(t) = B₀(t)` and `M₁(t) = B₁(t)` for all `x` with `Re x > 0` or `Im x > 0`, in particular on
`Re t > 0` and on the ray `t = −i|t|` (`x > 0`).

Scope: `M_j` are the cut-plane functions `n77_v3_M0`, `n77_v3_M1` of `x`, and the statement is on
`−90° < arg x < 180°` (`−180° < arg t < 90°`), the component of the common domain of `M_j` (cut
in `x`) and `B_j` (cut in `t`) that contains `Re t > 0`; on `90° < arg t < 180°` the two
continuations come from opposite sides and the text's claim there is not formalised. The
continuation of `B_j` (Lemma P396 (1)) is a hypothesis; the proof is the identity theorem from
`Re t > 0`, where the statement is `N21.n21_thm17` (Zwegers' method), not the maximum modulus
route of the text. The equivalent `J` forms with `L(r, 10t)` are only defined on `Re t > 0`
(`n77_v1_t326_re`).
[formalises: v283 Theorem 326 (on −180° < arg t < 90°, given the continuation of B_j)] -/
theorem n77_v3_t326_of {B0 B1 : ℂ → ℂ} (hB0 : DifferentiableOn ℂ B0 slitPlane)
    (hB1 : DifferentiableOn ℂ B1 slitPlane)
    (hB0' : ∀ t : ℂ, 0 < t.re → B0 t = (60 * t / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * t))
    (hB1' : ∀ t : ℂ, 0 < t.re → B1 t = (60 * t / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * t))
    {x : ℂ} (hx : 0 < x.re ∨ 0 < x.im) :
    n77_v3_M0 x = B0 (n16_t x) ∧ n77_v3_M1 x = B1 (n16_t x) := by
  have hpi := Real.pi_pos
  have hU := n77_v3_dom_open
  have hxD : x ∈ n77_v3_dom := hx
  have hT : Differentiable ℂ n16_t := by unfold n16_t; fun_prop
  have hcomp : ∀ {B : ℂ → ℂ}, DifferentiableOn ℂ B slitPlane →
      AnalyticOnNhd ℂ (fun y ↦ B (n16_t y)) n77_v3_dom := fun hB ↦
    (hB.comp hT.differentiableOn fun y hy ↦ n77_v3_dom_tslit hy).analyticOnNhd hU
  have hM0 : AnalyticOnNhd ℂ n77_v3_M0 n77_v3_dom :=
    (n77_v3_M0_diff.mono fun y hy ↦ n77_v3_dom_slit hy).analyticOnNhd hU
  have hM1 : AnalyticOnNhd ℂ n77_v3_M1 n77_v3_dom :=
    (n77_v3_M1_diff.mono fun y hy ↦ n77_v3_dom_slit hy).analyticOnNhd hU
  have hI : I ∈ n77_v3_dom := Or.inr (by simp)
  have hup : ∀ᶠ y in 𝓝 I, 0 < y.im :=
    (isOpen_lt continuous_const continuous_im).mem_nhds (by simp)
  have key : ∀ y : ℂ, 0 < y.im →
      n77_v3_M0 y = B0 (n16_t y) ∧ n77_v3_M1 y = B1 (n16_t y) := fun y hy ↦ by
    obtain ⟨hd1, hd2⟩ := n21_delta_spec hy
    obtain ⟨e1, e0⟩ := n77_v3_M_upper hy hd1 hd2
    obtain ⟨h0, h1, -, -⟩ := n21_thm17 hy hd1 hd2
    have hre : 0 < (n16_t y).re := by rw [n77_v3_t_re]; exact mul_pos (by positivity) hy
    exact ⟨by rw [e0, h1, hB0' _ hre], by rw [e1, h0, hB1' _ hre]⟩
  exact ⟨hM0.eqOn_of_preconnected_of_eventuallyEq (hcomp hB0) n77_v3_dom_conn hI
      (hup.mono fun y hy ↦ (key y hy).1) hxD,
    hM1.eqOn_of_preconnected_of_eventuallyEq (hcomp hB1) n77_v3_dom_conn hI
      (hup.mono fun y hy ↦ (key y hy).2) hxD⟩

end MockTheta.N77
