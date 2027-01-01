module

public import MockTheta.N76KP285Bot
public import MockTheta.N75C2Morse
import Mathlib.Tactic

/-!
# v225 Lemma P285 (a): the rectangle `G″ = [−1.54, 0.75] × [−1.2, 1.2]`

`G″` is `G′` of v222 (Lemma P281) with the bottom moved from `−1.4` to `−1.2`. Its left, right
and top sides are parts of the sides of `G′` (`n75_c2_bdry`), the bottom side is certified in
`N76KP285Bot`. So `|f| ≥ 0.482` on `∂G″`; as `f` has in `Ḡ′ ⊇ Ḡ″` only the zero `x₀`
(`n75_c2_zero_iff`), the inverse `u(𝗌)` of v222 (`n75_c2_U`, on `|𝗌|²/2 < 0.482`) takes its
values in `G″` (connectedness), and `𝗌` takes each value of the disc exactly once in `G″`.
-/

@[expose] public section

open Complex Set Metric

noncomputable section

namespace MockTheta.N76

open MockTheta.Ball MockTheta.N71 MockTheta.N75

/-- The open rectangle `G″ = (−1.54, 0.75) × (−1.2, 1.2)` (in `u`). -/
def n76_kk_Gpp : Set ℂ := {u | -1.54 < u.re ∧ u.re < 0.75 ∧ -1.2 < u.im ∧ u.im < 1.2}

/-- The closed rectangle `Ḡ″`. -/
def n76_kk_Gppc : Set ℂ := {u | -1.54 ≤ u.re ∧ u.re ≤ 0.75 ∧ -1.2 ≤ u.im ∧ u.im ≤ 1.2}

lemma n76_kk_isOpen_Gpp : IsOpen n76_kk_Gpp := by
  have h1 : IsOpen {u : ℂ | -1.54 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {u : ℂ | u.re < 0.75} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {u : ℂ | -1.2 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {u : ℂ | u.im < 1.2} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma n76_kk_isClosed_Gppc : IsClosed n76_kk_Gppc := by
  have h1 : IsClosed {u : ℂ | -1.54 ≤ u.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {u : ℂ | u.re ≤ 0.75} := isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {u : ℂ | -1.2 ≤ u.im} := isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed {u : ℂ | u.im ≤ 1.2} := isClosed_le Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma n76_kk_Gpp_sub {u : ℂ} (hu : u ∈ n76_kk_Gpp) : u ∈ n76_kk_Gppc :=
  ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩

lemma n76_kk_Gppc_sub {u : ℂ} (hu : u ∈ n76_kk_Gppc) : u ∈ n75_c2_Gbar :=
  ⟨hu.1, hu.2.1, by linarith [hu.2.2.1], hu.2.2.2⟩

lemma n76_kk_Gpp_G {u : ℂ} (hu : u ∈ n76_kk_Gpp) : u ∈ n75_c2_G :=
  ⟨hu.1, hu.2.1, by linarith [hu.2.2.1], hu.2.2.2⟩

lemma n76_kk_x0_Gpp : n71_b_x0 ∈ n76_kk_Gpp := by
  have := Real.pi_gt_d2; have := Real.pi_lt_d2
  simp only [n76_kk_Gpp, n71_b_x0, mem_setOf_eq, ofReal_re, ofReal_im]
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-- `|f| ≥ 0.482` on the bottom side of `G″`. -/
lemma n76_kk_bot {u : ℂ} (h1 : -1.54 ≤ u.re) (h2 : u.re ≤ 0.75) (hy : u.im = -1.2) :
    0.482 ≤ ‖n71_fi u‖ := by
  have hS := n75_c2_S
  have hq := n75_c2_Q_le
  have a : ((-22136092888451461940 : ℤ) : ℝ) ≤ u.im * S := by rw [hy, hS]; norm_num
  have b : u.im * S ≤ ((-22136092888451461939 : ℤ) : ℝ) := by rw [hy, hS]; norm_num
  have hx0 : ((-28407985873512709489 : ℤ) : ℝ) ≤ u.re * S := by
    rw [hS]; push_cast; nlinarith
  have hx1 : u.re * S ≤ ((13835058055282163712 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  rcases le_total (u.re * S) ((-15252757759068481852 : ℤ) : ℝ) with e0 | e0
  · exact hq.trans (n71_b_hOK_spec n76_kk_bota_ok a b hx0 e0)
  rcases le_total (u.re * S) ((-10791597778749872488 : ℤ) : ℝ) with e1 | e1
  · exact hq.trans (n71_b_hOK_spec n76_kk_botb_ok a b e0 e1)
  rcases le_total (u.re * S) ((-7009721234974743025 : ℤ) : ℝ) with e2 | e2
  · exact hq.trans (n71_b_hOK_spec n76_kk_botc_ok a b e1 e2)
  exact hq.trans (n71_b_hOK_spec n76_kk_botd_ok a b e2 hx1)

/-- `|f| ≥ 0.482` on `∂G″`. -/
theorem n76_kk_bdry285 {u : ℂ} (hu : u ∈ n76_kk_Gppc) (hG : u ∉ n76_kk_Gpp) :
    0.482 ≤ ‖n71_fi u‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rcases eq_or_lt_of_le h3 with h | h
  · exact n76_kk_bot h1 h2 h.symm
  refine n75_c2_bdry ⟨h1, h2, by linarith, h4⟩ fun hG' ↦ hG ?_
  exact ⟨hG'.1, hG'.2.1, h, hG'.2.2.2⟩

/-- The lifts lie in `G″`. -/
theorem n76_kk_U_Gpp {s : ℂ} (hs : s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho))) :
    n75_c2_U s ∈ n76_kk_Gpp := by
  have hc : IsPreconnected (n75_c2_U '' ball 0 (√(2 * n75_c2_rho))) :=
    (convex_ball (0 : ℂ) _).isPreconnected.image _ n75_c2_U_diff.continuousOn
  have hsub : n75_c2_U '' ball 0 (√(2 * n75_c2_rho)) ⊆ n76_kk_Gpp ∪ n76_kk_Gppcᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have hE := n75_c2_U_E ht
    by_cases h1 : n75_c2_U t ∈ n76_kk_Gpp
    · exact Or.inl h1
    refine Or.inr fun h2 ↦ ?_
    have := n76_kk_bdry285 h2 h1
    have h3 : ‖n71_fi (n75_c2_U t)‖ < n75_c2_rho := hE.2
    norm_num [n75_c2_rho] at h3; linarith
  have hdis : Disjoint n76_kk_Gpp n76_kk_Gppcᶜ :=
    disjoint_compl_right_iff_subset.2 fun _ h ↦ n76_kk_Gpp_sub h
  have hne : (n75_c2_U '' ball 0 (√(2 * n75_c2_rho)) ∩ n76_kk_Gpp).Nonempty :=
    ⟨n75_c2_U 0, ⟨0, mem_ball_self n75_c2_sqrt_pos, rfl⟩,
      by rw [n75_c2_U_zero]; exact n76_kk_x0_Gpp⟩
  exact hc.subset_left_of_subset_union n76_kk_isOpen_Gpp n76_kk_isClosed_Gppc.isOpen_compl hdis
    hsub hne ⟨s, hs, rfl⟩

/-- **Lemma P285 (a)** of v225: `|f| ≥ ρ′ = 0.482` on the boundary of `G″`; `f` has in `Ḡ″` only
the zero `x₀`; the lifts `u(𝗌)`, `|𝗌|²/2 < ρ′`, lie in `G″`, and `𝗌` takes each value of this
disc exactly once in `G″`.

Scope: the winding number 2 of `f` along `∂G″` is replaced by the statement it is used for: the
zeros of `f` in `Ḡ″` (only `x₀`, `n75_c2_zero_iff`) and the coordinate `𝗌` of v222 (`2f = 𝗌²`,
`n75_c2_sg`, with `𝗌′(x₀) ≠ 0`) with its inverse `n75_c2_U` (Lemma P281 (b) of v222).

[formalises: v225 Lemma P285 (a, with the winding number replaced by the zero count)] -/
theorem n76_lemP285_a :
    (∀ u ∈ n76_kk_Gppc, u ∉ n76_kk_Gpp → 0.482 ≤ ‖n71_fi u‖) ∧
    (∀ u ∈ n76_kk_Gppc, n71_fi u = 0 ↔ u = n71_b_x0) ∧ n71_b_x0 ∈ n76_kk_Gpp ∧
    (∀ w, n75_c2_sg w ^ 2 = 2 * n71_fi w) ∧ HasDerivAt n75_c2_sg V211.cc n71_b_x0 ∧
    V211.cc ≠ 0 ∧
    (∀ s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho)), n75_c2_U s ∈ n76_kk_Gpp ∧
      n75_c2_sg (n75_c2_U s) = s ∧ n71_fi (n75_c2_U s) = s ^ 2 / 2 ∧
      ∀ w ∈ n76_kk_Gpp, n75_c2_sg w = s → w = n75_c2_U s) := by
  refine ⟨fun _ h hn ↦ n76_kk_bdry285 h hn, fun _ h ↦ n75_c2_zero_iff (n76_kk_Gppc_sub h),
    n76_kk_x0_Gpp, n75_c2_sg_sq, n75_c2_sg_d0, ?_, fun s hs ↦ ⟨n76_kk_U_Gpp hs, n75_c2_sg_U hs,
    n75_c2_f_U hs, fun w hw hws ↦ ?_⟩⟩
  · intro h
    have := n75_c2_sg_deriv_ne n75_c2_x0_mem
    rw [n75_c2_sg_d0.deriv, h] at this
    exact this rfl
  · have hE : w ∈ n75_c2_E := by
      refine ⟨n76_kk_Gpp_G hw, ?_⟩
      have h1 := n75_c2_sg_norm w
      rw [hws] at h1
      have h2 : ‖s‖ < √(2 * n75_c2_rho) := mem_ball_zero_iff.1 hs
      have h3 : ‖s‖ ^ 2 < 2 * n75_c2_rho := by
        calc ‖s‖ ^ 2 < √(2 * n75_c2_rho) ^ 2 := by gcongr
          _ = 2 * n75_c2_rho := Real.sq_sqrt (by norm_num [n75_c2_rho])
      change ‖n71_fi w‖ < n75_c2_rho
      linarith
    rw [← n75_c2_U_sg hE, hws]

end MockTheta.N76
