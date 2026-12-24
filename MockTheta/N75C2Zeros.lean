module

public import MockTheta.N75C2EdgeLa
public import MockTheta.N75C2EdgeLb
public import MockTheta.N75C2EdgeLc
public import MockTheta.N75C2EdgeLd
public import MockTheta.N75C2EdgeLe
public import MockTheta.N75C2EdgeO
public import MockTheta.N75C2Tree0
public import MockTheta.N75C2Tree1
public import MockTheta.N75C2Tree2
public import MockTheta.N75C2Tree3
public import MockTheta.N75C2Cc
public import MockTheta.N71BAnalytic
import Mathlib.Tactic

/-!
# v222 Lemma P281: the certified facts on `Ḡ′ = [−1.54, 0.75] × [−1.4, 1.2]`

From the certificates (`N75C2EdgeLa`–`e`, `N75C2EdgeO`: the four sides; `N75C2Tree0`–`3`: the
quadtree; `N75C2Cc`: the cells near the branch point) and the disc `|u − x₀| ≤ 0.86`
(`n71_b_fi_ne_disc`):

* `n75_c2_bdry`: `|f| ≥ 0.482` on `Ḡ′ ∖ G′`;
* `n75_c2_zero_iff`: for `u ∈ Ḡ′`, `f(u) = 0 ↔ u = x₀`;
* `n75_c2_branch`: `π·|û| + |f(u)| ≥ 0.5` on `Ḡ′` (`û = u + π/2`), and `|û| ≥ 0.0307`.
-/

@[expose] public section

open Complex Metric

noncomputable section

namespace MockTheta.N75

open MockTheta.Ball MockTheta.N71

/-- The open rectangle `G′ = (−1.54, 0.75) × (−1.4, 1.2)` (in `u`). -/
def n75_c2_G : Set ℂ := {u | -1.54 < u.re ∧ u.re < 0.75 ∧ -1.4 < u.im ∧ u.im < 1.2}

/-- The closed rectangle `Ḡ′ = [−1.54, 0.75] × [−1.4, 1.2]`. -/
def n75_c2_Gbar : Set ℂ := {u | -1.54 ≤ u.re ∧ u.re ≤ 0.75 ∧ -1.4 ≤ u.im ∧ u.im ≤ 1.2}

lemma n75_c2_S : (S : ℝ) = 18446744073709551616 := by norm_num [S]

lemma n75_c2_Q_le : (0.482 : ℝ) ≤ (8891330643528003879 : ℤ) / (S : ℝ) := by
  rw [n75_c2_S]; norm_num

/-- `|f| ≥ 0.482` on the boundary of `G′`. -/
theorem n75_c2_bdry {u : ℂ} (hu : u ∈ n75_c2_Gbar) (hG : u ∉ n75_c2_G) :
    0.482 ≤ ‖n71_fi u‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hS := n75_c2_S
  have hq := n75_c2_Q_le
  simp only [n75_c2_G, Set.mem_setOf_eq, not_and_or, not_lt] at hG
  have hy0 : ((-25825441703193372263 : ℤ) : ℝ) ≤ u.im * S := by
    rw [hS]; push_cast; nlinarith
  have hy1 : u.im * S ≤ ((22136092888451461940 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  have hx0 : ((-28407985873512709489 : ℤ) : ℝ) ≤ u.re * S := by
    rw [hS]; push_cast; nlinarith
  have hx1 : u.re * S ≤ ((13835058055282163712 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  rcases hG with h | h | h | h
  · have hre : u.re = -1.54 := le_antisymm h h1
    have a : ((-28407985873512709489 : ℤ) : ℝ) ≤ u.re * S := by rw [hre, hS]; norm_num
    have b : u.re * S ≤ ((-28407985873512709488 : ℤ) : ℝ) := by rw [hre, hS]; norm_num
    rcases le_total (u.im * S) ((-7407021074796281434 : ℤ) : ℝ) with e0 | e0
    · exact hq.trans (n71_b_vOK_spec n75_c2_eLa_ok a b hy0 e0)
    rcases le_total (u.im * S) ((-6413810287860330711 : ℤ) : ℝ) with e1 | e1
    · exact hq.trans (n71_b_vOK_spec n75_c2_eLb_ok a b e0 e1)
    rcases le_total (u.im * S) ((-5959465697186577270 : ℤ) : ℝ) with e2 | e2
    · exact hq.trans (n71_b_vOK_spec n75_c2_eLc_ok a b e1 e2)
    rcases le_total (u.im * S) ((-5244488967560793726 : ℤ) : ℝ) with e3 | e3
    · exact hq.trans (n71_b_vOK_spec n75_c2_eLd_ok a b e2 e3)
    rcases le_total (u.im * S) ((0 : ℤ) : ℝ) with e4 | e4
    · exact hq.trans (n71_b_vOK_spec n75_c2_eLe_ok a b e3 e4)
    exact hq.trans (n71_b_vOK_spec n75_c2_eLf_ok a b e4 hy1)
  · have hre : u.re = 0.75 := le_antisymm h2 h
    have a : ((13835058055282163712 : ℤ) : ℝ) ≤ u.re * S := by rw [hre, hS]; norm_num
    have b : u.re * S ≤ ((13835058055282163712 : ℤ) : ℝ) := by rw [hre, hS]; norm_num
    rcases le_total u.im 0 with hi | hi
    · exact hq.trans (n71_b_vOK_spec n75_c2_eRightLo_ok a b hy0 (by push_cast; nlinarith))
    · exact hq.trans (n71_b_vOK_spec n75_c2_eRightHi_ok a b (by push_cast; nlinarith) hy1)
  · have him : u.im = -1.4 := le_antisymm h h3
    have a : ((-25825441703193372263 : ℤ) : ℝ) ≤ u.im * S := by rw [him, hS]; norm_num
    have b : u.im * S ≤ ((-25825441703193372262 : ℤ) : ℝ) := by rw [him, hS]; norm_num
    exact hq.trans (n71_b_hOK_spec n75_c2_eBot_ok a b hx0 hx1)
  · have him : u.im = 1.2 := le_antisymm h4 h
    have a : ((22136092888451461939 : ℤ) : ℝ) ≤ u.im * S := by rw [him, hS]; norm_num
    have b : u.im * S ≤ ((22136092888451461940 : ℤ) : ℝ) := by rw [him, hS]; norm_num
    exact hq.trans (n71_b_hOK_spec n75_c2_eTop_ok a b hx0 hx1)

/-- The quadtree conclusion at every point of `Ḡ′`. -/
theorem n75_c2_concl {u : ℂ} (hu : u ∈ n75_c2_Gbar) : n75_c2_Concl u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hS := n75_c2_S
  have hy0 : ((-25825441703193372263 : ℤ) : ℝ) ≤ u.im * S := by
    rw [hS]; push_cast; nlinarith
  have hy1 : u.im * S ≤ ((22136092888451461940 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  have hx0 : ((-28407985873512709489 : ℤ) : ℝ) ≤ u.re * S := by
    rw [hS]; push_cast; nlinarith
  have hx1 : u.re * S ≤ ((13835058055282163712 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  rcases le_total (u.re * S) ((-7286463909115272889 : ℤ) : ℝ) with hx | hx <;>
  rcases le_total (u.im * S) ((0 : ℤ) : ℝ) with hy | hy
  · exact n75_c2_tree_spec _ n75_c2_t0_ok hx0 hx hy0 hy
  · exact n75_c2_tree_spec _ n75_c2_t2_ok hx0 hx hy hy1
  · exact n75_c2_tree_spec _ n75_c2_t1_ok hx hx1 hy0 hy
  · exact n75_c2_tree_spec _ n75_c2_t3_ok hx hx1 hy hy1

/-- `x₀` is the only zero of `f` in `Ḡ′`. -/
theorem n75_c2_zero_iff {u : ℂ} (hu : u ∈ n75_c2_Gbar) : n71_fi u = 0 ↔ u = n71_b_x0 := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ n71_b_fi_zero_x0⟩
  rcases n75_c2_concl hu with hd | hf
  · exact n71_b_fi_ne_disc hd hne h0
  · rw [h0, norm_zero] at hf
    have : (0 : ℝ) < 1 / S := by rw [n75_c2_S]; norm_num
    linarith

/-- `π·|û| + |f(u)| ≥ 0.5` on `Ḡ′`, `û = u + π/2`. -/
theorem n75_c2_branch {u : ℂ} (hu : u ∈ n75_c2_Gbar) :
    1 / 2 ≤ Real.pi * ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ + ‖n71_fi u‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hS := n75_c2_S
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  by_cases hc : u.re ≤ -1.40 ∧ |u.im| ≤ 0.162
  · obtain ⟨hr, hi⟩ := hc
    obtain ⟨hi1, hi2⟩ := abs_le.1 hi
    have hx0 : ((-28407985873512709489 : ℤ) : ℝ) ≤ u.re * S := by
      rw [hS]; push_cast; nlinarith
    have hx1 : u.re * S ≤ ((-25825441703193372262 : ℤ) : ℝ) := by
      rw [hS]; push_cast; nlinarith
    rcases le_total (u.im * S) ((0 : ℤ) : ℝ) with hy | hy
    · exact n75_c2_ct_spec _ n75_c2_clo_ok hx0 hx1 (by rw [hS]; push_cast; nlinarith) hy
    · exact n75_c2_ct_spec _ n75_c2_chi_ok hx0 hx1 hy (by rw [hS]; push_cast; nlinarith)
  · have hn : 0.16 ≤ ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ := by
      rcases not_and_or.1 hc with h | h
      · have := Complex.re_le_norm (u + ((Real.pi / 2 : ℝ) : ℂ))
        simp only [add_re, ofReal_re] at this
        linarith
      · have := Complex.abs_im_le_norm (u + ((Real.pi / 2 : ℝ) : ℂ))
        simp only [add_im, ofReal_im, add_zero] at this
        linarith
    nlinarith [norm_nonneg (n71_fi u)]

/-- On `Ḡ′`: `0.0307 ≤ Re û`, `|û| < 2.72`, so the nearest point of `2πℤ` to `û` is `0`. -/
lemma n75_c2_hat_bounds {u : ℂ} (hu : u ∈ n75_c2_Gbar) :
    0.0307 ≤ (u + ((Real.pi / 2 : ℝ) : ℂ)).re ∧ ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ < 2.72 := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  refine ⟨by simp only [add_re, ofReal_re]; linarith, ?_⟩
  have hsq : ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ ^ 2 < 2.72 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
    have a1 : 0 ≤ u.re + Real.pi / 2 := by linarith
    have a2 : u.re + Real.pi / 2 ≤ 2.3209 := by linarith
    have b1 : u.im * u.im ≤ 1.96 := by nlinarith
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

end MockTheta.N75
