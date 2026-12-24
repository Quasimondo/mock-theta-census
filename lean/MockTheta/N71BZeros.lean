module

public import MockTheta.N71BEdgeL
public import MockTheta.N71BEdgeO
public import MockTheta.N71BTree0
public import MockTheta.N71BTree1
public import MockTheta.N71BTree2
public import MockTheta.N71BTree3
public import MockTheta.N71BAnalytic
import Mathlib.Tactic

/-!
# `|f_i| ≥ 0.3856` on `∂G_i`, and `x₀` is the only zero of `f_i` in `Ḡ_i`

From the certificates (`N71BEdgeL`, `N71BEdgeO`: the four edges; `N71BTree0`–`3`: the quadtree)
and the disc `|u − x₀| ≤ 0.86` (`n71_b_fi_ne_disc`):

* `n71_b_bdry`: `|f_i| ≥ 0.3856` on `Ḡ_i ∖ G_i`;
* `n71_b_zero_iff`: for `u ∈ Ḡ_i`, `f_i(u) = 0 ↔ u = x₀`;
* `n71_b_lens`: `|f_i| ≥ 0.3856` at the points of `Ḡ_i` with `|u + π/2| ≤ 0.16`.
-/

@[expose] public section

open Complex Metric

noncomputable section

namespace MockTheta.N71

open MockTheta.Ball

lemma n71_b_S : (S : ℝ) = 18446744073709551616 := by norm_num [S]

lemma n71_b_Q_le : (0.3856 : ℝ) ≤ (7113064514822403104 : ℤ) / (S : ℝ) := by
  rw [n71_b_S]; norm_num

/-- `|f_i| ≥ 0.3856` on the boundary of `G_i`. -/
theorem n71_b_bdry {u : ℂ} (hu : u ∈ n71_b_Gbar) (hG : u ∉ n71_Gi) : 0.3856 ≤ ‖n71_fi u‖ := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hS := n71_b_S
  have hq := n71_b_Q_le
  simp only [n71_Gi, Set.mem_ofPred_eq, not_and_or, not_lt] at hG
  have hy0 : ((-20291418481080506778 : ℤ) : ℝ) ≤ u.im * S := by rw [hS]; push_cast; nlinarith
  have hy1 : u.im * S ≤ ((18446744073709551616 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  have hx0 : ((-26194376584667563295 : ℤ) : ℝ) ≤ u.re * S := by rw [hS]; push_cast; nlinarith
  have hx1 : u.re * S ≤ ((10145709240540253389 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  rcases hG with h | h | h | h
  · have hre : u.re = -1.42 := le_antisymm h h1
    have a : ((-26194376584667563295 : ℤ) : ℝ) ≤ u.re * S := by rw [hre, hS]; norm_num
    have b : u.re * S ≤ ((-26194376584667563294 : ℤ) : ℝ) := by rw [hre, hS]; norm_num
    rcases le_total u.im 0 with hi | hi
    · exact hq.trans (n71_b_vOK_spec n71_b_eLeftLo_ok a b hy0 (by push_cast; nlinarith))
    · exact hq.trans (n71_b_vOK_spec n71_b_eLeftHi_ok a b (by push_cast; nlinarith) hy1)
  · have hre : u.re = 0.55 := le_antisymm h2 h
    have a : ((10145709240540253388 : ℤ) : ℝ) ≤ u.re * S := by rw [hre, hS]; norm_num
    have b : u.re * S ≤ ((10145709240540253389 : ℤ) : ℝ) := by rw [hre, hS]; norm_num
    rcases le_total u.im 0 with hi | hi
    · exact hq.trans (n71_b_vOK_spec n71_b_eRightLo_ok a b hy0 (by push_cast; nlinarith))
    · exact hq.trans (n71_b_vOK_spec n71_b_eRightHi_ok a b (by push_cast; nlinarith) hy1)
  · have him : u.im = -1.1 := le_antisymm h h3
    have a : ((-20291418481080506778 : ℤ) : ℝ) ≤ u.im * S := by rw [him, hS]; norm_num
    have b : u.im * S ≤ ((-20291418481080506777 : ℤ) : ℝ) := by rw [him, hS]; norm_num
    exact hq.trans (n71_b_hOK_spec n71_b_eBot_ok a b hx0 hx1)
  · have him : u.im = 1.0 := le_antisymm h4 h
    have a : ((18446744073709551616 : ℤ) : ℝ) ≤ u.im * S := by rw [him, hS]; norm_num
    have b : u.im * S ≤ ((18446744073709551616 : ℤ) : ℝ) := by rw [him, hS]; norm_num
    exact hq.trans (n71_b_hOK_spec n71_b_eTop_ok a b hx0 hx1)

/-- The quadtree conclusion at every point of `Ḡ_i`. -/
theorem n71_b_concl {u : ℂ} (hu : u ∈ n71_b_Gbar) : n71_b_Concl u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hS := n71_b_S
  have hy0 : ((-20291418481080506778 : ℤ) : ℝ) ≤ u.im * S := by rw [hS]; push_cast; nlinarith
  have hy1 : u.im * S ≤ ((20291418481080506778 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  have hx0 : ((-26194376584667563295 : ℤ) : ℝ) ≤ u.re * S := by rw [hS]; push_cast; nlinarith
  have hx1 : u.re * S ≤ ((10145709240540253389 : ℤ) : ℝ) := by rw [hS]; push_cast; nlinarith
  rcases le_total (u.re * S) ((-8024333672063654953 : ℤ) : ℝ) with hx | hx <;>
  rcases le_total (u.im * S) ((0 : ℤ) : ℝ) with hy | hy
  · exact n71_b_tree_spec _ n71_b_t0_ok hx0 hx hy0 hy
  · exact n71_b_tree_spec _ n71_b_t2_ok hx0 hx hy hy1
  · exact n71_b_tree_spec _ n71_b_t1_ok hx hx1 hy0 hy
  · exact n71_b_tree_spec _ n71_b_t3_ok hx hx1 hy hy1

/-- `x₀` is the only zero of `f_i` in `Ḡ_i`. -/
theorem n71_b_zero_iff {u : ℂ} (hu : u ∈ n71_b_Gbar) : n71_fi u = 0 ↔ u = n71_b_x0 := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ n71_b_fi_zero_x0⟩
  rcases (n71_b_concl hu).1 with hd | hf
  · exact n71_b_fi_ne_disc hd hne h0
  · rw [h0, norm_zero] at hf
    have : (0 : ℝ) < 1 / S := one_div_pos.2 S_pos
    linarith

/-- `|f_i| ≥ 0.3856` near `u = −π/2`. -/
theorem n71_b_lens {u : ℂ} (hu : u ∈ n71_b_Gbar) (hl : ‖u + (Real.pi / 2 : ℝ)‖ ≤ 0.16) :
    0.3856 ≤ ‖n71_fi u‖ :=
  (n71_b_concl hu).2 (by
    rw [show u - (((-(Real.pi / 2)) : ℝ) : ℂ) = u + (Real.pi / 2 : ℝ) by push_cast; ring]
    exact hl)

end MockTheta.N71
