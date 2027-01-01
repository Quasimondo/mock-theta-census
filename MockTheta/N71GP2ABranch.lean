module

public import MockTheta.N71GP2AXm
public import MockTheta.N71GP2ALam
public import MockTheta.N71EP271a
public import MockTheta.N71BP248
public import MockTheta.N71C2Vert
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 5: the left branch `u(−(2f(x))^{1/2}) = x` and the lower lift of `[w, v]`

`σ = n71_b_sg` (`σ² = 2f` on `G_i`, `σ′(x₀) = c`, `Re c > 0`) has, on the real points of `G_i`,
`Re σ(x) ≠ 0` for `x ≠ x₀` (`Re f(x) = (3/8)(x − x₀)² > 0`); by the sign persistence lemma
`Re σ(x) < 0` for `x < x₀` and `Re σ(x) > 0` for `x > x₀`. As the principal root
`S = (2f(x))^{1/2}` has `Re S ≥ 0`: `σ(x) = −S` on the left, and `u(σ(x)) = x` (`N71GP2AEven`)
gives the left branch (`n71_gp2a_left`, the connectedness argument of the text is replaced by
`u ∘ σ = id`).

The lower lift (case `arg w < φ`): with `w = f(x⁻)`, `v = γe^{iφ}`, `v − w = τ₀(−σ + i)`,
`τ₀ = (σ·Re w − Im w)/m² > 0` (`m = (1 + σ²)^{1/2}`). The path `l ↦ u(−(2ξ_l)^{1/2})`,
`ξ_l = w + l(v − w)`, starts at `x⁻` with derivative `(v − w)/f′(x⁻)`, of imaginary part
`−τ₀(a + σb)/|f′|² < 0` (`−f′(x⁻) = a + ib`, `a, b > 0` by fact (ii)). It is never real for
`l > 0`: a real point `x` has `f(x) = ξ_l`, so `g(x) = γ`; `x < x₀` gives `x = x⁻` (step 3) and
`l = 0`; `x = x₀` gives `ξ_l = 0`; `x > x₀` gives `σ(x) = −(2f(x))^{1/2}`, `Re σ(x) ≤ 0`,
against `Re σ(x) > 0`. Sign persistence gives `Im ≤ 0` on the path (`n71_gp2a_lower`).
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-! ### The principal square root -/

lemma n71_gp2a_sqrt_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [one_div]; exact cpow_ofNat_inv_pow z 2

lemma n71_gp2a_sqrt_re (z : ℂ) : 0 ≤ (z ^ (1 / 2 : ℂ)).re := by
  rw [one_div, cpow_inv_two_re]; exact Real.sqrt_nonneg _

/-! ### `σ` on the real axis -/

lemma n71_gp2a_real_mem {x : ℝ} (h1 : -1.42 < x) (h2 : x < 0.55) : (x : ℂ) ∈ n71_Gi := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ofReal_re, ofReal_im]
  · exact h1
  · exact h2
  · norm_num
  · norm_num

lemma n71_gp2a_sg_re_ne {x : ℝ} (h1 : -1.42 < x) (h2 : x < 0.55) (hx : x ≠ -(π / 6)) :
    (n71_b_sg x).re ≠ 0 := by
  intro h0
  have hp := Real.pi_gt_three
  have hsq := n71_b_sg_sq x
  obtain ⟨hre, -⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  have e := congrArg Complex.re hsq
  have e2 : (2 * n71_fi x).re = 2 * (n71_fi x).re := by simp
  rw [sq, mul_re, h0, e2, hre] at e
  have hpos : 0 < (x + π / 6) ^ 2 := by
    have : x + π / 6 ≠ 0 := fun h ↦ hx (by linarith)
    positivity
  nlinarith [mul_self_nonneg (n71_b_sg (x : ℂ)).im]

lemma n71_gp2a_cc_re : 0 < V211.cc.re := by
  rw [n71_b_cc_val, re_ofReal_mul, exp_ofReal_mul_I_re]
  have hp := Real.pi_gt_three
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.cos_pos_of_mem_Ioo ⟨by linarith,
    by linarith⟩)

lemma n71_gp2a_x0_add (y : ℝ) : n71_b_x0 + (y : ℂ) = ((-(π / 6) + y : ℝ) : ℂ) := by
  rw [n71_b_x0]; push_cast; ring

lemma n71_gp2a_x0_sub (y : ℝ) : n71_b_x0 - (y : ℂ) = ((-(π / 6) - y : ℝ) : ℂ) := by
  rw [n71_b_x0]; push_cast; ring

/-- `Re σ(x) > 0` for real `x₀ < x < 0.55`. -/
theorem n71_gp2a_sg_re_right {x : ℝ} (hx0 : -(π / 6) < x) (hx1 : x < 0.55) :
    0 < (n71_b_sg x).re := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hmem : ∀ y ∈ Icc (0 : ℝ) (x + π / 6), n71_b_x0 + (y : ℂ) ∈ n71_Gi := fun y hy ↦ by
    rw [n71_gp2a_x0_add]; exact n71_gp2a_real_mem (by linarith [hy.1]) (by linarith [hy.2])
  have hd0 : HasDerivAt n71_b_sg V211.cc (n71_b_x0 + ((0 : ℝ) : ℂ)) := by
    simpa using n71_b_sg_d0
  have hd := (hd0.comp_const_add n71_b_x0 ((0 : ℝ) : ℂ)).comp_ofReal
  have := QSeries.Analytic.pos_of_hasDerivWithinAt_of_ne_zero
    (h := fun y : ℝ ↦ (n71_b_sg (n71_b_x0 + (y : ℂ))).re) (b := x + π / 6)
    (continuous_re.comp_continuousOn (n71_b_sg_diff.continuousOn.comp (by fun_prop) hmem))
    (by simp [n71_b_sg_x0]) (n71_c2_re_hasDerivAt hd).hasDerivWithinAt n71_gp2a_cc_re
    (fun y hy ↦ by
      rw [n71_gp2a_x0_add]
      exact n71_gp2a_sg_re_ne (by linarith [hy.1]) (by linarith [hy.2]) (by linarith [hy.1]))
    (x + π / 6) ⟨by linarith, le_rfl⟩
  rwa [n71_gp2a_x0_add, show -(π / 6) + (x + π / 6) = x by ring] at this

/-- `Re σ(x) < 0` for real `−1.42 < x < x₀`. -/
theorem n71_gp2a_sg_re_left {x : ℝ} (hx0 : -1.42 < x) (hx1 : x < -(π / 6)) :
    (n71_b_sg x).re < 0 := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hmem : ∀ y ∈ Icc (0 : ℝ) (-(π / 6) - x), n71_b_x0 - (y : ℂ) ∈ n71_Gi := fun y hy ↦ by
    rw [n71_gp2a_x0_sub]; exact n71_gp2a_real_mem (by linarith [hy.2]) (by linarith [hy.1])
  have hd0 : HasDerivAt n71_b_sg V211.cc (n71_b_x0 - ((0 : ℝ) : ℂ)) := by
    simpa using n71_b_sg_d0
  have hd := (hd0.comp_const_sub n71_b_x0 ((0 : ℝ) : ℂ)).comp_ofReal
  have := QSeries.Analytic.neg_of_hasDerivWithinAt_of_ne_zero
    (h := fun y : ℝ ↦ (n71_b_sg (n71_b_x0 - (y : ℂ))).re) (b := -(π / 6) - x)
    (continuous_re.comp_continuousOn (n71_b_sg_diff.continuousOn.comp (by fun_prop) hmem))
    (by simp [n71_b_sg_x0]) (n71_c2_re_hasDerivAt hd).hasDerivWithinAt
    (by rw [neg_re]; linarith [n71_gp2a_cc_re])
    (fun y hy ↦ by
      rw [n71_gp2a_x0_sub]
      exact n71_gp2a_sg_re_ne (by linarith [hy.2]) (by linarith [hy.1]) (by linarith [hy.1]))
    (-(π / 6) - x) ⟨by linarith, le_rfl⟩
  rwa [n71_gp2a_x0_sub, show -(π / 6) - (-(π / 6) - x) = x by ring] at this

/-- On the left of `x₀`, `σ(x) = −(2f(x))^{1/2}` (principal root). -/
theorem n71_gp2a_sg_eq_neg {x : ℝ} (hx0 : -1.42 < x) (hx1 : x < -(π / 6)) :
    n71_b_sg x = -(2 * n71_fi x) ^ (1 / 2 : ℂ) := by
  have hsq : n71_b_sg x ^ 2 = ((2 * n71_fi x) ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [n71_gp2a_sqrt_sq, n71_b_sg_sq]
  have hfac : (n71_b_sg x - (2 * n71_fi x) ^ (1 / 2 : ℂ)) *
      (n71_b_sg x + (2 * n71_fi x) ^ (1 / 2 : ℂ)) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hfac with h | h
  · exfalso
    have h1 := n71_gp2a_sg_re_left hx0 hx1
    rw [sub_eq_zero.1 h] at h1
    linarith [n71_gp2a_sqrt_re (2 * n71_fi x)]
  · linear_combination h

/-- **The left branch** (Lemma P270, step 5): for `x_♭ ≤ x < x₀`,
`u(−(2f(x))^{1/2}) = x` (principal root), for every Morse coordinate with `ρ ≥ 0.3855`, given
the first clause of Lemma P269 (b) (`|f| ≤ 0.3752 < ρ` on `[x_♭, x₀]`); (e1) is not used. -/
theorem n71_gp2a_left (hB : n71_gp_HypB) (_hE : n71_c2_E1) {ρ : ℝ} (hρ : 0.3855 ≤ ρ)
    (M : n71_MorseInv ρ) {x : ℝ} (h1 : n71_gp_xb ≤ x) (h2 : x < n71_gp_x0) :
    M.u (-(2 * n71_fi x) ^ (1 / 2 : ℂ)) = x := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hxb : -1.42 < x := by rw [n71_gp_xb] at h1; linarith
  have hx0 : x < -(π / 6) := by rw [n71_gp_x0] at h2; exact h2
  have hmem := n71_gp2a_real_mem hxb (by linarith)
  have hf : ‖n71_fi x‖ < ρ := by linarith [n71_gp2a_norm_le hB h1 h2.le]
  rw [← n71_gp2a_sg_eq_neg hxb hx0]
  exact (n71_gp2a_u_sg M hmem hf).2

end MockTheta.N71
