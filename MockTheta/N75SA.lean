module

public import MockTheta.N74BT170a
public import MockTheta.N75SR
import Mathlib.Tactic

/-!
# Bounds for `A(V) = π²/6 − Li₂(e^{−V})` and for `Li₂` at a point

* `A(V) ≥ V − V²/2` for `V ≥ 0` (`A′(V) = −log(1 − e^{−V}) ≥ 1 − V`, since
  `e^{−V}(1 − e^{−V}) ≤ ¼ < e^{−1}`);
* the tangent bound `A(V) ≤ kV + Li₂(e^{−k})` for `k > 0`, `V ≥ 0` (`A` is concave; the
  tangent of slope `k` touches at `e^{−V*} = 1 − e^{−k}`, and Euler's reflection gives the
  intercept `Li₂(e^{−k})`);
* `Li₂(x) ≤ Σ_{m<N} x_h^{m+1}/(m+1)² + x_h^{N+1}/((N+1)²(1 − x_h))` for `0 ≤ x ≤ x_h < 1`;
* `Li₂(e^{−81/100}) ≤ 0.5077` and `Li₂(e^{−24/25}) ≤ 0.4278`.
-/

@[expose] public section

open Set Real
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.N57 MockTheta.N74

/-- `A(V) ≥ V − V²/2` for `V ≥ 0`. -/
lemma n75_s_A_ge {V : ℝ} (hV : 0 ≤ V) : V - V ^ 2 / 2 ≤ n57c_A V := by
  have hmono : MonotoneOn (fun V ↦ n57c_A V - V + V ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((n74_b_A_contOn.sub continuousOn_id).add ((continuousOn_id.pow 2).div_const 2))
      (f' := fun x ↦ n74_b_gA x - 1 + x) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Ici] at hx
      have h := ((n74_b_hasDerivAt_A hx).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)
      exact h.hasDerivWithinAt.congr_deriv (by simp)
    · rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      have h1 := n74_b_one_sub_exp_pos hx'
      have hX := Real.exp_pos (-x)
      have hprod : Real.exp (-x) * (1 - Real.exp (-x)) ≤ Real.exp (-1) := by
        have h4 : Real.exp (-x) * (1 - Real.exp (-x)) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (Real.exp (-x) - 1 / 2)]
        have h5 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
          rw [Real.exp_neg]
          have := Real.exp_one_lt_d9
          rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
          linarith
        linarith
      have hl := Real.log_le_log (by positivity) hprod
      rw [Real.log_mul hX.ne' h1.ne', Real.log_exp, Real.log_exp] at hl
      unfold n74_b_gA
      linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hV) hV
  simp only [n75_A_zero] at this
  linarith

lemma n75_s_Li2R_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Li2R x :=
  tsum_nonneg fun m ↦ by positivity

/-- The tangent bound `A(V) ≤ kV + Li₂(e^{−k})` (`k > 0`, `V ≥ 0`). -/
lemma n75_s_A_tangent {k V : ℝ} (hk : 0 < k) (hV : 0 ≤ V) :
    n57c_A V ≤ k * V + Li2R (Real.exp (-k)) := by
  set x := Real.exp (-k) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set Vs := -Real.log (1 - x) with hVs
  have hVs0 : 0 < Vs := by
    have := Real.log_neg (by linarith : (0 : ℝ) < 1 - x) (by linarith); linarith
  have hexpVs : Real.exp (-Vs) = 1 - x := by
    rw [hVs, neg_neg, Real.exp_log (by linarith)]
  set ψ := fun V ↦ k * V + Li2R x - n57c_A V with hψ
  have hψc : ContinuousOn ψ (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).sub n74_b_A_contOn
  have hψd : ∀ y, 0 < y → HasDerivAt ψ (k - n74_b_gA y) y := fun y hy ↦ by
    have h := (((hasDerivAt_id y).const_mul k).add_const (Li2R x)).sub (n74_b_hasDerivAt_A hy)
    exact h.congr_deriv (by simp)
  have hsgn : ∀ y, 0 < y → (k - n74_b_gA y ≤ 0 ↔ y ≤ Vs) := fun y hy ↦ by
    unfold n74_b_gA
    have h1 := n74_b_one_sub_exp_pos hy
    rw [show k - -Real.log (1 - Real.exp (-y)) = Real.log (1 - Real.exp (-y)) - Real.log x by
      rw [hx, Real.log_exp]; ring, sub_nonpos, Real.log_le_log_iff h1 hx0]
    constructor
    · intro h
      have : 1 - x ≤ Real.exp (-y) := by linarith
      rw [← hexpVs] at this
      have := Real.exp_le_exp.1 this; linarith
    · intro h
      have : Real.exp (-Vs) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
      rw [hexpVs] at this; linarith
  have hval : ψ Vs = 0 := by
    simp only [hψ, n57c_A, hexpVs]
    have hr := Li2R_reflection hx0 hx1
    have hlx : Real.log x = -k := by rw [hx, Real.log_exp]
    rw [hlx] at hr
    have : Real.log (1 - x) = -Vs := by rw [hVs]; ring
    rw [this] at hr
    linarith
  suffices h : 0 ≤ ψ V by simp only [hψ] at h; linarith
  rcases le_total V Vs with hle | hle
  · have hanti : AntitoneOn ψ (Icc 0 Vs) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 Vs)
        (hψc.mono Icc_subset_Ici_self) (f' := fun y ↦ k - n74_b_gA y)
        (fun y hy ↦ ?_) fun y hy ↦ ?_
      · rw [interior_Icc] at hy
        exact (hψd y hy.1).hasDerivWithinAt
      · rw [interior_Icc] at hy
        exact (hsgn y hy.1).2 hy.2.le
    have := hanti ⟨hV, hle⟩ ⟨hVs0.le, le_rfl⟩ hle
    linarith
  · have hmono : MonotoneOn ψ (Ici Vs) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici Vs)
        (hψc.mono (Ici_subset_Ici.2 hVs0.le)) (f' := fun y ↦ k - n74_b_gA y)
        (fun y hy ↦ ?_) fun y hy ↦ ?_
      · rw [interior_Ici] at hy
        exact (hψd y (lt_trans hVs0 hy)).hasDerivWithinAt
      · rw [interior_Ici] at hy
        have hy' : Vs < y := hy
        by_contra hneg
        push Not at hneg
        have := (hsgn y (lt_trans hVs0 hy')).1 hneg.le
        linarith
    have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hle) hle
    linarith

/-- `Li₂(x) ≤ Σ_{m<N} x_h^{m+1}/(m+1)² + x_h^{N+1}/((N+1)²(1 − x_h))` for `0 ≤ x ≤ x_h < 1`. -/
lemma n75_s_Li2R_le {x xh : ℝ} (hx : 0 ≤ x) (hxh : x ≤ xh) (hxh1 : xh < 1) (N : ℕ) :
    Li2R x ≤ ∑ m ∈ Finset.range N, xh ^ (m + 1) / ((m : ℝ) + 1) ^ 2 +
      xh ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - xh)) := by
  have hxh0 : 0 ≤ xh := hx.trans hxh
  have hs : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → Summable fun m : ℕ ↦ y ^ (m + 1) / ((m : ℝ) + 1) ^ 2 :=
    fun y hy0 hy1 ↦ Summable.of_nonneg_of_le (fun m ↦ by positivity)
      (fun m ↦ div_le_div_of_nonneg_right (pow_le_one₀ hy0 hy1) (by positivity))
      (by simpa using summable_inv_sq')
  have hmono : Li2R x ≤ Li2R xh := by
    unfold Li2R
    exact Summable.tsum_le_tsum (fun m ↦ by gcongr) (hs x hx (by linarith)) (hs xh hxh0 hxh1.le)
  refine hmono.trans ?_
  unfold Li2R
  rw [← (hs xh hxh0 hxh1.le).sum_add_tsum_nat_add N]
  gcongr
  have hgeo : HasSum (fun m : ℕ ↦ xh ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * xh ^ m)
      (xh ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * (1 - xh)⁻¹) :=
    (hasSum_geometric_of_lt_one hxh0 hxh1).mul_left _
  have e : xh ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - xh)) =
      xh ^ (N + 1) / ((N : ℝ) + 1) ^ 2 * (1 - xh)⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (xh ^ (N + 1) / _)]
  rw [e, ← hgeo.tsum_eq]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) ((summable_nat_add_iff N).2 (hs xh hxh0 hxh1.le))
    hgeo.summable
  rw [show xh ^ (m + N + 1) = xh ^ (N + 1) * xh ^ m by ring, div_mul_eq_mul_div]
  gcongr
  linarith

lemma n75_s_Li2R_81 : Li2R (Real.exp (-(81 / 100))) ≤ 0.5077 := by
  have hT := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 81 / 100) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at hT
  have hx : Real.exp (-(81 / 100)) ≤ 0.4449 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ hT; norm_num
  refine (n75_s_Li2R_le (Real.exp_pos _).le hx (by norm_num) 10).trans ?_
  norm_num [Finset.sum_range_succ]

lemma n75_s_Li2R_96 : Li2R (Real.exp (-(24 / 25))) ≤ 0.4278 := by
  have hT := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24 / 25) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at hT
  have hx : Real.exp (-(24 / 25)) ≤ 0.3830 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    refine le_trans ?_ hT; norm_num
  refine (n75_s_Li2R_le (Real.exp_pos _).le hx (by norm_num) 10).trans ?_
  norm_num [Finset.sum_range_succ]

end MockTheta.N75
