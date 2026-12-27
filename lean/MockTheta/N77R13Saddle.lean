module

public import MockTheta.N77R13Exp
public import MockTheta.Dilog
public import QSeries.Analytic.TaylorBall
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# v281 Lemma P391: the saddle of `H` on the main ray

`H(W) = π²/6 − Li₂(e^{−W}) − W²/4` (`n77_r13_H`) has `H′(W) = −log(1 − e^{−W}) − W/2`
(`n77_r13_H_hasDeriv`) and `H″(W) = −e^{−W}/(1 − e^{−W}) − ½` for `Re W > 0`. At
`w* = 2 log φ` (`n77_r13_ws`): `e^{−w*} = φ^{−2}`, `1 − e^{−w*} = φ^{−1}`, `H′(w*) = 0`,
`H″(w*) = −√5/2` and `H(w*) = π²/10` (`n77_r13_H_ws`, from `Li₂(φ^{−1}) = π²/10 − log²φ` and
Euler's reflection). Hence

* `n77_r13_taylor`: `|H(w* + s) − π²/10 + (√5/4)s² − A₃s³| ≤ C₄s⁴` for `|s| ≤ r`;
* `n77_r13_H_real`: for real `u > 0`, `H(u)` is real and `H(u) ≤ π²/10 − (u − w*)²/4`.
-/

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.V189

/-- `w* = 2 log φ`. -/
def n77_r13_ws : ℝ := 2 * Real.log Real.goldenRatio

lemma n77_r13_ws_pos : 0 < n77_r13_ws := by
  unfold n77_r13_ws; have := Real.log_pos Real.one_lt_goldenRatio; positivity

lemma n77_r13_gold_inv_sq : 1 - Real.goldenRatio⁻¹ ^ 2 = Real.goldenRatio⁻¹ := by
  have hsq := Real.goldenRatio_sq
  have hi : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hsq)
  rw [hi]; linear_combination -hsq

lemma n77_r13_exp_ws : Real.exp (-n77_r13_ws) = Real.goldenRatio⁻¹ ^ 2 := by
  rw [n77_r13_ws, Real.exp_neg, show 2 * Real.log Real.goldenRatio =
    Real.log (Real.goldenRatio ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by have := Real.goldenRatio_pos; positivity), inv_pow]

lemma n77_r13_li2_ofReal (x : ℝ) : li2 (x : ℂ) = ((Li2R x : ℝ) : ℂ) := by
  rw [li2, Li2R, Complex.ofReal_tsum]
  push_cast; rfl

/-- `H(w*) = π²/10`. -/
theorem n77_r13_H_ws : n77_r13_H (n77_r13_ws : ℂ) = ((π ^ 2 / 10 : ℝ) : ℂ) := by
  set φ := Real.goldenRatio
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hi0 : 0 < φ⁻¹ := inv_pos.2 hφ0
  have hi1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have he : cexp (-(n77_r13_ws : ℂ)) = ((φ⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_neg, ← ofReal_exp, n77_r13_exp_ws]
  have hrefl := Li2R_reflection hi0 hi1
  rw [show 1 - φ⁻¹ = φ⁻¹ ^ 2 by have := n77_r13_gold_inv_sq; simp only [φ] at this ⊢; linarith,
    Li2R_inv_gold, Real.log_inv, Real.log_pow] at hrefl
  rw [n77_r13_H, he, n77_r13_li2_ofReal, n77_r13_ws]
  have : Li2R (φ⁻¹ ^ 2) = π ^ 2 / 15 - Real.log φ ^ 2 := by
    push_cast at hrefl; rw [Real.log_inv] at hrefl; nlinarith
  rw [this]
  push_cast
  ring

/-- `H′(W) = −log(1 − e^{−W}) − W/2`. -/
def n77_r13_H1 (W : ℂ) : ℂ := -Complex.log (1 - cexp (-W)) - W / 2

lemma n77_r13_exp_lt {W : ℂ} (hW : 0 < W.re) : ‖cexp (-W)‖ < 1 := by
  rw [Complex.norm_exp, neg_re, Real.exp_lt_one_iff]; linarith

lemma n77_r13_H_hasDeriv {W : ℂ} (hW : 0 < W.re) : HasDerivAt n77_r13_H (n77_r13_H1 W) W := by
  have hv := n77_r13_exp_lt hW
  have hin : HasDerivAt (fun W : ℂ ↦ cexp (-W)) (cexp (-W) * (-1)) W :=
    (hasDerivAt_neg W).cexp
  have hli := (hasDerivAt_li2 hv).comp W hin
  have h := ((hli.const_sub (((π ^ 2 / 6 : ℝ) : ℂ))).sub ((hasDerivAt_pow 2 W).div_const 4))
  refine h.congr_deriv ?_
  have hm := mul_li2D hv
  rw [n77_r13_H1]
  push_cast
  linear_combination hm

lemma n77_r13_H1_hasDeriv {W : ℂ} (hW : 0 < W.re) :
    HasDerivAt n77_r13_H1 (-(cexp (-W) / (1 - cexp (-W))) - 1 / 2) W := by
  have hv := n77_r13_exp_lt hW
  have hs : 1 - cexp (-W) ∈ slitPlane := by
    rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])
  have hin : HasDerivAt (fun W : ℂ ↦ 1 - cexp (-W)) (-(cexp (-W) * (-1))) W :=
    ((hasDerivAt_neg W).cexp).const_sub 1
  have h := (hin.clog hs).neg.sub ((hasDerivAt_id W).div_const 2)
  refine h.congr_deriv ?_
  ring

lemma n77_r13_ofReal_ws_exp : cexp (-(n77_r13_ws : ℂ)) = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [← ofReal_neg, ← ofReal_exp, n77_r13_exp_ws]

lemma n77_r13_one_sub_ws :
    1 - cexp (-(n77_r13_ws : ℂ)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  rw [n77_r13_ofReal_ws_exp]
  have := congrArg (fun x : ℝ ↦ (x : ℂ)) n77_r13_gold_inv_sq
  push_cast at this ⊢; exact this

lemma n77_r13_H1_ws : n77_r13_H1 (n77_r13_ws : ℂ) = 0 := by
  rw [n77_r13_H1, n77_r13_one_sub_ws, ← ofReal_log (inv_pos.2 Real.goldenRatio_pos).le,
    Real.log_inv, n77_r13_ws]
  push_cast; ring

lemma n77_r13_H2_ws : -(cexp (-(n77_r13_ws : ℂ)) / (1 - cexp (-(n77_r13_ws : ℂ)))) - 1 / 2 =
    -((√5 : ℝ) : ℂ) / 2 := by
  rw [n77_r13_one_sub_ws, n77_r13_ofReal_ws_exp]
  have h0 := Real.goldenRatio_ne_zero
  have e : Real.goldenRatio⁻¹ ^ 2 / Real.goldenRatio⁻¹ + 1 / 2 = √5 / 2 := by
    have hsq := Real.goldenRatio_sq
    field_simp
    simp only [Real.goldenRatio] at hsq ⊢
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have e2 : ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) / ((Real.goldenRatio⁻¹ : ℝ) : ℂ) + 1 / 2 =
      ((√5 : ℝ) : ℂ) / 2 := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) e
    push_cast at this ⊢; exact this
  linear_combination -e2

/-- **Taylor at the saddle**: `|H(w* + s) − π²/10 − (−√5/2)s²/2 − A₃s³| ≤ C₄s⁴`, `|s| ≤ r`. -/
theorem n77_r13_taylor : ∃ r > 0, ∃ C₄ ≥ 0, ∃ A3 : ℂ, ∀ s : ℝ, |s| ≤ r →
    ‖n77_r13_H (n77_r13_ws + s) - ((π ^ 2 / 10 : ℝ) : ℂ) - (-((√5 : ℝ) : ℂ) / 2) / 2 * s ^ 2 -
      A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
  have hws := n77_r13_ws_pos
  set R : ℝ := n77_r13_ws / 2 with hRdef
  have hR : 0 < R := by positivity
  set f : ℂ → ℂ := fun z ↦ n77_r13_H (n77_r13_ws + z) with hf
  have hre : ∀ z ∈ closedBall (0 : ℂ) R, 0 < ((n77_r13_ws : ℂ) + z).re := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_re_le_norm z
    rw [abs_le] at h1
    rw [add_re, ofReal_re]; linarith
  have hfd : ∀ z ∈ closedBall (0 : ℂ) R,
      HasDerivAt f (n77_r13_H1 (n77_r13_ws + z)) z := fun z hz ↦ by
    have := (n77_r13_H_hasDeriv (hre z hz)).comp z ((hasDerivAt_id z).const_add _)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun z hz ↦
    (hfd z hz).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hdiff.continuousOn
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR
  have hd1 : deriv f =ᶠ[𝓝 0] fun z ↦ n77_r13_H1 (n77_r13_ws + z) := by
    filter_upwards [hball] with z hz
    exact (hfd z (ball_subset_closedBall hz)).deriv
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have hD1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 h0).deriv, add_zero, n77_r13_H1_ws]
  have hD2 : iteratedDeriv 2 f 0 = -((√5 : ℝ) : ℂ) / 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq]
    have := (n77_r13_H1_hasDeriv (hre 0 h0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add
      (n77_r13_ws : ℂ))
    rw [mul_one] at this
    rw [show (fun z ↦ n77_r13_H1 (n77_r13_ws + z)) = n77_r13_H1 ∘ HAdd.hAdd (n77_r13_ws : ℂ)
      from rfl, this.deriv]
    simp only [add_zero]
    exact n77_r13_H2_ws
  refine ⟨R / 2, by positivity, 2 * |B| / R ^ 4, by positivity,
    iteratedDeriv 3 f 0 / 6, fun s hs ↦ ?_⟩
  have hz : ‖(s : ℂ)‖ ≤ R / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hT := norm_sub_taylor_le_of_sphere hR hdiff
    (fun z hz ↦ hB z (sphere_subset_closedBall hz)) 4 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, hD1, hD2,
    zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, zero_mul,
    add_zero] at hT
  have hf0 : f 0 = ((π ^ 2 / 10 : ℝ) : ℂ) := by simp only [hf, add_zero]; exact n77_r13_H_ws
  rw [hf0] at hT
  have e : f s - (((π ^ 2 / 10 : ℝ) : ℂ) + -((√5 : ℝ) : ℂ) / 2 / ((Nat.succ 1 * 1 : ℕ) : ℂ) *
      (s : ℂ) ^ 2 + iteratedDeriv 3 f 0 / ((Nat.succ 2 * (Nat.succ 1 * 1) : ℕ) : ℂ) *
      (s : ℂ) ^ 3) =
      n77_r13_H (n77_r13_ws + s) - ((π ^ 2 / 10 : ℝ) : ℂ) - (-((√5 : ℝ) : ℂ) / 2) / 2 * s ^ 2 -
        iteratedDeriv 3 f 0 / 6 * s ^ 3 := by
    simp only [hf]
    push_cast
    ring
  rw [e] at hT
  refine hT.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs,
    div_pow, show |s| ^ 4 = s ^ 4 by rw [pow_abs]; exact abs_of_nonneg (by positivity)]
  have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
  have hR4 : 0 < R ^ 4 := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr

/-- `H` on the positive real axis. -/
lemma n77_r13_H_ofReal {u : ℝ} :
    n77_r13_H (u : ℂ) = ((π ^ 2 / 6 - Li2R (Real.exp (-u)) - u ^ 2 / 4 : ℝ) : ℂ) := by
  rw [n77_r13_H, ← ofReal_neg, ← ofReal_exp, n77_r13_li2_ofReal]
  push_cast; ring

lemma n77_r13_H1_ofReal {u : ℝ} (hu : 0 < u) :
    n77_r13_H1 (u : ℂ) = ((-Real.log (1 - Real.exp (-u)) - u / 2 : ℝ) : ℂ) := by
  have h1 : 0 ≤ 1 - Real.exp (-u) := by
    have := Real.exp_lt_one_iff.2 (show -u < 0 by linarith); linarith
  rw [n77_r13_H1, ← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, ← ofReal_log h1]
  push_cast; ring

/-- **The main-ray bound**: for real `u > 0`, `H(u) ≤ π²/10 − (u − w*)²/4`. -/
theorem n77_r13_H_real {u : ℝ} (hu : 0 < u) :
    (n77_r13_H u).im = 0 ∧ (n77_r13_H u).re ≤ π ^ 2 / 10 - (u - n77_r13_ws) ^ 2 / 4 := by
  refine ⟨by rw [n77_r13_H_ofReal, ofReal_im], ?_⟩
  have hws := n77_r13_ws_pos
  set ψ : ℝ → ℝ := fun u ↦ (π ^ 2 / 6 - Li2R (Real.exp (-u)) - u ^ 2 / 4) +
    (u - n77_r13_ws) ^ 2 / 4 with hψ
  have hψH : ∀ u : ℝ, (n77_r13_H u).re = ψ u - (u - n77_r13_ws) ^ 2 / 4 := fun u ↦ by
    rw [n77_r13_H_ofReal, ofReal_re]; simp only [hψ]; ring
  have hψd : ∀ u : ℝ, 0 < u → HasDerivAt ψ (-Real.log (1 - Real.exp (-u)) - n77_r13_ws / 2) u := by
    intro u hu
    have hc := (n77_r13_H_hasDeriv (show 0 < (u : ℂ).re by rwa [ofReal_re])).comp_ofReal
    have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hc
    have hR' : HasDerivAt (fun u : ℝ ↦ (n77_r13_H u).re) (n77_r13_H1 u).re u := hR
    have e : (fun u : ℝ ↦ (n77_r13_H u).re) = fun u ↦
        π ^ 2 / 6 - Li2R (Real.exp (-u)) - u ^ 2 / 4 := by
      funext u; rw [n77_r13_H_ofReal, ofReal_re]
    rw [e, n77_r13_H1_ofReal hu, ofReal_re] at hR'
    have h2 := hR'.add (((hasDerivAt_id u).sub_const n77_r13_ws).pow 2 |>.div_const 4)
    refine h2.congr_deriv ?_
    simp only [id]; push_cast; ring
  have hψc : ContinuousOn ψ (Ioi 0) := fun u hu ↦
    (hψd u hu).continuousAt.continuousWithinAt
  have hval : ψ n77_r13_ws = π ^ 2 / 10 := by
    have h := hψH n77_r13_ws
    rw [n77_r13_H_ws, ofReal_re] at h
    linarith
  have hlogw : -Real.log (1 - Real.exp (-n77_r13_ws)) = n77_r13_ws / 2 := by
    rw [n77_r13_exp_ws, n77_r13_gold_inv_sq, Real.log_inv, n77_r13_ws]; ring
  suffices hψle : ψ u ≤ π ^ 2 / 10 by rw [hψH]; linarith
  rcases le_total u n77_r13_ws with h | h
  · have hmono : MonotoneOn ψ (Ioc 0 n77_r13_ws) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 _) (hψc.mono Ioc_subset_Ioi_self)
        (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Ioc] at hx; exact (hψd x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hx
        rw [(hψd x hx.1).deriv]
        have h1 : Real.exp (-n77_r13_ws) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith [hx.2])
        have h2 : 0 < 1 - Real.exp (-x) := by
          have := Real.exp_lt_one_iff.2 (show -x < 0 by linarith [hx.1]); linarith
        have h3 := Real.log_le_log h2 (show 1 - Real.exp (-x) ≤ 1 - Real.exp (-n77_r13_ws) by
          linarith)
        linarith
    rw [← hval]; exact hmono ⟨hu, h⟩ ⟨hws, le_rfl⟩ h
  · have hanti : AntitoneOn ψ (Ici n77_r13_ws) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) (hψc.mono fun x hx ↦
        lt_of_lt_of_le hws hx) (fun x hx ↦ ?_) fun x hx ↦ ?_
      · rw [interior_Ici] at hx
        exact (hψd x (hws.trans hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hx
        rw [(hψd x (hws.trans hx)).deriv]
        have h1 : Real.exp (-x) ≤ Real.exp (-n77_r13_ws) :=
          Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 hx])
        have h2 : 0 < 1 - Real.exp (-n77_r13_ws) := by
          have := Real.exp_lt_one_iff.2 (show -n77_r13_ws < 0 by linarith); linarith
        have h3 := Real.log_le_log h2 (show 1 - Real.exp (-n77_r13_ws) ≤ 1 - Real.exp (-x) by
          linarith)
        linarith
    rw [← hval]; exact hanti le_rfl h h

end MockTheta.N77
