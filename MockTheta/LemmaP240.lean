module

public import MockTheta.LemmaP242
public import MockTheta.BallF
public import MockTheta.Clausen
public import MockTheta.Dilog
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# v210: Lemma P240, the inverse `u(𝗌)` of `𝗌²/2 = f(u)`

`f = A₀ − Φ` has the double zero `u₀ = i·log φ`. Instead of the square root `𝗌(u)` and the argument
principle of the text, `u(𝗌) = u₀ + 𝗌·v(𝗌)` is built from a fixed point: with
`f(u₀ + h) = h²·Q₂(h)` (`Q₂` holomorphic, by two difference quotients) and polynomials `V`, `U`,
`v(𝗌)` is the fixed point of `T_𝗌(v) = v − U(𝗌)·(v²Q₂(𝗌v) − ½)` in the disc `|v − V(𝗌)| ≤ ε`,
the limit of the iterates from `V(𝗌)`, holomorphic in `𝗌` as a uniform limit. The contraction and
the size of `T_𝗌(V(𝗌)) − V(𝗌)` are holomorphic in `𝗌`, so by the maximum modulus principle they
need to be checked only on the circle `|𝗌| = R`: there by ball arithmetic (`MockTheta/BallF.lean`).
-/

@[expose] public section

open Complex Real Set Filter Topology Metric

noncomputable section

namespace MockTheta.V210

local notation "conj" => starRingEnd ℂ

/-! ### `f` and `f′` -/

/-- `f(u) = A₀ − Φ(u)`. -/
def fF (u : ℂ) : ℂ := (A0 : ℂ) - Phi u

/-- `u₀ = i·log φ`. -/
def u0 : ℂ := I * Real.log goldenRatio

lemma hasDerivAt_fF {u : ℂ} (hu : 0 < u.im) : HasDerivAt fF (Ball.fD u) u := by
  have hz := norm_exp_Iu_lt hu
  have hz0 : cexp (I * u) ≠ 0 := Complex.exp_ne_zero _
  have h1 : HasDerivAt (fun u ↦ cexp (I * u)) (cexp (I * u) * I) u := by
    simpa using ((hasDerivAt_id u).const_mul I).cexp
  have h2 := (V189.hasDerivAt_Li2_series hz).comp u h1
  have h3 : HasDerivAt (fun u ↦ u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
  have h4 := ((h3.div_const 2).neg.add (h2.div_const 2)).const_sub (A0 : ℂ)
  convert h4 using 1
  · ext w; simp [fF, Phi]; ring
  · rw [V189.fL_eq hz0, Ball.fD]
    field_simp
    ring

lemma differentiableAt_fF {u : ℂ} (hu : 0 < u.im) : DifferentiableAt ℂ fF u :=
  (hasDerivAt_fF hu).differentiableAt

lemma hasDerivAt_fD {u : ℂ} (hu : 0 < u.im) :
    HasDerivAt Ball.fD (1 + cexp (I * u) / (2 * (1 - cexp (I * u)))) u := by
  have h1 : HasDerivAt (fun u ↦ cexp (I * u)) (cexp (I * u) * I) u := by
    simpa using ((hasDerivAt_id u).const_mul I).cexp
  have h2 := ((h1.const_sub 1).clog (slit_of_UH hu)).const_mul (I / 2)
  have h3 : HasDerivAt Ball.fD (1 + I / 2 * (-(cexp (I * u) * I) / (1 - cexp (I * u)))) u :=
    (hasDerivAt_id' u).add h2
  convert h3 using 2
  rw [mul_div_assoc', mul_neg, show I / 2 * (cexp (I * u) * I) = I * I * cexp (I * u) / 2 by ring,
    I_mul_I]
  field_simp

/-- `‖f″‖ ≤ 1 + 1/(2(1 − e^{−m}))` where `Im u ≥ m > 0`. -/
lemma norm_fD_deriv_le {u : ℂ} {m : ℝ} (hm : 0 < m) (hu : m ≤ u.im) :
    ‖1 + cexp (I * u) / (2 * (1 - cexp (I * u)))‖ ≤ 1 + 1 / (2 * (1 - Real.exp (-m))) := by
  have hz : ‖cexp (I * u)‖ ≤ Real.exp (-m) := by
    rw [norm_cexp_I_mul]; exact Real.exp_le_exp.2 (by linarith)
  have he1 : Real.exp (-m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : 1 - Real.exp (-m) ≤ ‖1 - cexp (I * u)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (cexp (I * u))
    rw [norm_one] at this; linarith
  have hd0 : 0 < 1 - Real.exp (-m) := by linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div, norm_mul, Complex.norm_ofNat]
  refine add_le_add le_rfl ?_
  calc ‖cexp (I * u)‖ / (2 * ‖1 - cexp (I * u)‖) ≤ 1 / (2 * ‖1 - cexp (I * u)‖) := by
        gcongr; exact hz.trans he1.le
    _ ≤ 1 / (2 * (1 - Real.exp (-m))) := by gcongr

/-- `f′` is Lipschitz with constant `1 + 1/(2(1 − e^{−m}))` on `Im u ≥ m`. -/
lemma norm_fD_sub_le {m : ℝ} (hm : 0 < m) {w₁ w₂ : ℂ} (h1 : m ≤ w₁.im) (h2 : m ≤ w₂.im) :
    ‖Ball.fD w₁ - Ball.fD w₂‖ ≤ (1 + 1 / (2 * (1 - Real.exp (-m)))) * ‖w₁ - w₂‖ := by
  have hc : Convex ℝ {u : ℂ | m ≤ u.im} := (convex_halfSpace_ge (f := fun u : ℂ ↦ u.im)
    (by constructor <;> intros <;> simp) m)
  exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu ↦ (hasDerivAt_fD (by simp at hu; linarith)).hasDerivWithinAt)
    (fun u hu ↦ norm_fD_deriv_le hm hu) h2 h1

/-! ### The double zero `u₀` -/

lemma exp_I_u0 : cexp (I * u0) = ((goldenRatio⁻¹ : ℝ) : ℂ) := by
  rw [u0, ← mul_assoc, I_mul_I, neg_one_mul, ← ofReal_neg, ← ofReal_exp, Real.exp_neg,
    Real.exp_log goldenRatio_pos]

lemma Li2_ofReal (x : ℝ) : Li2 (x : ℂ) = (V189.Li2R x : ℂ) := by
  simp only [Li2, V189.Li2R, Complex.ofReal_tsum]
  push_cast
  rfl

lemma u0_im : u0.im = Real.log goldenRatio := by simp [u0]

lemma u0_im_pos : 0 < u0.im := by
  rw [u0_im]; exact Real.log_pos one_lt_goldenRatio

lemma conj_u0 : conj u0 = -u0 := by
  apply Complex.ext <;> simp [u0]

lemma fF_u0 : fF u0 = 0 := by
  rw [fF, Phi, exp_I_u0, Li2_ofReal, V189.Li2R_inv_gold, A0, u0]
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma inv_gold_sq : 1 - goldenRatio⁻¹ = goldenRatio⁻¹ ^ 2 := by
  rw [inv_goldenRatio, neg_sq, goldenConj_sq]
  ring

lemma fD_u0 : Ball.fD u0 = 0 := by
  have hp : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos
  rw [Ball.fD, exp_I_u0, show (1 : ℂ) - ((goldenRatio⁻¹ : ℝ) : ℂ) =
    ((goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) by rw [← inv_gold_sq]; push_cast; ring,
    ← Complex.ofReal_log (by positivity), Real.log_pow, Real.log_inv, u0]
  push_cast
  ring

lemma fF_neg_conj (w : ℂ) : fF (-conj w) = conj (fF w) := by
  rw [fF, fF, Phi_neg_conj, map_sub, Complex.conj_ofReal]

/-! ### `f(u₀ + h) = h²·Q₂(h)` -/

/-- `g(h) = f(u₀ + h)`. -/
def gF (h : ℂ) : ℂ := fF (u0 + h)

/-- The domain `Im(u₀ + h) > 0`. -/
def Dh : Set ℂ := {h | 0 < (u0 + h).im}

lemma isOpen_Dh : IsOpen Dh := isOpen_lt continuous_const (by fun_prop)

lemma zero_mem_Dh : (0 : ℂ) ∈ Dh := by simp [Dh, u0_im_pos]

lemma hasDerivAt_gF {h : ℂ} (hh : h ∈ Dh) : HasDerivAt gF (Ball.fD (u0 + h)) h := by
  exact HasDerivAt.comp_const_add u0 h (hasDerivAt_fF hh)

lemma differentiableOn_gF : DifferentiableOn ℂ gF Dh :=
  fun _ hh ↦ (hasDerivAt_gF hh).differentiableAt.differentiableWithinAt

/-- `Q₁ = (g(h) − g(0))/h`. -/
def Q1 : ℂ → ℂ := dslope gF 0

/-- `Q₂ = (Q₁(h) − Q₁(0))/h`, so that `f(u₀ + h) = h²·Q₂(h)`. -/
def Q2 : ℂ → ℂ := dslope Q1 0

lemma gF_zero : gF 0 = 0 := by simp [gF, fF_u0]

lemma Q1_zero : Q1 0 = 0 := by
  rw [Q1, dslope_same, (hasDerivAt_gF zero_mem_Dh).deriv, add_zero, fD_u0]

lemma gF_eq (h : ℂ) : gF h = h ^ 2 * Q2 h := by
  have e1 := sub_smul_dslope gF 0 h
  have e2 := sub_smul_dslope Q1 0 h
  rw [sub_zero, smul_eq_mul, gF_zero, sub_zero] at e1
  rw [sub_zero, smul_eq_mul, Q1_zero, sub_zero] at e2
  rw [← e1, ← Q1, ← e2, Q2]
  ring

lemma fF_eq (h : ℂ) : fF (u0 + h) = h ^ 2 * Q2 h := gF_eq h

lemma differentiableOn_Q2 : DifferentiableOn ℂ Q2 Dh := by
  have hn := isOpen_Dh.mem_nhds zero_mem_Dh
  exact (differentiableOn_dslope hn).2 ((differentiableOn_dslope hn).2 differentiableOn_gF)

lemma neg_conj_mem_Dh {h : ℂ} (hh : h ∈ Dh) : -conj h ∈ Dh := by
  simpa [Dh] using hh

lemma Q2_neg_conj {h : ℂ} (hh : h ∈ Dh) : Q2 (-conj h) = conj (Q2 h) := by
  have key : ∀ h : ℂ, h ≠ 0 → Q2 (-conj h) = conj (Q2 h) := by
    intro h h0
    have e1 := fF_eq h
    have e2 := fF_eq (-conj h)
    have e3 : u0 + -conj h = -conj (u0 + h) := by rw [map_add, conj_u0]; ring
    rw [e3, fF_neg_conj, e1, map_mul, map_pow, neg_pow_two] at e2
    have : conj h ^ 2 ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 h0)
    exact (mul_left_cancel₀ this e2).symm
  rcases eq_or_ne h 0 with rfl | h0
  · have hc : ContinuousAt Q2 0 :=
      (differentiableOn_Q2.differentiableAt (isOpen_Dh.mem_nhds zero_mem_Dh)).continuousAt
    have t1 : Tendsto (fun h ↦ Q2 (-conj h)) (𝓝[≠] 0) (𝓝 (Q2 (-conj 0))) :=
      (ContinuousAt.comp (f := fun h : ℂ ↦ -conj h) (by rw [map_zero, neg_zero]; exact hc)
        (Continuous.continuousAt (by fun_prop))).tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun h ↦ conj (Q2 h)) (𝓝[≠] 0) (𝓝 (conj (Q2 0))) :=
      ((continuous_conj.continuousAt).comp hc).tendsto.mono_left nhdsWithin_le_nhds
    have t3 := t1.congr' (eventually_nhdsWithin_of_forall fun h (h0 : h ≠ 0) ↦ key h h0)
    simpa using tendsto_nhds_unique t3 t2
  · exact key h h0

/-! ### The map `H(𝗌, v) = v²·Q₂(𝗌v)` -/

def Hm (s v : ℂ) : ℂ := v ^ 2 * Q2 (s * v)

/-- `∂H/∂v`. -/
def Dv (s v : ℂ) : ℂ := 2 * v * Q2 (s * v) + v ^ 2 * (s * deriv Q2 (s * v))

lemma hasDerivAt_Hm {s v : ℂ} (h : s * v ∈ Dh) : HasDerivAt (Hm s) (Dv s v) v := by
  have hq := (differentiableOn_Q2.differentiableAt (isOpen_Dh.mem_nhds h)).hasDerivAt
  have h1 := hq.comp v ((hasDerivAt_id v).const_mul s)
  have h2 := (hasDerivAt_pow 2 v).mul h1
  convert h2 using 1
  · ext w; simp [Hm]
  · simp only [Dv, Function.comp_apply]; ring

lemma Hm_eq {s : ℂ} (hs : s ≠ 0) (v : ℂ) : Hm s v = fF (u0 + s * v) / s ^ 2 := by
  rw [fF_eq, Hm]
  field_simp

lemma Dv_eq {s v : ℂ} (hs : s ≠ 0) (h : s * v ∈ Dh) : Dv s v = Ball.fD (u0 + s * v) / s := by
  have h1 := hasDerivAt_Hm h
  have e : Hm s = fun v ↦ fF (u0 + s * v) / s ^ 2 := funext (Hm_eq hs)
  rw [e] at h1
  have h2 := ((hasDerivAt_fF h).comp v (((hasDerivAt_id v).const_mul s).const_add u0)).div_const
    (s ^ 2)
  have := h1.unique (by simpa [Function.comp_def] using h2)
  rw [this]
  field_simp

/-! ### The fixed point -/

/-- `T_𝗌(v) = v − U(𝗌)·(H(𝗌, v) − ½)`. -/
def Tm (U : ℂ → ℂ) (s v : ℂ) : ℂ := v - U s * (Hm s v - 1 / 2)

/-- The iterates `v₀ = V`, `v_{n+1}(𝗌) = T_𝗌(v_n(𝗌))`. -/
def vIt (V U : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => V
  | n + 1 => fun s ↦ Tm U s (vIt V U n s)

lemma hasDerivAt_Tm (U : ℂ → ℂ) {s v : ℂ} (h : s * v ∈ Dh) :
    HasDerivAt (Tm U s) (1 - U s * Dv s v) v := by
  exact (hasDerivAt_id' v).sub (((hasDerivAt_Hm h).sub_const (1 / 2)).const_mul (U s))

/-- The hypotheses of the fixed-point construction on the closed disc `|𝗌| ≤ R`. -/
structure FPHyp (V U : ℂ → ℂ) (R ε κ η : ℝ) : Prop where
  dV : Differentiable ℂ V
  dU : Differentiable ℂ U
  κ0 : 0 ≤ κ
  κ1 : κ < 1
  η0 : 0 ≤ η
  ηε : η ≤ (1 - κ) * ε
  dom : ∀ s ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (V s) ε, s * v ∈ Dh
  contr : ∀ s ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (V s) ε, ‖1 - U s * Dv s v‖ ≤ κ
  start : ∀ s ∈ closedBall (0 : ℂ) R, ‖U s * (Hm s (V s) - 1 / 2)‖ ≤ η

namespace FPHyp

variable {V U : ℂ → ℂ} {R ε κ η : ℝ} (h : FPHyp V U R ε κ η)
include h

lemma lip {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) {v w : ℂ} (hv : v ∈ closedBall (V s) ε)
    (hw : w ∈ closedBall (V s) ε) : ‖Tm U s v - Tm U s w‖ ≤ κ * ‖v - w‖ :=
  (convex_closedBall _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hasDerivAt_Tm U (h.dom s hs x hx)).hasDerivWithinAt)
    (fun x hx ↦ h.contr s hs x hx) hw hv

lemma rad_le : η / (1 - κ) ≤ ε := by
  have := h.κ1
  rw [div_le_iff₀ (by linarith)]; linarith [h.ηε]

lemma iter (n : ℕ) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    ‖vIt V U (n + 1) s - vIt V U n s‖ ≤ κ ^ n * η ∧
      ‖vIt V U n s - V s‖ ≤ η * (1 - κ ^ n) / (1 - κ) := by
  have hk1 : 0 < 1 - κ := by linarith [h.κ1]
  have hb : ∀ n, η * (1 - κ ^ n) / (1 - κ) ≤ ε := fun n ↦
    le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right h.η0
      (by linarith [pow_nonneg h.κ0 n])) hk1.le) h.rad_le
  induction n with
  | zero =>
    refine ⟨?_, by simp [vIt]⟩
    simpa [vIt, Tm, norm_neg] using h.start s hs
  | succ n ih =>
    have h2 : ‖vIt V U (n + 1) s - V s‖ ≤ η * (1 - κ ^ (n + 1)) / (1 - κ) := by
      calc ‖vIt V U (n + 1) s - V s‖ ≤ ‖vIt V U (n + 1) s - vIt V U n s‖ + ‖vIt V U n s - V s‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ κ ^ n * η + η * (1 - κ ^ n) / (1 - κ) := add_le_add ih.1 ih.2
        _ = η * (1 - κ ^ (n + 1)) / (1 - κ) := by field_simp; ring
    refine ⟨?_, h2⟩
    have m1 : vIt V U (n + 1) s ∈ closedBall (V s) ε := by
      rw [mem_closedBall, dist_eq_norm]; exact h2.trans (hb _)
    have m0 : vIt V U n s ∈ closedBall (V s) ε := by
      rw [mem_closedBall, dist_eq_norm]; exact ih.2.trans (hb _)
    calc ‖vIt V U (n + 1 + 1) s - vIt V U (n + 1) s‖
        = ‖Tm U s (vIt V U (n + 1) s) - Tm U s (vIt V U n s)‖ := rfl
      _ ≤ κ * ‖vIt V U (n + 1) s - vIt V U n s‖ := h.lip hs m1 m0
      _ ≤ κ * (κ ^ n * η) := mul_le_mul_of_nonneg_left ih.1 h.κ0
      _ = κ ^ (n + 1) * η := by ring

lemma mem_ball_iter (n : ℕ) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    vIt V U n s ∈ closedBall (V s) (η / (1 - κ)) := by
  have hk1 : 0 < 1 - κ := by linarith [h.κ1]
  rw [mem_closedBall, dist_eq_norm]
  exact (h.iter n hs).2.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right h.η0
    (by linarith [pow_nonneg h.κ0 n])) hk1.le)

lemma mem_ball_iter' (n : ℕ) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    vIt V U n s ∈ closedBall (V s) ε :=
  closedBall_subset_closedBall h.rad_le (h.mem_ball_iter n hs)

/-- The limit `v(𝗌)`. -/
def vL (V U : ℂ → ℂ) (s : ℂ) : ℂ := V s + ∑' n, (vIt V U (n + 1) s - vIt V U n s)

omit h in
lemma vIt_eq_sum (n : ℕ) (s : ℂ) :
    vIt V U n s = V s + ∑ k ∈ Finset.range n, (vIt V U (k + 1) s - vIt V U k s) := by
  rw [Finset.sum_range_sub (fun k ↦ vIt V U k s)]
  simp [vIt]

lemma tendstoUniformlyOn :
    TendstoUniformlyOn (vIt V U) (vL V U) atTop (closedBall (0 : ℂ) R) := by
  have hsum : Summable fun n ↦ κ ^ n * η :=
    (summable_geometric_of_lt_one h.κ0 h.κ1).mul_right η
  have hT := tendstoUniformlyOn_tsum_nat hsum (f := fun n s ↦ vIt V U (n + 1) s - vIt V U n s)
    (s := closedBall (0 : ℂ) R) (fun n s hs ↦ (h.iter n hs).1)
  rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
  intro δ hδ
  filter_upwards [hT δ hδ] with n hn s hs
  have := hn s hs
  rw [dist_eq_norm] at this ⊢
  rw [vIt_eq_sum, vL]
  simpa using this

lemma differentiableOn_vIt (n : ℕ) : DifferentiableOn ℂ (vIt V U n) (ball (0 : ℂ) R) := by
  induction n with
  | zero => exact h.dV.differentiableOn
  | succ n ih =>
    intro s hs
    have hs' := ball_subset_closedBall hs
    have hd := h.dom s hs' _ (h.mem_ball_iter' n hs')
    have hq := (differentiableOn_Q2.differentiableAt (isOpen_Dh.mem_nhds hd))
    have hv := ih.differentiableAt (isOpen_ball.mem_nhds hs)
    have : DifferentiableAt ℂ (fun s ↦ vIt V U n s - U s *
        ((vIt V U n s) ^ 2 * Q2 (s * vIt V U n s) - 1 / 2)) s := by
      have hq' : DifferentiableAt ℂ (fun s ↦ Q2 (s * vIt V U n s)) s :=
        hq.comp s (differentiableAt_id.mul hv)
      exact hv.sub ((h.dU s).mul ((hv.pow 2).mul hq' |>.sub_const _))
    exact this.differentiableWithinAt

lemma differentiableOn_vL : DifferentiableOn ℂ (vL V U) (ball (0 : ℂ) R) :=
  (h.tendstoUniformlyOn.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall h.differentiableOn_vIt) isOpen_ball

lemma tendsto_vIt {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    Tendsto (fun n ↦ vIt V U n s) atTop (𝓝 (vL V U s)) :=
  h.tendstoUniformlyOn.tendsto_at hs

lemma vL_mem {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    vL V U s ∈ closedBall (V s) (η / (1 - κ)) :=
  isClosed_closedBall.mem_of_tendsto (h.tendsto_vIt hs)
    (Eventually.of_forall fun n ↦ h.mem_ball_iter n hs)

lemma vL_mem' {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) : vL V U s ∈ closedBall (V s) ε :=
  closedBall_subset_closedBall h.rad_le (h.vL_mem hs)

lemma fixed {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) : Tm U s (vL V U s) = vL V U s := by
  have hd := h.dom s hs _ (h.vL_mem' hs)
  have hc : ContinuousAt (Tm U s) (vL V U s) := (hasDerivAt_Tm U hd).continuousAt
  have t1 : Tendsto (fun n ↦ Tm U s (vIt V U n s)) atTop (𝓝 (Tm U s (vL V U s))) :=
    hc.tendsto.comp (h.tendsto_vIt hs)
  have t2 : Tendsto (fun n ↦ vIt V U (n + 1) s) atTop (𝓝 (vL V U s)) :=
    (h.tendsto_vIt hs).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique t1 t2

lemma U_ne {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) : U s ≠ 0 := by
  intro h0
  have he : 0 ≤ ε := le_trans (div_nonneg h.η0 (by linarith [h.κ1])) h.rad_le
  have := h.contr s hs (V s) (mem_closedBall_self he)
  rw [h0, zero_mul, sub_zero, norm_one] at this
  linarith [h.κ1]

lemma Hm_vL {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) : Hm s (vL V U s) = 1 / 2 := by
  have := h.fixed hs
  rw [Tm, sub_eq_self, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact absurd h1 (h.U_ne hs)
  · exact sub_eq_zero.1 h1

lemma vL_neg_conj (hV : ∀ s, V (-conj s) = conj (V s)) (hU : ∀ s, U (-conj s) = conj (U s))
    {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) : vL V U (-conj s) = conj (vL V U s) := by
  have hs' : -conj s ∈ closedBall (0 : ℂ) R := by simpa using hs
  have key : ∀ n, vIt V U n (-conj s) = conj (vIt V U n s) := by
    intro n
    induction n with
    | zero => exact hV s
    | succ n ih =>
      have hd := h.dom s hs _ (h.mem_ball_iter' n hs)
      change Tm U (-conj s) (vIt V U n (-conj s)) = conj (Tm U s (vIt V U n s))
      rw [ih, Tm, Tm, Hm, Hm, hU, show -conj s * conj (vIt V U n s) =
        -conj (s * vIt V U n s) by simp, Q2_neg_conj hd]
      simp [map_sub, map_mul, map_pow, map_ofNat]
  have t1 := h.tendsto_vIt hs'
  have t2 := ((continuous_conj.tendsto _).comp (h.tendsto_vIt hs))
  simp_rw [key] at t1
  exact tendsto_nhds_unique t1 t2

end FPHyp

/-! ### From the circle to the disc (maximum modulus) -/

lemma max_mod {F : ℂ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hF : ∀ s ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ F s)
    (hC : ∀ s ∈ sphere (0 : ℂ) R, ‖F s‖ ≤ C) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    ‖F s‖ ≤ C := by
  have hd : DiffContOnCl ℂ F (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']; exact fun s hs ↦ (hF s hs).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
  · rw [frontier_ball _ hR.ne']; exact hC
  · rwa [closure_ball _ hR.ne']

lemma im_ge_of_sphere {W : ℂ → ℂ} (hW : Differentiable ℂ W) {R m : ℝ} (hR : 0 < R)
    (h : ∀ s ∈ sphere (0 : ℂ) R, m ≤ (W s).im) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    m ≤ (W s).im := by
  have := max_mod (F := fun s ↦ cexp (I * W s)) (C := Real.exp (-m)) hR
    (fun s _ ↦ ((hW s).const_mul I).cexp) (fun s hs ↦ by
      rw [norm_cexp_I_mul]; exact Real.exp_le_exp.2 (by linarith [h s hs])) hs
  rw [norm_cexp_I_mul, Real.exp_le_exp] at this
  linarith

lemma im_le_of_sphere {W : ℂ → ℂ} (hW : Differentiable ℂ W) {R b : ℝ} (hR : 0 < R)
    (h : ∀ s ∈ sphere (0 : ℂ) R, (W s).im ≤ b) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    (W s).im ≤ b := by
  have := im_ge_of_sphere (W := fun s ↦ -W s) hW.neg hR (m := -b)
    (fun s hs ↦ by simp; linarith [h s hs]) hs
  simp at this; linarith

lemma re_le_of_sphere {W : ℂ → ℂ} (hW : Differentiable ℂ W) {R b : ℝ} (hR : 0 < R)
    (h : ∀ s ∈ sphere (0 : ℂ) R, |(W s).re| ≤ b) {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) :
    |(W s).re| ≤ b := by
  have h1 := im_le_of_sphere (W := fun s ↦ I * W s) (hW.const_mul I) hR (b := b)
    (fun s hs ↦ by simp; linarith [abs_le.1 (h s hs)]) hs
  have h2 := im_ge_of_sphere (W := fun s ↦ I * W s) (hW.const_mul I) hR (m := -b)
    (fun s hs ↦ by simp; linarith [abs_le.1 (h s hs)]) hs
  simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

lemma inv_eq_conj {s : ℂ} {R : ℝ} (hs : s ∈ sphere (0 : ℂ) R) :
    s⁻¹ = conj s / ((R ^ 2 : ℝ) : ℂ) := by
  rw [mem_sphere_zero_iff_norm] at hs
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hs, div_eq_mul_inv, ofReal_inv]

lemma ne_zero_of_sphere {s : ℂ} {R : ℝ} (hs : s ∈ sphere (0 : ℂ) R) (hR : 0 < R) : s ≠ 0 := by
  rintro rfl; simp at hs; linarith

/-- `M₂ = 1 + 1/(2(1 − e^{−m}))`, the Lipschitz constant of `f′` on `Im u ≥ m`. -/
def M2c (m : ℝ) : ℝ := 1 + 1 / (2 * (1 - Real.exp (-m)))

/-- The checks on the circle `|𝗌| = R`. -/
structure CircleHyp (V U : ℂ → ℂ) (R ε κ η m : ℝ) : Prop where
  dV : Differentiable ℂ V
  dU : Differentiable ℂ U
  R0 : 0 < R
  κ0 : 0 ≤ κ
  κ1 : κ < 1
  η0 : 0 ≤ η
  ηε : η ≤ (1 - κ) * ε
  mε : R * ε < m
  im : ∀ s ∈ sphere (0 : ℂ) R, m ≤ (u0 + s * V s).im
  start : ∀ s ∈ sphere (0 : ℂ) R,
    ‖U s * (fF (u0 + s * V s) * (conj s / ((R ^ 2 : ℝ) : ℂ)) ^ 2 - 1 / 2)‖ ≤ η
  contr : ∀ s ∈ sphere (0 : ℂ) R,
    ‖1 - U s * Ball.fD (u0 + s * V s) * (conj s / ((R ^ 2 : ℝ) : ℂ))‖ +
      ‖U s‖ * (M2c (m - R * ε) * ε) ≤ κ

namespace CircleHyp

variable {V U : ℂ → ℂ} {R ε κ η m : ℝ} (h : CircleHyp V U R ε κ η m)
include h

lemma ε0 : 0 ≤ ε := by
  have := h.κ1; have := h.η0; have := h.ηε; nlinarith

lemma im_disc {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) : m ≤ (u0 + s * V s).im :=
  im_ge_of_sphere (W := fun s ↦ u0 + s * V s)
    ((differentiable_const _).add (differentiable_id.mul h.dV)) h.R0 h.im hs

lemma im_off {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) {v : ℂ} {r : ℝ}
    (hv : v ∈ closedBall (V s) r) : m - R * r ≤ (u0 + s * v).im := by
  have h1 := h.im_disc hs
  have h2 : |(s * (v - V s)).im| ≤ R * r := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul (by simpa using hs) (by simpa [dist_eq_norm] using hv) (norm_nonneg _)
      h.R0.le
  have e : (u0 + s * v).im = (u0 + s * V s).im + (s * (v - V s)).im := by
    simp only [add_im, mul_im, sub_re, sub_im]; ring
  rw [e]; linarith [abs_le.1 h2]

lemma dom {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) {v : ℂ} (hv : v ∈ closedBall (V s) ε) :
    s * v ∈ Dh := by
  have := h.im_off hs hv
  change 0 < (u0 + s * v).im
  linarith [h.mε]

lemma dHm {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) R) {e : ℂ} (he : ‖e‖ ≤ ε) :
    DifferentiableAt ℂ (fun s ↦ Dv s (V s + e)) s := by
  have hd := h.dom hs (v := V s + e) (by simpa [dist_eq_norm] using he)
  have hq := differentiableOn_Q2.differentiableAt (isOpen_Dh.mem_nhds hd)
  have hq' := (differentiableOn_Q2.deriv isOpen_Dh).differentiableAt (isOpen_Dh.mem_nhds hd)
  have hv : DifferentiableAt ℂ (fun s ↦ V s + e) s := (h.dV s).add_const e
  have hsv : DifferentiableAt ℂ (fun s ↦ s * (V s + e)) s := differentiableAt_id.mul hv
  simp only [Dv]
  have c1 : DifferentiableAt ℂ (fun s ↦ Q2 (s * (V s + e))) s := hq.comp s hsv
  have c2 : DifferentiableAt ℂ (fun s ↦ deriv Q2 (s * (V s + e))) s := by
    simpa [Function.comp_def] using hq'.comp s hsv
  exact ((differentiableAt_const _).mul hv |>.mul c1).add
    ((hv.pow 2).mul (differentiableAt_id.mul c2))

lemma fp : FPHyp V U R ε κ η where
  dV := h.dV
  dU := h.dU
  κ0 := h.κ0
  κ1 := h.κ1
  η0 := h.η0
  ηε := h.ηε
  dom := fun s hs v hv ↦ h.dom hs hv
  contr := by
    intro s0 hs0 v0 hv0
    set e := v0 - V s0
    have he : ‖e‖ ≤ ε := by simpa [dist_eq_norm] using hv0
    have := max_mod (F := fun s ↦ 1 - U s * Dv s (V s + e)) (C := κ) h.R0
      (fun s hs ↦ (differentiableAt_const _).sub ((h.dU s).mul (h.dHm hs he))) ?_ hs0
    · simpa [e] using this
    intro s hs
    have hs' := sphere_subset_closedBall hs
    have hs0' := ne_zero_of_sphere hs h.R0
    have hR := h.R0
    have hd := h.dom hs' (v := V s + e) (by simpa [dist_eq_norm] using he)
    rw [Dv_eq hs0' hd, div_eq_mul_inv, inv_eq_conj hs]
    set c := conj s / ((R ^ 2 : ℝ) : ℂ)
    have hc : ‖c‖ = 1 / R := by
      simp only [c]
      rw [← inv_eq_conj hs, norm_inv, mem_sphere_zero_iff_norm.1 hs, one_div]
    have hm : 0 < m - R * ε := by linarith [h.mε]
    have hL := norm_fD_sub_le hm (w₁ := u0 + s * (V s + e)) (w₂ := u0 + s * V s)
      (h.im_off hs' (by simpa [dist_eq_norm] using he))
      (by linarith [h.im_disc hs', mul_nonneg h.R0.le h.ε0])
    have e1 : 1 - U s * (Ball.fD (u0 + s * (V s + e)) * c) =
        (1 - U s * Ball.fD (u0 + s * V s) * c) -
          U s * c * (Ball.fD (u0 + s * (V s + e)) - Ball.fD (u0 + s * V s)) := by ring
    rw [e1]
    refine (norm_sub_le _ _).trans (le_trans ?_ (h.contr s hs))
    refine add_le_add le_rfl ?_
    rw [norm_mul, norm_mul, hc]
    have hw : ‖u0 + s * (V s + e) - (u0 + s * V s)‖ = R * ‖e‖ := by
      rw [show u0 + s * (V s + e) - (u0 + s * V s) = s * e by ring, norm_mul,
        mem_sphere_zero_iff_norm.1 hs]
    rw [hw] at hL
    calc ‖U s‖ * (1 / R) * ‖Ball.fD (u0 + s * (V s + e)) - Ball.fD (u0 + s * V s)‖
        ≤ ‖U s‖ * (1 / R) * (M2c (m - R * ε) * (R * ‖e‖)) := by
          gcongr; exact hL
      _ = ‖U s‖ * (M2c (m - R * ε) * ‖e‖) := by field_simp
      _ ≤ ‖U s‖ * (M2c (m - R * ε) * ε) := by
          gcongr
          unfold M2c
          have : Real.exp (-(m - R * ε)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
          have : 0 < 1 - Real.exp (-(m - R * ε)) := by linarith
          positivity
  start := by
    intro s0 hs0
    refine max_mod (F := fun s ↦ U s * (Hm s (V s) - 1 / 2)) h.R0 (fun s hs ↦ ?_) ?_ hs0
    · have hd := h.dom hs (v := V s) (mem_closedBall_self h.ε0)
      have hq := differentiableOn_Q2.differentiableAt (isOpen_Dh.mem_nhds hd)
      exact (h.dU s).mul (((h.dV s).pow 2).mul (hq.comp s (differentiableAt_id.mul (h.dV s)))
        |>.sub_const _)
    · intro s hs
      rw [Hm_eq (ne_zero_of_sphere hs h.R0), div_eq_mul_inv, ← inv_pow, inv_eq_conj hs]
      exact h.start s hs

end CircleHyp

/-! ### Lemma P240 from the checks -/

/-- The data of the construction: the checks on the circle, the bounds that put `u(𝗌)` in `G`, the
symmetry of `V`, `U`, and the check of Lemma P240 (c) near `u = 0`. -/
structure P240Data (V U : ℂ → ℂ) (R ε κ η m a b : ℝ) : Prop extends CircleHyp V U R ε κ η m where
  RG_lt : RG < R
  reB : ∀ s ∈ sphere (0 : ℂ) R, |(u0 + s * V s).re| ≤ a
  imB : ∀ s ∈ sphere (0 : ℂ) R, (u0 + s * V s).im ≤ b
  ga : a + R * (η / (1 - κ)) < 0.8
  gb : b + R * (η / (1 - κ)) < 1.3
  gm : 0.005 < m - R * (η / (1 - κ))
  symV : ∀ s, V (-conj s) = conj (V s)
  symU : ∀ s, U (-conj s) = conj (U s)
  V0im : (V 0).im = 0
  V0re : η / (1 - κ) < (V 0).re
  box : ∀ w ∈ Gset, ‖w‖ < 0.085 → rhoB < ‖fF w‖ + π * ‖w‖

/-- `u(𝗌) = u₀ + 𝗌·v(𝗌)`. -/
def uP (V U : ℂ → ℂ) (s : ℂ) : ℂ := u0 + s * FPHyp.vL V U s

theorem hyp240_of {V U : ℂ → ℂ} {R ε κ η m a b : ℝ} (h : P240Data V U R ε κ η m a b) :
    Hyp240 (uP V U) := by
  have hf := h.fp
  have hR := h.R0
  have hk1 : 0 < 1 - κ := by linarith [h.κ1]
  have sub : ball (0 : ℂ) RG ⊆ closedBall 0 R :=
    (ball_subset_ball h.RG_lt.le).trans ball_subset_closedBall
  -- `u(𝗌)` is close to `u₀ + 𝗌V(𝗌)`
  have near : ∀ s ∈ closedBall (0 : ℂ) R,
      ‖uP V U s - (u0 + s * V s)‖ ≤ R * (η / (1 - κ)) := by
    intro s hs
    rw [uP, show u0 + s * FPHyp.vL V U s - (u0 + s * V s) = s * (FPHyp.vL V U s - V s) by ring,
      norm_mul]
    exact mul_le_mul (by simpa using hs) (by simpa [dist_eq_norm] using hf.vL_mem hs)
      (norm_nonneg _) hR.le
  have hW : Differentiable ℂ fun s ↦ u0 + s * V s :=
    (differentiable_const _).add (differentiable_id.mul h.dV)
  have hfix : ∀ s ∈ closedBall (0 : ℂ) R, fF (uP V U s) = s ^ 2 / 2 := by
    intro s hs
    have := hf.Hm_vL hs
    rw [Hm] at this
    rw [uP, fF_eq, mul_pow, mul_assoc, this]
    ring
  have mem : ∀ s ∈ ball (0 : ℂ) RG, uP V U s ∈ Gset := by
    intro s hs
    have hs' := sub hs
    have n1 := near s hs'
    have h1 := abs_re_le_norm (uP V U s - (u0 + s * V s))
    have h2 := abs_im_le_norm (uP V U s - (u0 + s * V s))
    have r1 := re_le_of_sphere hW hR h.reB hs'
    have i1 := im_le_of_sphere hW hR h.imB hs'
    have i2 := h.im_disc hs'
    simp only [sub_re, sub_im] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (uP V U s).re (u0 + s * V s).re
      linarith [h.ga]
    · linarith [abs_le.1 h2, h.gm]
    · linarith [abs_le.1 h2, h.gb]
  have v0real : (FPHyp.vL V U 0).im = 0 := by
    have := hf.vL_neg_conj h.symV h.symU (s := 0) (by simp [hR.le])
    simp only [map_zero, neg_zero] at this
    have := congrArg Complex.im this
    simp at this; linarith
  refine ⟨?_, mem, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((differentiableOn_const _).add (differentiableOn_id.mul hf.differentiableOn_vL)).mono
      (ball_subset_ball h.RG_lt.le)
  · intro s hs
    have := hfix s (sub hs)
    rw [fF] at this
    linear_combination -this
  · simp [uP, u0]
  · refine ⟨(FPHyp.vL V U 0).re, ?_, ?_⟩
    · have := hf.vL_mem (s := 0) (by simp [hR.le])
      rw [mem_closedBall, dist_eq_norm] at this
      have := (abs_re_le_norm _).trans this
      simp only [sub_re] at this
      linarith [abs_le.1 this, h.V0re]
    · have hd : HasDerivAt (fun s ↦ FPHyp.vL V U s) (deriv (FPHyp.vL V U) 0) 0 :=
        (hf.differentiableOn_vL.differentiableAt (isOpen_ball.mem_nhds (by simp [hR]))).hasDerivAt
      have := ((hasDerivAt_id (0 : ℂ)).mul hd).const_add u0
      have e : uP V U = fun x ↦ u0 + (id * fun s ↦ FPHyp.vL V U s : ℂ → ℂ) x := rfl
      rw [e, this.deriv]
      apply Complex.ext <;> simp [v0real]
  · have hs1 : (s1 : ℂ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos s1_pos]
      exact s1_lt_RG.le.trans h.RG_lt.le
    have := hf.vL_neg_conj h.symV h.symU hs1
    rw [Complex.conj_ofReal] at this
    simp only [uP, this, map_add, map_mul, conj_u0, Complex.conj_ofReal]
    ring
  · intro s hs
    have hb := mem_ball_of_disc hs
    have hG := mem s hb
    by_cases hn : ‖uP V U s‖ < 0.085
    · have := h.box _ hG hn
      rw [hfix s (sub hb), norm_div, norm_pow, Complex.norm_ofNat] at this
      exact this
    · have hn' := not_lt.1 hn
      have h3 := mul_le_mul_of_nonneg_left hn' Real.pi_pos.le
      have h4 : 0 ≤ ‖s‖ ^ 2 / 2 := by positivity
      have : (0.26 : ℝ) < π * 0.085 := by nlinarith [Real.pi_gt_d2]
      unfold rhoB
      linarith

end MockTheta.V210
