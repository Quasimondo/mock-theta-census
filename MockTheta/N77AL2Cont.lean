module

public import MockTheta.N39Line
public import MockTheta.N73AThm34
public import MockTheta.N21Thm17
public import MockTheta.N28Cor
public import MockTheta.N34LGeom
import Mathlib.Tactic

/-!
# The kernel integrals `J(1/b)`, `J(b + 1/b)` below the axis near the positive real axis

Notation of v292 §4 and of `MockTheta.N73AThm34`: `M = (M₁, M₀)` the Mordell form of the kernel
integrals (`N16.n16_M`, above the axis), `Θ^{AB}` (`n73a_ThetaAB`), `𝒮` (`n26_p4_S`),
`J₀ = [0, −1; 1, 0]`, `c₀(x) = e^{πi/4}(2x)^{−1/2}` (`eichlerC (2x)`).

* `n77_al2_F`: `F(x) = 2κ·J₀·Π(4x)`, holomorphic on the cut plane (`n77_al2_F_diff`), equal to
  `M(x)` above the axis (`n77_al2_F_up`, Lemmas P5 (i), P6 of v52, v53) and to
  `J₀Θ^{AB}(4x) + c₀(x)𝒮Θ^{AB}(−1/x)` below it (`n77_al2_F_below`, Theorem 34 of v52):
  this is Part III, Lemma 8.2 (iii), used in v292 §4.
* `n77_al2_cont`: there is a ball around `x = 1` such that for `x` in it with `Im x < 0`
  the kernel integrals of v55 (`n27_J x 1 0`, along `b·L*`) satisfy
  `J(1/b) = −(i/√2)·b·Q^{1/60}P^{−1/24}·F₁(x)` and
  `J((1 + x)/b) = −(i/√2)·b·Q^{19/60}P^{−1/24}·F₀(x)`, the relation
  `J(1/b) = M₁/(2iq^{11/60}P_I)`, `J(b + 1/b) = M₀/(2iq^{29/60}P_I)` of Part I, (2.3) continued
  below the axis. The proof continues Theorem 17 of v24 (`N21.n21_thm17`, above the axis) across
  the positive real axis with the holomorphic kernel integral `N39.n39_J` on the fixed line
  `e^{−iπ/8}ℝ` (admissible near `x = 1`), and uses Lemma P58 of v88 below the axis.
-/

@[expose] public section

open Complex Set Filter Topology Metric Matrix
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N16 MockTheta.N21 MockTheta.N26 MockTheta.N27 MockTheta.N28
  MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N60 MockTheta.N73 QSeries.Modular

/-- `F(x) = 2κ·J₀·Π(4x)` (the kernel integrals `M` continued to the cut plane). -/
def n77_al2_F (x : ℂ) : Fin 2 → ℂ := (2 * n60a_kappa) • (n26_p4_J0 *ᵥ n73a_Pi (4 * x))

lemma n77_al2_F_diff : DifferentiableOn ℂ n77_al2_F slitPlane := by
  have h4 : MapsTo (fun x : ℂ ↦ 4 * x) slitPlane slitPlane := by
    intro x hx
    rcases hx with hx | hx
    · left
      simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, Nat.ofNat_pos,
        mul_pos_iff_of_pos_left] at hx ⊢
      exact hx
    · right; simpa using hx
  exact (differentiableOn_mulVec (n73a_Pi_diff.comp
    (differentiableOn_id.const_mul 4) h4)).const_smul (c := 2 * n60a_kappa)

lemma n77_al2_F_up {x : ℂ} (hx : 0 < x.im) : n77_al2_F x = n16_M x := by
  rw [n73a_lemmaP5_i hx, n77_al2_F, n73a_Pi_up (by simpa using hx.le), ← n73a_P6_i hx,
    smul_smul]

lemma n77_al2_F_below {x : ℂ} (hx : x.im < 0) :
    n77_al2_F x = n26_p4_J0 *ᵥ n73a_ThetaAB (4 * x) +
      eichlerC (2 * x) • (n26_p4_S *ᵥ n73a_ThetaAB (-1 / x)) := by
  have h := n73a_thm34 n77_al2_F n77_al2_F_diff (fun y hy ↦ n77_al2_F_up hy) hx
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination -hi

lemma n77_al2_b_one : z9_b 1 = 1 := by
  rw [z9_b, _root_.sqrt_eq_exp one_ne_zero, Complex.log_one, zero_div, Complex.exp_zero]

lemma n77_al2_ht_I (δ r : ℝ) : n28_ht δ (I * r) = r * Real.cos δ := by
  rw [n28_ht, Complex.exp_mul_I]
  simp [Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The line `e^{−iπ/8}ℝ` is admissible for the strip `0` at `x = 1`, `c₀ = 0`. -/
lemma n77_al2_adm_one : n34_l_adm 1 0 0 (π / 8) 0 := by
  have hc : 0 < Real.cos (π / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have e1 : n34_l_s 1 0 (0 - 1) = I * ((-(1 / 2) : ℝ) : ℂ) := by
    rw [n34_l_s, n77_al2_b_one]; push_cast; ring
  have e2 : -n34_l_cb 1 = I * ((-1 : ℝ) : ℂ) := by
    rw [n34_l_cb, n77_al2_b_one]; push_cast; ring
  have e3 : n34_l_s 1 0 0 = I * ((1 / 2 : ℝ) : ℂ) := by
    rw [n34_l_s, n77_al2_b_one]; push_cast; ring
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [n77_al2_b_one, Complex.arg_one, abs_zero, sub_zero]; linarith [Real.pi_pos]
  · rw [e1, n77_al2_ht_I]; nlinarith
  · rw [e2, n77_al2_ht_I]; nlinarith
  · rw [e3, n77_al2_ht_I]; nlinarith

lemma n77_al2_b_lower {x : ℂ} (hx : x.im < 0) : n27_b x = z9_b x := by
  rw [n27_b, n33_b_inv (n33_lower_slit hx), inv_inv]

lemma n77_al2_adm_lower {x : ℂ} (hx : x.im < 0) {c₀ : ℂ} {δ h₀ : ℝ}
    (h : n34_l_adm x c₀ 0 δ h₀) : n28_adm x c₀ δ h₀ := by
  unfold n34_l_adm at h
  unfold n28_adm n28_s n28_cb
  rw [n77_al2_b_lower hx]
  unfold n34_l_s n34_l_cb at h
  norm_num at h ⊢
  exact h

lemma n77_al2_Jup_eq (x v : ℂ) (δ : ℝ) : n33_m_Jup x 0 δ 0 v = n21_J x δ v := by
  unfold n33_m_Jup n21_J n21_w
  congr 1; funext r
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, zero_div, Complex.exp_zero,
    div_one]
  ring_nf

/-- The domain `{x ∈ ℂ ∖ (−∞, 0] : e^{−iπ/8}ℝ admissible at (x, 0)}` contains a ball around 1. -/
lemma n77_al2_ball : ∃ ε > 0, ∀ x ∈ ball (1 : ℂ) ε,
    x ∈ slitPlane ∧ n34_l_adm x 0 0 (π / 8) 0 := by
  have ho : IsOpen {x : ℂ | x ∈ slitPlane ∧ n34_l_adm x 0 0 (π / 8) 0} :=
    (n39_dom_open 0 (π / 8) 0).preimage (by fun_prop : Continuous fun x : ℂ ↦ (x, (0 : ℂ)))
  have h1 : (1 : ℂ) ∈ {x : ℂ | x ∈ slitPlane ∧ n34_l_adm x 0 0 (π / 8) 0} :=
    ⟨Or.inl (by simp), n77_al2_adm_one⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 1 h1
  exact ⟨ε, hε, fun x hx ↦ hb hx⟩

/-- Identity theorem on a ball: holomorphic functions that agree on its upper part agree. -/
lemma n77_al2_eqOn_ball {ε : ℝ} (hε : 0 < ε) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 1 ε)) (hg : DifferentiableOn ℂ g (ball 1 ε))
    (hup : ∀ x ∈ ball (1 : ℂ) ε, 0 < x.im → f x = g x) : EqOn f g (ball 1 ε) := by
  set x₀ : ℂ := 1 + ((ε / 2 : ℝ) : ℂ) * I
  have hx₀ : x₀ ∈ ball (1 : ℂ) ε := by
    rw [mem_ball, dist_eq, show x₀ - 1 = ((ε / 2 : ℝ) : ℂ) * I by ring, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hx₀i : 0 < x₀.im := by simp [x₀]; positivity
  have hopen : IsOpen (ball (1 : ℂ) ε ∩ {x : ℂ | 0 < x.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hev : f =ᶠ[𝓝 x₀] g := by
    filter_upwards [hopen.mem_nhds ⟨hx₀, hx₀i⟩] with x hx
    exact hup x hx.1 hx.2
  exact (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hx₀ hev

lemma n77_al2_sqrt120 : ((√120 : ℝ) : ℂ) = 2 * ((√15 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) := by
  have : √120 = 2 * √15 * √2 := by
    rw [mul_assoc, ← Real.sqrt_mul (by norm_num), show (120 : ℝ) = 2 ^ 2 * (15 * 2) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact_mod_cast this

/-- **The kernel integrals below the axis near `x = 1`.** There is `ε > 0` such that for
`x ∈ B(1, ε)` with `Im x < 0`:
`J(1/b) = −(i/√2)·b·Q^{1/60}P^{−1/24}·F₁(x)`, `J((1 + x)/b) = −(i/√2)·b·Q^{19/60}P^{−1/24}·F₀(x)`,
with `F = (F₁, F₀) = J₀Θ^{AB}(4x) + c₀(x)𝒮Θ^{AB}(−1/x)` (`n77_al2_F_below`). -/
theorem n77_al2_cont : ∃ ε > 0, ∀ x ∈ ball (1 : ℂ) ε, x.im < 0 →
    n27_J x 1 0 (1 / n27_b x) = -(I / ((√2 : ℝ) : ℂ)) * n27_b x * n27_Qp x (1 / 60) *
      n27_Pp x (-(1 / 24)) * n77_al2_F x 0 ∧
    n27_J x 1 0 ((1 + x) / n27_b x) = -(I / ((√2 : ℝ) : ℂ)) * n27_b x * n27_Qp x (19 / 60) *
      n27_Pp x (-(1 / 24)) * n77_al2_F x 1 := by
  obtain ⟨ε, hε, hB⟩ := n77_al2_ball
  set δ : ℝ := π / 8
  have hsl : ∀ x ∈ ball (1 : ℂ) ε, x ∈ slitPlane := fun x hx ↦ (hB x hx).1
  have hJd : ∀ v : ℂ → ℂ, DifferentiableOn ℂ v (ball 1 ε) →
      DifferentiableOn ℂ (fun x ↦ n39_J δ 0 x 0 (v x)) (ball 1 ε) := by
    intro v hv
    have h := n39_J_diff 0 δ 0
    refine h.comp (f := fun x ↦ ((x, (0 : ℂ)), v x)) ?_ ?_
    · exact (differentiableOn_id.prodMk (differentiableOn_const _)).prodMk hv
    · intro x hx
      exact ⟨⟨(hB x hx).1, (hB x hx).2⟩, Set.mem_univ _⟩
  have hbd : DifferentiableOn ℂ z9_b (ball 1 ε) := fun x hx ↦
    (n33_differentiableAt_b (hsl x hx)).differentiableWithinAt
  have hbne : ∀ x ∈ ball (1 : ℂ) ε, z9_b x ≠ 0 := fun x hx ↦ n33_b_ne (hsl x hx)
  have hx0 : ∀ x ∈ ball (1 : ℂ) ε, x ≠ 0 := fun x hx ↦ slitPlane_ne_zero (hsl x hx)
  have hv1 : DifferentiableOn ℂ (fun x ↦ 1 / z9_b x) (ball 1 ε) :=
    (differentiableOn_const _).div hbd hbne
  have hv2 : DifferentiableOn ℂ (fun x ↦ z9_b x + 1 / z9_b x) (ball 1 ε) := hbd.add hv1
  have hFd : ∀ i : Fin 2, DifferentiableOn ℂ (fun x ↦ n77_al2_F x i) (ball 1 ε) := fun i ↦
    (differentiableOn_pi.1 n77_al2_F_diff i).mono fun x hx ↦ hsl x hx
  have hpre : ∀ c : ℂ, DifferentiableOn ℂ (fun x ↦ ((√15 : ℝ) * n16_t x / π) * qOf (c * x) *
      qOf (-1 / x / 48)) (ball 1 ε) := by
    intro c
    have h1 : Differentiable ℂ fun x : ℂ ↦ ((√15 : ℝ) * n16_t x / π) * qOf (c * x) := by
      unfold n16_t qOf; fun_prop
    refine h1.differentiableOn.mul fun x hx ↦ ?_
    have := hx0 x hx
    unfold qOf
    fun_prop (disch := assumption)
  have hup : ∀ x ∈ ball (1 : ℂ) ε, 0 < x.im →
      (√120 : ℝ) * z9_b x * n39_J δ 0 x 0 (1 / z9_b x) =
        ((√15 : ℝ) * n16_t x / π) * qOf (-1 / 60 * x) * qOf (-1 / x / 48) * n77_al2_F x 0 ∧
      (√120 : ℝ) * z9_b x * n39_J δ 0 x 0 (z9_b x + 1 / z9_b x) =
        ((√15 : ℝ) * n16_t x / π) * qOf (-19 / 60 * x) * qOf (-1 / x / 48) *
          n77_al2_F x 1 := by
    intro x hx hi
    obtain ⟨hδ, hδ', -⟩ := (hB x hx).2
    have hδ2 : δ < π / 2 - arg (z9_b x) := by
      have := le_abs_self (arg (z9_b x)); linarith
    obtain ⟨-, -, j1, j0⟩ := n21_thm17 hi hδ hδ2
    rw [n39_J_upper hi, n39_J_upper hi, n77_al2_Jup_eq, n77_al2_Jup_eq, j1, j0,
      n77_al2_F_up hi]
    have m0 : n16_M x 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := rfl
    have m1 : n16_M x 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) := rfl
    rw [m0, m1, n21_root60 hi, show -x / 60 = -1 / 60 * x by ring,
      show -19 * x / 60 = -19 / 60 * x by ring]
    constructor <;> ring
  have e1 := n77_al2_eqOn_ball hε
    (((differentiableOn_const _).mul hbd).mul (hJd _ hv1)) ((hpre _).mul (hFd 0))
    fun x hx hi ↦ (hup x hx hi).1
  have e0 := n77_al2_eqOn_ball hε
    (((differentiableOn_const _).mul hbd).mul (hJd _ hv2)) ((hpre _).mul (hFd 1))
    fun x hx hi ↦ (hup x hx hi).2
  refine ⟨ε, hε, fun x hx hi ↦ ?_⟩
  have h1 := e1 hx
  have h0 := e0 hx
  simp only [Pi.mul_apply] at h1 h0
  have hadm := n77_al2_adm_lower hi (hB x hx).2
  have hb := n77_al2_b_lower hi
  have hbn := hbne x hx
  have hxn := hx0 x hx
  rw [n39_J_lower hi, n28_exp_zero, ← n28_J_one hi _ hadm] at h1 h0
  have hsq : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hxn
  have hv : (1 + x) / n27_b x = z9_b x + 1 / z9_b x := by
    rw [hb]
    field_simp
    rw [hsq]
    ring
  have hs := n77_al2_sqrt120
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h15 : ((√15 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  have hq1 : qOf (-1 / 60 * x) = n27_Qp x (1 / 60) := by
    rw [qOf, n27_Qp]; congr 1; ring
  have hq19 : qOf (-19 / 60 * x) = n27_Qp x (19 / 60) := by
    rw [qOf, n27_Qp]; congr 1; ring
  have hp : qOf (-1 / x / 48) = n27_Pp x (-(1 / 24)) := by
    rw [qOf, n27_Pp]; congr 1; field_simp; ring
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht : n16_t x = -(2 * π * I * z9_b x ^ 2) := by rw [n16_t, hsq]
  rw [hq1, hp, hs, ht] at h1
  rw [hq19, hp, hs, ht] at h0
  rw [hv, hb]
  constructor
  · refine mul_left_cancel₀ (show (2 : ℂ) * (√15 : ℝ) * (√2 : ℝ) * z9_b x ≠ 0 by
      simp [hbn, h2, h15]) ?_
    rw [show (2 : ℂ) * (√15 : ℝ) * (√2 : ℝ) * z9_b x * n27_J x 1 0 (1 / z9_b x) =
      2 * (√15 : ℝ) * (√2 : ℝ) * z9_b x * n27_J x 1 0 (1 / z9_b x) from rfl]
    rw [show (2 : ℂ) * (√15 : ℝ) * (√2 : ℝ) * z9_b x * n27_J x 1 0 (1 / z9_b x) =
      2 * ((√15 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) * z9_b x * n27_J x 1 0 (1 / z9_b x) by ring, h1]
    field_simp
  · refine mul_left_cancel₀ (show (2 : ℂ) * (√15 : ℝ) * (√2 : ℝ) * z9_b x ≠ 0 by
      simp [hbn, h2, h15]) ?_
    rw [show (2 : ℂ) * (√15 : ℝ) * (√2 : ℝ) * z9_b x * n27_J x 1 0 (z9_b x + 1 / z9_b x) =
      2 * ((√15 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) * z9_b x * n27_J x 1 0 (z9_b x + 1 / z9_b x) by
      ring, h0]
    field_simp

end MockTheta.N77
