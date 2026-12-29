module

public import MockTheta.N77AL2Cont
public import MockTheta.N73AObsF1
public import MockTheta.N73AThm28i
import Mathlib.Tactic

/-!
# The kernel integrals of the fixed point `c₀ = −x/2` below the axis near `x = 1`

Notation of v36 §0, v51, v293 §4 and of `MockTheta.N73AThm28i`, `MockTheta.N73AThm33`:
`J(·; −1)` the kernel integral with kernel `1/(1 − e^{2πy/b})` (`w̃ = −1`, `c₀ = −x/2`),
`P(τ) = eichlerP n60a_g n60a_kappa τ` the period integral of Theorem 33 of v51,
`Θ̂ = N60.n60a_Theta`, `c(τ) = eichlerC τ = e^{πi/4}τ^{−1/2}`, `𝒮 = N26.n26_p4_S`.

* `n77_al4_cont`: there is a ball around `x = 1` such that for `x` in it with `Im x < 0`
  the kernel integrals of v56 at `w̃ = −1` on the line `b·(L* − i/4)`
  (`n27_J x (−1) (−1/4)`) satisfy `i·P^{1/24}Q^{−1/60}·J(1/b) = b·P₀(x)` and
  `i·P^{1/24}Q^{−19/60}·J((1 + x)/b) = b·P₁(x)`: the form (i) of `N` of v36 (Theorem 28 (i),
  `N73.n73a_thm28_i_line`) continued across the positive real axis with the holomorphic kernel
  integral `N39.n39_J` on the fixed line `e^{−iπ/8}(−i/2 + ℝ)`, and Theorem 33 of v51;
* `n77_al4_P_below`: for `Im x < 0`, `P(x) = ½[Θ̂(x) − c(x)𝒮Θ̂(−1/x)]` (Observation F1 of v38),
  and `n77_al4_P0_below`, `n77_al4_P1_below`: its components with the false theta functions
  `A(−Q^{1/2})`, `B(−Q^{1/2})`, `A(−P)`, `B(−P)` (Part III, (2.2) and Lemma 6.1 (ii)).
-/

@[expose] public section

open Complex Set Filter Topology Metric Matrix QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N26 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.N60 MockTheta.N73

lemma n77_al4_cos_gt : 1 / 2 < Real.cos (π / 8) := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π / 8) (y := π / 3)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rwa [Real.cos_pi_div_three] at h

/-- The line `e^{−iπ/8}(−i/2 + ℝ)` is admissible for the strip `0` at `x = 1`, `c₀ = −1/2`. -/
lemma n77_al4_adm_one : n34_l_adm 1 (-1 / 2) 0 (π / 8) (-(1 / 2)) := by
  have hc := n77_al4_cos_gt
  have e1 : n34_l_s 1 (-1 / 2) (0 - 1) = I * ((-1 : ℝ) : ℂ) := by
    rw [n34_l_s, n77_al2_b_one]; push_cast; ring
  have e2 : -n34_l_cb 1 = I * ((-1 : ℝ) : ℂ) := by
    rw [n34_l_cb, n77_al2_b_one]; push_cast; ring
  have e3 : n34_l_s 1 (-1 / 2) 0 = I * ((0 : ℝ) : ℂ) := by
    rw [n34_l_s, n77_al2_b_one]; push_cast; ring
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [n77_al2_b_one, Complex.arg_one, abs_zero, sub_zero]; linarith [Real.pi_pos]
  · rw [e1, n77_al2_ht_I]; linarith
  · rw [e2, n77_al2_ht_I]; linarith
  · rw [e3, n77_al2_ht_I]; norm_num

/-- The domain `{x ∈ ℂ ∖ (−∞, 0] : e^{−iπ/8}(−i/2 + ℝ) admissible at (x, −x/2)}` contains a ball
around `1`. -/
lemma n77_al4_ball : ∃ ε > 0, ∀ x ∈ ball (1 : ℂ) ε,
    x ∈ slitPlane ∧ n34_l_adm x (-x / 2) 0 (π / 8) (-(1 / 2)) := by
  have ho : IsOpen {x : ℂ | x ∈ slitPlane ∧ n34_l_adm x (-x / 2) 0 (π / 8) (-(1 / 2))} :=
    (n39_dom_open 0 (π / 8) (-(1 / 2))).preimage
      (by fun_prop : Continuous fun x : ℂ ↦ (x, -x / 2))
  have h1 : (1 : ℂ) ∈ {x : ℂ | x ∈ slitPlane ∧ n34_l_adm x (-x / 2) 0 (π / 8) (-(1 / 2))} :=
    ⟨Or.inl (by simp), n77_al4_adm_one⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 1 h1
  exact ⟨ε, hε, fun x hx ↦ hb hx⟩

/-- `P = eichlerP n60a_g n60a_kappa` equals `Φ̃(τ) − (−iτ)^{−1/2}𝒮Φ̃(−1/τ)` above the axis. -/
lemma n77_al4_P_up {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerP n60a_g n60a_kappa τ =
      n73a_Phi τ - (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ n73a_Phi (-1 / τ)) :=
  ((n73a_thm33.1 τ hτ).2).symm

/-- `P(x) = ½[Θ̂(x) − c(x)·𝒮·Θ̂(−1/x)]` for `Im x < 0`. -/
theorem n77_al4_P_below {x : ℂ} (hx : x.im < 0) :
    eichlerP n60a_g n60a_kappa x =
      (1 / 2 : ℂ) • (n60a_Theta x - eichlerC x • (n26_p4_S *ᵥ n60a_Theta (-1 / x))) :=
  ((n73a_obsF1 _ (differentiableOn_eichlerP n60a_hyp n60a_kappa) fun _ hτ ↦
    n77_al4_P_up hτ).1 x hx).2.2

lemma n77_al4_Theta0 (τ : ℂ) :
    n60a_Theta τ 0 = qOf (-τ / 240) * n73a_falseA (-(qOf (τ / 2))⁻¹) := by
  have h := congrFun (n73a_Theta_AB τ) 0
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h
  linear_combination 2 * h

lemma n77_al4_Theta1 (τ : ℂ) :
    n60a_Theta τ 1 = -(qOf (-49 * τ / 240) * n73a_falseB (-(qOf (τ / 2))⁻¹)) := by
  have h := congrFun (n73a_Theta_AB τ) 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  linear_combination 2 * h

lemma n77_al4_qOf_x (x : ℂ) (α : ℂ) : qOf (-α * x) = n27_Qp x α := by
  rw [qOf, n27_Qp]; congr 1; ring

lemma n77_al4_qOf_inv_x (x α : ℂ) : qOf (α / x) = n27_Pp x (2 * α) := by
  rw [qOf, n27_Pp]; congr 1; ring

/-- The first component of `P` below the axis:
`P₀(x) = ½[Q^{1/240}A(−Q^{1/2}) − c(x)·k·(s₂P^{1/120}A(−P) − s₁P^{49/120}B(−P))]`,
`k = 2/√5`, `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`. -/
theorem n77_al4_P0_below {x : ℂ} (hx : x.im < 0) :
    eichlerP n60a_g n60a_kappa x 0 =
      (n27_Qp x (1 / 240) * n73a_falseA (-n27_Qp x (1 / 2)) -
        eichlerC x * (((2 / √5 : ℝ) : ℂ) *
          (((Real.sin (2 * π / 5) : ℝ) : ℂ) * (n27_Pp x (1 / 120) * n73a_falseA (-n27_P x)) -
            ((Real.sin (π / 5) : ℝ) : ℂ) *
              (n27_Pp x (49 / 120) * n73a_falseB (-n27_P x))))) / 2 := by
  have hx0 := n27_x_ne_zero hx
  have e1 : qOf (-x / 240) = n27_Qp x (1 / 240) := by
    rw [← n77_al4_qOf_x]; congr 1; ring
  have e2 : (qOf (x / 2))⁻¹ = n27_Qp x (1 / 2) := by
    rw [← n77_al4_qOf_x, qOf, qOf, ← Complex.exp_neg]; congr 1; ring
  have e3 : qOf (-(-1 / x) / 240) = n27_Pp x (1 / 120) := by
    rw [show -(-1 / x) / 240 = (1 / 240) / x by ring, n77_al4_qOf_inv_x]; norm_num
  have e4 : qOf (-49 * (-1 / x) / 240) = n27_Pp x (49 / 120) := by
    rw [show -49 * (-1 / x) / 240 = (49 / 240) / x by ring, n77_al4_qOf_inv_x]; norm_num
  have e5 : (qOf (-1 / x / 2))⁻¹ = n27_P x := by
    rw [qOf, n27_P, ← Complex.exp_neg]; congr 1; ring
  rw [n77_al4_P_below hx]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, n26_p4_S, Matrix.smul_mulVec,
    Matrix.cons_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_fin_one, Matrix.empty_mulVec]
  rw [n77_al4_Theta0, n77_al4_Theta0, n77_al4_Theta1, e1, e2, e3, e4, e5]
  ring

/-- The second component of `P` below the axis:
`P₁(x) = ½[−Q^{49/240}B(−Q^{1/2}) − c(x)·k·(s₁P^{1/120}A(−P) + s₂P^{49/120}B(−P))]`. -/
theorem n77_al4_P1_below {x : ℂ} (hx : x.im < 0) :
    eichlerP n60a_g n60a_kappa x 1 =
      (-(n27_Qp x (49 / 240) * n73a_falseB (-n27_Qp x (1 / 2))) -
        eichlerC x * (((2 / √5 : ℝ) : ℂ) *
          (((Real.sin (π / 5) : ℝ) : ℂ) * (n27_Pp x (1 / 120) * n73a_falseA (-n27_P x)) +
            ((Real.sin (2 * π / 5) : ℝ) : ℂ) *
              (n27_Pp x (49 / 120) * n73a_falseB (-n27_P x))))) / 2 := by
  have hx0 := n27_x_ne_zero hx
  have e1 : qOf (-49 * x / 240) = n27_Qp x (49 / 240) := by
    rw [← n77_al4_qOf_x]; congr 1; ring
  have e2 : (qOf (x / 2))⁻¹ = n27_Qp x (1 / 2) := by
    rw [← n77_al4_qOf_x, qOf, qOf, ← Complex.exp_neg]; congr 1; ring
  have e3 : qOf (-(-1 / x) / 240) = n27_Pp x (1 / 120) := by
    rw [show -(-1 / x) / 240 = (1 / 240) / x by ring, n77_al4_qOf_inv_x]; norm_num
  have e4 : qOf (-49 * (-1 / x) / 240) = n27_Pp x (49 / 120) := by
    rw [show -49 * (-1 / x) / 240 = (49 / 240) / x by ring, n77_al4_qOf_inv_x]; norm_num
  have e5 : (qOf (-1 / x / 2))⁻¹ = n27_P x := by
    rw [qOf, n27_P, ← Complex.exp_neg]; congr 1; ring
  rw [n77_al4_P_below hx]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, n26_p4_S, Matrix.smul_mulVec,
    Matrix.cons_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_fin_one, Matrix.empty_mulVec]
  rw [n77_al4_Theta1, n77_al4_Theta0, n77_al4_Theta1, e1, e2, e3, e4, e5]
  ring

/-- **The kernel integrals of the fixed point below the axis near `x = 1`.** There is `ε > 0`
such that for `x ∈ B(1, ε)` with `Im x < 0`, with `J = J(·; −1)` along `b·(L* − i/4)`:
`i·P^{1/24}Q^{−1/60}·J(1/b) = b·P₀(x)` and `i·P^{1/24}Q^{−19/60}·J((1 + x)/b) = b·P₁(x)`. -/
theorem n77_al4_cont : ∃ ε > 0, ∀ x ∈ ball (1 : ℂ) ε, x.im < 0 →
    I * n27_Pp x (1 / 24) * n27_Qp x (-(1 / 60)) * n27_J x (-1) (-(1 / 4)) (1 / n27_b x) =
      n27_b x * eichlerP n60a_g n60a_kappa x 0 ∧
    I * n27_Pp x (1 / 24) * n27_Qp x (-(19 / 60)) *
        n27_J x (-1) (-(1 / 4)) ((1 + x) / n27_b x) =
      n27_b x * eichlerP n60a_g n60a_kappa x 1 := by
  obtain ⟨ε, hε, hB⟩ := n77_al4_ball
  set δ : ℝ := π / 8
  set h₀ : ℝ := -(1 / 2)
  have hsl : ∀ x ∈ ball (1 : ℂ) ε, x ∈ slitPlane := fun x hx ↦ (hB x hx).1
  have hJd : ∀ v : ℂ → ℂ, DifferentiableOn ℂ v (ball 1 ε) →
      DifferentiableOn ℂ (fun x ↦ n39_J δ h₀ x (-x / 2) (v x)) (ball 1 ε) := by
    intro v hv
    have h := n39_J_diff 0 δ h₀
    refine h.comp (f := fun x ↦ ((x, -x / 2), v x)) ?_ ?_
    · exact ((differentiableOn_id.prodMk (differentiableOn_id.neg.div_const 2))).prodMk hv
    · intro x hx
      exact ⟨⟨(hB x hx).1, (hB x hx).2⟩, Set.mem_univ _⟩
  have hbd : DifferentiableOn ℂ z9_b (ball 1 ε) := fun x hx ↦
    (n33_differentiableAt_b (hsl x hx)).differentiableWithinAt
  have hbne : ∀ x ∈ ball (1 : ℂ) ε, z9_b x ≠ 0 := fun x hx ↦ n33_b_ne (hsl x hx)
  have hx0 : ∀ x ∈ ball (1 : ℂ) ε, x ≠ 0 := fun x hx ↦ slitPlane_ne_zero (hsl x hx)
  have hv1 : DifferentiableOn ℂ (fun x ↦ 1 / z9_b x) (ball 1 ε) :=
    (differentiableOn_const _).div hbd hbne
  have hv2 : DifferentiableOn ℂ (fun x ↦ z9_b x + 1 / z9_b x) (ball 1 ε) := hbd.add hv1
  have hPd : ∀ i : Fin 2, DifferentiableOn ℂ (fun x ↦ eichlerP n60a_g n60a_kappa x i)
      (ball 1 ε) := fun i ↦
    (differentiableOn_pi.1 (differentiableOn_eichlerP n60a_hyp n60a_kappa) i).mono
      fun x hx ↦ hsl x hx
  have hpre : ∀ c : ℂ, DifferentiableOn ℂ (fun x ↦ I / z9_b x * cexp (π * I / (24 * x)) *
      qOf (c * x)) (ball 1 ε) := by
    intro c
    refine (((differentiableOn_const _).div hbd hbne).mul fun x hx ↦ ?_).mul ?_
    · have := hx0 x hx
      exact (by fun_prop (disch := simpa using this) :
        DifferentiableAt ℂ (fun x : ℂ ↦ cexp (π * I / (24 * x))) x).differentiableWithinAt
    · unfold qOf; fun_prop
  have hup : ∀ x ∈ ball (1 : ℂ) ε, 0 < x.im →
      I / z9_b x * cexp (π * I / (24 * x)) * qOf (1 / 60 * x) *
          n39_J δ h₀ x (-x / 2) (1 / z9_b x) = eichlerP n60a_g n60a_kappa x 0 ∧
      I / z9_b x * cexp (π * I / (24 * x)) * qOf (19 / 60 * x) *
          n39_J δ h₀ x (-x / 2) (z9_b x + 1 / z9_b x) = eichlerP n60a_g n60a_kappa x 1 := by
    intro x hx hi
    have h28 := n73a_thm28_i_line hi (hB x hx).2
    rw [n77_al4_P_up hi, h28, add_sub_cancel_left, n39_J_upper hi, n39_J_upper hi]
    simp only [n73a_N1L, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    constructor
    · rw [show x / 60 = 1 / 60 * x by ring]; ring
    · rw [show 19 * x / 60 = 19 / 60 * x by ring]; ring
  have e1 := n77_al2_eqOn_ball hε ((hpre _).mul (hJd _ hv1)) (hPd 0)
    fun x hx hi ↦ (hup x hx hi).1
  have e0 := n77_al2_eqOn_ball hε ((hpre _).mul (hJd _ hv2)) (hPd 1)
    fun x hx hi ↦ (hup x hx hi).2
  refine ⟨ε, hε, fun x hx hi ↦ ?_⟩
  have h1 := e1 hx
  have h0 := e0 hx
  simp only [Pi.mul_apply] at h1 h0
  have hadm := n77_al2_adm_lower hi (hB x hx).2
  have hb := n77_al2_b_lower hi
  have hbn := hbne x hx
  have hxn := hx0 x hx
  have hJ : ∀ v : ℂ, n39_J δ h₀ x (-x / 2) v = n27_J x (-1) (-(1 / 4)) v := fun v ↦ by
    have h := n28_J_eq_Jline hi (-x / 2) v (η := -(1 / 4)) (by norm_num)
      (by rw [n28_kh_half hi]; norm_num) (by rw [n28_kh_half hi]; norm_num) hadm
    rw [n39_J_lower hi, ← h, n28_exp_half hi]
  rw [hJ] at h1 h0
  have hsq : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hxn
  have hv : (1 + x) / n27_b x = z9_b x + 1 / z9_b x := by
    rw [hb]
    field_simp
    rw [hsq]
    ring
  have hP : cexp (π * I / (24 * x)) = n27_Pp x (1 / 24) := by
    rw [n27_Pp]; congr 1; field_simp
  have hq1 : qOf (1 / 60 * x) = n27_Qp x (-(1 / 60)) := by
    rw [← n77_al4_qOf_x]; congr 1; ring
  have hq19 : qOf (19 / 60 * x) = n27_Qp x (-(19 / 60)) := by
    rw [← n77_al4_qOf_x]; congr 1; ring
  rw [hP, hq1] at h1
  rw [hP, hq19] at h0
  rw [hv, hb, ← h1, ← h0]
  constructor
  · field_simp
  · field_simp

end MockTheta.N77
