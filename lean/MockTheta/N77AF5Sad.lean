module

public import MockTheta.N77AF2Line
import Mathlib.Tactic

/-!
# The saddle points `û₊ = π/3` of `E₊` and `û₋ = 5π/3` of `E₋`

`E₊(û) = Φ(û − π/2)` (`n77_af2_Ep`), `E₋(û) = Ψ(û − π/2) − π²` (`n77_af2_Em`):

* `E₊(π/3) = iV/2`, `E₋(5π/3) = −iV/2` (`n77_af5_Ep_x`, `n77_af5_Em_x`), i.e. `F₊(u₊) = iV/2`,
  `F₋(u₋) = −iV/2` of v290 §2;
* `E₊′(π/3) = 0`, `E₋′(5π/3) = 0` (`n77_af5_Ep_deriv`, `n77_af5_Em_deriv`), from
  `E₊′(û) = −(û − π/2) − (i/2)log(1 − e^{iû})` and `E₋′ = E₊′ + π`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N69 MockTheta.N76

lemma n77_af5_Ep_x : n77_af2_Ep ((π / 3 : ℝ) : ℂ) = I * Vcl / 2 := by
  rw [n77_af2_Ep, show ((π / 3 : ℝ) : ℂ) - π / 2 = -(π / 6) by push_cast; ring, n76_gp_Phi_us,
    MockTheta.V211.A1]
  ring

lemma n77_af5_L53 : n69_f_L ((5 * π / 3 : ℝ) : ℂ) =
    ((π ^ 2 / 6 - 5 * π / 3 * (2 * π - 5 * π / 3) / 4 : ℝ) : ℂ) - Vcl * I := by
  have hpi := Real.pi_pos
  simp only [n69_f_L, ofReal_im, le_refl, ↓reduceIte]
  rw [mul_comm, MockTheta.V189.Li2_exp, MockTheta.V189.Cc2_eq (by positivity) (by linarith)]
  have hC : MockTheta.V189.Cl2 (5 * π / 3) = -Vcl := by
    rw [show 5 * π / 3 = -(π / 3) + 2 * π by ring, MockTheta.V189.Cl2_periodic,
      MockTheta.V189.Cl2_neg, Vcl_eq]
  rw [hC]
  push_cast
  ring

lemma n77_af5_Em_x : n77_af2_Em ((5 * π / 3 : ℝ) : ℂ) = -(I * Vcl) / 2 := by
  rw [n77_af2_Em_eq, n77_af2_Ep, n76_gp_Phi,
    show ((5 * π / 3 : ℝ) : ℂ) - π / 2 + π / 2 = ((5 * π / 3 : ℝ) : ℂ) by ring, n77_af5_L53]
  push_cast
  ring

lemma n77_af5_mem_W {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * π) : ((x : ℝ) : ℂ) ∈ n76_Sphi (π / 2) := by
  simp only [n76_Sphi, MockTheta.N52.n52_rot_A, Real.cos_pi_div_two, Real.sin_pi_div_two,
    ofReal_re, ofReal_im, mul_zero, zero_div, sub_zero, mem_setOf_eq]
  exact ⟨h0, h1⟩

/-- `E₊′(û) = −(û − π/2) + D(û)/2` on the strips. -/
lemma n77_af5_Ep_hasDeriv {φ : ℝ} {w : ℂ} (hw : w ∈ n76_Sphi φ) :
    HasDerivAt n77_af2_Ep (-(w - π / 2) + n69_f_D w / 2) w := by
  have he : n77_af2_Ep = fun w ↦ -(w - π / 2) ^ 2 / 2 + n69_f_L w / 2 :=
    funext n77_af2_Ep_eq
  rw [he]
  have h1 : HasDerivAt (fun w : ℂ ↦ -(w - π / 2) ^ 2 / 2) (-(w - π / 2)) w := by
    have := (((hasDerivAt_id' w).sub_const ((π : ℂ) / 2)).pow 2).neg.div_const 2
    convert this using 1
    norm_num
    ring
  exact h1.add ((n76_hasDerivAt_L_D hw).1.div_const 2)

lemma n77_af5_D_real {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * π) :
    n69_f_D (x : ℂ) = -I * Complex.log (1 - cexp (I * x)) := by
  have hW : ((x : ℝ) : ℂ) ∈ n76_W := by
    simp only [n76_W, mem_setOf_eq, ofReal_re]
    rw [abs_lt]; constructor <;> linarith
  rw [(n76_L_eqOn_up _ (Or.inr hW)).2]
  rfl

lemma n77_af5_exp_pi3 : cexp (I * ((π / 3 : ℝ) : ℂ)) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

lemma n77_af5_exp_5pi3 :
    cexp (I * ((5 * π / 3 : ℝ) : ℂ)) = 1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    show 5 * π / 3 = -(π / 3) + 2 * π by ring, Real.cos_add_two_pi, Real.sin_add_two_pi,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n77_af5_log_exp {a : ℝ} (h0 : -π < a) (h1 : a ≤ π) :
    Complex.log (cexp ((a : ℂ) * I)) = (a : ℂ) * I := by
  refine Complex.log_exp ?_ ?_ <;> simpa using by first | exact h0 | exact h1

lemma n77_af5_Ep_deriv : HasDerivAt n77_af2_Ep 0 ((π / 3 : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have h := n77_af5_Ep_hasDeriv (n77_af5_mem_W (x := π / 3) (by positivity) (by linarith))
  rw [n77_af5_D_real (by positivity) (by linarith), n77_af5_exp_pi3] at h
  have e : (1 : ℂ) - (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) = cexp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  rw [e, n77_af5_log_exp (by linarith) (by linarith)] at h
  convert h using 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma n77_af5_Em_deriv : HasDerivAt n77_af2_Em 0 ((5 * π / 3 : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have h := n77_af5_Ep_hasDeriv (n77_af5_mem_W (x := 5 * π / 3) (by positivity) (by linarith))
  rw [n77_af5_D_real (by positivity) (by linarith), n77_af5_exp_5pi3] at h
  have e : (1 : ℂ) - (1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I) = cexp (((π / 3 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast; ring
  rw [e, n77_af5_log_exp (by linarith) (by linarith)] at h
  have he : n77_af2_Em = fun w ↦ n77_af2_Ep w + π * w - π ^ 2 := funext n77_af2_Em_eq
  rw [he]
  have h2 := (h.add ((hasDerivAt_id ((5 * π / 3 : ℝ) : ℂ)).const_mul (π : ℂ))).sub_const
    ((π : ℂ) ^ 2)
  refine HasDerivAt.congr_deriv (f := fun w ↦ n77_af2_Ep w + π * w - π ^ 2) h2 ?_
  push_cast
  ring_nf
  rw [I_sq]
  ring

end MockTheta.N77
