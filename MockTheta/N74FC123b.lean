module

public import MockTheta.N74FC123a
public import MockTheta.N74DP102iv
public import MockTheta.Z9C120
import Mathlib.Tactic

/-!
# v120 Theorem 123: Theorem 120 at `u = (ct + iπ)/(2πb)`

Notation of v118/v120: `Im x > 0`, `t = −2πix`, `b = x^{1/2}`, `N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) +
A_c·Õ(Q̃^{1/2}Ỹ_c)` (`n74_d_N`).

* `n74_f_R120_u2`: `𝓡((ct + iπ)/(2πb)) = e^{A − iπ/2 − π²/t}·N_c`,
  `A = π²/(12t) + iπc − t(1/48 + c/2)` (Step 1 of the proof of Theorem 123: at this `u`,
  `Y = −i·Q^{1/4}Q^c` and `Ỹ = Q̃^{1/2}Ỹ_c`);
* `n74_f_F2_eq`: `F(w/(2πb)) = P(w)e^{−w²/(4t)}e^{cw}e^{iπw/t}` at this `u`;
* `n74_f_IC2_N`: `(2πb)⁻¹∫ F̂₂ = e^{A − iπ/2 − π²/t}·N_c` for `Re x > 0` (Theorem 120 of v110,
  `z9_theorem120`, on the contour of `MockTheta.N74FC123a`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- `u = (ct + iπ)/(2πb)`. -/
def n74_f_u2 (x : ℂ) (c : ℝ) : ℂ := (c * z7_t x + π * I) / (2 * π * z9_b x)

/-- **Step 1**: `𝓡((ct + iπ)/(2πb)) = e^{A − iπ/2 − π²/t}·N_c`. -/
theorem n74_f_R120_u2 (hx : 0 < x.im) (c : ℝ) :
    z7_R120 x (n74_f_u2 x c) =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
        π ^ 2 / z7_t x) * n74_d_N x c := by
  have hx0 : x ≠ 0 := z9_ne_zero hx
  have hb0 := z7_sqrt_ne hx0
  have hb2 := z7_sqrt_sq hx0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set u := c * z7_t x / (2 * π * Complex.sqrt x)
  set u2 := n74_f_u2 x c
  have hu2 : u2 = u + π * I / (2 * π * Complex.sqrt x) := by
    simp only [u2, u, n74_f_u2, z9_b]; ring
  -- the arguments
  have hY : z7_Y x u2 = -(I * z7_r x * cQc x c) := by
    rw [z7_Y, cQc]
    have e : -(2 * π * u2 * Complex.sqrt x) = 2 * π * I * c * x + -(π * I) := by
      simp only [u2, n74_f_u2, z9_b, z7_t]; field_simp; ring
    rw [e, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hYt : z7_Yt x u2 = crt x ^ 2 * cYt x c := by
    rw [z7_Yt, cYt, crt]
    have e : -(2 * π * u2 / Complex.sqrt x) = 2 * π * I * c + -(π * I / x) := by
      simp only [u2, n74_f_u2, z9_b, z7_t]; field_simp; rw [hb2]; ring
    have e2 : cexp (-(π * I / (2 * x))) ^ 2 = cexp (-(π * I / x)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
    rw [e, Complex.exp_add, e2]; ring
  have hr0 : z7_r x ≠ 0 := exp_ne_zero _
  have hr2 : z7_r x ^ 2 = cp0 x := by
    rw [z7_r, cp0, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hA : cωq (z7_r x) (I * z7_r x * cQc x c) = cA x c := by
    rw [cωq_eq hr0, hr2, cA]; congr 1; field_simp
  have hB : cωq (z7_r x) (-(I * z7_r x * cQc x c)) = cB x c := by
    rw [cωq_eq hr0, hr2, cB]; congr 1; field_simp
  have hbr : cE (z7_r x) (z7_Y x u2) * cE (crt x) (z7_Yt x u2) +
      cE (z7_r x) (z7_Y x u2) * cO (crt x) (z7_Yt x u2) +
      cO (z7_r x) (z7_Y x u2) * cE (crt x) (z7_Yt x u2) -
      cO (z7_r x) (z7_Y x u2) * cO (crt x) (z7_Yt x u2) = n74_d_N x c := by
    rw [n74_d_N, hY, hYt, ← hA, ← hB]
    simp only [cE, cO, neg_neg]
    ring
  -- the prefactor
  have hpre : -I * Complex.sqrt x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
      (z7_Pq x / z7_Pq (-1 / x)) =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) := by
    rw [z7_Pq_div hx]
    have key := z7_exponent (Complex.sqrt x) c hb0
    rw [hb2] at key
    simp only [u, z7_cb, z7_t] at key ⊢
    rw [z7_cancel _ _ _ _ _ hb0 (exp_ne_zero _), ← key, z7_neg_I_sqrt_I, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_sub]
  have hext : 2 * π * I * (π * I / (2 * π * Complex.sqrt x)) * z7_cb x =
      -(π * I / 2) - π ^ 2 / z7_t x := by
    have gen : ∀ b : ℂ, b ≠ 0 → 2 * π * I * (π * I / (2 * π * b)) * (I * (b + b⁻¹) / 2) =
        -(π * I / 2) - π ^ 2 / (-2 * π * I * b ^ 2) := by
      intro b hb
      field_simp
      ring_nf
      simp only [I_sq, I_pow_four, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
      ring_nf
    have := gen _ hb0
    rw [hb2] at this
    rw [z7_cb, z7_t]
    exact this
  have hsplit : cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u2 * z7_cb x) =
      cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
        cexp (-(π * I / 2) - π ^ 2 / z7_t x) := by
    rw [← hext, ← Complex.exp_add, hu2]; congr 1; ring
  rw [z7_R120, hbr, hsplit]
  have e : cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
      π ^ 2 / z7_t x) = cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) *
        cexp (-(π * I / 2) - π ^ 2 / z7_t x) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e, ← hpre]
  ring

/-- `F(w/(2πb)) = P(w)e^{−w²/(4t)}e^{cw}e^{iπw/t}` at `u = (ct + iπ)/(2πb)`. -/
lemma n74_f_F2_eq (hx : 0 < x.im) (c : ℝ) (w : ℂ) :
    z9_F x (n74_f_u2 x c) (w / (2 * π * z9_b x)) =
      n74_f_P x w * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * w) *
        cexp (π * I * w / (-2 * π * I * x)) := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [z9_F, n74_f_P, z9_gauss]
  simp only [mul_assoc (z9_Phi _ _), ← Complex.exp_add]
  congr 2
  have hbb : (2 * π * z9_b x) * (2 * π * z9_b x) = 4 * π ^ 2 * x := by
    linear_combination (4 * (π : ℂ) ^ 2) * hb2
  have hbb0 : (2 * π * z9_b x) ≠ 0 := n74_f_two_pi_b_ne hx
  rw [n74_f_u2, div_pow, sq (2 * π * z9_b x), hbb, z7_t]
  rw [show 2 * π * I * ((c * (-2 * π * I * x) + π * I) / (2 * π * z9_b x)) *
      (w / (2 * π * z9_b x)) = 2 * π * I * (c * (-2 * π * I * x) + π * I) * w /
        ((2 * π * z9_b x) * (2 * π * z9_b x)) by field_simp, hbb]
  field_simp
  ring_nf
  simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
  ring

/-- **Theorem 120 at `u = (ct + iπ)/(2πb)`** on the contour with apex `(iπ + 2)/(2πb)`. -/
theorem n74_f_IC2_N (hxi : 0 < x.im) (hxr : 0 < x.re) (c : ℝ)
    (hint : Integrable (n74_f_Fhat2 x (n74_f_u2 x c))) :
    (2 * π * z9_b x)⁻¹ * ∫ s, n74_f_Fhat2 x (n74_f_u2 x c) s =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
        π ^ 2 / z7_t x) * n74_d_N x c := by
  have hβ := n74_f_beta hxi hxr
  rw [← n74_f_IC_eq2 hxi _ hint, ← n74_f_R120_u2 hxi c]
  exact (z9_theorem120 hxi _).2 _ (π - arg (z9_b x)) (arg (z9_b x)) (by linarith)
    (by linarith) hβ.1 (by linarith) (n74_f_poles2 hxi hxr)

end MockTheta.N74
