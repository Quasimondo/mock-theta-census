module

public import MockTheta.N77AG1B0
public import MockTheta.N77AG1T243
import Mathlib.Tactic

/-!
# v232 Corollary 97 (a): the leading form of `F₄(n)`

With `w = √(Vn)/2`, `K₄ = V^{1/4}/(2^{3/4}√π)`, `a_± = (3(2 ± √3))^{−1/4}`:

  `F₄(n) = K₄n^{−3/4}e^w[a₊cos(w + 5π/8 − πn/2) + a₋cos(w + π/8 + πn/2)] + O(n^{−5/4}e^w)`

(`n77_ag1_C97a`), from `𝔅₀(iV/8, n) = ae^{iπ/8}e^{(1+i)w} + O(n^{−5/4}e^w)` (`n77_ag1_B0_lead`),
`𝔅₀(−iV/8, n)` its conjugate, `d⁺₀ = ia₊`, `d⁻₀ = a₋` (Corollary 77 of v215) and `2a = K₄n^{−3/4}`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7

/-- `K₄ = V^{1/4}/(2^{3/4}√π)`. -/
def n77_ag1_K4 : ℝ := Vcl ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) * √π)

/-- The bracket `a₊cos(w + 5π/8 − πn/2) + a₋cos(w + π/8 + πn/2)`. -/
def n77_ag1_br (n : ℕ) : ℝ :=
  N44.n44_ap * Real.cos (N44.n44_wn n + 5 * π / 8 - π * n / 2) +
    N44.n44_am * Real.cos (N44.n44_wn n + π / 8 + π * n / 2)

lemma n77_ag1_rpow_sq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring

/-- `2a = K₄n^{−3/4}`. -/
lemma n77_ag1_two_a {n : ℕ} (hn : 1 ≤ n) :
    2 * n77_ag1_a n = n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := N71.n71_f_Vpos
  have hπ := Real.pi_pos
  have hl : 0 ≤ 2 * n77_ag1_a n := by unfold n77_ag1_a; positivity
  have hr : 0 ≤ n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by unfold n77_ag1_K4; positivity
  refine (pow_left_inj₀ hl hr two_ne_zero).1 ?_
  rw [mul_pow, n77_ag1_a, Real.sq_sqrt (by unfold n77_ag1_rho; positivity), n77_ag1_rho,
    n77_ag1_K4, mul_pow, div_pow, mul_pow, n77_ag1_rpow_sq hV.le, n77_ag1_rpow_sq (by norm_num),
    n77_ag1_rpow_sq h0.le, Real.sq_sqrt hπ.le]
  have e1 : Vcl ^ (2 * (1 / 4 : ℝ)) = √Vcl := by rw [Real.sqrt_eq_rpow]; norm_num
  have e2 : (2 : ℝ) ^ (2 * (3 / 4 : ℝ)) = 2 * √2 := by
    rw [show 2 * (3 / 4 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have e3 : (n : ℝ) ^ (2 * (-(3 / 4) : ℝ)) = 1 / (n * √n) := by
    rw [show 2 * (-(3 / 4) : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg h0.le,
      Real.rpow_add h0, Real.rpow_one, Real.sqrt_eq_rpow]; exact (one_div _).symm
  rw [e1, e2, e3, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 8 * n),
    Real.sqrt_mul (by norm_num), show √8 = 2 * √2 by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]]
  have : 0 < √n := Real.sqrt_pos.2 h0
  have : 0 < √2 := by positivity
  field_simp <;> norm_num

/-- `(−i)ⁿe^{iφ} = e^{i(φ − πn/2)}`. -/
lemma n77_ag1_negI_pow (n : ℕ) (φ : ℝ) :
    (-I) ^ n * cexp ((φ : ℂ) * I) = cexp (((φ - π * n / 2 : ℝ) : ℂ) * I) := by
  have h : -I = cexp (((-(π / 2) : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [h, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The leading term in closed form. -/
lemma n77_ag1_F4_lead (n : ℕ) (a w : ℝ) :
    2 * ((-I) ^ n * (I * (N44.n44_ap : ℂ) * ((a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
        cexp ((w : ℂ) * (1 + I))) + (N44.n44_am : ℂ) * starRingEnd ℂ ((a : ℂ) *
          cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))))).re =
      2 * a * Real.exp w * (N44.n44_ap * Real.cos (w + 5 * π / 8 - π * n / 2) +
        N44.n44_am * Real.cos (w + π / 8 + π * n / 2)) := by
  have e1 : I * ((a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))) =
      ((a * Real.exp w : ℝ) : ℂ) * cexp (((w + 5 * π / 8 : ℝ) : ℂ) * I) := by
    have hI : I = cexp (((π / 2 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    rw [show (((w + 5 * π / 8 : ℝ)) : ℂ) * I = ((π / 2 : ℝ) : ℂ) * I + ((π / 8 : ℝ) : ℂ) * I +
        (w : ℂ) * I by push_cast; ring, Complex.exp_add, Complex.exp_add, ← hI,
      show (w : ℂ) * (1 + I) = (w : ℂ) + (w : ℂ) * I by ring, Complex.exp_add]
    push_cast; ring
  have e2 : starRingEnd ℂ ((a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I))) =
      ((a * Real.exp w : ℝ) : ℂ) * cexp (((-(w + π / 8)) : ℝ) * I) := by
    rw [map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj, Complex.conj_ofReal]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_one]
    rw [show (w : ℂ) * (1 + -I) = (w : ℂ) + (-(w : ℂ)) * I by ring, Complex.exp_add,
      ofReal_mul, ofReal_exp]
    rw [show (a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * -I) * (cexp (w : ℂ) * cexp (-(w : ℂ) * I)) =
        (a : ℂ) * cexp (w : ℂ) * (cexp (((π / 8 : ℝ) : ℂ) * -I) * cexp (-(w : ℂ) * I)) by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [mul_assoc (I : ℂ), mul_left_comm (I : ℂ), e1, e2]
  rw [show (-I) ^ n * ((N44.n44_ap : ℂ) * (((a * Real.exp w : ℝ) : ℂ) *
      cexp (((w + 5 * π / 8 : ℝ) : ℂ) * I)) + (N44.n44_am : ℂ) * (((a * Real.exp w : ℝ) : ℂ) *
      cexp (((-(w + π / 8)) : ℝ) * I))) =
      ((N44.n44_ap * (a * Real.exp w) : ℝ) : ℂ) * ((-I) ^ n * cexp (((w + 5 * π / 8 : ℝ) : ℂ) * I))
        + ((N44.n44_am * (a * Real.exp w) : ℝ) : ℂ) *
          ((-I) ^ n * cexp (((-(w + π / 8)) : ℝ) * I)) by push_cast; ring,
    n77_ag1_negI_pow, n77_ag1_negI_pow]
  simp only [add_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [show -(w + π / 8) - π * n / 2 = -(w + π / 8 + π * n / 2) by ring, Real.cos_neg,
    show w + 5 * π / 8 - π * n / 2 = w + 5 * π / 8 - π * n / 2 from rfl]
  ring

/-- **v232 Corollary 97 (a)**: `F₄(n) = K₄n^{−3/4}e^w[a₊cos(w + 5π/8 − πn/2) +
a₋cos(w + π/8 + πn/2)] + O(n^{−5/4}e^w)`, `w = √(Vn)/2`, `K₄ = V^{1/4}/(2^{3/4}√π)`.

Scope: `F₄` is `n77_ag1_F4` of Theorem 243 (`B₀` the power series `Z7.z7_bess`), `w` is
`N44.n44_wn n`, `a_± = (3(2 ± √3))^{−1/4}`; the asymptotic of `I₁` is
`QSeries.Analytic.besselInt_asymp` (Laplace's method on the Bessel integral).
[formalises: v232 Corollary 97 (a)] -/
theorem n77_ag1_C97a : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |n77_ag1_F4 n - n77_ag1_K4 * (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (N44.n44_wn n) * n77_ag1_br n|
      ≤ K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  obtain ⟨K, N, hK⟩ := n77_ag1_B0_lead
  have hdp : N48.n48_dp227 0 = I * (N44.n44_ap : ℂ) := N48.n48_C77.2.1
  have hdm : N48.n48_dm227 0 = (N44.n44_am : ℂ) := N48.n48_C77.2.2
  refine ⟨2 * (N44.n44_ap + N44.n44_am) * K, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have h := hK n (le_of_max_le_left hn)
  set L := (n77_ag1_a n : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((N44.n44_wn n : ℂ) * (1 + I))
  set B := z7_bess (I * ((Vcl / 8 : ℝ) : ℂ)) n 0
  have hB' : z7_bess (-(I * ((Vcl / 8 : ℝ) : ℂ))) n 0 = starRingEnd ℂ B := by
    rw [← n77_ag1_bess_conj]; congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hap : 0 ≤ N44.n44_ap := by unfold N44.n44_ap; positivity
  have ham : 0 ≤ N44.n44_am := by
    unfold N44.n44_am
    exact Real.rpow_nonneg (by
      have : √3 < 2 := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith) _
  have hlead := n77_ag1_F4_lead n (n77_ag1_a n) (N44.n44_wn n)
  rw [n77_ag1_two_a hn1] at hlead
  rw [n77_ag1_br, ← hlead, n77_ag1_F4, hdp, hdm, hB']
  rw [← mul_sub, ← Complex.sub_re, abs_mul, abs_two]
  have hdiff : (-I) ^ n * (I * (N44.n44_ap : ℂ) * B + (N44.n44_am : ℂ) * starRingEnd ℂ B) -
      (-I) ^ n * (I * (N44.n44_ap : ℂ) * L + (N44.n44_am : ℂ) * starRingEnd ℂ L) =
      (-I) ^ n * (I * (N44.n44_ap : ℂ) * (B - L) +
        (N44.n44_am : ℂ) * starRingEnd ℂ (B - L)) := by
    simp only [map_sub]; ring
  rw [hdiff]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two).trans ?_
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have hb : ‖I * (N44.n44_ap : ℂ) * (B - L) + (N44.n44_am : ℂ) * starRingEnd ℂ (B - L)‖ ≤
      (N44.n44_ap + N44.n44_am) * ‖B - L‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_conj,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hap, Real.norm_of_nonneg ham]
    ring
  calc 2 * ‖I * (N44.n44_ap : ℂ) * (B - L) + (N44.n44_am : ℂ) * starRingEnd ℂ (B - L)‖
      ≤ 2 * ((N44.n44_ap + N44.n44_am) * ‖B - L‖) := by gcongr
    _ ≤ 2 * ((N44.n44_ap + N44.n44_am) * (K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) *
          Real.exp (N44.n44_wn n)))) := by gcongr
    _ = _ := by ring

end MockTheta.N77
