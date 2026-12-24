module

public import MockTheta.N71F2Hankel
import Mathlib.Tactic

/-!
# The sector at `q = i` (v218, proof of Theorem 231): the main term is `F₄(n)`

`𝔅^{½}_0(iV/8, n) = cosh((1 + i)w)/√(πn)` with `w = √(Vn)/2` (`n71_f2_B_plus`, from Lemma P199 (c)
and `(ix)^{1/2} = (1 + i)√(x/2)`), and `𝔅^{½}_0(−iV/8, n)` is its complex conjugate. With
`d⁺₀ = ia₊`, `d⁻₀ = a₋` the term `M = (−i)ⁿ·½(1 − i)√π·[d⁺₀𝔅^{½}_0(iV/8, n) + d⁻₀𝔅^{½}_0(−iV/8, n)]`
of the sector at `q = i` satisfies `M + M̄ = F₄(n) + ρ`, `|ρ| ≤ (a₊ + a₋)e^{−w}/√n`
(`n71_f2_main`).
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V210 MockTheta.N60

/-- `(ix)^{1/2} = (√x/√2)(1 + i)` for `x > 0`. -/
lemma n71_f2_cpow_I {x : ℝ} (hx : 0 < x) :
    (I * (x : ℂ)) ^ (1 / 2 : ℂ) = ((√x / √2 : ℝ) : ℂ) * (1 + I) := by
  have h1 : I * (x : ℂ) = cexp ((Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]; ring
  have hlog : Complex.log (cexp ((Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I)) =
      (Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
    apply Complex.log_exp <;> simp <;> linarith [Real.pi_pos]
  have hs : Real.exp (Real.log x / 2) = √x := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
    rw [show Real.log x / 2 + Real.log x / 2 = Real.log x by ring, Real.exp_log hx]
  rw [h1, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hlog,
    show ((Real.log x : ℂ) + ((π / 2 : ℝ) : ℂ) * I) * (1 / 2) =
      ((Real.log x / 2 : ℝ) : ℂ) + ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, hs, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> field_simp <;> nlinarith [h22]

/-- `𝔅^{½}_0(iV/8, n) = cosh((1 + i)w)/√(πn)`, `w = √(Vn)/2`. -/
lemma n71_f2_B_plus {n : ℝ} (hn : 0 < n) :
    n60d_B (I * ((Vcl / 8 : ℝ) : ℂ)) n 0 =
      Complex.cosh ((1 + I) * ((√(Vcl * n) / 2 : ℝ) : ℂ)) / ((√(π * n) : ℝ) : ℂ) := by
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos Vcl_ge
  rw [n60d_p199_c0 _ hn]
  congr 2
  rw [show I * ((Vcl / 8 : ℝ) : ℂ) * (n : ℂ) = I * ((Vcl / 8 * n : ℝ) : ℂ) by push_cast; ring,
    n71_f2_cpow_I (by positivity)]
  have h8 : √(Vcl / 8 * n) = √(Vcl * n) / √8 := by
    rw [show Vcl / 8 * n = Vcl * n / 8 by ring, Real.sqrt_div' _ (by norm_num)]
  have h16 : √8 * √2 = 4 := by
    rw [← Real.sqrt_mul (by norm_num), show (8 : ℝ) * 2 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  have : (0 : ℝ) < √8 := by positivity
  have : (0 : ℝ) < √2 := by positivity
  rw [show √(Vcl * n) / √8 / √2 = √(Vcl * n) / (√8 * √2) by field_simp, h16]
  push_cast; ring

/-- `(−i)ⁿ = e^{−iπn/2}`. -/
lemma n71_f2_negI_pow (n : ℕ) : (-I) ^ n = cexp (((-(π * n / 2)) : ℝ) * I) := by
  have h : cexp (((-(π / 2)) : ℝ) * I) = -I := by
    push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  rw [← h, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n71_f2_one_sub_I : (1 - I : ℂ) = (√2 : ℝ) * cexp (((-(π / 4)) : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith [h22]

/-- The main term: with `B = cosh((1 + i)w)/√(πn)` and `c_± = √π·½(1 − i)·d^±₀`
(`d⁺₀ = ia₊`, `d⁻₀ = a₋`), `M = (−i)ⁿ(c₊B + c₋B̄)` satisfies
`|M + M̄ − F₄(n)| ≤ (a₊ + a₋)e^{−w}/√n`. -/
lemma n71_f2_main {n : ℕ} (hn : 1 ≤ n) :
    ‖(-I) ^ n * (((√π : ℝ) : ℂ) * ((1 - I) / 2) * (I * (N44.n44_ap : ℂ)) *
          (Complex.cosh ((1 + I) * (N44.n44_wn n : ℂ)) / ((√(π * n) : ℝ) : ℂ)) +
        ((√π : ℝ) : ℂ) * ((1 - I) / 2) * (N44.n44_am : ℂ) *
          starRingEnd ℂ (Complex.cosh ((1 + I) * (N44.n44_wn n : ℂ)) /
            ((√(π * n) : ℝ) : ℂ))) +
      starRingEnd ℂ ((-I) ^ n * (((√π : ℝ) : ℂ) * ((1 - I) / 2) * (I * (N44.n44_ap : ℂ)) *
          (Complex.cosh ((1 + I) * (N44.n44_wn n : ℂ)) / ((√(π * n) : ℝ) : ℂ)) +
        ((√π : ℝ) : ℂ) * ((1 - I) / 2) * (N44.n44_am : ℂ) *
          starRingEnd ℂ (Complex.cosh ((1 + I) * (N44.n44_wn n : ℂ)) /
            ((√(π * n) : ℝ) : ℂ)))) - (N44.n44_F4 n : ℂ)‖ ≤
      (N44.n44_ap + N44.n44_am) * Real.exp (-N44.n44_wn n) / √(n : ℝ) := by
  set w := N44.n44_wn n
  set a := N44.n44_ap
  set b := N44.n44_am
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have ha : 0 ≤ a := by simp only [a, N44.n44_ap]; positivity
  have hb : 0 ≤ b := by
    simp only [b, N44.n44_am]
    have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact Real.rpow_nonneg (by linarith) _
  set X : ℂ := (-I) ^ n * (1 - I) * (I * a * cexp (w * I) + b * cexp (-(w * I)))
  set Y : ℂ := (-I) ^ n * (1 - I) * (I * a * cexp (-(w * I)) + b * cexp (w * I))
  set M := (-I) ^ n * (((√π : ℝ) : ℂ) * ((1 - I) / 2) * (I * (a : ℂ)) *
          (Complex.cosh ((1 + I) * (w : ℂ)) / ((√(π * n) : ℝ) : ℂ)) +
        ((√π : ℝ) : ℂ) * ((1 - I) / 2) * (b : ℂ) *
          starRingEnd ℂ (Complex.cosh ((1 + I) * (w : ℂ)) / ((√(π * n) : ℝ) : ℂ)))
  have hc : starRingEnd ℂ (Complex.cosh ((1 + I) * (w : ℂ))) =
      Complex.cosh ((1 - I) * (w : ℂ)) := by
    rw [← Complex.cosh_conj]; congr 1; simp [Complex.conj_ofReal, sub_eq_add_neg]
  have hM : 2 * M = (Real.exp w * X + Real.exp (-w) * Y) / (2 * √(n : ℝ)) := by
    simp only [M, X, Y]
    rw [map_div₀, hc, Complex.conj_ofReal, Real.sqrt_mul Real.pi_pos.le]
    simp only [Complex.cosh]
    have e1 : cexp ((1 + I) * w) = Real.exp w * cexp (w * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
    have e2 : cexp (-((1 + I) * w)) = Real.exp (-w) * cexp (-(w * I)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
    have e3 : cexp ((1 - I) * w) = Real.exp w * cexp (-(w * I)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
    have e4 : cexp (-((1 - I) * w)) = Real.exp (-w) * cexp (w * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
    rw [e1, e2, e3, e4]
    have : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsπ.ne'
    have : ((√(n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsn.ne'
    push_cast
    field_simp
    ring
  have hX : X.re = √2 * (a * Real.cos (w + π / 4 - π * n / 2) +
      b * Real.cos (w + π / 4 + π * n / 2)) := by
    have e : X = (√2 * a : ℝ) * cexp (((w + π / 4 - π * n / 2) : ℝ) * I) +
        (√2 * b : ℝ) * cexp (((-(w + π / 4 + π * n / 2)) : ℝ) * I) := by
      simp only [X]
      rw [n71_f2_negI_pow, n71_f2_one_sub_I,
        show (((w + π / 4 - π * n / 2) : ℝ) : ℂ) * I = (((-(π * n / 2)) : ℝ) : ℂ) * I +
          (((-(π / 4)) : ℝ) : ℂ) * I + (π / 2 : ℂ) * I + w * I by push_cast; ring,
        show (((-(w + π / 4 + π * n / 2)) : ℝ) : ℂ) * I = (((-(π * n / 2)) : ℝ) : ℂ) * I +
          (((-(π / 4)) : ℝ) : ℂ) * I + -(w * I) by push_cast; ring]
      simp only [Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      push_cast; ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have hre : (2 * M).re = (Real.exp w * X.re + Real.exp (-w) * Y.re) / (2 * √(n : ℝ)) := by
    rw [hM, show ((Real.exp w : ℂ) * X + (Real.exp (-w) : ℂ) * Y) / (2 * ((√(n : ℝ) : ℝ) : ℂ)) =
      ((1 / (2 * √(n : ℝ)) : ℝ) : ℂ) * ((Real.exp w : ℂ) * X + (Real.exp (-w) : ℂ) * Y) by
        push_cast; ring, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    ring
  have h2re : (2 * M).re = 2 * M.re := by simp
  have hF : N44.n44_F4 n = Real.exp w * X.re / (2 * √(n : ℝ)) := by
    rw [hX]
    show Real.exp w / √(2 * n) * (a * Real.cos (w + π / 4 - π * n / 2) +
      b * Real.cos (w + π / 4 + π * n / 2)) = _
    rw [Real.sqrt_mul (by norm_num)]
    have : (0 : ℝ) < √2 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have hdiff : M + starRingEnd ℂ M - (N44.n44_F4 n : ℂ) =
      ((Real.exp (-w) * Y.re / (2 * √(n : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.add_conj, hF]
    have : 2 * M.re = (Real.exp w * X.re + Real.exp (-w) * Y.re) / (2 * √(n : ℝ)) := by
      rw [← h2re, hre]
    rw [this]; push_cast; ring
  have hY : ‖Y‖ ≤ 2 * (a + b) := by
    simp only [Y]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul]
    have h1 : ‖(1 - I : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    have h2 : ‖I * (a : ℂ) * cexp (-(w * I)) + (b : ℂ) * cexp (w * I)‖ ≤ a + b := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Complex.norm_exp, Complex.norm_exp]
      simp
    exact mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * √(n : ℝ)), div_le_div_iff₀ (by positivity) hsn]
  have hYre : |Y.re| ≤ 2 * (a + b) := (Complex.abs_re_le_norm Y).trans hY
  have he := Real.exp_pos (-w)
  nlinarith [mul_le_mul_of_nonneg_left hYre (mul_nonneg he.le hsn.le)]

end MockTheta.N71
