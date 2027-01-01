module

public import MockTheta.N75B3Sec6
public import MockTheta.N69DC79
import Mathlib.Tactic

/-!
# The constant `d⁻₀ = e^{iπ/4}·3^{−1/12}` of Theorem 229 of v216

`d⁻₀ = ½(1 + i)Σ_k a′_k·conj(𝔠(ω², −iω^{2k}))` (`N44.n44_d6m`, `c⁽³⁾_0 = 1`). The saddle points
of the three constants are again `w_j = e^{−5πi/9}ω^j` (`w_{2k+2r}` for `ξ = ω²`), and with
`L_j = log(1 − w_j)`, `1 − w₀ = b·e^{2πi/9}`, `1 − w₁ = a·e^{−4πi/9}`, `1 − w₂ = c·e^{−iπ/9}`
(`a, b, c = 2 sin 10°, 2 sin 50°, 2 sin 70°`, `abc = 1`, `ab = b − 1`):
`𝔠(ω², −iω^{2k}) = (2/√3)^{1/2}e^{−iπ/9}·|·|·e^{iφ_k}` with moduli `aD, abD, D`, `D = (a²b)^{−1/3}`,
and `a + ab·e^{iπ/3} + e^{−iπ/3} = 3^{2/3}D⁻¹·e^{−iπ/9}` by two polynomial identities in
`sin 10°`, `cos 10°` (`n75_b3_dir`, `n75_b3_cube`). This is the value stated (and verified
numerically) in v216 §6 and v48 §4.
-/

@[expose] public section

open Complex Real Finset

noncomputable section

namespace MockTheta.N75

open MockTheta.V215 MockTheta.V216 MockTheta.V210 MockTheta.N44 MockTheta.N48 MockTheta.N69

/-! ### Trigonometric identities at `10°` -/

lemma n75_b3_trig :
    Real.sin (π / 18) ^ 2 + Real.cos (π / 18) ^ 2 = 1 ∧
    3 * Real.sin (π / 18) - 4 * Real.sin (π / 18) ^ 3 = 1 / 2 ∧
    √3 / 2 = 4 * Real.cos (π / 18) ^ 3 - 3 * Real.cos (π / 18) ∧
    Real.sin (π / 9) = 2 * Real.sin (π / 18) * Real.cos (π / 18) ∧
    Real.cos (π / 9) = 1 - 2 * Real.sin (π / 18) ^ 2 ∧
    2 * Real.sin (5 * π / 18) = 2 - 16 * Real.sin (π / 18) ^ 2 * Real.cos (π / 18) ^ 2 := by
  set s := Real.sin (π / 18)
  set c := Real.cos (π / 18)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h3 : 3 * s - 4 * s ^ 3 = 1 / 2 := by
    rw [← Real.sin_three_mul, show 3 * (π / 18) = π / 6 by ring, Real.sin_pi_div_six]
  have hr3 : √3 / 2 = 4 * c ^ 3 - 3 * c := by
    rw [← Real.cos_three_mul, show 3 * (π / 18) = π / 6 by ring, Real.cos_pi_div_six]
  have hs9 : Real.sin (π / 9) = 2 * s * c := by
    rw [show π / 9 = 2 * (π / 18) by ring, Real.sin_two_mul]
  have hc9 : Real.cos (π / 9) = 1 - 2 * s ^ 2 := by
    rw [show π / 9 = 2 * (π / 18) by ring, Real.cos_two_mul]; linarith
  refine ⟨hsc, h3, hr3, hs9, hc9, ?_⟩
  have h5 : Real.sin (5 * π / 18) = Real.cos (2 * (π / 9)) := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; ring
  rw [h5, Real.cos_two_mul, show Real.cos (π / 9) ^ 2 = 1 - Real.sin (π / 9) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (π / 9)], hs9]
  ring

/-- The direction: `(√3/2)(b − 2)·cos 20° + (a + b/2)·sin 20° = 0`. -/
lemma n75_b3_dir : √3 / 2 * (2 * Real.sin (5 * π / 18) - 2) * Real.cos (π / 9) +
    (2 * Real.sin (π / 18) + 2 * Real.sin (5 * π / 18) / 2) * Real.sin (π / 9) = 0 := by
  obtain ⟨hsc, h3, hr3, hs9, hc9, hb⟩ := n75_b3_trig
  rw [hr3, hs9, hc9, hb]
  set s := Real.sin (π / 18)
  set c := Real.cos (π / 18)
  linear_combination (128*c^3*s^4 - 64*c^3*s^2 - 128*c*s^6 + 96*c*s^4 - 16*c*s^3 - 16*c*s^2) *
    hsc + (-32*c*s^5 + 32*c*s^3 - 4*c*s) * h3

/-- The modulus: `(a + b/2)³ = 9a²b·cos³20°`. -/
lemma n75_b3_cube : (2 * Real.sin (π / 18) + 2 * Real.sin (5 * π / 18) / 2) ^ 3 =
    9 * (2 * Real.sin (π / 18)) ^ 2 * (2 * Real.sin (5 * π / 18)) * Real.cos (π / 9) ^ 3 := by
  obtain ⟨hsc, h3, hr3, hs9, hc9, hb⟩ := n75_b3_trig
  rw [hc9, hb]
  set s := Real.sin (π / 18)
  set c := Real.cos (π / 18)
  linear_combination (-512*c^4*s^6 + 512*c^2*s^8 - 512*c^2*s^6 + 384*c^2*s^5 + 192*c^2*s^4 -
    5120*s^10 + 7936*s^8 - 384*s^7 - 4160*s^6 + 384*s^5 + 672*s^4 - 96*s^3 - 24*s^2) * hsc +
    (-1280*s^9 + 2304*s^7 + 64*s^6 - 1440*s^5 - 48*s^4 + 336*s^3 + 24*s^2 - 24*s - 2) * h3

/-! ### The constants `𝔠(ω², −iω^{2k})` -/

lemma n75_b3_point2 (k r : ℕ) :
    -I * (om ^ 2) ^ k * cexp (I * ((n48_cu0 3 : ℝ) : ℂ)) * (om ^ 2) ^ r =
      n44_w (2 * k + 2 * r) := by
  rw [← pow_mul, ← pow_mul]; exact n69_d_point (2 * k) (2 * r)

lemma n75_b3_qc2 (k : ℕ) :
    n48_qc 3 (om ^ 2) (-I * (om ^ 2) ^ k * cexp (I * ((n48_cu0 3 : ℝ) : ℂ))) 0 =
      -n69_d_L (2 * k) / 2 - n69_d_L (2 * k + 2) / 6 + n69_d_L (2 * k + 4) / 6 := by
  simp only [n48_qc, n48_Lc, sum_range_succ, sum_range_zero, n75_b3_point2, n69_d_L, n48_gam]
  simp
  ring

lemma n75_b3_log_polar {r φ : ℝ} (hr : 0 < r) (h1 : -π < φ) (h2 : φ ≤ π) :
    Complex.log ((r : ℂ) * cexp (φ * I)) = Real.log r + φ * I := by
  rw [Complex.log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1)
    (by simpa using h2)]

lemma n75_b3_L_add_three (j : ℕ) : n69_d_L (j + 3) = n69_d_L j := by
  rw [n69_d_L, n69_d_w_add_three, n69_d_L]

lemma n75_b3_K0 (E φ : ℝ) :
    ((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) * cexp (I * ((n48_cu0 3 : ℝ) : ℂ) / 2) *
      ((E : ℂ) * cexp ((φ : ℂ) * I)) =
      ((√(2 / √3) * E : ℝ) : ℂ) * cexp (((-(π / 12) - π / 36 + φ : ℝ) : ℂ) * I) := by
  have e : cexp (-(π * I / 12)) * cexp (I * ((n48_cu0 3 : ℝ) : ℂ) / 2) * cexp ((φ : ℂ) * I) =
      cexp (((-(π / 12) - π / 36 + φ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [n48_cu0]; push_cast; ring
  rw [← e]; push_cast; ring

lemma n75_b3_conj_polar (R ψ : ℝ) :
    starRingEnd ℂ ((R : ℂ) * cexp ((ψ : ℂ) * I)) = (R : ℂ) * cexp (((-ψ : ℝ) : ℂ) * I) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; push_cast; ring_nf

lemma n75_b3_exp_polar (x φ : ℝ) :
    cexp ((x : ℂ) + (φ : ℂ) * I) = ((Real.exp x : ℝ) : ℂ) * cexp ((φ : ℂ) * I) := by
  rw [Complex.exp_add, Complex.ofReal_exp]

/-- **`d⁻₀ = e^{iπ/4}·3^{−1/12}`** (v216 §6, v48 §4; there verified numerically). -/
theorem n75_b3_d6_val :
    n75_b3_d6 = cexp (π / 4 * I) * (((3 : ℝ) ^ (-(1 / 12 : ℝ)) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  obtain ⟨hab, hbc⟩ := n44_abc
  set a := 2 * Real.sin (π / 18) with had
  set b := 2 * Real.sin (5 * π / 18) with hbd
  set c := 2 * Real.sin (7 * π / 18) with hcd
  have ha : 0 < a := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := π / 18) (by positivity) (by linarith); positivity
  have hb : 0 < b := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 5 * π / 18) (by positivity) (by linarith)
    positivity
  have hc : 0 < c := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 7 * π / 18) (by positivity) (by linarith)
    positivity
  have habc : a * b * c = 1 := by nlinarith
  -- `1 − w_j` in polar form and the logarithms
  have hw0 : 1 - n44_w 0 = (b : ℂ) * cexp ((2 * π / 9 : ℝ) * I) := by
    rw [n44_w0, n44_one_sub_exp, show 13 * π / 9 / 2 = π - 5 * π / 18 by ring, Real.sin_pi_sub]
    congr 2; push_cast; ring
  have hw1 : 1 - n44_w 1 = (a : ℂ) * cexp ((-(4 * π / 9) : ℝ) * I) := by
    rw [n44_w1, n44_one_sub_exp, show π / 9 / 2 = π / 18 by ring]
    congr 2; push_cast; ring
  have hw2 : 1 - n44_w 2 = (c : ℂ) * cexp ((-(π / 9) : ℝ) * I) := by
    rw [n44_w2, n44_one_sub_exp, show 7 * π / 9 / 2 = 7 * π / 18 by ring]
    congr 2; push_cast; ring
  have hL0 : n69_d_L 0 = Real.log b + ((2 * π / 9 : ℝ) : ℂ) * I := by
    rw [n69_d_L, hw0, n75_b3_log_polar hb (by linarith) (by linarith)]
  have hL1 : n69_d_L 1 = Real.log a + ((-(4 * π / 9) : ℝ) : ℂ) * I := by
    rw [n69_d_L, hw1, n75_b3_log_polar ha (by linarith) (by linarith)]
  have hL2 : n69_d_L 2 = Real.log c + ((-(π / 9) : ℝ) : ℂ) * I := by
    rw [n69_d_L, hw2, n75_b3_log_polar hc (by linarith) (by linarith)]
  have hL4 : n69_d_L 4 = n69_d_L 1 := n75_b3_L_add_three 1
  have hL6 : n69_d_L 6 = n69_d_L 0 := (n75_b3_L_add_three 3).trans (n75_b3_L_add_three 0)
  have hL8 : n69_d_L 8 = n69_d_L 2 := (n75_b3_L_add_three 5).trans (n75_b3_L_add_three 2)
  have hlc : Real.log c = -Real.log a - Real.log b := by
    have := congrArg Real.log habc
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hb.ne', Real.log_one] at this
    linarith
  set la := Real.log a
  set lb := Real.log b
  set D := Real.exp (-(2 / 3) * la - 1 / 3 * lb) with hD
  have hD0 : 0 < D := Real.exp_pos _
  -- the three constants
  have hK : ∀ k : ℕ, n48_cK 3 (om ^ 2) (-I * (om ^ 2) ^ k) =
      ((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) * cexp (I * ((n48_cu0 3 : ℝ) : ℂ) / 2) *
        cexp (-n69_d_L (2 * k) / 2 - n69_d_L (2 * k + 2) / 6 + n69_d_L (2 * k + 4) / 6) := by
    intro k; rw [n48_cK_eq, n75_b3_qc2]
  have hc0 : n48_ccm263 0 = ((√(2 / √3) * (a * D) : ℝ) : ℂ) *
      cexp (((-(π / 12) - π / 36 + -(π / 6) : ℝ) : ℂ) * I) := by
    rw [n48_ccm263, show ((0 : Fin 3) : ℕ) = 0 from rfl, hK 0]
    norm_num only [mul_zero, zero_add]
    rw [hL0, hL2, hL4, hL1, ← n75_b3_K0]
    congr 1
    have e : Real.exp (la + (-(2 / 3) * la - 1 / 3 * lb)) = a * D := by
      rw [Real.exp_add, Real.exp_log ha]
    rw [← e, ← n75_b3_exp_polar]; congr 1; rw [hlc]; push_cast; ring
  have hc1 : n48_ccm263 1 = ((√(2 / √3) * (a * b * D) : ℝ) : ℂ) *
      cexp (((-(π / 12) - π / 36 + π / 6 : ℝ) : ℂ) * I) := by
    rw [n48_ccm263, show ((1 : Fin 3) : ℕ) = 1 from rfl, hK 1]
    norm_num only [mul_one]
    rw [hL2, hL4, hL6, hL1, hL0, ← n75_b3_K0]
    congr 1
    have e : Real.exp (la + lb + (-(2 / 3) * la - 1 / 3 * lb)) = a * b * D := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log ha, Real.exp_log hb]
    rw [← e, ← n75_b3_exp_polar]; congr 1; rw [hlc]; push_cast; ring
  have hc2 : n48_ccm263 2 = ((√(2 / √3) * D : ℝ) : ℂ) *
      cexp (((-(π / 12) - π / 36 + π / 6 : ℝ) : ℂ) * I) := by
    rw [n48_ccm263, show ((2 : Fin 3) : ℕ) = 2 from rfl, hK 2]
    norm_num only
    rw [hL4, hL6, hL8, hL1, hL0, hL2, ← n75_b3_K0]
    congr 1
    rw [hD, ← n75_b3_exp_polar]; congr 1; rw [hlc]; push_cast; ring
  -- the coefficients `a′_k`
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : (0 : ℝ) < √3 := by positivity
  have hom : om = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := om_eq
  have ha0 : (2 + om ^ 2) / 3 = ((1 / √3 : ℝ) : ℂ) * cexp ((-(π / 6) : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six, hom]
    apply Complex.ext <;> simp [sq] <;> field_simp <;> nlinarith
  have ha1 : (1 + 2 * om) / 3 = ((1 / √3 : ℝ) : ℂ) * cexp ((π / 2 : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hom]
    apply Complex.ext <;> simp <;> field_simp
    nlinarith
  -- `a + ab·e^{iπ/3} + e^{−iπ/3} = ρ·e^{−iπ/9}`
  have hcos : 0 < Real.cos (π / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set ρ := (a + b / 2) / Real.cos (π / 9) with hρ
  have hρc : ρ * Real.cos (π / 9) = a + b / 2 := by rw [hρ]; field_simp
  have hρs : ρ * Real.sin (π / 9) = -(√3 / 2 * (b - 2)) := by
    have hd := n75_b3_dir
    rw [← had, ← hbd] at hd
    rw [hρ, div_mul_eq_mul_div, div_eq_iff hcos.ne']
    linarith
  have hM : (a : ℂ) + (a : ℂ) * (b : ℂ) * cexp ((π / 3 : ℝ) * I) + cexp ((-(π / 3) : ℝ) * I) =
      (ρ : ℂ) * cexp ((-(π / 9) : ℝ) * I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, ofReal_re, ofReal_im, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      simp
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, ofReal_re, ofReal_im, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      simp
      nlinarith
  -- `Dρ = 3^{2/3}`
  have hDρ : D * ρ = (3 : ℝ) ^ (2 / 3 : ℝ) := by
    have hρ3 : ρ ^ 3 = 9 * a ^ 2 * b := by
      have hcu := n75_b3_cube
      rw [← had, ← hbd] at hcu
      rw [hρ, div_pow, hcu]; field_simp
    have hD3 : D ^ 3 * (a ^ 2 * b) = 1 := by
      have e1 : D ^ 3 = Real.exp (-(2 * la) - lb) := by
        rw [hD, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : a ^ 2 * b = Real.exp (2 * la + lb) := by
        rw [Real.exp_add, show 2 * la = ((2 : ℕ) : ℝ) * la by norm_num, Real.exp_nat_mul,
          Real.exp_log ha, Real.exp_log hb]
      rw [e1, e2, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h9 : ((3 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [h9, mul_pow, hρ3]
    linear_combination 9 * hD3
  have hreal : 1 / √3 * √(2 / √3) * (D * ρ) = √2 * (3 : ℝ) ^ (-(1 / 12 : ℝ)) := by
    have h1 : (3 : ℝ) ^ (2 / 3 : ℝ) =
        (3 : ℝ) ^ (-(1 / 12 : ℝ)) * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have h2 : √3 = (3 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 3
    have h3' : √(√3) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : √(2 / √3) = √2 / √(√3) := Real.sqrt_div' 2 (Real.sqrt_nonneg 3)
    rw [hDρ, h4, h3', h1, h2]
    have : (0 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have : (0 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
    field_simp
  -- the sum
  rw [n75_b3_d6, n44_d6m, Fin.sum_univ_three]
  simp only [n48_bm263, n48_cb_zero, mul_one, a6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hc0, hc1, hc2, n75_b3_conj_polar, n75_b3_conj_polar, n75_b3_conj_polar, ha0, ha1]
  have e1 : cexp ((-(π / 6) : ℝ) * I) * cexp (((-(-(π / 12) - π / 36 + -(π / 6)) : ℝ) : ℂ) * I) =
      cexp ((π / 9 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp ((π / 2 : ℝ) * I) * cexp (((-(-(π / 12) - π / 36 + π / 6)) : ℝ) * I) =
      cexp ((π / 9 : ℝ) * I) * cexp ((π / 3 : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : cexp ((-(π / 6) : ℝ) * I) * cexp (((-(-(π / 12) - π / 36 + π / 6)) : ℝ) * I) =
      cexp ((π / 9 : ℝ) * I) * cexp ((-(π / 3) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e4 : cexp ((π / 9 : ℝ) * I) * cexp ((-(π / 9) : ℝ) * I) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  have hfin : (1 + I) / 2 * (((1 / √3 * √(2 / √3) * (D * ρ) : ℝ)) : ℂ) =
      cexp (π / 4 * I) * (((3 : ℝ) ^ (-(1 / 12 : ℝ)) : ℝ) : ℂ) := by
    rw [hreal, show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  push_cast at e1 e2 e3 e4 hM hfin ⊢
  linear_combination (1 + I) / 2 * ((1 / (√3 : ℂ)) * ((√(2 / √3) : ℝ) : ℂ) * (D : ℂ)) *
    ((a : ℂ) * e1 + (a : ℂ) * (b : ℂ) * e2 + e3 + cexp (π / 9 * I) * hM + (ρ : ℂ) * e4) + hfin

end MockTheta.N75
