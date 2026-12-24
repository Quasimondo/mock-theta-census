module

public import MockTheta.N44C80
import Mathlib.Tactic

/-!
# v215 Corollary 77: `𝒪(i·e^{−t})` on the radius

Given Lemma P259 (a) of v215 (the hypothesis `n44_Hyp259a`, the expansions of `G_{±z}(τ)` for
`0 ≤ σ ≤ λ`), at `σ = 0` both functions in `𝒪(i·e^{−t}) = (z/2)(G_z(t) − G_{−z}(t)) +
½·conj(G_{−z}(t) + G_z(t))` (Lemma P256 (b), (d)) have their expansions, so
`𝒪(i·e^{−t}) = e^{iV/(8t)}Σ_{j<J} d⁺_j t^j + e^{−iV/(8t)}Σ_{j<J} d⁻_j t^j + O(t^J)` with
`d⁺_j = (z/2)(𝔠₊b⁺_j − 𝔠₋b⁻_j)`, `d⁻_j = ½·conj(𝔠₊b⁺_j + 𝔠₋b⁻_j)`; and the closed forms
`d⁺₀ = i(3(2 + √3))^{−1/4}`, `d⁻₀ = (3(2 − √3))^{−1/4}` (for `b^±_0 = 1`), from
`1 − e^{iπ/6} = 2s·e^{−5πi/12}`, `1 + e^{iπ/6} = 2c·e^{iπ/12}`, `s = sin(π/12)`, `c = cos(π/12)`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189 MockTheta.V215 MockTheta.V210

/-! ### The constants -/

/-- `(r·e^{iθ})^a = r^a·e^{iθa}` for `r > 0`, `−π < θ ≤ π`. -/
lemma n44_cpow_polar {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) (a : ℂ) :
    ((r : ℂ) * cexp (θ * I)) ^ a = (r : ℂ) ^ a * cexp (θ * I * a) := by
  have hne : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hne),
    cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), log_ofReal_mul hr hne,
    Complex.log_exp (by simpa using h1) (by simpa using h2), ← Complex.exp_add,
    ← Complex.ofReal_log hr.le]
  congr 1; ring

/-- `(x : ℂ)^{−1/2} = 1/√x` for `x > 0`. -/
lemma n44_cpow_neg_half {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ (-(1 / 2) : ℂ) = ((√x)⁻¹ : ℝ) := by
  rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx.le,
    Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

lemma n44_cpow_half {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx.le,
    ← Real.sqrt_eq_rpow]

/-- `w₊ = e^{iπ/6}`. -/
def n44_w6 : ℂ := cexp (π * I / 6)

/-- `𝔠(w) = (2/√3)^{1/2}·e^{−iπ/8}·(1 − w)^{−1/2}`; `𝔠_± = 𝔠(±e^{iπ/6})`. -/
def n44_cc (w : ℂ) : ℂ :=
  (((2 / √3 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * cexp (-(π * I / 8)) * (1 - w) ^ (-(1 / 2) : ℂ)

/-- The trigonometric facts on `s = sin(π/12)`, `c = cos(π/12)`. -/
lemma n44_sc : 0 < Real.sin (π / 12) ∧ 0 < Real.cos (π / 12) ∧
    4 * Real.sin (π / 12) * Real.cos (π / 12) = 1 ∧
    2 * Real.sin (π / 12) ^ 2 = 1 - √3 / 2 ∧ 2 * Real.cos (π / 12) ^ 2 = 1 + √3 / 2 := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin (π / 12) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 < Real.cos (π / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 := Real.sin_two_mul (π / 12)
  have h3 := Real.cos_two_mul (π / 12)
  have h4 := Real.sin_sq_add_cos_sq (π / 12)
  rw [show 2 * (π / 12) = π / 6 by ring, Real.sin_pi_div_six] at h2
  rw [show 2 * (π / 12) = π / 6 by ring, Real.cos_pi_div_six] at h3
  refine ⟨hs, hc, by linarith, by linarith, by linarith⟩

lemma n44_exp_pi12 : cexp ((π / 12 : ℝ) * I) = Real.cos (π / 12) + Real.sin (π / 12) * I := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]

lemma n44_one_sub_w6 : 1 - n44_w6 =
    ((2 * Real.sin (π / 12) : ℝ) : ℂ) * cexp ((-(5 * π / 12) : ℝ) * I) := by
  obtain ⟨-, -, h1, h2, -⟩ := n44_sc
  have e : cexp ((-(5 * π / 12) : ℝ) * I) = cexp ((π / 12 : ℝ) * I) * cexp (-(π / 2 * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, n44_exp_pi12, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, n44_w6,
    show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  generalize Real.sin (π / 12) = s at *
  generalize Real.cos (π / 12) = c at *
  apply Complex.ext <;> simp <;> nlinarith

lemma n44_one_add_w6 : 1 + n44_w6 =
    ((2 * Real.cos (π / 12) : ℝ) : ℂ) * cexp ((π / 12 : ℝ) * I) := by
  obtain ⟨-, -, h1, -, h3⟩ := n44_sc
  rw [n44_exp_pi12, n44_w6,
    show (π : ℂ) * I / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  generalize Real.sin (π / 12) = s at *
  generalize Real.cos (π / 12) = c at *
  apply Complex.ext <;> simp <;> nlinarith

lemma n44_ccp : n44_cc n44_w6 =
    ((√(2 / √3) / √(2 * Real.sin (π / 12)) : ℝ) : ℂ) * cexp ((π / 12 : ℝ) * I) := by
  obtain ⟨hs, -, -, -, -⟩ := n44_sc
  have hπ := Real.pi_pos
  have h2s : 0 < 2 * Real.sin (π / 12) := by positivity
  have h23 : (0 : ℝ) < 2 / √3 := by positivity
  rw [n44_cc, n44_one_sub_w6, n44_cpow_polar h2s (by linarith) (by linarith), n44_cpow_neg_half h2s,
    n44_cpow_half h23]
  have e : cexp (-(π * I / 8)) * cexp (((-(5 * π / 12) : ℝ) : ℂ) * I * (-(1 / 2))) =
      cexp ((π / 12 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((√(2 / √3) : ℝ) : ℂ) * (((√(2 * Real.sin (π / 12)))⁻¹ : ℝ) : ℂ) *
        (cexp (-(π * I / 8)) * cexp (((-(5 * π / 12) : ℝ) : ℂ) * I * (-(1 / 2)))) := by ring
    _ = _ := by rw [e]; push_cast; ring

lemma n44_ccm : n44_cc (-n44_w6) =
    ((√(2 / √3) / √(2 * Real.cos (π / 12)) : ℝ) : ℂ) * cexp ((-(π / 6) : ℝ) * I) := by
  obtain ⟨-, hc, -, -, -⟩ := n44_sc
  have hπ := Real.pi_pos
  have h2c : 0 < 2 * Real.cos (π / 12) := by positivity
  have h23 : (0 : ℝ) < 2 / √3 := by positivity
  rw [n44_cc, sub_neg_eq_add, n44_one_add_w6, n44_cpow_polar h2c (by linarith) (by linarith),
    n44_cpow_neg_half h2c, n44_cpow_half h23]
  have e : cexp (-(π * I / 8)) * cexp (((π / 12 : ℝ) : ℂ) * I * (-(1 / 2))) =
      cexp ((-(π / 6) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((√(2 / √3) : ℝ) : ℂ) * (((√(2 * Real.cos (π / 12)))⁻¹ : ℝ) : ℂ) *
        (cexp (-(π * I / 8)) * cexp (((π / 12 : ℝ) : ℂ) * I * (-(1 / 2)))) := by ring
    _ = _ := by rw [e]; push_cast; ring

/-- `x = y^{−1/4}` from `x⁴y = 1`, `x, y > 0`. -/
lemma n44_eq_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 4 * y = 1) :
    x = y ^ (-(1 / 4) : ℝ) := by
  have hr : 0 < y ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hy _
  have h4 : (y ^ (-(1 / 4) : ℝ)) ^ 4 = y⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num; exact Real.rpow_neg_one y
  refine (pow_left_inj₀ hx.le hr.le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [h4]; exact eq_inv_of_mul_eq_one_left h

lemma n44_zq_mul (θ : ℝ) : zq * cexp (θ * I) = cexp ((π / 4 + θ : ℝ) * I) := by
  rw [zq, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **The constants** of Corollary 77: `d⁺₀ = (z/2)(𝔠₊ − 𝔠₋) = i(3(2 + √3))^{−1/4}` and
`d⁻₀ = ½·conj(𝔠₊ + 𝔠₋) = (3(2 − √3))^{−1/4}`. -/
theorem n44_C77_const :
    zq / 2 * (n44_cc n44_w6 - n44_cc (-n44_w6)) = I * (((3 * (2 + √3)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) ∧
    starRingEnd ℂ (n44_cc n44_w6 + n44_cc (-n44_w6)) / 2 =
      (((3 * (2 - √3)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hs, hc, h1, h2, h3⟩ := n44_sc
  have hπ := Real.pi_pos
  have hr3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3p : 0 < √3 := by positivity
  have hr32 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set A := √(2 / √3) with hAd
  have hA : A ^ 2 = 2 / √3 := Real.sq_sqrt (by positivity)
  have hA0 : 0 < A := Real.sqrt_pos.2 (by positivity)
  set P := √(2 * Real.sin (π / 12)) with hPd
  have hP : P ^ 2 = 2 * Real.sin (π / 12) := Real.sq_sqrt (by positivity)
  have hP0 : 0 < P := Real.sqrt_pos.2 (by positivity)
  set Q := √(2 * Real.cos (π / 12)) with hQd
  have hQ : Q ^ 2 = 2 * Real.cos (π / 12) := Real.sq_sqrt (by positivity)
  have hQ0 : 0 < Q := Real.sqrt_pos.2 (by positivity)
  have hPQ : P * Q = 1 := by
    rw [hPd, hQd, ← Real.sqrt_mul (by positivity)]
    rw [show 2 * Real.sin (π / 12) * (2 * Real.cos (π / 12)) = 1 by linarith, Real.sqrt_one]
  have hQe : Q = P⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hPQ)
  rw [n44_ccp, n44_ccm, ← hAd, ← hPd, ← hQd, hQe]
  have e3 : cexp ((π / 4 + π / 12 : ℝ) * I) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
    rw [show π / 4 + π / 12 = π / 3 by ring, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have e4 : cexp ((π / 4 + -(π / 6) : ℝ) * I) = Real.cos (π / 12) + Real.sin (π / 12) * I := by
    rw [show π / 4 + -(π / 6) = π / 12 by ring, n44_exp_pi12]
  have e6 : cexp ((-(π / 6) : ℝ) * I) = ((√3 / 2 : ℝ) : ℂ) - 1 / 2 * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six]; push_cast; ring
  constructor
  · rw [show ∀ a b X Y : ℂ, zq / 2 * (a * X - b * Y) = a * (zq * X) / 2 - b * (zq * Y) / 2
      from fun a b X Y ↦ by ring, n44_zq_mul, n44_zq_mul, e3, e4]
    have hx : 0 < A / (2 * P) * (√3 - 1) := by
      have : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have : 0 < √3 - 1 := by linarith
      positivity
    have hy : (0 : ℝ) < 3 * (2 + √3) := by positivity
    rw [← n44_eq_rpow hx hy ?_]
    · generalize Real.sin (π / 12) = s at *
      generalize Real.cos (π / 12) = c at *
      have hc' : P ^ 2 * c = 1 / 2 := by rw [hP]; linear_combination h1 / 2
      have hs' : P ^ 2 * s = 1 - √3 / 2 := by rw [hP]; linear_combination h2
      have hre : A / P / 4 - A / P⁻¹ * c / 2 = 0 := by
        rw [show A / P / 4 - A / P⁻¹ * c / 2 = A / (4 * P) * (1 - 2 * (P ^ 2 * c)) by
          field_simp; ring, hc']; ring
      have him : A / P * (√3 / 2) / 2 - A / P⁻¹ * s / 2 = A / (2 * P) * (√3 - 1) := by
        rw [show A / P * (√3 / 2) / 2 - A / P⁻¹ * s / 2 = A / (4 * P) * (√3 - 2 * (P ^ 2 * s)) by
          field_simp; ring, hs']; field_simp; ring
      calc _ = ((A / P / 4 - A / P⁻¹ * c / 2 : ℝ) : ℂ) +
            ((A / P * (√3 / 2) / 2 - A / P⁻¹ * s / 2 : ℝ) : ℂ) * I := by push_cast; ring
        _ = _ := by rw [hre, him]; push_cast; ring
    · generalize Real.sin (π / 12) = s at *
      have hP4 : (P ^ 2) ^ 2 = 2 - √3 := by rw [hP]; linear_combination 2 * h2
      have hA4 : (A ^ 2) ^ 2 = 4 / 3 := by rw [hA, div_pow, hr3]; norm_num
      have e : (A / (2 * P) * (√3 - 1)) ^ 4 = (A ^ 2) ^ 2 * (√3 - 1) ^ 4 / (16 * (P ^ 2) ^ 2) := by
        field_simp; ring
      rw [e, hP4, hA4]
      have h2r : (2 : ℝ) - √3 ≠ 0 := by linarith
      field_simp
      linear_combination (4 * √3 ^ 3 - 8 * √3 ^ 2 + 4 * √3 + 8) * hr3
  · rw [n44_exp_pi12, e6]
    have hx : 0 < A / (2 * P) * (Real.cos (π / 12) + √3 * Real.sin (π / 12)) := by positivity
    have hy : (0 : ℝ) < 3 * (2 - √3) := by nlinarith
    rw [← n44_eq_rpow hx hy ?_]
    · generalize Real.sin (π / 12) = s at *
      generalize Real.cos (π / 12) = c at *
      have hs' : P ^ 2 = 2 * s := hP
      have him : (-(A / P * s) + A / P⁻¹ * (1 / 2)) / 2 = 0 := by
        rw [show (-(A / P * s) + A / P⁻¹ * (1 / 2)) / 2 = A / (4 * P) * (P ^ 2 - 2 * s) by
          field_simp; ring, hs']; ring
      have hre : (A / P * c + A / P⁻¹ * (√3 / 2)) / 2 = A / (2 * P) * (c + √3 * s) := by
        rw [show (A / P * c + A / P⁻¹ * (√3 / 2)) / 2 = A / (4 * P) * (2 * c + √3 * P ^ 2) by
          field_simp; ring, hs']; field_simp; ring
      calc _ = (((A / P * c + A / P⁻¹ * (√3 / 2)) / 2 : ℝ) : ℂ) +
            (((-(A / P * s) + A / P⁻¹ * (1 / 2)) / 2 : ℝ) : ℂ) * I := by
            simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_sub, map_one,
              map_div₀, map_ofNat]
            push_cast; ring
        _ = _ := by rw [hre, him]; push_cast; ring
    · generalize Real.sin (π / 12) = s at *
      generalize Real.cos (π / 12) = c at *
      have hcs : (c + √3 * s) ^ 2 = 2 := by
        linear_combination h3 / 2 + (3 / 2) * h2 + (√3 / 2) * h1 + s ^ 2 * hr3
      have hP4 : (P ^ 2) ^ 2 = 2 - √3 := by rw [hP]; linear_combination 2 * h2
      have hA4 : (A ^ 2) ^ 2 = 4 / 3 := by rw [hA, div_pow, hr3]; norm_num
      have e : (A / (2 * P) * (c + √3 * s)) ^ 4 =
          (A ^ 2) ^ 2 * ((c + √3 * s) ^ 2) ^ 2 / (16 * (P ^ 2) ^ 2) := by
        field_simp; ring
      rw [e, hP4, hA4, hcs]
      have h2r : (2 : ℝ) - √3 ≠ 0 := by linarith
      field_simp
      ring

/-! ### The expansion on the radius -/

/-- **Lemma P259 (a)** of v215 for `c = ±z`, as a hypothesis, with the coefficients `b^±_j`:
`G_{±z}(τ) = e^{iV/(8τ)}·𝔠_±·(Σ_{j<J} b^±_jτ^j + ε)`, `|ε| ≤ C|τ|^J`, for `0 ≤ σ ≤ λ`. -/
def n44_Hyp259a (bp bm : ℕ → ℂ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
    (∃ ε : ℂ, Gx (-1) zq (n44_tau t σ) = cexp (I * Vcl / (8 * n44_tau t σ)) * n44_cc n44_w6 *
      (∑ j ∈ range J, bp j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
    (∃ ε : ℂ, Gx (-1) (-zq) (n44_tau t σ) = cexp (I * Vcl / (8 * n44_tau t σ)) *
      n44_cc (-n44_w6) * (∑ j ∈ range J, bm j * n44_tau t σ ^ j + ε) ∧
      ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J)

/-- `d⁺_j = (z/2)(𝔠₊b⁺_j − 𝔠₋b⁻_j)`. -/
def n44_dp (bp bm : ℕ → ℂ) (j : ℕ) : ℂ :=
  zq / 2 * (n44_cc n44_w6 * bp j - n44_cc (-n44_w6) * bm j)

/-- `d⁻_j = ½·conj(𝔠₊b⁺_j + 𝔠₋b⁻_j)`. -/
def n44_dm (bp bm : ℕ → ℂ) (j : ℕ) : ℂ :=
  starRingEnd ℂ (n44_cc n44_w6 * bp j + n44_cc (-n44_w6) * bm j) / 2

lemma n44_tau_zero (t : ℝ) : n44_tau t 0 = t := by simp [n44_tau]

lemma n44_norm_exp_IV (t : ℝ) : ‖cexp (I * Vcl / (8 * (t : ℂ)))‖ = 1 := by
  rw [show I * (Vcl : ℂ) / (8 * (t : ℂ)) = ((Vcl / (8 * t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n44_conj_exp_IV (t : ℝ) :
    starRingEnd ℂ (cexp (I * Vcl / (8 * (t : ℂ)))) = cexp (-(I * Vcl) / (8 * (t : ℂ))) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring

/-- **Corollary 77** of v215, given Lemma P259 (a): for every `J ≥ 1`, as `t → 0⁺`,
`𝒪(i·e^{−t}) = e^{iV/(8t)}Σ_{j<J} d⁺_j t^j + e^{−iV/(8t)}Σ_{j<J} d⁻_j t^j + O(t^J)`, with
`d⁺₀ = i(3(2 + √3))^{−1/4}` and `d⁻₀ = (3(2 − √3))^{−1/4}`.

[formalises: v215 Corollary 77 (given Lemma P259 (a))]

Scope: Lemma P259 (a) for `c = ±z` is the hypothesis `n44_Hyp259a` (for every `J`; only
`σ = 0` is used), with `𝔠_± = (2/√3)^{1/2}e^{−iπ/8}(1 − w_±)^{−1/2}`, `w_± = ±e^{iπ/6}`
(`n44_cc`, principal powers) and any coefficients `b^±_j`; `d^±_j` are those of Theorem 227
(`n44_dp`, `n44_dm`); the closed forms of `d^±_0` use `b^±_0 = 1` (the recipe starts with `1`).
`𝒪` is `V215.oeF`, `V = Cl₂(π/3)` is `V210.Vcl`. -/
theorem n44_C77 {bp bm : ℕ → ℂ} (H : n44_Hyp259a bp bm) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖oeF (I * cexp (-(t : ℂ))) -
        (cexp (I * Vcl / (8 * (t : ℂ))) * ∑ j ∈ range J, n44_dp bp bm j * (t : ℂ) ^ j +
          cexp (-(I * Vcl) / (8 * (t : ℂ))) * ∑ j ∈ range J, n44_dm bp bm j * (t : ℂ) ^ j)‖ ≤
        C * t ^ J) ∧
    (bp 0 = 1 → bm 0 = 1 → n44_dp bp bm 0 = I * (((3 * (2 + √3)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) ∧
      n44_dm bp bm 0 = (((3 * (2 - √3)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)) := by
  refine ⟨fun J hJ ↦ ?_, fun h0 h1 ↦ ?_⟩
  · obtain ⟨t₀, C, ht₀, h⟩ := H J hJ
    set cp := n44_cc n44_w6
    set cm := n44_cc (-n44_w6)
    refine ⟨t₀, (‖cp‖ + ‖cm‖) * C, ht₀, fun t ht htt ↦ ?_⟩
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ := h t 0 ht htt le_rfl (by positivity)
    rw [n44_tau_zero] at hp hm hεp hεm
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at hεp hεm
    set e := cexp (I * Vcl / (8 * (t : ℂ)))
    set Sp := ∑ j ∈ range J, bp j * (t : ℂ) ^ j
    set Sm := ∑ j ∈ range J, bm j * (t : ℂ) ^ j
    have hoe : oeF (I * cexp (-(t : ℂ))) = (zq * Gx (-1) zq t +
        starRingEnd ℂ (Gx (-1) (-zq) t) - zq * Gx (-1) (-zq) t +
        starRingEnd ℂ (Gx (-1) zq t)) / 2 := by
      have hd := lemmaP256_d zq (t : ℂ)
      rw [Complex.conj_ofReal] at hd
      rw [lemmaP256_b (by simpa using ht), hd.2.2.2.1, hd.2.2.2.2.1]
    have hS1 : ∑ j ∈ range J, n44_dp bp bm j * (t : ℂ) ^ j = zq / 2 * (cp * Sp - cm * Sm) := by
      simp only [Sp, Sm, n44_dp, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    have hS2 : ∑ j ∈ range J, n44_dm bp bm j * (t : ℂ) ^ j =
        starRingEnd ℂ (cp * Sp + cm * Sm) / 2 := by
      simp only [Sp, Sm, mul_sum, ← sum_add_distrib, map_sum, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [n44_dm, map_add, map_mul, map_pow, Complex.conj_ofReal]
      ring
    rw [hoe, hp, hm, hS1, hS2, ← n44_conj_exp_IV]
    have key : (zq * (e * cp * (Sp + εp)) + starRingEnd ℂ (e * cm * (Sm + εm)) -
        zq * (e * cm * (Sm + εm)) + starRingEnd ℂ (e * cp * (Sp + εp))) / 2 -
        (e * (zq / 2 * (cp * Sp - cm * Sm)) +
          starRingEnd ℂ e * (starRingEnd ℂ (cp * Sp + cm * Sm) / 2)) =
        zq / 2 * e * (cp * εp - cm * εm) + starRingEnd ℂ (e * (cp * εp + cm * εm)) / 2 := by
      simp only [map_add, map_mul]; ring
    rw [key]
    have hz : ‖zq‖ = 1 := norm_zq
    have he : ‖e‖ = 1 := n44_norm_exp_IV t
    have h1 : ‖zq / 2 * e * (cp * εp - cm * εm)‖ ≤ (‖cp‖ * ‖εp‖ + ‖cm‖ * ‖εm‖) / 2 := by
      rw [norm_mul, norm_mul, norm_div, hz, he]
      have := norm_sub_le (cp * εp) (cm * εm)
      rw [norm_mul, norm_mul] at this
      simp only [RCLike.norm_ofNat]
      linarith
    have h2 : ‖starRingEnd ℂ (e * (cp * εp + cm * εm)) / 2‖ ≤
        (‖cp‖ * ‖εp‖ + ‖cm‖ * ‖εm‖) / 2 := by
      rw [norm_div, Complex.norm_conj, norm_mul, he]
      have := norm_add_le (cp * εp) (cm * εm)
      rw [norm_mul, norm_mul] at this
      simp only [RCLike.norm_ofNat]
      linarith
    have h3 : ‖cp‖ * ‖εp‖ ≤ ‖cp‖ * (C * t ^ J) := mul_le_mul_of_nonneg_left hεp (norm_nonneg _)
    have h4 : ‖cm‖ * ‖εm‖ ≤ ‖cm‖ * (C * t ^ J) := mul_le_mul_of_nonneg_left hεm (norm_nonneg _)
    calc _ ≤ ‖zq / 2 * e * (cp * εp - cm * εm)‖ + ‖starRingEnd ℂ (e * (cp * εp + cm * εm)) / 2‖ :=
          norm_add_le _ _
      _ ≤ (‖cp‖ + ‖cm‖) * C * t ^ J := by nlinarith
  · obtain ⟨c1, c2⟩ := n44_C77_const
    simp only [n44_dp, n44_dm, h0, h1, mul_one]
    exact ⟨c1, c2⟩

end MockTheta.N44
