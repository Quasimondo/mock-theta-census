module

public import MockTheta.N27EPropM
import Mathlib.Tactic

/-!
# v66 Lemma P23: the Mordell integral `K(w)` of the sign twist

For `Im u > 0`, `R = e^{πiu}` and `w ∈ ℂ` (v66 §1):

  `K(w) = ∫_ℝ e^{2πiux² − 4πwx}·cosh(πx)/cosh(2πx) dx`   (`n55b_K`).

* `n55b_K_eq`: `K(w) = ¼·[h(w − ¼; u/2) + h(w + ¼; u/2)]` with Mordell's `h`
  (`QSeries.AppellLerch.mordellH`), by `x = y/2` and `2cosh(πy/2) = e^{πy/2} + e^{−πy/2}`;
* `n55b_lemmaP23`: Lemma P23 (a) `K(w) + K(w + 1) = (−2iu)^{−1/2}[e^{2πi(w+¼)²/u} +
  e^{2πi(w+¾)²/u}]`, (b) `K(w) + e^{−4πiw}R^{−2}K(w + u) = 2^{−1/2}[R^{−1/8}e^{−πiw} +
  R^{−9/8}e^{−3πiw}]`, (c) the uniqueness of an entire `d` with `d(w + 1) = −d(w)`,
  `d(w + u) = −e^{4πiw}R²d(w)`.

(a), (b) follow from the two functional equations of `h(·; u/2)` (`mordellH_add_one`,
`mordellH_add_tau`, the latter applied twice); (c) from the library's `eq_zero_of_quasi_periodic`
applied to `e^{πiw}·j(e^{2πiw}; e^{2πiu})·d(w)`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N55

open QSeries.AppellLerch MockTheta.N27

variable {u : ℂ}

/-- The integrand of `K`. -/
def n55b_Kker (u w : ℂ) (x : ℝ) : ℂ :=
  cexp (2 * π * I * u * (x : ℂ) ^ 2 - 4 * π * w * x) * cosh (π * x) / cosh (2 * π * x)

/-- `K(w) = ∫_ℝ e^{2πiux² − 4πwx}·cosh(πx)/cosh(2πx) dx` (v66 §1). -/
def n55b_K (u w : ℂ) : ℂ := ∫ x : ℝ, n55b_Kker u w x

lemma n55b_Kker_half (u w : ℂ) (y : ℝ) :
    n55b_Kker u w (y / 2) =
      1 / 2 * (mordellHKer (w - 1 / 4) (u / 2) y + mordellHKer (w + 1 / 4) (u / 2) y) := by
  rw [n55b_Kker, mordellHKer, mordellHKer]
  have e0 : (2 * π * ((y / 2 : ℝ) : ℂ)) = π * y := by push_cast; ring
  have ec : cosh ((π : ℂ) * ((y / 2 : ℝ) : ℂ)) = (cexp (π * y / 2) + cexp (-(π * y / 2))) / 2 := by
    rw [Complex.cosh]; push_cast; ring_nf
  have e1 : cexp (2 * π * I * u * ((y / 2 : ℝ) : ℂ) ^ 2 - 4 * π * w * ((y / 2 : ℝ) : ℂ)) *
      cexp (π * y / 2) = cexp (π * I * (u / 2) * (y : ℂ) ^ 2 - 2 * π * (w - 1 / 4) * y) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (2 * π * I * u * ((y / 2 : ℝ) : ℂ) ^ 2 - 4 * π * w * ((y / 2 : ℝ) : ℂ)) *
      cexp (-(π * y / 2)) = cexp (π * I * (u / 2) * (y : ℂ) ^ 2 - 2 * π * (w + 1 / 4) * y) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e0, ec, ← e1, ← e2]
  ring

lemma n55b_K_eq (hu : 0 < u.im) (w : ℂ) :
    n55b_K u w = 1 / 4 * (mordellH (w - 1 / 4) (u / 2) + mordellH (w + 1 / 4) (u / 2)) := by
  have hu2 : 0 < (u / 2).im := by simpa using hu
  have h := Measure.integral_comp_div (n55b_Kker u w) 2
  rw [show |(2 : ℝ)| = 2 by norm_num] at h
  have e : ∫ x : ℝ, n55b_Kker u w (x / 2) =
      1 / 2 * (mordellH (w - 1 / 4) (u / 2) + mordellH (w + 1 / 4) (u / 2)) := by
    simp_rw [n55b_Kker_half]
    rw [integral_const_mul, integral_add (integrable_mordellHKer _ hu2)
      (integrable_mordellHKer _ hu2)]
    rfl
  rw [n55b_K]
  rw [e, Complex.real_smul] at h
  push_cast at h
  linear_combination -h / 2

/-! ### Elementary constants -/

lemma n55b_cexp_pi_four : cexp (π * I / 4) + cexp (-(π * I / 4)) = (√2 : ℝ) := by
  have h := Complex.cos.eq_1 ((π / 4 : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, Real.cos_pi_div_four] at h
  rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
    show -(((π / 4 : ℝ) : ℂ) * I) = -((π / 4 : ℝ) : ℂ) * I by ring]
  have : (((√2 / 2 : ℝ)) : ℂ) * 2 = (√2 : ℝ) := by push_cast; ring
  rw [← this, h]; ring

lemma n55b_cexp_three_pi_four :
    cexp (3 * π * I / 4) + cexp (-(3 * π * I / 4)) = -(√2 : ℝ) := by
  have e1 : cexp (3 * π * I / 4) = -cexp (-(π * I / 4)) :=
    cexp_eq_neg (by ring)
  have e2 : cexp (-(3 * π * I / 4)) = -cexp (π * I / 4) := by
    rw [show -(3 * π * I / 4) = π * I / 4 - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; ring
  rw [e1, e2, ← n55b_cexp_pi_four]; ring

/-- `(−i·u/2)^{−1/2} = 2·(−2iu)^{−1/2}`. -/
lemma n55b_cpow_half (u : ℂ) :
    (-I * (u / 2)) ^ (-(1 / 2) : ℂ) = 2 * (-2 * I * u) ^ (-(1 / 2) : ℂ) := by
  have h4 : (-I * (u / 2)) = ((1 / 4 : ℝ) : ℂ) * (-2 * I * u) := by push_cast; ring
  have harg : (((1 / 4 : ℝ) : ℂ)).arg + (-2 * I * u).arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_ofReal_of_nonneg (by norm_num), zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [h4, Complex.mul_cpow harg]
  congr 1
  have : ((1 / 4 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) ^ (-2 : ℂ) := by
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; push_cast; norm_num
  have hl : (Complex.log ((2 : ℝ) : ℂ)).im = 0 := by
    rw [Complex.log_im, Complex.arg_ofReal_of_nonneg (by norm_num)]
  rw [this, ← Complex.cpow_mul]
  · norm_num
  · simp only [Complex.mul_im, hl]; norm_num; exact Real.pi_pos
  · simp only [Complex.mul_im, hl]; norm_num; exact Real.pi_pos.le

/-! ### Lemma P23 (a), (b) -/

theorem n55b_K_add_one (hu : 0 < u.im) (w : ℂ) :
    n55b_K u w + n55b_K u (w + 1) = (-2 * I * u) ^ (-(1 / 2) : ℂ) *
      (cexp (2 * π * I * (w + 1 / 4) ^ 2 / u) + cexp (2 * π * I * (w + 3 / 4) ^ 2 / u)) := by
  have hu2 : 0 < (u / 2).im := by simpa using hu
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have h1 := mordellH_add_one (w - 1 / 4) hu2
  have h2 := mordellH_add_one (w + 1 / 4) hu2
  rw [show w - 1 / 4 + 1 = w + 1 + -(1 / 4) by ring, show w - 1 / 4 + 1 / 2 = w + 1 / 4 by ring]
    at h1
  rw [show w + 1 / 4 + 1 = w + 1 + 1 / 4 by ring, show w + 1 / 4 + 1 / 2 = w + 3 / 4 by ring]
    at h2
  rw [n55b_K_eq hu, n55b_K_eq hu, show w + 1 - 1 / 4 = w + 1 + -(1 / 4) by ring]
  have e1 : cexp (π * I * (w + 1 / 4) ^ 2 / (u / 2)) = cexp (2 * π * I * (w + 1 / 4) ^ 2 / u) := by
    congr 1; field_simp
  have e2 : cexp (π * I * (w + 3 / 4) ^ 2 / (u / 2)) = cexp (2 * π * I * (w + 3 / 4) ^ 2 / u) := by
    congr 1; field_simp
  rw [e1] at h1
  rw [e2] at h2
  have hc : 2 / (-I * (u / 2)) ^ (1 / 2 : ℂ) = 4 * (-2 * I * u) ^ (-(1 / 2) : ℂ) := by
    rw [div_eq_mul_inv, ← cpow_neg, show -(1 / 2 : ℂ) = -(1 / 2) by ring, n55b_cpow_half]
    ring
  rw [hc] at h1 h2
  linear_combination (1 / 4 : ℂ) * h1 + (1 / 4 : ℂ) * h2

theorem n55b_K_add_u (hu : 0 < u.im) (w : ℂ) :
    n55b_K u w + cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * n55b_K u (w + u) =
      ((√2 : ℝ) : ℂ)⁻¹ * (cexp (-(π * I * u / 8)) * cexp (-(π * I * w)) +
        cexp (-(9 * π * I * u / 8)) * cexp (-(3 * π * I * w))) := by
  have hu2 : 0 < (u / 2).im := by simpa using hu
  have hl : ∀ z, mordellH z (u / 2) - cexp (-(2 * π * I * z) - π * I * (u / 2)) *
      cexp (-(2 * π * I * (z + u / 2)) - π * I * (u / 2)) * mordellH (z + u) (u / 2) =
      2 * cexp (-(π * I * z) - π * I * (u / 2) / 4) -
        2 * cexp (-(2 * π * I * z) - π * I * (u / 2)) *
          cexp (-(π * I * (z + u / 2)) - π * I * (u / 2) / 4) := by
    intro z
    have a1 := mordellH_add_tau z hu2
    have a2 := mordellH_add_tau (z + u / 2) hu2
    rw [show z + u / 2 + u / 2 = z + u by ring] at a2
    linear_combination a1 - cexp (-(2 * π * I * z) - π * I * (u / 2)) * a2
  have l1 := hl (w - 1 / 4)
  have l2 := hl (w + 1 / 4)
  rw [show w - 1 / 4 + u = w + u - 1 / 4 by ring] at l1
  rw [show w + 1 / 4 + u = w + u + 1 / 4 by ring] at l2
  set x1 := cexp (-(π * I * w))
  set x3 := cexp (-(3 * π * I * w))
  set r1 := cexp (-(π * I * u / 8))
  set r9 := cexp (-(9 * π * I * u / 8))
  set E := cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) with hE
  have c1 : cexp (-(2 * π * I * (w - 1 / 4)) - π * I * (u / 2)) *
      cexp (-(2 * π * I * (w - 1 / 4 + u / 2)) - π * I * (u / 2)) = -E := by
    rw [hE, ← Complex.exp_add, ← Complex.exp_add]
    exact cexp_eq_neg (by ring)
  have c2 : cexp (-(2 * π * I * (w + 1 / 4)) - π * I * (u / 2)) *
      cexp (-(2 * π * I * (w + 1 / 4 + u / 2)) - π * I * (u / 2)) = -E := by
    rw [hE, ← Complex.exp_add, ← Complex.exp_add,
      show (-(2 * π * I * (w + 1 / 4)) - π * I * (u / 2)) +
        (-(2 * π * I * (w + 1 / 4 + u / 2)) - π * I * (u / 2)) =
        (-(4 * π * I * w) + -(2 * π * I * u)) - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]
    ring
  have c3 : cexp (-(π * I * (w - 1 / 4)) - π * I * (u / 2) / 4) =
      cexp (π * I / 4) * r1 * x1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have c4 : cexp (-(π * I * (w + 1 / 4)) - π * I * (u / 2) / 4) =
      cexp (-(π * I / 4)) * r1 * x1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have c5 : cexp (-(2 * π * I * (w - 1 / 4)) - π * I * (u / 2)) *
      cexp (-(π * I * (w - 1 / 4 + u / 2)) - π * I * (u / 2) / 4) =
        cexp (3 * π * I / 4) * r9 * x3 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have c6 : cexp (-(2 * π * I * (w + 1 / 4)) - π * I * (u / 2)) *
      cexp (-(π * I * (w + 1 / 4 + u / 2)) - π * I * (u / 2) / 4) =
        cexp (-(3 * π * I / 4)) * r9 * x3 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [c1] at l1
  rw [c2] at l2
  rw [mul_assoc 2, c5, c3] at l1
  rw [mul_assoc 2, c6, c4] at l2
  have hs := n55b_cexp_pi_four
  have hs3 := n55b_cexp_three_pi_four
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have h22 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hinv : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ) / 2 := by
    field_simp; rw [h22]
  rw [n55b_K_eq hu, n55b_K_eq hu, hinv]
  linear_combination (1 / 4 : ℂ) * l1 + (1 / 4 : ℂ) * l2 + (r1 * x1 / 2) * hs -
    (r9 * x3 / 2) * hs3

/-! ### Lemma P23 (c) -/

theorem n55b_K_unique (hu : 0 < u.im) (d : ℂ → ℂ) (hd : Differentiable ℂ d)
    (h1 : ∀ w, d (w + 1) = -d w)
    (h2 : ∀ w, d (w + u) = -(cexp (4 * π * I * w) * cexp (2 * π * I * u) * d w)) (w : ℂ) :
    d w = 0 := by
  set G : ℂ → ℂ := fun w ↦ cexp (π * I * w) * n27_e_th u w * d w with hG
  have hGd : Differentiable ℂ G := fun w ↦
    (((Complex.differentiable_exp.comp (by fun_prop)) w).mul
      (n27_e_th_differentiable hu w)).mul (hd w)
  have hG1 : ∀ w, G (w + 1) = G w := fun w ↦ by
    simp only [G, h1, n27_e_th_add_one]
    rw [show π * I * (w + 1) = π * I * w + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have hG2 : ∀ w, G (w + u) = cexp (2 * π * I * (w + 3 * u / 2)) * G w := fun w ↦ by
    simp only [G, h2, n27_e_th_add_sigma hu]
    have hx : cexp (2 * π * I * w) ≠ 0 := Complex.exp_ne_zero _
    have e1 : cexp (π * I * (w + u)) = cexp (π * I * w) * cexp (π * I * u) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : cexp (4 * π * I * w) = cexp (2 * π * I * w) ^ 2 := by
      rw [← Complex.exp_nat_mul]; ring_nf
    have e3 : cexp (2 * π * I * (w + 3 * u / 2)) =
        cexp (2 * π * I * w) * cexp (π * I * u) * cexp (2 * π * I * u) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
    rw [e1, e2, e3]
    field_simp
  have hG0 := eq_zero_of_quasi_periodic hGd hu hG1 hG2
  have hc : Continuous d := hd.continuous
  refine n27_e_eq_zero_of_lat hc u (fun w hw ↦ ?_) w
  have hth : n27_e_th u w ≠ 0 := jTheta_ne_zero (Complex.exp_ne_zero _)
    (n27_e_norm_lt_one hu) (Complex.exp_ne_zero _) (n27_e_u_ne hw)
  have := hG0 w
  simp only [G, mul_eq_zero, Complex.exp_ne_zero, false_or] at this
  exact this.resolve_left hth

/-- **Lemma P23** (v66 §1): for `Im u > 0`, `R = e^{πiu}`,
(a) `K(w) + K(w + 1) = (−2iu)^{−1/2}·[e^{2πi(w+¼)²/u} + e^{2πi(w+¾)²/u}]`;
(b) `K(w) + e^{−4πiw}R^{−2}·K(w + u) = 2^{−1/2}·[R^{−1/8}e^{−πiw} + R^{−9/8}e^{−3πiw}]`;
(c) an entire `d` with `d(w + 1) = −d(w)` and `d(w + u) = −e^{4πiw}R²·d(w)` vanishes.

Scope: as in the text, for all `w ∈ ℂ`; `K = n55b_K u` is the integral of the text, `R^a =
e^{πiau}`, principal value of `(−2iu)^{−1/2}`. The proof of (a), (b) goes through
`K(w) = ¼[h(w − ¼; u/2) + h(w + ¼; u/2)]` and the functional equations of Mordell's `h`
(instead of the text's direct contour shift); (c) uses `e^{πiw}·j(e^{2πiw}; e^{2πiu})·d(w)`
in place of the text's `t(w)`.
[formalises: v66 Lemma P23] -/
theorem n55b_lemmaP23 (hu : 0 < u.im) :
    (∀ w, n55b_K u w + n55b_K u (w + 1) = (-2 * I * u) ^ (-(1 / 2) : ℂ) *
      (cexp (2 * π * I * (w + 1 / 4) ^ 2 / u) + cexp (2 * π * I * (w + 3 / 4) ^ 2 / u))) ∧
    (∀ w, n55b_K u w + cexp (-(4 * π * I * w)) * cexp (-(2 * π * I * u)) * n55b_K u (w + u) =
      ((√2 : ℝ) : ℂ)⁻¹ * (cexp (-(π * I * u / 8)) * cexp (-(π * I * w)) +
        cexp (-(9 * π * I * u / 8)) * cexp (-(3 * π * I * w)))) ∧
    ∀ d : ℂ → ℂ, Differentiable ℂ d → (∀ w, d (w + 1) = -d w) →
      (∀ w, d (w + u) = -(cexp (4 * π * I * w) * cexp (2 * π * I * u) * d w)) →
      ∀ w, d w = 0 :=
  ⟨n55b_K_add_one hu, n55b_K_add_u hu, n55b_K_unique hu⟩

end MockTheta.N55
