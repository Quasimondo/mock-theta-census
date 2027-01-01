module

public import MockTheta.N55BLemmaP11
public import QSeries.Analytic.RaySector
import Mathlib.Tactic

/-!
# v58 Lemma P11 (iii): McIntosh's Mordell integral `K(α)`

`K(α) = ∫₀^∞ e^{−αx²/2}·cosh(αx/2)/cosh(αx) dx` for `Re α > 0` (`n60e_K`). With `u = iα/π`
(so that `q = e^{−α} = e^{πiu}`, `Im u = Re α/π > 0`):

* `n60e_K_eq`: `K(α) = (π/α)·N₂(−1/u)/√2`. The substitution `x = πw/α` turns the ray
  `x > 0` into the ray `w ∈ (α/π)·ℝ₊`; it is turned to `w > 0` across the sector between the
  two rays (`QSeries.Analytic.ray_rotate_of_sector_bound`), where `e^{−π²w²/(2α)}` has a
  Gaussian bound and `cosh(πw)` has no zeros (its real part is `≥ 0` there);
* `n60e_lemmaP11_iii`: `√(α/(2π))·K(α) = ½·N₂(u)` (principal root), from this and Lemma P11 (ii)
  (`MockTheta.N55.n55b_lemmaP11_ii`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N60

open QSeries.Analytic MockTheta.N55

variable {α : ℂ}

/-- McIntosh's Mordell integral `K(α) = ∫₀^∞ e^{−αx²/2}·cosh(αx/2)/cosh(αx) dx`. -/
def n60e_K (α : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), cexp (-(α * (x : ℂ) ^ 2 / 2)) * cosh (α * x / 2) / cosh (α * x)

/-- The integrand on the turned ray: `e^{−π²w²/(2α)}·cosh(πw/2)/cosh(πw)`. -/
def n60e_f (α w : ℂ) : ℂ :=
  cexp (-((π : ℂ) ^ 2 * w ^ 2 / (2 * α))) * cosh (π * w / 2) / cosh (π * w)

/-- `|cosh w| ≥ (e^{Re w} − e^{−Re w})/2`. -/
lemma n60e_norm_cosh_ge (w : ℂ) :
    (Real.exp w.re - Real.exp (-w.re)) / 2 ≤ ‖cosh w‖ := by
  rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  gcongr
  have h := norm_sub_norm_le (cexp w) (-cexp (-w))
  rw [norm_neg, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, sub_neg_eq_add] at h
  exact h

lemma n60e_cosh_ne_zero {w : ℂ} (hw : 0 < w.re) : cosh w ≠ 0 := by
  intro h
  have h1 := n60e_norm_cosh_ge w
  rw [h, norm_zero] at h1
  have : Real.exp (-w.re) < Real.exp w.re := Real.exp_lt_exp.2 (by linarith)
  linarith

lemma n60e_one_le_norm_cosh {w : ℂ} (hw : 2 ≤ w.re) : 1 ≤ ‖cosh w‖ := by
  have h1 := n60e_norm_cosh_ge w
  have h2 : w.re + 1 ≤ Real.exp w.re := Real.add_one_le_exp _
  have h3 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

lemma n60e_norm_cosh_le (w : ℂ) : ‖cosh w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
  have h1 := norm_exp_le_exp_norm w
  have h2 := norm_exp_le_exp_norm (-w)
  rw [norm_neg] at h2
  have := norm_add_le (cexp w) (cexp (-w))
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma n60e_re_sq_div (hα : 0 < α.re) (a c : ℝ) :
    ((a * (α / π) + c) ^ 2 / α).re =
      a ^ 2 * (α.re / π ^ 2) + 2 * a * c / π + c ^ 2 * (α.re / Complex.normSq α) := by
  have hα0 : α ≠ 0 := fun h ↦ by rw [h, zero_re] at hα; exact lt_irrefl _ hα
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (a * (α / π) + c) ^ 2 / α =
      ((a ^ 2 / π ^ 2 : ℝ) : ℂ) * α + ((2 * a * c / π : ℝ) : ℂ) + ((c ^ 2 : ℝ) : ℂ) * α⁻¹ := by
    push_cast; field_simp; ring
  rw [e, add_re, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re, inv_re]
  ring

/-- The bound on the sector between the rays `(α/π)·ℝ₊` and `ℝ₊`. -/
lemma n60e_f_bound (hα : 0 < α.re) :
    ∃ κ L R₀ : ℝ, 0 < κ ∧ ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₀ ≤ a + c →
      ‖n60e_f α (0 + a * (α / π) + c * 1)‖ ≤ 1 * Real.exp (-(κ * (a + c) ^ 2) + L * (a + c)) := by
  have hn : 0 < Complex.normSq α := Complex.normSq_pos.2 (fun h ↦ by simp [h] at hα)
  set m : ℝ := min (min (α.re / π ^ 2) (1 / π)) (α.re / Complex.normSq α) with hm
  have hm0 : 0 < m := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set m' : ℝ := min α.re π with hm'
  have hm'0 : 0 < m' := lt_min hα Real.pi_pos
  refine ⟨π ^ 2 / 2 * m, π / 2 * (‖α / π‖ + 1), 2 / m', by positivity, fun a c ha hc hR ↦ ?_⟩
  set z : ℂ := a * (α / π) + c with hz
  have hz' : (0 : ℂ) + a * (α / π) + c * 1 = z := by ring
  rw [hz', n60e_f, norm_div, norm_mul, one_mul, Real.exp_add]
  -- the Gaussian factor
  have hre := n60e_re_sq_div hα a c
  have hg : ‖cexp (-((π : ℂ) ^ 2 * z ^ 2 / (2 * α)))‖ ≤
      Real.exp (-(π ^ 2 / 2 * m * (a + c) ^ 2)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e : -((π : ℂ) ^ 2 * z ^ 2 / (2 * α)) = ((-(π ^ 2 / 2) : ℝ) : ℂ) * (z ^ 2 / α) := by
      push_cast; ring
    rw [e, re_ofReal_mul, hz, hre]
    have h1 : m ≤ α.re / π ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : m ≤ 1 / π := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : m ≤ α.re / Complex.normSq α := min_le_right _ _
    have hk : m * (a + c) ^ 2 ≤
        a ^ 2 * (α.re / π ^ 2) + 2 * a * c / π + c ^ 2 * (α.re / Complex.normSq α) := by
      have e2 : 2 * a * c / π = 2 * a * c * (1 / π) := by ring
      rw [e2]
      nlinarith [mul_nonneg ha hc, sq_nonneg a, sq_nonneg c, mul_le_mul_of_nonneg_left h1
        (sq_nonneg a), mul_le_mul_of_nonneg_left h3 (sq_nonneg c),
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg zero_le_two ha) hc)]
    nlinarith [Real.pi_pos]
  -- the numerator
  have hnum : ‖cosh (π * z / 2)‖ ≤ Real.exp (π / 2 * (‖α / π‖ + 1) * (a + c)) := by
    refine (n60e_norm_cosh_le _).trans (Real.exp_le_exp.2 ?_)
    have hzn : ‖z‖ ≤ a * ‖α / π‖ + c := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc]
    rw [show (π : ℂ) * z / 2 = ((π / 2 : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : 0 ≤ ‖α / π‖ := norm_nonneg _
    have h5 : ‖z‖ ≤ (‖α / π‖ + 1) * (a + c) := by nlinarith [mul_nonneg hc this]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ π / 2)
    linarith
  -- the denominator
  have hden : 1 ≤ ‖cosh (π * z)‖ := by
    refine n60e_one_le_norm_cosh ?_
    have e : ((π : ℂ) * z).re = a * α.re + π * c := by
      have e0 : (π : ℂ) * z = ((a : ℝ) : ℂ) * α + ((π * c : ℝ) : ℂ) := by
        rw [hz]; push_cast; field_simp
      rw [e0, add_re, re_ofReal_mul, ofReal_re]
    rw [e]
    have h1 : m' ≤ α.re := min_le_left _ _
    have h2 : m' ≤ π := min_le_right _ _
    have h3 : 2 ≤ m' * (a + c) := by rwa [div_le_iff₀ hm'0, mul_comm] at hR
    nlinarith
  calc ‖cexp (-((π : ℂ) ^ 2 * z ^ 2 / (2 * α)))‖ * ‖cosh (π * z / 2)‖ / ‖cosh (π * z)‖
      ≤ ‖cexp (-((π : ℂ) ^ 2 * z ^ 2 / (2 * α)))‖ * ‖cosh (π * z / 2)‖ :=
        div_le_self (by positivity) hden
    _ ≤ _ := by
        have := mul_le_mul hg hnum (norm_nonneg _) (by positivity)
        convert this using 2

lemma n60e_f_diff (hα : 0 < α.re) (a : ℝ) (ha : 0 ≤ a) (c : ℝ) (hc : 0 ≤ c) :
    DifferentiableAt ℂ (n60e_f α) (0 + a * (α / π) + c * 1) := by
  have hα0 : α ≠ 0 := fun h ↦ by rw [h, zero_re] at hα; exact lt_irrefl _ hα
  set z : ℂ := 0 + a * (α / π) + c * 1 with hz
  have hne : cosh (π * z) ≠ 0 := by
    have e : ((π : ℂ) * z).re = a * α.re + π * c := by
      have e0 : (π : ℂ) * z = ((a : ℝ) : ℂ) * α + ((π * c : ℝ) : ℂ) := by
        rw [hz]; push_cast; field_simp; ring
      rw [e0, add_re, re_ofReal_mul, ofReal_re]
    rcases (add_nonneg (mul_nonneg ha hα.le) (mul_nonneg Real.pi_pos.le hc)).lt_or_eq with h | h
    · exact n60e_cosh_ne_zero (by rw [e]; exact h)
    · have ha0 : a = 0 := by nlinarith [mul_nonneg Real.pi_pos.le hc, mul_nonneg ha hα.le]
      have hc0 : c = 0 := by nlinarith [mul_nonneg Real.pi_pos.le hc, mul_nonneg ha hα.le,
        Real.pi_pos]
      rw [hz, ha0, hc0]
      simp
  unfold n60e_f
  fun_prop (disch := assumption)

/-- `K(α) = (π/α)·N₂(−1/u)/√2` with `u = iα/π`: the ray of `K` turned to `w > 0`. -/
theorem n60e_K_eq (hα : 0 < α.re) :
    n60e_K α = π / α * (n55b_N2 (-1 / (I * α / π)) / (√2 : ℝ)) := by
  have hα0 : α ≠ 0 := fun h ↦ by rw [h, zero_re] at hα; exact lt_irrefl _ hα
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨κ, L, R₀, hκ, hb⟩ := n60e_f_bound hα
  have h := (ray_rotate_of_sector_bound (f := n60e_f α) (g := 0) (v := α / π) (w := 1)
    (fun a ha c hc ↦ n60e_f_diff hα a ha c hc) hκ hb).2.2
  have e1 : ∀ r : ℝ, n60e_f α (0 + r * (α / π)) * (α / π) =
      α / π * (cexp (-(α * (r : ℂ) ^ 2 / 2)) * cosh (α * r / 2) / cosh (α * r)) := by
    intro r
    simp only [zero_add, n60e_f]
    have ea : -((π : ℂ) ^ 2 * ((r : ℂ) * (α / π)) ^ 2 / (2 * α)) = -(α * (r : ℂ) ^ 2 / 2) := by
      field_simp
    have eb : (π : ℂ) * ((r : ℂ) * (α / π)) / 2 = α * r / 2 := by field_simp
    have ec : (π : ℂ) * ((r : ℂ) * (α / π)) = α * r := by field_simp
    rw [ea, eb, ec]
    ring
  have e2 : ∀ r : ℝ, n60e_f α (0 + r * 1) * 1 =
      cexp (π * I * (-1 / (I * α / π)) * (r : ℂ) ^ 2 / 2) * cosh (π * r / 2) / cosh (π * r) := by
    intro r
    simp only [zero_add, mul_one, n60e_f]
    have ea : -((π : ℂ) ^ 2 * (r : ℂ) ^ 2 / (2 * α)) =
        π * I * (-1 / (I * α / π)) * (r : ℂ) ^ 2 / 2 := by
      field_simp
    rw [ea]
  simp only [e1, e2] at h
  rw [integral_const_mul] at h
  have hN : n55b_N2 (-1 / (I * α / π)) / (√2 : ℝ) =
      ∫ r in Ioi (0 : ℝ),
        cexp (π * I * (-1 / (I * α / π)) * (r : ℂ) ^ 2 / 2) * cosh (π * r / 2) / cosh (π * r) := by
    rw [n55b_N2]
    have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    field_simp
  rw [hN, ← h, n60e_K]
  field_simp

/-- **Lemma P11 (iii)** of v58: for `Re α > 0` and `u = iα/π`, `√(α/(2π))·K(α) = ½·N₂(u)`. -/
theorem n60e_lemmaP11_iii (hα : 0 < α.re) :
    (α / (2 * π)) ^ (1 / 2 : ℂ) * n60e_K α = 1 / 2 * n55b_N2 (I * α / π) := by
  have hα0 : α ≠ 0 := fun h ↦ by rw [h, zero_re] at hα; exact lt_irrefl _ hα
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hu : 0 < (I * α / π).im := by
    rw [show I * α / π = ((1 / π : ℝ) : ℂ) * (I * α) by push_cast; ring, im_ofReal_mul]
    simpa using mul_pos (one_div_pos.2 Real.pi_pos) hα
  rw [n55b_lemmaP11_ii hu, n60e_K_eq hα]
  set β : ℂ := α / π with hβ
  have hβ0 : β ≠ 0 := div_ne_zero hα0 hπ
  have hβre : 0 < β.re := by
    rw [hβ, show α / π = ((1 / π : ℝ) : ℂ) * α by push_cast; ring, re_ofReal_mul]
    exact mul_pos (one_div_pos.2 Real.pi_pos) hα
  have e1 : -I * (I * α / π) = β := by rw [hβ]; field_simp; rw [I_sq]; ring
  have e2 : α / (2 * π) = β * ((1 / 2 : ℝ) : ℂ) := by rw [hβ]; push_cast; ring
  have harg : β.arg + ((1 / 2 : ℝ) : ℂ).arg ∈ Ioc (-π) π := by
    rw [arg_ofReal_of_nonneg (by norm_num), add_zero]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  rw [e1, e2, mul_cpow harg]
  have hs : ((1 / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((√2 : ℝ))⁻¹ : ℝ) := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← ofReal_cpow (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num)]
    norm_num
  have hcp : β ^ (1 / 2 : ℂ) * β⁻¹ = β ^ (-(1 / 2) : ℂ) := by
    rw [show (-(1 / 2) : ℂ) = 1 / 2 - 1 by norm_num, cpow_sub _ _ hβ0, cpow_one]
    exact (div_eq_mul_inv _ _).symm
  have hπα : (π : ℂ) / α = β⁻¹ := by rw [hβ, inv_div]
  set s : ℂ := ((√2 : ℝ) : ℂ) with hs2
  have hinv : s⁻¹ * s⁻¹ = 1 / 2 := by
    rw [← mul_inv, hs2, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [hs, hπα, ← hcp, ofReal_inv, ← hs2, div_eq_mul_inv (n55b_N2 _) s]
  linear_combination (β ^ (1 / 2 : ℂ) * β⁻¹ * n55b_N2 (-1 / (I * α / π))) * hinv

end MockTheta.N60
