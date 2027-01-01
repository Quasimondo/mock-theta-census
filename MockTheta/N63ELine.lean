module

public import MockTheta.N63EPsi
public import MockTheta.N51GrowContour
import Mathlib.Tactic

/-!
# The kernel integrals at real `x` on the lines `ℓ_θ = e^{−iθ}ℝ`, `0 < θ ≤ 45°`

Real `0 < x ≤ ¼`, `X = 1/x`, `b = √x`, `f_m = N53.n53_p345_f x m` (any real `m`) and

  `F_m(w) = f_m(w)/(1 + e^{Xw})`  (`n63_e_F x m w`).

* `n63_e_J_line`: `J(m/b) = ∫_L F_m(w) dw` along `L = e^{−iδ}ℝ` (`J = n29_FJ δ x`, the substitution
  `w = 2πby` in the definition, as in v256 Lemma P345);
* `n63_e_JmI_line`: `J(a/b) − I(a/b) = −∫_L F_{a+1}(w) dw` (v256 Lemma P345,
  `f_a(w)·σ(Xw) = F_{a+1}(w)`);
* `n63_e_rotate`: for `0 < δ, θ ≤ π/4` the line integrals of `F_m` along `ℓ_δ` and `ℓ_θ` converge
  absolutely and agree (the two halves rotated with `ray_rotate_of_sector_bound_exp`; on the
  sectors `|F_m(w)| ≤ C·e^{−|w|}` far out by `n63_e_f_bound` and the quadratic part of `Im G₀`).
-/

@[expose] public section

open Complex Set MeasureTheory Filter QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N50
  MockTheta.N51 MockTheta.N53

/-- `F_m(w) = f_m(w)/(1 + e^{Xw})`, `X = 1/x`. -/
def n63_e_F (x m : ℝ) (w : ℂ) : ℂ :=
  n53_p345_f x m w * (1 + cexp (((x⁻¹ : ℝ) : ℂ) * w))⁻¹

/-! ### The kernel integrals as line integrals in `w` -/

lemma n63_e_pt {x : ℝ} (hx : 0 < x) (δ m r : ℝ) (k : ℂ → ℂ) :
    n53_p345_f x m ((2 * π * Real.sqrt x * r : ℝ) * cexp (-(δ * I))) *
        k (((x⁻¹ : ℝ) : ℂ) * ((2 * π * Real.sqrt x * r : ℝ) * cexp (-(δ * I)))) *
        cexp (-(δ * I)) =
      (2 * π * Real.sqrt x)⁻¹ * (n29_gI x (n29_c x) δ (m / z9_b x) r *
        k (2 * π * (r * cexp (-(δ * I))) / z9_b x)) := by
  have hb := n29_b_real hx
  have hβ : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hβ0 : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hβ2 : (Real.sqrt x : ℂ) ^ 2 = x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
  rw [n53_p345_f, n29_gI, hb]
  generalize cexp (-(δ * I)) = e
  have h1 : ((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e / (2 * π * (Real.sqrt x : ℂ)) = r * e := by
    push_cast; field_simp
  have h2 : ((x⁻¹ : ℝ) : ℂ) * (((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e) =
      2 * π * (r * e) / (Real.sqrt x : ℂ) := by
    push_cast; field_simp; rw [hβ2]
  have h3 : (-((((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e) ^ 2 / 2) -
      2 * π * I * m * (((2 * π * Real.sqrt x * r : ℝ) : ℂ) * e)) / (-2 * π * I * x) =
      -(π * I * (r * e) ^ 2) + 2 * π * (m / (Real.sqrt x : ℂ)) * (r * e) := by
    push_cast
    field_simp
    rw [← hβ2]
    ring_nf
    rw [I_sq]
    ring
  rw [h1, h2, h3]
  push_cast
  ring

/-- A line integral `∫ G(r·e) dr` in the variable `w = 2πb·r·e`. -/
lemma n63_e_subst {x δ : ℝ} (hx : 0 < x) (m : ℝ) (k : ℂ → ℂ) :
    ∫ r : ℝ, n29_gI x (n29_c x) δ (m / z9_b x) r * k (2 * π * (r * cexp (-(δ * I))) / z9_b x) =
      ∫ s : ℝ, n53_p345_f x m (s * cexp (-(δ * I))) *
        k (((x⁻¹ : ℝ) : ℂ) * (s * cexp (-(δ * I)))) * cexp (-(δ * I)) := by
  have hβ : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hpi := Real.pi_pos
  have hk : 0 < 2 * π * Real.sqrt x := by positivity
  set G : ℝ → ℂ := fun s ↦ n53_p345_f x m (s * cexp (-(δ * I))) *
    k (((x⁻¹ : ℝ) : ℂ) * (s * cexp (-(δ * I)))) * cexp (-(δ * I)) with hG
  have hc := Measure.integral_comp_mul_left G (2 * π * Real.sqrt x)
  have hpt : ∀ r : ℝ, G (2 * π * Real.sqrt x * r) = (2 * π * Real.sqrt x)⁻¹ *
      (n29_gI x (n29_c x) δ (m / z9_b x) r * k (2 * π * (r * cexp (-(δ * I))) / z9_b x)) :=
    fun r ↦ by
      simp only [hG]
      have := n63_e_pt hx δ m r k
      push_cast at this ⊢
      rw [← this]
  simp only [hpt] at hc
  rw [integral_const_mul, abs_of_pos (inv_pos.2 hk)] at hc
  have hk' : ((2 * π * Real.sqrt x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Complex.real_smul] at hc
  have hc' : ((2 * π * Real.sqrt x : ℝ) : ℂ)⁻¹ * ∫ r, n29_gI x (n29_c x) δ (m / z9_b x) r *
      k (2 * π * (r * cexp (-(δ * I))) / z9_b x) =
      ((2 * π * Real.sqrt x : ℝ) : ℂ)⁻¹ * ∫ s, G s := by
    rw [← Complex.ofReal_inv]
    push_cast at hc ⊢
    exact hc
  exact mul_right_injective₀ (inv_ne_zero hk') hc'

/-- `J(m/b) = ∫_L F_m(w) dw` along `L = e^{−iδ}ℝ` (`w = s·e^{−iδ}`), every real `m`. -/
theorem n63_e_J_line {x δ : ℝ} (hx : 0 < x) (m : ℝ) :
    n29_FJ δ x (m / z9_b x) =
      ∫ s : ℝ, n63_e_F x m (s * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  have hFJ : n29_FJ δ x (m / z9_b x) =
      ∫ r, n29_gI x (n29_c x) δ (m / z9_b x) r * n29_ker x δ r := by
    unfold n29_FJ; simp
  rw [hFJ]
  have := n63_e_subst (δ := δ) hx m (fun s ↦ (1 + cexp s)⁻¹)
  simp only [n29_ker] at this ⊢
  rw [this]
  rfl

/-- `f_a(w)·σ(Xw) = F_{a+1}(w)`. -/
lemma n63_e_f_sigma {x : ℝ} (hx : 0 < x) (a : ℝ) (w : ℂ) :
    n53_p345_f x a w * N45.n45_sigma (((x⁻¹ : ℝ) : ℂ) * w) = n63_e_F x (a + 1) w := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : (-(w ^ 2 / 2) - 2 * π * I * ((a + 1 : ℝ) : ℂ) * w) / (-2 * π * I * x) =
      (-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x) + ((x⁻¹ : ℝ) : ℂ) * w := by
    push_cast; field_simp; ring
  rw [n63_e_F, n53_p345_f, n53_p345_f, e, Complex.exp_add, N45.n45_sigma]
  ring

/-- **v256 Lemma P345 with `F`**: `J(a/b) − I(a/b) = −∫_L F_{a+1}(w) dw`. -/
theorem n63_e_JmI_line {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (a : ℝ) :
    n29_FJ δ x (a / z9_b x) - n29_FI δ x (a / z9_b x) =
      -∫ s : ℝ, n63_e_F x (a + 1) (s * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  rw [n53_p345_w hx hδ0 hδ a]
  simp only [n63_e_f_sigma hx]

/-! ### Holomorphy -/

lemma n63_e_one_add_exp_ne {s : ℂ} (h : s.re ≠ 0 ∨ s = 0) : 1 + cexp s ≠ 0 := by
  intro h0
  rcases h with h | h
  · have : ‖cexp s‖ = 1 := by
      rw [show cexp s = -1 by linear_combination h0, norm_neg, norm_one]
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at this
    exact h this
  · rw [h, Complex.exp_zero] at h0; norm_num at h0

lemma n63_e_F_diff {x : ℝ} (hx : 0 < x) (m : ℝ) {w : ℂ} (hw : 0 < w.re ∨ -π < w.im)
    (hk : 1 + cexp (((x⁻¹ : ℝ) : ℂ) * w) ≠ 0) : DifferentiableAt ℂ (n63_e_F x m) w := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  obtain ⟨hc, hc1, hcx⟩ := n29_c_valid (n29_inv_re_real hx)
  have hP : DifferentiableAt ℂ (fun y ↦ n29_Psi (x : ℂ) (n29_c x) y) (w / (2 * π * z9_b x)) :=
    (n29_differentiableAt_Psi hx' hc hc1 hcx (n51_gc_good hx hw)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hd : DifferentiableAt ℂ (fun w ↦ w / (2 * π * z9_b (x : ℂ))) w := by fun_prop
  have h2 := hP.comp w hd
  have hK : DifferentiableAt ℂ (fun w ↦ (1 + cexp (((x⁻¹ : ℝ) : ℂ) * w))⁻¹) w :=
    (by fun_prop : DifferentiableAt ℂ (fun w ↦ 1 + cexp (((x⁻¹ : ℝ) : ℂ) * w)) w).inv hk
  unfold n63_e_F n53_p345_f
  exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * π * z9_b x)⁻¹ *
    cexp ((-(w ^ 2 / 2) - 2 * π * I * m * w) / (-2 * π * I * x))) w).mul h2).mul hK

/-! ### The sectors -/

lemma n63_e_u_re (φ : ℝ) : (cexp (-(φ * I))).re = Real.cos φ := n46_u_re φ
lemma n63_e_u_im (φ : ℝ) : (cexp (-(φ * I))).im = -Real.sin φ := n46_u_im φ

/-- The point `y = a·e^{−iδ} + c·e^{−iθ}` of the right sector. -/
lemma n63_e_sector {δ θ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 4) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    let y : ℂ := a * cexp (-(δ * I)) + c * cexp (-(θ * I))
    √2 / 2 * (a + c) ≤ y.re ∧ min (Real.sin δ) (Real.sin θ) * (a + c) ≤ -y.im ∧
      -y.im ≤ y.re ∧ ‖y‖ ≤ a + c := by
  intro y
  have hre : y.re = a * Real.cos δ + c * Real.cos θ := by
    simp only [y, Complex.add_re, Complex.re_ofReal_mul, n63_e_u_re]
  have him : y.im = -(a * Real.sin δ + c * Real.sin θ) := by
    simp only [y, Complex.add_im, Complex.im_ofReal_mul, n63_e_u_im]; ring
  have c1 := n46_cos_ge hδ0 hδ
  have c2 := n46_cos_ge hθ0 hθ
  have s1 := n46_sin_le_cos hδ0 hδ
  have s2 := n46_sin_le_cos hθ0 hθ
  have m1 := min_le_left (Real.sin δ) (Real.sin θ)
  have m2 := min_le_right (Real.sin δ) (Real.sin θ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre]; nlinarith
  · rw [him, neg_neg]; nlinarith
  · rw [him, hre, neg_neg]; nlinarith
  · calc ‖y‖ ≤ ‖(a : ℂ) * cexp (-(δ * I))‖ + ‖(c : ℂ) * cexp (-(θ * I))‖ := norm_add_le _ _
      _ = a + c := by
        rw [norm_mul, norm_mul, n29_norm_e, n29_norm_e, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hc, mul_one, mul_one]

lemma n63_e_imG0_right {y : ℂ} (hre : 0 < y.re) :
    -(2 * y.re * y.im) - π ^ 2 / 6 ≤ (n46_G0 y).im := by
  have hn : ‖-cexp (-y)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_one_iff.2 (by linarith)
  rw [n46_G0]
  simp only [not_le.2 hre, ↓reduceIte, Complex.sub_im, Complex.neg_im, Complex.ofReal_im]
  have h2 : (y ^ 2).im = 2 * y.re * y.im := by rw [pow_two, Complex.mul_im]; ring
  rw [h2]
  have := (Complex.im_le_norm _).trans (n46_norm_Li2_le hn)
  linarith

lemma n63_e_imG0_left {y : ℂ} (hre : y.re ≤ 0) :
    -(y.re * y.im) - π ^ 2 / 6 ≤ (n46_G0 y).im := by
  have hn : ‖-cexp y‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [n46_G0]
  simp only [hre, ↓reduceIte, Complex.add_im, Complex.div_ofNat_im, Complex.neg_im]
  have h2 : (y ^ 2).im = 2 * y.re * y.im := by rw [pow_two, Complex.mul_im]; ring
  rw [h2]
  have h3 := (Complex.abs_im_le_norm (V210.Li2 (-cexp y))).trans (n46_norm_Li2_le hn)
  have h4 := neg_abs_le (V210.Li2 (-cexp y)).im
  linarith

lemma n63_e_ker_le_one {s : ℂ} (h : Real.log 2 ≤ s.re) : ‖(1 + cexp s)⁻¹‖ ≤ 1 := by
  have h2 : 2 ≤ ‖cexp s‖ := by
    rw [Complex.norm_exp]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ _ := Real.exp_le_exp.2 h
  have : 1 ≤ ‖1 + cexp s‖ := by
    have := norm_sub_le (1 + cexp s) 1
    rw [add_sub_cancel_left, norm_one] at this; linarith
  rw [norm_inv]; exact inv_le_one_of_one_le₀ this

lemma n63_e_ker_le_two {s : ℂ} (h : s.re ≤ -Real.log 2) : ‖(1 + cexp s)⁻¹‖ ≤ 2 := by
  have h2 : ‖cexp s‖ ≤ 1 / 2 := by
    rw [Complex.norm_exp]
    calc Real.exp s.re ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 h
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have : 1 / 2 ≤ ‖1 + cexp s‖ := by
    have := norm_add_le (1 + cexp s) (-cexp s)
    rw [add_neg_cancel_right, norm_one, norm_neg] at this; linarith
  rw [norm_inv]
  calc ‖1 + cexp s‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) this
    _ = 2 := by norm_num

/-- The exponent bookkeeping of the sector bound. -/
lemma n63_e_F_le_of {x m q S : ℝ} (hx : 0 < x) (hq : 0 < q) {z : ℂ}
    (hf : ‖n53_p345_f x m z‖ ≤ (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) *
      Real.exp (2 + ‖z‖) * Real.exp ((m * z.re + n46_psi0 z) / x))
    (hk : ‖(1 + cexp (((x⁻¹ : ℝ) : ℂ) * z))⁻¹‖ ≤ 2) (hz : ‖z‖ ≤ S) (hm : m * z.re ≤ |m| * S)
    (hψ : n46_psi0 z ≤ -(q * S ^ 2) + π / 12) (hS : (2 * x + |m|) / q ≤ S) :
    ‖n63_e_F x m z‖ ≤ 2 * (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π + 2 + π / (12 * x)) *
      Real.exp (-S) := by
  have hpi := Real.pi_pos
  have hs := Real.sqrt_pos.2 hx
  have hS0 : 0 ≤ S := (norm_nonneg z).trans hz
  rw [n63_e_F, norm_mul]
  have hexp : 2 + ‖z‖ + (m * z.re + n46_psi0 z) / x ≤ 2 + π / (12 * x) - S := by
    have h1 : (2 * x + |m|) ≤ q * S := by rw [div_le_iff₀ hq] at hS; linarith
    have h2 : (m * z.re + n46_psi0 z) / x ≤ (|m| * S - q * S ^ 2 + π / 12) / x :=
      div_le_div_of_nonneg_right (by linarith) hx.le
    have h3 : (|m| * S - q * S ^ 2 + π / 12) / x = π / (12 * x) - (q * S - |m|) * S / x := by
      field_simp; ring
    have h4 : 2 * S ≤ (q * S - |m|) * S / x := by
      rw [le_div_iff₀ hx]; nlinarith
    linarith
  calc ‖n53_p345_f x m z‖ * ‖(1 + cexp (((x⁻¹ : ℝ) : ℂ) * z))⁻¹‖ ≤
      ((2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) * Real.exp (2 + ‖z‖) *
        Real.exp ((m * z.re + n46_psi0 z) / x)) * 2 := mul_le_mul hf hk (norm_nonneg _)
          (by positivity)
    _ = 2 * (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) *
        Real.exp (2 + ‖z‖ + (m * z.re + n46_psi0 z) / x) := by
          rw [Real.exp_add (2 + ‖z‖)]; ring
    _ ≤ 2 * (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π) * Real.exp (2 + π / (12 * x) - S) := by
          gcongr
    _ = _ := by
          rw [show 63 * π + 2 + π / (12 * x) = 63 * π + (2 + π / (12 * x)) by ring, Real.exp_add,
            show 2 + π / (12 * x) - S = (2 + π / (12 * x)) + (-S) by ring, Real.exp_add]
          ring

/-- From `−Im G₀ ≤ −μS²/2 + π²/6` to `ψ₀ ≤ −(μ/(4π))S² + π/12`. -/
lemma n63_e_psi_le {z : ℂ} {μ S : ℝ} (hμ : 0 ≤ μ)
    (h1 : -(n46_G0 z).im ≤ -(μ * S ^ 2) / 2 + π ^ 2 / 6) :
    n46_psi0 z ≤ -(μ / (4 * π) * S ^ 2) + π / 12 := by
  have hpi := Real.pi_pos
  rw [n46_psi0, div_le_iff₀ (by positivity)]
  have e : (-(μ / (4 * π) * S ^ 2) + π / 12) * (2 * π) = -(μ * S ^ 2) / 2 + π ^ 2 / 6 := by
    field_simp; ring
  linarith

/-- The constants of the sector bound. -/
def n63_e_q (δ θ : ℝ) : ℝ := min (Real.sin δ) (Real.sin θ) / (4 * π)

lemma n63_e_q_pos {δ θ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 4) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) :
    0 < n63_e_q δ θ :=
  div_pos (lt_min (n46_sin_pos hδ0 hδ) (n46_sin_pos hθ0 hθ)) (by positivity)

/-- **The sector bound** on the right sector `a·e^{−iδ} + c·e^{−iθ}` and on the left sector
`−a·e^{−iδ} − c·e^{−iθ}`. -/
theorem n63_e_sector_bound {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (m : ℝ) {δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ π / 4) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hS : 1 + (2 * x + |m|) / n63_e_q δ θ + 2 * x ≤ a + c) :
    ‖n63_e_F x m (0 + a * (ε * cexp (-(δ * I))) + c * (ε * cexp (-(θ * I))))‖ ≤
      2 * (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π + 2 + π / (12 * x)) *
        Real.exp (-(1 * (a + c))) := by
  rw [one_mul]
  have hpi := Real.pi_pos
  have hq := n63_e_q_pos hδ0 hδ hθ0 hθ
  obtain ⟨hre, him, hri, hn⟩ := n63_e_sector hδ0 hδ hθ0 hθ ha hc
  set y : ℂ := a * cexp (-(δ * I)) + c * cexp (-(θ * I)) with hy
  set S := a + c with hSdef
  set μ := min (Real.sin δ) (Real.sin θ) with hμ
  have hμ0 : 0 < μ := lt_min (n46_sin_pos hδ0 hδ) (n46_sin_pos hθ0 hθ)
  have hq' : n63_e_q δ θ = μ / (4 * π) := rfl
  have hqS : (2 * x + |m|) / n63_e_q δ θ ≤ S := by
    have : 0 ≤ (2 * x + |m|) / n63_e_q δ θ := by positivity
    linarith
  have hS1 : 1 ≤ S := by
    have : 0 ≤ (2 * x + |m|) / n63_e_q δ θ := by positivity
    linarith
  have hs2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hyre : 0 < y.re := by nlinarith
  have hlog : Real.log 2 ≤ x⁻¹ * y.re := by
    have hl := Real.log_two_lt_d9
    rw [← div_eq_inv_mul, le_div_iff₀ hx]
    nlinarith
  have hyim : y.im ≤ 0 := by have := mul_pos hμ0 (by linarith : (0 : ℝ) < S); linarith
  have hpsi_y : -(y.re * y.im) ≥ μ * S ^ 2 / 2 := by
    have hr2 : S / 2 ≤ y.re := by nlinarith
    have := mul_le_mul hr2 him (by positivity) hyre.le
    nlinarith
  rcases hε with h1 | h1
  · -- right sector
    have hz : (0 + a * (ε * cexp (-(δ * I))) + c * (ε * cexp (-(θ * I)))) = y := by
      rw [h1]; push_cast; ring
    rw [hz]
    refine n63_e_F_le_of hx hq (n63_e_f_bound hx hx4 m
      (Or.inr ⟨hyre, by linarith, Or.inr hri⟩)) ?_ hn ?_ ?_ hqS
    · refine (n63_e_ker_le_one ?_).trans (by norm_num)
      rw [Complex.re_ofReal_mul]; exact hlog
    · have h1 := (Complex.re_le_norm y).trans hn
      calc m * y.re ≤ |m| * y.re := mul_le_mul_of_nonneg_right (le_abs_self m) hyre.le
        _ ≤ |m| * S := mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
    · have hG := n63_e_imG0_right hyre
      rw [hq']
      exact n63_e_psi_le hμ0.le (by nlinarith)
  · -- left sector
    have hz : (0 + a * (ε * cexp (-(δ * I))) + c * (ε * cexp (-(θ * I)))) = -y := by
      rw [h1]; push_cast; ring
    rw [hz]
    have hre' : (-y).re ≤ 0 := by rw [Complex.neg_re]; linarith
    refine n63_e_F_le_of hx hq (n63_e_f_bound hx hx4 m
      (Or.inl ⟨hre', by rw [Complex.neg_im]; linarith⟩)) ?_ (by rwa [norm_neg]) ?_ ?_ hqS
    · refine n63_e_ker_le_two ?_
      rw [Complex.re_ofReal_mul, Complex.neg_re]; linarith
    · have h1 := (Complex.re_le_norm y).trans hn
      rw [Complex.neg_re]
      calc m * -y.re = -m * y.re := by ring
        _ ≤ |m| * y.re := mul_le_mul_of_nonneg_right (neg_le_abs m) hyre.le
        _ ≤ |m| * S := mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
    · have hG := n63_e_imG0_left hre'
      rw [Complex.neg_re, Complex.neg_im] at hG
      rw [hq']
      exact n63_e_psi_le hμ0.le (by nlinarith)

/-! ### Turning the line -/

lemma n63_e_line_integrable {f : ℂ → ℂ} {e : ℂ}
    (h1 : IntegrableOn (fun r : ℝ ↦ f (0 + r * e) * e) (Ioi 0))
    (h2 : IntegrableOn (fun r : ℝ ↦ f (0 + r * (-e)) * (-e)) (Ioi 0)) :
    Integrable (fun r : ℝ ↦ f (0 + r * e) * e) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  refine (integrableOn_Iic_of_comp_sub ?_).union h1
  have e' : ∀ r : ℝ, f (0 + ((0 - r : ℝ) : ℂ) * e) * e = -(f (0 + r * (-e)) * (-e)) := by
    intro r; rw [show (0 : ℂ) + ((0 - r : ℝ) : ℂ) * e = 0 + r * (-e) by push_cast; ring]; ring
  simp only [e']; exact h2.neg

/-- **Turning the line**: for real `0 < x ≤ ¼`, every real `m` and `0 < δ, θ ≤ π/4`, the integrals
of `F_m` along `ℓ_δ` and `ℓ_θ` converge absolutely and agree. -/
theorem n63_e_rotate {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (m : ℝ) {δ θ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ π / 4) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) :
    Integrable (fun r : ℝ ↦ n63_e_F x m (r * cexp (-(θ * I))) * cexp (-(θ * I))) ∧
    ∫ r : ℝ, n63_e_F x m (r * cexp (-(δ * I))) * cexp (-(δ * I)) =
      ∫ r : ℝ, n63_e_F x m (r * cexp (-(θ * I))) * cexp (-(θ * I)) := by
  have hpi := Real.pi_pos
  set R₀ := 1 + (2 * x + |m|) / n63_e_q δ θ + 2 * x
  set C := 2 * (2 * π * Real.sqrt x)⁻¹ * Real.exp (63 * π + 2 + π / (12 * x))
  have hdiff : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ (n63_e_F x m)
        (0 + a * (ε * cexp (-(δ * I))) + c * (ε * cexp (-(θ * I)))) := by
    intro ε hε a ha c hc
    obtain ⟨hre, him, hri, -⟩ := n63_e_sector hδ0 hδ hθ0 hθ ha hc
    set y : ℂ := a * cexp (-(δ * I)) + c * cexp (-(θ * I))
    have hs2 : 0 < √2 / 2 := by positivity
    have hyim : y.im ≤ 0 := by
      have := mul_nonneg (lt_min (n46_sin_pos hδ0 hδ) (n46_sin_pos hθ0 hθ)).le (add_nonneg ha hc)
      linarith
    rcases eq_or_lt_of_le (add_nonneg ha hc) with h0 | hpos
    · have ha0 : a = 0 := by linarith
      have hc0 : c = 0 := by linarith
      subst ha0 hc0
      simp only [ofReal_zero, zero_mul, add_zero]
      refine n63_e_F_diff hx m (Or.inr (by simp; linarith)) ?_
      exact n63_e_one_add_exp_ne (Or.inr (by simp))
    · have hyre : 0 < y.re := by nlinarith
      rcases hε with h1 | h1
      · have hz : (0 + a * (ε * cexp (-(δ * I))) + c * (ε * cexp (-(θ * I)))) = y := by
          rw [h1]; push_cast; ring
        rw [hz]
        refine n63_e_F_diff hx m (Or.inl hyre) (n63_e_one_add_exp_ne (Or.inl ?_))
        rw [Complex.re_ofReal_mul]; exact (mul_pos (inv_pos.2 hx) hyre).ne'
      · have hz : (0 + a * (ε * cexp (-(δ * I))) + c * (ε * cexp (-(θ * I)))) = -y := by
          rw [h1]; push_cast; ring
        rw [hz]
        refine n63_e_F_diff hx m (Or.inr (by rw [Complex.neg_im]; linarith))
          (n63_e_one_add_exp_ne (Or.inl ?_))
        rw [Complex.re_ofReal_mul, Complex.neg_re]
        exact (mul_neg_of_pos_of_neg (inv_pos.2 hx) (by linarith)).ne
  have rot : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      IntegrableOn (fun r : ℝ ↦ n63_e_F x m (0 + r * (ε * cexp (-(δ * I)))) *
        (ε * cexp (-(δ * I)))) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n63_e_F x m (0 + r * (ε * cexp (-(θ * I)))) *
        (ε * cexp (-(θ * I)))) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n63_e_F x m (0 + r * (ε * cexp (-(δ * I)))) * (ε * cexp (-(δ * I))) =
        ∫ r in Ioi (0 : ℝ), n63_e_F x m (0 + r * (ε * cexp (-(θ * I)))) *
          (ε * cexp (-(θ * I))) := fun ε hε ↦
    ray_rotate_of_sector_bound_exp (hdiff ε hε) one_pos (C := C) (R₀ := R₀)
      fun a c ha hc hS ↦ n63_e_sector_bound hx hx4 m hδ0 hδ hθ0 hθ ε hε ha hc hS
  obtain ⟨iδ1, iθ1, e1⟩ := rot 1 (Or.inl rfl)
  obtain ⟨iδ2, iθ2, e2⟩ := rot (-1) (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at iδ1 iθ1 e1 iδ2 iθ2 e2
  have Lδ := n63_e_line_integrable iδ1 iδ2
  have Lθ := n63_e_line_integrable iθ1 iθ2
  have sδ := integral_line_eq_rays Lδ
  have sθ := integral_line_eq_rays Lθ
  simp only [zero_add] at Lθ sδ sθ e1 e2
  refine ⟨Lθ, ?_⟩
  rw [sδ, sθ, e1, e2]

end MockTheta.N63
