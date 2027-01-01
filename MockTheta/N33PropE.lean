module

public import MockTheta.N33EGlobal
public import MockTheta.N27DThm20
import Mathlib.Tactic

/-!
# Proposition E of v30: `I`, `J` and `𝐒` on the cut plane `ℂ \ (−∞, 0]`

* `n33_gI`, `n33_gJ`: the integrands of `I(u)`, `J(u)` along `e^{−iδ}ℝ`: `g_u(y)` with `1/Φ_b`
  by the product at the modulus `x` (`Im x > 0`), at the modulus `1/x` (`Im x < 0`,
  `Φ_b = Φ_{1/b}`), and by its continuation `Ψ` built from Faddeev's integral (`x > 0`);
  integrable for every admissible `δ` (`n33_integrable`);
* `n33_S`: the matrix `𝐒(a, x)` of v30 with `I`, `J` the functions of `MockTheta.N33EGlobal` and
  `P = 2^{−1/2}q^{−1/6}p^{−1/24}/b`; holomorphic in `(a, x)` on `ℂ × (ℂ \ (−∞, 0])`, equal to
  `n27_d_S` above the axis, with `det 𝐒` given by the closed form of Theorem 20 on the whole cut
  plane (identity theorem), hence invertible;
* `n33_propE`: **Proposition E of v30**.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric Matrix
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic QSeries.Modular MockTheta.N21 MockTheta.N27 MockTheta.N28
  MockTheta.N29

/-! ### The integrands -/

/-- The integrand of `I(u)` along `e^{−iδ}ℝ` (times `e^{−iδ}`), `y = r·e^{−iδ}`. -/
def n33_gI (δ : ℝ) (x u : ℂ) (r : ℝ) : ℂ :=
  if 0 < x.im then n21_g x u (r * cexp (-(δ * I))) * cexp (-(δ * I))
  else if x.im < 0 then n21_g x⁻¹ u (r * cexp (-(δ * I))) * cexp (-(δ * I))
  else n29_gI x (n29_c x) δ u r * 1

/-- The integrand of `J(u)` along `e^{−iδ}ℝ` (times `e^{−iδ}`); the kernel is
`1/(1 + e^{2πy/b})`. -/
def n33_gJ (δ : ℝ) (x u : ℂ) (r : ℝ) : ℂ :=
  if 0 < x.im then
    n21_g x u (r * cexp (-(δ * I))) / (1 + n21_w x (r * cexp (-(δ * I)))) * cexp (-(δ * I))
  else if x.im < 0 then
    n21_g x⁻¹ u (cexp (-(δ * I)) * (r + (0 : ℝ) * I)) /
      (1 + cexp (2 * π * z9_b x⁻¹ * (cexp (-(δ * I)) * (r + (0 : ℝ) * I))) / 1) *
        cexp (-(δ * I))
  else n29_gI x (n29_c x) δ u r * n29_ker x δ r

lemma n33_FI_int (δ : ℝ) (x u : ℂ) : n29_FI δ x u = ∫ r, n33_gI δ x u r := by
  unfold n29_FI n33_gI
  by_cases h1 : 0 < x.im
  · simp only [if_pos h1]; rfl
  · by_cases h2 : x.im < 0
    · simp only [if_neg h1, if_pos h2]; rfl
    · simp only [if_neg h1, if_neg h2]

lemma n33_FJ_int (δ : ℝ) (x u : ℂ) : n29_FJ δ x u = ∫ r, n33_gJ δ x u r := by
  unfold n29_FJ n33_gJ
  by_cases h1 : 0 < x.im
  · simp only [if_pos h1]; rfl
  · by_cases h2 : x.im < 0
    · simp only [if_neg h1, if_pos h2]; rfl
    · simp only [if_neg h1, if_neg h2]

lemma n33_integrable_real {a : ℝ} (h0 : 0 < a) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < π / 2) (u : ℂ) :
    Integrable (fun r ↦ n29_gI (a : ℂ) (n29_c (a : ℂ)) δ u r * 1) ∧
      Integrable (fun r ↦ n29_gI (a : ℂ) (n29_c (a : ℂ)) δ u r * n29_ker (a : ℂ) δ r) := by
  set e := cexp (-(δ * I))
  obtain ⟨hc, hc1, hca⟩ := n29_c_valid (n29_inv_re_real h0)
  obtain ⟨ρ, hρ, C, hC, K, hK, hb⟩ := n29_line_bound h0 hδ hδ2 hc hc1 hca
  obtain ⟨h1, h2, h3, h4⟩ := hb (a : ℂ) (mem_ball_self hρ)
  have hPc : Continuous (fun r : ℝ ↦ n29_Psi (a : ℂ) (n29_c (a : ℂ)) (r * e)) := by
    refine continuous_iff_continuousAt.2 fun r ↦ ?_
    exact (n29_continuousAt_Psi h1 hc hc1 h2 (n29_good_line h1 hδ (by linarith) r)).comp
      (f := fun r : ℝ ↦ ((a : ℂ), (r : ℂ) * e)) (x := r) (by fun_prop)
  have hden : ∀ r : ℝ, 1 + cexp (2 * π * (r * e) / z9_b (a : ℂ)) ≠ 0 := fun r h0' ↦ by
    have := (h4 r).2
    rw [h0', norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hK))
  have hkc : Continuous (fun r : ℝ ↦ n29_ker (a : ℂ) δ r) := by
    unfold n29_ker; exact Continuous.inv₀ (by fun_prop) hden
  have hkb : ∀ r, ‖n29_ker (a : ℂ) δ r‖ ≤ K := fun r ↦ by
    rw [n29_ker, norm_inv]
    calc _ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hK) (h4 r).2
      _ = K := inv_inv K
  have eq1 : ∀ r : ℝ, n29_gI (a : ℂ) (n29_c (a : ℂ)) δ u r * 1 =
      cexp (-(π * I * (0 + r * e) ^ 2) + 2 * π * u * (0 + r * e)) *
        (n29_Psi (a : ℂ) (n29_c (a : ℂ)) (r * e) * e) := fun r ↦ by
    rw [n29_gI, zero_add]; ring
  have eq2 : ∀ r : ℝ, n29_gI (a : ℂ) (n29_c (a : ℂ)) δ u r * n29_ker (a : ℂ) δ r =
      cexp (-(π * I * (0 + r * e) ^ 2) + 2 * π * u * (0 + r * e)) *
        (n29_Psi (a : ℂ) (n29_c (a : ℂ)) (r * e) * e * n29_ker (a : ℂ) δ r) := fun r ↦ by
    rw [n29_gI, zero_add]; ring
  constructor
  · refine (integrable_gaussLine
      (A := fun r : ℝ ↦ n29_Psi (a : ℂ) (n29_c (a : ℂ)) (r * e) * e) (C := C) (K := 0) hδ hδ2
      (hPc.mul continuous_const).aestronglyMeasurable fun r ↦ ?_).congr
      (Eventually.of_forall fun r ↦ (eq1 r).symm)
    rw [norm_mul, n33_norm_e, mul_one, zero_mul, Real.exp_zero, mul_one]; exact (h4 r).1
  · refine (integrable_gaussLine (A := fun r : ℝ ↦
      n29_Psi (a : ℂ) (n29_c (a : ℂ)) (r * e) * e * n29_ker (a : ℂ) δ r) (C := C * K) (K := 0)
      hδ hδ2
      ((hPc.mul continuous_const).mul hkc).aestronglyMeasurable fun r ↦ ?_).congr
      (Eventually.of_forall fun r ↦ (eq2 r).symm)
    rw [norm_mul, norm_mul, n33_norm_e, mul_one, zero_mul, Real.exp_zero, mul_one]
    exact mul_le_mul (h4 r).1 (hkb r) (norm_nonneg _) hC.le

/-- **Absolute convergence**: on the whole cut plane, for every admissible `δ`, the integrands
of `I(u)` and `J(u)` are integrable. -/
theorem n33_integrable {x : ℂ} (hx : x ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (u : ℂ) :
    Integrable (n33_gI δ x u) ∧ Integrable (n33_gJ δ x u) := by
  rcases lt_trichotomy x.im 0 with hi | hi | hi
  · obtain ⟨-, -, -, -, -, -, h⟩ := n33_lower hi hδ hδ'
    have e1 : ∀ r : ℝ, cexp (-(δ * I)) * (r + (0 : ℝ) * I) = r * cexp (-(δ * I)) := fun r ↦ by
      push_cast; ring
    have hI : n33_gI δ x u = fun r : ℝ ↦ n21_g x⁻¹ u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
      funext (r : ℝ); simp only [n33_gI, if_neg (not_lt.2 hi.le), if_pos hi]
    have hJ : n33_gJ δ x u = fun r : ℝ ↦ n21_g x⁻¹ u (r * cexp (-(δ * I))) /
        (1 + cexp (2 * π * z9_b x⁻¹ * (r * cexp (-(δ * I))))) * cexp (-(δ * I)) := by
      funext (r : ℝ); simp only [n33_gJ, if_neg (not_lt.2 hi.le), if_pos hi, e1, div_one]
    rw [hI, hJ]; exact h u
  · have h0 := n33_real_pos hx hi
    rw [n33_arg_b_real h0 hi, abs_zero, sub_zero] at hδ'
    have hI : n33_gI δ x u = fun r : ℝ ↦ n29_gI x (n29_c x) δ u r * 1 := by
      funext (r : ℝ); simp only [n33_gI, hi, lt_irrefl, if_false]
    have hJ : n33_gJ δ x u = fun r : ℝ ↦ n29_gI x (n29_c x) δ u r * n29_ker x δ r := by
      funext (r : ℝ); simp only [n33_gJ, hi, lt_irrefl, if_false]
    rw [hI, hJ, n29_real_of_im hi]; exact n33_integrable_real h0 hδ hδ' u
  · obtain ⟨-, -, -, -, -, -, h⟩ := n33_upper hi hδ hδ'
    have hI : n33_gI δ x u = fun r : ℝ ↦ n21_g x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
      funext (r : ℝ); simp only [n33_gI, if_pos hi]
    have hJ : n33_gJ δ x u = fun r : ℝ ↦ n21_g x u (r * cexp (-(δ * I))) /
        (1 + n21_w x (r * cexp (-(δ * I)))) * cexp (-(δ * I)) := by
      funext (r : ℝ); simp only [n33_gJ, if_pos hi]
    rw [hI, hJ]; exact h u

/-! ### The matrix `𝐒` on the cut plane -/

/-- `P = 2^{−1/2}·q^{−1/6}·p^{−1/24}/b` (v24 §2; `n21_m_P` above the axis). -/
def n33_P (x : ℂ) : ℂ := qOf (-x / 6) * qOf (1 / (48 * x)) / (((√2 : ℝ) : ℂ) * z9_b x)

/-- The prefactor `i·P·e^{−πia}`. -/
def n33_pre (x a : ℂ) : ℂ := I * n33_P x * cexp (-(π * I * a))

/-- `𝒥(a) = i·P·e^{−πia}·J(a/b)`. -/
def n33_cJ (x a : ℂ) : ℂ := n33_pre x a * n33_FJ x (a / z9_b x)

/-- `𝒾₀(a) = i·P·e^{−πia}·I(a/b)`. -/
def n33_i0 (x a : ℂ) : ℂ := n33_pre x a * n33_FI x (a / z9_b x)

/-- `𝒾₁(a) = i·P·e^{−πia}·I((a − 1)/b)`. -/
def n33_i1 (x a : ℂ) : ℂ := n33_pre x a * n33_FI x ((a - 1) / z9_b x)

/-- `𝐒(a, x) = [1, 𝒥(a), 𝒥(a+x); 0, 𝒾₀(a), 𝒾₀(a+x); 0, 𝒾₁(a), 𝒾₁(a+x)]` on the cut plane. -/
def n33_S (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, n33_cJ x a, n33_cJ x (a + x);
    0, n33_i0 x a, n33_i0 x (a + x);
    0, n33_i1 x a, n33_i1 x (a + x)]

/-- The closed form `−(i/(2x))·q^{−7/6}·p^{7/12}·e^{−3πia + πia/x − πia²/x}` of `det 𝐒`. -/
def n33_detS (x a : ℂ) : ℂ :=
  -(I / (2 * x)) * qOf (-(7 * x / 6)) * qOf (7 / 12 * (-1 / x) / 2) *
    cexp (-(3 * π * I * a) + π * I * a / x - π * I * a ^ 2 / x)

lemma n33_upper_eq {x : ℂ} (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n33_FI x u = n21_I x δ u ∧ n33_FJ x u = n21_J x δ u := by
  rw [n33_arg_b_upper hx] at hδ'
  obtain ⟨h1, h2⟩ := n33_eq (n33_upper_slit hx) hδ hδ' u
  simp only [n29_FI, n29_FJ, if_pos hx] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- Above the axis `𝐒` is the matrix `n27_d_S` of Theorem 20. -/
theorem n33_S_upper {x : ℂ} (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) : n33_S x a = n27_d_S x δ a := by
  have hP : n33_P x = n21_P x := (n21_m_P hx).symm
  have hpre : ∀ a, n33_pre x a = n27_d_pre x a := fun a ↦ by rw [n33_pre, n27_d_pre, hP]
  have h1 : ∀ a, n33_cJ x a = n27_d_cJ x δ a := fun a ↦ by
    rw [n33_cJ, n27_d_cJ, hpre, (n33_upper_eq hx hδ hδ' _).2]
  have h2 : ∀ a, n33_i0 x a = n27_d_i0 x δ a := fun a ↦ by
    rw [n33_i0, n27_d_i0, hpre, (n33_upper_eq hx hδ hδ' _).1]
  have h3 : ∀ a, n33_i1 x a = n27_d_i1 x δ a := fun a ↦ by
    rw [n33_i1, n27_d_i1, hpre, (n33_upper_eq hx hδ hδ' _).1]
  simp only [n33_S, n27_d_S, h1, h2, h3]

lemma n33_det_S (x a : ℂ) :
    (n33_S x a).det = n33_i0 x a * n33_i1 x (a + x) - n33_i0 x (a + x) * n33_i1 x a := by
  simp [n33_S, Matrix.det_fin_three]

lemma n33_slit_ne {x : ℂ} (hx : x ∈ slitPlane) : x ≠ 0 := slitPlane_ne_zero hx

lemma n33_differentiableAt_P {x : ℂ} (hx : x ∈ slitPlane) : DifferentiableAt ℂ n33_P x := by
  have hx0 := n33_slit_ne hx
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hq2 : DifferentiableAt ℂ (fun x : ℂ ↦ qOf (1 / (48 * x))) x := by
    unfold qOf
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).div
      ((differentiableAt_const _).mul differentiableAt_id) (by simpa using hx0))).cexp
  have hq1 : DifferentiableAt ℂ (fun x : ℂ ↦ qOf (-x / 6)) x := by unfold qOf; fun_prop
  exact (hq1.mul hq2).div ((differentiableAt_const _).mul (n33_differentiableAt_b hx))
    (mul_ne_zero h2 (n33_b_ne hx))

lemma n33_differentiableOn_pre :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_pre p.2 p.1) (univ ×ˢ slitPlane) := by
  rintro ⟨a, x⟩ ⟨-, hx⟩
  have hP := (n33_differentiableAt_P hx).comp (a, x) (differentiableAt_snd (p := (a, x)))
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold n33_pre
  exact ((differentiableAt_const _).mul hP).mul (by fun_prop)

/-- The entries `pre(x, a + kx)·F(x, (a + kx − s)/b)` are holomorphic in `(a, x)`. -/
lemma n33_differentiableOn_entry {F : ℂ → ℂ → ℂ}
    (hF : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2) (slitPlane ×ˢ univ)) (k s : ℂ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_pre p.2 (p.1 + k * p.2) *
      F p.2 ((p.1 + k * p.2 - s) / z9_b p.2)) (univ ×ˢ slitPlane) := by
  rintro ⟨a, x⟩ ⟨-, hx⟩
  have hn : univ ×ˢ slitPlane ∈ 𝓝 (a, x) := (isOpen_univ.prod isOpen_slitPlane).mem_nhds
    ⟨mem_univ _, hx⟩
  have hpre : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_pre p.2 (p.1 + k * p.2)) (a, x) := by
    have h := n33_differentiableOn_pre.differentiableAt (x := (a + k * x, x))
      ((isOpen_univ.prod isOpen_slitPlane).mem_nhds ⟨mem_univ _, hx⟩)
    exact h.comp (a, x) (f := fun p : ℂ × ℂ ↦ (p.1 + k * p.2, p.2)) (by fun_prop)
  have hbp : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_b p.2) (a, x) :=
    (n33_differentiableAt_b hx).comp (a, x) (differentiableAt_snd (p := (a, x)))
  have hnum : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1 + k * p.2 - s) (a, x) := by fun_prop
  have hq : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (p.1 + k * p.2 - s) / z9_b p.2) (a, x) :=
    (hnum.mul (hbp.inv (n33_b_ne hx))).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply])
  have hin : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (p.2, (p.1 + k * p.2 - s) / z9_b p.2)) (a, x) :=
    differentiableAt_snd.prodMk hq
  have hF' := (hF.differentiableAt (x := (x, (a + k * x - s) / z9_b x))
    ((isOpen_slitPlane.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)).comp (a, x) hin
  exact (hpre.mul hF').differentiableWithinAt

/-- **`𝐒` is holomorphic** in `(a, x)` on `ℂ × (ℂ \ (−∞, 0])`, entry by entry. -/
theorem n33_S_holo (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_S p.2 p.1 i j) (univ ×ˢ slitPlane) := by
  obtain ⟨hI, hJ⟩ := n33_holo
  have e0 := n33_differentiableOn_entry hI 0 0
  have e1 := n33_differentiableOn_entry hI 1 0
  have e2 := n33_differentiableOn_entry hI 0 1
  have e3 := n33_differentiableOn_entry hI 1 1
  have e4 := n33_differentiableOn_entry hJ 0 0
  have e5 := n33_differentiableOn_entry hJ 1 0
  simp only [zero_mul, add_zero, sub_zero, one_mul] at e0 e1 e2 e3 e4 e5
  fin_cases i <;> fin_cases j <;>
    simp only [n33_S, n33_cJ, n33_i0, n33_i1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.head_fin_const, Matrix.tail_cons]
  all_goals first
    | exact differentiableOn_const _
    | assumption

lemma n33_detS_ne {x : ℂ} (hx : x ≠ 0) (a : ℂ) : n33_detS x a ≠ 0 := by
  unfold n33_detS
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (qOf_ne_zero _)) (qOf_ne_zero _))
    (Complex.exp_ne_zero _)
  exact neg_ne_zero.2 (div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero hx))

lemma n33_differentiableOn_detS (a : ℂ) :
    DifferentiableOn ℂ (fun x ↦ n33_detS x a) slitPlane := by
  intro x hx
  have hx0 := n33_slit_ne hx
  have hi : DifferentiableAt ℂ (fun x : ℂ ↦ x⁻¹) x := differentiableAt_inv hx0
  have e : (fun x ↦ n33_detS x a) = fun x : ℂ ↦ -(I / 2 * x⁻¹) * qOf (-(7 * x / 6)) *
      qOf (7 / 12 * (-1 * x⁻¹) / 2) *
        cexp (-(3 * π * I * a) + π * I * a * x⁻¹ - π * I * a ^ 2 * x⁻¹) := by
    funext x; unfold n33_detS; congr 2 <;> ring_nf
  rw [e]; unfold qOf
  exact DifferentiableAt.differentiableWithinAt (by fun_prop)

lemma n33_isPreconnected_slit : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- **`det 𝐒` on the cut plane**: the closed form of Theorem 20 holds for all
`x ∈ ℂ \ (−∞, 0]` (identity theorem from `Im x > 0`). -/
theorem n33_det_S_eq {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) : (n33_S x a).det = n33_detS x a := by
  have hf : DifferentiableOn ℂ (fun x ↦ (n33_S x a).det) slitPlane := by
    have h := fun i j ↦ (n33_S_holo i j).comp (f := fun x : ℂ ↦ (a, x))
      (by fun_prop) (fun x hx ↦ ⟨mem_univ _, hx⟩)
    simp only [Function.comp_def] at h
    simp only [Matrix.det_fin_three]
    fun_prop (disch := assumption)
  have hev : (fun x ↦ (n33_S x a).det) =ᶠ[𝓝 I] fun x ↦ n33_detS x a := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
      (show (0 : ℝ) < I.im by simp)] with x (hx : 0 < x.im)
    have hδ := n33_d0_adm (n33_upper_slit hx)
    rw [← n33_arg_b_upper hx] at hδ
    rw [n33_S_upper hx hδ.1 hδ.2 a]
    exact (n27_theorem20 hx hδ.1 hδ.2 a).2.2.2.2
  exact (hf.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_eventuallyEq
    ((n33_differentiableOn_detS a).analyticOnNhd isOpen_slitPlane) n33_isPreconnected_slit
    (Or.inr (by simp)) hev hx

/-- **Proposition E of v30.** For every `u ∈ ℂ` and every admissible `δ₀`
(`0 < δ₀ < π/2 − |arg b|`, `b = √x`) the integrals
`I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy` and `J(u) = ∫ e^{−πiy² + 2πuy}/(Φ_b(y)(1 + e^{2πy/b})) dy`
along `e^{−iδ₀}ℝ` converge absolutely, do not depend on `δ₀`, and are holomorphic in `(u, x)` on
`ℂ × (ℂ \ (−∞, 0])`. For `Im x > 0` they are the integrals of v12. Hence `𝐒(a, x)` is
holomorphic in `(a, x)` for `x ∈ ℂ \ (−∞, 0]`, and `det 𝐒` is given by the formula of Theorem 20
there; in particular `𝐒` is invertible.

Scope: the whole proposition. The cut plane is `slitPlane`. The integrands (times `e^{−iδ₀}`, in
the parameter `r` of `y = r·e^{−iδ₀}`) are `n33_gI`, `n33_gJ`: `1/Φ_b` is the product formula at
the modulus `x` for `Im x > 0` (`n21_I`, `n21_J`), at the modulus `1/x` for `Im x < 0` (`Φ_b =
Φ_{1/b}` there, v16 Lemma Φ (i); the integrals are `n21_I x⁻¹ δ₀ u` and `n28_Jline x 1 δ₀ 0 u`),
and for `x > 0` its continuation `Ψ` from Faddeev's integral (`n29_Psi`); "absolutely
convergent" is `Integrable`. `I`, `J` are `n33_FI`, `n33_FJ` (the integrals at
`δ₀ = (π/2 − |arg b|)/2`; every admissible line gives the same value). `𝐒` is `n33_S`, built from
them with `P = 2^{−1/2}q^{−1/6}p^{−1/24}/b` as in v24; above the axis it is the matrix
`n27_d_S` of Theorem 20 (for every admissible `δ₀`); holomorphy of `𝐒` is stated entrywise in
`(a, x)`; invertibility is `IsUnit`.
[formalises: v30 Proposition E] -/
theorem n33_propE :
    (∀ x u : ℂ, ∀ δ₀ : ℝ, x ∈ slitPlane → 0 < δ₀ → δ₀ < π / 2 - |arg (z9_b x)| →
      Integrable (n33_gI δ₀ x u) ∧ Integrable (n33_gJ δ₀ x u) ∧
        ∫ r, n33_gI δ₀ x u r = n33_FI x u ∧ ∫ r, n33_gJ δ₀ x u r = n33_FJ x u) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (slitPlane ×ˢ univ) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_FJ p.1 p.2) (slitPlane ×ˢ univ) ∧
    (∀ x u : ℂ, ∀ δ₀ : ℝ, 0 < x.im → 0 < δ₀ → δ₀ < π / 2 - arg (z9_b x) →
      n33_FI x u = n21_I x δ₀ u ∧ n33_FJ x u = n21_J x δ₀ u) ∧
    (∀ i j : Fin 3,
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_S p.2 p.1 i j) (univ ×ˢ slitPlane)) ∧
    (∀ x a : ℂ, ∀ δ₀ : ℝ, 0 < x.im → 0 < δ₀ → δ₀ < π / 2 - arg (z9_b x) →
      n33_S x a = n27_d_S x δ₀ a) ∧
    (∀ x a : ℂ, x ∈ slitPlane →
      (n33_S x a).det = n33_i0 x a * n33_i1 x (a + x) - n33_i0 x (a + x) * n33_i1 x a ∧
      (n33_S x a).det = -(I / (2 * x)) * qOf (-(7 * x / 6)) * qOf (7 / 12 * (-1 / x) / 2) *
        cexp (-(3 * π * I * a) + π * I * a / x - π * I * a ^ 2 / x) ∧
      IsUnit (n33_S x a)) := by
  refine ⟨fun x u δ₀ hx h1 h2 ↦ ?_, n33_holo.1, n33_holo.2,
    fun x u δ₀ hx h1 h2 ↦ n33_upper_eq hx h1 h2 u, n33_S_holo,
    fun x a δ₀ hx h1 h2 ↦ n33_S_upper hx h1 h2 a, fun x a hx ↦ ?_⟩
  · obtain ⟨hI, hJ⟩ := n33_integrable hx h1 h2 u
    obtain ⟨e1, e2⟩ := n33_eq hx h1 h2 u
    exact ⟨hI, hJ, (n33_FI_int δ₀ x u).symm.trans e1, (n33_FJ_int δ₀ x u).symm.trans e2⟩
  · have hd := n33_det_S_eq hx a
    refine ⟨n33_det_S x a, hd, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, hd]
    exact isUnit_iff_ne_zero.2 (n33_detS_ne (n33_slit_ne hx) a)

end MockTheta.N33
