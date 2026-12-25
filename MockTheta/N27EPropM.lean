module

public import MockTheta.N27EBasic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Proposition M of v65: the Mordell integral `h(w − ½; σ)` as two Appell-type sums

For `Im σ > 0` and `w` off the lattice `ℤ + ℤσ` (notation of `MockTheta.N27EBasic`):

  `h(w − ½) = −2i·q^{−1/8}·A(w)/Θ₀ + 2·q̃^{1/8}·(−iσ)^{−1/2}·e^{πi(w−½)²/σ}·B(w)/Θ₁`
  (`n27_propositionM`; the right side is `n27_e_F σ w`),

and the right side tends to `h(w₀ − ½)` at every point `w₀` (so it extends to the entire
function `h(· − ½)`).

The proof follows the text for the functional equations of the difference `D = h(· − ½) − F`
(Lemmas P20 (a), (b) and P21 (i), (ii)). For the removal of the poles it multiplies by the theta
function `ϑ(w) = j(e^{2πiw}; q)` (simple zeros on `ℤ + ℤσ`): `ϑ·F` is the entire function
`n27_e_N` (the numerators `alHat` of the Appell–Lerch sums, and Jacobi's imaginary transformation
`n27_e_jTheta_transform` for the poles of `B`), so `E = ϑ·D` is entire, with
`E(w + 1) = −E(w)` and `E(w + σ) = −q^{1/2}E(w)`. Then `e^{−πiw}E(w)` is entire, `1`-periodic and
changes sign under `w ↦ w + σ`, hence bounded, constant (Liouville) and zero. So `D = 0` off the
lattice. In this form the cancellation of the residues (Lemma P21 (iii) and (J′)) is not used:
it is a consequence.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Identities

variable {σ w : ℂ}

/-- The right side of Proposition M (v65 §2):
`F(w) = −2i·q^{−1/8}·A(w)/Θ₀ + 2·q̃^{1/8}·(−iσ)^{−1/2}·e^{πi(w−½)²/σ}·B(w)/Θ₁`. -/
def n27_e_F (σ w : ℂ) : ℂ :=
  -2 * I * n27_e_qp σ (-(1 / 8)) * n27_e_A σ w / n27_e_Th0 σ +
    2 * n27_e_qtp σ (1 / 8) * (-I * σ) ^ (-(1 / 2) : ℂ) * cexp (π * I * (w - 1 / 2) ^ 2 / σ) *
      n27_e_B σ w / n27_e_Th1 σ

/-- The theta function `ϑ(w) = j(e^{2πiw}; q)`, with simple zeros on `ℤ + ℤσ`. -/
def n27_e_th (σ w : ℂ) : ℂ := jTheta (cexp (2 * π * I * σ)) (cexp (2 * π * I * w))

/-- The factor `(−iσ)^{−1/2}e^{−πiz²/σ}`, `z = w − ½ − σ/2`, of Jacobi's imaginary
transformation of `ϑ`. -/
def n27_e_T (σ w : ℂ) : ℂ :=
  (-I * σ) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (w - 1 / 2 - σ / 2) ^ 2 / σ))

/-- The entire function `ϑ·F`. -/
def n27_e_N (σ w : ℂ) : ℂ :=
  -2 * I * n27_e_qp σ (-(1 / 8)) / n27_e_Th0 σ * cexp (π * I * w) *
      alHat (cexp (2 * π * I * σ)) (-1) (cexp (2 * π * I * w)) +
    2 * n27_e_qtp σ (1 / 8) * (-I * σ) ^ (-(1 / 2) : ℂ) / n27_e_Th1 σ *
      cexp (π * I * (w - 1 / 2) ^ 2 / σ) * cexp (π * I * w / σ) * n27_e_T σ w *
      alHat (n27_e_p σ ^ 2) (n27_e_p σ) (n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ))

/-- `E = ϑ·h(· − ½) − ϑ·F`, entire. -/
def n27_e_E (σ w : ℂ) : ℂ := n27_e_th σ w * n27_e_h σ (w - 1 / 2) - n27_e_N σ w

/-! ### `Θ₀`, `Θ₁` do not vanish -/

theorem n27_e_Th0_ne_zero (hσ : 0 < σ.im) : n27_e_Th0 σ ≠ 0 := by
  rw [n27_e_Th0_eq hσ]
  exact jTheta_ne_zero (Complex.exp_ne_zero _) (n27_e_norm_lt_one hσ) (by norm_num)
    (neg_one_ne_zpow two_ne_zero (n27_e_norm_lt_one hσ))

theorem n27_e_Th1_ne_zero (hσ : 0 < σ.im) : n27_e_Th1 σ ≠ 0 := by
  rw [n27_e_Th1_eq hσ]
  have hp0 := n27_e_p_ne_zero σ
  have hpn := norm_pos_iff.mpr hp0
  have hp := n27_e_p_norm hσ
  refine jTheta_ne_zero (pow_ne_zero 2 hp0) (n27_e_p_sq_norm hσ) hp0 fun k h ↦ ?_
  have h1 : ‖n27_e_p σ‖ ^ (1 : ℤ) = ‖n27_e_p σ‖ ^ (2 * k) := by
    rw [zpow_one, ← norm_zpow, zpow_mul, zpow_ofNat, ← h]
  have := zpow_right_injective₀ hpn hp.ne h1
  omega

/-! ### Holomorphy -/

theorem n27_e_th_differentiable (hσ : 0 < σ.im) : Differentiable ℂ (n27_e_th σ) := fun w ↦
  (differentiableAt_jTheta (n27_e_norm_lt_one hσ) (Complex.exp_ne_zero (2 * π * I * w))).comp w
    (f := fun w : ℂ ↦ cexp (2 * π * I * w)) (by fun_prop)

theorem n27_e_N_differentiable (hσ : 0 < σ.im) : Differentiable ℂ (n27_e_N σ) := by
  have hq0 : cexp (2 * π * I * σ) ≠ 0 := Complex.exp_ne_zero _
  have hP0 := n27_e_p_ne_zero σ
  have hA : Differentiable ℂ fun w ↦ alHat (cexp (2 * π * I * σ)) (-1) (cexp (2 * π * I * w)) :=
    fun w ↦ ((differentiableOn_alHat hq0 (n27_e_norm_lt_one hσ)
      (by norm_num : (-1 : ℂ) ≠ 0)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero (2 * π * I * w)))).comp w
      (f := fun w : ℂ ↦ cexp (2 * π * I * w)) (by fun_prop)
  have hB : Differentiable ℂ fun w ↦
      alHat (n27_e_p σ ^ 2) (n27_e_p σ) (n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ)) :=
    fun w ↦ ((differentiableOn_alHat (pow_ne_zero 2 hP0) (n27_e_p_sq_norm hσ) hP0).differentiableAt
      (isOpen_compl_singleton.mem_nhds (mul_ne_zero (pow_ne_zero 2 hP0)
        (Complex.exp_ne_zero (2 * π * I * w / σ))))).comp w
      (f := fun w : ℂ ↦ n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ)) (by fun_prop)
  unfold n27_e_N n27_e_T
  fun_prop

theorem n27_e_E_differentiable (hσ : 0 < σ.im) : Differentiable ℂ (n27_e_E σ) := by
  have hh : Differentiable ℂ fun w ↦ n27_e_h σ (w - 1 / 2) :=
    (differentiable_mordellH hσ).comp (differentiable_id.sub_const _)
  exact ((n27_e_th_differentiable hσ).mul hh).sub (n27_e_N_differentiable hσ)

/-! ### `ϑ·F = N` off the lattice -/

theorem n27_e_th_mul_F (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) :
    n27_e_th σ w * n27_e_F σ w = n27_e_N σ w := by
  have hq0 : cexp (2 * π * I * σ) ≠ 0 := Complex.exp_ne_zero _
  have hq := n27_e_norm_lt_one hσ
  have hP0 := n27_e_p_ne_zero σ
  have hu0 : cexp (2 * π * I * w) ≠ 0 := Complex.exp_ne_zero _
  have hv0 : cexp (2 * π * I * w / σ) ≠ 0 := Complex.exp_ne_zero _
  have hxz : ∀ k : ℤ, -cexp (2 * π * I * w) * -1 ≠ cexp (2 * π * I * σ) ^ k := fun k ↦ by
    rw [neg_mul_neg, mul_one]; exact n27_e_u_ne hw k
  have hA := alHat_eq hq0 hq (neg_ne_zero.2 hu0) (by norm_num : (-1 : ℂ) ≠ 0) hxz
  rw [neg_mul_neg, mul_one] at hA
  have hxz' : ∀ k : ℤ, n27_e_p σ * cexp (2 * π * I * w / σ) * n27_e_p σ ≠
      (n27_e_p σ ^ 2) ^ k := fun k ↦ by
    rw [show n27_e_p σ * cexp (2 * π * I * w / σ) * n27_e_p σ =
      n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ) by ring]
    exact n27_e_p2v_ne hσ hw k
  have hB := alHat_eq (pow_ne_zero 2 hP0) (n27_e_p_sq_norm hσ) (mul_ne_zero hP0 hv0) hP0 hxz'
  rw [show n27_e_p σ * cexp (2 * π * I * w / σ) * n27_e_p σ =
    n27_e_p σ ^ 2 * cexp (2 * π * I * w / σ) by ring] at hB
  have hT := n27_e_jTheta_transform hσ w
  rw [n27_e_th, n27_e_F, n27_e_N, n27_e_A_eq, n27_e_B_eq, hA, hB, n27_e_T, hT]
  ring

/-! ### The functional equations of `D = h(· − ½) − F` off the lattice -/

lemma n27_e_neg_cexp_add (x : ℂ) : -cexp x = cexp (x + π * I) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n27_e_neg_cexp_sub (x : ℂ) : -cexp x = cexp (x - π * I) := by
  rw [Complex.exp_sub, Complex.exp_pi_mul_I]; ring

lemma n27_e_I_mul_cexp (x : ℂ) : I * cexp x = cexp (π * I / 2 + x) := by
  rw [Complex.exp_add, show π * I / 2 = (π / 2 : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- Shift by `1`: `D(w + 1) = −D(w)` (Lemma P20 (a), Lemma P21 (i), (ii)). -/
theorem n27_e_D_add_one (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) :
    n27_e_h σ (w + 1 - 1 / 2) - n27_e_F σ (w + 1) =
      -(n27_e_h σ (w - 1 / 2) - n27_e_F σ w) := by
  have hs := n27_e_sigma_ne_zero hσ
  have h1 := n27_e_Th1_ne_zero hσ
  have hh := (n27_lemmaP20 hσ).1 (w - 1 / 2)
  rw [show w - 1 / 2 + 1 = w + 1 - 1 / 2 by ring, show w - 1 / 2 + 1 / 2 = w by ring] at hh
  rw [n27_e_F, n27_e_F, n27_e_A_add_one, n27_e_B_add_one hσ hw]
  have Y1 : cexp (π * I * (w + 1 - 1 / 2) ^ 2 / σ) =
      cexp (π * I * (w - 1 / 2) ^ 2 / σ) * cexp (π * I * w / σ) ^ 2 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have Y2 : cexp (-(π * I * w / σ)) = (cexp (π * I * w / σ))⁻¹ := by rw [Complex.exp_neg]
  have Y3 : cexp (-(2 * π * I * w / σ)) = (cexp (π * I * w / σ) ^ 2)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have Y4 : cexp (π * I * w ^ 2 / σ) =
      cexp (π * I * (w - 1 / 2) ^ 2 / σ) * cexp (π * I * w / σ) * n27_e_qtp σ (1 / 8) := by
    rw [n27_e_qtp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp; ring
  rw [Y4] at hh
  rw [Y1, Y2, Y3]
  have ha0 : cexp (π * I * w / σ) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * w / σ) = a at ha0 hh ⊢
  generalize cexp (π * I * (w - 1 / 2) ^ 2 / σ) = g at hh ⊢
  have hH : n27_e_h σ (w + 1 - 1 / 2) =
      2 * (-I * σ) ^ (-(1 / 2) : ℂ) * (g * a * n27_e_qtp σ (1 / 8)) - n27_e_h σ (w - 1 / 2) := by
    linear_combination hh
  rw [hH]
  generalize n27_e_qtp σ (1 / 8) = t
  generalize (-I * σ) ^ (-(1 / 2) : ℂ) = c
  field_simp
  ring

/-- Shift by `σ`: `D(w + σ) = e^{2πiw}q^{1/2}·D(w)` (Lemma P20 (b), Lemma P21 (i), (ii)). -/
theorem n27_e_D_add_sigma (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) :
    n27_e_h σ (w + σ - 1 / 2) - n27_e_F σ (w + σ) =
      cexp (2 * π * I * w) * n27_e_qp σ (1 / 2) * (n27_e_h σ (w - 1 / 2) - n27_e_F σ w) := by
  have hs := n27_e_sigma_ne_zero hσ
  have h0 := n27_e_Th0_ne_zero hσ
  have hb := (n27_lemmaP20 hσ).2.1 (w - 1 / 2)
  rw [show w - 1 / 2 + σ = w + σ - 1 / 2 by ring] at hb
  rw [n27_e_F, n27_e_F, n27_e_A_add_sigma hσ hw, n27_e_B_add_sigma hσ]
  have Z1 : cexp (2 * π * I * w) = cexp (π * I * w) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have Z2 : cexp (π * I * (w + σ - 1 / 2) ^ 2 / σ) =
      -(cexp (π * I * (w - 1 / 2) ^ 2 / σ) * cexp (π * I * w) ^ 2 * n27_e_qp σ (1 / 2)) := by
    rw [← Complex.exp_nat_mul, n27_e_qp, ← Complex.exp_add, ← Complex.exp_add,
      n27_e_neg_cexp_sub]
    congr 1; push_cast; field_simp; ring
  have Z3 : cexp (-(2 * π * I * (w - 1 / 2)) - π * I * σ) =
      -(cexp (π * I * w) ^ 2 * n27_e_qp σ (1 / 2))⁻¹ := by
    rw [← Complex.exp_nat_mul, n27_e_qp, ← Complex.exp_add, ← Complex.exp_neg,
      n27_e_neg_cexp_add]
    congr 1; push_cast; ring
  have Z4 : cexp (-(π * I * (w - 1 / 2)) - π * I * σ / 4) =
      I * (cexp (π * I * w))⁻¹ * (n27_e_qp σ (1 / 8))⁻¹ := by
    rw [n27_e_qp, ← Complex.exp_neg, ← Complex.exp_neg, mul_assoc I, ← Complex.exp_add,
      n27_e_I_mul_cexp]
    congr 1; ring
  have Zr : n27_e_qp σ (-(1 / 8)) = (n27_e_qp σ (1 / 8))⁻¹ := by
    rw [n27_e_qp, n27_e_qp, ← Complex.exp_neg]; congr 1; ring
  rw [Z3, Z4] at hb
  rw [Z1, Z2, Zr]
  have he0 : cexp (π * I * w) ≠ 0 := Complex.exp_ne_zero _
  have hs0 : n27_e_qp σ (1 / 2) ≠ 0 := Complex.exp_ne_zero _
  have hr0 : n27_e_qp σ (1 / 8) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (π * I * w) = e at he0 hb ⊢
  generalize n27_e_qp σ (1 / 2) = s at hs0 hb ⊢
  generalize n27_e_qp σ (1 / 8) = r at hr0 hb ⊢
  have hk : (e ^ 2 * s) * (e ^ 2 * s)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hH : n27_e_h σ (w + σ - 1 / 2) =
      e ^ 2 * s * (n27_e_h σ (w - 1 / 2) - 2 * (I * e⁻¹ * r⁻¹)) := by
    linear_combination (-(e ^ 2 * s)) * hb - n27_e_h σ (w + σ - 1 / 2) * hk
  rw [hH]
  generalize cexp (π * I * (w - 1 / 2) ^ 2 / σ) = g
  generalize n27_e_qtp σ (1 / 8) = t
  generalize (-I * σ) ^ (-(1 / 2) : ℂ) = c
  field_simp
  ring

/-! ### `E = ϑ·D` vanishes -/

theorem n27_e_E_eq (hσ : 0 < σ.im) (hw : ∀ m n : ℤ, w ≠ m + n * σ) :
    n27_e_E σ w = n27_e_th σ w * (n27_e_h σ (w - 1 / 2) - n27_e_F σ w) := by
  rw [n27_e_E, ← n27_e_th_mul_F hσ hw]; ring

theorem n27_e_th_add_one (σ w : ℂ) : n27_e_th σ (w + 1) = n27_e_th σ w := by
  rw [n27_e_th, n27_e_th, show 2 * π * I * (w + 1) = 2 * π * I * w + 2 * π * I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem n27_e_th_add_sigma (hσ : 0 < σ.im) (w : ℂ) :
    n27_e_th σ (w + σ) = -(n27_e_th σ w / cexp (2 * π * I * w)) := by
  rw [n27_e_th, n27_e_th, show cexp (2 * π * I * (w + σ)) =
      cexp (2 * π * I * σ) * cexp (2 * π * I * w) by rw [← Complex.exp_add]; ring_nf,
    jTheta_mul_q (Complex.exp_ne_zero _) (n27_e_norm_lt_one hσ) (Complex.exp_ne_zero _)]

/-- A continuous function vanishing off the lattice `ℤ + ℤσ` vanishes. -/
lemma n27_e_eq_zero_of_lat {f : ℂ → ℂ} (hf : Continuous f) (σ : ℂ)
    (h : ∀ w, (∀ m n : ℤ, w ≠ m + n * σ) → f w = 0) (w : ℂ) : f w = 0 := by
  have hd : Dense {w : ℂ | ¬ ∀ m n : ℤ, w ≠ m + n * σ}ᶜ :=
    Set.Countable.dense_compl ℂ (n27_e_lat_countable σ)
  have he : Set.EqOn f 0 {w : ℂ | ¬ ∀ m n : ℤ, w ≠ m + n * σ}ᶜ := fun w hw ↦
    h w (by simpa using hw)
  exact congrFun (Continuous.ext_on hd hf continuous_const he) w

theorem n27_e_E_add_one (hσ : 0 < σ.im) (w : ℂ) : n27_e_E σ (w + 1) = -n27_e_E σ w := by
  have hE := n27_e_E_differentiable hσ
  have hc : Continuous fun w ↦ n27_e_E σ (w + 1) + n27_e_E σ w :=
    (hE.continuous.comp (continuous_id.add continuous_const)).add hE.continuous
  have := n27_e_eq_zero_of_lat hc σ (fun w hw ↦ by
    rw [n27_e_E_eq hσ (n27_e_lat_add_one hw), n27_e_E_eq hσ hw, n27_e_D_add_one hσ hw,
      n27_e_th_add_one]
    ring) w
  linear_combination this

theorem n27_e_E_add_sigma (hσ : 0 < σ.im) (w : ℂ) :
    n27_e_E σ (w + σ) = -(n27_e_qp σ (1 / 2) * n27_e_E σ w) := by
  have hE := n27_e_E_differentiable hσ
  have hc : Continuous fun w ↦ n27_e_E σ (w + σ) + n27_e_qp σ (1 / 2) * n27_e_E σ w :=
    (hE.continuous.comp (continuous_id.add continuous_const)).add
      (continuous_const.mul hE.continuous)
  have := n27_e_eq_zero_of_lat hc σ (fun w hw ↦ by
    have hu : cexp (2 * π * I * w) ≠ 0 := Complex.exp_ne_zero _
    rw [n27_e_E_eq hσ (n27_e_lat_add_sigma hw), n27_e_E_eq hσ hw, n27_e_D_add_sigma hσ hw,
      n27_e_th_add_sigma hσ]
    field_simp
    ring) w
  linear_combination this

theorem n27_e_E_eq_zero (hσ : 0 < σ.im) (w : ℂ) : n27_e_E σ w = 0 := by
  set G : ℂ → ℂ := fun w ↦ cexp (-(π * I * w)) * n27_e_E σ w with hG_def
  have hG : Differentiable ℂ G := fun w ↦
    ((Complex.differentiable_exp.comp (by fun_prop)) w).mul (n27_e_E_differentiable hσ w)
  have hG1 : ∀ w, G (w + 1) = G w := fun w ↦ by
    simp only [G, n27_e_E_add_one hσ]
    rw [show -(π * I * (w + 1)) = -(π * I * w) - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]
    ring
  have hG2 : ∀ w, G (w + σ) = -G w := fun w ↦ by
    simp only [G, n27_e_E_add_sigma hσ]
    have e : cexp (-(π * I * (w + σ))) * n27_e_qp σ (1 / 2) = cexp (-(π * I * w)) := by
      rw [n27_e_qp, ← Complex.exp_add]; congr 1; ring
    linear_combination (-n27_e_E σ w) * e
  obtain ⟨C, hC⟩ := bounded_of_norm_periodic hG.continuous hσ (fun w ↦ by rw [hG1])
    (fun w ↦ by rw [hG2, norm_neg])
  have hconst : ∀ w w', G w = G w' := hG.apply_eq_apply_of_bounded (by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩)
  have h0 : G 0 = 0 := by
    have h := hG2 0
    rw [zero_add, hconst σ 0] at h
    linear_combination h / 2
  have hw : G w = 0 := by rw [hconst w 0, h0]
  simpa [G, Complex.exp_ne_zero] using hw

/-! ### Proposition M -/

/-- **Proposition M** (v65 §2): for `Im σ > 0` and all `w`,
`h(w − ½) = −2i·q^{−1/8}·A(w)/Θ₀ + 2·q̃^{1/8}·(−iσ)^{−1/2}·e^{πi(w−½)²/σ}·B(w)/Θ₁`.

Scope: `h(w) = h(w; σ)` (`n27_e_h`), `A`, `B`, `Θ₀`, `Θ₁` the series of the text
(`n27_e_A`, `n27_e_B`, `n27_e_Th0`, `n27_e_Th1`), principal value of `(−iσ)^{−1/2}`. The identity
is stated for `w` off the lattice `ℤ + ℤσ`, where the series define the right side `F(w)`
(`n27_e_F`); the second clause says that `F(w) → h(w₀ − ½)` as `w → w₀` for every `w₀`, i.e.
`F` extends to the entire function `h(· − ½)` (the text's "for all w" for the meromorphic `F`).
The proof removes the poles by multiplying with `j(e^{2πiw}; q)` (see the module docstring)
instead of computing residues; the functional equations are those of the text.
[formalises: v65 Proposition M] -/
theorem n27_propositionM (hσ : 0 < σ.im) :
    (∀ w, (∀ m n : ℤ, w ≠ m + n * σ) →
      n27_e_h σ (w - 1 / 2) = -2 * I * n27_e_qp σ (-(1 / 8)) * n27_e_A σ w / n27_e_Th0 σ +
        2 * n27_e_qtp σ (1 / 8) * (-I * σ) ^ (-(1 / 2) : ℂ) *
          cexp (π * I * (w - 1 / 2) ^ 2 / σ) * n27_e_B σ w / n27_e_Th1 σ) ∧
    ∀ w₀, Tendsto (n27_e_F σ) (𝓝[≠] w₀) (𝓝 (n27_e_h σ (w₀ - 1 / 2))) := by
  have key : ∀ w, (∀ m n : ℤ, w ≠ m + n * σ) → n27_e_h σ (w - 1 / 2) = n27_e_F σ w := by
    intro w hw
    have h := n27_e_E_eq_zero hσ w
    rw [n27_e_E_eq hσ hw] at h
    have hth : n27_e_th σ w ≠ 0 := jTheta_ne_zero (Complex.exp_ne_zero _)
      (n27_e_norm_lt_one hσ) (Complex.exp_ne_zero _) (n27_e_u_ne hw)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hth)
  refine ⟨key, fun w₀ ↦ ?_⟩
  have hc : Continuous fun w ↦ n27_e_h σ (w - 1 / 2) :=
    ((differentiable_mordellH hσ).comp (differentiable_id.sub_const _)).continuous
  refine ((hc.tendsto w₀).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [n27_e_eventually_lat hσ w₀] with w hw
  exact key w hw

end MockTheta.N27
