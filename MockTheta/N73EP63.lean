module

public import MockTheta.N73EP57
public import MockTheta.N55EP67
import Mathlib.Tactic

/-!
# v89 Lemma P63: the bracket `ℬ₀(½)` vanishes below the real axis

Notation of v88 and `MockTheta.N73EP57`. The bracket of v89 is

  `ℬ₀(c₀)(a) = J₀(a₁/b; w̃) − w̃·I((a₁ − 1)/b) + w̃P⁻¹T·I(a₁/b)`  (`n73e_B0`), `a₁ = a − c₀`,

so that `j₀ + i₀ + i₁ = ν_y·ℬ₀(c₀)`. At `c₀ = ½` the factor `ν_y` has a pole. Instead of the
limit `c₀ → ½` of the text we use the factor `ν° = n39_nuE`, which is `ν_y` without its
`a`-independent part `Φ_b(s₀)`: the products `ν°·J₀`, `−ν°w̃·I(…)`, `ν°w̃P⁻¹T·I(…)` satisfy the
relations of Lemma P57 with the right side `1` of `L_E·j₀ = 1` replaced by `ν°·2πi·Res_{s₀}`
(the same proofs, `n73e_LE_j0E`, …). At `c₀ = ½` and `Im x < 0` the kernel pole `s₀` is `c_b`,
a zero of `1/Φ_b` (`n73e_iPhi_cb`), so the residue is `0`. With `w̃ = P` the three relations of
P57 (b) add up to period `1`, and Lemma P67 of v91 (`n55e_lemmaP67`, applied to a function that
does not depend on the direction) gives `ν°·ℬ₀(½) = 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 MockTheta.N39 MockTheta.N55 MockTheta.N58 QSeries.Analytic QSeries.Modular

variable {x c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}

/-! ### Definitions -/

/-- `ν°·J₀(a₁/b)` with `ν° = n39_nuE` (`ν_y` without the factor `Φ_b(s₀)`). -/
def n73e_j0E (x c₀ : ℂ) (δ h₀ : ℝ) (a : ℂ) : ℂ :=
  n39_nuE x a c₀ * n39_J δ h₀ x c₀ ((a - c₀) / z9_b x)

/-- `−ν°·w̃·I((a₁ − 1)/b)`. -/
def n73e_i0E (x c₀ a : ℂ) : ℂ :=
  -(n39_nuE x a c₀ * n73e_wt x c₀ * n33_FI x ((a - c₀ - 1) / z9_b x))

/-- `ν°·w̃·P⁻¹T·I(a₁/b)`. -/
def n73e_i1E (x c₀ a : ℂ) : ℂ :=
  n39_nuE x a c₀ * n73e_wt x c₀ * (n73e_P x)⁻¹ * n73e_T x a * n33_FI x ((a - c₀) / z9_b x)

/-- The bracket `ℬ₀(c₀)(a) = J₀(a₁/b; w̃) − w̃·I((a₁ − 1)/b) + w̃P⁻¹T·I(a₁/b)` (v89). -/
def n73e_B0 (x c₀ : ℂ) (δ h₀ : ℝ) (a : ℂ) : ℂ :=
  n39_J δ h₀ x c₀ ((a - c₀) / z9_b x) - n73e_wt x c₀ * n33_FI x ((a - c₀ - 1) / z9_b x) +
    n73e_wt x c₀ * (n73e_P x)⁻¹ * n73e_T x a * n33_FI x ((a - c₀) / z9_b x)

/-! ### The relations of Lemma P57 with `ν°` -/

lemma n73e_nuE_add (x a c₀ t : ℂ) :
    n39_nuE x (a + t) c₀ = n39_nuE x a c₀ * cexp (-(π * I * t) - 2 * π * I * t * c₀ / x) := by
  unfold n39_nuE
  have e1 : cexp (-(π * I * (a + t))) = cexp (-(π * I * a)) * cexp (-(π * I * t)) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (π * I * c₀ ^ 2 / x - 2 * π * I * (a + t) * c₀ / x) =
      cexp (π * I * c₀ ^ 2 / x - 2 * π * I * a * c₀ / x) * cexp (-(2 * π * I * t * c₀ / x)) := by
    rw [← Complex.exp_add]; ring_nf
  have e3 : cexp (-(π * I * t) - 2 * π * I * t * c₀ / x) =
      cexp (-(π * I * t)) * cexp (-(2 * π * I * t * c₀ / x)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [e1, e2, e3]
  ring

lemma n73e_nuE_add_x (hx0 : x ≠ 0) (a c₀ : ℂ) :
    n39_nuE x (a + x) c₀ = n39_nuE x a c₀ * cexp (-(π * I * x) - 2 * π * I * c₀) := by
  rw [n73e_nuE_add, show 2 * π * I * x * c₀ / x = 2 * π * I * c₀ by field_simp]

lemma n73e_nuE_add_one (a c₀ : ℂ) :
    n39_nuE x (a + 1) c₀ = -(n39_nuE x a c₀ * (n73e_wt x c₀)⁻¹) := by
  rw [n73e_nuE_add]
  have e : cexp (-(π * I * 1) - 2 * π * I * 1 * c₀ / x) = -(n73e_wt x c₀)⁻¹ := by
    rw [n73e_wt, ← Complex.exp_neg,
      show -(π * I * 1) - 2 * π * I * 1 * c₀ / x = -(2 * π * I * c₀ / x) + -(π * I) by ring,
      Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    ring
  rw [e]; ring

/-- `L_E·(ν°J₀) = ν°·2πi·Res_{s₀}` for every line admissible for the strip `0`. -/
theorem n73e_LE_j0E (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ 0 δ h₀) (a : ℂ) :
    n73e_LE x c₀ (n73e_j0E x c₀ δ h₀) a =
      n39_nuE x a c₀ * n39_F x c₀ ((a - c₀) / z9_b x) 0 := by
  set b := z9_b x with hbdef
  have hb : b ≠ 0 := n33_b_ne hx
  have hb2 : b ^ 2 = x := n33_b_sq hx
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  set v := (a - c₀) / b with hv
  have hvb : v * b = a - c₀ := by rw [hv]; field_simp
  have hsub := n39_J_sub hx v ha (n73e_adm_one hx ha)
  have hSb : n39_Sb (n39_F x c₀ v) 0 1 = n39_F x c₀ v 0 := by
    have : Finset.Ico (0 : ℤ) 1 = {0} := by ext n; simp; omega
    simp [n39_Sb, this]
  rw [hSb] at hsub
  have hsh := n73e_J_shift hx ha v
  have hv1 : (a + x - c₀) / b = v + b := by rw [hv, ← hb2]; field_simp; ring
  have hv2 : (a + 2 * x - c₀) / b = v + 2 * b := by rw [hv, ← hb2]; field_simp; ring
  have hxc : 2 * π * I * x * c₀ / x = 2 * π * I * c₀ := by field_simp
  have hxc2 : 2 * π * I * (2 * x) * c₀ / x = 4 * π * I * c₀ := by field_simp; ring
  have hn1 := n73e_nuE_add x a c₀ x
  have hn2 := n73e_nuE_add x a c₀ (2 * x)
  rw [hxc] at hn1
  rw [hxc2] at hn2
  have hz1 : cexp (2 * π * I * a) / n73e_Q x * cexp (-(π * I * x) - 2 * π * I * c₀) =
      cexp (π * I * x + 2 * π * I * v * b) := by
    unfold n73e_Q
    rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (-(2 * π * I)) * hvb
  have hz2 : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
      cexp (-(π * I * (2 * x)) - 4 * π * I * c₀) =
      cexp (π * I * x + 2 * π * I * v * b) * cexp (π * I * x) := by
    unfold n73e_Q n73e_E
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(2 * π * I)) * hvb
  unfold n73e_LE n73e_j0E
  rw [← hbdef, hv1, hv2, hn1, hn2]
  linear_combination n39_nuE x a c₀ * hsub + n39_nuE x a c₀ * hsh -
    n39_nuE x a c₀ * n39_J δ h₀ x c₀ (v + b) * hz1 -
    n39_nuE x a c₀ * n39_J δ h₀ x c₀ (v + 2 * b) * hz2

/-- (a) for `i₁`: `L_E·i₁ = 0`. -/
theorem n73e_LE_i1E (hx : x ∈ slitPlane) (a : ℂ) : n73e_LE x c₀ (n73e_i1E x c₀) a = 0 := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  set v := (a - c₀) / z9_b x with hv
  have hvb : v * z9_b x = a - c₀ := by rw [hv]; field_simp
  have hv1 : (a + x - c₀) / z9_b x = v + z9_b x := by
    rw [hv, show a + x - c₀ = (a - c₀) + 1 * x by ring, n73e_div_b hx, one_mul]
  have hv2 : (a + 2 * x - c₀) / z9_b x = v + 2 * z9_b x := by
    rw [hv, show a + 2 * x - c₀ = (a - c₀) + 2 * x by ring, n73e_div_b hx]
  have hT1 := n73e_T_add_x hx0 a
  have hT2 : n73e_T x (a + 2 * x) = n73e_T x a := by
    rw [show a + 2 * x = a + x + x by ring, n73e_T_add_x hx0, hT1]
  have hn2 := n73e_nuE_add x a c₀ (2 * x)
  rw [show 2 * π * I * (2 * x) * c₀ / x = 4 * π * I * c₀ by field_simp; ring] at hn2
  have hz1 := n73e_zQ (x := x) (c₀ := c₀) a
  have hz2 : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
      cexp (-(π * I * (2 * x)) - 4 * π * I * c₀) =
      cexp (2 * π * I * (a - c₀) + 2 * π * I * x) := by
    unfold n73e_Q n73e_E
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hrec := n73e_I_rec hx v
  rw [hvb] at hrec
  unfold n73e_LE n73e_i1E
  rw [hv1, hv2, hT1, hT2, n73e_nuE_add_x hx0, hn2]
  linear_combination (n39_nuE x a c₀ * n73e_wt x c₀ * (n73e_P x)⁻¹ * n73e_T x a) *
    (hrec - n33_FI x (v + z9_b x) * hz1 - n33_FI x (v + 2 * z9_b x) * hz2)

/-- (a) for `i₀`: `L_E·i₀ = 0`. -/
theorem n73e_LE_i0E (hx : x ∈ slitPlane) (a : ℂ) : n73e_LE x c₀ (n73e_i0E x c₀) a = 0 := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  set u := (a - c₀ - 1) / z9_b x with hu
  have hub : u * z9_b x = a - c₀ - 1 := by rw [hu]; field_simp
  have hu1 : (a + x - c₀ - 1) / z9_b x = u + z9_b x := by
    rw [hu, show a + x - c₀ - 1 = (a - c₀ - 1) + 1 * x by ring, n73e_div_b hx, one_mul]
  have hu2 : (a + 2 * x - c₀ - 1) / z9_b x = u + 2 * z9_b x := by
    rw [hu, show a + 2 * x - c₀ - 1 = (a - c₀ - 1) + 2 * x by ring, n73e_div_b hx]
  have hn2 := n73e_nuE_add x a c₀ (2 * x)
  rw [show 2 * π * I * (2 * x) * c₀ / x = 4 * π * I * c₀ by field_simp; ring] at hn2
  have hper : ∀ w : ℂ, cexp (2 * π * I * (a - c₀ - 1) + w) = cexp (2 * π * I * (a - c₀) + w) := by
    intro w
    rw [show 2 * π * I * (a - c₀ - 1) + w = 2 * π * I * (a - c₀) + w - 2 * π * I * ((1 : ℤ) : ℂ)
      by push_cast; ring, n29_cexp_shift]
  have hz1 := n73e_zQ (x := x) (c₀ := c₀) a
  have hz2 : n73e_E c₀ * (cexp (2 * π * I * a) / n73e_Q x ^ 2) *
      cexp (-(π * I * (2 * x)) - 4 * π * I * c₀) =
      cexp (2 * π * I * (a - c₀) + 2 * π * I * x) := by
    unfold n73e_Q n73e_E
    rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hrec := n73e_I_rec hx u
  rw [hub, hper, hper] at hrec
  unfold n73e_LE n73e_i0E
  rw [show a + x - c₀ - 1 = a + x - c₀ - 1 from rfl, hu1, hu2, n73e_nuE_add_x hx0, hn2]
  linear_combination (-(n39_nuE x a c₀ * n73e_wt x c₀)) *
    (hrec - n33_FI x (u + z9_b x) * hz1 - n33_FI x (u + 2 * z9_b x) * hz2)

/-- (b), the first relation: `j₀(a + 1) + i₀(a + 1) = j₀(a)`. -/
theorem n73e_bE1 (hx : x ∈ slitPlane) (ha : n34_l_adm x c₀ k δ h₀) (a : ℂ) :
    n73e_j0E x c₀ δ h₀ (a + 1) + n73e_i0E x c₀ (a + 1) = n73e_j0E x c₀ δ h₀ a := by
  have hb := n33_b_ne hx
  have h1 : (a + 1 - c₀) / z9_b x = (a - c₀) / z9_b x + 1 / z9_b x := by
    rw [← add_div]; congr 1; ring
  have h2 : (a + 1 - c₀ - 1) / z9_b x = (a - c₀) / z9_b x := by ring_nf
  have hJ := n73e_J_add_J hx ha ((a - c₀) / z9_b x)
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  unfold n73e_j0E n73e_i0E
  rw [h1, h2, n73e_nuE_add_one]
  have : (n73e_wt x c₀)⁻¹ * n73e_wt x c₀ = 1 := inv_mul_cancel₀ hw
  linear_combination (-(n39_nuE x a c₀)) * hJ +
    (n39_nuE x a c₀ * n33_FI x ((a - c₀) / z9_b x)) * this

/-- (b), the second relation: `−T·i₀(a + 1) + i₁(a + 1) = i₀(a)`. -/
theorem n73e_bE2 (hx : x ∈ slitPlane) (a : ℂ) :
    -n73e_T x a * n73e_i0E x c₀ (a + 1) + n73e_i1E x c₀ (a + 1) = n73e_i0E x c₀ a := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  set v := (a - c₀) / z9_b x with hv
  have h1 : (a + 1 - c₀) / z9_b x = v + 1 / z9_b x := by
    rw [hv, ← add_div]; congr 1; ring
  have h2 : (a + 1 - c₀ - 1) / z9_b x = v := by rw [hv]; ring_nf
  have h3 : (a - c₀ - 1) / z9_b x = v - 1 / z9_b x := by rw [hv]; field_simp
  have hB := n73e_I_B1 hx v
  -- `w̃·e^{2πiv/b}·p = T` and `w̃·e^{2πiv/b} = T·P`
  have hE : n73e_wt x c₀ * cexp (2 * π * I * v / z9_b x) = n73e_T x a * n73e_P x := by
    unfold n73e_wt n73e_T n73e_P
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [hv]; generalize z9_b x = b at hb hb2 ⊢; subst hb2; field_simp; ring
  have hp : n21_p x * n73e_P x = 1 := by
    unfold n21_p n73e_P qOf; rw [← Complex.exp_add]; field_simp; ring_nf; simp
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  have hP := n73e_P_ne (x := x)
  have hw1 : (n73e_wt x c₀)⁻¹ * n73e_wt x c₀ = 1 := inv_mul_cancel₀ hw
  have hP1 : (n73e_P x)⁻¹ * n73e_P x = 1 := inv_mul_cancel₀ hP
  unfold n73e_i0E n73e_i1E
  rw [h1, h2, h3, n73e_nuE_add_one, n73e_T_add_one, hB]
  linear_combination n39_nuE x a c₀ * (n21_p x * n33_FI x v + n33_FI x (v + 1 / z9_b x)) * hE +
    n39_nuE x a c₀ * n73e_T x a * n33_FI x v * hp +
    (-(n73e_T x a * n39_nuE x a c₀ * n33_FI x v) - n39_nuE x a c₀ * n73e_T x a * n73e_P x *
      n33_FI x (v + 1 / z9_b x) * ((n73e_P x)⁻¹ * n73e_P x)) * hw1 -
    n39_nuE x a c₀ * n73e_T x a * n73e_P x * n33_FI x (v + 1 / z9_b x) * hP1

/-- (b), the third relation: `(w̃T/P)·i₀(a + 1) = i₁(a)`. -/
theorem n73e_bE3 (a : ℂ) :
    n73e_wt x c₀ * n73e_T x a / n73e_P x * n73e_i0E x c₀ (a + 1) = n73e_i1E x c₀ a := by
  have hw : n73e_wt x c₀ ≠ 0 := n73e_wt_ne
  have h2 : (a + 1 - c₀ - 1) / z9_b x = (a - c₀) / z9_b x := by ring_nf
  unfold n73e_i0E n73e_i1E
  rw [h2, n73e_nuE_add_one]
  field_simp


/-! ### `c₀ = ½` -/

/-- For `Im x < 0`, `1/Φ_b(c_b) = 0`: at the modulus `1/x` the denominator `D(c_b)` is
`(1; Q̃)∞ = 0` and the numerator `N(c_b)` is `(Q; Q)∞ ≠ 0`. -/
theorem n73e_iPhi_cb (hx : x.im < 0) : n34_e_iPhi x (n34_l_cb x) = 0 := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hx0 := slitPlane_ne_zero hs
  have hb := n33_b_ne hs
  have hb2 := n33_b_sq hs
  have hbi := n33_b_inv hs
  unfold n34_e_iPhi
  rw [if_neg (not_lt.2 hx.le), if_pos hx]
  have hpi := Real.pi_pos
  have hD : z9_D x⁻¹ (n34_l_cb x) = 0 := by
    unfold z9_D
    have ha : z9_aD x⁻¹ (n34_l_cb x) = 1 := by
      unfold z9_aD n34_l_cb
      rw [hbi, div_inv_eq_mul, div_inv_eq_mul, neg_mul, ← Complex.exp_add]
      have h1b : 1 / z9_b x * z9_b x = 1 := by field_simp
      have e : -(π * I * x) + 2 * π * (I * (z9_b x + 1 / z9_b x) / 2) * z9_b x = π * I := by
        linear_combination (π * I) * hb2 + (π * I) * h1b
      rw [e, Complex.exp_pi_mul_I]
      norm_num
    rw [ha]
    refine qPochhammerInf_one ?_
    unfold z9_Qt
    rw [Complex.norm_exp, div_inv_eq_mul]
    apply Real.exp_lt_one_iff.mpr
    have : (-(2 * π * I * x)).re = 2 * π * x.im := by simp
    rw [this]; nlinarith
  have hN : z9_N x⁻¹ (n34_l_cb x) ≠ 0 := by
    unfold z9_N
    have hq : ‖z9_Q x⁻¹‖ < 1 := by
      unfold z9_Q
      rw [Complex.norm_exp]
      apply Real.exp_lt_one_iff.mpr
      have : (2 * π * I * x⁻¹).re = -(2 * π * (x⁻¹).im) := by simp
      rw [this, Complex.inv_im, neg_div, mul_neg, neg_neg]
      have hn : 0 < Complex.normSq x := Complex.normSq_pos.2 hx0
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hx hn)
    have ha : z9_aN x⁻¹ (n34_l_cb x) = z9_Q x⁻¹ := by
      unfold z9_aN n34_l_cb z9_Q
      rw [hbi]
      have e : cexp (2 * π * (z9_b x)⁻¹ * (I * (z9_b x + 1 / z9_b x) / 2)) =
          -cexp (π * I * x⁻¹) := by
        have hbb : (z9_b x)⁻¹ * z9_b x = 1 := inv_mul_cancel₀ hb
        have hxi : (z9_b x)⁻¹ * (1 / z9_b x) = x⁻¹ := by rw [one_div, ← mul_inv, ← sq, hb2]
        rw [show 2 * π * (z9_b x)⁻¹ * (I * (z9_b x + 1 / z9_b x) / 2) =
          π * I * x⁻¹ + π * I by linear_combination (π * I) * hbb + (π * I) * hxi,
          Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [e, show -cexp (π * I * x⁻¹) * -cexp (π * I * x⁻¹) =
        cexp (π * I * x⁻¹) * cexp (π * I * x⁻¹) by ring, ← Complex.exp_add]
      congr 1; ring
    rw [ha]
    intro h0
    obtain ⟨i, hi⟩ := (qPochhammerInf_eq_zero_iff _ hq).1 h0
    have h1 : ‖z9_Q x⁻¹ * z9_Q x⁻¹ ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z9_Q x⁻¹‖ * ‖z9_Q x⁻¹‖ ^ i ≤ ‖z9_Q x⁻¹‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hq
    rw [hi, norm_one] at h1
    exact lt_irrefl _ h1
  unfold n34_e_R
  rw [if_neg hN, hD, zero_div]

/-- `s₀ = c_b` at `c₀ = ½`. -/
lemma n73e_s_half (hx : x ∈ slitPlane) : n34_l_s x (1 / 2) 0 = n34_l_cb x := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 := slitPlane_ne_zero hx
  have e : z9_b x / x = 1 / z9_b x := by
    rw [div_eq_div_iff hx0 hb, one_mul, ← sq, hb2]
  unfold n34_l_s n34_l_cb
  push_cast
  linear_combination (I / 2) * e

/-- The residue at `s₀` vanishes at `c₀ = ½` for `Im x < 0`. -/
lemma n73e_F_half (hx : x.im < 0) (v : ℂ) : n39_F x (1 / 2) v 0 = 0 := by
  unfold n39_F n39_R
  rw [n73e_s_half (Or.inr hx.ne), n73e_iPhi_cb hx]
  ring

lemma n73e_wt_one_half (x : ℂ) : n73e_wt x (1 / 2) = n73e_P x := by
  unfold n73e_wt n73e_P; congr 1; ring

/-- `β = ν°·ℬ₀(½)`. -/
def n73e_beta (x : ℂ) (δ h₀ : ℝ) (a : ℂ) : ℂ :=
  n73e_j0E x (1 / 2) δ h₀ a + n73e_i0E x (1 / 2) a + n73e_i1E x (1 / 2) a

lemma n73e_beta_eq (x : ℂ) (δ h₀ : ℝ) (a : ℂ) :
    n73e_beta x δ h₀ a = n39_nuE x a (1 / 2) * n73e_B0 x (1 / 2) δ h₀ a := by
  unfold n73e_beta n73e_j0E n73e_i0E n73e_i1E n73e_B0; ring

lemma n73e_beta_LE (hx : x.im < 0) (ha : n34_l_adm x (1 / 2) 0 δ h₀) (a : ℂ) :
    n73e_LE x (1 / 2) (n73e_beta x δ h₀) a = 0 := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have h1 := n73e_LE_j0E hs ha a
  have h2 := n73e_LE_i0E (c₀ := 1 / 2) hs a
  have h3 := n73e_LE_i1E (c₀ := 1 / 2) hs a
  rw [n73e_F_half hx, mul_zero] at h1
  unfold n73e_LE at h1 h2 h3 ⊢
  unfold n73e_beta
  linear_combination h1 + h2 + h3

lemma n73e_beta_one (hx : x ∈ slitPlane) (ha : n34_l_adm x (1 / 2) k δ h₀) (a : ℂ) :
    n73e_beta x δ h₀ (a + 1) = n73e_beta x δ h₀ a := by
  have h1 := n73e_bE1 hx ha a
  have h2 := n73e_bE2 (c₀ := 1 / 2) hx a
  have h3 := n73e_bE3 (x := x) (c₀ := 1 / 2) a
  have hP := n73e_P_ne (x := x)
  have e : n73e_wt x (1 / 2) * n73e_T x a / n73e_P x = n73e_T x a := by
    rw [n73e_wt_one_half]; field_simp
  rw [e] at h3
  unfold n73e_beta
  linear_combination h1 + h2 + h3

lemma n73e_beta_diff (hx : x ∈ slitPlane) (ha : n34_l_adm x (1 / 2) 0 δ h₀) :
    Differentiable ℂ (n73e_beta x δ h₀) := by
  have hb := n33_b_ne hx
  have hnu : Differentiable ℂ fun a ↦ n39_nuE x a (1 / 2) := by
    intro a
    have h1 : DifferentiableAt ℂ (fun a : ℂ ↦ (x, a, (1 / 2 : ℂ))) a := by fun_prop
    have := (n39_nuE_diff (p := (x, a, 1 / 2)) hx).comp a h1
    exact this
  have hFI : ∀ c : ℂ, Differentiable ℂ fun a ↦ n33_FI x ((a - c) / z9_b x) := by
    intro c a
    have h0 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (x, (a - c) / z9_b x) :=
      n33_holo.1.differentiableAt ((isOpen_slitPlane.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
    have h1 : DifferentiableAt ℂ (fun a : ℂ ↦ (x, (a - c) / z9_b x)) a := by fun_prop
    have := h0.comp a h1
    exact this
  have hJ : Differentiable ℂ fun a ↦ n39_J δ h₀ x (1 / 2) ((a - 1 / 2) / z9_b x) := by
    intro a
    have h0 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ h₀ q.1.1 q.1.2 q.2)
        ((x, 1 / 2), (a - 1 / 2) / z9_b x) :=
      (n39_J_diff 0 δ h₀).differentiableAt
        (((n39_dom_open 0 δ h₀).prod isOpen_univ).mem_nhds ⟨⟨hx, ha⟩, trivial⟩)
    have h1 : DifferentiableAt ℂ (fun a : ℂ ↦ ((x, (1 / 2 : ℂ)), (a - 1 / 2) / z9_b x)) a := by
      fun_prop
    have := h0.comp a h1
    exact this
  have hT : Differentiable ℂ fun a ↦ n73e_T x a := by
    unfold n73e_T; fun_prop
  unfold n73e_beta n73e_j0E n73e_i0E n73e_i1E
  have e : ∀ a : ℂ, a - 1 / 2 - 1 = a - 3 / 2 := fun a ↦ by ring
  simp only [e]
  have hF3 := hFI (3 / 2)
  have hF1 := hFI (1 / 2)
  fun_prop

/-- **Lemma P63** (v89). For `Im x < 0`: `ℬ₀(½) = 0` for all `a`.

Scope: `ℬ₀(½)(a) = J₀((a − ½)/b; w̃) − w̃·I((a − 3/2)/b) + w̃P⁻¹T·I((a − ½)/b)` (`n73e_B0` at
`c₀ = ½`, where `w̃ = P`), with `J₀ = n39_J` along a line admissible for the strip `0` at
`c₀ = ½` and `I = n33_FI`. The first part says that such a line exists (`κ̂ = ½`, Lemma P58 (ii));
the statement holds along every such line. The proof does not take the limit `c₀ → ½` of the
text: the relations of Lemma P57 are proved directly at `c₀ = ½` for `ν°·ℬ₀(½)`, `ν°` the
`a`-dependent part of `ν_y` (the residue term is `0` there because the kernel pole `s₀ = c_b`
is a zero of `1/Φ_b`), and the last step (a solution of `L₋₁u = 0` with period `1`, entire in
`a`, is `0`) is Lemma P67 of v91 (`n55e_lemmaP67`) in place of the Laurent argument.
[formalises: v89 Lemma P63] -/
theorem n73e_lemmaP63 (hx : x.im < 0) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ → ∀ a, n73e_B0 x (1 / 2) δ h₀ a = 0 := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  refine ⟨n73e_adm_of_kh hx _ (by simp [n28_kh]), fun δ h₀ ha a ↦ ?_⟩
  have hβd := n73e_beta_diff hs ha
  have key := n55e_lemmaP67 (E := n73e_E (1 / 2)) (D := fun _ a ↦ n73e_beta x δ h₀ a) hx
    (fun p _ ↦ (hβd p.2).comp p differentiableAt_snd) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ a _ ↦ n73e_beta_one hs ha a) (fun _ a _ ↦ by
      have h := n73e_beta_LE hx ha a
      have e : cexp (-2 * π * I * x) = n73e_Q x := by unfold n73e_Q; congr 1; ring
      unfold n73e_LE at h
      rw [e]; exact h)
  have hn : (-a, a) ∉ n55e_P67_poles x := by
    rintro ⟨m, n, h⟩
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    rcases him with h0 | h0
    · subst h0
      simp at hre
      have : (2 * m + 1 : ℝ) = 0 := by linarith
      have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast this
      omega
    · exact hx.ne h0
  have h0 := key (-a) a hn
  rw [n73e_beta_eq] at h0
  have hne : n39_nuE x a (1 / 2) ≠ 0 := by
    unfold n39_nuE
    exact div_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (mul_ne_zero (n33_b_ne hs) (Complex.exp_ne_zero _))
  exact (mul_eq_zero.1 h0).resolve_left hne

end MockTheta.N73
