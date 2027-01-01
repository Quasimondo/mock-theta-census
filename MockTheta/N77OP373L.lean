module

public import MockTheta.N77OP373W
import Mathlib.Tactic

/-!
# v275 Lemma P373 (ii): the lattice formula for `W` and for the reflected inverse

From the four shift laws (`MockTheta.N77OP373W`) and the cocycle law of `𝐌` (`n77_oo_MP_add`):
for `λ = σ₁^m σ_x^n τ₁^r τ_x^s`,

  `W(λP) = 𝐌_{−m,−r}(S·P)⁻¹·W(P)·𝐌_{n,s}(P)`, hence `W(λP)⁻¹ = 𝐌_{n,s}(P)⁻¹·W(P)⁻¹·𝐌_{−m,−r}(S·P)`,

and for `Ω_{S⁻¹}(P) = conj W(ρ₀P)⁻¹` (`ρ₀P = (−x̄, 1 − ā, −c̄₀)`):
`Ω_{S⁻¹}(λP) = 𝐌_{n,s}(P)⁻¹·Ω_{S⁻¹}(P)·𝐌_{m,r}(S⁻¹·P)`.

These hold at every point `P` of the cut plane (resp. of `ℂ \ [0, ∞)` for `Ω_{S⁻¹}`) whose lattice
orbit avoids the poles: `κ + ℤ + ℤx` disjoint from `P(x)`, and `y ∉ q^ℤ` at `P` and at `S·P`
(`n77_oo_LGood`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic

/-- Generic points for the lattice formula: `x` in the cut plane, `κ + r + sx ∉ P(x)` for all
`r, s ∈ ℤ`, `y ∉ q^ℤ` at `P` and at `S·P`. -/
def n77_oo_LGood (x c₀ : ℂ) : Prop :=
  x ∈ slitPlane ∧ (∀ r s : ℤ, c₀ + r + s * x + x / 2 ∉ n34_mc_P x) ∧ n77_oo_goodP x c₀ ∧
    n77_oo_goodP (-1 / x) (n37_Sc x c₀)

lemma n77_oo_LGood_Om {x c₀ : ℂ} (h : n77_oo_LGood x c₀) (a : ℂ) (r s : ℤ) :
    (x, a, c₀ + r + s * x) ∈ n39_Om := ⟨h.1, h.2.1 r s⟩

lemma n77_oo_MP_int (n s : ℤ) (x a c₀ : ℂ) (k l : ℤ) :
    n77_oo_MP n s x (a + k) (c₀ + l) = n77_oo_MP n s x a c₀ := by
  have e1 : ∀ t : ℂ, ∀ j : ℤ, cexp (2 * π * I * (t + j)) = cexp (2 * π * I * t) := fun t j ↦ by
    rw [mul_add, Complex.exp_add, mul_comm (2 * π * I) (j : ℂ), Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  simp only [n77_oo_MP, n34_l_yv, e1]

lemma n77_oo_MP_unit {x : ℂ} {c₀ : ℂ} (h : n77_oo_goodP x c₀) (n s : ℤ) (a : ℂ) :
    IsUnit (n77_oo_MP n s x a c₀).det :=
  isUnit_iff_ne_zero.2 (n77_oo_M_det_ne (n77_oo_good_of a h) n s)

lemma n77_oo_MP_neg_one_zero (x a c₀ : ℂ) :
    n77_oo_MP (-1) 0 x a c₀ = (n77_oo_AP x (a + ((-1 : ℤ) : ℂ) * x) c₀)⁻¹ := by
  have ez := n77_oo_e_add_zmul a x (-1)
  rw [n77_oo_MP, n77_oo_M_neg_one_zero, n77_oo_AP, ez, zpow_neg_one]
  exact (n77_oo_A_inv (q := z9_Q x) (z9_Q_ne_zero x) (n54_y_yv_ne x c₀)
    (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (z9_Q_ne_zero x)))).symm

lemma n77_oo_MP_zero_neg_one {x : ℂ} (a c₀ : ℂ) (hy1 : n34_l_yv x (c₀ + ((-1 : ℤ) : ℂ) * x) ≠ 1) :
    n77_oo_MP 0 (-1) x a c₀ = (n77_oo_BP x a (c₀ + ((-1 : ℤ) : ℂ) * x))⁻¹ := by
  have ey := n77_oo_yv_add_zmul x c₀ (-1)
  rw [ey, zpow_neg_one] at hy1
  rw [n77_oo_MP, n77_oo_M_zero_neg_one, n77_oo_BP, ey, zpow_neg_one]
  exact (n77_oo_B_inv (q := z9_Q x) (z9_Q_ne_zero x)
    (mul_ne_zero (n54_y_yv_ne x c₀) (inv_ne_zero (z9_Q_ne_zero x))) hy1
    (Complex.exp_ne_zero _)).symm

lemma n77_oo_AP_unit (x a c₀ : ℂ) : IsUnit (n77_oo_AP x a c₀).det :=
  isUnit_iff_ne_zero.2 (n77_oo_A_det_ne (Complex.exp_ne_zero _) (n54_y_yv_ne _ _)
    (Complex.exp_ne_zero _))

lemma n77_oo_BP_unit {x : ℂ} (a c₀ : ℂ) (hy1 : n34_l_yv x c₀ ≠ 1) :
    IsUnit (n77_oo_BP x a c₀).det :=
  isUnit_iff_ne_zero.2 (n77_oo_B_det_ne (Complex.exp_ne_zero _) (n54_y_yv_ne _ _) hy1
    (Complex.exp_ne_zero _))

lemma n77_oo_goodP_ne_one {x c₀ : ℂ} (h : n77_oo_goodP x c₀) : n34_l_yv x c₀ ≠ 1 := by
  have := h 0; simpa using this

/-! ### Shifts by multiples of `x` -/

/-- `W(τ_x^sP) = W(P)·𝐌_{0,s}(P)`. -/
lemma n77_oo_W_txs {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (s : ℤ) :
    n54_y_W x a (c₀ + s * x) = n54_y_W x a c₀ * n77_oo_MP 0 s x a c₀ := by
  have hg := h.2.2.1
  have hOm : ∀ j : ℤ, (x, a, c₀ + j * x) ∈ n39_Om := fun j ↦ by
    simpa using n77_oo_LGood_Om h a 0 j
  induction s using Int.induction_on with
  | zero => simp [n77_oo_MP, n77_oo_M_zero]
  | succ i ih =>
    have e : c₀ + ((i + 1 : ℤ) : ℂ) * x = c₀ + (i : ℤ) * x + x := by push_cast; ring
    have hP' : (x, a, c₀ + (i : ℤ) * x + x) ∈ n39_Om := by rw [← e]; exact hOm _
    have hy := n77_oo_goodP_ne_one (n77_oo_goodP_add hg i)
    have hc := n77_oo_MP_add (a := a) hg 0 i 0 1
    rw [add_zero, Int.cast_zero, zero_mul, add_zero, n77_oo_MP_zero_one] at hc
    have hOmi := hOm i
    push_cast at e hc ih hP' hy hOmi ⊢
    rw [e, n77_oo_W_tx hOmi hP' hy, ih, hc, Matrix.mul_assoc]
  | pred i ih =>
    set c' := c₀ + ((-(i : ℤ) - 1 : ℤ) : ℂ) * x
    have e : c' + x = c₀ + ((-(i : ℤ)) : ℤ) * x := by simp only [c']; push_cast; ring
    have hP' : (x, a, c' + x) ∈ n39_Om := by rw [e]; exact hOm _
    have hgc := n77_oo_goodP_add hg (-(i : ℤ) - 1)
    have hy := n77_oo_goodP_ne_one hgc
    have hlaw := n77_oo_W_tx (hOm _) hP' hy
    rw [e, ih] at hlaw
    have hc := n77_oo_MP_add (a := a) hg 0 (-(i : ℤ)) 0 (-1)
    rw [add_zero, Int.cast_zero, zero_mul, add_zero] at hc
    have e2 : c₀ + ((-(i : ℤ)) : ℤ) * x + ((-1 : ℤ) : ℂ) * x = c' := by
      simp only [c']; push_cast; ring
    rw [n77_oo_MP_zero_neg_one a _ (by rw [e2]; exact hy), e2] at hc
    have hu := n77_oo_BP_unit a c' hy
    rw [show -(i : ℤ) + -1 = -(i : ℤ) - 1 by ring] at hc
    rw [hc, ← Matrix.mul_assoc, hlaw, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one]

/-- `W(σ_x^nP) = W(P)·𝐌_{n,0}(P)`. -/
lemma n77_oo_W_sxn {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (n : ℤ) :
    n54_y_W x (a + n * x) c₀ = n54_y_W x a c₀ * n77_oo_MP n 0 x a c₀ := by
  have hg := h.2.2.1
  have hOm : ∀ a' : ℂ, (x, a', c₀) ∈ n39_Om := fun a' ↦ by
    simpa using n77_oo_LGood_Om h a' 0 0
  induction n using Int.induction_on with
  | zero => simp [n77_oo_MP, n77_oo_M_zero]
  | succ i ih =>
    have e : a + ((i + 1 : ℤ) : ℂ) * x = a + (i : ℤ) * x + x := by push_cast; ring
    have hc := n77_oo_MP_add (a := a) hg i 0 1 0
    rw [add_zero, Int.cast_zero, zero_mul, add_zero, n77_oo_MP_one_zero] at hc
    push_cast at e hc ih ⊢
    rw [e, n77_oo_W_sx (hOm _), ih, hc, Matrix.mul_assoc]
  | pred i ih =>
    set a' := a + ((-(i : ℤ) - 1 : ℤ) : ℂ) * x
    have e : a' + x = a + ((-(i : ℤ)) : ℤ) * x := by simp only [a']; push_cast; ring
    have hlaw := n77_oo_W_sx (a := a') (hOm a')
    rw [e, ih] at hlaw
    have hc := n77_oo_MP_add (a := a) hg (-(i : ℤ)) 0 (-1) 0
    rw [add_zero, Int.cast_zero, zero_mul, add_zero] at hc
    have e2 : a + ((-(i : ℤ)) : ℤ) * x + ((-1 : ℤ) : ℂ) * x = a' := by
      simp only [a']; push_cast; ring
    rw [n77_oo_MP_neg_one_zero, e2] at hc
    rw [show -(i : ℤ) + -1 = -(i : ℤ) - 1 by ring] at hc
    rw [hc, ← Matrix.mul_assoc, hlaw, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (n77_oo_AP_unit x a' c₀), Matrix.mul_one]

/-- The generic condition is invariant under `τ_x`. -/
lemma n77_oo_LGood_add {x c₀ : ℂ} (h : n77_oo_LGood x c₀) (s : ℤ) :
    n77_oo_LGood x (c₀ + s * x) := by
  refine ⟨h.1, fun r' s' ↦ ?_, n77_oo_goodP_add h.2.2.1 s, ?_⟩
  · have := h.2.1 r' (s + s'); push_cast at this ⊢
    rwa [show c₀ + s * x + r' + s' * x = c₀ + r' + (s + s') * x by ring]
  · have hx0 := slitPlane_ne_zero h.1
    intro k
    have e : n37_Sc x (c₀ + s * x) = n37_Sc x c₀ + (s : ℤ) := by
      unfold n37_Sc; field_simp; ring
    rw [e, n34_l_yv, mul_add, Complex.exp_add, mul_comm (2 * π * I) ((s : ℤ) : ℂ),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact h.2.2.2 k

/-- **`W(σ_x^nτ_x^sP) = W(P)·𝐌_{n,s}(P)`.** -/
theorem n77_oo_W_x {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (n s : ℤ) :
    n54_y_W x (a + n * x) (c₀ + s * x) = n54_y_W x a c₀ * n77_oo_MP n s x a c₀ := by
  have hs := n77_oo_LGood_add h s
  have hc := n77_oo_MP_add (a := a) h.2.2.1 0 s n 0
  rw [zero_add, add_zero, Int.cast_zero, zero_mul, add_zero] at hc
  rw [n77_oo_W_sxn hs n, n77_oo_W_txs h s, hc, Matrix.mul_assoc]

/-! ### Shifts by integers -/

lemma n77_oo_Sa_int (x a : ℂ) (m : ℤ) (hx0 : x ≠ 0) :
    n37_Sa x (a + m) = n37_Sa x a + ((-m : ℤ) : ℂ) * (-1 / x) := by
  unfold n37_Sa; push_cast; field_simp; ring

lemma n77_oo_Sc_int (x c₀ : ℂ) (r : ℤ) (hx0 : x ≠ 0) :
    n37_Sc x (c₀ + r) = n37_Sc x c₀ + ((-r : ℤ) : ℂ) * (-1 / x) := by
  unfold n37_Sc; push_cast; field_simp; ring

lemma n77_oo_AP_eq_inv (x a c₀ : ℂ) :
    n77_oo_AP x (a + ((-1 : ℤ) : ℂ) * x) c₀ = (n77_oo_MP (-1) 0 x a c₀)⁻¹ := by
  rw [n77_oo_MP_neg_one_zero, Matrix.nonsing_inv_nonsing_inv _ (n77_oo_AP_unit _ _ _)]

lemma n77_oo_BP_eq_inv {x : ℂ} (a c₀ : ℂ) (hy1 : n34_l_yv x (c₀ + ((-1 : ℤ) : ℂ) * x) ≠ 1) :
    n77_oo_BP x a (c₀ + ((-1 : ℤ) : ℂ) * x) = (n77_oo_MP 0 (-1) x a c₀)⁻¹ := by
  rw [n77_oo_MP_zero_neg_one a c₀ hy1, Matrix.nonsing_inv_nonsing_inv _ (n77_oo_BP_unit _ _ hy1)]

/-- `W(σ₁^mP) = 𝐌_{−m,0}(S·P)⁻¹·W(P)`. -/
lemma n77_oo_W_s1m {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (m : ℤ) :
    n54_y_W x (a + m) c₀ = (n77_oo_MP (-m) 0 (-1 / x) (n37_Sa x a) (n37_Sc x c₀))⁻¹ *
      n54_y_W x a c₀ := by
  have hx0 := slitPlane_ne_zero h.1
  have hgS := h.2.2.2
  have hOm : ∀ a' : ℂ, (x, a', c₀) ∈ n39_Om := fun a' ↦ by
    simpa using n77_oo_LGood_Om h a' 0 0
  induction m using Int.induction_on with
  | zero => simp [n77_oo_MP, n77_oo_M_zero]
  | succ i ih =>
    have e : a + ((i + 1 : ℤ) : ℂ) = a + (i : ℤ) + 1 := by push_cast; ring
    have hlaw := n77_oo_W_s1 (a := a + (i : ℤ)) (hOm _)
    have e1 : n37_Sa x (a + (i : ℤ)) + 1 / x =
        n37_Sa x a + ((-(i : ℤ)) : ℤ) * (-1 / x) + ((-1 : ℤ) : ℂ) * (-1 / x) := by
      rw [n77_oo_Sa_int x a i hx0]; push_cast; ring
    rw [e1, n77_oo_AP_eq_inv] at hlaw
    have hc := n77_oo_MP_add (x := -1 / x) (a := n37_Sa x a) hgS (-(i : ℤ)) 0 (-1) 0
    rw [add_zero, Int.cast_zero, zero_mul, add_zero] at hc
    rw [show -(i : ℤ) + -1 = -((i : ℤ) + 1) by ring] at hc
    rw [e, hlaw, ih, hc, Matrix.mul_inv_rev, Matrix.mul_assoc]
  | pred i ih =>
    have e : a + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = a + ((-(i : ℤ)) : ℤ) := by push_cast; ring
    have hlaw := n77_oo_W_s1 (a := a + ((-(i : ℤ) - 1 : ℤ) : ℂ)) (hOm _)
    rw [e, ih] at hlaw
    have e1 : n37_Sa x (a + ((-(i : ℤ) - 1 : ℤ) : ℂ)) + 1 / x =
        n37_Sa x a + ((i : ℤ) : ℂ) * (-1 / x) := by
      rw [n77_oo_Sa_int x a _ hx0]; push_cast; field_simp; ring
    rw [e1, ← n77_oo_MP_one_zero] at hlaw
    have hc := n77_oo_MP_add (x := -1 / x) (a := n37_Sa x a) hgS (i : ℤ) 0 1 0
    rw [add_zero, Int.cast_zero, zero_mul, add_zero] at hc
    rw [show -(-(i : ℤ) - 1) = (i : ℤ) + 1 by ring, hc, Matrix.mul_inv_rev]
    have hu := n77_oo_MP_unit hgS 1 0 (n37_Sa x a + (i : ℤ) * (-1 / x))
    rw [show -((-(i : ℤ)) : ℤ) = (i : ℤ) by ring] at hlaw
    rw [Matrix.mul_assoc, hlaw, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

/-- `W(τ₁^rP) = 𝐌_{0,−r}(S·P)⁻¹·W(P)`. -/
lemma n77_oo_W_t1r {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (r : ℤ) :
    n54_y_W x a (c₀ + r) = (n77_oo_MP 0 (-r) (-1 / x) (n37_Sa x a) (n37_Sc x c₀))⁻¹ *
      n54_y_W x a c₀ := by
  have hx0 := slitPlane_ne_zero h.1
  have hgS := h.2.2.2
  have hOm : ∀ j : ℤ, (x, a, c₀ + j) ∈ n39_Om := fun j ↦ by
    simpa using n77_oo_LGood_Om h a j 0
  have hyQ : ∀ k : ℤ, n34_l_yv (-1 / x) (n37_Sc x c₀ + (k : ℂ) * (-1 / x)) ≠ 1 := fun k ↦
    n77_oo_goodP_ne_one (n77_oo_goodP_add hgS k)
  induction r using Int.induction_on with
  | zero => simp [n77_oo_MP, n77_oo_M_zero]
  | succ i ih =>
    have e : c₀ + ((i + 1 : ℤ) : ℂ) = c₀ + (i : ℤ) + 1 := by push_cast; ring
    have e1 : n37_Sc x (c₀ + (i : ℤ)) + 1 / x =
        n37_Sc x c₀ + ((-(i : ℤ)) : ℤ) * (-1 / x) + ((-1 : ℤ) : ℂ) * (-1 / x) := by
      rw [n77_oo_Sc_int x c₀ i hx0]; push_cast; ring
    have e2 : n37_Sc x c₀ + ((-(i : ℤ)) : ℤ) * (-1 / x) + ((-1 : ℤ) : ℂ) * (-1 / x) =
        n37_Sc x c₀ + ((-(i : ℤ) - 1 : ℤ) : ℂ) * (-1 / x) := by push_cast; ring
    have hy : n34_l_yv (-1 / x) (n37_Sc x (c₀ + (i : ℤ)) + 1 / x) ≠ 1 := by
      rw [e1, e2]; exact hyQ _
    have hlaw := n77_oo_W_t1 (c₀ := c₀ + (i : ℤ)) (hOm _) (by rw [← e]; exact hOm _) hy
    have hy' : n34_l_yv (-1 / x)
        (n37_Sc x c₀ + ((-(i : ℤ)) : ℤ) * (-1 / x) + ((-1 : ℤ) : ℂ) * (-1 / x)) ≠ 1 := by
      rw [e2]; exact hyQ _
    rw [e1, n77_oo_BP_eq_inv _ _ hy'] at hlaw
    have hc := n77_oo_MP_add (x := -1 / x) (a := n37_Sa x a) hgS 0 (-(i : ℤ)) 0 (-1)
    rw [add_zero, Int.cast_zero, zero_mul, add_zero] at hc
    rw [show -(i : ℤ) + -1 = -((i : ℤ) + 1) by ring] at hc
    rw [e, hlaw, ih, hc, Matrix.mul_inv_rev, Matrix.mul_assoc]
  | pred i ih =>
    have e : c₀ + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = c₀ + ((-(i : ℤ)) : ℤ) := by push_cast; ring
    have e1 : n37_Sc x (c₀ + ((-(i : ℤ) - 1 : ℤ) : ℂ)) + 1 / x =
        n37_Sc x c₀ + ((i : ℤ) : ℂ) * (-1 / x) := by
      rw [n77_oo_Sc_int x c₀ _ hx0]; push_cast; field_simp; ring
    have hy : n34_l_yv (-1 / x) (n37_Sc x (c₀ + ((-(i : ℤ) - 1 : ℤ) : ℂ)) + 1 / x) ≠ 1 := by
      rw [e1]; exact hyQ _
    have hlaw := n77_oo_W_t1 (c₀ := c₀ + ((-(i : ℤ) - 1 : ℤ) : ℂ)) (hOm _)
      (by rw [e]; exact hOm _) hy
    rw [e, ih, e1, ← n77_oo_MP_zero_one] at hlaw
    have hc := n77_oo_MP_add (x := -1 / x) (a := n37_Sa x a) hgS 0 (i : ℤ) 0 1
    rw [add_zero, Int.cast_zero, zero_mul, add_zero] at hc
    rw [show -(-(i : ℤ) - 1) = (i : ℤ) + 1 by ring, hc, Matrix.mul_inv_rev]
    have hu := n77_oo_MP_unit hgS 0 1 (n37_Sa x a)
    rw [show -((-(i : ℤ)) : ℤ) = (i : ℤ) by ring] at hlaw
    rw [Matrix.mul_assoc, hlaw, Matrix.nonsing_inv_mul_cancel_left _ _ (n77_oo_MP_unit
      (n77_oo_goodP_add hgS (i : ℤ)) 0 1 (n37_Sa x a))]

/-! ### The lattice formula -/

/-- **`W(λP) = 𝐌_{−m,−r}(S·P)⁻¹·W(P)·𝐌_{n,s}(P)`**, `λ = σ₁^m σ_x^n τ₁^r τ_x^s`, at generic
points of the cut plane. -/
theorem n77_oo_W_lat {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (m n r s : ℤ) :
    n54_y_W x (a + m + n * x) (c₀ + r + s * x) =
      (n77_oo_MP (-m) (-r) (-1 / x) (n37_Sa x a) (n37_Sc x c₀))⁻¹ * n54_y_W x a c₀ *
        n77_oo_MP n s x a c₀ := by
  have hx0 := slitPlane_ne_zero h.1
  have hs := n77_oo_LGood_add h s
  have e1 : a + m + n * x = a + n * x + m := by ring
  have e2 : c₀ + r + s * x = c₀ + s * x + r := by ring
  have hSa : n37_Sa x (a + n * x) = n37_Sa x a + (n : ℤ) := by unfold n37_Sa; field_simp; ring
  have hSc : n37_Sc x (c₀ + s * x) = n37_Sc x c₀ + (s : ℤ) := by unfold n37_Sc; field_simp; ring
  rw [e1, e2, n77_oo_W_t1r hs r, n77_oo_W_s1m hs m, n77_oo_W_x h n s, n77_oo_Sa_int _ _ _ hx0]
  have hc := n77_oo_MP_add (x := -1 / x) (a := n37_Sa x (a + n * x)) hs.2.2.2 (-m) 0 0 (-r)
  rw [add_zero, zero_add, Int.cast_zero, zero_mul, add_zero] at hc
  rw [← Matrix.mul_assoc, ← Matrix.mul_inv_rev, ← hc, hSa, hSc, n77_oo_MP_int, Matrix.mul_assoc]

/-- **`W(λP)⁻¹ = 𝐌_{n,s}(P)⁻¹·W(P)⁻¹·𝐌_{−m,−r}(S·P)`** at generic points of the cut plane. -/
theorem n77_oo_Winv_lat {x a c₀ : ℂ} (h : n77_oo_LGood x c₀) (m n r s : ℤ) :
    (n54_y_W x (a + m + n * x) (c₀ + r + s * x))⁻¹ =
      (n77_oo_MP n s x a c₀)⁻¹ * (n54_y_W x a c₀)⁻¹ *
        n77_oo_MP (-m) (-r) (-1 / x) (n37_Sa x a) (n37_Sc x c₀) := by
  rw [n77_oo_W_lat h, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (n77_oo_MP_unit h.2.2.2 _ _ _), Matrix.mul_assoc]

/-! ### The reflected inverse `Ω_{S⁻¹}` -/

/-- `Ω_{S⁻¹}(P) = conj W(ρ₀P)⁻¹`, `ρ₀P = (−x̄, 1 − ā, −c̄₀)`. -/
def n77_oo_OmSi (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((n54_y_W (-(starRingEnd ℂ x)) (1 - starRingEnd ℂ a) (-(starRingEnd ℂ c₀)))⁻¹).map
    (starRingEnd ℂ)

/-- The `a`-coordinate `½ − (a − ½)/x` of `S⁻¹·P`. -/
def n77_oo_Sia (x a : ℂ) : ℂ := 1 / 2 - (a - 1 / 2) / x

/-- The `c₀`-coordinate `(½ − c₀)/x − ½` of `S⁻¹·P`. -/
def n77_oo_Sic (x c₀ : ℂ) : ℂ := (1 / 2 - c₀) / x - 1 / 2

lemma n77_oo_map_inv {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det) :
    (M⁻¹).map (starRingEnd ℂ) = (M.map (starRingEnd ℂ))⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hM, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **`Ω_{S⁻¹}(λP) = 𝐌_{n,s}(P)⁻¹·Ω_{S⁻¹}(P)·𝐌_{m,r}(S⁻¹·P)`** at the points `P` with `ρ₀P`
generic (`x ∈ ℂ \ [0, ∞)`). -/
theorem n77_oo_OmSi_lat {x a c₀ : ℂ}
    (h : n77_oo_LGood (-(starRingEnd ℂ x)) (-(starRingEnd ℂ c₀))) (m n r s : ℤ) :
    n77_oo_OmSi x (a + m + n * x) (c₀ + r + s * x) =
      (n77_oo_MP n s x a c₀)⁻¹ * n77_oo_OmSi x a c₀ *
        n77_oo_MP m r (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c₀) := by
  have hX0 := slitPlane_ne_zero h.1
  have hx0 : x ≠ 0 := by intro h0; apply hX0; rw [h0]; simp
  have hcx : starRingEnd ℂ x ≠ 0 := by simpa using hx0
  set X := -(starRingEnd ℂ x)
  set A := 1 - starRingEnd ℂ a
  set C := -(starRingEnd ℂ c₀)
  have e1 : 1 - starRingEnd ℂ (a + m + n * x) = A + ((-m : ℤ) : ℂ) + n * X := by
    simp only [A, X, map_add, map_mul, map_intCast]; push_cast; ring
  have e2 : -(starRingEnd ℂ (c₀ + r + s * x)) = C + ((-r : ℤ) : ℂ) + s * X := by
    simp only [C, X, map_add, map_mul, map_intCast]; push_cast; ring
  have hlat := n77_oo_Winv_lat (a := A) h (-m) n (-r) s
  rw [neg_neg, neg_neg] at hlat
  have hM1 := n77_oo_MP_conj n s x a c₀
  have hM2 : (n77_oo_MP m r (-1 / X) (n37_Sa X A) (n37_Sc X C)).map (starRingEnd ℂ) =
      n77_oo_MP m r (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c₀) := by
    rw [← n77_oo_MP_conj m r (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c₀)]
    congr 2
    · simp only [X, map_div₀, map_neg, map_one]; field_simp
    · simp only [A, X, n37_Sa, n77_oo_Sia, map_sub, map_div₀, map_one, map_ofNat, map_neg]
      field_simp; ring
    · simp only [C, X, n37_Sc, n77_oo_Sic, map_sub, map_add, map_div₀, map_one, map_ofNat,
        map_neg]
      field_simp; ring
  rw [n77_oo_OmSi, e1, e2, hlat, Matrix.map_mul, Matrix.map_mul,
    n77_oo_map_inv (n77_oo_MP_unit h.2.2.1 _ _ _), hM1, hM2, n77_oo_OmSi]

/-- **v275 Lemma P373 (ii).** On `ℂ × ℂ × (ℂ \ (−∞, 0])`:
`W(σ_xP) = W(P)𝐀_y(P)`, `W(σ₁P) = 𝐀_y(σ_x⁻¹S·P)W(P)`, `W(τ_xP) = W(P)𝐁_y(P)`,
`W(τ₁P) = 𝐁_y(τ_x⁻¹S·P)W(P)`; for every `(m, n, r, s) ∈ ℤ⁴`,
`W(λ_{m,n;r,s}P)⁻¹ = 𝐌_{n,s}(P)⁻¹W(P)⁻¹𝐌_{−m,−r}(S·P)`; and for `Ω_{S⁻¹}(P) = conj W(ρ₀P)⁻¹`
on `ℂ × ℂ × (ℂ \ [0, ∞))`, `Ω_{S⁻¹}(λ_{m,n;r,s}P) = 𝐌_{n,s}(P)⁻¹Ω_{S⁻¹}(P)𝐌_{m,r}(S⁻¹·P)`.

Scope: Lean coordinates `P = (x, a, c₀)`, `σ₁ : a ↦ a + 1`, `σ_x : a ↦ a + x`, `τ₁ : c₀ ↦ c₀ + 1`,
`τ_x : c₀ ↦ c₀ + x`; `S·P = (−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½)`,
`S⁻¹·P = (−1/x, ½ − (a − ½)/x, (½ − c₀)/x − ½)`, `ρ₀P = (−x̄, 1 − ā, −c̄₀)`. The meromorphic
identities are stated pointwise: the four laws at every point where both `W`'s are given by their
formula (`κ ∉ P` at `P` and at the shifted point, `n39_Om`) and the `𝐁_y` involved has no pole
(`y ≠ 1`); the lattice formulas at every point whose orbit `κ + ℤ + ℤx` avoids `P(x)` and with
`y ∉ q^ℤ` at `P` and at `S·P` (`n77_oo_LGood`, at `ρ₀P` for `Ω_{S⁻¹}`), a set whose complement
in each `x`-slice is countable. Proof: the laws for `Im x > 0` from Theorem 26 (S), the frame
shifts of (i) and the transformation of `δ_y/k` (Theorem 26 for all `(a₀, κ)` by Proposition M
(ii)), then continuation in `x` (`n39_W_mer`: Proposition M (iii)).
[formalises: v275 Lemma P373 (ii)] -/
theorem n77_oo_P373_ii :
    (∀ x a c₀ : ℂ, (x, a, c₀) ∈ n39_Om →
      n54_y_W x (a + x) c₀ = n54_y_W x a c₀ * n77_oo_AP x a c₀) ∧
    (∀ x a c₀ : ℂ, (x, a, c₀) ∈ n39_Om →
      n54_y_W x (a + 1) c₀ =
        n77_oo_AP (-1 / x) (n37_Sa x a + 1 / x) (n37_Sc x c₀) * n54_y_W x a c₀) ∧
    (∀ x a c₀ : ℂ, (x, a, c₀) ∈ n39_Om → (x, a, c₀ + x) ∈ n39_Om → n34_l_yv x c₀ ≠ 1 →
      n54_y_W x a (c₀ + x) = n54_y_W x a c₀ * n77_oo_BP x a c₀) ∧
    (∀ x a c₀ : ℂ, (x, a, c₀) ∈ n39_Om → (x, a, c₀ + 1) ∈ n39_Om →
      n34_l_yv (-1 / x) (n37_Sc x c₀ + 1 / x) ≠ 1 →
      n54_y_W x a (c₀ + 1) =
        n77_oo_BP (-1 / x) (n37_Sa x a) (n37_Sc x c₀ + 1 / x) * n54_y_W x a c₀) ∧
    (∀ x a c₀ : ℂ, n77_oo_LGood x c₀ → ∀ m n r s : ℤ,
      (n54_y_W x (a + m + n * x) (c₀ + r + s * x))⁻¹ =
        (n77_oo_MP n s x a c₀)⁻¹ * (n54_y_W x a c₀)⁻¹ *
          n77_oo_MP (-m) (-r) (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) ∧
    (∀ x a c₀ : ℂ, n77_oo_LGood (-(starRingEnd ℂ x)) (-(starRingEnd ℂ c₀)) → ∀ m n r s : ℤ,
      n77_oo_OmSi x (a + m + n * x) (c₀ + r + s * x) =
        (n77_oo_MP n s x a c₀)⁻¹ * n77_oo_OmSi x a c₀ *
          n77_oo_MP m r (-1 / x) (n77_oo_Sia x a) (n77_oo_Sic x c₀)) :=
  ⟨fun _ _ _ h ↦ n77_oo_W_sx h, fun _ _ _ h ↦ n77_oo_W_s1 h,
    fun _ _ _ h h' hy ↦ n77_oo_W_tx h h' hy, fun _ _ _ h h' hy ↦ n77_oo_W_t1 h h' hy,
    fun _ _ _ h ↦ n77_oo_Winv_lat h, fun _ _ _ h ↦ n77_oo_OmSi_lat h⟩

end MockTheta.N77
