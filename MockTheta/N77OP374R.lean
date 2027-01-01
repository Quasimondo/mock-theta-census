module

public import MockTheta.N77OP374S
import Mathlib.Tactic

/-!
# v275 Lemma P374 (ii): the relation `S⁴ = I` on `ℍ⁺`

`S²(x, a, c₀) = (x, 1 − a, −c₀ − x)` and `S⁴ = id` exactly. With `d = δ_y/k`
(`Λ_S = 1 ⊕ (d/2)[1, 1; −1, 1]`, `n77_oo_KD`): `d(P₀)d(P₁)d(P₂)d(P₃) = −4` (`P_j = S^jP`), from
the inversion relation `Φ_b(s)Φ_b(−s) = K₀e^{πis²}`, `K₀(x)K₀(−1/x) = 1`, `s(P₂) = −s(P₀)`,
`s(P₃) = −s(P₁)`, `s(P₀)² + s(P₁)² = 0`, `C(x)²C(−1/x)² = 4` and `Σ_j G(P_j) = −3`; hence
`Λ_S(P₃)Λ_S(P₂)Λ_S(P₁)Λ_S(P₀) = I₃`, and by `W(P) = 𝐉(S·P)⁻¹Λ_S(P)𝐉(P)` the four `W`'s
telescope.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54

/-- The action of `S` on `(x, a, c₀)`. -/
def n77_oo_Sp (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (-1 / p.1, n37_Sa p.1 p.2.1, n37_Sc p.1 p.2.2)

lemma n77_oo_Sp2 {x : ℂ} (hx : x ≠ 0) (a c₀ : ℂ) :
    n77_oo_Sp (n77_oo_Sp (x, a, c₀)) = (x, 1 - a, -c₀ - x) := by
  simp only [n77_oo_Sp, n37_Sa, n37_Sc, Prod.mk.injEq]
  refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

lemma n77_oo_Sp4 {x : ℂ} (hx : x ≠ 0) (a c₀ : ℂ) :
    n77_oo_Sp (n77_oo_Sp (n77_oo_Sp (n77_oo_Sp (x, a, c₀)))) = (x, a, c₀) := by
  rw [n77_oo_Sp2 hx, n77_oo_Sp2 hx]; simp only [Prod.mk.injEq]; refine ⟨trivial, by ring, by ring⟩

/-- **Inversion relation** `Φ_b(s)Φ_b(−s) = K₀e^{πis²}` where `N(±s) ≠ 0`. -/
lemma n77_oo_Phi_inv {x : ℂ} (hx : 0 < x.im) {y : ℂ} (hN : z9_N x y ≠ 0) (hN' : z9_N x (-y) ≠ 0) :
    n34_l_Phi x y * n34_l_Phi x (-y) = z9_K0 x * cexp (π * I * y ^ 2) := by
  have hinv := z9_inversion hx y
  have hK := n33_K0_ne hx
  have hE := Complex.exp_ne_zero (π * I * y ^ 2)
  have hDD : z9_D x y * z9_D x (-y) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hinv; exact mul_ne_zero hN hN' hinv
  unfold n34_l_Phi
  rw [neg_neg, n34_l_Psi_of_N hN, n34_l_Psi_of_N hN', neg_sq]
  field_simp
  linear_combination -hinv

lemma n77_oo_K0_S {x : ℂ} (hx : 0 < x.im) : z9_K0 x * z9_K0 (-1 / x) = 1 := by
  have hx0 := z9_ne_zero hx
  rw [n34_K0 hx, n34_K0 (n77_oo_im_S hx), ← Complex.exp_add]
  rw [show π * I * (x + x⁻¹) / 12 + π * I * (-1 / x + (-1 / x)⁻¹) / 12 = 0 by field_simp; ring]
  exact Complex.exp_zero

/-- `C(x) = −2i·e^{−πi/4}/(√2·b)`. -/
def n77_oo_Cb (x : ℂ) : ℂ := -2 * I * cexp (-(π * I / 4)) / ((√2 : ℝ) * z9_b x)

lemma n77_oo_Cb_sq {x : ℂ} (hx : 0 < x.im) : n77_oo_Cb x ^ 2 = 2 * I / x := by
  have hb := z9_b_ne_zero hx
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have he : cexp (-(π * I / 4)) ^ 2 = -I := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * -(π * I / 4) = -(π / 2 * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  unfold n77_oo_Cb
  rw [div_pow, mul_pow, mul_pow, mul_pow, he, h2, z9_b_sq hx, I_sq]
  field_simp

lemma n77_oo_d_form {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    n77_oo_d x a c₀ = n34_l_Phi x (n34_l_s x c₀ 0) * n77_oo_Cb x * cexp (π * I * n54_y_G x a c₀) :=
  n54_y_dk hx a c₀

/-- **`d(P₀)d(P₁)d(P₂)d(P₃) = −4`** at points where `N(±s)` does not vanish at `P` and `S·P`. -/
theorem n77_oo_d_prod {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ)
    (hN0 : z9_N x (n34_l_s x c₀ 0) ≠ 0) (hN0' : z9_N x (-n34_l_s x c₀ 0) ≠ 0)
    (hN1 : z9_N (-1 / x) (n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0)
    (hN1' : z9_N (-1 / x) (-n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0) :
    n77_oo_d x a c₀ * n77_oo_d (-1 / x) (n37_Sa x a) (n37_Sc x c₀) *
      n77_oo_d x (1 - a) (-c₀ - x) *
      n77_oo_d (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)) = -4 := by
  have hx0 := z9_ne_zero hx
  have hx1 := n77_oo_im_S hx
  have hb0 := z9_b_sq hx
  have hb1 := z9_b_sq hx1
  have es2 : n34_l_s x (-c₀ - x) 0 = -n34_l_s x c₀ 0 := by
    unfold n34_l_s; field_simp; ring
  have es3 : n34_l_s (-1 / x) (n37_Sc x (-c₀ - x)) 0 = -n34_l_s (-1 / x) (n37_Sc x c₀) 0 := by
    unfold n34_l_s n37_Sc; field_simp; ring
  have hss : n34_l_s x c₀ 0 ^ 2 + n34_l_s (-1 / x) (n37_Sc x c₀) 0 ^ 2 = 0 := by
    unfold n34_l_s n37_Sc
    rw [mul_pow, mul_pow, hb0, hb1]
    field_simp
    push_cast; ring
  have hG : n54_y_G x a c₀ + n54_y_G (-1 / x) (n37_Sa x a) (n37_Sc x c₀) +
      n54_y_G x (1 - a) (-c₀ - x) + n54_y_G (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)) =
      -3 := by
    unfold n54_y_G n37_Sa n37_Sc; field_simp; ring
  have hC := n77_oo_Cb_sq hx
  have hC1 := n77_oo_Cb_sq hx1
  have hP0 := n77_oo_Phi_inv hx hN0 hN0'
  have hP1 := n77_oo_Phi_inv hx1 hN1 hN1'
  have hK := n77_oo_K0_S hx
  have hexp : cexp (π * I * n54_y_G x a c₀) *
      cexp (π * I * n54_y_G (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) *
      cexp (π * I * n54_y_G x (1 - a) (-c₀ - x)) *
      cexp (π * I * n54_y_G (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x))) = -1 := by
    simp only [← Complex.exp_add]
    rw [show π * I * n54_y_G x a c₀ + π * I * n54_y_G (-1 / x) (n37_Sa x a) (n37_Sc x c₀) +
        π * I * n54_y_G x (1 - a) (-c₀ - x) +
        π * I * n54_y_G (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)) =
        -(π * I) + (-1 : ℤ) * (2 * π * I) by linear_combination π * I * hG,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  have hss' : cexp (π * I * n34_l_s x c₀ 0 ^ 2) *
      cexp (π * I * n34_l_s (-1 / x) (n37_Sc x c₀) 0 ^ 2) = 1 := by
    rw [← Complex.exp_add, show π * I * n34_l_s x c₀ 0 ^ 2 +
      π * I * n34_l_s (-1 / x) (n37_Sc x c₀) 0 ^ 2 = 0 by linear_combination π * I * hss]
    exact Complex.exp_zero
  rw [n77_oo_d_form hx, n77_oo_d_form hx1, n77_oo_d_form hx, n77_oo_d_form hx1, es2, es3]
  have hCC : n77_oo_Cb x ^ 2 * n77_oo_Cb (-1 / x) ^ 2 = 4 := by
    rw [hC, hC1]; field_simp; rw [I_sq]; ring
  set E0 := cexp (π * I * n34_l_s x c₀ 0 ^ 2)
  set E1 := cexp (π * I * n34_l_s (-1 / x) (n37_Sc x c₀) 0 ^ 2)
  calc _ = (n34_l_Phi x (n34_l_s x c₀ 0) * n34_l_Phi x (-n34_l_s x c₀ 0)) *
        (n34_l_Phi (-1 / x) (n34_l_s (-1 / x) (n37_Sc x c₀) 0) *
          n34_l_Phi (-1 / x) (-n34_l_s (-1 / x) (n37_Sc x c₀) 0)) *
        (n77_oo_Cb x ^ 2 * n77_oo_Cb (-1 / x) ^ 2) *
        (cexp (π * I * n54_y_G x a c₀) *
          cexp (π * I * n54_y_G (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) *
          cexp (π * I * n54_y_G x (1 - a) (-c₀ - x)) *
          cexp (π * I * n54_y_G (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)))) := by ring
    _ = -4 := by
      rw [hP0, hP1, hCC, hexp]
      linear_combination (-4) * (E0 * E1) * hK - 4 * hss'

lemma n77_oo_LSd_prod {d₀ d₁ d₂ d₃ : ℂ} (h : d₀ * d₁ * d₂ * d₃ = -4) :
    n77_oo_LSd d₃ * n77_oo_LSd d₂ * n77_oo_LSd d₁ * n77_oo_LSd d₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n77_oo_LSd, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    first | ring1 | linear_combination (-1 / 4 : ℂ) * h

/-- **`Λ_S(S³P)Λ_S(S²P)Λ_S(SP)Λ_S(P) = I₃`** (`Λ_S = K⁻¹Δ_y`, `n77_oo_KD`). -/
theorem n77_oo_Lam4 {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ)
    (hN0 : z9_N x (n34_l_s x c₀ 0) ≠ 0) (hN0' : z9_N x (-n34_l_s x c₀ 0) ≠ 0)
    (hN1 : z9_N (-1 / x) (n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0)
    (hN1' : z9_N (-1 / x) (-n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0) :
    n77_oo_LSd (n77_oo_d (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x))) *
      n77_oo_LSd (n77_oo_d x (1 - a) (-c₀ - x)) *
      n77_oo_LSd (n77_oo_d (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) *
      n77_oo_LSd (n77_oo_d x a c₀) = 1 :=
  n77_oo_LSd_prod (n77_oo_d_prod hx a c₀ hN0 hN0' hN1 hN1')

/-- **`W(S³P)W(S²P)W(SP)W(P) = I₃`** on `ℍ⁺` at generic points. -/
theorem n77_oo_W4 {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ)
    (hN0 : z9_N x (n34_l_s x c₀ 0) ≠ 0) (hN0' : z9_N x (-n34_l_s x c₀ 0) ≠ 0)
    (hN1 : z9_N (-1 / x) (n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0)
    (hN1' : z9_N (-1 / x) (-n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0)
    (h0 : c₀ + x / 2 ∉ n34_mc_P x)
    (h1 : n37_Sc x c₀ + -1 / x / 2 ∉ n34_mc_P (-1 / x))
    (h2 : -c₀ - x + x / 2 ∉ n34_mc_P x)
    (h3 : n37_Sc x (-c₀ - x) + -1 / x / 2 ∉ n34_mc_P (-1 / x)) :
    n54_y_W (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)) * n54_y_W x (1 - a) (-c₀ - x) *
      n54_y_W (-1 / x) (n37_Sa x a) (n37_Sc x c₀) * n54_y_W x a c₀ = 1 := by
  have hx0 := z9_ne_zero hx
  have hx1 := n77_oo_im_S hx
  have eX : -1 / (-1 / x) = x := by field_simp
  have eA1 : n37_Sa (-1 / x) (n37_Sa x a) = 1 - a := by unfold n37_Sa; field_simp; ring
  have eC1 : n37_Sc (-1 / x) (n37_Sc x c₀) = -c₀ - x := by unfold n37_Sc; field_simp; ring
  have eA3 : n37_Sa (-1 / x) (n37_Sa x (1 - a)) = a := by unfold n37_Sa; field_simp; ring
  have eC3 : n37_Sc (-1 / x) (n37_Sc x (-c₀ - x)) = c₀ := by unfold n37_Sc; field_simp; ring
  have W0 := n77_oo_W_upper hx a c₀ h0
  have W1 := n77_oo_W_upper hx1 (n37_Sa x a) (n37_Sc x c₀) h1
  have W2 := n77_oo_W_upper hx (1 - a) (-c₀ - x) h2
  have W3 := n77_oo_W_upper hx1 (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)) h3
  rw [eX, eA1, eC1] at W1
  rw [eX, eA3, eC3] at W3
  have hL := n77_oo_Lam4 hx a c₀ hN0 hN0' hN1 hN1'
  rw [W0, W1, W2, W3]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (n77_oo_frame_unit hx1 _ _),
    Matrix.mul_nonsing_inv_cancel_left _ _ (n77_oo_frame_unit hx _ _),
    Matrix.mul_nonsing_inv_cancel_left _ _ (n77_oo_frame_unit hx1 _ _)]
  have hL' : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      n77_oo_LSd (n77_oo_d (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x))) *
        (n77_oo_LSd (n77_oo_d x (1 - a) (-c₀ - x)) *
        (n77_oo_LSd (n77_oo_d (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) *
        (n77_oo_LSd (n77_oo_d x a c₀) * M))) = M := fun M ↦ by
    simp only [← Matrix.mul_assoc]; rw [hL, Matrix.one_mul]
  rw [hL', Matrix.nonsing_inv_mul _ (n77_oo_frame_unit hx _ _)]

/-- **v275 Lemma P374 (ii)** (the `S⁴ = I` relation on `ℍ⁺`):
`Λ_S(S³P)Λ_S(S²P)Λ_S(SP)Λ_S(P) = I₃` and `Ω_S(P)Ω_S(SP)Ω_S(S²P)Ω_S(S³P) = I₃`, with
`Λ_S = K⁻¹Δ_y = 1 ⊕ (δ_y/2k)[1, 1; −1, 1]` and `Ω_S = W⁻¹`.

Scope: Lean coordinates, `S·(x, a, c₀) = (−1/x, (a − ½)/x + ½, (c₀ + ½)/x + ½)`,
`S²·(x, a, c₀) = (x, 1 − a, −c₀ − x)` (`n77_oo_Sp2`, `S⁴ = id`: `n77_oo_Sp4`); `Im x > 0`. The
`Λ` identity is stated at points where `N(±s₀) ≠ 0` at `P` and at `S·P` (the inversion relation
is used in the form `Φ_b(s)Φ_b(−s) = K₀(x)e^{πis²}` of `z9_inversion`, valid with that proviso);
the `Ω` identity in addition at points with `κ ∉ P` at all four `S^jP` (where `W` is given by its
formula). Both are identities of meromorphic functions, so the provisos only exclude a countable
union of hyperplanes.
[formalises: v275 Lemma P374 (ii)] -/
theorem n77_oo_P374_ii {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ)
    (hN0 : z9_N x (n34_l_s x c₀ 0) ≠ 0) (hN0' : z9_N x (-n34_l_s x c₀ 0) ≠ 0)
    (hN1 : z9_N (-1 / x) (n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0)
    (hN1' : z9_N (-1 / x) (-n34_l_s (-1 / x) (n37_Sc x c₀) 0) ≠ 0) :
    (n37_K (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)))⁻¹ *
        n37_Del (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)) *
      ((n37_K x (1 - a) (-c₀ - x))⁻¹ * n37_Del x (1 - a) (-c₀ - x)) *
      ((n37_K (-1 / x) (n37_Sa x a) (n37_Sc x c₀))⁻¹ *
        n37_Del (-1 / x) (n37_Sa x a) (n37_Sc x c₀)) *
      ((n37_K x a c₀)⁻¹ * n37_Del x a c₀) = 1 ∧
    (c₀ + x / 2 ∉ n34_mc_P x → n37_Sc x c₀ + -1 / x / 2 ∉ n34_mc_P (-1 / x) →
      -c₀ - x + x / 2 ∉ n34_mc_P x → n37_Sc x (-c₀ - x) + -1 / x / 2 ∉ n34_mc_P (-1 / x) →
      (n54_y_W x a c₀)⁻¹ * (n54_y_W (-1 / x) (n37_Sa x a) (n37_Sc x c₀))⁻¹ *
        (n54_y_W x (1 - a) (-c₀ - x))⁻¹ *
        (n54_y_W (-1 / x) (n37_Sa x (1 - a)) (n37_Sc x (-c₀ - x)))⁻¹ = 1) := by
  refine ⟨?_, fun h0 h1 h2 h3 ↦ ?_⟩
  · simp only [n77_oo_KD]; exact n77_oo_Lam4 hx a c₀ hN0 hN0' hN1 hN1'
  · have h := n77_oo_W4 hx a c₀ hN0 hN0' hN1 hN1' h0 h1 h2 h3
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]
    simp only [← Matrix.mul_assoc]
    rw [h, inv_one]

end MockTheta.N77
