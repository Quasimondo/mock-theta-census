module

public import MockTheta.N54FLemmaU
public import MockTheta.N54FProp1
import Mathlib.Tactic

/-!
# Proposition Q (i) of v30: the two difference equations of `𝐒` on `ℂ \ (−∞, 0]`

Notation of v30: `z = e^{2πia}`, `q = e(x)`, `p = e(−1/(2x))`, `T = p·e^{2πia/x}`,
`L·y = y(a) − zq·y(a + x) − zq²·y(a + 2x)`, `𝐒 = n33_S` (Proposition E),
`𝐀(z) = n54_f_A q z`, `𝐂 = [1, −1, 0; 0, p, −p/T; 0, −1, 0]` (`n58_C`, v31 §2).

* `n58_F_rec`: `F(z) − zq·F(zq) − zq²·F(zq²) = 1` for `|q| < 1`;
* `n58_S_A_upper`, `n58_S_C_upper`: `𝐒(a + x) = 𝐒(a)·𝐀(z)` and `𝐒(a + 1) = 𝐂·𝐒(a)` for
  `Im x > 0` (the `b`-recursion (B1) of v12, Theorem Z of v18, `J(u) + J(u + 1/b) = I(u)`);
* `n58_eq_slit`: the identity theorem on `ℂ \ (−∞, 0]` from the upper half-plane;
* `n58_S_A`, `n58_S_C`: both relations on `ℂ \ (−∞, 0]`;
* `n58_propQ_i`: **Proposition Q (i)** of v30.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular
  QSeries.Analytic

/-- `𝐂(a, x) = [1, −1, 0; 0, p, −p/T; 0, −1, 0]`, `T = p·e^{2πia/x}` (v31 §2). -/
def n58_C (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -1, 0; 0, n21_p x, -(n21_p x / n27_d_T x a); 0, -1, 0]

/-! ### The trivial series -/

/-- `F(z) − zq·F(zq) − zq²·F(zq²) = 1` for `|q| < 1`. -/
theorem n58_F_rec {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    n21_F q z - z * q * n21_F q (z * q) - z * q ^ 2 * n21_F q (z * q ^ 2) = 1 := by
  have hs := fun w ↦ n21_a_summable_F hq w
  have key : ∀ n : ℕ, q ^ ((n + 1) * (n + 1 + 1) / 2) * z ^ (n + 1) * (-q; q)_(n + 1) =
      z * q * (q ^ (n * (n + 1) / 2) * (z * q) ^ n * (-q; q)_n) +
        z * q ^ 2 * (q ^ (n * (n + 1) / 2) * (z * q ^ 2) ^ n * (-q; q)_n) := by
    intro n
    have e : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [this]; omega
    rw [qPochhammer_succ', e, pow_add]
    ring
  unfold n21_F
  rw [(hs z).tsum_eq_zero_add]
  simp only [key]
  rw [((hs _).mul_left _).tsum_add ((hs _).mul_left _), tsum_mul_left, tsum_mul_left]
  simp only [zero_add, Nat.zero_div, pow_zero, qPochhammer_zero, mul_one]
  ring

/-! ### The shift `a → a + x` above the axis -/

section upper

variable {x : ℂ} {δ : ℝ}

lemma n58_i_L (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) {c : ℂ}
    (hc : cexp (-(2 * π * I * c)) = 1) :
    n27_d_pre x a * n21_I x δ ((a - c) / z9_b x) - cexp (2 * π * I * a) * qOf x *
      (n27_d_pre x (a + x) * n21_I x δ ((a + x - c) / z9_b x)) -
        cexp (2 * π * I * a) * qOf x ^ 2 *
          (n27_d_pre x (a + 2 * x) * n21_I x δ ((a + 2 * x - c) / z9_b x)) = 0 := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have h := (n21_B1 hx hδ hδ' ((a - c) / z9_b x)).2
  have e1 : (a - c) / z9_b x + z9_b x = (a + x - c) / z9_b x := by
    rw [eq_div_iff hb, add_mul, div_mul_cancel₀ _ hb]; linear_combination hb2
  have e2 : (a - c) / z9_b x + 2 * z9_b x = (a + 2 * x - c) / z9_b x := by
    rw [eq_div_iff hb, add_mul, div_mul_cancel₀ _ hb]; linear_combination 2 * hb2
  have e3 : 2 * π * I * ((a - c) / z9_b x) * z9_b x = 2 * π * I * a + -(2 * π * I * c) := by
    field_simp; ring
  rw [e1, e2, e3, Complex.exp_add, hc, mul_one] at h
  set I0 := n21_I x δ ((a - c) / z9_b x)
  set I1 := n21_I x δ ((a + x - c) / z9_b x)
  set I2 := n21_I x δ ((a + 2 * x - c) / z9_b x)
  set Z := cexp (2 * π * I * a)
  have f1 : n27_d_pre x (a + x) = n27_d_pre x a * cexp (-(π * I * x)) := by
    unfold n27_d_pre
    rw [show -(π * I * (a + x)) = -(π * I * a) + -(π * I * x) by ring, Complex.exp_add]; ring
  have f2 : n27_d_pre x (a + 2 * x) = n27_d_pre x a * cexp (-(π * I * x)) ^ 2 := by
    unfold n27_d_pre
    rw [show -(π * I * (a + 2 * x)) = -(π * I * a) + (-(π * I * x) + -(π * I * x)) by ring,
      Complex.exp_add, Complex.exp_add]; ring
  have f3 : qOf x = qOf (x / 2) ^ 2 := by
    rw [qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have f4 : qOf (x / 2) * cexp (-(π * I * x)) = 1 := by
    rw [qOf, ← Complex.exp_add]; rw [show 2 * π * I * (x / 2) + -(π * I * x) = 0 by ring]
    exact Complex.exp_zero
  rw [f1, f2, f3]
  set Qh := qOf (x / 2)
  set N := cexp (-(π * I * x))
  set P := n27_d_pre x a
  rw [show P * I0 = P * (Qh * Z * (I1 + Qh * I2)) by rw [← h]]
  linear_combination (-(Z * Qh * P * I1) - Z * P * I2 * Qh ^ 2 * (Qh * N + 1)) * f4

end upper

lemma n58_T_shift {x : ℂ} (hx0 : x ≠ 0) (a : ℂ) : n27_d_T x (a + x) = n27_d_T x a := by
  rw [n27_d_T, n27_d_T, show 2 * π * I * (a + x) / x = 2 * π * I * a / x + 2 * π * I by
    field_simp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma n58_z_shift (x a : ℂ) : cexp (2 * π * I * (a + x)) = cexp (2 * π * I * a) * qOf x := by
  rw [qOf, ← Complex.exp_add]; congr 1; ring

lemma n58_z_shift2 (x a : ℂ) :
    cexp (2 * π * I * (a + 2 * x)) = cexp (2 * π * I * a) * qOf x ^ 2 := by
  rw [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

section upper2

variable {x : ℂ} {δ : ℝ}

/-- Theorem Z of v18 in the entries of `𝐒`: `𝒥(a) = F(z) + 𝒲(T)·𝒾₁(a) − pT·𝒲(p²T)·𝒾₀(a)`. -/
lemma n58_J_rowZ (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_cJ x δ a = n21_F (qOf x) (cexp (2 * π * I * a)) +
      n21_W (n21_p x) (n27_d_T x a) * n27_d_i1 x δ a -
        n21_p x * n27_d_T x a * n21_W (n21_p x) (n21_p x ^ 2 * n27_d_T x a) * n27_d_i0 x δ a := by
  rw [(n21_thmZ hx hδ hδ' a).2.2.1]
  unfold n27_d_cJ n27_d_i0 n27_d_i1 n27_d_pre n27_d_T
  ring

lemma n58_i0_L (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_i0 x δ a - cexp (2 * π * I * a) * qOf x * n27_d_i0 x δ (a + x) -
      cexp (2 * π * I * a) * qOf x ^ 2 * n27_d_i0 x δ (a + 2 * x) = 0 := by
  have h := n58_i_L hx hδ hδ' a (c := 0) (by simp)
  simp only [sub_zero] at h
  exact h

lemma n58_i1_L (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_i1 x δ a - cexp (2 * π * I * a) * qOf x * n27_d_i1 x δ (a + x) -
      cexp (2 * π * I * a) * qOf x ^ 2 * n27_d_i1 x δ (a + 2 * x) = 0 := by
  have h := n58_i_L hx hδ hδ' a (c := 1) (by
    rw [mul_one, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one])
  exact h

lemma n58_J_L (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_cJ x δ a - cexp (2 * π * I * a) * qOf x * n27_d_cJ x δ (a + x) -
      cexp (2 * π * I * a) * qOf x ^ 2 * n27_d_cJ x δ (a + 2 * x) = 1 := by
  have hx0 := z9_ne_zero hx
  have hT1 := n58_T_shift hx0 a
  have hT2 : n27_d_T x (a + 2 * x) = n27_d_T x a := by
    rw [show a + 2 * x = a + x + x by ring, n58_T_shift hx0, hT1]
  rw [n58_J_rowZ hx hδ hδ' a, n58_J_rowZ hx hδ hδ' (a + x), n58_J_rowZ hx hδ hδ' (a + 2 * x),
    hT1, hT2, n58_z_shift, n58_z_shift2]
  have hF := n58_F_rec (z9_norm_Q_lt_one hx) (cexp (2 * π * I * a))
  rw [show z9_Q x = qOf x from rfl] at hF
  linear_combination hF + n21_W (n21_p x) (n27_d_T x a) * n58_i1_L hx hδ hδ' a -
    n21_p x * n27_d_T x a * n21_W (n21_p x) (n21_p x ^ 2 * n27_d_T x a) * n58_i0_L hx hδ hδ' a

/-- `𝐒(a + x) = 𝐒(a)·𝐀(z)` for the matrix of Theorem 20. -/
lemma n58_S_A_n27 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_S x δ (a + x) = n27_d_S x δ a * n54_f_A (qOf x) (cexp (2 * π * I * a)) := by
  have hz : cexp (2 * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hq : qOf x ≠ 0 := qOf_ne_zero _
  have e : a + x + x = a + 2 * x := by ring
  have h0 := n58_J_L hx hδ hδ' a
  have h1 := n58_i0_L hx hδ hδ' a
  have h2 := n58_i1_L hx hδ hδ' a
  set Z := cexp (2 * π * I * a)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n27_d_S, n54_f_A, Matrix.mul_apply, Fin.sum_univ_three, e] <;>
    field_simp <;>
    first | linear_combination -h0 | linear_combination -h1 | linear_combination -h2

end upper2

/-! ### The shift `a → a + 1` above the axis -/

section upper3

variable {x : ℂ} {δ : ℝ}

lemma n58_pre_one (x a : ℂ) : n27_d_pre x (a + 1) = -n27_d_pre x a := by
  unfold n27_d_pre
  have h : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [show -(π * I * (a + 1)) = -(π * I * a) + -(π * I) by ring, Complex.exp_add, h]
  ring

lemma n58_J_one (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_cJ x δ (a + 1) = n27_d_cJ x δ a - n27_d_i0 x δ a := by
  have h := n21_J_add_J hx hδ hδ' (a / z9_b x)
  unfold n27_d_cJ n27_d_i0
  rw [n58_pre_one, add_div, ← h]
  ring

lemma n58_i1_one (x : ℂ) (δ : ℝ) (a : ℂ) : n27_d_i1 x δ (a + 1) = -n27_d_i0 x δ a := by
  unfold n27_d_i1 n27_d_i0
  rw [n58_pre_one, add_sub_cancel_right]
  ring

lemma n58_i0_one (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_i0 x δ (a + 1) =
      n21_p x * n27_d_i0 x δ a - n21_p x / n27_d_T x a * n27_d_i1 x δ a := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hp := n21_p_ne x
  have h := (n21_B1 hx hδ hδ' ((a - 1) / z9_b x)).1
  have e1 : (a - 1) / z9_b x + 1 / z9_b x = a / z9_b x := by field_simp; ring
  have e2 : (a - 1) / z9_b x + 2 / z9_b x = (a + 1) / z9_b x := by field_simp; ring
  have e3 : cexp (2 * π * I * ((a - 1) / z9_b x) / z9_b x) =
      cexp (2 * π * I * a / x) * n21_p x ^ 2 := by
    rw [mul_div_assoc, n21_div_b_sq hx, n21_a_p_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  rw [e1, e2, e3] at h
  have hT : n27_d_T x a ≠ 0 := mul_ne_zero hp (Complex.exp_ne_zero _)
  unfold n27_d_i0 n27_d_i1
  rw [n58_pre_one, h]
  unfold n27_d_T at hT ⊢
  field_simp
  ring

/-- `𝐒(a + 1) = 𝐂·𝐒(a)` for the matrix of Theorem 20. -/
lemma n58_S_C_n27 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ) :
    n27_d_S x δ (a + 1) = n58_C x a * n27_d_S x δ a := by
  have e : a + 1 + x = a + x + 1 := by ring
  have hT := n58_T_shift (z9_ne_zero hx) a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n27_d_S, n58_C, Matrix.mul_apply, Fin.sum_univ_three, e, n58_J_one hx hδ hδ',
      n58_i1_one, n58_i0_one hx hδ hδ', hT] <;> ring

end upper3

/-! ### `𝐒 = n33_S` above the axis, and the continuation -/

lemma n58_S_A_upper {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n33_S x (a + x) = n33_S x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) := by
  have hδ := n33_d0_adm (n33_upper_slit hx)
  rw [← n33_arg_b_upper hx] at hδ
  rw [n33_S_upper hx hδ.1 hδ.2, n33_S_upper hx hδ.1 hδ.2]
  exact n58_S_A_n27 hx hδ.1 hδ.2 a

lemma n58_S_C_upper {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n33_S x (a + 1) = n58_C x a * n33_S x a := by
  have hδ := n33_d0_adm (n33_upper_slit hx)
  rw [← n33_arg_b_upper hx] at hδ
  rw [n33_S_upper hx hδ.1 hδ.2, n33_S_upper hx hδ.1 hδ.2]
  exact n58_S_C_n27 hx hδ.1 hδ.2 a

/-- The identity theorem on `ℂ \ (−∞, 0]`, from the upper half-plane. -/
theorem n58_eq_slit {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane)
    (hg : DifferentiableOn ℂ g slitPlane) (h : ∀ x : ℂ, 0 < x.im → f x = g x) {x : ℂ}
    (hx : x ∈ slitPlane) : f x = g x := by
  have hev : f =ᶠ[𝓝 I] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
      (show (0 : ℝ) < I.im by simp)] with y (hy : 0 < y.im)
    exact h y hy
  exact (hf.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_slitPlane) n33_isPreconnected_slit (Or.inr (by simp)) hev hx

lemma n58_S_entry_holo (c : ℂ) (k : ℂ) (i j : Fin 3) :
    DifferentiableOn ℂ (fun x : ℂ ↦ n33_S x (c + k * x) i j) slitPlane :=
  (n33_S_holo i j).comp (f := fun x : ℂ ↦ (c + k * x, x)) (by fun_prop)
    fun _ hx ↦ ⟨mem_univ _, hx⟩

lemma n58_slit_ne {x : ℂ} (hx : x ∈ slitPlane) : x ≠ 0 := slitPlane_ne_zero hx

lemma n58_A_holo (z : ℂ) (k j : Fin 3) :
    Differentiable ℂ (fun x : ℂ ↦ n54_f_A (qOf x) z k j) := by
  have hq : Differentiable ℂ fun x : ℂ ↦ qOf x := by unfold qOf; fun_prop
  have h1 : Differentiable ℂ fun x : ℂ ↦ (qOf x ^ 2)⁻¹ * z⁻¹ :=
    ((hq.pow 2).inv fun x ↦ pow_ne_zero _ (qOf_ne_zero _)).mul_const _
  have h2 : Differentiable ℂ fun x : ℂ ↦ (qOf x)⁻¹ := hq.inv fun x ↦ qOf_ne_zero _
  fin_cases k <;> fin_cases j <;> simp [n54_f_A] <;> assumption

lemma n58_C_holo (a : ℂ) (k j : Fin 3) :
    DifferentiableOn ℂ (fun x : ℂ ↦ n58_C x a k j) slitPlane := by
  intro x hx
  have hx0 := n58_slit_ne hx
  have hp : DifferentiableAt ℂ (fun x : ℂ ↦ n21_p x) x := by
    unfold n21_p qOf; fun_prop (disch := assumption)
  have hpT : DifferentiableAt ℂ (fun x : ℂ ↦ n21_p x / n27_d_T x a) x := by
    unfold n27_d_T
    refine hp.div (hp.mul ?_) (mul_ne_zero (n21_p_ne x) (Complex.exp_ne_zero _))
    fun_prop (disch := assumption)
  refine DifferentiableAt.differentiableWithinAt ?_
  fin_cases k <;> fin_cases j <;> simp [n58_C] <;> fun_prop

/-- `𝐒(a + x) = 𝐒(a)·𝐀(z)` on `ℂ \ (−∞, 0]`. -/
theorem n58_S_A {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) :
    n33_S x (a + x) = n33_S x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) := by
  ext i j
  refine n58_eq_slit (f := fun x ↦ n33_S x (a + x) i j)
    (g := fun x ↦ (n33_S x a * n54_f_A (qOf x) (cexp (2 * π * I * a))) i j) ?_ ?_
    (fun x hx ↦ by rw [n58_S_A_upper hx]) hx
  · simpa using n58_S_entry_holo a 1 i j
  · have h := fun k ↦ (by simpa using n58_S_entry_holo a 0 i k :
      DifferentiableOn ℂ (fun x : ℂ ↦ n33_S x a i k) slitPlane)
    have hA := fun k ↦ (n58_A_holo (cexp (2 * π * I * a)) k j).differentiableOn (s := slitPlane)
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((h 0).mul (hA 0)).add ((h 1).mul (hA 1))).add ((h 2).mul (hA 2))

/-- `𝐒(a + 1) = 𝐂(a, x)·𝐒(a)` on `ℂ \ (−∞, 0]`. -/
theorem n58_S_C {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) :
    n33_S x (a + 1) = n58_C x a * n33_S x a := by
  ext i j
  refine n58_eq_slit (f := fun x ↦ n33_S x (a + 1) i j)
    (g := fun x ↦ (n58_C x a * n33_S x a) i j) ?_ ?_
    (fun x hx ↦ by rw [n58_S_C_upper hx]) hx
  · simpa using n58_S_entry_holo (a + 1) 0 i j
  · have h := fun k ↦ (by simpa using n58_S_entry_holo a 0 k j :
      DifferentiableOn ℂ (fun x : ℂ ↦ n33_S x a k j) slitPlane)
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((n58_C_holo a i 0).mul (h 0)).add ((n58_C_holo a i 1).mul (h 1))).add
      ((n58_C_holo a i 2).mul (h 2))

/-- **Proposition Q (i)** of v30. For all `x ∈ ℂ \ (−∞, 0]` and `a ∈ ℂ` (`z = e^{2πia}`,
`q = e(x)`, `L·y = y(a) − zq·y(a + x) − zq²·y(a + 2x)`): `L·𝒥 = 1`, `L·𝒾₀ = L·𝒾₁ = 0` and
`𝐒(a + x, x) = 𝐒(a, x)·𝐀(z)`; also `𝒥(a) − 𝒥(a + 1) = 𝒾₀(a)` and the recursion of the `𝒾` in
the shift `a → a + 1`: `𝒾₁(a + 1) = −𝒾₀(a)`, `𝒾₀(a + 1) = p·𝒾₀(a) − (p/T)·𝒾₁(a)`, that is
`𝐒(a + 1, x) = 𝐂·𝐒(a, x)`.

Scope: `𝐒 = n33_S` (Proposition E), `𝒥, 𝒾₀, 𝒾₁ = n33_cJ, n33_i0, n33_i1`, `𝐀(z) = n54_f_A q z`,
`p = n21_p x`, `T = n27_d_T x a = p·e^{2πia/x}`, `𝐂 = n58_C x a`; the recursion of the `𝒾` is
the one of v31 §2 (`I((a−1)/b) = T·[I(a/b) + I((a+1)/b)/p]`, v29 §3). Proof as in the text.
[formalises: v30 Proposition Q (i)] -/
theorem n58_propQ_i {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) :
    (n33_cJ x a - cexp (2 * π * I * a) * qOf x * n33_cJ x (a + x) -
        cexp (2 * π * I * a) * qOf x ^ 2 * n33_cJ x (a + 2 * x) = 1 ∧
      n33_i0 x a - cexp (2 * π * I * a) * qOf x * n33_i0 x (a + x) -
        cexp (2 * π * I * a) * qOf x ^ 2 * n33_i0 x (a + 2 * x) = 0 ∧
      n33_i1 x a - cexp (2 * π * I * a) * qOf x * n33_i1 x (a + x) -
        cexp (2 * π * I * a) * qOf x ^ 2 * n33_i1 x (a + 2 * x) = 0) ∧
    n33_S x (a + x) = n33_S x a * n54_f_A (qOf x) (cexp (2 * π * I * a)) ∧
    n33_cJ x a - n33_cJ x (a + 1) = n33_i0 x a ∧
    n33_i1 x (a + 1) = -n33_i0 x a ∧
    n33_i0 x (a + 1) = n21_p x * n33_i0 x a - n21_p x / n27_d_T x a * n33_i1 x a ∧
    n33_S x (a + 1) = n58_C x a * n33_S x a := by
  have hA := n58_S_A hx a
  have hC := n58_S_C hx a
  have hz : cexp (2 * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hq : qOf x ≠ 0 := qOf_ne_zero _
  have e : a + x + x = a + 2 * x := by ring
  have r0 := congrFun (congrFun hA 0) 2
  have r1 := congrFun (congrFun hA 1) 2
  have r2 := congrFun (congrFun hA 2) 2
  have c0 := congrFun (congrFun hC 0) 1
  have c1 := congrFun (congrFun hC 1) 1
  have c2 := congrFun (congrFun hC 2) 1
  set Z := cexp (2 * π * I * a)
  simp [n33_S, n54_f_A, n58_C, Matrix.mul_apply, Fin.sum_univ_three, e] at r0 r1 r2 c0 c1 c2
  refine ⟨⟨?_, ?_, ?_⟩, hA, ?_, c2, ?_, hC⟩
  · rw [r0]; field_simp; ring
  · rw [r1]; field_simp; ring
  · rw [r2]; field_simp; ring
  · rw [c0]; ring
  · rw [c1]; ring

end MockTheta.N58
