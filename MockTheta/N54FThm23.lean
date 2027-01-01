module

public import MockTheta.N54FProp1
import Mathlib.Tactic

/-!
# Theorem 23 of v32 and Theorem 22 of v31: `Ω_γ` on `ℂ \ (−∞, −½]`

* `n54_f_Om3`: `Ω⁽³⁾(a, x) = 𝐒(a, x + 1)⁻¹·𝐒ᶜ(a′, x′ − 1)`;
* `n54_f_theorem23`: **Theorem 23** of v32: `Ω_γ = Ω⁽³⁾` above the axis, and `Ω⁽³⁾` is holomorphic
  in `(a, x)` on `ℂ × (ℂ \ (−∞, −½])`;
* `n54_f_Om3_eq_Om`, `n54_f_Om3_eq_Om2`: `Ω⁽³⁾ = Ω⁽¹⁾` on `ℂ \ (−∞, 0]` and `Ω⁽³⁾ = Ω⁽²⁾` on
  `ℂ \ ((−∞, −½] ∪ [0, ∞))` (identity theorem; the Corollary of v32 §1);
* `n54_f_theorem22`: **Theorem 22** of v31 (with the point `x = 0`, as corrected in v31/v32).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 QSeries.Modular QSeries.Analytic

/-- `Ω⁽³⁾(a, x) = 𝐒(a, x + 1)⁻¹·𝐒ᶜ(a′, x′ − 1)` (v32 Theorem 23). -/
def n54_f_Om3 (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n33_S (x + 1) a)⁻¹ * n54_f_Sc (n54_f_xp x - 1) (n54_f_ap x a)

/-- `ℂ \ (−∞, −½]`. -/
def n54_f_D : Set ℂ := {x | x.im ≠ 0 ∨ -(1 / 2) < x.re}

/-- The inverse of `C_T`. -/
def n54_f_CTi : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (1 - I) / 2, (1 + I) / 2; 0, (1 + I) / 2, (1 - I) / 2]

lemma n54_f_CT_CTi : n54_f_CT * n54_f_CTi = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n54_f_CT, n54_f_CTi, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp [I_sq] <;> ring

/-! ### Domains -/

lemma n54_f_D_add_one {x : ℂ} (hx : x ∈ n54_f_D) : x + 1 ∈ slitPlane := by
  rcases hx with h | h
  · right; simpa using h
  · left; simp; linarith

lemma n54_f_D_one_add {x : ℂ} (hx : x ∈ n54_f_D) : 1 + 2 * x ≠ 0 := by
  intro h
  have : x = -(1 / 2) := by linear_combination h / 2
  rw [this] at hx
  rcases hx with h | h <;> norm_num at h

lemma n54_f_xp_sub_one {x : ℂ} (h1 : 1 + 2 * x ≠ 0) :
    -(n54_f_xp x - 1) = (1 + x) / (1 + 2 * x) := by
  rw [n54_f_xp, div_sub_one h1, ← neg_div]; congr 1; ring

lemma n54_f_D_xp {x : ℂ} (hx : x ∈ n54_f_D) : -(n54_f_xp x - 1) ∈ slitPlane := by
  have h1 := n54_f_D_one_add hx
  rw [n54_f_xp_sub_one h1]
  by_cases hi : x.im = 0
  · have h : -(1 / 2) < x.re := hx.resolve_left (not_not.2 hi)
    left
    have hx' : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [hx', show (1 : ℂ) + x.re = ((1 + x.re : ℝ) : ℂ) by norm_cast,
      show (1 : ℂ) + 2 * x.re = ((1 + 2 * x.re : ℝ) : ℂ) by norm_cast, ← ofReal_div, ofReal_re]
    exact div_pos (by linarith) (by linarith)
  · right
    rw [div_im]
    simp only [add_re, one_re, mul_re, add_im, one_im, mul_im]
    norm_num
    have hn : 0 < normSq (1 + 2 * x) := normSq_pos.2 h1
    rw [div_sub_div_same]
    refine div_ne_zero ?_ hn.ne'
    intro h; apply hi; linarith

lemma n54_f_slit_D {x : ℂ} (hx : x ∈ slitPlane) : x ∈ n54_f_D := by
  rcases hx with h | h
  · right; linarith
  · left; exact h

lemma n54_f_D2_D {x : ℂ} (hx : x ∈ n54_f_D2) : x ∈ n54_f_D := by
  rcases hx with h | h
  · left; exact h
  · right; exact h.1

/-! ### Theorem 23 above the axis -/

/-- `√(x′ − 1) = i·√(x + 1)·(1 + 2x)^{−1/2}` for `Im x > 0`. -/
lemma n54_f_sqrt_X2 {x : ℂ} (hx : 0 < x.im) :
    Complex.sqrt (n54_f_xp x - 1) =
      I * Complex.sqrt (x + 1) * (Complex.sqrt (1 + 2 * x))⁻¹ := by
  have h1 := n54_f_one_add_ne (Or.inr hx.ne' : x ∈ slitPlane)
  apply sqrt_eq_of_sq_of_im_pos
  · rw [mul_pow, mul_pow, inv_pow, sqrt_sq_self, sqrt_sq_self, I_sq, n54_f_xp, div_sub_one h1]
    field_simp; ring
  · simpa using n54_f_xp_upper hx
  · obtain ⟨h2, h3⟩ := n54_f_v_signs hx
    have hX : 0 < (x + 1).im := by simpa using hx
    have h4 := re_sqrt_pos (Or.inr hX.ne' : x + 1 ∈ slitPlane)
    have h5 := im_sqrt_pos hX
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, zero_sub]
    nlinarith [mul_pos h4 h2, mul_pos h5 (neg_pos.2 h3)]

/-- `i·δ(a, x + 1) = λ(a, x)·δ(a′, x′ − 1)` (v32, proof of Theorem 23). -/
lemma n54_f_del_ratio3 {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    I * n27_d_del (x + 1) a = n54_f_lam x a * n27_d_del (n54_f_xp x - 1) (n54_f_ap x a) := by
  have hx0 := n54_f_ne_zero hx
  have h1 := n54_f_one_add_ne (Or.inr hx.ne' : x ∈ slitPlane)
  have hX1 : 0 < (x + 1).im := by simpa using hx
  have hX2 : 0 < (n54_f_xp x - 1).im := by simpa using n54_f_xp_upper hx
  have hx10 : x + 1 ≠ 0 := n54_f_ne_zero hX1
  have hb := MockTheta.Z7.z7_sqrt_ne hx10
  have hw : Complex.sqrt (1 + 2 * x) ≠ 0 := MockTheta.Z7.z7_sqrt_ne h1
  rw [n54_f_del_eq hX1, n54_f_del_eq hX2, n54_f_sqrt_X2 hx, n54_f_lam, n54_f_cpow_half]
  have e : cexp (2 * π * I * (-(5 * (x + 1) / 24)) + 2 * π * I * (1 / 24 * (-1 / (x + 1)) / 2) +
      (-(π * I * a) - π * I * a ^ 2 / (2 * (x + 1)))) =
      -(cexp (π * I / 12) * cexp (-(5 * π * I * x * n54_f_xp x / 6)) *
      cexp (-(π * I * (a - n54_f_ap x a))) * cexp (-(π * I * a * n54_f_ap x a)) *
      cexp (2 * π * I * (-(5 * (n54_f_xp x - 1) / 24)) +
        2 * π * I * (1 / 24 * (-1 / (n54_f_xp x - 1)) / 2) +
        (-(π * I * n54_f_ap x a) - π * I * n54_f_ap x a ^ 2 / (2 * (n54_f_xp x - 1))))) := by
    have h3 : x - (1 + 2 * x) ≠ 0 := by
      intro h; apply hx10; linear_combination -h
    have h4 : -1 - x ≠ 0 := by
      intro h; apply hx10; linear_combination -h
    have hE : 2 * π * I * (-(5 * (x + 1) / 24)) + 2 * π * I * (1 / 24 * (-1 / (x + 1)) / 2) +
        (-(π * I * a) - π * I * a ^ 2 / (2 * (x + 1))) =
        π * I / 12 + -(5 * π * I * x * n54_f_xp x / 6) + -(π * I * (a - n54_f_ap x a)) +
        -(π * I * a * n54_f_ap x a) + (2 * π * I * (-(5 * (n54_f_xp x - 1) / 24)) +
        2 * π * I * (1 / 24 * (-1 / (n54_f_xp x - 1)) / 2) +
        (-(π * I * n54_f_ap x a) - π * I * n54_f_ap x a ^ 2 / (2 * (n54_f_xp x - 1)))) +
        -(π * I) := by
      rw [n54_f_xp, n54_f_ap]; field_simp; ring
    rw [hE]
    simp only [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [e]
  field_simp
  ring_nf
  simp [I_sq]

/-- `𝐉(a′; x′) = Λ·𝐉(a; x)·Ω⁽³⁾(a, x)` for `Im x > 0`. -/
lemma n54_f_gamma3 {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_Jq (n54_f_xp x) (n54_f_ap x a) = n54_f_Lam x a * n27_d_Jq x a * n54_f_Om3 x a := by
  have hx0 := n54_f_ne_zero hx
  have h1 := n54_f_one_add_ne (Or.inr hx.ne' : x ∈ slitPlane)
  have hX1 : 0 < (x + 1).im := by simpa using hx
  have hX2 : 0 < (n54_f_xp x - 1).im := by simpa using n54_f_xp_upper hx
  have hx10 : x + 1 ≠ 0 := n54_f_ne_zero hX1
  have hX20 : n54_f_xp x - 1 ≠ 0 := n54_f_ne_zero hX2
  set X₂ := n54_f_xp x - 1
  set a' := n54_f_ap x a
  have hT1 := n54_f_thm20 hX1 a
  have hP2 := n54_f_prop1 hX2 a'
  -- the dual frames: `1/(x + 1) = 1/X₂ + 2` and `a/(x + 1) = −a′/X₂`
  have h1x : 1 + x ≠ 0 := by rwa [add_comm]
  have hX2eq : X₂ = -(1 + x) / (1 + 2 * x) := by
    rw [← neg_neg X₂, n54_f_xp_sub_one h1, neg_div]
  have hinv : 1 / (x + 1) = 1 / X₂ + 2 := by
    rw [hX2eq]; field_simp; ring
  have hdiv : a / (x + 1) = -a' / X₂ := by
    rw [hX2eq]; simp only [a', n54_f_ap]
    rw [neg_div, neg_div, div_neg, neg_neg, div_div_div_cancel_right₀ h1, add_comm]
  have hE : n27_d_Jt (x + 1) a = n54_f_E * n27_d_Jt X₂ (-a') := n54_f_Jt_E hinv hdiv
  have hEE : n54_f_E * n54_f_E = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [n54_f_E, Matrix.mul_apply, Fin.sum_univ_three]
  have hE' : n27_d_Jt X₂ (-a') = n54_f_E * n27_d_Jt (x + 1) a := by
    rw [hE, ← Matrix.mul_assoc, hEE, Matrix.one_mul]
  have hU := n54_f_S_unit (Or.inr hX1.ne' : x + 1 ∈ slitPlane) a
  have hJt : n27_d_Jt (x + 1) a = n27_d_Del (x + 1) a * n27_d_Jq (x + 1) a * (n33_S (x + 1) a)⁻¹ :=
    by rw [← hT1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.mul_one]
  have hd := n54_f_del_ratio3 hx a
  have hd' := n54_f_del_ne hX2 a'
  have hd2 : n27_d_del (x + 1) a = -I * (n54_f_lam x a * n27_d_del X₂ a') := by
    rw [← hd]; ring_nf; simp [I_sq]
  have hDL : n27_d_Del X₂ a' * (n54_f_CTi * n54_f_Lam x a) =
      n54_f_E * n27_d_Del (x + 1) a * n54_f_CT := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n27_d_Del, n54_f_Lam, n54_f_E, n54_f_CT, n54_f_CTi, Matrix.mul_apply,
        Fin.sum_univ_three, hd2]
    all_goals ring_nf
    all_goals simp [I_sq]
    all_goals ring_nf
  have hDu : IsUnit (n27_d_Del X₂ a').det := by
    simp [n27_d_Del, Matrix.det_fin_three, hd']
  have hTq := n54_f_Jq_T hx a
  have key : n27_d_Del X₂ a' * n27_d_Jq X₂ a' =
      n27_d_Del X₂ a' * (n54_f_CTi * n54_f_Lam x a * n27_d_Jq x a * n54_f_Om3 x a) := by
    rw [← hP2, hE', hJt, hTq, n54_f_Om3]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (n27_d_Del X₂ a') n54_f_CTi, hDL]
  have h2 := congrArg (fun M ↦ (n27_d_Del X₂ a')⁻¹ * M) key
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul] at h2
  have hxp : n54_f_xp x = X₂ + 1 := by simp [X₂]
  rw [hxp, n54_f_Jq_T hX2 a', h2]
  simp only [← Matrix.mul_assoc, n54_f_CT_CTi, Matrix.one_mul]

/-- `Λ·𝐉` can be cancelled on the left (`Im x > 0`). -/
lemma n54_f_cancel_LJ {x : ℂ} (hx : 0 < x.im) (a : ℂ) {X Y : Matrix (Fin 3) (Fin 3) ℂ}
    (h : n54_f_Lam x a * n27_d_Jq x a * X = n54_f_Lam x a * n27_d_Jq x a * Y) : X = Y := by
  have hLJ : IsUnit (n54_f_Lam x a * n27_d_Jq x a).det := by
    rw [Matrix.det_mul]
    refine isUnit_iff_ne_zero.2 (mul_ne_zero ?_ (n54_f_Jq_det_ne hx a))
    simp [n54_f_Lam, Matrix.det_fin_three, n54_f_lam_ne hx a]
  have h4 := congrArg (fun M ↦ (n54_f_Lam x a * n27_d_Jq x a)⁻¹ * M) h
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLJ, Matrix.one_mul] using h4

lemma n54_f_Om3_eq {x : ℂ} (hx : 0 < x.im) (a : ℂ) : n54_f_Om x a = n54_f_Om3 x a :=
  n54_f_cancel_LJ hx a ((n54_f_gamma hx a).symm.trans (n54_f_gamma3 hx a))

/-- `Ω⁽³⁾` is holomorphic on `ℂ × (ℂ \ (−∞, −½])`. -/
theorem n54_f_Om3_holo (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_Om3 p.2 p.1 i j) (univ ×ˢ n54_f_D) := by
  have hinv : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (n33_S (p.2 + 1) p.1)⁻¹ k l)
      (univ ×ˢ n54_f_D) := by
    intro k l
    have hS : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n33_S (p.2 + 1) p.1 k l)
        (univ ×ˢ n54_f_D) := fun k l ↦
      (n33_S_holo k l).comp (f := fun p : ℂ × ℂ ↦ (p.1, p.2 + 1)) (by fun_prop)
        (fun p hp ↦ ⟨mem_univ _, n54_f_D_add_one hp.2⟩)
    exact differentiableOn_inv_fin_three (M := fun p : ℂ × ℂ ↦ n33_S (p.2 + 1) p.1) hS
      (fun p hp ↦ n54_f_S_det_ne (n54_f_D_add_one hp.2) p.1) k l
  have hS' : ∀ k l : Fin 3, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ n54_f_Sc (n54_f_xp p.2 - 1) (n54_f_ap p.2 p.1) k l) (univ ×ˢ n54_f_D) := by
    intro k l
    refine (n54_f_Sc_holo k l).comp
      (f := fun p : ℂ × ℂ ↦ (n54_f_ap p.2 p.1, n54_f_xp p.2 - 1)) ?_ ?_
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      have h1 := n54_f_D_one_add hx
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold n54_f_ap n54_f_xp
      exact DifferentiableAt.prodMk (by fun_prop (disch := simpa using h1))
        (by fun_prop (disch := simpa using h1))
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      exact ⟨mem_univ _, n54_f_D_xp hx⟩
  simp only [n54_f_Om3, Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hinv i 0).mul (hS' 0 j)).add ((hinv i 1).mul (hS' 1 j))).add
    ((hinv i 2).mul (hS' 2 j))

/-- **Theorem 23** of v32. Let `Im x > 0`, `a ∈ ℂ`. Then
`Ω_γ(a, x) = 𝐒(a, x + 1)⁻¹·𝐒ᶜ(a′, x′ − 1)`, `x′ = x/(1 + 2x)`, `a′ = a/(1 + 2x)`. The right side
is holomorphic in `(a, x)` for `x ∈ ℂ \ (−∞, −½]`.

Scope: `Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′)` (Theorem 21 of v30), `𝐒 = n33_S`, `𝐒ᶜ = n54_f_Sc`
(`conj 𝐒(−ā, −x̄)`); the domain is written `{x | Im x ≠ 0 ∨ −½ < Re x}`; holomorphy is entrywise
and joint in `(a, x)`. The proof is the one of the text (`γ = T·S·T²·S·T`).
[formalises: v32 Theorem 23] -/
theorem n54_f_theorem23 :
    (∀ x a : ℂ, 0 < x.im → (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x)) =
      (n33_S (x + 1) a)⁻¹ * n54_f_Sc (x / (1 + 2 * x) - 1) (a / (1 + 2 * x))) ∧
    ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      ((n33_S (p.2 + 1) p.1)⁻¹ * n54_f_Sc (p.2 / (1 + 2 * p.2) - 1) (p.1 / (1 + 2 * p.2))) i j)
        (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re}) :=
  ⟨fun _ a hx ↦ n54_f_Om3_eq hx a, n54_f_Om3_holo⟩

/-! ### Theorem 22 -/

lemma n54_f_isPreconnected_D2 : IsPreconnected n54_f_D2 := by
  have hm : (-(1 / 4) : ℂ) ∈ n54_f_D2 := Or.inr (by norm_num)
  have hs : StarConvex ℝ (-(1 / 4) : ℂ) n54_f_D2 := by
    intro y hy s t hs ht hst
    by_cases hi : y.im = 0
    · have h := hy.resolve_left (not_not.2 hi)
      right
      simp only [add_re, smul_re, neg_re, div_re, one_re, smul_eq_mul]
      norm_num
      constructor <;> nlinarith [h.1, h.2]
    · by_cases ht0 : t = 0
      · have : s = 1 := by linarith
        subst ht0; subst this; simpa using hm
      · left
        simp only [add_im, smul_im, neg_im, div_im, one_im, smul_eq_mul]
        norm_num
        exact ⟨ht0, hi⟩
  exact (hs.isPathConnected hm).isConnected.isPreconnected

lemma n54_f_isOpen_D2 : IsOpen n54_f_D2 := by
  show IsOpen ({x : ℂ | x.im ≠ 0} ∪ ({x : ℂ | -(1 / 2) < x.re} ∩ {x : ℂ | x.re < 0}))
  refine (isOpen_ne_fun continuous_im continuous_const).union ?_
  exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

/-- The identity theorem for the entries, from the upper half-plane. -/
lemma n54_f_eqOn {F G : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hI : I ∈ U)
    (hF : ∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ F p.2 p.1 i j) (univ ×ˢ U))
    (hG : ∀ i j, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ G p.2 p.1 i j) (univ ×ˢ U))
    (h : ∀ x a, 0 < x.im → F x a = G x a) {x : ℂ} (hx : x ∈ U) (a : ℂ) : F x a = G x a := by
  ext i j
  have hf : DifferentiableOn ℂ (fun x ↦ F x a i j) U :=
    (hF i j).comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop) fun x hx ↦ ⟨mem_univ _, hx⟩
  have hg : DifferentiableOn ℂ (fun x ↦ G x a i j) U :=
    (hG i j).comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop) fun x hx ↦ ⟨mem_univ _, hx⟩
  have hev : (fun x ↦ F x a i j) =ᶠ[𝓝 I] fun x ↦ G x a i j := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
      (show (0 : ℝ) < I.im by simp)] with x (hx : 0 < x.im)
    rw [h x a hx]
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hc hI
    hev hx

lemma n54_f_Om3_eq_Om {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) : n54_f_Om3 x a = n54_f_Om x a :=
  n54_f_eqOn (F := n54_f_Om3) (G := n54_f_Om) isOpen_slitPlane n33_isPreconnected_slit
    (Or.inr (by simp)) (fun i j ↦ (n54_f_Om3_holo i j).mono
      (prod_mono subset_rfl fun _ h ↦ n54_f_slit_D h)) n54_f_Om_holo
    (fun x a hx ↦ (n54_f_Om3_eq hx a).symm) hx a

lemma n54_f_Om3_eq_Om2 {x : ℂ} (hx : x ∈ n54_f_D2) (a : ℂ) : n54_f_Om3 x a = n54_f_Om2 x a :=
  n54_f_eqOn (F := n54_f_Om3) (G := n54_f_Om2) n54_f_isOpen_D2 n54_f_isPreconnected_D2
    (Or.inl (by simp)) (fun i j ↦ (n54_f_Om3_holo i j).mono
      (prod_mono subset_rfl fun _ h ↦ n54_f_D2_D h)) n54_f_Om2_holo
    (fun x a hx ↦ (n54_f_Om3_eq hx a).symm.trans (n54_f_Om2_eq hx a).symm) hx a

lemma n54_f_map_inv (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : IsUnit M.det) :
    (M.map conj)⁻¹ = (M⁻¹).map conj := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Theorem 22** of v31.
(i) For `Im x < 0` and every `a`: `𝐑(a′, x′) = 𝐑(a, x)`, `𝐑(a, x) = 𝐒ᶜ(a, x)·𝐒(a, x)⁻¹`.
(ii) Hence `Ω⁽¹⁾ = Ω⁽²⁾` on the lower half-plane, and `Ω_γ(a, ·)` continues to a holomorphic
function on `ℂ \ (−∞, −½]`, jointly holomorphic in `(a, x)`. On `−½ < x < 0` it is
`conj[𝐒(−ā, −x)⁻¹·𝐒(−ā/(1 + 2x), −x/(1 + 2x))]`.

Scope: `𝐒 = n33_S`, `𝐒ᶜ = n54_f_Sc`; `Ω⁽¹⁾ = Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′)` on `ℂ \ (−∞, 0]`,
`Ω⁽²⁾ = 𝐒ᶜ(a, x)⁻¹·𝐒ᶜ(a′, x′)` on `ℂ \ ((−∞, −½] ∪ [0, ∞))`. "Continues" is: there is `Ω`,
holomorphic (entrywise, jointly in `(a, x)`) on `ℂ × (ℂ \ (−∞, −½])` (the point `x = 0`
included, as the v31 note and v32 require), equal to `Ω⁽¹⁾` on `ℂ \ (−∞, 0]` and to `Ω⁽²⁾` on
`ℂ \ ((−∞, −½] ∪ [0, ∞))`. Domains are written with `Re`, `Im`. The proof is the second proof
of v32 (identity theorem from the upper half-plane with Theorem 23), not the one with Lemma U.
[formalises: v31 Theorem 22] -/
theorem n54_f_theorem22 :
    (∀ x a : ℂ, x.im < 0 →
      n54_f_Sc (x / (1 + 2 * x)) (a / (1 + 2 * x)) *
          (n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x)))⁻¹ = n54_f_Sc x a * (n33_S x a)⁻¹) ∧
    (∀ x a : ℂ, x.im < 0 → (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x)) =
      (n54_f_Sc x a)⁻¹ * n54_f_Sc (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
    ∃ Ω : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ Ω p.2 p.1 i j)
        (univ ×ˢ {x : ℂ | x.im ≠ 0 ∨ -(1 / 2) < x.re})) ∧
      (∀ x a : ℂ, x ∈ slitPlane →
        Ω x a = (n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
      (∀ x a : ℂ, (x.im ≠ 0 ∨ (-(1 / 2) < x.re ∧ x.re < 0)) →
        Ω x a = (n54_f_Sc x a)⁻¹ * n54_f_Sc (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
      (∀ (x : ℝ) (a : ℂ), -(1 / 2) < x → x < 0 →
        Ω x a = ((n33_S (-x) (-conj a))⁻¹ *
          n33_S (-x / (1 + 2 * x)) (-conj a / (1 + 2 * x))).map conj) := by
  have hlow : ∀ x a : ℂ, x.im < 0 → n54_f_Om x a = n54_f_Om2 x a := fun x a hx ↦
    (n54_f_Om3_eq_Om (Or.inr hx.ne) a).symm.trans (n54_f_Om3_eq_Om2 (Or.inl hx.ne) a)
  refine ⟨fun x a hx ↦ ?_, hlow, n54_f_Om3, n54_f_Om3_holo, fun x a hx ↦ n54_f_Om3_eq_Om hx a,
    fun x a hx ↦ n54_f_Om3_eq_Om2 hx a, fun x a h1 h2 ↦ ?_⟩
  · have h := hlow x a hx
    have hx' : n54_f_xp x ∈ slitPlane := n54_f_xp_slit (Or.inr hx.ne)
    have hnx : -x ∈ slitPlane := Or.inr (by simpa using hx.ne)
    have hU1 := (Matrix.isUnit_iff_isUnit_det _).1 (n54_f_S_unit hx' (n54_f_ap x a))
    have hU2 := (Matrix.isUnit_iff_isUnit_det _).1 (n54_f_Sc_unit hnx a)
    have hU0 := (Matrix.isUnit_iff_isUnit_det _).1 (n54_f_S_unit (Or.inr hx.ne) a)
    unfold n54_f_Om n54_f_Om2 at h
    -- `𝐒ᶜ(a′, x′) = 𝐒ᶜ(a, x)·𝐒(a, x)⁻¹·𝐒(a′, x′)`
    have h2 : n54_f_Sc (n54_f_xp x) (n54_f_ap x a) =
        n54_f_Sc x a * ((n33_S x a)⁻¹ * n33_S (n54_f_xp x) (n54_f_ap x a)) := by
      rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU2, Matrix.one_mul]
    change n54_f_Sc (n54_f_xp x) (n54_f_ap x a) * (n33_S (n54_f_xp x) (n54_f_ap x a))⁻¹ = _
    rw [h2]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU1, Matrix.mul_one]
  · have hD2 : (x : ℂ) ∈ n54_f_D2 := Or.inr ⟨by simpa using h1, by simpa using h2⟩
    rw [n54_f_Om3_eq_Om2 hD2, n54_f_Om2, n54_f_Sc, n54_f_Sc, Matrix.map_mul]
    have hc : conj (x : ℂ) = x := conj_ofReal x
    have h3 : -conj (n54_f_xp (x : ℂ)) = -x / (1 + 2 * x) := by
      rw [n54_f_xp, map_div₀]; simp [hc, neg_div, map_ofNat]
    have h4 : -conj (n54_f_ap (x : ℂ) a) = -conj a / (1 + 2 * x) := by
      rw [n54_f_ap, map_div₀]; simp [hc, neg_div, map_ofNat]
    rw [h3, h4, hc]
    congr 1
    refine n54_f_map_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (n54_f_S_unit ?_ _))
    left; simpa using h2

end MockTheta.N54
