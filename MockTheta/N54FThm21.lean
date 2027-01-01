module

public import MockTheta.N54FFrame
public import QSeries.Analytic.PrincipalSqrt
public import QSeries.Analytic.ConjConjHolo
import Mathlib.Tactic

/-!
# Theorem 21 of v30: the `q`-frame under `T` and `γ = (1 0; 2 1)`

Notation of v30 (`MockTheta.N27`, `MockTheta.N33`): `𝐒 = n33_S` (the matrix of state integrals,
holomorphic on `ℂ × (ℂ \ (−∞, 0])`, equal to `n27_d_S` above the axis), `𝐉 = n27_d_Jq`,
`𝐉̃ = n27_d_Jt`, `Δ = n27_d_Del`, `δ = n27_d_del`.

* `n54_f_xp`, `n54_f_ap`: `x′ = x/(1 + 2x)`, `a′ = a/(1 + 2x)`;
* `n54_f_lam`, `n54_f_Lam`: `λ` and `Λ = diag(1, λ, −λ)`;
* `n54_f_Om`: `Ω_γ(a, x) = 𝐒(a, x)⁻¹·𝐒(a′, x′)`;
* `n54_f_thm20`: Theorem 20 for `n33_S`; `n54_f_del_ratio`: `λ = δ(a, x)/δ(a′, x′)`;
* `n54_f_Om_holo`: `Ω_γ` is holomorphic in `(a, x)` on `ℂ × (ℂ \ (−∞, 0])`;
* `n54_f_theorem21`: **Theorem 21** of v30 ((T), (γ) and the continuation clause).
-/

@[expose] public section

open Complex Set
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 QSeries.Modular QSeries.Analytic

/-- `x′ = x/(1 + 2x)` (the modulus `γ·x`). -/
def n54_f_xp (x : ℂ) : ℂ := x / (1 + 2 * x)

/-- `a′ = a/(1 + 2x)`. -/
def n54_f_ap (x a : ℂ) : ℂ := a / (1 + 2 * x)

/-- `λ(a, x) = (1 + 2x)^{−1/2}·e^{πi/12}·e^{−5πixx′/6}·e^{−πi(a − a′)}·e^{−πiaa′}`. -/
def n54_f_lam (x a : ℂ) : ℂ :=
  (1 + 2 * x) ^ (-(1 / 2) : ℂ) * cexp (π * I / 12) * cexp (-(5 * π * I * x * n54_f_xp x / 6)) *
    cexp (-(π * I * (a - n54_f_ap x a))) * cexp (-(π * I * a * n54_f_ap x a))

/-- `Λ = diag(1, λ, −λ)`. -/
def n54_f_Lam (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, n54_f_lam x a, 0; 0, 0, -n54_f_lam x a]

/-- `Ω_γ(a, x) = 𝐒(a, x)⁻¹·𝐒(a′, x′)`. -/
def n54_f_Om (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n33_S x a)⁻¹ * n33_S (n54_f_xp x) (n54_f_ap x a)

/-! ### Elementary facts -/

lemma n54_f_ne_zero {x : ℂ} (hx : 0 < x.im) : x ≠ 0 := fun h ↦ by simp [h] at hx

lemma n54_f_one_add_ne {x : ℂ} (hx : x ∈ slitPlane) : 1 + 2 * x ≠ 0 := by
  intro h
  have : x = -(1 / 2) := by linear_combination h / 2
  rw [this] at hx
  simp [slitPlane] at hx
  norm_num at hx

lemma n54_f_im_xp (x : ℂ) : (n54_f_xp x).im = x.im / normSq (1 + 2 * x) := by
  rw [n54_f_xp, div_im]
  simp only [add_re, one_re, mul_re, add_im, one_im, mul_im]
  norm_num
  ring

lemma n54_f_xp_upper {x : ℂ} (hx : 0 < x.im) : 0 < (n54_f_xp x).im := by
  rw [n54_f_im_xp]
  exact div_pos hx (normSq_pos.2 (n54_f_one_add_ne (Or.inr hx.ne')))

lemma n54_f_xp_slit {x : ℂ} (hx : x ∈ slitPlane) : n54_f_xp x ∈ slitPlane := by
  by_cases hi : x.im = 0
  · have h0 : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hi h
    left
    have hx' : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [n54_f_xp, hx', show (1 : ℂ) + 2 * x.re = ((1 + 2 * x.re : ℝ) : ℂ) by norm_cast,
      ← ofReal_div, ofReal_re]
    positivity
  · right
    rw [n54_f_im_xp]
    exact div_ne_zero hi (normSq_pos.2 (n54_f_one_add_ne hx)).ne'

lemma n54_f_inv_xp {x : ℂ} (hx0 : x ≠ 0) (_h1 : 1 + 2 * x ≠ 0) :
    1 / n54_f_xp x = 1 / x + 2 := by
  rw [n54_f_xp]; field_simp

lemma n54_f_ap_div {x a : ℂ} (hx0 : x ≠ 0) (h1 : 1 + 2 * x ≠ 0) :
    n54_f_ap x a / n54_f_xp x = a / x := by
  rw [n54_f_ap, n54_f_xp]; field_simp

/-- Theorem 20 for `𝐒 = n33_S`. -/
lemma n54_f_thm20 {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_Jt x a * n33_S x a = n27_d_Del x a * n27_d_Jq x a := by
  have hδ := n33_d0_adm (n33_upper_slit hx)
  rw [← n33_arg_b_upper hx] at hδ
  rw [n33_S_upper hx hδ.1 hδ.2 a]
  exact (n27_theorem20 hx hδ.1 hδ.2 a).1

lemma n54_f_S_unit {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) : IsUnit (n33_S x a) :=
  (n33_propE.2.2.2.2.2.2 x a hx).2.2

lemma n54_f_S_det_ne {x : ℂ} (hx : x ∈ slitPlane) (a : ℂ) : (n33_S x a).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (n54_f_S_unit hx a)).ne_zero

/-- The closed form of `δ` with an explicit root `b`. -/
lemma n54_f_del_eq {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_del x a = cexp (π * I / 4) / (2 * Complex.sqrt x) *
      cexp (2 * π * I * (-(5 * x / 24)) + 2 * π * I * (1 / 24 * (-1 / x) / 2) +
        (-(π * I * a) - π * I * a ^ 2 / (2 * x))) := by
  rw [n27_d_del_eq hx, z9_b, qOf, qOf, Complex.exp_add, Complex.exp_add]
  ring

lemma n54_f_del_ne {x : ℂ} (hx : 0 < x.im) (a : ℂ) : n27_d_del x a ≠ 0 := by
  rw [n54_f_del_eq hx]
  exact mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero two_ne_zero (MockTheta.Z7.z7_sqrt_ne (n54_f_ne_zero hx))))
    (Complex.exp_ne_zero _)

lemma n54_f_cpow_half (w : ℂ) : w ^ (-(1 / 2) : ℂ) = (Complex.sqrt w)⁻¹ := by
  rw [cpow_neg, Complex.sqrt, one_div]

/-- Signs of `(1 + 2x)^{−1/2}` for `Im x > 0`. -/
lemma n54_f_v_signs {x : ℂ} (hx : 0 < x.im) :
    0 < ((Complex.sqrt (1 + 2 * x))⁻¹).re ∧ ((Complex.sqrt (1 + 2 * x))⁻¹).im < 0 := by
  have hw : 0 < (1 + 2 * x).im := by simp; linarith
  have h1 := re_sqrt_pos (Or.inr hw.ne' : 1 + 2 * x ∈ slitPlane)
  have h2 := im_sqrt_pos hw
  set s := Complex.sqrt (1 + 2 * x)
  have hn : 0 < normSq s := normSq_pos.2 (fun h ↦ by simp [h] at h1)
  rw [inv_re, inv_im]
  exact ⟨div_pos h1 hn, by rw [neg_div]; exact neg_neg_of_pos (div_pos h2 hn)⟩

/-- `√x′ = √x·(1 + 2x)^{−1/2}` for `Im x > 0`. -/
lemma n54_f_sqrt_xp {x : ℂ} (hx : 0 < x.im) :
    Complex.sqrt (n54_f_xp x) = Complex.sqrt x * (Complex.sqrt (1 + 2 * x))⁻¹ := by
  apply sqrt_eq_of_sq_of_re_pos
  · rw [mul_pow, inv_pow, sqrt_sq_self, sqrt_sq_self, n54_f_xp, div_eq_mul_inv]
  · obtain ⟨h1, h2⟩ := n54_f_v_signs hx
    have h3 := re_sqrt_pos (Or.inr hx.ne' : x ∈ slitPlane)
    have h4 := im_sqrt_pos hx
    rw [mul_re]
    nlinarith [mul_pos h3 h1, mul_pos h4 (neg_pos.2 h2)]

/-- **`λ = δ(a, x)/δ(a′, x′)`**, in the form `δ(a, x) = λ·δ(a′, x′)`. -/
lemma n54_f_del_ratio {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_del x a = n54_f_lam x a * n27_d_del (n54_f_xp x) (n54_f_ap x a) := by
  have hx0 := n54_f_ne_zero hx
  have h1 := n54_f_one_add_ne (Or.inr hx.ne' : x ∈ slitPlane)
  have hb := MockTheta.Z7.z7_sqrt_ne hx0
  have hw : Complex.sqrt (1 + 2 * x) ≠ 0 := MockTheta.Z7.z7_sqrt_ne h1
  rw [n54_f_del_eq hx, n54_f_del_eq (n54_f_xp_upper hx), n54_f_sqrt_xp hx, n54_f_lam,
    n54_f_cpow_half]
  have e : cexp (2 * π * I * (-(5 * x / 24)) + 2 * π * I * (1 / 24 * (-1 / x) / 2) +
      (-(π * I * a) - π * I * a ^ 2 / (2 * x))) =
      cexp (π * I / 12) * cexp (-(5 * π * I * x * n54_f_xp x / 6)) *
      cexp (-(π * I * (a - n54_f_ap x a))) * cexp (-(π * I * a * n54_f_ap x a)) *
      cexp (2 * π * I * (-(5 * n54_f_xp x / 24)) + 2 * π * I * (1 / 24 * (-1 / n54_f_xp x) / 2) +
        (-(π * I * n54_f_ap x a) - π * I * n54_f_ap x a ^ 2 / (2 * n54_f_xp x))) := by
    simp only [← Complex.exp_add]
    congr 1
    rw [n54_f_xp, n54_f_ap]
    field_simp
    ring
  rw [e]
  field_simp

/-- **Holomorphy of `Ω_γ`** in `(a, x)` on `ℂ × (ℂ \ (−∞, 0])`, entry by entry. -/
theorem n54_f_Om_holo (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_Om p.2 p.1 i j) (univ ×ˢ slitPlane) := by
  have hS := n33_S_holo
  have hinv : ∀ k l : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (n33_S p.2 p.1)⁻¹ k l)
      (univ ×ˢ slitPlane) := fun k l ↦
    differentiableOn_inv_fin_three (M := fun p : ℂ × ℂ ↦ n33_S p.2 p.1) hS
      (fun p hp ↦ n54_f_S_det_ne hp.2 p.1) k l
  have hS' : ∀ k l : Fin 3, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ n33_S (n54_f_xp p.2) (n54_f_ap p.2 p.1) k l) (univ ×ˢ slitPlane) := by
    intro k l
    refine (hS k l).comp (f := fun p : ℂ × ℂ ↦ (n54_f_ap p.2 p.1, n54_f_xp p.2)) ?_ ?_
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      have h1 := n54_f_one_add_ne hx
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold n54_f_ap n54_f_xp
      exact DifferentiableAt.prodMk (by fun_prop (disch := simpa using h1))
        (by fun_prop (disch := simpa using h1))
    · rintro ⟨a, x⟩ ⟨-, hx⟩
      exact ⟨mem_univ _, n54_f_xp_slit hx⟩
  simp only [n54_f_Om, Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hinv i 0).mul (hS' 0 j)).add ((hinv i 1).mul (hS' 1 j))).add
    ((hinv i 2).mul (hS' 2 j))

/-- The matrix identity of (γ). -/
lemma n54_f_gamma {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n27_d_Jq (n54_f_xp x) (n54_f_ap x a) = n54_f_Lam x a * n27_d_Jq x a * n54_f_Om x a := by
  have hx0 := n54_f_ne_zero hx
  have hsl : x ∈ slitPlane := Or.inr hx.ne'
  have h1 := n54_f_one_add_ne hsl
  have hxp := n54_f_xp_upper hx
  set x' := n54_f_xp x
  set a' := n54_f_ap x a
  have hT1 := n54_f_thm20 hx a
  have hT2 := n54_f_thm20 hxp a'
  have hE : n27_d_Jt x' a' = n54_f_E * n27_d_Jt x a :=
    n54_f_Jt_E (n54_f_inv_xp hx0 h1) (n54_f_ap_div hx0 h1)
  have hU := n54_f_S_unit hsl a
  have hd := n54_f_del_ratio hx a
  have hd' := n54_f_del_ne hxp a'
  -- `𝐉̃(a; x) = Δ·𝐉·𝐒⁻¹`
  have hJt : n27_d_Jt x a = n27_d_Del x a * n27_d_Jq x a * (n33_S x a)⁻¹ := by
    rw [← hT1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).1 hU), Matrix.mul_one]
  -- `Δ(a′, x′)·Λ = E·Δ(a, x)`
  have hDL : n27_d_Del x' a' * n54_f_Lam x a = n54_f_E * n27_d_Del x a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n27_d_Del, n54_f_Lam, n54_f_E, Matrix.mul_apply, Fin.sum_univ_three, hd] <;> ring
  have hDu : IsUnit (n27_d_Del x' a').det := by
    simp [n27_d_Del, Matrix.det_fin_three, hd']
  have key : n27_d_Del x' a' * n27_d_Jq x' a' =
      n27_d_Del x' a' * (n54_f_Lam x a * n27_d_Jq x a * n54_f_Om x a) := by
    rw [← hT2, hE, hJt, n54_f_Om]
    simp only [← Matrix.mul_assoc]
    rw [hDL]
  have := congrArg (fun M ↦ (n27_d_Del x' a')⁻¹ * M) key
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul] using this

/-- **Theorem 21** of v30. Let `Im x > 0`, `a ∈ ℂ`.
(T) `𝐉(a; x + 1) = C_T·𝐉(a; x)`, `C_T = [1, 0, 0; 0, (1+i)/2, (1−i)/2; 0, (1−i)/2, (1+i)/2]`.
(γ) With `x′ = x/(1 + 2x)`, `a′ = a/(1 + 2x)`: `𝐉(a′; x′) = Λ(a, x)·𝐉(a; x)·Ω_γ(a, x)`,
`Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′)`, `Λ = diag(1, λ, −λ)`, `λ = δ(a, x)/δ(a′, x′) =
(1 + 2x)^{−1/2}·e^{πi/12}·e^{−5πixx′/6}·e^{−πi(a − a′)}·e^{−πiaa′}`.
(continuation) `Ω_γ(a, x)` is holomorphic in `(a, x)` for `x ∈ ℂ \ (−∞, 0]`.

Scope: `𝐒 = n33_S` (Proposition E: the state integrals continued to the cut plane; above the axis
it is the matrix `n27_d_S` of Theorem 20 for every admissible line), `𝐉 = n27_d_Jq`,
`δ = n27_d_del`; `(1 + 2x)^{−1/2}` is the principal power (`cpow`). `Ω_γ` is the function
`n54_f_Om` on the whole cut plane; holomorphy is entrywise and joint in `(a, x)`; `λ = δ/δ′` is
stated as `δ = λ·δ′`. The (group) clause (the cocycle `Ω_g` for all `g ∈ Γ₀(2)`) is not
included; see Theorem 24 of v33.
[formalises: v30 Theorem 21 (T, γ and continuation)] -/
theorem n54_f_theorem21 :
    (∀ x a : ℂ, 0 < x.im → n27_d_Jq (x + 1) a = n54_f_CT * n27_d_Jq x a) ∧
    (∀ x a : ℂ, 0 < x.im →
      n27_d_Jq (x / (1 + 2 * x)) (a / (1 + 2 * x)) = n54_f_Lam x a * n27_d_Jq x a *
        ((n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
      n27_d_del x a = n54_f_lam x a * n27_d_del (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
    (∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      ((n33_S p.2 p.1)⁻¹ * n33_S (p.2 / (1 + 2 * p.2)) (p.1 / (1 + 2 * p.2))) i j)
        (univ ×ˢ slitPlane)) :=
  ⟨fun _ a hx ↦ n54_f_Jq_T hx a, fun _ a hx ↦ ⟨n54_f_gamma hx a, n54_f_del_ratio hx a⟩,
    n54_f_Om_holo⟩

end MockTheta.N54
