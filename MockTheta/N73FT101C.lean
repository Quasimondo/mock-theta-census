module

public import MockTheta.N73FT101
public import MockTheta.N73ET91b
public import MockTheta.N73FT100
public import MockTheta.N33PropE
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# v96 Theorem 101 on the cut plane and Observation M10 of v93 below the axis

`n73f_theorem101` (`MockTheta.N73FT101`) holds for `Im x > 0` with `I = n21_I x δ`. Both sides
are holomorphic in `x` on `ℂ′ = slitPlane` once `I` is the continuation `n33_FI` of Proposition E
of v30 (holomorphic in `(x, u)`, `n33_holo`), so the identity theorem gives the statement on `ℂ′`
(`n73f_theorem101_slit`). Below the axis the factor `ν₀^♭ = n73e_N91` of the law of v86 is
`ν₀^{el}` (`n73f_N91_eq`, the transformation of `η` at `−x`), and the law `n73e_L91` at `a = ½`,
`½ + x` (where `T = 1`), after the three-term relation, is `ψ^{raw} + A·ũ₀ + B·ũ₋₁`
(`n73f_L91_split`); Theorem 101 gives `x·A`, `x·B` (`n73f_obsM10_coeff`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N33 MockTheta.N34 QSeries.Modular

variable {x : ℂ}

/-! ### The identity theorem on the cut plane -/

lemma n73f_b_ne {x : ℂ} (hx : x ∈ slitPlane) : z9_b x ≠ 0 := fun h ↦ by
  have := n33_b_re_pos hx; rw [h, zero_re] at this; exact lt_irrefl _ this

/-- Two functions holomorphic on `ℂ′` that agree on the upper half-plane agree on `ℂ′`. -/
lemma n73f_slit_ext {F G : ℂ → ℂ} (hF : ∀ x ∈ slitPlane, DifferentiableAt ℂ F x)
    (hG : ∀ x ∈ slitPlane, DifferentiableAt ℂ G x) (h : ∀ x : ℂ, 0 < x.im → F x = G x)
    (hx : x ∈ slitPlane) : F x = G x := by
  have hF' : DifferentiableOn ℂ F slitPlane := fun y hy ↦ (hF y hy).differentiableWithinAt
  have hG' : DifferentiableOn ℂ G slitPlane := fun y hy ↦ (hG y hy).differentiableWithinAt
  have hev : F =ᶠ[𝓝 I] G := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
      (show (0 : ℝ) < I.im by simp)] with y (hy : 0 < y.im)
    exact h y hy
  exact (hF'.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_eventuallyEq
    (hG'.analyticOnNhd isOpen_slitPlane) n33_isPreconnected_slit (Or.inr (by simp)) hev hx

/-- `x ↦ I(f(x))` is holomorphic on `ℂ′` when `f` is. -/
lemma n73f_FI_diff {f : ℂ → ℂ} (hf : ∀ x ∈ slitPlane, DifferentiableAt ℂ f x)
    (hx : x ∈ slitPlane) : DifferentiableAt ℂ (fun x ↦ n33_FI x (f x)) x := by
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (x, f x) :=
    (n33_holo.1 (x, f x) ⟨hx, mem_univ _⟩).differentiableAt
      ((isOpen_slitPlane.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  exact h1.comp x (differentiableAt_id.prodMk (hf x hx))

lemma n73f_b_diff (hx : x ∈ slitPlane) : DifferentiableAt ℂ z9_b x := n33_differentiableAt_b hx

lemma n73f_binv_diff (hx : x ∈ slitPlane) : DifferentiableAt ℂ (fun x ↦ 1 / z9_b x) x :=
  (differentiableAt_const _).div (n73f_b_diff hx) (n73f_b_ne hx)

lemma n73f_x_ne (hx : x ∈ slitPlane) : x ≠ 0 := slitPlane_ne_zero hx

lemma n73f_nuel_diff {a : ℂ → ℂ} (ha : Differentiable ℂ a) (hx : x ∈ slitPlane) :
    DifferentiableAt ℂ (fun x ↦ n73f_nuel (a x) x) x := by
  have h0 := n73f_x_ne hx
  unfold n73f_nuel
  have := ha x
  fun_prop (disch := simp [h0])

lemma n73f_p_diff (hx : x ∈ slitPlane) : DifferentiableAt ℂ n21_p x := by
  have h0 := n73f_x_ne hx
  unfold n21_p qOf
  fun_prop (disch := simp [h0])

lemma n73f_qOf_diff {c d : ℂ} (hx : x ∈ slitPlane) :
    DifferentiableAt ℂ (fun x ↦ qOf (c * x) * qOf (d / x)) x := by
  have h0 := n73f_x_ne hx
  unfold qOf
  fun_prop (disch := simp [h0])

/-- `I = n21_I x δ` above the axis for the admissible `δ = n33_d0 x`. -/
lemma n73f_FI_upper (hx : 0 < x.im) :
    0 < n33_d0 x ∧ n33_d0 x < π / 2 - arg (z9_b x) ∧ ∀ u, n33_FI x u = n21_I x (n33_d0 x) u := by
  have hδ := n33_d0_adm (n33_upper_slit hx)
  rw [← n33_arg_b_upper hx] at hδ
  exact ⟨hδ.1, hδ.2, fun u ↦ (n33_upper_eq hx hδ.1 hδ.2 u).1⟩

/-- **v96 Theorem 101 on `ℂ′`**: the six identities of `n73f_theorem101` with `I = n33_FI`. -/
theorem n73f_theorem101_slit (hx : x ∈ slitPlane) :
    (2 * π * I * n73f_nuel (1 / 2) x * n33_FI x 0 =
        -(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) * x) * qOf (-(11 / 60) / x) ∧
      -(2 * π * I * n73f_nuel (1 / 2) x * n21_p x * n33_FI x (1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x) ∧
      2 * π * I * n73f_nuel (1 / 2) x * (n21_p x ^ 2 * n33_FI x 0 -
          n21_p x * n33_FI x (0 - 1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x)) ∧
    (2 * π * I * n73f_nuel (1 / 2 + x) x * n33_FI x (z9_b x) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) * x) * qOf (-(11 / 60) / x) ∧
      -(2 * π * I * n73f_nuel (1 / 2 + x) x * n21_p x * n33_FI x (z9_b x + 1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x) ∧
      2 * π * I * n73f_nuel (1 / 2 + x) x * (n21_p x ^ 2 * n33_FI x (z9_b x) -
          n21_p x * n33_FI x (z9_b x - 1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x)) := by
  have up : ∀ y : ℂ, 0 < y.im → _ := fun y hy ↦ by
    obtain ⟨h1, h2, h3⟩ := n73f_FI_upper hy
    have T := n73f_theorem101 hy h1 h2
    simp only [← h3] at T
    exact T
  have dc : ∀ c : ℂ, ∀ y ∈ slitPlane, DifferentiableAt ℂ (fun _ : ℂ ↦ c) y :=
    fun c y _ ↦ differentiableAt_const c
  have db : ∀ y ∈ slitPlane, DifferentiableAt ℂ z9_b y := fun y hy ↦ n73f_b_diff hy
  have dbi : ∀ y ∈ slitPlane, DifferentiableAt ℂ (fun x ↦ 1 / z9_b x) y :=
    fun y hy ↦ n73f_binv_diff hy
  have d1 : Differentiable ℂ fun _ : ℂ ↦ (1 / 2 : ℂ) := differentiable_const _
  have d2 : Differentiable ℂ fun y : ℂ ↦ 1 / 2 + y := by fun_prop
  have nu1 : ∀ y ∈ slitPlane, DifferentiableAt ℂ (fun y ↦ 2 * π * I * n73f_nuel (1 / 2) y) y :=
    fun y hy ↦ (differentiableAt_const _).mul (n73f_nuel_diff d1 hy)
  have nu2 : ∀ y ∈ slitPlane,
      DifferentiableAt ℂ (fun y ↦ 2 * π * I * n73f_nuel (1 / 2 + y) y) y :=
    fun y hy ↦ (differentiableAt_const _).mul (n73f_nuel_diff d2 hy)
  have rhs : ∀ (k c d : ℂ), ∀ y ∈ slitPlane,
      DifferentiableAt ℂ (fun y ↦ k * qOf (c * y) * qOf (d / y)) y := fun k c d y hy ↦ by
    have h0 := n73f_x_ne hy
    unfold qOf
    fun_prop (disch := simp [h0])
  have pd : ∀ y ∈ slitPlane, DifferentiableAt ℂ n21_p y := fun y hy ↦ n73f_p_diff hy
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact n73f_slit_ext (F := fun y ↦ 2 * π * I * n73f_nuel (1 / 2) y * n33_FI y 0)
      (fun y hy ↦ (nu1 y hy).mul (n73f_FI_diff (dc 0) hy)) (rhs _ _ _)
      (fun y hy ↦ (up y hy).1.1) hx
  · exact n73f_slit_ext
      (F := fun y ↦ -(2 * π * I * n73f_nuel (1 / 2) y * n21_p y * n33_FI y (1 / z9_b y)))
      (fun y hy ↦ (((nu1 y hy).mul (pd y hy)).mul (n73f_FI_diff dbi hy)).neg) (rhs _ _ _)
      (fun y hy ↦ (up y hy).1.2.1) hx
  · exact n73f_slit_ext (F := fun y ↦ 2 * π * I * n73f_nuel (1 / 2) y *
        (n21_p y ^ 2 * n33_FI y 0 - n21_p y * n33_FI y (0 - 1 / z9_b y)))
      (fun y hy ↦ (nu1 y hy).mul ((((pd y hy).pow 2).mul (n73f_FI_diff (dc 0) hy)).sub
        ((pd y hy).mul (n73f_FI_diff (fun z hz ↦ (dc 0 z hz).sub (dbi z hz)) hy))))
      (rhs _ _ _) (fun y hy ↦ (up y hy).1.2.2) hx
  · exact n73f_slit_ext (F := fun y ↦ 2 * π * I * n73f_nuel (1 / 2 + y) y * n33_FI y (z9_b y))
      (fun y hy ↦ (nu2 y hy).mul (n73f_FI_diff db hy)) (rhs _ _ _)
      (fun y hy ↦ (up y hy).2.1) hx
  · exact n73f_slit_ext (F := fun y ↦
        -(2 * π * I * n73f_nuel (1 / 2 + y) y * n21_p y * n33_FI y (z9_b y + 1 / z9_b y)))
      (fun y hy ↦ (((nu2 y hy).mul (pd y hy)).mul
        (n73f_FI_diff (fun z hz ↦ (db z hz).add (dbi z hz)) hy)).neg) (rhs _ _ _)
      (fun y hy ↦ (up y hy).2.2.1) hx
  · exact n73f_slit_ext (F := fun y ↦ 2 * π * I * n73f_nuel (1 / 2 + y) y *
        (n21_p y ^ 2 * n33_FI y (z9_b y) - n21_p y * n33_FI y (z9_b y - 1 / z9_b y)))
      (fun y hy ↦ (nu2 y hy).mul ((((pd y hy).pow 2).mul (n73f_FI_diff db hy)).sub
        ((pd y hy).mul (n73f_FI_diff (fun z hz ↦ (db z hz).sub (dbi z hz)) hy))))
      (rhs _ _ _) (fun y hy ↦ (up y hy).2.2.2) hx

/-! ### Below the axis: `ν₀^♭ = ν₀^{el}` and the coefficients of the law -/

/-- `(ix)^{1/2} = e^{πi/4}·√x` for `Im x < 0`. -/
lemma n73f_sqrt_Ix (hx : x.im < 0) : (I * x) ^ (1 / 2 : ℂ) = cexp (π * I / 4) * z9_b x := by
  have h2 : I.arg + x.arg ∈ Set.Ioc (-π) π := by
    rw [arg_I]
    have := Complex.arg_neg_iff.2 hx
    have := Complex.neg_pi_lt_arg x
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.mul_cpow h2]
  congr 1
  · rw [Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
    congr 1; ring
  · rw [z9_b, Complex.sqrt]; norm_num

/-- **`ν₀^♭ = ν₀^{el}`** below the axis (v96 §2: `(P²;P²)∞/(Q;Q)∞ = √(ix)·Q^{1/24}P^{−1/12}`). -/
lemma n73f_N91_eq (hx : x.im < 0) (a : ℂ) : n73e_N91 x a = n73f_nuel a x := by
  have hx0 := slitPlane_ne_zero (n33_lower_slit hx)
  have hb := n73f_b_ne (n33_lower_slit hx)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := qPochhammerInf_self_dual (x := -x) (by simpa using hx)
  rw [show -I * -x = I * x by ring, n73f_sqrt_Ix hx] at h
  have hP : qOf (-1 / -x) = n73e_P x ^ 2 := by
    rw [n73d_P2_eq]; unfold qOf; congr 1; field_simp
  have hQ : qOf (-x) = n73e_Q x := by unfold qOf n73e_Q; congr 1; ring
  rw [hP, hQ] at h
  have hA := n73f_poch_self_ne (n73d_norm_Q hx)
  unfold n73e_N91 n73f_nuel
  set A := qPochhammerInf (n73e_Q x) (n73e_Q x)
  set B := qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2)
  set E := cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x)
  set Eel := cexp (-(π * I * a) - π * I * a / x + π * I / (6 * x) - π * I * x / 3)
  set e4 := cexp (π * I * x / 4)
  set c4 := cexp (π * I / 4)
  set q1 := qOf (-1 / -x / 24)
  set q2 := qOf (-x / 24)
  have hexp : q2 * E = Eel * q1 * e4 := by
    simp only [q1, q2, E, Eel, e4, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have he4 : e4 ≠ 0 := Complex.exp_ne_zero _
  have hq1 : q1 ≠ 0 := Complex.exp_ne_zero _
  rw [div_eq_iff (mul_ne_zero he4 hA)]
  have hB : B = c4 * z9_b x * (q2 * A) / q1 := by rw [← h]; field_simp
  rw [hB]
  field_simp
  linear_combination (-c4) * hexp

/-- `v = (a − ½)/b`, the argument of `I` in the law at `c₀ = ½`. -/
def n73f_v10 (x a : ℂ) : ℂ := (a - 1 / 2) / z9_b x

/-- `A = ν₀^♭·(2πi/x)·I(v)` (v93 §2). -/
def n73f_A10 (x a : ℂ) : ℂ := n73e_N91 x a * (2 * π * I / x) * n33_FI x (n73f_v10 x a)

/-- `B = ν₀^♭·(2πi/x)·[Q̃^{−1}I(v) − Q̃^{−1/2}I(v − 1/b)]` (v93 §2; `Q̃^{−1/2} = p`). -/
def n73f_B10 (x a : ℂ) : ℂ :=
  n73e_N91 x a * (2 * π * I / x) * (n21_p x ^ 2 * n33_FI x (n73f_v10 x a) -
    n21_p x * n33_FI x (n73f_v10 x a - 1 / z9_b x))

/-- `ψ^{raw} = ν₀^♭·{ℬ₀′(½) − (2πi/x)·I(v)}` (v93 §2). -/
def n73f_psiraw (x : ℂ) (δ h₀ : ℝ) (a : ℂ) : ℂ :=
  n73e_N91 x a * (deriv (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2) -
    2 * π * I / x * n33_FI x (n73f_v10 x a))

lemma n73f_p_P : n21_p x * n73e_P x = 1 := by
  unfold n21_p qOf n73e_P; rw [← Complex.exp_add]
  by_cases hx : x = 0
  · simp [hx]
  · rw [show 2 * π * I * (-1 / x / 2) + π * I / x = 0 by field_simp; ring, Complex.exp_zero]

/-- The law at `T = 1` after the three-term relation `ũ₋₂ = Q̃²(ũ₀ − 1) + Q̃ũ₋₁`
(`Q̃ = P²`, `ũ_k = g(−Q̃ᵏ)`): `L[g](a) = ψ^{raw} + A·ũ₀ + B·ũ₋₁` (v93 §2). -/
lemma n73f_L91_split {δ h₀ : ℝ} {g : ℂ → ℂ} {a : ℂ} (hT : n73e_T x a = 1)
    (hrec : g (-1 / n73e_P x ^ 4) =
      n73e_P x ^ 4 * (g (-1) - 1) + n73e_P x ^ 2 * g (-1 / n73e_P x ^ 2)) :
    n73e_L91 x δ h₀ g a = n73f_psiraw x δ h₀ a + n73f_A10 x a * g (-1) +
      n73f_B10 x a * g (-1 / n73e_P x ^ 2) := by
  have hP := n73e_P_ne (x := x)
  have hwt : n73e_wt x (1 / 2) = n73e_P x := by unfold n73e_wt n73e_P; congr 1; ring
  have hp : n21_p x = (n73e_P x)⁻¹ := eq_inv_of_mul_eq_one_left n73f_p_P
  have hv : (a - 1 / 2 - 1) / z9_b x = n73f_v10 x a - 1 / z9_b x := by
    unfold n73f_v10; ring
  unfold n73e_L91 n73e_Ksh n73f_psiraw n73f_A10 n73f_B10
  rw [hT, hwt, hv, hrec, hp, show (a - 1 / 2) / z9_b x = n73f_v10 x a from rfl]
  field_simp
  ring

lemma n73f_T_half : n73e_T x (1 / 2) = 1 := by
  unfold n73e_T; simp

lemma n73f_T_half_x (hx : x ≠ 0) : n73e_T x (1 / 2 + x) = 1 := by
  unfold n73e_T
  rw [show π * I * (2 * (1 / 2 + x) - 1) / x = 2 * π * I by field_simp; ring]
  exact Complex.exp_two_pi_mul_I

/-- **Observation M10** of v93, the coefficients: for `Im x < 0`, at `a = ½` and `a = ½ + x`,
`x·A = N_{j1}·Q^{e_j}Q̃^{−e₁}`, `x·B = N_{j2}·Q^{e_j}Q̃^{−e₂}`
(`Q^{e} = e^{−2πixe}`, `Q̃^{−e} = e^{−2πie/x}`). -/
theorem n73f_obsM10_coeff (hx : x.im < 0) :
    x * n73f_A10 x (1 / 2) =
        -(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) * x) * qOf (-(11 / 60) / x) ∧
    x * n73f_B10 x (1 / 2) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x) ∧
    x * n73f_A10 x (1 / 2 + x) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) * x) * qOf (-(11 / 60) / x) ∧
    x * n73f_B10 x (1 / 2 + x) =
        2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x) := by
  have hs := n33_lower_slit hx
  have hx0 := slitPlane_ne_zero (n33_lower_slit hx)
  have hb := n73f_b_ne hs
  obtain ⟨⟨a1, -, a3⟩, ⟨b1, -, b3⟩⟩ := n73f_theorem101_slit hs
  have v1 : n73f_v10 x (1 / 2) = 0 := by unfold n73f_v10; simp
  have v2 : n73f_v10 x (1 / 2 + x) = z9_b x := by
    unfold n73f_v10; rw [show (1 / 2 + x - 1 / 2 : ℂ) = z9_b x ^ 2 by rw [n33_b_sq hs]; ring]
    field_simp
  unfold n73f_A10 n73f_B10
  rw [v1, v2, n73f_N91_eq hx, n73f_N91_eq hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← a1]; field_simp
  · rw [← a3]; field_simp
  · rw [← b1]; field_simp
  · rw [← b3]; field_simp

/-- **v96 Theorem 101**, whole: the identities on `ℂ′`, and below the axis the statements of
Observation M10 of v93 (`x·A`, `x·B` for the law of v86 at `a = ½`, `½ + x`).

Scope: `ℂ′ = slitPlane`; `I = n33_FI` (Proposition E of v30), equal to the integral of v12 above
the axis; `p = n21_p x = e^{−πi/x}`, `e^{2πiαx} = qOf (α·x)`; `ν₀^{el} = n73f_nuel`, equal below
the axis to `ν₀^♭ = n73e_N91` of the law (`n73f_N91_eq`); `A`, `B`, `ψ^{raw}` are `n73f_A10`,
`n73f_B10`, `n73f_psiraw`, read off from the law `n73e_L91` by `n73f_L91_split` (at `T = 1`,
for any `g` satisfying the three-term relation at the nome `Q̃ = P²`).
[formalises: v96 Theorem 101] -/
theorem n73f_theorem101_whole :
    (∀ x : ℂ, type_of% (n73f_theorem101_slit (x := x))) ∧
    (∀ x : ℂ, type_of% (n73f_obsM10_coeff (x := x))) ∧
    (∀ (x : ℂ) (δ h₀ : ℝ) (g : ℂ → ℂ) (a : ℂ), n73e_T x a = 1 →
      g (-1 / n73e_P x ^ 4) =
        n73e_P x ^ 4 * (g (-1) - 1) + n73e_P x ^ 2 * g (-1 / n73e_P x ^ 2) →
      n73e_L91 x δ h₀ g a = n73f_psiraw x δ h₀ a + n73f_A10 x a * g (-1) +
        n73f_B10 x a * g (-1 / n73e_P x ^ 2)) :=
  ⟨fun _ hx ↦ n73f_theorem101_slit hx, fun _ hx ↦ n73f_obsM10_coeff hx,
    fun _ _ _ _ _ hT hrec ↦ n73f_L91_split hT hrec⟩

end MockTheta.N73
