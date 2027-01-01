module

public import MockTheta.N73FT102B
public import QSeries.Analytic.ParamTaylorCoeff
import Mathlib.Tactic

/-!
# v96 Theorem 102 (c): `ψ` is holomorphic on the cut plane

`ψ_j(x) = e^{2πix·e_j}·ν₀^{el}(a_j, x)·{ℬ₀′(½) − (2πi/x)·I((a_j − ½)/b)}`, `a₁ = ½`, `a₂ = ½ + x`,
with `ℬ₀(c₀) = J₀((a − c₀)/b) − w̃I((a − c₀ − 1)/b) + w̃P⁻¹T·I((a − c₀)/b)` (`n73e_B0`), `J₀` the
line integral `n39_J` along a line admissible for the strip `0` at `c₀` and `I = n33_FI`.

* `n73f_half_adm_slit`: such lines exist at `c₀ = ½` for every `x ∈ ℂ′` (the proof of
  `n73e_half_adm_lower`, which only uses `x ∈ ℂ′`);
* `n73f_psiL_indep`: the value does not depend on the line (Lemma L (iii) of v34 with `k = k′`,
  `n39_J_sub`), so `ψ` is a function of `x` (`n73f_psiC`);
* `n73f_psiC_diff`: near `x₀` one line serves for all `x`; `ℬ₀` is holomorphic in `(x, c₀)`
  there (`n39_J_diff`, `n33_holo`), so its `c₀`-derivative at `½` is holomorphic in `x`
  (`differentiableOn_taylorCoeff_param`);
* `n73f_psiC_upper`, `n73f_psiC_lower`: `ψ` is `n73f_psi1/2` above and `n73f_psiB1/2` below.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29
  MockTheta.N33 MockTheta.N34 MockTheta.N37 MockTheta.N39 QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-- Admissible lines for the strip `0` at `c₀ = ½` exist for every `x ∈ ℂ′`. -/
lemma n73f_half_adm_slit (hs : x ∈ slitPlane) : ∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ := by
  have hx0 := slitPlane_ne_zero hs
  have hu := n33_b_re_pos hs
  have hb0 : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  set b := z9_b x with hbdef
  have hcb : n34_l_cb x = I * (b + 1 / b) / 2 := rfl
  have hlin : ∀ (δ : ℝ) (y w : ℂ), n28_ht δ (y + w) = n28_ht δ y + n28_ht δ w := by
    intro δ y w; unfold n28_ht; rw [add_mul, add_im]
  have hneg : ∀ (δ : ℝ) (y : ℂ), n28_ht δ (-y) = -n28_ht δ y := by
    intro δ y; unfold n28_ht; rw [neg_mul, neg_im]
  have hs0 : n34_l_s x (1 / 2) 0 = n34_l_cb x := by
    rw [n34_l_s, hcb, ← hbdef, ← hb2]; push_cast; field_simp; ring
  have hs1 : n34_l_s x (1 / 2) (0 - 1) = n34_l_cb x + -(I * b) := by
    rw [n34_l_s, hcb, ← hbdef, ← hb2]; push_cast; field_simp; ring
  have h0b : 0 < n28_ht 0 (I * b) := by
    simp [n28_ht, hu]
  have h0c : 0 < n28_ht 0 (n34_l_cb x) := by
    rw [hcb]
    have hn : 0 < Complex.normSq b := Complex.normSq_pos.2 hb0
    simp only [n28_ht, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    simp only [one_div, div_ofNat_im, mul_im, I_re, add_im, inv_im, zero_mul, I_im, add_re,
      inv_re, one_mul, zero_add, Nat.ofNat_pos, div_pos_iff_of_pos_right, gt_iff_lt]
    positivity
  have harg : 0 < π / 2 - |arg b| := by
    have := (Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl hu)
    linarith
  have e1 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < n28_ht δ (I * b) :=
    continuousAt_const.eventually_lt (n34_l_g_ht_continuous _).continuousAt h0b
  have e2 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < n28_ht δ (n34_l_cb x) :=
    continuousAt_const.eventually_lt (n34_l_g_ht_continuous _).continuousAt h0c
  have e3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < π / 2 - |arg b| := Iio_mem_nhds harg
  obtain ⟨δ, ⟨h1, h2, h3⟩, h4⟩ := (((e1.and (e2.and e3)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)).exists
  set C := n28_ht δ (n34_l_cb x)
  set B := n28_ht δ (I * b)
  have r1 : n28_ht δ (n34_l_s x (1 / 2) (0 - 1)) = C - B := by
    rw [hs1, hlin, hneg]; ring
  have r2 : n28_ht δ (-n34_l_cb x) = -C := hneg _ _
  have r3 : n28_ht δ (n34_l_s x (1 / 2) 0) = C := by rw [hs0]
  have hm : max (C - B) (-C) < C := max_lt_iff.2 ⟨by linarith, by linarith⟩
  have hm1 := le_max_left (C - B) (-C)
  have hm2 := le_max_right (C - B) (-C)
  refine ⟨δ, (max (C - B) (-C) + C) / 2, h4, h3, ?_, ?_, ?_⟩
  · rw [r1]; linarith
  · rw [r2]; linarith
  · rw [r3]; linarith

/-! ### `ψ` along a line, and independence of the line -/

/-- `ψ` along a line `(δ, h₀)`: `e^{2πix·e}·ν₀^{el}(a, x)·{ℬ₀′(½) − (2πi/x)·I((a − ½)/b)}`. -/
def n73f_psiL (x : ℂ) (δ h₀ : ℝ) (e a : ℂ) : ℂ :=
  qOf (e * x) * n73f_nuel a x *
    (deriv (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2) -
      2 * π * I / x * n33_FI x ((a - 1 / 2) / z9_b x))

lemma n73f_adm_nhds {δ h₀ : ℝ} (hx : x ∈ slitPlane) {c : ℂ} (h : n34_l_adm x c 0 δ h₀) :
    ∀ᶠ c' in 𝓝 c, n34_l_adm x c' 0 δ h₀ := by
  have ho := n39_dom_open 0 δ h₀
  have hc : Continuous fun c' : ℂ ↦ (x, c') := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds ⟨hx, h⟩)] with c' hc'
  exact hc'.2

/-- `ℬ₀` does not depend on the line admissible for the strip `0` (Lemma L (iii), `k = k′`). -/
lemma n73f_B0_indep {δ h δ' h' : ℝ} (hx : x ∈ slitPlane) {c : ℂ} (h1 : n34_l_adm x c 0 δ h)
    (h2 : n34_l_adm x c 0 δ' h') (a : ℂ) : n73e_B0 x c δ h a = n73e_B0 x c δ' h' a := by
  have e := n39_J_sub hx ((a - c) / z9_b x) h1 h2
  simp only [n39_Sb, Finset.Ico_self, Finset.sum_empty, sub_zero] at e
  unfold n73e_B0
  rw [sub_eq_zero.1 e]

lemma n73f_psiL_indep {δ h δ' h' : ℝ} (hx : x ∈ slitPlane) (h1 : n34_l_adm x (1 / 2) 0 δ h)
    (h2 : n34_l_adm x (1 / 2) 0 δ' h') (e a : ℂ) :
    n73f_psiL x δ h e a = n73f_psiL x δ' h' e a := by
  have hd : deriv (fun c ↦ n73e_B0 x c δ h a) (1 / 2) =
      deriv (fun c ↦ n73e_B0 x c δ' h' a) (1 / 2) := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [n73f_adm_nhds hx h1, n73f_adm_nhds hx h2] with c hc1 hc2
    exact n73f_B0_indep hx hc1 hc2 a
  unfold n73f_psiL
  rw [hd]

/-- `ψ` on `ℂ′` at `a = ½ + t·x`: `n73f_psiL` along a chosen admissible line (`0` off `ℂ′`). -/
def n73f_psiC (e t x : ℂ) : ℂ :=
  open Classical in
  if h : x ∈ slitPlane then
    n73f_psiL x (n73f_half_adm_slit h).choose (n73f_half_adm_slit h).choose_spec.choose e
      (1 / 2 + t * x)
  else 0

lemma n73f_psiC_eq {δ h₀ : ℝ} (hx : x ∈ slitPlane) (h : n34_l_adm x (1 / 2) 0 δ h₀) (e t : ℂ) :
    n73f_psiC e t x = n73f_psiL x δ h₀ e (1 / 2 + t * x) := by
  unfold n73f_psiC
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact n73f_psiL_indep hx (n73f_half_adm_slit hx).choose_spec.choose_spec h _ _

/-! ### Holomorphy -/

/-- `(x, w) ↦ ℬ₀(½ + w)` at `a = ½ + t·x` is holomorphic where the line stays admissible. -/
lemma n73f_B0_joint {δ h₀ : ℝ} (t : ℂ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n73e_B0 p.1 (1 / 2 + p.2) δ h₀ (1 / 2 + t * p.1))
      {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 (1 / 2 + p.2) 0 δ h₀} := by
  rintro ⟨x, w⟩ ⟨hx, ha⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hx0 := slitPlane_ne_zero hx
  have hb := n33_b_ne hx
  have hbd : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_b p.1) (x, w) :=
    (n33_differentiableAt_b hx).comp (x, w) differentiableAt_fst
  have hbi := hbd.inv hb
  have hdiv : ∀ f : ℂ × ℂ → ℂ, DifferentiableAt ℂ f (x, w) →
      DifferentiableAt ℂ (fun p ↦ f p / z9_b p.1) (x, w) := fun f hf ↦ by
    simp only [div_eq_mul_inv]; exact hf.mul hbi
  have hJ := (n39_J_diff 0 δ h₀).differentiableAt
    (((n39_dom_open 0 δ h₀).prod isOpen_univ).mem_nhds
      (show ((x, 1 / 2 + w), (1 / 2 + t * x - (1 / 2 + w)) / z9_b x) ∈ _ from
        ⟨⟨hx, ha⟩, mem_univ _⟩))
  have hJ' : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦
      n39_J δ h₀ p.1 (1 / 2 + p.2) ((1 / 2 + t * p.1 - (1 / 2 + p.2)) / z9_b p.1)) (x, w) := by
    have hψ : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦
        ((p.1, 1 / 2 + p.2), (1 / 2 + t * p.1 - (1 / 2 + p.2)) / z9_b p.1)) (x, w) :=
      (by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (p.1, 1 / 2 + p.2)) (x, w)).prodMk
        (hdiv _ (by fun_prop : DifferentiableAt ℂ
          (fun p : ℂ × ℂ ↦ 1 / 2 + t * p.1 - (1 / 2 + p.2)) (x, w)))
    have h := hJ.comp (x, w) hψ
    exact h
  have hI : ∀ f : ℂ × ℂ → ℂ, DifferentiableAt ℂ f (x, w) →
      DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 (f p)) (x, w) := fun f hf ↦ by
    have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) (x, f (x, w)) :=
      (n33_holo.1 (x, f (x, w)) ⟨hx, mem_univ _⟩).differentiableAt
        ((isOpen_slitPlane.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
    exact h1.comp (x, w) (differentiableAt_fst.prodMk hf)
  have hI1 := hI (fun p ↦ (1 / 2 + t * p.1 - (1 / 2 + p.2) - 1) / z9_b p.1)
    (hdiv _ (by fun_prop : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ 1 / 2 + t * p.1 - (1 / 2 + p.2) - 1) (x, w)))
  have hI2 := hI (fun p ↦ (1 / 2 + t * p.1 - (1 / 2 + p.2)) / z9_b p.1)
    (hdiv _ (by fun_prop : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ 1 / 2 + t * p.1 - (1 / 2 + p.2)) (x, w)))
  have hW : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n73e_wt p.1 (1 / 2 + p.2)) (x, w) := by
    unfold n73e_wt; fun_prop (disch := simpa using hx0)
  have hP0 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n73e_P p.1) (x, w) := by
    unfold n73e_P; fun_prop (disch := simpa using hx0)
  have hPi := hP0.inv (Complex.exp_ne_zero _)
  have hT : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n73e_T p.1 (1 / 2 + t * p.1)) (x, w) := by
    unfold n73e_T; fun_prop (disch := simpa using hx0)
  exact (hJ'.sub (hW.mul hI1)).add (((hW.mul hPi).mul hT).mul hI2)

/-- Along a fixed line admissible at `(x₀, ½)`, `x ↦ ψ` is holomorphic at `x₀`. -/
lemma n73f_psiL_diff {δ h₀ : ℝ} {x₀ : ℂ} (hx₀ : x₀ ∈ slitPlane)
    (h : n34_l_adm x₀ (1 / 2) 0 δ h₀) (e t : ℂ) :
    DifferentiableAt ℂ (fun x ↦ n73f_psiL x δ h₀ e (1 / 2 + t * x)) x₀ := by
  set S := {p : ℂ × ℂ | p.1 ∈ slitPlane ∧ n34_l_adm p.1 (1 / 2 + p.2) 0 δ h₀}
  have hSo : IsOpen S := (n39_dom_open 0 δ h₀).preimage
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, 1 / 2 + p.2))
  set V := {x : ℂ | (x, (0 : ℂ)) ∈ S}
  have hVo : IsOpen V := hSo.preimage (by fun_prop)
  have hxV : x₀ ∈ V := ⟨hx₀, by simpa using h⟩
  have hD := differentiableOn_taylorCoeff_param
    (f := fun x w ↦ n73e_B0 x (1 / 2 + w) δ h₀ (1 / 2 + t * x)) hSo (n73f_B0_joint t)
    (U := V) (fun a ha ↦ ha) 1
  have hD' : ∀ x, taylorCoeff (fun w ↦ n73e_B0 x (1 / 2 + w) δ h₀ (1 / 2 + t * x)) 1 =
      deriv (fun c ↦ n73e_B0 x c δ h₀ (1 / 2 + t * x)) (1 / 2) := by
    intro x
    simp only [taylorCoeff, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [deriv_comp_const_add (f := fun c ↦ n73e_B0 x c δ h₀ (1 / 2 + t * x)), add_zero]
  have hDx : DifferentiableAt ℂ
      (fun x ↦ deriv (fun c ↦ n73e_B0 x c δ h₀ (1 / 2 + t * x)) (1 / 2)) x₀ := by
    simp_rw [← hD']
    exact (hD x₀ hxV).differentiableAt (hVo.mem_nhds hxV)
  have hx0 := slitPlane_ne_zero hx₀
  unfold n73f_psiL
  have hq : DifferentiableAt ℂ (fun x ↦ qOf (e * x)) x₀ := by unfold qOf; fun_prop
  have hn := n73f_nuel_diff (a := fun x ↦ 1 / 2 + t * x) (by fun_prop) hx₀
  have hI := n73f_FI_diff (f := fun x ↦ (1 / 2 + t * x - 1 / 2) / z9_b x)
    (fun y hy ↦ (by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦ 1 / 2 + t * x - 1 / 2) y).div
      (n73f_b_diff hy) (n73f_b_ne hy)) hx₀
  have hc : DifferentiableAt ℂ (fun x : ℂ ↦ 2 * π * I / x) x₀ := by
    fun_prop (disch := exact hx0)
  exact (hq.mul hn).mul (hDx.sub (hc.mul hI))

/-- `ψ` is holomorphic on `ℂ′`. -/
theorem n73f_psiC_diff (e t : ℂ) : DifferentiableOn ℂ (n73f_psiC e t) slitPlane := by
  intro x₀ hx₀
  obtain ⟨δ, h₀, h⟩ := n73f_half_adm_slit hx₀
  refine ((n73f_psiL_diff hx₀ h e t).congr_of_eventuallyEq ?_).differentiableWithinAt
  have ho := n39_dom_open 0 δ h₀
  have hc : Continuous fun x : ℂ ↦ (x, (1 / 2 : ℂ)) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds ⟨hx₀, h⟩)] with x hx
  exact n73f_psiC_eq hx.1 hx.2 e t

/-! ### Above and below the axis -/

lemma n73f_B0_upper {δ h₀ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (a c : ℂ) : n73e_B0 x c δ h₀ a = n73f_B0 x δ h₀ a c := by
  have hp : (n73e_P x)⁻¹ = n21_p x := (eq_inv_of_mul_eq_one_left n73f_p_P).symm
  unfold n73e_B0 n73f_B0
  rw [n39_J_upper hx, (n33_upper_eq hx hδ hδ' _).1, (n33_upper_eq hx hδ hδ' _).1, hp]
  rfl

lemma n73f_psiC_upper {δ h₀ : ℝ} (hx : 0 < x.im) (h : n34_l_adm x (1 / 2) 0 δ h₀) :
    n73f_psiC (11 / 60) 0 x = n73f_psi1 x δ h₀ ∧ n73f_psiC (59 / 60) 1 x = n73f_psi2 x δ h₀ := by
  have hs := n33_upper_slit hx
  have hδ := h.1
  have hδ' := N54.n54_y_delta_lt hx h
  have hb := n73f_b_ne hs
  have hbb : x / z9_b x = z9_b x := by
    rw [div_eq_iff hb, ← sq, n33_b_sq hs]
  rw [n73f_psiC_eq hs h, n73f_psiC_eq hs h]
  unfold n73f_psiL n73f_psi1 n73f_psi2
  simp only [zero_mul, add_zero, one_mul, sub_self, zero_div,
    show (1 / 2 + x - 1 / 2 : ℂ) = x by ring, hbb]
  have f1 : (fun c ↦ n73e_B0 x c δ h₀ (1 / 2)) = n73f_B0 x δ h₀ (1 / 2) :=
    funext fun c ↦ n73f_B0_upper hx hδ hδ' _ c
  have f2 : (fun c ↦ n73e_B0 x c δ h₀ (1 / 2 + x)) = n73f_B0 x δ h₀ (1 / 2 + x) :=
    funext fun c ↦ n73f_B0_upper hx hδ hδ' _ c
  rw [f1, f2, (n33_upper_eq hx hδ hδ' 0).1, (n33_upper_eq hx hδ hδ' _).1]
  exact ⟨rfl, rfl⟩

lemma n73f_psiC_lower {δ h₀ : ℝ} (hx : x.im < 0) (h : n34_l_adm x (1 / 2) 0 δ h₀) :
    n73f_psiC (11 / 60) 0 x = n73f_psiB1 x δ h₀ ∧
      n73f_psiC (59 / 60) 1 x = n73f_psiB2 x δ h₀ := by
  have hs := n33_lower_slit hx
  rw [n73f_psiC_eq hs h, n73f_psiC_eq hs h]
  unfold n73f_psiL n73f_psiB1 n73f_psiB2 n73f_psiraw n73f_v10
  simp only [zero_mul, add_zero, one_mul, n73f_N91_eq hx]
  constructor <;> ring

/-- **v96 Theorem 102 (c)**: `ψ` is holomorphic on `ℂ′`.

Scope: `ψ = (n73f_psiC (11/60) 0, n73f_psiC (59/60) 1)`: the formula of v96 §3 with
`ν₀^{el} = n73f_nuel`, `I = n33_FI` and `J₀` along any line admissible for the strip `0` at
`c₀ = ½` (they exist on all of `ℂ′`, and the value does not depend on the line); it is
`n73f_psi1/2` of part (a) above the axis and `n73f_psiB1/2` of part (b) below. The proof uses
holomorphy of `J₀` for a locally fixed line (`n39_J_diff`) instead of the meromorphy of `ν·J₀`
(Proposition M (iii) of v35) and the division by `ν`.
[formalises: v96 Theorem 102 (c)] -/
theorem n73f_theorem102c :
    DifferentiableOn ℂ (n73f_psiC (11 / 60) 0) slitPlane ∧
    DifferentiableOn ℂ (n73f_psiC (59 / 60) 1) slitPlane ∧
    (∀ (x : ℂ) (δ h₀ : ℝ), 0 < x.im → n34_l_adm x (1 / 2) 0 δ h₀ →
      n73f_psiC (11 / 60) 0 x = n73f_psi1 x δ h₀ ∧ n73f_psiC (59 / 60) 1 x = n73f_psi2 x δ h₀) ∧
    (∀ (x : ℂ) (δ h₀ : ℝ), x.im < 0 → n34_l_adm x (1 / 2) 0 δ h₀ →
      n73f_psiC (11 / 60) 0 x = n73f_psiB1 x δ h₀ ∧
        n73f_psiC (59 / 60) 1 x = n73f_psiB2 x δ h₀) :=
  ⟨n73f_psiC_diff _ _, n73f_psiC_diff _ _, fun _ _ _ hx h ↦ n73f_psiC_upper hx h,
    fun _ _ _ hx h ↦ n73f_psiC_lower hx h⟩

/-- **v96 Theorem 102**, all three parts: one function `ψ`, holomorphic on `ℂ′`, with
`G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x)` above the axis and `g(x) = x⁻¹N·g(−1/x) + ψ(x)` below.

Scope: as in `n73f_theorem102a`, `n73f_theorem102b` and `n73f_theorem102c` (the `ψ` of (a), (b)
are the restrictions of `n73f_psiC`).
[formalises: v96 Theorem 102] -/
theorem n73f_theorem102 :
    (∀ x : ℂ, type_of% (n73f_theorem102a (x := x))) ∧
    (∀ x : ℂ, type_of% (n73f_theorem102b (x := x))) ∧ type_of% n73f_theorem102c :=
  ⟨fun _ hx ↦ n73f_theorem102a hx, fun _ hx ↦ n73f_theorem102b hx, n73f_theorem102c⟩

end MockTheta.N73
