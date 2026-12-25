module

public import MockTheta.N34EDef
public import MockTheta.N34LRes
public import MockTheta.N34PhiB
public import QSeries.Analytic.QPochhammerJointHolo
import Mathlib.Tactic

/-!
# `1/Φ_b` on the cut plane: joint holomorphy and the inversion relation

`n34_e_iPhi x y` is `1/Φ_b(y)` for `x ∈ ℂ \ (−∞, 0]` (product at the modulus `x` for `Im x > 0`,
at `1/x` for `Im x < 0`, Faddeev's integral `Ψ` on the positive axis).

* `n39_K0 x = e^{πi(x + 1/x)/12}`, the constant `Φ_b(0)²` of the inversion relation;
* `n39_iPhi_upper`: for `Im x > 0`, `n34_e_iPhi x = n34_l_Psi x`;
* `n39_iPhi_diff`: `(x, y) ↦ n34_e_iPhi x y` is holomorphic at every `(x, y)`, `x` in the cut
  plane, `y` not a zero of `Φ_b` (`n29_good x y`);
* `n39_inversion`: `(1/Φ_b(y))·(1/Φ_b(−y))·K₀e^{πiy²} = 1` when `y` and `−y` are not zeros.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N39

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 QSeries.Analytic

variable {x y : ℂ}

/-- `K₀ = Φ_b(0)² = e^{πi(x + 1/x)/12}`. -/
def n39_K0 (x : ℂ) : ℂ := cexp (π * I * (x + x⁻¹) / 12)

theorem n39_iPhi_upper (hx : 0 < x.im) (y : ℂ) : n34_e_iPhi x y = n34_l_Psi x y := by
  rw [n34_e_iPhi, if_pos hx, n34_e_R, n34_l_Psi]
  by_cases h : z9_N x y = 0
  · rw [if_pos h, if_neg (not_not.2 h), Complex.exp_neg]; ring
  · rw [if_neg h, if_pos h]

/-! ### Joint holomorphy of the products -/

/-- `(X, y) ↦ N(y)` at the modulus `X` is jointly holomorphic for `Im X > 0`. -/
lemma n39_differentiableAt_N {X : ℂ} (hX : 0 < X.im) (y : ℂ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_N p.1 p.2) (X, y) := by
  have hb : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_b p.1) (X, y) :=
    (n33_differentiableAt_b (n33_upper_slit hX)).comp (X, y) differentiableAt_fst
  have hin : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (z9_aN p.1 p.2, z9_Q p.1)) (X, y) := by
    unfold z9_aN z9_Q
    refine DifferentiableAt.prodMk ?_ (by fun_prop)
    exact (by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -cexp (π * I * p.1)) (X, y)).mul
      (((differentiableAt_const _).mul hb).mul differentiableAt_snd).cexp
  exact (differentiableAt_qPochhammerInf_prod (a₀ := z9_aN X y) (z9_norm_Q_lt_one hX)).comp
    (X, y) hin

/-- `(X, y) ↦ D(y)` at the modulus `X` is jointly holomorphic for `Im X > 0`. -/
lemma n39_differentiableAt_D {X : ℂ} (hX : 0 < X.im) (y : ℂ) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_D p.1 p.2) (X, y) := by
  have hb : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_b p.1) (X, y) :=
    (n33_differentiableAt_b (n33_upper_slit hX)).comp (X, y) differentiableAt_fst
  have hX0 := z9_ne_zero hX
  have hb0 := z9_b_ne_zero hX
  have hinv : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1⁻¹) (X, y) :=
    (differentiableAt_inv hX0).comp (X, y) differentiableAt_fst
  have hin : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (z9_aD p.1 p.2, z9_Qt p.1)) (X, y) := by
    unfold z9_aD z9_Qt
    simp only [div_eq_mul_inv]
    refine DifferentiableAt.prodMk ?_ ?_
    · exact (((differentiableAt_const _).mul hinv).neg.cexp).neg.mul
        ((((differentiableAt_const _).mul differentiableAt_snd).mul (hb.inv hb0)).cexp)
    · exact ((differentiableAt_const _).mul hinv).neg.cexp
  exact (differentiableAt_qPochhammerInf_prod (a₀ := z9_aD X y) (z9_norm_Qt_lt_one hX)).comp
    (X, y) hin

/-- Precomposition with `(X, y) ↦ (X, −y)`. -/
lemma n39_differentiableAt_neg {f : ℂ × ℂ → ℂ} {X y : ℂ} (h : DifferentiableAt ℂ f (X, -y)) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ f (p.1, -p.2)) (X, y) :=
  h.comp (f := fun p : ℂ × ℂ ↦ (p.1, -p.2)) (X, y) (by fun_prop)

/-- `n34_e_R` is jointly holomorphic at every `(X, y)`, `Im X > 0`, `y` not a zero of `Φ_b`. -/
theorem n39_differentiableAt_R {X : ℂ} (hX : 0 < X.im) (hg : n29_good X y) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n34_e_R p.1 p.2) (X, y) := by
  have hN := n39_differentiableAt_N hX y
  have hD := n39_differentiableAt_D hX y
  have hup : ∀ᶠ p : ℂ × ℂ in 𝓝 (X, y), 0 < p.1.im :=
    continuousAt_const.eventually_lt (continuous_im.comp continuous_fst).continuousAt hX
  by_cases h0 : z9_N X y = 0
  · have hD' := n34_e_D_neg_ne hX h0 hg
    have hDm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_D p.1 (-p.2)) (X, y) :=
      n39_differentiableAt_neg (f := fun p : ℂ × ℂ ↦ z9_D p.1 p.2) (n39_differentiableAt_D hX (-y))
    have hNm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_N p.1 (-p.2)) (X, y) :=
      n39_differentiableAt_neg (f := fun p : ℂ × ℂ ↦ z9_N p.1 p.2) (n39_differentiableAt_N hX (-y))
    have hK : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_K0 p.1) (X, y) :=
      DifferentiableAt.comp (g := z9_K0) (f := fun p : ℂ × ℂ ↦ p.1) (X, y)
        (n33_differentiableAt_K0 hX) differentiableAt_fst
    have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (X, y), z9_D p.1 (-p.2) ≠ 0 :=
      hDm.continuousAt.eventually_ne hD'
    have hc : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦
        z9_N p.1 (-p.2) * (z9_K0 p.1 * cexp (π * I * p.2 ^ 2) * z9_D p.1 (-p.2))⁻¹) (X, y) :=
      hNm.mul (((hK.mul (by fun_prop)).mul hDm).inv
        (mul_ne_zero (mul_ne_zero (n33_K0_ne hX) (Complex.exp_ne_zero _)) hD'))
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hev, hup] with p h1 h2
    rw [n34_e_R_inv h2 h1, div_eq_mul_inv]
  · have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (X, y), z9_N p.1 p.2 ≠ 0 := hN.continuousAt.eventually_ne h0
    have hc : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ z9_D p.1 p.2 * (z9_N p.1 p.2)⁻¹) (X, y) :=
      hD.mul (hN.inv h0)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hev] with p hp
    rw [n34_e_R, if_neg hp, div_eq_mul_inv]

theorem n39_iPhi_diff (hx : x ∈ slitPlane) (hg : n29_good x y) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n34_e_iPhi p.1 p.2) (x, y) := by
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · have hX := n34_e_im_inv_pos hxi
    have hg' := (n34_e_good_inv hx).1 hg
    have hx0 := slitPlane_ne_zero hx
    have hc : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n34_e_R p.1⁻¹ p.2) (x, y) :=
      DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ n34_e_R p.1 p.2)
        (f := fun p : ℂ × ℂ ↦ (p.1⁻¹, p.2)) (x, y) (n39_differentiableAt_R hX hg')
        (((differentiableAt_inv hx0).comp (x, y) differentiableAt_fst).prodMk
          differentiableAt_snd)
    refine hc.congr_of_eventuallyEq ?_
    have ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), p.1.im < 0 :=
      (continuous_im.comp continuous_fst).continuousAt.eventually_lt
        (g := fun _ : ℂ × ℂ ↦ (0 : ℝ)) continuousAt_const hxi
    filter_upwards [ev] with p hp
    rw [n34_e_iPhi, if_neg (by linarith), if_pos hp]
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hxi h
    obtain ⟨k1, k2, k3⟩ := n29_c_valid (n34_e_inv_re_pos hre)
    have hx0 := n29_ne_zero_of_re hre
    refine (n29_differentiableAt_Psi hre k1 k2 k3 hg).congr_of_eventuallyEq ?_
    have ev1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), 0 < p.1.re :=
      continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt hre
    have ev2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), n29_c x < (p.1⁻¹).re :=
      continuousAt_const.eventually_lt (continuous_re.continuousAt.comp
        ((continuousAt_inv₀ hx0).comp continuous_fst.continuousAt)) k3
    filter_upwards [ev1, ev2, n34_e_good_eventually hx hg] with p h1 h2 h3
    exact n34_e_iPhi_eq_Psi h1 k1 k2 h2 h3
  · refine (n39_differentiableAt_R hxi hg).congr_of_eventuallyEq ?_
    have ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, y), 0 < p.1.im :=
      continuousAt_const.eventually_lt (f := fun _ : ℂ × ℂ ↦ (0 : ℝ))
        (continuous_im.comp continuous_fst).continuousAt hxi
    filter_upwards [ev] with p hp
    rw [n34_e_iPhi, if_pos hp]

/-! ### The inversion relation -/

/-- Good `y` gives `N(y) ≠ 0` or `D(−y) ≠ 0`. -/
lemma n39_N_or_D {X : ℂ} (hX : 0 < X.im) (hg : n29_good X y) :
    z9_N X y ≠ 0 ∨ z9_D X (-y) ≠ 0 := by
  by_cases h : z9_N X y = 0
  · exact Or.inr (n34_e_D_neg_ne hX h hg)
  · exact Or.inl h

/-- The inversion relation for `n34_e_R` at a modulus `X`, `Im X > 0`. -/
theorem n39_inversion_R {X : ℂ} (hX : 0 < X.im) (hg : n29_good X y) (hg' : n29_good X (-y)) :
    n34_e_R X y * n34_e_R X (-y) * (z9_K0 X * cexp (π * I * y ^ 2)) = 1 := by
  have hinv := z9_inversion hX y
  have hK := n33_K0_ne hX
  have hE := Complex.exp_ne_zero (π * I * y ^ 2)
  have hsq : (-y) ^ 2 = y ^ 2 := neg_sq y
  rcases n39_N_or_D hX hg with h1 | h1 <;> rcases n39_N_or_D hX hg' with h2 | h2 <;>
    try rw [neg_neg] at h2
  · rw [n34_e_R_of_ne h1, n34_e_R_of_ne h2, z9_Phi, z9_Phi, inv_div, inv_div]
    have hDD : z9_D X y * z9_D X (-y) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hinv; exact mul_ne_zero h1 h2 hinv
    have hD1 : z9_D X y ≠ 0 := left_ne_zero_of_mul hDD
    have hD2 : z9_D X (-y) ≠ 0 := right_ne_zero_of_mul hDD
    generalize cexp (π * I * y ^ 2) = E at hinv hE ⊢
    field_simp
    linear_combination -hinv
  · rw [n34_e_R_of_ne h1, z9_Phi, inv_div, n34_e_R_inv hX (by rwa [neg_neg]), neg_neg, hsq]
    field_simp
  · rw [n34_e_R_of_ne h2, z9_Phi, inv_div, n34_e_R_inv hX h1]
    field_simp
  · rw [n34_e_R_inv hX h1, n34_e_R_inv hX (by rwa [neg_neg]), neg_neg, hsq]
    generalize cexp (π * I * y ^ 2) = E at hinv hE ⊢
    field_simp
    linear_combination hinv

theorem n39_inversion (hx : x ∈ slitPlane) (hg : n29_good x y) (hg' : n29_good x (-y)) :
    n34_e_iPhi x y * n34_e_iPhi x (-y) * (n39_K0 x * cexp (π * I * y ^ 2)) = 1 := by
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · have hX := n34_e_im_inv_pos hxi
    have hK : n39_K0 x = z9_K0 x⁻¹ := by
      rw [n34_K0 hX, n39_K0, inv_inv, add_comm]
    rw [n34_e_iPhi, n34_e_iPhi, if_neg (by linarith), if_pos hxi, if_neg (by linarith),
      if_pos hxi, hK]
    exact n39_inversion_R hX ((n34_e_good_inv hx).1 hg) ((n34_e_good_inv hx).1 hg')
  · have hx0 := slitPlane_ne_zero hx
    have hc1 : ContinuousAt (fun x' ↦ n34_e_iPhi x' y) x :=
      (n34_e_continuousAt_iPhi hx hg).comp (f := fun x' ↦ (x', y)) (by fun_prop)
    have hc2 : ContinuousAt (fun x' ↦ n34_e_iPhi x' (-y)) x :=
      (n34_e_continuousAt_iPhi hx hg').comp (f := fun x' ↦ (x', -y)) (by fun_prop)
    have hcK : ContinuousAt n39_K0 x := by unfold n39_K0; fun_prop (disch := exact hx0)
    have ev1 : ∀ᶠ x' in 𝓝 x, n29_good x' y :=
      ((by fun_prop : Continuous fun x' : ℂ ↦ (x', y)).tendsto x).eventually
        (n34_e_good_eventually hx hg)
    have ev2 : ∀ᶠ x' in 𝓝 x, n29_good x' (-y) :=
      ((by fun_prop : Continuous fun x' : ℂ ↦ (x', -y)).tendsto x).eventually
        (n34_e_good_eventually hx hg')
    refine n29_eq_of_upper
      (f := fun x' ↦ n34_e_iPhi x' y * n34_e_iPhi x' (-y) * (n39_K0 x' * cexp (π * I * y ^ 2)))
      (g := fun _ ↦ (1 : ℂ)) hxi
      (((hc1.mul hc2).mul (hcK.mul continuousAt_const))) continuousAt_const ?_
    filter_upwards [ev1, ev2] with x' h1 h2 hpos
    have hK : n39_K0 x' = z9_K0 x' := (n34_K0 hpos).symm
    rw [n34_e_iPhi, n34_e_iPhi, if_pos hpos, if_pos hpos, hK]
    exact n39_inversion_R hpos h1 h2
  · rw [n34_e_iPhi, n34_e_iPhi, if_pos hxi, if_pos hxi, n39_K0, ← n34_K0 hxi]
    exact n39_inversion_R hxi hg hg'

end MockTheta.N39
