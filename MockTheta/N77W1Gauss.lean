module

public import QSeries.Analytic.EulerMaclaurinEntire
public import QSeries.Analytic.GaussTaylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# The Gaussian `F(X, Y) = e^{−2(X² + 8XY + Y²)}` of the 2D Euler–Maclaurin argument (v283 §1)

Notation of the proof of v283 Lemma P395 (2): `F(z, y) = e^{−2(z² + 8zy + y²)}` (`n77_w1_F`),
symmetric and even.

* `n77_w1_F_bound`: `|F(z, y)| ≤ e^{501}e^{−X−Y}` for `|z − X|, |y − Y| ≤ 2`, `X, Y ≥ 0`;
* `n77_w1_dF`: `∂_w^ℓ F(x, w) = e^{−2x²}Σ_i C(ℓ, i)(−16x)^i e^{−16xw}·g^{(ℓ−i)}(w)`, `g = e^{−2w²}`;
* `n77_w1_phi k y = ∂_z^k F(0, y)` (the boundary functions), `n77_w1_phi_eq`,
  `n77_w1_phi_diff`, `n77_w1_phi_decay`;
* `n77_w1_D k ℓ = ∂_y^ℓ ∂_z^k F(0, 0)` (the corner coefficients): `n77_w1_D_symm`
  (`D(k, ℓ) = D(ℓ, k)`) and `n77_w1_D_odd` (`D(k, ℓ) = 0` for `k + ℓ` odd);
* `n77_w1_I y = ∫₀^∞ F(X, y) dX`: holomorphic with decay (`n77_w1_I_diff`, `n77_w1_I_decay`),
  `I⁽ᵏ⁾(0) = ∫₀^∞ ∂_z^kF(0, Y) dY` (`n77_w1_I_deriv`, differentiation under the integral), and the
  even-part Gaussian `I(y) + I(−y) = (π/2)^{1/2}e^{30y²}` (`n77_w1_I_even`), whence
  `I^{(2m)}(0) = ½(π/2)^{1/2}·30^m(2m)!/m!` (`n77_w1_I_deriv_even`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Finset QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- `F(z, y) = e^{−2(z² + 8zy + y²)}`. -/
def n77_w1_F (z y : ℂ) : ℂ := cexp (-(2 * (z ^ 2 + 8 * z * y + y ^ 2)))

lemma n77_w1_F_symm (z y : ℂ) : n77_w1_F z y = n77_w1_F y z := by
  unfold n77_w1_F; congr 1; ring

lemma n77_w1_F_neg (z y : ℂ) : n77_w1_F (-z) (-y) = n77_w1_F z y := by
  unfold n77_w1_F; congr 1; ring

lemma n77_w1_F_diff (y : ℂ) : Differentiable ℂ fun z ↦ n77_w1_F z y := by
  unfold n77_w1_F; fun_prop

lemma n77_w1_F_diff2 (x : ℂ) : Differentiable ℂ fun w ↦ n77_w1_F x w := by
  unfold n77_w1_F; fun_prop

/-- `|F(z, y)| ≤ e^{501}e^{−X}e^{−Y}` for `|z − X| ≤ 2`, `|y − Y| ≤ 2`, `X, Y ≥ 0`. -/
lemma n77_w1_F_bound {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) {z y : ℂ} (hz : ‖z - X‖ ≤ 2)
    (hy : ‖y - Y‖ ≤ 2) :
    ‖n77_w1_F z y‖ ≤ Real.exp 501 * Real.exp (-X) * Real.exp (-Y) := by
  set a := z - X
  set b := y - Y
  have e : z ^ 2 + 8 * z * y + y ^ 2 = ((X ^ 2 + 8 * X * Y + Y ^ 2 : ℝ) : ℂ) +
      ((2 * X + 8 * Y : ℝ) : ℂ) * a + ((8 * X + 2 * Y : ℝ) : ℂ) * b +
      (a ^ 2 + 8 * (a * b) + b ^ 2) := by
    simp only [a, b]; push_cast; ring
  have ha1 : |a.re| ≤ 2 := (abs_re_le_norm a).trans hz
  have hb1 : |b.re| ≤ 2 := (abs_re_le_norm b).trans hy
  have ha2 : -4 ≤ (a ^ 2).re := by
    have := neg_abs_le (a ^ 2).re
    have h2 : |(a ^ 2).re| ≤ 4 := (abs_re_le_norm _).trans (by
      rw [norm_pow]; nlinarith [norm_nonneg a])
    linarith
  have hb2 : -4 ≤ (b ^ 2).re := by
    have := neg_abs_le (b ^ 2).re
    have h2 : |(b ^ 2).re| ≤ 4 := (abs_re_le_norm _).trans (by
      rw [norm_pow]; nlinarith [norm_nonneg b])
    linarith
  have hab : -4 ≤ (a * b).re := by
    have := neg_abs_le (a * b).re
    have h2 : |(a * b).re| ≤ 4 := (abs_re_le_norm _).trans (by
      rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b])
    linarith
  have hre : (z ^ 2 + 8 * z * y + y ^ 2).re = X ^ 2 + 8 * X * Y + Y ^ 2 +
      (2 * X + 8 * Y) * a.re + (8 * X + 2 * Y) * b.re +
        ((a ^ 2).re + 8 * (a * b).re + (b ^ 2).re) := by
    rw [e]; simp only [add_re, re_ofReal_mul, ofReal_re, mul_re]; norm_num
  rw [n77_w1_F, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hre2 : (-(2 * (z ^ 2 + 8 * z * y + y ^ 2))).re = -(2 * (z ^ 2 + 8 * z * y + y ^ 2).re) := by
    simp
  rw [hre2, hre]
  have h1 := abs_le.1 ha1
  have h2 := abs_le.1 hb1
  nlinarith [sq_nonneg (X - 41 / 4), sq_nonneg (Y - 41 / 4), mul_nonneg hX hY]

/-- `|F(x, w)| ≤ e^{2R² + (16R+1)²/8}e^{−x}` for real `x ≥ 0` and `|w| ≤ R`. -/
lemma n77_w1_F_bound_real {x : ℝ} (hx : 0 ≤ x) {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖n77_w1_F x w‖ ≤ Real.exp (2 * R ^ 2 + (16 * R + 1) ^ 2 / 8) * Real.exp (-x) := by
  rw [n77_w1_F, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : |w.re| ≤ R := (abs_re_le_norm w).trans hw
  have h2 : |(w ^ 2).re| ≤ R ^ 2 := (abs_re_le_norm _).trans (by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw 2)
  have hre : (-(2 * ((x : ℂ) ^ 2 + 8 * x * w + w ^ 2))).re =
      -(2 * (x ^ 2 + 8 * x * w.re + (w ^ 2).re)) := by
    simp only [neg_re, mul_re, add_re]; norm_num [sq]
  rw [hre]
  have := abs_le.1 h1
  have := abs_le.1 h2
  nlinarith [sq_nonneg (x - (16 * R + 1) / 4), mul_le_mul_of_nonneg_left (abs_le.1 h1).1 hx]

/-! ### Iterated derivatives in the second variable -/

/-- `g(w) = e^{−2w²}`. -/
def n77_w1_g (w : ℂ) : ℂ := cexp (-2 * w ^ 2)

lemma n77_w1_g_diff : Differentiable ℂ n77_w1_g := by unfold n77_w1_g; fun_prop

/-- Leibniz: `∂_w^ℓ F(x, w) = e^{−2x²}Σ_i C(ℓ, i)(−16x)^i e^{−16xw}·g^{(ℓ−i)}(w)`. -/
lemma n77_w1_dF (ℓ : ℕ) (x w : ℂ) :
    iteratedDeriv ℓ (fun v ↦ n77_w1_F x v) w = cexp (-2 * x ^ 2) *
      ∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℂ) * ((-16 * x) ^ i * cexp (-16 * x * w)) *
        iteratedDeriv (ℓ - i) n77_w1_g w := by
  have e : (fun v ↦ n77_w1_F x v) =
      fun v ↦ cexp (-2 * x ^ 2) * (cexp (-16 * x * v) * n77_w1_g v) := by
    funext v; unfold n77_w1_F n77_w1_g
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hA : ContDiff ℂ ⊤ fun v : ℂ ↦ cexp (-16 * x * v) := by fun_prop
  have hB : ContDiff ℂ ⊤ n77_w1_g := n77_w1_g_diff.contDiff
  rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hA.of_le le_top).contDiffAt
    (hB.of_le le_top).contDiffAt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_cexp_const_mul]

/-- The boundary functions `φ_k(y) = ∂_z^k F(0, y)`. -/
def n77_w1_phi (k : ℕ) (y : ℂ) : ℂ := iteratedDeriv k (fun z ↦ n77_w1_F z y) 0

/-- `γ_n = g^{(n)}(0)`. -/
def n77_w1_gam (n : ℕ) : ℂ := iteratedDeriv n n77_w1_g 0

lemma n77_w1_gam_odd (m : ℕ) : n77_w1_gam (2 * m + 1) = 0 :=
  iteratedDeriv_cexp_sq_odd (-2) m

lemma n77_w1_phi_eq (k : ℕ) (y : ℂ) : n77_w1_phi k y =
    cexp (-2 * y ^ 2) *
      ∑ i ∈ range (k + 1), (k.choose i : ℂ) * (-16 * y) ^ i * n77_w1_gam (k - i) := by
  have e : (fun z ↦ n77_w1_F z y) = fun z ↦ n77_w1_F y z := funext fun z ↦ n77_w1_F_symm z y
  rw [n77_w1_phi, e, n77_w1_dF]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [n77_w1_gam]

lemma n77_w1_phi_diff (k : ℕ) : Differentiable ℂ (n77_w1_phi k) := by
  have : n77_w1_phi k = fun y ↦ cexp (-2 * y ^ 2) *
      ∑ i ∈ range (k + 1), (k.choose i : ℂ) * (-16 * y) ^ i * n77_w1_gam (k - i) :=
    funext (n77_w1_phi_eq k)
  rw [this]; fun_prop

lemma n77_w1_phi_decay (k : ℕ) : ExpDecayDisc (n77_w1_phi k) (k ! * Real.exp 501) := by
  intro Y hY y hy
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (R := 1)
    (C := Real.exp 501 * Real.exp (-(0 : ℝ)) * Real.exp (-Y)) k one_pos
    (n77_w1_F_diff y).diffContOnCl
    (fun z hz ↦ n77_w1_F_bound le_rfl hY (z := z) (y := y)
      (by rw [mem_sphere_iff_norm, sub_zero] at hz
          rw [Complex.ofReal_zero, sub_zero, hz]; norm_num)
      (by linarith))
  simp only [Real.exp_zero, neg_zero, mul_one, one_pow, div_one] at this
  rw [n77_w1_phi]
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ### The corner coefficients -/

/-- `D(k, ℓ) = ∂_y^ℓ ∂_z^k F(0, 0)`. -/
def n77_w1_D (k ℓ : ℕ) : ℂ := iteratedDeriv ℓ (n77_w1_phi k) 0

lemma n77_w1_deriv_pow_g (i ℓ : ℕ) :
    iteratedDeriv ℓ (fun y ↦ y ^ i * n77_w1_g y) 0 =
      (ℓ.choose i : ℂ) * i ! * n77_w1_gam (ℓ - i) := by
  have hA : ContDiff ℂ ⊤ fun y : ℂ ↦ y ^ i := by fun_prop
  have hB : ContDiff ℂ ⊤ n77_w1_g := n77_w1_g_diff.contDiff
  rw [iteratedDeriv_fun_mul (hA.of_le le_top).contDiffAt (hB.of_le le_top).contDiffAt,
    Finset.sum_eq_single i]
  · rw [iteratedDeriv_fun_pow_zero, if_pos rfl]; simp [n77_w1_gam]
  · intro j _ hj; rw [iteratedDeriv_fun_pow_zero, if_neg hj]; simp
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- `D(k, ℓ) = Σ_i C(k, i)C(ℓ, i)i!(−16)^i γ_{k−i}γ_{ℓ−i}`. -/
lemma n77_w1_D_eq (k ℓ : ℕ) : n77_w1_D k ℓ = ∑ i ∈ range (k + 1),
    (k.choose i : ℂ) * (ℓ.choose i) * i ! * (-16) ^ i * n77_w1_gam (k - i) *
      n77_w1_gam (ℓ - i) := by
  have e : n77_w1_phi k = fun y ↦ ∑ i ∈ range (k + 1),
      ((k.choose i : ℂ) * (-16) ^ i * n77_w1_gam (k - i)) * (y ^ i * n77_w1_g y) := by
    funext y; rw [n77_w1_phi_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold n77_w1_g; rw [mul_pow]; ring
  rw [n77_w1_D, e, iteratedDeriv_fun_sum (fun i _ ↦ by
    have := n77_w1_g_diff.contDiff (n := (ℓ : WithTop ℕ∞)); fun_prop)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, n77_w1_deriv_pow_g]; ring

lemma n77_w1_D_eq_big (k ℓ : ℕ) : n77_w1_D k ℓ = ∑ i ∈ range (k + ℓ + 1),
    (k.choose i : ℂ) * (ℓ.choose i) * i ! * (-16) ^ i * n77_w1_gam (k - i) *
      n77_w1_gam (ℓ - i) := by
  rw [n77_w1_D_eq]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi ↦ ?_
  simp only [Finset.mem_range, not_lt] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma n77_w1_D_symm (k ℓ : ℕ) : n77_w1_D k ℓ = n77_w1_D ℓ k := by
  rw [n77_w1_D_eq_big, n77_w1_D_eq_big, add_comm k ℓ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

lemma n77_w1_D_odd {k ℓ : ℕ} (h : Odd (k + ℓ)) : n77_w1_D k ℓ = 0 := by
  rw [n77_w1_D_eq]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [Finset.mem_range] at hi
  rcases le_or_gt i ℓ with hiℓ | hiℓ
  · obtain ⟨p, hp⟩ := h
    rcases Nat.even_or_odd (k - i) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : ℓ - i = 2 * (p - m - i) + 1 := by omega
      rw [this, n77_w1_gam_odd]; simp
    · rw [hm, n77_w1_gam_odd]; simp
  · rw [Nat.choose_eq_zero_of_lt hiℓ]; simp

/-! ### The integral `I(y) = ∫₀^∞ F(X, y) dX` -/

/-- `I_ℓ(y) = ∫₀^∞ ∂_w^ℓ F(X, y) dX`. -/
def n77_w1_Il (ℓ : ℕ) (y : ℂ) : ℂ := ∫ X in Ioi (0 : ℝ), iteratedDeriv ℓ (fun w ↦ n77_w1_F X w) y

/-- `I(y) = ∫₀^∞ F(X, y) dX`. -/
def n77_w1_I (y : ℂ) : ℂ := ∫ X in Ioi (0 : ℝ), n77_w1_F X y

lemma n77_w1_dF_cont (ℓ : ℕ) (y : ℂ) :
    Continuous fun X : ℝ ↦ iteratedDeriv ℓ (fun w ↦ n77_w1_F X w) y := by
  have : (fun X : ℝ ↦ iteratedDeriv ℓ (fun w ↦ n77_w1_F X w) y) = fun X : ℝ ↦
      cexp (-2 * (X : ℂ) ^ 2) * ∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℂ) *
        ((-16 * (X : ℂ)) ^ i * cexp (-16 * X * y)) * iteratedDeriv (ℓ - i) n77_w1_g y :=
    funext fun X ↦ n77_w1_dF ℓ X y
  rw [this]; fun_prop

/-- `|∂_w^ℓ F(X, w)| ≤ ℓ!·C_R·e^{−X}` for `|w| ≤ R − 1`, `C_R = e^{2R² + (16R+1)²/8}`. -/
lemma n77_w1_dF_bound (ℓ : ℕ) {X : ℝ} (hX : 0 ≤ X) {w : ℂ} {R : ℝ} (hw : ‖w‖ + 1 ≤ R) :
    ‖iteratedDeriv ℓ (fun v ↦ n77_w1_F X v) w‖ ≤
      ℓ ! * Real.exp (2 * R ^ 2 + (16 * R + 1) ^ 2 / 8) * Real.exp (-X) := by
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1)
    (C := Real.exp (2 * R ^ 2 + (16 * R + 1) ^ 2 / 8) * Real.exp (-X)) ℓ one_pos
    (n77_w1_F_diff2 X).diffContOnCl (fun v hv ↦ n77_w1_F_bound_real hX (by
      rw [mem_sphere_iff_norm] at hv
      calc ‖v‖ = ‖(v - w) + w‖ := by ring_nf
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ R := by linarith))
  simpa [mul_assoc] using this

lemma n77_w1_Il_hasDerivAt (ℓ : ℕ) (y : ℂ) :
    HasDerivAt (n77_w1_Il ℓ) (n77_w1_Il (ℓ + 1) y) y := by
  set R := ‖y‖ + 2
  set CR := Real.exp (2 * R ^ 2 + (16 * R + 1) ^ 2 / 8)
  have hexp : Integrable (fun X : ℝ ↦ Real.exp (-X)) (volume.restrict (Ioi 0)) := by
    have := exp_neg_integrableOn_Ioi 0 (one_pos (α := ℝ))
    simp only [neg_mul, one_mul] at this
    exact this
  have hint : ∀ k, Integrable (fun X : ℝ ↦ (k ! * CR) * Real.exp (-X)) (volume.restrict (Ioi 0)) :=
    fun k ↦ hexp.const_mul _
  have hball : ∀ w ∈ Metric.ball y 1, ‖w‖ + 1 ≤ R := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := norm_le_norm_add_norm_sub' w y
    simp only [R]; rw [norm_sub_rev] at hw; linarith [norm_sub_rev w y]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w (X : ℝ) ↦ iteratedDeriv ℓ (fun v ↦ n77_w1_F X v) w)
    (F' := fun w (X : ℝ) ↦ iteratedDeriv (ℓ + 1) (fun v ↦ n77_w1_F X v) w)
    (bound := fun X ↦ ((ℓ + 1) ! * CR) * Real.exp (-X)) (x₀ := y)
    (Metric.ball_mem_nhds y one_pos)
    (Eventually.of_forall fun w ↦ (n77_w1_dF_cont ℓ w).aestronglyMeasurable)
    (by
      refine Integrable.mono' (hint ℓ) (n77_w1_dF_cont ℓ y).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun X hX ↦ ?_)
      have := n77_w1_dF_bound ℓ (le_of_lt hX) (w := y) (R := R) (by simp only [R]; linarith)
      simpa [mul_assoc] using this)
    (n77_w1_dF_cont (ℓ + 1) y).aestronglyMeasurable
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun X hX w hw ↦ ?_)
      have := n77_w1_dF_bound (ℓ + 1) (le_of_lt hX) (hball w hw)
      simpa [mul_assoc] using this)
    (hint (ℓ + 1))
    (Eventually.of_forall fun X w _ ↦ by
      have hc : ContDiff ℂ ⊤ fun v ↦ n77_w1_F X v := (n77_w1_F_diff2 X).contDiff
      have hd := (hc.differentiable_iteratedDeriv ℓ (by exact_mod_cast WithTop.coe_lt_top _)) w
      have := hd.hasDerivAt
      rwa [← iteratedDeriv_succ] at this)
  exact key.2

lemma n77_w1_iteratedDeriv_I (ℓ : ℕ) : iteratedDeriv ℓ n77_w1_I = n77_w1_Il ℓ := by
  induction ℓ with
  | zero => funext y; simp [n77_w1_I, n77_w1_Il]
  | succ ℓ ih =>
    rw [iteratedDeriv_succ, ih]
    funext y; exact (n77_w1_Il_hasDerivAt ℓ y).deriv

lemma n77_w1_I_diff : Differentiable ℂ n77_w1_I := fun y ↦ by
  have := (n77_w1_Il_hasDerivAt 0 y).differentiableAt
  have e : n77_w1_Il 0 = n77_w1_I := by funext y; simp [n77_w1_I, n77_w1_Il]
  rwa [e] at this

/-- `I⁽ᵏ⁾(0) = ∫₀^∞ φ_k(Y) dY`. -/
lemma n77_w1_I_deriv (k : ℕ) :
    iteratedDeriv k n77_w1_I 0 = ∫ Y in Ioi (0 : ℝ), n77_w1_phi k Y := by
  rw [n77_w1_iteratedDeriv_I, n77_w1_Il]
  refine setIntegral_congr_fun measurableSet_Ioi fun Y _ ↦ ?_
  simp only [n77_w1_phi]
  congr 1; funext w; exact n77_w1_F_symm _ _

lemma n77_w1_F_integrable (y : ℂ) : Integrable fun X : ℝ ↦ n77_w1_F X y := by
  have := integrable_cexp_quadratic' (b := -2) (by norm_num) (-16 * y) (-2 * y ^ 2)
  refine this.congr (Eventually.of_forall fun X ↦ ?_)
  simp only [n77_w1_F]; congr 1; ring

lemma n77_w1_I_decay : ExpDecayDisc n77_w1_I (Real.exp 501) := by
  intro Y hY y hy
  have hexp : Integrable (fun X : ℝ ↦ Real.exp (-X)) (volume.restrict (Ioi 0)) := by
    have := exp_neg_integrableOn_Ioi 0 (one_pos (α := ℝ))
    simp only [neg_mul, one_mul] at this
    exact this
  rw [n77_w1_I]
  calc ‖∫ X in Ioi (0 : ℝ), n77_w1_F X y‖ ≤
      ∫ X in Ioi (0 : ℝ), Real.exp 501 * Real.exp (-Y) * Real.exp (-X) := by
        refine norm_integral_le_of_norm_le (hexp.const_mul _) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun X hX ↦ ?_)
        have := n77_w1_F_bound (le_of_lt hX) hY (z := X) (y := y) (by simp) (by linarith)
        linarith [show Real.exp 501 * Real.exp (-X) * Real.exp (-Y) =
          Real.exp 501 * Real.exp (-Y) * Real.exp (-X) by ring]
    _ = Real.exp 501 * Real.exp (-Y) := by
        rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- The even-part Gaussian: `I(y) + I(−y) = (π/2)^{1/2}e^{30y²}`. -/
lemma n77_w1_I_even (y : ℂ) :
    n77_w1_I y + n77_w1_I (-y) = (π / 2 : ℂ) ^ (1 / 2 : ℂ) * cexp (30 * y ^ 2) := by
  have hint := n77_w1_F_integrable y
  have e1 : n77_w1_I (-y) = ∫ X in Iic (0 : ℝ), n77_w1_F X y := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun X : ℝ ↦ n77_w1_F X y)
    rw [neg_zero] at h
    rw [n77_w1_I, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun X _ ↦ ?_
    rw [← n77_w1_F_neg]; push_cast; ring_nf
  rw [e1, n77_w1_I, add_comm, intervalIntegral.integral_Iic_add_Ioi hint.integrableOn
    hint.integrableOn]
  have := integral_cexp_quadratic (b := -2) (by norm_num) (-16 * y) (-2 * y ^ 2)
  have e2 : (fun X : ℝ ↦ n77_w1_F X y) =
      fun X : ℝ ↦ cexp (-2 * (X : ℂ) ^ 2 + -16 * y * X + -2 * y ^ 2) := by
    funext X; simp only [n77_w1_F]; congr 1; ring
  rw [e2, this]
  congr 1
  · congr 1; ring
  · congr 1; field_simp; ring

/-- `I^{(2m)}(0) = ½(π/2)^{1/2}·30^m(2m)!/m!`. -/
lemma n77_w1_I_deriv_even (m : ℕ) :
    iteratedDeriv (2 * m) n77_w1_I 0 =
      (π / 2 : ℂ) ^ (1 / 2 : ℂ) / 2 * (30 ^ m * (2 * m)! / m !) := by
  have hc : ContDiff ℂ ⊤ n77_w1_I := n77_w1_I_diff.contDiff
  have hc' : ContDiff ℂ ⊤ fun y ↦ n77_w1_I (-y) := hc.comp contDiff_neg
  have h1 := iteratedDeriv_fun_add (n := 2 * m) (x := (0 : ℂ))
    (hc.of_le le_top).contDiffAt (hc'.of_le le_top).contDiffAt
  rw [iteratedDeriv_comp_neg, neg_zero, show (2 * m) = 2 * m from rfl] at h1
  have e : (fun y ↦ n77_w1_I y + n77_w1_I (-y)) =
      fun y ↦ (π / 2 : ℂ) ^ (1 / 2 : ℂ) * cexp (30 * y ^ 2) := funext n77_w1_I_even
  rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_sq_even] at h1
  simp only [pow_mul, neg_one_sq, one_pow, one_smul] at h1
  linear_combination -h1 / 2

end MockTheta.N77
