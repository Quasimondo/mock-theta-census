module

public import MockTheta.Z9Phi
public import QSeries.Analytic.JacobiTripleProduct
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic

/-!
# The inversion relation of `Φ_b` and the holomorphic integrand outside the cone of poles

Notation of v110 and `MockTheta.Z9Phi`. By Jacobi's triple product
(`QSeries.Analytic.hasSum_jacobi_triple`), `(Q; Q)∞N(y)N(−y) = θ(−iby; x)` and
`(Q̃; Q̃)∞D(y)D(−y) = θ(−iy/b; −1/x)`, `θ = jacobiTheta₂`; the transformation of `θ` under
`x ↦ −1/x` (Mathlib's `jacobiTheta₂_functional_equation`) gives the inversion relation
`(Q; Q)∞N(y)N(−y) = (−ix)^{−1/2}e^{πiy²}(Q̃; Q̃)∞D(y)D(−y)` (`z9_inversion`), i.e.
`Φ_b(y)Φ_b(−y) = Φ_b(0)²e^{πiy²}`.

`F = N·g/D` (`z9_F`) is, as a Lean function, `0` at the common zeros of `N` and `D` (the
removable singularities `c_b + i(mb + n/b)`, `m < 0 ≤ n`). `z9_G` is the holomorphic
integrand: `K₀e^{πiy²}D(−y)g(y)/N(−y)` for `μ(y) < ½` and `F` otherwise. It is holomorphic off
the closed quadrant `μ, ν ≥ ½` of the poles, agrees with `F` off the lattice, and satisfies the
bounds of Lemma P90 (ii) in the regions (a) and (c) of v110, enlarged to the half-planes
`μ ≤ ½ − δ` and `ν ≤ ½ − δ`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic QSeries.Identities

noncomputable section

namespace MockTheta.Z9

open MockTheta.V118C MockTheta.Z7
open scoped Real

variable {x : ℂ}

/-! ### Coordinates -/

/-- The coordinate `μ(y)`: `y = i(μb + ν/b)`. -/
def z9_cM (x y : ℂ) : ℝ := -(z9_b x * y).re / x.im

/-- The coordinate `ν(y)`: `y = i(μb + ν/b)`. -/
def z9_cN (x y : ℂ) : ℝ := (y / z9_b x).re * normSq x / x.im

lemma z9_b_mul_pt (hx : 0 < x.im) (M N : ℝ) : z9_b x * z9_pt x M N = I * (M * x + N) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [z9_pt]; generalize z9_b x = c at hb h2 ⊢; subst h2; field_simp

lemma z9_pt_div_b (hx : 0 < x.im) (M N : ℝ) : z9_pt x M N / z9_b x = I * (M + N / x) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [z9_pt]; generalize z9_b x = c at hb h2 ⊢; subst h2; field_simp

lemma z9_cM_pt (hx : 0 < x.im) (M N : ℝ) : z9_cM x (z9_pt x M N) = M := by
  rw [z9_cM, z9_b_mul_pt hx]; simp [mul_re]; field_simp [hx.ne']

lemma z9_cN_pt (hx : 0 < x.im) (M N : ℝ) : z9_cN x (z9_pt x M N) = N := by
  have hn := normSq_pos.2 (z9_ne_zero hx)
  rw [z9_cN, z9_pt_div_b hx]
  simp only [mul_re, I_re, I_im, add_im, ofReal_im, zero_mul, one_mul, zero_sub, add_re,
    ofReal_re, div_re, div_im]
  field_simp; ring

lemma z9_pt_add (M N M' N' : ℝ) :
    z9_pt x (M + M') (N + N') = z9_pt x M N + z9_pt x M' N' := by
  simp only [z9_pt]; push_cast; ring

lemma z9_pt_smul (r M N : ℝ) : z9_pt x (r * M) (r * N) = r * z9_pt x M N := by
  simp only [z9_pt]; push_cast; ring

lemma z9_pt_coord (hx : 0 < x.im) (y : ℂ) : z9_pt x (z9_cM x y) (z9_cN x y) = y := by
  have hb := z9_b_ne_zero hx
  have hn := normSq_pos.2 (z9_ne_zero hx)
  refine mul_left_cancel₀ hb ?_
  rw [z9_b_mul_pt hx, z9_cM, z9_cN]
  set w := z9_b x * y with hw
  have hy : y / z9_b x = w / x := by
    have h2 := z9_b_sq hx
    rw [hw]; generalize z9_b x = c at hb h2 ⊢; subst h2; field_simp
  have hre : (w / x).re = (w.re * x.re + w.im * x.im) / normSq x := by rw [div_re]; ring
  rw [hy, hre]
  apply Complex.ext
  · simp only [mul_re, I_re, I_im, add_im, mul_im, ofReal_re, ofReal_im]
    field_simp; ring
  · simp only [mul_im, I_re, I_im, add_re, mul_re, ofReal_re, ofReal_im]
    field_simp; ring

lemma z9_neg_pt (M N : ℝ) : -z9_pt x M N = z9_pt x (-M) (-N) := by
  simp only [z9_pt]; push_cast; ring

/-! ### The inversion relation -/

lemma z9_im_neg_inv (hx : 0 < x.im) : 0 < (-1 / x).im := by
  rw [neg_div, neg_im, one_div, z9_im_inv, neg_neg]
  exact div_pos hx (normSq_pos.2 (z9_ne_zero hx))

/-- `(Q; Q)∞N(y)N(−y) = θ(−iby; x)`. -/
lemma z9_N_theta (hx : 0 < x.im) (y : ℂ) :
    qPochhammerInf (z9_Q x) (z9_Q x) * z9_N x y * z9_N x (-y) =
      jacobiTheta₂ (-I * z9_b x * y) x := by
  have hQ := z9_norm_Q_lt_one hx
  have ha : z9_aN x y ≠ 0 := by unfold z9_aN; simp [exp_ne_zero]
  have h := hasSum_jacobi_triple (z9_Q_ne_zero x) hQ ha
  have e1 : z9_Q x / z9_aN x y = z9_aN x (-y) := by
    rw [div_eq_iff ha, z9_aN, z9_aN, z9_Q]
    rw [show -cexp (π * I * x) * cexp (2 * π * z9_b x * -y) *
      (-cexp (π * I * x) * cexp (2 * π * z9_b x * y)) =
      cexp (π * I * x + π * I * x + (2 * π * z9_b x * -y + 2 * π * z9_b x * y)) by
        simp only [Complex.exp_add]; ring]
    congr 1; ring
  rw [e1] at h
  rw [z9_N, z9_N]
  refine h.unique ?_
  convert hasSum_jacobiTheta₂_term (-I * z9_b x * y) hx using 1
  ext n
  rw [jacobiTheta₂_term, z9_Q, z9_aN,
    show -cexp (π * I * x) * cexp (2 * π * z9_b x * y) =
      cexp (π * I + π * I * x + 2 * π * z9_b x * y) by
        rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring,
    show ((-1 : ℂ)) ^ n = cexp (π * I) ^ n by rw [Complex.exp_pi_mul_I],
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  have h2 : ((zChoose2 n : ℤ) : ℂ) * 2 = n * (n - 1) := by exact_mod_cast zChoose2_mul_two n
  linear_combination (π * I * x) * h2 + (2 * n * π * z9_b x * y) * I_sq

/-- `(Q̃; Q̃)∞D(y)D(−y) = θ(−iy/b; −1/x)`. -/
lemma z9_D_theta (hx : 0 < x.im) (y : ℂ) :
    qPochhammerInf (z9_Qt x) (z9_Qt x) * z9_D x y * z9_D x (-y) =
      jacobiTheta₂ (-I * y / z9_b x) (-1 / x) := by
  have hQ := z9_norm_Qt_lt_one hx
  have ha : z9_aD x y ≠ 0 := by unfold z9_aD; simp [exp_ne_zero]
  have h := hasSum_jacobi_triple (z9_Qt_ne_zero x) hQ ha
  have e1 : z9_Qt x / z9_aD x y = z9_aD x (-y) := by
    rw [div_eq_iff ha, z9_aD, z9_aD, z9_Qt]
    rw [show -cexp (-(π * I / x)) * cexp (2 * π * -y / z9_b x) *
      (-cexp (-(π * I / x)) * cexp (2 * π * y / z9_b x)) =
      cexp (-(π * I / x) + -(π * I / x) + (2 * π * -y / z9_b x + 2 * π * y / z9_b x)) by
        simp only [Complex.exp_add]; ring]
    congr 1; ring
  rw [e1] at h
  rw [z9_D, z9_D]
  refine h.unique ?_
  convert hasSum_jacobiTheta₂_term (-I * y / z9_b x) (z9_im_neg_inv hx) using 1
  ext n
  rw [jacobiTheta₂_term, z9_Qt, z9_aD,
    show -cexp (-(π * I / x)) * cexp (2 * π * y / z9_b x) =
      cexp (π * I + -(π * I / x) + 2 * π * y / z9_b x) by
        rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring,
    show ((-1 : ℂ)) ^ n = cexp (π * I) ^ n by rw [Complex.exp_pi_mul_I],
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  have h2 : ((zChoose2 n : ℤ) : ℂ) * 2 = n * (n - 1) := by exact_mod_cast zChoose2_mul_two n
  have hx0 := z9_ne_zero hx
  field_simp
  linear_combination (-I) * h2 + (2 * n * x * y / z9_b x) * I_sq

/-- The constant `K₀ = (−ix)^{−1/2}(Q̃; Q̃)∞/(Q; Q)∞` of the inversion relation. -/
def z9_K0 (x : ℂ) : ℂ :=
  1 / (-I * x) ^ (1 / 2 : ℂ) * qPochhammerInf (z9_Qt x) (z9_Qt x) /
    qPochhammerInf (z9_Q x) (z9_Q x)

lemma z9_Q_inf_ne_zero (hx : 0 < x.im) : qPochhammerInf (z9_Q x) (z9_Q x) ≠ 0 :=
  qPochhammerInf_ne_zero _ (z9_norm_Q_lt_one hx) fun i h ↦ by
    have h1 := congrArg norm h
    rw [norm_mul, norm_pow, norm_one, ← pow_succ'] at h1
    exact absurd h1 (pow_lt_one₀ (norm_nonneg _) (z9_norm_Q_lt_one hx) (Nat.succ_ne_zero i)).ne

/-- **The inversion relation** of `Φ_b`, in the form without division:
`N(y)N(−y) = K₀e^{πiy²}D(y)D(−y)`. -/
theorem z9_inversion (hx : 0 < x.im) (y : ℂ) :
    z9_N x y * z9_N x (-y) = z9_K0 x * cexp (π * I * y ^ 2) * (z9_D x y * z9_D x (-y)) := by
  have hQ := z9_Q_inf_ne_zero hx
  have h1 := z9_N_theta hx y
  have h2 := z9_D_theta hx y
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hfe := jacobiTheta₂_functional_equation (-I * z9_b x * y) x
  have e1 : -π * I * (-I * z9_b x * y) ^ 2 / x = π * I * y ^ 2 := by
    generalize z9_b x = c at hb hb2 ⊢; subst hb2; field_simp; ring_nf; rw [I_sq]; ring
  have e2 : -I * z9_b x * y / x = -I * y / z9_b x := by
    generalize z9_b x = c at hb hb2 ⊢; subst hb2; field_simp
  rw [e1, e2, ← h1, ← h2] at hfe
  rw [z9_K0]
  set s := (-I * x) ^ (1 / 2 : ℂ)
  set e := cexp (π * I * y ^ 2)
  apply mul_left_cancel₀ hQ
  calc qPochhammerInf (z9_Q x) (z9_Q x) * (z9_N x y * z9_N x (-y))
      = qPochhammerInf (z9_Q x) (z9_Q x) * z9_N x y * z9_N x (-y) := by ring
    _ = _ := hfe
    _ = _ := by field_simp

/-! ### Lower bounds for `N(−y)` and `D(y)` off the quadrant of the poles -/

lemma z9_ne_one_of_lower {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (h : δ ≤ ‖1 - w‖) : w ≠ 1 := fun e ↦ by
  rw [e, sub_self, norm_zero] at h; linarith

lemma z9_lower_of_norm {w : ℂ} {t : ℝ} (h : ‖w‖ ≤ Real.exp (-t)) :
    1 - Real.exp (-t) ≤ ‖1 - w‖ := by
  have := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one] at this; linarith

/-- For `μ ≤ ½ − δ` the factors of `N(−y)` are at least `1 − e^{−2πδ Im x}`. -/
lemma z9_N_neg_lower (hx : 0 < x.im) {M N δ : ℝ} (hM : M ≤ 1 / 2 - δ) (n : ℕ) :
    1 - Real.exp (-(2 * π * δ * x.im)) ≤
      ‖1 - z9_aN x (-z9_pt x M N) * z9_Q x ^ n‖ := by
  refine z9_lower_of_norm ?_
  rw [z9_neg_pt, norm_mul, norm_pow, z9_norm_aN hx, z9_norm_Q, ← Real.exp_nat_mul,
    ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hx.le) (by linarith : 0 ≤ 1 - 2 * M - 2 * δ),
    mul_nonneg this (mul_pos Real.pi_pos hx).le]

/-- For `ν ≤ ½ − δ` the factors of `D(y)` are at least `1 − e^{−λδ}`. -/
lemma z9_D_lower (hx : 0 < x.im) {M N δ : ℝ} (hN : N ≤ 1 / 2 - δ) (n : ℕ) :
    1 - Real.exp (-(z9_lam x * δ)) ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ n‖ := by
  refine z9_lower_of_norm ?_
  rw [z9_norm_aD_mul_pow hx]
  refine Real.exp_le_exp.2 ?_
  have := z9_lam_pos hx
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma z9_N_neg_ne_zero (hx : 0 < x.im) {y : ℂ} (hy : z9_cM x y < 1 / 2) : z9_N x (-y) ≠ 0 := by
  have hδ : 0 < 1 / 2 - z9_cM x y := by linarith
  have h1 : 0 < 1 - Real.exp (-(2 * π * (1 / 2 - z9_cM x y) * x.im)) := by
    have : 0 < 2 * π * (1 / 2 - z9_cM x y) * x.im := by have := Real.pi_pos; positivity
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 this); linarith
  refine qPochhammerInf_ne_zero _ (z9_norm_Q_lt_one hx) fun i ↦ z9_ne_one_of_lower h1 ?_
  have := z9_N_neg_lower hx (M := z9_cM x y) (N := z9_cN x y) (δ := 1 / 2 - z9_cM x y)
    (by linarith) i
  rwa [z9_pt_coord hx] at this

lemma z9_D_ne_zero (hx : 0 < x.im) {y : ℂ} (hy : z9_cN x y < 1 / 2) : z9_D x y ≠ 0 := by
  have h1 : 0 < 1 - Real.exp (-(z9_lam x * (1 / 2 - z9_cN x y))) := by
    have : 0 < z9_lam x * (1 / 2 - z9_cN x y) := mul_pos (z9_lam_pos hx) (by linarith)
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 this); linarith
  refine qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) fun i ↦ z9_ne_one_of_lower h1 ?_
  have := z9_D_lower hx (M := z9_cM x y) (N := z9_cN x y) (δ := 1 / 2 - z9_cN x y)
    (by linarith) i
  rwa [z9_pt_coord hx] at this

/-! ### The holomorphic integrand `G` -/

/-- `K₀e^{πiy²}D(−y)g(y)/N(−y)`, the integrand by the inversion relation. -/
def z9_Ghat (x u y : ℂ) : ℂ :=
  z9_K0 x * cexp (π * I * y ^ 2) * z9_D x (-y) / z9_N x (-y) * z9_gauss u y

/-- The holomorphic integrand: `z9_Ghat` for `μ(y) < ½`, `F` otherwise. -/
def z9_G (x u y : ℂ) : ℂ := if z9_cM x y < 1 / 2 then z9_Ghat x u y else z9_F x u y

lemma z9_Ghat_eq_F (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hN : z9_N x (-y) ≠ 0)
    (hD : z9_D x y ≠ 0) : z9_Ghat x u y = z9_F x u y := by
  have h := z9_inversion hx y
  rw [z9_Ghat, z9_F, z9_Phi]
  congr 1
  rw [div_eq_div_iff hN hD]
  have hD' : z9_D x (-y) * z9_D x y = z9_D x y * z9_D x (-y) := mul_comm _ _
  linear_combination -h

lemma z9_G_eq_F (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hD : z9_D x y ≠ 0) :
    z9_G x u y = z9_F x u y := by
  rw [z9_G]; split_ifs with h
  · exact z9_Ghat_eq_F hx u (z9_N_neg_ne_zero hx h) hD
  · rfl

lemma z9_G_eq_F_of_cN (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hy : z9_cN x y < 1 / 2) :
    z9_G x u y = z9_F x u y := z9_G_eq_F hx u (z9_D_ne_zero hx hy)

lemma z9_continuous_cM (x : ℂ) : Continuous (z9_cM x) := by
  unfold z9_cM; fun_prop

lemma z9_continuous_cN (x : ℂ) : Continuous (z9_cN x) := by
  unfold z9_cN; fun_prop

/-- `G` is holomorphic off the closed quadrant `μ, ν ≥ ½`. -/
lemma z9_differentiableAt_G (hx : 0 < x.im) (u : ℂ) {y : ℂ}
    (hy : z9_cM x y < 1 / 2 ∨ z9_cN x y < 1 / 2) : DifferentiableAt ℂ (z9_G x u) y := by
  rcases hy with hy | hy
  · have hev : z9_Ghat x u =ᶠ[𝓝 y] z9_G x u := by
      filter_upwards [(z9_continuous_cM x).continuousAt.eventually (gt_mem_nhds hy)] with z hz
      simp only [z9_G]; exact (ite_eq_left hz).symm
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have hN := z9_N_neg_ne_zero hx hy
    unfold z9_Ghat
    have h1 : DifferentiableAt ℂ (fun z ↦ z9_N x (-z)) y :=
      ((z9_differentiable_N hx) (-y)).comp y differentiableAt_id.neg
    have h2 : DifferentiableAt ℂ (fun z ↦ z9_D x (-z)) y :=
      ((z9_differentiable_D hx) (-y)).comp y differentiableAt_id.neg
    exact ((((differentiableAt_const _).mul (by fun_prop)).mul h2).div h1 hN).mul
      ((z9_differentiable_gauss u) y)
  · have hev : z9_F x u =ᶠ[𝓝 y] z9_G x u := by
      filter_upwards [(z9_continuous_cN x).continuousAt.eventually (gt_mem_nhds hy)] with z hz
      exact (z9_G_eq_F_of_cN hx u hz).symm
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    unfold z9_F z9_Phi
    exact (((z9_differentiable_N hx) y).div ((z9_differentiable_D hx) y)
      (z9_D_ne_zero hx hy)).mul ((z9_differentiable_gauss u) y)

/-- `G = F` off the lattice `c_b + Λ` (off the zeros of `D`). -/
lemma z9_G_eq_F_off (hx : 0 < x.im) (u : ℂ) :
    {y | z9_G x u y ≠ z9_F x u y}.Countable := by
  refine Set.Countable.mono (s₂ := Set.range fun p : ℕ × ℤ ↦ z9_pt x (p.2 - 1 / 2) (p.1 + 1 / 2))
    (fun y hy ↦ ?_) (Set.countable_range _)
  have hD : z9_D x y = 0 := by
    by_contra h; exact hy (z9_G_eq_F hx u h)
  rw [← z9_pt_coord hx y] at hD
  obtain ⟨n, k, hn, hk⟩ := z9_D_eq_zero hx hD
  refine ⟨(n, k), ?_⟩
  simp only
  rw [← hn, ← hk, z9_pt_coord hx]

/-! ### Bounds in the regions (a) and (c) -/

lemma z9_re_quad (hx : 0 < x.im) (M N : ℝ) :
    (-(π * I * z9_pt x M N ^ 2 / 2)).re = -(π / 2 * x.im * M ^ 2) + z9_lam x / 4 * N ^ 2 := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have e1 : -(π * I * z9_pt x M N ^ 2 / 2) =
      π / 2 * I * (M ^ 2 : ℝ) * x + (π * M * N : ℝ) * I +
        (1 / 4 : ℝ) * (2 * π * I * ((N ^ 2 : ℝ) : ℂ) / x) := by
    rw [z9_pt]; generalize z9_b x = c at hb h2 ⊢; subst h2; push_cast; field_simp; ring_nf
    rw [I_sq]; ring
  rw [e1]
  have r1 : (π / 2 * I * (M ^ 2 : ℝ) * x).re = -(π / 2 * x.im * M ^ 2) := by
    rw [show (π / 2 * I * (M ^ 2 : ℝ) * x : ℂ) = ((π / 2 * M ^ 2 : ℝ) : ℂ) * (I * x) by
      push_cast; ring, re_ofReal_mul]
    simp; ring
  have r2 : ((π * M * N : ℝ) * I : ℂ).re = 0 := by simp
  have r3 : ((1 / 4 : ℝ) * (2 * π * I * ((N ^ 2 : ℝ) : ℂ) / x)).re = z9_lam x / 4 * N ^ 2 := by
    rw [re_ofReal_mul, z9_re_div]; ring
  rw [add_re, add_re, r1, r2, r3, add_zero]

/-- `c₀ = 2π|u|(|b| + 1/|b|)`. -/
def z9_c0 (x u : ℂ) : ℝ := 2 * π * ‖u‖ * (‖z9_b x‖ + 1 / ‖z9_b x‖)

lemma z9_re_lin (hx : 0 < x.im) (u : ℂ) (M N : ℝ) :
    (2 * π * I * u * z9_pt x M N).re ≤ z9_c0 x u * (|M| + |N|) := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  refine (re_le_norm _).trans ?_
  rw [z9_pt, show 2 * π * I * u * (I * (M * z9_b x + N / z9_b x)) =
    (2 * π * u) * (I * I) * (M * z9_b x + N / z9_b x) by ring, I_mul_I, norm_mul, norm_mul,
    norm_neg, norm_one, mul_one, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, z9_c0]
  have h1 : ‖(M : ℂ) * z9_b x + N / z9_b x‖ ≤ |M| * ‖z9_b x‖ + |N| / ‖z9_b x‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have h2 : |M| * ‖z9_b x‖ + |N| / ‖z9_b x‖ ≤ (‖z9_b x‖ + 1 / ‖z9_b x‖) * (|M| + |N|) := by
    have h3 : 0 ≤ |M| / ‖z9_b x‖ + |N| * ‖z9_b x‖ := by positivity
    have e : (‖z9_b x‖ + 1 / ‖z9_b x‖) * (|M| + |N|) =
        |M| * ‖z9_b x‖ + |N| / ‖z9_b x‖ + (|M| / ‖z9_b x‖ + |N| * ‖z9_b x‖) := by
      field_simp; ring
    linarith
  have h4 : 0 ≤ 2 * π * ‖u‖ := by have := Real.pi_pos; positivity
  calc 2 * π * ‖u‖ * ‖(M : ℂ) * z9_b x + N / z9_b x‖
      ≤ 2 * π * ‖u‖ * ((‖z9_b x‖ + 1 / ‖z9_b x‖) * (|M| + |N|)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) h4
    _ = _ := by ring

/-- **Lemma P90 (ii)** in region (c), enlarged to `μ ≥ 0`, `ν ≤ ½ − δ`:
`|G(y)| ≤ C·exp(−(π/2)Im x·μ² + (λ/4)ν² + c₀(|μ| + |ν|))`. -/
lemma z9_norm_G_le_c (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ M N : ℝ, 0 ≤ M → N ≤ 1 / 2 - δ → ‖z9_G x u (z9_pt x M N)‖ ≤
      C * Real.exp (-(π / 2 * x.im * M ^ 2) + z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) := by
  have hlam := z9_lam_pos hx
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set d := 1 - Real.exp (-(z9_lam x * δ)) with hd
  have hd0 : 0 < d := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hlam hδ)); linarith
  have hd1 : d ≤ 1 := by have := Real.exp_pos (-(z9_lam x * δ)); linarith
  set A := Real.sqrt ‖z9_Qt x‖ * qPochhammerInf ‖z9_Qt x‖ ‖z9_Qt x‖ ^ 2 with hA
  have hApos : 0 < A := by
    have := qPochhammerInf_norm_pos hQt
    have : 0 < Real.sqrt ‖z9_Qt x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Qt_ne_zero x))
    positivity
  refine ⟨Real.exp (1 / (1 - ‖z9_Q x‖)) / (d ^ 2 * A), by positivity, fun M N hM hN ↦ ?_⟩
  have hN' : z9_cN x (z9_pt x M N) < 1 / 2 := by rw [z9_cN_pt hx]; linarith
  rw [z9_G_eq_F_of_cN hx u hN', z9_F, z9_Phi, norm_mul, norm_div]
  have hNb : ‖z9_N x (z9_pt x M N)‖ ≤ Real.exp (1 / (1 - ‖z9_Q x‖)) := by
    refine (norm_qPochhammerInf_le _ hQ).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [z9_norm_aN hx]; refine Real.exp_le_one_iff.2 ?_
    have := mul_pos (mul_pos Real.pi_pos (show (0 : ℝ) < 2 * M + 1 by linarith)) hx
    linarith
  have hD : d ^ 2 * A ≤ ‖z9_D x (z9_pt x M N)‖ := by
    have h := z9_norm_D_ge hx hd0 hd1 (fun n ↦ z9_D_lower hx (M := M) hN n)
    refine le_trans ?_ h
    rw [hA, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hg : ‖z9_gauss u (z9_pt x M N)‖ ≤ Real.exp (-(π / 2 * x.im * M ^ 2) +
      z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) := by
    rw [z9_gauss, norm_exp, add_re, z9_re_quad hx]
    exact Real.exp_le_exp.2 (by linarith [z9_re_lin hx u M N])
  have hDpos : 0 < ‖z9_D x (z9_pt x M N)‖ := lt_of_lt_of_le (by positivity) hD
  rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
  calc ‖z9_N x (z9_pt x M N)‖ * ‖z9_gauss u (z9_pt x M N)‖
      ≤ Real.exp (1 / (1 - ‖z9_Q x‖)) * Real.exp (-(π / 2 * x.im * M ^ 2) +
          z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) :=
        mul_le_mul hNb hg (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (1 / (1 - ‖z9_Q x‖)) / (d ^ 2 * A) * Real.exp (-(π / 2 * x.im * M ^ 2) +
          z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) * (d ^ 2 * A) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- **Lemma P90 (ii)** in region (a), enlarged to `μ ≤ ½ − δ`, `ν ≥ 0`, by the inversion
relation: `|G(y)| ≤ C·exp((π/2)Im x·μ² − (λ/4)ν² + c₀(|μ| + |ν|))`. -/
lemma z9_norm_G_le_a (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ M N : ℝ, M ≤ 1 / 2 - δ → 0 ≤ N → ‖z9_G x u (z9_pt x M N)‖ ≤
      C * Real.exp (π / 2 * x.im * M ^ 2 - z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) := by
  have hlam := z9_lam_pos hx
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set d := 1 - Real.exp (-(2 * π * δ * x.im)) with hd
  have hd0 : 0 < d := by
    have : 0 < 2 * π * δ * x.im := by have := Real.pi_pos; positivity
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 this); linarith
  have hd1 : d ≤ 1 := by have := Real.exp_pos (-(2 * π * δ * x.im)); linarith
  set A := Real.sqrt ‖z9_Q x‖ * qPochhammerInf ‖z9_Q x‖ ‖z9_Q x‖ ^ 2 with hA
  have hApos : 0 < A := by
    have := qPochhammerInf_norm_pos hQ
    have : 0 < Real.sqrt ‖z9_Q x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Q_ne_zero x))
    positivity
  have hK := norm_nonneg (z9_K0 x)
  refine ⟨(‖z9_K0 x‖ + 1) * Real.exp (1 / (1 - ‖z9_Qt x‖)) / (d ^ 2 * A), by positivity,
    fun M N hM hN ↦ ?_⟩
  have hM' : z9_cM x (z9_pt x M N) < 1 / 2 := by rw [z9_cM_pt hx]; linarith
  set y := z9_pt x M N
  rw [z9_G, ite_eq_left hM', z9_Ghat, norm_mul, norm_div, norm_mul, norm_mul]
  have hDb : ‖z9_D x (-y)‖ ≤ Real.exp (1 / (1 - ‖z9_Qt x‖)) := by
    refine (norm_qPochhammerInf_le _ hQt).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [z9_neg_pt, z9_norm_aD hx]; refine Real.exp_le_one_iff.2 ?_
    nlinarith
  have hNl : d ^ 2 * A ≤ ‖z9_N x (-y)‖ := by
    have h := norm_qPochhammerInf_ge (z9_Q_ne_zero x) hQ hd0 hd1
      (fun n ↦ z9_N_neg_lower hx (N := N) hM n)
    refine le_trans ?_ h
    rw [hA, ← mul_assoc]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    have := Real.log_pos (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (z9_Q_ne_zero x), hQ⟩)
    positivity
  have hNpos : 0 < ‖z9_N x (-y)‖ := lt_of_lt_of_le (by positivity) hNl
  have hg : ‖cexp (π * I * y ^ 2)‖ * ‖z9_gauss u y‖ ≤ Real.exp (π / 2 * x.im * M ^ 2 -
      z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) := by
    rw [z9_gauss, norm_exp, norm_exp, ← Real.exp_add, add_re]
    have e : (π * I * y ^ 2).re = -2 * (-(π * I * y ^ 2 / 2)).re := by
      simp only [neg_re, div_ofNat_re]; ring
    rw [e, z9_re_quad hx]
    exact Real.exp_le_exp.2 (by linarith [z9_re_lin hx u M N])
  rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
  calc ‖z9_K0 x‖ * ‖cexp (π * I * y ^ 2)‖ * ‖z9_D x (-y)‖ * ‖z9_gauss u y‖
      = ‖z9_K0 x‖ * ‖z9_D x (-y)‖ * (‖cexp (π * I * y ^ 2)‖ * ‖z9_gauss u y‖) := by ring
    _ ≤ (‖z9_K0 x‖ + 1) * Real.exp (1 / (1 - ‖z9_Qt x‖)) * Real.exp (π / 2 * x.im * M ^ 2 -
          z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) :=
        mul_le_mul (mul_le_mul (by linarith) hDb (norm_nonneg _) (by positivity)) hg
          (by positivity) (by positivity)
    _ = (‖z9_K0 x‖ + 1) * Real.exp (1 / (1 - ‖z9_Qt x‖)) / (d ^ 2 * A) *
          Real.exp (π / 2 * x.im * M ^ 2 - z9_lam x / 4 * N ^ 2 + z9_c0 x u * (|M| + |N|)) *
          (d ^ 2 * A) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hNl (by positivity)

end MockTheta.Z9
