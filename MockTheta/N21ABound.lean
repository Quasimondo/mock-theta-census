module

public import MockTheta.N21Defs
import Mathlib.Tactic

/-!
# v12 Theorem A: the holomorphic integrand, its bounds, and moving rays

Notation of `MockTheta.N21Defs` and `MockTheta.Z9Phi`: `y = i(Mb + N/b)` (`z9_pt x M N`),
`g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y) = e^{…}·D(y)/N(y)` (`n21_g`). As a Lean function `n21_g` is `0`
at the zeros of `N`, also at those that are zeros of `D` (removable singularities of the true
`g_u`). `n21_a_G` is the holomorphic integrand: `ĝ_u(y) = e^{−2πiy² + 2πuy}·N(−y)/(K₀·D(−y))`
(`n21_a_gh`, by the inversion relation `z9_inversion`) for `ν(y) > −½`, and `n21_g` otherwise.
It is holomorphic where `μ(y) > −½` or `ν(y) > −½`, agrees with `n21_g` off the zeros of `N`
(a countable set), and satisfies

* region I (`M ≥ −¼`, `N ≤ N₊`): `|G| ≤ C·exp((λ/2)(N² − |x|²M²) + c₀(|M| + |N|))`,
* region II (`M ≤ ¼`, `N ≥ −½ + η`): `|G| ≤ C·exp(λ(N² − |x|²M²) + c₀(|M| + |N|))`,

so that it decays like a Gaussian along every direction `(m, n)` with `n² < |x|²m²`.

The second half of the file moves rays `y₀ + ℝ₊v` of such functions: `n21_a_ray_rotate`
(rotation about the apex onto the direction `±ib`), `n21_a_ray_translate` (translation of the
apex along `±i/b`), `n21_a_line_of_rays` (a line integral as the difference of two ray
integrals).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular

variable {x : ℂ}

/-! ### The holomorphic integrand -/

/-- `ĝ_u(y) = e^{−2πiy² + 2πuy}·N(−y)/(K₀·D(−y))`: `g_u` by the inversion relation. -/
def n21_a_gh (x u y : ℂ) : ℂ :=
  cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) * z9_N x (-y) / (z9_K0 x * z9_D x (-y))

/-- The holomorphic integrand: `ĝ_u` for `ν(y) > −½`, `g_u` otherwise. -/
def n21_a_G (x u y : ℂ) : ℂ := if -(1 / 2) < z9_cN x y then n21_a_gh x u y else n21_g x u y

lemma n21_a_g_def (x u y : ℂ) :
    n21_g x u y = cexp (-(π * I * y ^ 2) + 2 * π * u * y) * z9_D x y / z9_N x y := by
  rw [n21_g, z9_Phi, div_div_eq_mul_div]

lemma n21_a_cM_neg (x y : ℂ) : z9_cM x (-y) = -z9_cM x y := by
  simp only [z9_cM, mul_neg, neg_re, neg_neg]; ring

lemma n21_a_cN_neg (x y : ℂ) : z9_cN x (-y) = -z9_cN x y := by
  simp only [z9_cN, neg_div, neg_re]; ring

lemma n21_a_K0_ne_zero (hx : 0 < x.im) : z9_K0 x ≠ 0 := by
  intro h
  have h0 := z9_inversion hx 0
  have hN : z9_N x (-0) ≠ 0 := z9_N_neg_ne_zero hx (y := 0) (by simp [z9_cM])
  rw [h, neg_zero] at h0
  rw [neg_zero] at hN
  simp only [zero_mul] at h0
  exact hN (mul_self_eq_zero.1 h0)

/-- `N(y) ≠ 0` for `μ(y) > −½`. -/
lemma n21_a_N_ne_zero (hx : 0 < x.im) {y : ℂ} (hy : -(1 / 2) < z9_cM x y) : z9_N x y ≠ 0 := by
  have := z9_N_neg_ne_zero hx (y := -y) (by rw [n21_a_cM_neg]; linarith)
  rwa [neg_neg] at this

/-- `D(−y) ≠ 0` for `ν(y) > −½`. -/
lemma n21_a_D_neg_ne_zero (hx : 0 < x.im) {y : ℂ} (hy : -(1 / 2) < z9_cN x y) :
    z9_D x (-y) ≠ 0 :=
  z9_D_ne_zero hx (by rw [n21_a_cN_neg]; linarith)

/-- The zeros of `N`: `N(i(Mb + N/b)) = 0` implies `M = −(k + ½)`, `N = n − ½`. -/
lemma n21_a_N_eq_zero (hx : 0 < x.im) {M N : ℝ} (h : z9_N x (z9_pt x M N) = 0) :
    ∃ k : ℕ, ∃ n : ℤ, M = -(k + 1 / 2) ∧ N = n - 1 / 2 := by
  rw [z9_N, qPochhammerInf_eq_zero_iff _ (z9_norm_Q_lt_one hx)] at h
  obtain ⟨k, hk⟩ := h
  rw [z9_aN_pt hx, z9_Q, ← Complex.exp_nat_mul, ← Complex.exp_add,
    Complex.exp_eq_one_iff] at hk
  obtain ⟨n, hn⟩ := hk
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e : ((M + 1 / 2 + k : ℝ) : ℂ) * x + ((N + 1 / 2 - n : ℝ) : ℂ) = 0 := by
    apply mul_left_cancel₀ hpi
    push_cast
    rw [mul_zero, ← sub_eq_zero.2 hn]
    ring
  have e1 := congrArg Complex.im e
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_im] at e1
  have hM : M + 1 / 2 + k = 0 := (mul_eq_zero.1 e1).resolve_right hx.ne'
  have e2 := congrArg Complex.re e
  simp only [hM, ofReal_zero, zero_mul, zero_add, ofReal_re, zero_re] at e2
  exact ⟨k, n, by linarith, by linarith⟩

/-- `N(y) ≠ 0` on the strip `|ν(y)| < ½`. -/
lemma n21_a_N_ne_zero_strip (hx : 0 < x.im) {M N : ℝ} (h1 : -(1 / 2) < N) (h2 : N < 1 / 2) :
    z9_N x (z9_pt x M N) ≠ 0 := by
  intro h
  obtain ⟨k, n, -, hn⟩ := n21_a_N_eq_zero hx h
  have h3 : (0 : ℝ) < n := by linarith
  have h4 : (n : ℝ) < 1 := by linarith
  have h5 : (0 : ℤ) < n := by exact_mod_cast h3
  have h6 : n < (1 : ℤ) := by exact_mod_cast h4
  omega

lemma n21_a_gh_eq_g (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hN : z9_N x y ≠ 0)
    (hD : z9_D x (-y) ≠ 0) : n21_a_gh x u y = n21_g x u y := by
  have h := z9_inversion hx y
  have hK := n21_a_K0_ne_zero hx
  rw [n21_a_gh, n21_a_g_def, div_eq_div_iff (mul_ne_zero hK hD) hN]
  have e : cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y) =
      cexp (-(π * I * y ^ 2) + 2 * π * u * y) * cexp (-(π * I * y ^ 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-(π * I * y ^ 2)) * cexp (π * I * y ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [e]
  linear_combination (cexp (-(π * I * y ^ 2) + 2 * π * u * y) * cexp (-(π * I * y ^ 2))) * h +
    (cexp (-(π * I * y ^ 2) + 2 * π * u * y) * z9_K0 x * z9_D x y * z9_D x (-y)) * e2

/-- `G = g` off the zeros of `N`. -/
lemma n21_a_G_eq_g_of_N (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hN : z9_N x y ≠ 0) :
    n21_a_G x u y = n21_g x u y := by
  rw [n21_a_G]; split_ifs with h
  · exact n21_a_gh_eq_g hx u hN (n21_a_D_neg_ne_zero hx h)
  · rfl

lemma n21_a_G_eq_g (hx : 0 < x.im) (u : ℂ) {y : ℂ} (hy : -(1 / 2) < z9_cM x y) :
    n21_a_G x u y = n21_g x u y :=
  n21_a_G_eq_g_of_N hx u (n21_a_N_ne_zero hx hy)

lemma n21_a_G_eq_gh (x u : ℂ) {y : ℂ} (hy : -(1 / 2) < z9_cN x y) :
    n21_a_G x u y = n21_a_gh x u y := by
  rw [n21_a_G, ite_eq_left hy]

/-- `G` is holomorphic where `μ(y) > −½` or `ν(y) > −½`. -/
lemma n21_a_differentiableAt_G (hx : 0 < x.im) (u : ℂ) {y : ℂ}
    (hy : -(1 / 2) < z9_cM x y ∨ -(1 / 2) < z9_cN x y) :
    DifferentiableAt ℂ (n21_a_G x u) y := by
  rcases hy with hy | hy
  · have hev : (fun z ↦ cexp (-(π * I * z ^ 2) + 2 * π * u * z) * z9_D x z / z9_N x z)
        =ᶠ[𝓝 y] n21_a_G x u := by
      filter_upwards [(z9_continuous_cM x).continuousAt.eventually (lt_mem_nhds hy)] with z hz
      rw [n21_a_G_eq_g hx u hz, n21_a_g_def]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (-(π * I * z ^ 2) + 2 * π * u * z)) y := by
      fun_prop
    exact (h1.mul ((z9_differentiable_D hx) y)).div ((z9_differentiable_N hx) y)
      (n21_a_N_ne_zero hx hy)
  · have hev : n21_a_gh x u =ᶠ[𝓝 y] n21_a_G x u := by
      filter_upwards [(z9_continuous_cN x).continuousAt.eventually (lt_mem_nhds hy)] with z hz
      exact (n21_a_G_eq_gh x u hz).symm
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    unfold n21_a_gh
    have h1 : DifferentiableAt ℂ (fun z ↦ z9_N x (-z)) y :=
      ((z9_differentiable_N hx) (-y)).comp y differentiableAt_id.neg
    have h2 : DifferentiableAt ℂ (fun z ↦ z9_D x (-z)) y :=
      ((z9_differentiable_D hx) (-y)).comp y differentiableAt_id.neg
    have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (-(2 * π * I * z ^ 2) + 2 * π * u * z)) y := by
      fun_prop
    exact (h3.mul h1).div ((differentiableAt_const _).mul h2)
      (mul_ne_zero (n21_a_K0_ne_zero hx) (n21_a_D_neg_ne_zero hx hy))

lemma n21_a_differentiableAt_G_pt (hx : 0 < x.im) (u : ℂ) {M N : ℝ}
    (h : -(1 / 2) < M ∨ -(1 / 2) < N) : DifferentiableAt ℂ (n21_a_G x u) (z9_pt x M N) :=
  n21_a_differentiableAt_G hx u (by rw [z9_cM_pt hx, z9_cN_pt hx]; exact h)

/-- `G = g` off a countable set (the zeros of `N`). -/
lemma n21_a_G_ne_countable (hx : 0 < x.im) (u : ℂ) :
    {y | n21_a_G x u y ≠ n21_g x u y}.Countable := by
  refine Set.Countable.mono
    (s₂ := Set.range fun p : ℕ × ℤ ↦ z9_pt x (-((p.1 : ℝ) + 1 / 2)) ((p.2 : ℝ) - 1 / 2))
    (fun y hy ↦ ?_) (Set.countable_range _)
  have hN : z9_N x y = 0 := by
    by_contra h; exact hy (n21_a_G_eq_g_of_N hx u h)
  rw [← z9_pt_coord hx y] at hN
  obtain ⟨k, n, hk, hn⟩ := n21_a_N_eq_zero hx hN
  refine ⟨(k, n), ?_⟩
  simp only
  rw [← hk, ← hn, z9_pt_coord hx]

/-- Along a line, `g = G` almost everywhere. -/
lemma n21_a_ae_line (hx : 0 < x.im) (u p d : ℂ) (hd : d ≠ 0) :
    ∀ᵐ r : ℝ, n21_g x u (p + r * d) = n21_a_G x u (p + r * d) := by
  have hinj : Function.Injective fun r : ℝ ↦ p + r * d := fun a c h ↦ by
    have := mul_right_cancel₀ hd (add_left_cancel h)
    exact_mod_cast this
  have hc := (n21_a_G_ne_countable hx u).preimage hinj
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)] with r hr
  simp only [mem_preimage, mem_ofPred_eq, not_not] at hr
  rw [hr]

/-! ### The bounds -/

/-- The bound `‖f(i(Mb + N/b))‖ ≤ C·exp(Q(N² − |x|²M²) + c₀(|M| + |N|))`. -/
def n21_a_Bd (x u : ℂ) (f : ℂ → ℂ) (Q C M N : ℝ) : Prop :=
  ‖f (z9_pt x M N)‖ ≤ C * Real.exp (-(Q * normSq x) * M ^ 2 + Q * N ^ 2 +
    z9_c0 x u * (|M| + |N|))

lemma n21_a_hAB (hx : 0 < x.im) : π * x.im = z9_lam x / 2 * normSq x := by
  have := z9_hAB hx; linarith

lemma n21_a_re_quad (hx : 0 < x.im) (M N : ℝ) :
    (-(π * I * z9_pt x M N ^ 2)).re =
      -(z9_lam x / 2 * normSq x) * M ^ 2 + z9_lam x / 2 * N ^ 2 := by
  have h := z9_re_quad hx M N
  have e : -(π * I * z9_pt x M N ^ 2) = ((2 : ℝ) : ℂ) * (-(π * I * z9_pt x M N ^ 2 / 2)) := by
    push_cast; ring
  rw [e, re_ofReal_mul, h, ← n21_a_hAB hx]; ring

lemma n21_a_re_lin (hx : 0 < x.im) (u : ℂ) (M N : ℝ) :
    (2 * π * u * z9_pt x M N).re ≤ z9_c0 x u * (|M| + |N|) := by
  have h := z9_re_lin hx (-I * u) M N
  have e : 2 * π * I * (-I * u) * z9_pt x M N = 2 * π * u * z9_pt x M N := by
    linear_combination (-(2 * π * u * z9_pt x M N)) * I_sq
  have e2 : z9_c0 x (-I * u) = z9_c0 x u := by simp [z9_c0]
  rwa [e, e2] at h

/-- Region I (`M ≥ −¼`, `N ≤ N₊`):
`|G(y)| ≤ C·exp((λ/2)(N² − |x|²M²) + c₀(|M| + |N|))`. -/
lemma n21_a_norm_G_le_I (hx : 0 < x.im) (u : ℂ) (Np : ℝ) :
    ∃ C > 0, ∀ M N : ℝ, -(1 / 4) ≤ M → N ≤ Np →
      n21_a_Bd x u (n21_a_G x u) (z9_lam x / 2) C M N := by
  have hlam := z9_lam_pos hx
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set d := 1 - Real.exp (-(2 * π * (1 / 4) * x.im)) with hd
  have hd0 : 0 < d := by
    have : 0 < 2 * π * (1 / 4) * x.im := by have := Real.pi_pos; positivity
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 this); linarith
  have hd1 : d ≤ 1 := by have := Real.exp_pos (-(2 * π * (1 / 4) * x.im)); linarith
  set A := Real.sqrt ‖z9_Q x‖ * qPochhammerInf ‖z9_Q x‖ ‖z9_Q x‖ ^ 2 with hA
  have hApos : 0 < A := by
    have := qPochhammerInf_norm_pos hQ
    have : 0 < Real.sqrt ‖z9_Q x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Q_ne_zero x))
    positivity
  set B := Real.exp (Real.exp (z9_lam x * (Np - 1 / 2)) / (1 - ‖z9_Qt x‖)) with hB
  refine ⟨B / (d ^ 2 * A), by positivity, fun M N hM hN ↦ ?_⟩
  unfold n21_a_Bd
  set y := z9_pt x M N with hy
  have hM' : -(1 / 2) < z9_cM x y := by rw [hy, z9_cM_pt hx]; linarith
  rw [n21_a_G_eq_g hx u hM', n21_a_g_def, norm_div, norm_mul]
  have hDb : ‖z9_D x y‖ ≤ B := by
    refine (norm_qPochhammerInf_le _ hQt).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [hy, z9_norm_aD hx]; refine Real.exp_le_exp.2 ?_
    nlinarith
  have hNl : d ^ 2 * A ≤ ‖z9_N x y‖ := by
    have h := norm_qPochhammerInf_ge (z9_Q_ne_zero x) hQ hd0 hd1 (v := z9_aN x y) (fun n ↦ by
      have := z9_N_neg_lower hx (M := -M) (N := -N) (δ := 1 / 4) (by linarith) n
      rwa [z9_neg_pt, neg_neg, neg_neg] at this)
    refine le_trans ?_ h
    rw [hA, ← mul_assoc]
    refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
    have := Real.log_pos (one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (z9_Q_ne_zero x), hQ⟩)
    positivity
  have hNpos : 0 < ‖z9_N x y‖ := lt_of_lt_of_le (by positivity) hNl
  have hg : ‖cexp (-(π * I * y ^ 2) + 2 * π * u * y)‖ ≤
      Real.exp (-(z9_lam x / 2 * normSq x) * M ^ 2 + z9_lam x / 2 * N ^ 2 +
        z9_c0 x u * (|M| + |N|)) := by
    rw [norm_exp, add_re, hy, n21_a_re_quad hx]
    exact Real.exp_le_exp.2 (by linarith [n21_a_re_lin hx u M N])
  rw [div_le_iff₀ hNpos]
  calc ‖cexp (-(π * I * y ^ 2) + 2 * π * u * y)‖ * ‖z9_D x y‖
      ≤ Real.exp (-(z9_lam x / 2 * normSq x) * M ^ 2 + z9_lam x / 2 * N ^ 2 +
          z9_c0 x u * (|M| + |N|)) * B :=
        mul_le_mul hg hDb (norm_nonneg _) (Real.exp_pos _).le
    _ = B / (d ^ 2 * A) * Real.exp (-(z9_lam x / 2 * normSq x) * M ^ 2 +
          z9_lam x / 2 * N ^ 2 + z9_c0 x u * (|M| + |N|)) * (d ^ 2 * A) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hNl (by positivity)

/-- Region II (`M ≤ ¼`, `N ≥ −½ + η`), by the inversion relation:
`|G(y)| ≤ C·exp(λ(N² − |x|²M²) + c₀(|M| + |N|))`. -/
lemma n21_a_norm_G_le_II (hx : 0 < x.im) (u : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ M N : ℝ, M ≤ 1 / 4 → -(1 / 2) + η ≤ N →
      n21_a_Bd x u (n21_a_G x u) (z9_lam x) C M N := by
  have hlam := z9_lam_pos hx
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set d := 1 - Real.exp (-(z9_lam x * η)) with hd
  have hd0 : 0 < d := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hlam hη)); linarith
  have hd1 : d ≤ 1 := by have := Real.exp_pos (-(z9_lam x * η)); linarith
  set A := Real.sqrt ‖z9_Qt x‖ * qPochhammerInf ‖z9_Qt x‖ ‖z9_Qt x‖ ^ 2 with hA
  have hApos : 0 < A := by
    have := qPochhammerInf_norm_pos hQt
    have : 0 < Real.sqrt ‖z9_Qt x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Qt_ne_zero x))
    positivity
  have hK : 0 < ‖z9_K0 x‖ := norm_pos_iff.2 (n21_a_K0_ne_zero hx)
  refine ⟨Real.exp (1 / (1 - ‖z9_Q x‖)) / (‖z9_K0 x‖ * (d ^ 2 * A)), by positivity,
    fun M N hM hN ↦ ?_⟩
  unfold n21_a_Bd
  set y := z9_pt x M N with hy
  have hN' : -(1 / 2) < z9_cN x y := by rw [hy, z9_cN_pt hx]; linarith
  rw [n21_a_G_eq_gh x u hN', n21_a_gh, norm_div, norm_mul, norm_mul]
  have hNb : ‖z9_N x (-y)‖ ≤ Real.exp (1 / (1 - ‖z9_Q x‖)) := by
    refine (norm_qPochhammerInf_le _ hQ).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [hy, z9_neg_pt, z9_norm_aN hx]; refine Real.exp_le_one_iff.2 ?_
    have := mul_pos (mul_pos Real.pi_pos (show (0 : ℝ) < 2 * -M + 1 by linarith)) hx
    linarith
  have hDl : d ^ 2 * A ≤ ‖z9_D x (-y)‖ := by
    rw [hy, z9_neg_pt]
    have h := z9_norm_D_ge hx hd0 hd1
      (fun n ↦ z9_D_lower hx (M := -M) (N := -N) (δ := η) (by linarith) n)
    refine le_trans ?_ h
    rw [hA, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hDpos : 0 < ‖z9_K0 x‖ * ‖z9_D x (-y)‖ :=
    mul_pos hK (lt_of_lt_of_le (by positivity) hDl)
  have hg : ‖cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y)‖ ≤
      Real.exp (-(z9_lam x * normSq x) * M ^ 2 + z9_lam x * N ^ 2 +
        z9_c0 x u * (|M| + |N|)) := by
    rw [norm_exp, add_re]
    have e : (-(2 * π * I * y ^ 2)).re = 2 * (-(π * I * y ^ 2)).re := by
      simp only [neg_re]
      rw [show (2 * π * I * y ^ 2 : ℂ) = ((2 : ℝ) : ℂ) * (π * I * y ^ 2) by push_cast; ring,
        re_ofReal_mul]
      ring
    rw [e, hy, n21_a_re_quad hx]
    exact Real.exp_le_exp.2 (by linarith [n21_a_re_lin hx u M N])
  rw [div_le_iff₀ hDpos]
  calc ‖cexp (-(2 * π * I * y ^ 2) + 2 * π * u * y)‖ * ‖z9_N x (-y)‖
      ≤ Real.exp (-(z9_lam x * normSq x) * M ^ 2 + z9_lam x * N ^ 2 +
          z9_c0 x u * (|M| + |N|)) * Real.exp (1 / (1 - ‖z9_Q x‖)) :=
        mul_le_mul hg hNb (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (1 / (1 - ‖z9_Q x‖)) / (‖z9_K0 x‖ * (d ^ 2 * A)) *
          Real.exp (-(z9_lam x * normSq x) * M ^ 2 + z9_lam x * N ^ 2 +
            z9_c0 x u * (|M| + |N|)) * (‖z9_K0 x‖ * (d ^ 2 * A)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDl hK.le) (by positivity)

/-! ### Moving rays -/

/-- The integral of `f` over the ray `y₀ + ℝ₊v`. -/
def n21_a_ray (f : ℂ → ℂ) (y₀ v : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), f (y₀ + r * v) * v

/-- The integral of `f` over the ray `y₀ + ℝ₊v` converges absolutely. -/
def n21_a_rayI (f : ℂ → ℂ) (y₀ v : ℂ) : Prop :=
  IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ioi 0)

/-- Far sides on which `f` is bounded by `n21_a_Bd`-type bounds tend to `0`. -/
lemma n21_a_tendsto_far {f : ℂ → ℂ} {u : ℂ} {P Q C : ℝ} (hC : 0 < C)
    {a c : ℝ → ℂ} {κ K K' : ℝ} (hκ : 0 < κ)
    (hlen : ∀ᶠ R in atTop, ‖c R - a R‖ ≤ K' * (R + 1))
    (hpts : ∀ᶠ R in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∃ m n μ ν : ℝ, |m| ≤ K ∧ |n| ≤ K ∧
      |μ| ≤ K ∧ |ν| ≤ K ∧ P * m ^ 2 + Q * n ^ 2 ≤ -κ ∧
      a R + t * (c R - a R) = z9_pt x (m * R + μ) (n * R + ν) ∧
      ‖f (z9_pt x (m * R + μ) (n * R + ν))‖ ≤ C * Real.exp (P * (m * R + μ) ^ 2 +
        Q * (n * R + ν) ^ 2 + z9_c0 x u * (|m * R + μ| + |n * R + ν|))) :
    Tendsto (fun R ↦ segInt f (a R) (c R)) atTop (𝓝 0) := by
  refine tendsto_segInt_zero (C := C * Real.exp ((|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K))
    (L := 2 * (|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K) hκ hlen ?_
  filter_upwards [hpts, eventually_ge_atTop 0] with R hR hR0 t ht
  obtain ⟨m, n, μ, ν, hm, hn, hμ, hν, hq, he, hb⟩ := hR t ht
  rw [he]
  exact z9_bound_affine hC u hm hn hμ hν hR0 hq hb

/-- A ray on which `f` is continuous and eventually bounded by a decaying Gaussian is
integrable. -/
lemma n21_a_integrable_ray {f : ℂ → ℂ} {u : ℂ} {P Q C : ℝ} (hC : 0 < C)
    {P₀ Q₀ m n κ : ℝ} (hκ : 0 < κ) (hq : P * m ^ 2 + Q * n ^ 2 ≤ -κ)
    (hcont : ∀ r : ℝ, 0 ≤ r → ContinuousAt f (z9_pt x (m * r + P₀) (n * r + Q₀)))
    (hb : ∀ᶠ r in atTop, ‖f (z9_pt x (m * r + P₀) (n * r + Q₀))‖ ≤
      C * Real.exp (P * (m * r + P₀) ^ 2 + Q * (n * r + Q₀) ^ 2 +
        z9_c0 x u * (|m * r + P₀| + |n * r + Q₀|))) :
    IntegrableOn (fun r : ℝ ↦ f (z9_pt x P₀ Q₀ + r * z9_pt x m n) * z9_pt x m n) (Ioi 0) := by
  obtain ⟨r₀, hreg⟩ := eventually_atTop.1 hb
  set K := max (max |m| |n|) (max |P₀| |Q₀|)
  refine integrableOn_ray_of_bound (r₀ := max r₀ 0)
    (C := C * Real.exp ((|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K))
    (L := 2 * (|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K) (fun r hr ↦ ?_) hκ fun r hr ↦ ?_
  · rw [z9_pt_aff]; exact hcont r hr
  · rw [z9_pt_aff]
    exact z9_bound_affine hC u (K := K) (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_right _ _)) ((le_max_right _ _).trans hr) hq
      (hreg r ((le_max_left _ _).trans hr))

lemma n21_a_norm_pos (hx : 0 < x.im) : 0 < ‖x‖ := norm_pos_iff.2 (z9_ne_zero hx)

/-- `n² < |x|²m²` gives the decay rate `Q(|x|²m² − n²)` along the direction `(m, n)`. -/
lemma n21_a_decay {Q m n : ℝ} (hQ : 0 < Q) (hk : n ^ 2 < normSq x * m ^ 2) :
    0 < Q * (normSq x * m ^ 2 - n ^ 2) ∧
      -(Q * normSq x) * m ^ 2 + Q * n ^ 2 ≤ -(Q * (normSq x * m ^ 2 - n ^ 2)) :=
  ⟨mul_pos hQ (by linarith), le_of_eq (by ring)⟩

/-- **Rotating a ray** with apex `i·ν₀/b` and direction `(m, n)`, `σm > 0 ≥ σn`,
`n² < |x|²m²`, onto the direction `σ·ib` (`σ = ±1`), for `f` holomorphic and bounded by
`n21_a_Bd` on the quadrant `σM ≥ 0 ≥ σ(N − ν₀)`. -/
theorem n21_a_ray_rotate (hx : 0 < x.im) {f : ℂ → ℂ} {u : ℂ} {Q C : ℝ} (hQ : 0 < Q)
    (hC : 0 < C) {ν₀ m n σ : ℝ} (hσ : σ * σ = 1) (hm : 0 < σ * m) (hn : σ * n ≤ 0)
    (hk : n ^ 2 < normSq x * m ^ 2)
    (hd : ∀ M N : ℝ, 0 ≤ σ * M → σ * (N - ν₀) ≤ 0 → DifferentiableAt ℂ f (z9_pt x M N))
    (hG : ∀ M N : ℝ, 0 ≤ σ * M → σ * (N - ν₀) ≤ 0 → n21_a_Bd x u f Q C M N) :
    n21_a_rayI f (z9_pt x 0 ν₀) (z9_pt x m n) ∧ n21_a_rayI f (z9_pt x 0 ν₀) (z9_pt x σ 0) ∧
      n21_a_ray f (z9_pt x 0 ν₀) (z9_pt x m n) = n21_a_ray f (z9_pt x 0 ν₀) (z9_pt x σ 0) := by
  have hρ : normSq x = ‖x‖ ^ 2 := normSq_eq_norm_sq x
  have hρ0 := n21_a_norm_pos hx
  have hσa : |σ| = 1 := by
    have h : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, pow_two, hσ]; norm_num
    exact (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).1 h
  obtain ⟨hκ, hq⟩ := n21_a_decay (x := x) hQ hk
  have hkσ : (0 : ℝ) ^ 2 < normSq x * σ ^ 2 := by
    rw [pow_two σ, hσ]; simp [normSq_pos.2 (z9_ne_zero hx)]
  obtain ⟨hκσ, hqσ⟩ := n21_a_decay (x := x) hQ hkσ
  -- the two rays
  have rv : ∀ r : ℝ, 0 ≤ r → 0 ≤ σ * (m * r + 0) ∧ σ * (n * r + ν₀ - ν₀) ≤ 0 := fun r hr ↦
    ⟨by linarith [mul_nonneg hm.le hr], by linarith [mul_nonpos_of_nonpos_of_nonneg hn hr]⟩
  have rw' : ∀ r : ℝ, 0 ≤ r → 0 ≤ σ * (σ * r + 0) ∧ σ * (0 * r + ν₀ - ν₀) ≤ 0 := fun r hr ↦ by
    have e : σ * (σ * r + 0) = r := by linear_combination r * hσ
    have e' : σ * (0 * r + ν₀ - ν₀) = 0 := by ring
    exact ⟨e.symm ▸ hr, e'.le⟩
  have iv : IntegrableOn (fun r : ℝ ↦ f (z9_pt x 0 ν₀ + r * z9_pt x m n) * z9_pt x m n)
      (Ioi 0) :=
    n21_a_integrable_ray (u := u) hC hκ hq
      (fun r hr ↦ (hd _ _ (rv r hr).1 (rv r hr).2).continuousAt)
      (by filter_upwards [eventually_ge_atTop 0] with r hr
          exact hG _ _ (rv r hr).1 (rv r hr).2)
  have iw : IntegrableOn (fun r : ℝ ↦ f (z9_pt x 0 ν₀ + r * z9_pt x σ 0) * z9_pt x σ 0)
      (Ioi 0) :=
    n21_a_integrable_ray (u := u) hC hκσ hqσ
      (fun r hr ↦ (hd _ _ (rw' r hr).1 (rw' r hr).2).continuousAt)
      (by filter_upwards [eventually_ge_atTop 0] with r hr
          exact hG _ _ (rw' r hr).1 (rw' r hr).2)
  refine ⟨iv, iw, ?_⟩
  -- the far sides
  have h1 : 0 < ‖x‖ * (σ * m) + σ * n := by
    by_contra h; push Not at h
    have h0 : 0 ≤ ‖x‖ * (σ * m) := (mul_pos hρ0 hm).le
    have h2 : (‖x‖ * (σ * m)) ^ 2 ≤ (σ * n) ^ 2 := by
      rw [← neg_sq (σ * n)]; exact pow_le_pow_left₀ h0 (by linarith) 2
    have h3 : (‖x‖ * (σ * m)) ^ 2 = ‖x‖ ^ 2 * m ^ 2 := by
      linear_combination (‖x‖ ^ 2 * m ^ 2) * hσ
    have h4 : (σ * n) ^ 2 = n ^ 2 := by linear_combination (n ^ 2) * hσ
    rw [hρ] at hk; linarith
  obtain ⟨η, hηa, hηb, hη0⟩ : ∃ η : ℝ, η ≤ ‖x‖ * (σ * m) + σ * n ∧ η ≤ ‖x‖ ∧ 0 < η :=
    ⟨min (‖x‖ * (σ * m) + σ * n) ‖x‖, min_le_left _ _, min_le_right _ _, lt_min h1 hρ0⟩
  set K := 2 + |m| + |n| + |ν₀|
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (z9_pt x 0 ν₀ + R * z9_pt x m n)
      (z9_pt x 0 ν₀ + R * z9_pt x σ 0)) atTop (𝓝 0) := by
    refine n21_a_tendsto_far (x := x) (u := u) (P := -(Q * normSq x)) (Q := Q) hC
      (κ := Q * η ^ 2) (by positivity) (K := K) (z9_lenR _ _ _) ?_
    filter_upwards [eventually_ge_atTop 0] with R hR τ hτ
    have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
    have hmτ : σ * ((1 - τ) * m + τ * σ) = (1 - τ) * (σ * m) + τ := by
      linear_combination τ * hσ
    have hM : 0 ≤ σ * (((1 - τ) * m + τ * σ) * R + 0) := by
      have h0 : 0 ≤ ((1 - τ) * (σ * m) + τ) * R :=
        mul_nonneg (add_nonneg (mul_nonneg h1τ hm.le) hτ.1) hR
      have e : σ * (((1 - τ) * m + τ * σ) * R + 0) = ((1 - τ) * (σ * m) + τ) * R := by
        linear_combination (τ * R) * hσ
      rw [e]; exact h0
    have hN : σ * ((1 - τ) * n * R + ν₀ - ν₀) ≤ 0 := by
      have h0 : (1 - τ) * R * (σ * n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1τ hR) hn
      have e : σ * ((1 - τ) * n * R + ν₀ - ν₀) = (1 - τ) * R * (σ * n) := by ring
      rw [e]; exact h0
    refine ⟨(1 - τ) * m + τ * σ, (1 - τ) * n, 0, ν₀, ?_, ?_, ?_, ?_, ?_, ?_, hG _ _ hM hN⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h1τ, abs_of_nonneg hτ.1, hσa]
      have := mul_le_of_le_one_left (abs_nonneg m) (by linarith [hτ.1] : 1 - τ ≤ 1)
      linarith [abs_nonneg n, abs_nonneg ν₀, hτ.2]
    · rw [abs_mul, abs_of_nonneg h1τ]
      have := mul_le_of_le_one_left (abs_nonneg n) (by linarith [hτ.1] : 1 - τ ≤ 1)
      linarith [abs_nonneg m, abs_nonneg ν₀]
    · rw [abs_zero]; positivity
    · linarith [abs_nonneg m, abs_nonneg n]
    · have e1 := mul_le_mul_of_nonneg_left hηa h1τ
      have e2 := mul_le_mul_of_nonneg_left hηb hτ.1
      have hnτ : 0 ≤ -((1 - τ) * (σ * n)) := by
        have := mul_nonpos_of_nonneg_of_nonpos h1τ hn; linarith
      have d1 : η ≤ ‖x‖ * (σ * ((1 - τ) * m + τ * σ)) + σ * ((1 - τ) * n) := by
        rw [hmτ]; linarith
      have d2 : η ≤ ‖x‖ * (σ * ((1 - τ) * m + τ * σ)) - σ * ((1 - τ) * n) := by
        linarith
      have d3 := mul_le_mul d1 d2 hη0.le (by linarith)
      have d4 : (‖x‖ * (σ * ((1 - τ) * m + τ * σ)) + σ * ((1 - τ) * n)) *
          (‖x‖ * (σ * ((1 - τ) * m + τ * σ)) - σ * ((1 - τ) * n)) =
          ‖x‖ ^ 2 * ((1 - τ) * m + τ * σ) ^ 2 - ((1 - τ) * n) ^ 2 := by
        linear_combination
          (‖x‖ ^ 2 * ((1 - τ) * m + τ * σ) ^ 2 - ((1 - τ) * n) ^ 2) * hσ
      have d5 := mul_le_mul_of_nonneg_left (d3.trans_eq d4) hQ.le
      rw [hρ]
      linarith
    · simp only [z9_pt]; push_cast; ring
  refine integral_ray_rotate (fun a ha c hc ↦ ?_) hfar iv iw
  rw [z9_pt3]
  refine hd _ _ ?_ ?_
  · have h0 : 0 ≤ a * (σ * m) + c := add_nonneg (mul_nonneg ha hm.le) hc
    have e : σ * (0 + a * m + c * σ) = a * (σ * m) + c := by linear_combination c * hσ
    rw [e]; exact h0
  · have h0 : a * (σ * n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hn
    have e : σ * (ν₀ + a * n + c * 0 - ν₀) = a * (σ * n) := by ring
    rw [e]; exact h0

/-- **Translating the apex of a ray** with direction `(m, n)`, `n² < |x|²m²`, from `i·ν₀/b`
to `i(ν₀ + hτ)/b`, for `f` holomorphic on the half-strip and bounded by `n21_a_Bd` far out. -/
theorem n21_a_ray_translate {f : ℂ → ℂ} {u : ℂ} {Q C : ℝ} (hQ : 0 < Q)
    (hC : 0 < C) {ν₀ m n τ h : ℝ} (hk : n ^ 2 < normSq x * m ^ 2) (hh : 0 ≤ h)
    (hd : ∀ a : ℝ, 0 ≤ a → ∀ c ∈ Icc 0 h,
      DifferentiableAt ℂ f (z9_pt x (m * a + 0) (n * a + (ν₀ + c * τ))))
    (hG : ∀ᶠ R in atTop, ∀ c ∈ Icc 0 h, n21_a_Bd x u f Q C (m * R + 0) (n * R + (ν₀ + c * τ))) :
    n21_a_rayI f (z9_pt x 0 ν₀) (z9_pt x m n) ∧
      n21_a_rayI f (z9_pt x 0 (ν₀ + h * τ)) (z9_pt x m n) ∧
      n21_a_ray f (z9_pt x 0 ν₀) (z9_pt x m n) =
        segInt f (z9_pt x 0 ν₀) (z9_pt x 0 (ν₀ + h * τ)) +
          n21_a_ray f (z9_pt x 0 (ν₀ + h * τ)) (z9_pt x m n) := by
  obtain ⟨hκ, hq⟩ := n21_a_decay (x := x) hQ hk
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
  have hhh : h ∈ Icc 0 h := ⟨hh, le_rfl⟩
  have e0 : ν₀ + 0 * τ = ν₀ := by ring
  have i0 : IntegrableOn (fun r : ℝ ↦ f (z9_pt x 0 ν₀ + r * z9_pt x m n) * z9_pt x m n)
      (Ioi 0) := by
    refine n21_a_integrable_ray (u := u) hC hκ hq (fun r hr ↦ ?_) ?_
    · have := (hd r hr 0 h0).continuousAt
      rwa [e0] at this
    · filter_upwards [hG] with R hR
      have := hR 0 h0
      rwa [e0] at this
  have i1 : IntegrableOn (fun r : ℝ ↦ f (z9_pt x 0 (ν₀ + h * τ) + r * z9_pt x m n) *
      z9_pt x m n) (Ioi 0) := by
    refine n21_a_integrable_ray (u := u) hC hκ hq (fun r hr ↦ ?_) ?_
    · exact (hd r hr h hhh).continuousAt
    · filter_upwards [hG] with R hR
      exact hR h hhh
  refine ⟨i0, i1, ?_⟩
  have eap : z9_pt x 0 ν₀ + (h : ℂ) * z9_pt x 0 τ = z9_pt x 0 (ν₀ + h * τ) := by
    simp only [z9_pt]; push_cast; ring
  set K := 2 + |m| + |n| + |ν₀| + h * |τ|
  have hfar : Tendsto (fun R : ℝ ↦ segInt f (z9_pt x 0 ν₀ + R * z9_pt x m n)
      (z9_pt x 0 ν₀ + R * z9_pt x m n + h * z9_pt x 0 τ)) atTop (𝓝 0) := by
    refine n21_a_tendsto_far (x := x) (u := u) (P := -(Q * normSq x)) (Q := Q) hC hκ
      (K := K) (K' := h * ‖z9_pt x 0 τ‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh]
      nlinarith [mul_nonneg hh (norm_nonneg (z9_pt x 0 τ))]
    · filter_upwards [hG] with R hR t ht
      have htm : t * h ∈ Icc 0 h := ⟨mul_nonneg ht.1 hh, mul_le_of_le_one_left hh ht.2⟩
      refine ⟨m, n, 0, ν₀ + t * h * τ, ?_, ?_, ?_, ?_, hq, ?_, hR _ htm⟩
      · linarith [abs_nonneg n, abs_nonneg ν₀, mul_nonneg hh (abs_nonneg τ)]
      · linarith [abs_nonneg m, abs_nonneg ν₀, mul_nonneg hh (abs_nonneg τ)]
      · rw [abs_zero]; positivity
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hh]
        have : t * h * |τ| ≤ h * |τ| := by
          have := mul_nonneg hh (abs_nonneg τ)
          nlinarith [ht.2]
        linarith [abs_nonneg m, abs_nonneg n]
      · simp only [z9_pt]; push_cast; ring
  have key := integral_ray_translate (f := f) (y₀ := z9_pt x 0 ν₀) (v := z9_pt x m n)
    (w := z9_pt x 0 τ) hh (fun a ha c hc ↦ by
      have := hd a ha c hc
      convert this using 1
      simp only [z9_pt]; push_cast; ring) hfar i0 (by rw [eap]; exact i1)
  rw [eap] at key
  exact key

/-! ### Lines as pairs of rays -/

/-- A function on `ℝ` that is integrable on both half-lines. -/
lemma n21_a_integrable_of_rays {F : ℝ → ℂ} (h1 : IntegrableOn F (Ioi 0))
    (h2 : IntegrableOn (fun r ↦ F (-r)) (Ioi 0)) :
    Integrable F ∧ ∫ r, F r = (∫ r in Ioi (0 : ℝ), F r) + ∫ r in Ioi (0 : ℝ), F (-r) := by
  have h3 : IntegrableOn F (Iic 0) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := F) (s := Iic 0)
    have e : (Neg.neg : ℝ → ℝ) ⁻¹' Iic 0 = Ici 0 := by ext r; simp
    rw [e, integrableOn_Ici_iff_integrableOn_Ioi] at h
    exact h.1 h2
  refine ⟨?_, ?_⟩
  · have := h3.union h1
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  · rw [← intervalIntegral.integral_Iic_add_Ioi h3 h1, integral_comp_neg_Ioi, neg_zero, add_comm]

/-- The integral over the line `y₀ + ℝv` as the difference of the integrals over the rays
`y₀ + ℝ₊v` (outgoing) and `y₀ + ℝ₊(−v)` (incoming). -/
lemma n21_a_line_of_rays {f : ℂ → ℂ} {y₀ v : ℂ}
    (h1 : n21_a_rayI f y₀ v) (h2 : n21_a_rayI f y₀ (-v)) :
    Integrable (fun r : ℝ ↦ f (y₀ + r * v) * v) ∧
      ∫ r : ℝ, f (y₀ + r * v) * v = n21_a_ray f y₀ v - n21_a_ray f y₀ (-v) := by
  unfold n21_a_rayI at h1 h2
  unfold n21_a_ray
  have e : ∀ r : ℝ, f (y₀ + ((-r : ℝ) : ℂ) * v) * v = -(f (y₀ + r * -v) * -v) := fun r ↦ by
    push_cast; rw [mul_neg, mul_neg, neg_neg, neg_mul]
  have h2' : IntegrableOn (fun r : ℝ ↦ f (y₀ + ((-r : ℝ) : ℂ) * v) * v) (Ioi 0) :=
    h2.neg.congr_fun (fun r _ ↦ (e r).symm) measurableSet_Ioi
  obtain ⟨hi, he⟩ := n21_a_integrable_of_rays (F := fun r : ℝ ↦ f (y₀ + r * v) * v) h1 h2'
  refine ⟨hi, ?_⟩
  rw [he, sub_eq_add_neg, ← integral_neg]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ e r

end MockTheta.N21
