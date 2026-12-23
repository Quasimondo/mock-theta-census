module

public import MockTheta.N21ALine
import Mathlib.Tactic

/-!
# v12 Theorem A: the kernel integral `J(u)` on a Z-shaped contour, and `J(u) + J(u + 1/b)`

Notation of `MockTheta.N21Defs`, `MockTheta.N21ABound`. `w = e^{2πy/b}` (`n21_w`) is
`e^{2πi(M + N/x)}` at `y = i(Mb + N/b)`, so `|w| = e^{λN}`, and `1 + w = 0` exactly at
`y_k = ib(k + ½)`, `k ∈ ℤ`. `n21_a_hK = G_u/(1 + w)` is the integrand of `J(u)` with the
holomorphic `G_u` (`n21_a_G`).

* `n21_a_J_Z`: `J(u)` is the integral of `G_u/(1 + w)` over the Z-shaped contour: the
  half-line `ν = −¼`, `M: +∞ → 0`, the segment `M = 0`, `ν: −¼ → ¼`, and the half-line
  `ν = ¼`, `M: 0 → −∞`. Each ray of `L = e^{−iδ}ℝ` is translated (apex `0 → ±i/(4b)`,
  `n21_a_ray_translate`) and then rotated onto `∓ibℝ₊` (`n21_a_ray_rotate`).
* `n21_J_add_J`: `J(u) + J(u + 1/b) = I(u)` (the kernels `1/(1 + w)` and `w/(1 + w)` add
  to `1`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular

variable {x : ℂ} {δ : ℝ}

/-! ### The kernel `1/(1 + w)` -/

/-- The integrand `G_u/(1 + e^{2πy/b})` of `J(u)`. -/
def n21_a_hK (x u y : ℂ) : ℂ := n21_a_G x u y / (1 + n21_w x y)

lemma n21_a_w_pt (hx : 0 < x.im) (M N : ℝ) :
    n21_w x (z9_pt x M N) = cexp (2 * π * I * (M + N / x)) := by
  rw [n21_w, z9_two_pi_pt_b hx]

lemma n21_a_w_re (x : ℂ) (M N : ℝ) :
    (2 * π * I * ((M : ℂ) + N / x)).re = z9_lam x * N := by
  have e : 2 * π * I * ((M : ℂ) + N / x) = ((2 * π * M : ℝ) : ℂ) * I + 2 * π * I * N / x := by
    push_cast; ring
  rw [e, add_re, z9_re_div]; simp

lemma n21_a_norm_w (hx : 0 < x.im) (M N : ℝ) :
    ‖n21_w x (z9_pt x M N)‖ = Real.exp (z9_lam x * N) := by
  rw [n21_a_w_pt hx, norm_exp, n21_a_w_re]

lemma n21_a_w_ne_zero (x y : ℂ) : n21_w x y ≠ 0 := exp_ne_zero _

/-- `|1 + w| ≥ 1 − e^{−λc}` for `|N| ≥ c`. -/
lemma n21_a_one_add_w_lower (hx : 0 < x.im) {M N c : ℝ} (hc : c ≤ |N|) :
    1 - Real.exp (-(z9_lam x * c)) ≤ ‖1 + n21_w x (z9_pt x M N)‖ := by
  have hlam := z9_lam_pos hx
  have e : 1 + n21_w x (z9_pt x M N) = 1 - cexp (π * I + 2 * π * I * (M + N / x)) := by
    rw [n21_a_w_pt hx, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hre : (π * I + 2 * π * I * ((M : ℂ) + N / x)).re = z9_lam x * N := by
    rw [add_re, n21_a_w_re]; simp
  rw [e]
  refine z9_norm_one_sub_exp_ge ?_
  rw [hre, abs_mul, abs_of_pos hlam]
  exact mul_le_mul_of_nonneg_left hc hlam.le

/-- The zeros of `1 + w`: `N = 0`, `M ∈ ℤ + ½`. -/
lemma n21_a_one_add_w_eq_zero (hx : 0 < x.im) {M N : ℝ}
    (h : 1 + n21_w x (z9_pt x M N) = 0) : N = 0 ∧ ∃ k : ℤ, M = k + 1 / 2 := by
  have hlam := z9_lam_pos hx
  have hN : N = 0 := by
    have h1 : ‖n21_w x (z9_pt x M N)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h]; simp
    rw [n21_a_norm_w hx, Real.exp_eq_one_iff] at h1
    exact (mul_eq_zero.1 h1).resolve_left hlam.ne'
  refine ⟨hN, ?_⟩
  subst hN
  rw [n21_a_w_pt hx] at h
  have h2 : cexp (2 * π * I * (M + 1 / 2)) = 1 := by
    have e : cexp (2 * π * I * ((M : ℂ) + 1 / 2)) =
        cexp (2 * π * I * (M + ((0 : ℝ) : ℂ) / x)) * cexp (π * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, Complex.exp_pi_mul_I]; linear_combination -h
  rw [Complex.exp_eq_one_iff] at h2
  obtain ⟨k, hk⟩ := h2
  refine ⟨k - 1, ?_⟩
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h3 : ((M + 1 / 2 : ℝ) : ℂ) = k := by
    apply mul_left_cancel₀ hpi; push_cast; linear_combination hk
  have h4 : M + 1 / 2 = k := by exact_mod_cast h3
  push_cast
  linarith

/-- `w = −1` at `y_k = ib(k + ½)`. -/
lemma n21_a_w_half (hx : 0 < x.im) (k : ℤ) : n21_w x (z9_pt x (k + 1 / 2) 0) = -1 := by
  rw [n21_a_w_pt hx]
  have e : 2 * π * I * (((k + 1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) / x) =
      k * (2 * π * I) + π * I := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- `1 + w ≠ 0` at `i(Mb + N/b)` when `N ≠ 0` or `|M| < ½`. -/
lemma n21_a_one_add_w_ne_zero (hx : 0 < x.im) {M N : ℝ}
    (h : N ≠ 0 ∨ (-(1 / 2) < M ∧ M < 1 / 2)) : 1 + n21_w x (z9_pt x M N) ≠ 0 := by
  intro h0
  obtain ⟨hN, k, hk⟩ := n21_a_one_add_w_eq_zero hx h0
  rcases h with h | ⟨h1, h2⟩
  · exact h hN
  · have h3 : (-1 : ℝ) < k := by linarith
    have h4 : (k : ℝ) < 0 := by linarith
    have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
    have h6 : k < (0 : ℤ) := by exact_mod_cast h4
    omega

lemma n21_a_differentiableAt_hK (hx : 0 < x.im) (u : ℂ) {M N : ℝ}
    (h : -(1 / 2) < M ∨ -(1 / 2) < N) (hw : 1 + n21_w x (z9_pt x M N) ≠ 0) :
    DifferentiableAt ℂ (n21_a_hK x u) (z9_pt x M N) := by
  unfold n21_a_hK
  refine (n21_a_differentiableAt_G_pt hx u h).div ?_ hw
  unfold n21_w
  fun_prop

/-- A bound for `G_u` and a lower bound for `|1 + w|` bound `G_u/(1 + w)`. -/
lemma n21_a_hK_Bd {u : ℂ} {Q C c M N : ℝ} (hc : 0 < c)
    (hB : n21_a_Bd x u (n21_a_G x u) Q C M N) (hw : c ≤ ‖1 + n21_w x (z9_pt x M N)‖) :
    n21_a_Bd x u (n21_a_hK x u) Q (C / c) M N := by
  unfold n21_a_Bd at hB ⊢
  have h0 := (norm_nonneg _).trans hB
  rw [n21_a_hK, norm_div, div_mul_eq_mul_div, div_le_div_iff₀ (lt_of_lt_of_le hc hw) hc]
  exact (mul_le_mul_of_nonneg_right hB hc.le).trans (mul_le_mul_of_nonneg_left hw h0)

/-- The bound for `G_u` on the quarter-plane `sM ≥ 0`, `sN ≤ ¼` (`s = ±1`): region I for
`s = 1`, region II for `s = −1`. -/
lemma n21_a_G_quarter (hx : 0 < x.im) (u : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ Q > 0, ∃ C > 0, ∀ M N : ℝ, 0 ≤ s * M → s * N ≤ 1 / 4 →
      n21_a_Bd x u (n21_a_G x u) Q C M N := by
  have hlam := z9_lam_pos hx
  rcases hs with rfl | rfl
  · obtain ⟨C, hC, hG⟩ := n21_a_norm_G_le_I hx u (1 / 4)
    exact ⟨z9_lam x / 2, by positivity, C, hC, fun M N hM hN ↦
      hG M N (by linarith) (by linarith)⟩
  · obtain ⟨C, hC, hG⟩ := n21_a_norm_G_le_II hx u (η := 1 / 4) (by norm_num)
    exact ⟨z9_lam x, hlam, C, hC, fun M N hM hN ↦ hG M N (by linarith) (by linarith)⟩

lemma n21_a_kappa_pos (hx : 0 < x.im) : 0 < 1 - Real.exp (-(z9_lam x * (1 / 4))) := by
  have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (z9_lam_pos hx) (by norm_num :
    (0 : ℝ) < 1 / 4)))
  linarith

/-! ### The Z-shaped contour -/

/-- One half of the Z-shaped contour (`s = 1`: the outgoing ray of `L`, `s = −1`: the incoming
one): the ray from `0` in the direction `(m, n)`, `sm < 0 < sn`, `n² < |x|²m²`, is moved to
the segment `[0, i·s/(4b)]` followed by the ray `i·s/(4b) − s·ibℝ₊`. -/
lemma n21_a_hK_Z (hx : 0 < x.im) (u : ℂ) {s m n : ℝ} (hs : s = 1 ∨ s = -1) (hm : s * m < 0)
    (hn : 0 < s * n) (hk : n ^ 2 < normSq x * m ^ 2) :
    n21_a_rayI (n21_a_hK x u) 0 (z9_pt x m n) ∧
      n21_a_rayI (n21_a_hK x u) (z9_pt x 0 (s / 4)) (z9_pt x (-s) 0) ∧
      n21_a_ray (n21_a_hK x u) 0 (z9_pt x m n) =
        segInt (n21_a_hK x u) 0 (z9_pt x 0 (s / 4)) +
          n21_a_ray (n21_a_hK x u) (z9_pt x 0 (s / 4)) (z9_pt x (-s) 0) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hκ := n21_a_kappa_pos hx
  obtain ⟨Q, hQ, C, hC, hG⟩ := n21_a_G_quarter hx u (s := -s) (by
    rcases hs with rfl | rfl <;> norm_num)
  -- holomorphy and the bound on `sM ≤ 0 ≤ sN`
  have hG' : ∀ M N : ℝ, s * M ≤ 0 → 0 ≤ s * N → -(1 / 2) < M ∨ -(1 / 2) < N := by
    intro M N hM hN
    rcases hs with rfl | rfl
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hB : ∀ M N : ℝ, s * M ≤ 0 → 1 / 4 ≤ s * N →
      n21_a_Bd x u (n21_a_hK x u) Q (C / (1 - Real.exp (-(z9_lam x * (1 / 4))))) M N := by
    intro M N hM hN
    refine n21_a_hK_Bd hκ (hG M N (by linarith) (by linarith)) (n21_a_one_add_w_lower hx ?_)
    have : |s * N| = |N| := by rw [abs_mul, hsa, one_mul]
    rw [← this]; exact hN.trans (le_abs_self _)
  have hN0 : ∀ N : ℝ, 0 < s * N → N ≠ 0 := fun N h h0 ↦ by rw [h0, mul_zero] at h; linarith
  -- the translation of the apex
  have e4 : 0 + 1 / 4 * s = s / 4 := by ring
  have T := n21_a_ray_translate (x := x) (u := u) (f := n21_a_hK x u) hQ
    (div_pos hC hκ) (ν₀ := 0) (m := m) (n := n) (τ := s) (h := 1 / 4) hk (by norm_num)
    (fun a ha c hc ↦ by
      have h1 : s * (m * a + 0) ≤ 0 := by nlinarith [mul_nonneg ha (neg_nonneg.2 hm.le)]
      have h2 : s * (n * a + (0 + c * s)) = s * n * a + c := by linear_combination c * hss
      have h3 : 0 ≤ s * n * a := mul_nonneg hn.le ha
      refine n21_a_differentiableAt_hK hx u (hG' _ _ h1 (by rw [h2]; linarith [hc.1])) ?_
      by_cases ha0 : a = 0
      · refine n21_a_one_add_w_ne_zero hx (Or.inr ?_)
        rw [ha0]; norm_num
      · refine n21_a_one_add_w_ne_zero hx (Or.inl (hN0 _ ?_))
        rw [h2]
        have : 0 < s * n * a := mul_pos hn (lt_of_le_of_ne ha (Ne.symm ha0))
        linarith [hc.1])
    (by
      filter_upwards [(tendsto_id.const_mul_atTop hn).eventually_ge_atTop (1 / 4),
        eventually_ge_atTop 0] with R hR hR0 c hc
      simp only [id] at hR
      have h1 : s * (m * R + 0) ≤ 0 := by nlinarith [mul_nonneg hR0 (neg_nonneg.2 hm.le)]
      have h2 : s * (n * R + (0 + c * s)) = s * n * R + c := by linear_combination c * hss
      exact hB _ _ h1 (by rw [h2]; linarith [hc.1]))
  rw [e4, n21_a_pt_zero] at T
  obtain ⟨i0, -, eT⟩ := T
  -- the rotation
  have R := n21_a_ray_rotate hx (u := u) (f := n21_a_hK x u) hQ (div_pos hC hκ)
    (ν₀ := s / 4) (m := m) (n := n) (σ := -s) (by linarith) (by linarith) (by linarith) hk
    (fun M N hM hN ↦ by
      have h1 : s * M ≤ 0 := by linarith
      have h2 : 1 / 4 ≤ s * N := by nlinarith
      exact n21_a_differentiableAt_hK hx u (hG' _ _ h1 (by linarith))
        (n21_a_one_add_w_ne_zero hx (Or.inl (hN0 _ (by linarith)))))
    (fun M N hM hN ↦ hB M N (by linarith) (by nlinarith))
  obtain ⟨-, i1, eR⟩ := R
  exact ⟨i0, i1, by rw [eT, eR]⟩

/-- The rays `i·s/(4b) + t·ibℝ₊` of `G_u/(1 + w)` (`s, t = ±1`) are integrable. -/
lemma n21_a_hK_rayI (hx : 0 < x.im) (u : ℂ) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    n21_a_rayI (n21_a_hK x u) (z9_pt x 0 (s / 4)) (z9_pt x t 0) := by
  have htt : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hκ := n21_a_kappa_pos hx
  obtain ⟨Q, hQ, C, hC, hG⟩ := n21_a_G_quarter hx u ht
  have hk : (0 : ℝ) ^ 2 < normSq x * t ^ 2 := by
    rw [pow_two t, htt]; simp [normSq_pos.2 (z9_ne_zero hx)]
  obtain ⟨hκ', hq⟩ := n21_a_decay (x := x) hQ hk
  have hs4 : s / 4 ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs4' : -(1 / 2) < s / 4 := by rcases hs with rfl | rfl <;> norm_num
  have hs4a : (1 : ℝ) / 4 ≤ |s / 4| := by rw [abs_div, hsa]; norm_num
  have hts : t * (s / 4) ≤ 1 / 4 := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  refine n21_a_integrable_ray (u := u) (div_pos hC hκ) hκ' hq (fun r hr ↦ ?_) ?_
  · rw [zero_mul, zero_add]
    exact (n21_a_differentiableAt_hK hx u (Or.inr hs4')
      (n21_a_one_add_w_ne_zero hx (Or.inl hs4))).continuousAt
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [zero_mul, zero_add]
    refine n21_a_hK_Bd hκ (hG _ _ ?_ hts) (n21_a_one_add_w_lower hx hs4a)
    have : t * (t * r + 0) = r := by linear_combination r * htt
    rw [this]; exact hr

/-- Segments on the line `M = 0` add up. -/
lemma n21_a_hK_seg (hx : 0 < x.im) (u : ℂ) (a c : ℝ) :
    segInt (n21_a_hK x u) 0 (z9_pt x 0 a) + segInt (n21_a_hK x u) (z9_pt x 0 a) (z9_pt x 0 c) =
      segInt (n21_a_hK x u) 0 (z9_pt x 0 c) := by
  have h := segInt_quad (h := n21_a_hK x u) (P₀ := 0) (P₁ := z9_pt x 0 a)
    (P₂ := z9_pt x 0 c) (P₃ := z9_pt x 0 c) (fun p _ ↦ by
      have e : quadPatch 0 (z9_pt x 0 a) (z9_pt x 0 c) (z9_pt x 0 c) p =
          z9_pt x 0 (p.1 * (1 - p.2) * a + p.2 * c) := by
        simp only [quadPatch, z9_pt]; push_cast; ring
      rw [e]
      exact n21_a_differentiableAt_hK hx u (Or.inl (by norm_num))
        (n21_a_one_add_w_ne_zero hx (Or.inr ⟨by norm_num, by norm_num⟩)))
  rw [segInt_self, add_zero] at h
  exact h

/-- The line integral of `G_u/(1 + w)` over `{i(Mb + ν/b)}` in the direction `−ib`. -/
def n21_a_LK (x u : ℂ) (ν : ℝ) : ℂ :=
  n21_a_ray (n21_a_hK x u) (z9_pt x 0 ν) (z9_pt x (-1) 0) -
    n21_a_ray (n21_a_hK x u) (z9_pt x 0 ν) (z9_pt x 1 0)

/-- **The kernel integral on the Z-shaped contour**: `J(u)` is the integral of
`G_u/(1 + w)` along `L`, and equals the integral over the half-line `ν = −¼`, `M ≥ 0`
(incoming), the segment `M = 0`, and the half-line `ν = ¼`, `M ≤ 0` (outgoing). -/
lemma n21_a_J_Z (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    Integrable (fun r : ℝ ↦ n21_a_hK x u (0 + r * cexp (-(δ * I))) * cexp (-(δ * I))) ∧
      n21_J x δ u = ∫ r : ℝ, n21_a_hK x u (0 + r * cexp (-(δ * I))) * cexp (-(δ * I)) ∧
      n21_J x δ u = segInt (n21_a_hK x u) 0 (z9_pt x 0 (1 / 4)) +
        n21_a_ray (n21_a_hK x u) (z9_pt x 0 (1 / 4)) (z9_pt x (-1) 0) -
        (segInt (n21_a_hK x u) 0 (z9_pt x 0 (-1 / 4)) +
          n21_a_ray (n21_a_hK x u) (z9_pt x 0 (-1 / 4)) (z9_pt x 1 0)) := by
  obtain ⟨m, n, hd, hm, hn, hk⟩ := n21_a_dir hx hδ hδ'
  obtain ⟨i1, -, e1⟩ := n21_a_hK_Z hx u (s := 1) (m := m) (n := n) (Or.inl rfl)
    (by linarith) (by linarith) hk
  obtain ⟨i2, -, e2⟩ := n21_a_hK_Z hx u (s := -1) (m := -m) (n := -n) (Or.inr rfl)
    (by linarith) (by linarith) (by rw [neg_sq, neg_sq]; exact hk)
  rw [neg_neg] at e2
  rw [← z9_neg_pt, ← hd] at i2 e2
  rw [← hd] at i1 e1
  obtain ⟨hi, he⟩ := n21_a_line_of_rays i1 i2
  have hJ : n21_J x δ u =
      ∫ r : ℝ, n21_a_hK x u (0 + r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
    rw [n21_J]
    refine integral_congr_ae ?_
    filter_upwards [n21_a_ae_line hx u 0 (cexp (-(δ * I))) (exp_ne_zero _)] with r hr
    simp only [zero_add] at hr ⊢
    rw [n21_a_hK, hr]
  refine ⟨hi, hJ, ?_⟩
  rw [hJ, he, e1, e2]

/-! ### `J(u) + J(u + 1/b) = I(u)` -/

/-- `G_{u+c}(y) = G_u(y)·e^{2πcy}`. -/
lemma n21_a_G_shift (x u c y : ℂ) :
    n21_a_G x (u + c) y = n21_a_G x u y * cexp (2 * π * c * y) := by
  have e : ∀ A : ℂ, cexp (A + 2 * π * (u + c) * y) =
      cexp (A + 2 * π * u * y) * cexp (2 * π * c * y) := fun A ↦ by
    rw [← Complex.exp_add]; congr 1; ring
  unfold n21_a_G n21_a_gh n21_g
  split_ifs <;> rw [e] <;> ring

/-- **`J(u) + J(u + 1/b) = I(u)`** (v12 §3): the kernels `1/(1 + w)` and `w/(1 + w)` add
to `1`. -/
theorem n21_J_add_J (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n21_J x δ u + n21_J x δ (u + 1 / z9_b x) = n21_I x δ u := by
  obtain ⟨m, n, hd, hm, hn, hk⟩ := n21_a_dir hx hδ hδ'
  obtain ⟨i1, e1, -⟩ := n21_a_J_Z hx hδ hδ' u
  obtain ⟨i2, e2, -⟩ := n21_a_J_Z hx hδ hδ' (u + 1 / z9_b x)
  rw [e1, e2, ← integral_add i1 i2, n21_I]
  refine integral_congr_ae ?_
  filter_upwards [n21_a_ae_line hx u 0 (cexp (-(δ * I))) (exp_ne_zero _)] with r hr
  simp only [zero_add] at hr ⊢
  have hw : 1 + n21_w x (r * cexp (-(δ * I))) ≠ 0 := by
    rw [hd, ← z9_pt_smul]
    by_cases hr0 : r = 0
    · refine n21_a_one_add_w_ne_zero hx (Or.inr ?_)
      rw [hr0]; norm_num
    · exact n21_a_one_add_w_ne_zero hx (Or.inl (mul_ne_zero hr0 hn.ne'))
  have hs : cexp (2 * π * (1 / z9_b x) * (r * cexp (-(δ * I)))) =
      n21_w x (r * cexp (-(δ * I))) := by
    rw [n21_w]; congr 1; ring
  rw [n21_a_hK, n21_a_hK, n21_a_G_shift, hs, hr]
  field_simp

end MockTheta.N21
