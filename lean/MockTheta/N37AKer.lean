module

public import MockTheta.N21AThm
import Mathlib.Tactic

/-!
# v12 Theorem A with a twisted kernel: `1/(1 + e^{2πy/b}/W)`, `W = e^{2πiθ}`, `|θ| < ½`

Notation of `MockTheta.N21Defs`, `MockTheta.N21ABound`, `MockTheta.N21AKernel`. With
`y_θ = ibθ` (`z9_pt x θ 0`), `w/W = e^{2π(y − y_θ)/b}`, so the kernel is `1/(1 + w(y − y_θ))`:
its poles are `y = ib(θ + k + ½)`, `k ∈ ℤ`, on the line `ν = 0`, and all moduli are as for
`W = 1`. `n37_hK = G_u/(1 + w/W)` with the holomorphic `G_u` (`n21_a_G`).

* `n37_J_Z`: the twisted kernel integral `n37_JW` is the integral of `G_u/(1 + w/W)` over the
  Z-shaped contour of `n21_a_J_Z` (the segment `M = 0` avoids the poles since `|θ| < ½`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 QSeries.Modular

variable {x : ℂ} {δ θ : ℝ}

/-- The kernel integral with the kernel `1/(1 + e^{2πy/b}/W)`, `W = e^{2πiθ}`, on
`L = e^{−iδ}ℝ`. -/
def n37_JW (x : ℂ) (θ δ : ℝ) (u : ℂ) : ℂ :=
  ∫ r : ℝ, n21_g x u (r * cexp (-(δ * I))) /
    (1 + n21_w x (r * cexp (-(δ * I))) / cexp (2 * π * I * θ)) * cexp (-(δ * I))

/-! ### The kernel `1/(1 + w/W)` -/

/-- The integrand `G_u/(1 + e^{2π(y − ibθ)/b})`. -/
def n37_hK (x : ℂ) (θ : ℝ) (u y : ℂ) : ℂ := n21_a_G x u y / (1 + n21_w x (y - z9_pt x θ 0))

lemma n37_pt_sub (x : ℂ) (M N θ : ℝ) : z9_pt x M N - z9_pt x θ 0 = z9_pt x (M - θ) N := by
  simp only [z9_pt]; push_cast; ring

/-- `w/W = w(y − ibθ)`. -/
lemma n37_w_div (hx : 0 < x.im) (θ : ℝ) (y : ℂ) :
    n21_w x y / cexp (2 * π * I * θ) = n21_w x (y - z9_pt x θ 0) := by
  have h := z9_two_pi_pt_b hx θ 0
  simp only [ofReal_zero, zero_div, add_zero] at h
  rw [n21_w, n21_w, ← Complex.exp_sub, mul_sub, sub_div, h]

/-- `|1 + w/W| ≥ 1 − e^{−λc}` for `|N| ≥ c`. -/
lemma n37_one_add_w_lower (hx : 0 < x.im) {M N c : ℝ} (hc : c ≤ |N|) :
    1 - Real.exp (-(z9_lam x * c)) ≤ ‖1 + n21_w x (z9_pt x M N - z9_pt x θ 0)‖ := by
  rw [n37_pt_sub]; exact n21_a_one_add_w_lower hx hc

/-- `1 + w/W ≠ 0` at `i(Mb + N/b)` when `N ≠ 0` or `|M − θ| < ½`. -/
lemma n37_one_add_w_ne_zero (hx : 0 < x.im) {M N : ℝ}
    (h : N ≠ 0 ∨ (-(1 / 2) < M - θ ∧ M - θ < 1 / 2)) :
    1 + n21_w x (z9_pt x M N - z9_pt x θ 0) ≠ 0 := by
  rw [n37_pt_sub]; exact n21_a_one_add_w_ne_zero hx h

lemma n37_differentiableAt_hK (hx : 0 < x.im) (u : ℂ) {M N : ℝ}
    (h : -(1 / 2) < M ∨ -(1 / 2) < N) (hw : 1 + n21_w x (z9_pt x M N - z9_pt x θ 0) ≠ 0) :
    DifferentiableAt ℂ (n37_hK x θ u) (z9_pt x M N) := by
  unfold n37_hK
  refine (n21_a_differentiableAt_G_pt hx u h).div ?_ hw
  unfold n21_w
  fun_prop

/-- A bound for `G_u` and a lower bound for `|1 + w/W|` bound `G_u/(1 + w/W)`. -/
lemma n37_hK_Bd {u : ℂ} {Q C c M N : ℝ} (hc : 0 < c)
    (hB : n21_a_Bd x u (n21_a_G x u) Q C M N)
    (hw : c ≤ ‖1 + n21_w x (z9_pt x M N - z9_pt x θ 0)‖) :
    n21_a_Bd x u (n37_hK x θ u) Q (C / c) M N := by
  unfold n21_a_Bd at hB ⊢
  have h0 := (norm_nonneg _).trans hB
  rw [n37_hK, norm_div, div_mul_eq_mul_div, div_le_div_iff₀ (lt_of_lt_of_le hc hw) hc]
  exact (mul_le_mul_of_nonneg_right hB hc.le).trans (mul_le_mul_of_nonneg_left hw h0)

/-! ### The Z-shaped contour -/

/-- One half of the Z-shaped contour, as `n21_a_hK_Z`. -/
lemma n37_hK_Z (hx : 0 < x.im) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ) {s m n : ℝ}
    (hs : s = 1 ∨ s = -1) (hm : s * m < 0) (hn : 0 < s * n) (hk : n ^ 2 < normSq x * m ^ 2) :
    n21_a_rayI (n37_hK x θ u) 0 (z9_pt x m n) ∧
      n21_a_rayI (n37_hK x θ u) (z9_pt x 0 (s / 4)) (z9_pt x (-s) 0) ∧
      n21_a_ray (n37_hK x θ u) 0 (z9_pt x m n) =
        segInt (n37_hK x θ u) 0 (z9_pt x 0 (s / 4)) +
          n21_a_ray (n37_hK x θ u) (z9_pt x 0 (s / 4)) (z9_pt x (-s) 0) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hκ := n21_a_kappa_pos hx
  obtain ⟨Q, hQ, C, hC, hG⟩ := n21_a_G_quarter hx u (s := -s) (by
    rcases hs with rfl | rfl <;> norm_num)
  have hG' : ∀ M N : ℝ, s * M ≤ 0 → 0 ≤ s * N → -(1 / 2) < M ∨ -(1 / 2) < N := by
    intro M N hM hN
    rcases hs with rfl | rfl
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hB : ∀ M N : ℝ, s * M ≤ 0 → 1 / 4 ≤ s * N →
      n21_a_Bd x u (n37_hK x θ u) Q (C / (1 - Real.exp (-(z9_lam x * (1 / 4))))) M N := by
    intro M N hM hN
    refine n37_hK_Bd hκ (hG M N (by linarith) (by linarith)) (n37_one_add_w_lower hx ?_)
    have : |s * N| = |N| := by rw [abs_mul, hsa, one_mul]
    rw [← this]; exact hN.trans (le_abs_self _)
  have hN0 : ∀ N : ℝ, 0 < s * N → N ≠ 0 := fun N h h0 ↦ by rw [h0, mul_zero] at h; linarith
  have e4 : 0 + 1 / 4 * s = s / 4 := by ring
  have T := n21_a_ray_translate (x := x) (u := u) (f := n37_hK x θ u) hQ
    (div_pos hC hκ) (ν₀ := 0) (m := m) (n := n) (τ := s) (h := 1 / 4) hk (by norm_num)
    (fun a ha c hc ↦ by
      have h1 : s * (m * a + 0) ≤ 0 := by nlinarith [mul_nonneg ha (neg_nonneg.2 hm.le)]
      have h2 : s * (n * a + (0 + c * s)) = s * n * a + c := by linear_combination c * hss
      have h3 : 0 ≤ s * n * a := mul_nonneg hn.le ha
      refine n37_differentiableAt_hK hx u (hG' _ _ h1 (by rw [h2]; linarith [hc.1])) ?_
      by_cases ha0 : a = 0
      · refine n37_one_add_w_ne_zero hx (Or.inr ?_)
        rw [ha0, mul_zero, zero_add, zero_sub]
        constructor <;> linarith
      · refine n37_one_add_w_ne_zero hx (Or.inl (hN0 _ ?_))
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
  have R := n21_a_ray_rotate hx (u := u) (f := n37_hK x θ u) hQ (div_pos hC hκ)
    (ν₀ := s / 4) (m := m) (n := n) (σ := -s) (by linarith) (by linarith) (by linarith) hk
    (fun M N hM hN ↦ by
      have h1 : s * M ≤ 0 := by linarith
      have h2 : 1 / 4 ≤ s * N := by nlinarith
      exact n37_differentiableAt_hK hx u (hG' _ _ h1 (by linarith))
        (n37_one_add_w_ne_zero hx (Or.inl (hN0 _ (by linarith)))))
    (fun M N hM hN ↦ hB M N (by linarith) (by nlinarith))
  obtain ⟨-, i1, eR⟩ := R
  exact ⟨i0, i1, by rw [eT, eR]⟩

/-- The rays `i·s/(4b) + t·ibℝ₊` of `G_u/(1 + w/W)` (`s, t = ±1`) are integrable. -/
lemma n37_hK_rayI (hx : 0 < x.im) (u : ℂ) {s t : ℝ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    n21_a_rayI (n37_hK x θ u) (z9_pt x 0 (s / 4)) (z9_pt x t 0) := by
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
    exact (n37_differentiableAt_hK hx u (Or.inr hs4')
      (n37_one_add_w_ne_zero hx (Or.inl hs4))).continuousAt
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [zero_mul, zero_add]
    refine n37_hK_Bd hκ (hG _ _ ?_ hts) (n37_one_add_w_lower hx hs4a)
    have : t * (t * r + 0) = r := by linear_combination r * htt
    rw [this]; exact hr

/-- Segments on the line `M = 0` add up. -/
lemma n37_hK_seg (hx : 0 < x.im) (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ) (a c : ℝ) :
    segInt (n37_hK x θ u) 0 (z9_pt x 0 a) +
        segInt (n37_hK x θ u) (z9_pt x 0 a) (z9_pt x 0 c) =
      segInt (n37_hK x θ u) 0 (z9_pt x 0 c) := by
  have h := segInt_quad (h := n37_hK x θ u) (P₀ := 0) (P₁ := z9_pt x 0 a)
    (P₂ := z9_pt x 0 c) (P₃ := z9_pt x 0 c) (fun p _ ↦ by
      have e : quadPatch 0 (z9_pt x 0 a) (z9_pt x 0 c) (z9_pt x 0 c) p =
          z9_pt x 0 (p.1 * (1 - p.2) * a + p.2 * c) := by
        simp only [quadPatch, z9_pt]; push_cast; ring
      rw [e]
      exact n37_differentiableAt_hK hx u (Or.inl (by norm_num))
        (n37_one_add_w_ne_zero hx (Or.inr ⟨by linarith, by linarith⟩)))
  rw [segInt_self, add_zero] at h
  exact h

/-- The line integral of `G_u/(1 + w/W)` over `{i(Mb + ν/b)}` in the direction `−ib`. -/
def n37_LK (x : ℂ) (θ : ℝ) (u : ℂ) (ν : ℝ) : ℂ :=
  n21_a_ray (n37_hK x θ u) (z9_pt x 0 ν) (z9_pt x (-1) 0) -
    n21_a_ray (n37_hK x θ u) (z9_pt x 0 ν) (z9_pt x 1 0)

/-- **The twisted kernel integral on the Z-shaped contour** (as `n21_a_J_Z`). -/
lemma n37_J_Z (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x))
    (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (u : ℂ) :
    n37_JW x θ δ u = segInt (n37_hK x θ u) 0 (z9_pt x 0 (1 / 4)) +
        n21_a_ray (n37_hK x θ u) (z9_pt x 0 (1 / 4)) (z9_pt x (-1) 0) -
        (segInt (n37_hK x θ u) 0 (z9_pt x 0 (-1 / 4)) +
          n21_a_ray (n37_hK x θ u) (z9_pt x 0 (-1 / 4)) (z9_pt x 1 0)) := by
  obtain ⟨m, n, hd, hm, hn, hk⟩ := n21_a_dir hx hδ hδ'
  obtain ⟨i1, -, e1⟩ := n37_hK_Z hx hθ1 hθ2 u (s := 1) (m := m) (n := n) (Or.inl rfl)
    (by linarith) (by linarith) hk
  obtain ⟨i2, -, e2⟩ := n37_hK_Z hx hθ1 hθ2 u (s := -1) (m := -m) (n := -n) (Or.inr rfl)
    (by linarith) (by linarith) (by rw [neg_sq, neg_sq]; exact hk)
  rw [neg_neg] at e2
  rw [← z9_neg_pt, ← hd] at i2 e2
  rw [← hd] at i1 e1
  obtain ⟨-, he⟩ := n21_a_line_of_rays i1 i2
  have hJ : n37_JW x θ δ u =
      ∫ r : ℝ, n37_hK x θ u (0 + r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
    rw [n37_JW]
    refine integral_congr_ae ?_
    filter_upwards [n21_a_ae_line hx u 0 (cexp (-(δ * I))) (exp_ne_zero _)] with r hr
    simp only [zero_add] at hr ⊢
    rw [n37_hK, hr, n37_w_div hx]
  rw [hJ, he, e1, e2]

end MockTheta.N37
