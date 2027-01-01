module

public import MockTheta.N77P9Q2
import Mathlib.Tactic

/-!
# v279 Lemma P383: the five-piece contour for `0 < a ≤ 0.14` and all `0 ≤ ε < 90°`

`n77_p9_C383 a ε = C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅` with `C₁ = {r + 2πi : r ≤ −π tan ε}`,
`C₂ = {iπ + iue^{iε} : 0 ≤ u ≤ π/cos ε}`, `C₃ = {r + iπ : 0 ≤ r ≤ r_top}`,
`C₄ = {w₀ + sd : −2η₀ ≤ s ≤ 2(π − η₀)}` (`d = e^{i·150°}`), `C₅ = {r : r ≥ r_bot}`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N46 MockTheta.N49 MockTheta.N53 MockTheta.N62 MockTheta.N76

/-- `r_top = r₀ − √3(π − η₀)`. -/
def n77_p9_rtop (a : ℝ) : ℝ := n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a)

/-- `r_bot = r₀ + √3η₀`. -/
def n77_p9_rbot (a : ℝ) : ℝ := n46_r0 a + Real.sqrt 3 * n46_eta0 a

/-- The five-piece contour `C_{a,ε}` of Lemma P383. -/
def n77_p9_C383 (a ε : ℝ) : Set ℂ :=
  {w | ∃ r : ℝ, r ≤ -(π * Real.tan ε) ∧ w = n53_vc_vt r (2 * π)} ∪
  {w | ∃ u ∈ Icc 0 (π / Real.cos ε), w = I * π + u * I * cexp (ε * I)} ∪
  {w | ∃ r ∈ Icc 0 (n77_p9_rtop a), w = n53_vc_vt r π} ∪
  {w | ∃ s ∈ Icc (-(2 * n46_eta0 a)) (2 * (π - n46_eta0 a)), w = n77_p9_lp a s} ∪
  {w | ∃ r : ℝ, n77_p9_rbot a ≤ r ∧ w = r}

/-- From `Im D ≥ X` and `Re D ≤ −X` to `Im(e^{−iε}D) ≥ X` on `[0°, 90°]`. -/
lemma n77_p9_rotE {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 2) {D : ℂ} {X : ℝ} (hX : 0 ≤ X)
    (hi : X ≤ D.im) (hr : D.re ≤ -X) : X ≤ (cexp (-((ε : ℂ) * I)) * D).im := by
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hcs : 1 ≤ Real.cos ε + Real.sin ε := by
    have h := Real.cos_sq_add_sin_sq ε
    nlinarith [Real.cos_le_one ε, Real.sin_le_one ε]
  rw [n76_im_rot]
  nlinarith [mul_le_mul_of_nonneg_left hi hc, mul_le_mul_of_nonneg_left hr hs]

lemma n77_p9_rot_split (ε : ℝ) (A B C : ℂ) :
    (cexp (-((ε : ℂ) * I)) * (A - C)).im =
      (cexp (-((ε : ℂ) * I)) * (A - B)).im + (cexp (-((ε : ℂ) * I)) * (B - C)).im := by
  rw [show A - C = (A - B) + (B - C) by ring, mul_add, add_im]

lemma n77_p9_norm_of_sq {z : ℂ} {u : ℝ} (hu : 0 ≤ u) (h : ‖z‖ ^ 2 = u ^ 2) : ‖z‖ = u := by
  rw [← Real.sqrt_sq (norm_nonneg z), h, Real.sqrt_sq hu]

/-- The distance from a point of the ray of zeros to `iπ`. -/
lemma n77_p9_ray_dist (u ε : ℝ) (hu : 0 ≤ u) :
    ‖n53_vc_vt (-(u * Real.sin ε)) (π + u * Real.cos ε) - n53_vc_vt 0 π‖ = u := by
  apply n77_p9_norm_of_sq hu
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, n53_vc_vt_re, n53_vc_vt_im]
  have := Real.cos_sq_add_sin_sq ε
  nlinarith

/-- The saddle for `a ∈ [a₀, 0.14]`, in the form used below. -/
lemma n77_p9_small_facts {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 7 / 50) :
    0 < n77_p9_rtop a ∧ 5 ≤ n77_p9_rbot a ∧ π - 1 / 4 ≤ n46_eta0 a ∧ n46_eta0 a < π ∧
      ‖n53_vc_vt 0 π - n53_w0 a‖ ≤ 1 ∧ 0 ≤ n46_r0 a := by
  obtain ⟨hr1, hr2, he1, he2, ht, hb⟩ := n77_p9_w0_small h0 h1
  refine ⟨by unfold n77_p9_rtop; linarith, by unfold n77_p9_rbot; linarith, he1, he2, ?_,
    by linarith⟩
  have hd := n53_vc_dist_sq a 0 π
  have : ‖n53_vc_vt 0 π - n53_w0 a‖ ^ 2 ≤ 1 := by
    rw [hd]; nlinarith
  nlinarith [norm_nonneg (n53_vc_vt 0 π - n53_w0 a)]

/-- The top edge lies in the unit disc around `w₀`. -/
lemma n77_p9_C3_dist {a r : ℝ} (h0 : 0 < a) (h1 : a ≤ 7 / 50) (hr0 : 0 ≤ r)
    (hr1 : r ≤ n77_p9_rtop a) : ‖n53_vc_vt r π - n53_w0 a‖ ≤ 1 := by
  obtain ⟨hr1', hr2, he1, he2, -, -⟩ := n77_p9_w0_small h0 h1
  have hs := mul_nonneg (Real.sqrt_nonneg 3) (show 0 ≤ π - n46_eta0 a by linarith)
  have hrr : r ≤ n46_r0 a := by unfold n77_p9_rtop at hr1; linarith
  have h : ‖n53_vc_vt r π - n53_w0 a‖ ^ 2 ≤ 1 := by
    rw [n53_vc_dist_sq]
    have e1 : (r - n46_r0 a) ^ 2 ≤ 1 / 4 := by nlinarith
    have e2 : (π - n46_eta0 a) ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  nlinarith [norm_nonneg (n53_vc_vt r π - n53_w0 a)]

/-- `Re(e^{−iε}(r + iπ)) = r cos ε + π sin ε`. -/
lemma n77_p9_rot_re (ε r : ℝ) :
    (cexp (-((ε : ℂ) * I)) * ((r : ℂ) + π * I)).re = r * Real.cos ε + π * Real.sin ε := by
  rw [show -((ε : ℂ) * I) = ((-ε : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

/-- Arithmetic of the `C₁` case. -/
lemma n77_p9_arC1 {p κ c a0 a co si uU t m E : ℝ} (hpi : 3 < p) (hpi2 : p < 3.15)
    (hc0 : 0 ≤ c) (hcκ : c ≤ κ / 8)
    (hcp : c ≤ p * a0 / 8) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (ht : 0 ≤ t) (hm0 : 0 ≤ m)
    (hm : m ≤ t + (1 + uU)) (hu : uU * co = p) (hco : 0 < co) (hsi : 0 ≤ si)
    (hcs : co ^ 2 + si ^ 2 = 1) (ha : a0 ≤ a) (ha0 : 0 ≤ a0)
    (hE : κ + 2 * p * a * co * t + si * (uU ^ 2 / 2 + t ^ 2 / 2 - p ^ 2 / 3) ≤ E) :
    c * m ≤ E := by
  have hco1 : co ≤ 1 := by nlinarith
  have hsi1 : si ≤ 1 := by nlinarith
  have huU1 : p ≤ uU := by nlinarith
  have hq : 0 ≤ si * (uU ^ 2 / 2 + t ^ 2 / 2 - p ^ 2 / 3) :=
    mul_nonneg hsi (by nlinarith)
  rcases le_or_gt (1 / 2) co with hc2 | hc2
  · have huU2 : uU ≤ 2 * p := by nlinarith
    have h1 : p * a0 ≤ 2 * p * a * co := by
      have : a0 ≤ 2 * a * co := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ p by linarith)
      linarith
    have h2 : p * a0 * t ≤ 2 * p * a * co * t := mul_le_mul_of_nonneg_right h1 ht
    have h3 : c * m ≤ c * (t + 8) := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h4 : c * t ≤ p * a0 / 8 * t := mul_le_mul_of_nonneg_right hcp ht
    have h5 : 0 ≤ p * a0 * t := by positivity
    linarith
  · have hs2 : 1 / 2 ≤ si := by nlinarith
    have huU2 : 2 * p ≤ uU := by nlinarith
    have hb : 0 ≤ uU ^ 2 / 2 + t ^ 2 / 2 - p ^ 2 / 3 := by nlinarith
    have h3 : uU / 2 + t ^ 2 / 4 ≤ si * (uU ^ 2 / 2 + t ^ 2 / 2 - p ^ 2 / 3) := by
      have : uU / 2 + t ^ 2 / 4 ≤ 1 / 2 * (uU ^ 2 / 2 + t ^ 2 / 2 - p ^ 2 / 3) := by nlinarith
      nlinarith
    have h2a : 0 ≤ 2 * p * a * co * t := by
      have : 0 ≤ a := le_trans ha0 ha
      positivity
    have h6 : c * m ≤ κ / 8 * (t + (1 + uU)) :=
      mul_le_mul hcκ hm hm0 (by positivity)
    have h7 : κ / 8 * (t + (1 + uU)) ≤ κ + uU / 2 + t ^ 2 / 4 := by
      nlinarith [sq_nonneg (t / 2 - κ / 8)]
    linarith

/-- Arithmetic of the `C₂` case. -/
lemma n77_p9_arC2 {p κ c co si u m E : ℝ} (hpi : 3 < p) (hpi2 : p < 3.15)
    (hc0 : 0 ≤ c) (hcκ : c ≤ κ / 8)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hu : 0 ≤ u) (hm0 : 0 ≤ m) (hm : m ≤ 1 + u)
    (huc : u * co ≤ p) (hco : 0 < co) (hsi : 0 ≤ si) (hcs : co ^ 2 + si ^ 2 = 1)
    (hE : κ + u ^ 2 * si / 2 ≤ E) : c * m ≤ E := by
  have hq : 0 ≤ u ^ 2 * si := by positivity
  rcases le_or_gt (1 / 2) co with hc2 | hc2
  · have hu2 : u ≤ 2 * p := by nlinarith
    have h6 : c * m ≤ κ / 8 * 8 := mul_le_mul hcκ (by nlinarith) hm0 (by positivity)
    linarith
  · have hs2 : 1 / 2 ≤ si := by nlinarith
    have h6 : c * m ≤ κ / 8 * (1 + u) := mul_le_mul hcκ hm hm0 (by positivity)
    have h7 : κ / 8 * (1 + u) ≤ κ + u ^ 2 / 4 := by nlinarith [sq_nonneg (u / 2 - κ / 8)]
    have h8 : u ^ 2 / 4 ≤ u ^ 2 * si / 2 := by nlinarith [sq_nonneg u]
    linarith

/-- Arithmetic of the `C₅` case. -/
lemma n77_p9_arC5 {c m X η E : ℝ} (hc1 : c ≤ 1) (hm0 : 0 ≤ m)
    (hm : m ≤ X + 2 * η) (hX : 0 ≤ X) (hη : 2 ≤ η) (hE : (-(2 * η)) ^ 2 / 4 + 5 * X ≤ E) :
    c * m ≤ E := by
  have h1 : c * m ≤ 1 * (X + 2 * η) := mul_le_mul hc1 hm hm0 (by norm_num)
  nlinarith

/-- **Lemma P383 (2)** in the form of a lower bound at each point. -/
theorem n77_p9_P383_pt {a a0 : ℝ} (ha0 : 0 < a0) (ha1 : a0 ≤ a) (ha2 : a ≤ 7 / 50) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < π / 2) {w : ℂ} (hw : w ∈ n77_p9_C383 a ε) :
    min ((π - n46_eta0 a0) ^ 2) (π * a0) / 8 *
        min (‖w - n53_w0 a‖ ^ 2) ‖w - n53_w0 a‖ ≤
      (cexp (-((ε : ℂ) * I)) * (n53_V a w - n53_V a (n53_w0 a))).im := by
  have hpi := Real.pi_gt_three
  have h0 : 0 < a := by linarith
  have h1 : a < 1 := by linarith
  obtain ⟨htop, hbot, he1, he2, hiπ, hr0⟩ := n77_p9_small_facts h0 ha2
  have hP := n46_lemmaP342_1b
  have hea : n46_eta0 a ≤ n46_eta0 a0 :=
    hP.2.2.2.1.antitoneOn ⟨ha0, by linarith⟩ ⟨h0, h1⟩ ha1
  have he0' : n46_eta0 a0 < π := n53_vv_eta0_lt ha0 (by linarith)
  set κ := (π - n46_eta0 a) ^ 2 with hκ
  set κ0 := (π - n46_eta0 a0) ^ 2 with hκ0
  have hκ0κ : κ0 ≤ κ := by
    simp only [κ, κ0]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hκ1 : κ ≤ 1 / 16 := by simp only [κ]; nlinarith
  have hκ00 : 0 < κ0 := by simp only [κ0]; nlinarith
  set c := min κ0 (π * a0) / 8 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcκ : c ≤ κ / 8 := by
    have := min_le_left κ0 (π * a0); simp only [c]; linarith
  have hcπ : c ≤ π * a0 / 8 := by
    have := min_le_right κ0 (π * a0); simp only [c]; linarith
  set d := ‖w - n53_w0 a‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hmd : min (d ^ 2) d ≤ d := min_le_right _ _
  have hmd2 : min (d ^ 2) d ≤ d ^ 2 := min_le_left _ _
  have hm0 : 0 ≤ min (d ^ 2) d := le_min (by positivity) hd0
  have hcos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hsin : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
  have hcs := Real.cos_sq_add_sin_sq ε
  have htop' : 0 < n46_r0 a - Real.sqrt 3 * (π - n46_eta0 a) := htop
  -- the bound at `iπ` (the point `r = 0` of `C₃`)
  have hEiπ : κ ≤ (cexp (-((ε : ℂ) * I)) * (n53_V a (n53_vc_vt 0 π) - n53_V a (n53_w0 a))).im := by
    have h3 := n77_p9_C3 h0 h1 htop' le_rfl htop'.le
    exact n77_p9_rotE hε0 hε1.le (by positivity) h3.1 h3.2
  -- the ray of zeros
  have hray : ∀ u, 0 ≤ u → u * Real.cos ε ≤ π →
      κ + u ^ 2 * Real.sin ε / 2 ≤ (cexp (-((ε : ℂ) * I)) *
        (n53_V a (n53_vc_vt (-(u * Real.sin ε)) (π + u * Real.cos ε)) -
          n53_V a (n53_w0 a))).im ∧
      ‖n53_vc_vt (-(u * Real.sin ε)) (π + u * Real.cos ε) - n53_w0 a‖ ≤ 1 + u := by
    intro u hu huc
    refine ⟨?_, ?_⟩
    · rw [n77_p9_rot_split ε _ (n53_V a (n53_vc_vt 0 π))]
      have := n77_p9_C2 a hε0 hε1.le hu huc
      linarith
    · calc _ ≤ ‖n53_vc_vt (-(u * Real.sin ε)) (π + u * Real.cos ε) - n53_vc_vt 0 π‖ +
            ‖n53_vc_vt 0 π - n53_w0 a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ u + 1 := by rw [n77_p9_ray_dist u ε hu]; linarith
        _ = 1 + u := by ring
  rcases hw with ((((⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨r, hr, rfl⟩)
  · -- `C₁`
    set uU := π / Real.cos ε with huU
    have huUc : uU * Real.cos ε = π := by simp only [uU]; field_simp
    have hU : n53_vc_vt (-(uU * Real.sin ε)) (π + uU * Real.cos ε) =
        n53_vc_vt (-(π * Real.tan ε)) (2 * π) := by
      rw [huUc, Real.tan_eq_sin_div_cos]
      congr 1
      · simp only [uU]; field_simp
      · ring
    obtain ⟨hEU, hdU⟩ := hray uU (by positivity) huUc.le
    rw [hU] at hEU hdU
    have hC1 := n77_p9_C1 (a := a) hε0 hε1 hr
    set t := -(π * Real.tan ε) - r with ht
    have ht0 : 0 ≤ t := by linarith
    have hE : κ + 2 * π * a * Real.cos ε * t + Real.sin ε * (uU ^ 2 / 2 + t ^ 2 / 2 - π ^ 2 / 3)
        ≤ (cexp (-((ε : ℂ) * I)) * (n53_V a (n53_vc_vt r (2 * π)) - n53_V a (n53_w0 a))).im := by
      rw [n77_p9_rot_split ε _ (n53_V a (n53_vc_vt (-(π * Real.tan ε)) (2 * π)))]
      nlinarith
    have hdist : d ≤ t + (1 + uU) := by
      calc d ≤ ‖n53_vc_vt r (2 * π) - n53_vc_vt (-(π * Real.tan ε)) (2 * π)‖ +
            ‖n53_vc_vt (-(π * Real.tan ε)) (2 * π) - n53_w0 a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ t + (1 + uU) := by
          have : ‖n53_vc_vt r (2 * π) - n53_vc_vt (-(π * Real.tan ε)) (2 * π)‖ = t := by
            have e : n53_vc_vt r (2 * π) - n53_vc_vt (-(π * Real.tan ε)) (2 * π) =
                ((r - -(π * Real.tan ε) : ℝ) : ℂ) := by
              simp only [n53_vc_vt]; push_cast; ring
            rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
          linarith
    exact n77_p9_arC1 hpi Real.pi_lt_d2 hc0 hcκ hcπ (by positivity) hκ1 ht0 hm0
      (hmd.trans hdist) huUc hcos
      hsin hcs ha1 ha0.le hE
  · -- `C₂`
    obtain ⟨hu0, hu1⟩ := hu
    have huc : u * Real.cos ε ≤ π := by rwa [le_div_iff₀ hcos] at hu1
    rw [n77_p9_ray_eq] at hd ⊢
    obtain ⟨hE, hdist⟩ := hray u hu0 huc
    exact n77_p9_arC2 hpi Real.pi_lt_d2 hc0 hcκ (by positivity) hκ1 hu0 hm0
      (hmd.trans (by rw [hd]; exact hdist)) huc hcos
      hsin hcs hE
  · -- `C₃`
    obtain ⟨hr0', hr1⟩ := hr
    have h3 := n77_p9_C3 h0 h1 htop' hr0' hr1
    have hE := n77_p9_rotE hε0 hε1.le (by positivity) h3.1 h3.2
    have hd1 : d ≤ 1 := n77_p9_C3_dist h0 ha2 hr0' hr1
    calc c * min (d ^ 2) d ≤ κ * 1 := mul_le_mul (by linarith) (hmd.trans hd1) hm0 (by positivity)
      _ ≤ _ := by linarith
  · -- `C₄`
    obtain ⟨hs1, hs2⟩ := hs
    have h4 := n77_p9_C4 h0 h1 htop' hs1 hs2
    have hE := n77_p9_rotE hε0 hε1.le (by positivity) h4.1 h4.2
    have hds : d = |s| := n77_p9_lp_dist a s
    have hd2 : d ^ 2 = s ^ 2 := by rw [hds, sq_abs]
    calc c * min (d ^ 2) d ≤ 1 / 4 * s ^ 2 := by
          rw [← hd2]; exact mul_le_mul (by linarith) hmd2 hm0 (by norm_num)
      _ ≤ _ := by linarith
  · -- `C₅`
    have hbl : n77_p9_lp a (-(2 * n46_eta0 a)) = ((n77_p9_rbot a : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [n77_p9_lp_re, Complex.ofReal_re, n77_p9_rbot]; ring
      · rw [n77_p9_lp_im, Complex.ofReal_im]; ring
    have h4 := n77_p9_C4 h0 h1 htop' (s := -(2 * n46_eta0 a)) le_rfl (by linarith)
    rw [hbl] at h4
    have hE4 := n77_p9_rotE hε0 hε1.le (by positivity) h4.1 h4.2
    have hC5 := n77_p9_C5 (a := a) ha2 hε0 hε1.le hbot hr
    have hE : (-(2 * n46_eta0 a)) ^ 2 / 4 + 5 * (r - n77_p9_rbot a) ≤
        (cexp (-((ε : ℂ) * I)) * (n53_V a (r : ℂ) - n53_V a (n53_w0 a))).im := by
      rw [n77_p9_rot_split ε _ (n53_V a ((n77_p9_rbot a : ℝ) : ℂ))]
      linarith
    have hdist : d ≤ (r - n77_p9_rbot a) + 2 * n46_eta0 a := by
      calc d ≤ ‖(r : ℂ) - ((n77_p9_rbot a : ℝ) : ℂ)‖ +
            ‖((n77_p9_rbot a : ℝ) : ℂ) - n53_w0 a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = (r - n77_p9_rbot a) + 2 * n46_eta0 a := by
          have e1 : ‖(r : ℂ) - ((n77_p9_rbot a : ℝ) : ℂ)‖ = r - n77_p9_rbot a := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
          have e2 : ‖((n77_p9_rbot a : ℝ) : ℂ) - n53_w0 a‖ = 2 * n46_eta0 a := by
            rw [← hbl, n77_p9_lp_dist, abs_of_nonpos (by linarith [n53_vv_eta0_pos h0 h1])]
            ring
          rw [e1, e2]
    exact n77_p9_arC5 (hcκ.trans (by linarith)) hm0 (hmd.trans hdist) (by linarith)
      (by linarith) hE

/-- **Lemma P383** of v279. For `0 < a ≤ 0.14` and `0 ≤ ε < 90°`: (1) `r_top > 0` (here
`≥ 0.011`), `r_bot > 5.4`, the contour lies in `0 ≤ Im w ≤ 2π`, and every point with
`Im w > π` has `Re(e^{−iε}(w − iπ)) ≤ 0`; (2) for every `a₀ ∈ (0, 0.14]` there is `c > 0` with
`Im(e^{−iε}D(w)) ≥ c·min(|w − w₀|², |w − w₀|)` on `C_{a,ε}` for all `a ∈ [a₀, 0.14]`,
`ε ∈ [0°, 90°)`.

Scope: `V = n53_V a` (with the boundary value of `Li₂` from below on the cut, i.e. on `C₃` the
values on `Im w = π⁻`), `w₀ = n53_w0 a`, the contour `n77_p9_C383 a ε`. Deviations: part (1)
proves `r_top ≥ 0.011` in place of `r_top > 0.02` (the text's rounded bounds give only
`0.0207 − 0.0004`; the true value at `a = 0.14` is `0.0213`); the constant is
`c(a₀) = min((π − η₀(a₀))², πa₀)/8`; the proof of `C₄` is a direct comparison of second
derivatives with `Im(−d²V″) ≥ ½`, `Re(−d²V″) ≤ −½` (no `β/α ≤ 0.55`, no Möbius disc), and on
`C₂` the bound at `iπ` comes from `C₃` (no value of `Re D(iπ)` from Rogers' identity).
[formalises: v279 Lemma P383] -/
theorem n77_p9_lemmaP383 :
    (∀ a : ℝ, 0 < a → a ≤ 7 / 50 → ∀ ε : ℝ, 0 ≤ ε → ε < π / 2 →
      0.011 ≤ n77_p9_rtop a ∧ 5.4 < n77_p9_rbot a ∧
      (∀ w ∈ n77_p9_C383 a ε, 0 ≤ w.im ∧ w.im ≤ 2 * π) ∧
      (∀ w ∈ n77_p9_C383 a ε, π < w.im → (cexp (-((ε : ℂ) * I)) * (w - π * I)).re ≤ 0)) ∧
    (∀ a0 : ℝ, 0 < a0 → a0 ≤ 7 / 50 → ∃ c > 0, ∀ a ∈ Icc a0 (7 / 50), ∀ ε ∈ Ico 0 (π / 2),
      ∀ w ∈ n77_p9_C383 a ε, c * min (‖w - n53_w0 a‖ ^ 2) ‖w - n53_w0 a‖ ≤
        (cexp (-((ε : ℂ) * I)) * (n53_V a w - n53_V a (n53_w0 a))).im) := by
  refine ⟨fun a h0 h1 ε hε0 hε1 ↦ ?_, fun a0 h0 h1 ↦ ?_⟩
  · have hpi := Real.pi_gt_three
    obtain ⟨hr1, hr2, he1, he2, ht, hb⟩ := n77_p9_w0_small h0 h1
    have hη0 := n53_vv_eta0_pos h0 (by linarith)
    have hcos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
    have hsin : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
    refine ⟨ht, hb, fun w hw ↦ ?_, fun w hw hπ ↦ ?_⟩
    · rcases hw with
        ((((⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨r, hr, rfl⟩)
      · rw [n53_vc_vt_im]; constructor <;> linarith
      · have huc : u * Real.cos ε ≤ π := by rw [← le_div_iff₀ hcos]; exact hu.2
        rw [n77_p9_ray_eq, n53_vc_vt_im]
        constructor <;> nlinarith [hu.1]
      · rw [n53_vc_vt_im]; constructor <;> linarith
      · rw [n77_p9_lp_im]; constructor <;> linarith [hs.1, hs.2]
      · rw [Complex.ofReal_im]; constructor <;> linarith [Real.pi_pos]
    · rcases hw with
        ((((⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨r, hr, rfl⟩)
      · have e : n53_vc_vt r (2 * π) - π * I = (r : ℂ) + π * I := by
          rw [n53_vc_vt]; push_cast; ring
        rw [e, n77_p9_rot_re]
        have : r * Real.cos ε ≤ -(π * Real.sin ε) := by
          rw [Real.tan_eq_sin_div_cos] at hr
          have := mul_le_mul_of_nonneg_right hr hcos.le
          rw [neg_mul, mul_assoc, div_mul_cancel₀ _ hcos.ne'] at this; linarith
        linarith
      · have e : I * π + u * I * cexp (ε * I) - π * I = u * I * cexp (ε * I) := by ring
        rw [e, show cexp (-((ε : ℂ) * I)) * (u * I * cexp (ε * I)) = u * I *
          (cexp (-((ε : ℂ) * I)) * cexp (ε * I)) by ring, ← Complex.exp_add, neg_add_cancel,
          Complex.exp_zero]
        simp
      · rw [n53_vc_vt_im] at hπ; linarith
      · rw [n77_p9_lp_im] at hπ; linarith [hs.2]
      · simp at hπ; linarith
  · refine ⟨min ((π - n46_eta0 a0) ^ 2) (π * a0) / 8, ?_, fun a ha ε hε w hw ↦
      n77_p9_P383_pt h0 ha.1 ha.2 hε.1 hε.2 hw⟩
    have := n53_vv_eta0_lt h0 (by linarith)
    have : 0 < (π - n46_eta0 a0) ^ 2 := by nlinarith
    have : 0 < π * a0 := by positivity
    positivity

end MockTheta.N77
