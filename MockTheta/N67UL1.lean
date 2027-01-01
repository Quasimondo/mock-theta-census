module

public import MockTheta.N62VMain
public import MockTheta.N56U2
import Mathlib.Tactic

/-!
# v22 Theorem 13 (b) locally uniformly in `a`: the constants of (L1) and (L2) on `C′`

Notation of `N62VHeight`: `r₀ = n46_r0 a`, `η₀ = n46_eta0 a`, `w₀ = n53_w0 a`,
`T = n53_vc_T a = Vol(a)/(4π²)`, the tilted contour `γ = n62_v_ga a` of v22 §3.
The fixed-`a` statements `N62.n62_v_dist`, `N62.n62_v_L1`, `N62.n62_v_near` give their
constants only existentially; here they are redone with explicit constants:

* `n67_u_dist`: `|γ(s) − w₀| ≥ |s|/K(a)`, `K(a) = 2 + (|r₀| + πT + 2π + 2)/(π − η₀)`;
* `n67_u_L1`: (L1) on `C′` with `c = Vol(a)/72·κ²/2` for every `0 < κ ≤ 1` with
  `κ|s| ≤ |γ(s) − w₀|`;
* `n67_u_near`: Lemma B (ii) near the saddle with one constant for all `a` with
  `(π − η₀)/2 ≥ ε`;
* `n67_u_vol_unif`: `Vol(a) ≥ m > 0` on `[a₁, a₂] ⊂ (0, 1)` (compactness).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N67

open MockTheta.V189 MockTheta.Z9 MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.N53
  MockTheta.N54 MockTheta.N62 QSeries.Analytic

/-- **The parameter against the distance to the saddle, explicitly**:
`|s|/K(a) ≤ |γ(s) − w₀|` with `K(a) = 2 + (|r₀| + πT + 2π + 2)/(π − η₀)`
(the proof of `N62.n62_v_dist`). -/
theorem n67_u_dist {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (s : ℝ) :
    1 / (2 + (|n46_r0 a| + π * n53_vc_T a + 2 * π + 2) / (π - n46_eta0 a)) * |s| ≤
      ‖n62_v_ga a s - n53_w0 a‖ := by
  have hpi := Real.pi_pos
  have he0 := n53_vv_eta0_pos h0 h1
  have he1 := n53_vv_eta0_lt h0 h1
  have hT := (n53_vc_facts h0 h1).T0
  set r₀ := n46_r0 a
  set η₀ := n46_eta0 a
  set T := n53_vc_T a
  set g := π - η₀ with hg
  have hg0 : 0 < g := by linarith
  set K := 2 + (|r₀| + π * T + 2 * π + 2) / g with hK
  have hQ : 0 ≤ (|r₀| + π * T + 2 * π + 2) / g := by positivity
  have hK1 : 2 ≤ K := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  set d := ‖n62_v_ga a s - n53_w0 a‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hQd : ∀ M : ℝ, M ≤ |r₀| + π * T + 2 * π + 2 → g ≤ d → M ≤ (K - 2) * d := by
    intro M hM hgd
    have : (K - 2) * d = (|r₀| + π * T + 2 * π + 2) / g * d := by rw [hK]; ring
    rw [this]
    have h2 : (|r₀| + π * T + 2 * π + 2) / g * g = |r₀| + π * T + 2 * π + 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hgd hQ]
  unfold n62_v_ga at hd
  rcases le_or_gt s (η₀ - 2 * π - 1) with c1 | c1
  · rw [(n62_v_gam_C1 c1).1,
      show ((-(π * T) + (s - (η₀ - 2 * π - 1)) : ℝ) : ℂ) + 2 * π * I =
        n53_vc_vt (-(π * T) + (s - (η₀ - 2 * π - 1))) (2 * π) by rw [n53_vc_vt]; push_cast; ring]
      at hd
    have hr := n62_v_re_le_dist a (-(π * T) + (s - (η₀ - 2 * π - 1))) (2 * π)
    have hi := n53_vc_im_le_dist a (-(π * T) + (s - (η₀ - 2 * π - 1))) (2 * π)
    rw [← hd] at hr hi
    rw [abs_of_pos (by linarith)] at hi
    have hr' := (neg_abs_le _).trans hr
    have hra := neg_abs_le r₀
    have hq := hQd (|r₀| + π * T + 2 * π + 2) le_rfl (by linarith)
    rw [abs_of_neg (by linarith)]
    have : -(-(π * T) + (s - (η₀ - 2 * π - 1)) - r₀) ≤ d := by
      linarith [neg_le_abs (-(π * T) + (s - (η₀ - 2 * π - 1)) - r₀)]
    nlinarith
  rcases le_or_gt s (η₀ - π) with c3 | c3
  · have hi : g ≤ d := by
      rcases le_or_gt s (η₀ - π - 1) with c2 | c2
      · rw [(n62_v_gam_C2 c1 c2).1, show ((-((η₀ - 1 - s - π) * T) : ℝ) : ℂ) +
          ((η₀ - 1 - s : ℝ) : ℂ) * I = n53_vc_vt (-((η₀ - 1 - s - π) * T)) (η₀ - 1 - s) from rfl]
          at hd
        have := n53_vc_im_le_dist a (-((η₀ - 1 - s - π) * T)) (η₀ - 1 - s)
        rw [← hd, abs_of_pos (by linarith)] at this
        linarith
      · rw [(n62_v_gam_C3 c2 c3).1, show π * I + ((r₀ * (s - (η₀ - π - 1)) : ℝ) : ℂ) =
          n53_vc_vt (r₀ * (s - (η₀ - π - 1))) π by rw [n53_vc_vt]; ring] at hd
        have := n53_vc_im_le_dist a (r₀ * (s - (η₀ - π - 1))) π
        rw [← hd, abs_of_pos (by linarith)] at this
        linarith
    have hs : |s| ≤ 2 * π + 2 := by rw [abs_le]; constructor <;> linarith
    have hq := hQd (2 * π + 2) (by linarith [abs_nonneg r₀, mul_pos hpi hT]) hi
    nlinarith
  rcases le_or_gt s η₀ with c4 | c4
  · rw [(n62_v_gam_C4 c3 c4).1, show (r₀ : ℂ) + ((η₀ - s : ℝ) : ℂ) * I =
      n53_vc_vt r₀ (η₀ - s) from rfl, n53_vc_dist_vt,
      show η₀ - s - n46_eta0 a = -s by ring, abs_neg] at hd
    rw [hd]
    nlinarith [abs_nonneg s]
  · rw [(n62_v_gam_C5 c4).1, show (r₀ : ℂ) + ((s - η₀ : ℝ) : ℂ) =
      n53_vc_vt (r₀ + (s - η₀)) 0 by rw [n53_vc_vt]; push_cast; ring] at hd
    have hr := n62_v_re_le_dist a (r₀ + (s - η₀)) 0
    have hi := n53_vc_im_le_dist a (r₀ + (s - η₀)) 0
    rw [← hd] at hr hi
    rw [show r₀ + (s - η₀) - n46_r0 a = s - η₀ by ring, abs_of_pos (by linarith)] at hr
    rw [show (0 : ℝ) - n46_eta0 a = -η₀ by ring, abs_neg, abs_of_pos he0] at hi
    rw [abs_of_pos (by linarith)]
    nlinarith

/-- **(L1) on `C′` for complex `t` with an explicit constant**: if `0 < κ ≤ 1` and
`κ|s| ≤ |γ(s) − w₀|`, then for `x ≠ 0` with `0 ≤ Im x ≤ (Vol(a)/1800)·Re x`,
`Re((V(γ(s)) − V(w₀))·|t|/t) ≤ −(Vol(a)/72·κ²/2)·min(s², |s|)` (the proof of `N62.n62_v_L1`). -/
theorem n67_u_L1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hdist : ∀ s : ℝ, κ * |s| ≤ ‖n62_v_ga a s - n53_w0 a‖) :
    ∀ x : ℂ, x ≠ 0 → 0 ≤ x.im → x.im ≤ n53_Vol a / 1800 * x.re → ∀ s : ℝ,
      ((n51_gV a (n62_v_ga a s) - n51_gV a (n53_w0 a)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(n53_Vol a / 72 * κ ^ 2 / 2 * min (s ^ 2) |s|) := by
  have hV := (n53_vc_facts h0 h1).V0
  obtain ⟨-, hL, -⟩ := n53_vc_theorem280_3 h0 h1
  intro x hx0 hxi hτ s
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hre : 0 < x.re := by
    rcases lt_or_eq_of_le hxi with h | h
    · nlinarith
    · rcases lt_or_eq_of_le (show 0 ≤ x.re by nlinarith) with h' | h'
      · exact h'
      · exact absurd (Complex.ext h'.symm h.symm) hx0
  have hnx : ‖x‖ ≤ 2 * x.re := by
    have := Complex.norm_le_abs_re_add_abs_im x
    rw [abs_of_pos hre, abs_of_nonneg hxi] at this
    have hV1 : n53_Vol a / 1800 ≤ 1 := by linarith [(n53_vc_facts h0 h1).V1]
    nlinarith [mul_le_mul_of_nonneg_right hV1 hre.le]
  have hm : κ ^ 2 * min (s ^ 2) |s| ≤ n53_vc_m a (n62_v_ga a s) := by
    refine le_trans ?_ (n53_vc_m_ge a _ (by positivity) (hdist s))
    refine le_min ?_ ?_
    · nlinarith [min_le_left (s ^ 2) |s|, sq_abs s]
    · have := min_le_right (s ^ 2) |s|
      nlinarith [abs_nonneg s, mul_le_mul_of_nonneg_left hκ1 (abs_nonneg s)]
  have hτ' := hL (x.im / x.re) (div_nonneg hxi hre.le) (by rwa [div_le_iff₀ hre])
    _ (n62_v_mem h0 h1 s)
  simp only [n53_vc_D, n53_vc_R, n53_Vol] at hτ'
  set z := n51_gV a (n62_v_ga a s) - n51_gV a (n53_w0 a)
  have hz1 : z.im = (n53_V a (n62_v_ga a s)).im - (n53_V a (n53_w0 a)).im := by
    simp only [z, sub_im, n62_v_V_eq]
  have hz2 : z.re = (n53_V a (n62_v_ga a s)).re - (n53_V a (n53_w0 a)).re := by
    simp only [z, sub_re, n62_v_V_eq]
  rw [n54_s_u hx0]
  have e2 : (z * ((x.im + x.re * I) / ((‖x‖ : ℝ) : ℂ))).re =
      (x.im * z.re - x.re * z.im) / ‖x‖ := by
    rw [mul_div_assoc', Complex.div_ofReal_re]
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    ring
  rw [e2, div_le_iff₀ hn]
  set c0 := n53_Vol a / 72 * κ ^ 2
  have hc0 : 0 ≤ c0 := by positivity
  have hmm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
  have hz : x.im * z.re - x.re * z.im ≤ -(c0 * min (s ^ 2) |s|) * x.re := by
    have h3 : -z.im + x.im / x.re * z.re ≤ -(c0 * min (s ^ 2) |s|) := by
      rw [hz1, hz2]
      have : 1 / 72 * n53_Vol a * (κ ^ 2 * min (s ^ 2) |s|) ≤
          1 / 72 * n53_Vol a * n53_vc_m a (n62_v_ga a s) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      have e : c0 * min (s ^ 2) |s| = 1 / 72 * n53_Vol a * (κ ^ 2 * min (s ^ 2) |s|) := by
        simp only [c0]; ring
      rw [e]; simp only [n53_Vol] at this ⊢; linarith
    have h2 := mul_le_mul_of_nonneg_left h3 hre.le
    have h4 : x.re * (x.im / x.re * z.re) = x.im * z.re := by field_simp
    rw [mul_add, h4] at h2
    linarith
  have e3 : n53_Vol a / 72 * κ ^ 2 / 2 = c0 / 2 := rfl
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left hnx (mul_nonneg hc0 hmm)]

/-- **(L2) near the saddle with one constant** (Lemma B (ii)): for `ε > 0` there is `C` with
`|F(γ(s)) − e^{V(γ(s))/t}| ≤ C|t|·|e^{V(γ(s))/t}|` for every `a` with `ε ≤ (π − η₀)/2` and
`|s| ≤ min(η₀, π − η₀)/2` (the proof of `N62.n62_v_near`). -/
theorem n67_u_near {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ a : ℝ, 0 < a → a < 1 → ε ≤ (π - n46_eta0 a) / 2 →
      ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → ‖x‖ ≤ 2 * x.re → ∀ s : ℝ,
      |s| ≤ min (n46_eta0 a) (π - n46_eta0 a) / 2 →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s) -
          cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x))‖ ≤
        C * ‖(-2 * π * I * x : ℂ)‖ * ‖cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hB⟩ := n49_lemmaB_ii_cone hε
  refine ⟨C, hC, fun a h0 h1 hεa x hx0 hx hcone s hs ↦ ?_⟩
  have he0 := n53_vv_eta0_pos h0 h1
  have he1 := n53_vv_eta0_lt h0 h1
  set η₀ := n46_eta0 a
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hm1 := min_le_left η₀ (π - η₀)
  have hm2 := min_le_right η₀ (π - η₀)
  have hs1 : |s| ≤ η₀ := by linarith [abs_nonneg s, min_le_left η₀ (π - η₀)]
  have hs2 : |s| < π - η₀ := by
    have : 0 < min η₀ (π - η₀) := lt_min he0 (by linarith)
    linarith
  unfold n62_v_ga
  rw [(n62_v_gam_near hs1 hs2).1]
  set w := (n46_r0 a : ℂ) + (η₀ : ℂ) * I - I * s
  have hwim : w.im = η₀ - s := by simp [w]
  rw [abs_le] at hs
  have hw1 : -π < w.im := by rw [hwim]; linarith
  have hw2 : w.im ≤ π := by rw [hwim]; linarith
  have hw3 : |w.im| ≤ π - ε := by rw [hwim, abs_le]; constructor <;> linarith
  set t : ℂ := -2 * π * I * x
  rw [n62_v_F_strip_eq hxr hcx a hw1 hw2, ← n62_v_expV, ← mul_sub, norm_mul,
    norm_mul (cexp _)]
  have := hB x hx0 hx hcone w hw3
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / t)‖ *
        (C * ‖t‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by gcongr
    _ = _ := by ring

/-- `Vol(a) ≥ m > 0` for all `a ∈ [a₁, a₂] ⊂ (0, 1)` (continuity and compactness). -/
theorem n67_u_vol_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ a ∈ Icc a₁ a₂, m ≤ n53_Vol a := by
  rcases lt_or_ge a₂ a₁ with h | h12
  · exact ⟨1, one_pos, fun a ha ↦ absurd (ha.1.trans ha.2) (not_le.2 h)⟩
  have hc : ContinuousOn n53_Vol (Icc a₁ a₂) := fun a ha ↦
    (n53_vv_hasDerivAt_Vol (by linarith [ha.1])
      (by linarith [ha.2])).continuousAt.continuousWithinAt
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h12) hc
  exact ⟨n53_Vol a₀, n53_vv_Vol_pos (by linarith [ha₀.1]) (by linarith [ha₀.2]),
    fun a ha ↦ hmin ha⟩

end MockTheta.N67
