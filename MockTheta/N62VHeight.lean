module

public import MockTheta.N62VDefs
import Mathlib.Tactic

/-!
# v22 Theorem 13 (b): condition (L1) on the tilted contour `C′` at complex `x`

At `r₀ = n46_r0 a`, `η₀ = n46_eta0 a` (the growing saddle `w₀ = n53_w0 a = r₀ + iη₀`) and
`T = n53_vc_T a = Vol(a)/(4π²)` (the tilt of v252 §4), `γ = n62_v_ga a`:

* `n62_v_mem`: `γ(s) ∈ C′ = n53_vc_C a`;
* `n62_v_dist`: `|γ(s) − w₀| ≥ κ·|s|` for some `0 < κ ≤ 1`;
* `n62_v_L1`: for `x ≠ 0`, `0 ≤ Im x ≤ (Vol(a)/1800)·Re x`, `t = −2πix`:
  `Re((V(γ(s)) − V(w₀))·|t|/t) ≤ −c·min(s², |s|)`, from the (L1) inequality of v252 Theorem 280
  (`N53.n53_vc_theorem280_3`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54

/-- The contour `C′` at the growing saddle of `a`, with the tilt `T = Vol(a)/(4π²)`. -/
def n62_v_ga (a : ℝ) : ℝ → ℂ := n62_v_gam (n46_r0 a) (n46_eta0 a) (n53_vc_T a)

/-- Its derivative. -/
def n62_v_dga (a : ℝ) : ℝ → ℂ := n62_v_dgam (n46_r0 a) (n46_eta0 a) (n53_vc_T a)

lemma n62_v_uIcc {r₀ l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : r₀ * l ∈ uIcc 0 r₀ := by
  rcases le_total 0 r₀ with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith
  · rw [uIcc_of_ge h]; constructor <;> nlinarith

/-- `γ(s) ∈ C′`. -/
theorem n62_v_mem {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (s : ℝ) : n62_v_ga a s ∈ n53_vc_C a := by
  have hpi := Real.pi_pos
  have he0 := n53_vv_eta0_pos h0 h1
  have he1 := n53_vv_eta0_lt h0 h1
  have hT := (n53_vc_facts h0 h1).T0
  set r₀ := n46_r0 a
  set η₀ := n46_eta0 a
  set T := n53_vc_T a
  unfold n53_vc_C n62_v_ga
  rcases le_or_gt s (η₀ - 2 * π - 1) with c1 | c1
  · refine Or.inl (Or.inl (Or.inl (Or.inl ⟨-(π * T) + (s - (η₀ - 2 * π - 1)), by linarith, ?_⟩)))
    rw [(n62_v_gam_C1 c1).1, n53_vc_vt]; push_cast; ring
  rcases le_or_gt s (η₀ - π - 1) with c2 | c2
  · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨η₀ - 1 - s, ⟨by linarith, by linarith⟩, ?_⟩)))
    rw [(n62_v_gam_C2 c1 c2).1, n53_vc_vt]
  rcases le_or_gt s (η₀ - π) with c3 | c3
  · refine Or.inl (Or.inl (Or.inr ⟨r₀ * (s - (η₀ - π - 1)),
      n62_v_uIcc (by linarith) (by linarith), ?_⟩))
    rw [(n62_v_gam_C3 c2 c3).1, n53_vc_vt]; ring
  rcases le_or_gt s η₀ with c4 | c4
  · refine Or.inl (Or.inr ⟨η₀ - s, ⟨by linarith, by linarith⟩, ?_⟩)
    rw [(n62_v_gam_C4 c3 c4).1, n53_vc_vt]
  · refine Or.inr ⟨r₀ + (s - η₀), by linarith, ?_⟩
    rw [(n62_v_gam_C5 c4).1]; push_cast; ring

lemma n62_v_re_le_dist (a x y : ℝ) : |x - n46_r0 a| ≤ ‖n53_vc_vt x y - n53_w0 a‖ := by
  rw [← n53_vc_vt_w0]
  refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
  simp [n53_vc_vt]

/-- **The parameter is comparable with the distance to the saddle**: `κ|s| ≤ |γ(s) − w₀|`. -/
theorem n62_v_dist {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ κ > 0, κ ≤ 1 ∧ ∀ s : ℝ, κ * |s| ≤ ‖n62_v_ga a s - n53_w0 a‖ := by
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
  refine ⟨1 / K, by positivity, by rw [div_le_one (by linarith)]; linarith, fun s ↦ ?_⟩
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

/-- `V = n51_gV a` agrees with `N53.n53_V a`. -/
lemma n62_v_V_eq (a : ℝ) (w : ℂ) : n51_gV a w = n53_V a w := by
  simp only [n51_gV, n53_V, n53_Va]; push_cast; ring

/-- The root `W` is `n46_W a`, so `Log W = n53_w0 a`. -/
lemma n62_v_W_eq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) : Complex.log W = n53_w0 a := by
  rw [n53_w0, n46_W_unique h0 h1 (by rw [hW]; ring_nf) hWi]

/-- **(L1) on `C′` for complex `t`**, in the form of Laplace's lemma: for `x ≠ 0` with
`0 ≤ Im x ≤ (Vol(a)/1800)·Re x`, `Re((V(γ(s)) − V(w₀))·|t|/t) ≤ −c·min(s², |s|)`. -/
theorem n62_v_L1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ c > 0, ∀ x : ℂ, x ≠ 0 → 0 ≤ x.im → x.im ≤ n53_Vol a / 1800 * x.re → ∀ s : ℝ,
      ((n51_gV a (n62_v_ga a s) - n51_gV a (n53_w0 a)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(c * min (s ^ 2) |s|) := by
  obtain ⟨κ, hκ, hκ1, hdist⟩ := n62_v_dist h0 h1
  have hV := (n53_vc_facts h0 h1).V0
  obtain ⟨-, hL, -⟩ := n53_vc_theorem280_3 h0 h1
  refine ⟨n53_Vol a / 72 * κ ^ 2 / 2, by positivity, fun x hx0 hxi hτ s ↦ ?_⟩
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
  -- `m(γ(s)) ≥ κ²·min(s², |s|)`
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

end MockTheta.N62
