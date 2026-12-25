module

public import MockTheta.N77CBox
import Mathlib.Tactic

/-!
# The box check with Euclidean bounds for the offsets (`n77_c_box2`)

`n77_c_box2` is `n77_c_box` with the shape check `|c| ≤ 10` on the offsets of the polyline in the
Euclidean form `re² + im² ≤ 100·Q²` (`n77_c_shapeOK2`) in place of `|re| + |im| ≤ 10·Q`: the
window `[30°, 60°]` of Lemma P364 (b) needs a left corner `w₀ + c₄` with `|c₄| ≈ 8.1` but
`|Re c₄| + |Im c₄| ≈ 11`. `n77_c_box2_spec`: the soundness, the proof of `n77_c_box_spec`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The shape checks on the offsets (Euclidean norms) and on the ball `B0` of `w₀`. -/
def n77_c_shapeOK2 (cf : n77_c_Cfg) (B0 : CBall) : Bool :=
  decide (0 < cf.Q ∧ 0 < cf.dn ∧ cf.dr ^ 2 + cf.di ^ 2 = cf.dn ^ 2 ∧ cf.dr ≤ 0 ∧ 0 ≤ cf.di ∧
    0 < cf.m ∧ cf.Q ≤ 50 * cf.m * cf.dn ∧
    (cf.m * cf.dr) ^ 2 + (cf.m * cf.di) ^ 2 ≤ 100 * cf.Q ^ 2 ∧
    cf.c2.1 ^ 2 + cf.c2.2 ^ 2 ≤ 100 * cf.Q ^ 2 ∧ cf.c3.1 ^ 2 + cf.c3.2 ^ 2 ≤ 100 * cf.Q ^ 2 ∧
    cf.c4.1 ^ 2 + cf.c4.2 ^ 2 ≤ 100 * cf.Q ^ 2 ∧ cf.l2.1 ^ 2 + cf.l2.2 ^ 2 ≤ 100 * cf.Q ^ 2 ∧
    n77_c_nUp B0 ≤ 10 * S ∧ 25 * (nab B0.im + B0.rad) ≤ 25 * n77_c_piLo - 2 * S ∧
    0 < cf.x0 ∧ cf.x0 < cf.x1 ∧ cf.x1 < S)

/-- The check of one box given `B0` and `V0` (with `n77_c_shapeOK2`). -/
def n77_c_boxT2 (P : n77_c_Par) (cf : n77_c_Cfg) (B0 V0 : CBall) : Bool :=
  n77_c_shapeOK2 cf B0 && n77_c_rayOK P cf B0 && (n77_c_v2B B0).isSome &&
    n77_c_listOK cf.Nc cf.kc && n77_c_listOK cf.Nc cf.kd && n77_c_listOK cf.N2 cf.k2 &&
    n77_c_listOK cf.N3 cf.k3 && n77_c_listOK cf.N4 cf.k4 && n77_c_listOK cf.Nl cf.kl &&
    n77_c_tail P cf (n77_c_cx cf B0 V0)

/-- The check of one box as an option (`none` if `w₀` or `V(z*)` cannot be enclosed). -/
def n77_c_boxO2 (P : n77_c_Par) (cf : n77_c_Cfg) : Option Bool :=
  (n77_c_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_c_vB P.N ⟨(cf.x0 + cf.x1) / 2, 0, 0⟩ ⟨B0.re, B0.im, 0⟩).map fun V0 ↦
      n77_c_boxT2 P cf B0 V0

/-- **The check of one box** with `n77_c_shapeOK2`. -/
def n77_c_box2 (P : n77_c_Par) (cf : n77_c_Cfg) : Bool := (n77_c_boxO2 P cf).getD false

lemma n77_c_ov_le10E {Q : ℤ} (hQ : 0 < Q) {A : ℤ × ℤ} (h : A.1 ^ 2 + A.2 ^ 2 ≤ 100 * Q ^ 2) :
    ‖n77_c_ov Q A‖ ≤ 10 := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h' : ((A.1 : ℝ)) ^ 2 + ((A.2 : ℝ)) ^ 2 ≤ 100 * (Q : ℝ) ^ 2 := by exact_mod_cast h
  have h2 : ‖n77_c_ov Q A‖ ^ 2 ≤ 10 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, n77_c_ov, n77_c_qv_re, n77_c_qv_im,
      div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2

/-- **Soundness of `n77_c_box2`.** -/
theorem n77_c_box2_spec {P : n77_c_Par} {cf : n77_c_Cfg} (h : n77_c_box2 P cf = true) {εm : ℝ}
    {u1 u2 : ℂ} (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (he : Mem (cexp (-((εm : ℂ) * I))) P.eB)
    {a : ℝ} (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) :
    |(Complex.log (n46_W a)).im| ≤ π - 2 / 25 ∧ ∃ n j : ℕ, ∃ p : ℕ → ℂ, ∃ d : ℂ,
      n76_h_shape (n46_W a) d n j p ∧
      ∀ w, n76_h_onC n p w → n77_c_Pt P a εm (Complex.log (n46_W a)) u1 u2 w := by
  unfold n77_c_box2 at h
  obtain ⟨b, hb, rfl⟩ : ∃ b, n77_c_boxO2 P cf = some b ∧ b = true := by
    cases hO : n77_c_boxO2 P cf with
    | none => rw [hO] at h; exact absurd h (by decide)
    | some b => rw [hO] at h; exact ⟨b, rfl, h⟩
  obtain ⟨B0, hB0, hb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨V0, hV0, h⟩ := Option.map_eq_some_iff.1 hb
  unfold n77_c_boxT2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh, hray⟩, hv2⟩, hlc⟩, hld⟩, hl2⟩, hl3⟩, hl4⟩, hll⟩, hrest⟩ := h
  unfold n77_c_tail at hrest
  split at hrest
  swap
  · exact absurd hrest (by simp)
  rename_i Gu Gd hGu hGd
  unfold n77_c_tail1 at hrest
  split at hrest
  swap
  · exact absurd hrest (by simp)
  rename_i Lu Ld hLu hLd
  unfold n77_c_tail2 at hrest
  split at hrest
  swap
  · exact absurd hrest (by simp)
  rename_i su sd hsu hsd
  simp only [n77_c_tail3, decide_eq_true_eq] at hrest
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hrest
  -- the shape and ray checks
  simp only [n77_c_shapeOK2, decide_eq_true_eq] at hsh
  obtain ⟨hQ, hdn, hpy, hdr, hdi, hm, hQm, hn1b, hn2b, hn3b, hn4b, hnlb, hB0n, hB0i, hx0, hx01,
    hx1⟩ := hsh
  simp only [n77_c_rayOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hray
  obtain ⟨⟨hC4re, hC4rate, hC4i0, hC4i1, hC4h, hc4i, hL2re, hL2i0, hL2i1, hl2i, hx1r, hn1, hd1,
    hn2, hd2, heB, hu1r, hu1i, hu2r, hu2i⟩, hC4geo⟩ := hray
  have hS := S_pos
  -- `a`, `w₀`
  have hapos : 0 < a := by
    have : (0 : ℝ) < cf.x0 := by exact_mod_cast hx0
    exact lt_of_mul_lt_mul_right (show 0 * (S : ℝ) < a * S by linarith) hS.le
  have halt : a < 1 := by
    have : (cf.x1 : ℝ) < S := by exact_mod_cast hx1
    exact lt_of_mul_lt_mul_right (show a * (S : ℝ) < 1 * S by linarith) hS.le
  set w0 := Complex.log (n46_W a) with hw0def
  have hw0B : Mem w0 B0 := n77_c_mem_w0B ha0 ha1 hapos halt hB0
  have hV1 : n51_gV1 a w0 = 0 := (n76_h_W_facts hapos halt).2.2.2.2
  -- the context
  set cx := n77_c_cx cf B0 V0 with hcx
  obtain ⟨V2B, hV2B⟩ := Option.isSome_iff_exists.1 hv2
  have hsl0 := n77_c_v2B_spec hV2B
  have hzsm : Mem cx.zs.c cx.zs := n77_c_mem_center le_rfl
  have ha : |a - (cx.ac : ℝ) / S| ≤ (cx.ra : ℝ) / S := by
    have i1 : cf.x1 - (cf.x0 + cf.x1) / 2 ≤ (cf.x1 - cf.x0) / 2 + 1 := by omega
    have i2 : (cf.x0 + cf.x1) / 2 - cf.x0 ≤ (cf.x1 - cf.x0) / 2 + 1 := by omega
    have j1 : (cf.x1 : ℝ) - (((cf.x0 + cf.x1) / 2 : ℤ) : ℝ) ≤
        (((cf.x1 - cf.x0) / 2 + 1 : ℤ) : ℝ) := by exact_mod_cast i1
    have j2 : (((cf.x0 + cf.x1) / 2 : ℤ) : ℝ) - cf.x0 ≤ (((cf.x1 - cf.x0) / 2 + 1 : ℤ) : ℝ) := by
      exact_mod_cast i2
    have e : a - (cx.ac : ℝ) / S = (a * S - cx.ac) / S := by field_simp
    rw [e, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS, abs_le]
    simp only [cx, n77_c_cx]
    constructor <;> linarith
  have hc : n77_c_CtxOK P cx a εm w0 u1 u2 :=
    { hQ := hQ
      hzs := hzsm
      hw0 := hw0B
      ha := ha
      hV0 := n77_c_mem_vB (n77_c_mem_pt _) hzsm hV0
      hu1 := hu1
      hu2 := hu2
      he := he
      hsl := fun z hz ↦ (hsl0 z hz).1 }
  -- the core
  set c1v := n77_c_ov cf.Q (n77_c_c1 cf) with hc1v
  have hC1 : Mem c1v (n77_c_C1b cf) := n77_c_mem_qB hQ _ _
  have hC2 : Mem (c1v ^ 2) (n77_c_C2 cf) := by rw [sq]; exact mem_mul hC1 hC1
  have hR1 : ‖c1v‖ ≤ (n77_c_R1 cf : ℝ) / S := n77_c_norm_le hC1
  obtain ⟨hGu1, hcu⟩ := n77_c_cwalk_full hc hn1 hd1 hn2 hd2 hC2 hR1 hlc hGu
  obtain ⟨hGd1, hcd⟩ := n77_c_cwalk_full hc hn1 hd1 hn2 hd2 hC2 hR1 hld hGd
  have hcxQ : cx.Q = cf.Q := rfl
  simp only [hcxQ] at hGu1 hcu hGd1 hcd
  have hmc1 : n77_c_ov cf.Q (n77_c_mc1 cf) = -c1v := n77_c_ov_neg _ _ _
  have hcoreP : ∀ t ∈ Icc (-1 : ℝ) 1, n77_c_CPt P εm u1 u2 c1v (w0 + t * c1v) := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · exact hcu t ⟨h0, ht.2⟩
    · have := hcd (-t) ⟨by linarith, by linarith [ht.1]⟩
      rw [hmc1] at this
      convert this using 2; push_cast; ring
  have hcore := n77_c_core hV1 hn1 hd1 hn2 hd2 hcoreP
  -- the values at `±c₁`
  have hNc : (0 : ℤ) < cf.Nc := by exact_mod_cast (n77_c_listOK_spec hlc).choose_spec.2.2.2
  have hxu : Mem c1v (n77_c_ptB cf.Q (0, 0) (n77_c_c1 cf) cf.Nc cf.Nc) := by
    have := n77_c_mem_xk hQ hNc (0, 0) (n77_c_c1 cf) cf.Nc
    rwa [n77_c_xk_N _ _ _ hNc] at this
  have hxd : Mem (n77_c_ov cf.Q (n77_c_mc1 cf))
      (n77_c_ptB cf.Q (0, 0) (n77_c_mc1 cf) cf.Nc cf.Nc) := by
    have := n77_c_mem_xk hQ hNc (0, 0) (n77_c_mc1 cf) cf.Nc
    rwa [n77_c_xk_N _ _ _ hNc] at this
  have hIu : n77_c_Inv cx a w0 u1 u2 c1v (Gu, Lu) := ⟨hGu1, n77_c_bpB_spec hc hxu hGu1 hLu⟩
  have hId : n77_c_Inv cx a w0 u1 u2 (n77_c_ov cf.Q (n77_c_mc1 cf)) (Gd, Ld) :=
    ⟨hGd1, n77_c_bpB_spec hc hxd hGd1 hLd⟩
  -- the chains
  obtain ⟨s2, hs2, hs3⟩ := Option.bind_eq_some_iff.1 hsu
  obtain ⟨s3, hs3, hs4⟩ := Option.bind_eq_some_iff.1 hs3
  obtain ⟨W2, P2⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hl2 hs2 hIu
  obtain ⟨W3, P3⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hl3 hs3 W2
  obtain ⟨W4, P4⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hl4 hs4 W3
  obtain ⟨Wl, Pl⟩ := n77_c_walk_full (εm := εm) hc hn1 hd1 hn2 hd2 hll hsd hId
  simp only [hcxQ] at W2 P2 W3 P3 W4 P4 Wl Pl
  -- the corners
  have hN4 : (0 : ℤ) < cf.N4 := by exact_mod_cast (n77_c_listOK_spec hl4).choose_spec.2.2.2
  have hNl : (0 : ℤ) < cf.Nl := by exact_mod_cast (n77_c_listOK_spec hll).choose_spec.2.2.2
  set c4v := n77_c_ov cf.Q cf.c4 with hc4v
  set l2v := n77_c_ov cf.Q cf.l2 with hl2v
  have hc4m : Mem c4v (n77_c_ptB cf.Q cf.c3 cf.c4 cf.N4 cf.N4) := by
    have := n77_c_mem_xk hQ hN4 cf.c3 cf.c4 cf.N4; rwa [n77_c_xk_N _ _ _ hN4] at this
  have hl2m : Mem l2v (n77_c_ptB cf.Q (n77_c_mc1 cf) cf.l2 cf.Nl cf.Nl) := by
    have := n77_c_mem_xk hQ hNl (n77_c_mc1 cf) cf.l2 cf.Nl; rwa [n77_c_xk_N _ _ _ hNl] at this
  have k1 := (n77_c_ratio hn1 hd1 hf1 (n77_c_norm_le hc4m)).trans W4.2.1
  have k2 := (n77_c_ratio hn2 hd2 hf2 (n77_c_norm_le hc4m)).trans W4.2.2
  have k3 := (n77_c_ratio hn1 hd1 hf3 (n77_c_norm_le hl2m)).trans Wl.2.1
  have k4 := (n77_c_ratio hn2 hd2 hf4 (n77_c_norm_le hl2m)).trans Wl.2.2
  have hκ1 : (0 : ℝ) ≤ (P.n1 : ℝ) / P.d1 :=
    div_nonneg (by exact_mod_cast hn1) (by exact_mod_cast hd1.le)
  have hκ2 : (0 : ℝ) ≤ (P.n2 : ℝ) / P.d2 :=
    div_nonneg (by exact_mod_cast hn2) (by exact_mod_cast hd2.le)
  -- the balls of the corners
  have hw0' : ‖w0 - B0.c‖ ≤ (B0.rad : ℝ) / S := hw0B
  have hP4 : Mem (w0 + c4v)
      (n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.c4.1 cf.c4.2)) B0.rad) := by
    have := n77_c_mem_grow (mem_add (n77_c_mem_center (x := ⟨B0.re, B0.im, 0⟩) le_rfl)
      (n77_c_mem_qB hQ cf.c4.1 cf.c4.2)) hw0'
    convert this using 1
    rw [c_rad]; simp only [c4v, n77_c_ov]; ring
  have hP7 : Mem (w0 + l2v)
      (n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.l2.1 cf.l2.2)) B0.rad) := by
    have := n77_c_mem_grow (mem_add (n77_c_mem_center (x := ⟨B0.re, B0.im, 0⟩) le_rfl)
      (n77_c_mem_qB hQ cf.l2.1 cf.l2.2)) hw0'
    convert this using 1
    rw [c_rad]; simp only [l2v, n77_c_ov]; ring
  obtain ⟨r4lo, r4hi⟩ := n77_c_re_bounds hP4
  obtain ⟨i4lo, i4hi⟩ := im_bounds_of_mem hP4
  obtain ⟨r7lo, r7hi⟩ := n77_c_re_bounds hP7
  obtain ⟨i7lo, i7hi⟩ := im_bounds_of_mem hP7
  obtain ⟨pLo, pHi⟩ := n77_c_pi_bounds
  have hpi3 := Real.pi_gt_three
  push_cast at r4lo r4hi i4lo i4hi r7lo r7hi i7lo i7hi
  set C4 := n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.c4.1 cf.c4.2)) B0.rad
  set L2 := n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.l2.1 cf.l2.2)) B0.rad
  have cast_div : ∀ {x y : ℤ}, x ≤ y → (x : ℝ) / S ≤ (y : ℝ) / S := fun h ↦
    div_le_div_of_nonneg_right (by exact_mod_cast h) hS.le
  have cast_divl : ∀ {x y : ℤ}, x < y → (x : ℝ) / S < (y : ℝ) / S := fun h ↦
    div_lt_div_of_pos_right (by exact_mod_cast h) hS
  have hSS : ((S : ℤ) : ℝ) / S = 1 := div_self hS.ne'
  have hSS' : (S : ℝ) / S = 1 := div_self hS.ne'
  have hP4re : (w0 + c4v).re ≤ -1 := by
    have := cast_div hC4re; push_cast at this; rw [neg_div, hSS'] at this; linarith
  have hP4im0 : -π < (w0 + c4v).im := by
    have := cast_divl hC4i0; push_cast at this; rw [neg_div] at this; linarith
  have hP4im1 : (w0 + c4v).im < 3 * π := by
    have := cast_divl hC4i1; push_cast at this; rw [mul_div_assoc] at this; linarith
  have hP4h : 0 ≤ (w0 + c4v).im := by
    have := cast_div hC4h; push_cast at this; rw [hSS', mul_div_assoc] at this; linarith
  have hP7re : 0 ≤ (w0 + l2v).re := by
    have := cast_div hL2re; push_cast at this; rw [zero_div] at this; linarith
  have hP7i0 : -3 / 2 ≤ (w0 + l2v).im := by
    have := cast_div hL2i0; push_cast at this
    rw [mul_div_assoc, mul_div_assoc, hSS'] at this; linarith
  have hP7i1 : (w0 + l2v).im ≤ 0 := by
    have := cast_div hL2i1; push_cast at this; rw [zero_div] at this; linarith
  -- the rates
  have hrL : 1 / 5 ≤ (w0 + c4v).im - 2 * π * (1 - a) - 0.56 := by
    have hY := n77_c_fl (200 * n77_c_piHi * (S - cf.x0)) S S_pos'
    have hI : 25 * (S : ℝ) ≤ 100 * ((C4.im - C4.rad : ℤ) : ℝ) -
        ((200 * n77_c_piHi * (S - cf.x0) / S : ℤ) : ℝ) - 56 * S := by
      have : ((25 * S : ℤ) : ℝ) ≤ ((100 * (C4.im - C4.rad) - 200 * n77_c_piHi * (S - cf.x0) / S -
          56 * S : ℤ) : ℝ) := by exact_mod_cast hC4rate
      push_cast at this ⊢; linarith
    have hT : (1 : ℝ) ≤ S := by
      have : (1 : ℤ) ≤ S := by have := S_pos'; omega
      exact_mod_cast this
    have := n77_c_rateL hT pHi ha0 halt (by push_cast at hY ⊢; exact hY) hI
    push_cast at this
    linarith
  have hrR : 1 / 5 ≤ 2 * π * (1 - a) := by
    have h' : ((S * S : ℤ) : ℝ) ≤ ((8 * n77_c_piLo * (S - cf.x1) : ℤ) : ℝ) := by
      exact_mod_cast hx1r
    push_cast at h'
    exact n77_c_rateR hS pLo ha1 (by exact_mod_cast hx1) h'
  -- the rays
  have hreE : 0 ≤ (cexp (-((εm : ℂ) * I))).re := by
    have := (n76_r_re_bounds he).1
    exact le_trans (div_nonneg (by exact_mod_cast heB) hS.le) this
  have hL : ∀ r : ℝ, 0 ≤ r → n77_c_Pt P a εm w0 u1 u2 (w0 + c4v - r) := by
    intro r hr
    obtain ⟨g1, g2⟩ := n77_c_rayL (μ := 1 / 5) hP4re hrL hr
    have eD : n77_c_D a w0 (w0 + c4v - r) = n77_c_D a w0 (w0 + c4v) +
        (n51_gV a (w0 + c4v - r) - n51_gV a (w0 + c4v)) := by simp only [n77_c_D]; ring
    have hdist : min (‖w0 + c4v - r - w0‖ ^ 2) ‖w0 + c4v - r - w0‖ ≤ ‖c4v‖ + r := by
      refine (min_le_right _ _).trans ?_
      rw [show w0 + c4v - r - w0 = c4v - r by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hr]
    refine ⟨⟨?_, ?_, fun hπ ↦ ?_⟩, ?_, ?_⟩
    · have : (w0 + c4v - r).im = (w0 + c4v).im := by simp
      rw [this]; exact hP4im0
    · have : (w0 + c4v - r).im = (w0 + c4v).im := by simp
      rw [this]; exact hP4im1
    · have hπ' : π ≤ (w0 + c4v).im := by
        have : (w0 + c4v - r).im = (w0 + c4v).im := by simp
        rwa [this] at hπ
      have hlam : (cexp (-((εm : ℂ) * I)) * (w0 + c4v - π * I)).re ≤ 0 := by
        rcases hC4geo with hlo | hend
        · exfalso
          have := cast_divl hlo
          push_cast at this
          linarith
        · exact (n77_c_endOK_spec he hP4 hend).2
      constructor
      · have : (w0 + c4v - r).re = (w0 + c4v).re - r := by simp
        rw [this]; linarith
      · have e : cexp (-((εm : ℂ) * I)) * (w0 + c4v - r - π * I) =
            cexp (-((εm : ℂ) * I)) * (w0 + c4v - π * I) - r * cexp (-((εm : ℂ) * I)) := by ring
        rw [e, sub_re, re_ofReal_mul]
        have := mul_nonneg hr hreE
        linarith
    · rw [eD]
      have := n77_c_rayChan hc.hu1 hn1 hd1 hu1r hu1i ⟨g1, g2⟩ hr k1
      exact (mul_le_mul_of_nonneg_left hdist hκ1).trans this
    · rw [eD]
      have := n77_c_rayChan hc.hu2 hn2 hd2 hu2r hu2i ⟨g1, g2⟩ hr k2
      exact (mul_le_mul_of_nonneg_left hdist hκ2).trans this
  have hR : ∀ r : ℝ, 0 ≤ r → n77_c_Pt P a εm w0 u1 u2 (w0 + l2v + r) := by
    intro r hr
    obtain ⟨g1, g2⟩ := n77_c_rayR (μ := 1 / 5) hP7re hP7i0 hP7i1 hrR hr
    have eD : n77_c_D a w0 (w0 + l2v + r) = n77_c_D a w0 (w0 + l2v) +
        (n51_gV a (w0 + l2v + r) - n51_gV a (w0 + l2v)) := by simp only [n77_c_D]; ring
    have hdist : min (‖w0 + l2v + r - w0‖ ^ 2) ‖w0 + l2v + r - w0‖ ≤ ‖l2v‖ + r := by
      refine (min_le_right _ _).trans ?_
      rw [show w0 + l2v + r - w0 = l2v + r by ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hr]
    have him : (w0 + l2v + r).im = (w0 + l2v).im := by simp
    refine ⟨⟨?_, ?_, fun hπ ↦ ?_⟩, ?_, ?_⟩
    · rw [him]; linarith
    · rw [him]; linarith
    · exfalso; rw [him] at hπ; linarith
    · rw [eD]
      have := n77_c_rayChan hc.hu1 hn1 hd1 hu1r hu1i ⟨g1, g2⟩ hr k3
      exact (mul_le_mul_of_nonneg_left hdist hκ1).trans this
    · rw [eD]
      have := n77_c_rayChan hc.hu2 hn2 hd2 hu2r hu2i ⟨g1, g2⟩ hr k4
      exact (mul_le_mul_of_nonneg_left hdist hκ2).trans this
  -- the direction and the contour
  set d := n77_c_qv cf.dn cf.dr cf.di with hd
  have hdn1 : ‖d‖ = 1 := n77_c_d_norm hdn hpy
  have hdn' : (0 : ℝ) < cf.dn := by exact_mod_cast hdn
  have hQ' : (0 : ℝ) < cf.Q := by exact_mod_cast hQ
  set sc : ℝ := (cf.m : ℝ) * cf.dn / cf.Q with hsc
  have hc1d : c1v = (sc : ℂ) * d := by
    simp only [c1v, n77_c_ov, n77_c_c1, n77_c_qv, d, sc]
    have : (cf.dn : ℂ) ≠ 0 := by exact_mod_cast hdn.ne'
    have : (cf.Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    push_cast; field_simp
  have hsc50 : 1 / 50 ≤ sc := by
    have : ((cf.Q : ℤ) : ℝ) ≤ ((50 * cf.m * cf.dn : ℤ) : ℝ) := by exact_mod_cast hQm
    push_cast at this
    rw [hsc, div_le_div_iff₀ (by norm_num) hQ']; linarith
  have hdL : 1 / 50 ≤ |c4v.im| := by
    rw [hc4v, n77_c_ov, n77_c_qv_im, abs_div, abs_of_pos hQ', le_div_iff₀ hQ']
    have : ((cf.Q : ℤ) : ℝ) ≤ ((50 * nab cf.c4.2 : ℤ) : ℝ) := by exact_mod_cast hc4i
    push_cast [nab_cast] at this; linarith
  have hdR : 1 / 50 ≤ |l2v.im| := by
    rw [hl2v, n77_c_ov, n77_c_qv_im, abs_div, abs_of_pos hQ', le_div_iff₀ hQ']
    have : ((cf.Q : ℤ) : ℝ) ≤ ((50 * nab cf.l2.2 : ℤ) : ℝ) := by exact_mod_cast hl2i
    push_cast [nab_cast] at this; linarith
  have hs2 : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (c1v + t * (n77_c_ov cf.Q cf.c2 -
      c1v))) ∧ 1 / 50 ≤ ‖c1v + t * (n77_c_ov cf.Q cf.c2 - c1v)‖ := P2
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (-c1v + t * (l2v - -c1v))) ∧
      1 / 50 ≤ ‖-c1v + t * (l2v - -c1v)‖ := by
    intro t ht; have := Pl t ht; simp only [n77_c_seg, hmc1] at this; exact this
  obtain ⟨hon, hoff⟩ := n77_c_assemble hc1d hdn1 hsc50 hcore hs2 P3 P4 hsl hL hR hdL hdR
  -- `|Im w₀|`, `|w₀|`
  have hw0im : |w0.im| ≤ π - 2 / 25 := by
    have h1 : |w0.im - (B0.im : ℝ) / S| ≤ (B0.rad : ℝ) / S := by
      have := (Complex.abs_im_le_norm (w0 - B0.c)).trans hw0B
      simpa [c] using this
    have h2 : ((25 * (nab B0.im + B0.rad) : ℤ) : ℝ) ≤ ((25 * n77_c_piLo - 2 * S : ℤ) : ℝ) := by
      exact_mod_cast hB0i
    push_cast [nab_cast] at h2
    have h3 : |w0.im| ≤ |(B0.im : ℝ)| / S + (B0.rad : ℝ) / S := by
      have := abs_sub_abs_le_abs_sub w0.im ((B0.im : ℝ) / S)
      rw [abs_div, abs_of_pos hS] at this; linarith
    have h4 : (25 * (|(B0.im : ℝ)| + B0.rad)) / S ≤ (25 * n77_c_piLo - 2 * S) / S :=
      div_le_div_of_nonneg_right h2 hS.le
    have e1 : (25 * (|(B0.im : ℝ)| + B0.rad)) / S = 25 * (|(B0.im : ℝ)| / S + (B0.rad : ℝ) / S) :=
      by ring
    have e2 : (25 * (n77_c_piLo : ℝ) - 2 * S) / S = 25 * ((n77_c_piLo : ℝ) / S) - 2 := by
      field_simp
    linarith
  have hw0n : ‖w0‖ ≤ 10 := by
    refine (n77_c_norm_le hw0B).trans ?_
    rw [div_le_iff₀ hS]
    have : ((n77_c_nUp B0 : ℤ) : ℝ) ≤ ((10 * S : ℤ) : ℝ) := by exact_mod_cast hB0n
    push_cast at this; linarith
  refine ⟨hw0im, 7, 4, n77_c_pts w0 c1v (n77_c_ov cf.Q cf.c2) (n77_c_ov cf.Q cf.c3) c4v l2v d, d,
    ⟨by norm_num, by norm_num, rfl, rfl, hdn1, ?_, ?_, ?_, ?_, hw0n, ?_, hoff⟩, hon⟩
  · rw [hd, n77_c_qv_re]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdr) hdn'.le
  · rw [hd, n77_c_qv_im]
    exact div_nonneg (by exact_mod_cast hdi) hdn'.le
  · exact hP4h
  · exact hP7i1
  · intro i hi
    have h50 : ‖((1 / 50 : ℝ) : ℂ) * d‖ ≤ 10 := by
      rw [norm_mul, hdn1, Complex.norm_real]; norm_num
    rw [← hw0def]
    interval_cases i <;> simp only [n77_c_pts, add_sub_cancel_left, sub_sub_cancel_left, norm_neg]
    · exact n77_c_ov_le10E hQ hn4b
    · exact n77_c_ov_le10E hQ hn3b
    · exact n77_c_ov_le10E hQ hn2b
    · exact n77_c_ov_le10E hQ hn1b
    · exact h50
    · exact h50
    · exact n77_c_ov_le10E hQ hn1b
    · exact n77_c_ov_le10E hQ hnlb

end MockTheta.N77
