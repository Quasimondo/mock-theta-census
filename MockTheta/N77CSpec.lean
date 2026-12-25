module

public import MockTheta.N77CWalk
import Mathlib.Tactic

/-!
# Soundness of the chunk checks of `MockTheta.N77CWalk`

`n77_c_bpB_spec` (the values at the breakpoints), `n77_c_chunk_spec` and `n77_c_walk_spec` (the
chains), `n77_c_cchunk_spec` and `n77_c_cwalk_spec` (the core).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- `D(w) = V(w; a) − V(w₀; a)`. -/
def n77_c_D (a : ℝ) (w0 w : ℂ) : ℂ := n51_gV a w - n51_gV a w0

/-- The facts behind a context `cx` of a box, for one `a` (with `w₀ = w₀(a)`). -/
structure n77_c_CtxOK (P : n77_c_Par) (cx : n77_c_Ctx) (a εm : ℝ) (w0 u1 u2 : ℂ) : Prop where
  hQ : 0 < cx.Q
  hzs : Mem cx.zs.c cx.zs
  hw0 : ‖w0 - cx.zs.c‖ ≤ (cx.dl : ℝ) / S
  ha : |a - (cx.ac : ℝ) / S| ≤ (cx.ra : ℝ) / S
  hV0 : Mem (n51_gV ((cx.ac : ℝ) / S) cx.zs.c) cx.V0
  hu1 : Mem u1 P.u1
  hu2 : Mem u2 P.u2
  he : Mem (cexp (-((εm : ℂ) * I))) P.eB
  hsl : ∀ z ∈ closedBall cx.zs.c ((cx.dl : ℝ) / S), 1 + cexp z ∈ slitPlane

/-- The state `(G, L₁, L₂)` at the offset `x`. -/
def n77_c_Inv (cx : n77_c_Ctx) (a : ℝ) (w0 u1 u2 x : ℂ) (st : ℤ × ℤ × ℤ) : Prop :=
  (∀ z ∈ closedBall cx.zs.c ((cx.dl : ℝ) / S), 1 + cexp (z + x) ∈ slitPlane ∧
    ‖n51_gV1 ((cx.ac : ℝ) / S) (z + x) - n51_gV1 ((cx.ac : ℝ) / S) z‖ ≤ (st.1 : ℝ) / S) ∧
  (st.2.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (w0 + x)).im ∧
  (st.2.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (w0 + x)).im

/-- The inequalities of a certified contour at a point `w` (channels `(u_k, n_k/d_k)`). -/
def n77_c_Pt (P : n77_c_Par) (a εm : ℝ) (w0 u1 u2 w : ℂ) : Prop :=
  n76_h_geo εm w ∧
    (P.n1 : ℝ) / P.d1 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (u1 * n77_c_D a w0 w).im ∧
    (P.n2 : ℝ) / P.d2 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (u2 * n77_c_D a w0 w).im

/-! ### Small facts -/

lemma n77_c_fl (n d : ℤ) (hd : 0 < d) : (n : ℝ) / d < ((n / d : ℤ) : ℝ) + 1 :=
  (fdiv_bounds n d hd).2

lemma n77_c_im_ge {z : ℂ} {x : CBall} (h : Mem z x) : ((x.im - x.rad : ℤ) : ℝ) / S ≤ z.im :=
  (im_bounds_of_mem h).1

lemma n77_c_mem_pt (n : ℤ) : Mem ((n : ℝ) / S : ℝ) (⟨n, 0, 0⟩ : CBall) := by
  unfold Mem
  have : ((⟨n, 0, 0⟩ : CBall)).c = (((n : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c]
  rw [this, sub_self, norm_zero]; simp

lemma n77_c_mem_center {x : CBall} (h : 0 ≤ x.rad) : Mem x.c x := by
  unfold Mem; rw [sub_self, norm_zero]; exact div_nonneg (by exact_mod_cast h) S_pos.le

lemma n77_c_mem_closedBall {z : ℂ} {x : CBall} : Mem z x ↔ z ∈ closedBall x.c ((x.rad : ℝ) / S) :=
  by rw [mem_closedBall, dist_eq_norm]; rfl

lemma n77_c_pi_le : π ≤ (n77_c_piHi : ℝ) / S := n77_c_pi_bounds.2

lemma n77_c_piHi_nonneg : (0 : ℝ) ≤ n77_c_piHi := by
  have := n77_c_pi_le
  have hS := S_pos
  have : (0 : ℝ) ≤ (n77_c_piHi : ℝ) / S := le_trans Real.pi_pos.le this
  exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])

/-! ### The values at the breakpoints -/

lemma n77_c_bpB_spec {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) {x : ℂ} {Qb : CBall} (hx : Mem x Qb) {G : ℤ}
    (hG : ∀ z ∈ closedBall cx.zs.c ((cx.dl : ℝ) / S), 1 + cexp (z + x) ∈ slitPlane ∧
      ‖n51_gV1 ((cx.ac : ℝ) / S) (z + x) - n51_gV1 ((cx.ac : ℝ) / S) z‖ ≤ (G : ℝ) / S)
    {L : ℤ × ℤ} (h : n77_c_bpB P cx Qb G = some L) :
    (L.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (w0 + x)).im ∧
      (L.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (w0 + x)).im := by
  unfold n77_c_bpB at h
  obtain ⟨Vq, hVq, rfl⟩ := Option.map_eq_some_iff.1 h
  have hS := S_pos
  set ac : ℝ := (cx.ac : ℝ) / S
  set δ : ℝ := (cx.dl : ℝ) / S
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hc.hw0
  have hzc : cx.zs.c ∈ closedBall cx.zs.c δ := mem_closedBall_self hδ
  have hG0 : (0 : ℝ) ≤ G := by
    have := (norm_nonneg _).trans (hG _ hzc).2
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
  have hmV := n77_c_mem_vB (n77_c_mem_pt cx.ac) (mem_add hc.hzs hx) hVq
  have hbp := n77_c_bp (a := a) (ac := ac) (δ := δ) (G := (G : ℝ) / S) (zs := cx.zs.c) (w0 := w0)
    (c := x) hc.hw0 (fun z hz ↦ ⟨hc.hsl z hz, (hG z hz).1⟩) (fun z hz ↦ (hG z hz).2)
  set err := (n51_gV a (w0 + x) - n51_gV a w0) - (n51_gV ac (cx.zs.c + x) - n51_gV ac cx.zs.c)
  have hx' := n77_c_norm_le hx
  have hra : (0 : ℝ) ≤ cx.ra / S := (abs_nonneg _).trans hc.ha
  have hpi := Real.pi_pos
  have herr : ‖err‖ ≤ ((cx.dl * G / S + 2 * n77_c_piHi * cx.ra * n77_c_nUp Qb / (S * S) + 2 :
      ℤ) : ℝ) / S := by
    refine hbp.trans ?_
    have f1 := n77_c_fl (cx.dl * G) S S_pos'
    have f2 := n77_c_fl (2 * n77_c_piHi * cx.ra * n77_c_nUp Qb) (S * S) (mul_pos S_pos' S_pos')
    push_cast at f1 f2 ⊢
    have t1 : δ * ((G : ℝ) / S) = (cx.dl * G : ℝ) / S / S := by
      simp only [δ]; field_simp
    have hn : (0 : ℝ) ≤ n77_c_nUp Qb / S := (norm_nonneg _).trans hx'
    have t2 : 2 * π * |a - ac| * ‖x‖ ≤
        (2 * n77_c_piHi * cx.ra * n77_c_nUp Qb : ℝ) / (S * S) / S := by
      have e : (2 * n77_c_piHi * cx.ra * n77_c_nUp Qb : ℝ) / (S * S) / S =
          2 * ((n77_c_piHi : ℝ) / S) * ((cx.ra : ℝ) / S) * ((n77_c_nUp Qb : ℝ) / S) := by
        field_simp
      rw [e]
      have := mul_le_mul n77_c_pi_le hc.ha (abs_nonneg _) (le_trans hpi.le n77_c_pi_le)
      have := mul_le_mul this hx' (norm_nonneg _) (mul_nonneg (le_trans hpi.le n77_c_pi_le) hra)
      nlinarith
    rw [t1]
    have : (cx.dl * G : ℝ) / S / S + (2 * n77_c_piHi * cx.ra * n77_c_nUp Qb : ℝ) / (S * S) / S ≤
        (((cx.dl * G / S : ℤ) : ℝ) + ((2 * n77_c_piHi * cx.ra * n77_c_nUp Qb / (S * S) : ℤ) : ℝ) +
          2) / S := by
      rw [← add_div, div_le_div_iff_of_pos_right hS]; push_cast; linarith
    linarith
  have hD := n77_c_mem_grow (mem_add hmV (mem_neg hc.hV0)) herr
  have eD : n51_gV ac (cx.zs.c + x) + -n51_gV ac cx.zs.c + err = n77_c_D a w0 (w0 + x) := by
    simp only [err, n77_c_D]; ring
  rw [eD] at hD
  exact ⟨n77_c_im_ge (mem_mul hc.hu1 hD), n77_c_im_ge (mem_mul hc.hu2 hD)⟩

/-! ### Geometry checks -/

lemma n77_c_endOK_spec {eB E : CBall} {e w : ℂ} (he : Mem e eB) (hw : Mem w E)
    (h : n77_c_endOK eB E = true) : w.re ≤ 0 ∧ (e * (w - π * I)).re ≤ 0 := by
  simp only [n77_c_endOK, decide_eq_true_eq] at h
  have hS := S_pos
  have h1 := (n77_c_re_bounds hw).2
  have hm := mem_mul he (mem_add hw (mem_neg (mem_mulI mem_pi)))
  have h2 := (n77_c_re_bounds hm).2
  have c1 : ((E.re + E.rad : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.1
  have c2 : (((mul eB (add E (neg (mulI piB)))).re + (mul eB (add E (neg (mulI piB)))).rad : ℤ) :
      ℝ) ≤ 0 := by exact_mod_cast h.2
  refine ⟨h1.trans (div_nonpos_of_nonpos_of_nonneg c1 hS.le), ?_⟩
  have e : e * (w - π * I) = e * (w + -(I * π)) := by ring
  rw [e]
  exact h2.trans (div_nonpos_of_nonpos_of_nonneg c2 hS.le)

/-- `n76_h_geo` on a segment from the checks on a ball `X` of it and balls of its ends. -/
lemma n77_c_geoOK_spec {eB X Pe Qe : CBall} {e p q : ℂ} (he : Mem e eB) (hp : Mem p Pe)
    (hq : Mem q Qe) (h : n77_c_geoOK eB X Pe Qe = true) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hX : Mem (p + τ * (q - p)) X) :
    -π < (p + τ * (q - p)).im ∧ (p + τ * (q - p)).im < 3 * π ∧
      (π ≤ (p + τ * (q - p)).im → (p + τ * (q - p)).re ≤ 0 ∧
        (e * (p + τ * (q - p) - π * I)).re ≤ 0) := by
  simp only [n77_c_geoOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨s1, s2⟩, h2⟩ := h
  have hS := S_pos
  obtain ⟨i1, i2⟩ := im_bounds_of_mem hX
  obtain ⟨p1, -⟩ := n77_c_pi_bounds
  have a1 : ((-n77_c_piLo : ℤ) : ℝ) / S < ((X.im - X.rad : ℤ) : ℝ) / S :=
    div_lt_div_of_pos_right (by exact_mod_cast s1) hS
  have a2 : ((X.im + X.rad : ℤ) : ℝ) / S < ((3 * n77_c_piLo : ℤ) : ℝ) / S :=
    div_lt_div_of_pos_right (by exact_mod_cast s2) hS
  rw [Int.cast_neg, neg_div] at a1
  rw [Int.cast_mul, mul_div_assoc] at a2
  push_cast at a2 i2
  refine ⟨by linarith, by linarith, fun hπ ↦ ?_⟩
  rcases h2 with h2 | ⟨h3, h4⟩
  · exfalso
    have : ((X.im + X.rad : ℤ) : ℝ) / S < ((n77_c_piLo : ℤ) : ℝ) / S :=
      div_lt_div_of_pos_right (by exact_mod_cast h2) hS
    push_cast at this
    linarith
  · obtain ⟨r1, l1⟩ := n77_c_endOK_spec he hp h3
    obtain ⟨r2, l2⟩ := n77_c_endOK_spec he hq h4
    obtain ⟨t0, t1⟩ := hτ
    have e1 : (p + τ * (q - p)).re = (1 - τ) * p.re + τ * q.re := by simp; ring
    have e2 : (e * (p + τ * (q - p) - π * I)).re =
        (1 - τ) * (e * (p - π * I)).re + τ * (e * (q - π * I)).re := by
      have : e * (p + τ * (q - p) - π * I) =
          ((1 - τ : ℝ) : ℂ) * (e * (p - π * I)) + (τ : ℂ) * (e * (q - π * I)) := by
        push_cast; ring
      rw [this]; simp
    rw [e1, e2]
    constructor <;> nlinarith

/-! ### The points of a chunk -/

/-- The point `k` of the segment `A → B` (`N` parts, offsets over `Q`). -/
def n77_c_xk (Q : ℤ) (A B : ℤ × ℤ) (N k : ℤ) : ℂ :=
  n77_c_ov Q A + ((k : ℝ) / N : ℝ) * (n77_c_ov Q B - n77_c_ov Q A)

lemma n77_c_mem_xk {Q N : ℤ} (hQ : 0 < Q) (hN : 0 < N) (A B : ℤ × ℤ) (k : ℤ) :
    Mem (n77_c_xk Q A B N k) (n77_c_ptB Q A B N k) := by
  rw [n77_c_xk, ← n77_c_ptN_eq hQ hN]
  exact n77_c_mem_qB (mul_pos hQ hN) _ _

lemma n77_c_mem_mid {Q N : ℤ} (hQ : 0 < Q) (hN : 0 < N) (A B : ℤ × ℤ) (k k' : ℤ) :
    Mem ((n77_c_xk Q A B N k + n77_c_xk Q A B N k') / 2) (n77_c_midB Q A B N k k') := by
  have h2N : (0 : ℤ) < 2 * N := by omega
  have e : (n77_c_xk Q A B N k + n77_c_xk Q A B N k') / 2 = n77_c_xk Q A B (2 * N) (k + k') := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [n77_c_xk]; push_cast; field_simp; ring
  rw [e, n77_c_xk, ← n77_c_ptN_eq hQ h2N]
  exact n77_c_mem_qB (mul_pos hQ h2N) _ _

lemma n77_c_seg_mid {p q : ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖p + τ * (q - p) - (p + q) / 2‖ ≤ ‖q - p‖ / 2 := by
  have e : p + τ * (q - p) - (p + q) / 2 = ((τ - 1 / 2 : ℝ) : ℂ) * (q - p) := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : |τ - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  nlinarith [norm_nonneg (q - p)]

lemma n77_c_seg_norm {p q : ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖p + τ * (q - p)‖ ≤ max ‖p‖ ‖q‖ := by
  have e : p + τ * (q - p) = ((1 - τ : ℝ) : ℂ) * p + (τ : ℂ) * q := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1]
  nlinarith [le_max_left ‖p‖ ‖q‖, le_max_right ‖p‖ ‖q‖, hτ.1, hτ.2]

/-- `min(r², r) ≤ T/S` for `r ≤ max(R_p, R_q)/S`. -/
lemma n77_c_tgt_spec {r : ℝ} {Rp Rq : ℤ} (hr0 : 0 ≤ r) (hr : r ≤ (max Rp Rq : ℤ) / S) :
    min (r ^ 2) r ≤ (n77_c_tgt Rp Rq : ℝ) / S := by
  have hS := S_pos
  set R := max Rp Rq
  have hR : (0 : ℝ) ≤ (R : ℝ) / S := hr0.trans hr
  unfold n77_c_tgt
  rw [show max Rp Rq = R from rfl]
  rcases min_cases (R * R / S + 1) R with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]
    refine (min_le_left _ _).trans ?_
    have f := n77_c_fl (R * R) S S_pos'
    have : r ^ 2 ≤ ((R : ℝ) / S) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    calc r ^ 2 ≤ ((R : ℝ) / S) ^ 2 := this
      _ = ((R * R : ℤ) : ℝ) / S / S := by push_cast; field_simp
      _ ≤ _ := by
        rw [div_le_div_iff_of_pos_right hS]; push_cast at f ⊢; linarith
  · rw [h1]; exact (min_le_right _ _).trans hr

lemma n77_c_line_deriv (a : ℝ) (b Δ : ℂ) {t : ℝ} (hs : 1 + cexp (b + t * Δ) ∈ slitPlane) :
    HasDerivAt (fun t : ℝ ↦ n51_gV a (b + t * Δ)) (n51_gV1 a (b + t * Δ) * Δ) t ∧
      HasDerivAt (fun t : ℝ ↦ n51_gV1 a (b + t * Δ) * Δ) (n76_r_V2 (b + t * Δ) * Δ * Δ) t := by
  have hc : HasDerivAt (fun z : ℂ ↦ b + z * Δ) Δ (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const Δ).const_add b
  exact ⟨by simpa using ((n77_c_hasDerivAt_V a hs).comp (t : ℂ) hc).comp_ofReal,
    by simpa using (((n77_c_hasDerivAt_V1 a hs).comp (t : ℂ) hc).mul_const Δ).comp_ofReal⟩

lemma n77_c_add_c (x y : CBall) : (add x y).c = x.c + y.c := by
  apply Complex.ext <;> simp [add, c, add_div]

lemma n77_c_memX {cx : n77_c_Ctx} {M : CBall} {ℓ : ℤ} {z y m : ℂ} (hzs : 0 ≤ cx.zs.rad)
    (hz : ‖z - cx.zs.c‖ ≤ (cx.dl : ℝ) / S) (hm : Mem m M) (hMr : M.rad = 2)
    (hy : ‖y - m‖ ≤ (ℓ : ℝ) / S / 2) : Mem (z + y) (n77_c_chunkX cx M ℓ) := by
  unfold Mem at hm ⊢
  have hS := S_pos
  have hc : (n77_c_chunkX cx M ℓ).c = cx.zs.c + M.c := by
    simp only [n77_c_chunkX, n77_c_grow]; rw [c_rad, n77_c_add_c]
  rw [hc]
  have f := n77_c_fl ℓ 2 (by norm_num)
  have hr : ((n77_c_chunkX cx M ℓ).rad : ℝ) = cx.zs.rad + 2 + ((ℓ / 2 : ℤ) : ℝ) + cx.dl + 1 := by
    simp only [n77_c_chunkX, n77_c_grow, add, hMr]; push_cast; ring
  rw [hr]
  have hzs' : (0 : ℝ) ≤ cx.zs.rad := by exact_mod_cast hzs
  rw [hMr] at hm
  calc ‖z + y - (cx.zs.c + M.c)‖ ≤ ‖z - cx.zs.c‖ + ‖y - m‖ + ‖m - M.c‖ := by
        rw [show z + y - (cx.zs.c + M.c) = (z - cx.zs.c) + (y - m) + (m - M.c) by ring]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (cx.dl : ℝ) / S + (ℓ : ℝ) / S / 2 + ((2 : ℤ) : ℝ) / S := add_le_add (add_le_add hz hy) hm
    _ ≤ _ := by
        rw [div_div, show (ℓ : ℝ) / (S * 2) = (ℓ : ℝ) / 2 / S by ring, ← add_div, ← add_div,
          div_le_div_iff_of_pos_right hS]
        push_cast at f ⊢; linarith

lemma n77_c_memG {M : CBall} {ℓ : ℤ} {y m : ℂ} (hm : Mem m M) (hMr : M.rad = 2)
    (hy : ‖y - m‖ ≤ (ℓ : ℝ) / S / 2) : Mem y (n77_c_grow M (ℓ / 2 + 1)) := by
  unfold Mem at hm ⊢
  have hS := S_pos
  have f := n77_c_fl ℓ 2 (by norm_num)
  have hc : (n77_c_grow M (ℓ / 2 + 1)).c = M.c := rfl
  rw [hc]
  rw [hMr] at hm
  calc ‖y - M.c‖ ≤ ‖y - m‖ + ‖m - M.c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (ℓ : ℝ) / S / 2 + ((2 : ℤ) : ℝ) / S := add_le_add hy hm
    _ ≤ _ := by
        simp only [n77_c_grow, hMr]
        rw [div_div, show (ℓ : ℝ) / (S * 2) = (ℓ : ℝ) / 2 / S by ring, ← add_div,
          div_le_div_iff_of_pos_right hS]
        push_cast at f ⊢; linarith

lemma n77_c_absGe_50 {y : ℂ} {x : CBall} (hy : Mem y x) (h : absGe x (S / 50 + 1) = true) :
    1 / 50 ≤ ‖y‖ := by
  refine le_trans ?_ (absGe_spec hy h)
  have f := n77_c_fl S 50 (by norm_num)
  have hS := S_pos
  rw [le_div_iff₀ hS]; push_cast at f ⊢; linarith

lemma n77_c_v2B_spec {X V2 : CBall} (h : n77_c_v2B X = some V2) :
    ∀ w ∈ closedBall X.c ((X.rad : ℝ) / S), 1 + cexp w ∈ slitPlane ∧
      ‖n76_r_V2 w‖ ≤ (n77_c_nUp V2 : ℝ) / S := fun w hw ↦ by
  obtain ⟨h1, h2⟩ := n77_c_mem_v2B (n77_c_mem_closedBall.2 hw) h
  exact ⟨h1, n77_c_norm_le h2⟩

/-- `(n/d)·T/S ≤ (L − K)/S` from `n·T ≤ d·(L − K)`. -/
lemma n77_c_ratio {n d T L : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : n * T ≤ d * L) {m : ℝ}
    (hm : m ≤ (T : ℝ) / S) : (n : ℝ) / d * m ≤ (L : ℝ) / S := by
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (n : ℝ) * T ≤ d * L := by exact_mod_cast h
  calc (n : ℝ) / d * m ≤ (n : ℝ) / d * ((T : ℝ) / S) :=
        mul_le_mul_of_nonneg_left hm (div_nonneg hn' hd'.le)
    _ = (n * T : ℝ) / d / S := by ring
    _ ≤ (d * L : ℝ) / d / S := by gcongr
    _ = (L : ℝ) / S := by field_simp

/-- Interpolation on a chunk for one channel. -/
lemma n77_c_chan {a : ℝ} {w0 p q u : ℂ} {M ℓ U : ℝ}
    (hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 + cexp (w0 + p + t * (q - p)) ∈ slitPlane)
    (hV2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖n76_r_V2 (w0 + p + t * (q - p))‖ ≤ M) (hℓ : ‖q - p‖ ≤ ℓ)
    (hu : ‖u‖ ≤ U) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    min (u * n77_c_D a w0 (w0 + p)).im (u * n77_c_D a w0 (w0 + q)).im - U * M * ℓ ^ 2 / 8 ≤
      (u * n77_c_D a w0 (w0 + (p + τ * (q - p)))).im := by
  set b := w0 + p
  set Δ := q - p
  have hM : 0 ≤ M := (norm_nonneg _).trans (hV2 0 ⟨le_rfl, zero_le_one⟩)
  have hU : 0 ≤ U := (norm_nonneg _).trans hu
  have hd := fun t ht ↦ n77_c_line_deriv a b Δ (hsl t ht)
  have key := n77_c_interp (f := fun t : ℝ ↦ u * (n51_gV a (b + t * Δ) - n51_gV a w0))
    (f1 := fun t ↦ u * (n51_gV1 a (b + t * Δ) * Δ))
    (f2 := fun t ↦ u * (n76_r_V2 (b + t * Δ) * Δ * Δ)) (K := U * M * ℓ ^ 2)
    (fun t ht ↦ ((hd t ht).1.sub_const _).const_mul u)
    (fun t ht ↦ (hd t ht).2.const_mul u)
    (fun t ht ↦ by
      rw [norm_mul, norm_mul, norm_mul]
      have h1 := hV2 t ht
      have hΔ : ‖Δ‖ * ‖Δ‖ ≤ ℓ ^ 2 := by
        rw [sq]; exact mul_le_mul hℓ hℓ (norm_nonneg _) ((norm_nonneg _).trans hℓ)
      calc ‖u‖ * (‖n76_r_V2 (b + t * Δ)‖ * ‖Δ‖ * ‖Δ‖) ≤ U * (M * ℓ ^ 2) := by
            rw [mul_assoc (‖n76_r_V2 _‖)]
            exact mul_le_mul hu (mul_le_mul h1 hΔ (by positivity) hM) (by positivity) hU
        _ = U * M * ℓ ^ 2 := by ring) hτ
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul] at key
  have e : ∀ t : ℝ, u * n77_c_D a w0 (w0 + (p + t * (q - p))) =
      u * (n51_gV a (b + t * Δ) - n51_gV a w0) := fun t ↦ by
    simp only [n77_c_D, b, Δ, add_assoc]
  rw [e τ]
  have e0 : u * n77_c_D a w0 (w0 + p) = u * (n51_gV a b - n51_gV a w0) := rfl
  have e1 : u * n77_c_D a w0 (w0 + q) = u * (n51_gV a (b + Δ) - n51_gV a w0) := by
    simp only [n77_c_D, b, Δ]; ring_nf
  rw [e0, e1]
  exact key

lemma n77_c_Kbound {ℓ V U : ℤ} (hV : 0 ≤ V) (hU : 0 ≤ U) :
    (U : ℝ) / S * ((V : ℝ) / S) * ((ℓ : ℝ) / S) ^ 2 / 8 ≤
      ((((ℓ * ℓ / S + 1) * V / S + 1) * U / (8 * S) + 1 : ℤ) : ℝ) / S := by
  have hS := S_pos
  have hV' : (0 : ℝ) ≤ V := by exact_mod_cast hV
  have hU' : (0 : ℝ) ≤ U := by exact_mod_cast hU
  set A : ℤ := ℓ * ℓ / S + 1
  set K0 : ℤ := A * V / S + 1
  have fA := n77_c_fl (ℓ * ℓ) S S_pos'
  have fK := n77_c_fl (A * V) S S_pos'
  have fK1 := n77_c_fl (K0 * U) (8 * S) (by have := S_pos'; omega)
  have hA : ((ℓ : ℝ) / S) ^ 2 ≤ (A : ℝ) / S := by
    rw [div_pow, sq, ← Int.cast_mul, show ((S : ℤ) : ℝ) ^ 2 = S * S by ring, ← div_div,
      div_le_div_iff_of_pos_right hS]
    simp only [A]; push_cast at fA ⊢; linarith
  have hA0 : (0 : ℝ) ≤ A := by
    have := le_trans (sq_nonneg _) hA
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
  have hK0 : (A : ℝ) / S * ((V : ℝ) / S) ≤ (K0 : ℝ) / S := by
    rw [show (A : ℝ) / S * ((V : ℝ) / S) = (A * V : ℝ) / S / S by ring,
      div_le_div_iff_of_pos_right hS]
    simp only [K0]; push_cast at fK ⊢; linarith
  have hK00 : (0 : ℝ) ≤ K0 := by
    have := le_trans (by positivity) hK0
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
  calc (U : ℝ) / S * ((V : ℝ) / S) * ((ℓ : ℝ) / S) ^ 2 / 8
        ≤ (U : ℝ) / S * ((V : ℝ) / S) * ((A : ℝ) / S) / 8 := by gcongr
    _ = (U : ℝ) / S * ((A : ℝ) / S * ((V : ℝ) / S)) / 8 := by ring
    _ ≤ (U : ℝ) / S * ((K0 : ℝ) / S) / 8 := by gcongr
    _ = (K0 * U : ℝ) / (8 * S) / S := by field_simp
    _ ≤ _ := by
        rw [div_le_div_iff_of_pos_right hS]; push_cast at fK1 ⊢; linarith

/-! ### One chunk -/

theorem n77_c_chunk_spec {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2)
    (hd2 : 0 < P.d2) {A B : ℤ × ℤ} {N k k' : ℤ} (hN : 0 < N) {st st' : ℤ × ℤ × ℤ}
    (h : n77_c_chunk P cx A B N k k' st = some st')
    (hI : n77_c_Inv cx a w0 u1 u2 (n77_c_xk cx.Q A B N k) st) :
    n77_c_Inv cx a w0 u1 u2 (n77_c_xk cx.Q A B N k') st' ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, n77_c_Pt P a εm w0 u1 u2 (w0 + (n77_c_xk cx.Q A B N k +
        τ * (n77_c_xk cx.Q A B N k' - n77_c_xk cx.Q A B N k))) ∧
        1 / 50 ≤ ‖n77_c_xk cx.Q A B N k + τ * (n77_c_xk cx.Q A B N k' - n77_c_xk cx.Q A B N k)‖ :=
  by
  unfold n77_c_chunk at h
  simp only at h
  split_ifs at h with hk
  obtain ⟨V2, hV2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hchk
  cases h
  obtain ⟨hgeo, hdist, hc1, hc2⟩ := hchk
  have hS := S_pos
  set p := n77_c_xk cx.Q A B N k
  set q := n77_c_xk cx.Q A B N k'
  set Pb := n77_c_ptB cx.Q A B N k
  set Qb := n77_c_ptB cx.Q A B N k'
  set Mb := n77_c_midB cx.Q A B N k k'
  set ℓ := n77_c_nUp (add Qb (neg Pb))
  set X := n77_c_chunkX cx Mb ℓ
  set δ : ℝ := (cx.dl : ℝ) / S
  set ac : ℝ := (cx.ac : ℝ) / S
  have hp : Mem p Pb := n77_c_mem_xk hc.hQ hN A B k
  have hq : Mem q Qb := n77_c_mem_xk hc.hQ hN A B k'
  have hm : Mem ((p + q) / 2) Mb := n77_c_mem_mid hc.hQ hN A B k k'
  have hMr : Mb.rad = 2 := rfl
  have hzs : (0 : ℤ) ≤ cx.zs.rad := by exact_mod_cast rad_nonneg hc.hzs
  have hℓ : ‖q - p‖ ≤ (ℓ : ℝ) / S := by
    have := n77_c_norm_le (mem_add hq (mem_neg hp)); rwa [← sub_eq_add_neg] at this
  have hy : ∀ τ ∈ Icc (0 : ℝ) 1, ‖p + τ * (q - p) - (p + q) / 2‖ ≤ (ℓ : ℝ) / S / 2 :=
    fun τ hτ ↦ (n77_c_seg_mid hτ).trans (by linarith)
  have hX : ∀ z, ‖z - cx.zs.c‖ ≤ δ → ∀ τ ∈ Icc (0 : ℝ) 1, z + (p + τ * (q - p)) ∈
      closedBall X.c ((X.rad : ℝ) / S) := fun z hz τ hτ ↦
    n77_c_mem_closedBall.1 (n77_c_memX hzs hz hm hMr (hy τ hτ))
  have hK := n77_c_v2B_spec hV2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ep : ∀ z : ℂ, z + (p + ((0 : ℝ) : ℂ) * (q - p)) = z + p := fun z ↦ by simp
  have eq' : ∀ z : ℂ, z + (p + ((1 : ℝ) : ℂ) * (q - p)) = z + q := fun z ↦ by simp
  -- the new state
  set G' := st.1 + ℓ * n77_c_nUp V2 / S + 1
  have hG' : ∀ z ∈ closedBall cx.zs.c δ, 1 + cexp (z + q) ∈ slitPlane ∧
      ‖n51_gV1 ac (z + q) - n51_gV1 ac z‖ ≤ (G' : ℝ) / S := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hzq := hX z hz 1 h1
    have hzp := hX z hz 0 h0
    rw [eq'] at hzq
    rw [ep] at hzp
    refine ⟨(hK _ hzq).1, ?_⟩
    have hstep := n77_c_Gstep (ac := ac) hK hzp hzq
    have hold := (hI.1 z (by rw [mem_closedBall, dist_eq_norm]; exact hz)).2
    have hM0 : (0 : ℝ) ≤ n77_c_nUp V2 / S := (norm_nonneg _).trans (hK _ hzq).2
    have f := n77_c_fl (ℓ * n77_c_nUp V2) S S_pos'
    calc ‖n51_gV1 ac (z + q) - n51_gV1 ac z‖ ≤
          ‖n51_gV1 ac (z + q) - n51_gV1 ac (z + p)‖ + ‖n51_gV1 ac (z + p) - n51_gV1 ac z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (n77_c_nUp V2 : ℝ) / S * ((ℓ : ℝ) / S) + (st.1 : ℝ) / S :=
          add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hℓ hM0)) hold
      _ ≤ _ := by
          simp only [G']
          rw [show (n77_c_nUp V2 : ℝ) / S * ((ℓ : ℝ) / S) = (ℓ * n77_c_nUp V2 : ℝ) / S / S by
            field_simp, ← add_div, div_le_div_iff_of_pos_right hS]
          push_cast at f ⊢; linarith
  have hLb := n77_c_bpB_spec hc hq hG' hL
  refine ⟨⟨hG', hLb⟩, fun τ hτ ↦ ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · -- the geometry
    have hw0' : ‖w0 - cx.zs.c‖ ≤ δ := hc.hw0
    have hXm := n77_c_mem_closedBall.2 (hX w0 hw0' τ hτ)
    have hPe : Mem (w0 + p) (n77_c_grow (add cx.zs Pb) cx.dl) := by
      have := n77_c_mem_grow (mem_add hc.hzs hp) (v := w0 - cx.zs.c) hw0'
      convert this using 1; ring
    have hQe : Mem (w0 + q) (n77_c_grow (add cx.zs Qb) cx.dl) := by
      have := n77_c_mem_grow (mem_add hc.hzs hq) (v := w0 - cx.zs.c) hw0'
      convert this using 1; ring
    have e : w0 + (p + τ * (q - p)) = (w0 + p) + τ * ((w0 + q) - (w0 + p)) := by ring
    rw [e] at hXm ⊢
    obtain ⟨g1, g2, g3⟩ := n77_c_geoOK_spec hc.he hPe hQe hgeo hτ hXm
    exact ⟨g1, g2, g3⟩
  all_goals
    have hw0' : ‖w0 - cx.zs.c‖ ≤ δ := hc.hw0
    have hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 + cexp (w0 + p + t * (q - p)) ∈ slitPlane := fun t ht ↦ by
      have := (hK _ (hX w0 hw0' t ht)).1; rwa [← add_assoc] at this
    have hV2b : ∀ t ∈ Icc (0 : ℝ) 1, ‖n76_r_V2 (w0 + p + t * (q - p))‖ ≤ n77_c_nUp V2 / S :=
      fun t ht ↦ by have := (hK _ (hX w0 hw0' t ht)).2; rwa [← add_assoc] at this
    have hV0 : (0 : ℤ) ≤ n77_c_nUp V2 := by
      have := (norm_nonneg _).trans (hV2b 0 h0)
      have : (0 : ℝ) ≤ n77_c_nUp V2 :=
        (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      exact_mod_cast this
    have hyn : ‖w0 + (p + τ * (q - p)) - w0‖ ≤
        ((max (n77_c_nUp Pb) (n77_c_nUp Qb) : ℤ) : ℝ) / S := by
      rw [add_sub_cancel_left]
      refine (n77_c_seg_norm hτ).trans ?_
      rw [Int.cast_max, ← max_div_div_right hS.le]
      exact max_le_max (n77_c_norm_le hp) (n77_c_norm_le hq)
    have hT := n77_c_tgt_spec (norm_nonneg _) hyn
  · have hu := n77_c_norm_le hc.hu1
    have hU0 : (0 : ℤ) ≤ n77_c_nUp P.u1 := by
      have : (0 : ℝ) ≤ n77_c_nUp P.u1 / S := (norm_nonneg _).trans hu
      have : (0 : ℝ) ≤ n77_c_nUp P.u1 :=
        (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      exact_mod_cast this
    have hch := n77_c_chan (a := a) hsl hV2b hℓ hu hτ
    have hKb := n77_c_Kbound (ℓ := ℓ) hV0 hU0
    have hmin : (min st.2.1 L.1 : ℝ) / S ≤
        min (u1 * n77_c_D a w0 (w0 + p)).im (u1 * n77_c_D a w0 (w0 + q)).im := by
      rw [← min_div_div_right hS.le]
      exact min_le_min hI.2.1 hLb.1
    have := n77_c_ratio hn1 hd1 hc1 hT
    push_cast at this hKb
    rw [sub_div] at this
    linarith
  · have hu := n77_c_norm_le hc.hu2
    have hU0 : (0 : ℤ) ≤ n77_c_nUp P.u2 := by
      have : (0 : ℝ) ≤ n77_c_nUp P.u2 / S := (norm_nonneg _).trans hu
      have : (0 : ℝ) ≤ n77_c_nUp P.u2 :=
        (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      exact_mod_cast this
    have hch := n77_c_chan (a := a) hsl hV2b hℓ hu hτ
    have hKb := n77_c_Kbound (ℓ := ℓ) hV0 hU0
    have hmin : (min st.2.2 L.2 : ℝ) / S ≤
        min (u2 * n77_c_D a w0 (w0 + p)).im (u2 * n77_c_D a w0 (w0 + q)).im := by
      rw [← min_div_div_right hS.le]
      exact min_le_min hI.2.2 hLb.2
    have := n77_c_ratio hn2 hd2 hc2 hT
    push_cast at this hKb
    rw [sub_div] at this
    linarith
  · exact n77_c_absGe_50 (n77_c_memG hm hMr (hy τ hτ)) hdist

lemma n77_c_chunk_lt {P : n77_c_Par} {cx : n77_c_Ctx} {A B : ℤ × ℤ} {N k k' : ℤ}
    {st st' : ℤ × ℤ × ℤ} (h : n77_c_chunk P cx A B N k k' st = some st') : k < k' := by
  unfold n77_c_chunk at h
  simp only at h
  split_ifs at h with hk
  exact hk.1

/-- The point `t` of the segment `A → B`. -/
def n77_c_seg (Q : ℤ) (A B : ℤ × ℤ) (t : ℝ) : ℂ :=
  n77_c_ov Q A + (t : ℂ) * (n77_c_ov Q B - n77_c_ov Q A)

lemma n77_c_seg_xk {Q N : ℤ} (hN : 0 < N) (A B : ℤ × ℤ) {k k' : ℤ} (hk : k < k') {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) / N) ((k' : ℝ) / N)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, n77_c_seg Q A B t =
      n77_c_xk Q A B N k + τ * (n77_c_xk Q A B N k' - n77_c_xk Q A B N k) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (0 : ℝ) < k' - k := by have : (k : ℝ) < k' := by exact_mod_cast hk
                                    linarith
  obtain ⟨t0, t1⟩ := ht
  rw [div_le_iff₀ hN'] at t0
  rw [le_div_iff₀ hN'] at t1
  refine ⟨(t * N - k) / (k' - k), ⟨div_nonneg (by linarith) hk'.le,
    (div_le_one hk').2 (by linarith)⟩, ?_⟩
  have hN'' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk'' : ((k' : ℂ) - k) ≠ 0 := by
    have : ((k' - k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
    simpa using this
  simp only [n77_c_seg, n77_c_xk]
  push_cast
  field_simp
  ring

/-! ### A walk along a segment -/

theorem n77_c_walk_spec {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2)
    (hd2 : 0 < P.d2) {A B : ℤ × ℤ} {N : ℤ} (hN : 0 < N) :
    ∀ (l : List ℕ) (k : ℕ) (st st' : ℤ × ℤ × ℤ), n77_c_walk P cx A B N (k :: l) st = some st' →
      n77_c_Inv cx a w0 u1 u2 (n77_c_xk cx.Q A B N k) st →
      n77_c_Inv cx a w0 u1 u2 (n77_c_xk cx.Q A B N ((k :: l).getLast (List.cons_ne_nil _ _)))
        st' ∧
      (l ≠ [] → ∀ t ∈ Icc ((k : ℝ) / N) ((((k :: l).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) /
        N), n77_c_Pt P a εm w0 u1 u2 (w0 + n77_c_seg cx.Q A B t) ∧
          1 / 50 ≤ ‖n77_c_seg cx.Q A B t‖) := by
  intro l
  induction l with
  | nil =>
    intro k st st' h hI
    simp only [n77_c_walk, Option.some.injEq] at h
    subst h
    exact ⟨hI, fun h ↦ absurd rfl h⟩
  | cons k' rest ih =>
    intro k st st' h hI
    simp only [n77_c_walk] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hlt := n77_c_chunk_lt h1
    obtain ⟨hI1, hpts⟩ := n77_c_chunk_spec hc hn1 hd1 hn2 hd2 hN h1 hI
    obtain ⟨hI2, hpts2⟩ := ih k' st1 st' h2 hI1
    have hlast : (k :: k' :: rest).getLast (List.cons_ne_nil _ _) =
        (k' :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
    rw [hlast]
    refine ⟨hI2, fun _ t ht ↦ ?_⟩
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rcases le_or_gt t ((k' : ℝ) / N) with htk | htk
    · obtain ⟨τ, hτ, e⟩ :=
        n77_c_seg_xk (Q := cx.Q) hN A B hlt (t := t) ⟨ht.1, by exact_mod_cast htk⟩
      rw [e]; exact hpts τ hτ
    · rcases rest with _ | ⟨k'', rest'⟩
      · exfalso
        have : t ≤ (k' : ℝ) / N := by simpa using ht.2
        linarith
      · exact hpts2 (List.cons_ne_nil _ _) t ⟨htk.le, ht.2⟩

/-! ### The core -/

/-- The facts at a point `w` of the core (direction `c`, `|c| = s_c`). -/
def n77_c_CPt (P : n77_c_Par) (εm : ℝ) (u1 u2 c w : ℂ) : Prop :=
  n76_h_geo εm w ∧ 1 + cexp w ∈ slitPlane ∧
    2 * ((P.n1 : ℝ) / P.d1) * ‖c‖ ^ 2 ≤ (u1 * (c ^ 2 * n76_r_V2 w)).im ∧
    2 * ((P.n2 : ℝ) / P.d2) * ‖c‖ ^ 2 ≤ (u2 * (c ^ 2 * n76_r_V2 w)).im

/-- The `G` part of the state. -/
def n77_c_GInv (cx : n77_c_Ctx) (x : ℂ) (G : ℤ) : Prop :=
  ∀ z ∈ closedBall cx.zs.c ((cx.dl : ℝ) / S), 1 + cexp (z + x) ∈ slitPlane ∧
    ‖n51_gV1 ((cx.ac : ℝ) / S) (z + x) - n51_gV1 ((cx.ac : ℝ) / S) z‖ ≤ (G : ℝ) / S

lemma n77_c_cchunk_lt {P : n77_c_Par} {cx : n77_c_Ctx} {A : ℤ × ℤ} {C2 : CBall} {R1 N k k' G G' : ℤ}
    (h : n77_c_cchunk P cx A C2 R1 N k k' G = some G') : k < k' := by
  unfold n77_c_cchunk at h
  simp only at h
  split_ifs at h with hk
  exact hk.1

theorem n77_c_cchunk_spec {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2)
    (hd2 : 0 < P.d2) {A : ℤ × ℤ} {C2 : CBall} {R1 : ℤ} {c : ℂ} (hC2 : Mem (c ^ 2) C2)
    (hR1 : ‖c‖ ≤ (R1 : ℝ) / S) {N k k' : ℤ} (hN : 0 < N) {G G' : ℤ}
    (h : n77_c_cchunk P cx A C2 R1 N k k' G = some G')
    (hI : n77_c_GInv cx (n77_c_xk cx.Q (0, 0) A N k) G) :
    n77_c_GInv cx (n77_c_xk cx.Q (0, 0) A N k') G' ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, n77_c_CPt P εm u1 u2 c (w0 + (n77_c_xk cx.Q (0, 0) A N k +
        τ * (n77_c_xk cx.Q (0, 0) A N k' - n77_c_xk cx.Q (0, 0) A N k))) := by
  unfold n77_c_cchunk at h
  simp only at h
  split_ifs at h with hk
  obtain ⟨V2, hV2, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hchk
  cases h
  obtain ⟨hgeo, hc1, hc2⟩ := hchk
  have hS := S_pos
  set p := n77_c_xk cx.Q (0, 0) A N k
  set q := n77_c_xk cx.Q (0, 0) A N k'
  set Pb := n77_c_ptB cx.Q (0, 0) A N k
  set Qb := n77_c_ptB cx.Q (0, 0) A N k'
  set Mb := n77_c_midB cx.Q (0, 0) A N k k'
  set ℓ := n77_c_nUp (add Qb (neg Pb))
  set X := n77_c_chunkX cx Mb ℓ
  set δ : ℝ := (cx.dl : ℝ) / S
  set ac : ℝ := (cx.ac : ℝ) / S
  have hp : Mem p Pb := n77_c_mem_xk hc.hQ hN (0, 0) A k
  have hq : Mem q Qb := n77_c_mem_xk hc.hQ hN (0, 0) A k'
  have hm : Mem ((p + q) / 2) Mb := n77_c_mem_mid hc.hQ hN (0, 0) A k k'
  have hMr : Mb.rad = 2 := rfl
  have hzs : (0 : ℤ) ≤ cx.zs.rad := by exact_mod_cast rad_nonneg hc.hzs
  have hℓ : ‖q - p‖ ≤ (ℓ : ℝ) / S := by
    have := n77_c_norm_le (mem_add hq (mem_neg hp)); rwa [← sub_eq_add_neg] at this
  have hy : ∀ τ ∈ Icc (0 : ℝ) 1, ‖p + τ * (q - p) - (p + q) / 2‖ ≤ (ℓ : ℝ) / S / 2 :=
    fun τ hτ ↦ (n77_c_seg_mid hτ).trans (by linarith)
  have hX : ∀ z, ‖z - cx.zs.c‖ ≤ δ → ∀ τ ∈ Icc (0 : ℝ) 1, z + (p + τ * (q - p)) ∈
      closedBall X.c ((X.rad : ℝ) / S) := fun z hz τ hτ ↦
    n77_c_mem_closedBall.1 (n77_c_memX hzs hz hm hMr (hy τ hτ))
  have hK := n77_c_v2B_spec hV2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ep : ∀ z : ℂ, z + (p + ((0 : ℝ) : ℂ) * (q - p)) = z + p := fun z ↦ by simp
  have eq' : ∀ z : ℂ, z + (p + ((1 : ℝ) : ℂ) * (q - p)) = z + q := fun z ↦ by simp
  refine ⟨fun z hz ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hz
    have hzq := hX z hz 1 h1
    have hzp := hX z hz 0 h0
    rw [eq'] at hzq
    rw [ep] at hzp
    refine ⟨(hK _ hzq).1, ?_⟩
    have hstep := n77_c_Gstep (ac := ac) hK hzp hzq
    have hold := (hI z (by rw [mem_closedBall, dist_eq_norm]; exact hz)).2
    have hM0 : (0 : ℝ) ≤ n77_c_nUp V2 / S := (norm_nonneg _).trans (hK _ hzq).2
    have f := n77_c_fl (ℓ * n77_c_nUp V2) S S_pos'
    calc ‖n51_gV1 ac (z + q) - n51_gV1 ac z‖ ≤
          ‖n51_gV1 ac (z + q) - n51_gV1 ac (z + p)‖ + ‖n51_gV1 ac (z + p) - n51_gV1 ac z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (n77_c_nUp V2 : ℝ) / S * ((ℓ : ℝ) / S) + (G : ℝ) / S :=
          add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hℓ hM0)) hold
      _ ≤ _ := by
          rw [show (n77_c_nUp V2 : ℝ) / S * ((ℓ : ℝ) / S) = (ℓ * n77_c_nUp V2 : ℝ) / S / S by
            field_simp, ← add_div, div_le_div_iff_of_pos_right hS]
          push_cast at f ⊢; linarith
  have hw0' : ‖w0 - cx.zs.c‖ ≤ δ := hc.hw0
  have hXm := n77_c_mem_closedBall.2 (hX w0 hw0' τ hτ)
  have hV2m := (n77_c_mem_v2B hXm hV2).2
  have hR : ‖c‖ ^ 2 ≤ ((R1 * R1 / S + 1 : ℤ) : ℝ) / S := by
    have f := n77_c_fl (R1 * R1) S S_pos'
    have := pow_le_pow_left₀ (norm_nonneg _) hR1 2
    calc ‖c‖ ^ 2 ≤ ((R1 : ℝ) / S) ^ 2 := this
      _ = ((R1 * R1 : ℤ) : ℝ) / S / S := by push_cast; field_simp
      _ ≤ _ := by rw [div_le_div_iff_of_pos_right hS]; push_cast at f ⊢; linarith
  have hch : ∀ {u : ℂ} {U : CBall} {n d : ℤ}, Mem u U → 0 ≤ n → 0 < d →
      2 * n * (R1 * R1 / S + 1) ≤ d * ((mul U (mul C2 V2)).im - (mul U (mul C2 V2)).rad) →
      2 * ((n : ℝ) / d) * ‖c‖ ^ 2 ≤ (u * (c ^ 2 * n76_r_V2 (w0 + (p + τ * (q - p))))).im := by
    intro u U n d hu hn hd hh
    have him := n77_c_im_ge (mem_mul hu (mem_mul hC2 hV2m))
    have h2 : (2 * n : ℤ) * (R1 * R1 / S + 1) ≤ d * ((mul U (mul C2 V2)).im -
        (mul U (mul C2 V2)).rad) := by rw [mul_assoc] at hh ⊢; linarith
    have := n77_c_ratio (by omega) hd h2 hR
    push_cast at this him
    have e : (2 * n : ℝ) / d * ‖c‖ ^ 2 = 2 * ((n : ℝ) / d) * ‖c‖ ^ 2 := by ring
    linarith
  refine ⟨?_, (hK _ (hX w0 hw0' τ hτ)).1, hch hc.hu1 hn1 hd1 hc1, hch hc.hu2 hn2 hd2 hc2⟩
  have hPe : Mem (w0 + p) (n77_c_grow (add cx.zs Pb) cx.dl) := by
    have := n77_c_mem_grow (mem_add hc.hzs hp) (v := w0 - cx.zs.c) hw0'
    convert this using 1; ring
  have hQe : Mem (w0 + q) (n77_c_grow (add cx.zs Qb) cx.dl) := by
    have := n77_c_mem_grow (mem_add hc.hzs hq) (v := w0 - cx.zs.c) hw0'
    convert this using 1; ring
  have e : w0 + (p + τ * (q - p)) = (w0 + p) + τ * ((w0 + q) - (w0 + p)) := by ring
  rw [e] at hXm ⊢
  exact n77_c_geoOK_spec hc.he hPe hQe hgeo hτ hXm

theorem n77_c_cwalk_spec {P : n77_c_Par} {cx : n77_c_Ctx} {a εm : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_c_CtxOK P cx a εm w0 u1 u2) (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2)
    (hd2 : 0 < P.d2) {A : ℤ × ℤ} {C2 : CBall} {R1 : ℤ} {c : ℂ} (hC2 : Mem (c ^ 2) C2)
    (hR1 : ‖c‖ ≤ (R1 : ℝ) / S) {N : ℤ} (hN : 0 < N) :
    ∀ (l : List ℕ) (k : ℕ) (G G' : ℤ), n77_c_cwalk P cx A C2 R1 N (k :: l) G = some G' →
      n77_c_GInv cx (n77_c_xk cx.Q (0, 0) A N k) G →
      n77_c_GInv cx (n77_c_xk cx.Q (0, 0) A N ((k :: l).getLast (List.cons_ne_nil _ _))) G' ∧
      (l ≠ [] → ∀ t ∈ Icc ((k : ℝ) / N) ((((k :: l).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) /
        N), n77_c_CPt P εm u1 u2 c (w0 + n77_c_seg cx.Q (0, 0) A t)) := by
  intro l
  induction l with
  | nil =>
    intro k G G' h hI
    simp only [n77_c_cwalk, Option.some.injEq] at h
    subst h
    exact ⟨hI, fun h ↦ absurd rfl h⟩
  | cons k' rest ih =>
    intro k G G' h hI
    simp only [n77_c_cwalk] at h
    obtain ⟨G1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hlt := n77_c_cchunk_lt h1
    obtain ⟨hI1, hpts⟩ := n77_c_cchunk_spec hc hn1 hd1 hn2 hd2 hC2 hR1 hN h1 hI
    obtain ⟨hI2, hpts2⟩ := ih k' G1 G' h2 hI1
    have hlast : (k :: k' :: rest).getLast (List.cons_ne_nil _ _) =
        (k' :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
    rw [hlast]
    refine ⟨hI2, fun _ t ht ↦ ?_⟩
    rcases le_or_gt t ((k' : ℝ) / N) with htk | htk
    · obtain ⟨τ, hτ, e⟩ :=
        n77_c_seg_xk (Q := cx.Q) hN (0, 0) A hlt (t := t) ⟨ht.1, by exact_mod_cast htk⟩
      rw [e]; exact hpts τ hτ
    · rcases rest with _ | ⟨k'', rest'⟩
      · exfalso
        have : t ≤ (k' : ℝ) / N := by simpa using ht.2
        linarith
      · exact hpts2 (List.cons_ne_nil _ _) t ⟨htk.le, ht.2⟩

end MockTheta.N77
