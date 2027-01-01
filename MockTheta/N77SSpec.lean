module

public import MockTheta.N77SDefs
public import MockTheta.N77CBox
import Mathlib.Tactic

/-!
# Soundness of the checks of `MockTheta.N77SDefs`

`n77_ss_val_spec` (values), `n77_ss_seg_spec` (a segment `[A, B]` with ends in balls),
`n77_ss_core_spec` (the core, by convexity), `n77_ss_ptOK_spec` (first points of the rays),
`n77_ss_cx_spec` (the context of a box).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The facts behind a context, for one `a` with `w₀ = w₀(a)`. -/
structure n77_ss_CtxOK (cx : n77_ss_Ctx) (a : ℝ) (w0 : ℂ) : Prop where
  ha : |a - (cx.ac : ℝ) / S| ≤ (cx.ra : ℝ) / S
  hw0 : Mem w0 cx.B0
  hV0 : Mem (n51_gV ((cx.ac : ℝ) / S) cx.B0.c) cx.V0
  hE0 : ‖n51_gV ((cx.ac : ℝ) / S) w0 - n51_gV ((cx.ac : ℝ) / S) cx.B0.c‖ ≤ (cx.E0 : ℝ) / S

/-- The inequalities of a certified contour at a point `w` (channels `(u_k, n_k/d_k)`). -/
def n77_ss_Pt (P : n77_c_Par) (a : ℝ) (w0 u1 u2 w : ℂ) : Prop :=
  (P.n1 : ℝ) / P.d1 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (u1 * n77_c_D a w0 w).im ∧
    (P.n2 : ℝ) / P.d2 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤ (u2 * n77_c_D a w0 w).im

/-! ### Values -/

lemma n77_ss_D_eq (a ac : ℝ) (w0 w : ℂ) :
    n77_c_D a w0 w = (n51_gV ac w - n51_gV ac w0) - 2 * π * I * ((a : ℂ) - ac) * (w - w0) := by
  unfold n77_c_D n51_gV; ring

theorem n77_ss_val_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) {w : ℂ} {W : CBall}
    (hw : Mem w W) {L : ℤ × ℤ} (h : n77_ss_val P cx W = some L) :
    (L.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 w).im ∧ (L.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 w).im := by
  unfold n77_ss_val at h
  obtain ⟨Vw, hVw, rfl⟩ := Option.map_eq_some_iff.1 h
  have hS := S_pos
  set ac : ℝ := (cx.ac : ℝ) / S
  have hmV := n77_c_mem_vB (n77_c_mem_pt cx.ac) hw hVw
  set R := n77_c_nUp (add W (neg cx.B0))
  have hR : ‖w - w0‖ ≤ (R : ℝ) / S := by
    have := n77_c_norm_le (mem_add hw (mem_neg hc.hw0)); rwa [← sub_eq_add_neg] at this
  set err := -(n51_gV ac w0 - n51_gV ac cx.B0.c) - 2 * π * I * ((a : ℂ) - ac) * (w - w0)
  have hra : (0 : ℝ) ≤ cx.ra / S := (abs_nonneg _).trans hc.ha
  have hpi := Real.pi_pos
  have hpiH : (0 : ℝ) ≤ (n77_c_piHi : ℝ) / S := le_trans hpi.le n77_c_pi_le
  have herr : ‖err‖ ≤ ((cx.E0 + 2 * n77_c_piHi * cx.ra * R / (S * S) + 2 : ℤ) : ℝ) / S := by
    have h1 : ‖err‖ ≤ (cx.E0 : ℝ) / S + 2 * π * |a - ac| * ‖w - w0‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]; exact hc.hE0) (le_of_eq ?_))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      ring
    have h2 : 2 * π * |a - ac| * ‖w - w0‖ ≤
        (2 * n77_c_piHi * cx.ra * R : ℝ) / (S * S) / S := by
      have e : (2 * n77_c_piHi * cx.ra * R : ℝ) / (S * S) / S =
          2 * ((n77_c_piHi : ℝ) / S) * ((cx.ra : ℝ) / S) * ((R : ℝ) / S) := by
        field_simp
      rw [e]
      have := mul_le_mul n77_c_pi_le hc.ha (abs_nonneg _) hpiH
      have := mul_le_mul this hR (norm_nonneg _) (mul_nonneg hpiH hra)
      nlinarith
    have f := n77_c_fl (2 * n77_c_piHi * cx.ra * R) (S * S) (mul_pos S_pos' S_pos')
    have h3 : (cx.E0 : ℝ) / S + (2 * n77_c_piHi * cx.ra * R : ℝ) / (S * S) / S ≤
        ((cx.E0 + 2 * n77_c_piHi * cx.ra * R / (S * S) + 2 : ℤ) : ℝ) / S := by
      rw [← add_div, div_le_div_iff_of_pos_right hS]; push_cast at f ⊢; linarith
    linarith
  have hD := n77_c_mem_grow (mem_add hmV (mem_neg hc.hV0)) herr
  have eD : n51_gV ac w + -n51_gV ac cx.B0.c + err = n77_c_D a w0 w := by
    rw [n77_ss_D_eq a ac]; simp only [err]; ring
  rw [eD] at hD
  exact ⟨n77_c_im_ge (mem_mul hu1 hD), n77_c_im_ge (mem_mul hu2 hD)⟩

/-! ### Points of a segment -/

/-- The point `A + (k/N)(B − A)`. -/
def n77_ss_xk (A B : ℂ) (N k : ℤ) : ℂ := A + ((k : ℝ) / N : ℝ) * (B - A)

lemma n77_ss_qv (N k : ℤ) : n77_c_qv N k 0 = (((k : ℝ) / N : ℝ) : ℂ) := by
  simp [n77_c_qv]

lemma n77_ss_mem_q {N : ℤ} (hN : 0 < N) (k : ℤ) :
    Mem ((((k : ℝ) / N : ℝ)) : ℂ) (n77_c_qB N k 0) := by
  rw [← n77_ss_qv]; exact n77_c_mem_qB hN k 0

lemma n77_ss_mem_xk {A B : ℂ} {Ab Bb : CBall} (hA : Mem A Ab) (hB : Mem B Bb) {N : ℤ}
    (hN : 0 < N) (k : ℤ) : Mem (n77_ss_xk A B N k) (n77_ss_ptB Ab Bb N k) := by
  have h := mem_add (mem_mul (n77_ss_mem_q hN (N - k)) hA) (mem_mul (n77_ss_mem_q hN k) hB)
  unfold n77_ss_ptB
  convert h using 1
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [n77_ss_xk]; push_cast; field_simp; ring

lemma n77_ss_xk_zero (A B : ℂ) (N : ℤ) : n77_ss_xk A B N 0 = A := by simp [n77_ss_xk]

lemma n77_ss_xk_mid (A B : ℂ) {N : ℤ} (hN : 0 < N) (k k' : ℤ) :
    (n77_ss_xk A B N k + n77_ss_xk A B N k') / 2 = n77_ss_xk A B (2 * N) (k + k') := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [n77_ss_xk]; push_cast; field_simp; ring

lemma n77_ss_xk_sub (A B : ℂ) {N : ℤ} (hN : 0 < N) (k k' : ℤ) :
    n77_ss_xk A B N k' - n77_ss_xk A B N k = (((k' - k : ℤ) : ℝ) / N : ℝ) * (B - A) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [n77_ss_xk]; push_cast; field_simp; ring

/-- A ball around the midpoint covers the chunk. -/
lemma n77_ss_memX {p q : ℂ} {Mb : CBall} {ℓ : ℤ} (hm : Mem ((p + q) / 2) Mb)
    (hℓ : ‖q - p‖ ≤ (ℓ : ℝ) / S) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Mem (p + τ * (q - p)) (n77_c_grow Mb (ℓ / 2 + 1)) := by
  have hS := S_pos
  have hy := (n77_c_seg_mid hτ).trans (div_le_div_of_nonneg_right hℓ (by norm_num : (0 : ℝ) ≤ 2))
  have f := n77_c_fl ℓ 2 (by norm_num)
  have := n77_c_mem_grow hm (v := p + τ * (q - p) - (p + q) / 2) (r := ℓ / 2 + 1) (by
    refine hy.trans ?_
    rw [div_div, show (ℓ : ℝ) / (S * 2) = (ℓ : ℝ) / 2 / S by ring,
      div_le_div_iff_of_pos_right hS]
    push_cast at f ⊢; linarith)
  convert this using 1; ring

/-- The interpolation on a chunk, for points not moving with `w₀`. -/
lemma n77_ss_chan {a : ℝ} {w0 p q u : ℂ} {M ℓ U : ℝ}
    (hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 + cexp (p + t * (q - p)) ∈ slitPlane)
    (hV2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖n76_r_V2 (p + t * (q - p))‖ ≤ M) (hℓ : ‖q - p‖ ≤ ℓ)
    (hu : ‖u‖ ≤ U) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    min (u * n77_c_D a w0 p).im (u * n77_c_D a w0 q).im - U * M * ℓ ^ 2 / 8 ≤
      (u * n77_c_D a w0 (p + τ * (q - p))).im := by
  have e : ∀ t : ℝ, w0 + (p - w0) + t * (q - w0 - (p - w0)) = p + t * (q - p) := fun t ↦ by
    ring
  have h := n77_c_chan (a := a) (w0 := w0) (p := p - w0) (q := q - w0) (u := u) (M := M)
    (ℓ := ℓ) (U := U) (fun t ht ↦ by rw [e]; exact hsl t ht) (fun t ht ↦ by rw [e]; exact hV2 t ht)
    (by rw [show q - w0 - (p - w0) = q - p by ring]; exact hℓ) hu hτ
  have e1 : w0 + (p - w0 + τ * (q - w0 - (p - w0))) = p + τ * (q - p) := by ring
  rw [e1, show w0 + (p - w0) = p by ring, show w0 + (q - w0) = q by ring] at h
  exact h

/-! ### One chunk -/

theorem n77_ss_chunk_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {A B : ℂ} {Ab Bb : CBall}
    (hA : Mem A Ab) (hB : Mem B Bb) {N k k' : ℤ} (hN : 0 < N) {st st' : ℤ × ℤ}
    (h : n77_ss_chunk P cx Ab Bb N k k' st = some st')
    (hI : (st.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N k)).im ∧
      (st.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N k)).im) :
    ((st'.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N k')).im ∧
      (st'.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N k')).im) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, n77_ss_Pt P a w0 u1 u2 (n77_ss_xk A B N k +
        τ * (n77_ss_xk A B N k' - n77_ss_xk A B N k)) := by
  unfold n77_ss_chunk at h
  simp only at h
  split_ifs at h with hk
  obtain ⟨V2, hV2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hchk
  cases h
  obtain ⟨hc1, hc2⟩ := hchk
  have hS := S_pos
  set p := n77_ss_xk A B N k
  set q := n77_ss_xk A B N k'
  set Pb := n77_ss_ptB Ab Bb N k
  set Qb := n77_ss_ptB Ab Bb N k'
  set Mb := n77_ss_ptB Ab Bb (2 * N) (k + k')
  set ℓ := n77_c_nUp (mul (n77_c_qB N (k' - k) 0) (add Bb (neg Ab)))
  have hp : Mem p Pb := n77_ss_mem_xk hA hB hN k
  have hq : Mem q Qb := n77_ss_mem_xk hA hB hN k'
  have hm : Mem ((p + q) / 2) Mb := by
    rw [n77_ss_xk_mid A B hN]; exact n77_ss_mem_xk hA hB (by omega) _
  have hℓ : ‖q - p‖ ≤ (ℓ : ℝ) / S := by
    rw [n77_ss_xk_sub A B hN]
    exact n77_c_norm_le (mem_mul (n77_ss_mem_q hN _) (by
      rw [sub_eq_add_neg]; exact mem_add hB (mem_neg hA)))
  have hK := n77_c_v2B_spec hV2
  have hX : ∀ τ ∈ Icc (0 : ℝ) 1, p + τ * (q - p) ∈
      closedBall (n77_c_grow Mb (ℓ / 2 + 1)).c (((n77_c_grow Mb (ℓ / 2 + 1)).rad : ℝ) / S) :=
    fun τ hτ ↦ n77_c_mem_closedBall.1 (n77_ss_memX hm hℓ hτ)
  have hLb := n77_ss_val_spec hc hu1 hu2 hq hL
  refine ⟨hLb, fun τ hτ ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, 1 + cexp (p + t * (q - p)) ∈ slitPlane := fun t ht ↦
    (hK _ (hX t ht)).1
  have hV2b : ∀ t ∈ Icc (0 : ℝ) 1, ‖n76_r_V2 (p + t * (q - p))‖ ≤ n77_c_nUp V2 / S :=
    fun t ht ↦ (hK _ (hX t ht)).2
  have hV0 : (0 : ℤ) ≤ n77_c_nUp V2 := by
    have := (norm_nonneg _).trans (hV2b 0 h0)
    have : (0 : ℝ) ≤ n77_c_nUp V2 :=
      (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
    exact_mod_cast this
  have hyn : ‖p + τ * (q - p) - w0‖ ≤
      ((max (n77_c_nUp (add Pb (neg cx.B0))) (n77_c_nUp (add Qb (neg cx.B0))) : ℤ) : ℝ) / S := by
    rw [show p + τ * (q - p) - w0 = (p - w0) + τ * ((q - w0) - (p - w0)) by ring]
    refine (n77_c_seg_norm hτ).trans ?_
    rw [Int.cast_max, ← max_div_div_right hS.le]
    refine max_le_max ?_ ?_
    · have := n77_c_norm_le (mem_add hp (mem_neg hc.hw0)); rwa [← sub_eq_add_neg] at this
    · have := n77_c_norm_le (mem_add hq (mem_neg hc.hw0)); rwa [← sub_eq_add_neg] at this
  have hT := n77_c_tgt_spec (norm_nonneg _) hyn
  have chan : ∀ {u : ℂ} {U : CBall} {n d s1 l1 : ℤ}, Mem u U → 0 ≤ n → 0 < d →
      n * n77_c_tgt (n77_c_nUp (add Pb (neg cx.B0))) (n77_c_nUp (add Qb (neg cx.B0))) ≤
        d * (min s1 l1 - ((((ℓ * ℓ / S + 1) * n77_c_nUp V2 / S + 1) * n77_c_nUp U / (8 * S) +
          1))) →
      (s1 : ℝ) / S ≤ (u * n77_c_D a w0 p).im → (l1 : ℝ) / S ≤ (u * n77_c_D a w0 q).im →
      (n : ℝ) / d * min (‖p + τ * (q - p) - w0‖ ^ 2) ‖p + τ * (q - p) - w0‖ ≤
        (u * n77_c_D a w0 (p + τ * (q - p))).im := by
    intro u U n d s1 l1 hu hn hd hcc hs hl
    have hun := n77_c_norm_le hu
    have hU0 : (0 : ℤ) ≤ n77_c_nUp U := by
      have : (0 : ℝ) ≤ n77_c_nUp U / S := (norm_nonneg _).trans hun
      have : (0 : ℝ) ≤ n77_c_nUp U :=
        (div_nonneg_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ by linarith [h.2])
      exact_mod_cast this
    have hch := n77_ss_chan (a := a) (w0 := w0) hsl hV2b hℓ hun hτ
    have hKb := n77_c_Kbound (ℓ := ℓ) hV0 hU0
    have hmin : (min s1 l1 : ℝ) / S ≤
        min (u * n77_c_D a w0 p).im (u * n77_c_D a w0 q).im := by
      rw [← min_div_div_right hS.le]
      exact min_le_min hs hl
    have := n77_c_ratio hn hd hcc hT
    push_cast at this hKb
    rw [sub_div] at this
    linarith
  exact ⟨chan hu1 hn1 hd1 hc1 hI.1 hLb.1, chan hu2 hn2 hd2 hc2 hI.2 hLb.2⟩

lemma n77_ss_chunk_lt {P : n77_c_Par} {cx : n77_ss_Ctx} {A B : CBall} {N k k' : ℤ}
    {st st' : ℤ × ℤ} (h : n77_ss_chunk P cx A B N k k' st = some st') : k < k' := by
  unfold n77_ss_chunk at h
  simp only at h
  split_ifs at h with hk
  exact hk.2.1

lemma n77_ss_seg_xk {A B : ℂ} {N : ℤ} (hN : 0 < N) {k k' : ℤ} (hk : k < k') {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) / N) ((k' : ℝ) / N)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, A + (t : ℂ) * (B - A) =
      n77_ss_xk A B N k + τ * (n77_ss_xk A B N k' - n77_ss_xk A B N k) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (0 : ℝ) < k' - k := by
    have : (k : ℝ) < k' := by exact_mod_cast hk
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
  simp only [n77_ss_xk]
  push_cast
  field_simp
  ring

/-! ### A walk along a segment -/

theorem n77_ss_walk_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {A B : ℂ} {Ab Bb : CBall}
    (hA : Mem A Ab) (hB : Mem B Bb) {N : ℤ} (hN : 0 < N) :
    ∀ (l : List ℕ) (k : ℕ) (st st' : ℤ × ℤ), n77_ss_walk P cx Ab Bb N (k :: l) st = some st' →
      ((st.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N k)).im ∧
        (st.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N k)).im) →
      (l ≠ [] → ∀ t ∈ Icc ((k : ℝ) / N) ((((k :: l).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) /
        N), n77_ss_Pt P a w0 u1 u2 (A + (t : ℂ) * (B - A))) := by
  intro l
  induction l with
  | nil => intro k st st' _ _ h; exact absurd rfl h
  | cons k' rest ih =>
    intro k st st' h hI _ t ht
    simp only [n77_ss_walk] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hlt := n77_ss_chunk_lt h1
    obtain ⟨hI1, hpts⟩ := n77_ss_chunk_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hA hB hN h1 hI
    have hlast : (k :: k' :: rest).getLast (List.cons_ne_nil _ _) =
        (k' :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
    rw [hlast] at ht
    rcases le_or_gt t ((k' : ℝ) / N) with htk | htk
    · obtain ⟨τ, hτ, e⟩ := n77_ss_seg_xk (A := A) (B := B) hN hlt (t := t)
        ⟨ht.1, by exact_mod_cast htk⟩
      rw [e]; exact hpts τ hτ
    · rcases rest with _ | ⟨k'', rest'⟩
      · exfalso
        have : t ≤ (k' : ℝ) / N := by simpa using ht.2
        linarith
      · exact ih k' st1 st' h2 hI1 (List.cons_ne_nil _ _) t ⟨htk.le, ht.2⟩

/-- **A segment** `[A, B]` with `A ∈ Ab`, `B ∈ Bb` passing `n77_ss_seg` is certified. -/
theorem n77_ss_seg_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {A B : ℂ} {Ab Bb : CBall}
    (hA : Mem A Ab) (hB : Mem B Bb) {N : ℕ} {ks : List ℕ} (h : n77_ss_seg P cx Ab Bb N ks = true) :
    ∀ t ∈ Icc (0 : ℝ) 1, n77_ss_Pt P a w0 u1 u2 (A + (t : ℂ) * (B - A)) := by
  unfold n77_ss_seg at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i L hL
  obtain ⟨st', hst⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨l, rfl, hl0, hlast, hN⟩ := n77_c_listOK_spec hl
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hI := n77_ss_val_spec hc hu1 hu2 hA hL
  have hI0 : (L.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N ((0 : ℕ) : ℤ))).im ∧
      (L.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N ((0 : ℕ) : ℤ))).im := by
    rw [Nat.cast_zero, n77_ss_xk_zero]; exact hI
  have key := n77_ss_walk_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hA hB hN' l 0 L st' hst hI0 hl0
  intro t ht
  refine key t ?_
  rw [hlast]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [div_self this] using ht

/-! ### The core -/

/-- The facts at a point `w` of the core (direction `c`). -/
def n77_ss_CPt (P : n77_c_Par) (u1 u2 c w : ℂ) : Prop :=
  1 + cexp w ∈ slitPlane ∧
    2 * ((P.n1 : ℝ) / P.d1) * ‖c‖ ^ 2 ≤ (u1 * (c ^ 2 * n76_r_V2 w)).im ∧
    2 * ((P.n2 : ℝ) / P.d2) * ‖c‖ ^ 2 ≤ (u2 * (c ^ 2 * n76_r_V2 w)).im

theorem n77_ss_cchunk_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {w0 u1 u2 c : ℂ}
    (hw0 : Mem w0 cx.B0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {cB C2 : CBall} (hcB : Mem c cB)
    (hC2 : Mem (c ^ 2) C2) {R1 : ℤ} (hR1 : ‖c‖ ≤ (R1 : ℝ) / S) {N k k' : ℤ} (hN : 0 < N)
    (h : n77_ss_cchunk P cx cB C2 R1 N k k' = true) :
    k < k' ∧ ∀ τ ∈ Icc (0 : ℝ) 1, n77_ss_CPt P u1 u2 c (n77_ss_xk w0 (w0 + c) N k +
        τ * (n77_ss_xk w0 (w0 + c) N k' - n77_ss_xk w0 (w0 + c) N k)) := by
  unfold n77_ss_cchunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, h⟩ := h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i V2 hV2
  simp only [decide_eq_true_eq] at h
  obtain ⟨hc1, hc2⟩ := h
  refine ⟨hk.2.1, fun τ hτ ↦ ?_⟩
  have hS := S_pos
  set p := n77_ss_xk w0 (w0 + c) N k
  set q := n77_ss_xk w0 (w0 + c) N k'
  set Mb := n77_ss_ptB cx.B0 (add cx.B0 cB) (2 * N) (k + k')
  set ℓ := n77_c_nUp (mul (n77_c_qB N (k' - k) 0) cB)
  have hB : Mem (w0 + c) (add cx.B0 cB) := mem_add hw0 hcB
  have hm : Mem ((p + q) / 2) Mb := by
    rw [n77_ss_xk_mid _ _ hN]; exact n77_ss_mem_xk hw0 hB (by omega) _
  have hℓ : ‖q - p‖ ≤ (ℓ : ℝ) / S := by
    rw [n77_ss_xk_sub _ _ hN, show w0 + c - w0 = c by ring]
    exact n77_c_norm_le (mem_mul (n77_ss_mem_q hN _) hcB)
  have hXm := n77_ss_memX hm hℓ hτ
  obtain ⟨hsl, hV2m⟩ := n77_c_mem_v2B hXm hV2
  have hR : ‖c‖ ^ 2 ≤ ((R1 * R1 / S + 1 : ℤ) : ℝ) / S := by
    have f := n77_c_fl (R1 * R1) S S_pos'
    have := pow_le_pow_left₀ (norm_nonneg _) hR1 2
    calc ‖c‖ ^ 2 ≤ ((R1 : ℝ) / S) ^ 2 := this
      _ = ((R1 * R1 : ℤ) : ℝ) / S / S := by push_cast; field_simp
      _ ≤ _ := by rw [div_le_div_iff_of_pos_right hS]; push_cast at f ⊢; linarith
  have hch : ∀ {u : ℂ} {U : CBall} {n d : ℤ}, Mem u U → 0 ≤ n → 0 < d →
      2 * n * (R1 * R1 / S + 1) ≤ d * ((mul U (mul C2 V2)).im - (mul U (mul C2 V2)).rad) →
      2 * ((n : ℝ) / d) * ‖c‖ ^ 2 ≤ (u * (c ^ 2 * n76_r_V2 (p + τ * (q - p)))).im := by
    intro u U n d hu hn hd hh
    have him := n77_c_im_ge (mem_mul hu (mem_mul hC2 hV2m))
    have h2 : (2 * n : ℤ) * (R1 * R1 / S + 1) ≤ d * ((mul U (mul C2 V2)).im -
        (mul U (mul C2 V2)).rad) := by rw [mul_assoc] at hh ⊢; linarith
    have := n77_c_ratio (by omega) hd h2 hR
    push_cast at this him
    have e : (2 * n : ℝ) / d * ‖c‖ ^ 2 = 2 * ((n : ℝ) / d) * ‖c‖ ^ 2 := by ring
    linarith
  exact ⟨hsl, hch hu1 hn1 hd1 hc1, hch hu2 hn2 hd2 hc2⟩

theorem n77_ss_cwalk_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {w0 u1 u2 c : ℂ}
    (hw0 : Mem w0 cx.B0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {cB C2 : CBall} (hcB : Mem c cB)
    (hC2 : Mem (c ^ 2) C2) {R1 : ℤ} (hR1 : ‖c‖ ≤ (R1 : ℝ) / S) {N : ℤ} (hN : 0 < N) :
    ∀ (l : List ℕ) (k : ℕ), n77_ss_cwalk P cx cB C2 R1 N (k :: l) = true →
      (l ≠ [] → ∀ t ∈ Icc ((k : ℝ) / N) ((((k :: l).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) /
        N), n77_ss_CPt P u1 u2 c (w0 + (t : ℂ) * c)) := by
  intro l
  induction l with
  | nil => intro k _ h; exact absurd rfl h
  | cons k' rest ih =>
    intro k h _ t ht
    simp only [n77_ss_cwalk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hlt, hpts⟩ := n77_ss_cchunk_spec hw0 hu1 hu2 hn1 hd1 hn2 hd2 hcB hC2 hR1 hN h1
    have hlast : (k :: k' :: rest).getLast (List.cons_ne_nil _ _) =
        (k' :: rest).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
    rw [hlast] at ht
    have e : w0 + (t : ℂ) * c = w0 + (t : ℂ) * (w0 + c - w0) := by ring
    rcases le_or_gt t ((k' : ℝ) / N) with htk | htk
    · obtain ⟨τ, hτ, e2⟩ := n77_ss_seg_xk (A := w0) (B := w0 + c) hN hlt
        (t := t) ⟨ht.1, by exact_mod_cast htk⟩
      rw [e, e2]; exact hpts τ hτ
    · rcases rest with _ | ⟨k'', rest'⟩
      · exfalso
        have : t ≤ (k' : ℝ) / N := by simpa using ht.2
        linarith
      · exact ih k' h2 (List.cons_ne_nil _ _) t ⟨htk.le, ht.2⟩

/-- The core by convexity: `V′(w₀) = 0` and the facts `n77_ss_CPt` on `w₀ + t·c`, `|t| ≤ 1`. -/
theorem n77_ss_core_conv {P : n77_c_Par} {a : ℝ} {w0 u1 u2 c : ℂ} (hV1 : n51_gV1 a w0 = 0)
    (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2)
    (hpt : ∀ t ∈ Icc (-1 : ℝ) 1, n77_ss_CPt P u1 u2 c (w0 + t * c)) :
    ∀ t ∈ Icc (-1 : ℝ) 1, n77_ss_Pt P a w0 u1 u2 (w0 + t * c) := by
  have hd := fun t ht ↦ n77_c_line_deriv a w0 c (hpt t ht).1
  have key : ∀ {u : ℂ} {κ : ℝ}, 0 ≤ κ →
      (∀ t ∈ Icc (-1 : ℝ) 1, 2 * κ * ‖c‖ ^ 2 ≤ (u * (c ^ 2 * n76_r_V2 (w0 + t * c))).im) →
      ∀ t ∈ Icc (-1 : ℝ) 1, κ * min (‖w0 + t * c - w0‖ ^ 2) ‖w0 + t * c - w0‖ ≤
        (u * n77_c_D a w0 (w0 + t * c)).im := by
    intro u κ hκ hq t ht
    have h := n76_r_nonneg_of_convex
      (f := fun t ↦ (u * (n51_gV a (w0 + t * c) - n51_gV a w0)).im - κ * ‖c‖ ^ 2 * t ^ 2)
      (f1 := fun t ↦ (u * (n51_gV1 a (w0 + t * c) * c)).im - 2 * κ * ‖c‖ ^ 2 * t)
      (f2 := fun t ↦ (u * (n76_r_V2 (w0 + t * c) * c * c)).im - 2 * κ * ‖c‖ ^ 2)
      (fun t ht ↦ by
        have := (n76_r_hasDerivAt_im (((hd t ht).1.sub_const (n51_gV a w0)).const_mul u)).sub
          (((hasDerivAt_pow 2 t).const_mul (κ * ‖c‖ ^ 2)))
        convert this using 1; push_cast; ring)
      (fun t ht ↦ by
        have := (n76_r_hasDerivAt_im ((hd t ht).2.const_mul u)).sub
          ((hasDerivAt_id' t).const_mul (2 * κ * ‖c‖ ^ 2))
        convert this using 1; ring)
      (fun t ht ↦ by
        have := hq t ht
        have e : u * (n76_r_V2 (w0 + t * c) * c * c) = u * (c ^ 2 * n76_r_V2 (w0 + t * c)) := by
          ring
        simp only [e]; linarith)
      (by simp) (by simp [hV1]) t ht
    have e1 : ‖w0 + t * c - w0‖ = |t| * ‖c‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [e1]
    have hm : min ((|t| * ‖c‖) ^ 2) (|t| * ‖c‖) ≤ ‖c‖ ^ 2 * t ^ 2 := by
      refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [mul_pow, sq_abs]; ring
    have : κ * min ((|t| * ‖c‖) ^ 2) (|t| * ‖c‖) ≤ κ * ‖c‖ ^ 2 * t ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hκ
    simp only [n77_c_D]
    linarith
  have hk1 : (0 : ℝ) ≤ (P.n1 : ℝ) / P.d1 :=
    div_nonneg (by exact_mod_cast hn1) (by exact_mod_cast hd1.le)
  have hk2 : (0 : ℝ) ≤ (P.n2 : ℝ) / P.d2 :=
    div_nonneg (by exact_mod_cast hn2) (by exact_mod_cast hd2.le)
  intro t ht
  exact ⟨key hk1 (fun s hs ↦ (hpt s hs).2.1) t ht, key hk2 (fun s hs ↦ (hpt s hs).2.2) t ht⟩

/-- **The core** `w₀ + t·c`, `|t| ≤ 1`, passing `n77_ss_core` is certified. -/
theorem n77_ss_core_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 c : ℂ}
    (hw0 : Mem w0 cx.B0) (hV1 : n51_gV1 a w0 = 0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2)
    (hn1 : 0 ≤ P.n1) (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {cB : CBall}
    (hcB : Mem c cB) {N : ℕ} {ku kd : List ℕ} (h : n77_ss_core P cx cB N ku kd = true) :
    ∀ t ∈ Icc (-1 : ℝ) 1, n77_ss_Pt P a w0 u1 u2 (w0 + t * c) := by
  unfold n77_ss_core at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hlu, hld⟩, hwu⟩, hwd⟩ := h
  have hC2 : Mem (c ^ 2) (mul cB cB) := by rw [sq]; exact mem_mul hcB hcB
  have hC2' : Mem ((-c) ^ 2) (mul cB cB) := by rw [neg_sq]; exact hC2
  have hR1 : ‖c‖ ≤ (n77_c_nUp cB : ℝ) / S := n77_c_norm_le hcB
  have hR1' : ‖-c‖ ≤ (n77_c_nUp cB : ℝ) / S := by rw [norm_neg]; exact hR1
  obtain ⟨l, rfl, hl0, hlast, hN⟩ := n77_c_listOK_spec hlu
  obtain ⟨l', rfl, hl0', hlast', -⟩ := n77_c_listOK_spec hld
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu := n77_ss_cwalk_spec hw0 hu1 hu2 hn1 hd1 hn2 hd2 hcB hC2 hR1 hN' l 0 hwu hl0
  have hd := n77_ss_cwalk_spec hw0 hu1 hu2 hn1 hd1 hn2 hd2 (mem_neg hcB) hC2' hR1' hN' l' 0
    hwd hl0'
  refine n77_ss_core_conv hV1 hn1 hd1 hn2 hd2 (fun t ht ↦ ?_)
  rcases le_total 0 t with h0 | h0
  · refine hu t ?_
    rw [hlast]; simpa [div_self hNr] using ⟨h0, ht.2⟩
  · have := hd (-t) (by rw [hlast']; simpa [div_self hNr] using ⟨by linarith, by linarith [ht.1]⟩)
    obtain ⟨h1, h2, h3⟩ := this
    have e : w0 + ((-t : ℝ) : ℂ) * -c = w0 + t * c := by push_cast; ring
    rw [e] at h1 h2 h3
    rw [neg_sq, norm_neg] at h2 h3
    exact ⟨h1, h2, h3⟩

/-! ### First points of the rays -/

theorem n77_ss_ptOK_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {w : ℂ} {W : CBall} (hw : Mem w W)
    (h : n77_ss_ptOK P cx W = true) :
    (P.n1 : ℝ) / P.d1 * ‖w - w0‖ ≤ (u1 * n77_c_D a w0 w).im ∧
      (P.n2 : ℝ) / P.d2 * ‖w - w0‖ ≤ (u2 * n77_c_D a w0 w).im := by
  unfold n77_ss_ptOK at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i L hL
  simp only [decide_eq_true_eq] at h
  have hv := n77_ss_val_spec hc hu1 hu2 hw hL
  have hR : ‖w - w0‖ ≤ (n77_c_nUp (add W (neg cx.B0)) : ℝ) / S := by
    have := n77_c_norm_le (mem_add hw (mem_neg hc.hw0)); rwa [← sub_eq_add_neg] at this
  exact ⟨(n77_c_ratio hn1 hd1 h.1 hR).trans hv.1, (n77_c_ratio hn2 hd2 h.2 hR).trans hv.2⟩

/-! ### The context of a box -/

theorem n77_ss_cx_spec {N : ℕ} {x0 x1 : ℤ} {B0 : CBall} {cx : n77_ss_Ctx}
    (h : n77_ss_cx N x0 x1 B0 = some cx) {a : ℝ} {w0 : ℂ} (ha0 : (x0 : ℝ) ≤ a * S)
    (ha1 : a * S ≤ x1) (hw0 : Mem w0 B0) (hV1 : n51_gV1 a w0 = 0) :
    n77_ss_CtxOK cx a w0 ∧ cx.B0 = B0 ∧
      ∀ z ∈ closedBall B0.c ((B0.rad : ℝ) / S), 1 + cexp z ∈ slitPlane := by
  unfold n77_ss_cx at h
  obtain ⟨V0, hV0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.1 h
  have hS := S_pos
  have hK := n77_c_v2B_spec hM
  set ra := (x1 - x0) / 2 + 1
  set ac : ℝ := (((x0 + x1) / 2 : ℤ) : ℝ) / S
  have ha : |a - ac| ≤ (ra : ℝ) / S := by
    have i1 : x1 - (x0 + x1) / 2 ≤ (x1 - x0) / 2 + 1 := by omega
    have i2 : (x0 + x1) / 2 - x0 ≤ (x1 - x0) / 2 + 1 := by omega
    have j1 : (x1 : ℝ) - (((x0 + x1) / 2 : ℤ) : ℝ) ≤ (((x1 - x0) / 2 + 1 : ℤ) : ℝ) := by
      exact_mod_cast i1
    have j2 : (((x0 + x1) / 2 : ℤ) : ℝ) - x0 ≤ (((x1 - x0) / 2 + 1 : ℤ) : ℝ) := by
      exact_mod_cast i2
    have e : a - ac = (a * S - (((x0 + x1) / 2 : ℤ) : ℝ)) / S := by simp only [ac]; field_simp
    rw [e, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS, abs_le]
    constructor <;> linarith
  have hzs : Mem (⟨B0.re, B0.im, 0⟩ : CBall).c (⟨B0.re, B0.im, 0⟩ : CBall) :=
    n77_c_mem_center le_rfl
  have hc0 : (⟨B0.re, B0.im, 0⟩ : CBall).c = B0.c := rfl
  refine ⟨⟨ha, hw0, ?_, ?_⟩, rfl, fun z hz ↦ (hK z hz).1⟩
  · have := n77_c_mem_vB (n77_c_mem_pt ((x0 + x1) / 2)) hzs hV0
    rwa [hc0] at this
  · -- `|V(w₀; a_c) − V(z*; a_c)|`
    set δ : ℝ := (B0.rad : ℝ) / S
    set M0 : ℝ := (n77_c_nUp M : ℝ) / S
    have hw0' : w0 ∈ closedBall B0.c δ := by
      rw [mem_closedBall, dist_eq_norm]; exact hw0
    have hδ : 0 ≤ δ := (norm_nonneg _).trans hw0
    have hzc : B0.c ∈ closedBall B0.c δ := mem_closedBall_self hδ
    have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (hK _ hzc).2
    have hpi := Real.pi_pos
    have hV1b : ∀ z ∈ closedBall B0.c δ, ‖n51_gV1 ac z‖ ≤ 2 * M0 * δ + 2 * π * ((ra : ℝ) / S) :=
      by
      intro z hz
      have hl := n77_c_lip (f := n51_gV1 a) (f' := n76_r_V2) (convex_closedBall B0.c δ)
        (fun w hw ↦ n77_c_hasDerivAt_V1 a (hK w hw).1) (fun w hw ↦ (hK w hw).2) hw0' hz
      rw [hV1, sub_zero] at hl
      have hzw : ‖z - w0‖ ≤ 2 * δ := by
        have h1 : ‖z - B0.c‖ ≤ δ := by rw [← dist_eq_norm]; exact hz
        have h2 : ‖w0 - B0.c‖ ≤ δ := hw0
        have h3 := norm_sub_le_norm_sub_add_norm_sub z B0.c w0
        rw [norm_sub_rev B0.c w0] at h3
        linarith
      have e : n51_gV1 ac z = n51_gV1 a z + 2 * π * I * ((a : ℂ) - ac) := by
        unfold n51_gV1; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖n51_gV1 a z‖ ≤ M0 * ‖z - w0‖ := hl
          _ ≤ M0 * (2 * δ) := mul_le_mul_of_nonneg_left hzw hM0
          _ = 2 * M0 * δ := by ring
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hpi.le, Complex.norm_ofNat, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, mul_one]
        nlinarith
    have hlip := n77_c_lip (f := n51_gV ac) (f' := n51_gV1 ac) (convex_closedBall B0.c δ)
      (fun w hw ↦ n77_c_hasDerivAt_V ac (hK w hw).1) hV1b hzc hw0'
    refine hlip.trans ?_
    have hn : ‖w0 - B0.c‖ ≤ δ := hw0
    have hra : (0 : ℝ) ≤ (ra : ℝ) / S := (abs_nonneg _).trans ha
    have h1 : (2 * M0 * δ + 2 * π * ((ra : ℝ) / S)) * ‖w0 - B0.c‖ ≤
        (2 * M0 * δ + 2 * π * ((ra : ℝ) / S)) * δ :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    refine h1.trans ?_
    -- the integer bound
    have pH := n77_c_pi_le
    have f1 := n77_c_fl (2 * n77_c_nUp M * B0.rad) S S_pos'
    have f2 := n77_c_fl (2 * n77_c_piHi * ra) S S_pos'
    have hrad : (0 : ℝ) ≤ B0.rad := by
      have := mul_nonneg hδ hS.le; simp only [δ] at this; rwa [div_mul_cancel₀ _ hS.ne'] at this
    set K : ℤ := 2 * n77_c_nUp M * B0.rad / S + 2 * n77_c_piHi * ra / S + 2
    have hK1 : 2 * M0 * δ + 2 * π * ((ra : ℝ) / S) ≤ (K : ℝ) / S := by
      have e1 : 2 * M0 * δ = ((2 * n77_c_nUp M * B0.rad : ℤ) : ℝ) / S / S := by
        simp only [M0, δ]; push_cast; field_simp
      have e2 : 2 * ((n77_c_piHi : ℝ) / S) * ((ra : ℝ) / S) =
          ((2 * n77_c_piHi * ra : ℤ) : ℝ) / S / S := by push_cast; field_simp
      have : 2 * π * ((ra : ℝ) / S) ≤ 2 * ((n77_c_piHi : ℝ) / S) * ((ra : ℝ) / S) := by
        have := mul_le_mul_of_nonneg_right pH hra; linarith
      rw [e1]
      calc ((2 * n77_c_nUp M * B0.rad : ℤ) : ℝ) / S / S + 2 * π * ((ra : ℝ) / S)
          ≤ ((2 * n77_c_nUp M * B0.rad : ℤ) : ℝ) / S / S +
              ((2 * n77_c_piHi * ra : ℤ) : ℝ) / S / S := by linarith
        _ ≤ (K : ℝ) / S := by
            rw [← add_div, div_le_div_iff_of_pos_right hS]
            simp only [K]; push_cast at f1 f2 ⊢; linarith
    have f3 := n77_c_fl (B0.rad * K) S S_pos'
    calc (2 * M0 * δ + 2 * π * ((ra : ℝ) / S)) * δ ≤ (K : ℝ) / S * δ :=
          mul_le_mul_of_nonneg_right hK1 hδ
      _ = ((B0.rad * K : ℤ) : ℝ) / S / S := by simp only [δ]; push_cast; field_simp
      _ ≤ ((B0.rad * K / S + 1 : ℤ) : ℝ) / S := by
          rw [div_le_div_iff_of_pos_right hS]; push_cast at f3 ⊢; linarith

end MockTheta.N77
