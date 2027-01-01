module

public import MockTheta.N77SSpec
public import MockTheta.N49F
public import MockTheta.N76GLi2
import Mathlib.Tactic

/-!
# The segment checks with `V` also left of the cut

`n77_ss_vB3` encloses `V(w; a)` on a ball in `Re w < 0` by the series of `Li₂(−e^w)` (so also on
balls that meet the line `Im w = π`), and otherwise as `n77_c_vB`. `n77_ss_val3`, `n77_ss_seg3`,
`n77_ss_ptOK3` are `n77_ss_val`, `n77_ss_seg`, `n77_ss_ptOK` with it, and their soundness
(`n77_ss_seg3_spec`, `n77_ss_ptOK3_spec`) is proved in the same way.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.N53 MockTheta.N76 QSeries.Ball
open QSeries.Ball.CBall

/-- `V(w; a)` on a ball: by the series of `Li₂(−e^w)` if `Re w < 0` on the ball, else
`n77_c_vB`. -/
def n77_ss_vB3 (N : ℕ) (A wB : CBall) : Option CBall :=
  if wB.re + wB.rad < 0 then
    (expC wB).bind fun E ↦ (n77_c_li2 (neg E) N).map fun L ↦
      add (add (neg (divInt (mul wB wB) 2)) (neg (mul (mulI (mul n76_r_twoPiB (add A (neg one))))
        wB))) L
  else n77_c_vB N A wB

lemma n77_ss_mem_vB3 {N : ℕ} {a : ℝ} {w : ℂ} {A wB y : CBall} (ha : Mem (a : ℂ) A)
    (hw : Mem w wB) (h : n77_ss_vB3 N A wB = some y) : Mem (n51_gV a w) y := by
  unfold n77_ss_vB3 at h
  split_ifs at h with hs
  · obtain ⟨E, hE, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
    have hS := S_pos
    have hre : w.re < 0 := by
      have h2 := (n76_r_re_bounds hw).2
      have : ((wB.re + wB.rad : ℤ) : ℝ) < 0 := by exact_mod_cast hs
      exact lt_of_le_of_lt h2 (div_neg_of_neg_of_pos this hS)
    have hn : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact (Real.exp_lt_one_iff.2 hre).le
    have hLi := n77_c_mem_li2 (mem_neg (mem_expC hw hE)) hn hL
    rw [← n76_gd_Li2_eq, ← n49_Li2c_eq_Li2_disc hn] at hLi
    have hm := mem_add (mem_add (mem_neg (mem_divInt (mem_mul hw hw) (d := 2) (by norm_num)))
      (mem_neg (mem_mul (mem_mulI (mem_mul n76_r_mem_twoPi (mem_add ha (mem_neg mem_one)))) hw)))
      hLi
    convert hm using 1
    rw [n51_gV]; push_cast; ring
  · exact n77_c_mem_vB ha hw h

/-- Lower bounds for `S·Im(u_k·D(w; a))` at the points `w` of the ball `W`. -/
def n77_ss_val3 (P : n77_c_Par) (cx : n77_ss_Ctx) (W : CBall) : Option (ℤ × ℤ) :=
  (n77_ss_vB3 P.N ⟨cx.ac, 0, 0⟩ W).map fun Vw ↦
    let Dw := n77_c_grow (add Vw (neg cx.V0))
      (cx.E0 + 2 * n77_c_piHi * cx.ra * n77_c_nUp (add W (neg cx.B0)) / (S * S) + 2)
    ((mul P.u1 Dw).im - (mul P.u1 Dw).rad, (mul P.u2 Dw).im - (mul P.u2 Dw).rad)

/-- The check of the chunk `[k, k']` of the segment `[A, B]` (`N` parts); the state is the pair
of lower bounds at the point `k`, the result the pair at the point `k'`. -/
def n77_ss_chunk3 (P : n77_c_Par) (cx : n77_ss_Ctx) (A B : CBall) (N k k' : ℤ)
    (st : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if 0 ≤ k ∧ k < k' ∧ k' ≤ N then
    let Pb := n77_ss_ptB A B N k
    let Qb := n77_ss_ptB A B N k'
    let Mb := n77_ss_ptB A B (2 * N) (k + k')
    let ℓ := n77_c_nUp (mul (n77_c_qB N (k' - k) 0) (add B (neg A)))
    (n77_c_v2B (n77_c_grow Mb (ℓ / 2 + 1))).bind fun V2 ↦
      let K0 := (ℓ * ℓ / S + 1) * n77_c_nUp V2 / S + 1
      let K1 := K0 * n77_c_nUp P.u1 / (8 * S) + 1
      let K2 := K0 * n77_c_nUp P.u2 / (8 * S) + 1
      (n77_ss_val3 P cx Qb).bind fun L ↦
        let T := n77_c_tgt (n77_c_nUp (add Pb (neg cx.B0))) (n77_c_nUp (add Qb (neg cx.B0)))
        if P.n1 * T ≤ P.d1 * (min st.1 L.1 - K1) ∧ P.n2 * T ≤ P.d2 * (min st.2 L.2 - K2) then
          some L
        else none
  else none

/-- The walk along the segment `[A, B]`. -/
def n77_ss_walk3 (P : n77_c_Par) (cx : n77_ss_Ctx) (A B : CBall) (N : ℤ) :
    List ℕ → ℤ × ℤ → Option (ℤ × ℤ)
  | k :: k' :: rest, st =>
    (n77_ss_chunk3 P cx A B N k k' st).bind (n77_ss_walk3 P cx A B N (k' :: rest))
  | _, st => some st

/-- **The check of a segment** `[A, B]` with the chunk list `ks` (from `0` to `N`). -/
def n77_ss_seg3 (P : n77_c_Par) (cx : n77_ss_Ctx) (A B : CBall) (N : ℕ) (ks : List ℕ) : Bool :=
  n77_c_listOK N ks &&
    match n77_ss_val3 P cx A with
    | some L => (n77_ss_walk3 P cx A B N ks L).isSome
    | none => false

/-- The check at the first point of an infinite ray: `Im(u_k·D) ≥ (n_k/d_k)·|w − w₀|` on `W`. -/
def n77_ss_ptOK3 (P : n77_c_Par) (cx : n77_ss_Ctx) (W : CBall) : Bool :=
  match n77_ss_val3 P cx W with
  | some L => decide (P.n1 * n77_c_nUp (add W (neg cx.B0)) ≤ P.d1 * L.1 ∧
      P.n2 * n77_c_nUp (add W (neg cx.B0)) ≤ P.d2 * L.2)
  | none => false

theorem n77_ss_val3_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) {w : ℂ} {W : CBall}
    (hw : Mem w W) {L : ℤ × ℤ} (h : n77_ss_val3 P cx W = some L) :
    (L.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 w).im ∧ (L.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 w).im := by
  unfold n77_ss_val3 at h
  obtain ⟨Vw, hVw, rfl⟩ := Option.map_eq_some_iff.1 h
  have hS := S_pos
  set ac : ℝ := (cx.ac : ℝ) / S
  have hmV := n77_ss_mem_vB3 (n77_c_mem_pt cx.ac) hw hVw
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

theorem n77_ss_chunk3_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {A B : ℂ} {Ab Bb : CBall}
    (hA : Mem A Ab) (hB : Mem B Bb) {N k k' : ℤ} (hN : 0 < N) {st st' : ℤ × ℤ}
    (h : n77_ss_chunk3 P cx Ab Bb N k k' st = some st')
    (hI : (st.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N k)).im ∧
      (st.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N k)).im) :
    ((st'.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N k')).im ∧
      (st'.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N k')).im) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, n77_ss_Pt P a w0 u1 u2 (n77_ss_xk A B N k +
        τ * (n77_ss_xk A B N k' - n77_ss_xk A B N k)) := by
  unfold n77_ss_chunk3 at h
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
  have hLb := n77_ss_val3_spec hc hu1 hu2 hq hL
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

lemma n77_ss_chunk3_lt {P : n77_c_Par} {cx : n77_ss_Ctx} {A B : CBall} {N k k' : ℤ}
    {st st' : ℤ × ℤ} (h : n77_ss_chunk3 P cx A B N k k' st = some st') : k < k' := by
  unfold n77_ss_chunk3 at h
  simp only at h
  split_ifs at h with hk
  exact hk.2.1

theorem n77_ss_walk3_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {A B : ℂ} {Ab Bb : CBall}
    (hA : Mem A Ab) (hB : Mem B Bb) {N : ℤ} (hN : 0 < N) :
    ∀ (l : List ℕ) (k : ℕ) (st st' : ℤ × ℤ), n77_ss_walk3 P cx Ab Bb N (k :: l) st = some st' →
      ((st.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N k)).im ∧
        (st.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N k)).im) →
      (l ≠ [] → ∀ t ∈ Icc ((k : ℝ) / N) ((((k :: l).getLast (List.cons_ne_nil _ _) : ℕ) : ℝ) /
        N), n77_ss_Pt P a w0 u1 u2 (A + (t : ℂ) * (B - A))) := by
  intro l
  induction l with
  | nil => intro k st st' _ _ h; exact absurd rfl h
  | cons k' rest ih =>
    intro k st st' h hI _ t ht
    simp only [n77_ss_walk3] at h
    obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hlt := n77_ss_chunk3_lt h1
    obtain ⟨hI1, hpts⟩ := n77_ss_chunk3_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hA hB hN h1 hI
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

/-- **A segment** `[A, B]` with `A ∈ Ab`, `B ∈ Bb` passing `n77_ss_seg3` is certified. -/
theorem n77_ss_seg3_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {A B : ℂ} {Ab Bb : CBall}
    (hA : Mem A Ab) (hB : Mem B Bb) {N : ℕ} {ks : List ℕ} (h : n77_ss_seg3 P cx Ab Bb N ks = true) :
    ∀ t ∈ Icc (0 : ℝ) 1, n77_ss_Pt P a w0 u1 u2 (A + (t : ℂ) * (B - A)) := by
  unfold n77_ss_seg3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i L hL
  obtain ⟨st', hst⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨l, rfl, hl0, hlast, hN⟩ := n77_c_listOK_spec hl
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hI := n77_ss_val3_spec hc hu1 hu2 hA hL
  have hI0 : (L.1 : ℝ) / S ≤ (u1 * n77_c_D a w0 (n77_ss_xk A B N ((0 : ℕ) : ℤ))).im ∧
      (L.2 : ℝ) / S ≤ (u2 * n77_c_D a w0 (n77_ss_xk A B N ((0 : ℕ) : ℤ))).im := by
    rw [Nat.cast_zero, n77_ss_xk_zero]; exact hI
  have key := n77_ss_walk3_spec hc hu1 hu2 hn1 hd1 hn2 hd2 hA hB hN' l 0 L st' hst hI0 hl0
  intro t ht
  refine key t ?_
  rw [hlast]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [div_self this] using ht

theorem n77_ss_ptOK3_spec {P : n77_c_Par} {cx : n77_ss_Ctx} {a : ℝ} {w0 u1 u2 : ℂ}
    (hc : n77_ss_CtxOK cx a w0) (hu1 : Mem u1 P.u1) (hu2 : Mem u2 P.u2) (hn1 : 0 ≤ P.n1)
    (hd1 : 0 < P.d1) (hn2 : 0 ≤ P.n2) (hd2 : 0 < P.d2) {w : ℂ} {W : CBall} (hw : Mem w W)
    (h : n77_ss_ptOK3 P cx W = true) :
    (P.n1 : ℝ) / P.d1 * ‖w - w0‖ ≤ (u1 * n77_c_D a w0 w).im ∧
      (P.n2 : ℝ) / P.d2 * ‖w - w0‖ ≤ (u2 * n77_c_D a w0 w).im := by
  unfold n77_ss_ptOK3 at h
  split at h
  swap
  · exact absurd h (by simp)
  rename_i L hL
  simp only [decide_eq_true_eq] at h
  have hv := n77_ss_val3_spec hc hu1 hu2 hw hL
  have hR : ‖w - w0‖ ≤ (n77_c_nUp (add W (neg cx.B0)) : ℝ) / S := by
    have := n77_c_norm_le (mem_add hw (mem_neg hc.hw0)); rwa [← sub_eq_add_neg] at this
  exact ⟨(n77_c_ratio hn1 hd1 h.1 hR).trans hv.1, (n77_c_ratio hn2 hd2 h.2 hR).trans hv.2⟩

end MockTheta.N77
