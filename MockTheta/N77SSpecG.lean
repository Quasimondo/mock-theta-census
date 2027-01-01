module

public import MockTheta.N77SSpec362
public import MockTheta.N77SBoxG
import Mathlib.Tactic

/-!
# Soundness of the check of one box with the bound `s_m`

`n77_ss_boxG_spec`: if `n77_ss_boxG sm b cf = true`, then `n77_ss_P362G sm b a` for every `a`
with `x₀ ≤ a·S ≤ x₁` (the proof of `n77_ss_box362_spec` with the changes of
`MockTheta.N77SBoxG`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

set_option maxHeartbeats 800000 in
-- the proof has many `linarith` steps in a large context
/-- **Soundness of the check of one box** with the bound `s_m`. -/
theorem n77_ss_boxG_spec {sm : ℚ} {b : n77_ss_Box} {cf : n77_ss_Cfg}
    (h : n77_ss_boxG sm b cf = true) {a : ℝ} (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) :
    n77_ss_P362G sm b a := by
  unfold n77_ss_P362G n77_ss_onC n77_ss_top n77_ss_uB n77_ss_uT
  unfold n77_ss_boxG at h
  obtain ⟨v, hv, rfl⟩ : ∃ v, n77_ss_boxOG sm b cf = some v ∧ v = true := by
    cases hO : n77_ss_boxOG sm b cf with
    | none => rw [hO] at h; exact absurd h (by decide)
    | some v => rw [hO] at h; exact ⟨v, rfl, h⟩
  obtain ⟨B0, hB0, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨cx, hcx, h⟩ := Option.map_eq_some_iff.1 hv
  unfold n77_ss_boxTG at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hgeo, hcore⟩, hup⟩, hdn⟩, hpL⟩, hpR⟩, hray⟩ := h
  simp only [n77_ss_geoG, decide_eq_true_eq] at hgeo
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, gC⟩ :=
    hgeo
  have hS := S_pos
  set w0 := n77_ss_w0 a with hw0def
  set d := n77_ss_dir b with hddef
  set δr := d.re with hδr
  set δi := d.im with hδi
  set η := n77_ss_etaL b with hηdef
  set wrL : ℝ := ((n77_ss_rL B0 : ℚ) : ℝ)
  set wrH : ℝ := ((n77_ss_rH B0 : ℚ) : ℝ)
  set wiL : ℝ := ((n77_ss_iL B0 : ℚ) : ℝ)
  set wiH : ℝ := ((n77_ss_iH B0 : ℚ) : ℝ)
  set pL : ℝ := ((n77_ss_pL : ℚ) : ℝ)
  set pH : ℝ := ((n77_ss_pH : ℚ) : ℝ)
  have cq : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h ↦ Rat.cast_le.2 h
  have cq' : ∀ {x y : ℚ}, x < y → (x : ℝ) < y := fun h ↦ Rat.cast_lt.2 h
  have r1 : δr < 0 := by have := cq' g1; push_cast [n77_ss_cast_qdr] at this; exact this
  have r2 : 0 < δi := by have := cq' g2; push_cast [n77_ss_cast_qdi] at this; exact this
  have r3 : (0 : ℝ) < (cf.x0 : ℝ) / S := by have := cq' g3; push_cast at this; exact this
  have r5 : (cf.x1 : ℝ) / S < 1 := by have := cq' g5; push_cast at this; exact this
  obtain ⟨hapos, halt, hxa, hxb⟩ := n77_ss_a_facts hS r3 r5 ha0 ha1
  have r6 : wiH < pL - 1 / 2 := by have := cq' g6; push_cast at this; exact this
  have r0 : (0 : ℝ) < sm := by exact_mod_cast g0
  have r7 : (sm : ℝ) * δi ≤ wiL := by
    have := cq g7; push_cast [n77_ss_cast_qdi] at this; exact this
  have r8 : wiH ≤ (cf.SR : ℝ) / 10 ^ 4 * δi := by
    have := cq g8; push_cast [n77_ss_cast_qdi] at this; exact this
  have r9 : (cf.Rk : ℝ) / 10 ^ 4 ≤ wrL - wiL * δr / δi := by
    have := cq g9; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have r10 : η < 3 * pL - 1 / 10 := by
    have := cq' g10; push_cast [n77_ss_cast_qeta] at this; exact this
  have r11 : -9 / 20 ≤ (cf.Rk : ℝ) / 10 ^ 4 := by have := cq g11; push_cast at this; exact this
  have r12 : (cf.RL : ℝ) / 10 ^ 4 ≤ -1 := by have := cq g12; push_cast at this; exact this
  have r13 : 1 / 5 ≤ η - 2 * pH * (1 - (cf.x0 : ℝ) / S) - 56 / 100 := by
    have := cq g13; push_cast [n77_ss_cast_qeta] at this; exact this
  have r14 : 1 / 20 ≤ 2 * pL * (1 - (cf.x1 : ℝ) / S) := by
    have := cq g14; push_cast at this; exact this
  have r15 : (0 : ℝ) < cf.sc := by exact_mod_cast g15
  have r16 : (cf.sc : ℝ) < cf.SL := by exact_mod_cast g16
  have r17 : (cf.sc : ℝ) < cf.SR := by exact_mod_cast g17
  obtain ⟨hpL', hpH'⟩ := n77_ss_pi_q
  -- `w₀`
  have hw0B : Mem w0 B0 := n77_c_mem_w0B ha0 ha1 hapos halt hB0
  have hV1 : n51_gV1 a w0 = 0 := (n76_h_W_facts hapos halt).2.2.2.2
  obtain ⟨hc, hcxB, -⟩ := n77_ss_cx_spec hcx ha0 ha1 hw0B hV1
  obtain ⟨b1, b2, b3, b4⟩ := n77_ss_bounds hw0B
  have hwi0 : 0 < w0.im := by have := mul_pos r0 r2; linarith
  have hn1 : 0 ≤ n77_c_P362.n1 := by simp [n77_c_P362]
  have hd1 : 0 < n77_c_P362.d1 := by simp [n77_c_P362]
  have hn2 : 0 ≤ n77_c_P362.n2 := by simp [n77_c_P362]
  have hd2 : 0 < n77_c_P362.d2 := by simp [n77_c_P362]
  have hw0c : Mem w0 cx.B0 := by rw [hcxB]; exact hw0B
  set sc : ℝ := (cf.sc : ℝ) / 10 ^ 4
  set SL : ℝ := (cf.SL : ℝ) / 10 ^ 4
  set SR : ℝ := (cf.SR : ℝ) / 10 ^ 4
  set RL : ℝ := (cf.RL : ℝ) / 10 ^ 4
  set Rk : ℝ := (cf.Rk : ℝ) / 10 ^ 4
  have hsc0 : 0 < sc := by positivity
  have hscL : sc < SL := by simp only [sc, SL]; linarith
  have hscR : sc < SR := by simp only [sc, SR]; linarith
  -- the property (i) at a point
  set Q : ℂ → Prop := fun w ↦ 1 / 20 * min (‖w - w0‖ ^ 2) ‖w - w0‖ ≤
      (n51_gV a w - n51_gV a w0).im ∧ (n51_gV a w - n51_gV a w0).re ≤ 0 with hQ
  -- the line
  have hcM := n77_ss_mem_line cf.sc b
  have hcore' := n77_ss_core_spec hw0c hV1 n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2 hcM hcore
  have hup' := n77_ss_seg_spec hc n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2
    (mem_add hw0B hcM) (mem_add hw0B (n77_ss_mem_line cf.SL b)) hup
  have hdn' := n77_ss_seg_spec hc n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2
    (mem_add hw0B (n77_ss_mem_line_neg cf.sc b)) (mem_add hw0B (n77_ss_mem_line_neg cf.SR b)) hdn
  have hline : ∀ s : ℝ, -SR ≤ s → s ≤ SL → Q (w0 + s * d) :=
    n77_ss_line_cover (F := Q) hsc0 hscL hscR (fun t ht ↦ n77_ss_Pt362 (hcore' t ht))
      (fun t ht ↦ n77_ss_Pt362 (hup' t ht)) (fun t ht ↦ n77_ss_Pt362 (hdn' t ht))
  -- the left ray
  have hPL : Mem (((RL : ℝ) : ℂ) + (η : ℂ) * I) (n77_c_qB (10 ^ 6) (100 * cf.RL) b.eta) := by
    have e : n77_c_qv (10 ^ 6) (100 * cf.RL) b.eta = ((RL : ℝ) : ℂ) + (η : ℂ) * I := by
      simp only [n77_c_qv, RL, hηdef, n77_ss_etaL]; push_cast; ring
    rw [← e]; exact n77_c_mem_qB (by norm_num) _ _
  have hPLv := n77_ss_pt362 (n77_ss_ptOK_spec hc n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2
    hPL hpL)
  have hpi := Real.pi_pos
  have hrateL : 1 / 5 ≤ η - 2 * π * (1 - a) - 0.56 := by
    have : 2 * π * (1 - a) ≤ 2 * pH * (1 - (cf.x0 : ℝ) / S) :=
      n77_ss_rate_le hpi.le hpH' (by linarith) (by linarith)
    norm_num at r13 ⊢; linarith
  have hleft : ∀ r : ℝ, r ≤ RL → Q ((r : ℂ) + η * I) := by
    intro r hr
    have ht : 0 ≤ RL - r := by linarith
    have hw : (r : ℂ) + η * I = ((RL : ℝ) : ℂ) + (η : ℂ) * I - ((RL - r : ℝ) : ℂ) := by
      push_cast; ring
    have hray := n77_c_rayL (a := a) (μ := 1 / 5) (P := ((RL : ℝ) : ℂ) + (η : ℂ) * I)
      (by simp; linarith) (by simpa using hrateL) ht
    rw [hw]
    refine n77_ss_ray_comb ht (by norm_num) ?_ hPLv hray
    rw [show ((RL : ℝ) : ℂ) + (η : ℂ) * I - ((RL - r : ℝ) : ℂ) - w0 =
      (((RL : ℝ) : ℂ) + (η : ℂ) * I - w0) - ((RL - r : ℝ) : ℂ) by ring]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg ht])
  -- the real axis
  have hPR : Mem ((Rk : ℝ) : ℂ) (n77_c_qB (10 ^ 4) cf.Rk 0) := by
    have := n77_ss_mem_q (show (0 : ℤ) < 10 ^ 4 by norm_num) cf.Rk
    convert this using 2; simp only [Rk]; norm_num
  have hPRv := n77_ss_pt362 (n77_ss_ptOK_spec hc n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2
    hPR hpR)
  have hrateR : 1 / 20 ≤ 2 * π * (1 - a) := by
    have : 2 * pL * (1 - (cf.x1 : ℝ) / S) ≤ 2 * π * (1 - a) :=
      n77_ss_rate_le (by linarith) hpL' (by linarith) (by linarith)
    linarith
  have haxis : ∀ r : ℝ, Rk ≤ r → Q (r : ℂ) := by
    intro r hr
    have ht : 0 ≤ r - Rk := by linarith
    have hray := n77_ss_rayAxisG a (P := Rk) r11 ht
    rw [show Rk + (r - Rk) = r by ring] at hray
    refine n77_ss_ray_comb ht hrateR ?_ hPRv hray
    have e : ‖(r : ℂ) - ((Rk : ℝ) : ℂ)‖ = r - Rk := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg ht]
    have := norm_sub_le_norm_sub_add_norm_sub (r : ℂ) ((Rk : ℝ) : ℂ) w0
    linarith
  -- facts on the line
  have hlre : ∀ s : ℝ, (w0 + s * d).re = w0.re + s * δr := fun s ↦ by simp [δr]
  have hlim : ∀ s : ℝ, (w0 + s * d).im = w0.im + s * δi := fun s ↦ by simp [δi]
  have hsR : n77_ss_sR b a = -w0.im / δi := rfl
  have hsR1 : n77_ss_sR b a ≤ -(sm : ℝ) := by
    rw [hsR, div_le_iff₀ r2]; linarith
  have hsR2 : -SR ≤ n77_ss_sR b a := by
    have : SR * δi = (cf.SR : ℝ) / 10 ^ 4 * δi := rfl
    rw [hsR, le_div_iff₀ r2]; linarith
  have hPRre : Rk ≤ (w0 + n77_ss_sR b a * d).re := by
    rw [hlre, hsR]
    have e : -w0.im / δi * δr = w0.im * (-δr / δi) := by field_simp
    have e2 : wrL - wiL * δr / δi = wrL + wiL * (-δr / δi) := by ring
    have hk : 0 ≤ -δr / δi := div_nonneg (by linarith) r2.le
    rw [e]; rw [e2] at r9
    have := mul_le_mul_of_nonneg_right b3 hk
    have : Rk = (cf.Rk : ℝ) / 10 ^ 4 := rfl
    linarith
  -- `π − Im w₀`, `η_L`
  have hpw : 1 / 2 < π - w0.im := by linarith
  have hη3 : η < 3 * π - 0.1 := by norm_num at r10 ⊢; linarith
  have hη0 : 0 < η := by
    have : 0 ≤ 2 * pH * (1 - (cf.x0 : ℝ) / S) := by
      have : 0 ≤ 1 - (cf.x0 : ℝ) / S := by linarith
      have : 0 ≤ pH := by linarith
      positivity
    linarith
  -- the line above the height `π` lies in `Re w < 0` (`x_π < 0`)
  have hxpi : wrH + (pL - wiH) * δr / δi < 0 → ∀ s : ℝ, π ≤ w0.im + s * δi →
      w0.re + s * δr < 0 := by
    intro hx s hs
    have h1' : π - w0.im ≤ s * δi := by linarith
    have h1 : (π - w0.im) / δi ≤ s := (div_le_iff₀ r2).2 h1'
    have h2 : s * δr ≤ (π - w0.im) / δi * δr := mul_le_mul_of_nonpos_right h1 r1.le
    have h3 := n77_ss_lin_bound (c := π) b2 b4 r1 r2
    have e : (π - wiH) * δr / δi ≤ (pL - wiH) * δr / δi := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonpos_right (by linarith) (div_nonpos_of_nonpos_of_nonneg r1.le r2.le)
    linarith
  -- common facts
  clear ha0 ha1 r3 r5 r13 r14 hxa hxb g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17
    hcore hup hdn hpL hpR hcore' hup' hdn' hB0 hcx hv
  obtain ⟨sq1, sq2⟩ := n77_ss_sqrt3
  have sq1' : 17320508 / 10 ^ 7 ≤ √3 := by have := sq1; norm_num at this ⊢; linarith
  have sq2' : √3 ≤ 17320509 / 10 ^ 7 := by have := sq2; norm_num at this ⊢; linarith
  have eR : n77_ss_sR b a * δi = -w0.im := by rw [hsR]; field_simp
  cases hcB : b.caseB with
  | false =>
  simp only [hcB, Bool.false_eq_true, ↓reduceIte, false_and, false_or] at gC ⊢
  obtain ⟨c1, c2, c3, c4⟩ := gC
  have a1 : (sm : ℝ) * δi ≤ η - wiH := by
    have := cq c1; push_cast [n77_ss_cast_qdi, n77_ss_cast_qeta] at this; exact this
  have a2 : η - wiL ≤ SL * δi := by
    have := cq c2; push_cast [n77_ss_cast_qdi, n77_ss_cast_qeta] at this; exact this
  have a3 : wrH + (η - wiH) * δr / δi ≤ RL := by
    have := cq c3; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr, n77_ss_cast_qeta] at this
    exact this
  have a4 : η < pL ∨ (pH < η ∧ wrH + (η - wiH) * δr / δi + 17320509 / 10 ^ 7 * (η - pL) ≤ 0 ∧
      wrH + (pL - wiH) * δr / δi < 0) := by
    rcases c4 with c4 | ⟨c5, c6, c7⟩
    · left; have := cq' c4; push_cast [n77_ss_cast_qeta] at this; exact this
    · right
      refine ⟨by have := cq' c5; push_cast [n77_ss_cast_qeta] at this; exact this, ?_, ?_⟩
      · have := cq c6; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr, n77_ss_cast_qeta] at this
        exact this
      · have := cq' c7; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have hsTv : n77_ss_sT b a = (η - w0.im) / δi := by
    rw [n77_ss_sT, ite_eq_right_of_eq_false _ _ (by simp [hcB])]
  have hsT1 : (sm : ℝ) ≤ n77_ss_sT b a := by
    rw [hsTv, le_div_iff₀ r2]; linarith
  have hsT2 : n77_ss_sT b a ≤ SL := by
    rw [hsTv, div_le_iff₀ r2]; linarith
  have eT : n77_ss_sT b a * δi = η - w0.im := by rw [hsTv]; field_simp
  have htopre : (w0 + n77_ss_sT b a * d).re ≤ wrH + (η - wiH) * δr / δi := by
    rw [hlre, hsTv]; exact n77_ss_lin_bound b2 b4 r1 r2
  have hlamT : π < η → wrH + (η - wiH) * δr / δi + 17320509 / 10 ^ 7 * (η - pL) ≤ 0 →
      (w0 + n77_ss_sT b a * d).re + √3 * (η - π) ≤ 0 := by
    intro h1 h2
    have t1 := mul_le_mul_of_nonneg_right sq2' (show 0 ≤ η - π by linarith)
    have t2 : (17320509 / 10 ^ 7 : ℝ) * (η - π) ≤ 17320509 / 10 ^ 7 * (η - pL) := by
      have : η - π ≤ η - pL := by linarith
      linarith
    linarith only [t1, t2, h2, htopre]
  have hA4 : η < π ∨ (π < η ∧ (w0 + n77_ss_sT b a * d).re + √3 * (η - π) ≤ 0 ∧
      ∀ s : ℝ, π ≤ w0.im + s * δi → w0.re + s * δr < 0) := by
    rcases a4 with a4 | ⟨a6, a5, a7⟩
    · left; linarith
    · right; exact ⟨by linarith, hlamT (by linarith) a5, hxpi a7⟩
  refine and_assoc.1 ⟨?_, hη3, hpw, hsR1, hsT1⟩
  simp only [← imp_and, ← forall_and]
  exact n77_ss_finA (Q := Q) r2 hη0 eR eT hsR2 hsT2 hleft hline haxis hPRre
    (htopre.trans a3) hA4
  | true =>
  simp only [hcB, ↓reduceIte, true_and] at gC ⊢
  simp only [hcB, Bool.true_eq_false, false_or] at hray
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := gC
  set sB0 : ℝ := (cf.sBlo : ℝ) / 10 ^ 6
  set sB1 : ℝ := (cf.sBhi : ℝ) / 10 ^ 6
  set U0 : ℝ := (cf.U0 : ℝ) / 10 ^ 4
  have l1 : pH < η := by have := cq' k1; push_cast [n77_ss_cast_qeta] at this; exact this
  have l2 : 0 < δr / 2 + 17320508 / 10 ^ 7 / 2 * δi := by
    have := cq' k2; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have l3 : sB0 * (δr / 2 + 17320509 / 10 ^ 7 / 2 * δi) ≤
      -wrH / 2 + 17320508 / 10 ^ 7 / 2 * (pL - wiH) := by
    have := cq k3; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have l4 : -wrL / 2 + 17320509 / 10 ^ 7 / 2 * (pH - wiL) ≤
      sB1 * (δr / 2 + 17320508 / 10 ^ 7 / 2 * δi) := by
    have := cq k4; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have l5 : (sm : ℝ) ≤ sB0 := by have := cq k5; push_cast at this; exact this
  have l6 : sB1 ≤ SL := by have := cq k6; push_cast at this; exact this
  have l7 : pH < wiL + sB0 * δi := by
    have := cq' k7; push_cast [n77_ss_cast_qdi] at this; exact this
  have l8 : wiH + sB1 * δi ≤ η := by
    have := cq k8; push_cast [n77_ss_cast_qdi, n77_ss_cast_qeta] at this; exact this
  have l9 : U0 ≤ 2 * (wiL + sB0 * δi - pH) := by
    have := cq k9; push_cast [n77_ss_cast_qdi] at this; exact this
  have l10 : U0 < 2 * (η - pH) := by
    have := cq' k10; push_cast [n77_ss_cast_qeta] at this; exact this
  have l11 : -(17320508 / 10 ^ 7) * (η - pH) ≤ RL := by
    have := cq k11; push_cast [n77_ss_cast_qeta] at this; exact this
  have l12 : wrH + (pL - wiH) * δr / δi < 0 := by
    have := cq' k12; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have hrho0 : 0 < δr / 2 + √3 / 2 * δi := by
    have := mul_le_mul_of_nonneg_right sq1' r2.le
    linarith
  have hrhoe : (cexp (-(((π / 3 : ℝ) : ℂ) * I)) * d).re = δr / 2 + √3 / 2 * δi := by
    rw [n77_ss_ep]; simp [mul_re, δr, δi]; ring
  have hsTv : n77_ss_sT b a = -(w0.re / 2 + √3 / 2 * (w0.im - π)) / (δr / 2 + √3 / 2 * δi) := by
    rw [n77_ss_sT, ite_eq_left_of_eq_true _ _ (by simp [hcB]), hrhoe, n77_ss_lam_eq]
  have eT : n77_ss_sT b a * (δr / 2 + √3 / 2 * δi) = -(w0.re / 2 + √3 / 2 * (w0.im - π)) := by
    rw [hsTv, div_mul_cancel₀ _ hrho0.ne']
  have hsB0 : sB0 ≤ n77_ss_sT b a := by
    rw [hsTv, le_div_iff₀ hrho0]
    have h1 : sB0 * (δr / 2 + √3 / 2 * δi) ≤ sB0 * (δr / 2 + 17320509 / 10 ^ 7 / 2 * δi) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := mul_le_mul_of_nonneg_right sq2' r2.le
      linarith
    have h2 : 17320508 / 10 ^ 7 / 2 * (pL - wiH) ≤ √3 / 2 * (π - w0.im) := by
      have := mul_le_mul_of_nonneg_right sq1' (show 0 ≤ π - w0.im by linarith)
      have : (17320508 / 10 ^ 7 : ℝ) * (pL - wiH) ≤ 17320508 / 10 ^ 7 * (π - w0.im) := by
        linarith
      linarith
    linarith
  have hlw : 0 < -(w0.re / 2 + √3 / 2 * (w0.im - π)) := by
    rw [← eT]; exact mul_pos (by linarith) hrho0
  have hsB1p : 0 ≤ sB1 := by
    by_contra hcon; push Not at hcon
    have := mul_nonpos_of_nonpos_of_nonneg hcon.le l2.le
    have h2 : √3 / 2 * (π - w0.im) ≤ 17320509 / 10 ^ 7 / 2 * (pH - wiL) := by
      have := mul_le_mul_of_nonneg_right sq2' (show 0 ≤ π - w0.im by linarith)
      have : (17320509 / 10 ^ 7 : ℝ) * (π - w0.im) ≤ 17320509 / 10 ^ 7 * (pH - wiL) := by
        linarith
      linarith
    linarith
  have hsB1 : n77_ss_sT b a ≤ sB1 := by
    rw [hsTv, div_le_iff₀ hrho0]
    have h1 : sB1 * (δr / 2 + 17320508 / 10 ^ 7 / 2 * δi) ≤ sB1 * (δr / 2 + √3 / 2 * δi) := by
      refine mul_le_mul_of_nonneg_left ?_ hsB1p
      have := mul_le_mul_of_nonneg_right sq1' r2.le
      linarith
    have h2 : √3 / 2 * (π - w0.im) ≤ 17320509 / 10 ^ 7 / 2 * (pH - wiL) := by
      have := mul_le_mul_of_nonneg_right sq2' (show 0 ≤ π - w0.im by linarith)
      have : (17320509 / 10 ^ 7 : ℝ) * (π - w0.im) ≤ 17320509 / 10 ^ 7 * (pH - wiL) := by
        linarith
      linarith
    linarith
  have hsT1 : (sm : ℝ) ≤ n77_ss_sT b a := by linarith
  have hsT2 : n77_ss_sT b a ≤ SL := hsB1.trans l6
  have hImT1 : pH < w0.im + n77_ss_sT b a * δi := by
    have := mul_le_mul_of_nonneg_right hsB0 r2.le; linarith
  have hImT2 : w0.im + n77_ss_sT b a * δi ≤ η := by
    have := mul_le_mul_of_nonneg_right hsB1 r2.le; linarith
  have huB : ((w0 + n77_ss_sT b a * d).im - π) / n77_ss_e.im =
      2 * (w0.im + n77_ss_sT b a * δi - π) := by
    rw [hlim, n77_ss_e_im]; ring
  have huT : (η - π) / n77_ss_e.im = 2 * (η - π) := by rw [n77_ss_e_im]; ring
  rw [huB, huT]
  have hU0 : U0 ≤ 2 * (w0.im + n77_ss_sT b a * δi - π) := by
    have := mul_le_mul_of_nonneg_right hsB0 r2.le; linarith
  have htopRL : -(√3 / 2) * (2 * (η - π)) ≤ RL := by
    have := mul_le_mul_of_nonneg_right sq1' (show 0 ≤ η - π by linarith)
    have : (17320508 / 10 ^ 7 : ℝ) * (η - pH) ≤ 17320508 / 10 ^ 7 * (η - π) := by linarith
    linarith
  -- the piece on the ray of zeros
  have hA : Mem ((π : ℂ) * I + (U0 : ℂ) * n77_ss_e)
      (add (mulI piB) (mul (n77_c_qB (10 ^ 4) cf.U0 0) n77_ss_eB)) := by
    have := mem_add (mem_mulI mem_pi)
      (mem_mul (n77_ss_mem_q (show (0 : ℤ) < 10 ^ 4 by norm_num) cf.U0) n77_ss_mem_eB)
    convert this using 1; simp only [U0]; push_cast; ring
  have hB : Mem ((π : ℂ) * I + ((2 * (η - π) : ℝ) : ℂ) * n77_ss_e)
      (add (mulI piB) (mul (add (n77_c_qB (10 ^ 6) (2 * b.eta) 0) (neg (add piB piB)))
        n77_ss_eB)) := by
    have := mem_add (mem_mulI mem_pi) (mem_mul (mem_add
      (n77_ss_mem_q (show (0 : ℤ) < 10 ^ 6 by norm_num) (2 * b.eta)) (mem_neg (mem_add mem_pi
        mem_pi))) n77_ss_mem_eB)
    convert this using 1; simp only [hηdef, n77_ss_etaL]; push_cast; ring
  have hrayP := n77_ss_seg_spec hc n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2 hA hB hray
  have hRay : ∀ u : ℝ, U0 ≤ u → u ≤ 2 * (η - π) → Q ((π : ℂ) * I + (u : ℂ) * n77_ss_e) := by
    intro u hu1 hu2
    have hk : 0 < 2 * (η - π) - U0 := by linarith
    have hk' : ((2 * (η - π) - U0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have := n77_ss_Pt362 (hrayP ((u - U0) / (2 * (η - π) - U0)) ⟨div_nonneg (by linarith) hk.le,
      by rw [div_le_one hk]; linarith⟩)
    rwa [show (π : ℂ) * I + (U0 : ℂ) * n77_ss_e + (((u - U0) / (2 * (η - π) - U0) : ℝ) : ℂ) *
        ((π : ℂ) * I + ((2 * (η - π) : ℝ) : ℂ) * n77_ss_e - ((π : ℂ) * I + (U0 : ℂ) * n77_ss_e)) =
        (π : ℂ) * I + (u : ℂ) * n77_ss_e by
      push_cast at hk' ⊢; field_simp; ring] at this
  refine and_assoc.1 ⟨?_, hη3, hpw, hsR1, hsT1⟩
  simp only [← imp_and, ← forall_and]
  exact n77_ss_finB (Q := Q) r2 hη0 (by linarith) eR hrho0 eT (lt_of_le_of_lt hpH' hImT1) hImT2
    hsR2 hsT2 hleft (fun u hu1 hu2 ↦ hRay u (hU0.trans hu1) hu2) hline haxis hPRre htopRL (hxpi l12)

end MockTheta.N77
