module

public import MockTheta.N77SSpec362
public import MockTheta.N77SZ1Defs
import Mathlib.Tactic

/-!
# Soundness of the check of one box for v270 Lemma P365

`n77_ss_boxZ_spec`: if `n77_ss_boxZ b cf = true`, then `n77_ss_P365 b a` for every `a` with
`x₀ ≤ a·S ≤ x₁`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The pieces of `C_a` of Lemma P365, given the property (i) on the two rays and the line. -/
lemma n77_ss_finZ {w0 d : ℂ} {η sR sT RL Rk SL SR : ℝ} {Q : ℂ → Prop}
    (r2 : 0 < d.im) (hη : -1 ≤ η) (eR : sR * d.im = -w0.im - 1) (eT : sT * d.im = η - w0.im)
    (hsR2 : -SR ≤ sR) (hsT2 : sT ≤ SL) (hleft : ∀ r : ℝ, r ≤ RL → Q ((r : ℂ) + η * I))
    (hline : ∀ s : ℝ, -SR ≤ s → s ≤ SL → Q (w0 + s * d))
    (hlow : ∀ r : ℝ, Rk ≤ r → Q ((r : ℂ) - I))
    (hPRre : Rk ≤ (w0 + sR * d).re) (htopRL : (w0 + sT * d).re ≤ RL) :
    ∀ w : ℂ, ((∃ r : ℝ, r ≤ (w0 + sT * d).re ∧ w = r + η * I) ∨
      (∃ s ∈ Icc sR sT, w = w0 + s * d) ∨ ∃ r : ℝ, (w0 + sR * d).re ≤ r ∧ w = r - I) →
      Q w ∧ (-1 ≤ w.im ∧ w.im ≤ η) := by
  intro w hw
  rcases hw with ⟨r, hr, rfl⟩ | ⟨s, ⟨hs1, hs2⟩, rfl⟩ | ⟨r, hr, rfl⟩
  · refine ⟨hleft r (hr.trans htopRL), ?_⟩
    have e : ((r : ℂ) + η * I).im = η := by simp
    rw [e]
    exact ⟨hη, le_rfl⟩
  · refine ⟨hline s (hsR2.trans hs1) (hs2.trans hsT2), ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hs1 r2.le
    have h2 := mul_le_mul_of_nonneg_right hs2 r2.le
    have e : (w0 + s * d).im = w0.im + s * d.im := by simp
    rw [e]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨hlow r (hPRre.trans hr), ?_⟩
    have e : ((r : ℂ) - I).im = -1 := by simp
    rw [e]
    exact ⟨le_rfl, by linarith⟩

set_option maxHeartbeats 800000 in
-- the proof has many `linarith` steps in a large context
/-- **Soundness of the check of one box** for Lemma P365. -/
theorem n77_ss_boxZ_spec {b : n77_ss_Box} {cf : n77_ss_Cfg} (h : n77_ss_boxZ b cf = true)
    {a : ℝ} (ha0 : (cf.x0 : ℝ) ≤ a * S) (ha1 : a * S ≤ cf.x1) (ha95 : 0.95 ≤ a) :
    n77_ss_P365 b a := by
  unfold n77_ss_P365 n77_ss_onZ
  unfold n77_ss_boxZ at h
  obtain ⟨v, hv, rfl⟩ : ∃ v, n77_ss_boxOZ b cf = some v ∧ v = true := by
    cases hO : n77_ss_boxOZ b cf with
    | none => rw [hO] at h; exact absurd h (by decide)
    | some v => rw [hO] at h; exact ⟨v, rfl, h⟩
  obtain ⟨B0, hB0, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨cx, hcx, h⟩ := Option.map_eq_some_iff.1 hv
  unfold n77_ss_boxTZ at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hgeo, hcore⟩, hup⟩, hdn⟩, hpL⟩, hpR⟩ := h
  simp only [n77_ss_geoZ, decide_eq_true_eq] at hgeo
  obtain ⟨g1, g2, g3, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩ := hgeo
  have hS := S_pos
  set w0 := n76_r_w0 a with hw0def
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
  have r3 : (94 / 100 : ℝ) ≤ (cf.x0 : ℝ) / S := by have := cq g3; push_cast at this; exact this
  have r5 : (cf.x1 : ℝ) / S ≤ 1 := by have := cq g5; push_cast at this; exact this
  have hxa : (cf.x0 : ℝ) / S ≤ a := by rw [div_le_iff₀ hS]; exact ha0
  have hxb : a ≤ (cf.x1 : ℝ) / S := by rw [le_div_iff₀ hS]; exact ha1
  have ha1' : a ≤ 1 := by linarith
  have r6 : η < pL - 9 / 5 := by
    have := cq' g6; push_cast [n77_ss_cast_qeta] at this; exact this
  have r7 : 11 / 5 * δi ≤ η - wiH := by
    have := cq g7; push_cast [n77_ss_cast_qdi, n77_ss_cast_qeta] at this; exact this
  have r8 : 11 / 5 * δi ≤ wiL + 1 := by
    have := cq g8; push_cast [n77_ss_cast_qdi] at this; exact this
  have r9 : η - wiL ≤ (cf.SL : ℝ) / 10 ^ 4 * δi := by
    have := cq g9; push_cast [n77_ss_cast_qdi, n77_ss_cast_qeta] at this; exact this
  have r10 : wiH + 1 ≤ (cf.SR : ℝ) / 10 ^ 4 * δi := by
    have := cq g10; push_cast [n77_ss_cast_qdi] at this; exact this
  have r11 : wrH + (η - wiH) * δr / δi ≤ (cf.RL : ℝ) / 10 ^ 4 := by
    have := cq g11; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr, n77_ss_cast_qeta] at this
    exact this
  have r12 : (cf.RL : ℝ) / 10 ^ 4 ≤ -1 := by have := cq g12; push_cast at this; exact this
  have r13 : 1 / 5 ≤ η - 2 * pH * (1 - (cf.x0 : ℝ) / S) - 56 / 100 := by
    have := cq g13; push_cast [n77_ss_cast_qeta] at this; exact this
  have r14 : (0 : ℝ) ≤ (cf.Rk : ℝ) / 10 ^ 4 := by
    have : (0 : ℝ) ≤ cf.Rk := by exact_mod_cast g14
    positivity
  have r15 : (cf.Rk : ℝ) / 10 ^ 4 ≤ wrL + (wiL + 1) * (-δr / δi) := by
    have := cq g15; push_cast [n77_ss_cast_qdi, n77_ss_cast_qdr] at this; exact this
  have r16 : (0 : ℝ) < cf.sc := by exact_mod_cast g16
  have r17 : (cf.sc : ℝ) < cf.SL := by exact_mod_cast g17
  have r18 : (cf.sc : ℝ) < cf.SR := by exact_mod_cast g18
  obtain ⟨hpL', hpH'⟩ := n77_ss_pi_q
  -- `w₀`
  have hw0B : Mem w0 B0 := n76_r_mem_w0B ha0 ha1 hB0
  have hV1 : n51_gV1 a w0 = 0 := n76_r_V1_w0 ha95 ha1'
  obtain ⟨hc, hcxB, -⟩ := n77_ss_cx_spec hcx ha0 ha1 hw0B hV1
  obtain ⟨b1, b2, b3, b4⟩ := n77_ss_bounds hw0B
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
  -- the ray `r − i`
  have hPR : Mem (((Rk : ℝ) : ℂ) - I) (n77_c_qB (10 ^ 4) cf.Rk (-10 ^ 4)) := by
    have e : n77_c_qv (10 ^ 4) cf.Rk (-10 ^ 4) = ((Rk : ℝ) : ℂ) - I := by
      simp only [n77_c_qv, Rk]; push_cast; field_simp; ring
    rw [← e]; exact n77_c_mem_qB (by norm_num) _ _
  have hPRv := n77_ss_pt362 (n77_ss_ptOK_spec hc n77_ss_mem_u1 n77_ss_mem_u2 hn1 hd1 hn2 hd2
    hPR hpR)
  have hlow : ∀ r : ℝ, Rk ≤ r → Q ((r : ℂ) - I) := by
    intro r hr
    have ht : 0 ≤ r - Rk := by linarith
    have hray := n77_ss_rayLow ha1' (P := Rk) r14 ht
    rw [show Rk + (r - Rk) = r by ring] at hray
    refine n77_ss_ray_comb ht (by norm_num) ?_ hPRv hray
    have e : ‖((r : ℂ) - I) - (((Rk : ℝ) : ℂ) - I)‖ = r - Rk := by
      rw [show ((r : ℂ) - I) - (((Rk : ℝ) : ℂ) - I) = ((r - Rk : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg ht]
    have := norm_sub_le_norm_sub_add_norm_sub ((r : ℂ) - I) (((Rk : ℝ) : ℂ) - I) w0
    linarith
  -- facts on the line
  have hlre : ∀ s : ℝ, (w0 + s * d).re = w0.re + s * δr := fun s ↦ by simp [δr]
  have hsR : n77_ss_sRZ b a = -(w0.im + 1) / δi := rfl
  have hsT : n77_ss_sTZ b a = (η - w0.im) / δi := rfl
  have eR : n77_ss_sRZ b a * δi = -w0.im - 1 := by rw [hsR]; field_simp; ring
  have eT : n77_ss_sTZ b a * δi = η - w0.im := by rw [hsT]; field_simp
  have hsR1 : n77_ss_sRZ b a ≤ -2.2 := by
    rw [hsR, div_le_iff₀ r2]; norm_num; linarith
  have hsT1 : 2.2 ≤ n77_ss_sTZ b a := by
    rw [hsT, le_div_iff₀ r2]; norm_num; linarith
  have hsR2 : -SR ≤ n77_ss_sRZ b a := by
    have : SR * δi = (cf.SR : ℝ) / 10 ^ 4 * δi := rfl
    rw [hsR, le_div_iff₀ r2]; linarith
  have hsT2 : n77_ss_sTZ b a ≤ SL := by
    have : SL * δi = (cf.SL : ℝ) / 10 ^ 4 * δi := rfl
    rw [hsT, div_le_iff₀ r2]; linarith
  have hPRre : Rk ≤ (w0 + n77_ss_sRZ b a * d).re := by
    rw [hlre, hsR]
    have e : -(w0.im + 1) / δi * δr = (w0.im + 1) * (-δr / δi) := by field_simp
    have hk : 0 ≤ -δr / δi := div_nonneg (by linarith) r2.le
    rw [e]
    have := mul_le_mul_of_nonneg_right (show wiL + 1 ≤ w0.im + 1 by linarith) hk
    have : Rk = (cf.Rk : ℝ) / 10 ^ 4 := rfl
    linarith
  have htopRL : (w0 + n77_ss_sTZ b a * d).re ≤ RL := by
    rw [hlre, hsT]
    have := n77_ss_lin_bound (c := η) b2 b4 r1 r2
    have : RL = (cf.RL : ℝ) / 10 ^ 4 := rfl
    linarith
  have hη3 : η < π - 1.8 := by norm_num at r6 ⊢; linarith
  have hη1 : -1 ≤ η := by
    have : 0 ≤ 11 / 5 * δi := by positivity
    linarith
  refine and_assoc.1 ⟨?_, hη3, hsR1, hsT1⟩
  simp only [← imp_and, ← forall_and]
  exact n77_ss_finZ (Q := Q) r2 hη1 eR eT hsR2 hsT2 hleft hline hlow hPRre htopRL

end MockTheta.N77
