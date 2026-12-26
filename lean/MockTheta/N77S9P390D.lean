module

public import MockTheta.N77S9P390M
import Mathlib.Tactic

/-!
# Bands of directions for v281 Lemma P390

`Λ(a, b; ε) = Λ_z(a, b)` at `z = t̂ = sin ε − i·cos ε` (`n77_s9_z`, `n77_s9_Lam`). For a band
`p₁/10⁴ ≤ ε ≤ p₂/10⁴`:

* `n77_s9_band`: from checked tables and a checked quadtree on the square
  `[A, A + H] × [0, H]` (over `U`), `Λ_z ≤ M` for every `z` of a ball `zB` with
  `σ ≤ Re z ≤ s_h`, all `a ≥ A/U`, `b ≥ 0` (off the square by `n77_s9_Lz_tail`);
* `n77_s9_band_eps`: the same for `z = t̂` with `ε` in the band, where the ball of `t̂ = −i·e^{iε}`
  comes from a ball of `iε` by `expB8`, `σ`, `s_h`, `cos ε` are bounded by balls of `e^{ip₁/10⁴}`,
  `e^{ip₂/10⁴}`, and `a ≥ π/(2cos ε) ≥ A/U`; conclusion `Λ ≤ 1.01·cos ε − 0.02`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set Metric QSeries.Ball QSeries.Ball.CBall
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

/-- `t̂ = sin ε − i·cos ε`. -/
def n77_s9_z (ε : ℝ) : ℂ := ⟨Real.sin ε, -Real.cos ε⟩

/-- `Λ(a, b; ε) = −(sin ε/2)(a² − ab + b²/2) + g₂(a; ε) + g₁(b; ε)` of v121. -/
def n77_s9_Lam (a b ε : ℝ) : ℝ := n77_s9_Lz (n77_s9_z ε) a b

lemma n77_s9_z_eq (ε : ℝ) : n77_s9_z ε = -I * cexp (I * ε) := by
  rw [show I * (ε : ℂ) = (ε : ℂ) * I by ring, Complex.exp_mul_I]
  apply Complex.ext <;> simp [n77_s9_z, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma n77_s9_mem_negI {w : ℂ} {E : CBall} (h : Mem w E) :
    Mem (-I * w) ⟨E.im, -E.re, E.rad⟩ := by
  have h1 := mem_neg (mem_mulI h)
  have e : -(I * w) = -I * w := by ring
  rw [e] at h1
  have e2 : (mulI E).neg = ⟨E.im, -E.re, E.rad⟩ := by
    unfold mulI CBall.neg; simp
  rwa [e2] at h1

lemma n77_s9_mem_Ieps {c r : ℤ} {p1 p2 : ℕ} (h1 : 10000 * (c - r) ≤ p1 * S)
    (h2 : p2 * S ≤ 10000 * (c + r)) {ε : ℝ} (he1 : (p1 : ℝ) / 10000 ≤ ε)
    (he2 : ε ≤ (p2 : ℝ) / 10000) : Mem (I * ε) ⟨0, c, r⟩ := by
  unfold Mem
  have hS := S_pos
  have e : I * (ε : ℂ) - (⟨0, c, r⟩ : CBall).c = (((ε - (c : ℝ) / S) : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [CBall.c]
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1' : 10000 * ((c : ℝ) - r) ≤ (p1 : ℝ) * S := by exact_mod_cast h1
  have h2' : (p2 : ℝ) * S ≤ 10000 * ((c : ℝ) + r) := by exact_mod_cast h2
  have a1 : (p1 : ℝ) / 10000 * S ≤ ε * S := mul_le_mul_of_nonneg_right he1 hS.le
  have a2 : ε * S ≤ (p2 : ℝ) / 10000 * S := mul_le_mul_of_nonneg_right he2 hS.le
  have e1 : (r : ℝ) / S = ((c : ℝ) + r) / S - (c : ℝ) / S := by ring
  have e2 : -((r : ℝ) / S) = ((c : ℝ) - r) / S - (c : ℝ) / S := by ring
  have b1 : ((c : ℝ) - r) / S ≤ ε := by rw [div_le_iff₀ hS]; nlinarith
  have b2 : ε ≤ ((c : ℝ) + r) / S := by rw [le_div_iff₀ hS]; nlinarith
  constructor <;> linarith

lemma n77_s9_mem_eip {p : ℕ} {E : CBall} (h : expB8 (mulI (ofRat p 10000)) = some E) :
    Mem (cexp (((p : ℝ) / 10000 : ℝ) * I)) E := by
  have := mem_expB8 (mem_mulI (mem_ofRat (p : ℤ) (by norm_num : (0 : ℤ) < 10000))) h
  convert this using 2
  push_cast; ring

lemma n77_s9_cos_sin_bounds {p : ℕ} {E : CBall} (h : expB8 (mulI (ofRat p 10000)) = some E) :
    ((E.re - E.rad : ℤ) : ℝ) / S ≤ Real.cos ((p : ℝ) / 10000) ∧
      Real.cos ((p : ℝ) / 10000) ≤ ((E.re + E.rad : ℤ) : ℝ) / S ∧
      ((E.im - E.rad : ℤ) : ℝ) / S ≤ Real.sin ((p : ℝ) / 10000) ∧
      Real.sin ((p : ℝ) / 10000) ≤ ((E.im + E.rad : ℤ) : ℝ) / S := by
  have hm := n77_s9_mem_eip h
  have h1 := n77_s9_re_of_mem hm
  have h2 := n77_s9_im_of_mem hm
  rw [Complex.exp_ofReal_mul_I_re] at h1
  rw [Complex.exp_ofReal_mul_I_im] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **A band**: the quadtree on `[A, A + H] × [0, H]` and the tails give `Λ_z ≤ M` for all
`a ≥ A/U`, `b ≥ 0`, uniformly for `z ∈ zB` with `σ ≤ Re z ≤ s_h`. -/
theorem n77_s9_band {zB : CBall} {sN hN : ℤ} {T1 T2 TD TI : List n77_s9_Ent} {M : ℚ} {A H : ℕ}
    {t : n77_s9_QT} (h1 : n77_s9_okM1 zB T1 = true) (h2 : n77_s9_okM2 zB T2 = true)
    (hD : n77_s9_okD sN TD = true) (hI : n77_s9_okI sN TI = true) (hs : 0 < sN)
    (hc : n77_s9_chkL sN hN T1 T2 TD TI M A 0 H t = true)
    (htA : (99225 / 10000 : ℚ) / (3 * n77_s9_v sN) - M ≤ n77_s9_v sN / 4 * n77_s9_p (A + H) ^ 2)
    (htB : (99225 / 10000 : ℚ) / (3 * n77_s9_v sN) - M ≤ n77_s9_v sN / 8 * n77_s9_p H ^ 2)
    {z : ℂ} (hz : Mem z zB) (hsl : (sN : ℝ) / S ≤ z.re) (hsh : z.re ≤ (hN : ℝ) / S)
    {a b : ℝ} (ha : n77_s9_pt A ≤ a) (hb : 0 ≤ b) : n77_s9_Lz z a b ≤ M := by
  have H0 : n77_s9_Hyp z sN hN T1 T2 TD TI :=
    ⟨hs, hsl, hsh, n77_s9_okM1_spec h1 hz, n77_s9_okM2_spec h2 hz, n77_s9_okD_spec hs hD,
      n77_s9_okI_spec hs hI⟩
  have hσ : 0 < (sN : ℝ) / S := div_pos (by exact_mod_cast hs) S_pos
  have hzr : 0 < z.re := hσ.trans_le hsl
  by_cases hin : a ≤ n77_s9_pt (A + H) ∧ b ≤ n77_s9_pt (0 + H)
  · exact n77_s9_chkL_spec H0 t hc ha hin.1 (by simpa [n77_s9_pt] using hb) hin.2
  · -- the tails
    have ha0 : 0 ≤ a := (n77_s9_pt_nonneg A).trans ha
    have hT := n77_s9_Lz_tail hzr ha0 hb
    set σ : ℝ := (sN : ℝ) / S
    have hq0 : 0 ≤ a ^ 2 - a * b + b ^ 2 / 2 := by nlinarith [sq_nonneg (a - b / 2)]
    have hpi : π ^ 2 < 9.9225 := by
      have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have k1 : π ^ 2 / (3 * z.re) ≤ 9.9225 / (3 * σ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ π ^ 2 := sq_nonneg _
      nlinarith
    have k2 : -(z.re / 2) * (a ^ 2 - a * b + b ^ 2 / 2) ≤
        -(σ / 2) * (a ^ 2 - a * b + b ^ 2 / 2) := by
      nlinarith
    have cA := (Rat.cast_le (K := ℝ)).2 htA
    have cB := (Rat.cast_le (K := ℝ)).2 htB
    push_cast [n77_s9_v_cast, n77_s9_p_cast] at cA cB
    rw [not_and_or] at hin
    rcases hin with h | h
    · have hA0 := n77_s9_pt_nonneg (A + H)
      have hq : (n77_s9_pt (A + H)) ^ 2 / 2 ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
        nlinarith [sq_nonneg (a - b)]
      have : σ / 4 * n77_s9_pt (A + H) ^ 2 ≤ σ / 2 * (a ^ 2 - a * b + b ^ 2 / 2) := by nlinarith
      linarith
    · have hH0 := n77_s9_pt_nonneg H
      rw [zero_add] at h
      have hq : (n77_s9_pt H) ^ 2 / 4 ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
        nlinarith [sq_nonneg (a - b / 2)]
      have : σ / 8 * n77_s9_pt H ^ 2 ≤ σ / 2 * (a ^ 2 - a * b + b ^ 2 / 2) := by nlinarith
      linarith

/-- **A band of directions** `p₁/10⁴ ≤ ε ≤ p₂/10⁴`: `Λ(a, b; ε) ≤ 1.01·cos ε − 0.02` for
`a ≥ π/(2cos ε)`, `b ≥ 0`. -/
theorem n77_s9_band_eps {p1 p2 : ℕ} {c r : ℤ} {E E1 E2 : CBall} {sN hN : ℤ}
    {T1 T2 TD TI : List n77_s9_Ent} {M : ℚ} {A H : ℕ} {t : n77_s9_QT} (hp : p2 ≤ 15707)
    (hX1 : 10000 * (c - r) ≤ p1 * S) (hX2 : p2 * S ≤ 10000 * (c + r))
    (hE : expB8 ⟨0, c, r⟩ = some E) (hE1 : expB8 (mulI (ofRat p1 10000)) = some E1)
    (hE2 : expB8 (mulI (ofRat p2 10000)) = some E2)
    (hsN : sN ≤ E1.im - E1.rad) (hhN : E2.im + E2.rad ≤ hN) (hs : 0 < sN)
    (hA : (A : ℚ) / 20480 * n77_s9_v (E1.re + E1.rad) ≤ 1570796 / 1000000)
    (hM : M ≤ 101 / 100 * n77_s9_v (E2.re - E2.rad) - 2 / 100)
    (h1 : n77_s9_okM1 ⟨E.im, -E.re, E.rad⟩ T1 = true)
    (h2 : n77_s9_okM2 ⟨E.im, -E.re, E.rad⟩ T2 = true)
    (hD : n77_s9_okD sN TD = true) (hI : n77_s9_okI sN TI = true)
    (hc : n77_s9_chkL sN hN T1 T2 TD TI M A 0 H t = true)
    (htA : (99225 / 10000 : ℚ) / (3 * n77_s9_v sN) - M ≤ n77_s9_v sN / 4 * n77_s9_p (A + H) ^ 2)
    (htB : (99225 / 10000 : ℚ) / (3 * n77_s9_v sN) - M ≤ n77_s9_v sN / 8 * n77_s9_p H ^ 2)
    {ε : ℝ} (he1 : (p1 : ℝ) / 10000 ≤ ε) (he2 : ε ≤ (p2 : ℝ) / 10000)
    {a b : ℝ} (ha : π / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 := by
  have hS := S_pos
  have hpi := Real.pi_gt_d6
  have hp2 : (p2 : ℝ) / 10000 ≤ 1.5707 := by
    have : (p2 : ℝ) ≤ 15707 := by exact_mod_cast hp
    linarith
  have hp1 : (0 : ℝ) ≤ (p1 : ℝ) / 10000 := by positivity
  have hε0 : 0 ≤ ε := hp1.trans he1
  have hεπ : ε ≤ π / 2 := by linarith
  -- the ball of `t̂`
  have hz : Mem (n77_s9_z ε) ⟨E.im, -E.re, E.rad⟩ := by
    rw [n77_s9_z_eq]
    exact n77_s9_mem_negI (mem_expB8 (n77_s9_mem_Ieps hX1 hX2 he1 he2) hE)
  obtain ⟨-, c1, s1, -⟩ := n77_s9_cos_sin_bounds hE1
  obtain ⟨c2, -, -, s2⟩ := n77_s9_cos_sin_bounds hE2
  have hsin1 : Real.sin ((p1 : ℝ) / 10000) ≤ Real.sin ε :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hεπ he1
  have hsin2 : Real.sin ε ≤ Real.sin ((p2 : ℝ) / 10000) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) he2
  have hcos1 : Real.cos ε ≤ Real.cos ((p1 : ℝ) / 10000) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hp1 (by linarith) he1
  have hcos2 : Real.cos ((p2 : ℝ) / 10000) ≤ Real.cos ε :=
    Real.cos_le_cos_of_nonneg_of_le_pi hε0 (by linarith) he2
  have hsl : (sN : ℝ) / S ≤ (n77_s9_z ε).re := by
    change (sN : ℝ) / S ≤ Real.sin ε
    have : (sN : ℝ) / S ≤ ((E1.im - E1.rad : ℤ) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsN) hS.le
    linarith
  have hsh : (n77_s9_z ε).re ≤ (hN : ℝ) / S := by
    change Real.sin ε ≤ (hN : ℝ) / S
    have : ((E2.im + E2.rad : ℤ) : ℝ) / S ≤ (hN : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhN) hS.le
    linarith
  have hcpos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hA' : n77_s9_pt A ≤ a := by
    have cA := (Rat.cast_le (K := ℝ)).2 hA
    push_cast [n77_s9_v_cast] at cA
    refine le_trans ?_ ha
    rw [n77_s9_pt, le_div_iff₀ (by positivity)]
    have e : (n77_s9_U : ℝ) = 20480 := by norm_num [n77_s9_U]
    rw [e]
    have hA0 : (0 : ℝ) ≤ (A : ℝ) / 20480 := by positivity
    have := mul_le_mul_of_nonneg_left (hcos1.trans c1) hA0
    have e2 : (A : ℝ) / 20480 * (2 * Real.cos ε) = 2 * ((A : ℝ) / 20480 * Real.cos ε) := by ring
    rw [e2]
    push_cast at this cA
    linarith
  have hmain := n77_s9_band h1 h2 hD hI hs hc htA htB hz hsl hsh hA' hb
  have cM := (Rat.cast_le (K := ℝ)).2 hM
  push_cast [n77_s9_v_cast] at cM
  unfold n77_s9_Lam
  push_cast at c2
  linarith

lemma n77_s9_okM1_append {zB : CBall} {L1 L2 : List n77_s9_Ent} (h1 : n77_s9_okM1 zB L1 = true)
    (h2 : n77_s9_okM1 zB L2 = true) : n77_s9_okM1 zB (L1 ++ L2) = true := by
  unfold n77_s9_okM1 at *; rw [List.all_append, h1, h2]; rfl

lemma n77_s9_okM2_append {zB : CBall} {L1 L2 : List n77_s9_Ent} (h1 : n77_s9_okM2 zB L1 = true)
    (h2 : n77_s9_okM2 zB L2 = true) : n77_s9_okM2 zB (L1 ++ L2) = true := by
  unfold n77_s9_okM2 at *; rw [List.all_append, h1, h2]; rfl

lemma n77_s9_okD_append {sN : ℤ} {L1 L2 : List n77_s9_Ent} (h1 : n77_s9_okD sN L1 = true)
    (h2 : n77_s9_okD sN L2 = true) : n77_s9_okD sN (L1 ++ L2) = true := by
  unfold n77_s9_okD at *; rw [List.all_append, h1, h2]; rfl

lemma n77_s9_okI_append {sN : ℤ} {L1 L2 : List n77_s9_Ent} (h1 : n77_s9_okI sN L1 = true)
    (h2 : n77_s9_okI sN L2 = true) : n77_s9_okI sN (L1 ++ L2) = true := by
  unfold n77_s9_okI at *; rw [List.all_append, h1, h2]; rfl


/-- Decidable equality of balls, for `decide +kernel` checks of `expB8 x = some y`. -/
instance n77_s9_decEqCBall : DecidableEq CBall := fun a b ↦
  decidable_of_iff (a.re = b.re ∧ a.im = b.im ∧ a.rad = b.rad) (by
    cases a; cases b; simp)


lemma n77_s9_okM1_app (zB : CBall) (L1 L2 : List n77_s9_Ent) :
    n77_s9_okM1 zB (L1 ++ L2) = (n77_s9_okM1 zB L1 && n77_s9_okM1 zB L2) := by
  unfold n77_s9_okM1; rw [List.all_append]

lemma n77_s9_okM2_app (zB : CBall) (L1 L2 : List n77_s9_Ent) :
    n77_s9_okM2 zB (L1 ++ L2) = (n77_s9_okM2 zB L1 && n77_s9_okM2 zB L2) := by
  unfold n77_s9_okM2; rw [List.all_append]

lemma n77_s9_okD_app (sN : ℤ) (L1 L2 : List n77_s9_Ent) :
    n77_s9_okD sN (L1 ++ L2) = (n77_s9_okD sN L1 && n77_s9_okD sN L2) := by
  unfold n77_s9_okD; rw [List.all_append]

lemma n77_s9_okI_app (sN : ℤ) (L1 L2 : List n77_s9_Ent) :
    n77_s9_okI sN (L1 ++ L2) = (n77_s9_okI sN L1 && n77_s9_okI sN L2) := by
  unfold n77_s9_okI; rw [List.all_append]

end MockTheta.N77
