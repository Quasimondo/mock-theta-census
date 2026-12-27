module

public import MockTheta.N77Q9BT
import Mathlib.Tactic

/-!
# v280 Lemma P387: bounded ray pieces and offset pieces of bent contours

* A *ray piece* (`n77_q9_RD`) is `W = ρ·A_v·e^{ik_Aε}`, `A_v = ±e^{−iπg/360}`, on
  `ρ ∈ [0, r₁]`; its check combines `n77_q9_smallD` on `[0, ρ₀]` and a box tree on `[ρ₀, r₁]`
  (`n77_q9_rOK_f`).
* An *offset piece* (`n77_q9_TD`) is `W = B_v e^{ik_Bε} + uA_v` with offset `off` in
  `κ(u + off)`, on `u ∈ [p₀, p₁]` by a box tree (one engine, or both engines if the piece lies in
  the strip `|Im W| < π`), and on `u ≥ p₁` by `n77_q9_tail_gen` if `tail` (`n77_q9_tOK_f`).

`ψ_L(ε, a, w) = Re(ie^{−iε}G(w)) + 2πa Re(we^{−iε})` and `ψ_R` (with `G₊`) are the bent-contour
exponents of v280 Lemma P386 (2)(c), (3)(c); `n77_q9_f_GL`, `n77_q9_f_GR` express `f` through them.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 QSeries.Ball QSeries.Ball.CBall

/-! ### The exponents `ψ_L`, `ψ_R` -/

/-- `ψ_L(ε, a, w) = Re(ie^{−iε}(−w²/2 + Li₂(−e^w) + π²/12)) + 2πa Re(we^{−iε})`. -/
def n77_q9_psiL (ε a : ℝ) (w : ℂ) : ℝ :=
  (I * cexp (-((ε : ℂ) * I)) * (-(w ^ 2 / 2) + Li2c (-cexp w) + (π : ℂ) ^ 2 / 12)).re +
    2 * π * a * (w * cexp (-((ε : ℂ) * I))).re

/-- `ψ_R(ε, a, w) = Re(ie^{−iε}(−w² − Li₂(−e^{−w}) − π²/12)) + 2πa Re(we^{−iε})`. -/
def n77_q9_psiR (ε a : ℝ) (w : ℂ) : ℝ :=
  (I * cexp (-((ε : ℂ) * I)) * (-(w ^ 2) - Li2c (-cexp (-w)) - (π : ℂ) ^ 2 / 12)).re +
    2 * π * a * (w * cexp (-((ε : ℂ) * I))).re

lemma n77_q9_lin_term (ε a : ℝ) (w : ℂ) :
    (I * cexp (-((ε : ℂ) * I)) * (-(2 * π * I * a * w))).re =
      2 * π * a * (w * cexp (-((ε : ℂ) * I))).re := by
  have e : I * cexp (-((ε : ℂ) * I)) * (-(2 * π * I * a * w)) =
      ((2 * π * a : ℝ) : ℂ) * (w * cexp (-((ε : ℂ) * I))) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e, Complex.re_ofReal_mul]

theorem n77_q9_f_GL {a κ off : ℝ} {A B : ℂ} {ka kb ε p : ℝ} :
    n77_q9_f (1 / 2) 1 a κ off A B ka kb ε p =
      n77_q9_psiL ε a (n77_q9_Wf A B ka kb ε p) + κ * (p + off) := by
  unfold n77_q9_f n77_q9_K n77_q9_psiL
  rw [← n77_q9_lin_term, ← Complex.add_re]
  congr 3
  push_cast; ring_nf

theorem n77_q9_f_GR {a κ off : ℝ} {A B : ℂ} {ka kb ε p : ℝ} :
    n77_q9_f 1 (-1) a κ off A B ka kb ε p =
      n77_q9_psiR ε a (n77_q9_Wf A B ka kb ε p) + κ * (p + off) := by
  unfold n77_q9_f n77_q9_K n77_q9_psiR
  rw [← n77_q9_lin_term, ← Complex.add_re]
  congr 3
  push_cast; ring_nf

/-- `f` depends on `A, B, k_A, k_B` only through `W`. -/
lemma n77_q9_f_congrW {q σ a κ off : ℝ} {A B A' B' : ℂ} {ka kb ka' kb' ε p : ℝ}
    (h : n77_q9_Wf A B ka kb ε p = n77_q9_Wf A' B' ka' kb' ε p) :
    n77_q9_f q σ a κ off A B ka kb ε p = n77_q9_f q σ a κ off A' B' ka' kb' ε p := by
  unfold n77_q9_f; rw [h]

/-- `±e^{−iπg/360}`. -/
def n77_q9_Ag (neg : Bool) (g : ℤ) : ℂ :=
  (if neg then -1 else 1) * cexp (-(((π * g / 360 : ℝ) : ℂ) * I))

/-! ### Ray pieces -/

/-- A ray piece is a straight ray at each `ε`: `γ = πg/360 + (1 − k_A)ε`. -/
lemma n77_q9_Ag_straight (neg : Bool) (g : ℤ) (ka : Bool) (ε ρ : ℝ) :
    ∃ s γ : ℝ, s ^ 2 = 1 ∧
      (s : ℂ) * cexp (-((γ : ℂ) * I)) =
        n77_q9_Ag neg g * (if ka then 1 else cexp (-((ε : ℂ) * I))) ∧
      n77_q9_Wf (n77_q9_Ag neg g) 0 (if ka then 1 else 0) 0 ε ρ =
        n77_q9_Wf ((s : ℂ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ := by
  have e : ∀ x y : ℝ, cexp (-(((x + y : ℝ) : ℂ) * I)) = cexp (-((x : ℂ) * I)) *
      cexp (-((y : ℂ) * I)) := by
    intro x y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : ∀ z : ℂ, z * cexp (-((ε : ℂ) * I)) * cexp ((ε : ℂ) * I) = z := by
    intro z; rw [mul_assoc, ← Complex.exp_add]; simp
  refine ⟨if neg then -1 else 1, π * g / 360 + (if ka then 0 else ε), by split_ifs <;> norm_num,
    ?_, ?_⟩
  all_goals
    simp only [n77_q9_Ag, n77_q9_Wf, e]
    generalize cexp (-(((π * g / 360 : ℝ) : ℂ) * I)) = c
    cases neg <;> cases ka <;> simp [h3, mul_assoc]

/-- A bounded ray piece. -/
structure n77_q9_RD where
  neg : Bool
  g : ℤ
  A : CBall
  ka : Bool
  gl : Bool
  n0 : ℤ
  n1 : ℤ
  an : ℤ
  ad : ℤ
  kn : ℤ
  kd : ℤ
  dn : ℤ
  r0 : ℤ
  r1 : ℤ
  tr : ℕ
  da : ℕ

/-- The engine block of a ray piece. -/
def n77_q9_RD.blk (d : n77_q9_RD) : n77_q9_Blk :=
  ⟨d.A, zero, d.ka, false, if d.gl then 1 else 2, d.gl, d.an, d.ad, d.kn, d.kd, 0⟩

/-- `q`, `σ` of an engine. -/
def n77_q9_qE (gl : Bool) : ℝ := if gl then 1 / 2 else 1
/-- `σ` of an engine. -/
def n77_q9_σE (gl : Bool) : ℝ := if gl then 1 else -1

/-- The ball of `s e^{−iγ(ε)}`, `γ(ε) = πg/360 + (1 − k_A)ε`. -/
def n77_q9_RD.ag (d : n77_q9_RD) (e : CBall) : CBall := if d.ka then d.A else mul d.A (conjB e)

/-- The small-`ρ` ball of a ray piece. -/
def n77_q9_RD.smallB (d : n77_q9_RD) (ag : CBall) : CBall :=
  add (ofRat d.kn d.kd) (add (mul (mul (mul (ofRat 2 1) piB) (ofRat d.an d.ad)) (n77_q9_reB ag))
    (add (mul n77_q9_ln2B (n77_q9_imB ag)) (add (ofRat (d.dn * d.r0) (2000 * n77_q9_Dp))
      (ofRat ((n77_q9_Dp + d.r0) * d.r0 ^ 2)
        (4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 - d.r0 * n77_q9_Dp - d.r0 ^ 2))))))

/-- The integer conditions of a ray piece. -/
def n77_q9_RD.ints (d : n77_q9_RD) : Prop :=
  0 < d.ad ∧ 0 < d.kd ∧ 0 < d.r0 ∧ 2 * d.r0 ≤ n77_q9_Dp ∧ d.r0 ≤ d.r1 ∧ d.n0 ≤ d.n1 ∧ 0 ≤ d.dn

instance (d : n77_q9_RD) : Decidable d.ints := by unfold n77_q9_RD.ints; infer_instance

instance (X : CBall) : Decidable (n77_q9_negB X) := by unfold n77_q9_negB; infer_instance

/-- The check of a ray piece. -/
def n77_q9_rOK (d : n77_q9_RD) : Bool :=
  n77_q9_Aok2 d.neg d.g d.A && decide d.ints &&
  (match n77_q9_eB d.n0 d.n1 with
    | some e =>
      decide (1500 * ((mul e (mul (d.ag e) (d.ag e))).im + (mul e (mul (d.ag e) (d.ag e))).rad) ≤
        d.dn * S) &&
      decide (n77_q9_negB (d.smallB (d.ag e)))
    | none => false) &&
  (n77_q9_tchk d.blk 60 d.tr d.da d.n0 d.n1 d.r0 d.r1).isSome

lemma n77_q9_mem_imB_le {z : ℂ} {x : CBall} (h : Mem z x) :
    z.im ≤ ((x.im + x.rad : ℤ) : ℝ) / S := by
  have := n77_q9_mem_imB h
  have h2 := n77_q9_le_up this
  simpa [n77_q9_imB] using h2

/-- **Soundness of a ray piece**: `f ≤ 0` on `[πn₀/De, πn₁/De] × [0, r₁/Dp]`. -/
theorem n77_q9_rOK_f {d : n77_q9_RD} (h : n77_q9_rOK d = true) {ε ρ : ℝ}
    (he0 : π * d.n0 / n77_q9_De ≤ ε) (he1 : ε ≤ π * d.n1 / n77_q9_De) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ (d.r1 : ℝ) / n77_q9_Dp) :
    n77_q9_f (n77_q9_qE d.gl) (n77_q9_σE d.gl) (d.an / d.ad) (d.kn / d.kd) 0
      (n77_q9_Ag d.neg d.g) 0 (if d.ka then 1 else 0) 0 ε ρ ≤ 0 := by
  simp only [n77_q9_rOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hA, hI⟩, hE⟩, htr⟩ := h
  obtain ⟨had, hkd, hr0, hr1, hr01, hn01, hdn⟩ := hI
  have hpi := Real.pi_pos
  have hAv : Mem (n77_q9_Ag d.neg d.g) d.A := n77_q9_Aok2_sound hA
  have hDp : (0 : ℝ) < n77_q9_Dp := by norm_num [n77_q9_Dp]
  set ρ0 : ℝ := d.r0 / n77_q9_Dp
  have hρ0 : 0 < ρ0 := by
    have : (0 : ℝ) < d.r0 := by exact_mod_cast hr0
    positivity
  have hρ01 : ρ0 ≤ 1 / 2 := by
    have : (2 * d.r0 : ℝ) ≤ n77_q9_Dp := by exact_mod_cast hr1
    rw [div_le_iff₀ hDp]; linarith
  rcases le_or_gt ρ ρ0 with hle | hgt
  · -- near `0`: the straight form with `γ = πg/360 + (1 − k_A)ε`
    split at hE
    · rename_i e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hE
      obtain ⟨hD, hsm⟩ := hE
      have heB := n77_q9_mem_eB he hn01 he0 he1
      obtain ⟨s, γ, hs, hsE, hW⟩ := n77_q9_Ag_straight d.neg d.g d.ka ε ρ
      have hag : Mem ((s : ℂ) * cexp (-((γ : ℂ) * I))) (d.ag e) := by
        rw [hsE]; unfold n77_q9_RD.ag
        cases d.ka
        · refine n77_q9_mem_eq (mem_mul hAv (mem_conj heB)) ?_
          rw [← Complex.exp_conj]; simp [Complex.conj_ofReal]
        · simpa using hAv
      rw [n77_q9_f_congrW hW]
      -- `D`
      have hDm : Mem (cexp (((ε - 2 * γ : ℝ) : ℂ) * I)) (mul e (mul (d.ag e) (d.ag e))) := by
        refine n77_q9_mem_eq (mem_mul heB (mem_mul hag hag)) ?_
        have : ((s : ℂ)) ^ 2 = 1 := by exact_mod_cast hs
        rw [show cexp ((ε : ℂ) * I) * ((s : ℂ) * cexp (-((γ : ℂ) * I)) *
          ((s : ℂ) * cexp (-((γ : ℂ) * I)))) = (s : ℂ) ^ 2 * (cexp ((ε : ℂ) * I) *
            cexp (-((γ : ℂ) * I)) * cexp (-((γ : ℂ) * I))) by ring, this, one_mul,
          ← Complex.exp_add, ← Complex.exp_add]
        have e3 : (ε : ℂ) * I + -((γ : ℂ) * I) + -((γ : ℂ) * I) = ((ε - 2 * γ : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [e3]
      have hDi := n77_q9_mem_imB_le hDm
      rw [Complex.exp_ofReal_mul_I_im] at hDi
      have hS := S_pos
      have hD' : 3 / 2 * Real.sin (ε - 2 * γ) ≤ (d.dn : ℝ) / 1000 := by
        have h1 : (1500 : ℝ) * (((mul e (mul (d.ag e) (d.ag e))).im +
            (mul e (mul (d.ag e) (d.ag e))).rad : ℤ) : ℝ) ≤ d.dn * S := by exact_mod_cast hD
        rw [le_div_iff₀ hS] at hDi
        have h2 : (1500 * Real.sin (ε - 2 * γ)) * S ≤ (d.dn : ℝ) * S := by linarith
        have h3 := le_of_mul_le_mul_right h2 hS
        linarith
      have hdn0 : (0 : ℝ) ≤ d.dn / 1000 := by
        have : (0 : ℝ) ≤ d.dn := by exact_mod_cast hdn
        positivity
      have hq : 2 * n77_q9_qE d.gl + n77_q9_σE d.gl / 2 = 3 / 2 := by
        unfold n77_q9_qE n77_q9_σE; split_ifs <;> norm_num
      have hσ : n77_q9_σE d.gl ^ 2 = 1 := by unfold n77_q9_σE; split_ifs <;> norm_num
      have hsmall := n77_q9_smallD (a := d.an / d.ad) (κ := d.kn / d.kd) hσ hq hs hD' hdn0 hρ
        hle hρ01
      refine hsmall.trans (mul_nonpos_of_nonneg_of_nonpos hρ ?_)
      -- the ball check
      have hRB := n77_q9_mem_reB hag
      have hIB := n77_q9_mem_imB hag
      have hRe : ((s : ℂ) * cexp (-((γ : ℂ) * I))).re = s * Real.cos γ := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [show -((γ : ℂ) * I) = ((-γ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hIm : ((s : ℂ) * cexp (-((γ : ℂ) * I))).im = -(s * Real.sin γ) := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [show -((γ : ℂ) * I) = ((-γ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
      rw [hRe] at hRB
      rw [hIm] at hIB
      have haB := n77_q9_mem_ofRat d.an had
      have hκB := n77_q9_mem_ofRat d.kn hkd
      have hdB := n77_q9_mem_ofRat (d.dn * d.r0) (q := 2000 * n77_q9_Dp) (by norm_num [n77_q9_Dp])
      have hc3B := n77_q9_mem_ofRat ((n77_q9_Dp + d.r0) * d.r0 ^ 2)
        (q := 4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 - d.r0 * n77_q9_Dp - d.r0 ^ 2)) (by
          have h1 : (2 * d.r0 : ℤ) ≤ 65536 := hr1
          have h2 : 0 < d.r0 := hr0
          unfold n77_q9_Dp; nlinarith only [h1, h2])
      have hB := mem_add hκB (mem_add (mem_mul (mem_mul (mem_mul (n77_q9_mem_ofRat 2 one_pos)
        mem_pi) haB) hRB) (mem_add (mem_mul n77_q9_mem_ln2B hIB) (mem_add hdB hc3B)))
      have hneg := n77_q9_neg_of_mem (x := d.kn / d.kd + (2 / 1 * π * (d.an / d.ad) *
        (s * Real.cos γ) + (Real.log 2 * -(s * Real.sin γ) + (((d.dn * d.r0 : ℤ) : ℝ) /
        ((2000 * n77_q9_Dp : ℤ) : ℝ) + ((n77_q9_Dp + d.r0) * d.r0 ^ 2 : ℤ) /
        ((4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 - d.r0 * n77_q9_Dp - d.r0 ^ 2) : ℤ) : ℝ)))))
        (X := d.smallB (d.ag e)) (n77_q9_mem_eq hB (by push_cast; ring))
        (by unfold n77_q9_negB at hsm; exact hsm)
      have hc3 : ((n77_q9_Dp + d.r0) * d.r0 ^ 2 : ℤ) / ((4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 -
          d.r0 * n77_q9_Dp - d.r0 ^ 2) : ℤ) : ℝ) = ρ0 ^ 2 * n77_q9_c3 ρ0 / 2 := by
        have hne : (2 * (n77_q9_Dp : ℝ) ^ 2 - d.r0 * n77_q9_Dp - d.r0 ^ 2) ≠ 0 := by
          have h1 : (2 * d.r0 : ℝ) ≤ n77_q9_Dp := by exact_mod_cast hr1
          have h2 : (0 : ℝ) < d.r0 := by exact_mod_cast hr0
          nlinarith only [h1, h2, hDp]
        have hne2 : (2 - ρ0 - ρ0 ^ 2) ≠ 0 := by nlinarith only [hρ0, hρ01]
        simp only [ρ0, n77_q9_c3] at hne2 ⊢
        push_cast
        field_simp
        ring
      have hd2 : (((d.dn * d.r0 : ℤ) : ℝ) / ((2000 * n77_q9_Dp : ℤ) : ℝ)) =
          ρ0 * (d.dn / 1000) / 2 := by
        simp only [ρ0]; push_cast; field_simp; ring
      rw [hc3, hd2] at hneg
      linarith
    · simp at hE
  · -- the box tree
    have hbA : Mem (n77_q9_Ag d.neg d.g) d.blk.A := hAv
    have hbB : Mem (0 : ℂ) d.blk.B := mem_zero
    have htq : 0 < d.blk.tq := by unfold n77_q9_RD.blk; split_ifs <;> norm_num
    have ht := n77_q9_tree_sound hbA hbB htq had hkd htr (ε := ε) (p := ρ) he0 he1 hgt.le hρ1
    refine le_of_lt (lt_of_eq_of_lt ?_ ht)
    unfold n77_q9_fB n77_q9_RD.blk n77_q9_qE n77_q9_σE
    cases d.gl <;> simp

end MockTheta.N77
