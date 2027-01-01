module

public import MockTheta.N77Q9Chk
public import MockTheta.N77Q9Str
import Mathlib.Tactic

/-!
# v280 Lemma P387: certified straight half-blocks

A straight half-block (`n77_q9_SD`) is a ray `γ = πg/360` on `ε ∈ [πe₀/360, πe₁/360]` with
`c ≥ c₀`, `κ`; the check `n77_q9_sOK` combines

* the ball `A ∋ ∓e^{−iγ}` (`n77_q9_Aok`),
* `n77_q9_small` on `[0, ρ₀]` (`g₀ + ρ₀²c₃(ρ₀)/2 < 0` in balls),
* the box tree (`n77_q9_tchk`) on `[ρ₀, ρ_*]`,
* `n77_q9_tail` on `[ρ_*, ∞)` (`sin(2γ − εⱼ) ≥ S₀` at both ends and the tail inequality in balls),
* the angle conditions `ε − 2γ ∈ [−π, 0]`, `|ε − γ| < π/2`, `|γ| < π/2` (integers).

Soundness: `n77_q9_sOK_L` (`E_L(ε/2, γ − ε/2, ρ, c) ≤ −κρ`, all `ρ ≥ 0`, `c ≥ c₀`) and
`n77_q9_sOK_R` (the same for `E_R`), the hypotheses `hL`, `hR` of v276 `n77_m9_H_of_desc`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 QSeries.Ball QSeries.Ball.CBall

/-- The data of a straight half-block. -/
structure n77_q9_SD where
  left : Bool
  g2 : ℤ
  e0 : ℤ
  e1 : ℤ
  A : CBall
  cn : ℤ
  cd : ℤ
  kn : ℤ
  kd : ℤ
  r0 : ℤ
  rs : ℤ
  s0n : ℤ
  l2 : ℤ × ℤ
  tr : ℕ
  da : ℕ

/-- The box-engine block of a straight half-block. -/
def n77_q9_SD.blk (d : n77_q9_SD) : n77_q9_Blk :=
  if d.left then n77_q9_sL d.A d.cn d.cd d.kn d.kd else n77_q9_sR d.A d.cn d.cd d.kn d.kd

/-- The real-part ball of `A`. -/
def n77_q9_reB (x : CBall) : CBall := ⟨x.re, 0, x.rad⟩

/-- The imaginary-part ball of `A`. -/
def n77_q9_imB (x : CBall) : CBall := ⟨x.im, 0, x.rad⟩

lemma n77_q9_mem_reB {z : ℂ} {x : CBall} (h : Mem z x) : Mem (z.re : ℂ) (n77_q9_reB x) := by
  unfold Mem at *
  have e : (n77_q9_reB x).c = ((x.re : ℝ) / S : ℝ) := by
    apply Complex.ext <;> simp [n77_q9_reB, c]
  rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ h
  have := Complex.abs_re_le_norm (z - x.c)
  simpa [c] using this

lemma n77_q9_mem_imB {z : ℂ} {x : CBall} (h : Mem z x) : Mem (z.im : ℂ) (n77_q9_imB x) := by
  unfold Mem at *
  have e : (n77_q9_imB x).c = ((x.im : ℝ) / S : ℝ) := by
    apply Complex.ext <;> simp [n77_q9_imB, c]
  rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ h
  have := Complex.abs_im_le_norm (z - x.c)
  simpa [c] using this

/-- `A ∋ ∓e^{−iγ}` as a `Bool` (`Option.any`). -/
def n77_q9_Aok2 (neg' : Bool) (g : ℤ) (A : CBall) : Bool :=
  (expA (neg (mulI (n77_q9_gB g)))).any fun y ↦ n77_q9_sub (if neg' then neg y else y) A

lemma n77_q9_Aok2_sound {neg' : Bool} {g : ℤ} {A : CBall} (h : n77_q9_Aok2 neg' g A = true) :
    Mem ((if neg' then -1 else 1) * cexp (-(((π * g / 360 : ℝ) : ℂ) * I))) A := by
  unfold n77_q9_Aok2 at h
  obtain ⟨y, hy, h⟩ := (Option.any_eq_true _ _).1 h
  exact n77_q9_Aok_sound hy h

/-- `Im e^{iπk/360} ≥ S₀ = s₀/1000` as a `Bool`. -/
def n77_q9_sinOK (k s0n : ℤ) : Bool :=
  (expA (mulI (n77_q9_gB k))).any fun y ↦ decide (s0n * S ≤ (y.im - y.rad) * 1000)

lemma n77_q9_sinOK_sound {k s0n : ℤ} (h : n77_q9_sinOK k s0n = true) :
    (s0n : ℝ) / 1000 ≤ Real.sin (π * k / 360) := by
  unfold n77_q9_sinOK at h
  obtain ⟨y, hy, hp⟩ := (Option.any_eq_true _ _).1 h
  have hm := mem_expA (mem_mulI (n77_q9_mem_gB k)) hy
  have hi := n77_q9_mem_imB hm
  have := n77_q9_le_up (x := -(cexp (I * ((π * k / 360 : ℝ) : ℂ))).im)
    (X := neg (n77_q9_imB y)) (by have := mem_neg hi; push_cast at this ⊢; exact this)
  rw [decide_eq_true_eq] at hp
  have hS := S_pos
  have e : (cexp (I * ((π * k / 360 : ℝ) : ℂ))).im = Real.sin (π * k / 360) := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im _
  rw [e] at this
  simp only [neg, n77_q9_imB] at this
  have h2 : (s0n : ℝ) * S ≤ ((y.im : ℝ) - y.rad) * 1000 := by exact_mod_cast hp
  push_cast at this
  rw [div_le_iff₀ (by norm_num)]
  have : Real.sin (π * k / 360) ≥ ((y.im : ℝ) - y.rad) / S := by
    have e2 : ((-(y.im : ℝ) + y.rad)) / S = -(((y.im : ℝ) - y.rad) / S) := by ring
    rw [e2] at this
    linarith
  rw [ge_iff_le, div_le_iff₀ hS] at this
  nlinarith

/-- A ball of `log 2`. -/
def n77_q9_ln2B : CBall := realB 12786308640407511063 12786308649630883101

lemma n77_q9_mem_ln2B : Mem ((Real.log 2 : ℝ) : ℂ) n77_q9_ln2B := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  apply mem_realB <;> simp only [S] <;> push_cast <;> nlinarith

lemma n77_q9_mem_ofRat (p : ℤ) {q : ℤ} (hq : 0 < q) :
    Mem (((p : ℝ) / q : ℝ) : ℂ) (ofRat p q) := by
  have := mem_ofRat p hq; push_cast; exact this

/-- `sin x ≥ min(sin x₀, sin x₁)` on `[x₀, x₁] ⊆ [0, π]`. -/
lemma n77_q9_sin_ge {x0 x1 x S0 : ℝ} (h0 : 0 ≤ x0) (h1 : x1 ≤ π) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hS0 : S0 ≤ Real.sin x0) (hS1 : S0 ≤ Real.sin x1) : S0 ≤ Real.sin x := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have := hc.min_le_of_mem_Icc (x := x0) (y := x1) (z := x) ⟨h0, by linarith⟩
    ⟨by linarith, h1⟩ ⟨hx0, hx1⟩
  exact (le_min hS0 hS1).trans this

/-- `f` is affine in `a` on a straight ray: `f(a) = f(a₀) + 2π(a − a₀)sρ cos γ`. -/
lemma n77_q9_f_a {q σ a a0 κ s γ ε ρ : ℝ} :
    n77_q9_f q σ a κ 0 ((s : ℂ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ =
      n77_q9_f q σ a0 κ 0 ((s : ℂ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ +
        2 * π * (a - a0) * s * ρ * Real.cos γ := by
  have hW : n77_q9_Wf ((s : ℂ) * cexp (-((γ : ℂ) * I))) 0 1 0 ε ρ =
      ((s * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I) := by
    unfold n77_q9_Wf
    rw [show cexp (((ε - γ : ℝ) : ℂ) * I) = cexp (-((γ : ℂ) * I)) *
      cexp ((1 : ℝ) * (ε : ℂ) * I) by rw [← Complex.exp_add]; congr 1; push_cast; ring]
    push_cast; ring
  have hl := n77_q9_lin_re (a - a0) ρ γ ε s
  unfold n77_q9_f
  rw [hW]
  have e : n77_q9_K q σ a (((s * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) =
      n77_q9_K q σ a0 (((s * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I)) +
      -(2 * π * I * ((a - a0 : ℝ) : ℂ) * (((s * ρ : ℝ) : ℂ) * cexp (((ε - γ : ℝ) : ℂ) * I))) := by
    unfold n77_q9_K; push_cast; ring
  rw [e, mul_add, Complex.add_re, hl]
  ring

/-- `q` of a side. -/
def n77_q9_qS (b : Bool) : ℝ := if b then 1 / 2 else 1
/-- `σ` of a side. -/
def n77_q9_σS (b : Bool) : ℝ := if b then 1 else -1
/-- `s` of a side. -/
def n77_q9_sS (b : Bool) : ℝ := if b then -1 else 1
/-- `2q` of a side. -/
def n77_q9_tqS (b : Bool) : ℤ := if b then 1 else 2
/-- `±1` with `a = ±c` of a side. -/
def n77_q9_aS (b : Bool) : ℤ := if b then 1 else -1

/-- The small-`ρ` check. -/
def n77_q9_smallB (d : n77_q9_SD) : CBall :=
  add (ofRat d.kn d.kd) (add (mul (mul (mul (ofRat 2 1) piB) (ofRat (n77_q9_aS d.left * d.cn) d.cd))
    (n77_q9_reB d.A)) (add (mul n77_q9_ln2B (n77_q9_imB d.A)) (ofRat ((n77_q9_Dp + d.r0) * d.r0 ^ 2)
      (4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 - d.r0 * n77_q9_Dp - d.r0 ^ 2)))))

/-- The tail check. -/
def n77_q9_tailB (d : n77_q9_SD) : CBall :=
  add (ofRat d.kn d.kd) (add (mul (mul (mul (ofRat 2 1) piB) (ofRat (n77_q9_aS d.left * d.cn) d.cd))
    (n77_q9_reB d.A)) (add (neg (ofRat (n77_q9_tqS d.left * d.rs * d.s0n) (2000 * n77_q9_Dp)))
      (mul pi26B (ofRat (3 * n77_q9_Dp) (2 * d.rs)))))

/-- The integer side conditions. -/
def n77_q9_sInt (d : n77_q9_SD) : Prop :=
  -180 ≤ d.g2 ∧ d.g2 ≤ 180 ∧ -360 ≤ d.e0 - 2 * d.g2 ∧ d.e1 - 2 * d.g2 ≤ 0 ∧ d.e0 ≤ d.e1 ∧
    -180 < d.e0 - d.g2 ∧ d.e1 - d.g2 < 180 ∧ 0 < d.cd ∧ 0 < d.kd ∧ 0 < d.r0 ∧
    2 * d.r0 ≤ n77_q9_Dp ∧ d.r0 ≤ d.rs ∧ 0 ≤ d.s0n

instance (d : n77_q9_SD) : Decidable (n77_q9_sInt d) := by unfold n77_q9_sInt; infer_instance

/-- `X.re + X.rad < 0`, kept opaque for `linarith`. -/
def n77_q9_negB (X : CBall) : Prop := X.re + X.rad < 0

/-- The whole check of a straight half-block. -/
def n77_q9_sOK (d : n77_q9_SD) : Bool :=
  n77_q9_Aok2 d.left d.g2 d.A && decide (n77_q9_sInt d) &&
    decide ((n77_q9_smallB d).re + (n77_q9_smallB d).rad < 0) &&
    decide ((n77_q9_tailB d).re + (n77_q9_tailB d).rad < 0) &&
    n77_q9_sinOK (2 * d.g2 - d.e0) d.s0n && n77_q9_sinOK (2 * d.g2 - d.e1) d.s0n &&
    (n77_q9_tchk d.blk 60 d.tr d.da (d.e0 * 4096) (d.e1 * 4096) d.r0 d.rs).isSome

lemma n77_q9_side_facts (b : Bool) :
    n77_q9_σS b ^ 2 = 1 ∧ n77_q9_sS b ^ 2 = 1 ∧ n77_q9_σS b * n77_q9_sS b = -1 ∧
      2 * n77_q9_qS b + n77_q9_σS b / 2 = 3 / 2 ∧ 0 ≤ n77_q9_qS b ∧
      ((n77_q9_tqS b : ℤ) : ℝ) / 2 = n77_q9_qS b ∧
      (n77_q9_aS b : ℝ) * n77_q9_sS b = -1 := by
  cases b <;> norm_num [n77_q9_σS, n77_q9_sS, n77_q9_qS, n77_q9_tqS, n77_q9_aS]

/-- **Soundness of the straight half-block check**: `f ≤ 0` on the half-block at `a = ±c₀`. -/
theorem n77_q9_sOK_f {d : n77_q9_SD} (h : n77_q9_sOK d = true) {ε ρ : ℝ}
    (he0 : π * d.e0 / 360 ≤ ε) (he1 : ε ≤ π * d.e1 / 360) (hρ : 0 ≤ ρ) :
    n77_q9_f (n77_q9_qS d.left) (n77_q9_σS d.left) (n77_q9_aS d.left * d.cn / d.cd)
      (d.kn / d.kd) 0 ((n77_q9_sS d.left : ℂ) * cexp (-(((π * d.g2 / 360 : ℝ) : ℂ) * I)))
      0 1 0 ε ρ ≤ 0 := by
  simp only [n77_q9_sOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hA, hI⟩, hsm⟩, hta⟩, hs0⟩, hs1⟩, htr⟩ := h
  obtain ⟨hg0, hg1, hd0, hd1, hee, hc0, hc1, hcd, hkd, hr0, hr1, hrs, hs0n⟩ := hI
  obtain ⟨hσ, hs, hσs, hq, hq0, htq, has⟩ := n77_q9_side_facts d.left
  replace hsm : n77_q9_negB (n77_q9_smallB d) := hsm
  replace hta : n77_q9_negB (n77_q9_tailB d) := hta
  have hpi := Real.pi_pos
  have hA' := n77_q9_Aok2_sound hA
  generalize hγ : π * (d.g2 : ℝ) / 360 = γ at hA' ⊢
  have hDp : (0 : ℝ) < n77_q9_Dp := by norm_num [n77_q9_Dp]
  set ρ0 : ℝ := d.r0 / n77_q9_Dp
  set ρs : ℝ := d.rs / n77_q9_Dp
  have hρ0 : 0 < ρ0 := by
    have : (0 : ℝ) < d.r0 := by exact_mod_cast hr0
    positivity
  have hρ01 : ρ0 ≤ 1 / 2 := by
    have : (2 * d.r0 : ℝ) ≤ n77_q9_Dp := by exact_mod_cast hr1
    rw [div_le_iff₀ hDp]; linarith
  have hρ0s : ρ0 ≤ ρs := div_le_div_of_nonneg_right (by exact_mod_cast hrs) hDp.le
  -- `ε` angle facts
  have hg0' : -(π / 2) ≤ γ := by
    have : (-180 : ℝ) ≤ d.g2 := by exact_mod_cast hg0
    rw [← hγ]; nlinarith only [this, hpi]
  have hg1' : γ ≤ π / 2 := by
    have : (d.g2 : ℝ) ≤ 180 := by exact_mod_cast hg1
    rw [← hγ]; nlinarith only [this, hpi]
  have hcosγ : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨hg0', hg1'⟩
  have hd0' : -π ≤ ε - 2 * γ := by
    have : (-360 : ℝ) ≤ d.e0 - 2 * d.g2 := by exact_mod_cast hd0
    have : -π ≤ π * d.e0 / 360 - 2 * γ := by rw [← hγ]; nlinarith only [this, hpi]
    linarith
  have hd1' : ε - 2 * γ ≤ 0 := by
    have : (d.e1 : ℝ) - 2 * d.g2 ≤ 0 := by exact_mod_cast hd1
    have : π * d.e1 / 360 - 2 * γ ≤ 0 := by rw [← hγ]; nlinarith only [this, hpi]
    linarith
  have hcos : 0 < Real.cos (ε - γ) := by
    have h1 : (-180 : ℝ) < d.e0 - d.g2 := by exact_mod_cast hc0
    have h2 : (d.e1 : ℝ) - d.g2 < 180 := by exact_mod_cast hc1
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : -(π / 2) < π * d.e0 / 360 - γ := by rw [← hγ]; nlinarith only [h1, hpi]
      linarith
    · have : π * d.e1 / 360 - γ < π / 2 := by rw [← hγ]; nlinarith only [h2, hpi]
      linarith
  set Av : ℂ := (n77_q9_sS d.left : ℂ) * cexp (-((γ : ℂ) * I))
  have hAv : Mem Av d.A := by
    refine n77_q9_mem_eq hA' ?_
    simp only [Av, n77_q9_sS]; split_ifs <;> push_cast <;> rfl
  have hRe : Av.re = n77_q9_sS d.left * Real.cos γ := by
    simp only [Av, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show -((γ : ℂ) * I) = ((-γ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hIm : Av.im = -(n77_q9_sS d.left * Real.sin γ) := by
    simp only [Av, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [show -((γ : ℂ) * I) = ((-γ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hRB := n77_q9_mem_reB hAv
  have hIB := n77_q9_mem_imB hAv
  rw [hRe] at hRB
  rw [hIm] at hIB
  set a0 : ℝ := (n77_q9_aS d.left : ℝ) * d.cn / d.cd with ha0
  have haB : Mem ((a0 : ℝ) : ℂ) (ofRat (n77_q9_aS d.left * d.cn) d.cd) := by
    have := n77_q9_mem_ofRat (n77_q9_aS d.left * d.cn) hcd
    push_cast at this; rw [ha0]; push_cast; exact this
  have h2pa := mem_mul (mem_mul (n77_q9_mem_ofRat 2 one_pos) mem_pi) haB
  have hlin := mem_mul h2pa hRB
  have hκB := n77_q9_mem_ofRat d.kn hkd
  rcases le_or_gt ρ ρ0 with hle | hgt
  · -- near `0`
    have hsmall := n77_q9_small (q := n77_q9_qS d.left) (a := a0) (κ := d.kn / d.kd) hσ hq hs
      hd0' hd1' hρ hle hρ01
    refine hsmall.trans (mul_nonpos_of_nonneg_of_nonpos hρ ?_)
    have hc3B := n77_q9_mem_ofRat ((n77_q9_Dp + d.r0) * d.r0 ^ 2)
      (q := 4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 - d.r0 * n77_q9_Dp - d.r0 ^ 2)) (by
        have h1 : (2 * d.r0 : ℤ) ≤ 65536 := hr1
        have h2 : 0 < d.r0 := hr0
        unfold n77_q9_Dp; nlinarith only [h1, h2])
    have hB := mem_add hκB (mem_add hlin (mem_add (mem_mul n77_q9_mem_ln2B hIB) hc3B))
    have hneg := n77_q9_neg_of_mem (x := d.kn / d.kd + (2 / 1 * π * a0 * (n77_q9_sS d.left *
      Real.cos γ) + (Real.log 2 * -(n77_q9_sS d.left * Real.sin γ) +
      ((n77_q9_Dp + d.r0) * d.r0 ^ 2 : ℤ) / (4 * n77_q9_Dp * (2 * n77_q9_Dp ^ 2 -
        d.r0 * n77_q9_Dp - d.r0 ^ 2) : ℤ)))) (X := n77_q9_smallB d)
      (n77_q9_mem_eq hB (by push_cast; ring)) (by unfold n77_q9_negB at hsm; exact hsm)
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
    rw [hc3] at hneg
    linarith
  · rcases le_or_gt ρ ρs with hle2 | hgt2
    · -- the box tree
      have hbA : Mem Av d.blk.A := by
        unfold n77_q9_SD.blk; split_ifs <;> exact hAv
      have hbB : Mem (0 : ℂ) d.blk.B := by
        unfold n77_q9_SD.blk; split_ifs <;> exact mem_zero
      have htq : 0 < d.blk.tq := by unfold n77_q9_SD.blk; split_ifs <;> simp [n77_q9_sL, n77_q9_sR]
      have hapd : 0 < d.blk.apd := by
        unfold n77_q9_SD.blk; split_ifs <;> simpa [n77_q9_sL, n77_q9_sR] using hcd
      have hkd' : 0 < d.blk.kd := by
        unfold n77_q9_SD.blk; split_ifs <;> simpa [n77_q9_sL, n77_q9_sR] using hkd
      have ht := n77_q9_tree_sound hbA hbB htq hapd hkd' htr (ε := ε) (p := ρ)
        (by push_cast; unfold n77_q9_De; linarith [show π * (d.e0 * 4096) / 1474560 =
          π * d.e0 / 360 by ring])
        (by push_cast; unfold n77_q9_De; linarith [show π * (d.e1 * 4096) / 1474560 =
          π * d.e1 / 360 by ring]) hgt.le hle2
      refine le_of_lt (lt_of_eq_of_lt ?_ ht)
      unfold n77_q9_fB n77_q9_SD.blk
      cases hl : d.left <;>
        simp [n77_q9_sL, n77_q9_sR, n77_q9_qS, n77_q9_σS, n77_q9_aS, a0, hl]
    · -- near `∞`
      have hρs : 0 < ρs := hρ0.trans_le hρ0s
      have hsin : (d.s0n : ℝ) / 1000 ≤ Real.sin (2 * γ - ε) := by
        have h0 := n77_q9_sinOK_sound hs0
        have h1 := n77_q9_sinOK_sound hs1
        push_cast at h0 h1
        refine n77_q9_sin_ge (x0 := π * (2 * d.g2 - d.e1) / 360)
          (x1 := π * (2 * d.g2 - d.e0) / 360) ?_ ?_ ?_ ?_ h1 h0
        · have : (0 : ℝ) ≤ 2 * d.g2 - d.e1 := by
            have : (d.e1 : ℝ) - 2 * d.g2 ≤ 0 := by exact_mod_cast hd1
            linarith
          positivity
        · have : (2 * d.g2 - d.e0 : ℝ) ≤ 360 := by
            have : (-360 : ℝ) ≤ d.e0 - 2 * d.g2 := by exact_mod_cast hd0
            linarith
          nlinarith only [this, hpi]
        · rw [← hγ]; linarith
        · rw [← hγ]; linarith
      have hT : d.kn / d.kd + 2 * π * a0 * n77_q9_sS d.left * Real.cos γ -
          n77_q9_qS d.left * ρs * (d.s0n / 1000) + π ^ 2 / (4 * ρs) ≤ 0 := by
        have hq3 := n77_q9_mem_ofRat (n77_q9_tqS d.left * d.rs * d.s0n) (q := 2000 * n77_q9_Dp)
          (by norm_num [n77_q9_Dp])
        have hp3 := n77_q9_mem_ofRat (3 * n77_q9_Dp) (q := 2 * d.rs) (by
          have := hr0; omega)
        have hB := mem_add hκB (mem_add hlin (mem_add (mem_neg hq3) (mem_mul mem_pi26 hp3)))
        have hneg := n77_q9_neg_of_mem (x := d.kn / d.kd + (2 / 1 * π * a0 *
          (n77_q9_sS d.left * Real.cos γ) + (-((n77_q9_tqS d.left * d.rs * d.s0n : ℤ) /
          (2000 * n77_q9_Dp : ℤ) : ℝ) + π ^ 2 / 6 * ((3 * n77_q9_Dp : ℤ) / (2 * d.rs : ℤ) : ℝ))))
          (X := n77_q9_tailB d) (n77_q9_mem_eq hB (by push_cast; ring))
          (by unfold n77_q9_negB at hta; exact hta)
        have e1 : ((n77_q9_tqS d.left * d.rs * d.s0n : ℤ) / (2000 * n77_q9_Dp : ℤ) : ℝ) =
            n77_q9_qS d.left * ρs * (d.s0n / 1000) := by
          rw [← htq]; simp only [ρs]; push_cast; field_simp; ring
        have hrs0 : (0 : ℝ) < d.rs := by
          have : (0 : ℝ) < d.r0 := by exact_mod_cast hr0
          have : (d.r0 : ℝ) ≤ d.rs := by exact_mod_cast hrs
          linarith
        have e2 : π ^ 2 / 6 * ((3 * n77_q9_Dp : ℤ) / (2 * d.rs : ℤ) : ℝ) = π ^ 2 / (4 * ρs) := by
          simp only [ρs]; push_cast; field_simp; ring
        rw [e1, e2] at hneg
        linarith
      have := n77_q9_tail (q := n77_q9_qS d.left) (a := a0) (κ := d.kn / d.kd) (γ := γ)
        (ε := ε) (ρ := ρ) (S0 := d.s0n / 1000) hσ hs hσs hq0 hcos
        (by have : (0 : ℝ) ≤ d.s0n := by exact_mod_cast hs0n
            positivity) hsin hρs hgt2.le (by linarith)
      exact this

lemma n77_q9_sOK_cos {d : n77_q9_SD} (h : n77_q9_sOK d = true) {ε : ℝ}
    (he0 : π * d.e0 / 360 ≤ ε) (he1 : ε ≤ π * d.e1 / 360) :
    0 < Real.cos (ε - π * d.g2 / 360) ∧ 0 ≤ Real.cos (π * d.g2 / 360) := by
  simp only [n77_q9_sOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg0, hg1, -, -, -, hc0, hc1, -⟩ := h.1.1.1.1.1.2
  have hpi := Real.pi_pos
  have h1 : (-180 : ℝ) < d.e0 - d.g2 := by exact_mod_cast hc0
  have h2 : (d.e1 : ℝ) - d.g2 < 180 := by exact_mod_cast hc1
  have h3 : (-180 : ℝ) ≤ d.g2 := by exact_mod_cast hg0
  have h4 : (d.g2 : ℝ) ≤ 180 := by exact_mod_cast hg1
  constructor
  · apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : -(π / 2) < π * d.e0 / 360 - π * d.g2 / 360 := by nlinarith only [h1, hpi]
      linarith
    · have : π * d.e1 / 360 - π * d.g2 / 360 < π / 2 := by nlinarith only [h2, hpi]
      linarith
  · apply Real.cos_nonneg_of_mem_Icc
    constructor
    · nlinarith only [h3, hpi]
    · nlinarith only [h4, hpi]

/-- **Left straight half-block**: `E_L(ε/2, γ − ε/2, ρ, c) ≤ −κρ` for all `c ≥ c₀`, `ρ ≥ 0`. -/
theorem n77_q9_sOK_EL {d : n77_q9_SD} (h : n77_q9_sOK d = true) (hl : d.left = true)
    {c ε ρ : ℝ} (hc : (d.cn : ℝ) / d.cd ≤ c) (he0 : π * d.e0 / 360 ≤ ε)
    (he1 : ε ≤ π * d.e1 / 360) (hρ : 0 ≤ ρ) :
    n77_m9_EL (ε / 2) (π * d.g2 / 360 - ε / 2) ρ c ≤ -((d.kn : ℝ) / d.kd * ρ) := by
  obtain ⟨hcos, hcg⟩ := n77_q9_sOK_cos h he0 he1
  have h0 := n77_q9_sOK_f h he0 he1 hρ
  have e := n77_q9_EL_eq (κ := (d.kn : ℝ) / d.kd) (c := c) hρ hcos
  rw [n77_q9_f_a (a0 := (d.cn : ℝ) / d.cd)] at e
  simp only [hl, n77_q9_qS, n77_q9_σS, n77_q9_aS, n77_q9_sS, ↓reduceIte] at h0
  push_cast at h0 e
  rw [one_mul] at h0
  have : 2 * π * (c - d.cn / d.cd) * -1 * ρ * Real.cos (π * d.g2 / 360) ≤ 0 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hc)) hρ) hcg
    nlinarith only [this]
  linarith

/-- **Right straight half-block**: `E_R(ε/2, γ − ε/2, ρ, c) ≤ −κρ` for all `c ≥ c₀`, `ρ ≥ 0`. -/
theorem n77_q9_sOK_ER {d : n77_q9_SD} (h : n77_q9_sOK d = true) (hl : d.left = false)
    {c ε ρ : ℝ} (hc : (d.cn : ℝ) / d.cd ≤ c) (he0 : π * d.e0 / 360 ≤ ε)
    (he1 : ε ≤ π * d.e1 / 360) (hρ : 0 ≤ ρ) :
    n77_m9_ER (ε / 2) (π * d.g2 / 360 - ε / 2) ρ c ≤ -((d.kn : ℝ) / d.kd * ρ) := by
  obtain ⟨hcos, hcg⟩ := n77_q9_sOK_cos h he0 he1
  have h0 := n77_q9_sOK_f h he0 he1 hρ
  have e := n77_q9_ER_eq (κ := (d.kn : ℝ) / d.kd) (c := c) hρ hcos
  rw [n77_q9_f_a (a0 := -((d.cn : ℝ) / d.cd))] at e
  simp only [hl, n77_q9_qS, n77_q9_σS, n77_q9_aS, n77_q9_sS, Bool.false_eq_true,
    ↓reduceIte] at h0
  push_cast at h0 e
  rw [neg_one_mul, neg_div] at h0
  have : 2 * π * (-c - -(d.cn / d.cd)) * 1 * ρ * Real.cos (π * d.g2 / 360) ≤ 0 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hc)) hρ) hcg
    nlinarith only [this]
  linarith

end MockTheta.N77
