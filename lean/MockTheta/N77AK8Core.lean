module

public import QSeries.Bloch.MaresCycle
public import QSeries.Analytic.RootNear
public import MockTheta.N76GLi2
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic

/-!
# Mares' regulator for the census dilogarithm: the analytic dictionary

Links the definitions of `QSeries.Bloch.MaresChallenge` (copied from Mares,
*degree-three-ramakrishnan*) to the census's dilogarithm:

* `n77_ak8_complexLi2_eq`: Mares' `complexLi2 z = −∫₀¹ log(1 − tz)/t dt` is the census's
  principal dilogarithm `V189.Li2c z = ∫₀¹ z·f(tz) dt`, for every `z`;
* `n77_ak8_complexRogers_ofReal`: for `0 < x < 1`, `R(x) = Li₂(x) + ½ log x log(1 − x)` with the
  real series `Li2R`;
* `n77_ak8_blochWigner_eq`: `D(w) = Im Li₂(w) + Re log w · Im log(1 − w)`;
* `n77_ak8_imB`, `n77_ak8_reB`, `n77_ak8_bwB`: balls for real and imaginary parts and for `D`;
* `n77_ak8_transc`: given `MaresTheorem1`, for a field `K` algebraic over `ℚ`, a unit `g` with
  `1 − gᵃ = gᵇ`, an embedding `s` with `s(gᵃ) = x ∈ (0, 1)`, `log(1 − x) = r·log x` (`r ≠ 0`
  rational) and an embedding `σ` with `D(σ(gᵃ)) ≠ 0`, the real number
  `−n·(Li₂(x) + ½ log x log(1 − x))/(4π²)` is transcendental (`n ≠ 0` rational).
-/

@[expose] public section

open Complex Polynomial
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N76 QSeries.Bloch QSeries.Ball QSeries.Ball.CBall

/-- Mares' `complexLi2` is the census's principal dilogarithm `Li2c`. -/
theorem n77_ak8_complexLi2_eq (z : ℂ) : complexLi2 z = Li2c z := by
  rw [complexLi2, Li2c, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [fL_eq (mul_ne_zero ht0 hz)]
    field_simp

lemma n77_ak8_li2_ofReal (x : ℝ) : V210.Li2 (x : ℂ) = (Li2R x : ℂ) := by
  simp only [V210.Li2, Li2R, Complex.ofReal_tsum]
  push_cast
  rfl

/-- `R(x) = Li₂(x) + ½ log x log(1 − x)` for `0 < x < 1`, with the real series. -/
theorem n77_ak8_complexRogers_ofReal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    complexRogers x = ((Li2R x + Real.log x * Real.log (1 - x) / 2 : ℝ) : ℂ) := by
  have hn : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1.le
  have hne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  rw [complexRogers, n77_ak8_complexLi2_eq, Li2c_eq_Li2 hn hne, n77_ak8_li2_ofReal,
    ← Complex.ofReal_log hx0.le, show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_log (by linarith)]
  push_cast
  ring

/-- Mares' Bloch–Wigner function: `D(w) = Im Li₂(w) + Re log w · Im log(1 − w)`. -/
theorem n77_ak8_blochWigner_eq (w : ℂ) :
    blochWigner w = (Li2c w).im + (Complex.log w).re * (Complex.log (1 - w)).im := by
  rw [blochWigner, n77_ak8_complexLi2_eq, Complex.log_re, Complex.log_im]

/-- `log(−w) = log w + πi` for `Im w < 0`. -/
lemma n77_ak8_log_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + π * I := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl _ hw
  have harg : Complex.arg w < 0 := Complex.arg_neg_iff.2 hw
  have e : -w = cexp (Complex.log w + π * I) := by
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_pi_mul_I]; ring
  have him : (Complex.log w + π * I).im = Complex.arg w + π := by simp [Complex.log_im]
  rw [e, Complex.log_exp]
  · rw [him]; linarith [Complex.neg_pi_lt_arg w]
  · rw [him]; linarith

/-! ### Balls for real parts, imaginary parts and `D` -/

/-- A ball of `Im z` (as a complex number) from a ball of `z`. -/
def n77_ak8_imB (x : CBall) : CBall := divInt (neg (mulI (add x (neg (conjB x))))) 2

/-- A ball of `Re z` (as a complex number) from a ball of `z`. -/
def n77_ak8_reB (x : CBall) : CBall := divInt (add x (conjB x)) 2

lemma n77_ak8_mem_imB {z : ℂ} {x : CBall} (hz : Mem z x) :
    Mem ((z.im : ℝ) : ℂ) (n77_ak8_imB x) := by
  unfold n77_ak8_imB
  have h := mem_divInt (mem_neg (mem_mulI (mem_add hz (mem_neg (mem_conj hz))))) (d := 2)
    (by norm_num)
  convert h using 1
  apply Complex.ext <;> simp

lemma n77_ak8_mem_reB {z : ℂ} {x : CBall} (hz : Mem z x) :
    Mem ((z.re : ℝ) : ℂ) (n77_ak8_reB x) := by
  unfold n77_ak8_reB
  have h := mem_divInt (mem_add hz (mem_conj hz)) (d := 2) (by norm_num)
  convert h using 1
  apply Complex.ext <;> simp

/-- The ball of `D(w) = Im Li₂(w) + Re log w · Im log(1 − w)` from balls of the three numbers. -/
def n77_ak8_bwB (A L1 L2 : CBall) : CBall :=
  add (n77_ak8_imB A) (mul (n77_ak8_reB L1) (n77_ak8_imB L2))

/-- If the ball of `D(w)` stays away from `0`, then `D(w) ≠ 0`. -/
theorem n77_ak8_bw_ne_zero {w : ℂ} {A L1 L2 : CBall} (hA : Mem (Li2c w) A)
    (h1 : Mem (Complex.log w) L1) (h2 : Mem (Complex.log (1 - w)) L2) {q : ℤ} (hq : 0 < q)
    (h : absGe (n77_ak8_bwB A L1 L2) q = true) : blochWigner w ≠ 0 := by
  have hm := mem_add (n77_ak8_mem_imB hA) (mem_mul (n77_ak8_mem_reB h1) (n77_ak8_mem_imB h2))
  have hg := absGe_spec hm h
  intro h0
  rw [n77_ak8_blochWigner_eq] at h0
  have e : (((Li2c w).im : ℝ) : ℂ) + (((Complex.log w).re : ℝ) : ℂ) *
      (((Complex.log (1 - w)).im : ℝ) : ℂ) = 0 := by
    exact_mod_cast h0
  rw [e, norm_zero] at hg
  have : (0 : ℝ) < (q : ℝ) / S := div_pos (by exact_mod_cast hq) S_pos
  linarith

/-! ### Certificates for `D(w) ≠ 0` and for a root of a polynomial -/

lemma n77_ak8_im_neg_of_mem {w : ℂ} {x : CBall} (hw : Mem w x) (h : x.im + x.rad < 0) :
    w.im < 0 := by
  have h1 : |w.im - (x.im : ℝ) / S| ≤ (x.rad : ℝ) / S := by
    refine le_trans ?_ hw
    have := Complex.abs_im_le_norm (w - x.c)
    simpa [c] using this
  have hS := S_pos
  have h2 : ((x.im + x.rad : ℤ) : ℝ) < 0 := by exact_mod_cast h
  have h3 : ((x.im : ℝ) + x.rad) / S < 0 := div_neg_of_neg_of_pos (by exact_mod_cast h2) hS
  rw [add_div] at h3
  linarith [(abs_le.1 h1).2]

/-- The check `D(w) ≠ 0` for `w` in the ball `wB` outside the unit disc with `Im w < 0`:
balls of `log w`, `log(1 − w)` (Newton starts `l1`, `l2`), `log(−w) = log w + πi`, `Li₂(w)` by
the inversion formula (`li2InvB`), and `|D| ≥ q/S`. -/
def n77_ak8_chkInv (wB : CBall) (l1 l2 : ℤ × ℤ) (ρ : ℤ) (N : ℕ) (q : ℤ) : Bool :=
  decide (wB.im + wB.rad < 0) && decide (0 < q) &&
    match logB wB l1, logB (add one (neg wB)) l2 with
    | some L1, some L2 =>
      match li2InvB wB (add L1 (mulI piB)) ρ N with
      | some A => absGe (n77_ak8_bwB A L1 L2) q
      | none => false
    | _, _ => false

theorem n77_ak8_bw_ne_zero_inv {w : ℂ} {wB : CBall} (hw : Mem w wB) {l1 l2 : ℤ × ℤ} {ρ : ℤ}
    {N : ℕ} {q : ℤ} (h : n77_ak8_chkInv wB l1 l2 ρ N q = true) : blochWigner w ≠ 0 := by
  unfold n77_ak8_chkInv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨him, hq⟩, h⟩ := h
  have hwim := n77_ak8_im_neg_of_mem hw him
  cases h1 : logB wB l1 with
  | none => rw [h1] at h; simp at h
  | some L1 =>
    cases h2 : logB (add one (neg wB)) l2 with
    | none => rw [h1, h2] at h; simp at h
    | some L2 =>
      rw [h1, h2] at h
      dsimp only at h
      cases h3 : li2InvB wB (add L1 (mulI piB)) ρ N with
      | none => rw [h3] at h; simp at h
      | some A =>
        rw [h3] at h
        have hL1 := (mem_logB hw h1).1
        have hL2 := (mem_logB (mem_add mem_one (mem_neg hw)) h2).1
        rw [← sub_eq_add_neg] at hL2
        have hLn : Mem (Complex.log (-w)) (add L1 (mulI piB)) := by
          rw [n77_ak8_log_neg hwim, mul_comm]; exact mem_add hL1 (mem_mulI mem_pi)
        have hs : -w ∈ slitPlane := Or.inr (by rw [neg_im]; linarith)
        have hA := n76_gd_mem_Li2c_inv hw hLn hs h3
        exact n77_ak8_bw_ne_zero hA hL1 hL2 hq h

/-- The check `D(w) ≠ 0` for `w` in the ball `wB` inside the closed unit disc (`li2B`). -/
def n77_ak8_chkDisc (wB : CBall) (l1 l2 : ℤ × ℤ) (ρ : ℤ) (N : ℕ) (q : ℤ) : Bool :=
  inDisc wB && decide (0 < q) &&
    match logB wB l1, logB (add one (neg wB)) l2, li2B wB ρ N with
    | some L1, some L2, some A => absGe (n77_ak8_bwB A L1 L2) q
    | _, _, _ => false

theorem n77_ak8_bw_ne_zero_disc {w : ℂ} {wB : CBall} (hw : Mem w wB) {l1 l2 : ℤ × ℤ} {ρ : ℤ}
    {N : ℕ} {q : ℤ} (h : n77_ak8_chkDisc wB l1 l2 ρ N q = true) : blochWigner w ≠ 0 := by
  unfold n77_ak8_chkDisc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hq⟩, h⟩ := h
  cases h1 : logB wB l1 with
  | none => rw [h1] at h; simp at h
  | some L1 =>
    cases h2 : logB (add one (neg wB)) l2 with
    | none => rw [h1, h2] at h; simp at h
    | some L2 =>
      cases h3 : li2B wB ρ N with
      | none => rw [h1, h2, h3] at h; simp at h
      | some A =>
        rw [h1, h2, h3] at h
        have hL1 := (mem_logB hw h1).1
        have hL2 := (mem_logB (mem_add mem_one (mem_neg hw)) h2).1
        rw [← sub_eq_add_neg] at hL2
        have hA := n76_gd_mem_Li2c_disc hw (norm_le_one_of_inDisc hw hd) h3
        exact n77_ak8_bw_ne_zero hA hL1 hL2 hq h

/-- A root of a monic complex polynomial `pC` of degree `n ≥ 1` in the ball `⟨re, im, rad⟩`,
given a ball `P` of `pC((re + im·i)/S)` with `|P| ≤ q/S ≤ (rad/S)ⁿ`. -/
theorem n77_ak8_root_ball {pC : ℂ[X]} (hm : pC.Monic) (hd : pC.natDegree ≠ 0) (re im rad : ℤ)
    (hrad : 0 ≤ rad) {P : CBall} (hP : Mem (pC.eval (⟨re, im, rad⟩ : CBall).c) P) {q : ℤ}
    (hq : absLe P q = true) (hδ : (q : ℝ) / S ≤ ((rad : ℝ) / S) ^ pC.natDegree) :
    ∃ r : ℂ, pC.IsRoot r ∧ Mem r ⟨re, im, rad⟩ := by
  have h1 := (absLe_spec hP hq).trans hδ
  have hS := S_pos
  obtain ⟨r, hr, hle⟩ := QSeries.Analytic.exists_isRoot_norm_sub_le hm hd _
    (div_nonneg (by exact_mod_cast hrad) hS.le) h1
  exact ⟨r, hr, hle⟩

/-! ### Transcendence for one-point cycles in `(0, 1)` -/

/-- Given `MaresTheorem1`: for a field `K` algebraic over `ℚ`, a unit `g` with `1 − gᵃ = gᵇ`,
an embedding `s` with `s(gᵃ) = x ∈ (0, 1)`, `log(1 − x) = r·log x` (`r ≠ 0` rational) and an
embedding `σ` with `D(σ(gᵃ)) ≠ 0`, the real number `−n·(Li₂(x) + ½ log x log(1 − x))/(4π²)` is
transcendental for every rational `n ≠ 0`. -/
theorem n77_ak8_transc (hM : MaresTheorem1) {K : Type} [Field K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] (s σ : K →+* ℂ) (g : Kˣ) (a b : ℤ)
    (hab : 1 - ((g ^ a : Kˣ) : K) = ((g ^ b : Kˣ) : K)) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hs : s ((g ^ a : Kˣ) : K) = x) (r : ℚ) (hr0 : r ≠ 0)
    (hr : Real.log (1 - x) = r * Real.log x) (hD : blochWigner (σ ((g ^ a : Kˣ) : K)) ≠ 0)
    (n : ℚ) (hn : n ≠ 0) :
    Transcendental ℚ
      (-(n : ℝ) * (Li2R x + Real.log x * Real.log (1 - x) / 2) / (4 * π ^ 2)) := by
  have hz0 : ((g ^ a : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have hz1 : ((g ^ a : Kˣ) : K) ≠ 1 := by
    intro h1
    have := hab
    rw [h1, sub_self] at this
    exact Units.ne_zero _ this.symm
  let z : Punc K := ⟨_, hz0, hz1⟩
  have hlog : Complex.log (1 - s z.1) = (r : ℂ) * Complex.log (s z.1) := by
    change Complex.log (1 - s ((g ^ a : Kˣ) : K)) = _
    rw [hs, show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by linarith), ← Complex.ofReal_log hx0.le, hr]
    push_cast; ring
  have h := transcendental_rogers_single hM K s σ z g a b rfl hab n hn r hr0 hlog hD
  apply transcendental_of_ofReal
  change Transcendental ℚ (-(n : ℂ) * complexRogers (s ((g ^ a : Kˣ) : K)) /
    (4 * (Real.pi : ℂ) ^ 2)) at h
  rw [hs, n77_ak8_complexRogers_ofReal hx0 hx1] at h
  convert h using 1
  push_cast
  ring

end MockTheta.N77
