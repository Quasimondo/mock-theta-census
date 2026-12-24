module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Hankel's formula for `1/Γ`

For `n > 0`, `s ∈ ℂ` and the Hankel contour made of the ray `Im τ = −a` from `−∞` to `b − ia`, the
segment from `b − ia` to `b + ic` and the ray `Im τ = c` from `b + ic` back to `−∞`
(`a, b, c > 0`), with the principal power `τ^{−s}`:

  `(1/2πi)∫_H e^{nτ}τ^{−s}dτ = n^{s−1}/Γ(s)`        (`hankel_gamma`).

The proof works with `τ = e^w`: `G_s(w) = e^{ne^w}e^{(1−s)w}` (`hankelG`) is entire, and
`Φ(log τ)` is a primitive of `e^{nτ}τ^{−s}` on the slit plane for a primitive `Φ` of `G_s`. The
contour integral is the limit of `V_s(L) = ∫_{−π}^{π} G_s(L + iy)·i dy` as `L → ∞`
(`hankelV`; the pieces of the circle `|τ| = e^L` between the rays and the cut tend to `0`).
* For `Re s < 1`: closing the rectangle `[−L, L] × [−π, π]`, the vertical side at `−L` tends to
  `0` and the horizontal sides give `(e^{iπ(1−s)} − e^{−iπ(1−s)})∫_ℝ e^{−ne^u}e^{(1−s)u}du =
  2i·sin(πs)·n^{s−1}Γ(1 − s)`, which is `2πi·n^{s−1}/Γ(s)` by Euler's reflection formula
  (`tendsto_hankelV_of_re_lt_one`).
* For `s = 1`: the horizontal sides cancel and the vertical side tends to `2πi`.
* For the rest: `G_s′ = nG_{s−1} + (1 − s)G_s` gives `V_s = (G_s(L + iπ) − G_s(L − iπ) −
  nV_{s−1})/(1 − s)`, and `Γ(s) = (s − 1)Γ(s − 1)`; induction on `⌊Re s⌋`.

Then the series form: `(1/2πi)∫_H e^{A/τ+nτ}τ^{−s}dτ = Σ_m A^m n^{m+s−1}/(m!Γ(m + s))`
(`hankel_exp_series`), by expanding `e^{A/τ}` on the contour (where `|τ| ≥ min(a, b, c)`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

noncomputable section

/-! ### The entire function `G_s` and the vertical integrals -/

/-- `G_s(w) = e^{n e^w}·e^{(1−s)w}`. -/
def hankelG (n : ℝ) (s w : ℂ) : ℂ := cexp (n * cexp w) * cexp ((1 - s) * w)

/-- `V_s(L) = ∫_{−π}^{π} G_s(L + iy)·i dy`. -/
def hankelV (n : ℝ) (s : ℂ) (L : ℝ) : ℂ := ∫ y in (-π)..π, hankelG n s (L + y * I) * I

lemma differentiable_hankelG (n : ℝ) (s : ℂ) : Differentiable ℂ (hankelG n s) := by
  unfold hankelG; fun_prop

lemma continuous_hankelG (n : ℝ) (s : ℂ) : Continuous (hankelG n s) :=
  (differentiable_hankelG n s).continuous

lemma hasDerivAt_hankelG (n : ℝ) (s w : ℂ) :
    HasDerivAt (hankelG n s) (n * hankelG n (s - 1) w + (1 - s) * hankelG n s w) w := by
  have h1 : HasDerivAt (fun w ↦ cexp (n * cexp w)) (cexp (n * cexp w) * (n * cexp w)) w :=
    ((hasDerivAt_exp w).const_mul (n : ℂ)).cexp
  have h2 : HasDerivAt (fun w ↦ cexp ((1 - s) * w)) (cexp ((1 - s) * w) * (1 - s)) w := by
    simpa using ((hasDerivAt_id w).const_mul (1 - s)).cexp
  refine (h1.mul h2).congr_deriv ?_
  simp only [hankelG]
  have : cexp ((1 - (s - 1)) * w) = cexp w * cexp ((1 - s) * w) := by
    rw [← Complex.exp_add]; ring_nf
  rw [this]; ring

lemma norm_hankelG (n : ℝ) (s : ℂ) (x y : ℝ) :
    ‖hankelG n s (x + y * I)‖ =
      Real.exp (n * Real.exp x * Real.cos y) * Real.exp ((1 - s.re) * x + s.im * y) := by
  rw [hankelG, norm_mul, Complex.norm_exp, Complex.norm_exp]
  congr 2
  · rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [mul_re, ofReal_re, ofReal_im, add_re, mul_im, I_re, I_im, add_im]
    ring
  · simp only [mul_re, sub_re, one_re, add_re, ofReal_re, I_re, mul_im, ofReal_im, I_im, sub_im,
      one_im, add_im]
    ring

lemma hankelG_add_pi (n : ℝ) (s : ℂ) (u : ℝ) :
    hankelG n s (u + π * I) = cexp (-(n * Real.exp u)) * cexp ((1 - s) * u) *
      cexp ((1 - s) * (π * I)) := by
  rw [hankelG, Complex.exp_add, Complex.exp_pi_mul_I, mul_add, Complex.exp_add, Complex.ofReal_exp]
  ring_nf

lemma hankelG_sub_pi (n : ℝ) (s : ℂ) (u : ℝ) :
    hankelG n s (u - π * I) = cexp (-(n * Real.exp u)) * cexp ((1 - s) * u) *
      cexp (-((1 - s) * (π * I))) := by
  rw [hankelG, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, mul_add,
    Complex.exp_add, Complex.ofReal_exp]
  ring_nf

/-- `G_s(L + iπ) − G_s(L − iπ) = n·V_{s−1}(L) + (1 − s)·V_s(L)`. -/
lemma hankelV_rec (n : ℝ) (s : ℂ) (L : ℝ) :
    hankelG n s (L + π * I) - hankelG n s (L - π * I) =
      n * hankelV n (s - 1) L + (1 - s) * hankelV n s L := by
  have hd : ∀ y ∈ [[-π, π]], HasDerivAt (fun y : ℝ ↦ hankelG n s (L + y * I))
      ((n * hankelG n (s - 1) (L + y * I) + (1 - s) * hankelG n s (L + y * I)) * I) y := by
    intro y _
    have h : HasDerivAt (fun y : ℝ ↦ (L : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).comp_ofReal.const_add (L : ℂ)
    exact (hasDerivAt_hankelG n s _).comp y h
  have hc : Continuous fun y : ℝ ↦
      (n * hankelG n (s - 1) (L + y * I) + (1 - s) * hankelG n s (L + y * I)) * I := by
    have := continuous_hankelG n (s - 1); have := continuous_hankelG n s; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have e1 : (L : ℂ) + ((-π : ℝ) : ℂ) * I = L - π * I := by push_cast; ring
  have e2 : (L : ℂ) + ((π : ℝ) : ℂ) * I = L + π * I := by push_cast; ring
  rw [e1, e2] at h
  rw [← h, hankelV, hankelV, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun y _ ↦ by ring
  · exact (by have := continuous_hankelG n (s - 1); fun_prop : Continuous fun y : ℝ ↦
      (n : ℂ) * (hankelG n (s - 1) (L + y * I) * I)).intervalIntegrable _ _
  · exact (by have := continuous_hankelG n s; fun_prop : Continuous fun y : ℝ ↦
      (1 - s) * (hankelG n s (L + y * I) * I)).intervalIntegrable _ _

/-! ### The rectangle -/

lemma exists_prim_hankelG (n : ℝ) (s : ℂ) : ∃ Φ : ℂ → ℂ, ∀ w, HasDerivAt Φ (hankelG n s w) w := by
  obtain ⟨Φ, hΦ⟩ := (differentiable_hankelG n s).isExactOn_univ
  exact ⟨Φ, fun w ↦ hΦ w (mem_univ w)⟩

lemma hankelV_eq_prim {n : ℝ} {s : ℂ} {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (hankelG n s w) w)
    (x : ℝ) : hankelV n s x = Φ (x + π * I) - Φ (x - π * I) := by
  have hd : ∀ y ∈ [[-π, π]], HasDerivAt (fun y : ℝ ↦ Φ (x + y * I))
      (hankelG n s (x + y * I) * I) y := by
    intro y _
    have h : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).comp_ofReal.const_add (x : ℂ)
    exact (hΦ _).comp y h
  have hc : Continuous fun y : ℝ ↦ hankelG n s (x + y * I) * I := by
    have := continuous_hankelG n s; fun_prop
  rw [hankelV, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  push_cast; ring_nf

lemma horiz_eq_prim {n : ℝ} {s : ℂ} {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (hankelG n s w) w)
    (c : ℂ) (a b : ℝ) : ∫ u in a..b, hankelG n s (u + c) = Φ (b + c) - Φ (a + c) := by
  have hd : ∀ u ∈ [[a, b]], HasDerivAt (fun u : ℝ ↦ Φ (u + c)) (hankelG n s (u + c)) u := by
    intro u _
    have h : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + c) 1 u := by
      simpa using (hasDerivAt_id (u : ℂ)).comp_ofReal.add_const c
    have h2 := (hΦ ((u : ℂ) + c)).comp u h
    rw [mul_one] at h2; exact h2
  have hc : Continuous fun u : ℝ ↦ hankelG n s (u + c) := by
    have := continuous_hankelG n s; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)

/-- The rectangle `[−M, L] × [−π, π]`. -/
lemma hankelV_rect (n : ℝ) (s : ℂ) (L M : ℝ) :
    hankelV n s L = hankelV n s (-M) + (∫ u in (-M)..L, hankelG n s (u + π * I)) -
      ∫ u in (-M)..L, hankelG n s (u + -(π * I)) := by
  obtain ⟨Φ, hΦ⟩ := exists_prim_hankelG n s
  rw [hankelV_eq_prim hΦ, hankelV_eq_prim hΦ, horiz_eq_prim hΦ, horiz_eq_prim hΦ]
  push_cast; ring_nf

/-! ### `Re s < 1` -/

/-- `f(u) = e^{−ne^u}e^{(1−s)u}`. -/
def hankelF (n : ℝ) (s : ℂ) (u : ℝ) : ℂ := cexp (-(n * Real.exp u)) * cexp ((1 - s) * u)

lemma cexp_ofReal_cpow (x : ℝ) (w : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ w = cexp (x * w) := by
  rw [Complex.ofReal_exp, cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
  · simp [Real.pi_pos]
  · simp [Real.pi_pos.le]

lemma hankelF_one_eq (s : ℂ) (x : ℝ) :
    hankelF 1 s x = Real.exp x • (((Real.exp (-Real.exp x) : ℝ) : ℂ) *
      ((Real.exp x : ℝ) : ℂ) ^ ((1 - s) - 1)) := by
  rw [hankelF, cexp_ofReal_cpow, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_exp, ← mul_assoc, mul_comm (cexp (x : ℂ)), mul_assoc,
    ← Complex.exp_add]
  simp only [← Complex.exp_add]; push_cast; ring_nf

lemma integrable_hankelF_one {s : ℂ} (hs : s.re < 1) : Integrable (hankelF 1 s) := by
  have h := (integrable_comp_exp (fun y : ℝ ↦ ((Real.exp (-y) : ℝ) : ℂ) *
    (y : ℂ) ^ ((1 - s) - 1))).2 (by
      have := GammaIntegral_convergent (s := 1 - s) (by simp; linarith)
      refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simp)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  rw [hankelF_one_eq]

lemma integral_hankelF_one {s : ℂ} (hs : s.re < 1) :
    ∫ u, hankelF 1 s u = Complex.Gamma (1 - s) := by
  rw [Complex.Gamma_eq_integral (by simp; linarith), GammaIntegral]
  simp_rw [hankelF_one_eq]
  rw [integral_comp_exp (fun y : ℝ ↦ ((Real.exp (-y) : ℝ) : ℂ) * (y : ℂ) ^ ((1 - s) - 1))]

lemma hankelF_eq_shift {n : ℝ} (hn : 0 < n) (s : ℂ) (u : ℝ) :
    hankelF n s u = cexp (-((1 - s) * Real.log n)) * hankelF 1 s (u + Real.log n) := by
  simp only [hankelF, Real.exp_add, Real.exp_log hn]
  push_cast
  simp only [← Complex.exp_add]; ring_nf

lemma integrable_hankelF {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : s.re < 1) :
    Integrable (hankelF n s) := by
  have h := ((integrable_hankelF_one hs).comp_add_right (Real.log n)).const_mul
    (cexp (-((1 - s) * Real.log n)))
  exact h.congr (Eventually.of_forall fun u ↦ (hankelF_eq_shift hn s u).symm)

lemma ofReal_cpow_eq_cexp {n : ℝ} (hn : 0 < n) (w : ℂ) : (n : ℂ) ^ w = cexp (Real.log n * w) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_log hn.le]

lemma integral_hankelF {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : s.re < 1) :
    ∫ u, hankelF n s u = (n : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) := by
  simp_rw [hankelF_eq_shift hn s]
  rw [integral_const_mul, integral_add_right_eq_self (fun u ↦ hankelF 1 s u),
    integral_hankelF_one hs, ofReal_cpow_eq_cexp hn]
  congr 2; ring

lemma two_I_sin_mul_Gamma {s : ℂ} (hs : s.re < 1) :
    (cexp ((1 - s) * (π * I)) - cexp (-((1 - s) * (π * I)))) * Complex.Gamma (1 - s) =
      2 * π * I / Complex.Gamma s := by
  have e : cexp ((1 - s) * (π * I)) - cexp (-((1 - s) * (π * I))) =
      2 * I * Complex.sin (π * s) := by
    rw [Complex.sin, show (1 - s) * (π * I) = π * I + -(π * s * I) by ring,
      show -(π * I + -(π * s * I)) = -(π * I) + π * s * I by ring, Complex.exp_add,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
    ring_nf; rw [I_sq]; ring
  rw [e]
  have hr := Complex.Gamma_mul_Gamma_one_sub s
  by_cases hsin : Complex.sin (π * s) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hsin
    have hsk : s = k := by
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp at hk; linear_combination hk
    have hk0 : k ≤ 0 := by
      have : s.re = k := by rw [hsk]; simp
      have : (k : ℝ) < 1 := by rw [← this]; exact hs
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hk0
    have hG : Gamma s = 0 := by rw [hsk]; push_cast; exact Complex.Gamma_neg_nat_eq_zero m
    rw [hsin, hG]; simp
  · have hG : Gamma s ≠ 0 := by
      intro h; rw [h, zero_mul] at hr
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact (div_ne_zero hπ hsin) hr.symm
    have : Gamma (1 - s) = π / Complex.sin (π * s) / Complex.Gamma s := by
      rw [← hr]; field_simp
    rw [this]; field_simp

lemma norm_hankelV_le (n : ℝ) (s : ℂ) {x : ℝ} (hx : x ≤ 0) (hn : 0 ≤ n) :
    ‖hankelV n s x‖ ≤ 2 * π * (Real.exp n * Real.exp ((1 - s.re) * x + π * |s.im|)) := by
  rw [hankelV]
  have hb : ∀ y ∈ Ι (-π) π, ‖hankelG n s (x + y * I) * I‖ ≤
      Real.exp n * Real.exp ((1 - s.re) * x + π * |s.im|) := by
    intro y hy
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
    rw [norm_mul, norm_I, mul_one, norm_hankelG]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (Real.exp_pos _).le
    · have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx
      have h2 := Real.cos_le_one y
      have h3 : 0 ≤ Real.exp x := (Real.exp_pos x).le
      nlinarith [Real.neg_one_le_cos y, mul_nonneg hn h3]
    · have : |y| ≤ π := abs_le.2 ⟨hy.1.le, hy.2⟩
      have h1 : s.im * y ≤ |s.im| * |y| := by rw [← abs_mul]; exact le_abs_self _
      have h2 := mul_le_mul_of_nonneg_left this (abs_nonneg s.im)
      linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < π - -π)]; ring

lemma tendsto_hankelV_neg_of_re_lt_one {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : s.re < 1) :
    Tendsto (fun L : ℝ ↦ hankelV n s (-L)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun L : ℝ ↦ 2 * π * (Real.exp n * Real.exp ((1 - s.re) * -L +
      π * |s.im|))) atTop (𝓝 0) := by
    have h : Tendsto (fun L : ℝ ↦ (1 - s.re) * -L + π * |s.im|) atTop atBot := by
      refine tendsto_atBot_add_const_right _ _ ?_
      exact (tendsto_neg_atTop_atBot.const_mul_atBot (by linarith : 0 < 1 - s.re)).congr
        fun L ↦ rfl
    simpa using ((Real.tendsto_exp_atBot.comp h).const_mul (Real.exp n)).const_mul (2 * π)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with L hL
  exact norm_hankelV_le n s (by linarith) hn.le

lemma hankelV_eq_of_re_lt_one (n : ℝ) (s : ℂ) (L : ℝ) :
    hankelV n s L = hankelV n s (-L) + (cexp ((1 - s) * (π * I)) -
      cexp (-((1 - s) * (π * I)))) * ∫ u in (-L)..L, hankelF n s u := by
  have h1 : ∫ u in (-L)..L, hankelG n s (u + π * I) =
      (∫ u in (-L)..L, hankelF n s u) * cexp ((1 - s) * (π * I)) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [hankelG_add_pi]; rfl
  have h2 : ∫ u in (-L)..L, hankelG n s (u + -(π * I)) =
      (∫ u in (-L)..L, hankelF n s u) * cexp (-((1 - s) * (π * I))) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [← sub_eq_add_neg, hankelG_sub_pi]; rfl
  rw [hankelV_rect n s L L, h1, h2]; ring

/-- `V_s(L) → 2πi·n^{s−1}/Γ(s)` for `Re s < 1`. -/
lemma tendsto_hankelV_of_re_lt_one {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : s.re < 1) :
    Tendsto (hankelV n s) atTop (𝓝 (2 * π * I * (n : ℂ) ^ (s - 1) / Complex.Gamma s)) := by
  have hi := intervalIntegral_tendsto_integral (integrable_hankelF hn hs)
    tendsto_neg_atTop_atBot tendsto_id
  have h := (tendsto_hankelV_neg_of_re_lt_one hn hs).add (hi.const_mul
    (cexp ((1 - s) * (π * I)) - cexp (-((1 - s) * (π * I)))))
  rw [integral_hankelF hn hs, zero_add] at h
  have e : (cexp ((1 - s) * (π * I)) - cexp (-((1 - s) * (π * I)))) *
      ((n : ℂ) ^ (s - 1) * Complex.Gamma (1 - s)) =
      2 * π * I * (n : ℂ) ^ (s - 1) / Complex.Gamma s := by
    rw [mul_comm ((n : ℂ) ^ (s - 1)), ← mul_assoc, two_I_sin_mul_Gamma hs]; ring
  rw [e] at h
  exact h.congr fun L ↦ (hankelV_eq_of_re_lt_one n s L).symm

/-! ### `s = 1` -/

lemma tendsto_hankelV_one {n : ℝ} (hn : 0 < n) :
    Tendsto (hankelV n 1) atTop (𝓝 (2 * π * I)) := by
  have hconst : ∀ L, hankelV n 1 L = hankelV n 1 (-L) := fun L ↦ by
    rw [hankelV_eq_of_re_lt_one]; simp
  have hlim : Tendsto (fun L : ℝ ↦ hankelV n 1 (-L)) atTop (𝓝 (2 * π * I)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun L : ℝ ↦ 2 * π * (2 * (n * Real.exp (-L)))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul n).const_mul
        2 |>.const_mul (2 * π)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
    have hev : ∀ᶠ L : ℝ in atTop, n * Real.exp (-L) ≤ 1 := by
      have := ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul n)
      simp only [mul_zero] at this
      exact this.eventually (ge_mem_nhds one_pos) |>.mono fun L h ↦ h
    filter_upwards [hev] with L hL
    have hc : Continuous fun y : ℝ ↦ hankelG n 1 ((-L : ℝ) + y * I) * I := by
      have := continuous_hankelG n 1; fun_prop
    have e : hankelV n 1 (-L) - 2 * π * I =
        ∫ y in (-π)..π, (hankelG n 1 ((-L : ℝ) + y * I) * I - I) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hankelV]
      simp only [real_smul]; push_cast; ring
    rw [e]
    have hb2 : ∀ y ∈ Ι (-π) π, ‖hankelG n 1 ((-L : ℝ) + y * I) * I - I‖ ≤
        2 * (n * Real.exp (-L)) := by
      intro y _
      have hw : ‖(n : ℂ) * cexp ((-L : ℝ) + y * I)‖ = n * Real.exp (-L) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le, Complex.norm_exp]
        simp
      rw [← sub_one_mul, norm_mul, norm_I, mul_one, hankelG, sub_self, zero_mul,
        Complex.exp_zero, mul_one, ← hw]
      exact Complex.norm_exp_sub_one_le (hw ▸ hL)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb2).trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < π - -π)]; ring
  exact hlim.congr fun L ↦ (hconst L).symm

/-! ### The recursion and all `s` -/

lemma tendsto_exp_mul_exp_neg {n : ℝ} (hn : 0 < n) (p : ℝ) :
    Tendsto (fun L : ℝ ↦ Real.exp (p * L) * Real.exp (-(n * Real.exp L))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p n hn).comp Real.tendsto_exp_atTop
  refine h.congr fun L ↦ ?_
  simp only [Function.comp, ← Real.exp_mul, neg_mul]
  ring_nf

lemma tendsto_hankelG_pm_pi {n : ℝ} (hn : 0 < n) (s : ℂ) (σ : ℝ) (hσ : Real.cos σ = -1) :
    Tendsto (fun L : ℝ ↦ hankelG n s (L + σ * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_exp_mul_exp_neg hn (1 - s.re)).const_mul (Real.exp (s.im * σ))
  rw [mul_zero] at h
  refine h.congr fun L ↦ ?_
  rw [norm_hankelG, hσ, Real.exp_add]; ring_nf

lemma tendsto_hankelV_rec {n : ℝ} (hn : 0 < n) {s : ℂ} (hs : s ≠ 1)
    (h : Tendsto (hankelV n (s - 1)) atTop
      (𝓝 (2 * π * I * (n : ℂ) ^ (s - 1 - 1) / Complex.Gamma (s - 1)))) :
    Tendsto (hankelV n s) atTop (𝓝 (2 * π * I * (n : ℂ) ^ (s - 1) / Complex.Gamma s)) := by
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have heq : ∀ L, hankelV n s L = (hankelG n s (L + π * I) - hankelG n s (L - π * I) -
      n * hankelV n (s - 1) L) / (1 - s) := fun L ↦ by
    rw [hankelV_rec]; field_simp; ring
  have hp := tendsto_hankelG_pm_pi hn s π (Real.cos_pi)
  have hm := tendsto_hankelG_pm_pi hn s (-π) (by rw [Real.cos_neg, Real.cos_pi])
  have hlim := ((hp.sub hm).sub (h.const_mul (n : ℂ))).div_const (1 - s)
  have e1 : ∀ L : ℝ, (L : ℂ) + ((-π : ℝ) : ℂ) * I = L - π * I := fun L ↦ by push_cast; ring
  simp only [e1] at hlim
  refine (hlim.congr fun L ↦ (heq L).symm).trans (le_of_eq ?_)
  congr 1
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  have hG : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    rw [← Complex.Gamma_add_one _ hs0]; ring_nf
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : (n : ℂ) ^ (s - 1) = (n : ℂ) ^ (s - 1 - 1) * n := by
    rw [show s - 1 = (s - 1 - 1) + 1 by ring, cpow_add _ _ hn0, cpow_one]; ring_nf
  rw [hG, hpow]
  by_cases h0 : Complex.Gamma (s - 1) = 0
  · simp [h0]
  · field_simp; ring

lemma tendsto_hankelV_nat {n : ℝ} (hn : 0 < n) (k : ℕ) : ∀ s : ℂ, s.re < k + 1 →
    Tendsto (hankelV n s) atTop (𝓝 (2 * π * I * (n : ℂ) ^ (s - 1) / Complex.Gamma s)) := by
  induction k with
  | zero => intro s hs; exact tendsto_hankelV_of_re_lt_one hn (by simpa using hs)
  | succ k ih =>
    intro s hs
    by_cases h1 : s.re < 1
    · exact tendsto_hankelV_of_re_lt_one hn h1
    by_cases hs1 : s = 1
    · subst hs1; simpa using tendsto_hankelV_one hn
    exact tendsto_hankelV_rec hn hs1 (ih (s - 1) (by simp; push_cast at hs; linarith))

/-- `V_s(L) → 2πi·n^{s−1}/Γ(s)` as `L → ∞`, for every `s`. -/
theorem tendsto_hankelV {n : ℝ} (hn : 0 < n) (s : ℂ) :
    Tendsto (hankelV n s) atTop (𝓝 (2 * π * I * (n : ℂ) ^ (s - 1) / Complex.Gamma s)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt s.re
  exact tendsto_hankelV_nat hn k s (by linarith)

/-! ### The Hankel contour -/

/-- The integrand `e^{nτ}τ^{−s}` (principal power). -/
def hankelInt (n : ℝ) (s τ : ℂ) : ℂ := cexp (n * τ) * τ ^ (-s)

lemma continuousAt_hankelInt (n : ℝ) (s : ℂ) {τ : ℂ} (hτ : τ ∈ slitPlane) :
    ContinuousAt (hankelInt n s) τ :=
  (by fun_prop : Continuous fun τ : ℂ ↦ cexp (n * τ)).continuousAt.mul
    (continuousAt_cpow_const hτ)

lemma hasDerivAt_prim_log {n : ℝ} {s : ℂ} {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (hankelG n s w) w)
    {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun z ↦ Φ (Complex.log z)) (hankelInt n s z) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  refine ((hΦ _).comp z (hasDerivAt_log hz)).congr_deriv ?_
  have e : cexp ((1 - s) * Complex.log z) = z * z ^ (-s) := by
    rw [show (1 - s) * Complex.log z = Complex.log z * (1 + -s) by ring,
      ← cpow_def_of_ne_zero h0, cpow_add _ _ h0, cpow_one]
  rw [hankelG, exp_log h0, hankelInt, e]
  field_simp

lemma continuous_hankelInt_line (n : ℝ) (s : ℂ) {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun x : ℝ ↦ hankelInt n s (x + w) :=
  continuous_iff_continuousAt.2 fun x ↦ (continuousAt_hankelInt n s (τ := (x : ℂ) + w)
    (Or.inr (by simpa using hw))).comp (f := fun x : ℝ ↦ (x : ℂ) + w) (by fun_prop)

lemma continuous_hankelInt_vert (n : ℝ) (s : ℂ) {b : ℝ} (hb : 0 < b) :
    Continuous fun y : ℝ ↦ hankelInt n s (b + y * I) :=
  continuous_iff_continuousAt.2 fun y ↦ (continuousAt_hankelInt n s (τ := (b : ℂ) + y * I)
    (Or.inl (by simpa using hb))).comp (f := fun y : ℝ ↦ (b : ℂ) + y * I) (by fun_prop)

lemma ray_eq_prim {n : ℝ} {s : ℂ} {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (hankelG n s w) w)
    {w : ℂ} (hw : w.im ≠ 0) (X b : ℝ) :
    ∫ x in X..b, hankelInt n s (x + w) =
      Φ (Complex.log (b + w)) - Φ (Complex.log (X + w)) := by
  have hd : ∀ x ∈ [[X, b]], HasDerivAt (fun x : ℝ ↦ Φ (Complex.log (x + w)))
      (hankelInt n s (x + w)) x := by
    intro x _
    have h : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + w) 1 x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.add_const w
    have h2 := (hasDerivAt_prim_log hΦ (z := (x : ℂ) + w) (Or.inr (by simpa using hw))).comp x h
    rw [mul_one] at h2; exact h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_hankelInt_line n s hw).intervalIntegrable _ _)

lemma seg_eq_prim {n : ℝ} {s : ℂ} {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (hankelG n s w) w)
    {b : ℝ} (hb : 0 < b) (α β : ℝ) :
    ∫ y in α..β, hankelInt n s (b + y * I) * I =
      Φ (Complex.log (b + β * I)) - Φ (Complex.log (b + α * I)) := by
  have hd : ∀ y ∈ [[α, β]], HasDerivAt (fun y : ℝ ↦ Φ (Complex.log (b + y * I)))
      (hankelInt n s (b + y * I) * I) y := by
    intro y _
    have h : HasDerivAt (fun y : ℝ ↦ (b : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).comp_ofReal.const_add (b : ℂ)
    have h2 := (hasDerivAt_prim_log hΦ (z := (b : ℂ) + y * I) (Or.inl (by simpa using hb))).comp y h
    exact h2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_hankelInt_vert n s hb).mul continuous_const).intervalIntegrable _ _)

lemma arc_eq_prim {n : ℝ} {s : ℂ} {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (hankelG n s w) w)
    (x α β : ℝ) :
    ∫ y in α..β, hankelG n s (x + y * I) * I = Φ (x + β * I) - Φ (x + α * I) := by
  have hd : ∀ y ∈ [[α, β]], HasDerivAt (fun y : ℝ ↦ Φ (x + y * I))
      (hankelG n s (x + y * I) * I) y := by
    intro y _
    have h : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).comp_ofReal.const_add (x : ℂ)
    exact (hΦ _).comp y h
  have hc : Continuous fun y : ℝ ↦ hankelG n s (x + y * I) * I := by
    have := continuous_hankelG n s; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)

/-- `|τ^{−s}| ≤ K·e^{k|τ|}` for `|τ| ≥ m > 0`. -/
lemma norm_cpow_neg_le (s : ℂ) {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℂ, m ≤ ‖τ‖ → ‖τ ^ (-s)‖ ≤ K * Real.exp (k * ‖τ‖) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-s.re)
  refine ⟨m ^ (-s.re) * (N.factorial / (k * m) ^ N) * Real.exp (π * |s.im|), by positivity,
    fun τ hτ ↦ ?_⟩
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (hm.trans_le hτ)
  have hτp : 0 < ‖τ‖ := hm.trans_le hτ
  rw [norm_cpow_of_ne_zero hτ0, div_eq_mul_inv, ← Real.exp_neg]
  have h1 : Real.exp (-(arg τ * (-s).im)) ≤ Real.exp (π * |s.im|) := by
    apply Real.exp_le_exp.2
    have := abs_arg_le_pi τ
    have h2 : -(arg τ * (-s).im) ≤ |arg τ| * |s.im| := by
      rw [neg_im, mul_neg, neg_neg, ← abs_mul]; exact le_abs_self _
    nlinarith [abs_nonneg s.im]
  set x := ‖τ‖ / m
  have hx1 : 1 ≤ x := by rw [le_div_iff₀ hm]; linarith
  have hsplit : ‖τ‖ ^ (-s).re = m ^ (-s.re) * x ^ (-s.re) := by
    rw [neg_re, ← Real.mul_rpow hm.le (by positivity)]; congr 1; simp only [x]; field_simp
  have hxN : x ^ (-s.re) ≤ x ^ N :=
    (Real.rpow_le_rpow_of_exponent_le hx1 hN).trans_eq (Real.rpow_natCast x N)
  have hexp : x ^ N ≤ N.factorial / (k * m) ^ N * Real.exp (k * ‖τ‖) := by
    have h := Real.pow_div_factorial_le_exp (k * m * x) (by positivity) N
    have e : k * m * x = k * ‖τ‖ := by simp only [x]; field_simp
    rw [e] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    calc x ^ N * (k * m) ^ N = (k * ‖τ‖) ^ N := by rw [← e]; ring
      _ ≤ _ := by linarith
  rw [hsplit]
  calc m ^ (-s.re) * x ^ (-s.re) * Real.exp (-(arg τ * (-s).im))
      ≤ m ^ (-s.re) * (N.factorial / (k * m) ^ N * Real.exp (k * ‖τ‖)) *
          Real.exp (π * |s.im|) := by
        gcongr
        exact hxN.trans hexp
    _ = _ := by ring

lemma integrableOn_hankelInt_ray {n : ℝ} (hn : 0 < n) (s : ℂ) {w : ℂ} (hw : w.im ≠ 0) (b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ hankelInt n s (x + w)) (Iic b) := by
  obtain ⟨K, hK0, hK⟩ := norm_cpow_neg_le s (m := |w.im|) (k := n / 2) (abs_pos.2 hw) (by linarith)
  have hd := (integrableOn_exp_mul_Iic (a := n / 2) (by linarith) b).const_mul
    (K * Real.exp (n * w.re + n / 2 * ‖w‖ + n * |b|))
  refine hd.mono' ((continuous_hankelInt_line n s hw).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun x hx ↦ ?_)
  have hx : x ≤ b := hx
  have hm : |w.im| ≤ ‖(x : ℂ) + w‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + w); simpa using this
  have hτ : ‖(x : ℂ) + w‖ ≤ |x| + ‖w‖ := by
    refine (norm_add_le _ _).trans ?_; simp
  rw [hankelInt, norm_mul, Complex.norm_exp]
  have hre : (↑n * ((x : ℂ) + w)).re = n * x + n * w.re := by simp; ring
  rw [hre]
  calc Real.exp (n * x + n * w.re) * ‖((x : ℂ) + w) ^ (-s)‖
      ≤ Real.exp (n * x + n * w.re) * (K * Real.exp (n / 2 * ‖(x : ℂ) + w‖)) := by
        gcongr; exact hK _ hm
    _ ≤ Real.exp (n * x + n * w.re) * (K * Real.exp (n / 2 * (|x| + ‖w‖))) := by gcongr
    _ = K * Real.exp (n * x + n / 2 * |x| + (n * w.re + n / 2 * ‖w‖)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ K * Real.exp (n * w.re + n / 2 * ‖w‖ + n * |b|) * Real.exp (n / 2 * x) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
        rcases le_total x 0 with h | h
        · rw [abs_of_nonpos h]; nlinarith [abs_nonneg b]
        · rw [abs_of_nonneg h]; nlinarith [le_abs_self b]

/-- `X_d(L) = (e^{2L} − d²)^{1/2}`: the ray `Im τ = ±d` meets `|τ| = e^L` at `−X_d(L) ± id`. -/
def hankelX (d L : ℝ) : ℝ := √(Real.exp L ^ 2 - d ^ 2)

lemma hankelX_facts {d L : ℝ} (hd : 0 < d) (hL : 2 * d ≤ Real.exp L) :
    hankelX d L ^ 2 = Real.exp L ^ 2 - d ^ 2 ∧ Real.exp L / 2 ≤ hankelX d L := by
  have h1 : 0 ≤ Real.exp L ^ 2 - d ^ 2 := by nlinarith
  refine ⟨Real.sq_sqrt h1, Real.le_sqrt_of_sq_le ?_⟩
  nlinarith

lemma tendsto_hankelX {d : ℝ} (hd : 0 < d) : Tendsto (hankelX d) atTop atTop := by
  have hev : ∀ᶠ L in atTop, 2 * d ≤ Real.exp L := Real.tendsto_exp_atTop.eventually_ge_atTop _
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [hev] with L hL using (hankelX_facts hd hL).2

lemma log_hankel_pt {d L : ℝ} (hd : 0 < d) (hL : 2 * d ≤ Real.exp L) {z : ℂ}
    (hz : z = -(hankelX d L : ℂ) + d * I ∨ z = -(hankelX d L : ℂ) + -(d * I)) :
    ‖z‖ = Real.exp L ∧ Complex.log z = L + arg z * I ∧ Real.cos (arg z) ≤ -(1 / 2) := by
  obtain ⟨h1, h2⟩ := hankelX_facts hd hL
  have hn : ‖z‖ = Real.exp L := by
    have : ‖z‖ ^ 2 = Real.exp L ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      rcases hz with rfl | rfl <;> simp [Complex.normSq_apply] <;> nlinarith
    have h0 : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith [Real.exp_pos L, sq_nonneg (‖z‖ - Real.exp L), sq_nonneg (‖z‖ + Real.exp L)]
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hn]; exact Real.exp_pos _
  refine ⟨hn, ?_, ?_⟩
  · apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hn]
  · rw [Complex.cos_arg hz0, hn, div_le_iff₀ (Real.exp_pos L)]
    have : z.re = -hankelX d L := by rcases hz with rfl | rfl <;> simp
    rw [this]; linarith

lemma norm_arc_le {n : ℝ} (hn : 0 < n) (s : ℂ) (L α β : ℝ) (hα : -π ≤ α) (hα2 : α ≤ π)
    (hβ : -π ≤ β) (hβ2 : β ≤ π) (hcos : ∀ y ∈ Ι α β, Real.cos y ≤ -(1 / 2)) :
    ‖∫ y in α..β, hankelG n s (L + y * I) * I‖ ≤
      2 * π * (Real.exp ((1 - s.re) * L) * Real.exp (-(n / 2 * Real.exp L)) *
        Real.exp (π * |s.im|)) := by
  have hb : ∀ y ∈ Ι α β, ‖hankelG n s (L + y * I) * I‖ ≤
      Real.exp ((1 - s.re) * L) * Real.exp (-(n / 2 * Real.exp L)) * Real.exp (π * |s.im|) := by
    intro y hy
    have hy' : |y| ≤ π := by
      rcases le_total α β with h | h
      · rw [uIoc_of_le h] at hy; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rw [uIoc_of_ge h] at hy; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [norm_mul, norm_I, mul_one, norm_hankelG]
    have h1 : Real.exp (n * Real.exp L * Real.cos y) ≤ Real.exp (-(n / 2 * Real.exp L)) := by
      apply Real.exp_le_exp.2
      have := hcos y hy
      have : 0 < n * Real.exp L := by positivity
      nlinarith
    have h2 : Real.exp ((1 - s.re) * L + s.im * y) ≤
        Real.exp ((1 - s.re) * L) * Real.exp (π * |s.im|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have h3 : s.im * y ≤ |s.im| * |y| := by rw [← abs_mul]; exact le_abs_self _
      have h4 := mul_le_mul_of_nonneg_left hy' (abs_nonneg s.im)
      linarith
    calc _ ≤ Real.exp (-(n / 2 * Real.exp L)) *
          (Real.exp ((1 - s.re) * L) * Real.exp (π * |s.im|)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  have : |β - α| ≤ 2 * π := abs_le.2 ⟨by linarith, by linarith⟩
  have h0 : 0 ≤ Real.exp ((1 - s.re) * L) * Real.exp (-(n / 2 * Real.exp L)) *
      Real.exp (π * |s.im|) := by positivity
  nlinarith

/-- **Hankel's formula**: `∫_H e^{nτ}τ^{−s}dτ = 2πi·n^{s−1}/Γ(s)` over the contour made of the ray
`Im τ = −a` from `−∞` to `b − ia`, the segment from `b − ia` to `b + ic` and the ray `Im τ = c`
back to `−∞`. -/
theorem hankel_gamma {n a b c : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (s : ℂ) :
    (∫ x in Iic b, hankelInt n s (x - a * I)) + (∫ y in (-a)..c, hankelInt n s (b + y * I) * I) -
      (∫ x in Iic b, hankelInt n s (x + c * I)) =
      2 * π * I * (n : ℂ) ^ (s - 1) / Complex.Gamma s := by
  obtain ⟨Φ, hΦ⟩ := exists_prim_hankelG n s
  have hwl : (-((a : ℂ) * I)).im ≠ 0 := by simp [ha.ne']
  have hwu : ((c : ℂ) * I).im ≠ 0 := by simp [hc.ne']
  have hlo := integrableOn_hankelInt_ray hn s hwl b
  have hup := integrableOn_hankelInt_ray hn s hwu b
  set F : ℝ → ℂ := fun L ↦ (∫ x in (-hankelX a L)..b, hankelInt n s (x + -(a * I))) +
    (∫ y in (-a)..c, hankelInt n s (b + y * I) * I) -
    ∫ x in (-hankelX c L)..b, hankelInt n s (x + c * I)
  have hF : Tendsto F atTop (𝓝 ((∫ x in Iic b, hankelInt n s (x - a * I)) +
      (∫ y in (-a)..c, hankelInt n s (b + y * I) * I) -
      (∫ x in Iic b, hankelInt n s (x + c * I)))) := by
    have h1 := intervalIntegral_tendsto_integral_Iic b hlo
      (tendsto_neg_atTop_atBot.comp (tendsto_hankelX ha))
    have h2 := intervalIntegral_tendsto_integral_Iic b hup
      (tendsto_neg_atTop_atBot.comp (tendsto_hankelX hc))
    simp only [sub_eq_add_neg (_ : ℂ) ((a : ℂ) * I)]
    exact (h1.add_const _).sub h2
  -- the primitive form
  set θ₁ : ℝ → ℝ := fun L ↦ arg (-(hankelX c L : ℂ) + c * I)
  set θ₂ : ℝ → ℝ := fun L ↦ arg (-(hankelX a L : ℂ) + -(a * I))
  have hev : ∀ᶠ L in atTop, 2 * max a c ≤ Real.exp L :=
    Real.tendsto_exp_atTop.eventually_ge_atTop _
  have hFeq : ∀ᶠ L in atTop, F L = hankelV n s L -
      (∫ y in (θ₁ L)..π, hankelG n s (L + y * I) * I) -
      (∫ y in (-π)..(θ₂ L), hankelG n s (L + y * I) * I) := by
    filter_upwards [hev] with L hL
    have hLa : 2 * a ≤ Real.exp L := le_trans (by linarith [le_max_left a c]) hL
    have hLc : 2 * c ≤ Real.exp L := le_trans (by linarith [le_max_right a c]) hL
    obtain ⟨-, hlog1, -⟩ := log_hankel_pt hc hLc (Or.inl rfl)
    obtain ⟨-, hlog2, -⟩ := log_hankel_pt ha hLa (Or.inr rfl)
    simp only [F]
    rw [ray_eq_prim hΦ hwl, ray_eq_prim hΦ hwu, seg_eq_prim hΦ hb, arc_eq_prim hΦ,
      arc_eq_prim hΦ, hankelV_eq_prim hΦ]
    push_cast
    rw [hlog1, hlog2]
    have e : (b : ℂ) + -(a * I) = b + -(a : ℂ) * I := by ring
    rw [e]
    simp only [θ₁, θ₂]
    ring_nf
  have hB : Tendsto (fun L : ℝ ↦ 2 * π * (Real.exp ((1 - s.re) * L) *
      Real.exp (-(n / 2 * Real.exp L)) * Real.exp (π * |s.im|))) atTop (𝓝 0) := by
    have := ((tendsto_exp_mul_exp_neg (n := n / 2) (by linarith) (1 - s.re)).mul_const
      (Real.exp (π * |s.im|))).const_mul (2 * π)
    simpa using this
  have hE1 : Tendsto (fun L : ℝ ↦ ∫ y in (θ₁ L)..π, hankelG n s (L + y * I) * I) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB
    filter_upwards [hev] with L hL
    have hLc : 2 * c ≤ Real.exp L := le_trans (by linarith [le_max_right a c]) hL
    obtain ⟨-, -, hcos⟩ := log_hankel_pt hc hLc (Or.inl rfl)
    have h0 : 0 ≤ θ₁ L := Complex.arg_nonneg_iff.2 (by simp [hc.le])
    have hπ : θ₁ L ≤ π := Complex.arg_le_pi _
    refine norm_arc_le hn s L _ _ (by linarith [Real.pi_pos]) hπ (by linarith [Real.pi_pos]) le_rfl
      fun y hy ↦ ?_
    rw [uIoc_of_le hπ] at hy
    exact (Real.cos_le_cos_of_nonneg_of_le_pi h0 hy.2 hy.1.le).trans hcos
  have hE2 : Tendsto (fun L : ℝ ↦ ∫ y in (-π)..(θ₂ L), hankelG n s (L + y * I) * I) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB
    filter_upwards [hev] with L hL
    have hLa : 2 * a ≤ Real.exp L := le_trans (by linarith [le_max_left a c]) hL
    obtain ⟨-, -, hcos⟩ := log_hankel_pt ha hLa (Or.inr rfl)
    have h0 : θ₂ L ≤ 0 := (Complex.arg_neg_iff.2 (by simp [ha])).le
    have hπ : -π < θ₂ L := Complex.neg_pi_lt_arg _
    refine norm_arc_le hn s L _ _ le_rfl (by linarith [Real.pi_pos]) hπ.le (by linarith)
      fun y hy ↦ ?_
    rw [uIoc_of_le hπ.le] at hy
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := -θ₂ L) (y := -y) (by linarith)
      (by linarith [hy.1]) (by linarith [hy.2])
    rw [Real.cos_neg, Real.cos_neg] at this
    exact this.trans hcos
  have hlim := ((tendsto_hankelV hn s).sub hE1).sub hE2
  rw [sub_zero, sub_zero] at hlim
  exact tendsto_nhds_unique hF (hlim.congr' (hFeq.mono fun L h ↦ h.symm))

/-! ### The series form -/

lemma hasSum_cexp_div (z : ℂ) : HasSum (fun m : ℕ ↦ z ^ m / m.factorial) (cexp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

lemma hankelInt_nat_add (n : ℝ) (s : ℂ) (m : ℕ) {τ : ℂ} (hτ : τ ≠ 0) :
    hankelInt n (m + s) τ = (τ ^ m)⁻¹ * hankelInt n s τ := by
  rw [hankelInt, hankelInt, neg_add, cpow_add _ _ hτ, cpow_neg, cpow_natCast]; ring

lemma hasSum_exp_mul_hankelInt (n : ℝ) (A s : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    HasSum (fun m : ℕ ↦ A ^ m / m.factorial * hankelInt n (m + s) τ)
      (cexp (A / τ) * hankelInt n s τ) := by
  refine ((hasSum_cexp_div (A / τ)).mul_right (hankelInt n s τ)).congr_fun fun m ↦ ?_
  rw [hankelInt_nat_add n s m hτ, div_pow]; ring

lemma norm_term_le (n : ℝ) (A s : ℂ) (m : ℕ) {m₀ : ℝ} (hm₀ : 0 < m₀) {τ : ℂ}
    (hτ : m₀ ≤ ‖τ‖) :
    ‖A ^ m / m.factorial * hankelInt n (m + s) τ‖ ≤
      (‖A‖ / m₀) ^ m / m.factorial * ‖hankelInt n s τ‖ := by
  have hτ0 : τ ≠ 0 := norm_pos_iff.1 (hm₀.trans_le hτ)
  rw [hankelInt_nat_add n s m hτ0, norm_mul, norm_mul, norm_div, norm_inv, norm_pow, norm_pow,
    Complex.norm_natCast, div_pow]
  have h1 : (‖τ‖ ^ m)⁻¹ ≤ (m₀ ^ m)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hm₀.le hτ m)
  calc ‖A‖ ^ m / m.factorial * ((‖τ‖ ^ m)⁻¹ * ‖hankelInt n s τ‖)
      ≤ ‖A‖ ^ m / m.factorial * ((m₀ ^ m)⁻¹ * ‖hankelInt n s τ‖) := by gcongr
    _ = _ := by field_simp

/-- Termwise integration of `e^{A/τ} = Σ_m A^mτ^{−m}/m!` along a piece of contour. -/
lemma hasSum_integral_exp_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℝ}
    (A s : ℂ) {γ : X → ℂ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hγ : ∀ x, m₀ ≤ ‖γ x‖)
    (hi : ∀ m : ℕ, Integrable (fun x ↦ hankelInt n (m + s) (γ x)) μ)
    (hi0 : Integrable (fun x ↦ hankelInt n s (γ x)) μ) :
    HasSum (fun m : ℕ ↦ ∫ x, A ^ m / m.factorial * hankelInt n (m + s) (γ x) ∂μ)
      (∫ x, cexp (A / γ x) * hankelInt n s (γ x) ∂μ) := by
  have hγ0 : ∀ x, γ x ≠ 0 := fun x ↦ norm_pos_iff.1 (hm₀.trans_le (hγ x))
  have hs := hasSum_integral_of_summable_integral_norm (μ := μ)
    (F := fun (m : ℕ) x ↦ A ^ m / m.factorial * hankelInt n (m + s) (γ x))
    (fun m ↦ (hi m).const_mul _) ?_
  · have e : ∫ x, (∑' m : ℕ, A ^ m / m.factorial * hankelInt n (m + s) (γ x)) ∂μ =
        ∫ x, cexp (A / γ x) * hankelInt n s (γ x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦
        (hasSum_exp_mul_hankelInt n A s (hγ0 x)).tsum_eq)
    rw [e] at hs; exact hs
  · refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hi0.norm.const_mul ((‖A‖ / m₀) ^ m / m.factorial))
        (Eventually.of_forall fun x ↦ norm_term_le n A s m hm₀ (hγ x))) ?_
    simp_rw [integral_const_mul]
    exact (Real.summable_pow_div_factorial _).mul_right _

/-- **Hankel's formula, series form**: over the contour of `hankel_gamma`,
`∫_H e^{A/τ}e^{nτ}τ^{−s}dτ = 2πi·Σ_m A^m n^{m+s−1}/(m!Γ(m + s))`. -/
theorem hankel_exp_series {n a b c : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A s : ℂ) :
    HasSum (fun m : ℕ ↦ A ^ m / m.factorial *
        (2 * π * I * (n : ℂ) ^ (m + s - 1) / Complex.Gamma (m + s)))
      ((∫ x in Iic b, cexp (A / (x - a * I)) * hankelInt n s (x - a * I)) +
        (∫ y in (-a)..c, cexp (A / (b + y * I)) * hankelInt n s (b + y * I) * I) -
        ∫ x in Iic b, cexp (A / (x + c * I)) * hankelInt n s (x + c * I)) := by
  set m₀ := min a (min b c)
  have hm₀ : 0 < m₀ := lt_min ha (lt_min hb hc)
  have hwl : (-((a : ℂ) * I)).im ≠ 0 := by simp [ha.ne']
  have hwu : ((c : ℂ) * I).im ≠ 0 := by simp [hc.ne']
  have hsub : ∀ x : ℝ, (x : ℂ) - a * I = x + -(a * I) := fun x ↦ sub_eq_add_neg _ _
  have hl := hasSum_integral_exp_mul (μ := volume.restrict (Iic b)) (n := n) A s
    (γ := fun x : ℝ ↦ (x : ℂ) - a * I) hm₀
    (fun x ↦ (min_le_left _ _).trans (by
      have := Complex.abs_im_le_norm ((x : ℂ) - a * I); simp at this; simpa [abs_of_pos ha]))
    (fun m ↦ by simp only [hsub]; exact integrableOn_hankelInt_ray hn (m + s) hwl b)
    (by simp only [hsub]; exact integrableOn_hankelInt_ray hn s hwl b)
  have hu := hasSum_integral_exp_mul (μ := volume.restrict (Iic b)) (n := n) A s
    (γ := fun x : ℝ ↦ (x : ℂ) + c * I) hm₀
    (fun x ↦ ((min_le_right _ _).trans (min_le_right _ _)).trans (by
      have := Complex.abs_im_le_norm ((x : ℂ) + c * I); simp at this; simpa [abs_of_pos hc]))
    (fun m ↦ integrableOn_hankelInt_ray hn (m + s) hwu b)
    (integrableOn_hankelInt_ray hn s hwu b)
  have hv := hasSum_integral_exp_mul (μ := volume.restrict (Ioc (-a) c)) (n := n) A s
    (γ := fun y : ℝ ↦ (b : ℂ) + y * I) hm₀
    (fun y ↦ ((min_le_right _ _).trans (min_le_left _ _)).trans (by
      have := Complex.re_le_norm ((b : ℂ) + y * I); simpa using this))
    (fun m ↦ (continuous_hankelInt_vert n (m + s) hb).integrableOn_Ioc)
    ((continuous_hankelInt_vert n s hb).integrableOn_Ioc)
  have hac : -a ≤ c := by linarith
  have hall := (hl.add (hv.mul_right I)).sub hu
  rw [intervalIntegral.integral_of_le hac, integral_mul_const]
  refine hall.congr_fun fun m ↦ ?_
  have hg := hankel_gamma hn ha hb hc (m + s)
  rw [intervalIntegral.integral_of_le hac, integral_mul_const] at hg
  simp only [integral_const_mul]
  rw [← hg]
  ring

end

end QSeries.Analytic
