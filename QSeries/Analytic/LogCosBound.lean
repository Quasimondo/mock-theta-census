module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Bounds for `−log|1 − e^{−s−iΘ}|`

With `c = cos Θ`, `|1 − e^{−s−iΘ}|² = m_c(s) = 1 − 2c·e^{−s} + e^{−2s}` (`logCosM`), and
`g_c(s) = −½ log m_c(s)` (`logCosG`) is the derivative of `U ↦ π²/6 − Re Li₂(e^{−U−iΘ})`.
For `c < 1`: `m_c > 0`, `g_c′(s) = X(X − c)/m_c(s)` with `X = e^{−s}`, and `g_c′ ≤ ½` for
`s ≥ 0` (this is `X² ≤ 1`), so `g_c(s) ≤ g_c(0) + s/2`; for `|c| < 1`, `g_c ≤ −½ log(1 − c²)`.
Integrated: a function with derivative `g_c` on `(0, ∞)` satisfies
`f(U) ≤ f(0) + g_c(0)U + U²/4` (`le_of_hasDerivAt_logCosG`), and a function with derivative at
most `K` on `(u₀, ∞)` satisfies `f(U) ≤ f(u₀) + K(U − u₀)` (`le_add_mul_of_hasDerivAt_le`).
-/

@[expose] public section

open Set

noncomputable section

namespace QSeries.Analytic

/-- `m_c(s) = 1 − 2c·e^{−s} + e^{−2s}`. -/
def logCosM (c s : ℝ) : ℝ := 1 - 2 * c * Real.exp (-s) + Real.exp (-s) ^ 2

/-- `g_c(s) = −½ log m_c(s)`. -/
def logCosG (c s : ℝ) : ℝ := -Real.log (logCosM c s) / 2

lemma logCosM_pos {c : ℝ} (hc : c < 1) (s : ℝ) : 0 < logCosM c s := by
  unfold logCosM
  have hX := Real.exp_pos (-s)
  nlinarith [sq_nonneg (1 - Real.exp (-s)), mul_pos hX (sub_pos.2 hc)]

lemma hasDerivAt_logCosM (c s : ℝ) :
    HasDerivAt (logCosM c) (2 * c * Real.exp (-s) - 2 * Real.exp (-s) ^ 2) s := by
  have hX : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have h := ((hX.const_mul (2 * c)).const_sub 1).add (hX.pow 2)
  unfold logCosM
  convert h using 1
  push_cast; ring

lemma hasDerivAt_logCosG {c : ℝ} (hc : c < 1) (s : ℝ) :
    HasDerivAt (logCosG c) (Real.exp (-s) * (Real.exp (-s) - c) / logCosM c s) s := by
  have hm := logCosM_pos hc s
  have h := ((hasDerivAt_logCosM c s).log hm.ne').neg.div_const 2
  unfold logCosG
  convert h using 1
  field_simp; ring

lemma continuous_logCosG {c : ℝ} (hc : c < 1) : Continuous (logCosG c) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_logCosG hc s).continuousAt

/-- `g_c(s) ≤ g_c(0) + s/2` for `s ≥ 0` (the derivative is at most `½` there). -/
lemma logCosG_le_add {c : ℝ} (hc : c < 1) {s : ℝ} (hs : 0 ≤ s) :
    logCosG c s ≤ logCosG c 0 + s / 2 := by
  have hmono : MonotoneOn (fun s ↦ logCosG c 0 + s / 2 - logCosG c s) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s ↦ 1 / 2 - Real.exp (-s) * (Real.exp (-s) - c) / logCosM c s)
      ((continuous_const.add (continuous_id.div_const 2)).sub
        (continuous_logCosG hc)).continuousOn (fun x _ ↦ ?_) fun x hx ↦ ?_
    · have h := (((hasDerivAt_id x).div_const 2).const_add (logCosG c 0)).sub
        (hasDerivAt_logCosG hc x)
      exact h.hasDerivWithinAt.congr_deriv (by simp)
    · rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      have hm := logCosM_pos hc x
      have hX := Real.exp_pos (-x)
      have hX1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      rw [sub_nonneg, div_le_iff₀ hm]
      unfold logCosM
      nlinarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
  simp only at this
  linarith

/-- `g_c(s) ≤ −½ log(1 − c²)` for `|c| < 1`. -/
lemma logCosG_le_sup {c : ℝ} (hc1 : -1 < c) (hc : c < 1) (s : ℝ) :
    logCosG c s ≤ -Real.log (1 - c ^ 2) / 2 := by
  unfold logCosG
  have h0 : 0 < 1 - c ^ 2 := by nlinarith
  have hle : 1 - c ^ 2 ≤ logCosM c s := by
    unfold logCosM; nlinarith [sq_nonneg (Real.exp (-s) - c)]
  have := Real.log_le_log h0 hle
  linarith

/-- A function with derivative at most `K` on `(u₀, ∞)` grows at most like `K(U − u₀)`. -/
lemma le_add_mul_of_hasDerivAt_le {f f' : ℝ → ℝ} {u₀ K : ℝ} (hf : ContinuousOn f (Ici u₀))
    (hd : ∀ U, u₀ < U → HasDerivAt f (f' U) U) (hK : ∀ U, u₀ < U → f' U ≤ K) {U : ℝ}
    (hU : u₀ ≤ U) : f U ≤ f u₀ + K * (U - u₀) := by
  have hmono : MonotoneOn (fun U ↦ K * U - f U) (Ici u₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici u₀)
      ((continuousOn_const.mul continuousOn_id).sub hf) (f' := fun x ↦ K - f' x)
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Ici] at hx
      exact (((hasDerivAt_id x).const_mul K).sub (hd x hx)).hasDerivWithinAt.congr_deriv
        (by simp)
    · rw [interior_Ici] at hx
      have := hK x hx
      linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hU) hU
  simp only at this
  linarith

/-- A function with derivative `g_c` on `(0, ∞)`, continuous on `[0, ∞)`:
`f(U) ≤ f(0) + g_c(0)U + U²/4` for `U ≥ 0`. -/
lemma le_of_hasDerivAt_logCosG {c : ℝ} (hc : c < 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ U, 0 < U → HasDerivAt f (logCosG c U) U) {U : ℝ} (hU : 0 ≤ U) :
    f U ≤ f 0 + logCosG c 0 * U + U ^ 2 / 4 := by
  have hmono : MonotoneOn (fun U ↦ logCosG c 0 * U + U ^ 2 / 4 - f U) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (((continuousOn_const.mul continuousOn_id).add
        ((continuousOn_id.pow 2).div_const 4)).sub hf)
      (f' := fun x ↦ logCosG c 0 + x / 2 - logCosG c x) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [interior_Ici] at hx
      have h := (((hasDerivAt_id x).const_mul (logCosG c 0)).add
        ((hasDerivAt_pow 2 x).div_const 4)).sub (hd x hx)
      exact h.hasDerivWithinAt.congr_deriv (by simp; ring)
    · rw [interior_Ici] at hx
      have := logCosG_le_add hc (le_of_lt (show (0 : ℝ) < x from hx))
      linarith
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hU) hU
  simp only at this
  linarith

end QSeries.Analytic
