module

public import MockTheta.N77AL1
public import MockTheta.N75B3T233
public import MockTheta.N71ZT231
import Mathlib.Tactic

/-!
# The bound `V₁(n) = O(e^{(√V/2)√n})` (Folsom, Males, Rolen and Storzer) from Theorems 231, 233

`n77_zz_FMRS`: for the coefficients `V₁(n)` of `v₁(q) = Σ q^{m(m+1)/2}/(−q²; q²)_m`,
`|V₁(n)| ≤ K·e^{w}`, `w = √(Vn)/2`, for large `n`. By (L1) for the coefficients
(`n75_b3_L1_seq` with `n77_a_L1`), `(−1)ⁿV₁(n) = c(n) + 2p(n)`; Theorem 231 of v218
(`n71_z_T231`) gives `c(n) = C_J(n) + F₄(n) + O(n^{−1}e^{w})` and Theorem 233 of v220
(`n75_b3_T233`) gives `−2p(n) = C_J(n) + O(e^{0.4999√n})`; the cut series cancel, and
`|F₄(n)| ≤ (a₊ + a₋)e^{w}`, `0.4999√n ≤ w`.
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N75

/-- **The bound of Folsom, Males, Rolen and Storzer** in the form used by v224 Corollary 90:
`|V₁(n)| ≤ K·e^{(√V/2)√n}` for `n ≥ N`, for the coefficients `V₁` of `v₁` (and the coefficients
`p` of `P`, which enter the proof). -/
theorem n77_zz_FMRS (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |V1 n| ≤ K * Real.exp (N44.n44_wn n) := by
  have hL := n75_b3_L1_seq V1 p hp hv n77_a_L1
  obtain ⟨K1, N1, h1⟩ := n75_b3_T233 p hp n77_a_L1
  obtain ⟨K2, h2⟩ := N71.n71_z_T231
  refine ⟨|K1| + |K2| + (|N44.n44_ap| + |N44.n44_am|), max N1 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set w := N44.n44_wn n with hw
  have hE : 0 < Real.exp w := Real.exp_pos _
  -- `e^{0.4999√n} ≤ e^{w}`
  have hexp : Real.exp (0.4999 * √(n : ℝ)) ≤ Real.exp w := by
    refine Real.exp_le_exp.2 ?_
    have hs : √(n : ℝ) ≤ √(Vcl * n) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) Vcl_ge)
    have h0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    simp only [hw, N44.n44_wn]; linarith
  -- `|F₄(n)| ≤ (|a₊| + |a₋|)·e^{w}`
  have hF : |N44.n44_F4 n| ≤ (|N44.n44_ap| + |N44.n44_am|) * Real.exp w := by
    have hsq : 1 ≤ √(2 * (n : ℝ)) := Real.one_le_sqrt.2 (by linarith)
    have hq : Real.exp w / √(2 * (n : ℝ)) ≤ Real.exp w := div_le_self hE.le hsq
    have hc : |N44.n44_ap * cos (w + π / 4 - π * n / 2) +
        N44.n44_am * cos (w + π / 4 + π * n / 2)| ≤ |N44.n44_ap| + |N44.n44_am| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    simp only [N44.n44_F4, ← hw]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc Real.exp w / √(2 * (n : ℝ)) * |N44.n44_ap * cos (w + π / 4 - π * n / 2) +
          N44.n44_am * cos (w + π / 4 + π * n / 2)|
        ≤ Real.exp w * (|N44.n44_ap| + |N44.n44_am|) :=
          mul_le_mul hq hc (abs_nonneg _) hE.le
      _ = _ := mul_comm _ _
  have hA := h1 n (le_of_max_le_left hn)
  have hB := h2 n hn1
  have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnr
  have hB' : |N55.n55_c n - N71.n71_f_C n - N44.n44_F4 n| ≤ |K2| * Real.exp w := by
    refine hB.trans ?_
    calc K2 * ((n : ℝ)⁻¹ * Real.exp w) ≤ |K2| * ((n : ℝ)⁻¹ * Real.exp w) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |K2| * (1 * Real.exp w) := by gcongr
      _ = _ := by ring
  have hA' : |-2 * p n - N71.n71_f_C n| ≤ |K1| * Real.exp w :=
    hA.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)))
  have key : V1 n = (-1) ^ n * ((N55.n55_c n - N71.n71_f_C n - N44.n44_F4 n) +
      N44.n44_F4 n - (-2 * p n - N71.n71_f_C n)) := by
    have := hL n
    have h2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination ((-1 : ℝ) ^ n) * this - V1 n * h2
  rw [key, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |N55.n55_c n - N71.n71_f_C n - N44.n44_F4 n + N44.n44_F4 n - (-2 * p n - N71.n71_f_C n)|
      ≤ |N55.n55_c n - N71.n71_f_C n - N44.n44_F4 n| + |N44.n44_F4 n| +
          |-2 * p n - N71.n71_f_C n| :=
        (abs_sub _ _).trans (by
          linarith [abs_add_le (N55.n55_c n - N71.n71_f_C n - N44.n44_F4 n) (N44.n44_F4 n)])
    _ ≤ |K2| * Real.exp w + (|N44.n44_ap| + |N44.n44_am|) * Real.exp w +
          |K1| * Real.exp w := by linarith
    _ = (|K1| + |K2| + (|N44.n44_ap| + |N44.n44_am|)) * Real.exp w := by ring

end MockTheta.N77
