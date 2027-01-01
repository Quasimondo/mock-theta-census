module

public import MockTheta.N75MT181c
import Mathlib.Tactic

/-!
# v178 Theorem 181: real estimates for the sides of the rectangle

With `L = 4(|b| + π²/3) + 1` (`n75_m_L`) and `L₂ = (|δ|/(2N) + 1)L + (|δ|/(2N) + 1)²N²/α`
(`n75_m_L2`): for `U ≥ L(1 + V)` and `R′ ≤ π²/3`,
`(−αU²/2 − bVU + R′)/(N²t) + |δ|U/(2N) ≤ L₂(1 + V) − U` (`n75_m_far`); hence on the horizontal
sides `e^{(f(U) + κ₀)/(N²t) + |δ|U/(2N)} ≤ e^{(W(V) + κ₀)/(N²t)}·e^{L₂(1+V)}·e^{−U}`
(`n75_m_hor_exp`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

/-- `L = 4(|b| + π²/3) + 1`. -/
def n75_m_L (b : ℤ) : ℝ := 4 * (|(b : ℝ)| + π ^ 2 / 3) + 1

/-- `L₂ = (|δ|/(2N) + 1)L + (|δ|/(2N) + 1)²N²/α`. -/
def n75_m_L2 (M : ℕ) (α δ b : ℤ) : ℝ :=
  (|(δ : ℝ)| / (2 * (2 * M)) + 1) * n75_m_L b +
    (|(δ : ℝ)| / (2 * (2 * M)) + 1) ^ 2 * (2 * M) ^ 2 / α

variable {M : ℕ} {α δ b : ℤ}

lemma n75_m_L_ge (b : ℤ) : 1 ≤ n75_m_L b := by
  unfold n75_m_L; have := abs_nonneg (b : ℝ); have := Real.pi_pos; nlinarith

/-- Far out: `(−αU²/2 − bVU + R′)/(N²t) + |δ|U/(2N) ≤ L₂(1 + V) − U`. -/
lemma n75_m_far (hM : 0 < M) (hα : 1 ≤ α) {t V U R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hV : 0 ≤ V) (hU : n75_m_L b * (1 + V) ≤ U) (hR : R ≤ π ^ 2 / 3) :
    (-(α * U ^ 2 / 2) - b * V * U + R) / ((2 * M : ℝ) ^ 2 * t) +
      |(δ : ℝ)| * U / (2 * (2 * M)) ≤ n75_m_L2 M α δ b * (1 + V) - U := by
  have hα' : (1 : ℝ) ≤ α := by exact_mod_cast hα
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL := n75_m_L_ge b
  have hb := abs_nonneg (b : ℝ)
  have hU1 : 1 ≤ U := by nlinarith
  have hU0 : 0 ≤ U := by linarith
  -- the numerator is at most `−αU²/4`
  have hnum : -(α * U ^ 2 / 2) - b * V * U + R ≤ -(α * U ^ 2 / 4) := by
    have h1 : -(b * V * U) ≤ |(b : ℝ)| * V * U := by
      have := neg_abs_le (b : ℝ)
      have : 0 ≤ V * U := by positivity
      nlinarith
    have h2 : (|(b : ℝ)| + π ^ 2 / 3) * (1 + V) * 4 ≤ U := by
      unfold n75_m_L at hU; nlinarith
    have h3 : |(b : ℝ)| * V * U + π ^ 2 / 3 ≤ U * U / 4 := by
      have h3a : (|(b : ℝ)| + π ^ 2 / 3) * (1 + V) * U ≤ U * U / 4 := by
        have := mul_le_mul_of_nonneg_right h2 hU0
        linarith
      have hp : 0 ≤ π ^ 2 / 3 := by positivity
      have h5 : 0 ≤ |(b : ℝ)| * U := by positivity
      have h6 : 1 ≤ U * (1 + V) := by nlinarith
      have h7 : 0 ≤ π ^ 2 / 3 * (U * (1 + V) - 1) := mul_nonneg hp (by linarith)
      have e : (|(b : ℝ)| + π ^ 2 / 3) * (1 + V) * U =
          |(b : ℝ)| * V * U + π ^ 2 / 3 + |(b : ℝ)| * U + π ^ 2 / 3 * (U * (1 + V) - 1) := by
        ring
      linarith
    have h4 : U * U / 4 ≤ α * U ^ 2 / 4 := by nlinarith
    nlinarith
  have hN : (0 : ℝ) < (2 * M : ℝ) ^ 2 := by positivity
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hdiv : (-(α * U ^ 2 / 2) - b * V * U + R) / ((2 * M : ℝ) ^ 2 * t) ≤
      -(α * U ^ 2 / 4) / (2 * M : ℝ) ^ 2 := by
    have h1 : (-(α * U ^ 2 / 2) - b * V * U + R) / ((2 * M : ℝ) ^ 2 * t) ≤
        -(α * U ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) := div_le_div_of_nonneg_right hnum hN2.le
    have h2 : -(α * U ^ 2 / 4) / ((2 * M : ℝ) ^ 2 * t) ≤ -(α * U ^ 2 / 4) / (2 * M : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hN2 hN]
      have : 0 ≤ α * U ^ 2 / 4 * (2 * M : ℝ) ^ 2 * (1 - t) := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      nlinarith
    linarith
  -- `aU − cU² ≤ a²/(4c)`
  set a : ℝ := |(δ : ℝ)| / (2 * (2 * M)) + 1 with ha
  have ha0 : 0 ≤ a := by positivity
  have hq : -(α * U ^ 2 / 4) / (2 * M : ℝ) ^ 2 + a * U ≤ a ^ 2 * (2 * M) ^ 2 / α := by
    have hα0 : (0 : ℝ) < α := by linarith
    rw [div_add' _ _ _ hN.ne', div_le_div_iff₀ hN hα0]
    nlinarith [sq_nonneg (α * U - 2 * a * (2 * M) ^ 2), hN]
  have hδ : |(δ : ℝ)| * U / (2 * (2 * M)) = a * U - U := by rw [ha]; field_simp; ring
  have hL2 : a ^ 2 * (2 * M) ^ 2 / α ≤ n75_m_L2 M α δ b * (1 + V) := by
    unfold n75_m_L2
    rw [← ha]
    have h0 : 0 ≤ a * n75_m_L b := by positivity
    have h1 : 0 ≤ a ^ 2 * (2 * M) ^ 2 / α := by
      have : (0 : ℝ) < α := by linarith
      positivity
    nlinarith
  rw [hδ]
  linarith

/-- Near: for `U ≤ L(1 + V)`, `|δ|U/(2N) ≤ L₂(1 + V) − U`. -/
lemma n75_m_near (hM : 0 < M) (hα : 1 ≤ α) {V U : ℝ} (hV : 0 ≤ V) (hU0 : 0 ≤ U)
    (hU : U ≤ n75_m_L b * (1 + V)) :
    |(δ : ℝ)| * U / (2 * (2 * M)) ≤ n75_m_L2 M α δ b * (1 + V) - U := by
  have hα' : (0 : ℝ) < α := by
    have : (1 : ℝ) ≤ α := by exact_mod_cast hα
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold n75_m_L2
  set a : ℝ := |(δ : ℝ)| / (2 * (2 * M)) + 1 with ha
  have hδ : |(δ : ℝ)| * U / (2 * (2 * M)) = a * U - U := by rw [ha]; field_simp; ring
  rw [hδ]
  have ha0 : 0 ≤ a := by positivity
  have h1 : a * U ≤ a * (n75_m_L b * (1 + V)) := mul_le_mul_of_nonneg_left hU ha0
  have h2 : 0 ≤ a ^ 2 * (2 * M) ^ 2 / α * (1 + V) := by positivity
  nlinarith

/-- The horizontal sides:
`e^{(f(U)+κ₀)/(N²t) + |δ|U/(2N)} ≤ e^{(W+κ₀)/(N²t)}·e^{L₂(1+V)}·e^{−U}`. -/
lemma n75_m_hor_exp (hM : 0 < M) (hα : 1 ≤ α) {t V U : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hV : 0 ≤ V) (hU0 : 0 ≤ U) :
    Real.exp ((n75_m_f α b V U + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * U / (2 * (2 * M))) ≤
      Real.exp ((n75_W α b V + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
        Real.exp (n75_m_L2 M α δ b * (1 + V)) * Real.exp (-U) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hfW := n75_m_le_W (α := α) (by omega) b V hU0
  have hW0 := n75_m_W_nonneg hα b V
  rcases le_total U (n75_m_L b * (1 + V)) with h | h
  · have h1 := n75_m_near (δ := δ) hM hα hV hU0 h
    have h2 : (n75_m_f α b V U + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) ≤
        (n75_W α b V + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) :=
      div_le_div_of_nonneg_right (by linarith) hN2.le
    linarith
  · have h1 := n75_m_far (δ := δ) hM hα ht ht1 hV h (n75_R_le hU0 (n75_Θ0 α))
    have e : (n75_m_f α b V U + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) =
        (-(α * U ^ 2 / 2) - b * V * U + n75_R U (n75_Θ0 α)) / ((2 * M : ℝ) ^ 2 * t) +
          n75_κ0 α / ((2 * M : ℝ) ^ 2 * t) := by unfold n75_m_f; rw [add_div]
    have h2 : n75_κ0 α / ((2 * M : ℝ) ^ 2 * t) ≤ (n75_W α b V + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)
        := div_le_div_of_nonneg_right (by linarith) hN2.le
    linarith

end MockTheta.N75
