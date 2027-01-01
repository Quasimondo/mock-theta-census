module

public import MockTheta.N77L9KBall
import Mathlib.Tactic

/-!
# Cell bounds for `Λ`, `J₁`, `J₂` on the ray `α = 9/10` (v122 Lemma P103 (b), (c), (e))

A copy of `MockTheta.N74KCell` for the ray `α = 9/10` of `MockTheta.N77L9KBall`:
`s = cos(9/10)`, `z = e^{−9i/10}`,

  `Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b)`,
  `J₁(a) = −(s/2)a² − g₁(a) + g₁(2a)`,  `J₂(a) = −(s/2)a² − g₂(a) + g₁(2a)`.

On a cell `[a₀, a₀ + h] × [b₀, b₀ + h]` with `a₀, b₀ > 0` (v122 (c), with the cross term bounded
as in the text):

  `Λ ≤ Λ(a₀, b₀) + h·max(0, −(s/2)(2a₀ − b₀ − h) + D(a₀)) + h·max(0, −(s/2)(b₀ − a₀) + D(b₀))`;

for `b₀ = 0` the term of `b` is `(s/2)·a₀·h + ∫₀^h D`. On `[a₀, a₀ + h]`, `a₀ > 0` (v122 (e)):
`J_i ≤ J_i(a₀) + h·max(0, −s·a₀ + D(a₀) + 2D(2a₀))`; on the first cell `[0, h]`:
`J₁ ≤ ∫₀^{2h} D` and `J₂ ≤ h·log 2 + ∫₀^{2h} D`.

The checks `n77_l9_k_leafL`, `n77_l9_k_leafJ` evaluate these bounds in `ℚ` from tables of enclosures
(validated by `MockTheta.N77L9KBall`), with `s` replaced by its bounds `sLo/S ≤ s ≤ sHi/S`;
`n77_l9_k_chkL`, `n77_l9_k_chkJ` run them over quadtrees resp. binary trees of cells, and
`n77_l9_k_chkL_spec`, `n77_l9_k_chkJ_spec` turn a successful run into the real
inequality on the union of the cells.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

open MockTheta.V210

/-- `Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b)` on the ray `α = 9/10`. -/
def n77_l9_k_Lam (a b : ℝ) : ℝ :=
  -(n77_l9_k_s / 2) * (a ^ 2 - a * b + b ^ 2 / 2) + n74_k_g2 n77_l9_k_z a + n74_k_g1 n77_l9_k_z b

/-- `J₁(a) = −(s/2)a² − g₁(a) + g₁(2a)`. -/
def n77_l9_k_J1 (a : ℝ) : ℝ := -(n77_l9_k_s / 2) * a ^ 2 - n74_k_g1 n77_l9_k_z a + n74_k_g1
    n77_l9_k_z (2 * a)

/-- `J₂(a) = −(s/2)a² − g₂(a) + g₁(2a)`. -/
def n77_l9_k_J2 (a : ℝ) : ℝ := -(n77_l9_k_s / 2) * a ^ 2 - n74_k_g2 n77_l9_k_z a + n74_k_g1
    n77_l9_k_z (2 * a)

/-- `I(x) = ∫₀^x D`. -/
def n77_l9_k_I (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, n74_k_D n77_l9_k_s u

lemma n77_l9_k_zre_pos : 0 < n77_l9_k_z.re := by rw [n77_l9_k_z_re]; exact n77_l9_k_s_pos

lemma n77_l9_k_g1_eqp : n74_k_g1 n77_l9_k_z = n74_k_gη 1 n77_l9_k_z := n74_k_g1_eq_gη _
lemma n77_l9_k_g2_eqp : n74_k_g2 n77_l9_k_z = n74_k_gη (-1) n77_l9_k_z := n74_k_g2_eq_gη _

/-- `g(b) − g(b₀) ≤ I(b) − I(b₀)` for `0 ≤ b₀ ≤ b`. -/
lemma n77_l9_k_g_sub_le_I {η : ℂ} (hη : ‖η‖ = 1) {b₀ b : ℝ} (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) :
    n74_k_gη η n77_l9_k_z b - n74_k_gη η n77_l9_k_z b₀ ≤ n77_l9_k_I b - n77_l9_k_I b₀ := by
  have hz := n77_l9_k_zre_pos
  have i1 := n74_k_intble_re hη hz (hb₀.trans hb)
  have i2 := n74_k_intble_re hη hz hb₀
  have j1 := n74_k_D_intble n77_l9_k_s_pos (hb₀.trans hb)
  have j2 := n74_k_D_intble n77_l9_k_s_pos hb₀
  have e1 := intervalIntegral.integral_interval_sub_left i1 i2
  have e2 := intervalIntegral.integral_interval_sub_left j1 j2
  simp only [n74_k_gη, n77_l9_k_I]
  rw [show -(∫ u in (0 : ℝ)..b, Real.log ‖1 - η * cexp (-(u * n77_l9_k_z))‖) -
    -(∫ u in (0 : ℝ)..b₀, Real.log ‖1 - η * cexp (-(u * n77_l9_k_z))‖) =
    -(∫ u in b₀..b, Real.log ‖1 - η * cexp (-(u * n77_l9_k_z))‖) by rw [← e1]; ring, e2,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hb ?_ ?_ fun u hu ↦ ?_
  · exact (i2.symm.trans i1).neg
  · exact j2.symm.trans j1
  · have := n74_k_abs_log_le_D hη hz (hb₀.trans_lt hu.1)
    rw [n77_l9_k_z_re] at this
    have := neg_le_abs (Real.log ‖1 - η * cexp (-(u * n77_l9_k_z))‖)
    linarith

lemma n77_l9_k_D_zero : n74_k_D n77_l9_k_s 0 = 0 := by simp [n74_k_D]

lemma n77_l9_k_D_nonnegp {u : ℝ} (hu : 0 ≤ u) : 0 ≤ n74_k_D n77_l9_k_s u := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, n77_l9_k_D_zero]
  · exact n74_k_D_nonneg n77_l9_k_s_pos h

/-- `I` is monotone on `[0, ∞)`. -/
lemma n77_l9_k_I_mono {b₀ b : ℝ} (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) : n77_l9_k_I b₀ ≤ n77_l9_k_I b := by
  have j1 := n74_k_D_intble n77_l9_k_s_pos (hb₀.trans hb)
  have j2 := n74_k_D_intble n77_l9_k_s_pos hb₀
  have e2 := intervalIntegral.integral_interval_sub_left j1 j2
  have : 0 ≤ ∫ u in b₀..b, n74_k_D n77_l9_k_s u :=
    intervalIntegral.integral_nonneg hb fun u hu ↦ n77_l9_k_D_nonnegp (hb₀.trans hu.1)
  simp only [n77_l9_k_I]; linarith

lemma n77_l9_k_I_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ n77_l9_k_I x := by
  have := n77_l9_k_I_mono le_rfl hx
  simpa [n77_l9_k_I] using this

/-- `−(s/2)·X ≤ nhs(X)` for `sl ≤ s ≤ sh`, `nhs(X) = −(sl/2)X` if `X ≥ 0`, else `−(sh/2)X`. -/
def n77_l9_k_nhsR (sl sh X : ℝ) : ℝ := if 0 ≤ X then -(sl / 2) * X else -(sh / 2) * X

lemma n77_l9_k_nhsR_le {sl sh s X : ℝ} (h1 : sl ≤ s) (h2 : s ≤ sh) :
    -(s / 2) * X ≤ n77_l9_k_nhsR sl sh X := by
  unfold n77_l9_k_nhsR; split_ifs with h <;> nlinarith

/-- **The cell bound for `Λ`, `b₀ > 0`.** -/
theorem n77_l9_k_leafL_real {sl sh a₀ b₀ h G2 G1 dA dB M : ℝ} (hsl : sl ≤ n77_l9_k_s)
    (hsh : n77_l9_k_s ≤ sh) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hG2 : n74_k_g2 n77_l9_k_z a₀ ≤ G2) (hG1 : n74_k_g1 n77_l9_k_z b₀ ≤ G1)
    (hdA : n74_k_D n77_l9_k_s a₀ ≤ dA) (hdB : n74_k_D n77_l9_k_s b₀ ≤ dB)
    (hM : -(sl / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) + G2 + G1 +
      h * max 0 (n77_l9_k_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA) +
      h * max 0 (n77_l9_k_nhsR sl sh (b₀ - a₀) + dB) ≤ M)
    {a b : ℝ} (ha1 : a₀ ≤ a) (ha2 : a ≤ a₀ + h) (hb1 : b₀ ≤ b) (hb2 : b ≤ b₀ + h) :
    n77_l9_k_Lam a b ≤ M := by
  have hz := n77_l9_k_zre_pos
  have L2 := n74_k_g_lip (η := -1) (by simp) hz ha₀ ha1
  have L1 := n74_k_g_lip (η := 1) (by simp) hz hb₀ hb1
  rw [← n77_l9_k_g2_eqp, n77_l9_k_z_re] at L2
  rw [← n77_l9_k_g1_eqp, n77_l9_k_z_re] at L1
  have hq0 : 0 ≤ a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2 := by nlinarith [sq_nonneg (a₀ - b₀ / 2)]
  have e1 := n77_l9_k_nhsR_le (X := 2 * a₀ - (b₀ + h)) hsl hsh
  have e2 := n77_l9_k_nhsR_le (X := b₀ - a₀) hsl hsh
  have hq : -(n77_l9_k_s / 2) * (a ^ 2 - a * b + b ^ 2 / 2) ≤
      -(n77_l9_k_s / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) +
      (a - a₀) * (-(n77_l9_k_s / 2) * (2 * a₀ - (b₀ + h))) +
      (b - b₀) * (-(n77_l9_k_s / 2) * (b₀ - a₀)) := by
    have hs := n77_l9_k_s_pos
    have k1 : (a - a₀) * (2 * a₀ - (b₀ + h)) ≤ (a - a₀) * (a + a₀ - b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k2 : (b - b₀) * (b₀ - a₀) ≤ (b - b₀) * ((b + b₀) / 2 - a₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : a ^ 2 - a * b + b ^ 2 / 2 = (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) +
        (a - a₀) * (a + a₀ - b) + (b - b₀) * ((b + b₀) / 2 - a₀) := by ring
    rw [this]
    have hs2 : 0 ≤ n77_l9_k_s / 2 := by positivity
    have k1' := mul_le_mul_of_nonneg_left k1 hs2
    have k2' := mul_le_mul_of_nonneg_left k2 hs2
    linarith
  have hq0' : -(n77_l9_k_s / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) ≤
      -(sl / 2) * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_right hsl hq0; linarith
  have m1 : (a - a₀) * (n77_l9_k_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA) ≤
      h * max 0 (n77_l9_k_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA) := by
    have := le_max_right 0 (n77_l9_k_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA)
    have := le_max_left 0 (n77_l9_k_nhsR sl sh (2 * a₀ - (b₀ + h)) + dA)
    nlinarith
  have m2 : (b - b₀) * (n77_l9_k_nhsR sl sh (b₀ - a₀) + dB) ≤
      h * max 0 (n77_l9_k_nhsR sl sh (b₀ - a₀) + dB) := by
    have := le_max_right 0 (n77_l9_k_nhsR sl sh (b₀ - a₀) + dB)
    have := le_max_left 0 (n77_l9_k_nhsR sl sh (b₀ - a₀) + dB)
    nlinarith
  have g2b : n74_k_g2 n77_l9_k_z a ≤ G2 + (a - a₀) * dA := by
    have := (abs_le.1 L2).2
    have := mul_le_mul_of_nonneg_left hdA (by linarith : 0 ≤ a - a₀); linarith
  have g1b : n74_k_g1 n77_l9_k_z b ≤ G1 + (b - b₀) * dB := by
    have := (abs_le.1 L1).2
    have := mul_le_mul_of_nonneg_left hdB (by linarith : 0 ≤ b - b₀); linarith
  have f1 : (a - a₀) * (-(n77_l9_k_s / 2) * (2 * a₀ - (b₀ + h))) ≤
      (a - a₀) * n77_l9_k_nhsR sl sh (2 * a₀ - (b₀ + h)) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have f2 : (b - b₀) * (-(n77_l9_k_s / 2) * (b₀ - a₀)) ≤ (b - b₀) * n77_l9_k_nhsR sl sh (b₀ - a₀) :=
    mul_le_mul_of_nonneg_left e2 (by linarith)
  unfold n77_l9_k_Lam
  linarith

/-- **The cell bound for `Λ`, `b₀ = 0`.** -/
theorem n77_l9_k_leafL0_real {sl sh a₀ h G2 dA IH M : ℝ} (hsl : sl ≤ n77_l9_k_s)
    (hsh : n77_l9_k_s ≤ sh) (ha₀ : 0 < a₀) (hh : 0 ≤ h)
    (hG2 : n74_k_g2 n77_l9_k_z a₀ ≤ G2) (hdA : n74_k_D n77_l9_k_s a₀ ≤ dA) (hI : n77_l9_k_I h ≤ IH)
    (hM : -(sl / 2) * a₀ ^ 2 + G2 + h * max 0 (n77_l9_k_nhsR sl sh (2 * a₀ - h) + dA) +
      sh / 2 * a₀ * h + IH ≤ M)
    {a b : ℝ} (ha1 : a₀ ≤ a) (ha2 : a ≤ a₀ + h) (hb1 : 0 ≤ b) (hb2 : b ≤ h) :
    n77_l9_k_Lam a b ≤ M := by
  have hz := n77_l9_k_zre_pos
  have hs := n77_l9_k_s_pos
  have L2 := n74_k_g_lip (η := -1) (by simp) hz ha₀ ha1
  rw [← n77_l9_k_g2_eqp, n77_l9_k_z_re] at L2
  have g1b : n74_k_g1 n77_l9_k_z b ≤ IH := by
    have := n77_l9_k_g_sub_le_I (η := 1) (by simp) le_rfl hb1
    rw [← n77_l9_k_g1_eqp] at this
    have h0 : n74_k_g1 n77_l9_k_z 0 = 0 := by simp [n74_k_g1]
    have h0' : n77_l9_k_I 0 = 0 := by simp [n77_l9_k_I]
    have := n77_l9_k_I_mono hb1 hb2
    linarith
  have e1 := n77_l9_k_nhsR_le (X := 2 * a₀ - h) hsl hsh
  have hq : -(n77_l9_k_s / 2) * (a ^ 2 - a * b + b ^ 2 / 2) ≤
      -(n77_l9_k_s / 2) * a₀ ^ 2 + (a - a₀) * (-(n77_l9_k_s / 2) * (2 * a₀ - h)) +
      n77_l9_k_s / 2 * a₀ * h := by
    have k1 : (a - a₀) * (2 * a₀ - h) ≤ (a - a₀) * (a + a₀ - b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k2 : -(a₀ * b) ≥ -(a₀ * h) := by nlinarith
    have : a ^ 2 - a * b + b ^ 2 / 2 = a₀ ^ 2 + (a - a₀) * (a + a₀ - b) - a₀ * b + b ^ 2 / 2 := by
      ring
    rw [this]
    have hs2 : 0 ≤ n77_l9_k_s / 2 := by positivity
    have k1' := mul_le_mul_of_nonneg_left k1 hs2
    have k3 : n77_l9_k_s / 2 * (a₀ * b) ≤ n77_l9_k_s / 2 * (a₀ * h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 ha₀.le) hs2
    have k4 : 0 ≤ n77_l9_k_s / 2 * (b ^ 2 / 2) := by positivity
    linarith
  have hq0' : -(n77_l9_k_s / 2) * a₀ ^ 2 ≤ -(sl / 2) * a₀ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsl (sq_nonneg a₀); linarith
  have m1 : (a - a₀) * (n77_l9_k_nhsR sl sh (2 * a₀ - h) + dA) ≤
      h * max 0 (n77_l9_k_nhsR sl sh (2 * a₀ - h) + dA) := by
    have := le_max_right 0 (n77_l9_k_nhsR sl sh (2 * a₀ - h) + dA)
    have := le_max_left 0 (n77_l9_k_nhsR sl sh (2 * a₀ - h) + dA)
    nlinarith
  have g2b : n74_k_g2 n77_l9_k_z a ≤ G2 + (a - a₀) * dA := by
    have := (abs_le.1 L2).2
    have := mul_le_mul_of_nonneg_left hdA (by linarith : 0 ≤ a - a₀); linarith
  have f1 : (a - a₀) * (-(n77_l9_k_s / 2) * (2 * a₀ - h)) ≤
      (a - a₀) * n77_l9_k_nhsR sl sh (2 * a₀ - h) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have f2 : n77_l9_k_s / 2 * a₀ * h ≤ sh / 2 * a₀ * h := by
    have := mul_le_mul_of_nonneg_right hsh (mul_nonneg ha₀.le hh); linarith
  unfold n77_l9_k_Lam
  linarith

/-- **The cell bound for `J₁`, `J₂`, `a₀ > 0`** (`η = 1` for `J₁`, `η = −1` for `J₂`). -/
theorem n77_l9_k_leafJ_real {η : ℂ} (hη : ‖η‖ = 1) {sl a₀ h Glo G1 dA d2A M : ℝ}
    (hsl : sl ≤ n77_l9_k_s) (ha₀ : 0 < a₀)
    (hGlo : Glo ≤ n74_k_gη η n77_l9_k_z a₀) (hG1 : n74_k_g1 n77_l9_k_z (2 * a₀) ≤ G1)
    (hdA : n74_k_D n77_l9_k_s a₀ ≤ dA) (hd2A : n74_k_D n77_l9_k_s (2 * a₀) ≤ d2A)
    (hM : -(sl / 2) * a₀ ^ 2 - Glo + G1 + h * max 0 (-(sl * a₀) + dA + 2 * d2A) ≤ M)
    {a : ℝ} (ha1 : a₀ ≤ a) (ha2 : a ≤ a₀ + h) :
    -(n77_l9_k_s / 2) * a ^ 2 - n74_k_gη η n77_l9_k_z a + n74_k_g1 n77_l9_k_z (2 * a) ≤ M := by
  have hz := n77_l9_k_zre_pos
  have hs := n77_l9_k_s_pos
  have L := n74_k_g_lip hη hz ha₀ ha1
  have L1 := n74_k_g_lip (η := 1) (by simp) hz (by linarith : 0 < 2 * a₀)
    (by linarith : 2 * a₀ ≤ 2 * a)
  rw [← n77_l9_k_g1_eqp, n77_l9_k_z_re] at L1
  rw [n77_l9_k_z_re] at L
  have gl : -n74_k_gη η n77_l9_k_z a ≤ -Glo + (a - a₀) * dA := by
    have := (abs_le.1 L).1
    have := mul_le_mul_of_nonneg_left hdA (by linarith : 0 ≤ a - a₀); linarith
  have g1b : n74_k_g1 n77_l9_k_z (2 * a) ≤ G1 + 2 * (a - a₀) * d2A := by
    have := (abs_le.1 L1).2
    have := mul_le_mul_of_nonneg_left hd2A (by linarith : 0 ≤ 2 * a - 2 * a₀); linarith
  have hq : -(n77_l9_k_s / 2) * a ^ 2 ≤ -(sl / 2) * a₀ ^ 2 + (a - a₀) * (-(sl * a₀)) := by
    have h1 : a₀ ^ 2 + 2 * a₀ * (a - a₀) ≤ a ^ 2 := by nlinarith [sq_nonneg (a - a₀)]
    have h2 : 0 ≤ a₀ ^ 2 + 2 * a₀ * (a - a₀) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ n77_l9_k_s / 2)
    have h4 := mul_le_mul_of_nonneg_right hsl h2
    linarith
  have m1 : (a - a₀) * (-(sl * a₀) + dA + 2 * d2A) ≤ h * max 0 (-(sl * a₀) + dA + 2 * d2A) := by
    have := le_max_right 0 (-(sl * a₀) + dA + 2 * d2A)
    have := le_max_left 0 (-(sl * a₀) + dA + 2 * d2A)
    nlinarith
  linarith

/-- **The first cell of `J₁`**: `J₁(a) ≤ I(2h)` on `[0, h]`. -/
theorem n77_l9_k_J1_first {h a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ h) : n77_l9_k_J1 a ≤ n77_l9_k_I (2 *
    h) := by
  have := n77_l9_k_g_sub_le_I (η := 1) (by simp) ha0 (by linarith : a ≤ 2 * a)
  rw [← n77_l9_k_g1_eqp] at this
  have h1 := n77_l9_k_I_nonneg ha0
  have h2 := n77_l9_k_I_mono (by linarith : 0 ≤ 2 * a) (by linarith : 2 * a ≤ 2 * h)
  have h3 : 0 ≤ n77_l9_k_s / 2 * a ^ 2 := by have := n77_l9_k_s_pos; positivity
  unfold n77_l9_k_J1; linarith

/-- **The first cell of `J₂`**: `J₂(a) ≤ h·log 2 + I(2h)` on `[0, h]`. -/
theorem n77_l9_k_J2_first {h a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ h) :
    n77_l9_k_J2 a ≤ h * Real.log 2 + n77_l9_k_I (2 * h) := by
  have h1 := n74_k_neg_g_le (η := -1) (by simp) n77_l9_k_zre_pos ha0
  rw [← n77_l9_k_g2_eqp] at h1
  have h2 := n74_k_g_le_intD (η := 1) (by simp) n77_l9_k_zre_pos (by linarith : 0 ≤ 2 * a)
  rw [← n77_l9_k_g1_eqp, n77_l9_k_z_re] at h2
  have h3 := n77_l9_k_I_mono (by linarith : 0 ≤ 2 * a) (by linarith : 2 * a ≤ 2 * h)
  have h4 : 0 ≤ n77_l9_k_s / 2 * a ^ 2 := by have := n77_l9_k_s_pos; positivity
  have h5 : a * Real.log 2 ≤ h * Real.log 2 :=
    mul_le_mul_of_nonneg_right ha (Real.log_nonneg (by norm_num))
  unfold n77_l9_k_J2; simp only [n77_l9_k_I] at h3 ⊢; linarith

end MockTheta.N77
