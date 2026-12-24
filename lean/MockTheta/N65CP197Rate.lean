module

public import MockTheta.N60CP197
public import QSeries.Analytic.AltSumRate
import Mathlib.Tactic

/-!
# v191 Lemma P197 with the rate: `V_e(ζe^{−t}) = V_e°(ζ) + O(t^{1/2})`

For `N` odd, `ζ` a primitive `N`-th root of unity and `e = 2k − 1` odd, with the notation of
`MockTheta.N60CP197` (`c_n = RK.rk_cz q k n`, `V_e° = RK.rk_Vo ζ N k`):
`‖1 + 2·Σ_{n≥1} c_n(ζe^{−t}) − V_e°(ζ)‖ ≤ C·t^{1/2}` for `0 < t ≤ 1`.

Proof: the residue classes `n = r + 1 + Nj` and the functions `W_r` of `N60CP197`; for each
class the two Euler transformations give (`QSeries.Analytic.norm_alt_tsum_sample_sub_le`)
`‖Σ_j (−1)^j W(x₀ + Nj) − W(x₀)/2‖ ≤ N·sup|W′|/4 + N²·Σ_j sup_{[x₀+Nj,∞)}|W″|/4`, with
`|W′| = O(t)` on bounded intervals, `|W″(y)| ≤ B·t·e^{−ty²/4}` and
`Σ_j t·e^{−tj²/4} = O(t^{1/2})` (`QSeries.Analytic.tsum_exp_neg_mul_sq_le`); and
`W(x₀) = W(0) + O(t)`, `W(0) = 1/(1 + w)`.
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

namespace MockTheta.N65

open MockTheta.RK MockTheta.N60 QSeries.Analytic

/-! ### Bounds for `W′` and `W″` -/

lemma n65c_W2_le_EK {t : ℝ} {w : ℂ} {b δ x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw : ‖w‖ = 1)
    (hδ : 0 < δ) (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) (hx : 0 ≤ x) :
    ‖n60c_vW2 t w b x‖ ≤ n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * (2 * x + b) ^ 2) := by
  set s := 2 * x + b with hs
  have hE0 : 0 < n60c_vE t b x := Real.exp_pos _
  have hH := n60c_vnorm_H (t := t) hδ hgap x
  have hH1 := n60c_vnorm_H1 ht.le hw hδ hgap hx
  have hH2 := n60c_vnorm_H2 ht.le hw hδ hgap hx
  have hE1 : |n60c_vE1 t b x| = t * |s| * n60c_vE t b x := by
    rw [n60c_vE1, abs_mul, abs_neg, abs_mul, abs_of_pos ht, abs_of_pos hE0]
  have hE2 : |n60c_vE2 t b x| ≤ (t ^ 2 * s ^ 2 + 2 * t) * n60c_vE t b x := by
    rw [n60c_vE2, abs_mul, abs_of_pos hE0]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hW : ‖n60c_vW2 t w b x‖ ≤ |n60c_vE2 t b x| * (1 / δ) +
      2 * (|n60c_vE1 t b x| * (t / δ ^ 2)) +
      n60c_vE t b x * (t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    · rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]; gcongr
  have hK : |n60c_vE2 t b x| * (1 / δ) + 2 * (|n60c_vE1 t b x| * (t / δ ^ 2)) +
      n60c_vE t b x * (t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3) ≤
      n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * s ^ 2) := by
    rw [hE1]
    have h1 : 0 < 1 / δ := by positivity
    have h2 : 0 < 1 / δ ^ 2 := by positivity
    have h3 : 0 < 1 / δ ^ 3 := by positivity
    have hts : 2 * t ^ 2 * |s| ≤ t + t ^ 2 * s ^ 2 := by
      have h1 := mul_nonneg ht.le (sq_nonneg (t * |s| - 1))
      have h2 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ t ^ 2 * s ^ 2)
      have h3 := sq_abs s
      have e : t * (t * |s| - 1) ^ 2 = t ^ 3 * |s| ^ 2 - 2 * t ^ 2 * |s| + t := by ring
      rw [e, h3] at h1
      nlinarith
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have e : n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * s ^ 2) = n60c_vE t b x *
        ((t + t ^ 2 * s ^ 2) * (2 * (1 / δ)) + (t + t ^ 2 * s ^ 2) * (2 * (1 / δ ^ 2)) +
          (t + t ^ 2 * s ^ 2) * (2 * (1 / δ ^ 3))) := by
      unfold n60c_vK; ring
    rw [e]
    have hb : |n60c_vE2 t b x| * (1 / δ) ≤ n60c_vE t b x * ((t ^ 2 * s ^ 2 + 2 * t) * (1 / δ)) := by
      calc _ ≤ (t ^ 2 * s ^ 2 + 2 * t) * n60c_vE t b x * (1 / δ) := by gcongr
        _ = _ := by ring
    have e2 : 2 * (t * |s| * n60c_vE t b x * (t / δ ^ 2)) + n60c_vE t b x *
        (t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3) = n60c_vE t b x * ((2 * t ^ 2 * |s|) * (1 / δ ^ 2) +
          t ^ 2 * (1 / δ ^ 2) + 2 * t ^ 2 * (1 / δ ^ 3)) := by ring
    rw [add_assoc, e2]
    rw [← mul_add]
    have hss : 0 ≤ t ^ 2 * s ^ 2 := by positivity
    refine (add_le_add hb le_rfl).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    nlinarith [mul_le_mul_of_nonneg_right hts h2.le, mul_le_mul_of_nonneg_right ht2 h2.le,
      mul_le_mul_of_nonneg_right ht2 h3.le, mul_nonneg hss h1.le, mul_nonneg hss h2.le,
      mul_nonneg hss h3.le, mul_nonneg ht.le h3.le]
  exact hW.trans hK

/-- `(t + t²s²)·e^{−ts²/4} ≤ 9t·e^{−ts²/8}`. -/
lemma n65c_core {t s : ℝ} (ht : 0 ≤ t) :
    (t + t ^ 2 * s ^ 2) * Real.exp (-(t * s ^ 2 / 4)) ≤ 9 * t * Real.exp (-(t * s ^ 2 / 8)) := by
  set u := t * s ^ 2 / 8 with hu
  have hu0 : 0 ≤ u := by positivity
  have e1 : t + t ^ 2 * s ^ 2 = t * (1 + 8 * u) := by rw [hu]; ring
  have e2 : -(t * s ^ 2 / 4) = -u + -u := by rw [hu]; ring
  rw [e1, e2, Real.exp_add]
  have h1 : 1 + 8 * u ≤ 9 * Real.exp u := by nlinarith [Real.add_one_le_exp u]
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-u)
  calc t * (1 + 8 * u) * (Real.exp (-u) * Real.exp (-u))
      ≤ t * (9 * Real.exp u) * (Real.exp (-u) * Real.exp (-u)) := by gcongr
    _ = 9 * t * Real.exp (-u) * (Real.exp (-u) * Real.exp u) := by ring
    _ = _ := by rw [h2, mul_one]

/-- The constant `B(b, δ) = 9·e^{3b²/8}·K(δ)` of `|W″(y)| ≤ B·t·e^{−ty²/4}`. -/
noncomputable def n65c_B (b δ : ℝ) : ℝ := 9 * Real.exp (b ^ 2 / 4 + b ^ 2 / 8) * n60c_vK δ

/-- `|W″(x)| ≤ B·t·e^{−tx²/4}` for `0 < t ≤ 1`, `x ≥ 0`. -/
lemma n65c_W2_le {t : ℝ} {w : ℂ} {b δ x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw : ‖w‖ = 1)
    (hδ : 0 < δ) (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) (hx : 0 ≤ x) :
    ‖n60c_vW2 t w b x‖ ≤ n65c_B b δ * t * Real.exp (-(t / 4 * x ^ 2)) := by
  set s := 2 * x + b with hs
  have hK0 : 0 ≤ n60c_vK δ := by unfold n60c_vK; positivity
  have hEb : n60c_vE t b x ≤ Real.exp (b ^ 2 / 4) * Real.exp (-(t * s ^ 2 / 4)) := by
    rw [n60c_vE, ← Real.exp_add]
    gcongr
    have e : -(t * (x ^ 2 + b * x)) = -(t * s ^ 2 / 4) + t * b ^ 2 / 4 := by rw [hs]; ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right ht1 (sq_nonneg b)]
  have hs2 : Real.exp (-(t * s ^ 2 / 8)) ≤ Real.exp (b ^ 2 / 8) * Real.exp (-(t / 4 * x ^ 2)) := by
    rw [← Real.exp_add]
    gcongr
    have h1 : 2 * x ^ 2 - b ^ 2 ≤ s ^ 2 := by rw [hs]; nlinarith [sq_nonneg (x + b)]
    nlinarith [mul_le_mul_of_nonneg_left h1 ht.le, mul_le_mul_of_nonneg_right ht1 (sq_nonneg b)]
  have hts0 : 0 ≤ t + t ^ 2 * s ^ 2 := by positivity
  calc _ ≤ n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * s ^ 2) := n65c_W2_le_EK ht ht1 hw hδ hgap hx
    _ ≤ Real.exp (b ^ 2 / 4) * Real.exp (-(t * s ^ 2 / 4)) * n60c_vK δ * (t + t ^ 2 * s ^ 2) := by
      gcongr
    _ = Real.exp (b ^ 2 / 4) * n60c_vK δ *
        ((t + t ^ 2 * s ^ 2) * Real.exp (-(t * s ^ 2 / 4))) := by ring
    _ ≤ Real.exp (b ^ 2 / 4) * n60c_vK δ * (9 * t * Real.exp (-(t * s ^ 2 / 8))) := by
      exact mul_le_mul_of_nonneg_left (n65c_core ht.le) (by positivity)
    _ ≤ Real.exp (b ^ 2 / 4) * n60c_vK δ *
        (9 * t * (Real.exp (b ^ 2 / 8) * Real.exp (-(t / 4 * x ^ 2)))) := by gcongr
    _ = _ := by unfold n65c_B; rw [Real.exp_add]; ring

/-- The constant `c(X) = e^{|b|X}·((2X + |b|)/δ + 1/δ²)` of `|W′| ≤ c(X)·t` on `[0, X]`. -/
noncomputable def n65c_c1 (b δ X : ℝ) : ℝ :=
  Real.exp (|b| * X) * ((2 * X + |b|) / δ + 1 / δ ^ 2)

/-- `|W′(y)| ≤ c(X)·t` for `0 < t ≤ 1`, `0 ≤ y ≤ X`. -/
lemma n65c_W1_le {t : ℝ} {w : ℂ} {b δ X y : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw : ‖w‖ = 1)
    (hδ : 0 < δ) (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) (hy : 0 ≤ y) (hyX : y ≤ X) :
    ‖n60c_vW1 t w b y‖ ≤ n65c_c1 b δ X * t := by
  have hE0 : 0 < n60c_vE t b y := Real.exp_pos _
  have hH := n60c_vnorm_H (t := t) hδ hgap y
  have hH1 := n60c_vnorm_H1 ht.le hw hδ hgap hy
  have hE : n60c_vE t b y ≤ Real.exp (|b| * X) := by
    rw [n60c_vE]
    gcongr
    have h1 : -(b * y) ≤ |b| * y := by
      have := neg_abs_le b; nlinarith
    have h2 : |b| * y ≤ |b| * X := mul_le_mul_of_nonneg_left hyX (abs_nonneg b)
    nlinarith [mul_le_mul_of_nonneg_right ht1 (abs_nonneg b), mul_nonneg ht.le (sq_nonneg y),
      mul_le_mul_of_nonneg_left h1 ht.le, mul_le_mul_of_nonneg_left h2 ht.le,
      mul_le_mul_of_nonneg_right ht1 (mul_nonneg (abs_nonneg b) (hy.trans hyX))]
  have hs : |2 * y + b| ≤ 2 * X + |b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith)]; linarith
  have hX : 0 ≤ X := hy.trans hyX
  have hE1 : |n60c_vE1 t b y| ≤ t * (2 * X + |b|) * Real.exp (|b| * X) := by
    rw [n60c_vE1, abs_mul, abs_neg, abs_mul, abs_of_pos ht, abs_of_pos hE0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs ht.le) hE hE0.le
      (mul_nonneg ht.le (by linarith [abs_nonneg b]))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hE0.le]
  calc _ ≤ t * (2 * X + |b|) * Real.exp (|b| * X) * (1 / δ) +
        Real.exp (|b| * X) * (t / δ ^ 2) := by gcongr
    _ = _ := by unfold n65c_c1; ring

/-- `W(0) = 1/(1 + w)`. -/
lemma n65c_W_zero (t : ℝ) (w : ℂ) (b : ℝ) : n60c_vW t w b 0 = (1 + w)⁻¹ := by
  simp [n60c_vW, n60c_vE, n60c_vH, n60c_vD]

/-! ### The rate for one residue class -/

/-- `‖Σ_j (−1)^j W(x₀ + Nj) − 1/(2(1 + w))‖ ≤ C·t^{1/2}` for `0 < t ≤ 1`. -/
lemma n65c_alt_rate {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ -1) (b : ℝ) {N : ℕ} (hN : 0 < N)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖∑' j : ℕ, (-1) ^ j * n60c_vW t w b (x₀ + N * j) - (1 + w)⁻¹ / 2‖ ≤ C * Real.sqrt t := by
  obtain ⟨hδ, hgap⟩ := n60c_vgap hw hw1
  set δ := (1 + w.re) / 2
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set X := x₀ + N
  set c := n65c_c1 b δ X
  set B := n65c_B b δ
  have hc : 0 ≤ c := by unfold c n65c_c1; have : 0 ≤ X := by positivity
                        positivity
  have hB : 0 ≤ B := by unfold B n65c_B n60c_vK; positivity
  refine ⟨x₀ * c / 2 + N * c / 4 + N ^ 2 * B * Real.exp 1 / 2, fun t ht ht1 ↦ ?_⟩
  have hxj : ∀ j : ℕ, (j : ℝ) ≤ x₀ + N * j := fun j ↦ by
    have := Nat.cast_nonneg (α := ℝ) j; nlinarith
  have hW : ∀ y, 0 ≤ y → HasDerivAt (n60c_vW t w b) (n60c_vW1 t w b y) y := fun y _ ↦
    n60c_vhasDerivAt_W t w b y (n60c_vD_ne hδ hgap y)
  have hsum : Summable fun j : ℕ ↦ ‖n60c_vW t w b (x₀ + N * j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ n60c_vnorm_W_le ht hδ hgap j (hxj j))
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left _)
  have ha : 0 < t / 4 := by positivity
  have key := norm_alt_tsum_sample_sub_le (W := n60c_vW t w b) (W1 := n60c_vW1 t w b)
    (W2 := n60c_vW2 t w b) (x₀ := x₀) (h := N) (D := c * t)
    (M := fun j : ℕ ↦ B * t * Real.exp (-(t / 4 * j ^ 2))) (Nat.cast_nonneg N)
    (fun y hy ↦ hW y (hx₀.trans hy))
    (fun y hy ↦ n60c_vhasDerivAt_W1 t w b y (n60c_vD_ne hδ hgap y)) hsum
    (fun y hy ↦ n65c_W1_le ht ht1 hw hδ hgap (hx₀.trans hy.1) hy.2)
    ((summable_exp_neg_mul_sq ha).mul_left _) (fun j y hy ↦ by
      have hy0 : (j : ℝ) ≤ y := (hxj j).trans hy
      refine (n65c_W2_le ht ht1 hw hδ hgap ((Nat.cast_nonneg _).trans hy0)).trans ?_
      gcongr)
  have h0 : ‖n60c_vW t w b x₀ - (1 + w)⁻¹‖ ≤ c * t * x₀ := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := n60c_vW t w b)
      (f' := n60c_vW1 t w b) (C := c * t) (a := 0) (b := x₀)
      (fun z hz ↦ (hW z hz.1).hasDerivWithinAt) (fun z hz ↦
        n65c_W1_le ht ht1 hw hδ hgap hz.1 (by unfold X; linarith [hz.2])) x₀ ⟨hx₀, le_rfl⟩
    rwa [n65c_W_zero, sub_zero] at this
  have hG := tsum_exp_neg_mul_sq_le ha
  rw [tsum_mul_left] at key
  have hst : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div' t (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hst] at hG
  have htt : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
  have hts : t ≤ Real.sqrt t := by
    have : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
    have := Real.sqrt_nonneg t
    nlinarith
  have hG2 : t * ∑' j : ℕ, Real.exp (-(t / 4 * j ^ 2)) ≤ Real.exp 1 * (2 * Real.sqrt t) := by
    calc _ ≤ t * (Real.exp 1 * (1 + 1 / (2 * (Real.sqrt t / 2)))) := by gcongr
      _ = Real.exp 1 * (t + t / Real.sqrt t) := by
        rw [show 2 * (Real.sqrt t / 2) = Real.sqrt t by ring]; ring
      _ = Real.exp 1 * (t + Real.sqrt t) := by rw [Real.div_sqrt]
      _ ≤ _ := by have := Real.exp_pos 1; nlinarith
  have e : ∑' j : ℕ, (-1) ^ j * n60c_vW t w b (x₀ + N * j) - (1 + w)⁻¹ / 2 =
      (∑' j : ℕ, (-1) ^ j * n60c_vW t w b (x₀ + N * j) - n60c_vW t w b x₀ / 2) +
        (n60c_vW t w b x₀ - (1 + w)⁻¹) / 2 := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, Complex.norm_ofNat]
  have hB2 : N ^ 2 * (B * t * ∑' j : ℕ, Real.exp (-(t / 4 * j ^ 2))) / 4 ≤
      N ^ 2 * B * Real.exp 1 / 2 * Real.sqrt t := by
    have := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ (N : ℝ) ^ 2 * B)
    nlinarith
  have hx0t : c * t * x₀ ≤ x₀ * c * Real.sqrt t := by
    have := mul_le_mul_of_nonneg_left hts (mul_nonneg hx₀ hc); nlinarith
  have hNt : N * (c * t) ≤ N * c * Real.sqrt t := by
    have := mul_le_mul_of_nonneg_left hts (mul_nonneg (Nat.cast_nonneg N) hc); nlinarith
  nlinarith

/-! ### The rate for `V_e` -/

/-- **Lemma P197 (the rate)** of v191: for `N` odd, `ζ` a primitive `N`-th root of unity and
`e` odd, `‖V_e(ζe^{−t}) − V_e°(ζ)‖ ≤ C·t^{1/2}` for `0 < t ≤ 1`, where
`V_e(q) = 1 + 2·Σ_{n≥1} c_n(q)`, `c_n(q) = (−1)^n q^{n² + (e+1)n/2}/(1 + q^n)`,
`V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(ζ)`.

Scope: notation of `n60_lemmaP197` (`k = (e + 1)/2 ∈ ℤ` arbitrary, `c_n = RK.rk_cz q k n`,
`V_e° = RK.rk_Vo ζ N k`). The second-order Euler–Maclaurin formula of the text is replaced by
two Euler transformations of the alternating sum over each residue class modulo `N`. The sharper
rate `O(t)` seen numerically is not formalised.

[formalises: v191 Lemma P197 (the rate)] -/
theorem n65c_lemmaP197_rate {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1) - rk_Vo ζ N k‖ ≤
        C * Real.sqrt t := by
  have hN0 := hN.pos
  have h := fun r : ℕ ↦ n65c_alt_rate (n60c_vw_norm hN0 hζ r) (n60c_vw_ne hN hζ r) (k : ℝ) hN0
    (by positivity : (0 : ℝ) ≤ r + 1)
  choose C hC using h
  refine ⟨2 * ∑ r ∈ range N, C r, fun t ht ht1 ↦ ?_⟩
  have hv : rk_Vo ζ N k = 1 + 2 * ∑ r ∈ range N, n60c_vgam ζ k r * ((1 + n60c_vw ζ r)⁻¹ / 2) := by
    rw [rk_Vo, mul_sum]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [rk_cz, n60c_vgam, n60c_vw, div_eq_mul_inv]
    ring
  rw [n60c_vtsum_split hN hζ k ht, hv, add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib,
    norm_mul, Complex.norm_ofNat, mul_assoc, sum_mul,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
  rw [← mul_sub, norm_mul, n60c_vnorm_gam hN0 hζ, one_mul]
  exact hC r t ht ht1

/-- **Lemma P197** of v191: for `N` odd, `ζ` a primitive `N`-th root of unity and `e` odd,
`V_e(ζe^{−t}) = V_e°(ζ) + O(t^{1/2})` as `t → 0+`: the limit is `V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(ζ)`
(`n60_lemmaP197`) and `‖V_e(ζe^{−t}) − V_e°(ζ)‖ ≤ C·t^{1/2}` for `0 < t ≤ 1`.

Scope: notation of `n60_lemmaP197` (`k = (e + 1)/2 ∈ ℤ`, `c_n = RK.rk_cz q k n`,
`V_e° = RK.rk_Vo ζ N k`); Euler transformations in place of Euler–Maclaurin.

[formalises: v191 Lemma P197] -/
theorem n65c_lemmaP197 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
      (𝓝[>] 0) (𝓝 (rk_Vo ζ N k)) ∧
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1) - rk_Vo ζ N k‖ ≤
        C * Real.sqrt t :=
  ⟨n60_lemmaP197 hN hζ k, n65c_lemmaP197_rate hN hζ k⟩

end MockTheta.N65
