module

public import MockTheta.N66FThm19c
public import QSeries.Analytic.ExpSumBound
import Mathlib.Tactic

/-!
# v28 §1: the Lemma (modular growth at `0`) and Theorem 19 (c) whole

Notation of `docs/addendum-v28.md` §1: `x` in the upper half-plane, `q = e(x)`,
`Im(−1/x) = sin(arg x)/|x|`.

* `n67_c_modGrowth f` (the Definition): there is `D ≥ 0` such that for every `ε ∈ (0°, 90°)` there
  are `C`, `B` with `|f(x)| ≤ C·|x|^{−B}·e^{D·sin(arg x)/|x|}` for `ε ≤ arg x ≤ 180° − ε`,
  `|x| ≤ 1`;
* the classes of the Lemma, through their behaviour at the cusp `0`:
  `n67_c_WH` (a) (weakly holomorphic modular forms: `f(x) = (−1/x)^k·g(−1/x)` with
  `g(x′) = Σ_{n≥0} aₙ·e^{2πi(n − n₀ + κ)x′/h}` absolutely convergent on the upper half-plane),
  `n67_c_mock` (b) (`f = F − f⁻` with `F` satisfying the growth condition of a harmonic weak Maass
  form at the cusp `0` and `f⁻ = Σ_{n>0} c(n)·Γ(1 − k, 4πny/h)·e^{−2πinx/h}`, `c(n) = O(n^A)`),
  `n67_c_falseTheta` (c) (`Σ_{n≥0} χ(n)·n^ν·q^{(n+α)²/m}`, `χ` bounded), and `n67_c_Mixed`, the
  class they generate under sums and products (mixed mock modular forms);
* `n67_c_lemma` (the Lemma): all of these have modular growth at `0`; the class is closed under
  sums and products (`n67_c_mg_add`, `n67_c_mg_mul`);
* `n67_c_thm19c`, `n67_c_thm19` (tagged): none of `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*` has modular growth
  at `0`, so none lies in `n67_c_Mixed`; with (a), (b) of `N62.n62_u_thm19` the whole Theorem 19.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N67

open MockTheta.N21 MockTheta.N62 MockTheta.V189 MockTheta.N53

/-! ### Modular growth -/

/-- The region `ε ≤ arg x ≤ π − ε`, `0 < |x| ≤ 1`. -/
def n67_c_cone (ε : ℝ) : Set ℂ := {x | x ≠ 0 ∧ ε ≤ arg x ∧ arg x ≤ π - ε ∧ ‖x‖ ≤ 1}

/-- **Modular growth at `0`** (v28 §1, Definition): there is `D ≥ 0` such that for every
`ε ∈ (0, π/2)` there are `C`, `B` with `|f(x)| ≤ C·|x|^{−B}·e^{D·sin(arg x)/|x|}` for
`ε ≤ arg x ≤ π − ε`, `|x| ≤ 1`. -/
def n67_c_modGrowth (f : ℂ → ℂ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ε < π / 2 → ∃ C B : ℝ, ∀ x ∈ n67_c_cone ε,
    ‖f x‖ ≤ C * ‖x‖ ^ (-B) * Real.exp (D * Real.sin (arg x) / ‖x‖)

lemma n67_c_cone_facts {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {x : ℂ} (hx : x ∈ n67_c_cone ε) :
    0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ 0 < Real.sin ε ∧ Real.sin ε ≤ Real.sin (arg x) ∧
      x.im = ‖x‖ * Real.sin (arg x) ∧ ‖x‖ * Real.sin ε ≤ x.im ∧ x.im ≤ 1 ∧
      (-1 / x).im = Real.sin (arg x) / ‖x‖ := by
  obtain ⟨hx0, h1, h2, h3⟩ := hx
  have hn := norm_pos_iff.2 hx0
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hsa : Real.sin ε ≤ Real.sin (arg x) := by
    rcases le_total (arg x) (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub (arg x)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have him : x.im = ‖x‖ * Real.sin (arg x) := (Complex.norm_mul_sin_arg x).symm
  have hsa1 : Real.sin (arg x) ≤ 1 := Real.sin_le_one _
  refine ⟨hn, h3, hs, hsa, him, ?_, ?_, ?_⟩
  · rw [him]; exact mul_le_mul_of_nonneg_left hsa hn.le
  · rw [him]; nlinarith
  · rw [neg_div, neg_im, div_im, one_im, one_re, zero_mul, zero_div, zero_sub, one_mul,
      neg_neg, Complex.normSq_eq_norm_sq, him]
    field_simp

/-- Enlarging `B` and `D` in a bound on the cone. -/
lemma n67_c_le_bound {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {x : ℂ} (hx : x ∈ n67_c_cone ε)
    {a C₁ B₁ D₁ B D : ℝ} (hB : B₁ ≤ B) (hD : D₁ ≤ D)
    (h : a ≤ C₁ * ‖x‖ ^ (-B₁) * Real.exp (D₁ * Real.sin (arg x) / ‖x‖)) :
    a ≤ |C₁| * ‖x‖ ^ (-B) * Real.exp (D * Real.sin (arg x) / ‖x‖) := by
  obtain ⟨hn, h1, hs, hsa, -⟩ := n67_c_cone_facts hε hε2 hx
  have hS : 0 ≤ Real.sin (arg x) / ‖x‖ := div_nonneg (hs.le.trans hsa) hn.le
  have e1 : ‖x‖ ^ (-B₁) ≤ ‖x‖ ^ (-B) := Real.rpow_le_rpow_of_exponent_ge hn h1 (by linarith)
  have e2 : Real.exp (D₁ * Real.sin (arg x) / ‖x‖) ≤ Real.exp (D * Real.sin (arg x) / ‖x‖) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hD hS)
  refine h.trans ?_
  calc C₁ * ‖x‖ ^ (-B₁) * Real.exp (D₁ * Real.sin (arg x) / ‖x‖)
      ≤ |C₁| * ‖x‖ ^ (-B₁) * Real.exp (D₁ * Real.sin (arg x) / ‖x‖) := by
        gcongr; exact le_abs_self _
    _ ≤ _ := by gcongr

/-- A sum or difference of two bounded functions on the cone. -/
lemma n67_c_bound_add {ε : ℝ} (hε : 0 < ε) (hε2 : ε < π / 2) {x : ℂ} (hx : x ∈ n67_c_cone ε)
    {a b C₁ B₁ D₁ C₂ B₂ D₂ : ℝ}
    (h1 : a ≤ C₁ * ‖x‖ ^ (-B₁) * Real.exp (D₁ * Real.sin (arg x) / ‖x‖))
    (h2 : b ≤ C₂ * ‖x‖ ^ (-B₂) * Real.exp (D₂ * Real.sin (arg x) / ‖x‖)) :
    a + b ≤ (|C₁| + |C₂|) * ‖x‖ ^ (-max B₁ B₂) *
      Real.exp (max D₁ D₂ * Real.sin (arg x) / ‖x‖) := by
  have k1 := n67_c_le_bound hε hε2 hx (le_max_left B₁ B₂) (le_max_left D₁ D₂) h1
  have k2 := n67_c_le_bound hε hε2 hx (le_max_right B₁ B₂) (le_max_right D₁ D₂) h2
  linarith

lemma n67_c_mg_add {f g : ℂ → ℂ} (hf : n67_c_modGrowth f) (hg : n67_c_modGrowth g) :
    n67_c_modGrowth fun x ↦ f x + g x := by
  obtain ⟨D₁, hD₁, h₁⟩ := hf
  obtain ⟨D₂, hD₂, h₂⟩ := hg
  refine ⟨max D₁ D₂, le_max_of_le_left hD₁, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C₁, B₁, k₁⟩ := h₁ ε hε hε2
  obtain ⟨C₂, B₂, k₂⟩ := h₂ ε hε hε2
  exact ⟨_, _, fun x hx ↦ (norm_add_le _ _).trans
    (n67_c_bound_add hε hε2 hx (k₁ x hx) (k₂ x hx))⟩

lemma n67_c_mg_mul {f g : ℂ → ℂ} (hf : n67_c_modGrowth f) (hg : n67_c_modGrowth g) :
    n67_c_modGrowth fun x ↦ f x * g x := by
  obtain ⟨D₁, hD₁, h₁⟩ := hf
  obtain ⟨D₂, hD₂, h₂⟩ := hg
  refine ⟨D₁ + D₂, add_nonneg hD₁ hD₂, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C₁, B₁, k₁⟩ := h₁ ε hε hε2
  obtain ⟨C₂, B₂, k₂⟩ := h₂ ε hε hε2
  refine ⟨C₁ * C₂, B₁ + B₂, fun x hx ↦ ?_⟩
  have hn := (n67_c_cone_facts hε hε2 hx).1
  rw [norm_mul]
  refine (mul_le_mul (k₁ x hx) (k₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (k₁ x hx))).trans
    (le_of_eq ?_)
  rw [neg_add, Real.rpow_add hn, add_mul, add_div, Real.exp_add]
  ring

lemma n67_c_mg_congr {f g : ℂ → ℂ} (hf : n67_c_modGrowth f) (h : ∀ x, 0 < x.im → g x = f x) :
    n67_c_modGrowth g := by
  obtain ⟨D, hD, h₁⟩ := hf
  refine ⟨D, hD, fun ε hε hε2 ↦ ?_⟩
  obtain ⟨C, B, k⟩ := h₁ ε hε hε2
  refine ⟨C, B, fun x hx ↦ ?_⟩
  obtain ⟨hn, -, hs, -, -, hy, -⟩ := n67_c_cone_facts hε hε2 hx
  rw [h x (lt_of_lt_of_le (mul_pos hn hs) hy)]
  exact k x hx

lemma n67_c_mg_neg {f : ℂ → ℂ} (hf : n67_c_modGrowth f) : n67_c_modGrowth fun x ↦ -f x := by
  obtain ⟨D, hD, h₁⟩ := hf
  exact ⟨D, hD, fun ε hε hε2 ↦ (h₁ ε hε hε2).imp fun C ⟨B, k⟩ ↦
    ⟨B, fun x hx ↦ by rw [norm_neg]; exact k x hx⟩⟩

lemma n67_c_ypow {y r s Q : ℝ} (hr : 0 < r) (hs : 0 < s) (hy : r * s ≤ y) (hQ : 0 ≤ Q) :
    y ^ (-Q) ≤ s ^ (-Q) * r ^ (-Q) := by
  rw [← Real.mul_rpow hs.le hr.le, mul_comm s]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)

/-! ### (a) weakly holomorphic modular forms -/

/-- **(a)** Weakly holomorphic modular forms of real weight `k`, through their expansion at the
cusp `0`: `f(x) = (−1/x)^k·g(−1/x)` with `g(x′) = Σ_{n≥0} aₙ·e^{2πi(n − n₀ + κ)x′/h}` (cusp width
`h`, multiplier `e^{2πiκ}`, pole order `≤ n₀`), absolutely convergent on the upper half-plane. -/
def n67_c_WH (f : ℂ → ℂ) : Prop :=
  ∃ (k h κ : ℝ) (n₀ : ℕ) (a : ℕ → ℂ), 0 < h ∧
    (∀ y : ℝ, 0 < y → Summable fun n : ℕ ↦ ‖a n‖ * Real.exp (-(2 * π * n * y / h))) ∧
    ∀ x : ℂ, 0 < x.im → f x = (-1 / x) ^ (k : ℂ) *
      ∑' n : ℕ, a n * cexp (2 * π * I * ((n : ℂ) - n₀ + κ) * (-1 / x) / h)

lemma n67_c_re_aux (w h : ℝ) (z : ℂ) :
    (2 * π * I * (w : ℂ) * z / h).re = -(2 * π * w * z.im / h) := by
  rw [show 2 * π * I * (w : ℂ) * z / h = ((2 * π * w / h : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul, mul_re, I_re, I_im]
  ring

/-- (a) of the Lemma. -/
theorem n67_c_wh_mg {f : ℂ → ℂ} (hf : n67_c_WH f) : n67_c_modGrowth f := by
  obtain ⟨k, h, κ, n₀, a, hh, hsum, hfx⟩ := hf
  set D := 2 * π * max ((n₀ : ℝ) - κ) 0 / h
  refine ⟨D, by positivity, fun ε hε hε2 ↦ ?_⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  set S := ∑' n : ℕ, ‖a n‖ * Real.exp (-(2 * π * n * Real.sin ε / h))
  refine ⟨S, k, fun x hx ↦ ?_⟩
  obtain ⟨hn, h1, -, hsa, -, hy, -, hY⟩ := n67_c_cone_facts hε hε2 hx
  have hxi : 0 < x.im := lt_of_lt_of_le (mul_pos hn hs) hy
  set Y := (-1 / x).im
  have hYs : Real.sin ε ≤ Y := by
    rw [hY, le_div_iff₀ hn]
    nlinarith [hs.le.trans hsa]
  have hY0 : 0 ≤ Y := hs.le.trans hYs
  have hb : ∀ n : ℕ, ‖a n * cexp (2 * π * I * ((n : ℂ) - n₀ + κ) * (-1 / x) / h)‖ ≤
      ‖a n‖ * Real.exp (-(2 * π * n * Real.sin ε / h)) * Real.exp (D * Y) := by
    intro n
    rw [norm_mul, Complex.norm_exp, show ((n : ℂ) - n₀ + κ) = (((n : ℝ) - n₀ + κ : ℝ) : ℂ) by
      push_cast; ring, n67_c_re_aux, mul_assoc ‖a n‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have e1 : 2 * π * n * Real.sin ε / h ≤ 2 * π * n * Y / h := by gcongr
    have e2 : 2 * π * ((n₀ : ℝ) - κ) * Y / h ≤ D * Y := by
      simp only [D]
      rw [div_mul_eq_mul_div]
      gcongr
      exact le_max_left _ _
    have e3 : -(2 * π * ((n : ℝ) - n₀ + κ) * Y / h) =
        -(2 * π * n * Y / h) + 2 * π * ((n₀ : ℝ) - κ) * Y / h := by ring
    linarith
  have hS2 := (hsum _ hs).mul_right (Real.exp (D * Y))
  have ht := tsum_of_norm_bounded hS2.hasSum hb
  rw [tsum_mul_right] at ht
  rw [hfx x hxi, norm_mul, norm_cpow_real, norm_div, norm_neg, norm_one, one_div,
    Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]
  calc ‖x‖ ^ (-k) * ‖∑' n : ℕ, a n * cexp (2 * π * I * ((n : ℂ) - n₀ + κ) * (-1 / x) / h)‖
      ≤ ‖x‖ ^ (-k) * (S * Real.exp (D * Y)) := by gcongr
    _ = S * ‖x‖ ^ (-k) * Real.exp (D * Real.sin (arg x) / ‖x‖) := by
      rw [hY, mul_div_assoc]; ring

/-! ### (b) mock modular forms -/

/-- The growth condition of a harmonic weak Maass form `F` of weight `k` at the cusp `0`:
`|(F|ₖS)(x′)| ≤ C_δ·e^{c·Im x′}` for `Im x′ ≥ δ`, `x′ = −1/x`, i.e.
`|F(x)| ≤ C_δ·|x|^{−k}·e^{c·Im(−1/x)}`. -/
def n67_c_HMgrowth (F : ℂ → ℂ) : Prop :=
  ∃ k c : ℝ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x : ℂ, 0 < x.im → δ ≤ (-1 / x).im →
    ‖F x‖ ≤ C * ‖x‖ ^ (-k) * Real.exp (c * (-1 / x).im)

/-- The non-holomorphic part `f⁻(x) = Σ_{n>0} c(n)·Γ(1 − k, 4πny/h)·e^{−2πinx/h}` (`y = Im x`)
with `c(n) = O(n^A)`. -/
def n67_c_nonHol (fm : ℂ → ℂ) : Prop :=
  ∃ (k h A K : ℝ) (c : ℕ → ℂ), 0 < h ∧ (∀ n : ℕ, ‖c n‖ ≤ K * ((n : ℝ) + 1) ^ A) ∧
    ∀ x : ℂ, 0 < x.im → fm x = ∑' n : ℕ, c n *
      (upperGamma (1 - k) (4 * π * ((n : ℝ) + 1) * x.im / h) : ℂ) *
        cexp (-(2 * π * I * ((n : ℂ) + 1) * x / h))

/-- **(b)** Mock modular forms: `f = F − f⁻` on the upper half-plane, `F` with the growth
condition of a harmonic weak Maass form at the cusp `0`, `f⁻` its non-holomorphic part with
polynomially bounded coefficients. -/
def n67_c_mock (f : ℂ → ℂ) : Prop :=
  ∃ F fm : ℂ → ℂ, n67_c_HMgrowth F ∧ n67_c_nonHol fm ∧ ∀ x : ℂ, 0 < x.im → f x = F x - fm x

lemma n67_c_hm_mg {F : ℂ → ℂ} (hF : n67_c_HMgrowth F) : n67_c_modGrowth F := by
  obtain ⟨k, c, hc⟩ := hF
  refine ⟨max c 0, le_max_right _ _, fun ε hε hε2 ↦ ?_⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  obtain ⟨C, hC⟩ := hc _ hs
  refine ⟨|C|, k, fun x hx ↦ ?_⟩
  obtain ⟨hn, h1, -, hsa, -, hy, -, hY⟩ := n67_c_cone_facts hε hε2 hx
  have hxi : 0 < x.im := lt_of_lt_of_le (mul_pos hn hs) hy
  have hYs : Real.sin ε ≤ (-1 / x).im := by
    rw [hY, le_div_iff₀ hn]; nlinarith [hs.le.trans hsa]
  have h := hC x hxi hYs
  rw [hY, ← mul_div_assoc] at h
  exact n67_c_le_bound hε hε2 hx le_rfl (le_max_left _ _) h

lemma n67_c_nonHol_mg {fm : ℂ → ℂ} (hfm : n67_c_nonHol fm) : n67_c_modGrowth fm := by
  obtain ⟨k, h, A, K, c, hh, hc, hfx⟩ := hfm
  set p := -k
  set P := |p|
  set A' := max A 0
  set a := 4 * π / h
  have ha : 0 < a := by positivity
  obtain ⟨CΓ, hΓ⟩ := upperGamma_le (1 - k)
  obtain ⟨CS, hS⟩ := tsum_rpow_mul_exp_le (A := A' + P) (c := 2 * π / h)
    (add_nonneg (le_max_right _ _) (abs_nonneg _)) (by positivity)
  set Q := A' + P + 1
  set M := |K| * |CΓ| * (1 + a ^ p)
  refine ⟨0, le_rfl, fun ε hε hε2 ↦ ?_⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  refine ⟨M * CS * (Real.sin ε ^ (-P) * Real.sin ε ^ (-Q)), P + Q, fun x hx ↦ ?_⟩
  obtain ⟨hn, h1, -, -, -, hy, hy1, -⟩ := n67_c_cone_facts hε hε2 hx
  set y := x.im
  have hxi : 0 < y := lt_of_lt_of_le (mul_pos hn hs) hy
  obtain ⟨hsum, hle⟩ := hS y hxi
  -- termwise bound
  have hb : ∀ n : ℕ, ‖c n * (upperGamma (1 - k) (4 * π * ((n : ℝ) + 1) * y / h) : ℂ) *
      cexp (-(2 * π * I * ((n : ℂ) + 1) * x / h))‖ ≤
      M * y ^ (-P) * (((n : ℝ) + 1) ^ (A' + P) * Real.exp (-(2 * π / h * y * (n + 1)))) := by
    intro n
    set u := 4 * π * ((n : ℝ) + 1) * y / h
    have hu : 0 < u := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨hG0, hG⟩ := hΓ u hu
    have hexp : ‖cexp (-(2 * π * I * ((n : ℂ) + 1) * x / h))‖ = Real.exp (u / 2) := by
      rw [Complex.norm_exp]
      congr 1
      rw [show -(2 * π * I * ((n : ℂ) + 1) * x / h) =
        ((-(2 * π * ((n : ℝ) + 1) / h) : ℝ) : ℂ) * (I * x) by push_cast; ring,
        re_ofReal_mul, mul_re, I_re, I_im]
      simp only [u, y]; ring
    have hcn : ‖c n‖ ≤ |K| * ((n : ℝ) + 1) ^ A' := by
      refine (hc n).trans ?_
      calc K * ((n : ℝ) + 1) ^ A ≤ |K| * ((n : ℝ) + 1) ^ A := by
            gcongr; exact le_abs_self _
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)) (abs_nonneg _)
    -- `1 + u^p ≤ (1 + a^p)·(n+1)^P·y^{−P}`
    have hup : u ^ (1 - k - 1) ≤ a ^ p * (((n : ℝ) + 1) ^ P * y ^ (-P)) := by
      have e : u = a * (((n : ℝ) + 1) * y) := by simp only [u, a]; ring
      rw [show 1 - k - 1 = p by ring, e, Real.mul_rpow ha.le (by positivity),
        Real.mul_rpow (by positivity) hxi.le]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos ha p).le
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn1 (le_abs_self p))
        (Real.rpow_le_rpow_of_exponent_ge hxi hy1 (neg_abs_le p)) (by positivity) (by positivity)
    have h1P : 1 ≤ ((n : ℝ) + 1) ^ P * y ^ (-P) := by
      have := Real.one_le_rpow hn1 (abs_nonneg p)
      have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hxi hy1 (neg_nonpos.2 (abs_nonneg p))
      nlinarith
    have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
    have h1u : 1 + u ^ (1 - k - 1) ≤ (1 + a ^ p) * (((n : ℝ) + 1) ^ P * y ^ (-P)) := by
      nlinarith
    have hE : Real.exp (-u) * Real.exp (u / 2) = Real.exp (-(2 * π / h * y * (n + 1))) := by
      rw [← Real.exp_add]; congr 1; simp only [u]; field_simp; ring
    rw [norm_mul, norm_mul, hexp, Complex.norm_real, Real.norm_of_nonneg hG0]
    have hG' : upperGamma (1 - k) u ≤ |CΓ| * ((1 + a ^ p) * (((n : ℝ) + 1) ^ P * y ^ (-P))) *
        Real.exp (-u) := by
      refine hG.trans ?_
      gcongr
      · exact le_abs_self _
    calc ‖c n‖ * upperGamma (1 - k) u * Real.exp (u / 2)
        ≤ (|K| * ((n : ℝ) + 1) ^ A') * (|CΓ| * ((1 + a ^ p) * (((n : ℝ) + 1) ^ P * y ^ (-P))) *
            Real.exp (-u)) * Real.exp (u / 2) := by gcongr
      _ = M * y ^ (-P) * ((((n : ℝ) + 1) ^ A' * ((n : ℝ) + 1) ^ P) *
            (Real.exp (-u) * Real.exp (u / 2))) := by simp only [M]; ring
      _ = _ := by rw [hE, ← Real.rpow_add (by positivity)]
  have hsum2 := hsum.mul_left (M * y ^ (-P))
  have ht := tsum_of_norm_bounded hsum2.hasSum hb
  rw [tsum_mul_left] at ht
  rw [hfx x hxi, zero_mul, zero_div, Real.exp_zero, mul_one]
  have hM : 0 ≤ M := by positivity
  have hyP := n67_c_ypow hn hs hy (abs_nonneg p)
  have hyQ := n67_c_ypow hn hs hy (by positivity : (0 : ℝ) ≤ Q)
  have hCS : 0 ≤ CS := by
    have h0 := hle.trans' (tsum_nonneg fun n ↦ by positivity)
    by_contra hneg
    push_neg at hneg
    linarith [mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hxi (-Q))]
  calc _ ≤ M * y ^ (-P) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (A' + P) *
        Real.exp (-(2 * π / h * y * (n + 1))) := ht
    _ ≤ M * y ^ (-P) * (CS * y ^ (-Q)) := by gcongr
    _ = M * CS * (y ^ (-P) * y ^ (-Q)) := by ring
    _ ≤ M * CS * ((Real.sin ε ^ (-P) * ‖x‖ ^ (-P)) * (Real.sin ε ^ (-Q) * ‖x‖ ^ (-Q))) := by
      gcongr
    _ = M * CS * (Real.sin ε ^ (-P) * Real.sin ε ^ (-Q)) * ‖x‖ ^ (-(P + Q)) := by
      rw [show -(P + Q) = -P + -Q by ring, Real.rpow_add hn]; ring

/-- (b) of the Lemma. -/
theorem n67_c_mock_mg {f : ℂ → ℂ} (hf : n67_c_mock f) : n67_c_modGrowth f := by
  obtain ⟨F, fm, hF, hfm, h⟩ := hf
  exact n67_c_mg_congr (n67_c_mg_add (n67_c_hm_mg hF) (n67_c_mg_neg (n67_c_nonHol_mg hfm)))
    fun x hx ↦ by rw [h x hx, sub_eq_add_neg]

/-! ### (c) partial and false theta functions -/

/-- **(c)** Partial and false theta functions `Σ_{n≥0} χ(n)·n^ν·q^{(n+α)²/m}`, `χ` bounded,
`q = e^{2πix}`. -/
def n67_c_falseTheta (f : ℂ → ℂ) : Prop :=
  ∃ (χ : ℕ → ℂ) (X ν α m : ℝ), 0 < m ∧ (∀ n : ℕ, ‖χ n‖ ≤ X) ∧
    ∀ x : ℂ, 0 < x.im → f x = ∑' n : ℕ, χ n * (((n : ℝ) ^ ν : ℝ) : ℂ) *
      cexp (2 * π * I * x * ((n : ℂ) + α) ^ 2 / m)

/-- (c) of the Lemma. -/
theorem n67_c_theta_mg {f : ℂ → ℂ} (hf : n67_c_falseTheta f) : n67_c_modGrowth f := by
  obtain ⟨χ, X, ν, α, m, hm, hχ, hfx⟩ := hf
  set V := |ν|
  obtain ⟨CS, hS⟩ := tsum_rpow_mul_exp_le (A := V) (c := π / m) (abs_nonneg _) (by positivity)
  set E := Real.exp (2 * π * (α ^ 2 + 1 / 2) / m)
  set Q := V + 1
  refine ⟨0, le_rfl, fun ε hε hε2 ↦ ?_⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  refine ⟨|X| * E * CS * Real.sin ε ^ (-Q), Q, fun x hx ↦ ?_⟩
  obtain ⟨hn, h1, -, -, -, hy, hy1, -⟩ := n67_c_cone_facts hε hε2 hx
  set y := x.im
  have hxi : 0 < y := lt_of_lt_of_le (mul_pos hn hs) hy
  obtain ⟨hsum, hle⟩ := hS y hxi
  have hb : ∀ n : ℕ, ‖χ n * (((n : ℝ) ^ ν : ℝ) : ℂ) *
      cexp (2 * π * I * x * ((n : ℂ) + α) ^ 2 / m)‖ ≤
      |X| * E * (((n : ℝ) + 1) ^ V * Real.exp (-(π / m * y * (n + 1)))) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have hpow : (n : ℝ) ^ ν ≤ ((n : ℝ) + 1) ^ V := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, zero_add, Real.one_rpow]
        exact Real.zero_rpow_le_one ν
      · have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h0
        calc (n : ℝ) ^ ν ≤ (n : ℝ) ^ V := Real.rpow_le_rpow_of_exponent_le h1' (le_abs_self ν)
          _ ≤ ((n : ℝ) + 1) ^ V := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
    have hexp : ‖cexp (2 * π * I * x * ((n : ℂ) + α) ^ 2 / m)‖ =
        Real.exp (-(2 * π * ((n : ℝ) + α) ^ 2 * y / m)) := by
      rw [Complex.norm_exp]
      congr 1
      rw [show 2 * π * I * x * ((n : ℂ) + α) ^ 2 / m =
        ((2 * π * ((n : ℝ) + α) ^ 2 / m : ℝ) : ℂ) * (I * x) by push_cast; ring,
        re_ofReal_mul, mul_re, I_re, I_im]
      simp only [y]; ring
    have hq : -(2 * π * ((n : ℝ) + α) ^ 2 * y / m) ≤
        2 * π * (α ^ 2 + 1 / 2) / m + -(π / m * y * (n + 1)) := by
      have hsq : (n : ℝ) / 2 - α ^ 2 ≤ ((n : ℝ) + α) ^ 2 := by nlinarith [sq_nonneg (n + 2 * α)]
      have k1 : 2 * π * ((n : ℝ) / 2 - α ^ 2) * y / m ≤ 2 * π * ((n : ℝ) + α) ^ 2 * y / m := by
        gcongr
      have k2 : 2 * π * y * (α ^ 2 + 1 / 2) / m ≤ 2 * π * (α ^ 2 + 1 / 2) / m := by
        apply div_le_div_of_nonneg_right _ hm.le
        have h0 : 0 ≤ 2 * π * (α ^ 2 + 1 / 2) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hy1 h0]
      have e : 2 * π * ((n : ℝ) / 2 - α ^ 2) * y / m =
          π / m * y * (n + 1) - 2 * π * y * (α ^ 2 + 1 / 2) / m := by field_simp; ring
      linarith
    have hX : 0 ≤ X := (norm_nonneg _).trans (hχ 0)
    rw [norm_mul, norm_mul, hexp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖χ n‖ * (n : ℝ) ^ ν * Real.exp (-(2 * π * ((n : ℝ) + α) ^ 2 * y / m))
        ≤ |X| * ((n : ℝ) + 1) ^ V * (E * Real.exp (-(π / m * y * (n + 1)))) := by
          gcongr
          · exact (hχ n).trans (le_abs_self _)
          · rw [← Real.exp_add]; exact Real.exp_le_exp.2 hq
      _ = _ := by ring
  have hsum2 := hsum.mul_left (|X| * E)
  have ht := tsum_of_norm_bounded hsum2.hasSum hb
  rw [tsum_mul_left] at ht
  rw [hfx x hxi, zero_mul, zero_div, Real.exp_zero, mul_one]
  have hyQ := n67_c_ypow hn hs hy (by positivity : (0 : ℝ) ≤ Q)
  have hCS : 0 ≤ CS := by
    have h0 := hle.trans' (tsum_nonneg fun n ↦ by positivity)
    by_contra hneg
    push_neg at hneg
    linarith [mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hxi (-Q))]
  calc _ ≤ |X| * E * ∑' n : ℕ, ((n : ℝ) + 1) ^ V * Real.exp (-(π / m * y * (n + 1))) := ht
    _ ≤ |X| * E * (CS * y ^ (-Q)) := by gcongr
    _ ≤ |X| * E * (CS * (Real.sin ε ^ (-Q) * ‖x‖ ^ (-Q))) := by gcongr
    _ = _ := by ring

/-! ### Mixed mock modular forms and the Lemma -/

/-- The class generated by (a), (b), (c) under sums and products (finite sums of products of
weakly holomorphic modular forms, mock modular forms and false theta functions: mixed mock
modular forms), up to equality on the upper half-plane. -/
inductive n67_c_Mixed : (ℂ → ℂ) → Prop
  | wh {f : ℂ → ℂ} : n67_c_WH f → n67_c_Mixed f
  | mock {f : ℂ → ℂ} : n67_c_mock f → n67_c_Mixed f
  | theta {f : ℂ → ℂ} : n67_c_falseTheta f → n67_c_Mixed f
  | add {f g : ℂ → ℂ} : n67_c_Mixed f → n67_c_Mixed g → n67_c_Mixed fun x ↦ f x + g x
  | mul {f g : ℂ → ℂ} : n67_c_Mixed f → n67_c_Mixed g → n67_c_Mixed fun x ↦ f x * g x
  | congr {f g : ℂ → ℂ} : n67_c_Mixed f → (∀ x : ℂ, 0 < x.im → g x = f x) → n67_c_Mixed g

/-- **The Lemma of v28 §1**: weakly holomorphic modular forms (a), mock modular forms (b), partial
and false theta functions (c), and finite sums of products of these have modular growth at `0`.

Scope: functions on the upper half-plane; the classes are defined through what the Lemma's proof
uses, their behaviour at the cusp `0` (`n67_c_WH`, `n67_c_mock`, `n67_c_falseTheta`), with real
weight, any cusp width `h` and multiplier offset `κ`, which every form of the text's classes has
(not formalised: that a weakly holomorphic modular form for a finite-index subgroup of `SL₂(ℤ)`
with a multiplier of modulus 1 has such an expansion at `0`, and that a harmonic weak Maass form
satisfies the growth condition `n67_c_HMgrowth` at `0`). -/
theorem n67_c_lemma {f : ℂ → ℂ} (hf : n67_c_Mixed f) : n67_c_modGrowth f := by
  induction hf with
  | wh h => exact n67_c_wh_mg h
  | mock h => exact n67_c_mock_mg h
  | theta h => exact n67_c_theta_mg h
  | add _ _ h1 h2 => exact n67_c_mg_add h1 h2
  | mul _ _ h1 h2 => exact n67_c_mg_mul h1 h2
  | congr _ h ih => exact n67_c_mg_congr ih h

/-! ### Theorem 19 (c) -/

/-- If `g(r)/(A·(2πr)^{−1/2}·e^{λ/(2πr)}) → 1` as `r → 0⁺` (`A > 0`) and `c < λ/(2π)`, then
`g(r) ≤ C·r^{−B}·e^{c/r}` fails for arbitrarily small `r`. -/
theorem n67_c_not_bound {g : ℝ → ℝ} {A lam c C B : ℝ} (hA : 0 < A)
    (hlim : Tendsto (fun r : ℝ ↦ g r / (A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
      Real.exp (lam / (2 * π * r)))) (𝓝[>] 0) (𝓝 1))
    (hc : c < lam / (2 * π)) : ¬ ∀ᶠ r in 𝓝[>] 0, g r ≤ C * r ^ (-B) * Real.exp (c / r) := by
  intro hb
  have hpi := Real.pi_pos
  set a := lam / (2 * π) - c
  have ha : 0 < a := by simp only [a]; linarith
  set T := (2 * π) ^ (-(1 / 2) : ℝ)
  have hT : 0 < T := by positivity
  set K := 2 * |C| / (A * T) + 1
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) < g r / (A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
      Real.exp (lam / (2 * π * r))) := hlim.eventually (lt_mem_nhds (by norm_num))
  have hlimT : Tendsto (fun r : ℝ ↦ Real.exp (a * r⁻¹) / (r⁻¹) ^ (B - 1 / 2)) (𝓝[>] 0) atTop :=
    (tendsto_exp_mul_div_rpow_atTop (B - 1 / 2) a ha).comp tendsto_inv_nhdsGT_zero
  have h3 := hlimT.eventually (eventually_gt_atTop K)
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr0⟩ := ((h1.and (hb.and h3)).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  set Er := Real.exp (a / r)
  set Fr := Real.exp (c / r)
  set H := r ^ (-(1 / 2) : ℝ)
  set W := r ^ ((1 / 2 : ℝ) - B)
  have hH : 0 < H := by positivity
  have hW : 0 < W := by positivity
  have hEr : 0 < Er := Real.exp_pos _
  have hFr : 0 < Fr := Real.exp_pos _
  have eP : A * (2 * π * r) ^ (-(1 / 2) : ℝ) * Real.exp (lam / (2 * π * r)) =
      A * T * H * Er * Fr := by
    rw [Real.mul_rpow (by positivity) hr0.le]
    have : lam / (2 * π * r) = a / r + c / r := by simp only [a]; field_simp; ring
    rw [this, Real.exp_add]; ring
  have eB : r ^ (-B) = W * H := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have eI : (r⁻¹) ^ (B - 1 / 2) = W := by
    rw [Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le]; congr 1; ring
  rw [eP] at hr1
  rw [eB] at hr2
  have hr3' : K < Er / W := by
    have : Real.exp (a * r⁻¹) = Er := by simp only [Er]; rw [div_eq_mul_inv]
    rw [← eI, ← this]; exact hr3
  have hP : 0 < A * T * H * Er * Fr := by positivity
  rw [lt_div_iff₀ hP] at hr1
  rw [lt_div_iff₀ hW] at hr3'
  -- `A·T·H·Er·Fr/2 < g r ≤ C·W·H·Fr`
  have k1 : A * T * Er < 2 * |C| * W := by
    have : 1 / 2 * (A * T * H * Er * Fr) < |C| * (W * H) * Fr := by
      calc _ < g r := hr1
        _ ≤ C * (W * H) * Fr := hr2
        _ ≤ |C| * (W * H) * Fr := by gcongr; exact le_abs_self _
    have hHF : 0 < H * Fr := by positivity
    nlinarith
  have k2 : 2 * |C| * W < A * T * (K * W) := by
    simp only [K]
    have e : A * T * ((2 * |C| / (A * T) + 1) * W) = 2 * |C| * W + A * T * W := by
      field_simp
    rw [e]
    nlinarith [mul_pos (mul_pos hA hT) hW]
  nlinarith [mul_pos hA hT]

/-- The common argument of (c): a function with `|g(r·e^{iε})| ~ A·(2πr)^{−1/2}·e^{λ(ε)/(2πr)}`,
`λ(ε) ≥ Cl₂(π/3)·cos ε − (7π²/3)·sin ε`, on all rays `0 < ε ≤ 2.5°` has no modular growth. -/
theorem n67_c_key (g : ℂ → ℂ) (κ : ℝ) (hκ : κ ≤ 7 * π ^ 2 / 3)
    (hT : ∀ ε : ℝ, 0 < ε → ε ≤ π / 72 → ∃ A' : ℝ, 0 < A' ∧
      Tendsto (fun r : ℝ ↦ ‖g (r * cexp (ε * I))‖ / (A' * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - κ * Real.sin ε) / (2 * π * r))))
        (𝓝[>] 0) (𝓝 1)) : ¬ n67_c_modGrowth g := by
  rintro ⟨D, hD, hmg⟩
  have hpi := Real.pi_pos
  obtain ⟨ε, hε, hε1, hgood⟩ := N66.n66_good_ray D (by positivity : 0 < π / 72)
  obtain ⟨C, B, hb⟩ := hmg ε hε (by linarith)
  obtain ⟨A', hA', hlim⟩ := hT ε hε hε1
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε.le (by linarith)
  refine n67_c_not_bound (g := fun r ↦ ‖g (r * cexp (ε * I))‖) hA' hlim
    (c := D * Real.sin ε) (C := C) (B := B) ?_ ?_
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with r hr hr'
    have hr : 0 < r := hr
    have hx : (r : ℂ) * cexp (ε * I) ∈ n67_c_cone ε := by
      refine ⟨n62_u_x_ne hr, ?_, ?_, ?_⟩
      · rw [show (r : ℂ) * cexp (ε * I) = n62_u_x ε r from rfl, n62_u_arg_x hr (by linarith)
          (by linarith)]
      · rw [show (r : ℂ) * cexp (ε * I) = n62_u_x ε r from rfl, n62_u_arg_x hr (by linarith)
          (by linarith)]; linarith
      · rw [show (r : ℂ) * cexp (ε * I) = n62_u_x ε r from rfl, n62_u_norm_x hr]; exact hr'.le
    have h := hb _ hx
    rw [show (r : ℂ) * cexp (ε * I) = n62_u_x ε r from rfl, n62_u_arg_x hr (by linarith)
      (by linarith), n62_u_norm_x hr] at h
    exact h

/-- **v28 Theorem 19 (c)**: none of `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*` (as functions of `x`, `q = e(x)`)
has modular growth at `0`; so none of them is a weakly holomorphic modular form, a mock modular
form in the sense of the Lemma, a false theta function, or a finite sum of products of these (a
mixed mock modular form), of any weight and level (`n67_c_Mixed` contains each of the classes).

Scope: modular growth is the text's Definition (`n67_c_modGrowth`); the classes are those of the
Lemma, defined through their expansion or growth at the cusp `0` (`n67_c_lemma`), with weight,
cusp width and multiplier arbitrary. Not formalised: that every form of the text's classes for a
finite-index subgroup of `SL₂(ℤ)` has this behaviour at `0` (the standard facts the Lemma cites).
[formalises: v28 Theorem 19 (c, with the classes defined at the cusp 0)] -/
theorem n67_c_thm19c :
    (¬ n67_c_modGrowth (fun x ↦ n21_F (qOf x) (-1)) ∧
      ¬ n67_c_Mixed (fun x ↦ n21_F (qOf x) (-1))) ∧
    (¬ n67_c_modGrowth (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
      ¬ n67_c_Mixed (fun x ↦ qOf x * n21_F (qOf x) (-qOf x))) ∧
    (¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-1)) ∧
      ¬ n67_c_Mixed (fun x ↦ n21_Fc (qOf x) (-1))) ∧
    (¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
      ¬ n67_c_Mixed (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹))) := by
  have hpi := Real.pi_pos
  have hA : 0 < n62_A := by unfold n62_A; positivity
  have hT := fun ε (h0 : 0 < ε) ↦ n62_u_thm19 h0
  have h1 : ¬ n67_c_modGrowth (fun x ↦ n21_F (qOf x) (-1)) :=
    n67_c_key _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦
      ⟨n62_A, hA, ((hT ε h0).1 (h1.trans (by linarith))).1⟩
  have h2 : ¬ n67_c_modGrowth (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) :=
    n67_c_key _ (π ^ 2 / 3) (by nlinarith) fun ε h0 h1 ↦
      ⟨n62_A, hA, ((hT ε h0).1 (h1.trans (by linarith))).2⟩
  have h3 : ¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-1)) :=
    n67_c_key _ (7 * π ^ 2 / 3) le_rfl fun ε h0 h1 ↦
      ⟨2 * n62_A, by positivity, by simpa [mul_assoc] using ((hT ε h0).2 h1).1⟩
  have h4 : ¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) :=
    n67_c_key _ (7 * π ^ 2 / 3) le_rfl fun ε h0 h1 ↦
      ⟨2 * n62_A, by positivity, by simpa [mul_assoc] using ((hT ε h0).2 h1).2⟩
  exact ⟨⟨h1, fun h ↦ h1 (n67_c_lemma h)⟩, ⟨h2, fun h ↦ h2 (n67_c_lemma h)⟩,
    ⟨h3, fun h ↦ h3 (n67_c_lemma h)⟩, ⟨h4, fun h ↦ h4 (n67_c_lemma h)⟩⟩

/-- **v28 Theorem 19**: (a) for `0 < ε ≤ 10°`,
`|ψ₁*|, |ψ₀*| = A·|t|^{−1/2}·e^{λ₁(ε)/|t|}·(1 + o(1))` along `arg x = ε`; (b) for
`0 < ε ≤ 2.5°`, `|f₁*|, |f₀*| = 2A·|t|^{−1/2}·e^{λ₂(ε)/|t|}·(1 + o(1))`;
(c) none of the four functions has modular growth at `0`, so none is a weakly holomorphic
modular form, mock modular form, false theta function or mixed mock modular form.

Scope: (a), (b) are `N62.n62_u_thm19` (`1 + o(1)` as the limit of the ratio as `r → 0⁺`), (c) is
`n67_c_thm19c`, with the classes of the Lemma defined through their behaviour at the cusp `0`
(see there). Not formalised: that every form of the text's classes has that behaviour.
[formalises: v28 Theorem 19 (a, b and c with the classes defined at the cusp 0)] -/
theorem n67_c_thm19 :
    (∀ ε : ℝ, 0 < ε →
      (ε ≤ π / 18 →
        Tendsto (fun r : ℝ ↦ ‖n21_F (qOf (r * cexp (ε * I))) (-1)‖ /
          (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r : ℝ ↦ ‖qOf (r * cexp (ε * I)) *
            n21_F (qOf (r * cexp (ε * I))) (-qOf (r * cexp (ε * I)))‖ /
          (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1)) ∧
      (ε ≤ π / 72 →
        Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-1)‖ /
          (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-(qOf (r * cexp (ε * I)))⁻¹)‖ /
          (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1))) ∧
      (¬ n67_c_modGrowth (fun x ↦ n21_F (qOf x) (-1)) ∧
        ¬ n67_c_Mixed (fun x ↦ n21_F (qOf x) (-1))) ∧
      (¬ n67_c_modGrowth (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
        ¬ n67_c_Mixed (fun x ↦ qOf x * n21_F (qOf x) (-qOf x))) ∧
      (¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-1)) ∧
        ¬ n67_c_Mixed (fun x ↦ n21_Fc (qOf x) (-1))) ∧
      (¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
        ¬ n67_c_Mixed (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹))) :=
  ⟨fun _ h0 ↦ n62_u_thm19 h0, n67_c_thm19c⟩

end MockTheta.N67
