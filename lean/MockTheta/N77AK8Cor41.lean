module

public import MockTheta.N77AK8K1
public import MockTheta.N77AK8K2
public import MockTheta.N77AK8K3
public import MockTheta.N77UC41
public import MockTheta.N74BT170a
public import MockTheta.N75DT176
import Mathlib.Tactic

/-!
# v176 Corollary 41: the three dilogarithm exponents are not rational, given Mares 2026

Given `MaresTheorem1` (the statement of Theorem 1 of Mares, hexagon:2612.03158, as stated in the
Lean file `Challenge.lean` of its repository; see `QSeries.Bloch.MaresChallenge`), the three
exponents of the class "neither" are transcendental, in particular irrational:

* `k₂(v₂)/(4π²) = 0.0024569…` and `k₃(v₃)/(4π²) = 0.0017469…` at `q = 1` (Theorems 176 and 169,
  `n75_d_k c v`, `n74_b_kc c (n74_b_vc c)` for `c = 2, 3`; `N77AK8K1`, `N77AK8K2`);
* `max H_even/(4π²) = 0.0286958…` of the classes `(2, ±1, 2)` with two factors `1/(−q)` at the
  roots of even order (Theorem 170 of v174, `n74_b_Hmax (2M) 2 1 2 1 1`): the maximiser is
  `(w, w)` with `w = −log y`, `y³ + y = 1` (`n77_ak8_Hmax212`, by the tangent inequality for the
  concave `A` and `∇Q(w, w) = (3w, 3w) = (g(w), g(w))`), so the value is
  `−3log²y + 2(π²/6 − Li₂(y))` (`N77AK8K3`).

`n77_ak8_cor41` combines this with `n77_uu_cor41` (everything else of Corollary 41 with the
census table).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N55 MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.N75
  QSeries.Bloch

/-! ### The exponents at `q = 1` -/

lemma n77_ak8_root_of_v {c : ℕ} {v : ℝ} (h : (c : ℝ) * v = Real.log (1 + Real.exp (-v))) :
    Real.exp (-v) ^ c * (1 + Real.exp (-v)) = 1 := by
  have h1 : Real.exp (c * v) = 1 + Real.exp (-v) := by rw [h, Real.exp_log (by positivity)]
  rw [← h1, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf
  exact Real.exp_zero

lemma n77_ak8_k_eq (c v : ℝ) :
    n75_d_k c v = -(c / 2) * (Real.log (Real.exp (-v))) ^ 2 + Li2R (-Real.exp (-v)) +
      π ^ 2 / 12 := by
  rw [n75_d_k, n60c_B, Real.log_exp]; ring

/-- `k₂(v)/(4π²)` is transcendental for the positive root `v` of `2v = log(1 + e^{−v})`. -/
theorem n77_ak8_k2_transc (hM : MaresTheorem1) {v : ℝ}
    (h : (2 : ℝ) * v = Real.log (1 + Real.exp (-v))) :
    Transcendental ℚ (n75_d_k 2 v / (4 * π ^ 2)) := by
  have hr := n77_ak8_root_of_v (c := 2) (by exact_mod_cast h)
  have := n77_ak8_kappa1_transc hM (Real.exp_pos (-v)) (by linear_combination hr)
  rw [n77_ak8_k_eq]
  convert this using 2
  ring

/-- `k₃(v)/(4π²)` is transcendental for the positive root `v` of `3v = log(1 + e^{−v})`. -/
theorem n77_ak8_k3_transc (hM : MaresTheorem1) {v : ℝ}
    (h : (3 : ℝ) * v = Real.log (1 + Real.exp (-v))) :
    Transcendental ℚ (n75_d_k 3 v / (4 * π ^ 2)) := by
  have hr := n77_ak8_root_of_v (c := 3) (by exact_mod_cast h)
  have := n77_ak8_kappa2_transc hM (Real.exp_pos (-v)) (by linear_combination hr)
  rw [n77_ak8_k_eq]
  convert this using 2

lemma n77_ak8_kc_eq (c : ℤ) {V : ℝ} (hV : 0 ≤ V) : n74_b_kc c V = n75_d_k c V := by
  rw [n74_b_kc, n74_b_B_eq hV, n75_d_k, n60c_B]; ring

lemma n77_ak8_vc_eq {c : ℤ} (hc : 0 < c) :
    0 < n74_b_vc c ∧ (c : ℝ) * n74_b_vc c = Real.log (1 + Real.exp (-n74_b_vc c)) := by
  obtain ⟨h1, h2⟩ := n74_b_vc_spec hc
  exact ⟨h1, by rw [h2, n55c_g_one]⟩

/-! ### The exponent of `(2, ±1, 2)` at the roots of even order -/

/-- The tangent inequality for the concave `A`: `A(U) ≤ A(w) + (U − w)·g(w)`. -/
lemma n77_ak8_A_tangent {w U : ℝ} (hw : 0 < w) (hU : 0 ≤ U) :
    n57c_A U ≤ n57c_A w + (U - w) * n74_b_gA w := by
  rcases le_or_gt w U with h | h
  · have := n74_b_A_sub_le hw h; linarith
  · have := n74_b_A_sub_ge hU h; linarith

/-- `max H_even` for `(a, b, c) = (2, 1, 2)` with two factors `1/(−q)`:
`−3log²y + 2(π²/6 − Li₂(y))`, `y³ + y = 1` (at every even order `2M`). -/
theorem n77_ak8_Hmax212 {M : ℕ} {y : ℝ} (hy : 0 < y) (h : y ^ 3 + y = 1) :
    n74_b_Hmax (2 * M) 2 1 2 1 1 = -3 * (Real.log y) ^ 2 + 2 * (π ^ 2 / 6 - Li2R y) := by
  have hy1 : y < 1 := by nlinarith [pow_pos hy 3]
  rw [n74_b_Hmax_eq (even_two_mul M) (by norm_num) (by norm_num) (by norm_num)]
  set w := -Real.log y with hw
  have hw0 : 0 < w := by rw [hw]; linarith [Real.log_neg hy hy1]
  have hew : Real.exp (-w) = y := by rw [hw, neg_neg, Real.exp_log hy]
  have hg : n74_b_gA w = 3 * w := by
    rw [n74_b_gA, hew, show 1 - y = y ^ 3 by linarith, Real.log_pow, hw]; push_cast; ring
  have hle : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → n74_b_He 2 1 2 U V ≤ n74_b_He 2 1 2 w w := by
    intro U V hU hV
    have h1 := n77_ak8_A_tangent hw0 hU
    have h2 := n77_ak8_A_tangent hw0 hV
    rw [hg] at h1 h2
    simp only [n74_b_He, n74_b_Q]
    push_cast
    nlinarith [sq_nonneg (U - w + (V - w) / 2), sq_nonneg (V - w)]
  obtain ⟨h1, h2, h3⟩ := n74_b_pstar_spec (a := 2) (b := 1) (c := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have heq : n74_b_He 2 1 2 (n74_b_pstar 2 1 2).1 (n74_b_pstar 2 1 2).2 =
      n74_b_He 2 1 2 w w := by
    apply le_antisymm (hle _ _ h1.le h2.le)
    have := h3 w w hw0.le hw0.le
    have hq := n74_b_Q_nonneg (a := 2) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num)
      (w - (n74_b_pstar 2 1 2).1) (w - (n74_b_pstar 2 1 2).2)
    linarith
  rw [heq, n74_b_He, n74_b_Q, n57c_A, hew, hw]
  push_cast
  ring

/-- `max H_even/(4π²)` of `(2, 1, 2)` is transcendental. -/
theorem n77_ak8_Hmax212_transc (hM : MaresTheorem1) (M : ℕ) :
    Transcendental ℚ (n74_b_Hmax (2 * M) 2 1 2 1 1 / (4 * π ^ 2)) := by
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ Ioo (0 : ℝ) 1, y ^ 3 + y = 1 := by
    have hc : ContinuousOn (fun y : ℝ ↦ y ^ 3 + y) (Icc 0 1) := by fun_prop
    exact intermediate_value_Ioo (by norm_num) hc (by norm_num)
  rw [n77_ak8_Hmax212 hy.1 hy1]
  exact n77_ak8_kappa3_transc hM hy.1 hy1

/-! ### Corollary 41 -/

/-- **The three dilogarithm exponents of v176 Corollary 41 are transcendental, given Mares'
Theorem 1** (so not rational multiples of `π²` after division by `4π²`, i.e. irrational):
(a) the closed forms `κ₁ = (−log²y + Li₂(−y) + π²/12)/(4π²)` (`y³ + y² = 1`),
`κ₂ = (−(3/2)log²y + Li₂(−y) + π²/12)/(4π²)` (`y⁴ + y³ = 1`),
`κ₃ = (−3log²y + 2(π²/6 − Li₂(y)))/(4π²)` (`y³ + y = 1`), `y > 0`, are transcendental and
irrational; (b) the exponents `k_c(v_c)/(4π²)` of Theorem 176 (any `v` with
`cv = log(1 + e^{−v})`) and of Theorem 169 (`n74_b_kc c (n74_b_vc c)`) for `c = 2, 3`, and
`max H_even/(4π²)` of `(2, 1, 2)` at every even order (Theorem 170), are transcendental.

Scope: `MaresTheorem1` is an explicit hypothesis (Mares, hexagon:2612.03158, Theorem 1, in the
exact form of `regulator_injective_transcendental` of the repository's `Challenge.lean`; its
proof is not imported); everything else is proved: the Bloch cycles `[y³]`, `[y⁴]`, `−2[y³]`
in the fields `ℚ[X]/(X³ − X − 1)`, `ℚ[X]/(X⁴ − X − 1)`, `ℚ[X]/(X³ + X − 1)`, their regulators
via Landen and Euler reflection, and the nonzero Bloch–Wigner volumes at a complex embedding in
ball arithmetic. Not formalised: the identification of these exponents with the measured ones.
[formalises: v176 Corollary 41 (irrationality, given Mares 2026 Theorem 1)] -/
theorem n77_ak8_cor41_irr (hM : MaresTheorem1) :
    (∀ y : ℝ, 0 < y → y ^ 3 + y ^ 2 = 1 →
      Transcendental ℚ ((-(Real.log y) ^ 2 + Li2R (-y) + π ^ 2 / 12) / (4 * π ^ 2)) ∧
      Irrational ((-(Real.log y) ^ 2 + Li2R (-y) + π ^ 2 / 12) / (4 * π ^ 2))) ∧
    (∀ y : ℝ, 0 < y → y ^ 4 + y ^ 3 = 1 →
      Transcendental ℚ ((-(3 / 2) * (Real.log y) ^ 2 + Li2R (-y) + π ^ 2 / 12) / (4 * π ^ 2)) ∧
      Irrational ((-(3 / 2) * (Real.log y) ^ 2 + Li2R (-y) + π ^ 2 / 12) / (4 * π ^ 2))) ∧
    (∀ y : ℝ, 0 < y → y ^ 3 + y = 1 →
      Transcendental ℚ ((-3 * (Real.log y) ^ 2 + 2 * (π ^ 2 / 6 - Li2R y)) / (4 * π ^ 2)) ∧
      Irrational ((-3 * (Real.log y) ^ 2 + 2 * (π ^ 2 / 6 - Li2R y)) / (4 * π ^ 2))) ∧
    (∀ c : ℤ, (c = 2 ∨ c = 3) → ∀ v : ℝ, (c : ℝ) * v = Real.log (1 + Real.exp (-v)) →
      Transcendental ℚ (n75_d_k c v / (4 * π ^ 2)) ∧ Irrational (n75_d_k c v / (4 * π ^ 2))) ∧
    (∀ c : ℤ, (c = 2 ∨ c = 3) →
      Transcendental ℚ (n74_b_kc c (n74_b_vc c) / (4 * π ^ 2)) ∧
      Irrational (n74_b_kc c (n74_b_vc c) / (4 * π ^ 2))) ∧
    (∀ M : ℕ, Transcendental ℚ (n74_b_Hmax (2 * M) 2 1 2 1 1 / (4 * π ^ 2)) ∧
      Irrational (n74_b_Hmax (2 * M) 2 1 2 1 1 / (4 * π ^ 2))) := by
  have hk : ∀ c : ℤ, (c = 2 ∨ c = 3) → ∀ v : ℝ, (c : ℝ) * v = Real.log (1 + Real.exp (-v)) →
      Transcendental ℚ (n75_d_k c v / (4 * π ^ 2)) := by
    rintro c (rfl | rfl) v hv
    · exact n77_ak8_k2_transc hM (by exact_mod_cast hv)
    · exact n77_ak8_k3_transc hM (by exact_mod_cast hv)
  refine ⟨fun y hy h ↦ ?_, fun y hy h ↦ ?_, fun y hy h ↦ ?_, fun c hc v hv ↦ ?_,
    fun c hc ↦ ?_, fun M ↦ ?_⟩
  · have := n77_ak8_kappa1_transc hM hy h; exact ⟨this, this.irrational⟩
  · have := n77_ak8_kappa2_transc hM hy h; exact ⟨this, this.irrational⟩
  · have := n77_ak8_kappa3_transc hM hy h; exact ⟨this, this.irrational⟩
  · have := hk c hc v hv; exact ⟨this, this.irrational⟩
  · have hc0 : 0 < c := by rcases hc with rfl | rfl <;> norm_num
    obtain ⟨h1, h2⟩ := n77_ak8_vc_eq hc0
    have := hk c hc _ h2
    rw [← n77_ak8_kc_eq c h1.le] at this
    exact ⟨this, this.irrational⟩
  · have := n77_ak8_Hmax212_transc hM M; exact ⟨this, this.irrational⟩

/-- **v176 Corollary 41, with the census table, given Mares' Theorem 1.** `n77_uu_cor41` (the
analytic part, the census counts, the statements for every census function of the families of
Theorems 176, 177, 169, 168 and with two factors `1/(−q)`, the value `1/240`) together with
`n77_ak8_cor41_irr`: the exponents `0.0024569`, `0.0017469` (at `q = 1`) and `0.0286958` (at
`q = −1`) of the class "neither" are transcendental, hence not rational.

Scope: as in `n77_uu_cor41` and `n77_ak8_cor41_irr`; `MaresTheorem1` (Mares,
hexagon:2612.03158, Theorem 1, unrefereed, with a Lean proof in its own repository that is not
imported here) is an explicit hypothesis. The text of Corollary 41 states the irrationality as
not proved; this theorem proves it given that hypothesis.
[formalises: v176 Corollary 41 (given the census table and Mares 2026 Theorem 1)] -/
theorem n77_ak8_cor41 (hM : MaresTheorem1) :
    type_of% n77_uu_cor41 ∧ type_of% (n77_ak8_cor41_irr hM) :=
  ⟨n77_uu_cor41, n77_ak8_cor41_irr hM⟩

end MockTheta.N77
