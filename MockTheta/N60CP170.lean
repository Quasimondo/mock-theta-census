module

public import MockTheta.N57AP170
public import MockTheta.Clausen
public import MockTheta.Dilog
public import QSeries.Analytic.AntitoneSum
import Mathlib.Tactic

/-!
# v176 Lemma P170 (b) and (c): bounds for `P(s) = (−q; q)_∞/(−q^{s+1}; q)_∞`

`q = e^{−t}`, `t > 0`, `P = n57_P t` (`MockTheta.N57AP170`).

* (b) `|P(s)| ≤ C·e^{(B(u⁺)+θ²/4)/t}` for `σ = Re s ≥ −½`, `θ = t·Im s`, `|θ| ≤ θ₁ < π`, with
  `C = 2·e^{K/2}`, `K = −½·log((1 + cos θ₁)/2)`, for all `t > 0`. As in the text,
  `log|P(s)| = log P(σ) + Σ_{j≥1} φ_θ(x_j)` with `x_j = e^{−t(σ+j)}` and
  `φ_θ(X) = −½·log(1 − 2X(1 − cos θ)/(1 + X)²)` (`n60c_phi`). The sum is compared with the
  primitive `F(Y) = Re(Li₂(−Ye^{iθ}) − Li₂(−Y))` of `φ_θ(Y)/Y` (`n60c_F`, `Li₂ = Li2c` of
  `MockTheta.Clausen`), whose value `F(1) = θ²/4` is `Re Li₂(e^{iα}) = π²/6 − α(2π − α)/4`; and
  `log P(σ) ≤ B(u)/t + log 2` by comparing with `B(u) = Li₂(−e^{−u}) + π²/12` (`n60c_B`), whose
  derivative is `log(1 + e^{−u})`. Comparisons by the mean value theorem on finite products, then
  the limit.
* (c) For `|s| ≤ S` and `2tS ≤ 1`: `log P(s) = s·log 2 + O(t)` with the logarithm
  `L = −Σ_{j≥1} Log(1 + q^j(q^s − 1)/(1 + q^j))` (`e^L = P(s)`) and the explicit constant
  `S + 3S²`.
-/

@[expose] public section

open Complex Set Filter Finset Topology
open scoped Real

noncomputable section

namespace MockTheta.N60

open QSeries.Analytic MockTheta.N57 MockTheta.V189

/-! ### The function `φ_θ` -/

/-- `ψ_θ(X) = 2X(1 − cos θ)/(1 + X)²`. -/
def n60c_psi (θ X : ℝ) : ℝ := 2 * X * (1 - Real.cos θ) / (1 + X) ^ 2

/-- `φ_θ(X) = −½·log(1 − ψ_θ(X)) = log(1 + X) − log|1 + Xe^{iθ}|`. -/
def n60c_phi (θ X : ℝ) : ℝ := -(1 / 2) * Real.log (1 - n60c_psi θ X)

/-- `K(θ₁) = −½·log((1 + cos θ₁)/2)`, a bound for `φ_θ` when `|θ| ≤ θ₁`. -/
def n60c_K (θ₁ : ℝ) : ℝ := -(1 / 2) * Real.log ((1 + Real.cos θ₁) / 2)

lemma n60c_psi_nonneg (θ : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ n60c_psi θ X := by
  unfold n60c_psi
  have := Real.cos_le_one θ
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

lemma n60c_one_sub_psi_ge (θ : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    (1 + Real.cos θ) / 2 ≤ 1 - n60c_psi θ X := by
  unfold n60c_psi
  have := Real.cos_le_one θ
  have h1 : 2 * X * (1 - Real.cos θ) / (1 + X) ^ 2 ≤ (1 - Real.cos θ) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - X), mul_nonneg (sq_nonneg (1 - X)) (by linarith : 0 ≤ 1 - Real.cos θ)]
  linarith

lemma n60c_one_sub_psi_pos {θ : ℝ} (hc : -1 < Real.cos θ) {X : ℝ} (hX : 0 ≤ X) :
    0 < 1 - n60c_psi θ X := by
  have := n60c_one_sub_psi_ge θ hX; linarith

lemma n60c_phi_nonneg (θ : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ n60c_phi θ X := by
  unfold n60c_phi
  have h1 := n60c_psi_nonneg θ hX
  have h2 := n60c_one_sub_psi_ge θ hX
  have := Real.neg_one_le_cos θ
  have : Real.log (1 - n60c_psi θ X) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

lemma n60c_phi_le_K {θ θ₁ : ℝ} (hc1 : -1 < Real.cos θ₁) (hc : Real.cos θ₁ ≤ Real.cos θ) {X : ℝ}
    (hX : 0 ≤ X) : n60c_phi θ X ≤ n60c_K θ₁ := by
  unfold n60c_phi n60c_K
  have h := n60c_one_sub_psi_ge θ hX
  have : Real.log ((1 + Real.cos θ₁) / 2) ≤ Real.log (1 - n60c_psi θ X) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

lemma n60c_K_nonneg (θ₁ : ℝ) : 0 ≤ n60c_K θ₁ := by
  unfold n60c_K
  have := Real.cos_le_one θ₁
  have := Real.neg_one_le_cos θ₁
  have : Real.log ((1 + Real.cos θ₁) / 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

/-- `φ_θ` increases from `X` to `Y` when `0 < X ≤ Y` and `XY ≤ 1`. -/
lemma n60c_phi_mono {θ : ℝ} (hc : -1 < Real.cos θ) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y)
    (h1 : X * Y ≤ 1) : n60c_phi θ X ≤ n60c_phi θ Y := by
  unfold n60c_phi
  have hY : 0 < Y := lt_of_lt_of_le hX hXY
  have hps : n60c_psi θ X ≤ n60c_psi θ Y := by
    unfold n60c_psi
    have := Real.cos_le_one θ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_nonneg (sub_nonneg.2 hXY) (sub_nonneg.2 h1)
    have key : X * (1 + Y) ^ 2 ≤ Y * (1 + X) ^ 2 := by nlinarith
    have h0 : (0 : ℝ) ≤ 2 * (1 - Real.cos θ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left key h0]
  have := Real.log_le_log (n60c_one_sub_psi_pos hc hY.le) (by linarith : 1 - n60c_psi θ Y ≤
    1 - n60c_psi θ X)
  linarith

/-- `|1 + Xe^{iθ}| = (1 + X)·e^{−φ_θ(X)}`. -/
lemma n60c_norm_one_add {θ : ℝ} (hc : -1 < Real.cos θ) {x : ℝ} (hx : 0 ≤ x) :
    ‖1 + (x : ℂ) * cexp (θ * I)‖ = (1 + x) * Real.exp (-n60c_phi θ x) := by
  have hz : ‖1 + (x : ℂ) * cexp (θ * I)‖ ^ 2 = 1 + 2 * x * Real.cos θ + x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hp := n60c_one_sub_psi_pos hc hx
  have hr : ((1 + x) * Real.exp (-n60c_phi θ x)) ^ 2 = 1 + 2 * x * Real.cos θ + x ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, n60c_phi]
    rw [show ((2 : ℕ) : ℝ) * -(-(1 / 2) * Real.log (1 - n60c_psi θ x)) =
      Real.log (1 - n60c_psi θ x) by push_cast; ring, Real.exp_log hp, n60c_psi]
    field_simp
    ring
  rw [← hr] at hz
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hz

/-! ### The primitive `F(Y) = Re(Li₂(−Ye^{iθ}) − Li₂(−Y))` of `φ_θ(Y)/Y` -/

/-- `F(Y) = Re(Li₂(−Ye^{iθ}) − Li₂(−Y))`. -/
def n60c_F (θ Y : ℝ) : ℝ := (Li2c (-(Y : ℂ) * cexp (θ * I)) - Li2c (-(Y : ℂ))).re

/-- The derivative of `F` (as a complex expression). -/
def n60c_dF (θ Y : ℝ) : ℝ :=
  (fL (-(Y : ℂ) * cexp (θ * I)) * (-cexp (θ * I)) - fL (-(Y : ℂ)) * (-1)).re

lemma n60c_mem_Uslit {θ : ℝ} (hθ : |θ| < π) {Y : ℝ} (hY : 0 ≤ Y) :
    -(Y : ℂ) * cexp (θ * I) ∈ Uslit := by
  rw [mem_Ud]
  by_cases h0 : θ = 0
  · left; subst h0; simp; linarith
  · by_cases hY0 : Y = 0
    · left; simp [hY0]
    · right
      have hs : Real.sin θ ≠ 0 := by
        rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le θ])
          (by linarith [le_abs_self θ])]
        exact h0
      simp only [neg_mul, neg_im, mul_im, ofReal_re, exp_ofReal_mul_I_im, ofReal_im,
        exp_ofReal_mul_I_re, zero_mul, add_zero, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      exact ⟨hY0, hs⟩

lemma n60c_mem_Uslit_neg {Y : ℝ} (hY : 0 ≤ Y) : -(Y : ℂ) ∈ Uslit :=
  mem_Ud.2 (Or.inl (by simp; linarith))

lemma n60c_hasDerivAt_F {θ : ℝ} (hθ : |θ| < π) {Y : ℝ} (hY : 0 ≤ Y) :
    HasDerivAt (n60c_F θ) (n60c_dF θ Y) Y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y : ℂ) * cexp (θ * I)) (-cexp (θ * I)) Y := by
    have := ((hasDerivAt_id Y).ofReal_comp).neg.mul_const (cexp (θ * I))
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1) Y := by
    simpa using ((hasDerivAt_id Y).ofReal_comp).const_mul (-1 : ℂ)
  have hA := (hasDerivAt_Li2c (n60c_mem_Uslit hθ hY)).comp Y h1
  have hB := (hasDerivAt_Li2c (n60c_mem_Uslit_neg hY)).comp Y h2
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt Y (hA.sub hB)

lemma n60c_dF_eq {θ : ℝ} (hc : -1 < Real.cos θ) {Y : ℝ} (hY : 0 < Y) :
    n60c_dF θ Y = n60c_phi θ Y / Y := by
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have he : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have e : (fL (-(Y : ℂ) * cexp (θ * I)) * (-cexp (θ * I)) - fL (-(Y : ℂ)) * (-1)) =
      (Complex.log (1 + (Y : ℂ)) - Complex.log (1 + (Y : ℂ) * cexp (θ * I))) / (Y : ℂ) := by
    rw [fL_eq (by simp [hY0, he]), fL_eq (by simp [hY0])]
    simp only [sub_neg_eq_add, neg_mul]
    field_simp
    ring
  rw [n60c_dF, e, Complex.div_ofReal_re, Complex.sub_re, Complex.log_re, Complex.log_re,
    n60c_norm_one_add hc hY.le,
    show (1 + (Y : ℂ)) = ((1 + Y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.log_mul (by linarith) (Real.exp_pos _).ne',
    Real.log_exp]
  ring

lemma n60c_F_zero (θ : ℝ) : n60c_F θ 0 = 0 := by simp [n60c_F, Li2c_zero]

lemma n60c_re_Li2c_exp {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) :
    (Li2c (cexp (x * I))).re = π ^ 2 / 6 - x * (2 * π - x) / 4 := by
  rw [Li2c_eq_Li2 (by rw [Complex.norm_exp_ofReal_mul_I]) (exp_ne_one h0 h2), Li2_exp]
  simpa using Cc2_eq h0.le h2.le

/-- `F(1) = ∫₀¹ φ_θ(X) dX/X = θ²/4`. -/
lemma n60c_F_one {θ : ℝ} (hθ : |θ| < π) : n60c_F θ 1 = θ ^ 2 / 4 := by
  have h1 : -((1 : ℝ) : ℂ) * cexp (θ * I) = cexp (((θ + π : ℝ) : ℂ) * I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have h2 : -((1 : ℝ) : ℂ) = cexp ((π : ℂ) * I) := by simp [Complex.exp_pi_mul_I]
  have hl := neg_abs_le θ
  have hu := le_abs_self θ
  rw [n60c_F, h1, h2, Complex.sub_re, n60c_re_Li2c_exp (by linarith) (by linarith),
    n60c_re_Li2c_exp Real.pi_pos (by linarith [Real.pi_pos])]
  ring

lemma n60c_F_mono {θ : ℝ} (hθ : |θ| < π) (hc : -1 < Real.cos θ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : n60c_F θ a ≤ n60c_F θ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (n60c_F θ) (n60c_dF θ) hlt
    (fun x hx ↦ (n60c_hasDerivAt_F hθ (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ n60c_hasDerivAt_F hθ (by linarith [hx.1]))
  have hc0 : 0 < c := by linarith [hc1.1]
  have hd : 0 ≤ n60c_dF θ c := by
    rw [n60c_dF_eq hc hc0]; exact div_nonneg (n60c_phi_nonneg θ hc0.le) hc0.le
  rw [hc2] at hd
  have := (div_nonneg_iff.1 hd)
  rcases this with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · linarith

/-- `G(y) = F(e^{−y})` has derivative `−φ_θ(e^{−y})`. -/
lemma n60c_hasDerivAt_G {θ : ℝ} (hθ : |θ| < π) (hc : -1 < Real.cos θ) (y : ℝ) :
    HasDerivAt (fun y ↦ n60c_F θ (Real.exp (-y))) (-n60c_phi θ (Real.exp (-y))) y := by
  have h := (n60c_hasDerivAt_F hθ (Real.exp_pos (-y)).le).comp y
    ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))
  refine h.congr_deriv ?_
  rw [n60c_dF_eq hc (Real.exp_pos _)]
  field_simp

/-- `t·Σ_{j=1}^n φ_θ(e^{−t(σ+j)}) ≤ θ²/4 + tK/2` for `σ ≥ −½`, `|θ| ≤ θ₁ < π`. -/
lemma n60c_sum_phi_le {θ θ₁ t σ : ℝ} (hθ₁ : θ₁ < π) (hθ : |θ| ≤ θ₁) (ht : 0 < t)
    (hσ : -1 / 2 ≤ σ) (n : ℕ) :
    t * ∑ i ∈ range n, n60c_phi θ (Real.exp (-(t * (σ + (i + 1))))) ≤
      θ ^ 2 / 4 + t * n60c_K θ₁ / 2 := by
  have hθπ : |θ| < π := lt_of_le_of_lt hθ hθ₁
  have h0θ₁ : 0 ≤ θ₁ := (abs_nonneg θ).trans hθ
  have hc1 : -1 < Real.cos θ₁ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0θ₁ le_rfl hθ₁; rwa [Real.cos_pi] at this
  have hcθ : Real.cos θ₁ ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hθ₁.le hθ
  have hc : -1 < Real.cos θ := by linarith
  set x : ℕ → ℝ := fun i ↦ Real.exp (-(t * (σ + i))) with hx
  have hG := n60c_hasDerivAt_G hθπ hc
  have step : ∀ i : ℕ, t * n60c_phi θ (Real.exp (-(t * (σ + (i + 1))))) ≤
      n60c_F θ (x i) - n60c_F θ (x (i + 1)) := by
    intro i
    have hab : t * (σ + i) < t * (σ + (i + 1)) := by nlinarith
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun y ↦ n60c_F θ (Real.exp (-y)))
      (fun y ↦ -n60c_phi θ (Real.exp (-y))) hab
      (fun y _ ↦ (hG y).continuousAt.continuousWithinAt) (fun y _ ↦ hG y)
    have e : n60c_F θ (x i) - n60c_F θ (x (i + 1)) = t * n60c_phi θ (Real.exp (-c)) := by
      have e2 : t * (σ + (i + 1)) - t * (σ + i) = t := by ring
      rw [e2] at hc2
      simp only [hx]; push_cast
      field_simp at hc2
      linarith
    rw [e]
    refine mul_le_mul_of_nonneg_left (n60c_phi_mono hc (Real.exp_pos _) ?_ ?_) ht.le
    · exact Real.exp_le_exp.2 (by linarith [hc1.2])
    · rw [← Real.exp_add, Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ t * (2 * σ + 2 * i + 1) := by
        have : (0 : ℝ) ≤ 2 * σ + 2 * i + 1 := by
          have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith
        positivity
      nlinarith [hc1.1]
  have htel : t * ∑ i ∈ range n, n60c_phi θ (Real.exp (-(t * (σ + (i + 1))))) ≤
      n60c_F θ (x 0) - n60c_F θ (x n) := by
    rw [← Finset.sum_range_sub' (fun i ↦ n60c_F θ (x i)), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ step i
  have hxn : 0 ≤ n60c_F θ (x n) := by
    rw [← n60c_F_zero θ]; exact n60c_F_mono hθπ hc le_rfl (Real.exp_pos _).le
  have hx0 : n60c_F θ (x 0) ≤ θ ^ 2 / 4 + t * n60c_K θ₁ / 2 := by
    have hK := n60c_K_nonneg θ₁
    simp only [hx, Nat.cast_zero, add_zero]
    rcases le_or_gt 0 σ with hσ0 | hσ0
    · have : Real.exp (-(t * σ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have := n60c_F_mono hθπ hc (Real.exp_pos _).le this
      rw [n60c_F_one hθπ] at this
      nlinarith
    · have hab : t * σ < 0 := by nlinarith
      obtain ⟨c, -, hc2⟩ := exists_hasDerivAt_eq_slope (fun y ↦ n60c_F θ (Real.exp (-y)))
        (fun y ↦ -n60c_phi θ (Real.exp (-y))) hab
        (fun y _ ↦ (hG y).continuousAt.continuousWithinAt) (fun y _ ↦ hG y)
      simp only [neg_zero, Real.exp_zero, n60c_F_one hθπ] at hc2
      have hp := n60c_phi_le_K hc1 hcθ (Real.exp_pos (-c)).le
      have hp0 := n60c_phi_nonneg θ (Real.exp_pos (-c)).le
      have e : n60c_F θ (Real.exp (-(t * σ))) =
          θ ^ 2 / 4 + (-(t * σ)) * n60c_phi θ (Real.exp (-c)) := by
        field_simp at hc2
        linarith
      rw [e]
      have : -(t * σ) ≤ t / 2 := by nlinarith
      nlinarith
  linarith

/-! ### `B(u) = Li₂(−e^{−u}) + π²/12` and the bound for `log P(σ)` -/

/-- `B(u) = Li₂(−e^{−u}) + π²/12` (notation of v173/v176). -/
def n60c_B (u : ℝ) : ℝ := Li2R (-Real.exp (-u)) + π ^ 2 / 12

/-- `h(x) = log(1 + e^{−x})`, so `B′ = h`. -/
def n60c_h (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))

lemma n60c_Li2R_neg_one : Li2R (-1) = -(π ^ 2 / 12) := by
  have h := Li2R_dup (x := 1) (by norm_num)
  rw [one_pow, Li2R_one] at h; linarith

lemma n60c_B_zero : n60c_B 0 = 0 := by simp [n60c_B, n60c_Li2R_neg_one]

lemma n60c_hasDerivAt_B {u : ℝ} (hu : 0 < u) : HasDerivAt n60c_B (n60c_h u) u := by
  have hx : |-Real.exp (-u)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_lt_exp.2 (by linarith : -u < 0)).trans_eq Real.exp_zero
  have h1 : HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-u)) u := by
    convert ((hasDerivAt_neg u).exp).neg using 1; ring
  have h := ((hasDerivAt_Li2R hx).comp u h1).add_const (π ^ 2 / 12)
  refine h.congr_deriv ?_
  have h2 := mul_Li2d hx
  rw [show 1 - -Real.exp (-u) = 1 + Real.exp (-u) by ring] at h2
  rw [n60c_h]
  linear_combination -h2

lemma n60c_continuousOn_B : ContinuousOn n60c_B (Ici 0) := by
  refine (continuousOn_Li2R.comp (by fun_prop : Continuous fun u : ℝ ↦ -Real.exp (-u)).continuousOn
    fun u hu ↦ ?_).add continuousOn_const
  have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by simp at hu; linarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-u)]⟩

lemma n60c_h_antitone : Antitone n60c_h := fun a b hab ↦
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 (neg_le_neg hab)])

lemma n60c_h_pos (x : ℝ) : 0 < n60c_h x :=
  Real.log_pos (by linarith [Real.exp_pos (-x)])

lemma n60c_h_le_log_two {x : ℝ} (hx : 0 ≤ x) : n60c_h x ≤ Real.log 2 :=
  Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.2 (by linarith : -x ≤ 0)])

lemma n60c_B_data {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    (∀ x, x₀ < x → HasDerivAt n60c_B (n60c_h x) x) ∧ ContinuousOn n60c_B (Ici x₀) ∧
      AntitoneOn n60c_h (Ici x₀) :=
  ⟨fun x hx ↦ n60c_hasDerivAt_B (by linarith), n60c_continuousOn_B.mono fun x hx ↦
    le_trans hx₀ hx, n60c_h_antitone.antitoneOn _⟩

/-- `t·log P(σ)` for the finite product: `t·Σ_{j≤n} (h(tj) − h(t(σ+j))) ≤ B(u⁺) + t·log 2`. -/
lemma n60c_sum_h_le {t σ : ℝ} (ht : 0 < t) (n : ℕ) :
    t * ∑ i ∈ range n, (n60c_h (t * (i + 1)) - n60c_h (t * (σ + (i + 1)))) ≤
      n60c_B (max (t * σ) 0) + t * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases lt_or_ge σ 0 with hσ | hσ
  · have : ∑ i ∈ range n, (n60c_h (t * (i + 1)) - n60c_h (t * (σ + (i + 1)))) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have := n60c_h_antitone (show t * (σ + (i + 1)) ≤ t * (i + 1) by nlinarith)
      linarith
    rw [max_eq_right (by nlinarith), n60c_B_zero]
    nlinarith
  · obtain ⟨d0, c0, a0⟩ := n60c_B_data (le_refl (0 : ℝ))
    have h1 := antitoneDeriv_le_sum d0 c0 a0 ht n
    have hx1 : 0 ≤ t * (σ + 1) := by positivity
    obtain ⟨d1, c1, a1⟩ := n60c_B_data hx1
    have h2 := antitoneDeriv_sum_le d1 c1 a1 ht n
    have hσt : 0 ≤ t * σ := by positivity
    obtain ⟨d2, c2, a2⟩ := n60c_B_data hσt
    have h3 := (antitoneDeriv_step d2 c2 a2 le_rfl (show t * σ < t * (σ + 1) by nlinarith)).2
    have h4 : n60c_B (0 + n * t) ≤ n60c_B (t * (σ + 1) + n * t) := by
      have hn : 0 ≤ 0 + n * t := by positivity
      obtain ⟨d3, c3, a3⟩ := n60c_B_data hn
      have := (antitoneDeriv_step d3 c3 a3 le_rfl
        (show 0 + n * t < t * (σ + 1) + n * t by nlinarith)).1
      nlinarith [n60c_h_pos (t * (σ + 1) + n * t)]
    have e1 : ∑ i ∈ range n, n60c_h (0 + (i + 1) * t) = ∑ i ∈ range n, n60c_h (t * (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    have e2 : ∑ i ∈ range n, n60c_h (t * (σ + 1) + i * t) =
        ∑ i ∈ range n, n60c_h (t * (σ + (i + 1))) :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [e1, n60c_B_zero] at h1
    rw [e2] at h2
    have h5 := n60c_h_le_log_two hσt
    rw [max_eq_left hσt, Finset.sum_sub_distrib, mul_sub]
    have e3 : t * (σ + 1) - t * σ = t := by ring
    rw [e3] at h3
    nlinarith

/-! ### The finite products and Lemma P170 (b) -/

lemma n60c_cexp_split (t : ℝ) (s : ℂ) (j : ℝ) :
    cexp (-(t * (s + j))) =
      (Real.exp (-(t * (s.re + j))) : ℂ) * cexp ((-(t * s.im) : ℝ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im s]
  push_cast; ring

lemma n60c_num_eq (t : ℝ) (n : ℕ) :
    qPochhammer (-n57_q t) (n57_q t) n =
      ∏ i ∈ range n, (((1 + Real.exp (-(t * (i + 1)))) : ℝ) : ℂ) := by
  rw [qPochhammer]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [neg_mul, ← pow_succ', n57_q_pow]
  push_cast; ring_nf

lemma n60c_den_eq (t : ℝ) (s : ℂ) (n : ℕ) :
    qPochhammer (-cexp (-(t * (s + 1)))) (n57_q t) n =
      ∏ i ∈ range n, (1 + cexp (-(t * (s + ((i + 1 : ℝ) : ℂ))))) := by
  rw [qPochhammer]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [n57_q_pow, neg_mul, sub_neg_eq_add, ← Complex.exp_add]
  push_cast; ring_nf

/-- The finite product `‖Π_{j≤n} (1 + q^j)/(1 + q^{s+j})‖` as an exponential. -/
lemma n60c_norm_ratio {t : ℝ} {s : ℂ} (hc : -1 < Real.cos (-(t * s.im))) (n : ℕ) :
    ‖qPochhammer (-n57_q t) (n57_q t) n / qPochhammer (-cexp (-(t * (s + 1)))) (n57_q t) n‖ =
      Real.exp (∑ i ∈ range n, ((n60c_h (t * (i + 1)) - n60c_h (t * (s.re + (i + 1)))) +
        n60c_phi (-(t * s.im)) (Real.exp (-(t * (s.re + (i + 1))))))) := by
  rw [n60c_num_eq, n60c_den_eq, ← Finset.prod_div_distrib, norm_prod, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [n60c_cexp_split, norm_div, n60c_norm_one_add hc (Real.exp_pos _).le, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have e1 : 1 + Real.exp (-(t * (i + 1))) = Real.exp (n60c_h (t * (i + 1))) :=
    (Real.exp_log (by positivity)).symm
  have e2 : 1 + Real.exp (-(t * (s.re + ((i + 1 : ℝ))))) =
      Real.exp (n60c_h (t * (s.re + (i + 1)))) := by
    rw [n60c_h, Real.exp_log (by positivity)]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_sub]
  congr 1; ring

/-- The bound of (b) for the finite products `Π_{j≤n} (1 + q^j)/(1 + q^{s+j})`. -/
theorem n60c_ratio_bound {θ₁ : ℝ} (hθ₁ : θ₁ < π) {t : ℝ} (ht : 0 < t) {s : ℂ}
    (hσ : -1 / 2 ≤ s.re) (hθ : t * |s.im| ≤ θ₁) (n : ℕ) :
    ‖qPochhammer (-n57_q t) (n57_q t) n / qPochhammer (-cexp (-(t * (s + 1)))) (n57_q t) n‖ ≤
      2 * Real.exp (n60c_K θ₁ / 2) *
      Real.exp ((n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t) := by
  set θ := -(t * s.im) with hθdef
  have hθa : |θ| ≤ θ₁ := by rw [hθdef, abs_neg, abs_mul, abs_of_pos ht]; exact hθ
  have h0θ₁ : 0 ≤ θ₁ := (abs_nonneg θ).trans hθa
  have hc1 : -1 < Real.cos θ₁ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0θ₁ le_rfl hθ₁; rwa [Real.cos_pi] at this
  have hcθ : Real.cos θ₁ ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hθ₁.le hθa
  have hc : -1 < Real.cos θ := by linarith
  rw [n60c_norm_ratio hc, Finset.sum_add_distrib]
  have hA := n60c_sum_h_le (σ := s.re) ht n
  have hB := n60c_sum_phi_le hθ₁ hθa ht hσ n
  have hsq : θ ^ 2 = (t * s.im) ^ 2 := by rw [hθdef, neg_sq]
  rw [hsq] at hB
  set SA := ∑ i ∈ range n, (n60c_h (t * (i + 1)) - n60c_h (t * (s.re + (i + 1))))
  set SB := ∑ i ∈ range n, n60c_phi θ (Real.exp (-(t * (s.re + (i + 1)))))
  set BB := n60c_B (max (t * s.re) 0)
  have key : SA + SB ≤ Real.log 2 + n60c_K θ₁ / 2 + (BB + (t * s.im) ^ 2 / 4) / t := by
    have e : t * (Real.log 2 + n60c_K θ₁ / 2 + (BB + (t * s.im) ^ 2 / 4) / t) =
        t * Real.log 2 + t * n60c_K θ₁ / 2 + (BB + (t * s.im) ^ 2 / 4) := by
      field_simp
    have : t * (SA + SB) ≤ t * (Real.log 2 + n60c_K θ₁ / 2 + (BB + (t * s.im) ^ 2 / 4) / t) := by
      rw [e, mul_add]; linarith
    exact le_of_mul_le_mul_left this ht
  calc _ ≤ Real.exp (Real.log 2 + n60c_K θ₁ / 2 +
        (n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t) := Real.exp_le_exp.2 key
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos]

/-- **(b)** for all `t > 0`, with the explicit constant `2·e^{K(θ₁)/2}`. -/
theorem n60c_P_bound {θ₁ : ℝ} (hθ₁ : θ₁ < π) {t : ℝ} (ht : 0 < t) {s : ℂ} (hσ : -1 / 2 ≤ s.re)
    (hθ : t * |s.im| ≤ θ₁) :
    ‖n57_P t s‖ ≤ 2 * Real.exp (n60c_K θ₁ / 2) *
      Real.exp ((n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t) := by
  have hlim := (tendsto_qPochhammer_qPochhammerInf (-n57_q t) (n57_norm_q ht)).div
    (tendsto_qPochhammer_qPochhammerInf (-cexp (-(t * (s + 1)))) (n57_norm_q ht))
    (n57_den_ne_zero ht (by linarith))
  exact le_of_tendsto' hlim.norm fun n ↦ n60c_ratio_bound hθ₁ ht hσ hθ n

/-! ### Lemma P170 (c) -/

/-- `a(x) = 1/(eˣ + 1) = e^{−x}/(1 + e^{−x})`, so `q^j/(1 + q^j) = a(tj)`. -/
def n60c_a (x : ℝ) : ℝ := 1 / (Real.exp x + 1)

lemma n60c_hasDerivAt_negh (x : ℝ) : HasDerivAt (fun x ↦ -n60c_h x) (n60c_a x) x := by
  have h1 : HasDerivAt (fun x ↦ 1 + Real.exp (-x)) (Real.exp (-x) * -1) x :=
    ((hasDerivAt_neg x).exp).const_add 1
  have h2 := (h1.log (by positivity)).neg
  refine h2.congr_deriv ?_
  rw [n60c_a, Real.exp_neg]
  have := Real.exp_pos x
  field_simp

lemma n60c_a_antitone : Antitone n60c_a := fun a b hab ↦
  one_div_le_one_div_of_le (by positivity) (by linarith [Real.exp_le_exp.2 hab])

lemma n60c_a_nonneg (x : ℝ) : 0 ≤ n60c_a x := by unfold n60c_a; positivity

lemma n60c_a_le_exp (x : ℝ) : n60c_a x ≤ Real.exp (-x) := by
  rw [n60c_a, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos x) (by linarith)

lemma n60c_a_le_half {x : ℝ} (hx : 0 ≤ x) : n60c_a x ≤ 1 / 2 := by
  rw [n60c_a]
  exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp x])

lemma n60c_exp_pow (t : ℝ) (i : ℕ) : Real.exp (-(t * (i + 1))) = Real.exp (-t) ^ (i + 1) := by
  rw [← Real.exp_nat_mul]; push_cast; ring_nf

lemma n60c_summable_a {t : ℝ} (ht : 0 < t) : Summable fun i : ℕ ↦ n60c_a (t * (i + 1)) := by
  have hg : Summable fun i : ℕ ↦ Real.exp (-t) ^ (i + 1) := by
    simp_rw [pow_succ]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      ((Real.exp_lt_exp.2 (by linarith : -t < 0)).trans_eq Real.exp_zero)).mul_right _
  refine Summable.of_nonneg_of_le (fun i ↦ n60c_a_nonneg _) (fun i ↦ ?_) hg
  rw [← n60c_exp_pow]; exact n60c_a_le_exp _

lemma n60c_h_ge {t : ℝ} : Real.log 2 - t / 2 ≤ n60c_h t := by
  have e : Real.exp (-t) = Real.exp (-t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h : 2 * Real.exp (-t / 2) ≤ 1 + Real.exp (-t) := by
    rw [e]; nlinarith [sq_nonneg (1 - Real.exp (-t / 2))]
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
  rw [n60c_h]; linarith

/-- `log 2 − t/2 ≤ t·Σ_{j≥1} q^j/(1 + q^j) ≤ log 2`. -/
lemma n60c_tsum_a_bounds {t : ℝ} (ht : 0 < t) :
    Real.log 2 - t / 2 ≤ t * ∑' i : ℕ, n60c_a (t * (i + 1)) ∧
      t * ∑' i : ℕ, n60c_a (t * (i + 1)) ≤ Real.log 2 := by
  have hd : ∀ x₀ : ℝ, ∀ x, x₀ < x → HasDerivAt (fun x ↦ -n60c_h x) (n60c_a x) x :=
    fun _ x _ ↦ n60c_hasDerivAt_negh x
  have hc : ∀ x₀ : ℝ, ContinuousOn (fun x ↦ -n60c_h x) (Ici x₀) := fun x₀ ↦
    (fun x _ ↦ (n60c_hasDerivAt_negh x).continuousAt.continuousWithinAt)
  have hs := n60c_summable_a ht
  have h0 : n60c_h 0 = Real.log 2 := by rw [n60c_h]; norm_num
  constructor
  · -- lower bound, via the limit `h(t + nt) → 0`
    have hlow : ∀ n : ℕ, n60c_h t - n60c_h (t + n * t) ≤ t * ∑' i : ℕ, n60c_a (t * (i + 1)) := by
      intro n
      have h := antitoneDeriv_sum_le (hd t) (hc t) (n60c_a_antitone.antitoneOn _) ht n
      have e : ∑ i ∈ range n, n60c_a (t + i * t) = ∑ i ∈ range n, n60c_a (t * (i + 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring_nf
      rw [e] at h
      have := hs.sum_le_tsum (range n) fun i _ ↦ n60c_a_nonneg _
      nlinarith
    have hlim : Tendsto (fun n : ℕ ↦ n60c_h t - n60c_h (t + n * t)) atTop (𝓝 (n60c_h t - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Tendsto (fun n : ℕ ↦ t + n * t) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
      have h2 : Tendsto (fun x : ℝ ↦ n60c_h x) atTop (𝓝 0) := by
        have h3 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
        have h4 := (Real.continuousAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).tendsto.comp h3
        simpa [n60c_h, Function.comp_def] using h4
      exact h2.comp h1
    have := le_of_tendsto' hlim hlow
    linarith [n60c_h_ge (t := t)]
  · refine (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_range_le (fun i ↦ n60c_a_nonneg _)
      (c := Real.log 2 / t) fun n ↦ ?_) ht.le).trans_eq (by field_simp)
    have h := antitoneDeriv_le_sum (hd 0) (hc 0) (n60c_a_antitone.antitoneOn _) ht n
    have e : ∑ i ∈ range n, n60c_a (0 + (i + 1) * t) = ∑ i ∈ range n, n60c_a (t * (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [e, h0] at h
    rw [le_div_iff₀ ht]
    nlinarith [n60c_h_pos (0 + n * t)]

/-- `1 + q^{s+j} = (1 + q^j)(1 + w_j)` with `w_j = a(tj)(q^s − 1)`. -/
lemma n60c_factor (t : ℝ) (s : ℂ) (i : ℕ) :
    1 + cexp (-(t * (s + ((i + 1 : ℝ) : ℂ)))) = ((1 + Real.exp (-(t * (i + 1))) : ℝ) : ℂ) *
      (1 + (n60c_a (t * (i + 1)) : ℂ) * (cexp (-(t * s)) - 1)) := by
  have e : cexp (-(t * (s + ((i + 1 : ℝ) : ℂ)))) =
      cexp (-(t * s)) * ((Real.exp (t * (i + 1)))⁻¹ : ℝ) := by
    rw [← Real.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, n60c_a, Real.exp_neg]
  have hE := Real.exp_pos (t * (i + 1))
  generalize Real.exp (t * (i + 1)) = E at hE ⊢
  generalize cexp (-(t * s)) = c
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hE1 : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : E + 1 ≠ 0)
  push_cast
  field_simp
  ring

/-- **(c)** with the explicit constant: for `‖s‖ ≤ S` and `2tS ≤ 1` there is a logarithm `L` of
`P(s)` (the sum `−Σ_j Log(1 + w_j)`) with `|L − s·log 2| ≤ (S + 3S²)·t`. -/
theorem n60c_P_log {S t : ℝ} (hS : 0 < S) (ht : 0 < t) (htS : 2 * t * S ≤ 1) {s : ℂ}
    (hs : ‖s‖ ≤ S) :
    ∃ L : ℂ, cexp L = n57_P t s ∧ ‖L - s * Real.log 2‖ ≤ (S + 3 * S ^ 2) * t := by
  set d := cexp (-(t * s)) - 1 with hd_def
  have hts : ‖(-(t * s) : ℂ)‖ ≤ t * S := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hs ht.le
  have htS1 : t * S ≤ 1 := by nlinarith
  have hd : ‖d‖ ≤ 2 * (t * S) :=
    (norm_exp_sub_one_le (hts.trans htS1)).trans (by linarith)
  have hd2 : ‖d + t * s‖ ≤ (t * S) ^ 2 := by
    have h := norm_exp_sub_one_sub_id_le (hts.trans htS1)
    rw [show d + t * s = cexp (-(t * s)) - 1 - -(t * s) by rw [hd_def]; ring]
    exact h.trans (pow_le_pow_left₀ (norm_nonneg _) hts 2)
  set A := ∑' i : ℕ, n60c_a (t * (i + 1)) with hA_def
  obtain ⟨hA1, hA2⟩ := n60c_tsum_a_bounds ht
  have hsa := n60c_summable_a ht
  set w : ℕ → ℂ := fun i ↦ (n60c_a (t * (i + 1)) : ℂ) * d with hw_def
  have hwn : ∀ i, ‖w i‖ = n60c_a (t * (i + 1)) * ‖d‖ := fun i ↦ by
    rw [hw_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (n60c_a_nonneg _)]
  have hw1 : ∀ i, ‖w i‖ ≤ 1 / 2 := fun i ↦ by
    rw [hwn]
    have := n60c_a_le_half (show 0 ≤ t * (i + 1) by positivity)
    have := n60c_a_nonneg (t * (i + 1))
    nlinarith [norm_nonneg d]
  set ρ := Real.exp (-(2 * t)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := (Real.exp_lt_exp.2 (by linarith : -(2 * t) < 0)).trans_eq Real.exp_zero
  have hw2 : ∀ i, ‖w i‖ ^ 2 ≤ ‖d‖ ^ 2 * ρ ^ (i + 1) := fun i ↦ by
    rw [hwn, mul_pow, mul_comm]
    have h1 := n60c_a_le_exp (t * (i + 1))
    have h2 : Real.exp (-(t * (i + 1))) ^ 2 = ρ ^ (i + 1) := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [← h2]
    gcongr
    exact n60c_a_nonneg _
  set r : ℕ → ℂ := fun i ↦ Complex.log (1 + w i) - w i with hr_def
  have hr : ∀ i, ‖r i‖ ≤ ‖d‖ ^ 2 * ρ ^ (i + 1) := fun i ↦ by
    have h := Complex.norm_log_one_add_sub_self_le (z := w i) (by linarith [hw1 i])
    have h1 : (1 - ‖w i‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hw1 i]) two_pos]; linarith [hw1 i]
    refine (h.trans ?_).trans (hw2 i)
    calc ‖w i‖ ^ 2 * (1 - ‖w i‖)⁻¹ / 2 ≤ ‖w i‖ ^ 2 * 2 / 2 := by gcongr
      _ = _ := by ring
  have hgeo : HasSum (fun i : ℕ ↦ ‖d‖ ^ 2 * ρ ^ (i + 1)) (‖d‖ ^ 2 * (ρ * (1 - ρ)⁻¹)) := by
    have := ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left ρ).mul_left (‖d‖ ^ 2)
    simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using this
  have hrs : Summable r := Summable.of_norm_bounded hgeo.summable hr
  have hwsum : HasSum w ((A : ℂ) * d) := by
    have := (Complex.hasSum_ofReal.2 hsa.hasSum).mul_right d
    simpa [hw_def] using this
  set L : ℂ := -((A : ℂ) * d) - ∑' i, r i with hL_def
  have hLsum : HasSum (fun i ↦ -Complex.log (1 + w i)) L := by
    have := (hwsum.add hrs.hasSum).neg
    rw [hL_def, show -((A : ℂ) * d) - ∑' i, r i = -((A : ℂ) * d + ∑' i, r i) by ring]
    refine this.congr_fun ?_
    intro i; simp [hr_def]
  have hw0 : ∀ i, 1 + w i ≠ 0 := fun i h ↦ by
    have : ‖w i‖ = 1 := by rw [show w i = -1 by linear_combination h]; simp
    linarith [hw1 i]
  have hnum_ne : ∀ i : ℕ, (((1 + Real.exp (-(t * (i + 1)))) : ℝ) : ℂ) ≠ 0 := fun i ↦ by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp (-(t * (i + 1)))).ne'
  -- the denominator `(−q^{s+1}; q)_∞` does not vanish
  have hden : qPochhammerInf (-cexp (-(t * (s + 1)))) (n57_q t) ≠ 0 := by
    refine qPochhammerInf_ne_zero _ (n57_norm_q ht) fun i h ↦ ?_
    have e : -cexp (-(t * (s + 1))) * n57_q t ^ i = -cexp (-(t * (s + ((i + 1 : ℝ) : ℂ)))) := by
      rw [n57_q_pow, neg_mul, ← Complex.exp_add]; push_cast; ring_nf
    rw [e] at h
    have h2 : 1 + cexp (-(t * (s + ((i + 1 : ℝ) : ℂ)))) = 0 := by linear_combination -h
    rw [n60c_factor] at h2
    exact mul_ne_zero (hnum_ne i) (hw0 i) h2
  -- `e^{L_n}·den_n = num_n`
  have hfin : ∀ n : ℕ, cexp (∑ i ∈ range n, -Complex.log (1 + w i)) *
      qPochhammer (-cexp (-(t * (s + 1)))) (n57_q t) n = qPochhammer (-n57_q t) (n57_q t) n := by
    intro n
    rw [n60c_den_eq, n60c_num_eq, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [n60c_factor, Complex.exp_neg, Complex.exp_log (hw0 i)]
    field_simp [hw0 i]
    simp only [hw_def, hd_def]
    ring
  have hlim1 : Tendsto (fun n : ℕ ↦ cexp (∑ i ∈ range n, -Complex.log (1 + w i)) *
      qPochhammer (-cexp (-(t * (s + 1)))) (n57_q t) n) atTop
      (𝓝 (cexp L * qPochhammerInf (-cexp (-(t * (s + 1)))) (n57_q t))) :=
    ((Complex.continuous_exp.tendsto L).comp hLsum.tendsto_sum_nat).mul
      (tendsto_qPochhammer_qPochhammerInf _ (n57_norm_q ht))
  have hlim2 := tendsto_qPochhammer_qPochhammerInf (-n57_q t) (n57_norm_q ht)
  simp_rw [hfin] at hlim1
  have heq := tendsto_nhds_unique hlim1 hlim2
  refine ⟨L, ?_, ?_⟩
  · rw [n57_P, eq_div_iff hden, heq]
  · -- the bound
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [← hA_def] at hA1 hA2
    have hAb : |A - Real.log 2 / t| ≤ 1 / 2 := by
      have k1 : Real.log 2 / t ≤ A + 1 / 2 := by rw [div_le_iff₀ ht]; linarith
      have k2 : A ≤ Real.log 2 / t := by rw [le_div_iff₀ ht]; linarith
      rw [abs_le]; constructor <;> linarith
    have e1 : L - s * Real.log 2 = -(((A - Real.log 2 / t : ℝ) : ℂ) * d +
        (d + t * s) * ((Real.log 2 / t : ℝ) : ℂ)) - ∑' i, r i := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [hL_def]; push_cast; field_simp; ring
    have b1 : ‖((A - Real.log 2 / t : ℝ) : ℂ) * d‖ ≤ t * S := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg d, abs_nonneg (A - Real.log 2 / t)]
    have b2 : ‖(d + t * s) * ((Real.log 2 / t : ℝ) : ℂ)‖ ≤ t * S ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖d + t * s‖ * (Real.log 2 / t) ≤ (t * S) ^ 2 * (1 / t) := by
            gcongr
          _ = t * S ^ 2 := by field_simp
    have b3 : ‖∑' i, r i‖ ≤ 2 * t * S ^ 2 := by
      refine (norm_tsum_le_tsum_norm (hrs.norm)).trans ?_
      refine (hrs.norm.tsum_le_tsum hr hgeo.summable).trans ?_
      rw [hgeo.tsum_eq]
      have hq : ρ * (1 - ρ)⁻¹ ≤ 1 / (2 * t) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
        have : ρ * Real.exp (2 * t) = 1 := by rw [hρ, ← Real.exp_add]; simp
        nlinarith [Real.add_one_le_exp (2 * t)]
      calc ‖d‖ ^ 2 * (ρ * (1 - ρ)⁻¹) ≤ (2 * (t * S)) ^ 2 * (1 / (2 * t)) := by
            gcongr
          _ = 2 * t * S ^ 2 := by field_simp
    rw [e1]
    calc _ ≤ ‖((A - Real.log 2 / t : ℝ) : ℂ) * d + (d + t * s) * ((Real.log 2 / t : ℝ) : ℂ)‖ +
          ‖∑' i, r i‖ := (norm_sub_le _ _).trans_eq (by rw [norm_neg])
      _ ≤ _ := by
        have hn := norm_add_le (((A - Real.log 2 / t : ℝ) : ℂ) * d)
          ((d + t * s) * ((Real.log 2 / t : ℝ) : ℂ))
        linarith

/-! ### The tagged statements -/

/-- **Lemma P170 (b and c)** of v176: (b) for `s = σ + iτ` with `σ ≥ −½` and `θ = t|τ| ≤ θ₁ < π`:
`|P(s)| ≤ C·e^{(B(u⁺)+θ²/4)/t}`, `u = tσ`, `u⁺ = max(u, 0)`, with `C` depending on `θ₁` only;
(c) for `|s| ≤ S`: `log P(s) = s·log 2 + O(t)`, uniformly.

Scope: `q = e^{−t}`, `P = n57_P t` as in `n57_lemmaP170_ad`, `B(u) = Li₂(−e^{−u}) + π²/12` with
the series `Li2R` (`n60c_B`). (b) holds for every `t > 0` (not only small `t`), with
`C = 2e^{K/2}`, `K = −½·log((1 + cos θ₁)/2)` (`n60c_P_bound`). (c): "log P(s)" is encoded as some
`L` with `e^L = P(s)` (the text's series `−Σ_j Log(1 + q^j(q^s − 1)/(1 + q^j))`, `n60c_P_log`),
for `0 < t ≤ t₀`; the hypothesis `Re s ≥ −½` is not needed.

[formalises: v176 Lemma P170 (b and c)] -/
theorem n60_lemmaP170_bc :
    (∀ θ₁ : ℝ, θ₁ < π → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ s : ℂ, -1 / 2 ≤ s.re →
      t * |s.im| ≤ θ₁ →
        ‖n57_P t s‖ ≤ C * Real.exp ((n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t)) ∧
    (∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ s : ℂ,
      ‖s‖ ≤ S → ∃ L : ℂ, cexp L = n57_P t s ∧ ‖L - s * Real.log 2‖ ≤ C * t) := by
  refine ⟨fun θ₁ hθ₁ ↦ ⟨_, by positivity, fun t ht s hσ hθ ↦ n60c_P_bound hθ₁ ht hσ hθ⟩,
    fun S hS ↦ ⟨S + 3 * S ^ 2, 1 / (2 * S), by positivity, by positivity,
      fun t ht ht0 s hs ↦ n60c_P_log hS ht ?_ hs⟩⟩
  rw [le_div_iff₀ (by positivity)] at ht0
  linarith

/-- **Lemma P170** of v176: (a) `P(s) = (−q; q)_∞/(−q^{s+1}; q)_∞` is analytic in `Re s > −1`;
(b) `|P(s)| ≤ C·e^{(B(u⁺)+θ²/4)/t}` for `σ ≥ −½`, `θ = t|τ| ≤ θ₁ < π`, `C = C(θ₁)`;
(c) `log P(s) = s·log 2 + O(t)` uniformly for `|s| ≤ S`;
(d) `½∫_ℝ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r)` for `r > 0`.

Scope: the conjunction of `n57_lemmaP170_ad` ((a), (d)) and `n60_lemmaP170_bc` ((b), (c)); see
their Scope lines (`q = e^{−t}`, (b) for all `t > 0` with an explicit `C`, (c) with `e^L = P(s)`
for the logarithm and without the hypothesis `Re s ≥ −½`).

[formalises: v176 Lemma P170] -/
theorem n60_lemmaP170 :
    (∀ t : ℝ, 0 < t → AnalyticOnNhd ℂ (n57_P t) {s : ℂ | -1 < s.re}) ∧
    (∀ θ₁ : ℝ, θ₁ < π → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ s : ℂ, -1 / 2 ≤ s.re →
      t * |s.im| ≤ θ₁ →
        ‖n57_P t s‖ ≤ C * Real.exp ((n60c_B (max (t * s.re) 0) + (t * s.im) ^ 2 / 4) / t)) ∧
    (∀ S : ℝ, 0 < S → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ s : ℂ,
      ‖s‖ ≤ S → ∃ L : ℂ, cexp L = n57_P t s ∧ ‖L - s * Real.log 2‖ ≤ C * t) ∧
    (∀ r : ℝ, 0 < r →
      (1 / 2 : ℂ) * ∫ τ : ℝ, (r : ℂ) ^ (-(1 / 2 : ℂ) + I * τ) / Complex.cosh (π * τ) =
        1 / (1 + r)) :=
  ⟨n57_lemmaP170_ad.1, n60_lemmaP170_bc.1, n60_lemmaP170_bc.2, n57_lemmaP170_ad.2⟩

end MockTheta.N60
