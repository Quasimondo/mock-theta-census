module

public import MockTheta.Theorem111
public import QSeries.Modular.ThetaMixed
public import QSeries.Analytic.LaurentEvalInv
import Mathlib.Tactic

/-!
# v104 Corollary 8: `𝒜*`, `ℬ*` are modular functions

By `corollary8_products` (v104 Corollary 8, table and products), in `ℂ⸨X⸩` with `Q = X`,

  `(Q)∞²·Y = Q^{k₁} T_{a₁} N(r₁, s₁) − Q^{k₂} T_{a₂} N(r₂, s₂)`

for each of the eight series `Y = 𝒜*, ℬ*` (`F₁, F₃`, `ℓ = 1, 2`), with
`T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a})`,
`N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs})`. Here:

* **the link** (`m2_link`): each `Y` converges absolutely at `q = e^{2πiτ}`, `Im τ > 0`, and its
  sum is `(q^{k₁} T N − q^{k₂} T' N')(q) / (q; q)_∞²` with the theta series evaluated at `q`
  (`QSeries.Analytic.LEv`, with Euler's expansion of `1/(q; q)_∞`);
* **theta functions** (`m2_two_eq`): `Σ_n (q^{An²+Bn} − q^{An²+Cn+k}) = q^{−B²/(4A)} W(2Aτ)`
  with `W` a combination of two `Θ_{(α, −1/2)}`, `α = B/(2A) − 1/2 ∈ (1/210)ℤ`;
  `(q; q)_∞ = q^{−1/24} η(τ)`. So `q^c Y = G := (W W' − W'' W''')/η²` with the theta factors
  at `30τ` and `70τ` (`m2_G_eq`), for an explicit `c ∈ ℚ`;
* **modularity of `G`** (`m2_G_modFn`): `G` is holomorphic on `ℍ`; for `γ ∈ Γ(N₀)`,
  `N₀ = 2·210³`, `G(γτ) = ζ_γ G(τ)` with `ζ_γ²⁴ = 1` (one multiplier per scaling,
  `QSeries.Modular.exists_thetaChar_scaled_Gamma`, and `η² ↦ κ²(cτ + d)η²`); so `G²⁴` is
  invariant under `Γ(N₀)` and `G` under a subgroup of finite index of `Γ(N₀)`; `G(γτ)` grows at
  most like `e^{π Im τ/6}` at every cusp.

The multipliers `ζ_γ` are not computed: they are products of the 8th roots of unity of the theta
multiplier at the scalings `30`, `70` and of the `η` multiplier, and showing that they are `1` on
a congruence subgroup needs the quadratic characters `(30/d)`, `(70/d)` of the theta
multiplier (Jacobi symbols), which are not formalised. So the subgroup of finite index is not
shown to be a congruence subgroup.
-/

@[expose] public section

open Complex Finset Filter WithZero
open QSeries.Modular QSeries.Analytic
open UpperHalfPlane hiding I
open scoped Real MatrixGroups QTheory LaurentSeries

noncomputable section

namespace MockTheta.M2

open Theorem31 PropN V107 V104

/-! ## Exponents -/

lemma m2_growth {A B k : ℤ} (hA : 15 ≤ A) (hB : |B| ≤ 50) (hk : 0 ≤ k) (n : ℤ) :
    |n| ≤ A * n ^ 2 + B * n + k + 50 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hB
  rcases le_total 0 n with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sq_nonneg n), mul_nonneg (by linarith : 0 ≤ B + 50) h,
      sq_nonneg (30 * n - 51)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (sub_nonneg.2 hA) (sq_nonneg n),
      mul_nonneg (by linarith : 0 ≤ 50 - B) (by linarith : 0 ≤ -n), sq_nonneg (30 * n + 51)]

lemma m2_nonneg {A B k : ℤ} (hA : 0 ≤ A) (h1 : |B| ≤ A + k) (h2 : |B| ≤ 2 * A) (hk : 0 ≤ k)
    (n : ℤ) : 0 ≤ A * n ^ 2 + B * n + k := by
  obtain ⟨b1, b2⟩ := abs_le.mp h1
  obtain ⟨c1, c2⟩ := abs_le.mp h2
  rcases lt_trichotomy n 0 with h | rfl | h
  · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | h'
    · nlinarith
    · nlinarith [mul_nonneg hA (mul_nonneg (by linarith : (0 : ℤ) ≤ -n)
        (by linarith : (0 : ℤ) ≤ -n - 2)), mul_nonneg (by linarith : 0 ≤ 2 * A - B)
        (by linarith : (0 : ℤ) ≤ -n)]
  · simpa using hk
  · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | h'
    · nlinarith
    · nlinarith [mul_nonneg hA (mul_nonneg (by linarith : (0 : ℤ) ≤ n)
        (by linarith : (0 : ℤ) ≤ n - 2)), mul_nonneg (by linarith : 0 ≤ 2 * A + B)
        (by linarith : (0 : ℤ) ≤ n)]

/-! ## Formal theta series evaluated at `Q` -/

lemma m2_summable_pp (e : ℤ → ℤ) (C : ℤ) (h : ∀ n, |n| ≤ e n + C) :
    Summable (fun n : ℤ ↦ (pp : ℂ⸨X⸩) ^ e n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {n : ℤ | e n < D}.Finite := by
    refine (Set.finite_Icc (-(D + C)) (D + C)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨h1, h2⟩ := abs_le.mp (show |n| ≤ D + C by linarith [h n])
    exact ⟨h1, h2⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_lt] at hn
  rw [V61.v_pp_zpow, exp_le_exp]
  omega

lemma m2_lev_pp (Q : ℂ) {e : ℤ} (he : 0 ≤ e) :
    LEv ((pp : ℂ⸨X⸩) ^ e) Q (Q ^ e) (‖Q‖ ^ e) := by
  lift e to ℕ using he
  simp only [zpow_natCast]
  exact LEv.X_pow Q e

lemma m2_summable_norm_zpow {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (e : ℤ → ℤ) (C : ℤ)
    (h : ∀ n, |n| ≤ e n + C) : Summable (fun n : ℤ ↦ ‖Q‖ ^ e n) := by
  set r := ‖Q‖
  have hr0 : 0 < r := norm_pos_iff.2 hQ0
  have hg : Summable (fun n : ℤ ↦ r ^ (-C) * r ^ n.natAbs) := by
    refine Summable.mul_left _ ?_
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_of_lt_one hr0.le hQ
    · simpa using summable_geometric_of_lt_one hr0.le hQ
  refine hg.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rw [← zpow_natCast, ← zpow_add₀ hr0.ne']
  refine zpow_le_zpow_right_of_le_one₀ hr0 hQ.le ?_
  have := h n
  rw [Int.natCast_natAbs]
  linarith

/-- The value at `Q` of `Σ_n (X^{e₁(n)} − X^{e₂(n)})`. -/
lemma m2_lev_two {e₁ e₂ : ℤ → ℤ} (h₁ : ∀ n, 0 ≤ e₁ n) (h₂ : ∀ n, 0 ≤ e₂ n) {C : ℤ}
    (g₁ : ∀ n, |n| ≤ e₁ n + C) (g₂ : ∀ n, |n| ≤ e₂ n + C) {Q : ℂ} (hQ0 : Q ≠ 0)
    (hQ : ‖Q‖ < 1) : ∃ B, LEv (∑' n : ℤ, ((pp : ℂ⸨X⸩) ^ e₁ n - pp ^ e₂ n)) Q
      (∑' n : ℤ, (Q ^ e₁ n - Q ^ e₂ n)) B := by
  have hs := ((m2_summable_pp e₁ C g₁).sub (m2_summable_pp e₂ C g₂)).hasSum
  have hl : ∀ n, LEv ((pp : ℂ⸨X⸩) ^ e₁ n - pp ^ e₂ n) Q (Q ^ e₁ n - Q ^ e₂ n)
      (‖Q‖ ^ e₁ n + ‖Q‖ ^ e₂ n) := fun n ↦ (m2_lev_pp Q (h₁ n)).sub (m2_lev_pp Q (h₂ n))
  have hB := (m2_summable_norm_zpow hQ0 hQ e₁ C g₁).add (m2_summable_norm_zpow hQ0 hQ e₂ C g₂)
  obtain ⟨h1, -, -⟩ := LEv.hasSum hs hl hB
  exact ⟨_, h1⟩

/-- `T_a` at `Q`: `Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a})`. -/
def m2_Tv (a : ℤ) (Q : ℂ) : ℂ :=
  ∑' n : ℤ, (Q ^ (15 * n ^ 2 + (5 - 3 * a) * n) - Q ^ (15 * n ^ 2 + (5 + 3 * a) * n + a))

/-- `N(r, s)` at `Q`: `Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs})`. -/
def m2_Nv (r s : ℤ) (Q : ℂ) : ℂ :=
  ∑' n : ℤ, (Q ^ (35 * n ^ 2 + (7 * r - 5 * s) * n) -
    Q ^ (35 * n ^ 2 + (7 * r + 5 * s) * n + r * s))

lemma m2_lev_Tser {a : ℤ} (ha : 1 ≤ a ∧ a ≤ 4) {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    ∃ B, LEv (Tser a : ℂ⸨X⸩) Q (m2_Tv a Q) B := by
  obtain ⟨h1, h2⟩ := ha
  have n1 : ∀ n : ℤ, 0 ≤ 15 * n ^ 2 + (5 - 3 * a) * n := fun n ↦ by
    have := m2_nonneg (A := 15) (B := 5 - 3 * a) (k := 0) (by norm_num)
      (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩) le_rfl n
    simpa using this
  have n2 : ∀ n : ℤ, 0 ≤ 15 * n ^ 2 + (5 + 3 * a) * n + a := fun n ↦
    m2_nonneg (by norm_num) (abs_le.mpr ⟨by omega, by omega⟩)
      (abs_le.mpr ⟨by omega, by omega⟩) (by omega) n
  have g1 : ∀ n : ℤ, |n| ≤ 15 * n ^ 2 + (5 - 3 * a) * n + 50 := fun n ↦ by
    have := m2_growth (A := 15) (B := 5 - 3 * a) (k := 0) (by norm_num)
      (abs_le.mpr ⟨by omega, by omega⟩) le_rfl n
    simpa using this
  have g2 : ∀ n : ℤ, |n| ≤ 15 * n ^ 2 + (5 + 3 * a) * n + a + 50 := fun n ↦
    m2_growth (by norm_num) (abs_le.mpr ⟨by omega, by omega⟩) (by omega) n
  exact m2_lev_two n1 n2 g1 g2 hQ0 hQ

lemma m2_lev_NRS {r s : ℤ} (hr : 1 ≤ r ∧ r ≤ 4) (hs : 1 ≤ s ∧ s ≤ 4) {Q : ℂ} (hQ0 : Q ≠ 0)
    (hQ : ‖Q‖ < 1) : ∃ B, LEv (NRS r s : ℂ⸨X⸩) Q (m2_Nv r s Q) B := by
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨h3, h4⟩ := hs
  have hrs : 0 ≤ r * s := by positivity
  have hrs' : 7 * r + 5 * s ≤ 35 + r * s := by nlinarith
  have n1 : ∀ n : ℤ, 0 ≤ 35 * n ^ 2 + (7 * r - 5 * s) * n := fun n ↦ by
    have := m2_nonneg (A := 35) (B := 7 * r - 5 * s) (k := 0) (by norm_num)
      (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩) le_rfl n
    simpa using this
  have n2 : ∀ n : ℤ, 0 ≤ 35 * n ^ 2 + (7 * r + 5 * s) * n + r * s := fun n ↦
    m2_nonneg (by norm_num) (abs_le.mpr ⟨by omega, hrs'⟩)
      (abs_le.mpr ⟨by omega, by omega⟩) hrs n
  have g1 : ∀ n : ℤ, |n| ≤ 35 * n ^ 2 + (7 * r - 5 * s) * n + 50 := fun n ↦ by
    have := m2_growth (A := 35) (B := 7 * r - 5 * s) (k := 0) (by norm_num)
      (abs_le.mpr ⟨by omega, by omega⟩) le_rfl n
    simpa using this
  have g2 : ∀ n : ℤ, |n| ≤ 35 * n ^ 2 + (7 * r + 5 * s) * n + r * s + 50 := fun n ↦
    m2_growth (by norm_num) (abs_le.mpr ⟨by omega, by omega⟩) hrs n
  exact m2_lev_two n1 n2 g1 g2 hQ0 hQ

/-- The value of `(q^{k₁} T N − q^{k₂} T' N')/(q; q)_∞²`. -/
def m2_Xv (k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ : ℤ) (Q : ℂ) : ℂ :=
  (Q ^ k₁ * m2_Tv a₁ Q * m2_Nv r₁ s₁ Q - Q ^ k₂ * m2_Tv a₂ Q * m2_Nv r₂ s₂ Q) /
    qPochhammerInf Q Q ^ 2

/-- **The link**: a Laurent series `Y` with `(Q)∞² Y = Q^{k₁} T N − Q^{k₂} T' N'` converges
absolutely at every `0 < ‖Q‖ < 1`, with sum `m2_Xv`. -/
theorem m2_link {Y : ℂ⸨X⸩} {k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ : ℤ} (hk₁ : -1 ≤ k₁) (hk₂ : -1 ≤ k₂)
    (ha₁ : 1 ≤ a₁ ∧ a₁ ≤ 4) (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 4) (hs₁ : 1 ≤ s₁ ∧ s₁ ≤ 4)
    (ha₂ : 1 ≤ a₂ ∧ a₂ ≤ 4) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 4) (hs₂ : 1 ≤ s₂ ∧ s₂ ≤ 4)
    (h : ((pp : ℂ⸨X⸩); pp)_∞ ^ 2 * Y =
      pp ^ k₁ * Tser a₁ * NRS r₁ s₁ - pp ^ k₂ * Tser a₂ * NRS r₂ s₂)
    {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    HasSum (fun k : ℤ ↦ Y.coeff k * Q ^ k) (m2_Xv k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ Q) ∧
      Summable (fun k : ℤ ↦ ‖Y.coeff k * Q ^ k‖) := by
  obtain ⟨BI, hI⟩ := LEv.inv_qPochhammerInf hQ
  obtain ⟨BT₁, hT₁⟩ := m2_lev_Tser ha₁ hQ0 hQ
  obtain ⟨BT₂, hT₂⟩ := m2_lev_Tser ha₂ hQ0 hQ
  obtain ⟨BN₁, hN₁⟩ := m2_lev_NRS hr₁ hs₁ hQ0 hQ
  obtain ⟨BN₂, hN₂⟩ := m2_lev_NRS hr₂ hs₂ hQ0 hQ
  have hP : ((pp : ℂ⸨X⸩); pp)_∞ ≠ 0 := pochInf_ne
  have hp : (pp : ℂ⸨X⸩) ≠ 0 := pp_ne_zero
  have hY : (pp : ℂ⸨X⸩) ^ (1 : ℕ) * Y = (((pp : ℂ⸨X⸩); pp)_∞)⁻¹ ^ 2 *
      (pp ^ (k₁ + 1) * Tser a₁ * NRS r₁ s₁ - pp ^ (k₂ + 1) * Tser a₂ * NRS r₂ s₂) := by
    rw [zpow_add₀ hp, zpow_add₀ hp, zpow_one, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hP),
      pow_one, mul_left_comm, h]
    ring
  have hL : LEv ((pp : ℂ⸨X⸩) ^ (1 : ℕ) * Y) Q ((qPochhammerInf Q Q)⁻¹ ^ 2 *
      (Q ^ (k₁ + 1) * m2_Tv a₁ Q * m2_Nv r₁ s₁ Q - Q ^ (k₂ + 1) * m2_Tv a₂ Q * m2_Nv r₂ s₂ Q))
      (BI ^ 2 * (‖Q‖ ^ (k₁ + 1) * BT₁ * BN₁ + ‖Q‖ ^ (k₂ + 1) * BT₂ * BN₂)) := by
    rw [hY]
    exact (hI.pow 2).mul ((((m2_lev_pp Q (show 0 ≤ k₁ + 1 by omega)).mul hT₁).mul hN₁).sub
      (((m2_lev_pp Q (show 0 ≤ k₂ + 1 by omega)).mul hT₂).mul hN₂))
  obtain ⟨h1, h2⟩ := LEv.hasSum_int (m := 1) hL hQ0
  refine ⟨?_, h2⟩
  convert h1 using 1
  rw [m2_Xv, zpow_add₀ hQ0, zpow_add₀ hQ0, zpow_one, pow_one, inv_pow]
  field_simp

/-! ## Theta functions -/

/-- The characteristic `α = B/(2A) − 1/2`. -/
def m2_α (A : ℕ) (B : ℤ) : ℝ := B / (2 * A) - 1 / 2

/-- `W(w) = e^{πiα/2} Θ_{(α, −1/2)}(w) − e^{πiβ/2} Θ_{(β, −1/2)}(w)`, `α = B/(2A) − 1/2`,
`β = C/(2A) − 1/2`. -/
def m2_W (A : ℕ) (B C : ℤ) (w : ℂ) : ℂ :=
  cexp (π * I * ((m2_α A B / 2 : ℝ) : ℂ)) * thetaChar (m2_α A B : ℝ) ((-1 / 2 : ℝ) : ℂ) w -
    cexp (π * I * ((m2_α A C / 2 : ℝ) : ℂ)) * thetaChar (m2_α A C : ℝ) ((-1 / 2 : ℝ) : ℂ) w

/-- `Σ_n q^{An²+Bn} = e^{πiα/2} q^{−B²/(4A)} Θ_{(α, −1/2)}(2Aτ)`. -/
lemma m2_jt_eq {A : ℕ} (hA : 0 < A) (B : ℤ) (τ : ℂ) :
    jacobiTheta₂ (B * τ) ((2 * A : ℕ) * τ) =
      cexp (π * I * ((m2_α A B / 2 : ℝ) : ℂ) - 2 * π * I * τ * B ^ 2 / (4 * A)) *
        thetaChar (m2_α A B : ℝ) ((-1 / 2 : ℝ) : ℂ) ((2 * A : ℕ) * τ) := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [thetaChar, oddTheta]
  have harg : ((m2_α A B : ℝ) : ℂ) * ((2 * A : ℕ) * τ) + ((-1 / 2 : ℝ) : ℂ) + 1 / 2 +
      ((2 * A : ℕ) * τ) / 2 = B * τ := by
    simp only [m2_α]; push_cast; field_simp; ring
  rw [harg, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  conv_lhs => rw [← one_mul (jacobiTheta₂ _ _)]
  congr 1
  convert Complex.exp_zero.symm using 2
  simp only [m2_α]; push_cast; field_simp; ring

/-- **Two-term theta series**: `Σ_n (q^{An²+Bn} − q^{An²+Cn+k}) = q^{−B²/(4A)} W(2Aτ)` if
`4Ak = C² − B²`. -/
lemma m2_two_eq {A : ℕ} (hA : 0 < A) (B C k : ℤ) (hk : 4 * (A : ℤ) * k = C ^ 2 - B ^ 2)
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∑' n : ℤ, (qOf τ ^ ((A : ℤ) * n ^ 2 + B * n) - qOf τ ^ ((A : ℤ) * n ^ 2 + C * n + k)) =
      cexp (-(2 * π * I * τ * B ^ 2 / (4 * A))) * m2_W A B C ((2 * A : ℕ) * τ) := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  set w : ℂ := (2 * A : ℕ) * τ with hw
  have hwi : 0 < w.im := by
    rw [hw]; simpa using mul_pos (by exact_mod_cast Nat.mul_pos two_pos hA : (0 : ℝ) < 2 * A) hτ
  have t1 : ∀ n : ℤ, qOf τ ^ ((A : ℤ) * n ^ 2 + B * n) = jacobiTheta₂_term n (B * τ) w := by
    intro n
    rw [qOf_zpow, jacobiTheta₂_term, hw]; congr 1; push_cast; ring
  have t2 : ∀ n : ℤ, qOf τ ^ ((A : ℤ) * n ^ 2 + C * n + k) =
      qOf τ ^ k * jacobiTheta₂_term n (C * τ) w := by
    intro n
    rw [qOf_zpow, qOf_zpow, jacobiTheta₂_term, hw, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [t1, t2]
  rw [Summable.tsum_sub ((summable_jacobiTheta₂_term_iff _ _).2 hwi)
    (((summable_jacobiTheta₂_term_iff _ _).2 hwi).mul_left _), tsum_mul_left]
  change jacobiTheta₂ (B * τ) w - qOf τ ^ k * jacobiTheta₂ (C * τ) w = _
  rw [hw, m2_jt_eq hA, m2_jt_eq hA, m2_W, qOf_zpow, mul_sub]
  have hk' : (k : ℂ) = ((C : ℂ) ^ 2 - (B : ℂ) ^ 2) / (4 * A) := by
    rw [eq_div_iff (by simp [hA0])]; exact_mod_cast (by linarith [hk] : (k : ℤ) * (4 * A) = _)
  congr 1
  · rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  · rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2
    rw [hk']; field_simp; ring

lemma m2_Tv_eq (a : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    m2_Tv a (qOf τ) = cexp (-(2 * π * I * τ * ((5 - 3 * a : ℤ) : ℂ) ^ 2 / (4 * (15 : ℕ)))) *
      m2_W 15 (5 - 3 * a) (5 + 3 * a) ((2 * 15 : ℕ) * τ) := by
  rw [← m2_two_eq (by norm_num) (5 - 3 * a) (5 + 3 * a) a (by push_cast; ring) hτ, m2_Tv]
  push_cast
  rfl

lemma m2_Nv_eq (r s : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    m2_Nv r s (qOf τ) =
      cexp (-(2 * π * I * τ * ((7 * r - 5 * s : ℤ) : ℂ) ^ 2 / (4 * (35 : ℕ)))) *
      m2_W 35 (7 * r - 5 * s) (7 * r + 5 * s) ((2 * 35 : ℕ) * τ) := by
  rw [← m2_two_eq (by norm_num) (7 * r - 5 * s) (7 * r + 5 * s) (r * s) (by push_cast; ring) hτ,
    m2_Nv]
  push_cast
  rfl

/-! ## The theta quotient `G` -/

/-- `G(τ) = (W_{T,a₁}(30τ) W_{N,r₁,s₁}(70τ) − W_{T,a₂}(30τ) W_{N,r₂,s₂}(70τ))/η(τ)²`. -/
def m2_G (a₁ r₁ s₁ a₂ r₂ s₂ : ℤ) (τ : ℂ) : ℂ :=
  (m2_W 15 (5 - 3 * a₁) (5 + 3 * a₁) ((2 * 15 : ℕ) * τ) *
      m2_W 35 (7 * r₁ - 5 * s₁) (7 * r₁ + 5 * s₁) ((2 * 35 : ℕ) * τ) -
    m2_W 15 (5 - 3 * a₂) (5 + 3 * a₂) ((2 * 15 : ℕ) * τ) *
      m2_W 35 (7 * r₂ - 5 * s₂) (7 * r₂ + 5 * s₂) ((2 * 35 : ℕ) * τ)) /
    ModularForm.eta τ ^ 2

lemma m2_qPoch_eq {τ : ℂ} (hτ : 0 < τ.im) :
    qPochhammerInf (qOf τ) (qOf τ) = cexp (-(2 * π * I * τ / 24)) * ModularForm.eta τ := by
  rw [eta_eq_qPochhammerInf hτ, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul]

/-- **`q^c Y = G`**: with `c + k_i − (5 − 3a_i)²/60 − (7r_i − 5s_i)²/140 + 1/12 = 0`. -/
theorem m2_G_eq {k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ : ℤ} {c : ℂ}
    (hE₁ : c + k₁ - ((5 - 3 * a₁ : ℤ) : ℂ) ^ 2 / 60 - ((7 * r₁ - 5 * s₁ : ℤ) : ℂ) ^ 2 / 140 +
      1 / 12 = 0)
    (hE₂ : c + k₂ - ((5 - 3 * a₂ : ℤ) : ℂ) ^ 2 / 60 - ((7 * r₂ - 5 * s₂ : ℤ) : ℂ) ^ 2 / 140 +
      1 / 12 = 0) {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (2 * π * I * c * τ) * m2_Xv k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ (qOf τ) =
      m2_G a₁ r₁ s₁ a₂ r₂ s₂ τ := by
  rw [m2_Xv, m2_Tv_eq _ hτ, m2_Tv_eq _ hτ, m2_Nv_eq _ _ hτ, m2_Nv_eq _ _ hτ, m2_qPoch_eq hτ,
    qOf_zpow, qOf_zpow, m2_G]
  have he := ModularForm.eta_ne_zero (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)
  set E := cexp (-(2 * π * I * τ / 24)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have key : ∀ (k a r s : ℤ), c + k - ((5 - 3 * a : ℤ) : ℂ) ^ 2 / 60 -
      ((7 * r - 5 * s : ℤ) : ℂ) ^ 2 / 140 + 1 / 12 = 0 →
      cexp (2 * π * I * c * τ) * cexp (2 * π * I * τ * k) *
        cexp (-(2 * π * I * τ * ((5 - 3 * a : ℤ) : ℂ) ^ 2 / (4 * (15 : ℕ)))) *
        cexp (-(2 * π * I * τ * ((7 * r - 5 * s : ℤ) : ℂ) ^ 2 / (4 * (35 : ℕ)))) = E ^ 2 := by
    intro k a r s h
    rw [hE, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast at h ⊢
    linear_combination (2 * π * I * τ) * h
  have k₁' := key k₁ a₁ r₁ s₁ hE₁
  have k₂' := key k₂ a₂ r₂ s₂ hE₂
  set W₁ := m2_W 15 (5 - 3 * a₁) (5 + 3 * a₁) ((2 * 15 : ℕ) * τ)
  set W₂ := m2_W 15 (5 - 3 * a₂) (5 + 3 * a₂) ((2 * 15 : ℕ) * τ)
  set V₁ := m2_W 35 (7 * r₁ - 5 * s₁) (7 * r₁ + 5 * s₁) ((2 * 35 : ℕ) * τ)
  set V₂ := m2_W 35 (7 * r₂ - 5 * s₂) (7 * r₂ + 5 * s₂) ((2 * 35 : ℕ) * τ)
  set P₁ := cexp (2 * π * I * c * τ) * cexp (2 * π * I * τ * k₁) *
    cexp (-(2 * π * I * τ * ((5 - 3 * a₁ : ℤ) : ℂ) ^ 2 / (4 * (15 : ℕ)))) *
    cexp (-(2 * π * I * τ * ((7 * r₁ - 5 * s₁ : ℤ) : ℂ) ^ 2 / (4 * (35 : ℕ))))
  set P₂ := cexp (2 * π * I * c * τ) * cexp (2 * π * I * τ * k₂) *
    cexp (-(2 * π * I * τ * ((5 - 3 * a₂ : ℤ) : ℂ) ^ 2 / (4 * (15 : ℕ)))) *
    cexp (-(2 * π * I * τ * ((7 * r₂ - 5 * s₂ : ℤ) : ℂ) ^ 2 / (4 * (35 : ℕ))))
  calc _ = (P₁ * (W₁ * V₁) - P₂ * (W₂ * V₂)) / (E ^ 2 * ModularForm.eta τ ^ 2) := by
        simp only [P₁, P₂]; ring
    _ = _ := by rw [k₁', k₂']; field_simp

/-! ## Modularity of `G` -/

/-- The level `N₀ = 2·210³`. -/
def m2_N₀ : ℕ := 2 * 210 ^ 3

instance : NeZero m2_N₀ := ⟨by norm_num [m2_N₀]⟩

lemma m2_α_eq {A m : ℕ} (hA : 0 < A) (hm : 105 = A * m) (B : ℤ) :
    ((m2_α A B : ℝ) : ℂ) = ((B * m - 105 : ℤ) : ℂ) / ((210 : ℕ) : ℂ) := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hm' : (105 : ℂ) = A * m := by exact_mod_cast hm
  have h210 : ((210 : ℕ) : ℂ) = 2 * A * m := by push_cast; linear_combination 2 * hm'
  have hm0 : (m : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm'; norm_num at hm'
  rw [h210, m2_α]
  push_cast
  field_simp
  linear_combination hm'

lemma m2_W_char {A m : ℕ} (hA : 0 < A) (hm : 105 = A * m) (B C : ℤ) (w : ℂ) :
    m2_W A B C w =
      cexp (π * I * ((m2_α A B / 2 : ℝ) : ℂ)) *
        thetaChar (((B * m - 105 : ℤ) : ℂ) / ((210 : ℕ) : ℂ))
          (((-105 : ℤ) : ℂ) / ((210 : ℕ) : ℂ)) w -
      cexp (π * I * ((m2_α A C / 2 : ℝ) : ℂ)) *
        thetaChar (((C * m - 105 : ℤ) : ℂ) / ((210 : ℕ) : ℂ))
          (((-105 : ℤ) : ℂ) / ((210 : ℕ) : ℂ)) w := by
  have h2 : ((-1 / 2 : ℝ) : ℂ) = ((-105 : ℤ) : ℂ) / ((210 : ℕ) : ℂ) := by push_cast; norm_num
  rw [m2_W, m2_α_eq hA hm B, m2_α_eq hA hm C, h2]

/-- One multiplier for all `W_{A,B,C}` at `M = 2A` on `Γ(N₀)`, `A ∣ 105`. -/
lemma m2_W_transform {A M m : ℕ} (hA : 0 < A) (hm : 105 = A * m) (hM : M = 2 * A)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma m2_N₀) :
    ∃ ζ : ℂ, ζ ^ 8 = 1 ∧ ∀ (B C : ℤ) (τ : ℍ),
      m2_W A B C (M * ((γ • τ : ℍ) : ℂ)) =
        ζ * dnm γ τ ^ (1 / 2 : ℂ) * m2_W A B C (M * (τ : ℂ)) := by
  have hdvd : M * (2 * 210 ^ 2) ∣ m2_N₀ :=
    ⟨m, by rw [m2_N₀, hM, show 2 * 210 ^ 3 = 4 * 210 ^ 2 * 105 by norm_num, hm]; ring⟩
  have hγ' := Gamma_le_of_dvd hdvd hγ
  obtain ⟨ζ, hζ, h⟩ :=
    exists_thetaChar_scaled_Gamma (M := M) (L := 210) (by omega) (by norm_num) hγ'
  refine ⟨ζ, hζ, fun B C τ ↦ ?_⟩
  rw [m2_W_char hA hm, m2_W_char hA hm, h, h]
  ring

/-- **`G(γτ) = ζ_γ G(τ)`** on `Γ(N₀)`, `ζ_γ²⁴ = 1`. -/
theorem m2_G_transform (a₁ r₁ s₁ a₂ r₂ s₂ : ℤ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma m2_N₀) : ∃ ζ : ℂ, ζ ^ 24 = 1 ∧ ∀ τ : ℍ,
      m2_G a₁ r₁ s₁ a₂ r₂ s₂ ((γ • τ : ℍ) : ℂ) = ζ * m2_G a₁ r₁ s₁ a₂ r₂ s₂ τ := by
  obtain ⟨ζ₁, hζ₁, h₁⟩ := m2_W_transform (A := 15) (M := 2 * 15) (m := 7) (by norm_num)
    (by norm_num) rfl hγ
  obtain ⟨ζ₂, hζ₂, h₂⟩ := m2_W_transform (A := 35) (M := 2 * 35) (m := 3) (by norm_num)
    (by norm_num) rfl hγ
  obtain ⟨κ, hκ, hη⟩ := exists_eta_sq_transform γ
  have hκ0 : κ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num)] at hκ; exact zero_ne_one hκ
  refine ⟨ζ₁ * ζ₂ / κ ^ 2, ?_, fun τ ↦ ?_⟩
  · rw [div_pow, mul_pow, ← pow_mul, show 24 = 8 * 3 by rfl, pow_mul, pow_mul, hζ₁, hζ₂,
      show 2 * (8 * 3) = 24 * 2 by rfl, pow_mul, hκ]
    norm_num
  · rw [m2_G, m2_G, h₁, h₁, h₂, h₂, hη τ]
    have hs := sqrt_dnm_sq γ τ
    have hd := dnm_ne_zero γ τ
    have he := ModularForm.eta_ne_zero τ.im_pos
    set S := dnm γ τ ^ (1 / 2 : ℂ)
    rw [← hs]
    have hS : S ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hs; exact hd hs.symm
    field_simp

lemma m2_W_differentiableAt (A : ℕ) (B C : ℤ) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (m2_W A B C) w := by
  unfold m2_W
  exact ((differentiableAt_thetaChar _ _ hw).const_mul _).sub
    ((differentiableAt_thetaChar _ _ hw).const_mul _)

lemma m2_W_comp_differentiableAt (A : ℕ) (B C : ℤ) {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : 0 < z.im) : DifferentiableAt ℂ (fun z ↦ m2_W A B C (M * z)) z := by
  have hw : 0 < ((M : ℂ) * z).im := by simpa using mul_pos (by exact_mod_cast hM : (0 : ℝ) < M) hz
  exact (m2_W_differentiableAt A B C hw).comp z (differentiableAt_id.const_mul _)

/-- `G` is holomorphic on `ℍ`. -/
theorem m2_G_differentiableOn (a₁ r₁ s₁ a₂ r₂ s₂ : ℤ) :
    DifferentiableOn ℂ (m2_G a₁ r₁ s₁ a₂ r₂ s₂) {z | 0 < z.im} := by
  intro z hz
  have hz' : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold m2_G
  refine DifferentiableAt.div ?_ ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
    hz').pow 2) (pow_ne_zero 2 (ModularForm.eta_ne_zero hz'))
  exact ((m2_W_comp_differentiableAt _ _ _ (by norm_num) hz).mul
    (m2_W_comp_differentiableAt _ _ _ (by norm_num) hz)).sub
    ((m2_W_comp_differentiableAt _ _ _ (by norm_num) hz).mul
    (m2_W_comp_differentiableAt _ _ _ (by norm_num) hz))

lemma m2_W_bound {A M : ℕ} (hM0 : 0 < M) (B C : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) (hτ : (M : ℝ) ≤ τ.im) :
    ‖m2_W A B C (M * ((γ • τ : ℍ) : ℂ))‖ ≤ 2 * Real.exp 6 * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) := by
  unfold m2_W
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_cexp_pi_I_real, norm_cexp_pi_I_real, one_mul, one_mul]
  have h1 := norm_thetaChar_scaled_le hM0 (m2_α A B) (-1 / 2) γ τ hτ
  have h2 := norm_thetaChar_scaled_le hM0 (m2_α A C) (-1 / 2) γ τ hτ
  linarith

/-- **Growth at the cusps**: `‖G(γτ)‖ ≤ 8e^{16} e^{π Im τ/6}` for `Im τ ≥ 70`. -/
theorem m2_G_cusp (a₁ r₁ s₁ a₂ r₂ s₂ : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) (hτ : 70 ≤ τ.im) :
    ‖m2_G a₁ r₁ s₁ a₂ r₂ s₂ ((γ • τ : ℍ) : ℂ)‖ ≤
      8 * Real.exp 6 ^ 2 * Real.exp 4 * Real.exp (π / 6 * τ.im) := by
  have hb : ∀ (A M : ℕ) (B C : ℤ), 0 < M → M ≤ 70 →
      ‖m2_W A B C (M * ((γ • τ : ℍ) : ℂ))‖ ≤ 2 * Real.exp 6 * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) :=
    fun A M B C hM hM70 ↦ m2_W_bound hM B C γ τ (by
      have : (M : ℝ) ≤ 70 := by exact_mod_cast hM70
      linarith)
  have hd : 0 < ‖dnm γ τ‖ := norm_pos_iff.2 (dnm_ne_zero γ τ)
  have hss : ‖dnm γ τ‖ ^ (1 / 2 : ℝ) * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) = ‖dnm γ τ‖ := by
    rw [← Real.rpow_add hd]; norm_num
  set s := ‖dnm γ τ‖ ^ (1 / 2 : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hnum : ‖m2_W 15 (5 - 3 * a₁) (5 + 3 * a₁) ((2 * 15 : ℕ) * ((γ • τ : ℍ) : ℂ)) *
        m2_W 35 (7 * r₁ - 5 * s₁) (7 * r₁ + 5 * s₁) ((2 * 35 : ℕ) * ((γ • τ : ℍ) : ℂ)) -
      m2_W 15 (5 - 3 * a₂) (5 + 3 * a₂) ((2 * 15 : ℕ) * ((γ • τ : ℍ) : ℂ)) *
        m2_W 35 (7 * r₂ - 5 * s₂) (7 * r₂ + 5 * s₂) ((2 * 35 : ℕ) * ((γ • τ : ℍ) : ℂ))‖ ≤
      8 * Real.exp 6 ^ 2 * ‖dnm γ τ‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, ← hss]
    have e6 := Real.exp_pos 6
    have b1 := hb 15 (2 * 15) (5 - 3 * a₁) (5 + 3 * a₁) (by norm_num) (by norm_num)
    have b2 := hb 35 (2 * 35) (7 * r₁ - 5 * s₁) (7 * r₁ + 5 * s₁) (by norm_num) (by norm_num)
    have b3 := hb 15 (2 * 15) (5 - 3 * a₂) (5 + 3 * a₂) (by norm_num) (by norm_num)
    have b4 := hb 35 (2 * 35) (7 * r₂ - 5 * s₂) (7 * r₂ + 5 * s₂) (by norm_num) (by norm_num)
    have p1 := mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    have p2 := mul_le_mul b3 b4 (norm_nonneg _) (by positivity)
    nlinarith
  have hden := norm_eta_sq_smul_ge γ τ (by linarith)
  have hden0 : 0 < Real.exp (-4) * Real.exp (-(π * τ.im / 6)) * ‖dnm γ τ‖ := by positivity
  rw [m2_G, norm_div]
  calc _ ≤ 8 * Real.exp 6 ^ 2 * ‖dnm γ τ‖ /
        (Real.exp (-4) * Real.exp (-(π * τ.im / 6)) * ‖dnm γ τ‖) :=
        div_le_div₀ (by positivity) hnum hden0 hden
    _ = _ := by
        rw [Real.exp_neg, Real.exp_neg, show π / 6 * τ.im = π * τ.im / 6 by ring]
        field_simp

/-! ## Modular functions -/

/-- `F` is a **modular function** of level `N` in the sense proved here: holomorphic on `ℍ`;
`F²⁴` invariant under `Γ(N)`; `F` invariant under a subgroup of finite index of `Γ(N)`; at most
exponential growth in `Im τ` at every cusp (so meromorphic there). -/
def m2_ModFn (N : ℕ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F {z | 0 < z.im} ∧
    (∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, F ((γ • τ : ℍ) : ℂ) ^ 24 = F τ ^ 24) ∧
    (∃ Γ : Subgroup SL(2, ℤ), Γ ≤ CongruenceSubgroup.Gamma N ∧ Γ.FiniteIndex ∧
      ∀ γ ∈ Γ, ∀ τ : ℍ, F ((γ • τ : ℍ) : ℂ) = F τ) ∧
    ∀ γ : SL(2, ℤ), ∃ C K R : ℝ, ∀ τ : ℍ, R ≤ τ.im →
      ‖F ((γ • τ : ℍ) : ℂ)‖ ≤ C * Real.exp (K * τ.im)

lemma m2_ModFn_congr {N : ℕ} {F G : ℂ → ℂ} (h : ∀ τ : ℂ, 0 < τ.im → F τ = G τ)
    (hG : m2_ModFn N G) : m2_ModFn N F := by
  obtain ⟨h1, h2, ⟨Γ, hΓ, hfi, h3⟩, h4⟩ := hG
  have hh : ∀ τ : ℍ, F τ = G τ := fun τ ↦ h τ τ.im_pos
  refine ⟨h1.congr fun z hz ↦ h z hz, fun γ hγ τ ↦ by rw [hh, hh, h2 γ hγ τ],
    ⟨Γ, hΓ, hfi, fun γ hγ τ ↦ by rw [hh, hh, h3 γ hγ τ]⟩, fun γ ↦ ?_⟩
  obtain ⟨C, K, R, hb⟩ := h4 γ
  exact ⟨C, K, R, fun τ hτ ↦ by rw [hh]; exact hb τ hτ⟩

/-- **`G` is a modular function** of level `N₀ = 2·210³`. -/
theorem m2_G_modFn (a₁ r₁ s₁ a₂ r₂ s₂ : ℤ) : m2_ModFn m2_N₀ (m2_G a₁ r₁ s₁ a₂ r₂ s₂) := by
  refine ⟨m2_G_differentiableOn _ _ _ _ _ _, fun γ hγ τ ↦ ?_, ?_, fun γ ↦
    ⟨_, _, 70, m2_G_cusp a₁ r₁ s₁ a₂ r₂ s₂ γ⟩⟩
  · obtain ⟨ζ, hζ, h⟩ := m2_G_transform a₁ r₁ s₁ a₂ r₂ s₂ hγ
    rw [h, mul_pow, hζ, one_mul]
  · obtain ⟨Γ, hΓ, hfi, h⟩ := exists_finiteIndex_invariant (Γ₀ := CongruenceSubgroup.Gamma m2_N₀)
      (n := 24) (by norm_num) (fun τ : ℍ ↦ m2_G a₁ r₁ s₁ a₂ r₂ s₂ τ)
      fun γ hγ ↦ m2_G_transform a₁ r₁ s₁ a₂ r₂ s₂ hγ
    exact ⟨Γ, hΓ, hfi, h⟩

/-! ## Corollary 8 -/

/-- The statement for one series `Y ∈ ℂ⸨X⸩` and `c ∈ ℚ`: `Σ_{k∈ℤ} [X^k]Y qᵏ` converges absolutely
for `q = e^{2πiτ}`, `Im τ > 0`, and `q^c Σ_k [X^k]Y qᵏ` is a modular function of level `N₀`
(`m2_ModFn`). -/
def m2_Cor8 (Y : ℂ⸨X⸩) (c : ℚ) : Prop :=
  (∀ τ : ℂ, 0 < τ.im → Summable (fun k : ℤ ↦ ‖Y.coeff k * qOf τ ^ k‖)) ∧
    m2_ModFn m2_N₀ (fun τ ↦ cexp (2 * π * I * (c : ℂ) * τ) * ∑' k : ℤ, Y.coeff k * qOf τ ^ k)

/-- One series: from the product form of Corollary 8 to the modular function. -/
theorem m2_entry {Y : ℂ⸨X⸩} {k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ : ℤ} {c : ℚ} (hk₁ : -1 ≤ k₁)
    (hk₂ : -1 ≤ k₂) (ha₁ : 1 ≤ a₁ ∧ a₁ ≤ 4) (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 4) (hs₁ : 1 ≤ s₁ ∧ s₁ ≤ 4)
    (ha₂ : 1 ≤ a₂ ∧ a₂ ≤ 4) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 4) (hs₂ : 1 ≤ s₂ ∧ s₂ ≤ 4)
    (h : ((pp : ℂ⸨X⸩); pp)_∞ ^ 2 * Y =
      pp ^ k₁ * Tser a₁ * NRS r₁ s₁ - pp ^ k₂ * Tser a₂ * NRS r₂ s₂)
    (hE₁ : (c : ℂ) + k₁ - ((5 - 3 * a₁ : ℤ) : ℂ) ^ 2 / 60 -
      ((7 * r₁ - 5 * s₁ : ℤ) : ℂ) ^ 2 / 140 + 1 / 12 = 0)
    (hE₂ : (c : ℂ) + k₂ - ((5 - 3 * a₂ : ℤ) : ℂ) ^ 2 / 60 -
      ((7 * r₂ - 5 * s₂ : ℤ) : ℂ) ^ 2 / 140 + 1 / 12 = 0) : m2_Cor8 Y c := by
  have hl := fun (τ : ℂ) (hτ : 0 < τ.im) ↦ m2_link hk₁ hk₂ ha₁ hr₁ hs₁ ha₂ hr₂ hs₂ h
    (qOf_ne_zero τ) (norm_qOf_lt_one hτ)
  refine ⟨fun τ hτ ↦ (hl τ hτ).2, m2_ModFn_congr (fun τ hτ ↦ ?_) (m2_G_modFn a₁ r₁ s₁ a₂ r₂ s₂)⟩
  rw [(hl τ hτ).1.tsum_eq, m2_G_eq hE₁ hE₂ hτ]

/-- **Corollary 8** (v104), "`𝒜*`, `ℬ*` are modular functions": for each of the eight series
`Y = 𝒜*, ℬ*` (`F₁`, `F₃`, `ℓ = 1, 2`; `R1`, `R3` at `u = a`, `u = b`, as in `corollary8`), the
Laurent series `Y ∈ ℂ⸨X⸩` converges absolutely at `q = e^{2πiτ}` for `Im τ > 0`, and
`F(τ) = q^c Y(q)` (`c` as listed: `−4/105`, `16/21`, `−5/21`, `59/105`, `41/105`, `25/21`, `4/21`,
`104/105`) is holomorphic on `ℍ`, `F²⁴` is invariant under `Γ(N₀)`, `N₀ = 2·210³`, `F` is
invariant under a subgroup of finite index of `SL₂(ℤ)` contained in `Γ(N₀)`, and `F(γτ)` is
`O(e^{π Im τ/6})` as `Im τ → ∞` for every `γ ∈ SL₂(ℤ)` (`m2_ModFn`).

Scope: `Y = R1 (aSeq pp) χ`, `R1 (bSeq pp) χ`, `R3 (aSeq pp) χ`, `R3 (bSeq pp) χ` (`χ = ℓ − 1`)
in `ℂ⸨X⸩` with `Q = X`; the analytic function is the sum `Σ_{k∈ℤ} [X^k]Y qᵏ`. From
`corollary8_products` (so given Theorems 111, 112, 118, all formalised): `q^c Y` is a quotient
`(W₁V₁ − W₂V₂)/η²` of theta functions with characteristics in `(1/210)ℤ²` at `30τ`, `70τ`
(`m2_G_eq`). "Modular function" is proved in the form `m2_ModFn`: the subgroup of finite index on
which `F` is invariant is not shown to be a congruence subgroup (that needs the quadratic
characters of the theta multiplier at the scalings `30`, `70`, which are not formalised); only
`F²⁴` is shown invariant under the congruence subgroup `Γ(N₀)`.

[formalises: v104 Corollary 8 (modular functions of finite-index level)] -/
theorem corollary8_modular :
    m2_Cor8 (V104.R1 (aSeq (pp : ℂ⸨X⸩)) 0) (-4 / 105) ∧
    m2_Cor8 (V104.R1 (bSeq (pp : ℂ⸨X⸩)) 0) (16 / 21) ∧
    m2_Cor8 (V104.R1 (aSeq (pp : ℂ⸨X⸩)) 1) (-5 / 21) ∧
    m2_Cor8 (V104.R1 (bSeq (pp : ℂ⸨X⸩)) 1) (59 / 105) ∧
    m2_Cor8 (V104.R3 (aSeq (pp : ℂ⸨X⸩)) 0) (41 / 105) ∧
    m2_Cor8 (V104.R3 (bSeq (pp : ℂ⸨X⸩)) 0) (25 / 21) ∧
    m2_Cor8 (V104.R3 (aSeq (pp : ℂ⸨X⸩)) 1) (4 / 21) ∧
    m2_Cor8 (V104.R3 (bSeq (pp : ℂ⸨X⸩)) 1) (104 / 105) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := corollary8_products (K := ℂ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine m2_entry (k₁ := 0) (a₁ := 2) (r₁ := 1) (s₁ := 1) (k₂ := 4)
      (a₂ := 3) (r₂ := 4) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c1]; simp only [zpow_ofNat]; ring
  · refine m2_entry (k₁ := 1) (a₁ := 2) (r₁ := 3) (s₁ := 1) (k₂ := 0)
      (a₂ := 3) (r₂ := 2) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c2]; simp only [zpow_ofNat]; ring
  · refine m2_entry (k₁ := 4) (a₁ := 1) (r₁ := 4) (s₁ := 1) (k₂ := 1)
      (a₂ := 4) (r₂ := 1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c3]; simp only [zpow_ofNat]; ring
  · refine m2_entry (k₁ := 0) (a₁ := 1) (r₁ := 2) (s₁ := 1) (k₂ := 2)
      (a₂ := 4) (r₂ := 3) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c4]; simp only [zpow_ofNat]; ring
  · refine m2_entry (k₁ := 1) (a₁ := 3) (r₁ := 1) (s₁ := 4) (k₂ := 0)
      (a₂ := 2) (r₂ := 1) (s₂ := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c5]; simp only [zpow_ofNat]; ring
  · refine m2_entry (k₁ := -1) (a₁ := 3) (r₁ := 2) (s₁ := 3) (k₂ := -1)
      (a₂ := 2) (r₂ := 2) (s₂ := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c6]; simp only [zpow_neg_one]; ring
  · refine m2_entry (k₁ := 1) (a₁ := 4) (r₁ := 1) (s₁ := 3) (k₂ := 1)
      (a₂ := 1) (r₂ := 1) (s₂ := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c7]; simp only [zpow_ofNat]; ring
  · refine m2_entry (k₁ := 0) (a₁ := 4) (r₁ := 2) (s₁ := 4) (k₂ := -1)
      (a₂ := 1) (r₂ := 2) (s₂ := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c8]; simp only [zpow_neg_one, zpow_ofNat]; ring

end MockTheta.M2
