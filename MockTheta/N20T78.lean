module

public import MockTheta.N14AppellLerch
public import QSeries.Analytic.InvQPochhammerPF
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-!
# Theorem 78 (v81): the `q`-Borel sums `g_ν` of the equation with a parameter

For a base `B`, `0 < |B| < 1`, and a parameter `s` with `−s ∉ B^{−ℕ₀}` the equation is

`(E_{B,s})  F(z) = 1 + (z/B)·F(z/B) + s·(z/B²)·F(z/B²)`.

* `n20_h`: `h_n = −B^{−n(n+1)/2}/(−s; B)_{n+1}`, the coefficients of the formal solution
  `z⁻¹Σ h_n z^{−n}` at `z = ∞`;
* `n20_phi`: the `q`-Borel transform
  `φ(ξ) = −(1/(−s; B)∞)·Σ_j B^{j(j+1)/2}sʲ/((B; B)_j(1 − ξB^{j−1}))`;
* `n20_theta`: `θ₁(x) = Σ_n B^{n(n−1)/2}xⁿ = j(−x; B)`;
* `n20_H`, `n20_g`: `H_ν(x) = Σ_{n∈ℤ} φ(νB^{−n})/θ₁(νB^{−n}/x)`, `g_ν(z) = z⁻¹H_ν(1/z)`.

Results: `n20_theorem78_a` (the formal solution), `n20_theorem78_b` (the Borel transform),
`n20_theorem78_c` (convergence, the equation, meromorphy), `n20_theorem78`.

The functional equation `ξφ(Bξ) = 1 + φ(Bξ) + sφ(B²ξ)` is proved from the partial fractions
(`n20_phi_feq`), for every `ξ` off the poles, not by continuation from `|ξ| < |B|`.
-/

@[expose] public section

namespace MockTheta.N20

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {B s ν : ℂ}

/-! ### Definitions -/

/-- `θ₁(x) = Σ_{n∈ℤ} B^{n(n−1)/2}xⁿ = j(−x; B)` (v81). -/
noncomputable def n20_theta (B x : ℂ) : ℂ := jTheta B (-x)

/-- `h_n = −B^{−n(n+1)/2}/(−s; B)_{n+1}` (v81, Theorem 78 (a)). -/
noncomputable def n20_h (B s : ℂ) (n : ℕ) : ℂ :=
  -(B ^ (n + 1).choose 2)⁻¹ / qPochhammer (-s) B (n + 1)

/-- The `q`-Borel transform
`φ(ξ) = −(1/(−s; B)∞)·Σ_{j≥0} B^{j(j+1)/2}sʲ/((B; B)_j(1 − ξB^{j−1}))` (v81, Theorem 78 (b)). -/
noncomputable def n20_phi (B s ξ : ℂ) : ℂ :=
  -(1 / qPochhammerInf (-s) B) * ∑' j : ℕ, B ^ (j + 1).choose 2 * s ^ j /
    (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1)))

/-- `H_ν(x) = Σ_{n∈ℤ} φ(νB^{−n})/θ₁(νB^{−n}/x)` (v81, Theorem 78 (c)). -/
noncomputable def n20_H (B s ν x : ℂ) : ℂ :=
  ∑' n : ℤ, n20_phi B s (ν * B ^ (-n)) / n20_theta B (ν * B ^ (-n) / x)

/-- The `q`-Borel sum `g_ν(z) = z⁻¹·H_ν(1/z)` in the direction `ν` (v81, Theorem 78 (c)). -/
noncomputable def n20_g (B s ν z : ℂ) : ℂ := z⁻¹ * n20_H B s ν (1 / z)

/-- `T_a(w) = Σ_j (−1)ʲB^{j(j−1)/2}aʲ/((B; B)_j(1 − wBʲ))`: `φ(ξ) = −T_{−sB}(ξ/B)/(−s; B)∞`. -/
noncomputable def n20_T (B a w : ℂ) : ℂ := ∑' j : ℕ, eulerCoeff B j * a ^ j / (1 - w * B ^ j)

/-! ### The sum `T_a(w)` -/

theorem n20_summable_norm_T (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (a : ℂ) {w : ℂ}
    (hw : ∀ j : ℕ, w * B ^ j ≠ 1) :
    Summable fun j : ℕ ↦ ‖eulerCoeff B j * a ^ j / (1 - w * B ^ j)‖ := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_mul_pow hB hw
  refine ((summable_norm_eulerCoeff_mul_pow hB0 hB a).div_const c).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc (h j)

theorem n20_hasSum_T (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (a : ℂ) {w : ℂ}
    (hw : ∀ j : ℕ, w * B ^ j ≠ 1) :
    HasSum (fun j : ℕ ↦ eulerCoeff B j * a ^ j / (1 - w * B ^ j)) (n20_T B a w) :=
  (n20_summable_norm_T hB0 hB a hw).of_norm.hasSum

/-- A bound for `T_a(w)` when `1 − wBʲ` stays away from `0`. -/
theorem n20_norm_T_le (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (a : ℂ) {w : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ j : ℕ, c ≤ ‖1 - w * B ^ j‖) :
    ‖n20_T B a w‖ ≤ (∑' j : ℕ, ‖eulerCoeff B j * a ^ j‖) / c := by
  have hs := summable_norm_eulerCoeff_mul_pow hB0 hB a
  have hle : ∀ j : ℕ, ‖eulerCoeff B j * a ^ j / (1 - w * B ^ j)‖ ≤
      ‖eulerCoeff B j * a ^ j‖ / c := fun j ↦ by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc (h j)
  have hs' : Summable fun j : ℕ ↦ ‖eulerCoeff B j * a ^ j / (1 - w * B ^ j)‖ :=
    (hs.div_const c).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [n20_T, ← tsum_div_const]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hle (hs.div_const c))

/-- The term of `φ` in terms of the Euler coefficients. -/
theorem n20_phi_term (hB0 : B ≠ 0) (s ξ : ℂ) (j : ℕ) :
    B ^ (j + 1).choose 2 * s ^ j / (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1))) =
      eulerCoeff B j * (-s * B) ^ j / (1 - ξ / B * B ^ j) := by
  have e1 : ξ * B ^ ((j : ℤ) - 1) = ξ / B * B ^ j := by
    rw [zpow_sub_one₀ hB0, zpow_natCast]; ring
  have e2 : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [e1, eulerCoeff, choose_two_succ', pow_add, mul_pow, neg_pow s, ← div_div]
  linear_combination (-(B ^ j.choose 2 * B ^ j * s ^ j /
    qPochhammer B B j / (1 - ξ / B * B ^ j))) * e2

/-- `φ(ξ) = −T_{−sB}(ξ/B)/(−s; B)∞`. -/
theorem n20_phi_eq (hB0 : B ≠ 0) (s ξ : ℂ) :
    n20_phi B s ξ = -(1 / qPochhammerInf (-s) B) * n20_T B (-s * B) (ξ / B) := by
  rw [n20_phi, n20_T]
  congr 1
  exact tsum_congr fun j ↦ n20_phi_term hB0 s ξ j

/-- The series of `φ(ξ)` converges for `ξ ∉ B^{1−ℕ₀}`. -/
theorem n20_summable_phi (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) {ξ : ℂ}
    (hξ : ∀ j : ℕ, ξ * B ^ ((j : ℤ) - 1) ≠ 1) :
    Summable fun j : ℕ ↦ B ^ (j + 1).choose 2 * s ^ j /
      (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1))) := by
  have hw : ∀ j : ℕ, ξ / B * B ^ j ≠ 1 := fun j h ↦ hξ j (by
    rw [zpow_sub_one₀ hB0, zpow_natCast, ← h]; ring)
  exact (n20_hasSum_T hB0 hB (-s * B) hw).summable.congr fun j ↦
    (n20_phi_term hB0 s ξ j).symm

/-- `(w − 1)·T_a(w) + (a/B)·T_a(Bw) = −(a/B; B)∞` for `wBʲ ≠ 1` (`j ≥ 0`). -/
theorem n20_T_feq (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (a : ℂ) {w : ℂ} (hw : ∀ j : ℕ, w * B ^ j ≠ 1) :
    (w - 1) * n20_T B a w + a / B * n20_T B a (w * B) = -qPochhammerInf (a / B) B := by
  have hw' : ∀ j : ℕ, w * B * B ^ j ≠ 1 := fun j ↦ by
    have := hw (j + 1); rwa [pow_succ', ← mul_assoc] at this
  have h1 := (n20_hasSum_T hB0 hB a hw).mul_left (w - 1)
  have h2 := (n20_hasSum_T hB0 hB a hw').mul_left (a / B)
  -- `u (j + 1)` is the term of `(a/B)·T_a(Bw)`
  set u : ℕ → ℂ := fun j ↦ eulerCoeff B j * a ^ j * (B ^ j - 1) / B ^ j / (1 - w * B ^ j)
    with hu
  have hu0 : u 0 = 0 := by simp [hu]
  have h3 : HasSum u (a / B * n20_T B a (w * B)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, hu0, sub_zero]
    refine h2.congr_fun fun j ↦ ?_
    have hd : 1 - w * B * B ^ j ≠ 0 := sub_ne_zero.mpr (hw' j).symm
    have hBj : B ^ (j + 1) ≠ 0 := pow_ne_zero _ hB0
    have e := eulerCoeff_succ_mul hB j
    simp only [hu]
    rw [show eulerCoeff B (j + 1) * a ^ (j + 1) * (B ^ (j + 1) - 1) =
        eulerCoeff B j * B ^ j * a ^ (j + 1) by rw [← e]; ring,
      show w * B ^ (j + 1) = w * B * B ^ j by ring]
    field_simp
    ring
  have h4 := (hasSum_qPochhammerInf_euler hB0 hB (a / B)).neg
  refine (h1.add h3).unique (h4.congr_fun fun j ↦ ?_)
  have hd : 1 - w * B ^ j ≠ 0 := sub_ne_zero.mpr (hw j).symm
  have hBj : B ^ j ≠ 0 := pow_ne_zero _ hB0
  simp only [hu]
  rw [div_pow]
  field_simp
  ring

/-- The functional equation of the Borel transform: `ξφ(Bξ) = 1 + φ(Bξ) + sφ(B²ξ)` for
`ξ ∉ B^{−ℕ₀}`. -/
theorem n20_phi_feq (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : qPochhammerInf (-s) B ≠ 0) {ξ : ℂ}
    (hξ : ∀ j : ℕ, ξ * B ^ j ≠ 1) :
    ξ * n20_phi B s (B * ξ) = 1 + n20_phi B s (B * ξ) + s * n20_phi B s (B ^ 2 * ξ) := by
  have h := n20_T_feq hB0 hB (-s * B) hξ
  rw [show -s * B / B = -s by field_simp] at h
  rw [n20_phi_eq hB0, n20_phi_eq hB0, show B * ξ / B = ξ by field_simp,
    show B ^ 2 * ξ / B = ξ * B by field_simp]
  generalize n20_T B (-s * B) ξ = T1 at h ⊢
  generalize n20_T B (-s * B) (ξ * B) = T2 at h ⊢
  field_simp
  linear_combination -h

/-! ### (a): the formal solution -/

/-- `h_{n} = h_{n+1}·B^{n+1}(1 + sB^{n+1})`. -/
theorem n20_h_succ (hB0 : B ≠ 0) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0) (n : ℕ) :
    n20_h B s n = n20_h B s (n + 1) * B ^ (n + 1) * (1 + s * B ^ (n + 1)) := by
  have hP : ∀ m : ℕ, qPochhammer (-s) B m ≠ 0 := fun m ↦ by
    rw [qPochhammer, prod_ne_zero_iff]
    intro i _
    have := hs i
    rwa [show 1 - -s * B ^ i = 1 + s * B ^ i by ring]
  have e : qPochhammer (-s) B (n + 1 + 1) =
      qPochhammer (-s) B (n + 1) * (1 + s * B ^ (n + 1)) := by
    rw [qPochhammer, prod_range_succ, ← qPochhammer]; ring
  have h1 := hP (n + 1)
  have h2 := hs (n + 1)
  have hBn : B ^ (n + 1).choose 2 ≠ 0 := pow_ne_zero _ hB0
  have hBn' : B ^ (n + 1) ≠ 0 := pow_ne_zero _ hB0
  rw [n20_h, n20_h, e, choose_two_succ' (n + 1), pow_add]
  field_simp

/-- `h₀ = −1/(1 + s)`. -/
theorem n20_h_zero (B s : ℂ) : n20_h B s 0 = -1 / (1 + s) := by
  simp [n20_h, qPochhammer]

/-- **Theorem 78 (a)** (v81): the only solution of `(E_{B,s})` of the form
`z⁻¹Σ_{n≥0} h_n z^{−n}` is `h_n = −B^{−n(n+1)/2}/(−s; B)_{n+1}`.

Scope: `B, s ∈ ℂ`, `B ≠ 0`, `1 + sBⁿ ≠ 0` for `n ≥ 0` (`−s ∉ B^{−ℕ₀}`). A formal statement: with
`x = 1/z` and `Ĥ = Σ h_n xⁿ ∈ ℂ⟦x⟧`, the series `F = x·Ĥ` satisfies `(E_{B,s})` exactly when
`x·Ĥ(x) = 1 + Ĥ(Bx) + s·Ĥ(B²x)` (the form in the proof of (c) in v81), since
`(z/Bᵏ)·F(z/Bᵏ) = Ĥ(Bᵏx)`; `Ĥ(Bx)` is `PowerSeries.rescale B Ĥ`. `n(n+1)/2` is
`(n+1).choose 2`.
[formalises: v81 Theorem 78 (a)] -/
theorem n20_theorem78_a (hB0 : B ≠ 0) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0) (H : PowerSeries ℂ) :
    PowerSeries.X * H = 1 + PowerSeries.rescale B H +
        PowerSeries.C s * PowerSeries.rescale (B ^ 2) H ↔
      H = PowerSeries.mk (n20_h B s) := by
  have key : (PowerSeries.X * H = 1 + PowerSeries.rescale B H +
      PowerSeries.C s * PowerSeries.rescale (B ^ 2) H) ↔
      (0 = 1 + PowerSeries.coeff 0 H + s * PowerSeries.coeff 0 H) ∧
      ∀ n : ℕ, PowerSeries.coeff n H = B ^ (n + 1) * PowerSeries.coeff (n + 1) H +
        s * ((B ^ 2) ^ (n + 1) * PowerSeries.coeff (n + 1) H) := by
    constructor
    · intro h
      refine ⟨?_, fun n ↦ ?_⟩
      · have := congrArg (PowerSeries.coeff 0) h
        simp only [PowerSeries.coeff_zero_X_mul, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_rescale, PowerSeries.coeff_one, pow_zero, one_mul, ite_true] at this
        exact this
      · have := congrArg (PowerSeries.coeff (n + 1)) h
        simp only [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_rescale, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false,
          zero_add] at this
        exact this
    · rintro ⟨h0, h1⟩
      ext n
      rcases n with _ | n
      · simp only [PowerSeries.coeff_zero_X_mul, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_rescale, PowerSeries.coeff_one, pow_zero, one_mul, ite_true]
        exact h0
      · simp only [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_rescale, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false,
          zero_add]
        exact h1 n
  rw [key]
  constructor
  · rintro ⟨h0, h1⟩
    ext n
    rw [PowerSeries.coeff_mk]
    induction n with
    | zero =>
      have := hs 0
      rw [pow_zero, mul_one] at this
      rw [n20_h_zero]
      field_simp
      linear_combination -h0
    | succ n ih =>
      have e := n20_h_succ hB0 hs n
      have h2 := hs (n + 1)
      have hBn : B ^ (n + 1) ≠ 0 := pow_ne_zero _ hB0
      have h3 := h1 n
      rw [ih, e] at h3
      have h4 : (PowerSeries.coeff (n + 1) H - n20_h B s (n + 1)) *
          (B ^ (n + 1) * (1 + s * B ^ (n + 1))) = 0 := by
        linear_combination -h3
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact sub_eq_zero.mp h5
      · exact absurd h5 (mul_ne_zero hBn h2)
  · rintro rfl
    simp only [PowerSeries.coeff_mk]
    refine ⟨?_, fun n ↦ ?_⟩
    · have := hs 0
      rw [pow_zero, mul_one] at this
      rw [n20_h_zero]
      field_simp
      ring
    · rw [n20_h_succ hB0 hs n]
      ring

/-! ### (b): the Borel transform -/

/-- `(−s; B)∞ ≠ 0` for `−s ∉ B^{−ℕ₀}`. -/
theorem n20_Pinf_ne_zero (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0) :
    qPochhammerInf (-s) B ≠ 0 :=
  qPochhammerInf_ne_zero _ hB fun i h ↦ hs i (by linear_combination -h)

/-- **Theorem 78 (b)** (v81), the series: for `|ξ| < |B|`,
`Σ_n h_n B^{n(n−1)/2} ξⁿ = φ(ξ)`. -/
theorem n20_hasSum_phi (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0) {ξ : ℂ}
    (hξ : ‖ξ‖ < ‖B‖) :
    HasSum (fun n : ℕ ↦ n20_h B s n * B ^ n.choose 2 * ξ ^ n) (n20_phi B s ξ) := by
  set w := ξ / B with hwd
  have hw1 : ‖w‖ < 1 := by
    rw [hwd, norm_div, div_lt_one (norm_pos_iff.mpr hB0)]; exact hξ
  have hP := n20_Pinf_ne_zero hB hs
  set a : ℂ := -s * B with had
  set f : ℕ × ℕ → ℂ := fun x ↦ w ^ x.1 * (eulerCoeff B x.2 * a ^ x.2 * (B ^ x.2) ^ x.1)
    with hf
  have hBle : ∀ j n : ℕ, ‖(B ^ j) ^ n‖ ≤ 1 := fun j n ↦ by
    rw [norm_pow, norm_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hB.le)
  have hfn : Summable fun x ↦ ‖f x‖ := by
    have h1 : Summable fun n : ℕ ↦ ‖w‖ ^ n := summable_geometric_of_lt_one (norm_nonneg _) hw1
    have h2 := summable_norm_eulerCoeff_mul_pow hB0 hB a
    refine (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) fun _ ↦ norm_nonneg _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun x ↦ ?_
    simp only [hf, norm_mul, norm_pow]
    have := hBle x.2 x.1
    rw [norm_pow, norm_pow] at this
    have h3 : 0 ≤ ‖w‖ ^ x.1 := by positivity
    have h4 : 0 ≤ ‖eulerCoeff B x.2‖ * ‖a‖ ^ x.2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h3 h4)]
  have hsum := hfn.of_norm.hasSum
  -- rows: Euler
  have hrow : ∀ n : ℕ, HasSum (fun j : ℕ ↦ f (n, j))
      (w ^ n * qPochhammerInf (-s * B ^ (n + 1)) B) := fun n ↦ by
    refine ((hasSum_qPochhammerInf_euler hB0 hB (-s * B ^ (n + 1))).mul_left (w ^ n)).congr_fun
      fun j ↦ ?_
    simp only [hf, had]
    rw [show -s * B ^ (n + 1) = -s * B * B ^ n by ring, mul_pow (-s * B) (B ^ n) j,
      ← pow_mul B n j, ← pow_mul B j n, mul_comm n j]
    ring
  -- columns: geometric series
  have hcol : ∀ j : ℕ, HasSum (fun n : ℕ ↦ f (n, j))
      (eulerCoeff B j * a ^ j / (1 - w * B ^ j)) := fun j ↦ by
    have hlt : ‖w * B ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hB.le)).trans_lt hw1
    refine ((hasSum_geometric_of_norm_lt_one hlt).mul_left (eulerCoeff B j * a ^ j)).congr_fun
      fun n ↦ ?_
    simp only [hf]
    rw [mul_pow]
    ring
  have hR := hsum.prod_fiberwise hrow
  have hsum' : HasSum (fun x : ℕ × ℕ ↦ f (x.2, x.1)) (∑' x, f x) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsum
  have hC := hsum'.prod_fiberwise hcol
  have hw : ∀ j : ℕ, w * B ^ j ≠ 1 := fun j h ↦ by
    have hlt : ‖w * B ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hB.le)).trans_lt hw1
    rw [h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hT : ∑' x, f x = n20_T B a w := hC.unique (n20_hasSum_T hB0 hB a hw)
  rw [hT] at hR
  rw [n20_phi_eq hB0]
  refine (hR.mul_left (-(1 / qPochhammerInf (-s) B))).congr_fun fun n ↦ ?_
  have hsplit := qPochhammerInf_eq_qPochhammer_mul (-s) hB (n + 1)
  have hPn : qPochhammer (-s) B (n + 1) ≠ 0 := left_ne_zero_of_mul (hsplit ▸ hP)
  have hPn' : qPochhammerInf (-s * B ^ (n + 1)) B ≠ 0 := right_ne_zero_of_mul (hsplit ▸ hP)
  have hBn : B ^ n.choose 2 ≠ 0 := pow_ne_zero _ hB0
  have hBn' : B ^ n ≠ 0 := pow_ne_zero _ hB0
  have hξw : ξ = w * B := by rw [hwd]; field_simp
  generalize qPochhammerInf (-s * B ^ (n + 1)) B = Pn at hsplit hPn' ⊢
  rw [n20_h, choose_two_succ', pow_add, hsplit, hξw, mul_pow]
  field_simp

/-- **Theorem 78 (b)** (v81): `φ(ξ) := Σ_n h_n B^{n(n−1)/2} ξⁿ` (which converges for
`|ξ| < |B|`) equals `−(1/(−s; B)∞)·Σ_{j≥0} B^{j(j+1)/2}sʲ/((B; B)_j(1 − ξB^{j−1}))`, and the
second series converges for all `ξ ∉ B^{1−ℕ₀}`.

Scope: `B, s ∈ ℂ`, `0 < |B| < 1`, `1 + sBⁿ ≠ 0` for `n ≥ 0`; `h_n` is `n20_h`, the right side is
`n20_phi` (its definition), `n(n−1)/2` is `n.choose 2`, `j(j+1)/2` is `(j+1).choose 2`.
[formalises: v81 Theorem 78 (b)] -/
theorem n20_theorem78_b (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0) :
    (∀ ξ : ℂ, ‖ξ‖ < ‖B‖ →
      HasSum (fun n : ℕ ↦ n20_h B s n * B ^ n.choose 2 * ξ ^ n)
        (-(1 / qPochhammerInf (-s) B) * ∑' j : ℕ, B ^ (j + 1).choose 2 * s ^ j /
          (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1))))) ∧
    ∀ ξ : ℂ, (∀ j : ℕ, ξ * B ^ ((j : ℤ) - 1) ≠ 1) →
      Summable fun j : ℕ ↦ B ^ (j + 1).choose 2 * s ^ j /
        (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1))) :=
  ⟨fun _ hξ ↦ n20_hasSum_phi hB0 hB hs hξ, fun _ hξ ↦ n20_summable_phi hB0 hB s hξ⟩

/-! ### (c): the sums `H_ν`, `g_ν` -/

/-- `(−n)(−n−1)/2 = n(n+1)/2`. -/
theorem n20_zChoose2_neg (n : ℤ) : zChoose2 (-n) = zTri n := by
  have h1 := zChoose2_mul_two (-n)
  have h2 := zTri_mul_two n
  have : zChoose2 (-n) * 2 = zTri n * 2 := by rw [h1, h2]; ring
  omega

/-- `θ₁(yB^{−n}) = B^{−n(n+1)/2}yⁿθ₁(y)`. -/
theorem n20_theta_zpow (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {y : ℂ} (hy : y ≠ 0) (n : ℤ) :
    n20_theta B (y * B ^ (-n)) = B ^ (-zTri n) * y ^ n * n20_theta B y := by
  have h := jTheta_zpow_mul hB0 hB (neg_ne_zero.mpr hy) (-n)
  have e1 : zChoose2 (-n) = zTri n := n20_zChoose2_neg n
  have e2 : (-1 : ℂ) ^ (-n) * (-1) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
  rw [n20_theta, n20_theta, show -(y * B ^ (-n)) = B ^ (-n) * -y by ring, h, e1, neg_neg,
    neg_eq_neg_one_mul y, mul_zpow]
  linear_combination (B ^ (-zTri n) * y ^ n * jTheta B (-1 * y)) * e2

/-- `1/θ₁(yB^{−n}) = B^{n(n+1)/2}y^{−n}/θ₁(y)`. -/
theorem n20_inv_theta_zpow (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {y : ℂ} (hy : y ≠ 0) (n : ℤ) :
    1 / n20_theta B (y * B ^ (-n)) = B ^ zTri n * y ^ (-n) / n20_theta B y := by
  rw [n20_theta_zpow hB0 hB hy, zpow_neg, zpow_neg, one_div, mul_inv, mul_inv, inv_inv]
  ring

/-- `θ₁(x/B) = (x/B)·θ₁(x)`. -/
theorem n20_theta_div (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    n20_theta B (x / B) = x / B * n20_theta B x := by
  have h := n20_theta_zpow hB0 hB hx 1
  have e : zTri 1 = 1 := by decide
  rw [e, zpow_neg, zpow_one, zpow_one] at h
  rw [div_eq_mul_inv, h]
  ring

/-- `Σ_n ‖B‖^{n(n+1)/2}‖y‖^{−n} < ∞`. -/
theorem n20_summable_tri (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {y : ℂ} (hy : y ≠ 0) :
    Summable fun n : ℤ ↦ ‖B‖ ^ zTri n * ‖y‖ ^ (-n) := by
  have h := summable_norm_theta hB0 hB hy
  rw [← (Equiv.neg ℤ).summable_iff] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [n20_zChoose2_neg]

/-- `𝓛[1] = 1`: `Σ_{n∈ℤ} 1/θ₁(yB^{−n}) = 1` for `θ₁(y) ≠ 0`. -/
theorem n20_hasSum_inv_theta (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {y : ℂ} (hy : y ≠ 0)
    (hθ : n20_theta B y ≠ 0) : HasSum (fun n : ℤ ↦ 1 / n20_theta B (y * B ^ (-n))) 1 := by
  have h := hasSum_jTheta hB0 hB (neg_ne_zero.mpr hy)
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  have h2 := h.div_const (n20_theta B y)
  rw [show jTheta B (-y) / n20_theta B y = 1 by rw [n20_theta] at hθ ⊢; exact div_self hθ] at h2
  refine h2.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have e1 : zChoose2 (-n) = zTri n := n20_zChoose2_neg n
  have e2 : (-1 : ℂ) ^ (-n) * (-1) ^ (-n) = 1 := by
    rw [← mul_zpow]; norm_num
  rw [n20_inv_theta_zpow hB0 hB hy, e1, neg_eq_neg_one_mul y, mul_zpow]
  linear_combination (-(B ^ zTri n * y ^ (-n) / n20_theta B y)) * e2

/-- `φ` is bounded on the spiral `νB^ℤ`. -/
theorem n20_exists_norm_phi_le (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖n20_phi B s (ν * B ^ n)‖ ≤ M := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_zpow_mul hB0 hB hν0 hν
  refine ⟨‖-(1 / qPochhammerInf (-s) B)‖ *
    ((∑' j : ℕ, ‖eulerCoeff B j * (-s * B) ^ j‖) / c), by positivity, fun n ↦ ?_⟩
  rw [n20_phi_eq hB0, norm_mul]
  refine mul_le_mul_of_nonneg_left (n20_norm_T_le hB0 hB _ hc fun j ↦ ?_) (norm_nonneg _)
  have := h (n - 1 + j)
  rwa [show B ^ (n - 1 + j) * ν = ν * B ^ n / B * B ^ j by
    rw [zpow_add₀ hB0, zpow_sub_one₀ hB0, zpow_natCast]; ring] at this

/-- The series of `H_ν(x)` converges absolutely for `x ≠ 0`. -/
theorem n20_summable_norm_H (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) {x : ℂ} (hx : x ≠ 0) :
    Summable fun n : ℤ ↦ ‖n20_phi B s (ν * B ^ (-n)) / n20_theta B (ν * B ^ (-n) / x)‖ := by
  obtain ⟨M, hM0, hM⟩ := n20_exists_norm_phi_le hB0 hB s hν0 hν
  have hy : ν / x ≠ 0 := div_ne_zero hν0 hx
  have h := ((n20_summable_tri hB0 hB hy).div_const ‖n20_theta B (ν / x)‖).mul_left M
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [show ν * B ^ (-n) / x = ν / x * B ^ (-n) by ring, div_eq_mul_one_div,
    n20_inv_theta_zpow hB0 hB hy, norm_mul, norm_div, norm_mul, norm_zpow, norm_zpow]
  exact mul_le_mul_of_nonneg_right (hM _) (by positivity)

/-- `Σ_n φ(νB^{−n})/θ₁(νzB^{−n}) = z·g_ν(z)`. -/
theorem n20_hasSum_g (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ n20_phi B s (ν * B ^ (-n)) / n20_theta B (ν * z * B ^ (-n)))
      (z * n20_g B s ν z) := by
  have h := (n20_summable_norm_H hB0 hB s hν0 hν (one_div_ne_zero hz)).of_norm.hasSum
  rw [n20_g, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, n20_H]
  refine h.congr_fun fun n ↦ ?_
  rw [show ν * z * B ^ (-n) = ν * B ^ (-n) / (1 / z) by field_simp]

/-- **Theorem 78 (c)** (v81), the equation: `g_ν` satisfies `(E_{B,s})` off its poles. -/
theorem n20_g_feq (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : qPochhammerInf (-s) B ≠ 0) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (ν * z) ≠ 0) :
    n20_g B s ν z = 1 + z / B * n20_g B s ν (z / B) +
      s * (z / B ^ 2) * n20_g B s ν (z / B ^ 2) := by
  have hνz : ν * z ≠ 0 := mul_ne_zero hν0 hz
  have h0 := n20_hasSum_g hB0 hB s hν0 hν hz
  have h1 := n20_hasSum_g hB0 hB s hν0 hν (div_ne_zero hz hB0)
  have h2 := n20_hasSum_g hB0 hB s hν0 hν (div_ne_zero hz (pow_ne_zero 2 hB0))
  rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at h0 h1
  rw [← (Equiv.subRight (2 : ℤ)).hasSum_iff] at h2
  have h3 := ((h0.mul_left z⁻¹).sub h1).sub (h2.mul_left s)
  have h4 := n20_hasSum_inv_theta hB0 hB hνz hθ
  have key : z⁻¹ * (z * n20_g B s ν z) - z / B * n20_g B s ν (z / B) -
      s * (z / B ^ 2 * n20_g B s ν (z / B ^ 2)) = 1 := by
    refine h3.unique (h4.congr_fun fun n ↦ ?_)
    simp only [Function.comp_apply, Equiv.subRight_apply]
    have hBn : B ^ (-n) ≠ 0 := zpow_ne_zero _ hB0
    have hx : ν * z * B ^ (-(n - 1)) ≠ 0 := mul_ne_zero hνz (zpow_ne_zero _ hB0)
    have e0 : ν * z * B ^ (-n) = ν * z * B ^ (-(n - 1)) / B := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]; field_simp
    have e1 : ν * (z / B) * B ^ (-(n - 1)) = ν * z * B ^ (-n) := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]; field_simp
    have e2 : ν * (z / B ^ 2) * B ^ (-(n - 2)) = ν * z * B ^ (-n) := by
      rw [show -(n - 2) = -n + 2 by ring, zpow_add₀ hB0]; norm_cast; field_simp
    have e3 : ν * B ^ (-(n - 1)) = B * (ν * B ^ (-n)) := by
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]; ring
    have e4 : ν * B ^ (-(n - 2)) = B ^ 2 * (ν * B ^ (-n)) := by
      rw [show -(n - 2) = -n + 2 by ring, zpow_add₀ hB0]; norm_cast; ring
    have hξ : ∀ j : ℕ, ν * B ^ (-n) * B ^ j ≠ 1 := fun j h ↦ hν (n - j) (by
      rw [zpow_sub₀ hB0, zpow_natCast]
      have hBj : B ^ j ≠ 0 := pow_ne_zero _ hB0
      rw [zpow_neg] at h
      have hBn' : B ^ n ≠ 0 := zpow_ne_zero _ hB0
      field_simp at h ⊢
      linear_combination h)
    have hf := n20_phi_feq hB0 hB hs hξ
    have e5 : n20_theta B (ν * z * B ^ (-(n - 1))) =
        n20_theta B (ν * z * B ^ (-n)) / (ν * z * B ^ (-n)) := by
      rw [e0, n20_theta_div hB0 hB hx]
      have : ν * z * B ^ (-(n - 1)) / B ≠ 0 := div_ne_zero hx hB0
      field_simp
    have hθn : n20_theta B (ν * z * B ^ (-n)) ≠ 0 := by
      rw [n20_theta_zpow hB0 hB hνz]
      exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hB0) (zpow_ne_zero _ hνz)) hθ
    rw [e1, e2, e3, e4, e5]
    generalize n20_phi B s (B * (ν * B ^ (-n))) = φ1 at hf ⊢
    generalize n20_phi B s (B ^ 2 * (ν * B ^ (-n))) = φ2 at hf ⊢
    generalize n20_theta B (ν * z * B ^ (-n)) = Θ at hθn ⊢
    field_simp
    linear_combination hf
  rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul] at key
  linear_combination key

/-- The entire numerator `N(z) = Σ_n φ(νB^{−n})B^{n(n+1)/2}(νz)^{−n}` of `g_ν`:
`g_ν(z) = N(z)/(z·θ₁(νz))`. -/
noncomputable def n20_gNum (B s ν z : ℂ) : ℂ :=
  ∑' n : ℤ, n20_phi B s (ν * B ^ (-n)) * (B ^ zTri n * (ν * z) ^ (-n))

/-- `g_ν(z) = N(z)/(z·θ₁(νz))`. -/
theorem n20_g_eq_div (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) :
    n20_g B s ν z = n20_gNum B s ν z / (z * n20_theta B (ν * z)) := by
  have h0 := n20_hasSum_g hB0 hB s hν0 hν hz
  have hνz : ν * z ≠ 0 := mul_ne_zero hν0 hz
  have e : z * n20_g B s ν z = n20_gNum B s ν z / n20_theta B (ν * z) := by
    rw [n20_gNum, ← tsum_div_const]
    refine h0.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    rw [div_eq_mul_one_div, n20_inv_theta_zpow hB0 hB hνz]
    ring
  rw [div_mul_eq_div_div_swap, ← e]
  field_simp

/-- `N` is holomorphic on `ℂ ∖ {0}`. -/
theorem n20_differentiableOn_gNum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) : DifferentiableOn ℂ (n20_gNum B s ν) {0}ᶜ := by
  obtain ⟨M, hM0, hM⟩ := n20_exists_norm_phi_le hB0 hB s hν0 hν
  intro z₀ hz₀
  have hz₀' : z₀ ≠ 0 := hz₀
  have hr : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀'
  set U : Set ℂ := {z | ‖z₀‖ / 2 < ‖z‖ ∧ ‖z‖ < 2 * ‖z₀‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzU : z₀ ∈ U := ⟨by linarith, by linarith⟩
  have hU0 : ∀ z ∈ U, z ≠ 0 := fun z hz ↦ norm_pos_iff.mp ((by positivity : (0:ℝ) < ‖z₀‖ / 2).trans
    hz.1)
  have ha : ν * (z₀ / 2) ≠ 0 := mul_ne_zero hν0 (div_ne_zero hz₀' two_ne_zero)
  have hb : ν * (2 * z₀) ≠ 0 := mul_ne_zero hν0 (mul_ne_zero two_ne_zero hz₀')
  have hsum := ((n20_summable_tri hB0 hB ha).add (n20_summable_tri hB0 hB hb)).mul_left M
  have hd : DifferentiableOn ℂ (n20_gNum B s ν) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_) hUo fun n z hz ↦ ?_
    · intro z hz
      have hνz : ν * z ≠ 0 := mul_ne_zero hν0 (hU0 z hz)
      exact (((differentiableAt_id.const_mul ν).zpow (Or.inl hνz)).const_mul _).const_mul _
        |>.differentiableWithinAt
    · have hνn : 0 < ‖ν‖ := norm_pos_iff.mpr hν0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (hU0 z hz)
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_mul]
      refine mul_le_mul (hM _) ?_ (by positivity) hM0
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
      rcases le_or_gt 0 n with hn | hn
      · have h1 : (‖ν‖ * ‖z‖) ^ (-n) ≤ (‖ν‖ * (‖z₀‖ / 2)) ^ (-n) := by
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (by positivity)
            (zpow_le_zpow_left₀ hn (by positivity) (by nlinarith [hz.1]))
        have h2 : (0 : ℝ) ≤ (‖ν‖ * (2 * ‖z₀‖)) ^ (-n) := by positivity
        linarith
      · have h1 : (‖ν‖ * ‖z‖) ^ (-n) ≤ (‖ν‖ * (2 * ‖z₀‖)) ^ (-n) :=
          zpow_le_zpow_left₀ (by omega) (by positivity) (by nlinarith [hz.2])
        have h2 : (0 : ℝ) ≤ (‖ν‖ * (‖z₀‖ / 2)) ^ (-n) := by positivity
        linarith
  exact ((hd z₀ hzU).differentiableAt (hUo.mem_nhds hzU)).differentiableWithinAt

/-- `g_ν` is meromorphic on `ℂ ∖ {0}`. -/
theorem n20_meromorphicOn_g (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (s : ℂ) (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) : MeromorphicOn (n20_g B s ν) {0}ᶜ := by
  intro z₀ hz₀
  have hz₀' : z₀ ≠ 0 := hz₀
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hN : AnalyticAt ℂ (n20_gNum B s ν) z₀ :=
    (n20_differentiableOn_gNum hB0 hB s hν0 hν).analyticAt (hopen.mem_nhds hz₀)
  have hθ : AnalyticAt ℂ (fun z ↦ n20_theta B (ν * z)) z₀ := by
    have hd : DifferentiableOn ℂ (fun z ↦ n20_theta B (ν * z)) {0}ᶜ := fun z hz ↦ by
      have hz' : -(ν * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hν0 hz)
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ -(ν * z)) z :=
        (differentiableAt_id.const_mul ν).neg
      exact ((differentiableAt_jTheta hB hz').comp z h1).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hz₀)
  have hm : MeromorphicAt (fun z ↦ n20_gNum B s ν z / (z * n20_theta B (ν * z))) z₀ :=
    hN.meromorphicAt.div (analyticAt_id.meromorphicAt.mul hθ.meromorphicAt)
  refine hm.congr ?_
  have : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ ({0}ᶜ : Set ℂ) :=
    nhdsWithin_le_nhds (hopen.mem_nhds hz₀)
  filter_upwards [this] with z hz
  exact (n20_g_eq_div hB0 hB s hν0 hν hz).symm

/-- **Theorem 78 (c)** (v81): for `ν ∉ B^ℤ` the series
`H_ν(x) := Σ_{n∈ℤ} φ(νB^{−n})/θ₁(νB^{−n}/x)` converges for `x ≠ 0` (absolutely), and
`g_ν(z) := z⁻¹H_ν(1/z)` satisfies `(E_{B,s})` for `z ≠ 0`, `θ₁(νz) ≠ 0`; `g_ν` is meromorphic on
`ℂ ∖ {0}` (§0 item 1 of v81).

Scope: `B, s, ν ∈ ℂ`, `0 < |B| < 1`, `1 + sBⁿ ≠ 0` for `n ≥ 0`, `ν ≠ 0`; `θ₁(x) = j(−x; B)` is
`n20_theta`, `φ` is `n20_phi`, `H_ν`, `g_ν` are `n20_H`, `n20_g`. The convergence is stated for
every `x ≠ 0`: where `θ₁(ν/x) = 0` all terms are `0` by Lean's convention for division by zero,
so there the statement is empty; the equation carries the hypothesis `θ₁(νz) ≠ 0`. Meromorphy
is Mathlib's `MeromorphicOn`; more precisely `g_ν(z) = N(z)/(z·θ₁(νz))` with `N` holomorphic on
`ℂ ∖ {0}` (`n20_g_eq_div`, `n20_differentiableOn_gNum`).
[formalises: v81 Theorem 78 (c)] -/
theorem n20_theorem78_c (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) :
    (∀ x : ℂ, x ≠ 0 → Summable fun n : ℤ ↦
      ‖n20_phi B s (ν * B ^ (-n)) / n20_theta B (ν * B ^ (-n) / x)‖) ∧
    (∀ z : ℂ, z ≠ 0 → n20_theta B (ν * z) ≠ 0 →
      n20_g B s ν z = 1 + z / B * n20_g B s ν (z / B) +
        s * (z / B ^ 2) * n20_g B s ν (z / B ^ 2)) ∧
    MeromorphicOn (n20_g B s ν) {0}ᶜ :=
  ⟨fun _ hx ↦ n20_summable_norm_H hB0 hB s hν0 hν hx,
    fun _ hz hθ ↦ n20_g_feq hB0 hB (n20_Pinf_ne_zero hB hs) hν0 hν hz hθ,
    n20_meromorphicOn_g hB0 hB s hν0 hν⟩

/-- **Theorem 78** (v81). Let `0 < |B| < 1`, `−s ∉ B^{−ℕ₀}`, `θ₁(x) = Σ_n B^{n(n−1)/2}xⁿ` and
`ν ∉ B^ℤ`.
(a) The only solution of `(E_{B,s})` of the form `z⁻¹Σ_{n≥0} h_n z^{−n}` is
`h_n = −B^{−n(n+1)/2}/(−s; B)_{n+1}`.
(b) `φ(ξ) := Σ h_n B^{n(n−1)/2}ξⁿ = −(1/(−s; B)∞)·Σ_{j≥0} B^{j(j+1)/2}sʲ/((B; B)_j(1 − ξB^{j−1}))`.
(c) `H_ν(x) := Σ_{n∈ℤ} φ(νB^{−n})/θ₁(νB^{−n}/x)` converges for `x ≠ 0`, `θ₁(ν/x) ≠ 0`, and
`g_ν(z) := z⁻¹H_ν(1/z)` satisfies `(E_{B,s})`; it is meromorphic on `ℂ ∖ {0}`.

Scope: `B, s, ν ∈ ℂ`; `−s ∉ B^{−ℕ₀}` as `1 + sBⁿ ≠ 0` for `n ≥ 0`. (a) is the formal statement
of `n20_theorem78_a` in `ℂ⟦x⟧`, `x = 1/z`: `x·Ĥ(x) = 1 + Ĥ(Bx) + s·Ĥ(B²x)` iff `Ĥ = Σ h_n xⁿ`.
(b): the power series converges to `n20_phi` for `|ξ| < |B|`, and the series of `n20_phi`
converges for every `ξ ∉ B^{1−ℕ₀}`. (c) as in `n20_theorem78_c`: absolute convergence for every
`x ≠ 0` (all terms vanish where `θ₁(ν/x) = 0`), the equation for `z ≠ 0`, `θ₁(νz) ≠ 0`, and
`MeromorphicOn`. `θ₁(x) = j(−x; B)` (`n20_theta`; the series is `hasSum_jTheta`).
[formalises: v81 Theorem 78] -/
theorem n20_theorem78 (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hs : ∀ n : ℕ, 1 + s * B ^ n ≠ 0)
    (hν0 : ν ≠ 0) (hν : ∀ k : ℤ, ν ≠ B ^ k) :
    (∀ H : PowerSeries ℂ, PowerSeries.X * H = 1 + PowerSeries.rescale B H +
        PowerSeries.C s * PowerSeries.rescale (B ^ 2) H ↔
      H = PowerSeries.mk fun n ↦ -(B ^ (n + 1).choose 2)⁻¹ / qPochhammer (-s) B (n + 1)) ∧
    ((∀ ξ : ℂ, ‖ξ‖ < ‖B‖ →
      HasSum (fun n : ℕ ↦ -(B ^ (n + 1).choose 2)⁻¹ / qPochhammer (-s) B (n + 1) *
          B ^ n.choose 2 * ξ ^ n)
        (-(1 / qPochhammerInf (-s) B) * ∑' j : ℕ, B ^ (j + 1).choose 2 * s ^ j /
          (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1))))) ∧
      ∀ ξ : ℂ, (∀ j : ℕ, ξ * B ^ ((j : ℤ) - 1) ≠ 1) →
        Summable fun j : ℕ ↦ B ^ (j + 1).choose 2 * s ^ j /
          (qPochhammer B B j * (1 - ξ * B ^ ((j : ℤ) - 1)))) ∧
    (∀ x : ℂ, x ≠ 0 → Summable fun n : ℤ ↦
      ‖n20_phi B s (ν * B ^ (-n)) / n20_theta B (ν * B ^ (-n) / x)‖) ∧
    (∀ z : ℂ, z ≠ 0 → n20_theta B (ν * z) ≠ 0 →
      n20_g B s ν z = 1 + z / B * n20_g B s ν (z / B) +
        s * (z / B ^ 2) * n20_g B s ν (z / B ^ 2)) ∧
    MeromorphicOn (n20_g B s ν) {0}ᶜ :=
  ⟨n20_theorem78_a hB0 hs, n20_theorem78_b hB0 hB hs, n20_theorem78_c hB0 hB hs hν0 hν⟩

end MockTheta.N20
