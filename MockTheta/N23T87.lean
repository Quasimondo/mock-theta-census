module

public import MockTheta.N23T86
import Mathlib.Tactic

/-!
# Theorem 87 (v86) over `ℂ`: the relations of `Θ_d`

Notation of `MockTheta.N23Defs`: `Q = s⁴`, `r = Q^{1/2} = s²`, `0 < |s| < 1`,
`Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d) = appellLerch (−ζ/s) s² d` for a direction `d ≠ 0`,
`d ∉ r^ℤ`. The poles of `Θ_d` at `ζ ≠ 0` are the `ζ` with `−ζd/s ∈ r^ℤ`.

* `n23_pole_iff`: `j(d²s²ζ²; Q) ≠ 0` if and only if `−ζd/s ∉ r^ℤ` and `ζd/s ∉ r^ℤ`
  (`z = −ζ²` is off the set `−d^{−2}Q^{ℤ+1/2}`);
* `n23_Theta_rel`: (a), `Θ_d(ζ) − ζQ^{−3/4}·Θ_d(ζQ^{−1/2}) = 1`;
* `n23_L_Ghat`: `Ĝ_d` solves `Ĝ(z) − (z/Q)·Ĝ(z/Q) + (z/Q²)·Ĝ(z/Q²) = 1` off the poles;
* `n23_Theta_inv`: (b), `Θ_d(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²·Θ_{1/d}(1/ζ) = 0`; `n23_Theta_mean`,
  `n23_Theta_mean_one`, `n23_Theta_mean_neg_one`: the mean over `d` and `1/d`;
* `n23_hasSum_That`: (c), `𝒯̂_d(ζ) = Σ_j [(−ζ)ʲQ^{j²/4}/(Q; Q)_j]·m(−ζQ^{−(2j+1)/4}, Q^{1/2}, d)`.

The statements on analyticity and the tagged theorems are in `MockTheta.N23T87Mero`.
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic

variable {s : ℂ}

/-- `|r| < 1` for `r = s²`. -/
theorem n23_norm_r_lt (hs : ‖s‖ < 1) : ‖s ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)

/-- `(rᵏ)² = Qᵏ`. -/
theorem n23_zpow_sq (s : ℂ) (k : ℤ) : ((s ^ 2) ^ k) ^ 2 = (s ^ 4) ^ k := by
  rw [sq, ← mul_zpow]
  congr 1
  ring

/-! ### The pole set -/

/-- The pole set of `Ĝ_d`: `d²s²ζ² ∉ Q^ℤ` (that is `z = −ζ² ∉ −d^{−2}Q^{ℤ+1/2}`) if and only
if `−ζd/s ∉ r^ℤ` and `ζd/s ∉ r^ℤ` (`ζ` and `−ζ` are not poles of `Θ_d`). -/
theorem n23_pole_iff (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0) (hζ : ζ ≠ 0) :
    jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0 ↔
      (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) ∧ ∀ k : ℤ, ζ / s * d ≠ (s ^ 2) ^ k := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hu0 : d ^ 2 * s ^ 2 * ζ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0)) (pow_ne_zero 2 hζ)
  have e1 : d ^ 2 * s ^ 2 * ζ ^ 2 = s ^ 4 * (-ζ / s * d) ^ 2 := by field_simp
  have e2 : d ^ 2 * s ^ 2 * ζ ^ 2 = s ^ 4 * (ζ / s * d) ^ 2 := by field_simp
  rw [Ne, jTheta_eq_zero_iff hQ0 (n23_norm_Q_lt hs) hu0]
  constructor
  · intro h
    refine ⟨fun k hk ↦ h ⟨k + 1, ?_⟩, fun k hk ↦ h ⟨k + 1, ?_⟩⟩
    · rw [e1, hk, n23_zpow_sq, zpow_add_one₀ hQ0, mul_comm]
    · rw [e2, hk, n23_zpow_sq, zpow_add_one₀ hQ0, mul_comm]
  · rintro ⟨h1, h2⟩ ⟨k, hk⟩
    have e : (ζ / s * d) ^ 2 = ((s ^ 2) ^ (k - 1)) ^ 2 := by
      rw [n23_zpow_sq, zpow_sub_one₀ hQ0, ← hk, e2]
      field_simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
    · exact h2 _ h
    · exact h1 (k - 1) (by rw [neg_div, neg_mul, h, neg_neg])

/-- The pole set is stable under `ζ ↦ ζQ^{−1/2}`. -/
theorem n23_pole_div (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0) (hζ : ζ ≠ 0)
    (hθ : jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0) :
    jTheta (s ^ 4) (d ^ 2 * s ^ 2 * (ζ / s ^ 2) ^ 2) ≠ 0 := fun h0 ↦ by
  have hu0 : d ^ 2 * s ^ 2 * (ζ / s ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0))
      (pow_ne_zero 2 (div_ne_zero hζ (pow_ne_zero 2 hs0)))
  have h := jTheta_mul_q (pow_ne_zero 4 hs0) (n23_norm_Q_lt hs) hu0
  rw [h0, zero_div, neg_zero,
    show s ^ 4 * (d ^ 2 * s ^ 2 * (ζ / s ^ 2) ^ 2) = d ^ 2 * s ^ 2 * ζ ^ 2 by field_simp] at h
  exact hθ h

/-- The pole set is stable under `ζ ↦ ζ/Q`. -/
theorem n23_pole_div_four (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0) (hζ : ζ ≠ 0)
    (hθ : jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0) :
    jTheta (s ^ 4) (d ^ 2 * s ^ 2 * (ζ / s ^ 4) ^ 2) ≠ 0 := by
  have h := n23_pole_div hs0 hs hd0 (div_ne_zero hζ (pow_ne_zero 2 hs0))
    (n23_pole_div hs0 hs hd0 hζ hθ)
  rwa [div_div, ← pow_add] at h

/-! ### (a) -/

/-- **Theorem 87 (a)** (v86), the relation: `Θ_d(ζ) − ζQ^{−3/4}·Θ_d(ζQ^{−1/2}) = 1` for
`d ∉ r^ℤ`, where `ζ ≠ 0` is not a pole of `Θ_d` (`−ζd/s ∉ r^ℤ`). -/
theorem n23_Theta_rel (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0) (hp : ∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) :
    n23_Theta s d ζ - ζ / s ^ 3 * n23_Theta s d (ζ / s ^ 2) = 1 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hx0 : -(ζ / s ^ 2) / s ≠ 0 := div_ne_zero (neg_ne_zero.mpr (div_ne_zero hζ hr0)) hs0
  have hxz : ∀ k : ℤ, -(ζ / s ^ 2) / s * d ≠ (s ^ 2) ^ k := fun k hk ↦ hp (k + 1) (by
    rw [zpow_add_one₀ hr0, ← hk]
    field_simp)
  have h := appellLerch_q_mul hr0 (n23_norm_r_lt hs) hx0 hd0 hd hxz
  rw [show s ^ 2 * (-(ζ / s ^ 2) / s) = -ζ / s by field_simp] at h
  simp only [n23_Theta]
  rw [h]
  field_simp
  ring

/-- **Theorem 87 (a)** (v86), the equation: `Ĝ_d` solves the equation of `𝒢` at `q = 1/Q`,
`Ĝ(z) − (z/Q)·Ĝ(z/Q) + (z/Q²)·Ĝ(z/Q²) = 1` at `z = −ζ²`, for `ζ ≠ 0` off the pole set
`d²s²ζ² ∈ Q^ℤ` (`z ∈ −d^{−2}Q^{ℤ+1/2}`). In the shape of `MockTheta.V89.ve_L` at the base
`Q = s⁴`. -/
theorem n23_L_Ghat (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0)
    (hθ : jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0) :
    n23_Ghat s d ζ - -ζ ^ 2 / s ^ 4 * n23_Ghat s d (ζ / s ^ 2) +
      -ζ ^ 2 / (s ^ 4) ^ 2 * n23_Ghat s d (ζ / s ^ 4) = 1 := by
  set Λ : Set ℂ := {x | x ≠ 0 ∧ jTheta (s ^ 4) (d ^ 2 * s ^ 2 * x ^ 2) ≠ 0} with hΛ
  have hneg : ∀ x ∈ Λ, -x ∈ Λ := fun x hx ↦ ⟨neg_ne_zero.mpr hx.1, by
    rw [neg_sq]
    exact hx.2⟩
  have hsh : ∀ x ∈ Λ, x / s ^ 2 ∈ Λ := fun x hx ↦
    ⟨div_ne_zero hx.1 (pow_ne_zero 2 hs0), n23_pole_div hs0 hs hd0 hx.1 hx.2⟩
  have hΘ : ∀ x ∈ Λ, n23_Theta s d x - x / s ^ 3 * n23_Theta s d (x / s ^ 2) = 1 := fun x hx ↦
    n23_Theta_rel hs0 hs hd0 hd hx.1 ((n23_pole_iff hs0 hs hd0 hx.1).mp hx.2).1
  have h := n23_theorem86_c hs0 hs Λ hneg hsh (n23_Theta s d) hΘ (ζ := ζ) ⟨hζ, hθ⟩
  rw [n23_Ghat_eq, n23_Ghat_eq, n23_Ghat_eq]
  linear_combination h

/-! ### (b) -/

/-- **Theorem 87 (b)** (v86), the relation: `Θ_d(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²·Θ_{1/d}(1/ζ) = 0` for
`d ∉ r^ℤ`, where `ζ ≠ 0` is not a pole of `Θ_d`. -/
theorem n23_Theta_inv (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0) (hp : ∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) :
    n23_Theta s d ζ + s / ζ + (ζ ^ 2)⁻¹ * n23_Theta s d⁻¹ ζ⁻¹ = 0 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_norm_r_lt hs
  have hx0 : -ζ / s ≠ 0 := div_ne_zero (neg_ne_zero.mpr hζ) hs0
  have h1 := appellLerch_inv hr0 hr hx0 hd0
  have hx0' : -ζ⁻¹ / s ≠ 0 := div_ne_zero (neg_ne_zero.mpr (inv_ne_zero hζ)) hs0
  have hdinv : ∀ k : ℤ, d⁻¹ ≠ (s ^ 2) ^ k := fun k hk ↦ hd (-k) (by rw [zpow_neg, ← hk, inv_inv])
  have hxz : ∀ k : ℤ, -ζ⁻¹ / s * d⁻¹ ≠ (s ^ 2) ^ k := fun k hk ↦ hp (-k - 1) (by
    rw [zpow_sub_one₀ hr0, zpow_neg, ← hk]
    field_simp)
  have h2 := appellLerch_q_mul hr0 hr hx0' (inv_ne_zero hd0) hdinv hxz
  rw [show s ^ 2 * (-ζ⁻¹ / s) = (-ζ / s)⁻¹ by field_simp, h1] at h2
  simp only [n23_Theta]
  linear_combination (norm := (field_simp; ring)) (-(s / ζ)) * h2

/-- **Theorem 87 (b)** (v86), the mean over `d` and `1/d` satisfies "the bilateral theta
series is `0`": with `M = ½(Θ_d + Θ_{1/d})`, `M(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²·M(1/ζ) = 0`. -/
theorem n23_Theta_mean (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0) (hp : ∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k)
    (hp' : ∀ k : ℤ, -ζ / s * d⁻¹ ≠ (s ^ 2) ^ k) :
    (n23_Theta s d ζ + n23_Theta s d⁻¹ ζ) / 2 + s / ζ +
      (ζ ^ 2)⁻¹ * ((n23_Theta s d ζ⁻¹ + n23_Theta s d⁻¹ ζ⁻¹) / 2) = 0 := by
  have hdinv : ∀ k : ℤ, d⁻¹ ≠ (s ^ 2) ^ k := fun k hk ↦ hd (-k) (by rw [zpow_neg, ← hk, inv_inv])
  have h1 := n23_Theta_inv hs0 hs hd0 hd hζ hp
  have h2 := n23_Theta_inv hs0 hs (inv_ne_zero hd0) hdinv hζ hp'
  rw [inv_inv] at h2
  linear_combination (1 / 2) * h1 + (1 / 2) * h2

/-- **Theorem 87 (b)** (v86), the value of the mean at `ζ = 1`: `−½Q^{1/4}`. -/
theorem n23_Theta_mean_one (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hp : ∀ k : ℤ, -d / s ≠ (s ^ 2) ^ k) :
    (n23_Theta s d 1 + n23_Theta s d⁻¹ 1) / 2 = -s / 2 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have h1 : ∀ k : ℤ, -1 / s * d ≠ (s ^ 2) ^ k := fun k hk ↦ hp k (by rw [← hk]; ring)
  have h2 : ∀ k : ℤ, -1 / s * d⁻¹ ≠ (s ^ 2) ^ k := fun k hk ↦ hp (-k - 1) (by
    rw [zpow_sub_one₀ hr0, zpow_neg, ← hk]
    field_simp)
  have h := n23_Theta_mean hs0 hs hd0 hd one_ne_zero h1 h2
  rw [inv_one, one_pow, inv_one, one_mul, div_one] at h
  linear_combination (1 / 2) * h

/-- **Theorem 87 (b)** (v86), the value of the mean at `ζ = −1`: `+½Q^{1/4}`. -/
theorem n23_Theta_mean_neg_one (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hp : ∀ k : ℤ, d / s ≠ (s ^ 2) ^ k) :
    (n23_Theta s d (-1) + n23_Theta s d⁻¹ (-1)) / 2 = s / 2 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have h1 : ∀ k : ℤ, - -1 / s * d ≠ (s ^ 2) ^ k := fun k hk ↦ hp k (by rw [← hk]; ring)
  have h2 : ∀ k : ℤ, - -1 / s * d⁻¹ ≠ (s ^ 2) ^ k := fun k hk ↦ hp (-k - 1) (by
    rw [zpow_sub_one₀ hr0, zpow_neg, ← hk]
    field_simp)
  have h := n23_Theta_mean hs0 hs hd0 hd (neg_ne_zero.mpr one_ne_zero) h1 h2
  rw [inv_neg, inv_one, neg_one_sq, inv_one, one_mul] at h
  linear_combination (1 / 2) * h

/-! ### (c) -/

/-- Iterating (a): `Θ_d(ζ) = Σ_{n<j} ζⁿQ^{−n(n+2)/4} + ζʲQ^{−j(j+2)/4}·Θ_d(ζQ^{−j/2})`. -/
theorem n23_Theta_iter (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0) (hp : ∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k)
    (j : ℕ) :
    n23_Theta s d ζ = ∑ n ∈ range j, ζ ^ n * (s ^ (n * (n + 2)))⁻¹ +
      ζ ^ j * (s ^ (j * (j + 2)))⁻¹ * n23_Theta s d (ζ / s ^ (2 * j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsj : s ^ (2 * j) ≠ 0 := pow_ne_zero _ hs0
    have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    have hp' : ∀ k : ℤ, -(ζ / s ^ (2 * j)) / s * d ≠ (s ^ 2) ^ k := fun k hk ↦ hp (k + j) (by
      rw [zpow_add₀ hr0, ← hk, zpow_natCast, ← pow_mul]
      field_simp)
    have h := n23_Theta_rel hs0 hs hd0 hd (div_ne_zero hζ hsj) hp'
    rw [show ζ / s ^ (2 * j) / s ^ 2 = ζ / s ^ (2 * (j + 1)) by
      rw [div_div, ← pow_add, mul_add_one]] at h
    rw [ih, sum_range_succ]
    linear_combination (norm := (field_simp; ring)) (ζ ^ j * (s ^ (j * (j + 2)))⁻¹) * h

/-- Summation by parts with Euler's series:
`Σ_j [(−1)ʲQ^{j(j+1)/2}/(Q; Q)_j]·Σ_{n<j} ζⁿQ^{−n(n+2)/4} = Tt(ζ)` (the double series converges
absolutely). -/
theorem n23_hasSum_eu_partial (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    HasSum (fun j : ℕ ↦ n23_eu s j * ∑ n ∈ range j, ζ ^ n * (s ^ (n * (n + 2)))⁻¹)
      (n23_Tt s ζ) := by
  have hQ := n23_norm_Q_lt hs
  set F : ℕ × ℕ → ℂ := fun p ↦
    ζ ^ p.1 * (s ^ (p.1 * (p.1 + 2)))⁻¹ * n23_eu s (p.2 + (p.1 + 1)) with hF
  have hFn : Summable fun p ↦ ‖F p‖ := by
    have h1 := n23_summable_sq (norm_pos_iff.mpr hs0) hs ‖ζ‖
    have h2 := (summable_geometric_of_lt_one (norm_nonneg (s ^ 4)) hQ).div_const
      (qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖)
    have hP := qPochhammerInf_norm_pos hQ
    exact (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) fun _ ↦ by positivity).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ n23_norm_Tt_term_le hs0 hs ζ p.1 p.2
  have hsum := hFn.of_norm.hasSum
  -- rows: the terms of `Tt`
  have hrow : ∀ n : ℕ, HasSum (fun k : ℕ ↦ F (n, k))
      (ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_tail s n) := fun n ↦
    (n23_hasSum_tail hs0 hs n).mul_left _
  have hS : ∑' p, F p = n23_Tt s ζ :=
    (hsum.prod_fiberwise hrow).unique (n23_hasSum_Tt hs0 hs ζ)
  rw [hS] at hsum
  -- antidiagonals: `j = n + k + 1`
  have hA := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff (f := F)).mpr hsum
  have hB := hA.sigma fun m ↦ hasSum_fintype _
  have hC : HasSum (fun m : ℕ ↦ n23_eu s (m + 1) *
      ∑ n ∈ range (m + 1), ζ ^ n * (s ^ (n * (n + 2)))⁻¹) (n23_Tt s ζ) := by
    refine hB.congr_fun fun m ↦ ?_
    symm
    calc ∑ c : antidiagonal m,
          (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨m, c⟩
        = ∑ p ∈ antidiagonal m, F p := Finset.sum_coe_sort (antidiagonal m) F
      _ = ∑ p ∈ antidiagonal m, n23_eu s (m + 1) * (ζ ^ p.1 * (s ^ (p.1 * (p.1 + 2)))⁻¹) :=
          sum_congr rfl fun p hp ↦ by
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            simp only [hF]
            rw [show p.2 + (p.1 + 1) = m + 1 by omega]
            ring
      _ = _ := by
          rw [← mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hD := (hasSum_nat_add_iff 1
    (f := fun j : ℕ ↦ n23_eu s j * ∑ n ∈ range j, ζ ^ n * (s ^ (n * (n + 2)))⁻¹)).mp hC
  simp only [sum_range_one, range_zero, sum_empty, mul_zero, add_zero] at hD
  exact hD

/-- **Theorem 87 (c)** (v86):
`𝒯̂_d(ζ) = Σ_{j≥0} [(−ζ)ʲQ^{j²/4}/(Q; Q)_j]·m(−ζQ^{−(2j+1)/4}, Q^{1/2}, d)` for `d ∉ r^ℤ`,
where `ζ ≠ 0` is not a pole of `Θ_d`. -/
theorem n23_hasSum_That (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0) (hp : ∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) :
    HasSum (fun j : ℕ ↦ (-ζ) ^ j * s ^ (j ^ 2) / qPochhammer (s ^ 4) (s ^ 4) j *
        appellLerch (-ζ / s ^ (2 * j + 1)) (s ^ 2) d) (n23_That s d ζ) := by
  have h1 := (n23_hasSum_eu hs0 hs).mul_right (n23_Theta s d ζ)
  have h2 := n23_hasSum_eu_partial hs0 hs ζ
  refine (h1.sub h2).congr_fun fun j ↦ ?_
  have h3 := n23_Theta_iter hs0 hs hd0 hd hζ hp j
  have e : n23_Theta s d (ζ / s ^ (2 * j)) = appellLerch (-ζ / s ^ (2 * j + 1)) (s ^ 2) d := by
    rw [n23_Theta, pow_succ s (2 * j), neg_div, div_div, neg_div]
  rw [← n23_eu_mul hs0 hs ζ j, ← e]
  linear_combination (-(n23_eu s j)) * h3

end MockTheta.N23
