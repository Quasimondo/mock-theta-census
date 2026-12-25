module

public import MockTheta.N23Defs
import Mathlib.Tactic

/-!
# The function `τ` of Observation M7 (v89): the elementary statements

`τ(d) = λ_r(d) − ½ − λ_Q(μ)` with `μ = d²r`, `r = Q^{1/2} = s²`, `Q = s⁴` (`n23_tau`), where
`λ_B(t) = t·(d/dt) log j(t; B)` (`n20_lam`). v89 §0 item 3: `τ` is an elliptic function of `d`
for the base `Q^{1/2}`, with `τ(1/d) = −τ(d)`; `τ(−1) = 0`, `τ(±i) ≠ 0`.

Results:

* `n23_lam_mul_zpow`: `λ_B(t·Bᵏ) = λ_B(t) − k` for `k ∈ ℤ`, from (λ1);
* `n23_lam_of_sq_eq_zpow`: `2λ_B(t) = 1 − m` for `t² = Bᵐ`, `t ∉ B^ℤ`, from (λ1), (λ2);
* `n23_lam_sqrt_inv`: `λ_r(d₀) = 1 − k` for `d₀²r = Qᵏ`;
* `n23_tau_mul`: `τ(rd) = τ(d)`; `n23_tau_inv`: `τ(1/d) = −τ(d)`; `n23_tau_neg_one`:
  `τ(−1) = 0`;
* `n23_tau_I`: `2τ(i) = s·J_r³·j_r(−1)·j_r(i/s)·j_r(−si)/(j_r(s)·j_r(−s)·j_r(i)·j_r(−i))`, from
  `QSeries.AppellLerch.thetaEll_sub` at `x = −1`, `ζ = i`, `z₀ = s`;
* `n23_tau_I_ne_zero`: `τ(±i) ≠ 0`;
* `n23_obsM7_tau`: the four statements about `τ` together.
-/

@[expose] public section

namespace MockTheta.N23

open QSeries.AppellLerch QSeries.Identities MockTheta.N20

variable {B s : ℂ}

/-! ### Powers of `s` -/

theorem n23_tau_norm_sq (hs : ‖s‖ < 1) : ‖s ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero

theorem n23_tau_norm_four (hs : ‖s‖ < 1) : ‖s ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (by norm_num)

theorem n23_tau_sq_zpow (s : ℂ) (k : ℤ) : (s ^ 2) ^ k = s ^ (2 * k) := by
  rw [zpow_mul]; norm_cast

theorem n23_tau_four_zpow (s : ℂ) (k : ℤ) : (s ^ 4) ^ k = s ^ (4 * k) := by
  rw [zpow_mul]; norm_cast

/-- `u·sᵃ ≠ sᵇ` for `|u| = 1` and `a ≠ b`, `0 < |s| < 1`. -/
theorem n23_tau_unit_mul_zpow_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {u : ℂ} (hu : ‖u‖ = 1) {a b : ℤ}
    (hab : a ≠ b) : u * s ^ a ≠ s ^ b := by
  intro h
  have h' := congrArg norm h
  rw [norm_mul, hu, one_mul, norm_zpow, norm_zpow] at h'
  exact hab (zpow_right_injective₀ (norm_pos_iff.mpr hs0) hs.ne h')

/-- `u ∉ s^ℤ` for `|u| = 1`, `u ≠ 1`, `0 < |s| < 1`. -/
theorem n23_tau_unit_ne_zpow (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1)
    (k : ℤ) : u ≠ s ^ k := by
  intro h
  rcases eq_or_ne k 0 with rfl | hk
  · exact hu1 (by simpa using h)
  · exact n23_tau_unit_mul_zpow_ne hs0 hs hu (a := 0) (b := k) (Ne.symm hk) (by simpa using h)

/-! ### `λ` on `t·B^ℤ` and at the square roots of `B^ℤ` -/

/-- `λ_B(t·Bᵏ) = λ_B(t) − k` for `t ∉ B^ℤ`, `k ∈ ℤ`: (λ1) of v89, iterated. -/
theorem n23_lam_mul_zpow (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0)
    (hj : jTheta B t ≠ 0) (k : ℤ) : n20_lam B (t * B ^ k) = n20_lam B t - k := by
  have hjk : ∀ k : ℤ, jTheta B (t * B ^ k) ≠ 0 := fun k ↦ by
    rw [mul_comm, jTheta_zpow_mul hB0 hB ht k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ hB0)) (zpow_ne_zero _ ht)) hj
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := n20_lam_div hB0 hB (mul_ne_zero ht (zpow_ne_zero ((k : ℤ) + 1) hB0)) (hjk (k + 1))
    rw [show t * B ^ ((k : ℤ) + 1) / B = t * B ^ (k : ℤ) by rw [zpow_add_one₀ hB0]; field_simp,
      ih] at h
    push_cast at h ⊢
    linear_combination -h
  | pred k ih =>
    have h := n20_lam_div hB0 hB (mul_ne_zero ht (zpow_ne_zero (-(k : ℤ)) hB0)) (hjk (-k))
    rw [show t * B ^ (-(k : ℤ)) / B = t * B ^ (-(k : ℤ) - 1) by
      rw [zpow_sub_one₀ hB0]; field_simp, ih] at h
    push_cast at h ⊢
    linear_combination h

/-- `2λ_B(t) = 1 − m` for `t² = Bᵐ`, `t ∉ B^ℤ`: by (λ1), (λ2) of v89, since `1/t = t·B^{−m}`. -/
theorem n23_lam_of_sq_eq_zpow (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0)
    (hj : jTheta B t ≠ 0) {m : ℤ} (h : t ^ 2 = B ^ m) : 2 * n20_lam B t = 1 - m := by
  have h1 := n20_lam_inv hB ht hj
  have h2 := n23_lam_mul_zpow hB0 hB ht hj (-m)
  have e : t * B ^ (-m) = t⁻¹ := by
    rw [zpow_neg, ← h]; field_simp
  rw [e] at h2
  push_cast at h2
  linear_combination h1 - h2

/-- `λ_r(d₀) = 1 − k` for `d₀²r = Qᵏ` (`r = s²`, `Q = s⁴`): the points where the direction
`μ = d²r` is in `Q^ℤ`. Such a `d₀` is not in `r^ℤ`. -/
theorem n23_lam_sqrt_inv (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d₀ : ℂ} {k : ℤ}
    (h : d₀ ^ 2 * s ^ 2 = (s ^ 4) ^ k) : n20_lam (s ^ 2) d₀ = 1 - k := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_tau_norm_sq hs
  have hd0 : d₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, zero_mul] at h
    exact zpow_ne_zero k (pow_ne_zero 4 hs0) h.symm
  have hsq : d₀ ^ 2 = (s ^ 2) ^ (2 * k - 1) := by
    have h4 := h
    rw [n23_tau_four_zpow] at h4
    rw [zpow_sub_one₀ hr0, n23_tau_sq_zpow, show (2 * (2 * k) : ℤ) = 4 * k by ring, ← h4]
    field_simp
  have hd : ∀ j : ℤ, d₀ ≠ (s ^ 2) ^ j := fun j hj ↦ by
    have e : ((s ^ 2) ^ j) ^ 2 = (s ^ 2) ^ (j * 2) := by
      rw [zpow_mul]; norm_cast
    rw [hj, e] at hsq
    exact n23_tau_unit_mul_zpow_ne hr0 hr (u := 1) (a := j * 2) (b := 2 * k - 1) (by simp)
      (by omega) (by rw [one_mul]; exact hsq)
  have h2 := n23_lam_of_sq_eq_zpow hr0 hr hd0 (jTheta_ne_zero hr0 hr hd0 hd) hsq
  push_cast at h2
  linear_combination h2 / 2

/-! ### `τ` -/

/-- `τ(rd) = τ(d)`: `τ` is elliptic in `d` for the base `r = Q^{1/2}` (v89 §0 item 3). -/
theorem n23_tau_mul (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) :
    n23_tau s (s ^ 2 * d) = n23_tau s d := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hr := n23_tau_norm_sq hs
  have hQ := n23_tau_norm_four hs
  have hμ0 : d ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) hr0
  have h1 := n23_lam_mul_zpow hr0 hr hd0 (jTheta_ne_zero hr0 hr hd0 hd) 1
  have h2 := n23_lam_mul_zpow hQ0 hQ hμ0 (jTheta_ne_zero hQ0 hQ hμ0 hμ) 1
  rw [zpow_one] at h1 h2
  rw [n23_tau, n23_tau, show s ^ 2 * d = d * s ^ 2 by ring,
    show (d * s ^ 2) ^ 2 * s ^ 2 = d ^ 2 * s ^ 2 * s ^ 4 by ring, h1, h2]
  push_cast
  ring

/-- `τ(1/d) = −τ(d)` (v89 §0 item 3, §4): by (λ2), and the direction of `1/d` is `Q/μ`. -/
theorem n23_tau_inv (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) :
    n23_tau s d⁻¹ = -n23_tau s d := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hr := n23_tau_norm_sq hs
  have hQ := n23_tau_norm_four hs
  have hμ0 : d ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) hr0
  have hjμ := jTheta_ne_zero hQ0 hQ hμ0 hμ
  have h1 := n20_lam_inv hr hd0 (jTheta_ne_zero hr0 hr hd0 hd)
  have h2 := n20_lam_inv hQ hμ0 hjμ
  have hjμi : jTheta (s ^ 4) (d ^ 2 * s ^ 2)⁻¹ ≠ 0 := by
    rw [jTheta_inv hQ hμ0]; exact neg_ne_zero.mpr (div_ne_zero hjμ hμ0)
  have h3 := n23_lam_mul_zpow hQ0 hQ (inv_ne_zero hμ0) hjμi 1
  rw [zpow_one] at h3
  rw [n23_tau, n23_tau, show d⁻¹ ^ 2 * s ^ 2 = (d ^ 2 * s ^ 2)⁻¹ * s ^ 4 by field_simp, h3]
  push_cast
  linear_combination h1 - h2

/-- `−1 ∉ r^ℤ`. -/
theorem n23_tau_neg_one_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℤ) : (-1 : ℂ) ≠ (s ^ 2) ^ k :=
  n23_tau_unit_ne_zpow (pow_ne_zero 2 hs0) (n23_tau_norm_sq hs) (by simp) (by norm_num) k

/-- `i ∉ r^ℤ`. -/
theorem n23_tau_I_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℤ) : Complex.I ≠ (s ^ 2) ^ k :=
  n23_tau_unit_ne_zpow (pow_ne_zero 2 hs0) (n23_tau_norm_sq hs) Complex.norm_I (fun h ↦ by
    have := congrArg Complex.im h
    simp at this) k

/-- `−i ∉ r^ℤ`. -/
theorem n23_tau_neg_I_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (k : ℤ) : -Complex.I ≠ (s ^ 2) ^ k :=
  n23_tau_unit_ne_zpow (pow_ne_zero 2 hs0) (n23_tau_norm_sq hs) (by simp) (fun h ↦ by
    have := congrArg Complex.im h
    simp at this) k

/-- `±r ∉ Q^ℤ`, in the form `u·s² ≠ (s⁴)ᵏ` for `|u| = 1`. -/
theorem n23_tau_unit_mul_sq_ne (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {u : ℂ} (hu : ‖u‖ = 1) (k : ℤ) :
    u * s ^ 2 ≠ (s ^ 4) ^ k := fun h ↦
  n23_tau_unit_mul_zpow_ne hs0 hs hu (a := 2) (b := 4 * k) (by omega) (by
    rw [← n23_tau_four_zpow, ← h]; norm_cast)

/-- `u·s^a ∉ r^ℤ` for `|u| = 1` and odd `a`, in the form `a ≠ 2k`. -/
theorem n23_tau_unit_mul_zpow_ne_sq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {u : ℂ} (hu : ‖u‖ = 1) {a : ℤ}
    (ha : ∀ k : ℤ, a ≠ 2 * k) (k : ℤ) : u * s ^ a ≠ (s ^ 2) ^ k := fun h ↦
  n23_tau_unit_mul_zpow_ne hs0 hs hu (ha k) (by rw [← n23_tau_sq_zpow, ← h])

/-- `τ(−1) = 0` (v89 §0 item 3, §4): `λ_r(−1) = ½` and `λ_Q(r) = 0`. -/
theorem n23_tau_neg_one (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : n23_tau s (-1) = 0 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hr := n23_tau_norm_sq hs
  have hQ := n23_tau_norm_four hs
  have l1 := n23_lam_of_sq_eq_zpow hr0 hr (t := -1) (m := 0) (by norm_num)
    (jTheta_ne_zero hr0 hr (by norm_num) (n23_tau_neg_one_ne hs0 hs)) (by simp)
  have l2 := n23_lam_of_sq_eq_zpow hQ0 hQ (t := s ^ 2) (m := 1) hr0
    (jTheta_ne_zero hQ0 hQ hr0 fun k ↦ by
      simpa using n23_tau_unit_mul_sq_ne hs0 hs (u := 1) (by simp) k) (by rw [zpow_one]; ring)
  rw [n23_tau, show (-1 : ℂ) ^ 2 * s ^ 2 = s ^ 2 by ring]
  push_cast at l1 l2
  linear_combination l1 / 2 - l2 / 2

/-- `2τ(i) = s·J_r³·j_r(−1)·j_r(i/s)·j_r(−si)/(j_r(s)·j_r(−s)·j_r(i)·j_r(−i))`, `j_r = j(·; r)`,
`J_r = (r; r)∞`, `r = s²`: `τ(i) = λ_r(i) − ½`, and `2λ_r(i) − 1 = ℓ₋₁(i) − ℓ₋₁(s)` with
`ℓ₋₁(ζ) = λ_r(ζ) − λ_r(−ζ)` (`ℓ₋₁(s) = 0` because `λ_r(±s) = 0`), which is the product by
`QSeries.AppellLerch.thetaEll_sub`. -/
theorem n23_tau_I (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    2 * n23_tau s Complex.I =
      s * qPochhammerInf (s ^ 2) (s ^ 2) ^ 3 * jTheta (s ^ 2) (-1) *
          jTheta (s ^ 2) (Complex.I / s) * jTheta (s ^ 2) (-s * Complex.I) /
        (jTheta (s ^ 2) s * jTheta (s ^ 2) (-s) * jTheta (s ^ 2) Complex.I *
          jTheta (s ^ 2) (-Complex.I)) := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hr := n23_tau_norm_sq hs
  have hQ := n23_tau_norm_four hs
  have hI := Complex.I_ne_zero
  have hnI : -Complex.I ≠ 0 := neg_ne_zero.mpr hI
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  have N1 := n23_tau_neg_one_ne hs0 hs
  have N2 : ∀ k : ℤ, s ≠ (s ^ 2) ^ k := fun k ↦ by
    simpa using n23_tau_unit_mul_zpow_ne_sq hs0 hs (u := 1) (a := 1) (by simp) (by omega) k
  have N3 : ∀ k : ℤ, -s ≠ (s ^ 2) ^ k := fun k ↦ by
    simpa using n23_tau_unit_mul_zpow_ne_sq hs0 hs (u := -1) (a := 1) (by simp) (by omega) k
  have N4 := n23_tau_I_ne hs0 hs
  have N5 := n23_tau_neg_I_ne hs0 hs
  have key := thetaEll_sub hr0 hr (x := -1) (z₀ := s) (ζ := Complex.I) (by norm_num) N1 hs0 hI
    N2 N4 (fun k ↦ by rw [neg_one_mul]; exact N3 k) (fun k ↦ by rw [neg_one_mul]; exact N5 k)
  rw [thetaEll_eq_sub hr0 hr (by norm_num) hI N4 (fun k ↦ by rw [neg_one_mul]; exact N5 k),
    thetaEll_eq_sub hr0 hr (by norm_num) hs0 N2 (fun k ↦ by rw [neg_one_mul]; exact N3 k)]
    at key
  simp only [neg_one_mul] at key
  rw [← n20c_lam_eq_thetaL hr0 hr hI N4, ← n20c_lam_eq_thetaL hr0 hr hnI N5,
    ← n20c_lam_eq_thetaL hr0 hr hs0 N2, ← n20c_lam_eq_thetaL hr0 hr hns N3] at key
  have ls := n23_lam_of_sq_eq_zpow hr0 hr (t := s) (m := 1) hs0 (jTheta_ne_zero hr0 hr hs0 N2)
    (by rw [zpow_one])
  have lns := n23_lam_of_sq_eq_zpow hr0 hr (t := -s) (m := 1) hns
    (jTheta_ne_zero hr0 hr hns N3) (by rw [zpow_one]; ring)
  have li := n20_lam_inv hr hI (jTheta_ne_zero hr0 hr hI N4)
  rw [Complex.inv_I] at li
  have N9 : ∀ k : ℤ, -s ^ 2 ≠ (s ^ 4) ^ k := fun k ↦ by
    simpa using n23_tau_unit_mul_sq_ne hs0 hs (u := -1) (by simp) k
  have lQ := n23_lam_of_sq_eq_zpow hQ0 hQ (t := -s ^ 2) (m := 1) (neg_ne_zero.mpr hr0)
    (jTheta_ne_zero hQ0 hQ (neg_ne_zero.mpr hr0) N9) (by rw [zpow_one]; ring)
  rw [n23_tau, show Complex.I ^ 2 * s ^ 2 = -s ^ 2 by rw [Complex.I_sq]; ring, ← key]
  push_cast at ls lns lQ
  linear_combination li - lQ + ls / 2 - lns / 2

/-- `τ(±i) ≠ 0` (v89 §0 item 3): the product of `n23_tau_I` has no zero factor, and
`τ(−i) = τ(1/i) = −τ(i)`. -/
theorem n23_tau_I_ne_zero (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n23_tau s Complex.I ≠ 0 ∧ n23_tau s (-Complex.I) ≠ 0 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_tau_norm_sq hs
  have hI := Complex.I_ne_zero
  have hnI : -Complex.I ≠ 0 := neg_ne_zero.mpr hI
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  have N1 := n23_tau_neg_one_ne hs0 hs
  have N2 : ∀ k : ℤ, s ≠ (s ^ 2) ^ k := fun k ↦ by
    simpa using n23_tau_unit_mul_zpow_ne_sq hs0 hs (u := 1) (a := 1) (by simp) (by omega) k
  have N3 : ∀ k : ℤ, -s ≠ (s ^ 2) ^ k := fun k ↦ by
    simpa using n23_tau_unit_mul_zpow_ne_sq hs0 hs (u := -1) (a := 1) (by simp) (by omega) k
  have N4 := n23_tau_I_ne hs0 hs
  have N5 := n23_tau_neg_I_ne hs0 hs
  have N6 : ∀ k : ℤ, Complex.I / s ≠ (s ^ 2) ^ k := fun k ↦ by
    have := n23_tau_unit_mul_zpow_ne_sq hs0 hs (u := Complex.I) (a := -1) Complex.norm_I
      (by omega) k
    rwa [zpow_neg_one, ← div_eq_mul_inv] at this
  have N7 : ∀ k : ℤ, -s * Complex.I ≠ (s ^ 2) ^ k := fun k ↦ by
    have := n23_tau_unit_mul_zpow_ne_sq hs0 hs (u := -Complex.I) (a := 1) (by simp)
      (by omega) k
    rwa [zpow_one, show -Complex.I * s = -s * Complex.I by ring] at this
  have h := n23_tau_I hs0 hs
  have hne : n23_tau s Complex.I ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0
      (pow_ne_zero 3 (qPochhammerInf_self_ne_zero hr))) ?_) ?_) ?_)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) h.symm
    · exact jTheta_ne_zero hr0 hr (by norm_num) N1
    · exact jTheta_ne_zero hr0 hr (div_ne_zero hI hs0) N6
    · exact jTheta_ne_zero hr0 hr (mul_ne_zero hns hI) N7
    · exact jTheta_ne_zero hr0 hr hs0 N2
    · exact jTheta_ne_zero hr0 hr hns N3
    · exact jTheta_ne_zero hr0 hr hI N4
    · exact jTheta_ne_zero hr0 hr hnI N5
  refine ⟨hne, ?_⟩
  have hinv := n23_tau_inv hs0 hs hI N4 (fun k ↦ by
    rw [Complex.I_sq]; exact n23_tau_unit_mul_sq_ne hs0 hs (u := -1) (by simp) k)
  rw [Complex.inv_I] at hinv
  rw [hinv]
  exact neg_ne_zero.mpr hne

/-- **The function `τ` of Observation M7** (v89 §0 item 3): `τ` is an elliptic function of `d`
for the base `Q^{1/2}`, with `τ(1/d) = −τ(d)`; `τ(−1) = 0`, `τ(±i) ≠ 0`.

Scope: only the statements about `τ(d) = λ_r(d) − ½ − λ_Q(d²r)` (`n23_tau`; `r = s²`, `Q = s⁴`,
`0 < |s| < 1`, `λ` is `n20_lam`, defined with `deriv`), not the identity
`Ĝ_d = 𝒰_μ + τ(d)·R_μ` of the observation (Theorem 92 of v90). "Elliptic for the base `r`" is
the period `τ(rd) = τ(d)`; it and `τ(1/d) = −τ(d)` are stated for `d ≠ 0` off the poles of the
two terms, `d ∉ r^ℤ` and `μ = d²r ∉ Q^ℤ` (there `n20_lam` has a junk value). That `τ` is
meromorphic in `d` is not stated.

[formalises: v89 Observation M7 (the statements about tau)] -/
theorem n23_obsM7_tau (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    (∀ d : ℂ, d ≠ 0 → (∀ k : ℤ, d ≠ (s ^ 2) ^ k) → (∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) →
      n23_tau s (s ^ 2 * d) = n23_tau s d ∧ n23_tau s d⁻¹ = -n23_tau s d) ∧
    n23_tau s (-1) = 0 ∧ n23_tau s Complex.I ≠ 0 ∧ n23_tau s (-Complex.I) ≠ 0 :=
  ⟨fun _ hd0 hd hμ ↦ ⟨n23_tau_mul hs0 hs hd0 hd hμ, n23_tau_inv hs0 hs hd0 hd hμ⟩,
    n23_tau_neg_one hs0 hs, n23_tau_I_ne_zero hs0 hs⟩

end MockTheta.N23
