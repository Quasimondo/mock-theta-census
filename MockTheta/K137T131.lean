module

public import MockTheta.K137P109
import Mathlib.Tactic

/-!
# Theorem 131 of v137: the array `K(i, m) = P_{i+m,2i}` has rank two

`K(i, m) = P^{(0,0)}_{i+m,2i}` and `J(i, m) = K(i, m) − L(i, m)` (`kf_K`, `kf_Jm`), for integers
`i` and `m ≥ 0`, in a field `K` with `Q ≠ 0`.

* (a) The four relations (A), (B), (a), (b): coefficients of `zⁱ` in the truncated identities of
  Lemma P109 (c), (d) (`kf_sysF`, `kf_sysH`, `kf_certA`, `kf_certB`), with `D` large.
* (b) `K(i, m) = a_m K(i, 0) + b_m J(i, 0)`, `J(i, m) = c_m K(i, 0) + e_m J(i, 0)`, with
  `(a, c)`, `(b, e)` the solutions of the system with the initial values of v137 (`kf_seq`).
* (c) `a_m = C_m`, `b_m = C_m − D_m`, `J(i, 0) = −v_i`; the rank-two formula and the minor `1`.
* (d) The reflection `K(i, m)(Q) = K(m, i)(1/Q)`.
* (e) `K(i, 2) = (1 + Q + Q²)K(i, 1) − Q·K(i, 0)`.
-/

@[expose] public section

open Finset
open scoped LaurentSeries

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-- `K(i, m) = P_{i+m,2i} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−2id}·[d; 2a]·[i+m+a; 2d]`. -/
def kf_K (Q : K) (i : ℤ) (m : ℕ) : K := kf_P Q 0 0 (i + m) (2 * i)

/-- `J(i, m) = K(i, m) − L(i, m)`, `L` with `[d+1; 2a]` in place of `[d; 2a]`. -/
def kf_Jm (Q : K) (i : ℤ) (m : ℕ) : K := kf_J Q (i + m) (2 * i)

lemma kf_mon0_mul_coeff (x : K) (f : K⸨X⸩) (N : ℤ) :
    (kf_mon 0 x * f).coeff N = x * f.coeff N := by
  rw [kf_mon_mul_coeff, add_zero]

lemma kf_q_mul_coeff (Q : K) (f : K⸨X⸩) (N : ℤ) : (kf_q Q * f).coeff N = Q * f.coeff N :=
  kf_mon0_mul_coeff Q f N

lemma kf_qpow_mul_coeff (Q : K) (n : ℕ) (f : K⸨X⸩) (N : ℤ) :
    (kf_q Q ^ n * f).coeff N = Q ^ n * f.coeff N := by
  rw [kf_q_pow, kf_mon0_mul_coeff]

lemma kf_K_FD (Q : K) (hQ : Q ≠ 0) {i : ℤ} {j c D : ℕ} (hc : c = 2 * j + 1)
    (hD : (i + j).toNat + 1 ≤ D) : (kf_FD Q j c D).coeff i = kf_K Q i j :=
  kf_FD_coeff Q hQ rfl (by subst hc; push_cast; ring) hD

lemma kf_J_HD (Q : K) (hQ : Q ≠ 0) {i : ℤ} {j c D : ℕ} (hc : c = 2 * j + 2)
    (hD : (i + j).toNat + 1 ≤ D) : (kf_HD Q j c D).coeff i = kf_Jm Q i j := by
  obtain rfl : c = (2 * j + 1) + 1 := by omega
  exact kf_HD_coeff Q hQ rfl (by push_cast; ring) hD

lemma kf_inhomA_coeff (Q : K) {N : ℤ} (hN : N ≠ -1) :
    ((1 - kf_w) * kf_psi Q 0).coeff N = 0 := by
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, kf_mon_mul_coeff, kf_psi_coeff, kf_psi_coeff,
    kf_e_zero, kf_e_zero]
  split_ifs <;> first | (exfalso; omega) | ring

/-! ## Theorem 131 (a) -/

/-- **Theorem 131 (a)**, relation (A): `K(i, 1) = K(i, 0) − J(i, 0)` for `i ≠ −1`. -/
theorem kf_relA (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : i ≠ -1) :
    kf_K Q i 1 = kf_K Q i 0 - kf_Jm Q i 0 := by
  set D := i.toNat + 3
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_certA Q hQ D)
  simp only [HahnSeries.coeff_sub] at h
  rw [kf_K_FD Q hQ (j := 0) rfl (by omega), kf_K_FD Q hQ (j := 1) rfl (by omega),
    kf_J_HD Q hQ (j := 0) rfl (by omega), kf_inhomA_coeff Q hi, kf_GA_coeff Q (by omega)] at h
  linear_combination -h

/-- **Theorem 131 (a)**, relation (B): `J(i, 1) = (1 + Q)·J(i, 0) − Q²·K(i, 0)` for all `i`. -/
theorem kf_relB (Q : K) (hQ : Q ≠ 0) (i : ℤ) :
    kf_Jm Q i 1 = (1 + Q) * kf_Jm Q i 0 - Q ^ 2 * kf_K Q i 0 := by
  set D := i.toNat + 3
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_certB Q hQ D)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, add_mul, one_mul,
    kf_q_mul_coeff, kf_qpow_mul_coeff] at h
  rw [kf_K_FD Q hQ (j := 0) rfl (by omega), kf_J_HD Q hQ (j := 1) rfl (by omega),
    kf_J_HD Q hQ (j := 0) rfl (by omega), kf_GB_coeff Q (by omega)] at h
  linear_combination h

/-- **Theorem 131 (a)**, relation (a): for `i ≥ −m`,
`K(i, m+2) = (1 + Q)K(i, m+1) − Q(1 − Q^{2m+1})K(i, m) − Q^{2m+2}J(i, m)`. -/
theorem kf_rela (Q : K) (hQ : Q ≠ 0) (m : ℕ) {i : ℤ} (hi : -(m : ℤ) ≤ i) :
    kf_K Q i (m + 2) = (1 + Q) * kf_K Q i (m + 1) - Q * (1 - Q ^ (2 * m + 1)) * kf_K Q i m -
      Q ^ (2 * m + 2) * kf_Jm Q i m := by
  set D := i.toNat + m + 3
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_sysF Q hQ m (2 * m + 1) D)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add] at h
  rw [kf_inhom_coeff Q m (by omega)] at h
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, add_mul, one_mul, mul_sub,
    kf_q_mul_coeff, kf_qpow_mul_coeff] at h
  rw [kf_K_FD Q hQ (j := m) rfl (by omega), kf_K_FD Q hQ (j := m + 1) (by ring) (by omega),
    kf_K_FD Q hQ (j := m + 2) (by ring) (by omega), kf_K_FD Q hQ (j := m) rfl (by omega),
    kf_J_HD Q hQ (j := m) (by ring) (by omega)] at h
  linear_combination h

/-- **Theorem 131 (a)**, relation (b): for all `i`,
`J(i, m+2) = (1 + Q)J(i, m+1) − Q(1 − Q^{2m+2})J(i, m) − Q^{2m+4}K(i, m+1)`. -/
theorem kf_relb (Q : K) (hQ : Q ≠ 0) (m : ℕ) (i : ℤ) :
    kf_Jm Q i (m + 2) = (1 + Q) * kf_Jm Q i (m + 1) - Q * (1 - Q ^ (2 * m + 2)) * kf_Jm Q i m -
      Q ^ (2 * m + 4) * kf_K Q i (m + 1) := by
  set D := i.toNat + m + 3
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_sysH Q hQ m (2 * m + 2) D)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, add_mul, one_mul, mul_sub,
    kf_q_mul_coeff, kf_qpow_mul_coeff] at h
  rw [kf_J_HD Q hQ (j := m) rfl (by omega), kf_J_HD Q hQ (j := m + 1) (by ring) (by omega),
    kf_J_HD Q hQ (j := m + 2) (by ring) (by omega), kf_J_HD Q hQ (j := m) rfl (by omega),
    kf_K_FD Q hQ (j := m + 1) (by ring) (by omega)] at h
  linear_combination h

/-- **Theorem 131 (a)** (whole part): (A) for `i ≠ −1`, (B) for all `i`, (a) for `i ≥ −m`, (b)
for all `i`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K(i, m)`, `J(i,
m)` are the finite double sums `kf_K`, `kf_Jm`; each relation is stated in the addendum's range of
`i`; nothing is left out.

[formalises: v137 Theorem 131 (a)] -/
theorem kf_thm131a (Q : K) (hQ : Q ≠ 0) :
    (∀ i : ℤ, i ≠ -1 → kf_K Q i 1 = kf_K Q i 0 - kf_Jm Q i 0) ∧
    (∀ i : ℤ, kf_Jm Q i 1 = (1 + Q) * kf_Jm Q i 0 - Q ^ 2 * kf_K Q i 0) ∧
    (∀ (m : ℕ) (i : ℤ), -(m : ℤ) ≤ i → kf_K Q i (m + 2) = (1 + Q) * kf_K Q i (m + 1) -
      Q * (1 - Q ^ (2 * m + 1)) * kf_K Q i m - Q ^ (2 * m + 2) * kf_Jm Q i m) ∧
    (∀ (m : ℕ) (i : ℤ), kf_Jm Q i (m + 2) = (1 + Q) * kf_Jm Q i (m + 1) -
      Q * (1 - Q ^ (2 * m + 2)) * kf_Jm Q i m - Q ^ (2 * m + 4) * kf_K Q i (m + 1)) :=
  ⟨fun _ hi ↦ kf_relA Q hQ hi, kf_relB Q hQ, fun m _ hi ↦ kf_rela Q hQ m hi, kf_relb Q hQ⟩

/-! ## Theorem 131 (b) -/

/-- The solution of the system of Theorem 131 (b) with initial values `(x₀, y₀)`, `(x₁, y₁)`:
`x_{m+2} = (1 + Q)x_{m+1} − Q(1 − Q^{2m+1})x_m − Q^{2m+2}y_m`,
`y_{m+2} = (1 + Q)y_{m+1} − Q(1 − Q^{2m+2})y_m − Q^{2m+4}x_{m+1}`. -/
def kf_seq (Q x₀ y₀ x₁ y₁ : K) : ℕ → K × K
  | 0 => (x₀, y₀)
  | 1 => (x₁, y₁)
  | m + 2 =>
    ((1 + Q) * (kf_seq Q x₀ y₀ x₁ y₁ (m + 1)).1 - Q * (1 - Q ^ (2 * m + 1)) *
        (kf_seq Q x₀ y₀ x₁ y₁ m).1 - Q ^ (2 * m + 2) * (kf_seq Q x₀ y₀ x₁ y₁ m).2,
      (1 + Q) * (kf_seq Q x₀ y₀ x₁ y₁ (m + 1)).2 - Q * (1 - Q ^ (2 * m + 2)) *
        (kf_seq Q x₀ y₀ x₁ y₁ m).2 - Q ^ (2 * m + 4) * (kf_seq Q x₀ y₀ x₁ y₁ (m + 1)).1)

/-- `a_m`: `(a₀, c₀) = (1, 0)`, `(a₁, c₁) = (1, −Q²)`. -/
def kf_a (Q : K) (m : ℕ) : K := (kf_seq Q 1 0 1 (-Q ^ 2) m).1
/-- `c_m`. -/
def kf_c (Q : K) (m : ℕ) : K := (kf_seq Q 1 0 1 (-Q ^ 2) m).2
/-- `b_m`: `(b₀, e₀) = (0, 1)`, `(b₁, e₁) = (−1, 1 + Q)`. -/
def kf_b (Q : K) (m : ℕ) : K := (kf_seq Q 0 1 (-1) (1 + Q) m).1
/-- `e_m`. -/
def kf_ee (Q : K) (m : ℕ) : K := (kf_seq Q 0 1 (-1) (1 + Q) m).2

/-- **Theorem 131 (b)**: for all `i, m ≥ 0`, `K(i, m) = a_m·K(i, 0) + b_m·J(i, 0)` and
`J(i, m) = c_m·K(i, 0) + e_m·J(i, 0)`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K(i, m)`, `J(i,
m)` are the finite double sums `kf_K`, `kf_Jm`; `(a_m, c_m)`, `(b_m, e_m)` are `kf_seq` with the
addendum's recurrences and initial values; nothing is left out.

[formalises: v137 Theorem 131 (b)] -/
theorem kf_thm131b (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) (m : ℕ) :
    kf_K Q i m = kf_a Q m * kf_K Q i 0 + kf_b Q m * kf_Jm Q i 0 ∧
      kf_Jm Q i m = kf_c Q m * kf_K Q i 0 + kf_ee Q m * kf_Jm Q i 0 := by
  have key : ∀ m : ℕ, (kf_K Q i m = kf_a Q m * kf_K Q i 0 + kf_b Q m * kf_Jm Q i 0 ∧
      kf_Jm Q i m = kf_c Q m * kf_K Q i 0 + kf_ee Q m * kf_Jm Q i 0) ∧
      (kf_K Q i (m + 1) = kf_a Q (m + 1) * kf_K Q i 0 + kf_b Q (m + 1) * kf_Jm Q i 0 ∧
      kf_Jm Q i (m + 1) = kf_c Q (m + 1) * kf_K Q i 0 + kf_ee Q (m + 1) * kf_Jm Q i 0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨by simp [kf_a, kf_b, kf_seq], by simp [kf_c, kf_ee, kf_seq]⟩, ?_, ?_⟩
      · rw [kf_relA Q hQ (by omega)]; simp [kf_a, kf_b, kf_seq]; ring
      · rw [kf_relB Q hQ]; simp [kf_c, kf_ee, kf_seq]; ring
    | succ m ih =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
      refine ⟨⟨h3, h4⟩, ?_, ?_⟩
      · rw [kf_rela Q hQ m (by omega), h1, h2, h3]
        simp only [kf_a, kf_b, kf_c, kf_ee, kf_seq]
        ring
      · rw [kf_relb Q hQ m, h2, h3, h4]
        simp only [kf_a, kf_b, kf_c, kf_ee, kf_seq]
        ring
  exact (key m).1

/-! ## Theorem 131 (c) -/

lemma kf_K00 (Q : K) : kf_K Q 0 0 = 1 := by
  simp [kf_K, kf_P, kf_Pt, kf_E, kf_gb]

lemma kf_K01 (Q : K) : kf_K Q 0 1 = 1 := by
  simp [kf_K, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ]

lemma kf_K10 (Q : K) : kf_K Q 1 0 = 1 := by
  simp [kf_K, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ]

lemma kf_K11 (Q : K) : kf_K Q 1 1 = 2 := by
  simp [kf_K, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ]
  norm_num

/-- **Theorem 131 (c)**: `a_m = C_m = K(0, m)`, `b_m = C_m − D_m` (`D_m = K(1, m)`),
`J(i, 0) = −v_i = −(K(i, 1) − K(i, 0))`, the rank-two formula
`K(i, m) = C_m·K(i, 0) + (D_m − C_m)·(K(i, 1) − K(i, 0))` for `i, m ≥ 0`, and the minor
`K(0, 0)K(1, 1) − K(0, 1)K(1, 0) = 1` (so the rank is exactly two)

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K(i, m)`, `J(i,
m)` are the finite double sums `kf_K`, `kf_Jm`, `C_m = K(0, m)`, `D_m = K(1, m)`, `v_i = K(i, 1) −
K(i, 0)`; "rank exactly 2" is stated as the rank-two formula and the nonzero minor (no
`Matrix.rank`).

[formalises: v137 Theorem 131 (c)] -/
theorem kf_thm131c (Q : K) (hQ : Q ≠ 0) :
    (∀ m, kf_a Q m = kf_K Q 0 m) ∧ (∀ m, kf_b Q m = kf_K Q 0 m - kf_K Q 1 m) ∧
    (∀ i : ℤ, 0 ≤ i → kf_Jm Q i 0 = -(kf_K Q i 1 - kf_K Q i 0)) ∧
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i → kf_K Q i m =
      kf_K Q 0 m * kf_K Q i 0 + (kf_K Q 1 m - kf_K Q 0 m) * (kf_K Q i 1 - kf_K Q i 0)) ∧
    kf_K Q 0 0 * kf_K Q 1 1 - kf_K Q 0 1 * kf_K Q 1 0 = 1 := by
  have hJ : ∀ i : ℤ, 0 ≤ i → kf_Jm Q i 0 = -(kf_K Q i 1 - kf_K Q i 0) := fun i hi ↦ by
    rw [kf_relA Q hQ (by omega)]; ring
  have hJ0 : kf_Jm Q 0 0 = 0 := by rw [hJ 0 le_rfl, kf_K00, kf_K01]; ring
  have hJ1 : kf_Jm Q 1 0 = -1 := by rw [hJ 1 zero_le_one, kf_K10, kf_K11]; ring
  have ha : ∀ m, kf_a Q m = kf_K Q 0 m := fun m ↦ by
    rw [(kf_thm131b Q hQ le_rfl m).1, kf_K00, hJ0]; ring
  have hb : ∀ m, kf_b Q m = kf_K Q 0 m - kf_K Q 1 m := fun m ↦ by
    rw [(kf_thm131b Q hQ zero_le_one m).1, kf_K10, hJ1, ha]; ring
  refine ⟨ha, hb, hJ, fun i m hi ↦ ?_, ?_⟩
  · rw [(kf_thm131b Q hQ hi m).1, hJ i hi, ha, hb]; ring
  · rw [kf_K00, kf_K01, kf_K10, kf_K11]; ring

/-! ## Theorem 131 (d), (e) -/

/-- `P_{M,κ}` at `1/Q` is `P_{M,2M−κ}` at `Q`. -/
lemma kf_P_inv (Q : K) (hQ : Q ≠ 0) (M κ : ℤ) : kf_P Q⁻¹ 0 0 M κ = kf_P Q 0 0 M (2 * M - κ) := by
  unfold kf_P
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun a _ ↦ ?_
  unfold kf_Pt
  simp only [add_zero]
  rw [kf_gb_inv Q hQ, kf_gb_inv Q hQ, inv_zpow']
  have e : ∀ x y z : ℤ, ∀ g₁ g₂ : K, Q ^ x * (Q ^ y * g₁) * (Q ^ z * g₂) =
      Q ^ (x + y + z) * g₁ * g₂ := fun x y z g₁ g₂ ↦ by
    rw [zpow_add₀ hQ, zpow_add₀ hQ]; ring
  rw [e]
  congr 3
  unfold kf_E
  ring

/-- **Theorem 131 (d)**: the reflection `K(i, m)(Q) = K(m, i)(1/Q)` for `i, m ≥ 0`. -/
theorem kf_thm131d (Q : K) (hQ : Q ≠ 0) (i m : ℕ) : kf_K Q i m = kf_K Q⁻¹ m i := by
  rw [kf_K, kf_K, kf_P_inv Q hQ]
  congr 1 <;> ring

/-- **Theorem 131 (e)**: `K(i, 2) = (1 + Q + Q²)·K(i, 1) − Q·K(i, 0)` for `i ≥ 0`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K(i, m)`, `J(i,
m)` are the finite double sums `kf_K`, `kf_Jm`; nothing is left out.

[formalises: v137 Theorem 131 (e)] -/
theorem kf_thm131e (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) :
    kf_K Q i 2 = (1 + Q + Q ^ 2) * kf_K Q i 1 - Q * kf_K Q i 0 := by
  have h := kf_rela Q hQ 0 (i := i) (by omega)
  have hA := kf_relA Q hQ (i := i) (by omega)
  simp only [mul_zero, zero_add, pow_one] at h
  linear_combination h - Q ^ 2 * hA

/-- **Theorem 131 (d)**: the reflection `K(i, m)(Q) = K(m, i)(1/Q)` for `i, m ≥ 0`, and with (c)
`K(i, m) = u_i(Q)·u_m(1/Q) + v_i(Q)·v_m(1/Q)`, `u_i = K(i, 0)`, `v_i = K(i, 1) − K(i, 0)`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K(i, m)` at `1/Q`
is `kf_K Q⁻¹`; nothing is left out.

[formalises: v137 Theorem 131 (d)] -/
theorem kf_thm131d_all (Q : K) (hQ : Q ≠ 0) :
    (∀ i m : ℕ, kf_K Q i m = kf_K Q⁻¹ m i) ∧
    (∀ i m : ℕ, kf_K Q i m = kf_K Q i 0 * kf_K Q⁻¹ m 0 +
      (kf_K Q i 1 - kf_K Q i 0) * (kf_K Q⁻¹ m 1 - kf_K Q⁻¹ m 0)) := by
  refine ⟨kf_thm131d Q hQ, fun i m ↦ ?_⟩
  have h := (kf_thm131c Q hQ).2.2.2.1 i m (by positivity)
  have r0 := kf_thm131d Q hQ 0 m
  have r1 := kf_thm131d Q hQ 1 m
  simp only [Nat.cast_zero, Nat.cast_one] at r0 r1
  rw [r0, r1] at h
  rw [h]
  ring

/-- **Theorem 131** (whole): parts (a)–(e).

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K(i, m)`, `J(i,
m)` are the finite double sums `kf_K`, `kf_Jm`; "rank exactly 2" in (c) is the rank-two formula with
the nonzero minor.

[formalises: v137 Theorem 131] -/
theorem kf_theorem131 (Q : K) (hQ : Q ≠ 0) :
    ((∀ i : ℤ, i ≠ -1 → kf_K Q i 1 = kf_K Q i 0 - kf_Jm Q i 0) ∧
      (∀ i : ℤ, kf_Jm Q i 1 = (1 + Q) * kf_Jm Q i 0 - Q ^ 2 * kf_K Q i 0) ∧
      (∀ (m : ℕ) (i : ℤ), -(m : ℤ) ≤ i → kf_K Q i (m + 2) = (1 + Q) * kf_K Q i (m + 1) -
        Q * (1 - Q ^ (2 * m + 1)) * kf_K Q i m - Q ^ (2 * m + 2) * kf_Jm Q i m) ∧
      (∀ (m : ℕ) (i : ℤ), kf_Jm Q i (m + 2) = (1 + Q) * kf_Jm Q i (m + 1) -
        Q * (1 - Q ^ (2 * m + 2)) * kf_Jm Q i m - Q ^ (2 * m + 4) * kf_K Q i (m + 1))) ∧
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i →
      kf_K Q i m = kf_a Q m * kf_K Q i 0 + kf_b Q m * kf_Jm Q i 0 ∧
      kf_Jm Q i m = kf_c Q m * kf_K Q i 0 + kf_ee Q m * kf_Jm Q i 0) ∧
    ((∀ m, kf_a Q m = kf_K Q 0 m) ∧ (∀ m, kf_b Q m = kf_K Q 0 m - kf_K Q 1 m) ∧
      (∀ i : ℤ, 0 ≤ i → kf_Jm Q i 0 = -(kf_K Q i 1 - kf_K Q i 0)) ∧
      (∀ (i : ℤ) (m : ℕ), 0 ≤ i → kf_K Q i m =
        kf_K Q 0 m * kf_K Q i 0 + (kf_K Q 1 m - kf_K Q 0 m) * (kf_K Q i 1 - kf_K Q i 0)) ∧
      kf_K Q 0 0 * kf_K Q 1 1 - kf_K Q 0 1 * kf_K Q 1 0 = 1) ∧
    ((∀ i m : ℕ, kf_K Q i m = kf_K Q⁻¹ m i) ∧
      (∀ i m : ℕ, kf_K Q i m = kf_K Q i 0 * kf_K Q⁻¹ m 0 +
        (kf_K Q i 1 - kf_K Q i 0) * (kf_K Q⁻¹ m 1 - kf_K Q⁻¹ m 0))) ∧
    (∀ i : ℤ, 0 ≤ i → kf_K Q i 2 = (1 + Q + Q ^ 2) * kf_K Q i 1 - Q * kf_K Q i 0) :=
  ⟨kf_thm131a Q hQ, fun _ _ hi ↦ kf_thm131b Q hQ hi _, kf_thm131c Q hQ, kf_thm131d_all Q hQ,
    fun _ hi ↦ kf_thm131e Q hQ hi⟩

/-! ## Lemma P109 as stated -/

/-- **Lemma P109 (a)**, coefficientwise: for `m ≥ 0` the coefficient of `zⁱ` of
`F_m/(1 − z) = Σ_d Q^{(2m+1)d}wᵐR_d/((Qw; Q)_{2d}(1 − z))`, truncated at `d < D`, is `K(i, m)`,
and that of `H_m/(1 − z)` (with `S_d`, `Q^{(2m+2)d}`) is `J(i, m)`, for every `D > i + m`
(both vanish for `i < −m`).

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; `F_m/(1 − z)` and
`H_m/(1 − z)` are replaced by their truncations `kf_FD`, `kf_HD` over `d < D`, whose coefficient of
`zⁱ` is the same for all `D > i + m`; the infinite sums over `d` are not formed in Lean.

[formalises: v137 Lemma P109 (a, coefficientwise)] -/
theorem kf_lemmaP109a (Q : K) (hQ : Q ≠ 0) (m D : ℕ) (i : ℤ) (hD : (i + m).toNat + 1 ≤ D) :
    (kf_FD Q m (2 * m + 1) D).coeff i = kf_K Q i m ∧
      (kf_HD Q m (2 * m + 2) D).coeff i = kf_Jm Q i m :=
  ⟨kf_K_FD Q hQ rfl hD, kf_J_HD Q hQ rfl hD⟩

/-- **Lemma P109 (b)**: `R₀ = 1`, `S₀ = 0`, `R_{d+1} = R_d − Q^d·S_d`,
`S_{d+1} = S_d − Q^{d+1}·w·R_d`, `Q^d·S_d = R_d − R_{d+1}` and (R)
`R_{d+2} = (1 + Q)·R_{d+1} − Q·(1 − Q^{2d+1}w)·R_d` for all `d ≥ 0` (the addendum's index
`d ≥ 1` shifted by one).

Scope: in `K⸨X⸩` over a field `K` with `Q ≠ 0`, `w = kf_w`, `Q` the constant `kf_q Q`; `R_d = Σ_a
Q^{2a²}[d; 2a]wᵃ` and `S_d` are the explicit polynomials `kf_R`, `kf_S`; nothing is left out.

[formalises: v137 Lemma P109 (b)] -/
theorem kf_lemmaP109b (Q : K) (hQ : Q ≠ 0) :
    kf_R Q 0 = 1 ∧ kf_S Q 0 = 0 ∧
    (∀ d, kf_R Q (d + 1) = kf_R Q d - kf_q Q ^ d * kf_S Q d) ∧
    (∀ d, kf_S Q (d + 1) = kf_S Q d - kf_q Q ^ (d + 1) * kf_w * kf_R Q d) ∧
    (∀ d, kf_q Q ^ d * kf_S Q d = kf_R Q d - kf_R Q (d + 1)) ∧
    (∀ d, kf_R Q (d + 2) = (1 + kf_q Q) * kf_R Q (d + 1) -
      kf_q Q * (1 - kf_q Q ^ (2 * d + 1) * kf_w) * kf_R Q d) :=
  ⟨kf_R_zero Q, kf_S_zero Q, kf_R_succ Q hQ, kf_S_succ Q hQ, kf_QS Q hQ, kf_R_rec Q hQ⟩

/-- **Lemma P109 (c)**, truncated: with `F_m`, `H_m` summed over `d < D + 1` on the left and over
`d < D` on the right (all divided by `1 − z`),
`Q·F_m − (1 + Q)F_{m+1} + F_{m+2} = wᵐ(Q − w)(1 − w) + Q^{2m+2}(F_m − H_m)` and
`Q·H_m − (1 + Q)H_{m+1} + H_{m+2} = Q^{2m+3}(H_m − Q·F_{m+1})`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; an identity between truncations
(`kf_FD`, `kf_HD`; `kf_psi Q 0 = 1/(1 − z)`), whose coefficients give the relations (a), (b) of
Theorem 131 (a); the identity of the infinite sums is not formalised.

[formalises: v137 Lemma P109 (c, truncated)] -/
theorem kf_lemmaP109c (Q : K) (hQ : Q ≠ 0) (m D : ℕ) :
    kf_q Q * kf_FD Q m (2 * m + 1) (D + 1) -
        (1 + kf_q Q) * kf_FD Q (m + 1) (2 * m + 1 + 2) (D + 1) +
        kf_FD Q (m + 2) (2 * m + 1 + 4) (D + 1) =
      kf_w ^ m * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
        kf_q Q ^ (2 * m + 1 + 1) * (kf_FD Q m (2 * m + 1) D - kf_HD Q m (2 * m + 1 + 1) D) ∧
    kf_q Q * kf_HD Q m (2 * m + 2) (D + 1) -
        (1 + kf_q Q) * kf_HD Q (m + 1) (2 * m + 2 + 2) (D + 1) +
        kf_HD Q (m + 2) (2 * m + 2 + 4) (D + 1) =
      kf_q Q ^ (2 * m + 2 + 1) *
        (kf_HD Q m (2 * m + 2) D - kf_q Q * kf_FD Q (m + 1) (2 * m + 2 + 1) D) :=
  ⟨kf_sysF Q hQ m (2 * m + 1) D, kf_sysH Q hQ m (2 * m + 2) D⟩

/-- **Lemma P109 (d)**, truncated: `F₀ − F₁ − H₀ − (1 − w)` and `H₁ − (1 + Q)H₀ + Q²F₀`, summed
over `d < D + 1` and divided by `1 − z`, are boundary terms `G_A`, `G_B` whose coefficients of
`zᴺ` vanish for `N < D`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; (A) and (B) hold for the coefficients of
`zᴺ`, `N < D`, of the truncations (`kf_FD`, `kf_HD`), so for every coefficient of the formal sums;
the infinite sums are not formed in Lean.

[formalises: v137 Lemma P109 (d, truncated)] -/
theorem kf_lemmaP109d (Q : K) (hQ : Q ≠ 0) (D : ℕ) :
    kf_FD Q 0 1 (D + 1) - kf_FD Q 1 3 (D + 1) - kf_HD Q 0 2 (D + 1) - (1 - kf_w) * kf_psi Q 0 =
      kf_GA Q D ∧
    kf_HD Q 1 4 (D + 1) - (1 + kf_q Q) * kf_HD Q 0 2 (D + 1) + kf_q Q ^ 2 * kf_FD Q 0 1 (D + 1) =
      kf_GB Q D ∧
    (∀ N : ℤ, N < D → (kf_GA Q D).coeff N = 0 ∧ (kf_GB Q D).coeff N = 0) :=
  ⟨kf_certA Q hQ D, kf_certB Q hQ D, fun _ hN ↦ ⟨kf_GA_coeff Q hN, kf_GB_coeff Q hN⟩⟩

end MockTheta.K4
