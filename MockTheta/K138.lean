module

public import MockTheta.K137T131
import Mathlib.Tactic

/-!
# Lemma P111 and Theorem 132 of v138: the odd array `K°(i, m) = P_{i+m+1,2i+1}`

`K°(i, m) = P_{i+m+1,2i+1}`, `J°(i, m) = J_{i+m+1,2i+1}` (`kf_Ko`, `kf_Jo`); `U_i = K°(i, 0)`,
`V_i = K°(i, 1)`. In the notation of `K137P109`, `ℱ_m/(1 − z)` is `kf_FD (m+1) (2m+2)` and
`ℋ_m/(1 − z)` is `kf_HD (m+1) (2m+3)`; Lemma P111 (b) is `kf_sysF`, `kf_sysH` at these indices.
The certificate of Lemma P111 (c) is `kf_certO`, with the term `T_d` of
`(c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w` and `G_{e+1}` (`kf_GO`).
-/

@[expose] public section

open Finset
open scoped LaurentSeries

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-- `K°(i, m) = P_{i+m+1,2i+1}`. -/
def kf_Ko (Q : K) (i : ℤ) (m : ℕ) : K := kf_P Q 0 0 (i + m + 1) (2 * i + 1)

/-- `J°(i, m) = J_{i+m+1,2i+1} = K°(i, m) − L°(i, m)`. -/
def kf_Jo (Q : K) (i : ℤ) (m : ℕ) : K := kf_J Q (i + m + 1) (2 * i + 1)

lemma kf_Ko_FD (Q : K) (hQ : Q ≠ 0) {i : ℤ} {m c D : ℕ} (hc : c = 2 * m + 2)
    (hD : (i + m + 1).toNat + 1 ≤ D) : (kf_FD Q (m + 1) c D).coeff i = kf_Ko Q i m :=
  kf_FD_coeff Q hQ (by push_cast; ring) (by subst hc; push_cast; ring) hD

lemma kf_Jo_HD (Q : K) (hQ : Q ≠ 0) {i : ℤ} {m c D : ℕ} (hc : c = 2 * m + 3)
    (hD : (i + m + 1).toNat + 1 ≤ D) : (kf_HD Q (m + 1) c D).coeff i = kf_Jo Q i m := by
  obtain rfl : c = (2 * m + 2) + 1 := by omega
  exact kf_HD_coeff Q hQ (by push_cast; ring) (by push_cast; ring) hD

/-! ## Lemma P111 (c), (d) -/

/-- `c₁ = c₄(Q³ − 1 − Q⁻¹) + c₃(Q − 1 − Q⁻¹)`. -/
def kf_c₁ (Q c₃ c₄ : K) : K := c₄ * (Q ^ 3 - 1 - Q⁻¹) + c₃ * (Q - 1 - Q⁻¹)

/-- `c₂ = c₄(Q + Q⁻¹) + c₃Q⁻¹`. -/
def kf_c₂ (Q c₃ c₄ : K) : K := c₄ * (Q + Q⁻¹) + c₃ * Q⁻¹

/-- `T_d`, the term with index `d` of `(c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w`, divided by `1 − z`. -/
noncomputable def kf_TO (Q c₃ c₄ : K) (d : ℕ) : K⸨X⸩ :=
  kf_mon 0 (kf_c₁ Q c₃ c₄) * kf_Ft Q 0 2 d + kf_mon 0 (kf_c₂ Q c₃ c₄) * kf_Ft Q 1 4 d +
    kf_mon 0 c₃ * kf_Ht Q 0 3 d + kf_mon 0 c₄ * kf_Ht Q 1 5 d

/-- `G_{e+1} = [−(c₃ + c₄)zR_{e+1} + (c₄Q^{2e+3} + (c₃ + c₄)Qz)R_e]/(Qw; Q)_{2e}`, divided by
`1 − z`. -/
noncomputable def kf_GO (Q c₃ c₄ : K) (e : ℕ) : K⸨X⸩ :=
  (-(kf_mon 0 (c₃ + c₄)) * kf_z * kf_R Q (e + 1) +
    (kf_mon 0 c₄ * kf_q Q ^ (2 * e + 3) + kf_mon 0 (c₃ + c₄) * kf_q Q * kf_z) * kf_R Q e) *
      kf_psi Q e

lemma kf_mon0_inv (Q : K) : kf_mon 0 Q⁻¹ = (kf_q Q)⁻¹ := by
  rw [kf_mon_zero_left, map_inv₀, ← kf_mon_zero_left]

/-- **Lemma P111 (c)**: `T_{d+1} = G_{d+2} − G_{d+1}` (the certificate, for `d + 1 ≥ 1`)

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`, for all `c₃, c₄ ∈
K`; `T_d` and `G_d` are both divided by `1 − z` (`kf_TO`, `kf_GO`, index `e = d − 1`); nothing is
left out.

[formalises: v138 Lemma P111 (c)] -/
lemma kf_certO_step (Q : K) (hQ : Q ≠ 0) (c₃ c₄ : K) (d : ℕ) :
    kf_TO Q c₃ c₄ (d + 1) = kf_GO Q c₃ c₄ (d + 1) - kf_GO Q c₃ c₄ d := by
  have hq := kf_q_ne_zero hQ
  have hw : (kf_w : K⸨X⸩) ≠ 0 := kf_w_ne_zero
  unfold kf_TO kf_GO kf_Ft kf_Ht kf_c₁ kf_c₂
  rw [kf_S_eq Q hQ (d + 1), kf_R_rec Q hQ d, kf_psi_rec' Q hQ d, kf_z_eq]
  simp only [kf_mon_add, kf_mon_sub, kf_mon_C_mul, kf_mon0_inv Q, ← kf_q_pow, kf_one_eq.symm,
    show kf_mon 0 Q = kf_q Q from rfl]
  field_simp
  ring

/-- **Lemma P111 (d)**, truncated: `Σ_{d<D+1} T_d = (c₁ + c₂w − G₁) + G_{D+1}`, divided by
`1 − z`

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; the telescoped certificate for all `c₃,
c₄`, truncated at `d ≤ D`; (A°), (B°) are its cases `(c₃, c₄) = (Q, 0), (0, Q)`, whose right-hand
sides are not simplified as series here; their coefficients of `zⁱ` are Theorem 132 (a) (A°), (B°).
The infinite sums are not formed in Lean.

[formalises: v138 Lemma P111 (d, truncated)] -/
theorem kf_certO (Q : K) (hQ : Q ≠ 0) (c₃ c₄ : K) (D : ℕ) :
    ∑ d ∈ range (D + 1), kf_TO Q c₃ c₄ d =
      (kf_mon 0 (kf_c₁ Q c₃ c₄) + kf_mon 1 (kf_c₂ Q c₃ c₄)) * kf_psi Q 0 - kf_GO Q c₃ c₄ 0 +
        kf_GO Q c₃ c₄ D := by
  rw [sum_range_succ']
  simp_rw [kf_certO_step Q hQ]
  rw [sum_range_sub (kf_GO Q c₃ c₄)]
  have h0 : kf_TO Q c₃ c₄ 0 = (kf_mon 0 (kf_c₁ Q c₃ c₄) + kf_mon 1 (kf_c₂ Q c₃ c₄)) *
      kf_psi Q 0 := by
    simp only [kf_TO, kf_Ft, kf_Ht, kf_R_zero, kf_S_zero, mul_zero, pow_zero, pow_one]
    rw [kf_mon_eq_C_mul 1, ← kf_mon_zero_left]
    ring
  rw [h0]
  ring

lemma kf_GO_coeff (Q : K) (c₃ c₄ : K) {D : ℕ} {N : ℤ} (hD : N < D) :
    (kf_GO Q c₃ c₄ D).coeff N = 0 := by
  have e : kf_GO Q c₃ c₄ D =
      kf_mon 0 (-(c₃ + c₄)) * kf_mon (-1) 1 * kf_wpoly (kf_rP Q (D + 1)) (D + 1 + 1) *
        kf_psi Q D +
      kf_mon 0 (c₄ * Q ^ (2 * D + 3)) * kf_mon 0 1 * kf_wpoly (kf_rP Q D) (D + 1) * kf_psi Q D +
      kf_mon 0 ((c₃ + c₄) * Q) * kf_mon (-1) 1 * kf_wpoly (kf_rP Q D) (D + 1) * kf_psi Q D := by
    rw [kf_GO, kf_R, kf_R, ← kf_one_eq, kf_q_pow, kf_mon_mul_mon, kf_mon_mul_mon, add_zero,
      show kf_mon 0 (-(c₃ + c₄)) = -kf_mon 0 (c₃ + c₄) by
        rw [eq_neg_iff_add_eq_zero, ← kf_mon_add]; simp [kf_mon]]
    ring
  rw [e, HahnSeries.coeff_add, HahnSeries.coeff_add, kf_term_coeff, kf_term_coeff,
    kf_term_coeff]
  rw [kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_, kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_,
    kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_]
  · ring
  · have : ¬ D < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega
  · have : ¬ D < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega
  · have : ¬ D + 1 < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega

/-- The relation of Lemma P111 (d) on the coefficients: for `i ∉ {−1, −2}`,
`c₁K°(i, 0) + c₂K°(i, 1) + c₃J°(i, 0) + c₄J°(i, 1) = 0`. -/
theorem kf_relO (Q : K) (hQ : Q ≠ 0) (c₃ c₄ : K) {i : ℤ} (hi : i ≠ -1) (hi' : i ≠ -2) :
    kf_c₁ Q c₃ c₄ * kf_Ko Q i 0 + kf_c₂ Q c₃ c₄ * kf_Ko Q i 1 + c₃ * kf_Jo Q i 0 +
      c₄ * kf_Jo Q i 1 = 0 := by
  set D := i.toNat + 4
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff (i + 1)) (kf_certO Q hQ c₃ c₄ D)
  simp only [kf_TO, sum_add_distrib, ← mul_sum] at h
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, kf_mon0_mul_coeff] at h
  have e1 : (kf_FD Q 0 2 (D + 1)).coeff (i + 1) = kf_Ko Q i 0 :=
    kf_FD_coeff Q hQ (by push_cast; ring) (by push_cast; ring) (by omega)
  have e2 : (kf_FD Q 1 4 (D + 1)).coeff (i + 1) = kf_Ko Q i 1 :=
    kf_FD_coeff Q hQ (by push_cast; ring) (by push_cast; ring) (by omega)
  have e3 : (kf_HD Q 0 (2 + 1) (D + 1)).coeff (i + 1) = kf_Jo Q i 0 :=
    kf_HD_coeff Q hQ (by push_cast; ring) (by push_cast; ring) (by omega)
  have e4 : (kf_HD Q 1 (4 + 1) (D + 1)).coeff (i + 1) = kf_Jo Q i 1 :=
    kf_HD_coeff Q hQ (by push_cast; ring) (by push_cast; ring) (by omega)
  simp only [kf_FD, kf_HD] at e1 e2 e3 e4
  rw [e1, e2, e3, e4, kf_GO_coeff Q c₃ c₄ (D := D) (by omega)] at h
  rw [h]
  have hG : (kf_GO Q c₃ c₄ 0).coeff (i + 1) = (-(c₃ + c₄) * (if 0 ≤ i then 1 else 0)) +
      (c₄ * Q ^ 3 * (if 0 ≤ i + 1 then 1 else 0) +
        (c₃ + c₄) * Q * (if 0 ≤ i then 1 else 0)) := by
    simp only [kf_GO, kf_R_zero, mul_one, kf_R_succ Q hQ, kf_S_zero, mul_zero, sub_zero, pow_zero,
      zero_add]
    rw [add_mul, add_mul, show kf_q Q ^ 3 = kf_mon 0 (Q ^ 3) from kf_q_pow Q 3,
      kf_mon_mul_mon, show kf_mon 0 (c₃ + c₄) * kf_q Q = kf_mon 0 ((c₃ + c₄) * Q) from
        kf_mon_mul_mon _ _ _ _ |>.trans (by simp), neg_mul, neg_mul, mul_assoc, mul_assoc,
      mul_assoc, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_neg,
      kf_mon_mul_coeff, kf_mon_mul_coeff, kf_mon_mul_coeff, kf_mon_mul_coeff, kf_mon_mul_coeff]
    simp only [kf_psi_coeff, kf_e_zero, show i + 1 + 0 + -1 = i by ring,
      show i + 1 + (0 + 0) = i + 1 by ring]
    ring
  rw [hG, add_mul, HahnSeries.coeff_add, kf_mon0_mul_coeff, kf_mon_mul_coeff, kf_psi_coeff,
    kf_psi_coeff, kf_e_zero, kf_e_zero]
  unfold kf_c₁ kf_c₂
  split_ifs <;> first | (exfalso; omega) | ring

/-! ## Theorem 132 (a) -/

/-- **Theorem 132 (a)**, (A°): `Q·J°(i, 0) = (1 + Q − Q²)·K°(i, 0) − K°(i, 1)` for `i ≠ −1, −2`. -/
theorem kf_relAo (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : i ≠ -1) (hi' : i ≠ -2) :
    Q * kf_Jo Q i 0 = (1 + Q - Q ^ 2) * kf_Ko Q i 0 - kf_Ko Q i 1 := by
  have h := kf_relO Q hQ 1 0 hi hi'
  have hQ' : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ
  unfold kf_c₁ kf_c₂ at h
  linear_combination Q * h + (kf_Ko Q i 0 - kf_Ko Q i 1) * hQ'

/-- **Theorem 132 (a)**, (B°): `Q·J°(i, 1) = (1 + Q − Q⁴)·K°(i, 0) − (1 + Q²)·K°(i, 1)` for
`i ≠ −1, −2`. -/
theorem kf_relBo (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : i ≠ -1) (hi' : i ≠ -2) :
    Q * kf_Jo Q i 1 = (1 + Q - Q ^ 4) * kf_Ko Q i 0 - (1 + Q ^ 2) * kf_Ko Q i 1 := by
  have h := kf_relO Q hQ 0 1 hi hi'
  have hQ' : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ
  unfold kf_c₁ kf_c₂ at h
  linear_combination Q * h + (kf_Ko Q i 0 - kf_Ko Q i 1) * hQ'

/-- **Theorem 132 (a)**, (a°): for `i ≥ −m − 1`,
`K°(i, m+2) = (1 + Q)K°(i, m+1) − Q(1 − Q^{2m+2})K°(i, m) − Q^{2m+3}J°(i, m)`. -/
theorem kf_relao (Q : K) (hQ : Q ≠ 0) (m : ℕ) {i : ℤ} (hi : -(m : ℤ) - 1 ≤ i) :
    kf_Ko Q i (m + 2) = (1 + Q) * kf_Ko Q i (m + 1) - Q * (1 - Q ^ (2 * m + 2)) * kf_Ko Q i m -
      Q ^ (2 * m + 3) * kf_Jo Q i m := by
  set D := i.toNat + m + 4
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_sysF Q hQ (m + 1) (2 * m + 2) D)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add] at h
  rw [kf_inhom_coeff Q (m + 1) (by omega)] at h
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, add_mul, one_mul, mul_sub,
    kf_q_mul_coeff, kf_qpow_mul_coeff] at h
  have e0 : (kf_FD Q (m + 1) (2 * m + 2) (D + 1)).coeff i = kf_Ko Q i m :=
    kf_Ko_FD Q hQ rfl (by omega)
  have e0' : (kf_FD Q (m + 1) (2 * m + 2) D).coeff i = kf_Ko Q i m :=
    kf_Ko_FD Q hQ rfl (by omega)
  have e1 : (kf_FD Q (m + 1 + 1) (2 * m + 2 + 2) (D + 1)).coeff i = kf_Ko Q i (m + 1) :=
    kf_Ko_FD Q hQ (by ring) (by omega)
  have e2 : (kf_FD Q (m + 1 + 2) (2 * m + 2 + 4) (D + 1)).coeff i = kf_Ko Q i (m + 2) :=
    kf_Ko_FD Q hQ (m := m + 2) (by ring) (by omega)
  have e3 : (kf_HD Q (m + 1) (2 * m + 2 + 1) D).coeff i = kf_Jo Q i m :=
    kf_Jo_HD Q hQ (by ring) (by omega)
  rw [e0, e0', e1, e2, e3] at h
  linear_combination h

/-- **Theorem 132 (a)**, (b°): for all `i`,
`J°(i, m+2) = (1 + Q)J°(i, m+1) − Q(1 − Q^{2m+3})J°(i, m) − Q^{2m+5}K°(i, m+1)`. -/
theorem kf_relbo (Q : K) (hQ : Q ≠ 0) (m : ℕ) (i : ℤ) :
    kf_Jo Q i (m + 2) = (1 + Q) * kf_Jo Q i (m + 1) - Q * (1 - Q ^ (2 * m + 3)) * kf_Jo Q i m -
      Q ^ (2 * m + 5) * kf_Ko Q i (m + 1) := by
  set D := i.toNat + m + 4
  have h := congrArg (fun f : K⸨X⸩ ↦ f.coeff i) (kf_sysH Q hQ (m + 1) (2 * m + 3) D)
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, add_mul, one_mul, mul_sub,
    kf_q_mul_coeff, kf_qpow_mul_coeff] at h
  have e0 : (kf_HD Q (m + 1) (2 * m + 3) (D + 1)).coeff i = kf_Jo Q i m :=
    kf_Jo_HD Q hQ rfl (by omega)
  have e0' : (kf_HD Q (m + 1) (2 * m + 3) D).coeff i = kf_Jo Q i m :=
    kf_Jo_HD Q hQ rfl (by omega)
  have e1 : (kf_HD Q (m + 1 + 1) (2 * m + 3 + 2) (D + 1)).coeff i = kf_Jo Q i (m + 1) :=
    kf_Jo_HD Q hQ (by ring) (by omega)
  have e2 : (kf_HD Q (m + 1 + 2) (2 * m + 3 + 4) (D + 1)).coeff i = kf_Jo Q i (m + 2) :=
    kf_Jo_HD Q hQ (m := m + 2) (by ring) (by omega)
  have e3 : (kf_FD Q (m + 1 + 1) (2 * m + 3 + 1) D).coeff i = kf_Ko Q i (m + 1) :=
    kf_Ko_FD Q hQ (by ring) (by omega)
  rw [e0, e0', e1, e2, e3] at h
  linear_combination h

/-- **Theorem 132 (a)** (whole part): (A°), (B°) for `i ≠ −1, −2`, (a°) for `i ≥ −m − 1`, (b°)
for all `i`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K°(i, m)`, `J°(i,
m)` are the finite double sums `kf_Ko`, `kf_Jo`; each relation in the addendum's range of `i`;
nothing is left out.

[formalises: v138 Theorem 132 (a)] -/
theorem kf_thm132a (Q : K) (hQ : Q ≠ 0) :
    (∀ i : ℤ, i ≠ -1 → i ≠ -2 →
      Q * kf_Jo Q i 0 = (1 + Q - Q ^ 2) * kf_Ko Q i 0 - kf_Ko Q i 1) ∧
    (∀ i : ℤ, i ≠ -1 → i ≠ -2 →
      Q * kf_Jo Q i 1 = (1 + Q - Q ^ 4) * kf_Ko Q i 0 - (1 + Q ^ 2) * kf_Ko Q i 1) ∧
    (∀ (m : ℕ) (i : ℤ), -(m : ℤ) - 1 ≤ i → kf_Ko Q i (m + 2) = (1 + Q) * kf_Ko Q i (m + 1) -
      Q * (1 - Q ^ (2 * m + 2)) * kf_Ko Q i m - Q ^ (2 * m + 3) * kf_Jo Q i m) ∧
    (∀ (m : ℕ) (i : ℤ), kf_Jo Q i (m + 2) = (1 + Q) * kf_Jo Q i (m + 1) -
      Q * (1 - Q ^ (2 * m + 3)) * kf_Jo Q i m - Q ^ (2 * m + 5) * kf_Ko Q i (m + 1)) :=
  ⟨fun _ hi hi' ↦ kf_relAo Q hQ hi hi', fun _ hi hi' ↦ kf_relBo Q hQ hi hi',
    fun m _ hi ↦ kf_relao Q hQ m hi, kf_relbo Q hQ⟩

/-! ## Theorem 132 (b), (c), (d) -/

/-- The solution of the system of Theorem 132 (b) with initial values `(x₀, y₀)`, `(x₁, y₁)`:
`x_{m+2} = (1 + Q)x_{m+1} − Q(1 − Q^{2m+2})x_m − Q^{2m+2}y_m`,
`y_{m+2} = (1 + Q)y_{m+1} − Q(1 − Q^{2m+3})y_m − Q^{2m+6}x_{m+1}`. -/
def kf_seqO (Q x₀ y₀ x₁ y₁ : K) : ℕ → K × K
  | 0 => (x₀, y₀)
  | 1 => (x₁, y₁)
  | m + 2 =>
    ((1 + Q) * (kf_seqO Q x₀ y₀ x₁ y₁ (m + 1)).1 - Q * (1 - Q ^ (2 * m + 2)) *
        (kf_seqO Q x₀ y₀ x₁ y₁ m).1 - Q ^ (2 * m + 2) * (kf_seqO Q x₀ y₀ x₁ y₁ m).2,
      (1 + Q) * (kf_seqO Q x₀ y₀ x₁ y₁ (m + 1)).2 - Q * (1 - Q ^ (2 * m + 3)) *
        (kf_seqO Q x₀ y₀ x₁ y₁ m).2 - Q ^ (2 * m + 6) * (kf_seqO Q x₀ y₀ x₁ y₁ (m + 1)).1)

/-- `A_m`: `(A₀, c°₀) = (1, 1 + Q − Q²)`, `(A₁, c°₁) = (0, 1 + Q − Q⁴)`. -/
def kf_A (Q : K) (m : ℕ) : K := (kf_seqO Q 1 (1 + Q - Q ^ 2) 0 (1 + Q - Q ^ 4) m).1
/-- `c°_m`. -/
def kf_co (Q : K) (m : ℕ) : K := (kf_seqO Q 1 (1 + Q - Q ^ 2) 0 (1 + Q - Q ^ 4) m).2
/-- `B_m`: `(B₀, e°₀) = (0, −1)`, `(B₁, e°₁) = (1, −1 − Q²)`. -/
def kf_B (Q : K) (m : ℕ) : K := (kf_seqO Q 0 (-1) 1 (-1 - Q ^ 2) m).1
/-- `e°_m`. -/
def kf_eo (Q : K) (m : ℕ) : K := (kf_seqO Q 0 (-1) 1 (-1 - Q ^ 2) m).2

/-- **Theorem 132 (b)**: for all `i, m ≥ 0`, `K°(i, m) = A_m·U_i + B_m·V_i` and
`Q·J°(i, m) = c°_m·U_i + e°_m·V_i` (`U_i = K°(i, 0)`, `V_i = K°(i, 1)`)

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K°(i, m)`, `J°(i,
m)` are the finite double sums `kf_Ko`, `kf_Jo`; `(A_m, c°_m)`, `(B_m, e°_m)` are `kf_seqO` with the
addendum's recurrences and initial values; nothing is left out.

[formalises: v138 Theorem 132 (b)] -/
theorem kf_thm132b (Q : K) (hQ : Q ≠ 0) {i : ℤ} (hi : 0 ≤ i) (m : ℕ) :
    kf_Ko Q i m = kf_A Q m * kf_Ko Q i 0 + kf_B Q m * kf_Ko Q i 1 ∧
      Q * kf_Jo Q i m = kf_co Q m * kf_Ko Q i 0 + kf_eo Q m * kf_Ko Q i 1 := by
  have key : ∀ m : ℕ, (kf_Ko Q i m = kf_A Q m * kf_Ko Q i 0 + kf_B Q m * kf_Ko Q i 1 ∧
      Q * kf_Jo Q i m = kf_co Q m * kf_Ko Q i 0 + kf_eo Q m * kf_Ko Q i 1) ∧
      (kf_Ko Q i (m + 1) = kf_A Q (m + 1) * kf_Ko Q i 0 + kf_B Q (m + 1) * kf_Ko Q i 1 ∧
      Q * kf_Jo Q i (m + 1) = kf_co Q (m + 1) * kf_Ko Q i 0 + kf_eo Q (m + 1) * kf_Ko Q i 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨by simp [kf_A, kf_B, kf_seqO], ?_⟩, by simp [kf_A, kf_B, kf_seqO], ?_⟩
      · rw [kf_relAo Q hQ (by omega) (by omega)]; simp [kf_co, kf_eo, kf_seqO]; ring
      · rw [kf_relBo Q hQ (by omega) (by omega)]; simp [kf_co, kf_eo, kf_seqO]; ring
    | succ m ih =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
      refine ⟨⟨h3, h4⟩, ?_, ?_⟩
      · rw [kf_relao Q hQ m (by omega), h1, h3]
        have : Q ^ (2 * m + 3) * kf_Jo Q i m = Q ^ (2 * m + 2) * (Q * kf_Jo Q i m) := by ring
        rw [this, h2]
        simp only [kf_A, kf_B, kf_co, kf_eo, kf_seqO]
        ring
      · have : Q * kf_Jo Q i (m + 1 + 1) = (1 + Q) * (Q * kf_Jo Q i (m + 1)) -
            Q * (1 - Q ^ (2 * m + 3)) * (Q * kf_Jo Q i m) -
              Q ^ (2 * m + 6) * kf_Ko Q i (m + 1) := by
          rw [kf_relbo Q hQ m]; ring
        rw [this, h2, h4, h3]
        simp only [kf_A, kf_B, kf_co, kf_eo, kf_seqO]
        ring
  exact (key m).1

lemma kf_Ko00 (Q : K) : kf_Ko Q 0 0 = 1 := by
  simp [kf_Ko, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ]

lemma kf_Ko01 (Q : K) : kf_Ko Q 0 1 = 1 + Q := by
  simp [kf_Ko, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ]

lemma kf_Ko10 (Q : K) : kf_Ko Q 1 0 = 1 + Q⁻¹ := by
  simp [kf_Ko, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ]

lemma kf_Ko11 (Q : K) (hQ : Q ≠ 0) : kf_Ko Q 1 1 = Q + 3 + Q⁻¹ := by
  simp [kf_Ko, kf_P, kf_Pt, kf_E, kf_gb, sum_range_succ, qChoose_succ_succ]
  field_simp
  ring

/-- **Theorem 132 (c)**: `U₀ = 1`, `V₀ = 1 + Q`, `U₁ = 1 + Q⁻¹`, `V₁ = Q + 3 + Q⁻¹`, with
determinant `U₀V₁ − U₁V₀ = 1`; `A_m = V₁·K°(0, m) − V₀·K°(1, m)`, `B_m = K°(1, m) − U₁·K°(0, m)`,
and `K°(i, m) = A_m·U_i + B_m·V_i` for all `i, m ≥ 0` (so the array has rank exactly two)

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K°(i, m)`, `J°(i,
m)` are the finite double sums `kf_Ko`, `kf_Jo`; "rank exactly 2" is the formula of (b) with the
determinant `1` (no `Matrix.rank`).

[formalises: v138 Theorem 132 (c)] -/
theorem kf_thm132c (Q : K) (hQ : Q ≠ 0) :
    kf_Ko Q 0 0 = 1 ∧ kf_Ko Q 0 1 = 1 + Q ∧ kf_Ko Q 1 0 = 1 + Q⁻¹ ∧
    kf_Ko Q 1 1 = Q + 3 + Q⁻¹ ∧
    kf_Ko Q 0 0 * kf_Ko Q 1 1 - kf_Ko Q 1 0 * kf_Ko Q 0 1 = 1 ∧
    (∀ m, kf_A Q m = kf_Ko Q 1 1 * kf_Ko Q 0 m - kf_Ko Q 0 1 * kf_Ko Q 1 m) ∧
    (∀ m, kf_B Q m = kf_Ko Q 1 m - kf_Ko Q 1 0 * kf_Ko Q 0 m) ∧
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i → kf_Ko Q i m = kf_A Q m * kf_Ko Q i 0 + kf_B Q m * kf_Ko Q i 1) := by
  have hdet : kf_Ko Q 0 0 * kf_Ko Q 1 1 - kf_Ko Q 1 0 * kf_Ko Q 0 1 = 1 := by
    rw [kf_Ko00, kf_Ko01, kf_Ko10, kf_Ko11 Q hQ]
    field_simp
    ring
  refine ⟨kf_Ko00 Q, kf_Ko01 Q, kf_Ko10 Q, kf_Ko11 Q hQ, hdet, fun m ↦ ?_, fun m ↦ ?_,
    fun i m hi ↦ (kf_thm132b Q hQ hi m).1⟩
  · rw [(kf_thm132b Q hQ le_rfl m).1, (kf_thm132b Q hQ zero_le_one m).1]
    linear_combination (-kf_A Q m) * hdet
  · rw [(kf_thm132b Q hQ le_rfl m).1, (kf_thm132b Q hQ zero_le_one m).1]
    linear_combination (-kf_B Q m) * hdet +
      (kf_B Q m * kf_Ko Q 1 1 + kf_A Q m * kf_Ko Q 1 0) * kf_Ko00 Q

/-- **Theorem 132 (d)**: the reflection `K°(i, m)(Q) = K°(m, i)(1/Q)` for `i, m ≥ 0`

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K°(i, m)`, `J°(i,
m)` are the finite double sums `kf_Ko`, `kf_Jo`; `K°` at `1/Q` is `kf_Ko Q⁻¹`; nothing is left out.

[formalises: v138 Theorem 132 (d)] -/
theorem kf_thm132d (Q : K) (hQ : Q ≠ 0) (i m : ℕ) : kf_Ko Q i m = kf_Ko Q⁻¹ m i := by
  rw [kf_Ko, kf_Ko, kf_P_inv Q hQ]
  congr 1 <;> ring

/-- **Theorem 132** (whole): parts (a)–(d).

Scope: over a field `K` with `Q ≠ 0` (the addendum: Laurent polynomials in `Q`); `K°(i, m)`, `J°(i,
m)` are the finite double sums `kf_Ko`, `kf_Jo`; "rank exactly 2" in (c) is the formula of (b) with
the determinant `1`.

[formalises: v138 Theorem 132] -/
theorem kf_theorem132 (Q : K) (hQ : Q ≠ 0) :
    ((∀ i : ℤ, i ≠ -1 → i ≠ -2 →
        Q * kf_Jo Q i 0 = (1 + Q - Q ^ 2) * kf_Ko Q i 0 - kf_Ko Q i 1) ∧
      (∀ i : ℤ, i ≠ -1 → i ≠ -2 →
        Q * kf_Jo Q i 1 = (1 + Q - Q ^ 4) * kf_Ko Q i 0 - (1 + Q ^ 2) * kf_Ko Q i 1) ∧
      (∀ (m : ℕ) (i : ℤ), -(m : ℤ) - 1 ≤ i → kf_Ko Q i (m + 2) = (1 + Q) * kf_Ko Q i (m + 1) -
        Q * (1 - Q ^ (2 * m + 2)) * kf_Ko Q i m - Q ^ (2 * m + 3) * kf_Jo Q i m) ∧
      (∀ (m : ℕ) (i : ℤ), kf_Jo Q i (m + 2) = (1 + Q) * kf_Jo Q i (m + 1) -
        Q * (1 - Q ^ (2 * m + 3)) * kf_Jo Q i m - Q ^ (2 * m + 5) * kf_Ko Q i (m + 1))) ∧
    (∀ (i : ℤ) (m : ℕ), 0 ≤ i →
      kf_Ko Q i m = kf_A Q m * kf_Ko Q i 0 + kf_B Q m * kf_Ko Q i 1 ∧
      Q * kf_Jo Q i m = kf_co Q m * kf_Ko Q i 0 + kf_eo Q m * kf_Ko Q i 1) ∧
    (kf_Ko Q 0 0 = 1 ∧ kf_Ko Q 0 1 = 1 + Q ∧ kf_Ko Q 1 0 = 1 + Q⁻¹ ∧
      kf_Ko Q 1 1 = Q + 3 + Q⁻¹ ∧
      kf_Ko Q 0 0 * kf_Ko Q 1 1 - kf_Ko Q 1 0 * kf_Ko Q 0 1 = 1 ∧
      (∀ m, kf_A Q m = kf_Ko Q 1 1 * kf_Ko Q 0 m - kf_Ko Q 0 1 * kf_Ko Q 1 m) ∧
      (∀ m, kf_B Q m = kf_Ko Q 1 m - kf_Ko Q 1 0 * kf_Ko Q 0 m) ∧
      (∀ (i : ℤ) (m : ℕ), 0 ≤ i →
        kf_Ko Q i m = kf_A Q m * kf_Ko Q i 0 + kf_B Q m * kf_Ko Q i 1)) ∧
    (∀ i m : ℕ, kf_Ko Q i m = kf_Ko Q⁻¹ m i) :=
  ⟨kf_thm132a Q hQ, fun _ _ hi ↦ kf_thm132b Q hQ hi _, kf_thm132c Q hQ, kf_thm132d Q hQ⟩

/-- **Lemma P111 (a)**, coefficientwise: for `m ≥ 0` the coefficient of `zⁱ` of `ℱ_m/(1 − z)`,
truncated at `d < D`, is `K°(i, m)` and that of `ℋ_m/(1 − z)` is `J°(i, m)`, for every
`D > i + m + 1` (both vanish for `i < −m − 1`).

Scope: Laurent series in `z` (`K⸨X⸩`, `w = z⁻¹`) over a field `K` with `Q ≠ 0`; `ℱ_m/(1 − z)`,
`ℋ_m/(1 − z)` are the truncations `kf_FD (m+1) (2m+2)`, `kf_HD (m+1) (2m+3)` over `d < D`; the
infinite sums over `d` are not formed in Lean.

[formalises: v138 Lemma P111 (a, coefficientwise)] -/
theorem kf_lemmaP111a (Q : K) (hQ : Q ≠ 0) (m D : ℕ) (i : ℤ) (hD : (i + m + 1).toNat + 1 ≤ D) :
    (kf_FD Q (m + 1) (2 * m + 2) D).coeff i = kf_Ko Q i m ∧
      (kf_HD Q (m + 1) (2 * m + 3) D).coeff i = kf_Jo Q i m :=
  ⟨kf_Ko_FD Q hQ rfl hD, kf_Jo_HD Q hQ rfl hD⟩

/-- **Lemma P111 (b)**, truncated: with `ℱ_m`, `ℋ_m` summed over `d < D + 1` on the left and over
`d < D` on the right (all divided by `1 − z`),
`Q·ℱ_m − (1 + Q)ℱ_{m+1} + ℱ_{m+2} = w^{m+1}(Q − w)(1 − w) + Q^{2m+3}(ℱ_m − ℋ_m)` and
`Q·ℋ_m − (1 + Q)ℋ_{m+1} + ℋ_{m+2} = Q^{2m+4}(ℋ_m − Q·ℱ_{m+1})`.

Scope: Laurent series in `z` over a field `K` with `Q ≠ 0`; an identity between truncations, whose
coefficients give (a°), (b°) of Theorem 132 (a); the identity of the infinite sums is not
formalised.

[formalises: v138 Lemma P111 (b, truncated)] -/
theorem kf_lemmaP111b (Q : K) (hQ : Q ≠ 0) (m D : ℕ) :
    kf_q Q * kf_FD Q (m + 1) (2 * m + 2) (D + 1) -
        (1 + kf_q Q) * kf_FD Q (m + 1 + 1) (2 * m + 2 + 2) (D + 1) +
        kf_FD Q (m + 1 + 2) (2 * m + 2 + 4) (D + 1) =
      kf_w ^ (m + 1) * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
        kf_q Q ^ (2 * m + 2 + 1) *
          (kf_FD Q (m + 1) (2 * m + 2) D - kf_HD Q (m + 1) (2 * m + 2 + 1) D) ∧
    kf_q Q * kf_HD Q (m + 1) (2 * m + 3) (D + 1) -
        (1 + kf_q Q) * kf_HD Q (m + 1 + 1) (2 * m + 3 + 2) (D + 1) +
        kf_HD Q (m + 1 + 2) (2 * m + 3 + 4) (D + 1) =
      kf_q Q ^ (2 * m + 3 + 1) *
        (kf_HD Q (m + 1) (2 * m + 3) D - kf_q Q * kf_FD Q (m + 1 + 1) (2 * m + 3 + 1) D) :=
  ⟨kf_sysF Q hQ (m + 1) (2 * m + 2) D, kf_sysH Q hQ (m + 1) (2 * m + 3) D⟩

end MockTheta.K4
