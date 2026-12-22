module

public import MockTheta.K137Basic
import Mathlib.Tactic

/-!
# Lemma P109 of v137: the polynomials `R_n`, `S_n` and the generating functions

`R_n = Σ_a Q^{2a²}wᵃ[n; 2a]`, `S_n = −Σ_{a≥1} Q^{2a²−2a+1}wᵃ[n; 2a−1]` (`kf_R`, `kf_S`, as Laurent
series in `z`, `w = 1/z`). Lemma P109 (b) is `kf_R_zero`, `kf_S_zero`, `kf_R_succ`, `kf_S_succ`,
`kf_QS`, `kf_R_rec`.

The `d`-th terms of `F/(1 − z)` and `H/(1 − z)` with weights `Q^{cd}` and `wʲ` are
`kf_Ft j c d = Q^{cd}wʲR_d/((Qw; Q)_{2d}(1 − z))` and `kf_Ht j c d` (with `S_d`); `F_m` of v137 has
`(j, c) = (m, 2m+1)`, `H_m` has `(m, 2m+2)`, `ℱ_m` of v138 has `(m+1, 2m+2)`, `ℋ_m` has
`(m+1, 2m+3)`. `kf_FD j c D`, `kf_HD j c D` are the sums over `d < D`. The proofs of Lemma P109 (c),
(d) are identities between these finite sums with an explicit boundary term (`kf_sysF`, `kf_sysH`,
`kf_certA`, `kf_certB`); the coefficient of `zᴺ` of `kf_FD j c D` is `P_{N+j, 2N+2j+1−c}` once `D`
exceeds `N + j` (`kf_FD_coeff`), that of `kf_HD j (c+1) D` is `J_{N+j, 2N+2j+1−c}` (`kf_HD_coeff`),
and the boundary terms have no coefficient at `zᴺ` for large `D`.
-/

@[expose] public section

open Finset
open scoped LaurentSeries

namespace MockTheta.K4

variable {K : Type*} [Field K]

/-! ## The coefficients of `R_n` and `S_n` -/

/-- The coefficient `Q^{2a²}[d; 2a]` of `wᵃ` in `R_d`. -/
def kf_rP (Q : K) (d a : ℕ) : K := Q ^ (2 * a ^ 2) * kf_gb Q d (2 * a)

/-- The coefficient `−Q^{2a²−2a+1}[d; 2a−1]` of `wᵃ` in `S_d`. -/
def kf_sP (Q : K) (d a : ℕ) : K := -(Q ^ (2 * (a : ℤ) ^ 2 - 2 * a + 1) * kf_gb Q d (2 * a - 1))

lemma kf_rP_eq_zero (Q : K) {d a : ℕ} (h : d < 2 * a) : kf_rP Q d a = 0 := by
  simp [kf_rP, kf_gb_of_lt Q (by omega : (d : ℤ) < 2 * a)]

lemma kf_sP_eq_zero (Q : K) {d a : ℕ} (h : d + 1 < 2 * a) : kf_sP Q d a = 0 := by
  simp [kf_sP, kf_gb_of_lt Q (by omega : (d : ℤ) < 2 * a - 1)]

lemma kf_sP_zero_right (Q : K) (d : ℕ) : kf_sP Q d 0 = 0 := by
  unfold kf_sP
  rw [kf_gb_of_neg Q (by norm_num : (2 : ℤ) * ((0 : ℕ) : ℤ) - 1 < 0)]; ring

lemma kf_rP_succ (Q : K) (hQ : Q ≠ 0) (d a : ℕ) :
    kf_rP Q (d + 1) a = kf_rP Q d a - Q ^ d * kf_sP Q d a := by
  unfold kf_rP kf_sP
  rw [Nat.cast_succ, kf_gb_pascal' Q (by omega)]
  rw [show Q ^ (2 * a ^ 2) = Q ^ ((2 * a ^ 2 : ℕ) : ℤ) by rw [zpow_natCast],
    show Q ^ d = Q ^ ((d : ℕ) : ℤ) by rw [zpow_natCast]]
  have : Q ^ ((2 * a ^ 2 : ℕ) : ℤ) * Q ^ ((d : ℤ) + 1 - 2 * a) =
      Q ^ ((d : ℕ) : ℤ) * Q ^ (2 * (a : ℤ) ^ 2 - 2 * a + 1) := by
    rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; congr 1; push_cast; ring
  linear_combination kf_gb Q d (2 * a - 1) * this

lemma kf_sP_succ (Q : K) (hQ : Q ≠ 0) (d a : ℕ) :
    kf_sP Q (d + 1) (a + 1) = kf_sP Q d (a + 1) - Q ^ (d + 1) * kf_rP Q d a := by
  unfold kf_rP kf_sP
  rw [show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; ring, kf_gb_pascal' Q (by omega),
    show 2 * ((a + 1 : ℕ) : ℤ) - 1 - 1 = 2 * (a : ℤ) by push_cast; ring,
    show (d : ℤ) + 1 - (2 * ((a + 1 : ℕ) : ℤ) - 1) = (d : ℤ) - 2 * a by push_cast; ring]
  rw [show Q ^ (2 * a ^ 2) = Q ^ ((2 * a ^ 2 : ℕ) : ℤ) by rw [zpow_natCast],
    show Q ^ (d + 1) = Q ^ ((d + 1 : ℕ) : ℤ) by rw [zpow_natCast]]
  have : Q ^ (2 * ((a + 1 : ℕ) : ℤ) ^ 2 - 2 * ((a + 1 : ℕ) : ℤ) + 1) * Q ^ ((d : ℤ) - 2 * a) =
      Q ^ ((d + 1 : ℕ) : ℤ) * Q ^ ((2 * a ^ 2 : ℕ) : ℤ) := by
    rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; congr 1; push_cast; ring
  linear_combination (-(kf_gb Q d (2 * a))) * this

lemma kf_rP_zero_left (Q : K) (a : ℕ) : kf_rP Q 0 a = if a = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [kf_rP, kf_gb_zero_right]
  · simp [kf_rP_eq_zero Q (by omega : 0 < 2 * a), show a ≠ 0 by omega]

lemma kf_sP_zero_left (Q : K) (a : ℕ) : kf_sP Q 0 a = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact kf_sP_zero_right Q 0
  · unfold kf_sP
    rw [kf_gb_of_lt Q (by omega : ((0 : ℕ) : ℤ) < 2 * (a : ℤ) - 1)]; ring

/-! ## Polynomials in `w` -/

/-- `Σ_{a<B} f(a)·wᵃ`. -/
noncomputable def kf_wpoly (f : ℕ → K) (B : ℕ) : K⸨X⸩ := ∑ a ∈ range B, kf_mon a (f a)

lemma kf_mon_sub (j : ℤ) (b c : K) : kf_mon j (b - c) = kf_mon j b - kf_mon j c := by
  rw [eq_sub_iff_add_eq, ← kf_mon_add, sub_add_cancel]

lemma kf_mon_C_mul (j : ℤ) (x c : K) : kf_mon j (x * c) = kf_mon 0 x * kf_mon j c := by
  rw [kf_mon_mul_mon, zero_add]

lemma kf_wpoly_ext (f : ℕ → K) {B B' : ℕ} (hB : B ≤ B') (h : ∀ a, B ≤ a → f a = 0) :
    kf_wpoly f B' = kf_wpoly f B := by
  unfold kf_wpoly
  symm
  apply sum_subset (range_subset_range.2 hB)
  intro a _ ha
  rw [h a (by simpa using ha)]
  simp [kf_mon]

lemma kf_wpoly_sub (f g : ℕ → K) (B : ℕ) :
    kf_wpoly (fun a ↦ f a - g a) B = kf_wpoly f B - kf_wpoly g B := by
  simp [kf_wpoly, kf_mon_sub, sum_sub_distrib]

lemma kf_wpoly_C_mul (x : K) (f : ℕ → K) (B : ℕ) :
    kf_wpoly (fun a ↦ x * f a) B = kf_mon 0 x * kf_wpoly f B := by
  simp [kf_wpoly, kf_mon_C_mul, mul_sum]

/-- `w·Σ_{a<B} f(a)wᵃ = Σ_{a<B+1} f(a−1)wᵃ`. -/
lemma kf_w_mul_wpoly (f : ℕ → K) (B : ℕ) :
    kf_w * kf_wpoly f B = kf_wpoly (fun a ↦ if a = 0 then 0 else f (a - 1)) (B + 1) := by
  unfold kf_wpoly
  rw [sum_range_succ', mul_sum]
  simp only [kf_mon_mul_mon, one_mul, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
  simp [kf_mon, add_comm]

/-! ## Lemma P109 (b) -/

/-- `R_d = Σ_a Q^{2a²}wᵃ[d; 2a]`. -/
noncomputable def kf_R (Q : K) (d : ℕ) : K⸨X⸩ := kf_wpoly (kf_rP Q d) (d + 1)

/-- `S_d = −Σ_{a≥1} Q^{2a²−2a+1}wᵃ[d; 2a−1]`. -/
noncomputable def kf_S (Q : K) (d : ℕ) : K⸨X⸩ := kf_wpoly (kf_sP Q d) (d + 1)

/-- `Q` as a constant Laurent series. -/
noncomputable abbrev kf_q (Q : K) : K⸨X⸩ := kf_mon 0 Q

lemma kf_q_pow (Q : K) (n : ℕ) : kf_q Q ^ n = kf_mon 0 (Q ^ n) := by
  induction n with
  | zero => simp [kf_one_eq]
  | succ n ih => rw [pow_succ, ih, kf_mon_mul_mon, ← pow_succ]; rfl

lemma kf_w_pow (n : ℕ) : (kf_w : K⸨X⸩) ^ n = kf_mon n 1 := by
  induction n with
  | zero => simp [kf_one_eq]
  | succ n ih => rw [pow_succ, ih, kf_mon_mul_mon]; push_cast; simp

lemma kf_q_ne_zero {Q : K} (hQ : Q ≠ 0) : kf_q Q ≠ 0 := HahnSeries.single_ne_zero hQ

lemma kf_w_ne_zero : (kf_w : K⸨X⸩) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

lemma kf_z_eq : (kf_z : K⸨X⸩) = kf_w⁻¹ := eq_inv_of_mul_eq_one_left kf_z_mul_w

lemma kf_rP_vanish (Q : K) (d a : ℕ) (h : d + 1 ≤ a) : kf_rP Q d a = 0 :=
  kf_rP_eq_zero Q (by omega)

lemma kf_sP_vanish (Q : K) (d a : ℕ) (h : d + 1 ≤ a) (hd : 1 ≤ d ∨ 1 ≤ a) : kf_sP Q d a = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd'
  · exact kf_sP_zero_left Q a
  · exact kf_sP_eq_zero Q (by omega)

/-- **Lemma P109 (b)**, `R₀ = 1`. -/
lemma kf_R_zero (Q : K) : kf_R Q 0 = 1 := by
  simp [kf_R, kf_wpoly, kf_rP_zero_left, kf_one_eq]

/-- **Lemma P109 (b)**, `S₀ = 0`. -/
lemma kf_S_zero (Q : K) : kf_S Q 0 = 0 := by
  simp [kf_S, kf_wpoly, kf_sP_zero_left, kf_mon]

/-- **Lemma P109 (b)**, `R_{d+1} = R_d − Q^d·S_d`. -/
lemma kf_R_succ (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_R Q (d + 1) = kf_R Q d - kf_q Q ^ d * kf_S Q d := by
  unfold kf_R kf_S
  rw [show kf_rP Q (d + 1) = fun a ↦ kf_rP Q d a - Q ^ d * kf_sP Q d a from
    funext (kf_rP_succ Q hQ d), kf_wpoly_sub, kf_wpoly_C_mul, kf_q_pow,
    kf_wpoly_ext (kf_rP Q d) (by omega : d + 1 ≤ d + 1 + 1) (fun a ha ↦ kf_rP_vanish Q d a ha),
    kf_wpoly_ext (kf_sP Q d) (by omega : d + 1 ≤ d + 1 + 1)
      (fun a ha ↦ kf_sP_vanish Q d a ha (by omega))]

/-- **Lemma P109 (b)**, `S_{d+1} = S_d − Q^{d+1}·w·R_d`. -/
lemma kf_S_succ (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_S Q (d + 1) = kf_S Q d - kf_q Q ^ (d + 1) * kf_w * kf_R Q d := by
  unfold kf_R kf_S
  rw [mul_assoc, kf_w_mul_wpoly, kf_q_pow, ← kf_wpoly_C_mul,
    ← kf_wpoly_ext (kf_sP Q d) (by omega : d + 1 ≤ d + 1 + 1)
      (fun a ha ↦ kf_sP_vanish Q d a ha (by omega)), ← kf_wpoly_sub]
  unfold kf_wpoly
  refine sum_congr rfl fun a _ ↦ ?_
  congr 1
  rcases a with _ | a
  · simp [kf_sP_zero_right]
  · simp [kf_sP_succ Q hQ]

/-- **Lemma P109 (b)**, `Q^d·S_d = R_d − R_{d+1}`. -/
lemma kf_QS (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_q Q ^ d * kf_S Q d = kf_R Q d - kf_R Q (d + 1) := by
  rw [kf_R_succ Q hQ]; ring

/-- **Lemma P109 (b)**, (R): `R_{d+2} = (1 + Q)·R_{d+1} − Q·(1 − Q^{2d+1}w)·R_d`. -/
lemma kf_R_rec (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_R Q (d + 2) = (1 + kf_q Q) * kf_R Q (d + 1) -
      kf_q Q * (1 - kf_q Q ^ (2 * d + 1) * kf_w) * kf_R Q d := by
  have h1 := kf_R_succ Q hQ (d + 1)
  have h2 := kf_S_succ Q hQ d
  have h3 := kf_QS Q hQ d
  rw [h1, h2]
  linear_combination (-(kf_q Q)) * h3

/-! ## The terms of the generating functions -/

/-- `Q^{cd}·wʲ·R_d/((Qw; Q)_{2d}(1 − z))`. -/
noncomputable def kf_Ft (Q : K) (j c d : ℕ) : K⸨X⸩ :=
  kf_q Q ^ (c * d) * kf_w ^ j * kf_R Q d * kf_psi Q d

/-- `Q^{cd}·wʲ·S_d/((Qw; Q)_{2d}(1 − z))`. -/
noncomputable def kf_Ht (Q : K) (j c d : ℕ) : K⸨X⸩ :=
  kf_q Q ^ (c * d) * kf_w ^ j * kf_S Q d * kf_psi Q d

/-- `Σ_{d<D} Q^{cd}wʲR_d/((Qw; Q)_{2d}(1 − z))`: `F_m/(1 − z)` truncated at `D` for
`(j, c) = (m, 2m+1)`, `ℱ_m/(1 − z)` for `(m+1, 2m+2)`. -/
noncomputable def kf_FD (Q : K) (j c D : ℕ) : K⸨X⸩ := ∑ d ∈ range D, kf_Ft Q j c d

/-- `Σ_{d<D} Q^{cd}wʲS_d/((Qw; Q)_{2d}(1 − z))`: `H_m/(1 − z)` truncated at `D` for
`(j, c) = (m, 2m+2)`, `ℋ_m/(1 − z)` for `(m+1, 2m+3)`. -/
noncomputable def kf_HD (Q : K) (j c D : ℕ) : K⸨X⸩ := ∑ d ∈ range D, kf_Ht Q j c d

lemma kf_mon_one_pow (Q : K) (n : ℕ) : kf_mon 1 (Q ^ n) = kf_q Q ^ n * kf_w := by
  rw [kf_q_pow, kf_mon_mul_mon]; simp

/-- `1/(Qw; Q)_{2d} = (1 − Q^{2d+1}w)(1 − Q^{2d+2}w)/(Qw; Q)_{2d+2}`. -/
lemma kf_psi_rec' (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_psi Q d = (1 - kf_q Q ^ (2 * d + 1) * kf_w) * (1 - kf_q Q ^ (2 * d + 2) * kf_w) *
      kf_psi Q (d + 1) := by
  rw [kf_psi_rec Q hQ d, kf_mon_one_pow, kf_mon_one_pow]

/-- The step of Lemma P109 (c) (a) for the term with index `d + 1`. -/
lemma kf_sysF_step (Q : K) (hQ : Q ≠ 0) (j c d : ℕ) :
    kf_q Q * kf_Ft Q j c (d + 1) - (1 + kf_q Q) * kf_Ft Q (j + 1) (c + 2) (d + 1) +
      kf_Ft Q (j + 2) (c + 4) (d + 1) =
        kf_q Q ^ (c + 1) * (kf_Ft Q j c d - kf_Ht Q j (c + 1) d) := by
  unfold kf_Ft kf_Ht
  rw [kf_psi_rec' Q hQ d, kf_R_succ Q hQ]
  ring

/-- The step of Lemma P109 (c) (b) for the term with index `d + 1`. -/
lemma kf_sysH_step (Q : K) (hQ : Q ≠ 0) (j c d : ℕ) :
    kf_q Q * kf_Ht Q j c (d + 1) - (1 + kf_q Q) * kf_Ht Q (j + 1) (c + 2) (d + 1) +
      kf_Ht Q (j + 2) (c + 4) (d + 1) =
        kf_q Q ^ (c + 1) * (kf_Ht Q j c d - kf_q Q * kf_Ft Q (j + 1) (c + 1) d) := by
  unfold kf_Ft kf_Ht
  rw [kf_psi_rec' Q hQ d, kf_S_succ Q hQ]
  ring

/-- **Lemma P109 (c) (a)**, truncated: `Q·F_m − (1 + Q)F_{m+1} + F_{m+2}` (over `d < D + 1`) is
`Q·wᵐ(1 − w)(1 − w/Q) + Q^{2m+2}(F_m − H_m)` (over `d < D`), all divided by `1 − z`. -/
theorem kf_sysF (Q : K) (hQ : Q ≠ 0) (j c D : ℕ) :
    kf_q Q * kf_FD Q j c (D + 1) - (1 + kf_q Q) * kf_FD Q (j + 1) (c + 2) (D + 1) +
      kf_FD Q (j + 2) (c + 4) (D + 1) =
        kf_w ^ j * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 +
          kf_q Q ^ (c + 1) * (kf_FD Q j c D - kf_HD Q j (c + 1) D) := by
  unfold kf_FD kf_HD
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ',
    ← sum_sub_distrib, mul_sum]
  simp_rw [kf_sysF_step Q hQ]
  rw [add_comm]
  congr 1
  simp [kf_Ft, kf_R_zero]
  ring

/-- **Lemma P109 (c) (b)**, truncated: `Q·H_m − (1 + Q)H_{m+1} + H_{m+2}` (over `d < D + 1`) is
`Q^{2m+3}(H_m − Q·F_{m+1})` (over `d < D`), all divided by `1 − z`. -/
theorem kf_sysH (Q : K) (hQ : Q ≠ 0) (j c D : ℕ) :
    kf_q Q * kf_HD Q j c (D + 1) - (1 + kf_q Q) * kf_HD Q (j + 1) (c + 2) (D + 1) +
      kf_HD Q (j + 2) (c + 4) (D + 1) =
        kf_q Q ^ (c + 1) * (kf_HD Q j c D - kf_q Q * kf_FD Q (j + 1) (c + 1) D) := by
  unfold kf_FD kf_HD
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ', mul_sum,
    ← sum_sub_distrib, mul_sum]
  simp_rw [kf_sysH_step Q hQ]
  simp [kf_Ht, kf_S_zero]

/-- The certificate `G_{e+1} = z·Q^{−e}(R_{e+1} − R_e)/(Qw; Q)_{2e}` of relation (A), divided by
`1 − z`. -/
noncomputable def kf_GA (Q : K) (e : ℕ) : K⸨X⸩ :=
  (kf_q Q ^ e)⁻¹ * kf_z * (kf_R Q (e + 1) - kf_R Q e) * kf_psi Q e

/-- The certificate `G_{e+1} = [Q^{1−e}z(R_{e+1} − R_e) + Q^{e+2}R_e]/(Qw; Q)_{2e}` of relation
(B), divided by `1 − z`. -/
noncomputable def kf_GB (Q : K) (e : ℕ) : K⸨X⸩ :=
  ((kf_q Q ^ e)⁻¹ * kf_q Q * kf_z * (kf_R Q (e + 1) - kf_R Q e) + kf_q Q ^ (e + 2) * kf_R Q e) *
    kf_psi Q e

lemma kf_S_eq (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_S Q d = (kf_q Q ^ d)⁻¹ * (kf_R Q d - kf_R Q (d + 1)) := by
  rw [← kf_QS Q hQ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (kf_q_ne_zero hQ)), one_mul]

/-- **Lemma P109 (d)**, the telescoping step of (A). -/
lemma kf_certA_step (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_Ft Q 0 1 (d + 1) - kf_Ft Q 1 3 (d + 1) - kf_Ht Q 0 2 (d + 1) =
      kf_GA Q (d + 1) - kf_GA Q d := by
  have hq := kf_q_ne_zero hQ
  have hw : (kf_w : K⸨X⸩) ≠ 0 := kf_w_ne_zero
  unfold kf_Ft kf_Ht kf_GA
  rw [kf_S_eq Q hQ (d + 1), kf_R_rec Q hQ d, kf_psi_rec' Q hQ d, kf_z_eq]
  field_simp
  ring

/-- **Lemma P109 (d)**, the telescoping step of (B). -/
lemma kf_certB_step (Q : K) (hQ : Q ≠ 0) (d : ℕ) :
    kf_Ht Q 1 4 (d + 1) - (1 + kf_q Q) * kf_Ht Q 0 2 (d + 1) + kf_q Q ^ 2 * kf_Ft Q 0 1 (d + 1) =
      kf_GB Q (d + 1) - kf_GB Q d := by
  have hq := kf_q_ne_zero hQ
  have hw : (kf_w : K⸨X⸩) ≠ 0 := kf_w_ne_zero
  unfold kf_Ft kf_Ht kf_GB
  rw [kf_S_eq Q hQ (d + 1), kf_R_rec Q hQ d, kf_psi_rec' Q hQ d, kf_z_eq]
  field_simp
  ring

/-- **Lemma P109 (d)** (A), truncated: `F₀ − F₁ − H₀ − (1 − w)` over `d < D + 1`, divided by
`1 − z`, is the boundary term `G_{D+1}/(1 − z)`. -/
theorem kf_certA (Q : K) (hQ : Q ≠ 0) (D : ℕ) :
    kf_FD Q 0 1 (D + 1) - kf_FD Q 1 3 (D + 1) - kf_HD Q 0 2 (D + 1) - (1 - kf_w) * kf_psi Q 0 =
      kf_GA Q D := by
  unfold kf_FD kf_HD
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_range_succ']
  simp_rw [kf_certA_step Q hQ]
  rw [sum_range_sub (kf_GA Q)]
  simp [kf_GA, kf_Ft, kf_Ht, kf_R_succ Q hQ, kf_R_zero, kf_S_zero]
  ring

/-- **Lemma P109 (d)** (B), truncated: `H₁ − (1 + Q)H₀ + Q²F₀` over `d < D + 1`, divided by
`1 − z`, is the boundary term `G_{D+1}/(1 − z)`. -/
theorem kf_certB (Q : K) (hQ : Q ≠ 0) (D : ℕ) :
    kf_HD Q 1 4 (D + 1) - (1 + kf_q Q) * kf_HD Q 0 2 (D + 1) + kf_q Q ^ 2 * kf_FD Q 0 1 (D + 1) =
      kf_GB Q D := by
  unfold kf_FD kf_HD
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ']
  simp_rw [kf_certB_step Q hQ]
  rw [sum_range_sub (kf_GB Q)]
  simp [kf_GB, kf_Ft, kf_Ht, kf_R_succ Q hQ, kf_R_zero, kf_S_zero]

/-! ## Coefficients (Lemma P109 (a)) -/

lemma kf_term_coeff (Q x : K) (j : ℤ) (f : ℕ → K) (B e : ℕ) (N : ℤ) :
    (kf_mon 0 x * kf_mon j 1 * kf_wpoly f B * kf_psi Q e).coeff N =
      x * ∑ a ∈ range B, f a * kf_e Q e (N + j + a) := by
  unfold kf_wpoly
  rw [mul_sum, sum_mul, HahnSeries.coeff_sum, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [kf_mon_mul_mon, kf_mon_mul_mon, kf_mon_mul_coeff, kf_psi_coeff]
  ring_nf

lemma kf_Ft_coeff (Q : K) (j c d : ℕ) (N : ℤ) :
    (kf_Ft Q j c d).coeff N =
      Q ^ (c * d) * ∑ a ∈ range (d + 1), kf_rP Q d a * kf_e Q d (N + j + a) := by
  rw [kf_Ft, kf_q_pow, kf_w_pow, kf_R, kf_term_coeff]

lemma kf_Ht_coeff (Q : K) (j c d : ℕ) (N : ℤ) :
    (kf_Ht Q j c d).coeff N =
      Q ^ (c * d) * ∑ a ∈ range (d + 1), kf_sP Q d a * kf_e Q d (N + j + a) := by
  rw [kf_Ht, kf_q_pow, kf_w_pow, kf_S, kf_term_coeff]

/-- The summand of the coefficient of `zᴺ` in `kf_FD` is that of `P^{(0,0)}`. -/
lemma kf_rP_e (Q : K) (hQ : Q ≠ 0) (j c d a : ℕ) (N : ℤ) :
    Q ^ (c * d) * (kf_rP Q d a * kf_e Q d (N + j + a)) =
      kf_Pt Q 0 0 (N + j) (2 * N + 2 * j + 1 - c) d a := by
  unfold kf_rP kf_e kf_Pt
  simp only [add_zero]
  rw [show Q ^ kf_E 0 0 (2 * N + 2 * j + 1 - c) a d = Q ^ ((c * d : ℕ) : ℤ) *
      Q ^ ((2 * a ^ 2 : ℕ) : ℤ) * Q ^ (2 * (d : ℤ) ^ 2 - d - 2 * d * (N + j + a)) by
    rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; congr 1; unfold kf_E; push_cast; ring,
    zpow_natCast, zpow_natCast]
  ring

lemma kf_rP_succ_e (Q : K) (hQ : Q ≠ 0) (j c d a : ℕ) (N : ℤ) :
    Q ^ (c * d) * (kf_rP Q (d + 1) a * kf_e Q d (N + j + a)) =
      kf_PLt Q (N + j) (2 * N + 2 * j + 1 - c) d a := by
  unfold kf_rP kf_e kf_PLt
  rw [show Q ^ kf_E 0 0 (2 * N + 2 * j + 1 - c) a d = Q ^ ((c * d : ℕ) : ℤ) *
      Q ^ ((2 * a ^ 2 : ℕ) : ℤ) * Q ^ (2 * (d : ℤ) ^ 2 - d - 2 * d * (N + j + a)) by
    rw [← zpow_add₀ hQ, ← zpow_add₀ hQ]; congr 1; unfold kf_E; push_cast; ring,
    zpow_natCast, zpow_natCast]
  push_cast
  ring

/-- **Lemma P109 (a)**, coefficientwise: the coefficient of `zᴺ` in
`Σ_{d<D} Q^{cd}wʲR_d/((Qw; Q)_{2d}(1 − z))` is `P_{N+j, 2N+2j+1−c}` once `D > N + j`. -/
theorem kf_FD_coeff (Q : K) (hQ : Q ≠ 0) {j c D : ℕ} {N M κ : ℤ} (hM : M = N + j)
    (hκ : κ = 2 * N + 2 * j + 1 - c) (hD : M.toNat + 1 ≤ D) :
    (kf_FD Q j c D).coeff N = kf_P Q 0 0 M κ := by
  subst hM hκ
  rw [kf_P_eq Q 0 0 _ _ hD, kf_FD, HahnSeries.coeff_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [kf_Ft_coeff, mul_sum]
  simp_rw [kf_rP_e Q hQ]
  apply sum_subset (range_subset_range.2 (by simpa using hd))
  intro a _ ha
  by_contra h
  have := kf_Pt_ne_zero h
  simp only [mem_range, not_lt] at ha
  omega

/-- **Lemma P109 (a)**, coefficientwise: the coefficient of `zᴺ` in
`Σ_{d<D} Q^{(c+1)d}wʲS_d/((Qw; Q)_{2d}(1 − z))` is `J_{N+j, 2N+2j+1−c}` once `D > N + j`. -/
theorem kf_HD_coeff (Q : K) (hQ : Q ≠ 0) {j c D : ℕ} {N M κ : ℤ} (hM : M = N + j)
    (hκ : κ = 2 * N + 2 * j + 1 - c) (hD : M.toNat + 1 ≤ D) :
    (kf_HD Q j (c + 1) D).coeff N = kf_J Q M κ := by
  subst hM hκ
  rw [kf_J, kf_P_eq Q 0 0 _ _ hD, kf_PL_eq Q _ _ hD, kf_HD, HahnSeries.coeff_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [kf_Ht_coeff, mul_sum, ← sum_sub_distrib]
  have hs : ∀ a, Q ^ ((c + 1) * d) * (kf_sP Q d a * kf_e Q d (N + j + a)) =
      kf_Pt Q 0 0 (N + j) (2 * N + 2 * j + 1 - c) d a -
        kf_PLt Q (N + j) (2 * N + 2 * j + 1 - c) d a := by
    intro a
    rw [← kf_rP_e Q hQ, ← kf_rP_succ_e Q hQ, kf_rP_succ Q hQ]
    ring
  simp_rw [hs]
  apply sum_subset (range_subset_range.2 (by simpa using hd))
  intro a _ ha
  simp only [mem_range, not_lt] at ha
  have h1 : kf_Pt Q 0 0 (N + j) (2 * N + 2 * j + 1 - c) d a = 0 := by
    by_contra h; have := kf_Pt_ne_zero h; omega
  have h2 : kf_PLt Q (N + j) (2 * N + 2 * j + 1 - c) d a = 0 := by
    by_contra h; have := kf_PLt_ne_zero h; omega
  rw [h1, h2, sub_zero]

lemma kf_sum_e_vanish (Q : K) (f : ℕ → K) (B e : ℕ) (n : ℤ)
    (h : ∀ a, f a ≠ 0 → n + a < 2 * e) : ∑ a ∈ range B, f a * kf_e Q e (n + a) = 0 := by
  refine sum_eq_zero fun a _ ↦ ?_
  by_cases hf : f a = 0
  · rw [hf, zero_mul]
  · rw [kf_e_eq_zero Q (h a hf), mul_zero]

lemma kf_GA_coeff (Q : K) {D : ℕ} {N : ℤ} (hD : N < D) :
    (kf_GA Q D).coeff N = 0 := by
  have hinv : (kf_q Q ^ D)⁻¹ = kf_mon 0 (Q ^ D)⁻¹ := by
    rw [kf_q_pow, kf_mon_zero_left, kf_mon_zero_left, map_inv₀]
  rw [kf_GA, hinv, mul_sub, sub_mul, HahnSeries.coeff_sub, kf_R, kf_R,
    kf_term_coeff, kf_term_coeff]
  rw [kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_, kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_]
  · ring
  · have : ¬ D < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega
  · have : ¬ D + 1 < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega

lemma kf_GB_coeff (Q : K) {D : ℕ} {N : ℤ} (hD : N < D) :
    (kf_GB Q D).coeff N = 0 := by
  have hinv : (kf_q Q ^ D)⁻¹ * kf_q Q = kf_mon 0 ((Q ^ D)⁻¹ * Q) := by
    rw [kf_q_pow, kf_mon_zero_left, ← map_inv₀, ← kf_mon_zero_left, kf_mon_mul_mon, add_zero]
  have h2 : kf_q Q ^ (D + 2) = kf_mon 0 (Q ^ (D + 2)) := kf_q_pow Q _
  rw [kf_GB, hinv, h2, add_mul, mul_sub, sub_mul, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    kf_R, kf_R, show kf_mon 0 (Q ^ (D + 2)) * kf_wpoly (kf_rP Q D) (D + 1) * kf_psi Q D =
      kf_mon 0 (Q ^ (D + 2)) * kf_mon 0 1 * kf_wpoly (kf_rP Q D) (D + 1) * kf_psi Q D by
      rw [← kf_one_eq, mul_one], kf_term_coeff, kf_term_coeff, kf_term_coeff]
  rw [kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_, kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_,
    kf_sum_e_vanish Q _ _ _ _ fun a ha ↦ ?_]
  · ring
  · have : ¬ D < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega
  · have : ¬ D < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega
  · have : ¬ D + 1 < 2 * a := fun h ↦ ha (kf_rP_eq_zero Q h)
    omega

/-- The coefficient of `zᴺ` in `wʲ(Q − w)(1 − w)/(1 − z)` vanishes for `N + j ≥ 0`. -/
lemma kf_inhom_coeff (Q : K) (j : ℕ) {N : ℤ} (hN : 0 ≤ N + j) :
    (kf_w ^ j * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0).coeff N = 0 := by
  have e : kf_w ^ j * (kf_q Q - kf_w) * (1 - kf_w) * kf_psi Q 0 =
      kf_mon j Q * kf_psi Q 0 - kf_mon (j + 1) (1 + Q) * kf_psi Q 0 +
        kf_mon (j + 2) 1 * kf_psi Q 0 := by
    have e1 : kf_w ^ j * kf_q Q = kf_mon j Q := by rw [kf_w_pow, kf_mon_mul_mon]; simp
    have e2 : kf_w ^ (j + 1) * (1 + kf_q Q) = kf_mon (j + 1) (1 + Q) := by
      rw [kf_w_pow, kf_one_eq, ← kf_mon_add, kf_mon_mul_mon]; simp
    have e3 : (kf_w : K⸨X⸩) ^ (j + 2) = kf_mon (j + 2) 1 := by rw [kf_w_pow]; push_cast; rfl
    rw [← e1, ← e2, ← e3]
    ring
  rw [e, HahnSeries.coeff_add, HahnSeries.coeff_sub, kf_mon_mul_coeff, kf_mon_mul_coeff,
    kf_mon_mul_coeff, kf_psi_coeff, kf_psi_coeff, kf_psi_coeff, kf_e_zero, kf_e_zero, kf_e_zero]
  split_ifs <;> first | (exfalso; omega) | ring

end MockTheta.K4
