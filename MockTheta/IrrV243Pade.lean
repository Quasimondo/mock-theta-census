module

public import MockTheta.IrrV243Defs
public import MockTheta.IrrMockPade
import Mathlib.Tactic

/-!
# v243 Lemma P328 (b): the `[M/M]` Padé approximants of `F_c(z; Q) = Σ zⁿ/(c; Q)_n`

The coefficient of `z^m` in `Q_M(z) F_c(z; Q)` is `Σ_{j ≤ M} e_j/(c; Q)_{m−j}`; multiplied by
`(c; Q)_m` it is `rF Q c M m = Σ_j e_j (cQ^{m−j}; Q)_j`. With
`(c; Q)_{2M−j} = (c; Q)_M (cQ^M; Q)_{M−j}`, `rF = (c; Q)_M T` with
`T = Σ_j (−1)^j Q^{C(j,2)} [M; j] (cQ^M; Q)_{M−j} (cQ^{m−j}; Q)_j`.
Expanding the last factor by Rothe's identity and using `[M; j][j; b] = [M; b][M−b; j−b]`, the
sum over `j` is `Σ_{j'} (−1)^{j'} Q^{C(j',2)} [N; j'] (cQ^M; Q)_{N−j'} = (−1)^N Q^{C(N,2)} (cQ^M)^N`
(`N = M − b`, `fp243_inv`), so `T = c^M Σ_b (−1)^{M−b} [M; b] Q^{E(b)}`, and the last sum is a
Rothe sum: `(−1)^M Q^{C(M,2)+M²} (Q^{m−2M}; Q)_M` for `m > 2M`, and `0` for `M < m ≤ 2M` by the
homogeneous Rothe identity. This is `q`-Chu–Vandermonde, with every step in a commutative ring.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V243

open MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `Σ_{j ≤ N} (−1)^j Q^{C(j,2)} [N; j] (xQ^k; Q)_{N−j} = (−1)^N Q^{C(N,2)} (xQ^k)^N`. -/
lemma fp243_inv (Q x : R) (k : ℕ) : ∀ N : ℕ,
    ∑ j ∈ range (N + 1), (-1) ^ j * Q ^ (j.choose 2) * qbin Q N j * apoch x Q k (N - j) =
      (-1) ^ N * Q ^ (N.choose 2) * (x * Q ^ k) ^ N
  | 0 => by simp [apoch]
  | N + 1 => by
    have ih := fp243_inv Q x k N
    set A : ℕ → R := fun n ↦ apoch x Q k n with hA
    set f : ℕ → R := fun j ↦ (-1) ^ j * Q ^ (j.choose 2) * qbin Q N j * A (N - j) with hf
    set g : ℕ → R := fun j ↦ (-1) ^ j * Q ^ (j.choose 2) * Q ^ j * qbin Q N j * A (N + 1 - j)
      with hg
    have h1 : ∑ j ∈ range (N + 1 + 1), (-1) ^ j * Q ^ (j.choose 2) * qbin Q (N + 1) j *
        A (N + 1 - j) = ∑ j ∈ range (N + 1 + 1), g j - ∑ j ∈ range (N + 1), Q ^ j * f j := by
      rw [sum_range_succ' _ (N + 1), sum_range_succ' g (N + 1)]
      simp only [hg, hf, qbin_succ_succ, choose_two_succ, qbin_zero_right, pow_zero,
        Nat.choose_zero_succ, Nat.sub_zero, one_mul]
      rw [add_sub_right_comm, add_left_inj, eq_sub_iff_add_eq, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show N + 1 - (i + 1) = N - i by omega]
      ring
    have h2 : g (N + 1) = 0 := by simp [hg, qbin_eq_zero_of_lt Q (Nat.lt_succ_self N)]
    have h3 : ∀ j ∈ range (N + 1), g j - Q ^ j * f j = -(x * Q ^ (k + N)) * f j := by
      intro j hj
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hs : A (N + 1 - j) = A (N - j) * (1 - x * Q ^ (k + (N - j))) := by
        simp only [hA]
        rw [show N + 1 - j = (N - j) + 1 by omega, apoch_succ]
      have hp : Q ^ j * Q ^ (k + (N - j)) = Q ^ (k + N) := by
        rw [← pow_add]; congr 1; omega
      simp only [hg, hf]
      rw [hs]
      linear_combination -((-1) ^ j * Q ^ (j.choose 2) * qbin Q N j * A (N - j) * x) * hp
    rw [h1, sum_range_succ g (N + 1), h2, add_zero, ← sum_sub_distrib, sum_congr rfl h3,
      ← mul_sum, ih, choose_two_succ]
    ring

lemma fp243_exp {b j m : ℕ} (h : b + j ≤ m) :
    (b + j).choose 2 + (m - (b + j)) * b = b.choose 2 + j.choose 2 + (m - b) * b := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b + j + s - (b + j) = s by omega, show b + j + s - b = j + s by omega, choose_two_add]
  ring

/-- The term of `T` at `j = b + j'`, after Rothe's expansion of `(cQ^{m−j}; Q)_j`. -/
lemma fp243_term (Q c : R) {M m b j : ℕ} (h1 : b + j ≤ M) (h2 : M ≤ m) :
    (-1) ^ (b + j) * Q ^ ((b + j).choose 2) * qbin Q M (b + j) * apoch c Q M (M - (b + j)) *
      ((-1) ^ b * Q ^ (b.choose 2) * qbin Q (b + j) b * (c * Q ^ (m - (b + j))) ^ b) =
    (Q ^ (b.choose 2) * qbin Q M b * c ^ b * Q ^ (b.choose 2 + (m - b) * b)) *
      ((-1) ^ j * Q ^ (j.choose 2) * qbin Q (M - b) j * apoch c Q M (M - b - j)) := by
  have e1 := deg_qbin_mul_qbin Q (M := M) (k := b) (j := b + j) (by omega) h1
  rw [show b + j - b = j by omega] at e1
  have e2 : Q ^ ((b + j).choose 2) * Q ^ ((m - (b + j)) * b) =
      Q ^ (b.choose 2) * Q ^ (j.choose 2) * Q ^ ((m - b) * b) := by
    rw [← pow_add, ← pow_add, ← pow_add, fp243_exp (by omega)]
  have hs : ((-1 : R) ^ b) * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [show M - (b + j) = M - b - j by omega, mul_pow, ← pow_mul]
  set A := apoch c Q M (M - b - j)
  linear_combination (-1) ^ j * Q ^ (b.choose 2) * c ^ b * A * (-1) ^ b * (-1) ^ b *
      (Q ^ ((b + j).choose 2) * Q ^ ((m - (b + j)) * b)) * e1.symm +
    (-1) ^ j * Q ^ (b.choose 2) * c ^ b * A * (-1) ^ b * (-1) ^ b *
      (qbin Q M b * qbin Q (M - b) j) * e2 +
    (-1) ^ j * Q ^ (b.choose 2) * c ^ b * A * Q ^ (b.choose 2) * Q ^ (j.choose 2) *
      Q ^ ((m - b) * b) * (qbin Q M b * qbin Q (M - b) j) * hs

/-- `T = Σ_b (Q^{C(b,2)} [M; b] c^b Q^{C(b,2)+(m−b)b}) ((−1)^{M−b} Q^{C(M−b,2)} (cQ^M)^{M−b})`. -/
lemma fp243_T (Q c : R) {M m : ℕ} (hm : M ≤ m) :
    ∑ j ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch c Q M (M - j) *
      apoch c Q (m - j) j =
    ∑ b ∈ range (M + 1), (Q ^ (b.choose 2) * qbin Q M b * c ^ b * Q ^ (b.choose 2 + (m - b) * b)) *
      ((-1) ^ (M - b) * Q ^ ((M - b).choose 2) * (c * Q ^ M) ^ (M - b)) := by
  have step1 : ∀ j ∈ range (M + 1),
      (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch c Q M (M - j) * apoch c Q (m - j) j =
      ∑ b ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch c Q M (M - j) *
        ((-1) ^ b * Q ^ (b.choose 2) * qbin Q j b * (c * Q ^ (m - j)) ^ b) := by
    intro j hj
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [hp_rothe_apoch Q c (m - j) j, mul_sum]
    apply sum_subset (range_mono (by omega : j + 1 ≤ M + 1))
    intro b _ hb
    rw [qbin_eq_zero_of_lt Q (n := j) (k := b) (by simpa using hb)]
    ring
  rw [sum_congr rfl step1, sum_comm]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb' := Nat.lt_succ_iff.1 (mem_range.1 hb)
  rw [show M + 1 = b + (M - b + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
  · rw [← fp243_inv Q c M (M - b), mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [fp243_term Q c (by omega) hm, show M - b - j = M - b - j from rfl]
  · intro j hj
    rw [qbin_eq_zero_of_lt Q (mem_range.1 hj)]
    ring

lemma fp243_sign (b : ℕ) : ((-1 : R) ^ b) * (-1) ^ b = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- The summand of `fp243_T` for `m = 2M + s + 1`, as a Rothe term in `Q^{s+1}`. -/
lemma fp243_big (Q c : R) {M b s : ℕ} (hb : b ≤ M) :
    (Q ^ (b.choose 2) * qbin Q M b * c ^ b *
      Q ^ (b.choose 2 + (2 * M + s + 1 - b) * b)) *
      ((-1) ^ (M - b) * Q ^ ((M - b).choose 2) * (c * Q ^ M) ^ (M - b)) =
    (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) *
      ((-1) ^ b * Q ^ (b.choose 2) * qbin Q M b * (Q ^ (s + 1)) ^ b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show b + d - b = d by omega]
  have hQ : Q ^ (b.choose 2) * Q ^ (b.choose 2 + (2 * (b + d) + s + 1 - b) * b) *
      Q ^ (d.choose 2) * Q ^ ((b + d) * d) =
      Q ^ ((b + d).choose 2 + (b + d) ^ 2) * Q ^ (b.choose 2) * Q ^ ((s + 1) * b) := by
    simp only [← pow_add]
    congr 1
    rw [show 2 * (b + d) + s + 1 - b = b + 2 * d + s + 1 by omega, choose_two_add]
    ring
  have hs := fp243_sign (R := R) b
  rw [mul_pow, ← pow_mul, ← pow_mul]
  linear_combination qbin Q (b + d) b * c ^ (b + d) * (-1) ^ d * hQ -
    qbin Q (b + d) b * c ^ (b + d) * (-1) ^ d *
      (Q ^ ((b + d).choose 2 + (b + d) ^ 2) * Q ^ (b.choose 2) * Q ^ ((s + 1) * b)) * hs

/-- The summand of `fp243_T` for `m = M + u` (`u ≤ M`), as a homogeneous Rothe term. -/
lemma fp243_small (Q c : R) {M b u : ℕ} (hb : b ≤ M) (hu : u ≤ M) :
    (Q ^ (b.choose 2) * qbin Q M b * c ^ b * Q ^ (b.choose 2 + (M + u - b) * b)) *
      ((-1) ^ (M - b) * Q ^ ((M - b).choose 2) * (c * Q ^ M) ^ (M - b)) =
    (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M * u) *
      ((-1) ^ b * Q ^ (b.choose 2) * qbin Q M b * 1 ^ b * (Q ^ (M - u)) ^ (M - b)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨r, hr⟩ : ∃ r, r + u = b + d := ⟨b + d - u, by omega⟩
  rw [show b + d - b = d by omega, show b + d - u = r by omega]
  have hQ : Q ^ (b.choose 2) * Q ^ (b.choose 2 + (b + d + u - b) * b) *
      Q ^ (d.choose 2) * Q ^ ((b + d) * d) =
      Q ^ ((b + d).choose 2 + (b + d) * u) * Q ^ (b.choose 2) * Q ^ (r * d) := by
    simp only [← pow_add]
    congr 1
    rw [show b + d + u - b = d + u by omega, choose_two_add]
    have : d * r + d * u = d * b + d * d := by rw [← mul_add, hr]; ring
    nlinarith [this]
  have hs := fp243_sign (R := R) b
  rw [mul_pow, ← pow_mul, ← pow_mul, one_pow, mul_one]
  linear_combination qbin Q (b + d) b * c ^ (b + d) * (-1) ^ d * hQ -
    qbin Q (b + d) b * c ^ (b + d) * (-1) ^ d *
      (Q ^ ((b + d).choose 2 + (b + d) * u) * Q ^ (b.choose 2) * Q ^ (r * d)) * hs

/-- **v243 Lemma P328 (b)**, the remainder: for `m > M`, `(c; Q)_m` times the coefficient of
`z^m` in `Q_M(z) F_c(z; Q)` is `0` for `M < m ≤ 2M` and
`(−1)^M c^M Q^{M(3M−1)/2} (Q^{m−2M}; Q)_M (c; Q)_M` for `m ≥ 2M + 1`, in every commutative ring
(`M(3M−1)/2 = C(M,2) + M²`). This is `r_m^full = (−1)^M c^M Q^{M(3M−1)/2}
(Q^{m−2M}; Q)_M/(cQ^M; Q)_{m−M}` multiplied by `(c; Q)_m = (c; Q)_M (cQ^M; Q)_{m−M}`.

[formalises: v243 Lemma P328 (b)] -/
theorem rF_eq (Q c : R) {M m : ℕ} (hm : M < m) :
    rF Q c M m = if m ≤ 2 * M then 0 else
      (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) * apoch Q Q (m - 2 * M - 1) M *
        apoch c Q 0 M := by
  have h1 : rF Q c M m = apoch c Q 0 M * ∑ j ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) *
      qbin Q M j * apoch c Q M (M - j) * apoch c Q (m - j) j := by
    rw [rF, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [eF, show 2 * M - j = M + (M - j) by omega, apoch_add, zero_add]
    ring
  rw [h1, fp243_T Q c hm.le]
  split_ifs with h2
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    rw [sum_congr rfl fun b hb ↦ fp243_small Q c (Nat.lt_succ_iff.1 (mem_range.1 hb))
      (by omega : u ≤ M), ← mul_sum]
    have h3 := deg_hrothe Q (Q ^ (M - u)) M 1
    simp only [mul_one] at h3
    rw [← h3, prod_eq_zero (i := M - u) (mem_range.2 (by omega)) (by simp)]
    ring
  · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * M + s + 1 := ⟨m - 2 * M - 1, by omega⟩
    rw [sum_congr rfl fun b hb ↦ fp243_big Q c (Nat.lt_succ_iff.1 (mem_range.1 hb)),
      ← mul_sum, ← rothe Q M (Q ^ (s + 1))]
    have h4 : ∏ i ∈ range M, (1 - Q ^ i * Q ^ (s + 1)) =
        apoch Q Q (2 * M + s + 1 - 2 * M - 1) M := by
      rw [show 2 * M + s + 1 - 2 * M - 1 = s by omega, apoch]
      refine prod_congr rfl fun i _ ↦ ?_
      ring
    rw [h4]
    ring

/-- For `j ≤ m ≤ M`, `e_j = (−1)^j [M; j]_Q Q^{C(j,2)} (c; Q)_{m−j} (cQ^{m−j}; Q)_{2M−m}`: so
`Σ_{j ≤ m} e_j/(c; Q)_{m−j} = p_m`. -/
lemma eF_split (Q c : R) {M j m : ℕ} (hj : j ≤ m) (hm : m ≤ M) :
    eF Q c M j = (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j *
      (apoch c Q 0 (m - j) * apoch c Q (m - j) (2 * M - m)) := by
  rw [eF, show 2 * M - j = (m - j) + (2 * M - m) by omega, apoch_add, zero_add]

/-- `F_c(z; Q) = Σ zⁿ/(c; Q)_n` as a formal power series, given the inverses `u n` of
`(c; Q)_n`. -/
noncomputable def Fser (u : ℕ → R) : PowerSeries R := PowerSeries.mk u

/-- `Q_M(z)` as a formal power series. -/
noncomputable def QFser (Q c : R) (M : ℕ) : PowerSeries R :=
  ∑ j ∈ range (M + 1), PowerSeries.C (eF Q c M j) * PowerSeries.X ^ j

/-- `P_M(z)` as a formal power series. -/
noncomputable def PFser (Q c : R) (M : ℕ) : PowerSeries R :=
  ∑ m ∈ range (M + 1), PowerSeries.C (pF Q c M m) * PowerSeries.X ^ m

/-- The `q`-difference equation of **v243 Lemma P328 (b)**, with `c = aQ`:
`(1 − z) F_c(z; Q) = (1 − c/Q) + (c/Q) F_c(Qz; Q)`, as formal power series over any commutative
ring in which every `(c; Q)_n` is invertible (`u n` its inverse). -/
theorem Fser_func (Q a : R) (u : ℕ → R) (hu : ∀ n, apoch (a * Q) Q 0 n * u n = 1) :
    (1 - PowerSeries.X) * Fser u =
      PowerSeries.C (1 - a) + PowerSeries.C a * PowerSeries.rescale Q (Fser u) := by
  ext n
  cases n with
  | zero =>
    have h0 := hu 0
    simp only [apoch_zero, one_mul] at h0
    have hc : PowerSeries.constantCoeff (PowerSeries.rescale Q (PowerSeries.mk u)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.coeff_mk, h0]
      simp
    simp [Fser, sub_mul, h0, hc]
  | succ n =>
    have h1 := hu n
    have h2 := hu (n + 1)
    rw [apoch_succ, zero_add] at h2
    simp only [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, Fser, PowerSeries.coeff_mk,
      PowerSeries.coeff_C, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
    linear_combination u n * h2 - (1 - a * Q * Q ^ n) * u (n + 1) * h1

/-- `u_{n−j} = (cQ^{n−j}; Q)_j u_n` for the inverses `u_n` of `(c; Q)_n`. -/
lemma fp243_u_shift (Q c : R) (u : ℕ → R) (hu : ∀ n, apoch c Q 0 n * u n = 1) {n j : ℕ}
    (hj : j ≤ n) : u (n - j) = apoch c Q (n - j) j * u n := by
  have h := hu n
  rw [show n = (n - j) + j by omega, apoch_add, zero_add] at h
  rw [show (n - j) + j = n by omega] at h
  linear_combination -u (n - j) * h + apoch c Q (n - j) j * u n * hu (n - j)

/-- **v243 Lemma P328 (b)**: `Q_M(z) F_c(z; Q) − P_M(z) = Σ_{m ≥ 2M+1} r_m^full z^m` with
`r_m^full = (−1)^M c^M Q^{M(3M−1)/2} (Q^{m−2M}; Q)_M (c; Q)_M/(c; Q)_m`, as formal power series
over any commutative ring in which every `(c; Q)_n` is invertible (`u n` its inverse).

[formalises: v243 Lemma P328 (b)] -/
theorem QF_Fser_sub_PF (Q c : R) (M : ℕ) (u : ℕ → R) (hu : ∀ n, apoch c Q 0 n * u n = 1)
    (n : ℕ) :
    PowerSeries.coeff n (QFser Q c M * Fser u - PFser Q c M) = if n ≤ 2 * M then 0 else
      (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) * apoch Q Q (n - 2 * M - 1) M *
        apoch c Q 0 M * u n := by
  have hQ : PowerSeries.coeff n (QFser Q c M * Fser u) =
      ∑ j ∈ range (M + 1), eF Q c M j * if j ≤ n then u (n - j) else 0 := by
    rw [QFser, sum_mul, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', Fser]
    simp only [PowerSeries.coeff_mk]
  have hP : PowerSeries.coeff n (PFser Q c M) = if n ≤ M then pF Q c M n else 0 := by
    rw [PFser, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp only [mem_range, Nat.lt_succ_iff]
  rw [map_sub, hQ, hP]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn, ite_eq_left (by omega), sub_eq_zero, pF]
    rw [← sum_subset (range_mono (by omega : n + 1 ≤ M + 1))]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [ite_eq_left hj', eF_split Q c hj' hn]
      linear_combination (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j *
        apoch c Q (n - j) (2 * M - n) * hu (n - j)
    · intro j _ hj
      rw [ite_eq_right (by simpa using hj), mul_zero]
  · rw [ite_eq_right hn, sub_zero]
    have hr : ∑ j ∈ range (M + 1), eF Q c M j * (if j ≤ n then u (n - j) else 0) =
        rF Q c M n * u n := by
      rw [rF, sum_mul]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [ite_eq_left (by omega), fp243_u_shift Q c u hu (by omega)]
      ring
    rw [hr, rF_eq Q c (by omega)]
    split_ifs <;> ring

lemma fp243_rescale_C (b r : R) : PowerSeries.rescale b (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

/-- The iteration of **v243 Lemma P328 (b)**, with `c = aQ`:
`W_k F_c(Q^k z; Q) = U_k(z) + V_k(z) F_c(z; Q)`, as formal power series in `z` (with `U_k`, `V_k`
evaluated at `z = X`). -/
theorem Fser_iter (Q a : R) (u : ℕ → R) (hu : ∀ n, apoch (a * Q) Q 0 n * u n = 1) :
    ∀ k : ℕ, PowerSeries.C (WF a k) * PowerSeries.rescale (Q ^ k) (Fser u) =
      UF (PowerSeries.C Q) (PowerSeries.C a) PowerSeries.X k +
        VF (PowerSeries.C Q) PowerSeries.X k * Fser u
  | 0 => by simp [WF, UF, VF, apoch]
  | k + 1 => by
    have ih := Fser_iter Q a u hu k
    have E := congrArg (PowerSeries.rescale (Q ^ k)) (Fser_func Q a u hu)
    simp only [map_mul, map_sub, map_add, map_one, PowerSeries.rescale_X, fp243_rescale_C,
      PowerSeries.rescale_rescale, map_pow] at E
    rw [show Q * Q ^ k = Q ^ (k + 1) by ring] at E
    simp only [WF, UF, VF, apoch_succ, zero_add, map_pow] at ih ⊢
    linear_combination (-(PowerSeries.C a) ^ k) * E +
      (1 - PowerSeries.C Q ^ k * PowerSeries.X) * ih

end MockTheta.V243
