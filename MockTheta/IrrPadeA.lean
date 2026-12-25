module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v239 Lemma P320 (b) at general `a`, the iteration at `a = −qˢ`, and Lemma P321 (a) there

**Lemma P320 (b)** in the form `(aQ^M; Q)_{m−M} r_m = (a/Q; Q)_M · Sc_M(m)` for `m ≥ M`, with
`Sc_M(m)` the coefficient at `a = 0` (`Sc_eq` in `IrrQBin`): with `a = Qb`,
`rA Q (Qb) M m = (b; Q)_M Sc Q M m` in every commutative ring. In place of the
`q`-Pfaff–Saalschütz sum of v239 the proof is: `h(b) = rA Q (Qb) M m` satisfies
`(1 − bQ^M) h(b) = (1 − b) h(Qb)` (a telescoping sum over `j` with an explicit certificate);
in `ℤ[X][Y]` this first-order `q`-difference equation and the value at `b = 0` (the case `a = 0`)
determine `h` coefficientwise.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

/-! ### Pochhammer bookkeeping -/

lemma apoch_zero (a Q : R) (k : ℕ) : apoch a Q k 0 = 1 := by simp [apoch]

lemma apoch_succ (a Q : R) (k n : ℕ) :
    apoch a Q k (n + 1) = apoch a Q k n * (1 - a * Q ^ (k + n)) := by
  simp [apoch, prod_range_succ]

lemma apoch_add (a Q : R) (k n l : ℕ) :
    apoch a Q k (n + l) = apoch a Q k n * apoch a Q (k + n) l := by
  simp [apoch, prod_range_add, add_assoc]

lemma apoch_succ' (a Q : R) (k n : ℕ) :
    apoch a Q k (n + 1) = (1 - a * Q ^ k) * apoch a Q (k + 1) n := by
  rw [add_comm n 1, apoch_add]; simp [apoch]

lemma apoch_Q_mul (a Q : R) (k n : ℕ) : apoch (Q * a) Q k n = apoch a Q (k + 1) n := by
  unfold apoch
  refine prod_congr rfl fun i _ ↦ ?_
  rw [show k + 1 + i = (k + i) + 1 by omega, pow_succ]; ring

lemma apoch_zero_left (Q : R) (k n : ℕ) : apoch 0 Q k n = 1 := by simp [apoch]

lemma qc_X_ne_zero (n : ℕ) : qc (X : ℤ[X]) n ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  rw [← coe_evalRingHom, map_qc] at this
  simp [qc, poch] at this

/-- `[M; j+1] (1 − Q^{j+1}) = [M; j] (1 − Q^{M−j})`. -/
lemma qbin_succ_mul (Q : R) (M j : ℕ) :
    qbin Q M (j + 1) * (1 - Q ^ (j + 1)) = qbin Q M j * (1 - Q ^ (M - j)) := by
  rcases lt_or_ge M (j + 1) with h | h
  · rw [qbin_eq_zero_of_lt Q h, zero_mul]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with rfl | h'
    · simp
    · rw [qbin_eq_zero_of_lt Q h', zero_mul]
  have hZ : qbin (X : ℤ[X]) M (j + 1) * (1 - X ^ (j + 1)) =
      qbin (X : ℤ[X]) M j * (1 - X ^ (M - j)) := by
    have h1 := qbin_mul_qc (X : ℤ[X]) M (j + 1) h
    have h2 := qbin_mul_qc (X : ℤ[X]) M j (by omega)
    rw [show M - j = (M - (j + 1)) + 1 by omega, qc_succ] at h2
    rw [qc_succ] at h1
    have hne : qc (X : ℤ[X]) j * qc X (M - (j + 1)) ≠ 0 :=
      mul_ne_zero (qc_X_ne_zero _) (qc_X_ne_zero _)
    refine mul_right_cancel₀ hne ?_
    rw [show M - j = M - (j + 1) + 1 by omega]
    linear_combination h1 - h2
  have := congrArg (eval₂RingHom (Int.castRingHom R) Q) hZ
  simp only [map_mul, map_sub, map_one, map_pow, map_qbin, coe_eval₂RingHom, eval₂_X] at this
  exact this

/-- `(1 − Q^{j+1}) ê_{j+1} = −Q^j (1 − Q^{M−j}) (1 − Q^{M+1−j}) ê_j`. -/
lemma eP_succ (Q : R) {M j : ℕ} (hj : j ≤ M) :
    (1 - Q ^ (j + 1)) * eP Q M (j + 1) =
      -(Q ^ j * (1 - Q ^ (M - j)) * (1 - Q ^ (M + 1 - j))) * eP Q M j := by
  have hp : poch Q (M + 2 - (j + 1)) (j + 1) = (1 - Q ^ (M + 1 - j)) * poch Q (M + 2 - j) j := by
    rw [add_comm j 1, poch_add, show M + 2 - (1 + j) = M + 1 - j by omega,
      show M + 1 - j + 1 = M + 2 - j by omega]
    simp [poch]
  unfold eP
  rw [hp, choose_two_succ, pow_add Q (j.choose 2) j, pow_succ (-1 : R) j]
  linear_combination -((-1) ^ j * Q ^ j.choose 2 * Q ^ j * (1 - Q ^ (M + 1 - j)) *
    poch Q (M + 2 - j) j) * qbin_succ_mul Q M j

/-! ### The telescoping certificate -/

/-- The summand of `rA Q (Q^c b) M m`. -/
def tA (Q b : R) (M m c j : ℕ) : R :=
  eP Q M j * qc Q (m - j) * apoch b Q (M + c) (M - j) * apoch b Q (m - j + c) j

/-- The certificate `g_j`. -/
def gA (Q b : R) (M m j : ℕ) : R :=
  -b * (1 - Q ^ j) * eP Q M j * qc Q (m + 1 - j) * apoch b Q (M + 2) (M - j) *
    apoch b Q (m + 2 - j) (j - 1)

lemma tA_tel (Q b : R) {M m j : ℕ} (hj : j ≤ M) (hm : M ≤ m) :
    (1 - b * Q ^ M) * tA Q b M m 1 j - (1 - b) * tA Q b M m 2 j =
      gA Q b M m (j + 1) - gA Q b M m j := by
  have hg1 : gA Q b M m (j + 1) = b * Q ^ j * (1 - Q ^ (M - j)) * (1 - Q ^ (M + 1 - j)) *
      eP Q M j * qc Q (m - j) * apoch b Q (M + 2) (M - j - 1) * apoch b Q (m + 1 - j) j := by
    unfold gA
    rw [show m + 1 - (j + 1) = m - j by omega, show M - (j + 1) = M - j - 1 by omega,
      show m + 2 - (j + 1) = m + 1 - j by omega, Nat.add_sub_cancel]
    linear_combination (-b * qc Q (m - j) * apoch b Q (M + 2) (M - j - 1) *
      apoch b Q (m + 1 - j) j) * eP_succ Q hj
  rw [hg1]
  unfold tA gA
  obtain ⟨l, rfl⟩ : ∃ l, m = M + l := ⟨m - M, by omega⟩
  rcases eq_or_lt_of_le hj with rfl | hjM
  · -- `j = M`
    simp only [Nat.sub_self, apoch_zero, pow_zero, sub_self, mul_zero, zero_mul, mul_one,
      zero_sub]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [apoch_zero]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [show i + 1 + l - (i + 1) = l by omega, show i + 1 + l + 1 - (i + 1) = l + 1 by omega,
      show i + 1 + l + 2 - (i + 1) = l + 2 by omega, Nat.add_sub_cancel, apoch_succ',
      apoch_succ, qc_succ, show l + 1 + 1 = l + 2 by ring,
      show l + 2 + i = i + 1 + l + 1 by ring]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, M = j + 1 + e := ⟨M - j - 1, by omega⟩
    rw [show j + 1 + e - j - 1 = e by omega, show j + 1 + e - j = e + 1 by omega,
      show j + 1 + e + l - j = e + l + 1 by omega,
      show j + 1 + e + l + 1 - j = e + l + 2 by omega,
      show j + 1 + e + l + 2 - j = e + l + 3 by omega,
      show j + 1 + e + 1 - j = e + 2 by omega,
      apoch_succ' b Q (j + 1 + e + 1), apoch_succ b Q (j + 1 + e + 2), qc_succ Q (e + l + 1)]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [apoch_zero, pow_zero, sub_self, mul_zero, zero_mul, zero_add, mul_one,
        sub_zero]
      ring
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, show e + l + 1 + 1 = e + l + 2 by ring,
      show e + l + 1 + 2 = e + l + 3 by ring, apoch_succ' b Q (e + l + 2),
      apoch_succ b Q (e + l + 3), show e + l + 2 + 1 = e + l + 3 by ring]
    ring

/-- The `q`-difference equation in `b`: `(1 − bQ^M) h(b) = (1 − b) h(Qb)` for
`h(b) = rA Q (Qb) M m`. -/
theorem rA_shift (Q b : R) {M m : ℕ} (hm : M ≤ m) :
    (1 - b * Q ^ M) * rA Q (Q * b) M m = (1 - b) * rA Q (Q * (Q * b)) M m := by
  have e1 : rA Q (Q * b) M m = ∑ j ∈ range (M + 1), tA Q b M m 1 j := by
    unfold rA tA; simp only [apoch_Q_mul]
  have e2 : rA Q (Q * (Q * b)) M m = ∑ j ∈ range (M + 1), tA Q b M m 2 j := by
    unfold rA tA; simp only [apoch_Q_mul, add_assoc]
  rw [e1, e2, ← sub_eq_zero, mul_sum, mul_sum, ← sum_sub_distrib,
    sum_congr rfl fun j hj ↦ tA_tel Q b (Nat.lt_succ_iff.1 (mem_range.1 hj)) hm,
    sum_range_sub]
  simp [gA, eP, qbin_eq_zero_of_lt Q (Nat.lt_succ_self M)]

/-- `(1 − bQ^M) (b; Q)_M = (1 − b) (Qb; Q)_M`. -/
lemma apoch_shift (Q b : R) (M : ℕ) :
    (1 - b * Q ^ M) * apoch b Q 0 M = (1 - b) * apoch (Q * b) Q 0 M := by
  have h1 := apoch_succ b Q 0 M
  have h2 := apoch_succ' b Q 0 M
  rw [zero_add] at h1 h2
  rw [apoch_Q_mul, zero_add]
  linear_combination h2 - h1

lemma one_sub_X_pow_ne_zero {n : ℕ} (hn : 0 < n) : (1 - X ^ n : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  simp [zero_pow hn.ne'] at this

/-- **Lemma P320 (b)** in `ℤ[X][Y]` (`Q = X`, `b = Y`). -/
theorem rA_eq_Z {M m : ℕ} (hm : M ≤ m) :
    rA (C (X : ℤ[X])) (C (X : ℤ[X]) * X) M m =
      apoch (X : (ℤ[X])[X]) (C (X : ℤ[X])) 0 M * C (Sc (X : ℤ[X]) M m) := by
  set F : (ℤ[X])[X] :=
    rA (C (X : ℤ[X])) (C (X : ℤ[X]) * X) M m -
      apoch (X : (ℤ[X])[X]) (C (X : ℤ[X])) 0 M * C (Sc (X : ℤ[X]) M m) with hF
  set φ : (ℤ[X])[X] →+* (ℤ[X])[X] := compRingHom (C X * X)
  have hφC : ∀ p : ℤ[X], φ (C p) = C p := fun p ↦ by simp [φ]
  have hφX : φ X = C X * X := by simp [φ]
  have hφF : φ F = F.comp (C X * X) := rfl
  have hfe : (1 - X * C (X ^ M)) * F = (1 - X) * φ F := by
    have h1 := rA_shift (C X : (ℤ[X])[X]) X hm
    have h2 := apoch_shift (C X : (ℤ[X])[X]) X M
    rw [← C_pow] at h1 h2
    simp only [hF, map_sub, map_mul, map_rA, map_apoch, hφC, hφX]
    linear_combination h1 - C (Sc X M m) * h2
  have h0 : F.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hF, ← coe_evalRingHom, map_sub, map_mul, map_rA, map_apoch]
    simp only [coe_evalRingHom, eval_C, eval_X, eval_mul, mul_zero, apoch_zero_left, one_mul, rA,
      mul_one, Sc, sub_self]
  have hc : ∀ i, F.coeff i = 0 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have h := congrArg (fun p ↦ p.coeff (i + 1)) hfe
      simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_X_mul, coeff_C_mul, hφF,
        comp_C_mul_X_coeff, ih, mul_zero, sub_zero, zero_mul] at h
      have h' : F.coeff (i + 1) * (1 - X ^ (i + 1)) = 0 := by linear_combination h
      exact (mul_eq_zero.1 h').resolve_right (one_sub_X_pow_ne_zero (Nat.succ_pos i))
  have hF0 : F = 0 := by ext1; exact Finsupp.ext fun i ↦ by rw [hc i, coeff_zero]
  rw [hF, sub_eq_zero] at hF0
  exact hF0

/-- **Lemma P320 (b)** of v239 at general `a = Qb`: for `m ≥ M`,
`(aQ^M; Q)_{m−M} · Σ_{j ≤ M} e_j c_{m−j} = (b; Q)_M · Sc_M(m)`, with `Sc_M(m)` the `a = 0`
coefficient of `Sc_eq` (`0` for `M < m ≤ 2M`, `Q^{M(M+1)} (Q; Q)_{m−M} (Q^{m−2M}; Q)_M` for
`m ≥ 2M + 1`), in every commutative ring. Together with `Sc_eq` this is v239's
`r_m^{full} = Q^{M(M+1)−1}(Q − a) (Q; Q)_{m−M} (Q; Q)_{m−M−1}/(Q; Q)_{m−2M−1} ·
(a; Q)_{M−1}/(aQ^M; Q)_{m−M}` (`Q^{−1}(Q − a)(a; Q)_{M−1} = (b; Q)_M`).

[formalises: v239 Lemma P320 (b)]

Scope: stated for the polynomial `(aQ^M; Q)_{m−M} r_m` (the division by `(aQ^M; Q)_{m−M}` is
done where `a = −qˢ`); proof by a `q`-difference equation in `b` instead of the
`q`-Pfaff–Saalschütz sum. -/
theorem rA_eq (Q b : R) {M m : ℕ} (hm : M ≤ m) :
    rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m := by
  have h := congrArg (eval₂RingHom (eval₂RingHom (Int.castRingHom R) Q) b) (rA_eq_Z hm)
  simp only [map_rA, map_mul, map_apoch, coe_eval₂RingHom, eval₂_C, eval₂_X] at h
  rw [h, ← coe_eval₂RingHom, map_Sc, coe_eval₂RingHom, eval₂_X]

/-! ### The iteration at `a = Qb` and the abstract form of Lemma P321 (a) -/

lemma VA_eq (Q q b : R) : ∀ k, VA Q q b k = ∏ i ∈ range k, (1 - q * Q ^ i)
  | 0 => by simp [VA]
  | k + 1 => by rw [VA, VA_eq Q q b k, prod_range_succ, mul_comm]

/-- The iteration of v239 §2 at `a = Qb`: if `(1 − z_i) g_i = (1 − b) + (b − z_{i+1}) g_{i+1}`
then `W_k g_k = U_k + V_k g_0`. -/
lemma iterateA (Q q b : R) (g : ℕ → R)
    (hg : ∀ i, (1 - q * Q ^ i) * g i = (1 - b) + (b - q * Q ^ (i + 1)) * g (i + 1)) :
    ∀ k, WA Q q b k * g k = UA Q q b k + VA Q q b k * g 0
  | 0 => by simp [WA, UA, VA]
  | k + 1 => by
    have ih := iterateA Q q b g hg k
    simp only [WA, UA, VA]
    linear_combination (-WA Q q b k) * hg k + (1 - q * Q ^ k) * ih

/-- The truncated series `Σ_{n<L} c_n zⁿ`. -/
def GtA (c : ℕ → R) (L : ℕ) (z : R) : R := ∑ n ∈ range L, c n * z ^ n

lemma GtA_func (Q b : R) (c : ℕ → R) (hc0 : c 0 = 1)
    (hrec : ∀ n, c (n + 1) * (1 - b * Q ^ (n + 1)) = c n * (1 - Q ^ (n + 1))) (z : R) :
    ∀ L, (1 - z) * GtA c L z - (b - Q * z) * GtA c L (Q * z) - (1 - b) =
      -((1 - b * Q ^ L) * c L * z ^ L)
  | 0 => by simp [GtA, hc0]
  | L + 1 => by
    have ih := GtA_func Q b c hc0 hrec z L
    simp only [GtA, sum_range_succ] at ih ⊢
    linear_combination ih + z ^ (L + 1) * hrec L

lemma isUnit_apoch {a Q : R} (hu : ∀ i, IsUnit (1 - a * Q ^ i)) (k : ℕ) :
    ∀ n, IsUnit (apoch a Q k n)
  | 0 => by simp [apoch_zero]
  | n + 1 => by rw [apoch_succ]; exact (isUnit_apoch hu k n).mul (hu _)

/-- The abstract form of Lemma P321 (a) at `a = Qb`: in a ring where `c_n (a; Q)_n = (Q; Q)_n`
with every `1 − aQ^i` a unit, `(Q; Q)_n = 0` for `n ≥ L`, `r_m = 0` for `m > M` and `V_k = 0`,
both `A_{M,k}` and `B_{M,k}` vanish. -/
lemma AA_BA_eq_zero {Q q b : R} {L M k : ℕ} (c : ℕ → R)
    (hc : ∀ n, c n * apoch (Q * b) Q 0 n = qc Q n) (hu : ∀ i, IsUnit (1 - Q * b * Q ^ i))
    (hL : ∀ n, L ≤ n → qc Q n = 0) (hS : ∀ m, M < m → rA Q (Q * b) M m = 0)
    (hV : VA Q q b k = 0) : AA Q q b M k = 0 ∧ BA Q q b M k = 0 := by
  refine ⟨?_, by rw [BA, hV, mul_zero]⟩
  have hU := isUnit_apoch hu
  have hc0 : c 0 = 1 := by simpa [apoch_zero, qc, poch] using hc 0
  have hrec : ∀ n, c (n + 1) * (1 - b * Q ^ (n + 1)) = c n * (1 - Q ^ (n + 1)) := by
    intro n
    have h1 := hc (n + 1)
    rw [apoch_succ, qc_succ, ← hc n, zero_add] at h1
    refine (hU 0 n).mul_left_cancel ?_
    linear_combination h1
  have hcL : ∀ n, L ≤ n → c n = 0 := fun n hn ↦
    (hU 0 n).mul_left_eq_zero.1 (by rw [hc n, hL n hn])
  -- `Q_M(z) G_L(z) = P_M(z)`
  have hlow : ∀ m, m ≤ M → ∀ j, j ≤ m →
      eA Q (Q * b) M j * c (m - j) =
        eP Q M j * qc Q (m - j) * apoch (Q * b) Q (m - j) (2 * M - m) := by
    intro m hm j hj
    rw [eA, show 2 * M - j = (m - j) + (2 * M - m) by omega, apoch_add, zero_add, ← hc]
    ring
  have hhigh : ∀ m, M < m → ∑ j ∈ range (M + 1), eA Q (Q * b) M j * c (m - j) = 0 := by
    intro m hm
    refine (hU M (m - M)).mul_left_cancel ?_
    rw [mul_zero, mul_sum, ← hS m hm, rA]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have e1 : apoch (Q * b) Q 0 (2 * M - j) * apoch (Q * b) Q M (m - M) =
        apoch (Q * b) Q 0 (m - j) * apoch (Q * b) Q (m - j) j * apoch (Q * b) Q M (M - j) := by
      have hB := apoch_add (Q * b) Q 0 (m - j) j
      have hC := apoch_add (Q * b) Q 0 M (m - M)
      rw [zero_add, show m - j + j = m by omega] at hB
      rw [zero_add, show M + (m - M) = m by omega] at hC
      rw [show 2 * M - j = M + (M - j) by omega, apoch_add, zero_add]
      linear_combination apoch (Q * b) Q M (M - j) * hB - apoch (Q * b) Q M (M - j) * hC
    rw [eA, ← hc (m - j)]
    linear_combination (eP Q M j * c (m - j)) * e1
  have hQG : ∀ z, QA Q (Q * b) M z * GtA c L z = PA Q (Q * b) M z := by
    intro z
    set Qp : R[X] := ∑ j ∈ range (M + 1), C (eA Q (Q * b) M j) * X ^ j
    set Gp : R[X] := ∑ n ∈ range L, C (c n) * X ^ n
    set Pp : R[X] := ∑ m ∈ range (M + 1), C (pA Q (Q * b) M m) * X ^ m
    have cQ : ∀ i, Qp.coeff i = if i < M + 1 then eA Q (Q * b) M i else 0 := fun i ↦ by
      simp [Qp]
    have cG : ∀ n, Gp.coeff n = c n := fun n ↦ by
      simp only [Gp, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (hcL n (by simpa using h)).symm
    have cP : ∀ m, Pp.coeff m = if m < M + 1 then pA Q (Q * b) M m else 0 := fun m ↦ by
      simp [Pp]
    have hQGP : Qp * Gp = Pp := by
      ext1; refine Finsupp.ext fun m ↦ ?_
      rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, cP]
      simp only [cQ, cG, ite_mul, zero_mul]
      rw [← sum_filter]
      split_ifs with hm
      · rw [filter_true_of_mem fun i hi ↦ by have := mem_range.1 hi; omega, pA]
        exact sum_congr rfl fun j hj ↦ hlow m (by omega) j (by have := mem_range.1 hj; omega)
      · rw [show (range (m + 1)).filter (· < M + 1) = range (M + 1) by
          ext i; simp only [mem_filter, mem_range]; omega]
        exact hhigh m (by omega)
    have := congrArg (eval z) hQGP
    simpa [Qp, Gp, Pp, eval_finsetSum, QA, PA, GtA] using this
  set g : ℕ → R := fun i ↦ GtA c L (q * Q ^ i)
  have hg : ∀ i, (1 - q * Q ^ i) * g i = (1 - b) + (b - q * Q ^ (i + 1)) * g (i + 1) := by
    intro i
    have h := GtA_func Q b c hc0 hrec (q * Q ^ i) L
    rw [hcL L le_rfl, mul_zero, zero_mul, neg_zero,
      show Q * (q * Q ^ i) = q * Q ^ (i + 1) by ring] at h
    simp only [g]
    linear_combination h
  have hit := iterateA Q q b g hg k
  rw [hV, zero_mul, add_zero] at hit
  rw [AA, ← hQG, ← hit]
  simp only [g]; ring

/-! ### Lemma P321 (a) at `a = −qˢ`, odd `d` -/

/-- For odd `d`, `Φ_d ∤ 1 + Xⁿ` over `ℚ` (no primitive `d`-th root of unity is a root of
`1 + Xⁿ`). -/
lemma cyc_not_dvd_one_add {d : ℕ} (hd : Odd d) (n : ℕ) :
    ¬ cyclotomic d ℚ ∣ 1 + X ^ n := by
  intro h
  have hd0 : d ≠ 0 := hd.pos.ne'
  have hζ := Complex.isPrimitiveRoot_exp d hd0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hroot : (cyclotomic d ℂ).IsRoot ζ := hζ.isRoot_cyclotomic hd.pos
  have h' := Polynomial.map_dvd (algebraMap ℚ ℂ) h
  rw [map_cyclotomic] at h'
  obtain ⟨r, hr⟩ := h'
  have h1 : (1 + ζ ^ n : ℂ) = 0 := by
    have := congrArg (eval ζ) hr
    rw [eval_mul, hroot.eq_zero, zero_mul] at this
    simpa using this
  have h2 : ζ ^ (n * 2) = 1 := by
    rw [pow_mul, show ζ ^ n = -1 by linear_combination h1]; norm_num
  have hdn : d ∣ n := (Nat.Coprime.dvd_of_dvd_mul_right hd.coprime_two_right
    ((hζ.pow_eq_one_iff_dvd _).1 h2))
  rw [(hζ.pow_eq_one_iff_dvd n).2 hdn] at h1
  norm_num at h1

/-- **Lemma P321 (a)** of v239 at `δ = 2`, `a = −qˢ` (`s ≥ 2`): for odd `d`, `Φ_d^N` divides
`A_{M,k}` and `B_{M,k}` in `ℤ[X]` (`Q = X²`, `b = −X^{s−2}`, `z_i = X^{2i+1}`) for
`N ≤ ν_d(k) = ⌊(2k + d − 1)/(2d)⌋` and `N ≤ ⌊(M+1)/d⌋ + ⌊M/d⌋`.

[formalises: v239 Lemma P321 (a)]

Scope: `δ = 2`, `a = −qˢ` (the Maass companions `W₂`, `L`). The proof runs in
`ℚ[X] ⧸ (Φ_d^N)`, where every `1 + X^m` is a unit (`d` odd); there `(X²; X²)_n = 0` for
`n ≥ dN`, every `r_m` (`m > M`) vanishes by Lemma P320 (b) (`rA_eq`, `Sc_eq`), and so does
`V_k`. -/
theorem cyc_pow_dvd_AA_BA {d N M k s : ℕ} (hd : Odd d) (hs : 2 ≤ s)
    (hk : N ≤ (2 * k + d - 1) / (2 * d)) (hM : N ≤ (M + 1) / d + M / d) :
    cyclotomic d ℤ ^ N ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k ∧
      cyclotomic d ℤ ^ N ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M k := by
  have hd0 := hd.pos
  set g : ℚ[X] := (cyclotomic d ℤ ^ N).map (Int.castRingHom ℚ) with hgdef
  have hg : g = cyclotomic d ℚ ^ N := by rw [hgdef, Polynomial.map_pow, map_cyclotomic]
  set I : Ideal ℚ[X] := Ideal.span {g}
  set ψ : ℤ[X] →+* ℚ[X] ⧸ I := (Ideal.Quotient.mk I).comp (mapRingHom (Int.castRingHom ℚ))
  have hmonic : (cyclotomic d ℤ ^ N).Monic := (cyclotomic.monic d ℤ).pow N
  have hz : ∀ p : ℤ[X], cyclotomic d ℤ ^ N ∣ p → ψ p = 0 := fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (Polynomial.map_dvd _ hp))
  have hz' : ∀ p : ℤ[X], ψ p = 0 → cyclotomic d ℤ ^ N ∣ p := fun p hp ↦
    (map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) hmonic).1
      (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp))
  -- units
  have hunit : ∀ n : ℕ, IsUnit (ψ (1 + X ^ n)) := by
    intro n
    have hcop : IsCoprime g (1 + X ^ n) := by
      rw [hg]
      exact ((cyclotomic.irreducible_rat hd0).coprime_iff_not_dvd.2
        (cyc_not_dvd_one_add hd n)).pow_left
    obtain ⟨u, v, huv⟩ := hcop
    have h1 := congrArg (Ideal.Quotient.mk I) huv
    rw [map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self g), mul_zero, zero_add, map_one] at h1
    have : ψ (1 + X ^ n) = Ideal.Quotient.mk I (1 + X ^ n) := by simp [ψ]
    rw [this]
    exact IsUnit.of_mul_eq_one_right _ h1
  have hQb : ∀ i : ℕ, 1 - ψ (X ^ 2) * ψ (-(X ^ (s - 2))) * ψ (X ^ 2) ^ i =
      ψ (1 + X ^ (s + 2 * i)) := by
    intro i
    rw [← map_mul, ← map_pow, ← map_mul, ← map_one ψ, ← map_sub]
    congr 1
    rw [show s + 2 * i = 2 + (s - 2) + 2 * i by omega, pow_add, pow_add, pow_mul]; ring
  have hu : ∀ i, IsUnit (1 - ψ (X ^ 2) * ψ (-(X ^ (s - 2))) * ψ (X ^ 2) ^ i) := fun i ↦ by
    rw [hQb]; exact hunit _
  have hU := isUnit_apoch hu 0
  set c : ℕ → ℚ[X] ⧸ I := fun n ↦ ↑(hU n).unit⁻¹ * qc (ψ (X ^ 2)) n
  have hc : ∀ n, c n * apoch (ψ (X ^ 2) * ψ (-(X ^ (s - 2)))) (ψ (X ^ 2)) 0 n =
      qc (ψ (X ^ 2)) n := fun n ↦ by
    simp only [c, mul_comm _ (qc _ _), mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hqc : ∀ n, N ≤ n / d → ψ (qc (X ^ 2) n) = 0 := fun n hn ↦
    hz _ ((pow_dvd_pow _ hn).trans (cyc_pow_dvd_poch2 hd 1 n))
  have hL : ∀ n, d * N ≤ n → qc (ψ (X ^ 2)) n = 0 := fun n hn ↦ by
    rw [← map_qc]; exact hqc n ((Nat.le_div_iff_mul_le hd0).2 (by linarith))
  have hS : ∀ m, M < m → rA (ψ (X ^ 2)) (ψ (X ^ 2) * ψ (-(X ^ (s - 2)))) M m = 0 := by
    intro m hm
    rw [rA_eq _ _ hm.le]
    obtain ⟨n, rfl⟩ : ∃ n, m = M + 1 + n := ⟨m - (M + 1), by omega⟩
    rw [← map_Sc, Sc_eq]
    split_ifs with hn
    · simp
    · refine mul_eq_zero_of_right _ (hz _ ?_)
      refine (pow_dvd_pow _ hM).trans ?_
      rw [pow_add]
      refine mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.div_le_div_right
        (by omega))).trans (cyc_pow_dvd_poch2 hd 1 (n + 1))) _) (cyc_pow_dvd_poch2 hd _ M)
  have hV : VA (ψ (X ^ 2)) (ψ X) (ψ (-(X ^ (s - 2)))) k = 0 := by
    rw [← map_VA]; apply hz
    rw [VA_eq]
    exact (pow_dvd_pow _ hk).trans (cyc_pow_dvd_oddProd hd k)
  obtain ⟨hA, hB⟩ := AA_BA_eq_zero c hc hu hL hS hV
  exact ⟨hz' _ (by rw [map_AA]; exact hA), hz' _ (by rw [map_BA]; exact hB)⟩

/-- At `k = M`: `g_M^{(1)} = ∏_{d ≤ M odd} Φ_d^{n_d}` (`gM2 M M`) divides `A_{M,M}` and
`B_{M,M}` at `a = −qˢ`. -/
theorem gM2_dvd_AA_BA {s : ℕ} (hs : 2 ≤ s) (M : ℕ) :
    gM2 M M ∣ AA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M ∧
      gM2 M M ∣ BA ((X : ℤ[X]) ^ 2) X (-(X ^ (s - 2))) M M := by
  have hcop : (↑((Icc 1 M).filter Odd) : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun d ↦ (cyclotomic d ℤ ^ nd2 M M d).map (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat hde).pow
  have hmap : ∀ p : ℤ[X], (∀ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M M d ∣ p) →
      gM2 M M ∣ p := by
    intro p hp
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (gM2_monic M M), gM2,
      Polynomial.map_prod]
    exact prod_dvd_of_coprime hcop fun d hd ↦ Polynomial.map_dvd _ (hp d hd)
  have hdiv : ∀ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M M d ∣
      AA (X ^ 2) X (-(X ^ (s - 2))) M M ∧
      cyclotomic d ℤ ^ nd2 M M d ∣ BA (X ^ 2) X (-(X ^ (s - 2))) M M := fun d hd ↦ by
    have hodd := (mem_filter.1 hd).2
    have h2 : M / d ≤ (M + 1) / d := Nat.div_le_div_right (by omega)
    exact cyc_pow_dvd_AA_BA hodd hs (min_le_left _ _) ((min_le_right _ _).trans (by omega))
  exact ⟨hmap _ fun d hd ↦ (hdiv d hd).1, hmap _ fun d hd ↦ (hdiv d hd).2⟩

end MockTheta.V239
