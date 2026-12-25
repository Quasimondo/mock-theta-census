module

public import MockTheta.IrrMockDefs
public import MockTheta.IrrPadeA
public import MockTheta.IrrMaassDegree
import Mathlib.Tactic

/-!
# v240 Lemma P323 (a): the `[M/M]` Padé approximants of `H_u(z; Q) = Σ (u; Q)_n zⁿ`

For `m = M + 1 + L`, `(u; Q)_{m−j} = (u; Q)_{M+1−j} (uQ^{M+1−j}; Q)_L` and
`(u; Q)_{M+1−j} (uQ^{M+1−j}; Q)_j = (u; Q)_{M+1}`, so
`r_m = (u; Q)_{M+1} Σ_j (−1)^j Q^{C(j,2)} [M; j] (uQ^{M+1−j}; Q)_L`. Expanding the last factor by
Rothe's identity and summing over `j` by the homogeneous Rothe identity leaves
`Σ_r (−1)^r Q^{C(r,2)} [L; r] u^r Q^r ∏_{i<M} (Q^r − Q^i)`, whose terms with `r < M` vanish; the
terms `r = M + t` sum (Rothe again) to `u^M Q^{M²} (Q^{L−M+1}; Q)_M (uQ^{M+1}; Q)_{L−M}`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

lemma hp_term (Q u : R) {M j : ℕ} (L : ℕ) (hj : j ≤ M) :
    eH Q u M j * apoch u Q 0 (M + 1 + L - j) = apoch u Q 0 (M + 1) *
      ((-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * apoch u Q (M + 1 - j) L) := by
  rw [show M + 1 + L - j = (M + 1 - j) + L by omega, apoch_add]
  have h2 := apoch_add u Q 0 (M + 1 - j) j
  rw [show M + 1 - j + j = M + 1 by omega] at h2
  rw [h2, eH, zero_add]
  ring

lemma hp_rothe_apoch (Q u : R) (k L : ℕ) : apoch u Q k L =
    ∑ r ∈ range (L + 1), (-1) ^ r * Q ^ (r.choose 2) * qbin Q L r * (u * Q ^ k) ^ r := by
  rw [← rothe Q L (u * Q ^ k), apoch]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_add]; ring

lemma hp_inner (Q : R) (r M : ℕ) :
    ∑ j ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j * Q ^ (r * (M + 1 - j)) =
      Q ^ r * ∏ i ∈ range M, (Q ^ r - Q ^ i) := by
  have h := deg_hrothe Q (Q ^ r) M 1
  simp only [mul_one, one_pow] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [show r * (M + 1 - j) = r + r * (M - j) by
    rw [show M + 1 - j = (M - j) + 1 by omega, Nat.mul_succ, add_comm], pow_add, pow_mul]
  ring

lemma hp_prod_shift (Q : R) (M t : ℕ) :
    ∏ i ∈ range M, (Q ^ (M + t) - Q ^ i) = (-1) ^ M * Q ^ (M.choose 2) * poch Q (t + 1) M := by
  rw [← prod_range_reflect]
  have h : ∀ i ∈ range M, Q ^ (M + t) - Q ^ (M - 1 - i) =
      Q ^ (M - 1 - i) * (-1) * (1 - Q ^ (t + 1 + i)) := by
    intro i hi
    have := mem_range.1 hi
    rw [show M + t = (M - 1 - i) + (t + 1 + i) by omega, pow_add]; ring
  rw [prod_congr rfl h, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
    prod_range_reflect (fun i ↦ Q ^ i) M, prod_pow_range, poch]
  ring

lemma hp_qbin_shift_Z {L M t : ℕ} (h : M + t ≤ L) :
    qbin (X : ℤ[X]) L (M + t) * poch X (t + 1) M =
      qbin X (L - M) t * poch X (L - M + 1) M := by
  have hne : qc (X : ℤ[X]) t * qc X (L - M - t) ≠ 0 :=
    mul_ne_zero (qc_X_ne_zero t) (qc_X_ne_zero _)
  refine mul_right_cancel₀ hne ?_
  have h1 : qc (X : ℤ[X]) t * poch X (t + 1) M = qc X (M + t) := by
    rw [qc, qc, add_comm M t, poch_add, add_comm 1 t]
  have h2 := qbin_mul_qc (X : ℤ[X]) L (M + t) h
  have h3 := qbin_mul_qc (X : ℤ[X]) (L - M) t (by omega)
  have h4 : qc (X : ℤ[X]) (L - M) * poch X (L - M + 1) M = qc X L := by
    have := poch_add (X : ℤ[X]) 1 (L - M) M
    rw [show L - M + M = L by omega, add_comm 1 (L - M)] at this
    rw [qc, qc, this]
  rw [show L - (M + t) = L - M - t by omega] at h2
  linear_combination qbin (X : ℤ[X]) L (M + t) * qc X (L - M - t) * h1 + h2 -
    poch (X : ℤ[X]) (L - M + 1) M * h3 - h4

lemma hp_qbin_shift (x : R) {L M t : ℕ} (h : M + t ≤ L) :
    qbin x L (M + t) * poch x (t + 1) M = qbin x (L - M) t * poch x (L - M + 1) M := by
  have := congrArg (eval₂RingHom (Int.castRingHom R) x) (hp_qbin_shift_Z h)
  simpa only [map_mul, map_qbin, map_poch, coe_eval₂RingHom, eval₂_X] using this

/-- **Lemma P323 (a)** of v240: for `m > M`, the coefficient `r_m = Σ_{j ≤ M} e_j (u; Q)_{m−j}` of
`z^m` in `Q_M(z) H_u(z; Q)` is `0` for `M < m ≤ 2M` and
`u^M Q^{M²} (Q^{m−2M}; Q)_M (u; Q)_{m−M}` for `m ≥ 2M + 1`, in every commutative ring.

[formalises: v240 Lemma P323 (a)]

Scope: the Padé statement is this formula together with the definition of `p_m` (`pH`), which
makes the coefficients of `Q_M H_u − P_M` vanish for `m ≤ M`. -/
theorem rH_eq (Q u : R) {M m : ℕ} (hm : M < m) :
    rH Q u M m = if m ≤ 2 * M then 0 else
      u ^ M * Q ^ (M ^ 2) * apoch Q Q (m - 2 * M - 1) M * apoch u Q 0 (m - M) := by
  obtain ⟨L, rfl⟩ : ∃ L, m = M + 1 + L := ⟨m - M - 1, by omega⟩
  set c : ℕ → R := fun j ↦ (-1) ^ j * Q ^ (j.choose 2) * qbin Q M j
  set d : ℕ → R := fun r ↦ (-1) ^ r * Q ^ (r.choose 2) * qbin Q L r
  have hS : rH Q u M (M + 1 + L) = apoch u Q 0 (M + 1) *
      ∑ r ∈ range (L + 1), d r * u ^ r * (Q ^ r * ∏ i ∈ range M, (Q ^ r - Q ^ i)) := by
    have h1 : rH Q u M (M + 1 + L) = apoch u Q 0 (M + 1) *
        ∑ j ∈ range (M + 1), c j * apoch u Q (M + 1 - j) L := by
      rw [rH, mul_sum]
      exact sum_congr rfl fun j hj ↦ hp_term Q u L (Nat.lt_succ_iff.1 (mem_range.1 hj))
    rw [h1]
    congr 1
    simp_rw [hp_rothe_apoch Q u _ L, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← hp_inner Q r M, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm (M + 1 - j) r]
    simp only [c, d]; ring
  rw [hS]
  split_ifs with h2
  · rw [sum_eq_zero, mul_zero]
    intro r hr
    have : r < M := by have := mem_range.1 hr; omega
    rw [prod_eq_zero (mem_range.2 this) (sub_self _), mul_zero, mul_zero]
  · obtain ⟨N, rfl⟩ : ∃ N, L = M + N := ⟨L - M, by omega⟩
    rw [show M + N + 1 = M + (N + 1) by omega, sum_range_add,
      sum_eq_zero fun r hr ↦ by
        rw [prod_eq_zero (mem_range.2 (mem_range.1 hr)) (sub_self _), mul_zero, mul_zero],
      zero_add]
    have hT : ∀ t ∈ range (N + 1), d (M + t) * u ^ (M + t) *
        (Q ^ (M + t) * ∏ i ∈ range M, (Q ^ (M + t) - Q ^ i)) =
        u ^ M * Q ^ (M ^ 2) * poch Q (N + 1) M *
          ((-1) ^ t * Q ^ (t.choose 2) * qbin Q N t * (u * Q ^ (M + 1)) ^ t) := by
      intro t ht
      have ht' := Nat.lt_succ_iff.1 (mem_range.1 ht)
      have hq := hp_qbin_shift Q (L := M + N) (M := M) (t := t) (by omega)
      rw [show M + N - M = N by omega] at hq
      rw [hp_prod_shift]
      have e1 := choose_two_add M t
      have e2 := choose_two_mul_two M
      have hmm : (-1 : R) ^ M * (-1) ^ M = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp only [d]
      rw [e1, show M ^ 2 = 2 * M.choose 2 + M by rw [e2]; ring, pow_add (-1 : R) M t]
      linear_combination ((-1) ^ t * Q ^ (M.choose 2 + M * t + t.choose 2) * u ^ (M + t) *
        Q ^ (M + t) * Q ^ M.choose 2) * (qbin Q (M + N) (M + t) * poch Q (t + 1) M * hmm + hq)
    rw [sum_congr rfl hT, ← mul_sum, ← hp_rothe_apoch Q u (M + 1) N]
    have hA : apoch Q Q (M + 1 + (M + N) - 2 * M - 1) M = poch Q (N + 1) M := by
      rw [show M + 1 + (M + N) - 2 * M - 1 = N by omega, apoch, poch]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← pow_succ', show N + 1 + i = N + i + 1 by omega]
    have hB : apoch u Q 0 (M + 1 + (M + N) - M) = apoch u Q 0 (M + 1) * apoch u Q (M + 1) N := by
      rw [show M + 1 + (M + N) - M = (M + 1) + N by omega, apoch_add, zero_add]
    rw [hA, hB]
    ring

/-- `H_u(z; Q) = Σ_{n ≥ 0} (u; Q)_n zⁿ` as a formal power series. -/
noncomputable def Hser (Q u : R) : PowerSeries R := PowerSeries.mk fun n ↦ apoch u Q 0 n

/-- The `q`-difference equation of **Lemma P323 (a)** of v240:
`(1 − z) H_u(z; Q) = 1 − u z H_u(Qz; Q)`.

[formalises: v240 Lemma P323 (a, the q-difference equation)]

As formal power series over any commutative ring; `H_u(Qz; Q)` is `rescale Q H_u`. -/
theorem Hser_func (Q u : R) :
    (1 - PowerSeries.X) * Hser Q u =
      1 - PowerSeries.C u * PowerSeries.X * PowerSeries.rescale Q (Hser Q u) := by
  ext n
  cases n with
  | zero =>
    simp [Hser, apoch_zero, sub_mul]
  | succ n =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, Hser, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, add_eq_zero, one_ne_zero, and_false, ↓reduceIte, zero_sub]
    rw [apoch_succ, zero_add]
    ring

end MockTheta.V239
