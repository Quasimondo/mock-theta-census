module

public import MockTheta.IrrMockDefs
public import MockTheta.IrrPadeA
import Mathlib.Tactic

/-!
# v240: the iteration of Lemma P323 (b) and the odd cyclotomic divisor of Theorem 256

* `iterateH`: `(1 − z_i) g_i = 1 − u z_i g_{i+1}` (`z_i = Qⁱ z`) gives `W_k g_k = U_k + V_k g_0`;
* `GtH_func`: the truncated series `Σ_{n<L} (u; Q)_n wⁿ` satisfies the functional equation of
  `H_u` up to `−(u; Q)_L w^L`;
* `AH_BH_eq_zero`: in a ring where `(u; Q)_n = 0` for `n ≥ L`, every `r_m` (`m > M`) vanishes and
  `V_k = 0`, both `A_{M,k}` and `B_{M,k}` vanish;
* `cyc_pow_dvd_AH_BH`: for odd `d`, `Φ_d^N` divides `A_{M,M}` and `B_{M,M}` at `Q = X²`,
  `u = z = X` (`Ψ₃`), `N ≤ ν_d(M) = ⌊(2M + d − 1)/(2d)⌋`, given the remainder formula of
  Lemma P323 (a). No localisation is needed: the coefficients `(X; X²)_n` are polynomials.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

lemma VH_eq (Q z : R) : ∀ k, VH Q z k = (-1) ^ k * ∏ i ∈ range k, (1 - Q ^ i * z)
  | 0 => by simp [VH]
  | k + 1 => by rw [VH, VH_eq Q z k, prod_range_succ, pow_succ]; ring

/-- The iteration of v240 Lemma P323 (b1): `W_k g_k = U_k + V_k g_0`. -/
lemma iterateH (Q u z : R) (g : ℕ → R)
    (hg : ∀ i, (1 - Q ^ i * z) * g i = 1 - u * (Q ^ i * z) * g (i + 1)) :
    ∀ k, WH Q u z k * g k = UH Q u z k + VH Q z k * g 0
  | 0 => by simp [WH, UH, VH]
  | k + 1 => by
    have ih := iterateH Q u z g hg k
    simp only [WH, UH, VH]
    linear_combination (WH Q u z k) * hg k - (1 - Q ^ k * z) * ih

/-- `(1 − w) G_L(w) − 1 + u w G_L(Qw) = −(u; Q)_L w^L` for `G_L(w) = Σ_{n<L} (u; Q)_n wⁿ`. -/
lemma GtH_func (Q u w : R) : ∀ L,
    (1 - w) * GtA (apoch u Q 0) L w - 1 + u * w * GtA (apoch u Q 0) L (Q * w) =
      -(apoch u Q 0 L * w ^ L)
  | 0 => by simp [GtA, apoch_zero]
  | L + 1 => by
    have ih := GtH_func Q u w L
    simp only [GtA, sum_range_succ] at ih ⊢
    rw [apoch_succ, zero_add]
    linear_combination ih

/-- If `(u; Q)_n = 0` for `n ≥ L`, every `r_m` (`m > M`) vanishes and `V_k = 0`, then
`A_{M,k} = B_{M,k} = 0`. -/
lemma AH_BH_eq_zero {Q u z : R} {L M k : ℕ} (hL : ∀ n, L ≤ n → apoch u Q 0 n = 0)
    (hS : ∀ m, M < m → rH Q u M m = 0) (hV : VH Q z k = 0) :
    AH Q u z M k = 0 ∧ BH Q u z M k = 0 := by
  refine ⟨?_, by rw [BH, hV, mul_zero]⟩
  set c : ℕ → R := apoch u Q 0
  have hQG : ∀ w, QH Q u M w * GtA c L w = PH Q u M w := by
    intro w
    set Qp : R[X] := ∑ j ∈ range (M + 1), C (eH Q u M j) * X ^ j
    set Gp : R[X] := ∑ n ∈ range L, C (c n) * X ^ n
    set Pp : R[X] := ∑ m ∈ range (M + 1), C (pH Q u M m) * X ^ m
    have cQ : ∀ i, Qp.coeff i = if i < M + 1 then eH Q u M i else 0 := fun i ↦ by
      simp [Qp]
    have cG : ∀ n, Gp.coeff n = c n := fun n ↦ by
      simp only [Gp, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [sum_ite_eq]
      split_ifs with h
      · rfl
      · exact (hL n (by simpa using h)).symm
    have cP : ∀ m, Pp.coeff m = if m < M + 1 then pH Q u M m else 0 := fun m ↦ by
      simp [Pp]
    have hQGP : Qp * Gp = Pp := by
      ext1; refine Finsupp.ext fun m ↦ ?_
      rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, cP]
      simp only [cQ, cG, ite_mul, zero_mul]
      rw [← sum_filter]
      split_ifs with hm
      · rw [filter_true_of_mem fun i hi ↦ by have := mem_range.1 hi; omega, pH]
      · rw [show (range (m + 1)).filter (· < M + 1) = range (M + 1) by
          ext i; simp only [mem_filter, mem_range]; omega]
        exact hS m (by omega)
    have := congrArg (eval w) hQGP
    simpa [Qp, Gp, Pp, eval_finsetSum, QH, PH, GtA] using this
  set g : ℕ → R := fun i ↦ GtA c L (Q ^ i * z)
  have hg : ∀ i, (1 - Q ^ i * z) * g i = 1 - u * (Q ^ i * z) * g (i + 1) := by
    intro i
    have h := GtH_func Q u (Q ^ i * z) L
    have h0 : apoch u Q 0 L = 0 := hL L le_rfl
    rw [h0, zero_mul, neg_zero, show Q * (Q ^ i * z) = Q ^ (i + 1) * z by ring] at h
    simp only [g]
    linear_combination h
  have hit := iterateH Q u z g hg k
  rw [hV, zero_mul, add_zero] at hit
  rw [AH, ← hQG, ← hit]
  simp only [g]; ring

/-- For odd `d`, `Φ_d^N` divides `A_{M,M}` and `B_{M,M}` at `Q = X²`, `u = z = X` (Theorem 256,
`Ψ₃`), for `N ≤ ν_d(M) = ⌊(2M + d − 1)/(2d)⌋`, given the remainder formula of Lemma P323 (a). -/
theorem cyc_pow_dvd_AH_BH {d N M : ℕ} (hd : Odd d) (hN : N ≤ (2 * M + d - 1) / (2 * d))
    (hr : ∀ (Q u : ℤ[X] ⧸ Ideal.span {cyclotomic d ℤ ^ N}) (M m : ℕ), M < m →
      rH Q u M m = if m ≤ 2 * M then 0 else
        u ^ M * Q ^ (M ^ 2) * apoch Q Q (m - 2 * M - 1) M * apoch u Q 0 (m - M)) :
    cyclotomic d ℤ ^ N ∣ AH ((X : ℤ[X]) ^ 2) X X M M ∧
      cyclotomic d ℤ ^ N ∣ BH ((X : ℤ[X]) ^ 2) X X M M := by
  have hd0 := hd.pos
  set I : Ideal ℤ[X] := Ideal.span {cyclotomic d ℤ ^ N}
  set ψ : ℤ[X] →+* ℤ[X] ⧸ I := Ideal.Quotient.mk I
  have hz : ∀ p : ℤ[X], cyclotomic d ℤ ^ N ∣ p → ψ p = 0 := fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hp)
  have hz' : ∀ p : ℤ[X], ψ p = 0 → cyclotomic d ℤ ^ N ∣ p := fun p hp ↦
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
  -- `(X; X²)_n ≡ 0` once `ν_d(n) ≥ N`
  have hodd : ∀ n, N ≤ (2 * n + d - 1) / (2 * d) → ψ (apoch X (X ^ 2) 0 n) = 0 := by
    intro n hn
    refine hz _ ((pow_dvd_pow _ hn).trans ?_)
    have := cyc_pow_dvd_oddProd hd n
    simpa [apoch] using this
  have hL : ∀ n, d * N ≤ n → apoch (ψ X) (ψ (X ^ 2)) 0 n = 0 := by
    intro n hn
    rw [← map_apoch]
    refine hodd n ?_
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : N * (2 * d) = 2 * (d * N) := by ring
    omega
  have hS : ∀ m, M < m → rH (ψ (X ^ 2)) (ψ X) M m = 0 := by
    intro m hm
    rw [hr _ _ _ _ hm]
    split_ifs with h
    · rfl
    · have h0 : apoch (ψ X) (ψ (X ^ 2)) 0 (m - M) = 0 := by
        rw [← map_apoch]; exact hodd (m - M) (hN.trans (Nat.div_le_div_right (by omega)))
      rw [h0, mul_zero]
  have hV : VH (ψ (X ^ 2)) (ψ X) M = 0 := by
    rw [← map_VH, VH_eq]
    refine hz _ (dvd_mul_of_dvd_right ((pow_dvd_pow _ hN).trans ?_) _)
    have := cyc_pow_dvd_oddProd hd M
    convert this using 2 with i
    ring
  obtain ⟨hA, hB⟩ := AH_BH_eq_zero hL hS hV
  exact ⟨hz' _ (by rw [map_AH]; exact hA), hz' _ (by rw [map_BH]; exact hB)⟩

end MockTheta.V239
