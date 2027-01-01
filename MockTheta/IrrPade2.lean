module

public import MockTheta.IrrPade
import Mathlib.Tactic

/-!
# v239, §2 and Lemma P321 (a) at `δ = 2`, `a = 0`: the iteration and the odd cyclotomic divisibility

The iteration of v239 §2 for general `Q` and `z_i = q Qⁱ` (`δ = 2`: `Q = q²`, `z_i = q^{2i+1}`):
`W_{i+1} = z_{i+1} W_i`, `U_{i+1} = W_i − (1 − z_i) U_i`, `V_{i+1} = −(1 − z_i) V_i`;
`B_{M,k} = Q_M(z_k) V_k`, `A_{M,k} = W_k P_M(z_k) − Q_M(z_k) U_k`, with `Q_M`, `P_M` those of
`IrrPade` in the base `Q`.

**Lemma P321 (a)** (`δ = 2`, `a = 0`, `d` odd): `Φ_d^N` divides `B_{M,k}` and `A_{M,k}` in `ℤ[X]`
when `N ≤ ν_d(k) = ⌊(2k + d − 1)/(2d)⌋` (the number of odd multiples of `d` up to `2k − 1`) and
`N ≤ ⌊(M+1)/d⌋ + ⌊M/d⌋`. As at `δ = 1`, in `ℤ[X] ⧸ (Φ_d^N)`: `Φ_d(X) ∣ Φ_d(X²)` for odd `d`, so
`(X²; X²)_n = 0` for `n ≥ dN`, every `r_m` (`m > M`) vanishes, and so does `V_k`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `W_k` for `z_i = q Qⁱ`. -/
def W2 (Q q : R) : ℕ → R
  | 0 => 1
  | i + 1 => q * Q ^ (i + 1) * W2 Q q i

/-- `U_k` for `z_i = q Qⁱ`. -/
def U2 (Q q : R) : ℕ → R
  | 0 => 0
  | i + 1 => W2 Q q i - (1 - q * Q ^ i) * U2 Q q i

/-- `V_k` for `z_i = q Qⁱ`. -/
def V2 (Q q : R) : ℕ → R
  | 0 => 1
  | i + 1 => -(1 - q * Q ^ i) * V2 Q q i

/-- `B_{M,k} = Q_M(z_k) V_k`. -/
def B2 (Q q : R) (M k : ℕ) : R := QM Q M (q * Q ^ k) * V2 Q q k

/-- `A_{M,k} = W_k P_M(z_k) − Q_M(z_k) U_k`. -/
def A2 (Q q : R) (M k : ℕ) : R :=
  W2 Q q k * PM Q M (q * Q ^ k) - QM Q M (q * Q ^ k) * U2 Q q k

section map

variable {R' : Type*} [CommRing R'] (f : R →+* R')

lemma map_W2 (Q q : R) : ∀ k, f (W2 Q q k) = W2 (f Q) (f q) k
  | 0 => by simp [W2]
  | k + 1 => by simp [W2, map_W2 Q q k]

lemma map_U2 (Q q : R) : ∀ k, f (U2 Q q k) = U2 (f Q) (f q) k
  | 0 => by simp [U2]
  | k + 1 => by simp [U2, map_W2, map_U2 Q q k]

lemma map_V2 (Q q : R) : ∀ k, f (V2 Q q k) = V2 (f Q) (f q) k
  | 0 => by simp [V2]
  | k + 1 => by simp [V2, map_V2 Q q k]

lemma map_B2 (Q q : R) (M k : ℕ) : f (B2 Q q M k) = B2 (f Q) (f q) M k := by
  simp [B2, map_QM, map_V2]

lemma map_A2 (Q q : R) (M k : ℕ) : f (A2 Q q M k) = A2 (f Q) (f q) M k := by
  simp [A2, map_QM, map_PM, map_W2, map_U2]

end map

lemma V2_eq (Q q : R) : ∀ k, V2 Q q k = (-1) ^ k * ∏ i ∈ range k, (1 - q * Q ^ i)
  | 0 => by simp [V2]
  | k + 1 => by rw [V2, V2_eq Q q k, prod_range_succ]; ring

lemma W2_eq (Q q : R) : ∀ k, W2 Q q k = q ^ k * Q ^ ((k + 1).choose 2)
  | 0 => by simp [W2]
  | k + 1 => by
    rw [W2, W2_eq Q q k, choose_two_succ (k + 1)]; ring

/-- The iteration of v239 §2: if `(1 − z_i) g_i = 1 − z_{i+1} g_{i+1}` then
`W_k g_k = U_k + V_k g_0`. -/
lemma iterate2 (Q q : R) (g : ℕ → R)
    (hg : ∀ i, (1 - q * Q ^ i) * g i = 1 - q * Q ^ (i + 1) * g (i + 1)) :
    ∀ k, W2 Q q k * g k = U2 Q q k + V2 Q q k * g 0
  | 0 => by simp [W2, U2, V2]
  | k + 1 => by
    have ih := iterate2 Q q g hg k
    simp only [W2, U2, V2]
    linear_combination (W2 Q q k) * hg k - (1 - q * Q ^ k) * ih

/-- The abstract form of Lemma P321 (a) for `z_i = q Qⁱ`. -/
lemma A2_B2_eq_zero {Q q : R} {L M k : ℕ} (hc : ∀ n, L ≤ n → qc Q n = 0)
    (hS : ∀ m, M < m → Sc Q M m = 0) (hV : V2 Q q k = 0) :
    A2 Q q M k = 0 ∧ B2 Q q M k = 0 := by
  refine ⟨?_, by rw [B2, hV, mul_zero]⟩
  set g : ℕ → R := fun i ↦ Gt Q L (q * Q ^ i)
  have hg : ∀ i, (1 - q * Q ^ i) * g i = 1 - q * Q ^ (i + 1) * g (i + 1) := by
    intro i
    have h := Gt_func Q (q * Q ^ i) L
    rw [hc L le_rfl, zero_mul, neg_zero, show Q * (q * Q ^ i) = q * Q ^ (i + 1) by ring] at h
    simp only [g]
    linear_combination h
  have hit := iterate2 Q q g hg k
  have hQ := QM_mul_Gt hc hS (q * Q ^ k)
  rw [hV, zero_mul, add_zero] at hit
  rw [A2, ← hQ, ← hit]
  simp only [g]; ring

/-! ### Divisibility by odd cyclotomic polynomials -/

/-- `Φ_d(X) ∣ Φ_d(X²)` for odd `d`. -/
lemma cyc_dvd_expand {d : ℕ} (hd : Odd d) : cyclotomic d ℤ ∣ expand ℤ 2 (cyclotomic d ℤ) := by
  rw [cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
    (Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hd))]
  exact dvd_mul_left _ _

/-- `Φ_d^{⌊t/d⌋} ∣ (X^{2s}; X²)_t` in `ℤ[X]` for odd `d`. -/
lemma cyc_pow_dvd_poch2 {d : ℕ} (hd : Odd d) (s t : ℕ) :
    cyclotomic d ℤ ^ (t / d) ∣ poch ((X : ℤ[X]) ^ 2) s t := by
  have h := map_dvd (expand ℤ 2).toRingHom (cyc_pow_dvd_poch hd.pos s t)
  rw [map_pow, map_poch] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_X] at h
  exact (pow_dvd_pow_of_dvd (cyc_dvd_expand hd) _).trans h

/-- For odd `d`, the number of odd multiples of `d` up to `2k + 1` grows by `1` exactly when
`d ∣ 2k + 1`. -/
lemma odd_div_step {d : ℕ} (hd : Odd d) (k : ℕ) :
    (2 * (k + 1) + d - 1) / (2 * d) =
      (2 * k + d - 1) / (2 * d) + if d ∣ 2 * k + 1 then 1 else 0 := by
  obtain ⟨e, rfl⟩ := hd
  have h2 : 0 < 2 * (2 * e + 1) := by omega
  rw [show 2 * (k + 1) + (2 * e + 1) - 1 = 2 * k + (2 * e + 1) - 1 + 1 + 1 by omega,
    Nat.succ_div, Nat.succ_div]
  have hn : ¬ 2 * (2 * e + 1) ∣ 2 * k + (2 * e + 1) - 1 + 1 := by
    intro h
    have := (Dvd.intro _ rfl : 2 ∣ 2 * (2 * e + 1)).trans h
    omega
  rw [ite_eq_right hn, add_zero]
  congr 1
  have : 2 * (2 * e + 1) ∣ 2 * k + (2 * e + 1) - 1 + 1 + 1 ↔ 2 * e + 1 ∣ 2 * k + 1 := by
    rw [show 2 * k + (2 * e + 1) - 1 + 1 + 1 = (2 * k + 1) + (2 * e + 1) by omega]
    constructor
    · intro h
      exact (Nat.dvd_add_left (dvd_refl _)).1 ((Dvd.intro_left 2 rfl).trans h)
    · intro h
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp) ⟨k + e + 1, by ring⟩
        ((Nat.dvd_add_left (dvd_refl _)).2 h)
  by_cases h : 2 * e + 1 ∣ 2 * k + 1
  · rw [ite_eq_left (this.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt this.1 h), ite_eq_right h]

/-- `Φ_d^{ν_d(k)} ∣ ∏_{i<k} (1 − X^{2i+1})` for odd `d`. -/
lemma cyc_pow_dvd_oddProd {d : ℕ} (hd : Odd d) : ∀ k : ℕ,
    cyclotomic d ℤ ^ ((2 * k + d - 1) / (2 * d)) ∣
      ∏ i ∈ range k, (1 - (X : ℤ[X]) * (X ^ 2) ^ i)
  | 0 => by
    rw [Nat.div_eq_of_lt (by have := hd.pos; omega)]; simp
  | k + 1 => by
    rw [odd_div_step hd, prod_range_succ, pow_add]
    refine mul_dvd_mul (cyc_pow_dvd_oddProd hd k) ?_
    split_ifs with h
    · rw [pow_one, ← pow_mul, ← pow_succ']
      exact cyc_dvd_one_sub_pow h
    · simp

/-- **Lemma P321 (a)** at `δ = 2`, `a = 0`: for odd `d`, `Φ_d^N` divides `A_{M,k}` and `B_{M,k}`
in `ℤ[X]` (`Q = X²`, `z_i = X^{2i+1}`) for `N ≤ ν_d(k)` and `N ≤ ⌊(M+1)/d⌋ + ⌊M/d⌋`.

[formalises: v239 Lemma P321 (a)]

Scope: `δ = 2`, `a = 0` (Cohen's `σ*`). -/
theorem cyc_pow_dvd_A2_B2 {d N M k : ℕ} (hd : Odd d) (hk : N ≤ (2 * k + d - 1) / (2 * d))
    (hM : N ≤ (M + 1) / d + M / d) :
    cyclotomic d ℤ ^ N ∣ A2 ((X : ℤ[X]) ^ 2) X M k ∧
      cyclotomic d ℤ ^ N ∣ B2 ((X : ℤ[X]) ^ 2) X M k := by
  have hd0 := hd.pos
  set I : Ideal ℤ[X] := Ideal.span {cyclotomic d ℤ ^ N}
  set π := Ideal.Quotient.mk I
  have hz : ∀ p : ℤ[X], cyclotomic d ℤ ^ N ∣ p → π p = 0 := fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hp)
  have hz' : ∀ p : ℤ[X], π p = 0 → cyclotomic d ℤ ^ N ∣ p := fun p hp ↦
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
  have hqc : ∀ n, N ≤ n / d → π (qc (X ^ 2) n) = 0 := fun n hn ↦
    hz _ ((pow_dvd_pow _ hn).trans (cyc_pow_dvd_poch2 hd 1 n))
  have hc : ∀ n, d * N ≤ n → qc (π (X ^ 2)) n = 0 := fun n hn ↦ by
    rw [← map_qc]; exact hqc n ((Nat.le_div_iff_mul_le hd0).2 (by linarith))
  have hS : ∀ m, M < m → Sc (π (X ^ 2)) M m = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = M + 1 + n := ⟨m - (M + 1), by omega⟩
    rw [← map_Sc, Sc_eq]
    split_ifs with hn
    · simp
    · apply hz
      refine (pow_dvd_pow _ hM).trans ?_
      rw [pow_add]
      refine mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.div_le_div_right
        (by omega))).trans (cyc_pow_dvd_poch2 hd 1 (n + 1))) _) (cyc_pow_dvd_poch2 hd _ M)
  have hV : V2 (π (X ^ 2)) (π X) k = 0 := by
    rw [← map_V2]; apply hz
    rw [V2_eq]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hk).trans (cyc_pow_dvd_oddProd hd k)) _
  obtain ⟨hA, hB⟩ := A2_B2_eq_zero hc hS hV
  exact ⟨hz' _ (by rw [map_A2]; exact hA), hz' _ (by rw [map_B2]; exact hB)⟩

end MockTheta.V239
