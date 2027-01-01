module

public import MockTheta.IrrQBin
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

/-!
# v239, §2 and Lemma P321 (a) at `δ = 1`, `a = 0`: the iteration and the cyclotomic divisibility

With `Q = q = x` and `a = 0`: `Q_M(z) = Σ_{j ≤ M} e_j z^j`, `P_M(z) = Σ_{m ≤ M} p_m z^m`
(`p_m = Σ_{j ≤ m} e_j (x; x)_{m−j}`); the iteration of v239 §2 from `z_0 = x` to `z_k = x^{k+1}`
(`W_{i+1} = x^{i+2} W_i`, `U_{i+1} = W_i − (1 − x^{i+1}) U_i`, `V_{i+1} = −(1 − x^{i+1}) V_i`);
`B_{M,k} = Q_M(z_k) V_k` and `A_{M,k} = W_k P_M(z_k) − Q_M(z_k) U_k`.

**Lemma P321 (a)** (`δ = 1`, `a = 0`): `Φ_d^N` divides `B_{M,k}` and `A_{M,k}` in `ℤ[X]` when
`N ≤ ⌊k/d⌋` and `N ≤ ⌊(M+1)/d⌋ + ⌊M/d⌋`. The proof is that of v239, run in the ring
`ℤ[X] ⧸ (Φ_d^N)`: there `(x; x)_n = 0` for `n ≥ dN`, so the truncated series
`Σ_{n < dN} (x; x)_n zⁿ` satisfies the `q`-difference equation exactly, every `r_m` (`m > M`)
vanishes by Lemma P320 (b), and `V_k = ±(x; x)_k` vanishes.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `p_m = Σ_{j ≤ m} e_j (x; x)_{m−j}`. -/
def pP (x : R) (M m : ℕ) : R := ∑ j ∈ range (m + 1), eP x M j * qc x (m - j)

/-- `Q_M(z)`. -/
def QM (x : R) (M : ℕ) (z : R) : R := ∑ j ∈ range (M + 1), eP x M j * z ^ j

/-- `P_M(z)`. -/
def PM (x : R) (M : ℕ) (z : R) : R := ∑ m ∈ range (M + 1), pP x M m * z ^ m

/-- `W_k` of v239 §2 (`δ = 1`, `a = 0`). -/
def Wk (x : R) : ℕ → R
  | 0 => 1
  | i + 1 => x ^ (i + 2) * Wk x i

/-- `U_k` of v239 §2. -/
def Uk (x : R) : ℕ → R
  | 0 => 0
  | i + 1 => Wk x i - (1 - x ^ (i + 1)) * Uk x i

/-- `V_k` of v239 §2. -/
def Vk (x : R) : ℕ → R
  | 0 => 1
  | i + 1 => -(1 - x ^ (i + 1)) * Vk x i

/-- `B_{M,k} = Q_M(z_k) V_k`. -/
def Bp (x : R) (M k : ℕ) : R := QM x M (x ^ (k + 1)) * Vk x k

/-- `A_{M,k} = W_k P_M(z_k) − Q_M(z_k) U_k`. -/
def Ap (x : R) (M k : ℕ) : R := Wk x k * PM x M (x ^ (k + 1)) - QM x M (x ^ (k + 1)) * Uk x k

/-- The truncated series `Σ_{n<L} (x; x)_n zⁿ`. -/
def Gt (x : R) (L : ℕ) (z : R) : R := ∑ n ∈ range L, qc x n * z ^ n

section map

variable {R' : Type*} [CommRing R'] (f : R →+* R')

lemma map_pP (x : R) (M m : ℕ) : f (pP x M m) = pP (f x) M m := by
  simp [pP, map_eP, map_qc]

lemma map_QM (x z : R) (M : ℕ) : f (QM x M z) = QM (f x) M (f z) := by
  simp [QM, map_eP]

lemma map_PM (x z : R) (M : ℕ) : f (PM x M z) = PM (f x) M (f z) := by
  simp [PM, map_pP]

lemma map_Wk (x : R) : ∀ k, f (Wk x k) = Wk (f x) k
  | 0 => by simp [Wk]
  | k + 1 => by simp [Wk, map_Wk x k]

lemma map_Uk (x : R) : ∀ k, f (Uk x k) = Uk (f x) k
  | 0 => by simp [Uk]
  | k + 1 => by simp [Uk, map_Wk, map_Uk x k]

lemma map_Vk (x : R) : ∀ k, f (Vk x k) = Vk (f x) k
  | 0 => by simp [Vk]
  | k + 1 => by simp [Vk, map_Vk x k]

lemma map_Bp (x : R) (M k : ℕ) : f (Bp x M k) = Bp (f x) M k := by
  simp [Bp, map_QM, map_Vk]

lemma map_Ap (x : R) (M k : ℕ) : f (Ap x M k) = Ap (f x) M k := by
  simp [Ap, map_QM, map_PM, map_Wk, map_Uk]

end map

lemma qc_succ (x : R) (n : ℕ) : qc x (n + 1) = qc x n * (1 - x ^ (n + 1)) := by
  simp [qc, poch, prod_range_succ, add_comm]

lemma Vk_eq (x : R) : ∀ k, Vk x k = (-1) ^ k * qc x k
  | 0 => by simp [Vk, qc, poch]
  | k + 1 => by rw [Vk, Vk_eq x k, qc_succ]; ring

/-- The iteration of v239 §2: if `(1 − x^{i+1}) g_i = 1 − x^{i+2} g_{i+1}` then
`W_k g_k = U_k + V_k g_0`. -/
lemma iterate (x : R) (g : ℕ → R)
    (hg : ∀ i, (1 - x ^ (i + 1)) * g i = 1 - x ^ (i + 2) * g (i + 1)) :
    ∀ k, Wk x k * g k = Uk x k + Vk x k * g 0
  | 0 => by simp [Wk, Uk, Vk]
  | k + 1 => by
    have ih := iterate x g hg k
    simp only [Wk, Uk, Vk]
    linear_combination (Wk x k) * hg k - (1 - x ^ (k + 1)) * ih

/-- The `q`-difference equation for the truncated series. -/
lemma Gt_func (x z : R) : ∀ L, (1 - z) * Gt x L z + x * z * Gt x L (x * z) - 1 =
    -(qc x L * z ^ L)
  | 0 => by simp [Gt, qc, poch]
  | L + 1 => by
    have ih := Gt_func x z L
    simp only [Gt, sum_range_succ] at ih ⊢
    rw [qc_succ]
    linear_combination ih

/-- In a ring where `(x; x)_n = 0` for `n ≥ L` and `r_m = 0` for `m > M`:
`Q_M(z) G_L(z) = P_M(z)`. -/
lemma QM_mul_Gt {x : R} {L M : ℕ} (hc : ∀ n, L ≤ n → qc x n = 0)
    (hS : ∀ m, M < m → Sc x M m = 0) (z : R) : QM x M z * Gt x L z = PM x M z := by
  set Qp : R[X] := ∑ j ∈ range (M + 1), C (eP x M j) * X ^ j
  set Gp : R[X] := ∑ n ∈ range L, C (qc x n) * X ^ n
  set Pp : R[X] := ∑ m ∈ range (M + 1), C (pP x M m) * X ^ m
  have cQ : ∀ i, Qp.coeff i = if i < M + 1 then eP x M i else 0 := fun i ↦ by
    simp [Qp]
  have cG : ∀ n, Gp.coeff n = qc x n := fun n ↦ by
    simp only [Gp, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hc n (by simpa using h)).symm
  have cP : ∀ m, Pp.coeff m = if m < M + 1 then pP x M m else 0 := fun m ↦ by
    simp [Pp]
  have hQGP : Qp * Gp = Pp := by
    ext m
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, cP]
    simp only [cQ, cG, ite_mul, zero_mul]
    rw [← sum_filter]
    split_ifs with hm
    · rw [filter_true_of_mem fun i hi ↦ by have := mem_range.1 hi; omega]; rfl
    · rw [show (range (m + 1)).filter (· < M + 1) = range (M + 1) by
        ext i; simp only [mem_filter, mem_range]; omega]
      exact hS m (by omega)
  have := congrArg (eval z) hQGP
  simpa [Qp, Gp, Pp, eval_finsetSum, QM, PM, Gt] using this

/-- The abstract form of Lemma P321 (a): in a ring where `(x; x)_n = 0` for `n ≥ L`, `r_m = 0`
for `m > M` and `V_k = 0`, both `A_{M,k}` and `B_{M,k}` vanish. -/
lemma Ap_Bp_eq_zero {x : R} {L M k : ℕ} (hc : ∀ n, L ≤ n → qc x n = 0)
    (hS : ∀ m, M < m → Sc x M m = 0) (hV : qc x k = 0) : Ap x M k = 0 ∧ Bp x M k = 0 := by
  have hV' : Vk x k = 0 := by rw [Vk_eq, hV, mul_zero]
  refine ⟨?_, by rw [Bp, hV', mul_zero]⟩
  set g : ℕ → R := fun i ↦ Gt x L (x ^ (i + 1))
  have hg : ∀ i, (1 - x ^ (i + 1)) * g i = 1 - x ^ (i + 2) * g (i + 1) := by
    intro i
    have h := Gt_func x (x ^ (i + 1)) L
    rw [hc L le_rfl, zero_mul, neg_zero, show x * x ^ (i + 1) = x ^ (i + 2) by ring] at h
    simp only [g]
    linear_combination h
  have hit := iterate x g hg k
  have hQ := QM_mul_Gt hc hS (x ^ (k + 1))
  rw [hV', zero_mul, add_zero] at hit
  rw [Ap, ← hQ, ← hit]
  simp only [g]; ring

/-! ### Divisibility by cyclotomic polynomials -/

lemma cyc_dvd_one_sub_pow {d n : ℕ} (h : d ∣ n) : cyclotomic d ℤ ∣ 1 - (X : ℤ[X]) ^ n := by
  obtain ⟨m, rfl⟩ := h
  have h1 : (X : ℤ[X]) ^ d - 1 ∣ X ^ (d * m) - 1 := by
    simpa [pow_mul] using sub_dvd_pow_sub_pow ((X : ℤ[X]) ^ d) 1 m
  rw [← neg_sub]
  exact dvd_neg.2 ((cyclotomic.dvd_X_pow_sub_one d ℤ).trans h1)

lemma cyc_dvd_poch_d {d : ℕ} (hd : 0 < d) (s : ℕ) : cyclotomic d ℤ ∣ poch (X : ℤ[X]) s d := by
  have hi : (d - s % d) % d < d := Nat.mod_lt _ hd
  refine (cyc_dvd_one_sub_pow ?_).trans (dvd_prod_of_mem _ (mem_range.2 hi))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
  rcases Nat.eq_zero_or_pos (s % d) with h0 | h0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (show d - s % d < d by omega),
      show s % d + (d - s % d) = d by have := Nat.mod_lt s hd; omega, Nat.mod_self]

/-- `Φ_d^{⌊t/d⌋} ∣ (x^s; x)_t` in `ℤ[X]`. -/
lemma cyc_pow_dvd_poch {d : ℕ} (hd : 0 < d) (s t : ℕ) :
    cyclotomic d ℤ ^ (t / d) ∣ poch (X : ℤ[X]) s t := by
  have key : ∀ q s, cyclotomic d ℤ ^ q ∣ poch (X : ℤ[X]) s (d * q) := by
    intro q
    induction q with
    | zero => intro s; simp
    | succ q ih =>
      intro s
      rw [show d * (q + 1) = d + d * q by ring, poch_add, pow_succ']
      exact mul_dvd_mul (cyc_dvd_poch_d hd s) (ih _)
  conv_rhs => rw [← Nat.div_add_mod t d, poch_add]
  exact (key _ s).trans (dvd_mul_right _ _)

/-- **Lemma P321 (a)** at `δ = 1`, `a = 0`: `Φ_d^N` divides `A_{M,k}` and `B_{M,k}` in `ℤ[X]`
for `N ≤ ⌊k/d⌋` and `N ≤ ⌊(M+1)/d⌋ + ⌊M/d⌋`.

[formalises: v239 Lemma P321 (a)]

Scope: `δ = 1`, `a = 0` (Euler's product). -/
theorem cyc_pow_dvd_Ap_Bp {d N M k : ℕ} (hd : 0 < d) (hk : N ≤ k / d)
    (hM : N ≤ (M + 1) / d + M / d) :
    cyclotomic d ℤ ^ N ∣ Ap (X : ℤ[X]) M k ∧ cyclotomic d ℤ ^ N ∣ Bp (X : ℤ[X]) M k := by
  set I : Ideal ℤ[X] := Ideal.span {cyclotomic d ℤ ^ N}
  set π := Ideal.Quotient.mk I
  have hz : ∀ p : ℤ[X], cyclotomic d ℤ ^ N ∣ p → π p = 0 := fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hp)
  have hz' : ∀ p : ℤ[X], π p = 0 → cyclotomic d ℤ ^ N ∣ p := fun p hp ↦
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hp)
  have hqc : ∀ n, N ≤ n / d → π (qc X n) = 0 := fun n hn ↦
    hz _ ((pow_dvd_pow _ hn).trans (cyc_pow_dvd_poch hd 1 n))
  have hc : ∀ n, d * N ≤ n → qc (π X) n = 0 := fun n hn ↦ by
    rw [← map_qc]; exact hqc n ((Nat.le_div_iff_mul_le hd).2 (by linarith))
  have hS : ∀ m, M < m → Sc (π X) M m = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = M + 1 + n := ⟨m - (M + 1), by omega⟩
    rw [← map_Sc, Sc_eq]
    split_ifs with hn
    · simp
    · apply hz
      refine (pow_dvd_pow _ hM).trans ?_
      rw [pow_add]
      refine mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.div_le_div_right
        (by omega))).trans (cyc_pow_dvd_poch hd 1 (n + 1))) _) (cyc_pow_dvd_poch hd _ M)
  have hV : qc (π X) k = 0 := by rw [← map_qc]; exact hqc k hk
  obtain ⟨hA, hB⟩ := Ap_Bp_eq_zero hc hS hV
  exact ⟨hz' _ (by rw [map_Ap]; exact hA), hz' _ (by rw [map_Bp]; exact hB)⟩

end MockTheta.V239
