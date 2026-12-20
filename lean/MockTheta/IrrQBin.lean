module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# v239, Lemma P320 (b) at `a = 0`: the diagonal Padé coefficients of `Σ (x; x)_n zⁿ`

`poch x s n = ∏_{i<n} (1 − x^{s+i}) = (x^s; x)_n`, `qc x n = (x; x)_n`, `qbin x n k` the
Gaussian binomial coefficient (by the `q`-Pascal rule). With `Q = x`, `a = 0` the Padé numbers
of v239 are `eP x M j = (−1)^j x^{C(j,2)} [M; j] (x^{M+2−j}; x)_j`. **Lemma P320 (b)** at `a = 0`:
`Σ_{j ≤ M} e_j (x; x)_{m−j}` vanishes for `M < m ≤ 2M` and equals
`x^{M(M+1)} (x; x)_{m−M} (x^{m−2M}; x)_M` for `m ≥ 2M + 1`, in every commutative ring.

The proof (not the `q`-Pfaff–Saalschütz sum of v239, which at `a = 0` degenerates): expand
`(x^{M+2−j}; x)_n` by Rothe's identity, sum over `j` by Rothe's identity again (at `x^{−k}`), and
sum the surviving terms `k ≥ M` by Rothe's identity a third time; this is done for real
`0 < x < 1` and transferred to `ℤ[X]` (a polynomial with infinitely many roots is `0`), hence to
every commutative ring.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

variable {R : Type*} [CommRing R]

/-- `(x^s; x)_n = ∏_{i<n} (1 − x^{s+i})`. -/
def poch (x : R) (s n : ℕ) : R := ∏ i ∈ range n, (1 - x ^ (s + i))

/-- `(x; x)_n`. -/
def qc (x : R) (n : ℕ) : R := poch x 1 n

/-- The Gaussian binomial coefficient `[n; k]_x`, by the `q`-Pascal rule. -/
def qbin (x : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbin x n k + x ^ (k + 1) * qbin x n (k + 1)

@[simp] lemma qbin_zero_right (x : R) (n : ℕ) : qbin x n 0 = 1 := by cases n <;> rfl

@[simp] lemma qbin_zero_succ (x : R) (k : ℕ) : qbin x 0 (k + 1) = 0 := rfl

lemma qbin_succ_succ (x : R) (n k : ℕ) :
    qbin x (n + 1) (k + 1) = qbin x n k + x ^ (k + 1) * qbin x n (k + 1) := rfl

lemma qbin_eq_zero_of_lt (x : R) : ∀ {n k : ℕ}, n < k → qbin x n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qbin_succ_succ, qbin_eq_zero_of_lt x (by omega : n < k),
      qbin_eq_zero_of_lt x (by omega : n < k + 1)]; simp

/-- The Padé coefficient `e_j` of v239 at `a = 0`, `Q = x`. -/
def eP (x : R) (M j : ℕ) : R :=
  (-1) ^ j * x ^ (j.choose 2) * qbin x M j * poch x (M + 2 - j) j

/-- `Σ_{j ≤ M} e_j (x; x)_{m−j}`, the coefficient of `z^m` in `Q_M(z) G(z)` for `m ≥ M`. -/
def Sc (x : R) (M m : ℕ) : R := ∑ j ∈ range (M + 1), eP x M j * qc x (m - j)

section map

variable {R' : Type*} [CommRing R'] (f : R →+* R')

lemma map_poch (x : R) (s n : ℕ) : f (poch x s n) = poch (f x) s n := by
  simp [poch, map_prod]

lemma map_qc (x : R) (n : ℕ) : f (qc x n) = qc (f x) n := map_poch f x 1 n

lemma map_qbin (x : R) : ∀ n k : ℕ, f (qbin x n k) = qbin (f x) n k
  | n, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
    rw [qbin_succ_succ, qbin_succ_succ, map_add, map_mul, map_pow, map_qbin x n k,
      map_qbin x n (k + 1)]

lemma map_eP (x : R) (M j : ℕ) : f (eP x M j) = eP (f x) M j := by
  simp [eP, map_poch, map_qbin]

lemma map_Sc (x : R) (M m : ℕ) : f (Sc x M m) = Sc (f x) M m := by
  simp [Sc, map_sum, map_eP, map_qc]

end map

/-- `(x^s; x)_{a+b} = (x^s; x)_a (x^{s+a}; x)_b`. -/
lemma poch_add (x : R) (s a b : ℕ) : poch x s (a + b) = poch x s a * poch x (s + a) b := by
  simp only [poch, prod_range_add, add_assoc]

lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

lemma choose_two_add (m l : ℕ) : (m + l).choose 2 = m.choose 2 + m * l + l.choose 2 := by
  induction l with
  | zero => simp
  | succ l ih => rw [← add_assoc, choose_two_succ, ih, choose_two_succ]; ring

/-- **Rothe's identity** (the finite `q`-binomial theorem). -/
theorem rothe (x : R) : ∀ (n : ℕ) (y : R), ∏ i ∈ range n, (1 - x ^ i * y) =
    ∑ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qbin x n k * y ^ k
  | 0, y => by simp
  | n + 1, y => by
    rw [prod_range_succ', pow_zero, one_mul]
    have h : ∀ i, 1 - x ^ (i + 1) * y = 1 - x ^ i * (x * y) := fun i ↦ by ring
    simp_rw [h]; rw [rothe x n (x * y)]
    set u : ℕ → R := fun k ↦ (-1) ^ k * x ^ ((k + 1).choose 2) * qbin x n k * y ^ k with hu
    set v : ℕ → R := fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qbin x n k *
      y ^ (k + 1) with hv
    have hL : ∀ k, (-1) ^ k * x ^ (k.choose 2) * qbin x n k * (x * y) ^ k * (1 - y) =
        u k + v k := by
      intro k; simp only [u, v]; rw [choose_two_succ, pow_add, mul_pow]; ring
    have hR : ∀ k, (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qbin x (n + 1) (k + 1) *
        y ^ (k + 1) = v k + u (k + 1) := by
      intro k; simp only [u, v]; rw [qbin_succ_succ, choose_two_succ (k + 1), pow_add x _ (k + 1)]
      ring
    rw [sum_mul]; simp_rw [hL]
    rw [sum_range_succ' _ (n + 1)]; simp_rw [hR]
    rw [sum_add_distrib, sum_add_distrib, sum_range_succ' u, sum_range_succ (fun k ↦ u (k + 1)) n]
    have hu0 : u (n + 1) = 0 := by
      simp only [u]; rw [qbin_eq_zero_of_lt x (by omega : n < n + 1)]; ring
    rw [hu0]; simp [u]; ring

/-- `[n; k] (x; x)_k (x; x)_{n−k} = (x; x)_n` for `k ≤ n`. -/
theorem qbin_mul_qc (x : R) : ∀ (n k : ℕ), k ≤ n → qbin x n k * qc x k * qc x (n - k) = qc x n
  | n, 0, _ => by simp [qc, poch]
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    have hc : ∀ m, qc x (m + 1) = qc x m * (1 - x ^ (m + 1)) := fun m ↦ by
      simp [qc, poch, prod_range_succ, add_comm]
    rw [qbin_succ_succ, show n + 1 - (k + 1) = n - k by omega]
    rcases Nat.lt_or_ge k n with hk | hk
    · have h1 := qbin_mul_qc x n k (by omega)
      have h2 := qbin_mul_qc x n (k + 1) (by omega)
      rw [show n - k = (n - (k + 1)) + 1 by omega, hc (n - (k + 1))] at h1 ⊢
      rw [hc k, hc n]
      rw [show n - (k + 1) + 1 = n - k by omega] at h1 ⊢
      have e : n - (k + 1) + 1 = n - k := by omega
      calc (qbin x n k + x ^ (k + 1) * qbin x n (k + 1)) * (qc x k * (1 - x ^ (k + 1))) *
            (qc x (n - (k + 1)) * (1 - x ^ (n - k)))
          = (qbin x n k * qc x k * (qc x (n - (k + 1)) * (1 - x ^ (n - k)))) *
              (1 - x ^ (k + 1)) + x ^ (k + 1) * (qbin x n (k + 1) * (qc x k *
              (1 - x ^ (k + 1))) * qc x (n - (k + 1))) * (1 - x ^ (n - k)) := by ring
        _ = qc x n * (1 - x ^ (k + 1)) + x ^ (k + 1) * qc x n * (1 - x ^ (n - k)) := by
          rw [h1, ← hc k, h2]
        _ = qc x n * (1 - x ^ (n + 1)) := by
          rw [show n + 1 = (k + 1) + (n - k) by omega, pow_add]; ring
    · obtain rfl : k = n := le_antisymm (by omega) hk
      have h1 := qbin_mul_qc x k k le_rfl
      have q0 : qc x 0 = 1 := by simp [qc, poch]
      rw [Nat.sub_self, q0, mul_one] at h1
      rw [qbin_eq_zero_of_lt x (by omega : k < k + 1), Nat.sub_self, q0, hc k, mul_zero, add_zero,
        mul_one, ← mul_assoc, h1]

lemma choose_two_mul_two (M : ℕ) : 2 * M.choose 2 + M = M * M := by
  induction M with
  | zero => simp
  | succ M ih => rw [choose_two_succ]; nlinarith

lemma prod_pow_range (x : R) (M : ℕ) : ∏ i ∈ range M, x ^ i = x ^ (M.choose 2) := by
  rw [prod_pow_eq_pow_sum, sum_range_id, Nat.choose_two_right]

/-- `e_j (x; x)_{M+1+n−j} = (−1)^j x^{C(j,2)} [M; j] (x; x)_{M+1} (x^{M+2−j}; x)_n`. -/
lemma eP_mul_qc (x : R) {M j : ℕ} (hj : j ≤ M) (n : ℕ) :
    eP x M j * qc x (M + 1 + n - j) =
      (-1) ^ j * x ^ (j.choose 2) * qbin x M j * qc x (M + 1) * poch x (M + 2 - j) n := by
  have h1 : qc x (M + 1 + n - j) = qc x (M + 1 - j) * poch x (M + 2 - j) n := by
    rw [qc, show M + 1 + n - j = (M + 1 - j) + n by omega, poch_add,
      show 1 + (M + 1 - j) = M + 2 - j by omega]; rfl
  have h2 : qc x (M + 1) = qc x (M + 1 - j) * poch x (M + 2 - j) j := by
    rw [qc, show M + 1 = (M + 1 - j) + j by omega, poch_add,
      show 1 + (M + 1 - j) = M + 2 - j by omega, show M + 1 - j + j - j = M + 1 - j by omega]
    rfl
  rw [eP, h1, h2]; ring

section field

variable {F : Type*} [Field F]

lemma poch_rothe (x : F) (hx : x ≠ 0) {M j : ℕ} (hj : j ≤ M) (n : ℕ) :
    poch x (M + 2 - j) n = ∑ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qbin x n k *
      (x ^ (M + 2)) ^ k * ((x⁻¹) ^ k) ^ j := by
  have e : x ^ (M + 2 - j) = x ^ (M + 2) * x⁻¹ ^ j := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hx), ← pow_add]
    congr 1; omega
  have : poch x (M + 2 - j) n = ∏ i ∈ range n, (1 - x ^ i * x ^ (M + 2 - j)) := by
    simp only [poch, pow_add, mul_comm]
  rw [this, rothe, e]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]; ring

lemma prod_inv_lt (x : F) (hx : x ≠ 0) {M k : ℕ} (hk : k < M) :
    ∏ i ∈ range M, (1 - x ^ i * (x⁻¹) ^ k) = 0 :=
  prod_eq_zero (mem_range.2 hk) (by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hx), sub_self])

lemma prod_inv_ge (x : F) (hx : x ≠ 0) (M l : ℕ) :
    ∏ i ∈ range M, (1 - x ^ i * (x⁻¹) ^ (M + l)) =
      (-1) ^ M * x ^ (M.choose 2) * ((x⁻¹) ^ (M + l)) ^ M * poch x (l + 1) M := by
  have h : ∀ i ∈ range M, 1 - x ^ i * (x⁻¹) ^ (M + l) =
      (-1) * x ^ i * (x⁻¹) ^ (M + l) * (1 - x ^ (l + 1 + (M - 1 - i))) := by
    intro i hi
    have hi' := mem_range.1 hi
    have e : x ^ i * x⁻¹ ^ (M + l) * x ^ (l + 1 + (M - 1 - i)) = 1 := by
      rw [show l + 1 + (M - 1 - i) = (M + l) - i by omega, inv_pow, mul_assoc,
        ← div_eq_inv_mul, mul_div_assoc', ← pow_add, show i + (M + l - i) = M + l by omega,
        div_self (pow_ne_zero _ hx)]
    linear_combination -e
  rw [prod_congr rfl h, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const,
    prod_const, card_range, prod_pow_range, poch,
    prod_range_reflect (fun i ↦ 1 - x ^ (l + 1 + i)) M]

/-- `[n; M+l] (x^{l+1}; x)_M = (x; x)_n / (x; x)_{n−M} · [n−M; l]` for `M + l ≤ n`. -/
lemma qbin_poch (x : F) (hq : ∀ m, qc x m ≠ 0) {n M l : ℕ} (h : M + l ≤ n) :
    qbin x n (M + l) * poch x (l + 1) M = qc x n / qc x (n - M) * qbin x (n - M) l := by
  have h1 := qbin_mul_qc x n (M + l) h
  have h2 := qbin_mul_qc x (n - M) l (by omega)
  have h3 : qc x (M + l) = qc x l * poch x (l + 1) M := by
    rw [qc, add_comm M l, poch_add, add_comm 1 l]; rfl
  rw [h3, show n - (M + l) = n - M - l by omega] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (hq _), ← h2, ← h1]; ring

/-- **Lemma P320 (b)** at `a = 0`, over a field with `x ≠ 0` and every `(x; x)_m ≠ 0`. -/
theorem Sc_eq_field (x : F) (hx : x ≠ 0) (hq : ∀ m, qc x m ≠ 0) (M n : ℕ) :
    Sc x M (M + 1 + n) =
      if n < M then 0 else x ^ (M * (M + 1)) * qc x (n + 1) * poch x (n + 1 - M) M := by
  -- reduce to `T`
  have hS : Sc x M (M + 1 + n) = qc x (M + 1) * ∑ k ∈ range (n + 1), (-1) ^ k *
      x ^ (k.choose 2) * qbin x n k * (x ^ (M + 2)) ^ k *
      ∏ i ∈ range M, (1 - x ^ i * (x⁻¹) ^ k) := by
    rw [Sc, sum_congr rfl fun j hj ↦ eP_mul_qc x (Nat.lt_succ_iff.1 (mem_range.1 hj)) n]
    rw [sum_congr rfl fun j hj ↦ by
      rw [poch_rothe x hx (Nat.lt_succ_iff.1 (mem_range.1 hj)) n]]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [rothe x M ((x⁻¹) ^ k), mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hS]
  split_ifs with hn
  · rw [sum_eq_zero fun k hk ↦ by
      rw [prod_inv_lt x hx (by have := mem_range.1 hk; omega), mul_zero], mul_zero]
  · have hn := not_lt.mp hn
    rw [show range (n + 1) = range (M + (n + 1 - M)) by congr 1; omega, sum_range_add,
      sum_eq_zero fun k hk ↦ by rw [prod_inv_lt x hx (mem_range.1 hk), mul_zero], zero_add]
    have hterm : ∀ l ∈ range (n + 1 - M), (-1) ^ (M + l) * x ^ ((M + l).choose 2) *
        qbin x n (M + l) * (x ^ (M + 2)) ^ (M + l) *
        ∏ i ∈ range M, (1 - x ^ i * (x⁻¹) ^ (M + l)) =
        x ^ (M * (M + 1)) * (qc x n / qc x (n - M)) *
          ((-1) ^ l * x ^ (l.choose 2) * qbin x (n - M) l * (x ^ (M + 2)) ^ l) := by
      intro l hl
      have hl' := mem_range.1 hl
      rw [prod_inv_ge x hx]
      have e1 := qbin_poch x hq (show M + l ≤ n by omega)
      have e2 : x ^ ((M + l).choose 2) * (x ^ (M + 2)) ^ (M + l) * x ^ (M.choose 2) *
          ((x⁻¹) ^ (M + l)) ^ M = x ^ (M * (M + 1)) * x ^ (l.choose 2) * (x ^ (M + 2)) ^ l := by
        have h4 : x ^ ((M + l).choose 2) * (x ^ (M + 2)) ^ (M + l) * x ^ (M.choose 2) =
            x ^ ((M + l) * M) * (x ^ (M * (M + 1)) * x ^ (l.choose 2) * (x ^ (M + 2)) ^ l) := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          have := choose_two_mul_two M
          rw [choose_two_add]; nlinarith
        rw [h4, ← pow_mul x⁻¹, inv_pow]
        field_simp
      calc _ = ((-1) ^ M) ^ 2 * (-1) ^ l * (x ^ ((M + l).choose 2) * (x ^ (M + 2)) ^ (M + l) *
            x ^ (M.choose 2) * ((x⁻¹) ^ (M + l)) ^ M) * (qbin x n (M + l) * poch x (l + 1) M) :=
            by ring
        _ = _ := by rw [e1, e2, ← pow_mul, mul_comm M 2, pow_mul]; norm_num; ring
    rw [sum_congr rfl hterm, ← mul_sum, show n + 1 - M = n - M + 1 by omega, ← rothe]
    have h1 : qc x (n + 1) = qc x (M + 1) * poch x (M + 2) (n - M) := by
      rw [qc, show n + 1 = (M + 1) + (n - M) by omega, poch_add, add_comm 1 (M + 1)]; rfl
    have h2 : qc x n = qc x (n - M) * poch x (n - M + 1) M := by
      have e : n = (n - M) + M := by omega
      conv_lhs => rw [e]
      rw [qc, poch_add, add_comm 1 (n - M)]; rfl
    have h3 : ∏ i ∈ range (n - M), (1 - x ^ i * x ^ (M + 2)) = poch x (M + 2) (n - M) := by
      simp only [poch, pow_add, mul_comm]
    rw [h3, h1, h2]
    field_simp [hq (n - M)]

end field

lemma qc_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : K} (h0 : 0 ≤ x)
    (h1 : x < 1) (m : ℕ) : 0 < qc x m := by
  unfold qc poch
  refine prod_pos fun i _ ↦ ?_
  have : x ^ (1 + i) < 1 := pow_lt_one₀ h0 h1 (by omega)
  linarith

lemma eval₂_poch {S : Type*} [CommRing S] (f : ℤ →+* S) (t : S) (s n : ℕ) :
    eval₂ f t (poch (X : ℤ[X]) s n) = poch t s n := by
  simpa using map_poch (eval₂RingHom f t) X s n

lemma eval₂_qc {S : Type*} [CommRing S] (f : ℤ →+* S) (t : S) (n : ℕ) :
    eval₂ f t (qc (X : ℤ[X]) n) = qc t n := eval₂_poch f t 1 n

/-- **Lemma P320 (b)** at `a = 0` (`Q = x`), in every commutative ring: for `M < m ≤ 2M` the
coefficient of `z^m` in `Q_M(z) G(z)` is `0`, and for `m = M + 1 + n ≥ 2M + 1` it is
`x^{M(M+1)} (x; x)_{n+1} (x^{n+1−M}; x)_M`.

[formalises: v239 Lemma P320 (b)]

Scope: `a = 0` only (the case of Euler's product and of `σ*`). -/
theorem Sc_eq (x : R) (M n : ℕ) :
    Sc x M (M + 1 + n) =
      if n < M then 0 else x ^ (M * (M + 1)) * qc x (n + 1) * poch x (n + 1 - M) M := by
  have hZ : Sc (X : ℤ[X]) M (M + 1 + n) =
      if n < M then 0 else X ^ (M * (M + 1)) * qc X (n + 1) * poch X (n + 1 - M) M := by
    rw [← sub_eq_zero]
    set p := Sc (X : ℤ[X]) M (M + 1 + n) -
      (if n < M then 0 else X ^ (M * (M + 1)) * qc X (n + 1) * poch X (n + 1 - M) M) with hp
    suffices h : p.map (Int.castRingHom ℚ) = 0 from
      Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
        (h.trans (Polynomial.map_zero _).symm)
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun t ht ↦ ?_) (Set.Ioo_infinite (show (0 : ℚ) < 1 by norm_num))
    have hq : ∀ m, qc t m ≠ 0 := fun m ↦ (qc_pos ht.1.le ht.2 m).ne'
    simp only [Set.mem_ofPred_eq, IsRoot, eval_map]
    change (eval₂RingHom (Int.castRingHom ℚ) t) p = 0
    rw [hp, map_sub, map_Sc, coe_eval₂RingHom, eval₂_X, Sc_eq_field t ht.1.ne' hq]
    split_ifs <;> simp [eval₂_qc, eval₂_poch]
  have := congrArg (eval₂RingHom (Int.castRingHom R) x) hZ
  rw [map_Sc, coe_eval₂RingHom, eval₂_X] at this
  rw [this]
  split_ifs <;> simp [eval₂_qc, eval₂_poch]

end MockTheta.V239
