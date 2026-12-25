module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import MockTheta.Schur
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# v234 Lemma P309: Schur's polynomials with a parameter

`S_k, T_k` (`k ≥ −1`) are the solutions of `P_k = P_{k−1} + x q^{k−1} P_{k−2}` with
`(S_{−1}, S₀) = (0, 1)` and `(T_{−1}, T₀) = (1, 0)`. Here `zf_P a b n` is `P_{n−1}` for the
initial values `P_{−1} = a`, `P₀ = b`, and `zf_S k = S_k`, `zf_T k = T_k` for `k ≥ 0`.
-/

@[expose] public section

open Finset Polynomial

noncomputable section

namespace MockTheta.Z2

section Ring

variable {R : Type*} [CommRing R]

/-- `[N+1; k+1]·[k+1]_q = [N; k]·[N+1]_q` for `k ≤ N`. -/
lemma zf_qChoose_succ_mul_qInt (q : R) {N k : ℕ} (hk : k ≤ N) :
    qChoose q (N + 1) (k + 1) * qInt q (k + 1) = qChoose q N k * qInt q (N + 1) := by
  rw [← Polynomial.aeval_X (R := ℕ) q, ← map_qChoose, ← map_qChoose]
  have e1 : qInt (aeval q (X : ℕ[X])) (k + 1) = aeval q (qInt (X : ℕ[X]) (k + 1)) := by
    simp [qInt, map_sum]
  have e2 : qInt (aeval q (X : ℕ[X])) (N + 1) = aeval q (qInt (X : ℕ[X]) (N + 1)) := by
    simp [qInt, map_sum]
  rw [e1, e2, ← map_mul, ← map_mul]
  congr 1
  refine mul_right_cancel₀ (qFactorial_ne_zero (R := ℕ) (n := k)) ?_
  refine mul_right_cancel₀ (qFactorial_ne_zero (R := ℕ) (n := N - k)) ?_
  have h1 := qChoose_mul_qFactorial_mul_qFactorial (q := (X : ℕ[X])) (n := N + 1) (k := k + 1)
    (by omega)
  have h2 := qChoose_mul_qFactorial_mul_qFactorial (q := (X : ℕ[X])) hk
  rw [qFactorial_succ, show N + 1 - (k + 1) = N - k by omega] at h1
  rw [qFactorial_succ] at h1
  calc qChoose X (N + 1) (k + 1) * qInt X (k + 1) * qFactorial X k * qFactorial X (N - k)
      = qInt X (N + 1) * qFactorial X N := by rw [← h1]; ring
    _ = qChoose X N k * qInt X (N + 1) * qFactorial X k * qFactorial X (N - k) := by
      rw [← h2]; ring

/-- `[N+1; k+1](1 − q^{k+1}) = [N; k](1 − q^{N+1})` for `k ≤ N`. -/
lemma zf_qChoose_succ_mul_one_sub (q : R) {N k : ℕ} (hk : k ≤ N) :
    qChoose q (N + 1) (k + 1) * (1 - q ^ (k + 1)) = qChoose q N k * (1 - q ^ (N + 1)) := by
  rw [← one_sub_mul_qInt, ← one_sub_mul_qInt]
  linear_combination (1 - q) * zf_qChoose_succ_mul_qInt q hk

end Ring

variable {K : Type*} [Field K]

/-- The solution of `P_k = P_{k−1} + x q^{k−1} P_{k−2}` with `P_{−1} = a`, `P₀ = b`;
`zf_P q x a b n = P_{n−1}`. -/
def zf_P (q x a b : K) : ℕ → K
  | 0 => a
  | 1 => b
  | n + 2 => zf_P q x a b (n + 1) + x * q ^ n * zf_P q x a b n

/-- Schur's polynomial `S_k(x; q)`, `k ≥ 0`. -/
def zf_S (q x : K) (k : ℕ) : K := zf_P q x 0 1 (k + 1)

/-- Schur's polynomial `T_k(x; q)`, `k ≥ 0`. -/
def zf_T (q x : K) (k : ℕ) : K := zf_P q x 1 0 (k + 1)

variable (q x : K)

lemma zf_S_zero : zf_S q x 0 = 1 := rfl

lemma zf_S_one : zf_S q x 1 = 1 := by simp [zf_S, zf_P]

lemma zf_T_zero : zf_T q x 0 = 0 := rfl

lemma zf_T_one : zf_T q x 1 = x := by simp [zf_T, zf_P]

lemma zf_S_rec (k : ℕ) : zf_S q x (k + 2) = zf_S q x (k + 1) + x * q ^ (k + 1) * zf_S q x k :=
  rfl

lemma zf_T_rec (k : ℕ) : zf_T q x (k + 2) = zf_T q x (k + 1) + x * q ^ (k + 1) * zf_T q x k :=
  rfl

/-- The terms `x^i q^{i²}[k − i; i]` of `S_k`. -/
def zf_a (k i : ℕ) : K := x ^ i * q ^ (i ^ 2) * qChoose q (k - i) i

lemma zf_a_zero (k : ℕ) : zf_a q x k 0 = 1 := by simp [zf_a]

lemma zf_a_step (k i : ℕ) :
    zf_a q x (k + 2) (i + 1) = zf_a q x (k + 1) (i + 1) + x * q ^ (k + 1) * zf_a q x k i := by
  simp only [zf_a]
  rw [show k + 2 - (i + 1) = k + 1 - i by omega, show k + 1 - (i + 1) = k - i by omega]
  rcases le_or_gt (2 * i + 1) k with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, k = 2 * i + 1 + c := ⟨k - (2 * i + 1), by omega⟩
    rw [show 2 * i + 1 + c + 1 - i = (i + 1 + c) + 1 by omega,
      show 2 * i + 1 + c - i = i + 1 + c by omega, qChoose_succ_succ',
      show i + 1 + c - i = c + 1 by omega]
    ring
  · have h1 : qChoose q (k + 1 - i) (i + 1) = qChoose q (k - i) (i + 1) + q ^ (k - 2 * i) *
        qChoose q (k - i) i := by
      rcases le_or_gt i k with h2 | h2
      · rw [show k + 1 - i = (k - i) + 1 by omega, qChoose_succ_succ',
          show k - i - i = k - 2 * i by omega]
        ring
      · rw [qChoose_eq_zero_of_lt (by omega), qChoose_eq_zero_of_lt (by omega),
          qChoose_eq_zero_of_lt (by omega)]
        ring
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (show k < 2 * i + 2 by omega)) with h3 | h3
    · -- k = 2i + 1 is excluded by `h`; so `k ≤ 2i`
      omega
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h3) with h4 | h4
      · -- k = 2i
        subst h4
        rw [h1, show 2 * i - 2 * i = 0 by omega, show 2 * i - i = i by omega]
        rw [show i ^ 2 = i * i by ring]
        rw [show (i + 1) ^ 2 = i * i + (2 * i + 1) by ring, pow_add q (i * i), pow_zero]
        ring
      · -- k < 2i: `[k − i; i] = 0`
        rw [h1, qChoose_eq_zero_of_lt (q := q) (n := k - i) (k := i) (by omega)]
        ring

/-- **Lemma P309 (a)**, first part, with any number `N > k` of terms:
`S_k = Σ_{i<N} x^i q^{i²}[k − i; i]`. -/
lemma zf_S_sum : ∀ k N : ℕ, k < N → zf_S q x k = ∑ i ∈ range N, zf_a q x k i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro N hN
    have hvan : ∀ k i : ℕ, k < i → zf_a q x k i = 0 := fun k i h ↦ by
      simp only [zf_a]; rw [qChoose_eq_zero_of_lt (by omega)]; ring
    have htail : ∀ k N : ℕ, k < N → ∑ i ∈ range N, zf_a q x k i =
        ∑ i ∈ range (k + 1), zf_a q x k i := fun k N h ↦ by
      obtain ⟨c, rfl⟩ : ∃ c, N = k + 1 + c := ⟨N - (k + 1), by omega⟩
      rw [sum_range_add, add_eq_left]
      exact sum_eq_zero fun i _ ↦ hvan _ _ (by omega)
    rcases k with _ | _ | k
    · rw [htail 0 N hN]; simp [zf_S_zero, zf_a_zero]
    · rw [htail 1 N hN]; simp [sum_range_succ, zf_a, zf_S_one]
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [sum_range_succ', zf_S_rec]
      simp only [zf_a_step, sum_add_distrib, ← mul_sum]
      have e1 := ih (k + 1) (by omega) (M + 1) (by omega)
      rw [sum_range_succ'] at e1
      rw [e1, ih k (by omega) M (by omega), zf_a_zero, zf_a_zero]
      ring

/-- **Lemma P309 (a)**, second part: `T_{k+1}(x) = x·S_k(xq)`. -/
lemma zf_T_succ : ∀ k : ℕ, zf_T q x (k + 1) = x * zf_S q (x * q) k ∧
    zf_T q x (k + 2) = x * zf_S q (x * q) (k + 1)
  | 0 => ⟨by rw [zf_T_one, zf_S_zero, mul_one], by
      rw [zf_T_rec, zf_T_one, zf_T_zero, zf_S_one]; ring⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := zf_T_succ k
    refine ⟨h2, ?_⟩
    rw [zf_T_rec, h2, h1, zf_S_rec q (x * q) k]
    ring

/-- `(n+1)n/2 = n(n−1)/2 + n`. -/
lemma zf_tri (n : ℕ) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  have : (n + 1) * n = n * (n - 1) + 2 * n := by
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mul_div_left _ _ two_pos]

/-- **Lemma P309 (b)**: `S_k T_{k−1} − S_{k−1} T_k = (−x)^k q^{k(k−1)/2}`, written with
`zf_P` (`S_{k} = zf_P 0 1 (k+1)`, `T_k = zf_P 1 0 (k+1)`), `k ≥ 0`. -/
lemma zf_det (n : ℕ) :
    zf_P q x 0 1 (n + 1) * zf_P q x 1 0 n - zf_P q x 0 1 n * zf_P q x 1 0 (n + 1) =
      (-x) ^ n * q ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp [zf_P]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, zf_P, zf_P, show n + 1 - 1 = n from rfl,
      show (n + 1) * n / 2 = n * (n - 1) / 2 + n from zf_tri n, pow_add, pow_succ]
    linear_combination (-(x * q ^ n)) * ih

/-- **Lemma P309 (c)**: at `x = 1`, `S_k = X₀(k)` and `T_k = X₁(k)` of Lemma P88 (v107). -/
lemma zf_ST_one (hq : q ≠ 0) (k : ℕ) :
    zf_S q 1 k = V107.XS q 0 k ∧ zf_T q 1 k = V107.XS q 1 k := by
  have e : ∀ a b : K, ∀ n, zf_P q 1 a b n = V107.ySeq q a b n := by
    intro a b n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · rfl
      · rfl
      · simp only [zf_P, V107.ySeq, one_mul]
        rw [ih (n + 1) (by omega), ih n (by omega)]
  obtain ⟨h1, h2⟩ := V107.lemmaP88 q hq k
  exact ⟨by rw [zf_S, e, h1], by rw [zf_T, e, h2]⟩

/-- At a primitive `m`-th root of unity, `ζ^{(i+1)²}[m − i − 1; i + 1] = −ζ^{i² + i}[m − 2 − i; i]`
for all `i` (both sides vanish for `2i + 2 > m`). -/
lemma zf_coeff_cancel {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (i : ℕ) (hm : 2 ≤ m) :
    ζ ^ ((i + 1) ^ 2) * qChoose ζ (m - (i + 1)) (i + 1) =
      -(ζ ^ (i ^ 2 + i) * qChoose ζ (m - 2 - i) i) := by
  rcases le_or_gt (2 * (i + 1)) m with h | h
  · set N := m - 2 - i
    have hN : m - (i + 1) = N + 1 := by omega
    have habs := zf_qChoose_succ_mul_one_sub ζ (N := N) (k := i) (by omega)
    have hpow : ζ ^ (i + 1) * ζ ^ (N + 1) = 1 := by
      rw [← pow_add, show i + 1 + (N + 1) = m by omega, hζ.pow_eq_one]
    have hne : (1 : K) - ζ ^ (i + 1) ≠ 0 :=
      sub_ne_zero.2 (Ne.symm (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
    have key : ζ ^ (i + 1) * qChoose ζ (m - (i + 1)) (i + 1) = -qChoose ζ N i := by
      apply mul_left_cancel₀ hne
      rw [hN]
      linear_combination ζ ^ (i + 1) * habs - qChoose ζ N i * hpow
    calc ζ ^ ((i + 1) ^ 2) * qChoose ζ (m - (i + 1)) (i + 1)
        = ζ ^ (i ^ 2 + i) * (ζ ^ (i + 1) * qChoose ζ (m - (i + 1)) (i + 1)) := by ring
      _ = _ := by rw [key]; ring
  · rw [qChoose_eq_zero_of_lt (by omega), qChoose_eq_zero_of_lt (by omega)]
    ring

/-- **Lemma P309 (d)**, first identity: `S_m(x; ζ) + T_{m−1}(x; ζ) = 1`. -/
lemma zf_S_add_T {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : 1 ≤ m) (x : K) :
    zf_S ζ x m + zf_T ζ x (m - 1) = 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [zf_S_one, zf_T_zero]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega, (zf_T_succ ζ x k).1, zf_S_sum ζ x (k + 2) (k + 3) (by omega),
    zf_S_sum ζ (x * ζ) k (k + 2) (by omega), sum_range_succ', zf_a_zero, mul_sum]
  have : ∀ i ∈ range (k + 2), zf_a ζ x (k + 2) (i + 1) + x * zf_a ζ (x * ζ) k i = 0 := by
    intro i _
    simp only [zf_a]
    have := zf_coeff_cancel hζ i (by omega : 2 ≤ k + 2)
    rw [show k + 2 - 2 - i = k - i by omega] at this
    rw [mul_pow, pow_succ x i]
    linear_combination x ^ i * x * this
  rw [add_comm (∑ i ∈ range (k + 2), _) 1, add_assoc, ← sum_add_distrib, sum_eq_zero this,
    add_zero]

/-- **Lemma P309 (d)**, second identity: `S_m T_{m−1} − S_{m−1} T_m = −x^m` at `q = ζ`, `m` odd. -/
lemma zf_det_root {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (x : K) :
    zf_S ζ x m * zf_T ζ x (m - 1) - zf_S ζ x (m - 1) * zf_T ζ x m = -x ^ m := by
  obtain ⟨d, rfl⟩ := hm
  have h := zf_det ζ x (2 * d + 1)
  simp only [zf_S, zf_T, show 2 * d + 1 - 1 + 1 = 2 * d + 1 by omega]
  rw [h, show (2 * d + 1) * (2 * d + 1 - 1) / 2 = (2 * d + 1) * d by
    rw [show 2 * d + 1 - 1 = 2 * d by omega, show (2 * d + 1) * (2 * d) = 2 * ((2 * d + 1) * d) by
      ring, Nat.mul_div_cancel_left _ two_pos], pow_mul, hζ.pow_eq_one, one_pow, mul_one,
    Odd.neg_pow ⟨d, rfl⟩]

/-- `T_{k+1} = Σ_i x^{i+1} q^{i²+i}[k − i; i]`. -/
lemma zf_T_sum (k : ℕ) : zf_T q x (k + 1) =
    ∑ i ∈ range (k + 1), x ^ (i + 1) * q ^ (i ^ 2 + i) * qChoose q (k - i) i := by
  rw [(zf_T_succ q x k).1, zf_S_sum q (x * q) k (k + 1) (by omega), mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [zf_a]
  ring

/-- **Lemma P309** (v234): Schur's polynomials with a parameter. `S_k, T_k` (`zf_S`, `zf_T`) solve
`P_k = P_{k−1} + x q^{k−1} P_{k−2}` with `(S_{−1}, S₀) = (0, 1)`, `(T_{−1}, T₀) = (1, 0)`.
(a) `S_k = Σ_i x^i q^{i²}[k − i; i]` and `T_k = x S_{k−1}(xq) = Σ_i x^{i+1} q^{i²+i}[k−1−i; i]`;
(b) `S_k T_{k−1} − S_{k−1} T_k = (−x)^k q^{k(k−1)/2}`;
(c) at `x = 1`, `S_k = X₀(k)`, `T_k = X₁(k)` of Lemma P88 (v107);
(d) at a primitive `m`-th root of unity `ζ`, `m` odd: `S_m + T_{m−1} = 1` and
`S_m T_{m−1} − S_{m−1} T_m = −x^m`.

Scope: in a field `K` (`ℤ[q, x]` is not used: the identities are stated for all `q, x ∈ K`);
(a) for `T` at `k ≥ 1` (`T₀ = 0`); (b) with `S_{k−1} = zf_P 0 1 k`, `T_{k−1} = zf_P 1 0 k`, so
that `k = 0` is included; (c) for `q ≠ 0` (as Lemma P88 is formalised); in (d) the first identity
holds for every `m ≥ 1`.

[formalises: v234 Lemma P309] -/
theorem lemmaP309 :
    (∀ k : ℕ, zf_S q x k = ∑ i ∈ range (k + 1), x ^ i * q ^ (i ^ 2) * qChoose q (k - i) i ∧
      zf_T q x (k + 1) = x * zf_S q (x * q) k ∧
      zf_T q x (k + 1) =
        ∑ i ∈ range (k + 1), x ^ (i + 1) * q ^ (i ^ 2 + i) * qChoose q (k - i) i) ∧
    (∀ k : ℕ, zf_P q x 0 1 (k + 1) * zf_P q x 1 0 k - zf_P q x 0 1 k * zf_P q x 1 0 (k + 1) =
      (-x) ^ k * q ^ (k * (k - 1) / 2)) ∧
    (q ≠ 0 → ∀ k : ℕ, zf_S q 1 k = V107.XS q 0 k ∧ zf_T q 1 k = V107.XS q 1 k) ∧
    (∀ {ζ : K} {m : ℕ}, IsPrimitiveRoot ζ m → Odd m → ∀ y : K,
      zf_S ζ y m + zf_T ζ y (m - 1) = 1 ∧
      zf_S ζ y m * zf_T ζ y (m - 1) - zf_S ζ y (m - 1) * zf_T ζ y m = -y ^ m) :=
  ⟨fun k ↦ ⟨zf_S_sum q x k (k + 1) (by omega), (zf_T_succ q x k).1, zf_T_sum q x k⟩,
    zf_det q x, fun hq k ↦ zf_ST_one q hq k,
    fun hζ hm y ↦ ⟨zf_S_add_T hζ (by obtain ⟨d, rfl⟩ := hm; omega) y, zf_det_root hζ hm y⟩⟩

end MockTheta.Z2

end
