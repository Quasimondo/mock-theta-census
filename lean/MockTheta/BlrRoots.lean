module

public import MockTheta.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

/-!
# The BLR `k = 1` series at roots of unity (v249 Theorem 273, Corollary 113; v250 Lemma P338,
Theorem 274)

Paper Theorem 1.5 (`papers/blr-negative-coefficients-k1`, `thm:roots`). Throughout, `R` is a
commutative ring and `q, qi ∈ R` with `q·qi = 1`, so `qi^n` stands for `q^{−n}`; for
`R = ℤ[q, q⁻¹]` take `q = T 1`, `qi = T (−1)`. `(q)_n = (q; q)_n`, `[n; i]` is `qChoose q n i`,
`H_m(x) = Σ_{i ≤ m} [m; i]xⁱ` the Rogers–Szegő polynomials (`blc_H`), `h_m = H_m(1)`.

* `theorem273`: the two telescoping identities (v249 (a), (b));
* `corollary113`: at a root of unity, `F₁(ζ⁻¹) = −2P₁(ζ)` and `F₃(ζ⁻¹) = 2P₃(ζ)`, and the
  congruences modulo `(q)_M` behind the Habiro-ring form;
* `lemmaP338`: the coefficients `S₁(i, M)`, `S₂(i, M)` (v250);
* `theorem274`: the two-variable congruences and the quotient identities (v250).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.BlrRoots

variable {R : Type*} [CommRing R]

/-- The Rogers–Szegő polynomial `H_m(x) = Σ_{i=0}^m [m; i]_q xⁱ`. -/
def blc_H (q : R) (m : ℕ) (x : R) : R := ∑ i ∈ range (m + 1), qChoose q m i * x ^ i

/-- `h_m = H_m(1) = Σ_i [m; i]_q`. -/
def blc_h (q : R) (m : ℕ) : R := blc_H q m 1

/-- A telescoping sum: with `Σ_{j ≤ N} V_j` and `Σ_{j < N} (V_j − c V_{j+1})`. -/
lemma blc_tele (V : ℕ → R) (c : R) (N : ℕ) :
    (1 - c) * -(∑ j ∈ range (N + 1), V j) + ∑ j ∈ range N, (V j - c * V (j + 1)) =
      c * V 0 - V N := by
  have a1 := sum_range_succ V N
  have a2 := sum_range_succ' V N
  rw [sum_sub_distrib, ← mul_sum]
  linear_combination (-1 : R) * a1 + c * a2

/-- `−R_M` of v249 Theorem 273 (a): `Σ_{j<M} q^{−j(j+1)} H_{M−1−j}(q^{−j})` (`qi = q⁻¹`). -/
def blc_Ra (q qi : R) (M : ℕ) : R :=
  ∑ j ∈ range M, qi ^ (j * (j + 1)) * blc_H q (M - 1 - j) (qi ^ j)

/-- `−R′_M` of v249 Theorem 273 (b): `Σ_{j ≤ M} q^{−j²} H_{M−j}(q^{−j})` (`qi = q⁻¹`). -/
def blc_Rb (q qi : R) (M : ℕ) : R :=
  ∑ j ∈ range (M + 1), qi ^ (j ^ 2) * blc_H q (M - j) (qi ^ j)

lemma blc_H_zero (q x : R) : blc_H q 0 x = 1 := by simp [blc_H]

lemma blc_neg_one_sq (n : ℕ) : ((-1 : R) ^ n) * (-1) ^ n = 1 := by
  rw [← mul_pow]; simp

lemma blc_two_choose (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]; nlinarith

/-- `S₁(i, M) = Σ_{n=i}^{M−1} (q)_n q^{n+1} [n; i]` of v250 (the terms `n < i` are `0`). -/
def blc_S1 (q : R) (i M : ℕ) : R := ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * qChoose q n i

/-- `S₂(i, M) = Σ_{n=i}^{M} (q)_{n−1} qⁿ [n; i]` of v250, written with `n ↦ n + 1`. -/
def blc_S2 (q : R) (i M : ℕ) : R := ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * qChoose q (n + 1) i

/-- `R₁(i, M) = Σ_{j ≤ i} ((q)_i/(q)_j) q^{−i(i+1)+j²} [M; j]` of v250, with
`(q)_i/(q)_j = (q^{j+1}; q)_{i−j}` and `q^{−i(i+1)} = qi^{i(i+1)}`. -/
def blc_R1 (q qi : R) (i M : ℕ) : R :=
  ∑ j ∈ range (i + 1), (q ^ (j + 1); q)_(i - j) * qi ^ (i * (i + 1)) * q ^ (j ^ 2) * qChoose q M j

/-- `R₂(i, M) = [M; i] + Σ_{j<i} ((q)_{i−1}/(q)_j) q^{−i²+j²} [M; j]` of v250 (`i ≥ 1`). -/
def blc_R2 (q qi : R) (i M : ℕ) : R :=
  qChoose q M i + ∑ j ∈ range i, (q ^ (j + 1); q)_(i - 1 - j) * qi ^ (i ^ 2) * q ^ (j ^ 2) *
    qChoose q M j

/-- `F₁(x) = Σ_n (−1)ⁿ x^{n(n+1)/2} (x; x)_n`, the terms `n < L` (`n(n+1)/2 = C(n+1, 2)`). -/
def blc_F1 (x : R) (L : ℕ) : R := ∑ n ∈ range L, (-1) ^ n * x ^ ((n + 1).choose 2) * (x; x)_n

/-- `F₃(x) = Σ_{n ≥ 1} (−1)ⁿ x^{n(n+1)/2} (x; x)_{n−1}`, the terms `1 ≤ n ≤ L`, written with
`n ↦ n + 1`. -/
def blc_F3 (x : R) (L : ℕ) : R :=
  ∑ n ∈ range L, (-1) ^ (n + 1) * x ^ ((n + 2).choose 2) * (x; x)_n

/-- `x^N = 1` with `N ≥ 1` gives `(x; x)_n = 0` for `n ≥ N`. -/
lemma blc_poch_root {x : R} {N n : ℕ} (hN : 0 < N) (hx : x ^ N = 1) (hn : N ≤ n) :
    (x; x)_n = 0 :=
  prod_eq_zero (i := N - 1) (mem_range.2 (by omega))
    (by rw [← pow_succ', Nat.sub_add_cancel hN, hx, sub_self])

lemma blc_sum_stable (f : ℕ → R) {N L : ℕ} (hf : ∀ n, N ≤ n → f n = 0) (hL : N ≤ L) :
    ∑ n ∈ range L, f n = ∑ n ∈ range N, f n := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hL
  rw [sum_range_add, sum_eq_zero (s := range d) fun n _ ↦ hf _ (by omega), add_zero]

section unit

variable {q qi : R} (hq : q * qi = 1)
include hq

lemma blc_e (k : ℕ) : (q * qi) ^ k = 1 := by rw [hq, one_pow]

/-- `(∗)` of v249: `H_{m+1}(x) = H_m(x) + x q^m H_m(x/q)`. -/
lemma blc_H_succ (m : ℕ) (x : R) :
    blc_H q (m + 1) x = blc_H q m x + x * q ^ m * blc_H q m (x * qi) := by
  have h1 : blc_H q m x = ∑ k ∈ range (m + 1), qChoose q m (k + 1) * x ^ (k + 1) + 1 := by
    rw [blc_H, sum_range_succ', sum_range_succ (fun k ↦ qChoose q m (k + 1) * x ^ (k + 1)) m,
      qChoose_eq_zero_of_lt (lt_add_one m)]
    simp [qChoose_zero]
  have h2 : x * q ^ m * blc_H q m (x * qi) =
      ∑ k ∈ range (m + 1), q ^ (m - k) * qChoose q m k * x ^ (k + 1) := by
    rw [blc_H, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by have := mem_range.mp hk; omega⟩
    rw [show k + r - k = r by omega]
    linear_combination (q ^ r * qChoose q (k + r) k * x ^ (k + 1)) * blc_e hq k
  rw [h1, h2, blc_H, sum_range_succ' _ (m + 1)]
  simp only [qChoose_succ_succ', qChoose_zero, pow_zero, mul_one]
  simp only [add_mul, sum_add_distrib]
  ring

lemma blc_keyA (M : ℕ) : (1 - q ^ (M + 1)) * -blc_Ra q qi (M + 1) - -blc_Ra q qi M =
    q ^ (M + 1) * blc_h q M - qi ^ (M * (M + 1)) := by
  set U : ℕ → R := fun j ↦ qi ^ (j * (j + 1)) * blc_H q (M - j) (qi ^ j) with hU
  have r1 : blc_Ra q qi (M + 1) = ∑ j ∈ range (M + 1), U j :=
    sum_congr rfl fun j _ ↦ by rw [hU, show M + 1 - 1 - j = M - j by omega]
  have r2 : blc_Ra q qi M = ∑ j ∈ range M, (U j - q ^ (M + 1) * U (j + 1)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨r, rfl⟩ : ∃ r, M = j + 1 + r := ⟨M - j - 1, by have := mem_range.mp hj; omega⟩
    have hs := blc_H_succ hq r (qi ^ j)
    rw [← pow_succ] at hs
    simp only [hU, show j + 1 + r - 1 - j = r by omega, show j + 1 + r - j = r + 1 by omega,
      show j + 1 + r - (j + 1) = r by omega]
    linear_combination (-qi ^ (j * (j + 1))) * hs +
      (q ^ r * qi ^ (j * (j + 1)) * qi ^ j * blc_H q r (qi ^ (j + 1))) * blc_e hq (j + 2)
  have t := blc_tele U (q ^ (M + 1)) M
  rw [r1, r2]
  simp only [hU, Nat.sub_zero, Nat.sub_self, blc_H_zero, pow_zero, zero_mul, mul_one] at t
  rw [blc_h]
  linear_combination t

lemma blc_keyB (M : ℕ) : (1 - q ^ (M + 1)) * -blc_Rb q qi (M + 1) - -blc_Rb q qi M =
    q ^ (M + 1) * blc_h q (M + 1) - qi ^ ((M + 1) ^ 2) := by
  set W : ℕ → R := fun j ↦ qi ^ (j ^ 2) * blc_H q (M + 1 - j) (qi ^ j) with hW
  have r1 : blc_Rb q qi (M + 1) = ∑ j ∈ range (M + 1 + 1), W j := rfl
  have r2 : blc_Rb q qi M = ∑ j ∈ range (M + 1), (W j - q ^ (M + 1) * W (j + 1)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨r, rfl⟩ : ∃ r, M = j + r := ⟨M - j, by have := mem_range.mp hj; omega⟩
    have hs := blc_H_succ hq r (qi ^ j)
    rw [← pow_succ] at hs
    simp only [hW, show j + r - j = r by omega, show j + r + 1 - j = r + 1 by omega,
      show j + r + 1 - (j + 1) = r by omega]
    linear_combination (-qi ^ (j ^ 2)) * hs +
      (q ^ r * qi ^ (j ^ 2) * qi ^ j * blc_H q r (qi ^ (j + 1))) * blc_e hq (j + 1)
  have t := blc_tele W (q ^ (M + 1)) (M + 1)
  rw [r1, r2]
  simp only [hW, Nat.sub_zero, Nat.sub_self, blc_H_zero, pow_zero, mul_one] at t
  rw [blc_h]
  linear_combination t

/-- **v249 Theorem 273**: for every `M ≥ 0`,
(a) `Σ_{n<M} (q)_n(q^{n+1}h_n − q^{−n(n+1)}) = −(q)_M Σ_{j<M} q^{−j(j+1)}H_{M−1−j}(q^{−j})`;
(b) `Σ_{n=1}^{M} (q)_{n−1}(qⁿh_n − q^{−n²}) = 1 − (q)_M Σ_{j≤M} q^{−j²}H_{M−j}(q^{−j})`.

Scope: in any commutative ring `R` with `q, qi ∈ R`, `q·qi = 1` (`qi^n` for `q^{−n}`), which
contains `ℤ[q, q⁻¹]` (`q = T 1`, `qi = T (−1)`); in (b) the index is shifted, `n ↦ n + 1`.
Nothing of the statement is left out.

[formalises: v249 Theorem 273] -/
theorem theorem273 (M : ℕ) :
    ∑ n ∈ range M, (q; q)_n * (q ^ (n + 1) * blc_h q n - qi ^ (n * (n + 1))) =
      -((q; q)_M * blc_Ra q qi M) ∧
    ∑ n ∈ range M, (q; q)_n * (q ^ (n + 1) * blc_h q (n + 1) - qi ^ ((n + 1) ^ 2)) =
      1 - (q; q)_M * blc_Rb q qi M := by
  induction M with
  | zero => simp [blc_Ra, blc_Rb, blc_H_zero, qPochhammer_zero]
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2, qPochhammer_succ']
    exact ⟨by linear_combination -(q; q)_M * blc_keyA hq M,
      by linear_combination -(q; q)_M * blc_keyB hq M⟩

/-- `(q⁻¹; q⁻¹)_n = (−1)ⁿ q^{−n(n+1)/2} (q)_n`, with `n(n+1)/2 = C(n+1, 2)`. -/
lemma blc_poch_inv (n : ℕ) :
    (qi; qi)_n = (-1) ^ n * qi ^ ((n + 1).choose 2) * (q; q)_n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ih, Nat.choose_succ_succ' (n + 1),
      Nat.choose_one_right]
    linear_combination (-((-1) ^ n * qi ^ ((n + 1).choose 2) * (q; q)_n)) * blc_e hq (n + 1)

/-- The term of `F₁` at `1/q`: `(−1)ⁿ q^{−n(n+1)/2} (q⁻¹; q⁻¹)_n = q^{−n(n+1)} (q)_n`. -/
lemma blc_F1_term (n : ℕ) :
    (-1) ^ n * qi ^ ((n + 1).choose 2) * (qi; qi)_n = qi ^ (n * (n + 1)) * (q; q)_n := by
  rw [blc_poch_inv hq, ← blc_two_choose, two_mul, pow_add]
  linear_combination (qi ^ ((n + 1).choose 2) * qi ^ ((n + 1).choose 2) * (q; q)_n) *
    blc_neg_one_sq (R := R) n

/-- The term `n + 1` of `F₃` at `1/q`: `(−1)^{n+1} q^{−(n+1)(n+2)/2} (q⁻¹; q⁻¹)_n =
−q^{−(n+1)²} (q)_n`. -/
lemma blc_F3_term (n : ℕ) : (-1) ^ (n + 1) * qi ^ ((n + 2).choose 2) * (qi; qi)_n =
    -(qi ^ ((n + 1) ^ 2) * (q; q)_n) := by
  have hc : (n + 2).choose 2 + (n + 1).choose 2 = (n + 1) ^ 2 := by
    have := blc_two_choose n
    rw [Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]
    nlinarith
  rw [blc_poch_inv hq, ← hc, pow_add]
  linear_combination (-(qi ^ ((n + 2).choose 2) * qi ^ ((n + 1).choose 2) * (q; q)_n)) *
    blc_neg_one_sq (R := R) n

/-- The congruences of v249 Corollary 113 behind the Habiro-ring form: for `M ≤ L`,
`(q)_M` divides `Σ_{n<L} (q)_n(q^{n+1}h_n − q^{−n(n+1)})` and
`Σ_{n<L} (q)_n(q^{n+1}h_{n+1} − q^{−(n+1)²}) − 1`. -/
lemma blc_habiro {M L : ℕ} (hML : M ≤ L) :
    (q; q)_M ∣ ∑ n ∈ range L, (q; q)_n * (q ^ (n + 1) * blc_h q n - qi ^ (n * (n + 1))) ∧
    (q; q)_M ∣ ∑ n ∈ range L, (q; q)_n * (q ^ (n + 1) * blc_h q (n + 1) - qi ^ ((n + 1) ^ 2))
      - 1 := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hML
  have hd : ∀ x : ℕ, (q; q)_M ∣ (q; q)_(M + x) := fun x ↦ by
    rw [qPochhammer_add']; exact dvd_mul_right _ _
  obtain ⟨ha, hb⟩ := theorem273 hq M
  rw [sum_range_add, sum_range_add, ha, add_sub_right_comm, hb]
  refine ⟨dvd_add (by rw [dvd_neg]; exact dvd_mul_right _ _)
    (dvd_sum fun x _ ↦ (hd x).mul_right _), ?_⟩
  rw [sub_sub_cancel_left]
  exact dvd_add (by rw [dvd_neg]; exact dvd_mul_right _ _)
    (dvd_sum fun x _ ↦ (hd x).mul_right _)

/-! ## v250 Lemma P338 -/

omit hq in
lemma blc_S1_zero (M : ℕ) : blc_S1 q 0 M = 1 - (q; q)_M := by
  have : ∀ n ∈ range M, (q; q)_n * q ^ (n + 1) * qChoose q n 0 = (q; q)_n - (q; q)_(n + 1) :=
    fun n _ ↦ by rw [qPochhammer_succ', qChoose_zero]; ring
  rw [blc_S1, sum_congr rfl this, sum_range_sub', qPochhammer_zero]

lemma blc_pern (n k : ℕ) :
    (q; q)_(n + 1) * qi ^ (k + 1) * qChoose q (n + 1) (k + 1) -
      (q; q)_n * qi ^ (k + 1) * qChoose q n (k + 1) =
    (1 - q ^ (k + 1)) * qi ^ (2 * (k + 1)) * ((q; q)_n * q ^ (n + 1) * qChoose q n k) -
      (q; q)_n * q ^ (n + 1) * qChoose q n (k + 1) := by
  rw [qPochhammer_succ']
  rcases lt_or_ge n k with h | h
  · rw [qChoose_eq_zero_of_lt h, qChoose_eq_zero_of_lt (by omega),
      qChoose_eq_zero_of_lt (by omega)]
    ring
  obtain ⟨r, rfl⟩ := exists_add_of_le h
  have h1 : qChoose q (k + r + 1) (k + 1) = q ^ r * qChoose q (k + r) k +
      qChoose q (k + r) (k + 1) := by rw [qChoose_succ_succ', show k + r - k = r by omega]
  have h2 : qChoose q (k + r + 1) (k + 1) = qChoose q (k + r) k +
      q ^ (k + 1) * qChoose q (k + r) (k + 1) := qChoose_succ_succ
  set A := qChoose q (k + r) k
  set C := qChoose q (k + r) (k + 1)
  set P := (q; q)_(k + r)
  linear_combination (P * qi ^ (k + 1)) * h1 - (P * q ^ (k + r + 1) * qi ^ (k + 1)) * h2 +
    (P * (-q ^ r * qi ^ (k + 1) * A + q ^ (k + r + 1) * qi ^ (k + 1) * A -
      q ^ (k + r + 1) * C)) * blc_e hq (k + 1)

lemma blc_S1_succ (k M : ℕ) : blc_S1 q (k + 1) M =
    (1 - q ^ (k + 1)) * qi ^ (2 * (k + 1)) * blc_S1 q k M -
      (q; q)_M * qi ^ (k + 1) * qChoose q M (k + 1) := by
  have t := sum_range_sub (fun n ↦ (q; q)_n * qi ^ (k + 1) * qChoose q n (k + 1)) M
  simp only [blc_pern hq, qChoose_zero_succ, mul_zero, sub_zero] at t
  rw [sum_sub_distrib, ← mul_sum] at t
  rw [blc_S1, blc_S1]
  linear_combination -t

lemma blc_R1_succ (i M : ℕ) : blc_R1 q qi (i + 1) M =
    (1 - q ^ (i + 1)) * qi ^ (2 * (i + 1)) * blc_R1 q qi i M +
      qi ^ (i + 1) * qChoose q M (i + 1) := by
  rw [blc_R1, sum_range_succ, blc_R1, mul_sum, Nat.sub_self, qPochhammer_zero]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨t, rfl⟩ : ∃ t, i = j + t := ⟨i - j, by have := mem_range.mp hj; omega⟩
    rw [show j + t + 1 - j = t + 1 by omega, show j + t - j = t by omega, qPochhammer_succ']
    ring
  · linear_combination (qi ^ (i + 1) * qChoose q M (i + 1)) * blc_e hq ((i + 1) ^ 2)

lemma blc_S1_eq (i M : ℕ) :
    blc_S1 q i M = (q; q)_i * qi ^ (i * (i + 1)) - (q; q)_M * blc_R1 q qi i M := by
  induction i with
  | zero => simp [blc_S1_zero, blc_R1, qPochhammer_zero, qChoose_zero]
  | succ i ih =>
    rw [blc_S1_succ hq, ih, blc_R1_succ hq, qPochhammer_succ']
    ring

omit hq in
lemma blc_S2_eq_S1 (k M : ℕ) : blc_S2 q (k + 1) M = q ^ (k + 1) * blc_S1 q (k + 1) M +
    blc_S1 q k M := by
  simp only [blc_S2, blc_S1, qChoose_succ_succ, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ ↦ by ring

lemma blc_R2_eq (k M : ℕ) :
    blc_R2 q qi (k + 1) M = q ^ (k + 1) * blc_R1 q qi (k + 1) M + blc_R1 q qi k M := by
  have e1 : blc_R1 q qi (k + 1) M = ∑ j ∈ range (k + 1), (q ^ (j + 1); q)_(k + 1 - j) *
      qi ^ ((k + 1) * (k + 1 + 1)) * q ^ (j ^ 2) * qChoose q M j +
      qi ^ ((k + 1) * (k + 1 + 1)) * q ^ ((k + 1) ^ 2) * qChoose q M (k + 1) := by
    rw [blc_R1, sum_range_succ, Nat.sub_self, qPochhammer_zero, one_mul]
  have hl : q ^ (k + 1) * (qi ^ ((k + 1) * (k + 1 + 1)) * q ^ ((k + 1) ^ 2) *
      qChoose q M (k + 1)) = qChoose q M (k + 1) := by
    linear_combination (qChoose q M (k + 1)) * blc_e hq ((k + 1) * (k + 2))
  rw [e1, blc_R2, blc_R1, mul_add, hl, mul_sum, add_comm (qChoose q M (k + 1)), add_assoc,
    add_comm (qChoose q M (k + 1)), ← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨t, rfl⟩ : ∃ t, k = j + t := ⟨k - j, by have := mem_range.mp hj; omega⟩
  rw [show j + t + 1 - 1 - j = t by omega, show j + t + 1 - j = t + 1 by omega,
    show j + t - j = t by omega, qPochhammer_succ']
  set P := (q ^ (j + 1); q)_t * q ^ (j ^ 2) * qChoose q M j
  linear_combination (-(P * (qi ^ ((j + t) * (j + t + 1)) * qi ^ (j + t + 1) -
    qi ^ ((j + t) * (j + t + 1)) * ((q * qi) ^ (j + t + 1) + 1)))) * blc_e hq (j + t + 1)

/-- **v250 Lemma P338**: (1) `S₁(0, M) = 1 − (q)_M` and
`S₁(i, M) = (1 − qⁱ)q^{−2i}S₁(i − 1, M) − (q)_M q^{−i}[M; i]` for `i ≥ 1`;
(2) `S₁(i, M) = (q)_i q^{−i(i+1)} − (q)_M R₁(i, M)`;
(3) `S₂(i, M) = qⁱS₁(i, M) + S₁(i − 1, M) = (q)_{i−1}q^{−i²} − (q)_M R₂(i, M)` for `i ≥ 1`.

Scope: in any commutative ring with `q·qi = 1` (`qi^n` for `q^{−n}`), so in `ℤ[q, q⁻¹]`; `i` is
written `k + 1` where `i ≥ 1`; the bound `i ≤ M` is not needed (both sides are defined for all
`i`). The definitions are `blc_S1`, `blc_S2` (index `n ↦ n + 1`), `blc_R1`, `blc_R2`.

[formalises: v250 Lemma P338] -/
theorem lemmaP338 (M : ℕ) :
    (blc_S1 q 0 M = 1 - (q; q)_M ∧ ∀ k, blc_S1 q (k + 1) M =
      (1 - q ^ (k + 1)) * qi ^ (2 * (k + 1)) * blc_S1 q k M -
        (q; q)_M * qi ^ (k + 1) * qChoose q M (k + 1)) ∧
    (∀ i, blc_S1 q i M = (q; q)_i * qi ^ (i * (i + 1)) - (q; q)_M * blc_R1 q qi i M) ∧
    (∀ k, blc_S2 q (k + 1) M = q ^ (k + 1) * blc_S1 q (k + 1) M + blc_S1 q k M ∧
      blc_S2 q (k + 1) M = (q; q)_k * qi ^ ((k + 1) ^ 2) - (q; q)_M * blc_R2 q qi (k + 1) M) := by
  refine ⟨⟨blc_S1_zero M, fun k ↦ blc_S1_succ hq k M⟩, fun i ↦ blc_S1_eq hq i M,
    fun k ↦ ⟨blc_S2_eq_S1 k M, ?_⟩⟩
  rw [blc_S2_eq_S1, blc_S1_eq hq, blc_S1_eq hq, blc_R2_eq hq, qPochhammer_succ']
  set a := qi ^ (k * (k + 1))
  set b := qi ^ (k + 1)
  linear_combination ((q; q)_k * (a * b - a * ((q * qi) ^ (k + 1) + 1))) * blc_e hq (k + 1)

/-! ## v250 Theorem 274 -/

omit hq in
lemma blc_expand {M : ℕ} (f : ℕ → R) (x : R) (d : ℕ) :
    ∑ n ∈ range M, f n * blc_H q (n + d) x =
      ∑ i ∈ range (M + d), (∑ n ∈ range M, f n * qChoose q (n + d) i) * x ^ i := by
  simp only [sum_mul, blc_H, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  have := mem_range.mp hn
  refine (sum_subset (range_subset_range.2 (show n + d + 1 ≤ M + d by omega))
    fun i _ hi' ↦ ?_).trans (sum_congr rfl fun i _ ↦ by ring)
  rw [qChoose_eq_zero_of_lt (show n + d < i by simp at hi'; omega)]
  ring

/-- v250 Theorem 274 (1), first congruence. -/
lemma blc_274a (M : ℕ) (x : R) :
    ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * blc_H q n x =
      ∑ i ∈ range M, (q; q)_i * qi ^ (i * (i + 1)) * x ^ i -
        (q; q)_M * ∑ i ∈ range M, blc_R1 q qi i M * x ^ i := by
  have := blc_expand (q := q) (M := M) (fun n ↦ (q; q)_n * q ^ (n + 1)) x 0
  simp only [add_zero] at this
  rw [this, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← blc_S1, blc_S1_eq hq]
  ring

/-- v250 Theorem 274 (1), second congruence (`i ↦ i + 1` in the sums over `1 ≤ i ≤ M`). -/
lemma blc_274b (M : ℕ) (x : R) :
    ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * blc_H q (n + 1) x =
      1 + ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1) ^ 2) * x ^ (i + 1) -
        (q; q)_M * (1 + ∑ i ∈ range M, blc_R2 q qi (i + 1) M * x ^ (i + 1)) := by
  have := blc_expand (q := q) (M := M) (fun n ↦ (q; q)_n * q ^ (n + 1)) x 1
  rw [this, sum_range_succ']
  have h0 : ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * qChoose q (n + 1) 0 = 1 - (q; q)_M := by
    rw [← blc_S1_zero]; exact sum_congr rfl fun n _ ↦ by simp [qChoose_zero]
  have h1 : ∀ k, ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * qChoose q (n + 1) (k + 1) =
      (q; q)_k * qi ^ ((k + 1) ^ 2) - (q; q)_M * blc_R2 q qi (k + 1) M :=
    fun k ↦ ((lemmaP338 hq M).2.2 k).2
  have h2 : ∑ k ∈ range M, ((q; q)_k * qi ^ ((k + 1) ^ 2) - (q; q)_M * blc_R2 q qi (k + 1) M) *
      x ^ (k + 1) = ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1) ^ 2) * x ^ (i + 1) -
        (q; q)_M * ∑ i ∈ range M, blc_R2 q qi (i + 1) M * x ^ (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [h0, sum_congr rfl fun k _ ↦ by rw [h1 k], h2]
  ring

lemma blc_274c [IsDomain R] {M : ℕ} (hM : (q; q)_M ≠ 0) :
    ∑ i ∈ range M, blc_R1 q qi i M = blc_Ra q qi M ∧
      1 + ∑ i ∈ range M, blc_R2 q qi (i + 1) M = blc_Rb q qi M := by
  obtain ⟨ha, hb⟩ := theorem273 hq M
  have a := blc_274a hq M 1
  have b := blc_274b hq M 1
  simp only [one_pow, mul_one] at a b
  simp only [blc_h] at ha hb
  constructor
  · refine mul_left_cancel₀ hM ?_
    have : ∑ n ∈ range M, (q; q)_n * (q ^ (n + 1) * blc_H q n 1 - qi ^ (n * (n + 1))) =
        ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * blc_H q n 1 -
          ∑ n ∈ range M, (q; q)_n * qi ^ (n * (n + 1)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ ↦ by ring
    linear_combination this - ha + a
  · refine mul_left_cancel₀ hM ?_
    have : ∑ n ∈ range M, (q; q)_n * (q ^ (n + 1) * blc_H q (n + 1) 1 - qi ^ ((n + 1) ^ 2)) =
        ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * blc_H q (n + 1) 1 -
          ∑ n ∈ range M, (q; q)_n * qi ^ ((n + 1) ^ 2) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ ↦ by ring
    linear_combination this - hb + b

end unit

open LaurentPolynomial in
lemma blc_TT : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; simp

open LaurentPolynomial in
lemma blc_poch_T_ne (M : ℕ) : ((T 1 : LaurentPolynomial ℤ); T 1)_M ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _
  rw [T_pow, ← T_add, sub_ne_zero, ← T_zero]
  intro h
  have := congrArg degree h
  rw [degree_T, degree_T] at this
  have : (0 : ℤ) = 1 + (i : ℤ) * 1 := by exact_mod_cast this
  omega

/-- **v250 Theorem 274**: (1) for every `M`, in `ℤ[q, q⁻¹, x]`,
`Σ_{n<M} (q)_n q^{n+1}H_n(x) = Σ_{i<M} (q)_i q^{−i(i+1)}xⁱ − (q)_M Σ_{i<M} R₁(i, M)xⁱ` and
`Σ_{n=1}^{M} (q)_{n−1}qⁿH_n(x) = 1 + Σ_{i=1}^{M} (q)_{i−1}q^{−i²}xⁱ − (q)_M(1 + Σ_{i=1}^{M}
R₂(i, M)xⁱ)`; (2) the quotient identities `Σ_{i<M} R₁(i, M) = Σ_{j<M} q^{−j(j+1)}H_{M−1−j}(q^{−j})`
and `1 + Σ_{i=1}^{M} R₂(i, M) = Σ_{j≤M} q^{−j²}H_{M−j}(q^{−j})` in `ℤ[q, q⁻¹]`.

Scope: (1) in every commutative ring with `q·qi = 1` and any `x` (so in `ℤ[q, q⁻¹][x]`), the
sums over `1 ≤ n, i ≤ M` shifted by one; (2) in `ℤ[T, T⁻¹]` with `q = T 1` (from `(q)_M ≠ 0`; the
same holds in every domain, `blc_274c`). The specialisation `x = 1` to v249 Theorem 273 and
Corollary 113 is `theorem273`, `corollary113`.

[formalises: v250 Theorem 274] -/
theorem theorem274 :
    (∀ (R : Type) [CommRing R] (q qi x : R), q * qi = 1 → ∀ M : ℕ,
      ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * blc_H q n x =
        ∑ i ∈ range M, (q; q)_i * qi ^ (i * (i + 1)) * x ^ i -
          (q; q)_M * ∑ i ∈ range M, blc_R1 q qi i M * x ^ i ∧
      ∑ n ∈ range M, (q; q)_n * q ^ (n + 1) * blc_H q (n + 1) x =
        1 + ∑ i ∈ range M, (q; q)_i * qi ^ ((i + 1) ^ 2) * x ^ (i + 1) -
          (q; q)_M * (1 + ∑ i ∈ range M, blc_R2 q qi (i + 1) M * x ^ (i + 1))) ∧
    ∀ M : ℕ, ∑ i ∈ range M, blc_R1 (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
        (LaurentPolynomial.T (-1)) i M =
        blc_Ra (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) M ∧
      1 + ∑ i ∈ range M, blc_R2 (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
        (LaurentPolynomial.T (-1)) (i + 1) M =
        blc_Rb (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) M :=
  ⟨fun _ _ _ _ x hq M ↦ ⟨blc_274a hq M x, blc_274b hq M x⟩,
    fun M ↦ blc_274c blc_TT (blc_poch_T_ne M)⟩

section field

variable {F : Type*} [Field F]

/-- The terminating single sum `P₁(ζ) = −½ Σ_n (ζ)_n ζ^{n+1} h_n(ζ)`, the terms `n < L`. -/
noncomputable def blc_P1 (ζ : F) (L : ℕ) : F :=
  -(1 / 2) * ∑ n ∈ range L, (ζ; ζ)_n * ζ ^ (n + 1) * blc_h ζ n

/-- The terminating single sum `P₃(ζ) = ½(1 − Σ_{n ≥ 1} (ζ)_{n−1} ζⁿ h_n(ζ))`, the terms
`1 ≤ n ≤ L`, written with `n ↦ n + 1`. -/
noncomputable def blc_P3 (ζ : F) (L : ℕ) : F :=
  1 / 2 * (1 - ∑ n ∈ range L, (ζ; ζ)_n * ζ ^ (n + 1) * blc_h ζ (n + 1))

/-- **v249 Corollary 113** (paper Theorem 1.5): at every root of unity `ζ` (`ζ^N = 1`, `N ≥ 1`),
`F₁(ζ⁻¹) = −2P₁(ζ)` and `F₃(ζ⁻¹) = 2P₃(ζ)`, where all four sums terminate: their truncations at
any `L ≥ N` agree with those at `N`. Equivalently, in the Habiro ring, the congruences: for every
`M ≤ L`, `(q)_M` divides `Σ_{n<L} (q)_n(q^{n+1}h_n − q^{−n(n+1)})` and
`Σ_{n=1}^{L} (q)_{n−1}(qⁿh_n − q^{−n²}) − 1` in `ℤ[q, q⁻¹]`.

Scope: the values at `ζ` in any field `F` with `2 ≠ 0` (e.g. `ℂ`), as sums of the terms `n < L`
(resp. `1 ≤ n ≤ L`) for any `L ≥ N`; `ζ` need not be primitive. The Habiro ring itself is not
defined: its equalities are stated as these congruences modulo every `(q)_M`, in `ℤ[T, T⁻¹]`.

[formalises: v249 Corollary 113] -/
theorem corollary113 :
    (∀ (ζ : F) (N : ℕ), 0 < N → ζ ^ N = 1 → (2 : F) ≠ 0 → ∀ L, N ≤ L →
      (blc_F1 ζ⁻¹ L = -2 * blc_P1 ζ L ∧ blc_F3 ζ⁻¹ L = 2 * blc_P3 ζ L) ∧
      (blc_F1 ζ⁻¹ L = blc_F1 ζ⁻¹ N ∧ blc_F3 ζ⁻¹ L = blc_F3 ζ⁻¹ N ∧
        blc_P1 ζ L = blc_P1 ζ N ∧ blc_P3 ζ L = blc_P3 ζ N)) ∧
    ∀ M L : ℕ, M ≤ L →
      let q : LaurentPolynomial ℤ := LaurentPolynomial.T 1
      let qi : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
      (q; q)_M ∣ ∑ n ∈ range L, (q; q)_n * (q ^ (n + 1) * blc_h q n - qi ^ (n * (n + 1))) ∧
      (q; q)_M ∣ ∑ n ∈ range L, (q; q)_n * (q ^ (n + 1) * blc_h q (n + 1) - qi ^ ((n + 1) ^ 2))
        - 1 := by
  refine ⟨fun ζ N hN hζ h2 L hL ↦ ?_, fun M L hML ↦ blc_habiro blc_TT hML⟩
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hζ; exact zero_ne_one hζ
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  have hζi : ζ⁻¹ ^ N = 1 := by rw [inv_pow, hζ, inv_one]
  have z1 : ∀ n, N ≤ n → (ζ; ζ)_n = 0 := fun n hn ↦ blc_poch_root hN hζ hn
  have z2 : ∀ n, N ≤ n → (ζ⁻¹; ζ⁻¹)_n = 0 := fun n hn ↦ blc_poch_root hN hζi hn
  refine ⟨?_, ?_⟩
  · obtain ⟨ha, hb⟩ := theorem273 hq L
    rw [z1 L hL, zero_mul, neg_zero] at ha
    rw [z1 L hL, zero_mul, sub_zero] at hb
    have ea : ∑ n ∈ range L, (ζ; ζ)_n * (ζ ^ (n + 1) * blc_h ζ n - ζ⁻¹ ^ (n * (n + 1))) =
        ∑ n ∈ range L, (ζ; ζ)_n * ζ ^ (n + 1) * blc_h ζ n -
          ∑ n ∈ range L, ζ⁻¹ ^ (n * (n + 1)) * (ζ; ζ)_n := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ ↦ by ring
    have eb : ∑ n ∈ range L, (ζ; ζ)_n * (ζ ^ (n + 1) * blc_h ζ (n + 1) - ζ⁻¹ ^ ((n + 1) ^ 2)) =
        ∑ n ∈ range L, (ζ; ζ)_n * ζ ^ (n + 1) * blc_h ζ (n + 1) -
          ∑ n ∈ range L, ζ⁻¹ ^ ((n + 1) ^ 2) * (ζ; ζ)_n := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ ↦ by ring
    rw [ea] at ha
    rw [eb] at hb
    constructor
    · rw [blc_F1, sum_congr rfl fun n _ ↦ blc_F1_term hq n, blc_P1, ← mul_assoc, neg_mul_neg,
        mul_one_div_cancel h2, one_mul]
      linear_combination -ha
    · rw [blc_F3, sum_congr rfl fun n _ ↦ blc_F3_term hq n, blc_P3, sum_neg_distrib,
        ← mul_assoc, mul_one_div_cancel h2, one_mul]
      linear_combination hb
  · refine ⟨blc_sum_stable _ (fun n hn ↦ by rw [z2 n hn, mul_zero]) hL,
      blc_sum_stable _ (fun n hn ↦ by rw [z2 n hn, mul_zero]) hL, ?_, ?_⟩
    · rw [blc_P1, blc_P1, blc_sum_stable _ (fun n hn ↦ by rw [z1 n hn, zero_mul, zero_mul]) hL]
    · rw [blc_P3, blc_P3, blc_sum_stable _ (fun n hn ↦ by rw [z1 n hn, zero_mul, zero_mul]) hL]

end field

end MockTheta.BlrRoots
