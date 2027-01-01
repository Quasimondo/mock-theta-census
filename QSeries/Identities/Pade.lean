module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
# Explicit Padé approximants of `F_c(z; Q) = Σ zⁿ/(c; Q)_n`, in every commutative ring

For `M ≥ 0` let
`e_j = (−1)ʲ Q^{C(j,2)} [M; j]_Q (c; Q)_{2M−j}` and
`p_m = Σ_{j ≤ m} (−1)ʲ Q^{C(j,2)} [M; j]_Q (cQ^{m−j}; Q)_{2M−m}`, and
`Q_M(z) = Σ_{j ≤ M} e_j zʲ`, `P_M(z) = Σ_{m ≤ M} p_m zᵐ` (`padeDenom`, `padeNum`). Then
`Q_M(z) F_c(z; Q) − P_M(z) = Σ_{m ≥ 2M+1} r_m zᵐ` with the closed form
`r_m (c; Q)_m = (−1)ᴹ cᴹ Q^{M(3M−1)/2} (Q^{m−2M}; Q)_M (c; Q)_M`
(`coeff_padeDenomSeries_mul_sub`), so `P_M/Q_M` is the `[M/M]` Padé approximant of `F_c`. The
key identity is `padeRem_eq` (the coefficient of `zᵐ` in `Q_M F_c`, times `(c; Q)_m`, vanishes
for `M < m ≤ 2M`); its proof is q-Chu–Vandermonde through Rothe's identity, with every step in a
commutative ring. All of it is stated with the Pochhammer symbols multiplied through, so no
division is needed; `F_c` itself is the formal power series `Σ u_n zⁿ` for given inverses
`u_n` of `(c; Q)_n` (`fineSeries`).

Also here:
* `rothe_homogeneous`, the homogeneous Rothe identity
  `∏_{i<n} (w − xⁱ y) = Σ_k (−1)ᵏ x^{C(k,2)} [n; k]_x yᵏ w^{n−k}`
  (the case `w = 1` is RogersRamanujan's `qPochhammer_eq_sum_qChoose`);
* the q-difference equation `(1 − z) F_{aQ}(z) = (1 − a) + a F_{aQ}(Qz)` (`fineSeries_qDiff`)
  and its `k`-fold iteration `aᵏ F_{aQ}(Qᵏz) = U_k(z) + (z; Q)_k F_{aQ}(z)` (`fineSeries_iter`).

`qPochShift a Q k n = ∏_{i<n} (1 − a Q^{k+i})` is `(aQᵏ; Q)_n` (`qPochShift_eq`).

The approximants are those used for the irrationality of `f(1/b)`, `ω(1/b)`, `χ(1/b)`, `ρ(1/b)`
in the mock theta census (Lemma 5.1 (b) of the paper on irrationality exponents). For the
classical background see W. Van Assche, *Little q-Legendre polynomials and irrationality of
certain Lambert series*, Ramanujan J. 5 (2001), and Gasper–Rahman, *Basic Hypergeometric
Series*, §1 (Rothe's identity, (1.3.14)).
-/

@[expose] public section

open Finset

namespace QSeries.Identities

variable {R : Type*} [CommRing R]

/-- `qPochShift a Q k n = ∏_{i<n} (1 − a Q^{k+i})`, i.e. `(aQᵏ; Q)_n` (`qPochShift_eq`). -/
def qPochShift (a Q : R) (k n : ℕ) : R := ∏ i ∈ range n, (1 - a * Q ^ (k + i))

open scoped QTheory in
theorem qPochShift_eq (a Q : R) (k n : ℕ) : qPochShift a Q k n = (a * Q ^ k; Q)_n := by
  simp only [qPochShift, qPochhammer, pow_add, mul_assoc]

@[simp] theorem qPochShift_zero (a Q : R) (k : ℕ) : qPochShift a Q k 0 = 1 := by
  simp [qPochShift]

theorem qPochShift_succ (a Q : R) (k n : ℕ) :
    qPochShift a Q k (n + 1) = qPochShift a Q k n * (1 - a * Q ^ (k + n)) := by
  simp [qPochShift, prod_range_succ]

theorem qPochShift_add (a Q : R) (k n l : ℕ) :
    qPochShift a Q k (n + l) = qPochShift a Q k n * qPochShift a Q (k + n) l := by
  simp [qPochShift, prod_range_add, add_assoc]

private lemma pd_qbin_zero_right (x : R) (n : ℕ) : qChoose x n 0 = 1 := qChoose_zero

private lemma pd_qbin_succ_succ (x : R) (n k : ℕ) :
    qChoose x (n + 1) (k + 1) = qChoose x n k + x ^ (k + 1) * qChoose x n (k + 1) :=
  qChoose_succ_succ

private lemma pd_qbin_eq_zero_of_lt (x : R) {n k : ℕ} (h : n < k) : qChoose x n k = 0 :=
  qChoose_eq_zero_of_lt h

private lemma pd_qbin_mul_qbin (x : R) {M k j : ℕ} (hk : k ≤ j) (_hj : j ≤ M) :
    qChoose x M k * qChoose x (M - k) (j - k) = qChoose x M j * qChoose x j k :=
  (qChoose_mul x hk).symm

omit [CommRing R] in
private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

omit [CommRing R] in
private lemma choose_two_add (m l : ℕ) : (m + l).choose 2 = m.choose 2 + m * l + l.choose 2 := by
  induction l with
  | zero => simp
  | succ l ih => rw [← add_assoc, choose_two_succ, ih, choose_two_succ]; ring

/-- `e_j = (−1)^j [M; j]_Q Q^{C(j,2)} (c; Q)_{2M−j}`. -/
def padeDenomCoeff (Q c : R) (M j : ℕ) : R :=
  (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j * qPochShift c Q 0 (2 * M - j)

/-- `p_m = Σ_{j ≤ m} (−1)^j [M; j]_Q Q^{C(j,2)} (cQ^{m−j}; Q)_{2M−m}`. -/
def padeNumCoeff (Q c : R) (M m : ℕ) : R :=
  ∑ j ∈ range (m + 1), (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j *
    qPochShift c Q (m - j) (2 * M - m)

/-- `Σ_{j ≤ M} e_j (cQ^{m−j}; Q)_j`: `(c; Q)_m` times the coefficient of `z^m` in
`Q_M(z) F_c(z; Q)` (`m ≥ M`). -/
def padeRem (Q c : R) (M m : ℕ) : R :=
  ∑ j ∈ range (M + 1), padeDenomCoeff Q c M j * qPochShift c Q (m - j) j

/-- `Q_M(z) = Σ_{j ≤ M} e_j z^j`. -/
def padeDenom (Q c : R) (M : ℕ) (z : R) : R := ∑ j ∈ range (M + 1), padeDenomCoeff Q c M j * z ^ j

/-- `P_M(z) = Σ_{m ≤ M} p_m z^m`. -/
def padeNum (Q c : R) (M : ℕ) (z : R) : R := ∑ m ∈ range (M + 1), padeNumCoeff Q c M m * z ^ m

/-- `W_k = a^k` (`a = c/Q`). -/
def fineIterW (a : R) (k : ℕ) : R := a ^ k

/-- `U_{i+1} = −(1 − a) W_i + (1 − Qⁱ z) U_i`. -/
def fineIterU (Q a z : R) : ℕ → R
  | 0 => 0
  | i + 1 => -(1 - a) * fineIterW a i + (1 - Q ^ i * z) * fineIterU Q a z i

/-- `V_k = (z; Q)_k`. -/
def fineIterV (Q z : R) (k : ℕ) : R := qPochShift z Q 0 k



/-- **Rothe's identity** (the finite `q`-binomial theorem). -/
private theorem pd_rothe (x : R) : ∀ (n : ℕ) (y : R), ∏ i ∈ range n, (1 - x ^ i * y) =
    ∑ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qChoose x n k * y ^ k
  | 0, y => by simp
  | n + 1, y => by
    rw [prod_range_succ', pow_zero, one_mul]
    have h : ∀ i, 1 - x ^ (i + 1) * y = 1 - x ^ i * (x * y) := fun i ↦ by ring
    simp_rw [h]; rw [pd_rothe x n (x * y)]
    set u : ℕ → R := fun k ↦ (-1) ^ k * x ^ ((k + 1).choose 2) * qChoose x n k * y ^ k with hu
    set v : ℕ → R := fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qChoose x n k *
      y ^ (k + 1) with hv
    have hL : ∀ k, (-1) ^ k * x ^ (k.choose 2) * qChoose x n k * (x * y) ^ k * (1 - y) =
        u k + v k := by
      intro k; simp only [u, v]; rw [choose_two_succ, pow_add, mul_pow]; ring
    have hR : ∀ k, (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qChoose x (n + 1) (k + 1) *
        y ^ (k + 1) = v k + u (k + 1) := by
      intro k; simp only [u, v]
      rw [pd_qbin_succ_succ, choose_two_succ (k + 1), pow_add x _ (k + 1)]
      ring
    rw [sum_mul]; simp_rw [hL]
    rw [sum_range_succ' _ (n + 1)]; simp_rw [hR]
    rw [sum_add_distrib, sum_add_distrib, sum_range_succ' u, sum_range_succ (fun k ↦ u (k + 1)) n]
    have hu0 : u (n + 1) = 0 := by
      simp only [u]; rw [pd_qbin_eq_zero_of_lt x (by omega : n < n + 1)]; ring
    rw [hu0]; simp [u]; ring



/-- Homogeneous Rothe identity. -/
theorem rothe_homogeneous (x w : R) : ∀ (n : ℕ) (y : R), ∏ i ∈ range n, (w - x ^ i * y) =
    ∑ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qChoose x n k * y ^ k * w ^ (n - k)
  | 0, y => by simp
  | n + 1, y => by
    rw [prod_range_succ', pow_zero, one_mul]
    have h : ∀ i, w - x ^ (i + 1) * y = w - x ^ i * (x * y) := fun i ↦ by ring
    simp_rw [h]; rw [rothe_homogeneous x w n (x * y)]
    set u : ℕ → R := fun k ↦ (-1) ^ k * x ^ ((k + 1).choose 2) * qChoose x n k * y ^ k *
      w ^ (n + 1 - k) with hu
    set v : ℕ → R := fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qChoose x n k *
      y ^ (k + 1) * w ^ (n - k) with hv
    have hL : ∀ k ∈ range (n + 1), (-1) ^ k * x ^ (k.choose 2) * qChoose x n k * (x * y) ^ k *
        w ^ (n - k) * (w - y) = u k + v k := by
      intro k hk
      have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [u, v]
      rw [choose_two_succ, show n + 1 - k = (n - k) + 1 by omega, pow_add, mul_pow]; ring
    have hR : ∀ k, (-1) ^ (k + 1) * x ^ ((k + 1).choose 2) * qChoose x (n + 1) (k + 1) *
        y ^ (k + 1) * w ^ (n + 1 - (k + 1)) = v k + u (k + 1) := by
      intro k; simp only [u, v]
      rw [pd_qbin_succ_succ, choose_two_succ (k + 1), pow_add x _ (k + 1),
        show n + 1 - (k + 1) = n - k by omega]
      ring
    rw [sum_mul, sum_congr rfl hL]
    rw [sum_range_succ' _ (n + 1)]; simp_rw [hR]
    rw [sum_add_distrib, sum_add_distrib, sum_range_succ' u, sum_range_succ (fun k ↦ u (k + 1)) n]
    have hu0 : u (n + 1) = 0 := by
      simp only [u]; rw [pd_qbin_eq_zero_of_lt x (by omega : n < n + 1)]; ring
    rw [hu0]; simp [u]; ring

private lemma pd_rothe_shift (Q u : R) (k L : ℕ) : qPochShift u Q k L =
    ∑ r ∈ range (L + 1), (-1) ^ r * Q ^ (r.choose 2) * qChoose Q L r * (u * Q ^ k) ^ r := by
  rw [← pd_rothe Q L (u * Q ^ k), qPochShift]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_add]; ring



/-- `Σ_{j ≤ N} (−1)^j Q^{C(j,2)} [N; j] (xQ^k; Q)_{N−j} = (−1)^N Q^{C(N,2)} (xQ^k)^N`. -/
private lemma pd_inv (Q x : R) (k : ℕ) : ∀ N : ℕ,
    ∑ j ∈ range (N + 1), (-1) ^ j * Q ^ (j.choose 2) * qChoose Q N j * qPochShift x Q k (N - j) =
      (-1) ^ N * Q ^ (N.choose 2) * (x * Q ^ k) ^ N
  | 0 => by simp [qPochShift]
  | N + 1 => by
    have ih := pd_inv Q x k N
    set A : ℕ → R := fun n ↦ qPochShift x Q k n with hA
    set f : ℕ → R := fun j ↦ (-1) ^ j * Q ^ (j.choose 2) * qChoose Q N j * A (N - j) with hf
    set g : ℕ → R := fun j ↦ (-1) ^ j * Q ^ (j.choose 2) * Q ^ j * qChoose Q N j * A (N + 1 - j)
      with hg
    have h1 : ∑ j ∈ range (N + 1 + 1), (-1) ^ j * Q ^ (j.choose 2) * qChoose Q (N + 1) j *
        A (N + 1 - j) = ∑ j ∈ range (N + 1 + 1), g j - ∑ j ∈ range (N + 1), Q ^ j * f j := by
      rw [sum_range_succ' _ (N + 1), sum_range_succ' g (N + 1)]
      simp only [hg, hf, pd_qbin_succ_succ, choose_two_succ, pd_qbin_zero_right, pow_zero,
        Nat.choose_zero_succ, Nat.sub_zero, one_mul]
      rw [add_sub_right_comm, add_left_inj, eq_sub_iff_add_eq, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show N + 1 - (i + 1) = N - i by omega]
      ring
    have h2 : g (N + 1) = 0 := by simp [hg]
    have h3 : ∀ j ∈ range (N + 1), g j - Q ^ j * f j = -(x * Q ^ (k + N)) * f j := by
      intro j hj
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hs : A (N + 1 - j) = A (N - j) * (1 - x * Q ^ (k + (N - j))) := by
        simp only [hA]
        rw [show N + 1 - j = (N - j) + 1 by omega, qPochShift_succ]
      have hp : Q ^ j * Q ^ (k + (N - j)) = Q ^ (k + N) := by
        rw [← pow_add]; congr 1; omega
      simp only [hg, hf]
      rw [hs]
      linear_combination -((-1) ^ j * Q ^ (j.choose 2) * qChoose Q N j * A (N - j) * x) * hp
    rw [h1, sum_range_succ g (N + 1), h2, add_zero, ← sum_sub_distrib, sum_congr rfl h3,
      ← mul_sum, ih, choose_two_succ]
    ring

private lemma pd_exp {b j m : ℕ} (h : b + j ≤ m) :
    (b + j).choose 2 + (m - (b + j)) * b = b.choose 2 + j.choose 2 + (m - b) * b := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b + j + s - (b + j) = s by omega, show b + j + s - b = j + s by omega, choose_two_add]
  ring

/-- The term of `T` at `j = b + j'`, after Rothe's expansion of `(cQ^{m−j}; Q)_j`. -/
private lemma pd_term (Q c : R) {M m b j : ℕ} (h1 : b + j ≤ M) (h2 : M ≤ m) :
    (-1) ^ (b + j) * Q ^ ((b + j).choose 2) * qChoose Q M (b + j) * qPochShift c Q M (M - (b + j)) *
      ((-1) ^ b * Q ^ (b.choose 2) * qChoose Q (b + j) b * (c * Q ^ (m - (b + j))) ^ b) =
    (Q ^ (b.choose 2) * qChoose Q M b * c ^ b * Q ^ (b.choose 2 + (m - b) * b)) *
      ((-1) ^ j * Q ^ (j.choose 2) * qChoose Q (M - b) j * qPochShift c Q M (M - b - j)) := by
  have e1 := pd_qbin_mul_qbin Q (M := M) (k := b) (j := b + j) (by omega) h1
  rw [show b + j - b = j by omega] at e1
  have e2 : Q ^ ((b + j).choose 2) * Q ^ ((m - (b + j)) * b) =
      Q ^ (b.choose 2) * Q ^ (j.choose 2) * Q ^ ((m - b) * b) := by
    rw [← pow_add, ← pow_add, ← pow_add, pd_exp (by omega)]
  have hs : ((-1 : R) ^ b) * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [show M - (b + j) = M - b - j by omega, mul_pow, ← pow_mul]
  set A := qPochShift c Q M (M - b - j)
  linear_combination (-1) ^ j * Q ^ (b.choose 2) * c ^ b * A * (-1) ^ b * (-1) ^ b *
      (Q ^ ((b + j).choose 2) * Q ^ ((m - (b + j)) * b)) * e1.symm +
    (-1) ^ j * Q ^ (b.choose 2) * c ^ b * A * (-1) ^ b * (-1) ^ b *
      (qChoose Q M b * qChoose Q (M - b) j) * e2 +
    (-1) ^ j * Q ^ (b.choose 2) * c ^ b * A * Q ^ (b.choose 2) * Q ^ (j.choose 2) *
      Q ^ ((m - b) * b) * (qChoose Q M b * qChoose Q (M - b) j) * hs

/-- `T = Σ_b (Q^{C(b,2)} [M; b] c^b Q^{C(b,2)+(m−b)b}) ((−1)^{M−b} Q^{C(M−b,2)} (cQ^M)^{M−b})`. -/
private lemma pd_T (Q c : R) {M m : ℕ} (hm : M ≤ m) :
    ∑ j ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j * qPochShift c Q M (M - j) *
      qPochShift c Q (m - j) j =
    ∑ b ∈ range (M + 1),
      (Q ^ (b.choose 2) * qChoose Q M b * c ^ b * Q ^ (b.choose 2 + (m - b) * b)) *
      ((-1) ^ (M - b) * Q ^ ((M - b).choose 2) * (c * Q ^ M) ^ (M - b)) := by
  have step1 : ∀ j ∈ range (M + 1),
      (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j * qPochShift c Q M (M - j) *
        qPochShift c Q (m - j) j =
      ∑ b ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j * qPochShift c Q M (M - j) *
        ((-1) ^ b * Q ^ (b.choose 2) * qChoose Q j b * (c * Q ^ (m - j)) ^ b) := by
    intro j hj
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [pd_rothe_shift Q c (m - j) j, mul_sum]
    apply sum_subset (range_mono (by omega : j + 1 ≤ M + 1))
    intro b _ hb
    rw [pd_qbin_eq_zero_of_lt Q (n := j) (k := b) (by simpa using hb)]
    ring
  rw [sum_congr rfl step1, sum_comm]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb' := Nat.lt_succ_iff.1 (mem_range.1 hb)
  rw [show M + 1 = b + (M - b + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
  · rw [← pd_inv Q c M (M - b), mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [pd_term Q c (by omega) hm, show M - b - j = M - b - j from rfl]
  · intro j hj
    rw [pd_qbin_eq_zero_of_lt Q (mem_range.1 hj)]
    ring

private lemma pd_sign (b : ℕ) : ((-1 : R) ^ b) * (-1) ^ b = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- The summand of `pd_T` for `m = 2M + s + 1`, as a Rothe term in `Q^{s+1}`. -/
private lemma pd_big (Q c : R) {M b s : ℕ} (hb : b ≤ M) :
    (Q ^ (b.choose 2) * qChoose Q M b * c ^ b *
      Q ^ (b.choose 2 + (2 * M + s + 1 - b) * b)) *
      ((-1) ^ (M - b) * Q ^ ((M - b).choose 2) * (c * Q ^ M) ^ (M - b)) =
    (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) *
      ((-1) ^ b * Q ^ (b.choose 2) * qChoose Q M b * (Q ^ (s + 1)) ^ b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [show b + d - b = d by omega]
  have hQ : Q ^ (b.choose 2) * Q ^ (b.choose 2 + (2 * (b + d) + s + 1 - b) * b) *
      Q ^ (d.choose 2) * Q ^ ((b + d) * d) =
      Q ^ ((b + d).choose 2 + (b + d) ^ 2) * Q ^ (b.choose 2) * Q ^ ((s + 1) * b) := by
    simp only [← pow_add]
    congr 1
    rw [show 2 * (b + d) + s + 1 - b = b + 2 * d + s + 1 by omega, choose_two_add]
    ring
  have hs := pd_sign (R := R) b
  rw [mul_pow, ← pow_mul, ← pow_mul]
  linear_combination qChoose Q (b + d) b * c ^ (b + d) * (-1) ^ d * hQ -
    qChoose Q (b + d) b * c ^ (b + d) * (-1) ^ d *
      (Q ^ ((b + d).choose 2 + (b + d) ^ 2) * Q ^ (b.choose 2) * Q ^ ((s + 1) * b)) * hs

/-- The summand of `pd_T` for `m = M + u` (`u ≤ M`), as a homogeneous Rothe term. -/
private lemma pd_small (Q c : R) {M b u : ℕ} (hb : b ≤ M) (hu : u ≤ M) :
    (Q ^ (b.choose 2) * qChoose Q M b * c ^ b * Q ^ (b.choose 2 + (M + u - b) * b)) *
      ((-1) ^ (M - b) * Q ^ ((M - b).choose 2) * (c * Q ^ M) ^ (M - b)) =
    (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M * u) *
      ((-1) ^ b * Q ^ (b.choose 2) * qChoose Q M b * 1 ^ b * (Q ^ (M - u)) ^ (M - b)) := by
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
  have hs := pd_sign (R := R) b
  rw [mul_pow, ← pow_mul, ← pow_mul, one_pow, mul_one]
  linear_combination qChoose Q (b + d) b * c ^ (b + d) * (-1) ^ d * hQ -
    qChoose Q (b + d) b * c ^ (b + d) * (-1) ^ d *
      (Q ^ ((b + d).choose 2 + (b + d) * u) * Q ^ (b.choose 2) * Q ^ (r * d)) * hs

/-- **The remainder of the Padé approximants**: for `m > M`, `(c; Q)_m` times the coefficient of
`z^m` in `Q_M(z) F_c(z; Q)` is `0` for `M < m ≤ 2M` and
`(−1)^M c^M Q^{M(3M−1)/2} (Q^{m−2M}; Q)_M (c; Q)_M` for `m ≥ 2M + 1`, in every commutative ring
(`M(3M−1)/2 = C(M,2) + M²`). This is `r_m^full = (−1)^M c^M Q^{M(3M−1)/2}
(Q^{m−2M}; Q)_M/(cQ^M; Q)_{m−M}` multiplied by `(c; Q)_m = (c; Q)_M (cQ^M; Q)_{m−M}`. -/
theorem padeRem_eq (Q c : R) {M m : ℕ} (hm : M < m) :
    padeRem Q c M m = if m ≤ 2 * M then 0 else
      (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) * qPochShift Q Q (m - 2 * M - 1) M *
        qPochShift c Q 0 M := by
  have h1 : padeRem Q c M m = qPochShift c Q 0 M *
      ∑ j ∈ range (M + 1), (-1) ^ j * Q ^ (j.choose 2) *
      qChoose Q M j * qPochShift c Q M (M - j) * qPochShift c Q (m - j) j := by
    rw [padeRem, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [padeDenomCoeff, show 2 * M - j = M + (M - j) by omega, qPochShift_add, zero_add]
    ring
  rw [h1, pd_T Q c hm.le]
  split_ifs with h2
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    rw [sum_congr rfl fun b hb ↦ pd_small Q c (Nat.lt_succ_iff.1 (mem_range.1 hb))
      (by omega : u ≤ M), ← mul_sum]
    have h3 := rothe_homogeneous Q (Q ^ (M - u)) M 1
    simp only [mul_one] at h3
    rw [← h3, prod_eq_zero (i := M - u) (mem_range.2 (by omega)) (by simp)]
    ring
  · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * M + s + 1 := ⟨m - 2 * M - 1, by omega⟩
    rw [sum_congr rfl fun b hb ↦ pd_big Q c (Nat.lt_succ_iff.1 (mem_range.1 hb)),
      ← mul_sum, ← pd_rothe Q M (Q ^ (s + 1))]
    have h4 : ∏ i ∈ range M, (1 - Q ^ i * Q ^ (s + 1)) =
        qPochShift Q Q (2 * M + s + 1 - 2 * M - 1) M := by
      rw [show 2 * M + s + 1 - 2 * M - 1 = s by omega, qPochShift]
      refine prod_congr rfl fun i _ ↦ ?_
      ring
    rw [h4]
    ring

/-- For `j ≤ m ≤ M`, `e_j = (−1)^j [M; j]_Q Q^{C(j,2)} (c; Q)_{m−j} (cQ^{m−j}; Q)_{2M−m}`: so
`Σ_{j ≤ m} e_j/(c; Q)_{m−j} = p_m`. -/
lemma padeDenomCoeff_split (Q c : R) {M j m : ℕ} (hj : j ≤ m) (hm : m ≤ M) :
    padeDenomCoeff Q c M j = (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j *
      (qPochShift c Q 0 (m - j) * qPochShift c Q (m - j) (2 * M - m)) := by
  rw [padeDenomCoeff, show 2 * M - j = (m - j) + (2 * M - m) by omega, qPochShift_add, zero_add]

/-- `F_c(z; Q) = Σ zⁿ/(c; Q)_n` as a formal power series, given the inverses `u n` of
`(c; Q)_n`. -/
noncomputable def fineSeries (u : ℕ → R) : PowerSeries R := PowerSeries.mk u

/-- `Q_M(z)` as a formal power series. -/
noncomputable def padeDenomSeries (Q c : R) (M : ℕ) : PowerSeries R :=
  ∑ j ∈ range (M + 1), PowerSeries.C (padeDenomCoeff Q c M j) * PowerSeries.X ^ j

/-- `P_M(z)` as a formal power series. -/
noncomputable def padeNumSeries (Q c : R) (M : ℕ) : PowerSeries R :=
  ∑ m ∈ range (M + 1), PowerSeries.C (padeNumCoeff Q c M m) * PowerSeries.X ^ m

/-- The `q`-difference equation of `F_c`, with `c = aQ`:
`(1 − z) F_c(z; Q) = (1 − c/Q) + (c/Q) F_c(Qz; Q)`, as formal power series over any commutative
ring in which every `(c; Q)_n` is invertible (`u n` its inverse). -/
theorem fineSeries_qDiff (Q a : R) (u : ℕ → R) (hu : ∀ n, qPochShift (a * Q) Q 0 n * u n = 1) :
    (1 - PowerSeries.X) * fineSeries u =
      PowerSeries.C (1 - a) + PowerSeries.C a * PowerSeries.rescale Q (fineSeries u) := by
  ext n
  cases n with
  | zero =>
    have h0 := hu 0
    simp only [qPochShift_zero, one_mul] at h0
    have hc : PowerSeries.constantCoeff (PowerSeries.rescale Q (PowerSeries.mk u)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.coeff_mk, h0]
      simp
    simp [fineSeries, sub_mul, h0, hc]
  | succ n =>
    have h1 := hu n
    have h2 := hu (n + 1)
    rw [qPochShift_succ, zero_add] at h2
    simp only [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, fineSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_C, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
    linear_combination u n * h2 - (1 - a * Q * Q ^ n) * u (n + 1) * h1

/-- `u_{n−j} = (cQ^{n−j}; Q)_j u_n` for the inverses `u_n` of `(c; Q)_n`. -/
private lemma pd_u_shift (Q c : R) (u : ℕ → R) (hu : ∀ n, qPochShift c Q 0 n * u n = 1) {n j : ℕ}
    (hj : j ≤ n) : u (n - j) = qPochShift c Q (n - j) j * u n := by
  have h := hu n
  rw [show n = (n - j) + j by omega, qPochShift_add, zero_add] at h
  rw [show (n - j) + j = n by omega] at h
  linear_combination -u (n - j) * h + qPochShift c Q (n - j) j * u n * hu (n - j)

/-- **The Padé approximants of `F_c`**:
`Q_M(z) F_c(z; Q) − P_M(z) = Σ_{m ≥ 2M+1} r_m^full z^m` with
`r_m^full = (−1)^M c^M Q^{M(3M−1)/2} (Q^{m−2M}; Q)_M (c; Q)_M/(c; Q)_m`, as formal power series
over any commutative ring in which every `(c; Q)_n` is invertible (`u n` its inverse). -/
theorem coeff_padeDenomSeries_mul_sub (Q c : R) (M : ℕ) (u : ℕ → R)
    (hu : ∀ n, qPochShift c Q 0 n * u n = 1)
    (n : ℕ) :
    PowerSeries.coeff n (padeDenomSeries Q c M * fineSeries u - padeNumSeries Q c M) =
      if n ≤ 2 * M then 0 else
      (-1) ^ M * c ^ M * Q ^ (M.choose 2 + M ^ 2) * qPochShift Q Q (n - 2 * M - 1) M *
        qPochShift c Q 0 M * u n := by
  have hQ : PowerSeries.coeff n (padeDenomSeries Q c M * fineSeries u) =
      ∑ j ∈ range (M + 1), padeDenomCoeff Q c M j * if j ≤ n then u (n - j) else 0 := by
    rw [padeDenomSeries, sum_mul, map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', fineSeries]
    simp only [PowerSeries.coeff_mk]
  have hP : PowerSeries.coeff n (padeNumSeries Q c M) =
      if n ≤ M then padeNumCoeff Q c M n else 0 := by
    rw [padeNumSeries, map_sum]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
    simp only [mem_range, Nat.lt_succ_iff]
  rw [map_sub, hQ, hP]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn, ite_eq_left (by omega), sub_eq_zero, padeNumCoeff]
    rw [← sum_subset (range_mono (by omega : n + 1 ≤ M + 1))]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [ite_eq_left hj', padeDenomCoeff_split Q c hj' hn]
      linear_combination (-1) ^ j * Q ^ (j.choose 2) * qChoose Q M j *
        qPochShift c Q (n - j) (2 * M - n) * hu (n - j)
    · intro j _ hj
      rw [ite_eq_right (by simpa using hj), mul_zero]
  · rw [ite_eq_right hn, sub_zero]
    have hr : ∑ j ∈ range (M + 1), padeDenomCoeff Q c M j * (if j ≤ n then u (n - j) else 0) =
        padeRem Q c M n * u n := by
      rw [padeRem, sum_mul]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [ite_eq_left (by omega), pd_u_shift Q c u hu (by omega)]
      ring
    rw [hr, padeRem_eq Q c (by omega)]
    split_ifs <;> ring

private lemma pd_rescale_C (b r : R) :
    PowerSeries.rescale b (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

/-- The iteration of the `q`-difference equation, with `c = aQ`:
`W_k F_c(Q^k z; Q) = U_k(z) + V_k(z) F_c(z; Q)`, as formal power series in `z` (with `U_k`, `V_k`
evaluated at `z = X`). -/
theorem fineSeries_iter (Q a : R) (u : ℕ → R) (hu : ∀ n, qPochShift (a * Q) Q 0 n * u n = 1) :
    ∀ k : ℕ, PowerSeries.C (fineIterW a k) * PowerSeries.rescale (Q ^ k) (fineSeries u) =
      fineIterU (PowerSeries.C Q) (PowerSeries.C a) PowerSeries.X k +
        fineIterV (PowerSeries.C Q) PowerSeries.X k * fineSeries u
  | 0 => by simp [fineIterW, fineIterU, fineIterV, qPochShift]
  | k + 1 => by
    have ih := fineSeries_iter Q a u hu k
    have E := congrArg (PowerSeries.rescale (Q ^ k)) (fineSeries_qDiff Q a u hu)
    simp only [map_mul, map_sub, map_add, map_one, PowerSeries.rescale_X, pd_rescale_C,
      PowerSeries.rescale_rescale, map_pow] at E
    rw [show Q * Q ^ k = Q ^ (k + 1) by ring] at E
    simp only [fineIterW, fineIterU, fineIterV, qPochShift_succ, zero_add, map_pow] at ih ⊢
    linear_combination (-(PowerSeries.C a) ^ k) * E +
      (1 - PowerSeries.C Q ^ k * PowerSeries.X) * ih


end QSeries.Identities
