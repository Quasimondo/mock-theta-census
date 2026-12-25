module

public import MockTheta.N25JDefs
import Mathlib.Tactic

/-!
# v235 Lemma P311 (b): the Newton-basis expansion (auxiliary finite identities)

Over a field `F`, `q ≠ 0` not a root of unity (`Lovejoy.Gen q`). Notation: `(a)_n = (a; q)_n`,
`d_N = q^{2N²+2N}/(q)_{2N+1}`, `y_N = (−q)_N/(q)_{2N+1}`, `C(n, 2) = n(n−1)/2`, and `e_{N,k}` is
`n25_je q N k` (`MockTheta/N25JDefs.lean`).

* `n25_j_connection`: `Σ_{k≤N} e_{N,k}(zq)_{N+k} = d_N (z²q²; q²)_N`;
* `n25_j_newton`: a sequence `x` with the chain sums `Σ_{j≤N} x_j/(q)_{N−j} = y_N` (all `N`) is
  `x_n = q^{C(n,2)} Σ_{N≤n} e_{N,n−N}`;
* `n25_j_chain_shift`: if moreover `x0` has the chain sums `q^N y_N`, then `x0_0 = x_0` and
  `x0_{n+1} = q^{n+1}x_{n+1} − qⁿx_n`.

Proof.

(1) Connection. The finite `q`-binomial identity of Cauchy (`qPochhammer_mul_eq_sum_qChoose`)
`(uv)_N = Σ_{k≤N} [N; k](u)_k v^k (v)_{N−k}` with `u = zq^{N+1}`, `v = −q^{−N}`, multiplied by
`d_N (zq)_N`: `(zq)_N(zq^{N+1})_k = (zq)_{N+k}`, `(zq)_N(−zq)_N = (z²q²; q²)_N`
(`n25_jb_poch_sq`), `(−q^{−(k+m)})_m q^{mk+C(m+1,2)} = (−q^{k+1})_m` (`n25_jb_negpoch`) and
`[N; k](−q^{k+1})_{N−k} = (q²; q²)_N/((q²; q²)_k (q)_{N−k})` give
`e_{N,k} = d_N [N; k](−q^{−N})^k(−q^{−N})_{N−k}` (`n25_jb_conn_term`).

(2) Two identities. (ii) `Σ_{k≤l} (−1)^k q^{C(l−k,2)}/((q²; q²)_k (q)_{l−k}) = q^{l²}/(q²; q²)_l`
is (1) at `z = 0` (`n25_jb_ii`). (i) `1/(q)_m = Σ_j T_m(j)`,
`T_m(j) = q^{C(m−2j,2)}/((q)_{m−2j}(q²; q²)_j)` for `2j ≤ m` and `0` otherwise (`n25_jb_T`,
`n25_jb_i`): by induction on `m`, from
`(1 − q^{m+1})T_{m+1}(j+1) = q^{m−2j−2}T_m(j+1) + (1 − q^{m−2j})T_m(j)` and
`(1 − q^{m+1})T_{m+1}(0) = q^m T_m(0)` (`n25_jb_T_succ`, `n25_jb_T_zero`). Inserting (i) for
`1/(q)_{2N+1}` (`n25_jb_i_odd`) and collecting with (ii) gives (`n25_jb_spade`)

  `Σ_{N≤J} (−1)^N q^{C(J−N,2)}/((q)_{J−N}(q)_{2N+1})`
  `  = Σ_{N≤J} (−1)^N q^{(J−N)²+C(2N+1,2)}/((q²; q²)_{J−N}(q)_{2N+1})`

(the two forms of the coefficient of `x^{2J+1}` in `(x²; q)_∞/(x; q)_∞ = (−x; q)_∞(x²q; q²)_∞`,
up to the factor `(−1)^J`).

(3) Inversion (`n25_jb_inversion`). For every `A` and every sequence `x` with chain sums
`Y_N = Σ_{j≤N} x_j/(q)_{N−j}`:
`Σ_{n≤J} Aⁿx_n/(q)_{J−n} = Σ_{N≤J} A^N (A)_{J−N} Y_N/(q)_{J−N}`, because
`Σ_{i≤m} Aⁱ(A)_{m−i}/((q)_{m−i}(q)_i) = 1/(q)_m` (`n25_jb_cauchy`, from
`QSeries.Identities.sum_qChoose_qPochhammer_mul_pow`).

(4) Newton. Let `S_J(x) = Σ_{n≤J} (−q^{−J})ⁿ x_n/(q)_{J−n}`. If `Y_N = y_N`, then by (3) with
`A = −q^{−J}` and `(−q^{−J})_{J−N}(−q)_N = q^{−(J−N)N−C(J−N+1,2)}(−q)_J`, `S_J(x)` is
`(−q)_J q^{−J²}` times the left side of (2) (`n25_jb_Sx`). For `x*_n = q^{C(n,2)} Σ_{N≤n} e_{N,n−N}`
the identity `(q^{−(n+m)})_n q^{(n+m)n} = (−1)ⁿ q^{C(n,2)}(q^{m+1})_n` (`n25_jb_invpoch`) gives
`S_J(x*) = Σ_{n≤J} (q^{−J})_n Σ_{N≤n} e_{N,n−N}/(q)_J`, which is
`Σ_{N≤J} d_N (q^{−2J}; q²)_N/(q)_J` by (1) at `z = q^{−J−1}` (`(q^{−J})_n = 0` for `n > J`), and
this is `(−q)_J q^{−J²}` times the right side of (2) (`n25_jb_Sxs`). The system `S_J`, `J ≥ 0`,
is triangular with diagonal `(−q^{−J})^J ≠ 0` (`n25_jb_unique`), so `x = x*`.

(5) Chain shift. `x′_n = qⁿx_n − q^{n−1}x_{n−1}` (`x′_0 = x_0`) has the chain sums
`q^N Σ_{j≤N} x_j/(q)_{N−j}`, since `1/(q)_{d+1} − 1/(q)_d = q^{d+1}/(q)_{d+1}` (`n25_jb_shift_sum`),
and a sequence is determined by its chain sums (`n25_jb_unique`).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.N25

variable {F : Type*} [Field F]

/-! ## Binomial coefficients and `q`-Pochhammer symbols -/

/-- `C(m + 1, 2) = C(m, 2) + m`. -/
lemma n25_jb_choose_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_two_right, Nat.choose_two_right, Nat.triangle_succ]

/-- `2·C(m, 2) + m = m²`. -/
lemma n25_jb_choose (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [n25_jb_choose_succ]; linarith

/-- `C(2N + 1, 2) = 2N² + N`. -/
lemma n25_jb_choose_odd (N : ℕ) : (2 * N + 1).choose 2 = 2 * N ^ 2 + N := by
  have := n25_jb_choose (2 * N + 1)
  linarith

/-- `q²` is not a root of unity. -/
lemma n25_jb_gen_sq {q : F} (hq : Lovejoy.Gen q) : Lovejoy.Gen (q ^ 2) :=
  ⟨pow_ne_zero 2 hq.1, fun j hj h ↦ hq.2 (2 * j) (by omega) (by rw [pow_mul]; exact h)⟩

/-- `(a; q)_n(−a; q)_n = (a²; q²)_n`. -/
lemma n25_jb_poch_sq (a q : F) (n : ℕ) : (a; q)_n * (-a; q)_n = (a ^ 2; q ^ 2)_n := by
  simp only [qPochhammer, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by ring

/-- `(−q; q)_n ≠ 0`. -/
lemma n25_jb_negq_ne {q : F} (hq : Lovejoy.Gen q) (n : ℕ) : (-q; q)_n ≠ 0 := by
  have h := (n25_jb_gen_sq hq).poch_q n
  rw [← n25_jb_poch_sq] at h
  exact right_ne_zero_of_mul h

/-- `(−q^{−(k+m)}; q)_m q^{mk+C(m+1,2)} = (−q^{k+1}; q)_m`. -/
lemma n25_jb_negpoch {q : F} (hq : q ≠ 0) (k m : ℕ) :
    (-(q ^ (k + m))⁻¹; q)_m * q ^ (m * k + (m + 1).choose 2) = (-q ^ (k + 1); q)_m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ, show -(q ^ (k + (m + 1)))⁻¹ * q = -(q ^ (k + m))⁻¹ by
      field_simp; ring, qPochhammer_succ' (a := -q ^ (k + 1)), ← ih, n25_jb_choose_succ (m + 1)]
    field_simp
    ring

/-- `(q^{−(n+m)}; q)_n q^{(n+m)n} = (−1)ⁿ q^{C(n,2)}(q^{m+1}; q)_n`. -/
lemma n25_jb_invpoch {q : F} (hq : q ≠ 0) (m n : ℕ) :
    ((q ^ (n + m))⁻¹; q)_n * q ^ ((n + m) * n) =
      (-1) ^ n * q ^ n.choose 2 * (q ^ (m + 1); q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ, show (q ^ (n + 1 + m))⁻¹ * q = (q ^ (n + m))⁻¹ by
      field_simp; ring, qPochhammer_succ' (a := q ^ (m + 1)), n25_jb_choose_succ]
    have h : ((q ^ (n + m))⁻¹; q)_n =
        (-1) ^ n * q ^ n.choose 2 * (q ^ (m + 1); q)_n / q ^ ((n + m) * n) := by
      rw [← ih]; field_simp
    rw [h]
    field_simp
    ring

/-- `(q^{−J}; q)_n = 0` for `n > J`. -/
lemma n25_jb_invpoch_zero {q : F} (hq : q ≠ 0) {J n : ℕ} (h : J < n) :
    ((q ^ J)⁻¹; q)_n = 0 :=
  prod_eq_zero (mem_range.2 h) (by rw [inv_mul_cancel₀ (pow_ne_zero J hq), sub_self])

/-- `(−q^{−a})ⁿ = (−1)ⁿ q^{−an}`. -/
lemma n25_jb_neg_inv_pow (q : F) (a n : ℕ) :
    (-(q ^ a)⁻¹) ^ n = (-1) ^ n * (q ^ (a * n))⁻¹ := by
  rw [neg_pow, inv_pow, ← pow_mul]

/-! ## The connection formula -/

/-- The summand of the connection formula. -/
lemma n25_jb_conn_term {q : F} (hq : Lovejoy.Gen q) (z : F) (k m : ℕ) :
    n25_je q (k + m) k * (z * q; q)_(k + m + k) =
      q ^ (2 * (k + m) ^ 2 + 2 * (k + m)) / (q; q)_(2 * (k + m) + 1) *
        ((z * q; q)_(k + m) * (qChoose q (k + m) k * (z * q ^ (k + m + 1); q)_k *
          (-(q ^ (k + m))⁻¹) ^ k * (-(q ^ (k + m))⁻¹; q)_(k + m - k))) := by
  have hq0 := hq.1
  have h1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show k ≤ k + m by omega)
  rw [Nat.add_sub_cancel_left] at h1 ⊢
  have h2 := n25_jb_negpoch hq0 k m
  have h3 : (q ^ 2; q ^ 2)_(k + m) = (q; q)_(k + m) * ((-q; q)_k * (-q ^ (k + 1); q)_m) := by
    rw [← n25_jb_poch_sq, qPochhammer_add' (a := -q), show -q * q ^ k = -q ^ (k + 1) by ring]
  have h4 : (q ^ 2; q ^ 2)_k = (q; q)_k * (-q; q)_k := (n25_jb_poch_sq q q k).symm
  have h5 : (z * q; q)_(k + m + k) = (z * q; q)_(k + m) * (z * q ^ (k + m + 1); q)_k := by
    rw [qPochhammer_add', show z * q * q ^ (k + m) = z * q ^ (k + m + 1) by ring]
  have hp : q ^ (2 * (k + m) ^ 2 + 2 * (k + m)) = q ^ ((k + m) ^ 2 + 2 * (k + m) + m.choose 2) *
      q ^ (m * k + (m + 1).choose 2) * q ^ ((k + m) * k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := n25_jb_choose m
    have := n25_jb_choose_succ m
    linarith
  have n1 := hq.poch_q k
  have n2 := hq.poch_q m
  have n3 := hq.poch_q (2 * (k + m) + 1)
  have n4 := n25_jb_negq_ne hq k
  rw [n25_je, ite_eq_left (by omega), Nat.add_sub_cancel_left, h3, h4, h5, ← h2, ← h1, hp,
    n25_jb_neg_inv_pow]
  field_simp

/-- The connection formula
`Σ_{k≤N} e_{N,k}(zq; q)_{N+k} = q^{2N²+2N}(z²q²; q²)_N/(q; q)_{2N+1}`. -/
theorem n25_j_connection {q : F} (hq : Lovejoy.Gen q) (z : F) (N : ℕ) :
    ∑ k ∈ range (N + 1), n25_je q N k * (z * q; q)_(N + k) =
      q ^ (2 * N ^ 2 + 2 * N) / (q; q)_(2 * N + 1) * (z ^ 2 * q ^ 2; q ^ 2)_N := by
  have hq0 := hq.1
  have V := qPochhammer_mul_eq_sum_qChoose (q := q) (z * q ^ (N + 1)) (-(q ^ N)⁻¹) N
  rw [show z * q ^ (N + 1) * -(q ^ N)⁻¹ = -(z * q) by field_simp; ring] at V
  rw [show z ^ 2 * q ^ 2 = (z * q) ^ 2 by ring, ← n25_jb_poch_sq, V, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, by have := mem_range.1 hk; omega⟩
  exact n25_jb_conn_term hq z k m

/-! ## Triangular sums -/

/-- `Σ_{l≤J} Σ_{i≤l} f(i, l − i) = Σ_{i≤J} Σ_{j≤J−i} f(i, j)`. -/
lemma n25_jb_tri_swap (f : ℕ → ℕ → F) (J : ℕ) :
    ∑ l ∈ range (J + 1), ∑ i ∈ range (l + 1), f i (l - i) =
      ∑ i ∈ range (J + 1), ∑ j ∈ range (J - i + 1), f i j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i ↦ f i (J + 1 - i)), sum_range_succ _ (J + 1),
      ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      have := mem_range.1 hi
      rw [sum_range_succ _ (J + 1 - i), show J + 1 - i = J - i + 1 by omega]
    · simp

/-- A triangular system with nonzero diagonal has at most one solution. -/
lemma n25_jb_unique (w : ℕ → ℕ → F) (hw : ∀ J, w J J ≠ 0) (u v : ℕ → F)
    (h : ∀ J, ∑ n ∈ range (J + 1), w J n * u n = ∑ n ∈ range (J + 1), w J n * v n) (n : ℕ) :
    u n = v n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := h n
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.1 hk)]] at hn
    exact mul_left_cancel₀ (hw n) (add_left_cancel hn)

/-! ## The identities (i), (ii) and `A = B` -/

/-- (ii): `Σ_{k≤l} (−1)^k q^{C(l−k,2)}/((q²; q²)_k (q; q)_{l−k}) = q^{l²}/(q²; q²)_l`, the
connection formula at `z = 0`. -/
lemma n25_jb_ii {q : F} (hq : Lovejoy.Gen q) (l : ℕ) :
    ∑ k ∈ range (l + 1), (-1) ^ k * q ^ (l - k).choose 2 / ((q ^ 2; q ^ 2)_k * (q; q)_(l - k)) =
      q ^ l ^ 2 / (q ^ 2; q ^ 2)_l := by
  have hq0 := hq.1
  have h := n25_j_connection hq 0 l
  have n1 := hq.poch_q (2 * l + 1)
  have n2 := (n25_jb_gen_sq hq).poch_q l
  have h2 : ∀ k ∈ range (l + 1), n25_je q l k * (0 * q; q)_(l + k) =
      q ^ (l ^ 2 + 2 * l) * (q ^ 2; q ^ 2)_l / (q; q)_(2 * l + 1) *
        ((-1) ^ k * q ^ (l - k).choose 2 / ((q ^ 2; q ^ 2)_k * (q; q)_(l - k))) := by
    intro k hk
    have n3 := hq.poch_q (l - k)
    have n4 := (n25_jb_gen_sq hq).poch_q k
    rw [n25_je, ite_eq_left (by have := mem_range.1 hk; omega), zero_mul, qPochhammer_zero_fst,
      pow_add]
    field_simp
  rw [sum_congr rfl h2, ← mul_sum, zero_pow two_ne_zero, zero_mul, qPochhammer_zero_fst,
    show 2 * l ^ 2 + 2 * l = l ^ 2 + 2 * l + l ^ 2 by ring, pow_add (n := l ^ 2)] at h
  have hc : q ^ (l ^ 2 + 2 * l) * (q ^ 2; q ^ 2)_l / (q; q)_(2 * l + 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hq0) n2) n1
  apply mul_left_cancel₀ hc
  rw [h]
  field_simp

/-- The term `q^{C(m−2j,2)}/((q; q)_{m−2j}(q²; q²)_j)` of (i), `0` for `2j > m`. -/
noncomputable def n25_jb_T (q : F) (m j : ℕ) : F :=
  if 2 * j ≤ m then q ^ (m - 2 * j).choose 2 / ((q; q)_(m - 2 * j) * (q ^ 2; q ^ 2)_j) else 0

/-- `(1 − q^{m+1})T_{m+1}(0) = q^m T_m(0)`. -/
lemma n25_jb_T_zero {q : F} (hq : Lovejoy.Gen q) (m : ℕ) :
    (1 - q ^ (m + 1)) * n25_jb_T q (m + 1) 0 = q ^ m * n25_jb_T q m 0 := by
  have n1 := hq.poch_q (m + 1)
  rw [qPochhammer_succ'] at n1
  have n2 := left_ne_zero_of_mul n1
  have n3 := right_ne_zero_of_mul n1
  rw [n25_jb_T, n25_jb_T, ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_zero,
    Nat.sub_zero, qPochhammer_succ', n25_jb_choose_succ, pow_add]
  rw [← pow_succ'] at n3 ⊢
  field_simp
  ring

/-- `(1 − q^{m+1})T_{m+1}(j+1) = q^{m−2j−2}T_m(j+1) + (1 − q^{m−2j})T_m(j)`. -/
lemma n25_jb_T_succ {q : F} (hq : Lovejoy.Gen q) (m j : ℕ) :
    (1 - q ^ (m + 1)) * n25_jb_T q (m + 1) (j + 1) =
      q ^ (m - 2 * (j + 1)) * n25_jb_T q m (j + 1) + (1 - q ^ (m - 2 * j)) * n25_jb_T q m j := by
  have hj := (n25_jb_gen_sq hq).poch_q (j + 1)
  rw [qPochhammer_succ'] at hj
  have j1 := left_ne_zero_of_mul hj
  have j2 := right_ne_zero_of_mul hj
  obtain h | h | h : m ≤ 2 * j ∨ m = 2 * j + 1 ∨ 2 * j + 2 ≤ m := by omega
  · rw [n25_jb_T, n25_jb_T, ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain h | rfl : m < 2 * j ∨ m = 2 * j := by omega
    · rw [n25_jb_T, ite_eq_right (by omega)]
      ring
    · rw [Nat.sub_self, pow_zero]
      ring
  · subst h
    rw [n25_jb_T, n25_jb_T, n25_jb_T, ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 2 * j + 1 + 1 - 2 * (j + 1) = 0 by omega,
      show 2 * j + 1 - 2 * j = 1 by omega, qPochhammer_succ' (a := q ^ 2)]
    have : (1 : F) - q ≠ 0 := by simpa using hq.poch_q 1
    simp only [Nat.choose_zero_succ, pow_zero, qPochhammer_zero, qPochhammer_one, pow_one,
      show Nat.choose 1 2 = 0 from rfl]
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul] at *
    field_simp
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * j + 2 + n := ⟨m - (2 * j + 2), by omega⟩
    have hn := hq.poch_q (n + 2)
    rw [qPochhammer_succ', qPochhammer_succ'] at hn
    have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have n2 := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have n3 := right_ne_zero_of_mul hn
    rw [n25_jb_T, n25_jb_T, n25_jb_T, ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show 2 * j + 2 + n + 1 - 2 * (j + 1) = n + 1 by omega,
      show 2 * j + 2 + n - 2 * (j + 1) = n by omega,
      show 2 * j + 2 + n - 2 * j = n + 2 by omega, qPochhammer_succ' (a := q ^ 2),
      qPochhammer_succ' (n := n + 1), qPochhammer_succ' (n := n), n25_jb_choose_succ (n + 1),
      n25_jb_choose_succ n]
    field_simp
    ring

/-- (i): `Σ_j q^{C(m−2j,2)}/((q; q)_{m−2j}(q²; q²)_j) = 1/(q; q)_m` (sum over `j ≤ L` for any
`L ≥ (m − 1)/2`). -/
lemma n25_jb_i {q : F} (hq : Lovejoy.Gen q) (L : ℕ) :
    ∀ m, m ≤ 2 * L + 1 → ∑ j ∈ range (L + 1), n25_jb_T q m j = 1 / (q; q)_m := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [sum_range_succ', sum_eq_zero fun j _ ↦ by rw [n25_jb_T, ite_eq_right (by omega)]]
    simp [n25_jb_T]
  | succ m ih =>
    intro hm
    have n1 := hq.poch_q (m + 1)
    rw [qPochhammer_succ', ← pow_succ'] at n1
    have n2 := left_ne_zero_of_mul n1
    have n3 := right_ne_zero_of_mul n1
    apply mul_left_cancel₀ n3
    have e1 := sum_range_succ' (fun j ↦ q ^ (m - 2 * j) * n25_jb_T q m j) L
    rw [Nat.mul_zero, Nat.sub_zero] at e1
    have e2 : (1 - q ^ (m - 2 * L)) * n25_jb_T q m L = 0 := by
      obtain h | rfl : m < 2 * L ∨ m = 2 * L := by omega
      · rw [n25_jb_T, ite_eq_right (by omega), mul_zero]
      · rw [Nat.sub_self, pow_zero, sub_self, zero_mul]
    have e3 := sum_range_succ (fun j ↦ (1 - q ^ (m - 2 * j)) * n25_jb_T q m j) L
    have e4 : ∑ j ∈ range (L + 1), n25_jb_T q m j =
        ∑ j ∈ range (L + 1), q ^ (m - 2 * j) * n25_jb_T q m j +
          ∑ j ∈ range (L + 1), (1 - q ^ (m - 2 * j)) * n25_jb_T q m j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    have e5 : (1 - q ^ (m + 1)) * (1 / (q; q)_(m + 1)) = 1 / (q; q)_m := by
      rw [qPochhammer_succ', ← pow_succ']
      field_simp
    rw [mul_sum, sum_range_succ', n25_jb_T_zero hq,
      sum_congr rfl (fun j _ ↦ n25_jb_T_succ hq m j), sum_add_distrib, e5, ← ih (by omega), e4,
      e1, e3, e2]
    ring

/-- (i) for odd `m = 2N + 1`:
`Σ_{t≤N} q^{C(2t+1,2)}/((q; q)_{2t+1}(q²; q²)_{N−t}) = 1/(q; q)_{2N+1}`. -/
lemma n25_jb_i_odd {q : F} (hq : Lovejoy.Gen q) (N : ℕ) :
    ∑ t ∈ range (N + 1),
        q ^ (2 * t + 1).choose 2 / ((q; q)_(2 * t + 1) * (q ^ 2; q ^ 2)_(N - t)) =
      1 / (q; q)_(2 * N + 1) := by
  rw [← n25_jb_i hq N (2 * N + 1) le_rfl, ← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  rw [n25_jb_T, ite_eq_left (by omega), show 2 * (N + 1 - 1 - j) + 1 = 2 * N + 1 - 2 * j by omega,
    show N - (N + 1 - 1 - j) = j by omega]

/-- `A = B`: the two forms of `(−1)^J` times the coefficient of `x^{2J+1}` in
`(x²; q)_∞/(x; q)_∞ = (−x; q)_∞(x²q; q²)_∞`. -/
lemma n25_jb_spade {q : F} (hq : Lovejoy.Gen q) (J : ℕ) :
    ∑ N ∈ range (J + 1),
        (-1) ^ N * q ^ (J - N).choose 2 / ((q; q)_(J - N) * (q; q)_(2 * N + 1)) =
      ∑ N ∈ range (J + 1), (-1) ^ N * q ^ ((J - N) ^ 2 + (2 * N + 1).choose 2) /
        ((q ^ 2; q ^ 2)_(J - N) * (q; q)_(2 * N + 1)) := by
  have h := n25_jb_tri_swap (fun t k ↦ (-1) ^ (t + k) * q ^ (J - (t + k)).choose 2 /
    ((q; q)_(J - (t + k)) * (q ^ 2; q ^ 2)_k) * (q ^ (2 * t + 1).choose 2 / (q; q)_(2 * t + 1))) J
  have e1 : ∑ N ∈ range (J + 1),
      (-1) ^ N * q ^ (J - N).choose 2 / ((q; q)_(J - N) * (q; q)_(2 * N + 1)) =
      ∑ N ∈ range (J + 1), ∑ t ∈ range (N + 1), (-1) ^ (t + (N - t)) *
        q ^ (J - (t + (N - t))).choose 2 / ((q; q)_(J - (t + (N - t))) * (q ^ 2; q ^ 2)_(N - t)) *
          (q ^ (2 * t + 1).choose 2 / (q; q)_(2 * t + 1)) := by
    refine sum_congr rfl fun N _ ↦ ?_
    rw [show (-1) ^ N * q ^ (J - N).choose 2 / ((q; q)_(J - N) * (q; q)_(2 * N + 1)) =
      (-1) ^ N * q ^ (J - N).choose 2 / (q; q)_(J - N) * (1 / (q; q)_(2 * N + 1)) by ring,
      ← n25_jb_i_odd hq N, mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have := mem_range.1 ht
    rw [show t + (N - t) = N by omega]
    ring
  rw [e1, h]
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨l, rfl⟩ : ∃ l, J = t + l := ⟨J - t, by have := mem_range.1 ht; omega⟩
  rw [Nat.add_sub_cancel_left,
    show (-1) ^ t * q ^ (l ^ 2 + (2 * t + 1).choose 2) / ((q ^ 2; q ^ 2)_l * (q; q)_(2 * t + 1)) =
      (-1) ^ t * (q ^ (2 * t + 1).choose 2 / (q; q)_(2 * t + 1)) * (q ^ l ^ 2 / (q ^ 2; q ^ 2)_l) by
      rw [pow_add]; ring, ← n25_jb_ii hq l, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_add_left, pow_add]
  ring

/-! ## The inversion (b) -/

/-- `Σ_{i≤m} Aⁱ(A; q)_{m−i}/((q; q)_{m−i}(q; q)_i) = 1/(q; q)_m`. -/
lemma n25_jb_cauchy {q : F} (hq : Lovejoy.Gen q) (A : F) (m : ℕ) :
    ∑ i ∈ range (m + 1), A ^ i * (A; q)_(m - i) / ((q; q)_(m - i) * (q; q)_i) =
      1 / (q; q)_m := by
  have h := QSeries.Identities.sum_qChoose_qPochhammer_mul_pow q A m
  rw [← sum_range_reflect] at h
  rw [eq_div_iff (hq.poch_q m), sum_mul, ← h]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  have h1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show m - i ≤ m by omega)
  have n1 := hq.poch_q i
  have n2 := hq.poch_q (m - i)
  rw [show m - (m - i) = i by omega] at h1
  rw [show m + 1 - 1 - i = m - i by omega, show m - (m - i) = i by omega, ← h1]
  field_simp

/-- (b): the sums `Σ_n Aⁿ x_n/(q; q)_{J−n}` in terms of the chain sums
`Y_N = Σ_{j≤N} x_j/(q; q)_{N−j}`. -/
lemma n25_jb_inversion {q : F} (hq : Lovejoy.Gen q) (A : F) (x : ℕ → F) (J : ℕ) :
    ∑ N ∈ range (J + 1), A ^ N * (A; q)_(J - N) / (q; q)_(J - N) *
        ∑ j ∈ range (N + 1), x j / (q; q)_(N - j) =
      ∑ n ∈ range (J + 1), A ^ n / (q; q)_(J - n) * x n := by
  have h := n25_jb_tri_swap (fun j i ↦ A ^ (j + i) * (A; q)_(J - (j + i)) /
    (q; q)_(J - (j + i)) * (x j / (q; q)_i)) J
  have e1 : ∑ N ∈ range (J + 1), A ^ N * (A; q)_(J - N) / (q; q)_(J - N) *
        ∑ j ∈ range (N + 1), x j / (q; q)_(N - j) =
      ∑ N ∈ range (J + 1), ∑ j ∈ range (N + 1), A ^ (j + (N - j)) *
        (A; q)_(J - (j + (N - j))) / (q; q)_(J - (j + (N - j))) * (x j / (q; q)_(N - j)) := by
    refine sum_congr rfl fun N _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.1 hj
    rw [show j + (N - j) = N by omega]
  rw [e1, h]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, J = j + m := ⟨J - j, by have := mem_range.1 hj; omega⟩
  rw [Nat.add_sub_cancel_left, show A ^ j / (q; q)_m * x j = A ^ j * x j * (1 / (q; q)_m) by ring,
    ← n25_jb_cauchy hq A m, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_add_left, pow_add]
  ring

/-! ## The two sides at `z = q^{−J−1}` -/

/-- For a sequence with the chain sums `(−q; q)_N/(q; q)_{2N+1}`:
`Σ_{n≤J} (−q^{−J})ⁿ x_n/(q; q)_{J−n}` is `(−q; q)_J q^{−J²}` times the left side of
`n25_jb_spade`. -/
lemma n25_jb_Sx {q : F} (hq : Lovejoy.Gen q) (x : ℕ → F)
    (hx : ∀ N, ∑ j ∈ range (N + 1), x j / (q; q)_(N - j) = (-q; q)_N / (q; q)_(2 * N + 1))
    (J : ℕ) :
    ∑ n ∈ range (J + 1), (-(q ^ J)⁻¹) ^ n / (q; q)_(J - n) * x n =
      (-q; q)_J / q ^ J ^ 2 * ∑ N ∈ range (J + 1),
        (-1) ^ N * q ^ (J - N).choose 2 / ((q; q)_(J - N) * (q; q)_(2 * N + 1)) := by
  have hq0 := hq.1
  rw [← n25_jb_inversion hq, mul_sum]
  refine sum_congr rfl fun N hN ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, J = N + i := ⟨J - N, by have := mem_range.1 hN; omega⟩
  have h2 := n25_jb_negpoch hq0 N i
  have h3 : (-q; q)_(N + i) = (-q; q)_N * (-q ^ (N + 1); q)_i := by
    rw [qPochhammer_add', show -q * q ^ N = -q ^ (N + 1) by ring]
  have hp : q ^ (N + i) ^ 2 =
      q ^ ((N + i) * N) * q ^ (i * N + (i + 1).choose 2) * q ^ i.choose 2 := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := n25_jb_choose i
    have := n25_jb_choose_succ i
    linarith
  have n1 := hq.poch_q i
  have n2 := hq.poch_q (2 * N + 1)
  rw [hx N, Nat.add_sub_cancel_left, h3, ← h2, hp, n25_jb_neg_inv_pow]
  field_simp

/-- For `x_n = q^{C(n,2)} Σ_{N≤n} e_{N,n−N}`:
`Σ_{n≤J} (−q^{−J})ⁿ x_n/(q; q)_{J−n}` is `(−q; q)_J q^{−J²}` times the right side of
`n25_jb_spade`. -/
lemma n25_jb_Sxs {q : F} (hq : Lovejoy.Gen q) (J : ℕ) :
    ∑ n ∈ range (J + 1), (-(q ^ J)⁻¹) ^ n / (q; q)_(J - n) *
        (q ^ n.choose 2 * ∑ N ∈ range (n + 1), n25_je q N (n - N)) =
      (-q; q)_J / q ^ J ^ 2 * ∑ N ∈ range (J + 1),
        (-1) ^ N * q ^ ((J - N) ^ 2 + (2 * N + 1).choose 2) /
          ((q ^ 2; q ^ 2)_(J - N) * (q; q)_(2 * N + 1)) := by
  have hq0 := hq.1
  have hJ := hq.poch_q J
  -- the left side as a double sum
  have e1 : ∑ n ∈ range (J + 1), (-(q ^ J)⁻¹) ^ n / (q; q)_(J - n) *
        (q ^ n.choose 2 * ∑ N ∈ range (n + 1), n25_je q N (n - N)) =
      1 / (q; q)_J * ∑ n ∈ range (J + 1), ∑ N ∈ range (n + 1),
        n25_je q N (n - N) * ((q ^ J)⁻¹; q)_(N + (n - N)) := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, J = n + m := ⟨J - n, by have := mem_range.1 hn; omega⟩
    have h1 := n25_jb_invpoch hq0 m n
    have h2 : (q; q)_(n + m) = (q; q)_m * (q ^ (m + 1); q)_n := by
      rw [add_comm n m, qPochhammer_add', pow_succ']
    have n1 := hq.poch_q m
    have n2 : (q ^ (m + 1); q)_n ≠ 0 := hq.poch_ne m n
    have h3 : ((q ^ (n + m))⁻¹; q)_n =
        (-1) ^ n * q ^ n.choose 2 * (q ^ (m + 1); q)_n / q ^ ((n + m) * n) := by
      rw [← h1]; field_simp
    rw [Nat.add_sub_cancel_left, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun N hN ↦ ?_
    have := mem_range.1 hN
    rw [show N + (n - N) = n by omega, h3, h2, n25_jb_neg_inv_pow]
    field_simp
  -- exchange and apply the connection formula at `z = q^{−J−1}`
  have e2 : ∑ n ∈ range (J + 1), ∑ N ∈ range (n + 1),
        n25_je q N (n - N) * ((q ^ J)⁻¹; q)_(N + (n - N)) =
      ∑ N ∈ range (J + 1), q ^ (2 * N ^ 2 + 2 * N) / (q; q)_(2 * N + 1) *
        (((q ^ 2) ^ J)⁻¹; q ^ 2)_N := by
    rw [n25_jb_tri_swap (fun N k ↦ n25_je q N k * ((q ^ J)⁻¹; q)_(N + k)) J]
    refine sum_congr rfl fun N hN ↦ ?_
    have hN' := mem_range.1 hN
    have hc := n25_j_connection hq (q ^ (J + 1))⁻¹ N
    rw [show (q ^ (J + 1))⁻¹ * q = (q ^ J)⁻¹ by field_simp; ring,
      show ((q ^ (J + 1))⁻¹) ^ 2 * q ^ 2 = ((q ^ 2) ^ J)⁻¹ by field_simp; ring] at hc
    rw [← hc]
    trans ∑ k ∈ range (J + 1), n25_je q N k * ((q ^ J)⁻¹; q)_(N + k)
    · refine sum_subset (fun k hk ↦ mem_range.2 (by have := mem_range.1 hk; omega))
        fun k _ hk ↦ ?_
      rw [n25_jb_invpoch_zero hq0 (by have := mem_range.not.1 hk; omega), mul_zero]
    · refine (sum_subset (fun k hk ↦ mem_range.2 (by have := mem_range.1 hk; omega))
        fun k _ hk ↦ ?_).symm
      rw [n25_je, ite_eq_right (by have := mem_range.not.1 hk; omega), zero_mul]
  rw [e1, e2, mul_sum, mul_sum]
  refine sum_congr rfl fun N hN ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, J = N + i := ⟨J - N, by have := mem_range.1 hN; omega⟩
  have h1 := n25_jb_invpoch (pow_ne_zero 2 hq0) i N
  have h2 : (q ^ 2; q ^ 2)_(N + i) = (q ^ 2; q ^ 2)_i * ((q ^ 2) ^ (i + 1); q ^ 2)_N := by
    rw [add_comm N i, qPochhammer_add', ← pow_succ' (q ^ 2) i]
  have h3 : (((q ^ 2) ^ (N + i))⁻¹; q ^ 2)_N =
      (-1) ^ N * (q ^ 2) ^ N.choose 2 * ((q ^ 2) ^ (i + 1); q ^ 2)_N /
        (q ^ 2) ^ ((N + i) * N) := by
    rw [← h1]; field_simp
  have h4 : (-q; q)_(N + i) = (q ^ 2; q ^ 2)_(N + i) / (q; q)_(N + i) := by
    rw [← n25_jb_poch_sq]; field_simp
  have hc : (q ^ 2) ^ N.choose 2 = q ^ N ^ 2 / q ^ N := by
    rw [eq_div_iff (pow_ne_zero _ hq0), ← pow_mul, ← pow_add, n25_jb_choose]
  have n1 := (n25_jb_gen_sq hq).poch_q i
  have n2 := hq.poch_q (2 * N + 1)
  rw [Nat.add_sub_cancel_left, h3, h4, h2, hc, n25_jb_choose_odd]
  field_simp
  ring

/-! ## The theorems -/

/-- **The Newton-basis expansion.** A sequence `x` with the chain sums
`Σ_{j≤N} x_j/(q; q)_{N−j} = (−q; q)_N/(q; q)_{2N+1}` is `x_n = q^{C(n,2)} Σ_{N≤n} e_{N,n−N}`. -/
theorem n25_j_newton {q : F} (hq : Lovejoy.Gen q) (x : ℕ → F)
    (hx : ∀ N, ∑ j ∈ range (N + 1), x j / (q; q)_(N - j) = (-q; q)_N / (q; q)_(2 * N + 1))
    (n : ℕ) : x n = q ^ n.choose 2 * ∑ N ∈ range (n + 1), n25_je q N (n - N) := by
  refine n25_jb_unique (fun J n ↦ (-(q ^ J)⁻¹) ^ n / (q; q)_(J - n)) (fun J ↦ ?_) x
    (fun n ↦ q ^ n.choose 2 * ∑ N ∈ range (n + 1), n25_je q N (n - N)) (fun J ↦ ?_) n
  · rw [Nat.sub_self, qPochhammer_zero, div_one]
    exact pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ hq.1)))
  · rw [n25_jb_Sx hq x hx J, n25_jb_Sxs hq J, n25_jb_spade hq J]

/-- The chain sums of `x′_n = qⁿx_n − q^{n−1}x_{n−1}` are `q^N` times those of `x`. -/
lemma n25_jb_shift_sum {q : F} (hq : Lovejoy.Gen q) (x : ℕ → F) (N : ℕ) :
    ∑ j ∈ range (N + 1), 1 / (q; q)_(N - j) *
        (q ^ j * x j - if j = 0 then 0 else q ^ (j - 1) * x (j - 1)) =
      q ^ N * ∑ j ∈ range (N + 1), x j / (q; q)_(N - j) := by
  simp only [mul_sub, sum_sub_distrib]
  rw [sum_range_succ' (fun j ↦ 1 / (q; q)_(N - j) * if j = 0 then 0 else q ^ (j - 1) * x (j - 1)),
    sum_range_succ, sum_range_succ (fun j ↦ x j / (q; q)_(N - j)), mul_add, mul_sum]
  simp only [ite_true, mul_zero, add_zero, Nat.sub_self, qPochhammer_zero, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ite_false]
  rw [add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨d, rfl⟩ : ∃ d, N = j + 1 + d := ⟨N - (j + 1), by have := mem_range.1 hj; omega⟩
    have n1 := hq.poch_q (d + 1)
    rw [qPochhammer_succ', ← pow_succ'] at n1
    have n2 := left_ne_zero_of_mul n1
    have n3 := right_ne_zero_of_mul n1
    rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega,
      qPochhammer_succ', ← pow_succ']
    field_simp
    ring
  · ring

/-- **The shifted chain.** If `x` has the chain sums `(−q; q)_N/(q; q)_{2N+1}` and `x0` the chain
sums `q^N(−q; q)_N/(q; q)_{2N+1}`, then `x0_0 = x_0` and `x0_{n+1} = q^{n+1}x_{n+1} − qⁿx_n`. -/
theorem n25_j_chain_shift {q : F} (hq : Lovejoy.Gen q) (x x0 : ℕ → F)
    (hx : ∀ N, ∑ j ∈ range (N + 1), x j / (q; q)_(N - j) = (-q; q)_N / (q; q)_(2 * N + 1))
    (hx0 : ∀ N, ∑ j ∈ range (N + 1), x0 j / (q; q)_(N - j) =
      q ^ N * (-q; q)_N / (q; q)_(2 * N + 1)) :
    x0 0 = x 0 ∧ ∀ n, x0 (n + 1) = q ^ (n + 1) * x (n + 1) - q ^ n * x n := by
  have key : ∀ n, x0 n = q ^ n * x n - if n = 0 then 0 else q ^ (n - 1) * x (n - 1) := by
    refine n25_jb_unique (fun N j ↦ 1 / (q; q)_(N - j)) (fun J ↦ by simp) x0 _ fun N ↦ ?_
    rw [n25_jb_shift_sum hq x N, hx N, ← mul_div_assoc, ← hx0 N]
    exact sum_congr rfl fun _ _ ↦ by ring
  exact ⟨by simpa using key 0, fun n ↦ by simpa using key (n + 1)⟩

end MockTheta.N25
