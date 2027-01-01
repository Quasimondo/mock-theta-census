module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Kronecker substitution: polynomial identities from identities between natural numbers

A natural number `N` is read in base `B` as the polynomial `up B N = Σ_i (N / B^i % B) X^i` over
`ℕ`. A polynomial with coefficients `< B` is determined by its value at `B` (`eq_of_eval_eq`), so
an identity between polynomials with small coefficients, for example
`up a * up b + up G * up Q = up c + ℓ • up W`, follows from the same identity between the numbers
(`a * b + G * Q = c + ℓ * W`), which the kernel checks with its big-number arithmetic. What is
needed besides are bounds for the coefficients:

* `coeff_mul_le`: the coefficients of a product, from bounds for the factors and the length of
  one of them;
* for `B = 2^K` the digit bounds are read off from one bitwise `and` with a mask:
  `mask_spec` (all digits `< 2^k`, at most `n` digits) and `mask2_spec` (the same with the digits
  in rows of length `m`, only the first `e` of each row nonzero).

The polynomial is then evaluated: `sig m x t P = Σ_e P_e x^{e % m} t^{e / m}` reads the exponents
in rows of length `m` (two variables packed into one). It is additive, and multiplicative on
factors whose rows are short enough that the product does not run over (`sig_mul`).
`asm` packs a list of rows; `asm_spec` describes the result.
-/

@[expose] public section

open Polynomial Finset

namespace QSeries.Kron

/-! ### Digits -/

/-- The base-`B` digits of `N` as a polynomial over `ℕ`. -/
noncomputable def up (B N : ℕ) : ℕ[X] := ∑ i ∈ range (N + 1), monomial i (N / B ^ i % B)

lemma up_coeff {B : ℕ} (hB : 2 ≤ B) (N i : ℕ) : (up B N).coeff i = N / B ^ i % B := by
  rw [up, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (range (N + 1)) i fun j ↦ N / B ^ j % B]
  split_ifs with h
  · rfl
  · have hi : N < i := by simpa [mem_range] using h
    have : N < B ^ i := lt_trans (Nat.lt_pow_self (by omega)) (Nat.pow_lt_pow_right (by omega) hi)
    rw [Nat.div_eq_of_lt this, Nat.zero_mod]

lemma digit_sum {B : ℕ} :
    ∀ (L N : ℕ), N < B ^ L → ∑ i ∈ range L, N / B ^ i % B * B ^ i = N := by
  intro L
  induction L with
  | zero => intro N h; simp at h; simp [h]
  | succ L ih =>
    intro N h
    rw [sum_range_succ']
    have h1 : ∀ i ∈ range L, N / B ^ (i + 1) % B * B ^ (i + 1) = (N / B / B ^ i % B * B ^ i) * B :=
      fun i _ ↦ by rw [pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [sum_congr rfl h1, ← sum_mul, ih (N / B) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])),
      pow_zero, Nat.div_one, mul_one, Nat.div_add_mod']

lemma up_eval {B : ℕ} (hB : 2 ≤ B) (N : ℕ) : (up B N).eval B = N := by
  rw [up, eval_finsetSum]
  simp only [eval_monomial]
  exact digit_sum (N + 1) N
    (lt_trans (Nat.lt_pow_self (by omega)) (Nat.pow_lt_pow_right (by omega) (by omega)))

lemma up_coeff_lt {B : ℕ} (hB : 2 ≤ B) (N i : ℕ) : (up B N).coeff i < B := by
  rw [up_coeff hB]; exact Nat.mod_lt _ (by omega)

/-- A polynomial with coefficients `< B` has the base-`B` digits of its value at `B` as
coefficients. -/
lemma coeff_eq_of_lt {B : ℕ} : ∀ (i : ℕ) (P : ℕ[X]), (∀ j, P.coeff j < B) →
    P.coeff i = P.eval B / B ^ i % B := by
  have key : ∀ P : ℕ[X], P.eval B = (divX P).eval B * B + P.coeff 0 := fun P ↦ by
    conv_lhs => rw [← divX_mul_X_add P]
    simp
  intro i
  induction i with
  | zero =>
    intro P h
    rw [pow_zero, Nat.div_one, key P, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    intro P h
    have hd : ∀ j, (divX P).coeff j < B := fun j ↦ by rw [coeff_divX]; exact h _
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h 0)
    have hq : P.eval B / B = (divX P).eval B := by
      rw [key P, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (h 0), zero_add]
    rw [← coeff_divX, ih _ hd, pow_succ', ← Nat.div_div_eq_div_mul, hq]

/-- Polynomials with coefficients `< B` and the same value at `B` are equal. -/
theorem eq_of_eval_eq {B : ℕ} {P Q : ℕ[X]} (hP : ∀ i, P.coeff i < B) (hQ : ∀ i, Q.coeff i < B)
    (h : P.eval B = Q.eval B) : P = Q := by
  ext i
  rw [coeff_eq_of_lt i P hP, coeff_eq_of_lt i Q hQ, h]

lemma up_unique {B : ℕ} (hB : 2 ≤ B) {P : ℕ[X]} {N : ℕ} (hP : ∀ i, P.coeff i < B)
    (h : P.eval B = N) : P = up B N :=
  eq_of_eval_eq hP (up_coeff_lt hB N) (h.trans (up_eval hB N).symm)

lemma up_one {B : ℕ} (hB : 2 ≤ B) : up B 1 = 1 :=
  (up_unique hB (fun i ↦ by rw [coeff_one]; split_ifs <;> omega) (by simp)).symm

lemma up_zero {B : ℕ} (hB : 2 ≤ B) : up B 0 = 0 :=
  (up_unique hB (fun i ↦ by simp; omega) (by simp)).symm

lemma digit_eq_zero {B N L i : ℕ} (hB : 0 < B) (h : N < B ^ L) (hi : L ≤ i) :
    N / B ^ i % B = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right hB hi)), Nat.zero_mod]

/-- Adding a small number to the lowest digit. -/
lemma up_add_small {B : ℕ} (hB : 2 ≤ B) {N c : ℕ} (h : N % B + c < B) :
    up B (N + c) = up B N + C c := by
  refine (up_unique hB (fun i ↦ ?_) (by simp [up_eval hB])).symm
  rw [coeff_add, coeff_C, up_coeff hB]
  split_ifs with h0
  · subst h0; simpa using h
  · simpa using Nat.mod_lt _ (by omega)

/-- Concatenation: `a` below `B^m`, `N` above. -/
lemma up_concat {B : ℕ} (hB : 2 ≤ B) {a m : ℕ} (N : ℕ) (h : a < B ^ m) :
    up B (a + B ^ m * N) = up B a + X ^ m * up B N := by
  refine (up_unique hB (fun i ↦ ?_) (by simp [up_eval hB])).symm
  rw [coeff_add, coeff_X_pow_mul', up_coeff hB]
  split_ifs with hi
  · rw [digit_eq_zero (by omega) h hi, zero_add]; exact up_coeff_lt hB _ _
  · simpa using Nat.mod_lt _ (by omega)

/-! ### Coefficient bounds -/

/-- The coefficients of a product: at most `L·b₁·b₂` if those of `P` are `≤ b₁` and vanish from
`L` on, and those of `Q` are `≤ b₂`. -/
lemma coeff_mul_le {P Q : ℕ[X]} {b1 b2 L : ℕ} (hP : ∀ i, P.coeff i ≤ b1)
    (hQ : ∀ i, Q.coeff i ≤ b2) (hL : ∀ i, L ≤ i → P.coeff i = 0) (n : ℕ) :
    (P * Q).coeff n ≤ L * (b1 * b2) := by
  rw [coeff_mul]
  have h1 : ∑ x ∈ antidiagonal n, P.coeff x.1 * Q.coeff x.2 =
      ∑ x ∈ (antidiagonal n).filter (fun x ↦ x.1 < L), P.coeff x.1 * Q.coeff x.2 := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [hL _ (not_lt.1 h), zero_mul]
  have h2 : ((antidiagonal n).filter (fun x ↦ x.1 < L)).card ≤ L := by
    have := card_le_card_of_injOn (s := (antidiagonal n).filter (fun x ↦ x.1 < L))
      (t := range L) Prod.fst (fun x hx ↦ by
        simp only [coe_filter, Set.mem_ofPred_eq] at hx
        simpa using hx.2) (fun x hx y hy hxy ↦ by
        simp only [coe_filter, Set.mem_ofPred_eq, mem_antidiagonal] at hx hy
        ext
        · exact hxy
        · have : x.1 = y.1 := hxy
          omega)
    simpa using this
  calc _ = _ := h1
    _ ≤ ∑ _x ∈ (antidiagonal n).filter (fun x ↦ x.1 < L), b1 * b2 :=
        sum_le_sum fun x _ ↦ Nat.mul_le_mul (hP _) (hQ _)
    _ = ((antidiagonal n).filter (fun x ↦ x.1 < L)).card * (b1 * b2) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ L * (b1 * b2) := Nat.mul_le_mul_right _ h2

/-! ### Masks -/

/-- `1 + D + ⋯ + D^{n−1}`, in a form that is computed with three big-number operations. -/
def rep (D n : ℕ) : ℕ := (D ^ n - 1) / (D - 1)

lemma rep_eq {D : ℕ} (hD : 2 ≤ D) (n : ℕ) : rep D n = ∑ i ∈ range n, D ^ i :=
  (Nat.geomSum_eq hD n).symm

lemma rep_mul_lt {D c : ℕ} (hD : 2 ≤ D) (hc : c < D) (n : ℕ) : c * rep D n < D ^ n := by
  have h1 : c * rep D n ≤ (D - 1) * rep D n := Nat.mul_le_mul_right _ (by omega)
  have h2 : (D - 1) * rep D n ≤ D ^ n - 1 := by
    rw [rep, mul_comm]; exact Nat.div_mul_le_self _ _
  have : 0 < D ^ n := by positivity
  omega

lemma rep_digit {D c : ℕ} (hD : 2 ≤ D) (hc : c < D) (n j : ℕ) :
    c * rep D n / D ^ j % D = if j < n then c else 0 := by
  set P : ℕ[X] := ∑ i ∈ range n, monomial i c
  have hco : ∀ i, P.coeff i = if i < n then c else 0 := fun i ↦ by
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq' (range n) i fun _ ↦ c]
    simp
  have hev : P.eval D = c * rep D n := by
    simp only [P, eval_finsetSum, eval_monomial]
    rw [rep_eq hD, mul_sum]
  rw [← hev, ← coeff_eq_of_lt j P fun i ↦ by rw [hco]; split_ifs <;> omega, hco]

lemma and_digit (E N M j : ℕ) :
    (N &&& M) / (2 ^ E) ^ j % 2 ^ E = (N / (2 ^ E) ^ j % 2 ^ E) &&& (M / (2 ^ E) ^ j % 2 ^ E) := by
  rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma mask_digit {E N c n : ℕ} (hE : 0 < E) (hc : c < 2 ^ E) (h : N &&& (c * rep (2 ^ E) n) = N)
    (j : ℕ) : N / (2 ^ E) ^ j % 2 ^ E = (N / (2 ^ E) ^ j % 2 ^ E) &&& (if j < n then c else 0) := by
  have h2 : 2 ≤ 2 ^ E := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  conv_lhs => rw [← h]
  rw [and_digit, rep_digit h2 hc]

/-- All digits `< b` (base `2^K`). -/
def Dg (K b N : ℕ) : Prop := ∀ i, N / (2 ^ K) ^ i % 2 ^ K < b

/-- The digits vanish at the places `i` with `i % m ≥ e` (rows of length `m`, the first `e`
places of each row are used). -/
def Xs (K m e N : ℕ) : Prop := ∀ i, e ≤ i % m → N / (2 ^ K) ^ i % 2 ^ K = 0

/-- The mask with `n` digits `2^k − 1` in base `2^K`. -/
def mask (K k n : ℕ) : ℕ := (2 ^ k - 1) * rep (2 ^ K) n

lemma two_le_pow {K : ℕ} (hK : 0 < K) : 2 ≤ 2 ^ K := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK

lemma mask_lt {K k : ℕ} (hK : 0 < K) (hk : k ≤ K) (n : ℕ) : mask K k n < (2 ^ K) ^ n := by
  have : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk
  have h0 : 0 < 2 ^ k := by positivity
  exact rep_mul_lt (two_le_pow hK) (by omega) n

/-- One `and` with the mask bounds every digit and the number of digits. -/
theorem mask_spec {K k n N : ℕ} (hK : 0 < K) (hk : k ≤ K) (h : N &&& mask K k n = N) :
    Dg K (2 ^ k) N ∧ N < (2 ^ K) ^ n := by
  have h2k : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hk
  have h0 : 0 < 2 ^ k := by positivity
  refine ⟨fun i ↦ ?_, ?_⟩
  · have := mask_digit hK (c := 2 ^ k - 1) (by omega) h i
    split_ifs at this with hi
    · rw [Nat.and_two_pow_sub_one_eq_mod] at this
      rw [this]; exact Nat.mod_lt _ h0
    · rw [Nat.and_zero] at this
      rw [this]; exact h0
  · rw [← h]
    exact lt_of_le_of_lt Nat.and_le_right (mask_lt hK hk n)

lemma digit_split (B N m j i : ℕ) (hi : i < m) :
    (N / (B ^ m) ^ j % B ^ m) / B ^ i % B = N / B ^ (m * j + i) % B := by
  have e : B ^ m = B ^ i * B ^ (m - i) := by rw [← pow_add]; congr 1; omega
  have hd : B ∣ B ^ (m - i) := dvd_pow_self B (by omega)
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, ← e, Nat.div_div_eq_div_mul,
    ← pow_mul, ← pow_add]

/-- The mask for rows: `n` rows of length `m`, in each the first `e` digits `< 2^k`. -/
theorem mask2_spec {K k m e n N : ℕ} (hK : 0 < K) (hk : k ≤ K) (he : e ≤ m)
    (h : N &&& (mask K k e * rep (2 ^ (K * m)) n) = N) :
    Dg K (2 ^ k) N ∧ Xs K m e N ∧ N < (2 ^ K) ^ (m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have he0 : e = 0 := by omega
    subst he0
    have hN : N = 0 := by rw [← h]; simp [mask, rep]
    subst hN
    exact ⟨fun i ↦ by simp, fun i _ ↦ by simp, by simp⟩
  have hc : mask K k e < 2 ^ (K * m) := by
    rw [pow_mul]
    exact lt_of_lt_of_le (mask_lt hK hk e) (Nat.pow_le_pow_right (by positivity) he)
  have hE : 0 < K * m := Nat.mul_pos hK hm
  have hrow : ∀ j, let Nj := N / (2 ^ (K * m)) ^ j % 2 ^ (K * m);
      (Nj &&& mask K k e = Nj) ∧ (n ≤ j → Nj = 0) := fun j ↦ by
    have := mask_digit hE hc h j
    split_ifs at this with hj
    · exact ⟨this.symm, fun h' ↦ by omega⟩
    · rw [Nat.and_zero] at this
      exact ⟨by rw [this, Nat.zero_and], fun _ ↦ this⟩
  have hdig : ∀ i, N / (2 ^ K) ^ i % 2 ^ K =
      (N / (2 ^ (K * m)) ^ (i / m) % 2 ^ (K * m)) / (2 ^ K) ^ (i % m) % 2 ^ K := fun i ↦ by
    rw [pow_mul, digit_split _ _ _ _ _ (Nat.mod_lt _ hm), Nat.div_add_mod]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · rw [hdig]
    exact (mask_spec hK hk (hrow (i / m)).1).1 _
  · rw [hdig]
    exact digit_eq_zero (by positivity) (mask_spec hK hk (hrow (i / m)).1).2 hi
  · rw [← h, pow_mul, pow_mul]
    refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [← pow_mul 2 K m]
    exact rep_mul_lt (two_le_pow hE) hc n

lemma Xs_of_lt {K m e N : ℕ} (h : N < (2 ^ K) ^ e) : Xs K m e N := fun i hi ↦
  digit_eq_zero (by positivity) h (le_trans hi (Nat.mod_le _ _))

/-! ### Evaluation in rows -/

section Sig

variable {R : Type*} [CommSemiring R]

/-- `Σ_e P_e x^{e % m} t^{e / m}`: the exponents are read in rows of length `m`. -/
noncomputable def sig (m : ℕ) (x t : R) (P : ℕ[X]) : R :=
  P.sum fun e a ↦ (a : R) * (x ^ (e % m) * t ^ (e / m))

variable (m : ℕ) (x t : R)

lemma sig_add (P Q : ℕ[X]) : sig m x t (P + Q) = sig m x t P + sig m x t Q :=
  sum_add_index _ _ _ (by simp) (by intros; push_cast; ring)

lemma sig_zero : sig m x t 0 = 0 := sum_zero_index _

lemma sig_monomial (n a : ℕ) : sig m x t (monomial n a) = (a : R) * (x ^ (n % m) * t ^ (n / m)) :=
  sum_monomial_index _ _ (by simp)

/-- `sig` as an additive map. -/
noncomputable def sigHom : ℕ[X] →+ R where
  toFun := sig m x t
  map_zero' := sig_zero m x t
  map_add' := sig_add m x t

lemma sig_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ[X]) :
    sig m x t (∑ i ∈ s, F i) = ∑ i ∈ s, sig m x t (F i) :=
  map_sum (sigHom m x t) F s

lemma sig_eq_sum (P : ℕ[X]) :
    sig m x t P = ∑ i ∈ P.support, (P.coeff i : R) * (x ^ (i % m) * t ^ (i / m)) := rfl

variable {m}

/-- `sig` is multiplicative when the rows of the factors use at most `e₁`, `e₂` places with
`e₁ + e₂ ≤ m + 1`. -/
theorem sig_mul (hm : 0 < m) {P Q : ℕ[X]} {e1 e2 : ℕ} (hP : ∀ i, e1 ≤ i % m → P.coeff i = 0)
    (hQ : ∀ i, e2 ≤ i % m → Q.coeff i = 0) (h : e1 + e2 ≤ m + 1) :
    sig m x t (P * Q) = sig m x t P * sig m x t Q := by
  rw [mul_eq_sum_sum, sig_sum, sig_eq_sum m x t P, sig_eq_sum m x t Q, sum_mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.sum_def, sig_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hi' : i % m < e1 := by
    by_contra hc; exact (mem_support_iff.1 hi) (hP i (not_lt.1 hc))
  have hj' : j % m < e2 := by
    by_contra hc; exact (mem_support_iff.1 hj) (hQ j (not_lt.1 hc))
  have h1 : (i + j) % m = i % m + j % m := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + j) / m = i / m + j / m := by
    have : ¬ m ≤ i % m + j % m := by omega
    rw [Nat.add_div hm]; simp [this]
  rw [sig_monomial, h1, h2]
  push_cast
  ring

lemma sig_one : sig m x t (1 : ℕ[X]) = 1 := by
  rw [← monomial_zero_one, sig_monomial]; simp [Nat.zero_mod, Nat.zero_div]

lemma sig_C_mul (hm : 0 < m) (c : ℕ) (P : ℕ[X]) : sig m x t (C c * P) = c * sig m x t P := by
  rw [sig_mul x t hm (e1 := 1) (e2 := m) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (by omega)]
  · rw [← monomial_zero_left, sig_monomial]; simp [Nat.zero_mod, Nat.zero_div]
  · have : i ≠ 0 := by rintro rfl; simp at hi
    simp [this]
  · exact absurd (Nat.mod_lt i hm) (not_lt.2 hi)

lemma sig_X_pow_mul (hm : 0 < m) (j : ℕ) (P : ℕ[X]) :
    sig m x t (X ^ (m * j) * P) = t ^ j * sig m x t P := by
  rw [sig_mul x t hm (e1 := 1) (e2 := m) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (by omega)]
  · rw [← monomial_one_right_eq_X_pow, sig_monomial]; simp [Nat.mul_div_cancel_left _ hm]
  · have : i ≠ m * j := by rintro rfl; simp at hi
    simp [coeff_X_pow, this]
  · exact absurd (Nat.mod_lt i hm) (not_lt.2 hi)

/-- For a polynomial of degree `< m`, `sig` is the evaluation at `x`. -/
lemma sig_eq_eval₂ {P : ℕ[X]} (hP : ∀ i, m ≤ i → P.coeff i = 0) :
    sig m x t P = P.eval₂ (Nat.castRingHom R) x := by
  rw [sig_eq_sum, eval₂_eq_sum, Polynomial.sum_def]
  refine sum_congr rfl fun i hi ↦ ?_
  have : i < m := by
    by_contra hc; exact (mem_support_iff.1 hi) (hP i (not_lt.1 hc))
  rw [Nat.mod_eq_of_lt this, Nat.div_eq_of_lt this, pow_zero, mul_one]; rfl

/-- **Identities by Kronecker substitution.** An identity
`a₁b₁ + a₂b₂ + GQ = c + ℓW` between natural numbers, with bounds for the coefficients (so
that both sides have coefficients `< 2^K`) and for the lengths of the rows (so that no
product runs over a row), holds between the values of `sig`. -/
theorem sig_identity {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {a1 b1 a2 b2 G Q c l W : ℕ}
    (e : a1 * b1 + a2 * b2 + G * Q = c + l * W) {B1 B2 B3 : ℕ}
    (h1 : ∀ i, (up (2 ^ K) a1 * up (2 ^ K) b1).coeff i ≤ B1)
    (h2 : ∀ i, (up (2 ^ K) a2 * up (2 ^ K) b2).coeff i ≤ B2)
    (h3 : ∀ i, (up (2 ^ K) G * up (2 ^ K) Q).coeff i ≤ B3) (hB : B1 + B2 + B3 < 2 ^ K)
    (hR : ∀ i, c / (2 ^ K) ^ i % 2 ^ K + l * (W / (2 ^ K) ^ i % 2 ^ K) < 2 ^ K)
    {ea1 eb1 ea2 eb2 eG eQ : ℕ} (xa1 : Xs K m ea1 a1) (xb1 : Xs K m eb1 b1)
    (x1 : ea1 + eb1 ≤ m + 1) (xa2 : Xs K m ea2 a2) (xb2 : Xs K m eb2 b2)
    (x2 : ea2 + eb2 ≤ m + 1) (xG : Xs K m eG G) (xQ : Xs K m eQ Q) (x3 : eG + eQ ≤ m + 1)
    (x t : R) :
    sig m x t (up (2 ^ K) a1) * sig m x t (up (2 ^ K) b1) +
      sig m x t (up (2 ^ K) a2) * sig m x t (up (2 ^ K) b2) +
      sig m x t (up (2 ^ K) G) * sig m x t (up (2 ^ K) Q) =
    sig m x t (up (2 ^ K) c) + l * sig m x t (up (2 ^ K) W) := by
  have hB2 := two_le_pow hK
  have hpoly : up (2 ^ K) a1 * up (2 ^ K) b1 + up (2 ^ K) a2 * up (2 ^ K) b2 +
      up (2 ^ K) G * up (2 ^ K) Q = up (2 ^ K) c + C l * up (2 ^ K) W := by
    refine eq_of_eval_eq (B := 2 ^ K) (fun i ↦ ?_) (fun i ↦ ?_) ?_
    · rw [coeff_add, coeff_add]
      have := h1 i; have := h2 i; have := h3 i
      omega
    · rw [coeff_add, coeff_C_mul, up_coeff hB2, up_coeff hB2]; exact hR i
    · simp only [eval_add, eval_mul, eval_C, up_eval hB2]; exact e
  have xs : ∀ {e N : ℕ}, Xs K m e N → ∀ i, e ≤ i % m → (up (2 ^ K) N).coeff i = 0 :=
    fun h i hi ↦ by rw [up_coeff hB2]; exact h i hi
  have := congrArg (sig m x t) hpoly
  rwa [sig_add, sig_add, sig_add, sig_mul x t hm (xs xa1) (xs xb1) x1,
    sig_mul x t hm (xs xa2) (xs xb2) x2, sig_mul x t hm (xs xG) (xs xQ) x3,
    sig_C_mul x t hm] at this

end Sig

/-! ### Packing rows -/

/-- `a₀ + S(a₁ + S(a₂ + ⋯))`. -/
def asm (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L => Nat.add a (Nat.mul S (asm S L))

/-- The rows `a_j < (2^K)^f` (`f ≤ m`) with digits `< b`, packed with `S = (2^K)^m`. -/
theorem asm_spec {R : Type*} [CommSemiring R] (x t : R) {K m f b : ℕ} (hK : 0 < K) (hm : 0 < m)
    (hf : f ≤ m) (hb : 0 < b) : ∀ L : List ℕ, (∀ a ∈ L, a < (2 ^ K) ^ f ∧ Dg K b a) →
    Dg K b (asm ((2 ^ K) ^ m) L) ∧ Xs K m f (asm ((2 ^ K) ^ m) L) ∧
    asm ((2 ^ K) ^ m) L < ((2 ^ K) ^ m) ^ L.length ∧
    sig m x t (up (2 ^ K) (asm ((2 ^ K) ^ m) L)) =
      ∑ j ∈ range L.length, sig m x t (up (2 ^ K) (L.getD j 0)) * t ^ j := by
  have hB := two_le_pow hK
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨fun i ↦ by simpa [asm] using hb, fun i _ ↦ by simp [asm], by simp [asm], ?_⟩
    have : up (2 ^ K) 0 = 0 := (up_unique hB (fun i ↦ by simp) (by simp)).symm
    simp [asm, this, sig_zero]
  | cons a L ih =>
    intro hall
    obtain ⟨ha, hda⟩ := hall a (by simp)
    obtain ⟨h1, h2, h3, h4⟩ := ih fun a' ha' ↦ hall a' (by simp [ha'])
    have ham : a < (2 ^ K) ^ m := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by positivity) hf)
    have hup := up_concat hB (asm ((2 ^ K) ^ m) L) ham
    have hdig : ∀ i, (a + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L) / (2 ^ K) ^ i % 2 ^ K =
        if m ≤ i then asm ((2 ^ K) ^ m) L / (2 ^ K) ^ (i - m) % 2 ^ K
        else a / (2 ^ K) ^ i % 2 ^ K := fun i ↦ by
      rw [← up_coeff hB, hup, coeff_add, coeff_X_pow_mul', up_coeff hB, up_coeff hB]
      split_ifs with hi
      · rw [digit_eq_zero (by positivity) ham hi, zero_add]
      · rw [add_zero]
    change Dg K b (a + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L) ∧
      Xs K m f (a + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L) ∧
      a + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L < _ ∧
      sig m x t (up (2 ^ K) (a + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L)) = _
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [hdig]; split_ifs
      · exact h1 _
      · exact hda _
    · rw [hdig]; split_ifs with him
      · refine h2 _ ?_
        have : (i - m) % m = i % m := by
          conv_rhs => rw [← Nat.sub_add_cancel him, Nat.add_mod_right]
        omega
      · exact digit_eq_zero (by positivity) ha (le_trans hi (Nat.mod_le _ _))
    · rw [List.length_cons, pow_succ']
      calc a + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L
          < (2 ^ K) ^ m + (2 ^ K) ^ m * asm ((2 ^ K) ^ m) L := by omega
        _ = (2 ^ K) ^ m * (asm ((2 ^ K) ^ m) L + 1) := by ring
        _ ≤ (2 ^ K) ^ m * ((2 ^ K) ^ m) ^ L.length := Nat.mul_le_mul_left _ h3
    · rw [hup, sig_add, List.length_cons, sum_range_succ', List.getD_cons_zero, pow_zero, mul_one,
        add_comm]
      congr 1
      have := sig_X_pow_mul x t hm 1 (up (2 ^ K) (asm ((2 ^ K) ^ m) L))
      rw [mul_one] at this
      rw [this, h4, pow_one, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]; ring

end QSeries.Kron

end
