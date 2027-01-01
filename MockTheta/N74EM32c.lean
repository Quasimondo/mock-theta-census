module

public import MockTheta.N74EM32
public import MockTheta.Z2Frob
import Mathlib.Tactic

/-!
# Observation M32 (c) of v147: degree and leading coefficient of `ĉ_r`, `r ≡ 0 mod 6`, `r ≤ 120`

`deg y_n ≤ D_n = ⌊(n + 1)²/4⌋` for `y_n = Q^{⌊n/2⌋}ĉ_n` (`n74_e_natDegree_y`), and
`D_n = D_{n−2m−2} + (m + 1)(n − m)` exactly, so the reflected polynomials `y*_n = Q^{D_n}y_n(1/Q)`
satisfy the same recursion `y*_n = c*_n − Σ_m [n; m+1]·y*_{n−2m−2}` (the Gaussian binomials are
palindromic), with `c*_n = Q^{D_n}c_n(1/Q)` given by `c*_{n+2} = c*_n + Q^{⌊(n+1)/2⌋}c*_{n+1} −
Q^{D_n}` (`n74_e_ry_eq`, `n74_e_rc_spec`). The top coefficients of `y_r` are the low coefficients
of `y*_r`: the kernel evaluates all `y*_n`, `n ≤ 120`, at `Q = 2^{490}` modulo `2^{490·1240}`
(`n74_e_histR`) and checks `y*_r ≡ lc·Q^{K_r}` modulo `Q^{K_r+1}`, `K_r = D_r − deg y_r`, for the
twenty cases `r = 6, 12, …, 120` (`n74_e_checkR_true`).
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt

namespace MockTheta.N74

/-! ### Degrees -/

lemma n74_e_natDegree_c : ∀ n, (n74_e_c n).natDegree ≤ (n + 1) ^ 2 / 4
  | 0 => by simp [n74_e_c, n74_e_seq]
  | 1 => by simp [n74_e_c, n74_e_seq]
  | n + 2 => by
    have h0 := n74_e_natDegree_c n
    have h1 := n74_e_natDegree_c (n + 1)
    simp only [n74_e_c, n74_e_seq] at h0 h1 ⊢
    have e1 : (n + 2 + 1) ^ 2 = (n + 1) ^ 2 + 4 * n + 8 := by ring
    have e2 : (n + 2 + 1) ^ 2 = (n + 1 + 1) ^ 2 + 2 * n + 5 := by ring
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_pow_le (R := ℤ) (n + 2)
      omega
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := ℤ)
      omega
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_pow_le (R := ℤ) (n + 2)
      have : (-1 : ℤ[X]).natDegree = 0 := by simp
      omega

lemma n74_e_natDegree_y : ∀ n, (n74_e_y n74_e_c n).natDegree ≤ (n + 1) ^ 2 / 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [n74_e_y_eq]
    refine (natDegree_sub_le _ _).trans (max_le (n74_e_natDegree_c n) ?_)
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hm' := mem_range.1 hm
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 * (m + 1) := ⟨n - 2 * (m + 1), by omega⟩
    have h1 := ih t (by omega)
    simp only [Function.comp_apply]
    rw [show t + 2 * (m + 1) - 2 * (m + 1) = t by omega]
    have h2 : (qChoose (X : ℤ[X]) (t + 2 * (m + 1)) (m + 1)).natDegree ≤
        (m + 1) * (t + 2 * (m + 1) - (m + 1)) := natDegree_qChoose.le
    have h3 := natDegree_X_pow_le (R := ℤ) (m + 1)
    have e : (t + 2 * (m + 1) + 1) ^ 2 = (t + 1) ^ 2 + 4 * ((m + 1) * t) + 4 * (m + 1) +
      4 * (m + 1) ^ 2 := by ring
    have e2 : (m + 1) * (t + 2 * (m + 1) - (m + 1)) = (m + 1) * t + (m + 1) ^ 2 := by
      rw [show t + 2 * (m + 1) - (m + 1) = t + (m + 1) by omega]; ring
    refine natDegree_mul_le.trans ?_
    refine (Nat.add_le_add natDegree_mul_le le_rfl).trans ?_
    omega

/-! ### The reflected sequences -/

/-- `D_n = ⌊(n + 1)²/4⌋`, the degree bound of `c_n` and `y_n`. -/
def n74_e_D (n : ℕ) : ℕ := (n + 1) ^ 2 / 4

lemma n74_e_D_two (n : ℕ) : n74_e_D (n + 2) = (n + 2) + n74_e_D n := by
  unfold n74_e_D
  have e : (n + 2 + 1) ^ 2 = (n + 1) ^ 2 + 4 * n + 8 := by ring
  omega

lemma n74_e_D_one (n : ℕ) : n74_e_D (n + 2) = ((n + 1) / 2 + 1) + n74_e_D (n + 1) := by
  unfold n74_e_D
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have e1 : (k + k + 2 + 1) ^ 2 = 4 * (k ^ 2 + 3 * k + 2) + 1 := by ring
    have e2 : (k + k + 1 + 1) ^ 2 = 4 * (k ^ 2 + 2 * k + 1) := by ring
    omega
  · have e1 : (2 * k + 1 + 2 + 1) ^ 2 = 4 * (k ^ 2 + 4 * k + 4) := by ring
    have e2 : (2 * k + 1 + 1 + 1) ^ 2 = 4 * (k ^ 2 + 3 * k + 2) + 1 := by ring
    omega

lemma n74_e_D_sub (t m : ℕ) :
    n74_e_D (t + 2 * (m + 1)) = (m + 1) * (t + 2 * (m + 1) - (m + 1)) + (m + 1) + n74_e_D t := by
  unfold n74_e_D
  rw [show t + 2 * (m + 1) - (m + 1) = t + (m + 1) by omega]
  have e : (t + 2 * (m + 1) + 1) ^ 2 = 4 * ((m + 1) * (t + (m + 1)) + (m + 1)) + (t + 1) ^ 2 := by
    ring
  omega

/-- `c*_n = Q^{D_n}c_n(1/Q)`: `c*₀ = c*₁ = 0`,
`c*_{n+2} = c*_n + Q^{⌊(n+1)/2⌋}c*_{n+1} − Q^{D_n}`. -/
noncomputable def n74_e_rc : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 0
  | n + 2 => n74_e_rc n + X ^ ((n + 1) / 2) * n74_e_rc (n + 1) - X ^ n74_e_D n

lemma n74_e_reflect_X_pow_self (k : ℕ) : reflect k ((X : ℤ[X]) ^ k) = 1 := by
  rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]

lemma n74_e_rc_spec : ∀ n, n74_e_rc n = reflect (n74_e_D n) (n74_e_c n)
  | 0 => by simp [n74_e_rc, n74_e_c, n74_e_seq]
  | 1 => by simp [n74_e_rc, n74_e_c, n74_e_seq]
  | n + 2 => by
    have h0 := n74_e_rc_spec n
    have h1 := n74_e_rc_spec (n + 1)
    have d0 : (n74_e_c n).natDegree ≤ n74_e_D n := n74_e_natDegree_c n
    have d1 : (n74_e_c (n + 1)).natDegree ≤ n74_e_D (n + 1) := n74_e_natDegree_c (n + 1)
    rw [n74_e_rc, h0, h1]
    change _ = reflect (n74_e_D (n + 2)) (X ^ (n + 2) * n74_e_c n + X * n74_e_c (n + 1) +
      X ^ (n + 2) * -1)
    rw [reflect_add, reflect_add]
    have t1 : reflect (n74_e_D (n + 2)) (X ^ (n + 2) * n74_e_c n) =
        reflect (n74_e_D n) (n74_e_c n) := by
      rw [n74_e_D_two, reflect_mul _ _ (natDegree_X_pow_le _) d0, n74_e_reflect_X_pow_self,
        one_mul]
    have t2 : reflect (n74_e_D (n + 2)) (X * n74_e_c (n + 1)) =
        X ^ ((n + 1) / 2) * reflect (n74_e_D (n + 1)) (n74_e_c (n + 1)) := by
      rw [n74_e_D_one, reflect_mul _ _ (natDegree_X_le.trans (Nat.le_add_left 1 _)) d1]
      congr 1
      have hX := reflect_monomial (R := ℤ) ((n + 1) / 2 + 1) 1
      rw [pow_one, revAt_le (Nat.le_add_left 1 _), Nat.add_sub_cancel] at hX
      exact hX
    have t3 : reflect (n74_e_D (n + 2)) ((X : ℤ[X]) ^ (n + 2) * -1) = -X ^ n74_e_D n := by
      rw [mul_neg_one, reflect_neg, reflect_monomial, revAt_le (by rw [n74_e_D_two]; omega),
        n74_e_D_two]
      congr 2
      omega
    rw [t1, t2, t3]
    ring

lemma n74_e_reflect_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, reflect_add, ih]

/-- The reflected `y*_n = Q^{D_n}y_n(1/Q)` satisfy `y*_n = c*_n − Σ_m [n; m+1]·y*_{n−2m−2}`. -/
lemma n74_e_ry_eq (n : ℕ) : reflect (n74_e_D n) (n74_e_y n74_e_c n) = n74_e_rc n -
    ∑ m ∈ range (n / 2), qChoose X n (m + 1) *
      reflect (n74_e_D (n - 2 * (m + 1))) (n74_e_y n74_e_c (n - 2 * (m + 1))) := by
  rw [n74_e_y_eq, reflect_sub, n74_e_rc_spec, n74_e_reflect_sum]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have hm' := mem_range.1 hm
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 * (m + 1) := ⟨n - 2 * (m + 1), by omega⟩
  rw [show t + 2 * (m + 1) - 2 * (m + 1) = t by omega]
  have hq : (qChoose (X : ℤ[X]) (t + 2 * (m + 1)) (m + 1)).natDegree ≤
      (m + 1) * (t + 2 * (m + 1) - (m + 1)) := natDegree_qChoose.le
  have hP : (X ^ (m + 1) * qChoose (X : ℤ[X]) (t + 2 * (m + 1)) (m + 1)).natDegree ≤
      (m + 1) * (t + 2 * (m + 1) - (m + 1)) + (m + 1) := by
    refine natDegree_mul_le.trans ?_
    have := natDegree_X_pow_le (R := ℤ) (m + 1)
    omega
  have hy : (n74_e_y n74_e_c t).natDegree ≤ n74_e_D t := n74_e_natDegree_y t
  rw [n74_e_D_sub, reflect_mul _ _ hP hy, add_comm _ (m + 1),
    reflect_mul _ _ (natDegree_X_pow_le _) hq, n74_e_reflect_X_pow_self, one_mul,
    MockTheta.Z2.zf_qChoose_reflect (by omega)]

/-! ### Evaluation at `Q = 2^B` modulo `M` -/

/-- `y*_n` at `Q = 2^B` modulo `M`, from `c*_n`, the row `[n; ·]` and `y*_{n−1}, …, y*₀`. -/
def n74_e_ynewR (M a : ℕ) (n : ℕ) (row hist : List ℕ) : ℕ :=
  (a + M - n74_e_rsum (fun m ↦ row.getD (m + 1) 0 * hist.getD (2 * m + 1) 0) (n / 2) % M) % M

/-- The state after `n` steps: the row `[n; ·]`, the list `y*_{n−1}, …, y*₀`, `c*_n`, `c*_{n+1}`,
all at `Q = 2^B` modulo `M`. -/
def n74_e_stR (B M : ℕ) : ℕ → List ℕ × List ℕ × ℕ × ℕ
  | 0 => ([1], [], 0, 0)
  | n + 1 =>
    match n74_e_stR B M n with
    | (row, hist, a, b) => (n74_e_gAux B M 0 0 row, n74_e_ynewR M a n row hist :: hist, b,
        (a + 2 ^ (B * ((n + 1) / 2)) * b + (M - 2 ^ (B * n74_e_D n) % M)) % M)

lemma n74_e_ynewR_spec (B M n a : ℕ) (hM : 0 < M) (row hist : List ℕ)
    (hrow : ∀ k, (row.getD k 0 : ℤ) ≡ qChoose ((2 : ℤ) ^ B) n k [ZMOD M])
    (hhist : ∀ j < n, (hist.getD j 0 : ℤ) ≡ (reflect (n74_e_D (n - 1 - j))
      (n74_e_y n74_e_c (n - 1 - j))).eval (2 ^ B) [ZMOD M])
    (ha : (a : ℤ) ≡ (n74_e_rc n).eval (2 ^ B) [ZMOD M]) :
    (n74_e_ynewR M a n row hist : ℤ) ≡
      (reflect (n74_e_D n) (n74_e_y n74_e_c n)).eval (2 ^ B) [ZMOD M] := by
  set S := n74_e_rsum (fun m ↦ row.getD (m + 1) 0 * hist.getD (2 * m + 1) 0) (n / 2)
  refine (n74_e_mod_modEq _ _).trans ?_
  have hlt : S % M ≤ a + M := (Nat.mod_lt _ hM).le.trans (by omega)
  rw [Nat.cast_sub hlt, n74_e_ry_eq, eval_sub, eval_finsetSum]
  push_cast
  have hsum : (S : ℤ) ≡ ∑ m ∈ range (n / 2), (qChoose X n (m + 1) *
      reflect (n74_e_D (n - 2 * (m + 1))) (n74_e_y n74_e_c (n - 2 * (m + 1)))).eval (2 ^ B)
      [ZMOD M] := by
    refine n74_e_rsum_modEq _ _ _ fun m hm ↦ ?_
    simp only [eval_mul, n74_e_eval_qChoose]
    push_cast
    have e : n - 1 - (2 * m + 1) = n - 2 * (m + 1) := by omega
    exact (hrow (m + 1)).mul (e ▸ hhist (2 * m + 1) (by omega))
  have hS := (n74_e_mod_modEq S M).trans hsum
  have hM : ((M : ℕ) : ℤ) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.2 dvd_rfl
  have := (ha.add hM).sub hS
  simpa using this

/-- **Correctness of the evaluation** of the reflected sequences. -/
theorem n74_e_stR_spec (B M : ℕ) (hM : 0 < M) (n : ℕ) :
    (∀ k, ((n74_e_stR B M n).1.getD k 0 : ℤ) ≡ qChoose ((2 : ℤ) ^ B) n k [ZMOD M]) ∧
    (n74_e_stR B M n).2.1.length = n ∧
    (∀ j < n, ((n74_e_stR B M n).2.1.getD j 0 : ℤ) ≡
      (reflect (n74_e_D (n - 1 - j)) (n74_e_y n74_e_c (n - 1 - j))).eval (2 ^ B) [ZMOD M]) ∧
    ((n74_e_stR B M n).2.2.1 : ℤ) ≡ (n74_e_rc n).eval (2 ^ B) [ZMOD M] ∧
    ((n74_e_stR B M n).2.2.2 : ℤ) ≡ (n74_e_rc (n + 1)).eval (2 ^ B) [ZMOD M] := by
  induction n with
  | zero =>
    refine ⟨fun k ↦ ?_, rfl, fun j hj ↦ by omega, by simp [n74_e_rc, n74_e_stR],
      by simp [n74_e_rc, n74_e_stR]⟩
    rcases k with _ | k <;> simp [n74_e_stR]
  | succ n ih =>
    obtain ⟨hrow, hlen, hhist, ha, hb⟩ := ih
    rw [n74_e_stR]
    rcases hst : n74_e_stR B M n with ⟨row, hist, a, b⟩
    rw [hst] at hrow hlen hhist ha hb
    simp only at hrow hlen hhist ha hb ⊢
    refine ⟨fun k ↦ ?_, by simp [hlen], fun j hj ↦ ?_, hb, ?_⟩
    · rw [n74_e_gAux_getD]
      refine (n74_e_mod_modEq _ _).trans ?_
      rcases k with _ | k
      · simpa using hrow 0
      · simp only [List.getD_cons_succ, zero_add]
        push_cast
        rw [qChoose_succ_succ, pow_mul]
        exact (hrow k).add ((Int.ModEq.refl _).mul (hrow (k + 1)))
    · rcases j with _ | j
      · simpa using n74_e_ynewR_spec B M n a hM row hist hrow hhist ha
      · simp only [List.getD_cons_succ]
        have := hhist j (by omega)
        rwa [show n + 1 - 1 - (j + 1) = n - 1 - j by omega]
    · refine (n74_e_mod_modEq _ _).trans ?_
      rw [show n + 1 + 1 = n + 2 by ring, n74_e_rc]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X]
      have hlt : 2 ^ (B * n74_e_D n) % M ≤ M := (Nat.mod_lt _ hM).le
      have h5 := n74_e_mod_modEq (2 ^ (B * n74_e_D n)) M
      have hM0 : ((M : ℕ) : ℤ) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.2 dvd_rfl
      have key := ((ha.add ((Int.ModEq.refl ((2 : ℤ) ^ (B * ((n + 1) / 2)))).mul hb)).add
        hM0).sub h5
      rw [Nat.cast_add, Nat.cast_sub hlt, ← add_sub_assoc]
      push_cast at key ⊢
      rw [← pow_mul, ← pow_mul]
      simpa using key

/-! ### The certificate -/

/-- `y*_n` for `n ≤ 120` (in the order `y*₁₂₀, …, y*₀`) at `Q = 2^{490}` modulo `2^{490·1240}`. -/
def n74_e_histR : List ℕ := (n74_e_stR 490 (2 ^ (490 * 1240)) 121).2.1

/-- `d_r + ⌊r/2⌋` with `d_r = r/2 + n(3n + 1)/2`, `n = r/3 − 1`: the expected degree of `y_r`. -/
def n74_e_D0 (r : ℕ) : ℕ := r / 2 + (r / 3 - 1) * (3 * (r / 3 - 1) + 1) / 2 + r / 2

/-- The expected leading coefficient `2(−1)^{n+1}`, `n = r/3 − 1`. -/
def n74_e_lc (r : ℕ) : ℤ := 2 * (-1) ^ (r / 3 - 1 + 1)

/-- One case `r`: `y*_r ≡ lc·Q^{K}` modulo `Q^{K+1}` at `Q = 2^{490}`, `K = D_r − D0_r`. -/
def n74_e_caseR (hist : List ℕ) (r : ℕ) : Bool :=
  decide (n74_e_D0 r ≤ n74_e_D r) && decide (n74_e_D r - n74_e_D0 r + 1 ≤ 1240) &&
  ((((hist.getD (120 - r) 0 : ℕ) : ℤ) - 2 ^ (490 * (n74_e_D r - n74_e_D0 r)) * n74_e_lc r) %
    2 ^ (490 * (n74_e_D r - n74_e_D0 r + 1)) == 0)

/-- All twenty cases `r = 6, 12, …, 120`. -/
def n74_e_checkR : Bool := (List.range 20).all fun t ↦ n74_e_caseR n74_e_histR (6 * (t + 1))

set_option maxRecDepth 100000 in
theorem n74_e_checkR_true : n74_e_checkR = true := by decide +kernel

set_option exponentiation.threshold 600 in
lemma n74_e_histR_spec (r : ℕ) (hr : r ≤ 120) :
    ((n74_e_histR.getD (120 - r) 0 : ℕ) : ℤ) ≡ (reflect (n74_e_D r)
      (n74_e_y n74_e_c r)).eval (2 ^ 490) [ZMOD (2 : ℤ) ^ (490 * 1240)] := by
  have := (n74_e_stR_spec 490 (2 ^ (490 * 1240)) (Nat.pos_of_ne_zero (by positivity)) 121).2.2.1
    (120 - r) (by omega)
  rw [show 121 - 1 - (120 - r) = r by omega] at this
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

set_option exponentiation.threshold 600 in
/-- **Observation M32 (c)** (v147): `ĉ_r` is a polynomial, and for `r ≡ 0 mod 6`, `6 ≤ r ≤ 120`,
its degree is `r/2 + n(3n + 1)/2` with `n = r/3 − 1` and its leading coefficient is `2(−1)^{n+1}`.

Scope: in `ℤ[Q]`; `ĉ_r` is `n74_e_dual n74_e_c r`, a polynomial by construction (`ℤ[X]`) with
`Q^{⌊κ/2⌋}·Σ ĉ_{κ−2m}[κ; m] = c_κ` (`n74_e_dual_spec`); `r = 0` is excluded (there `n = −1`).
Kernel-checked (`n74_e_checkR_true`) through the reflected sequence; the interpretation via the
pentagonal series is not a statement and is not formalised.

[formalises: v147 Observation M32 (c)] -/
theorem n74_e_observationM32_c (r : ℕ) (h6 : r % 6 = 0) (hr1 : 6 ≤ r) (hr2 : r ≤ 120) :
    (n74_e_dual n74_e_c r).natDegree = r / 2 + (r / 3 - 1) * (3 * (r / 3 - 1) + 1) / 2 ∧
    (n74_e_dual n74_e_c r).leadingCoeff = 2 * (-1) ^ (r / 3 - 1 + 1) := by
  have hc := n74_e_checkR_true
  simp only [n74_e_checkR, List.all_eq_true, List.mem_range] at hc
  obtain ⟨t, rfl⟩ : ∃ t, r = 6 * (t + 1) := ⟨r / 6 - 1, by omega⟩
  have hcase := hc t (by omega)
  simp only [n74_e_caseR, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcase
  obtain ⟨⟨hD0, hK⟩, hmod⟩ := hcase
  set r := 6 * (t + 1)
  set d := r / 2 + (r / 3 - 1) * (3 * (r / 3 - 1) + 1) / 2
  set lc : ℤ := 2 * (-1) ^ (r / 3 - 1 + 1)
  set K := n74_e_D r - n74_e_D0 r
  set ry := reflect (n74_e_D r) (n74_e_y n74_e_c r)
  have hD0d : n74_e_D0 r = d + r / 2 := rfl
  have hlc : n74_e_lc r = lc := rfl
  rw [hlc] at hmod
  -- the low coefficients of `y*_r`
  have hdeg := n74_e_natDegree_y r
  have hty : ∀ L, tl L (n74_e_y n74_e_c r) ≤ 16 ^ 120 := fun L ↦
    (n74_e_tl_y _ 121 (n74_e_tl_c _) n74_e_hG r (by omega)).trans
      (Nat.pow_le_pow_right (by norm_num) hr2)
  have hlow : ∀ i < K + 1, ry.coeff i = (X ^ K * C lc).coeff i := by
    intro i hi
    have hf := coeff_eq_zero_of_dvd (B := 490) (L := K + 1) (f := ry - X ^ K * C lc)
      (fun j hj ↦ by
        have h1 : |ry.coeff j| ≤ 16 ^ 120 := by
          rw [coeff_reflect]
          have := abs_coeff_le_tl (n74_e_y n74_e_c r) (Nat.lt_succ_self (revAt (n74_e_D r) j))
          have h2 : ((tl (revAt (n74_e_D r) j).succ (n74_e_y n74_e_c r) : ℕ) : ℤ) ≤ 16 ^ 120 := by
            exact_mod_cast hty _
          linarith
        have h2 : |(X ^ K * C lc).coeff j| ≤ 2 := by
          rw [coeff_X_pow_mul', coeff_C]
          split_ifs <;> simp [lc, abs_mul]
        have h3 : |(ry - X ^ K * C lc).coeff j| ≤ 16 ^ 120 + 2 := by
          rw [coeff_sub]; exact (abs_sub _ _).trans (by linarith)
        have h4 : (2 : ℤ) * (16 ^ 120 + 2) < 2 ^ 490 := by norm_num
        linarith) (by
        have e : (ry - X ^ K * C lc).eval (2 ^ 490) =
            ry.eval (2 ^ 490) - 2 ^ (490 * K) * lc := by
          simp [pow_mul]
        rw [e]
        have h1 : ry.eval (2 ^ 490) ≡ ((n74_e_histR.getD (120 - r) 0 : ℕ) : ℤ)
            [ZMOD 2 ^ (490 * (K + 1))] :=
          ((n74_e_histR_spec r hr2).symm).of_dvd
            (pow_dvd_pow 2 (Nat.mul_le_mul_left 490 hK))
        have h3 : (2 : ℤ) ^ (490 * (K + 1)) ∣
            ((n74_e_histR.getD (120 - r) 0 : ℕ) : ℤ) - 2 ^ (490 * K) * lc :=
          Int.dvd_of_emod_eq_zero hmod
        have h4 := dvd_add h1.symm.dvd h3
        rwa [show ry.eval (2 ^ 490) - ((n74_e_histR.getD (120 - r) 0 : ℕ) : ℤ) +
          (((n74_e_histR.getD (120 - r) 0 : ℕ) : ℤ) - 2 ^ (490 * K) * lc) =
          ry.eval (2 ^ 490) - 2 ^ (490 * K) * lc by ring] at h4) i hi
    rw [coeff_sub, sub_eq_zero] at hf
    exact hf
  -- back to `ĉ_r`
  have hval : ∀ k, d ≤ k → (n74_e_dual n74_e_c r).coeff k = if k = d then lc else 0 := by
    intro k hk
    rw [n74_e_coeff_dual n74_e_dvd_c]
    by_cases hkD : k + r / 2 ≤ n74_e_D r
    · have hrev : revAt (n74_e_D r) (n74_e_D r - (k + r / 2)) = k + r / 2 := by
        rw [revAt_le (by omega)]; omega
      have := hlow (n74_e_D r - (k + r / 2)) (by omega)
      rw [coeff_reflect, hrev, coeff_X_pow_mul', coeff_C] at this
      rw [this]
      by_cases hkd : k = d
      · subst hkd; simp [K, hD0d]
      · simp only [hkd, ↓reduceIte]
        split_ifs with h1 h2 <;> first | rfl | omega
    · have hk2 : (r + 1) ^ 2 / 4 < k + r / 2 := by unfold n74_e_D at hkD; omega
      have hdD : d + r / 2 ≤ n74_e_D r := hD0d ▸ hD0
      have hkd : ¬ k = d := fun h ↦ by rw [h] at hkD; omega
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [hkd, ↓reduceIte]
  have hlc0 : lc ≠ 0 := by simp [lc]
  have hnd : (n74_e_dual n74_e_c r).natDegree = d := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by simpa [hval d le_rfl] using hlc0)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk' : d < k := by exact_mod_cast hk
    rw [hval k hk'.le]
    simp only [show ¬ k = d by omega, ↓reduceIte]
  refine ⟨hnd, ?_⟩
  rw [leadingCoeff, hnd, hval d le_rfl]
  simp only [↓reduceIte]

end MockTheta.N74
