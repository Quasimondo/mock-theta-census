module

public import QSeries.Arithmetic.KronInt
import Mathlib.Tactic

/-!
# The dual sequences of v147 §1 for the remainder `c_κ` and for `π̃_κ`, and their evaluation

Polynomials in `Q` over `ℤ` (`Q` is `X`). `c_κ` is the remainder of v147 (`c₀ = c₁ = 0`,
`c_{κ+2} = Q^{κ+2}c_κ + Q·c_{κ+1} − Q^{κ+2}`), `π̃_κ` the sequence of v148 §4 (`π̃₀ = 0`,
`π̃₁ = Q`, `π̃_{κ+2} = Q^{κ+2}π̃_κ + Q·π̃_{κ+1} + Q^{κ+2}h_κ`, `h_κ = Σ_m [κ; m]Qᵐ`). For a
sequence with `ord x_κ ≥ ⌊κ/2⌋` the dual sequence `x̂_r` is defined by
`Q^{−⌊κ/2⌋}x_κ = Σ_{0≤r≤κ, r≡κ (2)} x̂_r·[κ; (κ − r)/2]`; here `x̂_r = y_r/Q^{⌊r/2⌋}` with
`y_κ = x_κ − Σ_{m≥1} Qᵐ[κ; m]y_{κ−2m}` (`n74_e_dual_spec`).

For the certificates the sequences are evaluated at `Q = 2^B` modulo `2^{BL}` by a computable
recursion on natural numbers (`n74_e_st`), whose correctness is `n74_e_st_spec`; the coefficient
bounds needed for decoding are `n74_e_tl_seq` and `n74_e_tl_y`.
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt

namespace MockTheta.N74

/-! ### The polynomials -/

/-- `x₀, x₁` given, `x_{n+2} = Q^{n+2}x_n + Q·x_{n+1} + Q^{n+2}s_n`. -/
noncomputable def n74_e_seq (s : ℕ → ℤ[X]) (x0 x1 : ℤ[X]) : ℕ → ℤ[X]
  | 0 => x0
  | 1 => x1
  | n + 2 => X ^ (n + 2) * n74_e_seq s x0 x1 n + X * n74_e_seq s x0 x1 (n + 1) + X ^ (n + 2) * s n

/-- The remainder `c_κ` of v147: `c₀ = c₁ = 0`, `c_{κ+2} = Q^{κ+2}c_κ + Q·c_{κ+1} − Q^{κ+2}`. -/
noncomputable def n74_e_c : ℕ → ℤ[X] := n74_e_seq (fun _ ↦ -1) 0 0

/-- `h_κ = Σ_m [κ; m]Qᵐ`. -/
noncomputable def n74_e_h (n : ℕ) : ℤ[X] := ∑ m ∈ range (n + 1), qChoose X n m * X ^ m

/-- `π̃_κ` of v148 §4: `π̃₀ = 0`, `π̃₁ = Q`, `π̃_{κ+2} = Q^{κ+2}π̃_κ + Q·π̃_{κ+1} + Q^{κ+2}h_κ`. -/
noncomputable def n74_e_pt : ℕ → ℤ[X] := n74_e_seq n74_e_h 0 X

/-- `y_n = x_n − Σ_{1≤m≤n/2} Qᵐ[n; m]y_{n−2m}`, so that `y_r = Q^{⌊r/2⌋}x̂_r`. -/
noncomputable def n74_e_y (x : ℕ → ℤ[X]) (n : ℕ) : ℤ[X] :=
  x n - ∑ m ∈ (range (n / 2)).attach,
    X ^ (m.1 + 1) * qChoose X n (m.1 + 1) * n74_e_y x (n - 2 * (m.1 + 1))
termination_by n
decreasing_by have := mem_range.1 m.2; omega

/-- The dual sequence `x̂_r = Q^{−⌊r/2⌋}y_r` (v147 §1). -/
noncomputable def n74_e_dual (x : ℕ → ℤ[X]) (r : ℕ) : ℤ[X] := n74_e_y x r /ₘ X ^ (r / 2)

lemma n74_e_y_eq (x : ℕ → ℤ[X]) (n : ℕ) : n74_e_y x n = x n - ∑ m ∈ range (n / 2),
    X ^ (m + 1) * qChoose X n (m + 1) * n74_e_y x (n - 2 * (m + 1)) := by
  rw [n74_e_y]
  congr 1
  exact sum_attach (range (n / 2)) fun m ↦
    X ^ (m + 1) * qChoose X n (m + 1) * n74_e_y x (n - 2 * (m + 1))

lemma n74_e_dvd_y {x : ℕ → ℤ[X]} (hx : ∀ n, X ^ (n / 2) ∣ x n) (n : ℕ) :
    X ^ (n / 2) ∣ n74_e_y x n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [n74_e_y_eq]
    refine dvd_sub (hx n) (dvd_sum fun m hm ↦ ?_)
    have hm' := mem_range.1 hm
    have h1 := ih (n - 2 * (m + 1)) (by omega)
    rw [show n / 2 = (m + 1) + (n - 2 * (m + 1)) / 2 by omega, pow_add]
    exact mul_dvd_mul (dvd_mul_right _ _) h1

lemma n74_e_X_pow_mul_dual {x : ℕ → ℤ[X]} (hx : ∀ n, X ^ (n / 2) ∣ x n) (r : ℕ) :
    X ^ (r / 2) * n74_e_dual x r = n74_e_y x r := by
  have h := modByMonic_add_div (n74_e_y x r) (X ^ (r / 2))
  rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow (r / 2))).2 (n74_e_dvd_y hx r), zero_add] at h
  exact h

lemma n74_e_coeff_dual {x : ℕ → ℤ[X]} (hx : ∀ n, X ^ (n / 2) ∣ x n) (r i : ℕ) :
    (n74_e_dual x r).coeff i = (n74_e_y x r).coeff (i + r / 2) := by
  rw [← n74_e_X_pow_mul_dual hx r, coeff_X_pow_mul]

/-- The defining relation of the dual sequence (v147 §1):
`x_κ = Q^{⌊κ/2⌋}·Σ_{m=0}^{⌊κ/2⌋} x̂_{κ−2m}·[κ; m]`, i.e. `r = κ − 2m`, `m = (κ − r)/2`. -/
theorem n74_e_dual_spec {x : ℕ → ℤ[X]} (hx : ∀ n, X ^ (n / 2) ∣ x n) (κ : ℕ) :
    x κ = X ^ (κ / 2) * ∑ m ∈ range (κ / 2 + 1), n74_e_dual x (κ - 2 * m) * qChoose X κ m := by
  rw [mul_sum]
  have : ∀ m ∈ range (κ / 2 + 1), X ^ (κ / 2) * (n74_e_dual x (κ - 2 * m) * qChoose X κ m) =
      X ^ m * qChoose X κ m * n74_e_y x (κ - 2 * m) := fun m hm ↦ by
    have hm' := mem_range.1 hm
    rw [← n74_e_X_pow_mul_dual hx, show κ / 2 = m + (κ - 2 * m) / 2 by omega, pow_add]
    ring
  rw [sum_congr rfl this, sum_range_succ', n74_e_y_eq]
  simp

/-- `X^{⌊n/2⌋}` divides every term of a sequence of the shape `n74_e_seq`. -/
lemma n74_e_dvd_seq (s : ℕ → ℤ[X]) (x0 x1 : ℤ[X]) : ∀ n, X ^ (n / 2) ∣ n74_e_seq s x0 x1 n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [n74_e_seq]
    have h1 := n74_e_dvd_seq s x0 x1 (n + 1)
    have e : (n + 2) / 2 = n / 2 + 1 := by omega
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact (pow_dvd_pow X (by omega)).mul_right _
    · rw [e, pow_succ, mul_comm (X ^ (n / 2)) X]
      exact mul_dvd_mul_left X ((pow_dvd_pow X (by omega)).trans h1)
    · exact (pow_dvd_pow X (by omega)).mul_right _

lemma n74_e_dvd_c (n : ℕ) : X ^ (n / 2) ∣ n74_e_c n := n74_e_dvd_seq _ _ _ n

lemma n74_e_dvd_pt (n : ℕ) : X ^ (n / 2) ∣ n74_e_pt n := n74_e_dvd_seq _ _ _ n

/-! ### Coefficient bounds -/

lemma n74_e_tl_seq (L : ℕ) {s : ℕ → ℤ[X]} {x0 x1 : ℤ[X]} (h0 : tl L x0 ≤ 1) (h1 : tl L x1 ≤ 4)
    (hs : ∀ n, tl L (s n) ≤ 4 ^ n) : ∀ n, tl L (n74_e_seq s x0 x1 n) ≤ 4 ^ n
  | 0 => by simpa [n74_e_seq] using h0
  | 1 => by simpa [n74_e_seq] using h1
  | n + 2 => by
    rw [n74_e_seq]
    have a := (tl_X_pow_mul L (n + 2) (n74_e_seq s x0 x1 n)).trans (n74_e_tl_seq L h0 h1 hs n)
    have b := (tl_X_mul L (n74_e_seq s x0 x1 (n + 1))).trans (n74_e_tl_seq L h0 h1 hs (n + 1))
    have c := (tl_X_pow_mul L (n + 2) (s n)).trans (hs n)
    refine (tl_add L _ _).trans ((Nat.add_le_add (tl_add L _ _) le_rfl).trans ?_)
    have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
    have : 4 ^ (n + 2) = 16 * 4 ^ n := by ring
    omega

lemma n74_e_tl_c (L n : ℕ) : tl L (n74_e_c n) ≤ 4 ^ n :=
  n74_e_tl_seq L (by simp) (by simp) (fun n ↦ by
    rw [tl_neg]; exact (tl_one L).trans (Nat.one_le_pow _ _ (by norm_num))) n

lemma n74_e_tl_h (L n : ℕ) : tl L (n74_e_h n) ≤ 4 ^ n := by
  refine (tl_sum L _ _).trans ?_
  calc ∑ m ∈ range (n + 1), tl L (qChoose X n m * X ^ m)
      ≤ ∑ m ∈ range (n + 1), n.choose m := sum_le_sum fun m _ ↦ by
        rw [mul_comm]; exact (tl_X_pow_mul L m _).trans (tl_qChoose L n m)
    _ = 2 ^ n := Nat.sum_range_choose n
    _ ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n

lemma n74_e_tl_pt (L n : ℕ) : tl L (n74_e_pt n) ≤ 4 ^ n :=
  n74_e_tl_seq L (by simp) (by simpa using (tl_X_pow L 1).trans (show 1 ≤ 4 by norm_num))
    (n74_e_tl_h L) n

/-- The bound `tl_L(y_n) ≤ 16ⁿ` for `n ≤ R`, given `tl_L(x_n) ≤ 4ⁿ` and the numerical
inequality `4ⁿ + Σ_{1≤m≤n/2} C(n, m)·16^{n−2m} ≤ 16ⁿ` for `n ≤ R`. -/
lemma n74_e_tl_y (L R : ℕ) {x : ℕ → ℤ[X]} (hx : ∀ n, tl L (x n) ≤ 4 ^ n)
    (hG : ∀ n ≤ R, 4 ^ n + ∑ m ∈ range (n / 2), n.choose (m + 1) * 16 ^ (n - 2 * (m + 1)) ≤
      16 ^ n) : ∀ n ≤ R, tl L (n74_e_y x n) ≤ 16 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [n74_e_y_eq]
    refine (tl_sub L _ _).trans (le_trans ?_ (hG n hn))
    refine Nat.add_le_add (hx n) ((tl_sum L _ _).trans (sum_le_sum fun m hm ↦ ?_))
    have hm' := mem_range.1 hm
    rw [mul_assoc]
    refine (tl_X_pow_mul L _ _).trans ((tl_mul L _ _).trans ?_)
    exact Nat.mul_le_mul (tl_qChoose L n (m + 1)) (ih _ (by omega) (by omega))

/-! ### Evaluation at `Q = 2^B` modulo `M` -/

/-- One Pascal step `[n+1; k] = [n; k−1] + Q^k[n; k]` at `Q = 2^B`, modulo `M`. -/
def n74_e_gAux (B M : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | p, _, [] => [p % M]
  | p, k, a :: l => (p + 2 ^ (B * k) * a) % M :: n74_e_gAux B M a (k + 1) l

/-- `Σ_{m<k} f m`. -/
def n74_e_rsum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n74_e_rsum f k + f k

/-- `y_n` at `Q = 2^B` modulo `M`, from `x_n`, the row `[n; ·]` and `y_{n−1}, …, y₀`. -/
def n74_e_ynew (B M n a : ℕ) (row hist : List ℕ) : ℕ :=
  (a + M - n74_e_rsum (fun m ↦ 2 ^ (B * (m + 1)) * row.getD (m + 1) 0 * hist.getD (2 * m + 1) 0)
    (n / 2) % M) % M

/-- The state after `n` steps: the row `[n; ·]`, the list `y_{n−1}, …, y₀`, `x_n`, `x_{n+1}`,
all at `Q = 2^B` modulo `M`. -/
def n74_e_st (B M : ℕ) (src : ℕ → List ℕ → ℕ) (a0 a1 : ℕ) : ℕ → List ℕ × List ℕ × ℕ × ℕ
  | 0 => ([1], [], a0, a1)
  | n + 1 =>
    match n74_e_st B M src a0 a1 n with
    | (row, hist, a, b) => (n74_e_gAux B M 0 0 row, n74_e_ynew B M n a row hist :: hist, b,
        (2 ^ (B * (n + 2)) * a + 2 ^ B * b + 2 ^ (B * (n + 2)) * src n row) % M)

lemma n74_e_gAux_getD (B M : ℕ) : ∀ (l : List ℕ) (p k i : ℕ), (n74_e_gAux B M p k l).getD i 0 =
    ((p :: l).getD i 0 + 2 ^ (B * (k + i)) * l.getD i 0) % M
  | [], p, k, i => by rcases i with _ | i <;> simp [n74_e_gAux]
  | a :: l, p, k, i => by
    rcases i with _ | i
    · simp [n74_e_gAux]
    · simp only [n74_e_gAux, List.getD_cons_succ]
      rw [n74_e_gAux_getD B M l a (k + 1) i, show k + 1 + i = k + (i + 1) by ring]

lemma n74_e_rsum_eq (f : ℕ → ℕ) (k : ℕ) : n74_e_rsum f k = ∑ m ∈ range k, f m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [n74_e_rsum, ih, sum_range_succ]

lemma n74_e_rsum_modEq {M : ℤ} (f : ℕ → ℕ) (g : ℕ → ℤ) (k : ℕ)
    (h : ∀ m < k, (f m : ℤ) ≡ g m [ZMOD M]) :
    (n74_e_rsum f k : ℤ) ≡ ∑ m ∈ range k, g m [ZMOD M] := by
  induction k with
  | zero => simp [n74_e_rsum]
  | succ k ih =>
    rw [n74_e_rsum, sum_range_succ]
    push_cast
    exact (ih fun m hm ↦ h m (by omega)).add (h k (by omega))

lemma n74_e_mod_modEq (a M : ℕ) : ((a % M : ℕ) : ℤ) ≡ a [ZMOD M] := by
  rw [Int.ModEq]; push_cast; exact Int.emod_emod_of_dvd _ dvd_rfl

lemma n74_e_eval_qChoose (B n k : ℕ) :
    (qChoose (X : ℤ[X]) n k).eval (2 ^ B) = qChoose ((2 : ℤ) ^ B) n k := by
  rw [← Polynomial.coe_evalRingHom, map_qChoose, coe_evalRingHom, eval_X]

lemma n74_e_ynew_spec (B M n a : ℕ) (hM : 0 < M) (x : ℕ → ℤ[X]) (row hist : List ℕ)
    (hrow : ∀ k, (row.getD k 0 : ℤ) ≡ qChoose ((2 : ℤ) ^ B) n k [ZMOD M])
    (hhist : ∀ j < n, (hist.getD j 0 : ℤ) ≡ (n74_e_y x (n - 1 - j)).eval (2 ^ B) [ZMOD M])
    (ha : (a : ℤ) ≡ (x n).eval (2 ^ B) [ZMOD M]) :
    (n74_e_ynew B M n a row hist : ℤ) ≡ (n74_e_y x n).eval (2 ^ B) [ZMOD M] := by
  set S := n74_e_rsum (fun m ↦ 2 ^ (B * (m + 1)) * row.getD (m + 1) 0 * hist.getD (2 * m + 1) 0)
    (n / 2)
  refine (n74_e_mod_modEq _ _).trans ?_
  have hlt : S % M ≤ a + M := (Nat.mod_lt _ hM).le.trans (by omega)
  rw [Nat.cast_sub hlt, n74_e_y_eq, eval_sub, eval_finsetSum]
  push_cast
  have hsum : (S : ℤ) ≡ ∑ m ∈ range (n / 2), (X ^ (m + 1) * qChoose X n (m + 1) *
      n74_e_y x (n - 2 * (m + 1))).eval (2 ^ B) [ZMOD M] := by
    refine n74_e_rsum_modEq _ _ _ fun m hm ↦ ?_
    simp only [eval_mul, eval_pow, eval_X, n74_e_eval_qChoose]
    push_cast
    rw [pow_mul]
    have e : n - 1 - (2 * m + 1) = n - 2 * (m + 1) := by omega
    exact ((Int.ModEq.refl _).mul (hrow (m + 1))).mul (e ▸ hhist (2 * m + 1) (by omega))
  have hS := (n74_e_mod_modEq S M).trans hsum
  have hM : ((M : ℕ) : ℤ) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.2 dvd_rfl
  have := (ha.add hM).sub hS
  simpa using this

/-- **Correctness of the evaluation.** If `a₀, a₁` and the source agree with `x₀, x₁, s_n` at
`Q = 2^B` modulo `M`, then so do all components of the state. -/
theorem n74_e_st_spec (B M : ℕ) (hM : 0 < M) (s : ℕ → ℤ[X]) (x0 x1 : ℤ[X]) (src : ℕ → List ℕ → ℕ)
    (a0 a1 : ℕ) (h0 : (a0 : ℤ) ≡ x0.eval (2 ^ B) [ZMOD M])
    (h1 : (a1 : ℤ) ≡ x1.eval (2 ^ B) [ZMOD M])
    (hs : ∀ n (row : List ℕ), (∀ k, (row.getD k 0 : ℤ) ≡ qChoose ((2 : ℤ) ^ B) n k [ZMOD M]) →
      (src n row : ℤ) ≡ (s n).eval (2 ^ B) [ZMOD M]) (n : ℕ) :
    (∀ k, ((n74_e_st B M src a0 a1 n).1.getD k 0 : ℤ) ≡ qChoose ((2 : ℤ) ^ B) n k [ZMOD M]) ∧
    (n74_e_st B M src a0 a1 n).2.1.length = n ∧
    (∀ j < n, ((n74_e_st B M src a0 a1 n).2.1.getD j 0 : ℤ) ≡
      (n74_e_y (n74_e_seq s x0 x1) (n - 1 - j)).eval (2 ^ B) [ZMOD M]) ∧
    ((n74_e_st B M src a0 a1 n).2.2.1 : ℤ) ≡ (n74_e_seq s x0 x1 n).eval (2 ^ B) [ZMOD M] ∧
    ((n74_e_st B M src a0 a1 n).2.2.2 : ℤ) ≡
      (n74_e_seq s x0 x1 (n + 1)).eval (2 ^ B) [ZMOD M] := by
  induction n with
  | zero =>
    refine ⟨fun k ↦ ?_, rfl, fun j hj ↦ by omega, by simpa [n74_e_seq, n74_e_st] using h0,
      by simpa [n74_e_seq, n74_e_st] using h1⟩
    rcases k with _ | k <;> simp [n74_e_st]
  | succ n ih =>
    obtain ⟨hrow, hlen, hhist, ha, hb⟩ := ih
    rw [n74_e_st]
    rcases hst : n74_e_st B M src a0 a1 n with ⟨row, hist, a, b⟩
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
      · simpa using n74_e_ynew_spec B M n a hM _ row hist hrow hhist ha
      · simp only [List.getD_cons_succ]
        have := hhist j (by omega)
        rwa [show n + 1 - 1 - (j + 1) = n - 1 - j by omega]
    · refine (n74_e_mod_modEq _ _).trans ?_
      rw [show n + 1 + 1 = n + 2 by ring, n74_e_seq]
      simp only [eval_add, eval_mul, eval_pow, eval_X]
      push_cast
      rw [← pow_mul]
      exact (((Int.ModEq.refl _).mul ha).add ((Int.ModEq.refl _).mul hb)).add
        ((Int.ModEq.refl _).mul (hs n row hrow))

end MockTheta.N74
