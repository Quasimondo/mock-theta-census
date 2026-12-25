module

public import MockTheta.R161
public import MockTheta.N77IM58Obs
public import QSeries.LinearAlgebra.PowerSeriesBitsDiv
import Mathlib.Tactic

/-!
# v182 Observation M58 (a): the ranks, in bounded degree

The class of d1151 (`𝔉(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n)`): its six census
members are combinations of `D = 𝔉(0, 0)`, `X = 𝔉(2, 2)`, `f₀`, `f₁`, `1` (Corollary 32 of v161),
and `D, X, f₀, f₁, 1` satisfy no polynomial relation of degree `≤ 14`. Modulo `2` they are
dependent (`D ≡ (1 + q)X` by Corollary 32 (f)), so the kernel check is made on
`X, 𝔉(2, 4), f₀, f₁, 1` (degree `≤ 16`, coefficients below `q^100`, the denominators `1/(−q)_n`
by `QSeries.LinearAlgebra.divBin2`), and Corollary 32 (f) carries it back. The class of d1152:
five members with `Ψ(0), Ψ(2), Ψ(4), 1` satisfy no relation of degree `≤ 17`
(`N77.n77_ii_FA_noRel`).
-/

@[expose] public section

open Finset PowerSeries QSeries.LinearAlgebra
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N25 MockTheta.Theorem31 MockTheta.N75

/-! ### `1/(−q; q)_n` in `ℤ⟦X⟧` -/

/-- `1/(−q; q)_n`. -/
def n77_xx_inv (n : ℕ) : ℤ⟦X⟧ := PowerSeries.invOfUnit (n25_dposPoch n) 1

lemma n77_xx_mul_inv (n : ℕ) : n25_dposPoch n * n77_xx_inv n = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [n25_dposPoch, map_prod])

lemma n77_xx_ι_inv (n : ℕ) : n25_dι (n77_xx_inv n) = ((-(pp : ℚ⸨X⸩); pp)_n)⁻¹ := by
  rw [← n25_dι_posPoch]
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, n77_xx_mul_inv, map_one])

lemma n77_xx_inv_succ (n : ℕ) :
    n77_xx_inv (n + 1) * (1 + X ^ (n + 1)) = n77_xx_inv n := by
  have h := n77_xx_mul_inv (n + 1)
  rw [n25_dposPoch, prod_range_succ, ← n25_dposPoch] at h
  calc n77_xx_inv (n + 1) * (1 + X ^ (n + 1))
      = n77_xx_inv (n + 1) * (1 + X ^ (n + 1)) * (n25_dposPoch n * n77_xx_inv n) := by
        rw [n77_xx_mul_inv, mul_one]
    _ = n25_dposPoch n * (1 + X ^ (n + 1)) * n77_xx_inv (n + 1) * n77_xx_inv n := by ring
    _ = n77_xx_inv n := by rw [h, one_mul]

/-! ### The terms and their truncations -/

lemma n77_xx_t_eq (d e m n : ℕ) :
    rk_t (K := ℚ) 2 (-1) 2 1 1 (2 * (d : ℤ)) (2 * (e : ℤ)) (m, n) =
      n25_dι (X ^ n77_ii_ex d e m n * n77_xx_inv m * n77_xx_inv n) := by
  have h1 : m * n ≤ m * m + n * n + d * m + e * n := by nlinarith [sq_nonneg ((m : ℤ) - n)]
  have hx : rk_E 2 (-1) 2 (2 * (d : ℤ)) (2 * (e : ℤ)) m n = ((n77_ii_ex d e m n : ℕ) : ℤ) := by
    rw [rk_E, n77_ii_ex, Nat.cast_sub h1]
    push_cast
    exact Int.ediv_eq_of_eq_mul_left two_ne_zero (by ring)
  rw [rk_t, hx, zpow_natCast, map_mul, map_mul, map_pow, n25_dι_X, n77_xx_ι_inv, n77_xx_ι_inv]
  simp only [map_one, one_pow, one_mul]
  rw [div_eq_mul_inv, mul_inv, mul_assoc]

lemma n77_xx_φ_eq (e n : ℕ) :
    rk_φ (K := ℚ) 2 1 (2 * (e : ℤ)) n = n25_dι (X ^ (n * n + e * n) * n77_xx_inv n) := by
  have hx : (2 * (n : ℤ) ^ 2 + 2 * e * n) / 2 = ((n * n + e * n : ℕ) : ℤ) := by
    push_cast
    exact Int.ediv_eq_of_eq_mul_left two_ne_zero (by ring)
  rw [rk_φ, hx, zpow_natCast, map_mul, map_pow, n25_dι_X, n77_xx_ι_inv]
  simp only [map_one, one_pow, one_mul]
  rw [div_eq_mul_inv]

lemma n77_xx_G_summable (d e : ℕ) : Summable fun p : ℕ × ℕ ↦
    n25_dι (X ^ n77_ii_ex d e p.1 p.2 * n77_xx_inv p.1 * n77_xx_inv p.2) := by
  convert rk_summable (K := ℚ) (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) 1 1
    (d := 2 * (d : ℤ)) (e := 2 * (e : ℤ)) ⟨d - 1, by ring⟩ ⟨e - 1, by ring⟩ using 1
  funext p
  exact (n77_xx_t_eq d e p.1 p.2).symm

lemma n77_xx_P_summable (e : ℕ) : Summable fun n : ℕ ↦
    n25_dι (X ^ (n * n + e * n) * n77_xx_inv n) := by
  convert rk_summable_φ (K := ℚ) (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) 1
    (e := 2 * (e : ℤ)) ⟨e - 1, by ring⟩ using 1
  funext n
  exact (n77_xx_φ_eq e n).symm

lemma n77_xx_G_eq (d e : ℕ) : rk_G (K := ℚ) (2 * (d : ℤ)) (2 * (e : ℤ)) =
    ∑' p : ℕ × ℕ, n25_dι (X ^ n77_ii_ex d e p.1 p.2 * n77_xx_inv p.1 * n77_xx_inv p.2) :=
  tsum_congr fun p ↦ n77_xx_t_eq d e p.1 p.2

lemma n77_xx_P_eq (e : ℕ) : rk_P (K := ℚ) (2 * (e : ℤ)) =
    ∑' n : ℕ, n25_dι (X ^ (n * n + e * n) * n77_xx_inv n) :=
  tsum_congr fun n ↦ n77_xx_φ_eq e n

/-- The truncation of `𝔉(2d, 2e)` (box `B`). -/
def n77_xx_TG (B d e : ℕ) : ℤ⟦X⟧ :=
  ∑ m ∈ range B, n77_xx_inv m * ∑ n ∈ range B, X ^ n77_ii_ex d e m n * n77_xx_inv n

/-- The truncation of `Φ(2e)`. -/
def n77_xx_TP (B e : ℕ) : ℤ⟦X⟧ := ∑ n ∈ range B, X ^ (n * n + e * n) * n77_xx_inv n

lemma n77_xx_G_neg (d e : ℕ) {k : ℤ} (hk : k < 0) :
    (rk_G (K := ℚ) (2 * (d : ℤ)) (2 * (e : ℤ))).coeff k = 0 := by
  rw [n77_xx_G_eq]; exact n77_ii_tsum_ι_neg _ (n77_xx_G_summable d e) hk

lemma n77_xx_P_neg (e : ℕ) {k : ℤ} (hk : k < 0) :
    (rk_P (K := ℚ) (2 * (e : ℤ))).coeff k = 0 := by
  rw [n77_xx_P_eq]; exact n77_ii_tsum_ι_neg _ (n77_xx_P_summable e) hk

lemma n77_xx_G_coeff {d e K B : ℕ} (hB : 2 * K ≤ B * B) {k : ℕ} (hk : k < K) :
    (rk_G (K := ℚ) (2 * (d : ℤ)) (2 * (e : ℤ))).coeff (k : ℤ) =
      ((coeff k (n77_xx_TG B d e) : ℤ) : ℚ) := by
  rw [n77_xx_G_eq, n77_ii_tsum_ι _ (n77_xx_G_summable d e) (range B ×ˢ range B) (K := K)
    (fun p hp k hk ↦ ?_) hk]
  · rw [n77_xx_TG, sum_product]
    congr 2
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring
  · rw [mul_assoc]
    refine n77_ii_coeff_Xpow_mul _ (n77_ii_ex_ge hB ?_) hk
    simp only [mem_product, mem_range, not_and_or, not_lt] at hp
    exact hp

lemma n77_xx_P_coeff {e K B : ℕ} (hB : K ≤ B * B) {k : ℕ} (hk : k < K) :
    (rk_P (K := ℚ) (2 * (e : ℤ))).coeff (k : ℤ) = ((coeff k (n77_xx_TP B e) : ℤ) : ℚ) := by
  rw [n77_xx_P_eq, n77_ii_tsum_ι _ (n77_xx_P_summable e) (range B)
    (K := K) (fun n hn k hk ↦ n77_ii_coeff_Xpow_mul _ (n77_ii_sq_ge hB hn e) hk) hk]
  rfl

/-! ### Reduction modulo `2` -/

/-- `a/(−q; q)_m` modulo `2` below `q^K`, bit-packed. -/
def n77_xx_divP (K m a : ℕ) : ℕ := (List.range m).foldl (fun L i ↦ divBin2 K (i + 1) L) a

lemma n77_xx_rep_divP {K a : ℕ} (m : ℕ) {T : ℤ⟦X⟧} (ha : Rep2 K a (n77_ii_μ T)) :
    Rep2 K (n77_xx_divP K m a) (n77_ii_μ (n77_xx_inv m * T)) := by
  induction m with
  | zero =>
    have : n77_xx_inv 0 = 1 := by simpa [n25_dposPoch] using n77_xx_mul_inv 0
    simpa [n77_xx_divP, this] using ha
  | succ m ih =>
    rw [n77_xx_divP, List.range_succ, List.foldl_append, ← n77_xx_divP]
    refine rep2_divBin (Nat.succ_pos m) ih ?_
    rw [← n77_xx_inv_succ m, map_mul, map_mul, map_mul]
    simp only [map_add, map_one, map_pow, map_X, Nat.succ_eq_add_one]
    ring

/-- `𝔉(2d, 2e)` modulo `2` below `q^K`. -/
def n77_xx_G2 (K B d e : ℕ) : ℕ :=
  sum2 B fun m ↦ n77_xx_divP K m
    (sum2 B fun n ↦ n77_ii_sh K (n77_ii_ex d e m n) (n77_xx_divP K n 1))

/-- `Φ(2e)` modulo `2` below `q^K`. -/
def n77_xx_P2 (K B e : ℕ) : ℕ := sum2 B fun n ↦ n77_ii_sh K (n * n + e * n) (n77_xx_divP K n 1)

lemma n77_xx_rep_inv {K : ℕ} (hK : 0 < K) (n : ℕ) :
    Rep2 K (n77_xx_divP K n 1) (n77_ii_μ (n77_xx_inv n)) := by
  simpa using n77_xx_rep_divP n (n77_ii_rep_one hK)

lemma n77_xx_rep_G {K : ℕ} (hK : 0 < K) (B d e : ℕ) :
    Rep2 K (n77_xx_G2 K B d e) (n77_ii_μ (n77_xx_TG B d e)) := by
  rw [n77_xx_TG, map_sum]
  refine rep2_sum K B _ _ fun m _ ↦ ?_
  refine n77_xx_rep_divP m ?_
  rw [map_sum]
  refine rep2_sum K B _ _ fun n _ ↦ ?_
  rw [map_mul, map_pow, map_X]
  exact n77_ii_rep_sh (n77_xx_rep_inv hK n)

lemma n77_xx_rep_P {K : ℕ} (hK : 0 < K) (B e : ℕ) :
    Rep2 K (n77_xx_P2 K B e) (n77_ii_μ (n77_xx_TP B e)) := by
  rw [n77_xx_TP, map_sum]
  refine rep2_sum K B _ _ fun n _ ↦ ?_
  rw [map_mul, map_pow, map_X]
  exact n77_ii_rep_sh (n77_xx_rep_inv hK n)

/-! ### The kernel check and the absence of relations -/

/-- `X = 𝔉(2, 2)` (d1243), `𝔉(2, 4)` (d1268), `f₀ = Φ(0)`, `f₁ = Φ(2)`, `1`. -/
def n77_xx_G5 : Fin 5 → ℚ⸨X⸩ := ![rk_G 2 2, rk_G 2 4, rk_P 0, rk_P 2, 1]

/-- Their truncations. -/
def n77_xx_T5 : Fin 5 → ℤ⟦X⟧ :=
  ![n77_xx_TG 15 1 1, n77_xx_TG 15 1 2, n77_xx_TP 15 0, n77_xx_TP 15 1, 1]

/-- Their reductions modulo `2` below `q^100`, bit-packed. -/
def n77_xx_g5 : Fin 5 → ℕ :=
  ![n77_xx_G2 100 15 1 1, n77_xx_G2 100 15 1 2, n77_xx_P2 100 15 0, n77_xx_P2 100 15 1, 1]

lemma n77_xx_chk5 : indep2 (relBits 100 16 (List.ofFn n77_xx_g5)) = true := by decide +kernel

/-- `𝔉(2, 2), 𝔉(2, 4), f₀, f₁, 1` satisfy no polynomial relation of degree `≤ 16`. -/
theorem n77_xx_G5_noRel (P : Fin 5 → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ 16)
    (hrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_xx_G5 s = 0) : P = 0 := by
  refine n77_ii_nprel (K := 100) n77_xx_G5 n77_xx_T5 n77_xx_g5 ?_ ?_ ?_ n77_xx_chk5 P hP hrel
  · intro s k hk
    fin_cases s
    · simpa [n77_xx_G5] using n77_xx_G_neg 1 1 hk
    · simpa [n77_xx_G5] using n77_xx_G_neg 1 2 hk
    · simpa [n77_xx_G5] using n77_xx_P_neg 0 hk
    · simpa [n77_xx_G5] using n77_xx_P_neg 1 hk
    · exact n77_ii_one_neg k hk
  · intro s k hk
    fin_cases s
    · simpa [n77_xx_G5, n77_xx_T5] using n77_xx_G_coeff (d := 1) (e := 1) (B := 15) (by norm_num) hk
    · simpa [n77_xx_G5, n77_xx_T5] using n77_xx_G_coeff (d := 1) (e := 2) (B := 15) (by norm_num) hk
    · simpa [n77_xx_G5, n77_xx_T5] using n77_xx_P_coeff (e := 0) (B := 15) (by norm_num) hk
    · simpa [n77_xx_G5, n77_xx_T5] using n77_xx_P_coeff (e := 1) (B := 15) (by norm_num) hk
    · exact n77_ii_one_co k
  · intro s
    refine Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun s ↦ Fin.cases ?_
      (fun s ↦ Fin.cases ?_ (fun s ↦ s.elim0) s) s) s) s) s <;>
    simp only [n77_xx_g5, n77_xx_T5, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · exact n77_xx_rep_G (by norm_num) 15 1 1
    · exact n77_xx_rep_G (by norm_num) 15 1 2
    · exact n77_xx_rep_P (by norm_num) 15 0
    · exact n77_xx_rep_P (by norm_num) 15 1
    · exact n77_ii_rep_one (by norm_num)

/-- `D = 𝔉(0, 0)` (d1151), `X = 𝔉(2, 2)` (d1243), `f₀`, `f₁`, `1`. -/
def n77_xx_F5 : Fin 5 → ℚ⸨X⸩ := ![rk_G 0 0, rk_G 2 2, rk_P 0, rk_P 2, 1]

lemma n77_xx_deg_le {p q : Polynomial ℚ} {a b c : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) (h : a + b ≤ c) : (p * q).natDegree ≤ c :=
  (Polynomial.natDegree_mul_le_of_le hp hq).trans h

/-- `D, X, f₀, f₁, 1` satisfy no polynomial relation of degree `≤ 14`: by Corollary 32 (f) of
v161, `D = (1 + q)X + 2q(1 − q)𝔉(2, 4) − 4(f₁ − 1)`, and `n77_xx_G5_noRel`. -/
theorem n77_xx_F5_noRel (P : Fin 5 → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ 14)
    (hrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_xx_F5 s = 0) : P = 0 := by
  set Q : Fin 5 → Polynomial ℚ := ![P 1 + (1 + Polynomial.X) * P 0,
    2 * Polynomial.X * (1 - Polynomial.X) * P 0, P 2, P 3 - 4 * P 0, P 4 + 4 * P 0] with hQdef
  have hD := (corollary32 (K := ℚ)).2.2.2.2.2.2.2
  have hQrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (Q s) * n77_xx_G5 s = 0 := by
    simp only [Fin.sum_univ_five, n77_xx_F5, n77_xx_G5, hQdef, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_sub, map_one, map_ofNat,
      Polynomial.aeval_X] at hrel ⊢
    rw [hD] at hrel
    linear_combination hrel
  have h1X : (1 + Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by compute_degree!
  have h2X : (2 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ).natDegree ≤ 2 := by
    compute_degree!
  have h4 : (4 : Polynomial ℚ).natDegree ≤ 0 := by simp
  have hQd : ∀ s, (Q s).natDegree ≤ 16 := by
    intro s
    refine Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun s ↦ Fin.cases ?_
      (fun s ↦ Fin.cases ?_ (fun s ↦ s.elim0) s) s) s) s) s <;>
    simp only [hQdef, Matrix.cons_val_zero, Matrix.cons_val_succ]
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le ((hP 1).trans (by norm_num))
        (n77_xx_deg_le h1X (hP 0) (by norm_num)))
    · exact n77_xx_deg_le h2X (hP 0) (by norm_num)
    · exact (hP 2).trans (by norm_num)
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((hP 3).trans (by norm_num))
        (n77_xx_deg_le h4 (hP 0) (by norm_num)))
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le ((hP 4).trans (by norm_num))
        (n77_xx_deg_le h4 (hP 0) (by norm_num)))
  have hQ := n77_xx_G5_noRel Q hQd hQrel
  have e1 := congrFun hQ 1
  simp only [hQdef, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at e1
  have hX : (2 * Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 2) h
    norm_num at this
  have h0 : P 0 = 0 := (mul_eq_zero.1 e1).resolve_left hX
  have e0 := congrFun hQ 0
  have e2 := congrFun hQ 2
  have e3 := congrFun hQ 3
  have e4 := congrFun hQ 4
  simp only [hQdef, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Pi.zero_apply, h0, mul_zero, add_zero, sub_zero] at e0 e2 e3 e4
  funext s
  refine Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun s ↦ Fin.cases ?_
    (fun s ↦ Fin.cases ?_ (fun s ↦ s.elim0) s) s) s) s) s
  · exact h0
  · exact e0
  · exact e2
  · exact e3
  · exact e4

/-- **Observation M58** (v182), the class of d1152 (`𝔊(d, e) = Σ_{m,n≥0}
q^{m²−mn+n²+(dm+en)/2}(−q)_m(−q)_n`, `Ψ(e) = Σ_n q^{n²+en/2}(−q)_n`, `S_d = A_d(0)` the
diagonals), with the ranks of (a):
(a) the relations among d1152, `𝔊(0, 2)`, `𝔊(0, 4)`, d1244, d1269, d1329, `Ψ(0), Ψ(2), Ψ(4), 1`
with polynomial coefficients of degree `≤ 14` are the multiples of the relation of Lemma P176 (b);
the class of d1151 has rank 2 over its single sums: its six members are combinations of
`D = 𝔉(0, 0)`, `X = 𝔉(2, 2)` and `f₀, f₁, 1` (Corollary 32 of v161, `RK.corollary32`), and
`D, X, f₀, f₁, 1` satisfy no relation of degree `≤ 14`; the class of d1152 has rank at least 5:
its five members other than d1152 with `Ψ(0), Ψ(2), Ψ(4), 1` satisfy no relation of degree
`≤ 17`; (b), (c) and the algebra of (d) as in `N77.n77_ii_obsM58`.

Scope: in `ℚ((q))`, the indices of the class of d1152 by their halves (`rk_GG d e = 𝔊(2d, 2e)`,
`rk_Ψ e = Ψ(2e)`); the ranks are read in bounded degree (no relation with polynomial coefficients
of degree `≤ 14`, resp. `≤ 17`; the text's own check had bounded degree too), not over `ℚ(q)`;
the single sums are `f₀, f₁, 1` and `Ψ(0), Ψ(2), Ψ(4), 1`; proved by elimination modulo `2` in the
kernel (for the class of d1151 on `X, 𝔉(2, 4), f₀, f₁, 1` below `q^100`, since `D ≡ (1 + q)X`
modulo `2`). Not formalised: the comparison with d1151 after (c) and the asymptotics and numerics
of (d).
[formalises: v182 Observation M58 (a with ranks in bounded degree, b, c and the algebra of d)] -/
theorem n77_xx_obsM58 :
    (∀ P : Fin 10 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 14) →
      (∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_F10 s = 0 ↔
        ∃ c : Polynomial ℚ, ∀ s, P s = c * n77_ii_R10 s)) ∧
    (∀ P : Fin 5 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 14) →
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_xx_F5 s = 0 → P = 0) ∧
    (∀ P : Fin 9 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 17) →
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FA s = 0 → P = 0) ∧
    (∀ P : Fin 7 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 16) →
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FB s = 0 → P = 0) ∧
    (∀ P : Fin 5 → Polynomial ℚ, (∀ s, (P s).natDegree ≤ 12) →
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_FC s = 0 → P = 0) ∧
    (∀ d : ℕ, ∃ P : Fin 6 → Polynomial ℚ, P ≠ 0 ∧
      ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * n77_ii_F6 d s = 0) ∧
    (n75_C / Real.pi = 2 * Real.goldenRatio / √(50 - 14 * √5) ∧
      (50 - 14 * √5) * (50 + 14 * √5) = 1520 ∧ (1520 : ℕ) = 16 * 95 ∧
      (∀ r : ℚ, r * r ≠ 1520) ∧ ∀ r : ℚ, 5 * (r * r) ≠ 1520) :=
  ⟨n77_ii_obsM58.1, n77_xx_F5_noRel, n77_ii_FA_noRel, n77_ii_obsM58.2.1, n77_ii_obsM58.2.2.1,
    n77_ii_obsM58.2.2.2.1, n77_ii_obsM58.2.2.2.2⟩

end MockTheta.N77
