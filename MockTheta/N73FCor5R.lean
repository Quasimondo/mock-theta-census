module

public import MockTheta.N73FT106W
public import QSeries.Analytic.TaylorExpPolyRat
import Mathlib.Tactic

/-!
# v98 Corollary 5 whole: the values `D_j⁺(−k)` are rational

`t_n(q) = (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ` is an integer polynomial in `q` (`n73f_tPoly`), so the
Taylor series in `w` of `t_n(e(w))` and of `e(κw)` (`κ ∈ ℚ`) have `m`-th coefficient in
`(2πi)ᵐ·ℚ` (`QSeries.Analytic.ratSer`); hence so has the series `N69.n69_c_ser j 1 1` of
`𝒢(−qʲ; q)` at `q = e(w)`, and by Corollary 5 (a) (`n73f_corollary5_a`) `D_j⁺(−k) ∈ ℚ`.
The coefficient of `wᵏ` only involves the terms `n ≤ k` (`n73f_D_trunc`).
-/

@[expose] public section

open Complex Finset PowerSeries QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- `t_n(q) = (−qʲ)ⁿq^{n(n+1)/2}(q;q)ₙ` as an integer polynomial. -/
def n73f_tPoly (j n : ℕ) : Polynomial ℤ :=
  (-Polynomial.X ^ j) ^ n * Polynomial.X ^ (n * (n + 1) / 2) *
    ∏ i ∈ range n, (1 - Polynomial.X ^ (i + 1))

lemma n73f_tPoly_aeval (j n : ℕ) (q : ℂ) :
    Polynomial.aeval q (n73f_tPoly j n) = N55.n55d_t j q n := by
  simp [n73f_tPoly, N55.n55d_t, N55.n55d_qq_eq, map_prod]

lemma n73f_c_f_eq (j n : ℕ) :
    N69.n69_c_f j 1 n = fun w ↦ Polynomial.aeval (cexp (2 * π * I * w)) (n73f_tPoly j n) := by
  funext w
  simp [N69.n69_c_f, n73f_tPoly_aeval]

lemma n73f_c_f_mem (j n : ℕ) : taylorSer (N69.n69_c_f j 1 n) ∈ (ratSer (2 * π * I)).range := by
  rw [n73f_c_f_eq]
  exact taylorSer_aeval_cexp_mem _ _

/-- The series of `𝒢(−qʲ; q)` at `q = e(w)` has `m`-th coefficient in `(2πi)ᵐ·ℚ`. -/
lemma n73f_c_ser_mem (j : ℕ) : N69.n69_c_ser j 1 1 ∈ (ratSer (2 * π * I)).range := by
  rw [mem_range_ratSer_iff]
  intro m
  have hS : ∑ n ∈ range ((m + 1) * 1), taylorSer (N69.n69_c_f j 1 n) ∈
      (ratSer (2 * π * I)).range := Subring.sum_mem _ fun n _ ↦ n73f_c_f_mem j n
  obtain ⟨r, hr⟩ := (mem_range_ratSer_iff _ _).1 hS m
  refine ⟨r, ?_⟩
  rw [← hr, N69.n69_c_ser, coeff_mk, map_sum]
  simp only [coeff_taylorSer]

lemma n73f_exp_mem (κ : ℚ) :
    taylorSer (fun w ↦ cexp (2 * π * I * w * κ)) ∈ (ratSer (2 * π * I)).range := by
  have h : (fun w ↦ cexp (2 * π * I * w * κ)) = fun w ↦ cexp (2 * π * I * κ * w) := by
    funext w; ring_nf
  rw [h]
  exact taylorSer_cexp_rat_mem _ κ

/-- From `Σ_k (2πi)ᵏ/k!·D(−k)wᵏ = S` with `S ∈ ratSer (2πi)`: every `D(−k)` is rational. -/
lemma n73f_rat_of_ser {D : ℂ → ℂ} {S : PowerSeries ℂ} (hS : S ∈ (ratSer (2 * π * I)).range)
    (h : PowerSeries.mk (fun k ↦ (2 * π * I) ^ k / k.factorial * D (-(k : ℂ))) = S) (k : ℕ) :
    ∃ r : ℚ, D (-(k : ℂ)) = r := by
  obtain ⟨r, hr⟩ := (mem_range_ratSer_iff _ _).1 hS k
  have hk := congrArg (coeff k) h
  rw [coeff_mk, hr] at hk
  have hπ : (2 * π * I : ℂ) ^ k ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  refine ⟨k.factorial * r, ?_⟩
  push_cast
  field_simp at hk
  exact hk

/-- The coefficient of `wᵏ` in `A·𝒢(−qʲ; q)` only uses the terms `n ≤ k` of the series. -/
lemma n73f_coeff_trunc (A : PowerSeries ℂ) (j k : ℕ) :
    coeff k (A * N69.n69_c_ser j 1 1) =
      coeff k (A * ∑ n ∈ range (k + 1), taylorSer (N69.n69_c_f j 1 n)) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ k := by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega
  rw [N69.n69_c_coeff_ser IsPrimitiveRoot.one one_pos j (N := k + 1) (by omega)]

/-- `D_j⁺(−k) = k!/(2πi)ᵏ·[wᵏ](e(κ_jw)·Σ_{n ≤ k} t_n(e(w)))`, `κ₁ = 11/60`, `κ₂ = 59/60`. -/
lemma n73f_D_trunc (k : ℕ) :
    n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i1 (-(k : ℂ)) = k.factorial / (2 * π * I) ^ k *
      coeff k (taylorSer (fun w ↦ cexp (2 * π * I * w * (11 / 60))) *
        ∑ n ∈ range (k + 1), taylorSer (N69.n69_c_f 0 1 n)) ∧
    n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i3 (-(k : ℂ)) = k.factorial / (2 * π * I) ^ k *
      coeff k (taylorSer (fun w ↦ cexp (2 * π * I * w * (59 / 60))) *
        ∑ n ∈ range (k + 1), taylorSer (N69.n69_c_f 1 1 n)) := by
  have hπ : (2 * π * I : ℂ) ^ k ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  obtain ⟨-, h1, h3, -⟩ := n73f_corollary5_a
  have e1 := congrArg (coeff k) h1
  have e3 := congrArg (coeff k) h3
  rw [coeff_mk, n73f_coeff_trunc] at e1 e3
  constructor
  · rw [← e1]; field_simp
  · rw [← e3]; field_simp

/-! ### The table of v98 Corollary 5 -/

/-- The monomials `(a, m)` of `t_n(q) = Σ a·qᵐ` for `j ≤ 1`, `n ≤ 5`. -/
def n73f_tl : ℕ → ℕ → List (ℤ × ℕ)
  | 0, 0 => [(1, 0)]
  | 0, 1 => [(-1, 1), (1, 2)]
  | 0, 2 => [(1, 3), (-1, 4), (-1, 5), (1, 6)]
  | 0, 3 => [(-1, 6), (1, 7), (1, 8), (-1, 10), (-1, 11), (1, 12)]
  | 0, 4 => [(1, 10), (-1, 11), (-1, 12), (2, 15), (-1, 18), (-1, 19), (1, 20)]
  | 0, 5 => [(-1, 15), (1, 16), (1, 17), (-1, 20), (-1, 21), (-1, 22), (1, 23), (1, 24), (1, 25),
      (-1, 28), (-1, 29), (1, 30)]
  | 1, 0 => [(1, 0)]
  | 1, 1 => [(-1, 2), (1, 3)]
  | 1, 2 => [(1, 5), (-1, 6), (-1, 7), (1, 8)]
  | 1, 3 => [(-1, 9), (1, 10), (1, 11), (-1, 13), (-1, 14), (1, 15)]
  | 1, 4 => [(1, 14), (-1, 15), (-1, 16), (2, 19), (-1, 22), (-1, 23), (1, 24)]
  | 1, 5 => [(-1, 20), (1, 21), (1, 22), (-1, 25), (-1, 26), (-1, 27), (1, 28), (1, 29), (1, 30),
      (-1, 33), (-1, 34), (1, 35)]
  | _, _ => []

lemma n73f_tl_eq {j n : ℕ} (hj : j ≤ 1) (hn : n ≤ 5) :
    n73f_tPoly j n = intMonoSum (n73f_tl j n) := by
  interval_cases j <;> interval_cases n <;>
    simp [n73f_tPoly, n73f_tl, intMonoSum, prod_range_succ] <;> ring

lemma n73f_tl_sum {j k : ℕ} (hj : j ≤ 1) (hk : k ≤ 5) :
    ∑ n ∈ range (k + 1), n73f_tPoly j n =
      intMonoSum ((List.range (k + 1)).flatMap (n73f_tl j)) := by
  induction k with
  | zero =>
    rw [sum_range_one, n73f_tl_eq hj (by norm_num)]
    simp [intMonoSum]
  | succ k ih =>
    rw [sum_range_succ, ih (by omega), List.range_succ (n := k + 1), List.flatMap_append,
      intMonoSum_append, n73f_tl_eq hj hk]
    simp [intMonoSum]

/-- `D_j⁺(−k) = Σ_{n ≤ k} Σ_{(a,m) ∈ t_n} a·(κ_j + m)ᵏ` (`κ₁ = 11/60`, `κ₂ = 59/60`), `k ≤ 5`. -/
lemma n73f_D_table_sum {k : ℕ} (hk : k ≤ 5) :
    n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i1 (-(k : ℂ)) =
      (((List.range (k + 1)).flatMap (n73f_tl 0)).map
        fun p ↦ (p.1 : ℚ) * (11 / 60 + p.2) ^ k).sum ∧
    n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i3 (-(k : ℂ)) =
      (((List.range (k + 1)).flatMap (n73f_tl 1)).map
        fun p ↦ (p.1 : ℚ) * (59 / 60 + p.2) ^ k).sum := by
  have hπ : (2 * π * I : ℂ) ^ k ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero)
  have hf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have key : ∀ j : ℕ, j ≤ 1 → ∀ κ : ℂ,
      coeff k (taylorSer (fun w ↦ cexp (2 * π * I * w * κ)) *
        ∑ n ∈ range (k + 1), taylorSer (N69.n69_c_f j 1 n)) =
      (2 * π * I) ^ k / k.factorial *
        (((List.range (k + 1)).flatMap (n73f_tl j)).map
          fun p ↦ (p.1 : ℂ) * (κ + p.2) ^ k).sum := by
    intro j hj κ
    have hs : ∑ n ∈ range (k + 1), taylorSer (N69.n69_c_f j 1 n) =
        taylorSer (fun w ↦ Polynomial.aeval (cexp (2 * π * I * w))
          (intMonoSum ((List.range (k + 1)).flatMap (n73f_tl j)))) := by
      rw [← n73f_tl_sum hj hk]
      simp_rw [n73f_c_f_eq, map_sum]
      rw [taylorSer_sum]
      intro n _
      exact (((n73f_tPoly j n).differentiable_aeval (𝕜 := ℂ)).comp (by fun_prop :
        Differentiable ℂ fun w : ℂ ↦ cexp (2 * π * I * w))).analyticAt 0
    have he : (fun w ↦ cexp (2 * π * I * w * κ)) = fun w ↦ cexp (2 * π * I * κ * w) := by
      funext w; ring_nf
    rw [hs, he, coeff_cexp_mul_taylorSer_intMonoSum]
  have hS : ∀ (j : ℕ) (κ : ℚ),
      (((List.range (k + 1)).flatMap (n73f_tl j)).map
        fun p ↦ (p.1 : ℂ) * ((κ : ℂ) + p.2) ^ k).sum =
      ((((List.range (k + 1)).flatMap (n73f_tl j)).map
        fun p ↦ (p.1 : ℚ) * (κ + p.2) ^ k).sum : ℚ) := by
    intro j κ
    rw [Rat.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp
  obtain ⟨d1, d3⟩ := n73f_D_trunc k
  have h1 := hS 0 (11 / 60)
  have h3 := hS 1 (59 / 60)
  rw [show ((11 / 60 : ℚ) : ℂ) = 11 / 60 by push_cast; ring] at h1
  rw [show ((59 / 60 : ℚ) : ℂ) = 59 / 60 by push_cast; ring] at h3
  refine ⟨?_, ?_⟩
  · rw [d1, key 0 (by norm_num), h1]; field_simp
  · rw [d3, key 1 le_rfl, h3]; field_simp

/-- **The table of v98 Corollary 5**: `D₁⁺(−k)` and `D₂⁺(−k)` for `k = 0, …, 5`. -/
lemma n73f_D_table (k : Fin 6) :
    n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i1 (-((k : ℕ) : ℂ)) =
      ((![1, 71 / 60, 26641 / 3600, 21806711 / 216000, 31824197281 / 12960000,
        72548879885351 / 777600000] : Fin 6 → ℚ) k : ℂ) ∧
    n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i3 (-((k : ℕ) : ℂ)) =
      ((![1, 119 / 60, 42961 / 3600, 35294759 / 216000, 51491202721 / 12960000,
        117386849808599 / 777600000] : Fin 6 → ℚ) k : ℂ) := by
  obtain ⟨d1, d3⟩ := n73f_D_table_sum (k := k) (by omega)
  rw [d1, d3]
  constructor <;> norm_cast <;> fin_cases k <;> decide +kernel

/-- **v98 Corollary 5 (a)**, the rationality: `D_j⁺(−k) ∈ ℚ`, computed from the terms `n ≤ k`.

Scope: `D_j⁺ = n73fDPlus` for `U₁` as in `n73f_corollary5_a`; "computed from the terms `n ≤ k`"
is the formula of `n73f_D_trunc` (the coefficient of `wᵏ`, `t = −2πiw`). -/
theorem n73f_corollary5_rat (k : ℕ) :
    (∃ r : ℚ, n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i1 (-(k : ℂ)) = r) ∧
    (∃ r : ℚ, n73fDPlus (n73f_kap 1) (n73f_AU 1) n73f_i3 (-(k : ℂ)) = r) ∧
    type_of% (n73f_D_trunc k) := by
  obtain ⟨-, h1, h3, -⟩ := n73f_corollary5_a
  have e1 := n73f_exp_mem (11 / 60)
  have e3 := n73f_exp_mem (59 / 60)
  push_cast at e1 e3
  exact ⟨n73f_rat_of_ser (Subring.mul_mem _ e1 (n73f_c_ser_mem 0)) h1 k,
    n73f_rat_of_ser (Subring.mul_mem _ e3 (n73f_c_ser_mem 1)) h3 k, n73f_D_trunc k⟩

/-- **v98 Corollary 5 (a)**, whole.

Scope: as in `n73f_corollary5_a` (statement in the variable `w`, `t = −2πiw`, for `U₁` of v95)
and `n73f_corollary5_rat` (rationality, and the coefficient formula from the terms `n ≤ k`).
[formalises: v98 Corollary 5 (a)] -/
theorem n73f_corollary5_a_whole :
    type_of% n73f_corollary5_a ∧ type_of% n73f_corollary5_rat :=
  ⟨n73f_corollary5_a, n73f_corollary5_rat⟩

/-- **v98 Corollary 5**, both parts with the rationality.

Scope: as in `n73f_corollary5_a_whole` and `n73f_corollary5_b` (`N = n73f_WC 1`,
`L_{k+1}(k + 1)` the continued `L_ε` of Lemma P77); the table for `k ≤ 5` is `n73f_D_table`.
[formalises: v98 Corollary 5] -/
theorem n73f_corollary5_whole :
    type_of% n73f_corollary5_a_whole ∧ type_of% n73f_corollary5_b ∧ type_of% n73f_D_table :=
  ⟨n73f_corollary5_a_whole, n73f_corollary5_b, n73f_D_table⟩

end MockTheta.N73
