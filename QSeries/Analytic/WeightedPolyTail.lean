module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Polynomials in `t` with polynomial coefficients in `s` of weighted degree `≤ 2m`

For `p ∈ ℂ[s][t]` write `p = Σ_m c_m(s)·tᵐ`. The weight condition `WDeg2 p` is
`deg c_m ≤ 2m` for every `m`. It is closed under sums, products, scalar multiples and powers.
Under `u := |t|·(1 + |s|)² ≤ 4` every term obeys `|c_m(s)tᵐ| ≤ ‖c_m‖₁·uᵐ`, so

* `norm_eval_le_sum_mul_pow`: `|c(s)| ≤ ‖c‖₁·(1 + |s|)^d` for `deg c ≤ d`
  (`‖c‖₁` the sum of the moduli of the coefficients);
* `wdeg2_tail_le`: `|p(s, t) − Σ_{m<N} c_m(s)tᵐ| ≤ C·u^N` with `C` depending only on `p` and `N`.

This is the bookkeeping of expansions in a window `|s| ≤ |t|^{−1/2}`: a term `tᵐ·s^j` with
`j ≤ 2m` is bounded there, and the tail of order `N` is `O(|t|^N(1 + |s|)^{2N})`.
-/

@[expose] public section

namespace QSeries.Analytic

open Polynomial Finset

noncomputable section

/-- The weight condition: the coefficient of `tᵐ` has degree `≤ 2m` in `s`. -/
def WDeg2 (p : Polynomial (Polynomial ℂ)) : Prop := ∀ m, (p.coeff m).natDegree ≤ 2 * m

lemma wdeg2_zero : WDeg2 0 := fun m ↦ by simp

lemma wdeg2_one : WDeg2 1 := fun m ↦ by
  rw [coeff_one]; split_ifs <;> simp

lemma wdeg2_add {p q : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) (hq : WDeg2 q) :
    WDeg2 (p + q) := fun m ↦ by
  rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp m) (hq m))

lemma wdeg2_neg {p : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) : WDeg2 (-p) := fun m ↦ by
  rw [coeff_neg, natDegree_neg]; exact hp m

lemma wdeg2_sub {p q : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) (hq : WDeg2 q) :
    WDeg2 (p - q) := by
  rw [sub_eq_add_neg]; exact wdeg2_add hp (wdeg2_neg hq)

lemma wdeg2_mul {p q : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) (hq : WDeg2 q) :
    WDeg2 (p * q) := fun m ↦ by
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun x hx ↦ ?_
  have hx' := mem_antidiagonal.1 hx
  refine (natDegree_mul_le).trans ?_
  have := hp x.1; have := hq x.2
  omega

lemma wdeg2_smul (c : ℂ) {p : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) : WDeg2 (c • p) :=
  fun m ↦ by rw [Polynomial.coeff_smul]; exact (natDegree_smul_le _ _).trans (hp m)

lemma wdeg2_pow {p : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) (n : ℕ) : WDeg2 (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact wdeg2_one
  | succ n ih => rw [pow_succ]; exact wdeg2_mul ih hp

lemma wdeg2_sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial (Polynomial ℂ)}
    (hf : ∀ i ∈ s, WDeg2 (f i)) : WDeg2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact wdeg2_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact wdeg2_add (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

lemma wdeg2_C_mul_X_pow {c : Polynomial ℂ} {n : ℕ} (hc : c.natDegree ≤ 2 * n) :
    WDeg2 (C c * X ^ n) := fun m ↦ by
  rw [coeff_C_mul_X_pow]; split_ifs with h
  · subst h; exact hc
  · simp

/-- Evaluation `p ↦ p(s, t)` of `p ∈ ℂ[s][t]`. -/
def ev2 (s t : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ := eval₂RingHom (evalRingHom s) t

lemma ev2_apply (s t : ℂ) (p : Polynomial (Polynomial ℂ)) :
    ev2 s t p = ∑ m ∈ range (p.natDegree + 1), (p.coeff m).eval s * t ^ m := by
  simp only [ev2, coe_eval₂RingHom, eval₂_eq_sum_range, coe_evalRingHom]

lemma ev2_C_mul_X_pow (s t : ℂ) (c : Polynomial ℂ) (n : ℕ) :
    ev2 s t (C c * X ^ n) = c.eval s * t ^ n := by
  simp [ev2]

/-- `‖c‖₁`: the sum of the moduli of the coefficients. -/
def norm1 (c : Polynomial ℂ) : ℝ := ∑ i ∈ range (c.natDegree + 1), ‖c.coeff i‖

lemma norm1_nonneg (c : Polynomial ℂ) : 0 ≤ norm1 c := sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `|c(s)| ≤ ‖c‖₁·(1 + |s|)^d` for `deg c ≤ d`. -/
theorem norm_eval_le_sum_mul_pow {c : Polynomial ℂ} {d : ℕ} (hd : c.natDegree ≤ d) (s : ℂ) :
    ‖c.eval s‖ ≤ norm1 c * (1 + ‖s‖) ^ d := by
  rw [eval_eq_sum_range, norm1, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi' : i ≤ d := by have := mem_range.1 hi; omega
  calc ‖s‖ ^ i ≤ (1 + ‖s‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖s‖) ^ d := pow_le_pow_right₀ (by linarith [norm_nonneg s]) hi'

/-- **Tail bound**: for `WDeg2 p` and `u = |t|(1 + |s|)² ≤ 4`,
`|p(s, t) − Σ_{m<N} c_m(s)tᵐ| ≤ C·u^N`. -/
theorem wdeg2_tail_le {p : Polynomial (Polynomial ℂ)} (hp : WDeg2 p) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℂ, ‖t‖ * (1 + ‖s‖) ^ 2 ≤ 4 →
      ‖ev2 s t p - ∑ m ∈ range N, (p.coeff m).eval s * t ^ m‖ ≤
        C * (‖t‖ * (1 + ‖s‖) ^ 2) ^ N := by
  set L := max N (p.natDegree + 1)
  refine ⟨∑ m ∈ range L, norm1 (p.coeff m) * 4 ^ m, sum_nonneg fun _ _ ↦
    mul_nonneg (norm1_nonneg _) (by positivity), fun s t hu ↦ ?_⟩
  set u := ‖t‖ * (1 + ‖s‖) ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hev : ev2 s t p = ∑ m ∈ range L, (p.coeff m).eval s * t ^ m := by
    simp only [ev2, coe_eval₂RingHom]
    exact eval₂_eq_sum_range' _ (by omega) _
  have hNL : N ≤ L := le_max_left _ _
  rw [hev, ← sum_range_add_sum_Ico _ hNL, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Ico N L, ‖(p.coeff m).eval s * t ^ m‖
      ≤ ∑ m ∈ Ico N L, norm1 (p.coeff m) * 4 ^ m * u ^ N := by
        refine sum_le_sum fun m hm ↦ ?_
        have hm' := (mem_Ico.1 hm).1
        rw [norm_mul, norm_pow]
        have h1 := norm_eval_le_sum_mul_pow (hp m) s
        have h2 : ‖t‖ ^ m * (1 + ‖s‖) ^ (2 * m) = u ^ m := by rw [pow_mul, ← mul_pow]
        have h3 : u ^ m ≤ 4 ^ m * u ^ N := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm'
          rw [pow_add, pow_add]
          have : u ^ k ≤ 4 ^ k := pow_le_pow_left₀ hu0 hu k
          have h4 : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
          have h5 : 0 ≤ u ^ N := by positivity
          calc u ^ N * u ^ k ≤ u ^ N * 4 ^ k := mul_le_mul_of_nonneg_left this h5
            _ ≤ 4 ^ N * 4 ^ k * u ^ N := by
              have : (0 : ℝ) ≤ 4 ^ k := by positivity
              nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg this h5)]
        calc ‖(p.coeff m).eval s‖ * ‖t‖ ^ m
            ≤ norm1 (p.coeff m) * (1 + ‖s‖) ^ (2 * m) * ‖t‖ ^ m :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = norm1 (p.coeff m) * u ^ m := by rw [← h2]; ring
          _ ≤ norm1 (p.coeff m) * (4 ^ m * u ^ N) :=
              mul_le_mul_of_nonneg_left h3 (norm1_nonneg _)
          _ = _ := by ring
    _ ≤ ∑ m ∈ range L, norm1 (p.coeff m) * 4 ^ m * u ^ N :=
        sum_le_sum_of_subset_of_nonneg (fun m hm ↦ mem_range.2 (mem_Ico.1 hm).2)
          fun _ _ _ ↦ mul_nonneg (mul_nonneg (norm1_nonneg _) (by positivity)) (by positivity)
    _ = _ := by rw [sum_mul]

end

end QSeries.Analytic
