module

public import MockTheta.LemmaP38
public import MockTheta.Characters
import Mathlib.Tactic

/-!
# Cauchy's summation for every base `q`

`Σ_{n≥0} q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞` for every `q ∈ K((s))` with `v(q) = exp(−d)`,
`d > 0` (`V73.IsBase`); this is the Durfee rectangle identity used in Lemma P117 of v143, where
`q = Q = s²`. The proof is that of `MockTheta.V104.cauchy` (the case `q = s`): multiply by
`(q)∞`, expand `(q^{n+N+1})∞` by Euler and sum by antidiagonals, which vanish by the finite
`q`-binomial theorem.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.V73 MockTheta.V104 MockTheta.Theorem31 MockTheta.PropN MockTheta.V107

variable {K : Type*} [Field K] {q : K⸨X⸩} {d : ℤ}

/-- The double series `Σ_{n,k} (−1)ᵏq^{n²+nN+k(k+1)/2+kn+kN}/((q)ₙ(q)ₖ)`. -/
noncomputable def cTq (q : K⸨X⸩) (N : ℕ) (x : ℕ × ℕ) : K⸨X⸩ :=
  (-1) ^ x.2 * q ^ (x.1 ^ 2 + x.1 * N + (x.2 + 1).choose 2 + x.2 * x.1 + x.2 * N) /
    ((q; q)_x.1 * (q; q)_x.2)

lemma summable_cTq (hB : IsBase q d) (N : ℕ) : Summable (cTq q N) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℕ | ((x.1 ^ 2 + x.1 * N + (x.2 + 1).choose 2 + x.2 * x.1 + x.2 * N : ℕ) :
      ℤ) < D}.Finite := by
    refine ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_prod, Set.mem_Iio]
    have h1 : x.1 ≤ x.1 ^ 2 := by nlinarith
    have h2 : x.2 ≤ (x.2 + 1).choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  rw [cTq, map_div₀, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    hB.v_poch, hB.v_poch, mul_one, div_one, hB.v_pow, exp_le_exp]
  have := hB.1
  nlinarith

/-- The rows: `Σ_k cTq(n, k) = q^{n²+nN}(q)∞/((q)ₙ(q)_{n+N})`. -/
lemma hasSum_cTq_row (hB : IsBase q d) (N n : ℕ) :
    HasSum (fun k ↦ cTq q N (n, k)) (q ^ (n ^ 2 + n * N) *
      (q; q)_∞ / ((q; q)_n * (q; q)_(n + N))) := by
  have hq := hB.isTopNil
  have h := (hasSum_qPochhammerInf (q ^ (n + N + 1)) hq).mul_left (q ^ (n ^ 2 + n * N) / (q; q)_n)
  have hI := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := q) (n + N) hq
  rw [show q * q ^ (n + N) = q ^ (n + N + 1) by ring] at hI
  convert h using 1
  · funext k
    simp only [cTq]
    rw [qPochhammerInfInner, bInv_eq_inv (hB.poch_ne_zero k), neg_pow (q ^ (n + N + 1)) k,
      ← pow_mul, choose_succ_two]
    rw [show n ^ 2 + n * N + (k.choose 2 + k) + k * n + k * N =
      (n ^ 2 + n * N) + ((n + N + 1) * k + k.choose 2) by ring, pow_add, pow_add]
    have := hB.poch_ne_zero n
    have := hB.poch_ne_zero k
    field_simp
    ring
  · rw [hI]
    have := hB.poch_ne_zero n
    have := hB.poch_ne_zero (n + N)
    field_simp

/-- The antidiagonals: `Σ_{n+k=m} cTq(n, k) = [m = 0]`. -/
lemma sum_cTq_antidiag (hB : IsBase q d) (N m : ℕ) :
    ∑ x ∈ antidiagonal m, cTq q N x = if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp [cTq]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cTq q N (Prod.swap (i, j)))]
  set a : K⸨X⸩ := q ^ (-(m : ℤ)) with ha
  have hb := qPochhammer_eq_sum_qChoose (q := q) (a := a) (n := m + 1)
  rw [qPochhammer_succ', show a * q ^ m = 1 by
    rw [ha, ← zpow_natCast, ← zpow_add₀ hB.ne_zero]; simp, sub_self, mul_zero] at hb
  have key : ∀ k ∈ range (m + 1 + 1), cTq q N (Prod.swap (k, m + 1 - k)) =
      q ^ ((m + 1) ^ 2 + (m + 1) * N) / (q; q)_(m + 1) *
        (qChoose q (m + 1) k * (-a) ^ k * q ^ k.choose 2) := by
    intro k hk
    rw [mem_range] at hk
    have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show k ≤ m + 1 by omega)
    simp only [Prod.swap, cTq]
    have hA : (-a) ^ k = (-1) ^ k * q ^ (-(m : ℤ) * k) := by
      rw [neg_pow a k, ha, ← zpow_natCast (q ^ (-(m : ℤ))) k, ← zpow_mul]
    have hZ : ∀ e : ℕ, q ^ e = q ^ (e : ℤ) := fun e ↦ (zpow_natCast _ _).symm
    rw [← hP, hA, hZ, hZ ((m + 1) ^ 2 + (m + 1) * N), hZ (k.choose 2)]
    have hE : (((m + 1 - k) ^ 2 + (m + 1 - k) * N + (k + 1).choose 2 + k * (m + 1 - k) +
        k * N : ℕ) : ℤ) = (((m + 1) ^ 2 + (m + 1) * N : ℕ) : ℤ) + (-(m : ℤ) * k) +
          ((k.choose 2 : ℕ) : ℤ) := by
      rw [choose_succ_two]
      obtain ⟨j, hj⟩ : ∃ j, j = m + 1 - k := ⟨_, rfl⟩
      have hm : (m : ℤ) = k + j - 1 := by omega
      rw [← hj]
      push_cast
      rw [hm]; ring
    have hc : qChoose q (m + 1) k ≠ 0 := fun h ↦
      hB.poch_ne_zero (m + 1) (by rw [← hP, h]; ring)
    have := hB.poch_ne_zero k
    have := hB.poch_ne_zero (m + 1 - k)
    rw [hE, zpow_add₀ hB.ne_zero, zpow_add₀ hB.ne_zero]
    field_simp [hc]
  rw [sum_congr rfl key, ← mul_sum, ← hb, mul_zero]

/-- **Cauchy's summation** for a base `q`: `Σ_{n≥0} q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞`. -/
theorem cauchyQ (hB : IsBase q d) (N : ℕ) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2 + n * N) / ((q; q)_n * (q; q)_(n + N))) (1 / (q; q)_∞) := by
  have hS := (summable_cTq hB N).hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have h1 : (∑' x, cTq q N x) = 1 := by
    refine hsig.unique ?_
    convert hasSum_ite_eq (0 : ℕ) (1 : K⸨X⸩) using 1
    funext m
    rw [← sum_cTq_antidiag hB N m]
    exact Finset.sum_coe_sort _ _
  have hr := hS.prod_fiberwise fun n ↦ hasSum_cTq_row hB N n
  rw [h1] at hr
  have hne := (isUnit_qPochhammerInf hB.isTopNil hB.isTopNil).ne_zero
  convert hr.mul_left ((q; q)_∞)⁻¹ using 1
  · funext n
    have := hB.poch_ne_zero n
    have := hB.poch_ne_zero (n + N)
    field_simp
  · rw [mul_one, one_div]

end MockTheta.V152
