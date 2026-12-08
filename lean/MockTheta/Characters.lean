module

public import MockTheta.SchurForms
public import MockTheta.PropN45
import Mathlib.Tactic

/-!
# Cauchy's summation, Theorems 112 (v104), 115 (v105) and 118 (v107)

In `K⸨X⸩` with `q = pp` (the variable `X`):

* Cauchy's summation (v104 §3): `Σ_{n≥0} q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞` for `N ≥ 0`
  (`cauchy`). Proof: multiply by `(q)∞`, expand `(q^{n+N+1})∞` by Euler, and sum the double
  series by antidiagonals `n + k = m`: the sum over `n + k = m ≥ 1` is
  `q^{m²+mN}/(q)_m·(q^{1−m};q)_m = 0` by the finite `q`-binomial theorem.
* Its consequences (v104 §3) `Σ_i q^{i²+ei}[2i+e; i−ρ]/(q)_{2i+e} = q^{ρ²+eρ}/(q)∞` for
  `e ∈ {0, 1}` and every `ρ ∈ ℤ` (`hasSum_cauchy_e`).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V104

open Theorem31 PropN V107

variable {K : Type*} [Field K]

/-! ## Cauchy's summation -/

lemma isTopNil_pp : IsTopologicallyNilpotent (pp : K⸨X⸩) := (isBase_pp (K := K)).isTopNil

lemma poch_ne (n : ℕ) : ((pp : K⸨X⸩); pp)_n ≠ 0 := qPoch_ne_zero' v_pp_lt_one v_pp_lt_one.le n

lemma v_poch_pp (n : ℕ) : Valued.v (((pp : K⸨X⸩); pp)_n) = 1 := v_qPoch v_pp_lt_one v_pp_lt_one.le n

lemma pochInf_ne : ((pp : K⸨X⸩); pp)_∞ ≠ 0 :=
  (isUnit_qPochhammerInf isTopNil_pp isTopNil_pp).ne_zero

lemma v_pp_pow (n : ℕ) : Valued.v ((pp : K⸨X⸩) ^ n) = exp (-(n : ℤ)) := by
  rw [← zpow_natCast, V61.v_pp_zpow]

/-- The double series `Σ_{n,k} (−1)ᵏq^{n²+nN+k(k+1)/2+kn+kN}/((q)ₙ(q)ₖ)`. -/
noncomputable def cT (N : ℕ) (x : ℕ × ℕ) : K⸨X⸩ :=
  (-1) ^ x.2 * (pp : K⸨X⸩) ^ (x.1 ^ 2 + x.1 * N + (x.2 + 1).choose 2 + x.2 * x.1 + x.2 * N) /
    ((pp; pp)_x.1 * (pp; pp)_x.2)

lemma summable_cT (N : ℕ) : Summable (cT (K := K) N) := by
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
  rw [cT, map_div₀, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    v_poch_pp, v_poch_pp, mul_one, div_one, v_pp_pow, exp_le_exp]
  exact neg_le_neg hx

lemma choose_succ_two (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

/-- The rows: `Σ_k cT(n, k) = q^{n²+nN}/(q)ₙ·(q^{n+N+1})∞ = q^{n²+nN}(q)∞/((q)ₙ(q)_{n+N})`. -/
lemma hasSum_cT_row (N n : ℕ) :
    HasSum (fun k ↦ cT (K := K) N (n, k)) ((pp : K⸨X⸩) ^ (n ^ 2 + n * N) *
      (pp; pp)_∞ / ((pp; pp)_n * (pp; pp)_(n + N))) := by
  have hq := isTopNil_pp (K := K)
  have h := (hasSum_qPochhammerInf ((pp : K⸨X⸩) ^ (n + N + 1)) hq).mul_left
    ((pp : K⸨X⸩) ^ (n ^ 2 + n * N) / (pp; pp)_n)
  have hI := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (n + N) hq
  rw [show (pp : K⸨X⸩) * pp ^ (n + N) = pp ^ (n + N + 1) by ring] at hI
  convert h using 1
  · funext k
    simp only [cT]
    rw [qPochhammerInfInner, bInv_eq_inv (poch_ne k), neg_pow ((pp : K⸨X⸩) ^ (n + N + 1)) k,
      ← pow_mul, choose_succ_two]
    rw [show n ^ 2 + n * N + (k.choose 2 + k) + k * n + k * N =
      (n ^ 2 + n * N) + ((n + N + 1) * k + k.choose 2) by ring, pow_add, pow_add]
    field_simp
    ring
  · rw [hI]
    field_simp [poch_ne]

/-- The antidiagonals: `Σ_{n+k=m} cT(n, k) = [m = 0]`. -/
lemma sum_cT_antidiag (N m : ℕ) :
    ∑ x ∈ antidiagonal m, cT (K := K) N x = if m = 0 then 1 else 0 := by
  rcases m with _ | m
  · simp [cT]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cT N (Prod.swap (i, j)))]
  set a : K⸨X⸩ := (pp : K⸨X⸩) ^ (-(m : ℤ)) with ha
  have hb := qPochhammer_eq_sum_qChoose (q := (pp : K⸨X⸩)) (a := a) (n := m + 1)
  rw [qPochhammer_succ', show a * (pp : K⸨X⸩) ^ m = 1 by
    rw [ha, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]; simp, sub_self, mul_zero] at hb
  have key : ∀ k ∈ range (m + 1 + 1), cT (K := K) N (Prod.swap (k, m + 1 - k)) =
      (pp : K⸨X⸩) ^ ((m + 1) ^ 2 + (m + 1) * N) / (pp; pp)_(m + 1) *
        (qChoose (pp : K⸨X⸩) (m + 1) k * (-a) ^ k * (pp : K⸨X⸩) ^ k.choose 2) := by
    intro k hk
    rw [mem_range] at hk
    have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩)) (show k ≤ m + 1 by omega)
    simp only [Prod.swap, cT]
    have hA : (-a) ^ k = (-1) ^ k * (pp : K⸨X⸩) ^ (-(m : ℤ) * k) := by
      rw [neg_pow a k, ha, ← zpow_natCast ((pp : K⸨X⸩) ^ (-(m : ℤ))) k, ← zpow_mul]
    have hZ : ∀ e : ℕ, (pp : K⸨X⸩) ^ e = (pp : K⸨X⸩) ^ (e : ℤ) := fun e ↦ (zpow_natCast _ _).symm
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
    have hc : qChoose (pp : K⸨X⸩) (m + 1) k ≠ 0 := fun h ↦ poch_ne (m + 1) (by rw [← hP, h]; ring)
    rw [hE, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero]
    field_simp [poch_ne, hc]
  rw [sum_congr rfl key, ← mul_sum, ← hb, mul_zero]

/-- **Cauchy's summation**: `Σ_{n≥0} q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞`. -/
theorem cauchy (N : ℕ) :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n ^ 2 + n * N) / ((pp; pp)_n * (pp; pp)_(n + N)))
      (1 / (pp; pp)_∞) := by
  have hS := (summable_cT (K := K) N).hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have h1 : (∑' x, cT (K := K) N x) = 1 := by
    refine hsig.unique ?_
    convert hasSum_ite_eq (0 : ℕ) (1 : K⸨X⸩) using 1
    funext m
    rw [← sum_cT_antidiag N m]
    exact Finset.sum_coe_sort _ _
  have hr := hS.prod_fiberwise fun n ↦ hasSum_cT_row N n
  rw [h1] at hr
  convert hr.mul_left (((pp : K⸨X⸩); pp)_∞)⁻¹ using 1
  · funext n
    field_simp [pochInf_ne]
  · rw [mul_one, one_div]

/-! ## The sums `Σ_i q^{i²+ei}[2i+e; i−ρ]/(q)_{2i+e}` -/

/-- The terms `q^{i²+ei}[2i+e; i−ρ]/(q)_{2i+e}`. -/
noncomputable def cE (e : ℕ) (ρ : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2 + e * i) * gb (pp : K⸨X⸩) (2 * i + e) ((i : ℤ) - ρ) / (pp; pp)_(2 * i + e)

lemma hasSum_cE_nat (e t : ℕ) :
    HasSum (cE (K := K) e t) ((pp : K⸨X⸩) ^ (t ^ 2 + e * t) / (pp; pp)_∞) := by
  have h0 : ∑ i ∈ range t, cE (K := K) e t i = 0 := sum_eq_zero fun i hi ↦ by
    rw [mem_range] at hi
    rw [cE, gb_of_lt _ _ (Or.inl (by omega)), mul_zero, zero_div]
  rw [← hasSum_nat_add_iff' t, h0, sub_zero]
  convert (cauchy (K := K) (2 * t + e)).mul_left ((pp : K⸨X⸩) ^ (t ^ 2 + e * t)) using 1
  · funext n
    have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩))
      (show n ≤ 2 * (n + t) + e by omega)
    rw [show 2 * (n + t) + e - n = n + (2 * t + e) by omega] at hP
    have hc : qChoose (pp : K⸨X⸩) (2 * (n + t) + e) n ≠ 0 := fun h ↦
      poch_ne (2 * (n + t) + e) (by rw [← hP, h]; ring)
    rw [cE, show ((n + t : ℕ) : ℤ) - (t : ℤ) = (n : ℕ) by push_cast; ring, gb,
      ite_eq_left_of_eq_true _ _ (eq_true (by positivity)), Int.toNat_natCast, ← hP,
      show (n + t) ^ 2 + e * (n + t) = (t ^ 2 + e * t) + (n ^ 2 + n * (2 * t + e)) by ring,
      pow_add]
    field_simp [poch_ne, hc]
  · rw [mul_one_div]

/-- `Σ_i q^{i²+ei}[2i+e; i−ρ]/(q)_{2i+e} = q^{ρ²+eρ}/(q)∞` for `e ∈ {0, 1}`, `ρ ∈ ℤ`. -/
theorem hasSum_cE (e : ℕ) (he : e ≤ 1) (ρ : ℤ) :
    HasSum (cE (K := K) e ρ) ((pp : K⸨X⸩) ^ (ρ ^ 2 + e * ρ) / (pp; pp)_∞) := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, ρ = t := ⟨ρ.toNat, by omega⟩
    convert hasSum_cE_nat (K := K) e t using 2
    rw [← zpow_natCast]; push_cast; ring_nf
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = -ρ - e := ⟨(-ρ - e).toNat, by omega⟩
    convert hasSum_cE_nat (K := K) e t using 1
    · funext i
      rw [cE, cE, gb_symm _ _ _ ((i : ℤ) - t) (by push_cast; omega)]
    · rw [← zpow_natCast]; push_cast; rw [ht]; ring_nf

/-! ## Interchanging `Σ_i` and `Σ_n` -/

lemma hasSum_finsum_of_finite {f : ℤ → K⸨X⸩} (hf : (support f).Finite) : HasSum f (∑ᶠ n, f n) := by
  rw [finsum_eq_sum f hf]
  exact hasSum_sum_of_ne_finset_zero fun b hb ↦ by simpa using hb

lemma v_qChoose_le (n k : ℕ) : Valued.v (qChoose (pp : K⸨X⸩) n k) ≤ 1 := by
  induction n generalizing k with
  | zero =>
    rw [qChoose_zero_fst]
    split_ifs <;> simp
  | succ n ih =>
    rcases k with _ | k
    · rw [qChoose_zero, map_one]
    · rw [qChoose_succ_succ]
      refine Valuation.map_add_le _ (ih k) ?_
      rw [map_mul, v_pp_pow]
      exact mul_le_one' (exp_le_one_iff.mpr (by omega)) (ih (k + 1))

lemma v_gb_le (L : ℕ) (c : ℤ) : Valued.v (gb (pp : K⸨X⸩) L c) ≤ 1 := by
  unfold gb
  split_ifs
  · exact v_qChoose_le _ _
  · simp

/-- The double family `q^{A(n)}·q^{i²+ei}[2i+e; i−5n−r]/(q)_{2i+e}` on `ℕ × ℤ`. -/
noncomputable def dF (e : ℕ) (A : ℤ → ℤ) (r : ℤ) (x : ℕ × ℤ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (A x.2) * ((pp : K⸨X⸩) ^ (x.1 ^ 2 + e * x.1) / (pp; pp)_(2 * x.1 + e)) *
    gb (pp : K⸨X⸩) (2 * x.1 + e) ((x.1 : ℤ) - (5 * x.2 + r))

lemma summable_dF (e : ℕ) (A : ℤ → ℤ) (C r : ℤ) (hA : ∀ n, n ≤ A n + C ∧ -n ≤ A n + C) :
    Summable (dF (K := K) e A r) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℤ | A x.2 + ((x.1 ^ 2 : ℕ) : ℤ) < D}.Finite := by
    refine ((Set.finite_Iio (D + C).toNat).prod (Set.finite_Icc (-(D + C)) (D + C))).subset
      fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    have h1 : x.1 ≤ x.1 ^ 2 := by nlinarith
    have h1' : ((x.1 : ℕ) : ℤ) ≤ ((x.1 ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
    have h2 := hA x.2
    refine ⟨by omega, by omega, by omega⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  rw [dF, map_mul, map_mul, map_div₀, V61.v_pp_zpow, v_poch_pp, div_one, v_pp_pow]
  calc exp (-A x.2) * exp (-((x.1 ^ 2 + e * x.1 : ℕ) : ℤ)) * Valued.v (gb (pp : K⸨X⸩) _ _)
      ≤ exp (-A x.2) * exp (-((x.1 ^ 2 + e * x.1 : ℕ) : ℤ)) * 1 := mul_le_mul_right (v_gb_le _ _) _
    _ = exp (-A x.2 + -((x.1 ^ 2 + e * x.1 : ℕ) : ℤ)) := by rw [mul_one, exp_add]
    _ ≤ exp (-D) := by
        rw [exp_le_exp]
        have : ((x.1 ^ 2 : ℕ) : ℤ) ≤ ((x.1 ^ 2 + e * x.1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_add_right _ _
        omega

/-- **Interchange.** For `e ∈ {0, 1}`, `r ∈ ℤ` and `A(n) ≥ |n| − C`, the sums
`Σ_i q^{i²+ei}/(q)_{2i+e}·Σ_n q^{A(n)}[2i+e; i−5n−r]` and `Σ_n q^{A(n)+ρ²+eρ}/(q)∞`,
`ρ = 5n + r`, have the same value. -/
theorem hasSum_swap (e : ℕ) (he : e ≤ 1) (A : ℤ → ℤ) (C r : ℤ)
    (hA : ∀ n, n ≤ A n + C ∧ -n ≤ A n + C) :
    ∃ S : K⸨X⸩,
      HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2 + e * i) / (pp; pp)_(2 * i + e) *
        ∑ᶠ n : ℤ, (pp : K⸨X⸩) ^ (A n) * gb (pp : K⸨X⸩) (2 * i + e) ((i : ℤ) - (5 * n + r))) S ∧
      HasSum (fun n : ℤ ↦ (pp : K⸨X⸩) ^ (A n + (5 * n + r) ^ 2 + e * (5 * n + r)) /
        (pp; pp)_∞) S := by
  have hS := (summable_dF (K := K) e A C r hA).hasSum
  refine ⟨_, hS.prod_fiberwise fun i ↦ ?_, ?_⟩
  · have hfin : (support fun n : ℤ ↦ dF (K := K) e A r (i, n)).Finite :=
      supp_gb (pp : K⸨X⸩) (2 * i + e) (fun n ↦ (pp : K⸨X⸩) ^ (A n) *
          ((pp : K⸨X⸩) ^ (i ^ 2 + e * i) / (pp; pp)_(2 * i + e)))
        (fun n ↦ (i : ℤ) - (5 * n + r)) (3 * i + 2 + r.toNat + (-r).toNat)
        fun n h1 h2 ↦ by push_cast at h2; omega
    convert hasSum_finsum_of_finite hfin using 1
    rw [mul_finsum' _ _ ((supp_gb (pp : K⸨X⸩) (2 * i + e) (fun n ↦ (pp : K⸨X⸩) ^ (A n))
        (fun n ↦ (i : ℤ) - (5 * n + r)) (3 * i + 2 + r.toNat + (-r).toNat)
        fun n h1 h2 ↦ by push_cast at h2; omega))]
    exact finsum_congr fun n ↦ by rw [dF]; ring
  · have hS' := (Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hS
    refine hS'.prod_fiberwise fun n ↦ ?_
    convert (hasSum_cE (K := K) e he (5 * n + r)).mul_left ((pp : K⸨X⸩) ^ (A n)) using 1
    · funext i
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, dF, cE]
      ring
    · rw [show A n + (5 * n + r) ^ 2 + e * (5 * n + r) =
        A n + ((5 * n + r) ^ 2 + e * (5 * n + r)) by ring, zpow_add₀ pp_ne_zero]
      ring

/-! ## Theorem 115 (v105) -/

/-- The terms `q^{35n²+(7r−5s)n} − q^{35n²+(7r+5s)n+rs}` of `N(r, s)`. -/
noncomputable def NRSt (r s n : ℤ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (35 * n ^ 2 + (7 * r - 5 * s) * n) -
    (pp : K⸨X⸩) ^ (35 * n ^ 2 + (7 * r + 5 * s) * n + r * s)

/-- `N(r, s) = Σ_{n∈ℤ} (q^{35n²+(7r−5s)n} − q^{35n²+(7r+5s)n+rs})`. -/
noncomputable def NRS (r s : ℤ) : K⸨X⸩ := ∑' n : ℤ, NRSt r s n

lemma NRS_eq {r s c : ℤ} {g₁ g₂ : ℤ → K⸨X⸩} {S₁ S₂ : K⸨X⸩} (h₁ : HasSum g₁ S₁)
    (h₂ : HasSum g₂ S₂)
    (hg : ∀ n, g₁ n - g₂ n = (pp : K⸨X⸩) ^ (-c) * NRSt r s n / (pp; pp)_∞) :
    NRS r s / (pp; pp)_∞ = (pp : K⸨X⸩) ^ c * (S₁ - S₂) := by
  have h3 : HasSum (fun n ↦ NRSt (K := K) r s n / (pp; pp)_∞) ((pp : K⸨X⸩) ^ c * (S₁ - S₂)) := by
    convert (h₁.sub h₂).mul_left ((pp : K⸨X⸩) ^ c) using 1
    funext n
    rw [hg n, zpow_neg]
    field_simp [zpow_ne_zero c pp_ne_zero]
  rw [NRS, ← tsum_div_const, h3.tsum_eq]

lemma bnd (a b : ℤ) (ha : -11 ≤ a ∧ a ≤ 11) (hb : 0 ≤ b) :
    ∀ n : ℤ, n ≤ 10 * n ^ 2 + a * n + b + 10 ∧ -n ≤ 10 * n ^ 2 + a * n + b + 10 := fun n ↦ by
  rcases le_total 0 n with h | h
  · constructor <;> nlinarith [sq_nonneg (5 * n - 6), mul_nonneg h (by linarith : (0 : ℤ) ≤ a + 11),
      mul_nonneg h (by linarith : (0 : ℤ) ≤ 11 - a)]
  · have h' : 0 ≤ -n := by linarith
    constructor <;> nlinarith [sq_nonneg (5 * n + 6),
      mul_nonneg h' (by linarith : (0 : ℤ) ≤ a + 11),
      mul_nonneg h' (by linarith : (0 : ℤ) ≤ 11 - a)]

lemma sub_fin (L : ℕ) (i : ℤ) (a₁ a₂ : ℤ → ℤ) (r₁ r₂ : ℤ) :
    ∑ᶠ n : ℤ, ((pp : K⸨X⸩) ^ (a₁ n) * gb (pp : K⸨X⸩) L (i - (5 * n + r₁)) -
      (pp : K⸨X⸩) ^ (a₂ n) * gb (pp : K⸨X⸩) L (i - (5 * n + r₂))) =
    (∑ᶠ n : ℤ, (pp : K⸨X⸩) ^ (a₁ n) * gb (pp : K⸨X⸩) L (i - (5 * n + r₁))) -
      ∑ᶠ n : ℤ, (pp : K⸨X⸩) ^ (a₂ n) * gb (pp : K⸨X⸩) L (i - (5 * n + r₂)) :=
  finsum_sub_distrib
    (supp_gb _ L _ _ (L + |i| + |r₁|) fun n h1 h2 ↦ by
      constructor <;> cases abs_cases i <;> cases abs_cases r₁ <;> omega)
    (supp_gb _ L _ _ (L + |i| + |r₂|) fun n h1 h2 ↦ by
      constructor <;> cases abs_cases i <;> cases abs_cases r₂ <;> omega)

lemma pp_mul (a b c : ℤ) (h : a + b = c) :
    (pp : K⸨X⸩) ^ a * (pp : K⸨X⸩) ^ b = (pp : K⸨X⸩) ^ c := by
  rw [← zpow_add₀ pp_ne_zero, h]

lemma hg_aux (E₁ E₂ F₁ F₂ c : ℤ) (h₁ : E₁ = -c + F₁) (h₂ : E₂ = -c + F₂) :
    (pp : K⸨X⸩) ^ E₁ / (pp; pp)_∞ - (pp : K⸨X⸩) ^ E₂ / (pp; pp)_∞ =
      (pp : K⸨X⸩) ^ (-c) * ((pp : K⸨X⸩) ^ F₁ - (pp : K⸨X⸩) ^ F₂) / (pp; pp)_∞ := by
  rw [h₁, h₂, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero]
  ring

lemma pow_id (z k : ℤ) (m : ℕ) (C : K⸨X⸩) (c : ℤ) (hC : C = (pp : K⸨X⸩) ^ c) (h : z + k = c + m)
    {W P : K⸨X⸩} :
    (pp : K⸨X⸩) ^ z * ((pp : K⸨X⸩) ^ k * W) / P = C * ((pp : K⸨X⸩) ^ m / P * W) := by
  rw [hC, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ pp_ne_zero, h, zpow_add₀ pp_ne_zero]
  ring

/-- **Theorem 115** (v105): with `a_κ = q^κe_κ`, `b_κ = q^{κ−1}D_κ` and
`N(r, s) = Σ_{n∈ℤ} (q^{35n²+(7r−5s)n} − q^{35n²+(7r+5s)n+rs})`,
`Σ_i q^{i²−2i}a_{2i}/(q)_{2i} = N(1,2)/(q)∞`, `Σ_i q^{i²−2i}b_{2i}/(q)_{2i} = N(3,2)/(q)∞`,
`Σ_i q^{i²−i}a_{2i+1}/(q)_{2i+1} = q³N(4,2)/(q)∞`, `Σ_i q^{i²−i}b_{2i+1}/(q)_{2i+1} = N(2,2)/(q)∞`.

Scope: as identities in `K⸨X⸩` (`K` any field) with `q = X` (`pp`), sums over `i ≥ 0` as
unordered sums in the `X`-adic topology; `a_κ = aSeq`, `b_κ = bSeq`, from `ySeq` (the
recurrence `y_{κ+2} = y_{κ+1} + q^κy_κ`). The proof uses Lemma P84 (via Schur's identities,
Lemma P88) and Cauchy's summation, both formalised. The identification of `N(r, s)/(q)∞`
with characters of `M(5,7)` (a remark in v104, from memory) is not formalised.

[formalises: v105 Theorem 115] -/
theorem theorem115 :
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) * aSeq pp (2 * i) / (pp; pp)_(2 * i))
      (NRS 1 2 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) * bSeq pp (2 * i) / (pp; pp)_(2 * i))
      (NRS 3 2 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * aSeq pp (2 * i + 1) /
      (pp; pp)_(2 * i + 1)) ((pp : K⸨X⸩) ^ 3 * NRS 4 2 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * bSeq pp (2 * i + 1) /
      (pp; pp)_(2 * i + 1)) (NRS 2 2 / (pp; pp)_∞) := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + -3 * n + 0)
      10 0 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 7 * n + 1)
      10 1 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [NRS_eq (c := 0) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring)]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, aSeq, ← zpow_natCast (pp : K⸨X⸩) (2 * i), (lemmaP84 _ hq i).1,
      pow_id _ _ (i ^ 2) _ 0 rfl (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 1 * n + 0)
      10 1 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 11 * n + 3)
      10 2 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [NRS_eq (c := -1) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring)]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ (-1 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, bSeq, (lemmaP84 _ hq i).2.1,
      pow_id _ _ (i ^ 2) _ (-1) rfl (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + -3 * n + 0)
      10 (-2) (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 7 * n + 1)
      10 2 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.one_mul] at h1i h2i
    have h1n' := (Equiv.neg ℤ).hasSum_iff.mpr h1n
    have h2n' := ((Equiv.neg ℤ).trans (Equiv.subRight 1)).hasSum_iff.mpr h2n
    rw [mul_div_assoc, NRS_eq (c := -2) h1n' h2n' fun n ↦ by
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 3 * (pp : K⸨X⸩) ^ (-2 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, aSeq, ← zpow_natCast (pp : K⸨X⸩) (2 * i + 1), (lemmaP84 _ hq i).2.2.1,
      pow_id _ _ (i ^ 2 + i) ((pp : K⸨X⸩) ^ 3 * (pp : K⸨X⸩) ^ (-2 : ℤ)) 1
        (by rw [← zpow_natCast, ← zpow_add₀ hq]; norm_num)
        (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 1 * n + 0)
      10 (-1) (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 11 * n + 3)
      10 3 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.one_mul] at h1i h2i
    have h1n' := (Equiv.neg ℤ).hasSum_iff.mpr h1n
    have h2n' := ((Equiv.neg ℤ).trans (Equiv.subRight 1)).hasSum_iff.mpr h2n
    rw [NRS_eq (c := 0) h1n' h2n' fun n ↦ by
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring)]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, bSeq, (lemmaP84 _ hq i).2.2.2,
      pow_id _ _ (i ^ 2 + i) _ 0 rfl (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))

/-! ## Theorem 112 (v104) -/

lemma schur_e2 (i : ℕ) : ySeq (pp : K⸨X⸩) 1 0 (2 * i + 2) = ∑ᶠ m : ℤ,
    ((pp : K⸨X⸩) ^ (10 * m ^ 2 - 3 * m) * gb (pp : K⸨X⸩) (2 * i + 1) ((i : ℤ) - 5 * m + 1) -
      (pp : K⸨X⸩) ^ (10 * m ^ 2 + 7 * m + 1) *
        gb (pp : K⸨X⸩) (2 * i + 1) ((i : ℤ) - 5 * m - 1)) := by
  rw [show 2 * i + 2 = 2 * i + 1 + 1 by ring, e_eq _ pp_ne_zero, XS_pair _ 1 _ le_rfl]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq _ 1 _ (2 * m) ((i : ℤ) - 5 * m + 1) (by unfold idx; push_cast; omega),
    T_eq _ 1 _ (2 * m + 1) ((i : ℤ) - 5 * m - 1) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS1_even, cS1_odd]
  ring

lemma schur_D2 (i : ℕ) : ySeq (pp : K⸨X⸩) 0 1 (2 * i + 2) = ∑ᶠ m : ℤ,
    ((pp : K⸨X⸩) ^ (10 * m ^ 2 + m) * gb (pp : K⸨X⸩) (2 * i + 1) ((i : ℤ) - 5 * m) -
      (pp : K⸨X⸩) ^ (10 * m ^ 2 + 11 * m + 3) *
        gb (pp : K⸨X⸩) (2 * i + 1) ((i : ℤ) - 5 * m - 2)) := by
  rw [show 2 * i + 2 = 2 * i + 1 + 1 by ring, D_eq _ pp_ne_zero, XS_pair _ 0 _ (by norm_num)]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq _ 0 _ (2 * m) ((i : ℤ) - 5 * m) (by unfold idx; push_cast; omega),
    T_eq _ 0 _ (2 * m + 1) ((i : ℤ) - 5 * m - 2) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS0_even, cS0_odd]
  ring

lemma schur_e1 (i : ℕ) : ySeq (pp : K⸨X⸩) 1 0 (2 * i + 1) = ∑ᶠ m : ℤ,
    ((pp : K⸨X⸩) ^ (10 * m ^ 2 - 3 * m) * gb (pp : K⸨X⸩) (2 * i) ((i : ℤ) - 5 * m + 1) -
      (pp : K⸨X⸩) ^ (10 * m ^ 2 + 7 * m + 1) * gb (pp : K⸨X⸩) (2 * i) ((i : ℤ) - 5 * m - 2)) := by
  rw [e_eq _ pp_ne_zero, XS_pair _ 1 _ le_rfl]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq _ 1 _ (2 * m) ((i : ℤ) - 5 * m + 1) (by unfold idx; push_cast; omega),
    T_eq _ 1 _ (2 * m + 1) ((i : ℤ) - 5 * m - 2) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS1_even, cS1_odd]
  ring

lemma schur_D1 (i : ℕ) : ySeq (pp : K⸨X⸩) 0 1 (2 * i + 1) = ∑ᶠ m : ℤ,
    ((pp : K⸨X⸩) ^ (10 * m ^ 2 + m) * gb (pp : K⸨X⸩) (2 * i) ((i : ℤ) - 5 * m) -
      (pp : K⸨X⸩) ^ (10 * m ^ 2 + 11 * m + 3) * gb (pp : K⸨X⸩) (2 * i) ((i : ℤ) - 5 * m - 3)) := by
  rw [D_eq _ pp_ne_zero, XS_pair _ 0 _ (by norm_num)]
  refine finsum_congr fun m ↦ ?_
  rw [T_eq _ 0 _ (2 * m) ((i : ℤ) - 5 * m) (by unfold idx; push_cast; omega),
    T_eq _ 0 _ (2 * m + 1) ((i : ℤ) - 5 * m - 3) (by unfold idx; push_cast; omega),
    neg_one_even, neg_one_odd, cS0_even, cS0_odd]
  ring

lemma hC (a : ℕ) (b c : ℤ) (h : (a : ℤ) + b = c) :
    (pp : K⸨X⸩) ^ a * (pp : K⸨X⸩) ^ b = (pp : K⸨X⸩) ^ c := by
  rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero, h]

/-- **Theorem 112** (v104): with `a_κ = q^κe_κ`, `b_κ = q^{κ−1}D_κ` and
`N(r, s) = Σ_{n∈ℤ} (q^{35n²+(7r−5s)n} − q^{35n²+(7r+5s)n+rs})`:

| sum | with `a_κ` | with `b_κ` |
|---|---|---|
| `Σ_i q^{i²−i}x_{2i}/(q)_{2i}` | `N(1,1)/(q)∞` | `q·N(3,1)/(q)∞` |
| `Σ_i q^{i²}x_{2i+1}/(q)_{2i+1}` | `q⁴·N(4,1)/(q)∞` | `N(2,1)/(q)∞` |
| `Σ_{i≥1} q^{(i−1)(i−2)}x_{2i}/(q)_{2i−1}` | `q²·N(1,3)/(q)∞` | `q·N(2,4)/(q)∞` |
| `Σ_i q^{(i−1)²}x_{2i+1}/(q)_{2i}` | `q³·N(1,4)/(q)∞` | `q·N(2,3)/(q)∞` |

Scope: as identities in `K⸨X⸩` (`K` any field) with `q = X` (`pp`), sums as unordered sums in
the `X`-adic topology; the third row is stated with `i` replaced by `i + 1` (a sum over
`i ≥ 0` of `q^{i(i−1)}x_{2i+2}/(q)_{2i+1}`); `a_κ = aSeq`, `b_κ = bSeq`. The proof uses Lemma
P82 (first two rows), Schur's identities (Lemma P88, last two rows) and Cauchy's summation,
all formalised. The identification with characters of `M(5,7)` (a remark in v104) is not
formalised.

[formalises: v104 Theorem 112] -/
theorem theorem112 :
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * aSeq pp (2 * i) / (pp; pp)_(2 * i))
      (NRS 1 1 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - i) * bSeq pp (2 * i) / (pp; pp)_(2 * i))
      ((pp : K⸨X⸩) ^ 1 * NRS 3 1 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2) * aSeq pp (2 * i + 1) / (pp; pp)_(2 * i + 1))
      ((pp : K⸨X⸩) ^ 4 * NRS 4 1 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2) * bSeq pp (2 * i + 1) / (pp; pp)_(2 * i + 1))
      (NRS 2 1 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) * (i - 1)) * aSeq pp (2 * i + 2) /
      (pp; pp)_(2 * i + 1)) ((pp : K⸨X⸩) ^ 2 * NRS 1 3 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ ((i : ℤ) * (i - 1)) * bSeq pp (2 * i + 2) /
      (pp; pp)_(2 * i + 1)) ((pp : K⸨X⸩) ^ 1 * NRS 2 4 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (((i : ℤ) - 1) ^ 2) * aSeq pp (2 * i + 1) /
      (pp; pp)_(2 * i)) ((pp : K⸨X⸩) ^ 3 * NRS 1 4 / (pp; pp)_∞) ∧
    HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (((i : ℤ) - 1) ^ 2) * bSeq pp (2 * i + 1) /
      (pp; pp)_(2 * i)) ((pp : K⸨X⸩) ^ 1 * NRS 2 3 / (pp; pp)_∞) := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- row 1, a
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 2 * n + 0)
      10 0 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 2 * n + 0)
      10 1 (bnd _ _ (by norm_num) le_rfl)
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [NRS_eq (c := 0) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring)]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, (lemmaP82 _ hq i).1, ← zpow_natCast (pp : K⸨X⸩) i,
      pow_id _ _ (i ^ 2) _ 0 rfl (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 1, b
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 6 * n + 0)
      10 1 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 6 * n + 0)
      10 2 (bnd _ _ (by norm_num) le_rfl)
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [mul_div_assoc, NRS_eq (c := -1) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 1 * (pp : K⸨X⸩) ^ (-1 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, (lemmaP82 _ hq i).2.1, ← zpow_natCast (pp : K⸨X⸩) i,
      pow_id _ _ (i ^ 2) _ 0 (hC 1 (-1) 0 (by norm_num)) (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 2, a
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 8 * n + 0)
      10 1 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 8 * n + 0)
      10 2 (bnd _ _ (by norm_num) le_rfl)
    simp only [Nat.one_mul] at h1i h2i
    rw [mul_div_assoc, NRS_eq (c := -2) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by push_cast; ring) (by push_cast; ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 4 * (pp : K⸨X⸩) ^ (-2 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, (lemmaP82 _ hq i).2.2.1, ← zpow_natCast (pp : K⸨X⸩) (i + 2),
      pow_id _ _ (i ^ 2 + i) _ 2 (hC 4 (-2) 2 (by norm_num)) (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 2, b
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 4 * n + 0)
      10 0 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 4 * n + 0)
      10 1 (bnd _ _ (by norm_num) le_rfl)
    simp only [Nat.one_mul] at h1i h2i
    rw [NRS_eq (c := 0) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, (lemmaP82 _ hq i).2.2.2, ← zpow_natCast (pp : K⸨X⸩) i,
      pow_id _ _ (i ^ 2 + i) _ 0 rfl (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 3, a
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + -3 * n + 0)
      10 (-1) (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 7 * n + 1)
      10 1 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.one_mul] at h1i h2i
    rw [mul_div_assoc, NRS_eq (c := 0) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by push_cast; ring) (by push_cast; ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 2 * (pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, aSeq, schur_e2, ← zpow_natCast (pp : K⸨X⸩) (2 * i + 2),
      pow_id _ _ (i ^ 2 + i) _ 2 (hC 2 0 2 (by norm_num)) (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 3, b
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 1 * n + 0)
      10 0 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 1 le_rfl (fun n ↦ 10 * n ^ 2 + 11 * n + 3)
      10 2 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.one_mul] at h1i h2i
    have h1n' := (Equiv.neg ℤ).hasSum_iff.mpr h1n
    have h2n' := ((Equiv.neg ℤ).trans (Equiv.subRight 1)).hasSum_iff.mpr h2n
    rw [mul_div_assoc, NRS_eq (c := 0) h1n' h2n' fun n ↦ by
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by push_cast; ring) (by push_cast; ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 1 * (pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, bSeq, schur_D2,
      pow_id _ _ (i ^ 2 + i) _ 1 (hC 1 0 1 (by norm_num)) (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 4, a
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + -3 * n + 0)
      10 (-1) (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 7 * n + 1)
      10 2 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [mul_div_assoc, NRS_eq (c := -1) h1n h2n fun n ↦ by
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 3 * (pp : K⸨X⸩) ^ (-1 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, aSeq, schur_e1, ← zpow_natCast (pp : K⸨X⸩) (2 * i + 1),
      pow_id _ _ (i ^ 2) _ 2 (hC 3 (-1) 2 (by norm_num)) (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))
  -- row 4, b
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 1 * n + 0)
      10 0 (bnd _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap (K := K) 0 (by norm_num) (fun n ↦ 10 * n ^ 2 + 11 * n + 3)
      10 3 (bnd _ _ (by norm_num) (by norm_num))
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    have h1n' := (Equiv.neg ℤ).hasSum_iff.mpr h1n
    have h2n' := ((Equiv.neg ℤ).trans (Equiv.subRight 1)).hasSum_iff.mpr h2n
    rw [mul_div_assoc, NRS_eq (c := 0) h1n' h2n' fun n ↦ by
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
      rw [NRSt]; exact hg_aux _ _ _ _ _ (by ring) (by ring), ← mul_assoc]
    convert (h1i.sub h2i).mul_left ((pp : K⸨X⸩) ^ 1 * (pp : K⸨X⸩) ^ (0 : ℤ)) using 1
    funext i
    rw [← mul_sub, ← sub_fin, bSeq, schur_D1,
      pow_id _ _ (i ^ 2) _ 1 (hC 1 0 1 (by norm_num)) (by push_cast; ring)]
    exact congrArg _ (congrArg _ (finsum_congr fun n ↦ by ring_nf))

/-! ## Theorem 118 (v107): Rogers' identities -/

/-- The double family `q^{A(n)}·q^{i²+ei}[2i+e; i−3n−r]/(q)_{2i+e}` on `ℕ × ℤ`. -/
noncomputable def dF3 (e : ℕ) (A : ℤ → ℤ) (r : ℤ) (x : ℕ × ℤ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (A x.2) * ((pp : K⸨X⸩) ^ (x.1 ^ 2 + e * x.1) / (pp; pp)_(2 * x.1 + e)) *
    gb (pp : K⸨X⸩) (2 * x.1 + e) ((x.1 : ℤ) - (3 * x.2 + r))

lemma summable_dF3 (e : ℕ) (A : ℤ → ℤ) (C r : ℤ) (hA : ∀ n, n ≤ A n + C ∧ -n ≤ A n + C) :
    Summable (dF3 (K := K) e A r) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℕ × ℤ | A x.2 + ((x.1 ^ 2 : ℕ) : ℤ) < D}.Finite := by
    refine ((Set.finite_Iio (D + C).toNat).prod (Set.finite_Icc (-(D + C)) (D + C))).subset
      fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    have h1 : x.1 ≤ x.1 ^ 2 := by nlinarith
    have h1' : ((x.1 : ℕ) : ℤ) ≤ ((x.1 ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
    have h2 := hA x.2
    refine ⟨by omega, by omega, by omega⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  rw [dF3, map_mul, map_mul, map_div₀, V61.v_pp_zpow, v_poch_pp, div_one, v_pp_pow]
  calc exp (-A x.2) * exp (-((x.1 ^ 2 + e * x.1 : ℕ) : ℤ)) * Valued.v (gb (pp : K⸨X⸩) _ _)
      ≤ exp (-A x.2) * exp (-((x.1 ^ 2 + e * x.1 : ℕ) : ℤ)) * 1 := mul_le_mul_right (v_gb_le _ _) _
    _ = exp (-A x.2 + -((x.1 ^ 2 + e * x.1 : ℕ) : ℤ)) := by rw [mul_one, exp_add]
    _ ≤ exp (-D) := by
        rw [exp_le_exp]
        have : ((x.1 ^ 2 : ℕ) : ℤ) ≤ ((x.1 ^ 2 + e * x.1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_add_right _ _
        omega

/-- **Interchange**, with `3n` in place of `5n`. For `e ∈ {0, 1}`, `r ∈ ℤ` and
`A(n) ≥ |n| − C`, the sums `Σ_i q^{i²+ei}/(q)_{2i+e}·Σ_n q^{A(n)}[2i+e; i−3n−r]` and
`Σ_n q^{A(n)+ρ²+eρ}/(q)∞`, `ρ = 3n + r`, have the same value. -/
theorem hasSum_swap3 (e : ℕ) (he : e ≤ 1) (A : ℤ → ℤ) (C r : ℤ)
    (hA : ∀ n, n ≤ A n + C ∧ -n ≤ A n + C) :
    ∃ S : K⸨X⸩,
      HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2 + e * i) / (pp; pp)_(2 * i + e) *
        ∑ᶠ n : ℤ, (pp : K⸨X⸩) ^ (A n) * gb (pp : K⸨X⸩) (2 * i + e) ((i : ℤ) - (3 * n + r))) S ∧
      HasSum (fun n : ℤ ↦ (pp : K⸨X⸩) ^ (A n + (3 * n + r) ^ 2 + e * (3 * n + r)) /
        (pp; pp)_∞) S := by
  have hS := (summable_dF3 (K := K) e A C r hA).hasSum
  refine ⟨_, hS.prod_fiberwise fun i ↦ ?_, ?_⟩
  · have hfin : (support fun n : ℤ ↦ dF3 (K := K) e A r (i, n)).Finite :=
      supp_gb (pp : K⸨X⸩) (2 * i + e) (fun n ↦ (pp : K⸨X⸩) ^ (A n) *
          ((pp : K⸨X⸩) ^ (i ^ 2 + e * i) / (pp; pp)_(2 * i + e)))
        (fun n ↦ (i : ℤ) - (3 * n + r)) (3 * i + 2 + r.toNat + (-r).toNat)
        fun n h1 h2 ↦ by push_cast at h2; omega
    convert hasSum_finsum_of_finite hfin using 1
    rw [mul_finsum' _ _ ((supp_gb (pp : K⸨X⸩) (2 * i + e) (fun n ↦ (pp : K⸨X⸩) ^ (A n))
        (fun n ↦ (i : ℤ) - (3 * n + r)) (3 * i + 2 + r.toNat + (-r).toNat)
        fun n h1 h2 ↦ by push_cast at h2; omega))]
    exact finsum_congr fun n ↦ by rw [dF3]; ring
  · have hS' := (Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hS
    refine hS'.prod_fiberwise fun n ↦ ?_
    convert (hasSum_cE (K := K) e he (3 * n + r)).mul_left ((pp : K⸨X⸩) ^ (A n)) using 1
    · funext i
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, dF3, cE]
      ring
    · rw [show A n + (3 * n + r) ^ 2 + e * (3 * n + r) =
        A n + ((3 * n + r) ^ 2 + e * (3 * n + r)) by ring, zpow_add₀ pp_ne_zero]
      ring

lemma sub_fin3 (L : ℕ) (i : ℤ) (a₁ a₂ : ℤ → ℤ) (r₁ r₂ : ℤ) :
    ∑ᶠ n : ℤ, ((pp : K⸨X⸩) ^ (a₁ n) * gb (pp : K⸨X⸩) L (i - (3 * n + r₁)) -
      (pp : K⸨X⸩) ^ (a₂ n) * gb (pp : K⸨X⸩) L (i - (3 * n + r₂))) =
    (∑ᶠ n : ℤ, (pp : K⸨X⸩) ^ (a₁ n) * gb (pp : K⸨X⸩) L (i - (3 * n + r₁))) -
      ∑ᶠ n : ℤ, (pp : K⸨X⸩) ^ (a₂ n) * gb (pp : K⸨X⸩) L (i - (3 * n + r₂)) :=
  finsum_sub_distrib
    (supp_gb _ L _ _ (L + |i| + |r₁|) fun n h1 h2 ↦ by
      constructor <;> cases abs_cases i <;> cases abs_cases r₁ <;> omega)
    (supp_gb _ L _ _ (L + |i| + |r₂|) fun n h1 h2 ↦ by
      constructor <;> cases abs_cases i <;> cases abs_cases r₂ <;> omega)

lemma bnd6 (a b : ℤ) (ha : -8 ≤ a ∧ a ≤ 8) (hb : 0 ≤ b) :
    ∀ n : ℤ, n ≤ 6 * n ^ 2 + a * n + b + 4 ∧ -n ≤ 6 * n ^ 2 + a * n + b + 4 := fun n ↦ by
  rcases le_total 0 n with h | h
  · constructor <;> nlinarith [sq_nonneg (4 * n - 3), mul_nonneg h (by linarith : (0 : ℤ) ≤ a + 8),
      mul_nonneg h (by linarith : (0 : ℤ) ≤ 8 - a)]
  · have h' : 0 ≤ -n := by linarith
    constructor <;> nlinarith [sq_nonneg (4 * n + 3),
      mul_nonneg h' (by linarith : (0 : ℤ) ≤ a + 8),
      mul_nonneg h' (by linarith : (0 : ℤ) ≤ 8 - a)]

/-- The terms `q^{15n²+(5−3a)n} − q^{15n²+(5+3a)n+a}` of `T_a`. -/
noncomputable def Tt (a n : ℤ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (15 * n ^ 2 + (5 - 3 * a) * n) - (pp : K⸨X⸩) ^ (15 * n ^ 2 + (5 + 3 * a) * n + a)

/-- `T_a = Σ_{n∈ℤ} (q^{15n²+(5−3a)n} − q^{15n²+(5+3a)n+a})`. -/
noncomputable def Tser (a : ℤ) : K⸨X⸩ := ∑' n : ℤ, Tt a n

lemma Tser_eq {a : ℤ} {g₁ g₂ : ℤ → K⸨X⸩} {S₁ S₂ : K⸨X⸩} (h₁ : HasSum g₁ S₁) (h₂ : HasSum g₂ S₂)
    (hg : ∀ n, g₁ n - g₂ n = Tt a n / (pp; pp)_∞) : Tser a = (pp; pp)_∞ * (S₁ - S₂) := by
  have h3 : HasSum (fun n ↦ Tt (K := K) a n / (pp; pp)_∞) (S₁ - S₂) := by
    convert h₁.sub h₂ using 1
    funext n
    rw [hg n]
  have h4 := h3.tsum_eq
  rw [tsum_div_const, div_eq_iff pochInf_ne] at h4
  rw [Tser, h4]
  ring

lemma tg_aux (E₁ E₂ F₁ F₂ : ℤ) (h₁ : E₁ = F₁) (h₂ : E₂ = F₂) :
    (pp : K⸨X⸩) ^ E₁ / (pp; pp)_∞ - (pp : K⸨X⸩) ^ E₂ / (pp; pp)_∞ =
      ((pp : K⸨X⸩) ^ F₁ - (pp : K⸨X⸩) ^ F₂) / (pp; pp)_∞ := by
  rw [h₁, h₂, sub_div]

/-- Rogers' series `z₀₀ = Σ_j q^{j²}/(q)_{2j}`, `z₀₁ = Σ_j q^{j²+j}/(q)_{2j+1}`,
`z₁₀ = Σ_j q^{j²+j}/(q)_{2j}`, `z₁₁ = Σ_j q^{j²+2j}/(q)_{2j+1}` (`a, b ∈ {0, 1}`). -/
noncomputable def zR (a b : ℕ) : K⸨X⸩ :=
  ∑' j : ℕ, (pp : K⸨X⸩) ^ (j ^ 2 + a * j + b * j) / (pp; pp)_(2 * j + b)

/-- **Theorem 118** (v107), Rogers' identities as theta series: `(q)∞z₀₀ = T₂`,
`(q)∞z₀₁ = T₃`, `(q)∞z₁₀ = T₁`, `(q)∞z₁₁ = T₄`, with
`T_a = Σ_{n∈ℤ} (q^{15n²+(5−3a)n} − q^{15n²+(5+3a)n+a})`.

Scope: as identities in `K⸨X⸩` (`K` any field) with `q = X` (`pp`), the series as unordered
sums in the `X`-adic topology. The proof is v107's: Lemma P87 (b) and Cauchy's summation (both
formalised), with the interchange of the sums over `j` and `n`. The product form of `T_a` (the
quintuple product identity, "not needed" in v107) is not formalised.

[formalises: v107 Theorem 118] -/
theorem theorem118 :
    (pp; pp)_∞ * zR (K := K) 0 0 = Tser 2 ∧ (pp; pp)_∞ * zR (K := K) 0 1 = Tser 3 ∧
      (pp; pp)_∞ * zR (K := K) 1 0 = Tser 1 ∧ (pp; pp)_∞ * zR (K := K) 1 1 = Tser 4 := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap3 (K := K) 0 (by norm_num) (fun n ↦ 6 * n ^ 2 + -1 * n + 0)
      4 0 (bnd6 _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap3 (K := K) 0 (by norm_num) (fun n ↦ 6 * n ^ 2 + 5 * n + 1)
      4 1 (bnd6 _ _ (by norm_num) (by norm_num))
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [Tser_eq h1n h2n fun n ↦ by rw [Tt]; exact tg_aux _ _ _ _ (by ring) (by ring)]
    have h := h1i.sub h2i
    rw [zR, (show _ = S₁ - S₂ from (h.congr_fun fun j ↦ ?_).tsum_eq)]
    rw [← mul_sub, ← sub_fin3, ← mul_one ((pp : K⸨X⸩) ^ (j ^ 2 + 0 * j + 0 * j) / _),
      ← lemmaP87_R00 _ hq j]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact congrArg _ (finsum_congr fun n ↦ by ring_nf)
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap3 (K := K) 1 le_rfl (fun n ↦ 6 * n ^ 2 + -1 * n + 0)
      4 (-1) (bnd6 _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap3 (K := K) 1 le_rfl (fun n ↦ 6 * n ^ 2 + 5 * n + 1)
      4 1 (bnd6 _ _ (by norm_num) (by norm_num))
    simp only [Nat.one_mul] at h1i h2i
    rw [Tser_eq h1n h2n fun n ↦ by
      rw [Tt]; exact tg_aux _ _ _ _ (by push_cast; ring) (by push_cast; ring)]
    have h := h1i.sub h2i
    rw [zR, (show _ = S₁ - S₂ from (h.congr_fun fun j ↦ ?_).tsum_eq)]
    rw [← mul_sub, ← sub_fin3, ← mul_one ((pp : K⸨X⸩) ^ (j ^ 2 + 0 * j + 1 * j) / _),
      ← lemmaP87_R01 _ hq j]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    exact congrArg _ (finsum_congr fun n ↦ by ring_nf)
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap3 (K := K) 0 (by norm_num) (fun n ↦ 6 * n ^ 2 + 2 * n + 0)
      4 0 (bnd6 _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap3 (K := K) 0 (by norm_num) (fun n ↦ 6 * n ^ 2 + 2 * n + 0)
      4 1 (bnd6 _ _ (by norm_num) le_rfl)
    simp only [Nat.add_zero, Nat.zero_mul] at h1i h2i
    rw [Tser_eq h1n h2n fun n ↦ by rw [Tt]; exact tg_aux _ _ _ _ (by ring) (by ring)]
    have h := h1i.sub h2i
    rw [zR, (show _ = S₁ - S₂ from (h.congr_fun fun j ↦ ?_).tsum_eq)]
    rw [← mul_sub, ← sub_fin3, show (pp : K⸨X⸩) ^ (j ^ 2 + 1 * j + 0 * j) / (pp; pp)_(2 * j + 0) =
      (pp : K⸨X⸩) ^ (j ^ 2) / (pp; pp)_(2 * j) * (pp : K⸨X⸩) ^ j by
        rw [show j ^ 2 + 1 * j + 0 * j = j ^ 2 + j by ring, pow_add, Nat.add_zero]; ring,
      ← lemmaP87_R10 _ hq j]
    exact congrArg _ (finsum_congr fun n ↦ by ring_nf)
  · obtain ⟨S₁, h1i, h1n⟩ := hasSum_swap3 (K := K) 1 le_rfl (fun n ↦ 6 * n ^ 2 + -4 * n + 0)
      4 (-1) (bnd6 _ _ (by norm_num) le_rfl)
    obtain ⟨S₂, h2i, h2n⟩ := hasSum_swap3 (K := K) 1 le_rfl (fun n ↦ 6 * n ^ 2 + 8 * n + 2)
      4 1 (bnd6 _ _ (by norm_num) (by norm_num))
    simp only [Nat.one_mul] at h1i h2i
    rw [Tser_eq h1n h2n fun n ↦ by
      rw [Tt]; exact tg_aux _ _ _ _ (by push_cast; ring) (by push_cast; ring)]
    have h := h1i.sub h2i
    rw [zR, (show _ = S₁ - S₂ from (h.congr_fun fun j ↦ ?_).tsum_eq)]
    rw [← mul_sub, ← sub_fin3, show (pp : K⸨X⸩) ^ (j ^ 2 + 1 * j + 1 * j) / (pp; pp)_(2 * j + 1) =
      (pp : K⸨X⸩) ^ (j ^ 2 + j) / (pp; pp)_(2 * j + 1) * (pp : K⸨X⸩) ^ j by
        rw [show j ^ 2 + 1 * j + 1 * j = j ^ 2 + j + j by ring, pow_add]; ring,
      ← lemmaP87_R11 _ hq j]
    exact congrArg _ (finsum_congr fun n ↦ by ring_nf)

end MockTheta.V104
