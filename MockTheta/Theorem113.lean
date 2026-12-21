module

public import MockTheta.Theorem111
import Mathlib.Tactic

/-!
# Theorem 113 (v105): the series `A_α`, `B_α` and their Hecke forms

`theorem113_i`, `theorem113_ii`: the Hecke forms of `A[φ]` (pair relative to `1`) and `B[ψ]`
(pair relative to `q`), for any `φ`, `ψ` with the defining property of `φ_α`, `ψ_m`;
`theorem113_A1`, `theorem113_B1`: the end cases `φ₁ = x`, `ψ₁ = 1` (D3).

Bailey's lemma with `ρ₂ → ∞` and `ρ₁ = q^{1+j}` (or `ρ₁ → 1`) rests on the `γ`-identities
(D1 of v105): for a Bailey pair `β_n = Σ_{r≤n} α_r/((q)_{n−r}(aq)_{n+r})`,
`Σ_n δ_nβ_n = Σ_r α_rγ_r` with `γ_r = Σ_{n≥r} δ_n/((q)_{n−r}(aq)_{n+r})`. All the `γ_r` needed
here are instances of one summation (`hasSum_T`):

  `Σ_s (−1)ˢq^{s(s−1)/2+(C−A)s}(q)_{A+s}/((q)_s(q)_{C+s}) = (q)_A(q^{C−A})∞/(q)∞`,

which is `(q)_A/(q)_{C−A−1}` for `A < C` and `0` otherwise. Proof: expand `1/(q)_{C+s}` by
Euler's formula, sum the double series along antidiagonals (the finite identity
`Σ_s [N; s](b)_s b^{−s} = b^{−N}`, `fin_id`) and use Euler's formula again.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V105

open Theorem31 PropN V107 V104

/-- `Σ_{s≤N} [N; s](b; q)_s b^{−s} = b^{−N}` (any field, `b ≠ 0`). -/
lemma fin_id {K : Type*} [Field K] (q b : K) (hb : b ≠ 0) (N : ℕ) :
    ∑ s ∈ range (N + 1), qChoose q N s * (b; q)_s * b⁻¹ ^ s = b⁻¹ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    simp only [qChoose_succ_succ, add_mul, sum_add_distrib]
    have h2 : ∑ s ∈ range (N + 1), qChoose q N s * (b; q)_(s + 1) * b⁻¹ ^ (s + 1) =
        b⁻¹ * ∑ s ∈ range (N + 1), qChoose q N s * (b; q)_s * b⁻¹ ^ s -
          ∑ s ∈ range (N + 1), q ^ s * qChoose q N s * (b; q)_s * b⁻¹ ^ s := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [qPochhammer_succ', pow_succ]
      field_simp
    have h3 : ∑ s ∈ range (N + 1), q ^ (s + 1) * qChoose q N (s + 1) * (b; q)_(s + 1) *
        b⁻¹ ^ (s + 1) = ∑ s ∈ range (N + 1), q ^ s * qChoose q N s * (b; q)_s * b⁻¹ ^ s - 1 := by
      have := sum_range_succ' (fun s ↦ q ^ s * qChoose q N s * (b; q)_s * b⁻¹ ^ s) (N + 1)
      rw [sum_range_succ, qChoose_eq_zero_of_lt (by omega)] at this
      simp only [pow_zero, qChoose_zero, qPochhammer_zero, mul_one, mul_zero, zero_mul,
        add_zero] at this
      rw [this]
      ring
    rw [h2, h3, ih]
    simp only [qChoose_zero, qPochhammer_zero, pow_zero, mul_one]
    ring

variable {K : Type*} [Field K]

lemma zp (e a b : ℤ) (h : e = a + b) : (pp : K⸨X⸩) ^ e = pp ^ a * pp ^ b := by
  rw [h, zpow_add₀ pp_ne_zero]

/-- The outer factor `(−1)ˢq^{s(s−1)/2+(C−A)s}(q)_{A+s}/(q)_s`. -/
noncomputable def Tc (A C s : ℕ) : K⸨X⸩ :=
  (-1) ^ s * (pp : K⸨X⸩) ^ ((s.choose 2 : ℤ) + ((C : ℤ) - A) * s) * (pp; pp)_(A + s) /
    (pp; pp)_s

/-- The inner factor (Euler's series for `(q^{C+s+1})∞`). -/
noncomputable def In (C s m : ℕ) : K⸨X⸩ :=
  (-1) ^ m * (pp : K⸨X⸩) ^ ((C + s + 1) * m + m.choose 2) / (pp; pp)_m

noncomputable def dT (A C : ℕ) (x : ℕ × ℕ) : K⸨X⸩ := Tc A C x.1 * In C x.1 x.2

lemma summable_dT (A C : ℕ) : Summable (dT (K := K) A C) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set E : ℕ × ℕ → ℤ := fun x ↦ (x.1.choose 2 : ℤ) + ((C : ℤ) - A) * x.1 +
    (((C + x.1 + 1) * x.2 + x.2.choose 2 : ℕ) : ℤ) with hE
  have hb : ∀ x : ℕ × ℕ, ((x.1 + x.2 : ℕ) : ℤ) ≤ E x + (A + 2) ^ 2 := fun x ↦ by
    have h1 := two_choose x.1
    have h2 := two_choose x.2
    simp only [hE]
    push_cast at h1 h2 ⊢
    nlinarith [sq_nonneg ((x.1 : ℤ) - A - 2), sq_nonneg ((x.2 : ℤ) - 2),
      mul_nonneg (by positivity : (0 : ℤ) ≤ x.1) (by positivity : (0 : ℤ) ≤ x.2),
      mul_nonneg (by positivity : (0 : ℤ) ≤ C) (by positivity : (0 : ℤ) ≤ x.2),
      mul_nonneg (by positivity : (0 : ℤ) ≤ C) (by positivity : (0 : ℤ) ≤ x.1)]
  have hfin : {x : ℕ × ℕ | E x < D}.Finite := by
    refine ((Set.finite_Iio (D + (A + 2) ^ 2).toNat).prod
      (Set.finite_Iio (D + (A + 2) ^ 2).toNat)).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    have := hb x
    simp only [Set.mem_prod, Set.mem_Iio]
    push_cast at this
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  have hv : Valued.v (dT (K := K) A C x) = exp (-E x) := by
    rw [dT, Tc, In, map_mul, map_div₀, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      Valuation.map_neg, map_one, one_pow, one_pow, one_mul, one_mul, V61.v_pp_zpow, V104.v_pp_pow,
      v_poch_pp, v_poch_pp, v_poch_pp, div_one, div_one, mul_one, ← exp_add]
    simp only [hE]
    ring_nf
  rw [hv, exp_le_exp]
  omega

/-- Rows: `Σ_m dT(s, m) = Tc(s)·(q^{C+s+1})∞`. -/
lemma hasSum_dT_row (A C s : ℕ) :
    HasSum (fun m ↦ dT (K := K) A C (s, m))
      (Tc A C s * (pp; pp)_∞ / (pp; pp)_(C + s)) := by
  have hq := isTopNil_pp (K := K)
  have h := (hasSum_qPochhammerInf ((pp : K⸨X⸩) ^ (C + s + 1)) hq).mul_left (Tc (K := K) A C s)
  have hI := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (C + s) hq
  rw [show (pp : K⸨X⸩) * pp ^ (C + s) = pp ^ (C + s + 1) by ring] at hI
  convert h using 1
  · funext m
    simp only [dT, In, qPochhammerInfInner]
    rw [bInv_eq_inv (poch_ne m), neg_pow ((pp : K⸨X⸩) ^ (C + s + 1)) m, ← pow_mul, pow_add]
    ring
  · rw [hI]
    field_simp [poch_ne]

/-- Antidiagonals: `Σ_{s+m=N} dT(s, m) = (q)_A·(−1)ᴺq^{N(N−1)/2}(q^{C−A})ᴺ/(q)_N`. -/
lemma sum_dT_antidiag (A C N : ℕ) :
    ∑ x ∈ antidiagonal N, dT (K := K) A C x =
      (pp; pp)_A * qPochhammerInfInner (-((pp : K⸨X⸩) ^ ((C : ℤ) - A))) pp N := by
  set b : K⸨X⸩ := pp * pp ^ A with hb
  have hb0 : b ≠ 0 := mul_ne_zero pp_ne_zero (pow_ne_zero _ pp_ne_zero)
  have hbinv : ∀ i : ℕ, b⁻¹ ^ i = (pp : K⸨X⸩) ^ (-(((A + 1) * i : ℕ) : ℤ)) := fun i ↦ by
    rw [hb, ← pow_succ', inv_pow, ← pow_mul, zpow_neg, zpow_natCast]
  set K0 : K⸨X⸩ := (-1) ^ N * (pp : K⸨X⸩) ^ ((N.choose 2 + (C + 1) * N : ℕ) : ℤ) * (pp; pp)_A /
    (pp; pp)_N with hK0
  have key : ∀ x ∈ antidiagonal N, dT (K := K) A C x =
      K0 * (qChoose (pp : K⸨X⸩) N x.1 * (b; pp)_x.1 * b⁻¹ ^ x.1) := by
    rintro ⟨i, m⟩ hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    subst hx
    have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩))
      (Nat.le_add_right i m)
    rw [show i + m - i = m by omega] at hP
    have hc : qChoose (pp : K⸨X⸩) (i + m) i ≠ 0 := fun h ↦
      poch_ne (i + m) (by rw [← hP, h]; ring)
    have hA := qPochhammer_add' (a := (pp : K⸨X⸩)) (q := pp) A i
    simp only [dT, Tc, In, hK0]
    rw [hbinv, hA, ← hb, ← hP, ← zpow_natCast (pp : K⸨X⸩) ((C + i + 1) * m + m.choose 2),
      zp (((i + m).choose 2 + (C + 1) * (i + m) : ℕ) : ℤ)
        ((i.choose 2 : ℤ) + ((C : ℤ) - A) * i) (((C + i + 1) * m + m.choose 2 : ℕ) +
          (((A + 1) * i : ℕ) : ℤ)) (by
            have h1 := two_choose i
            have h2 := two_choose m
            have h3 := two_choose (i + m)
            push_cast at h1 h2 h3 ⊢
            linarith),
      zpow_add₀ pp_ne_zero, zpow_neg, pow_add]
    field_simp [poch_ne, hc]
    simp only [zpow_add₀ pp_ne_zero]
    field_simp
    rw [mul_div_assoc, div_self (zpow_ne_zero _ pp_ne_zero), mul_one]
  rw [sum_congr rfl key, ← mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ ↦ qChoose (pp : K⸨X⸩) N i *
      (b; pp)_i * b⁻¹ ^ i), fin_id _ _ hb0, hbinv, hK0, qPochhammerInfInner,
    bInv_eq_inv (poch_ne N), neg_pow ((pp : K⸨X⸩) ^ ((C : ℤ) - A)) N,
    ← zpow_natCast ((pp : K⸨X⸩) ^ ((C : ℤ) - A)) N, ← zpow_mul,
    ← zpow_natCast (pp : K⸨X⸩) (N.choose 2),
    zp (((N.choose 2 + (C + 1) * N : ℕ) : ℤ)) (((C : ℤ) - A) * N + (N.choose 2 : ℕ))
      (((A + 1) * N : ℕ) : ℤ) (by push_cast; ring), zpow_neg]
  field_simp [poch_ne]
  simp only [zpow_add₀ pp_ne_zero]
  field_simp
  rw [mul_div_assoc, div_self (zpow_ne_zero _ pp_ne_zero), mul_one]

/-- **The summation**: `Σ_s Tc(s)/(q)_{C+s} = (q)_A(q^{C−A})∞/(q)∞`. -/
theorem hasSum_T (A C : ℕ) :
    HasSum (fun s ↦ Tc (K := K) A C s / (pp; pp)_(C + s))
      ((pp; pp)_A * ((pp : K⸨X⸩) ^ ((C : ℤ) - A); pp)_∞ / (pp; pp)_∞) := by
  have hS := (summable_dT (K := K) A C).hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have hE := (hasSum_qPochhammerInf ((pp : K⸨X⸩) ^ ((C : ℤ) - A)) isTopNil_pp).mul_left
    ((pp; pp)_A : K⸨X⸩)
  have h1 : (∑' x, dT (K := K) A C x) = (pp; pp)_A * ((pp : K⸨X⸩) ^ ((C : ℤ) - A); pp)_∞ := by
    refine hsig.unique ?_
    convert hE using 1
    funext N
    rw [← sum_dT_antidiag A C N]
    exact Finset.sum_coe_sort _ _
  have hrow := hS.prod_fiberwise fun s ↦ hasSum_dT_row (K := K) A C s
  rw [h1] at hrow
  convert hrow.div_const ((pp; pp)_∞ : K⸨X⸩) using 1
  funext s
  field_simp [pochInf_ne]

/-! ## Bailey's lemma in the form `Σ δ_nβ_n = Σ α_rγ_r` -/

/-- The interchange (D1 of v105): for `β_n = Σ_{r≤n} α_ru_{n−r}w_{n+r}` and
`γ_r = Σ_s δ_{r+s}u_sw_{2r+s}` (needed only where `α_r ≠ 0`), `Σ_n δ_nβ_n = Σ_r α_rγ_r`, under
valuation bounds. -/
lemma transfer {α δ u w γ : ℕ → K⸨X⸩} (hu : ∀ n, Valued.v (u n) ≤ 1)
    (hw : ∀ n, Valued.v (w n) ≤ 1) (C B : ℤ) (D : ℕ → ℤ) (hα : ∀ r, Valued.v (α r) ≤ exp C)
    (hδ : ∀ n, Valued.v (δ n) ≤ exp (-D n)) (hD : ∀ n : ℕ, (n : ℤ) ≤ D n + B)
    (hγ : ∀ r, α r ≠ 0 → HasSum (fun s ↦ δ (r + s) * u s * w (2 * r + s)) (γ r)) :
    ∃ S, HasSum (fun n ↦ δ n * ∑ r ∈ range (n + 1), α r * u (n - r) * w (n + r)) S ∧
      HasSum (fun r ↦ α r * γ r) S := by
  set G : ℕ × ℕ → K⸨X⸩ := fun x ↦ α x.1 * (δ (x.1 + x.2) * u x.2 * w (2 * x.1 + x.2)) with hG
  have hGs : Summable G := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun Dd ↦ ?_
    have hfin : {x : ℕ × ℕ | D (x.1 + x.2) - C < Dd}.Finite := by
      refine ((Set.finite_Iio (Dd + C + B).toNat).prod
        (Set.finite_Iio (Dd + C + B).toNat)).subset fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx
      have := hD (x.1 + x.2)
      simp only [Set.mem_prod, Set.mem_Iio]
      push_cast at this
      omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    simp only [hG, map_mul]
    calc Valued.v (α x.1) * (Valued.v (δ (x.1 + x.2)) * Valued.v (u x.2) *
          Valued.v (w (2 * x.1 + x.2)))
        ≤ exp C * (exp (-D (x.1 + x.2)) * 1 * 1) := by
          gcongr
          exacts [hα _, hδ _, hu _, hw _]
      _ ≤ exp (-Dd) := by rw [mul_one, mul_one, ← exp_add, exp_le_exp]; omega
  have hS := hGs.hasSum
  refine ⟨_, ?_, hS.prod_fiberwise fun r ↦ ?_⟩
  · have hsig :=
      ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
      fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
    convert hsig using 1
    funext N
    refine Eq.trans ?_ (Finset.sum_coe_sort (antidiagonal N) G).symm
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ G (i, j)), mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    simp only [hG]
    rw [show i + (N - i) = N by omega, show 2 * i + (N - i) = N + i by omega]
    ring
  · by_cases h : α r = 0
    · simp only [hG, h, zero_mul]
      exact hasSum_zero
    · exact (hγ r h).mul_left (α r)

/-! ## The `γ`-identities -/

/-- `δ_n = (−1)ⁿq^{n(n−1)/2−jn}(q)_{n+j}` (`ρ₁ = q^{1+j}`, `a = 1`, times `(q)_j`). -/
noncomputable def δ1 (j n : ℕ) : K⸨X⸩ :=
  (-1) ^ n * (pp : K⸨X⸩) ^ ((n.choose 2 : ℤ) - j * n) * (pp; pp)_(n + j)

/-- `δ_n = (−1)ⁿq^{n(n+1)/2}(q)_{n−1}` (`ρ₁ → 1`, `a = 1`, the basis element `x`). -/
noncomputable def δ0 (n : ℕ) : K⸨X⸩ :=
  (-1) ^ n * (pp : K⸨X⸩) ^ ((n.choose 2 : ℤ) + n) * (pp; pp)_(n - 1)

/-- `δ_n = (−1)ⁿq^{n(n+1)/2−jn}(q)_{n+j}` (`ρ₁ = q^{1+j}`, `a = q`, times `(q)_j`). -/
noncomputable def δ2 (j n : ℕ) : K⸨X⸩ :=
  (-1) ^ n * (pp : K⸨X⸩) ^ ((n.choose 2 : ℤ) + n - j * n) * (pp; pp)_(n + j)

lemma choose_add (r s : ℕ) : (((r + s).choose 2 : ℕ) : ℤ) = r.choose 2 + s.choose 2 + r * s := by
  have h1 := two_choose r
  have h2 := two_choose s
  have h3 := two_choose (r + s)
  push_cast at h1 h2 h3 ⊢
  linarith

lemma gamma1 (j r : ℕ) :
    HasSum (fun s ↦ δ1 (K := K) j (r + s) * (1 / (pp; pp)_s) * (1 / (pp; pp)_(2 * r + s)))
      ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) - j * r) * (pp; pp)_(r + j) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) - j); pp)_∞ / (pp; pp)_∞) := by
  have h := (hasSum_T (K := K) (r + j) (2 * r)).mul_left
    ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) - j * r))
  rw [show ((2 * r : ℕ) : ℤ) - ((r + j : ℕ) : ℤ) = (r : ℤ) - j by push_cast; ring] at h
  convert h using 1
  · funext s
    simp only [δ1, Tc]
    rw [show r + s + j = r + j + s by ring, show ((2 * r : ℕ) : ℤ) - ((r + j : ℕ) : ℤ) =
      (r : ℤ) - j by push_cast; ring, zp _ ((r.choose 2 : ℤ) - j * r)
        ((s.choose 2 : ℤ) + ((r : ℤ) - j) * s) (by rw [choose_add]; push_cast; ring),
      pow_add]
    field_simp [poch_ne]
  · field_simp [pochInf_ne]

lemma gamma0 (r : ℕ) :
    HasSum (fun s ↦ δ0 (K := K) (r + 1 + s) * (1 / (pp; pp)_s) *
        (1 / (pp; pp)_(2 * (r + 1) + s)))
      ((-1) ^ (r + 1) * (pp : K⸨X⸩) ^ ((((r + 1).choose 2 : ℕ) : ℤ) + (r + 1 : ℕ)) *
        (pp; pp)_r * ((pp : K⸨X⸩) ^ ((r : ℤ) + 2); pp)_∞ / (pp; pp)_∞) := by
  have h := (hasSum_T (K := K) r (2 * (r + 1))).mul_left
    ((-1) ^ (r + 1) * (pp : K⸨X⸩) ^ ((((r + 1).choose 2 : ℕ) : ℤ) + (r + 1 : ℕ)))
  rw [show ((2 * (r + 1) : ℕ) : ℤ) - (r : ℤ) = (r : ℤ) + 2 by push_cast; ring] at h
  convert h using 1
  · funext s
    simp only [δ0, Tc]
    rw [show r + 1 + s - 1 = r + s by omega, show ((2 * (r + 1) : ℕ) : ℤ) - (r : ℤ) =
      (r : ℤ) + 2 by push_cast; ring, zp _ ((((r + 1).choose 2 : ℕ) : ℤ) + (r + 1 : ℕ))
        ((s.choose 2 : ℤ) + ((r : ℤ) + 2) * s) (by rw [choose_add]; push_cast; ring),
      pow_add]
    field_simp [poch_ne]
  · field_simp [pochInf_ne]

lemma gamma2 (j r : ℕ) :
    HasSum (fun s ↦ δ2 (K := K) j (r + s) * (1 / (pp; pp)_s) *
        ((1 - pp) / (pp; pp)_(2 * r + s + 1)))
      ((1 - pp) * ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r - j * r) * (pp; pp)_(r + j) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) + 1 - j); pp)_∞ / (pp; pp)_∞)) := by
  have h := ((hasSum_T (K := K) (r + j) (2 * r + 1)).mul_left
    ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r - j * r))).mul_left (1 - pp)
  rw [show ((2 * r + 1 : ℕ) : ℤ) - ((r + j : ℕ) : ℤ) = (r : ℤ) + 1 - j by push_cast; ring] at h
  convert h using 1
  · funext s
    simp only [δ2, Tc]
    rw [show r + s + j = r + j + s by ring, show 2 * r + s + 1 = 2 * r + 1 + s by ring,
      show ((2 * r + 1 : ℕ) : ℤ) - ((r + j : ℕ) : ℤ) = (r : ℤ) + 1 - j by push_cast; ring,
      zp _ ((r.choose 2 : ℤ) + r - j * r) ((s.choose 2 : ℤ) + ((r : ℤ) + 1 - j) * s)
        (by rw [choose_add]; push_cast; ring), pow_add]
    field_simp [poch_ne]
  · field_simp [pochInf_ne]

/-! ## The Bailey pairs of Lemma 3.1 of the paper -/

/-- `(p′ν² + βν)/2` with `p′ = 2k + 1`, `β = 2(k − ℓ) + 1` (an integer). -/
def eν (k ℓ : ℕ) (ν : ℤ) : ℤ := ((2 * k + 1) * ν ^ 2 + (2 * ((k : ℤ) - ℓ) + 1) * ν) / 2

lemma two_eν (k ℓ : ℕ) (ν : ℤ) :
    2 * eν k ℓ ν = (2 * k + 1) * ν ^ 2 + (2 * ((k : ℤ) - ℓ) + 1) * ν := by
  apply Int.mul_ediv_cancel'
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self ν
  exact ⟨k * ν ^ 2 + ((k : ℤ) - ℓ) * ν + t, by linear_combination ht⟩

/-- `α_n` of the pair relative to `a = 1`:
`−q^{(k+1)n²−n}(1 − q^{2n})Σ_{ν=−n}^{n−1} (−1)^ν q^{−(p′ν²+βν)/2}`. -/
noncomputable def α1 (k ℓ n : ℕ) : K⸨X⸩ :=
  -((pp : K⸨X⸩) ^ (((k : ℤ) + 1) * n ^ 2 - n) * (1 - pp ^ (2 * n)) *
    ∑ ν ∈ Ico (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν))

/-- `α_n` of the pair relative to `a = q`:
`((1 − q^{2n+1})/(1 − q))q^{(k+1)n²+kn}Σ_{|ν|≤n} (−1)^ν q^{−(p′ν²+βν)/2}`. -/
noncomputable def α2 (k ℓ n : ℕ) : K⸨X⸩ :=
  (1 - pp ^ (2 * n + 1)) / (1 - pp) * (pp : K⸨X⸩) ^ (((k : ℤ) + 1) * n ^ 2 + k * n) *
    ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν)

/-- `β_n = Σ_{r≤n} α_r/((q)_{n−r}(q)_{n+r})` (relative to `1`). By Lemma 3.1 of the paper
this is `H_n(k, ℓ; 1; q)` for `n ≥ 1` (not formalised). -/
noncomputable def β1 (k ℓ n : ℕ) : K⸨X⸩ :=
  ∑ r ∈ range (n + 1), α1 k ℓ r * (1 / (pp; pp)_(n - r)) * (1 / (pp; pp)_(n + r))

/-- `β_n = Σ_{r≤n} α_r/((q)_{n−r}(q²; q)_{n+r})` (relative to `q`). By Lemma 3.1 of the paper
this is `H_n(k, ℓ; 0; q)` (not formalised). -/
noncomputable def β2 (k ℓ n : ℕ) : K⸨X⸩ :=
  ∑ r ∈ range (n + 1), α2 k ℓ r * (1 / (pp; pp)_(n - r)) * ((1 - pp) / (pp; pp)_(n + r + 1))

lemma v_neg_one_zpow (ν : ℤ) : Valued.v ((-1 : K⸨X⸩) ^ ν) = 1 := by
  rw [map_zpow₀, Valuation.map_neg, map_one, one_zpow]

lemma v_one_sub_pow (n : ℕ) : Valued.v (1 - (pp : K⸨X⸩) ^ n) ≤ 1 := by
  refine Valuation.map_sub_le _ (by rw [map_one]) ?_
  rw [V104.v_pp_pow, exp_le_one_iff]; omega

lemma v_one_sub_pp : Valued.v (1 - (pp : K⸨X⸩)) = 1 :=
  Valuation.map_one_sub_of_lt _ v_pp_lt_one

lemma v_nu_sum (k ℓ : ℕ) (s : Finset ℤ) (E C : ℤ) (h : ∀ ν ∈ s, eν k ℓ ν ≤ E + C) :
    Valued.v ((pp : K⸨X⸩) ^ E * ∑ ν ∈ s, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν)) ≤
      exp C := by
  rw [map_mul, V61.v_pp_zpow]
  calc exp (-E) * Valued.v (∑ ν ∈ s, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν))
      ≤ exp (-E) * exp (E + C) := by
        gcongr
        refine Valuation.map_sum_le _ fun ν hν ↦ ?_
        rw [map_mul, v_neg_one_zpow, one_mul, V61.v_pp_zpow, neg_neg, exp_le_exp]
        exact h ν hν
    _ = exp C := by rw [← exp_add]; ring_nf

lemma eν_le (k ℓ : ℕ) (hℓ : ℓ ≤ k) (n : ℕ) (ν : ℤ) (h1 : -(n : ℤ) ≤ ν) (h2 : ν ≤ n) :
    eν k ℓ ν ≤ ((k : ℤ) + 1) * n ^ 2 - n + (k + 2) ^ 2 := by
  have h := two_eν k ℓ ν
  have hk : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have hsq : ν ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
  have hlin : (2 * ((k : ℤ) - ℓ) + 1) * ν ≤ (2 * k + 1) * n := by nlinarith
  nlinarith [sq_nonneg ((n : ℤ) - k - 2)]

lemma v_α1 (k ℓ : ℕ) (hℓ : ℓ ≤ k) (n : ℕ) :
    Valued.v (α1 (K := K) k ℓ n) ≤ exp (((k : ℤ) + 2) ^ 2) := by
  rw [α1, Valuation.map_neg, mul_right_comm, map_mul, mul_comm]
  calc Valued.v (1 - (pp : K⸨X⸩) ^ (2 * n)) * Valued.v ((pp : K⸨X⸩) ^ (((k : ℤ) + 1) * n ^ 2 - n) *
        ∑ ν ∈ Ico (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν))
      ≤ 1 * exp (((k : ℤ) + 2) ^ 2) := by
        gcongr
        · exact v_one_sub_pow _
        · exact v_nu_sum k ℓ _ _ _ fun ν hν ↦ by
            rw [mem_Ico] at hν
            exact eν_le k ℓ hℓ n ν hν.1 hν.2.le
    _ = exp (((k : ℤ) + 2) ^ 2) := one_mul _

lemma v_α2 (k ℓ : ℕ) (hℓ : ℓ ≤ k) (n : ℕ) :
    Valued.v (α2 (K := K) k ℓ n) ≤ exp (((k : ℤ) + 2) ^ 2) := by
  rw [α2, mul_assoc, map_mul, map_div₀, v_one_sub_pp, div_one]
  calc Valued.v (1 - (pp : K⸨X⸩) ^ (2 * n + 1)) * Valued.v ((pp : K⸨X⸩) ^ (((k : ℤ) + 1) * n ^ 2 +
        k * n) * ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ν * (pp : K⸨X⸩) ^ (-eν k ℓ ν))
      ≤ 1 * exp (((k : ℤ) + 2) ^ 2) := by
        gcongr
        · exact v_one_sub_pow _
        · exact v_nu_sum k ℓ _ _ _ fun ν hν ↦ by
            rw [mem_Icc] at hν
            have := eν_le k ℓ hℓ n ν hν.1 hν.2
            nlinarith
    _ = exp (((k : ℤ) + 2) ^ 2) := one_mul _

lemma α1_zero (k ℓ : ℕ) : α1 (K := K) k ℓ 0 = 0 := by simp [α1]

/-! ## Theorem 113 (ii): the series `B_α` -/

/-- `(q)_{A'}(q^m)∞/(q)∞ = (q^m)_L` when `m + L = A' + 1`. -/
lemma inf_ratio (A' L : ℕ) (m : ℤ) (h : m + L = A' + 1) :
    (pp; pp)_A' * ((pp : K⸨X⸩) ^ m; pp)_∞ / (pp; pp)_∞ = ((pp : K⸨X⸩) ^ m; pp)_L := by
  have hq := isTopNil_pp (K := K)
  have h1 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩) ^ m) L hq
  have h2 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) A' hq
  have he : (pp : K⸨X⸩) ^ m * pp ^ L = pp * pp ^ A' := by
    rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero, h, zpow_add₀ pp_ne_zero, zpow_natCast,
      zpow_one, mul_comm]
  rw [he] at h1
  have hne : ((pp : K⸨X⸩) * pp ^ A'; pp)_∞ ≠ 0 := fun h0 ↦
    pochInf_ne (K := K) (by rw [h2, h0, mul_zero])
  rw [h1, h2]
  field_simp [poch_ne, hne]

lemma v_inv_poch (s : ℕ) : Valued.v (1 / ((pp : K⸨X⸩); pp)_s) ≤ 1 := by
  rw [map_div₀, map_one, v_poch_pp, div_one]

lemma v_w2 (s : ℕ) : Valued.v ((1 - (pp : K⸨X⸩)) / (pp; pp)_(s + 1)) ≤ 1 := by
  rw [map_div₀, v_one_sub_pp, v_poch_pp, div_one]

lemma v_δ (n : ℕ) (E : ℤ) (m : ℕ) :
    Valued.v ((-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ E * (pp; pp)_m) ≤ exp (-E) := by
  rw [map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, v_poch_pp,
    mul_one, V61.v_pp_zpow]

/-- `ψ(x) = Σ_{j<J} c_j x^{−j}(qx)_j`. -/
noncomputable def ψval (J : ℕ) (c : ℕ → K⸨X⸩) (x : K⸨X⸩) : K⸨X⸩ :=
  ∑ j ∈ range J, c j * x ^ (-(j : ℤ)) * (pp * x; pp)_j

/-- `𝒯₂ψ(x) = Σ_{j<J} c_j x^{−j}(xq^{1−j})_{2j}`. -/
noncomputable def T2val (J : ℕ) (c : ℕ → K⸨X⸩) (x : K⸨X⸩) : K⸨X⸩ :=
  ∑ j ∈ range J, c j * x ^ (-(j : ℤ)) * (x * (pp : K⸨X⸩) ^ (1 - (j : ℤ)); pp)_(2 * j)

/-- `pn²/2 + αn/2 − (p′ν² + βν)/2` with `p = 2k + 3`, `α = p − 2m`. -/
def E2 (k ℓ m n : ℕ) (ν : ℤ) : ℤ :=
  ((2 * k + 3) * (n : ℤ) ^ 2 + (2 * k + 3 - 2 * m) * n - (2 * k + 1) * ν ^ 2 -
    (2 * ((k : ℤ) - ℓ) + 1) * ν) / 2

lemma two_E2 (k ℓ m n : ℕ) (ν : ℤ) : 2 * E2 k ℓ m n ν = (2 * k + 3) * (n : ℤ) ^ 2 +
    (2 * k + 3 - 2 * m) * n - (2 * k + 1) * ν ^ 2 - (2 * ((k : ℤ) - ℓ) + 1) * ν := by
  apply Int.mul_ediv_cancel'
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n : ℤ)
  obtain ⟨t', ht'⟩ := Int.even_mul_succ_self ν
  exact ⟨(k + 1) * (n : ℤ) ^ 2 + (k + 1 - m) * n - k * ν ^ 2 - ((k : ℤ) - ℓ) * ν + t - t',
    by linear_combination ht - ht'⟩

lemma one_sub_ne (e : ℕ) (he : 0 < e) : (1 : K⸨X⸩) - pp ^ e ≠ 0 := by
  intro h
  have := congrArg Valued.v h
  rw [map_zero, Valuation.map_one_sub_of_lt _ (by
    rw [V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega)] at this
  exact one_ne_zero this

lemma neg_one_zpow_add (n : ℕ) (ν : ℤ) :
    (-1 : K⸨X⸩) ^ ((n : ℤ) + ν) = (-1) ^ n * (-1) ^ ν := by
  rw [zpow_add₀ (by norm_num), zpow_natCast]

/-- `γ_r` for `δ2`, in finite form: `(1 − q)(−1)ʳq^{r(r+1)/2−jr}(q^{r+1−j})_{2j}`. -/
lemma gamma2' (j r : ℕ) :
    HasSum (fun s ↦ δ2 (K := K) j (r + s) * (1 / (pp; pp)_s) *
        ((1 - pp) / (pp; pp)_(2 * r + s + 1)))
      ((1 - pp) * ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r - j * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) + 1 - j); pp)_(2 * j))) := by
  convert gamma2 (K := K) j r using 2
  rw [← inf_ratio (r + j) (2 * j) ((r : ℤ) + 1 - j) (by push_cast; ring)]
  ring

/-- **Theorem 113 (ii)** (v105): for `ψ` with `𝒯₂ψ = x^{1−m}(1 − q^mx^{2m})/(1 − qx²)`,
`B[ψ] = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙψ(qⁿ)β_n` equals
`Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν}q^{pn²/2+αn/2−(p′ν²+βν)/2}(1 − q^{m(2n+1)})`, with `p = 2k + 3`,
`p′ = 2k + 1`, `β = 2(k − ℓ) + 1`, `α = p − 2m`.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology (both sides
have the same sum `S`). `ψ = Σ_{j<J} c_j x^{−j}(qx)_j` is given by its coefficients, and
`𝒯₂ψ = x^{1−m}(1 − q^mx^{2m})/(1 − qx²)` is a hypothesis at the points `x = qⁿ`, so `ψ_m` of
v105 is any such `ψ`; its existence and uniqueness (D2) are not formalised. `β_n` is defined
from the `α_n` of Lemma 3.1 of the paper (relative to `a = q`) by the Bailey relation (`β2`);
that this `β_n` is `H_n(k, ℓ; 0; q)` (Lemma 3.1, Lovejoy 2014) is not formalised. Bailey's lemma
at `ρ₁ = q^{1+j}`, `ρ₂ → ∞` is proved here (`transfer`, `gamma2'`, from `hasSum_T`). Not formalised:
the analytic statement for `|q| < 1`.

[formalises: v105 Theorem 113 (ii)] -/
theorem theorem113_ii (k ℓ : ℕ) (hℓ : ℓ ≤ k) (m J : ℕ) (c : ℕ → K⸨X⸩)
    (hψ : ∀ n : ℕ, T2val J c ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (m : ℤ)) *
      (1 - pp ^ m * ((pp : K⸨X⸩) ^ n) ^ (2 * m)) / (1 - pp * ((pp : K⸨X⸩) ^ n) ^ 2)) :
    ∃ S, HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n.choose 2 + n) * (pp; pp)_n *
        ψval J c ((pp : K⸨X⸩) ^ n) * β2 k ℓ n) S ∧
      HasSum (fun n : ℕ ↦ ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ((n : ℤ) + ν) *
        (pp : K⸨X⸩) ^ (E2 k ℓ m n ν) * (1 - pp ^ (m * (2 * n + 1)))) S := by
  have key := fun j : ℕ ↦ transfer (α := α2 (K := K) k ℓ) (δ := δ2 j)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ (1 - pp) / (pp; pp)_(s + 1))
    (γ := fun r ↦ (1 - pp) * ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r - j * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) + 1 - j); pp)_(2 * j)))
    v_inv_poch v_w2 (((k : ℤ) + 2) ^ 2) (((j : ℤ) + 2) ^ 2)
    (fun n ↦ (n.choose 2 : ℤ) + n - j * n) (v_α2 k ℓ hℓ) (fun n ↦ v_δ n _ _)
    (fun n ↦ by
      have := two_choose n
      nlinarith [sq_nonneg ((n : ℤ) - j - 2)])
    (fun r _ ↦ gamma2' j r)
  choose S hβ hα using key
  refine ⟨∑ j ∈ range J, c j * S j, ?_, ?_⟩
  · convert hasSum_sum fun j (_ : j ∈ range J) ↦ (hβ j).mul_left (c j) using 1
    funext n
    rw [ψval, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have hA := qPochhammer_add' (a := (pp : K⸨X⸩)) (q := pp) n j
    simp only [δ2, β2]
    rw [hA, ← zpow_natCast (pp : K⸨X⸩) (n.choose 2 + n), ← zpow_natCast (pp : K⸨X⸩) n,
      ← zpow_mul, zp ((n.choose 2 : ℤ) + n - j * n) (((n.choose 2 + n : ℕ) : ℤ))
        ((n : ℤ) * -(j : ℤ)) (by push_cast; ring)]
    ring
  · convert hasSum_sum fun j (_ : j ∈ range J) ↦ (hα j).mul_left (c j) using 1
    funext r
    have hψr := hψ r
    simp only [T2val] at hψr
    have h1 := one_sub_ne (K := K) (2 * r + 1) (by omega)
    have hsum : ∑ j ∈ range J, c j * (α2 k ℓ r * ((1 - pp) * ((-1) ^ r *
        (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r - j * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) + 1 - j); pp)_(2 * j)))) =
        α2 k ℓ r * (1 - pp) * (-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) + r) *
          ∑ j ∈ range J, c j * ((pp : K⸨X⸩) ^ r) ^ (-(j : ℤ)) *
            ((pp : K⸨X⸩) ^ r * (pp : K⸨X⸩) ^ (1 - (j : ℤ)); pp)_(2 * j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast (pp : K⸨X⸩) r, ← zpow_mul, ← zpow_add₀ pp_ne_zero,
        zp ((r.choose 2 : ℤ) + r - j * r) ((r.choose 2 : ℤ) + r) ((r : ℤ) * -(j : ℤ))
          (by ring),
        show (r : ℤ) + (1 - (j : ℤ)) = (r : ℤ) + 1 - j by ring]
      ring
    have hx1 : ((pp : K⸨X⸩) ^ r) ^ (1 - (m : ℤ)) = pp ^ ((r : ℤ) * (1 - m)) := by
      rw [← zpow_natCast (pp : K⸨X⸩) r, ← zpow_mul]
    have hx2 : (pp : K⸨X⸩) ^ m * ((pp : K⸨X⸩) ^ r) ^ (2 * m) = pp ^ (m * (2 * r + 1)) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have hx3 : (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ r) ^ 2 = pp ^ (2 * r + 1) := by ring
    rw [hsum, hψr, hx1, hx2, hx3, α2, mul_sum]
    simp only [sum_mul]
    refine sum_congr rfl fun ν _ ↦ ?_
    have hE : E2 k ℓ m r ν = ((r.choose 2 : ℤ) + r) + (r : ℤ) * (1 - m) +
        (((k : ℤ) + 1) * r ^ 2 + k * r) + (-eν k ℓ ν) := by
      have h2 := two_E2 k ℓ m r ν
      have h3 := two_eν k ℓ ν
      have h4 := two_choose r
      linarith
    rw [neg_one_zpow_add, hE, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero]
    have hp1 : (1 : K⸨X⸩) - pp ≠ 0 := by simpa using one_sub_ne (K := K) 1 one_pos
    field_simp

/-! ## Theorem 113 (i): the series `A_α` -/

/-- `φ(x) = c·x + Σ_{j<J} c_j x^{−j}(x)_{j+1}`. -/
noncomputable def φval (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩) (x : K⸨X⸩) : K⸨X⸩ :=
  c * x + ∑ j ∈ range J, cj j * x ^ (-(j : ℤ)) * (x; pp)_(j + 1)

/-- `𝒯₁φ(x) = c·x + Σ_{j<J} c_j x^{−j}(1 − x)(xq^{−j})_{2j+1}`. -/
noncomputable def T1val (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩) (x : K⸨X⸩) : K⸨X⸩ :=
  c * x + ∑ j ∈ range J, cj j * x ^ (-(j : ℤ)) * (1 - x) *
    (x * (pp : K⸨X⸩) ^ (-(j : ℤ)); pp)_(2 * j + 1)

/-- `pn²/2 − αn/2 − (p′ν² + βν)/2` with `p = 2k + 3`, `α = 2a + 1`. -/
def E1 (k ℓ a n : ℕ) (ν : ℤ) : ℤ :=
  ((2 * k + 3) * (n : ℤ) ^ 2 - (2 * a + 1) * n - (2 * k + 1) * ν ^ 2 -
    (2 * ((k : ℤ) - ℓ) + 1) * ν) / 2

lemma two_E1 (k ℓ a n : ℕ) (ν : ℤ) : 2 * E1 k ℓ a n ν = (2 * k + 3) * (n : ℤ) ^ 2 -
    (2 * a + 1) * n - (2 * k + 1) * ν ^ 2 - (2 * ((k : ℤ) - ℓ) + 1) * ν := by
  apply Int.mul_ediv_cancel'
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n : ℤ)
  obtain ⟨t', ht'⟩ := Int.even_mul_succ_self ν
  exact ⟨(k + 1) * (n : ℤ) ^ 2 - (a + 1) * n - k * ν ^ 2 - ((k : ℤ) - ℓ) * ν + t - t',
    by linear_combination ht - ht'⟩

lemma one_add_ne (e : ℕ) (he : 0 < e) : (1 : K⸨X⸩) + pp ^ e ≠ 0 := by
  have h := one_sub_ne (K := K) e he
  intro h0
  have := congrArg Valued.v h0
  rw [map_zero, show (1 : K⸨X⸩) + pp ^ e = 1 - (-(pp ^ e)) by ring,
    Valuation.map_one_sub_of_lt _ (by
      rw [Valuation.map_neg, V104.v_pp_pow, ← exp_zero, exp_lt_exp]; omega)] at this
  exact one_ne_zero this

/-- `γ_r` for `δ1`, in finite form: `(−1)ʳq^{r(r−1)/2−jr}(q^{r−j})_{2j+1}`. -/
lemma gamma1' (j r : ℕ) :
    HasSum (fun s ↦ δ1 (K := K) j (r + s) * (1 / (pp; pp)_s) * (1 / (pp; pp)_(2 * r + s)))
      ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) - j * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) - j); pp)_(2 * j + 1)) := by
  convert gamma1 (K := K) j r using 1
  rw [← inf_ratio (r + j) (2 * j + 1) ((r : ℤ) - j) (by push_cast; ring)]
  ring

/-- `γ_r` for `δ0` (`r ≥ 1`): `(−1)ʳq^{r(r+1)/2}/(1 − qʳ)`. -/
lemma gamma0' (r : ℕ) :
    HasSum (fun s ↦ δ0 (K := K) (r + 1 + s) * (1 / (pp; pp)_s) *
        (1 / (pp; pp)_(2 * (r + 1) + s)))
      ((-1) ^ (r + 1) * (pp : K⸨X⸩) ^ ((((r + 1).choose 2 : ℕ) : ℤ) + (r + 1 : ℕ)) /
        (1 - pp ^ (r + 1))) := by
  convert gamma0 (K := K) r using 1
  have hq := isTopNil_pp (K := K)
  have h2 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩)) (r + 1) hq
  rw [show (pp : K⸨X⸩) * pp ^ (r + 1) = pp ^ ((r : ℤ) + 2) by
    rw [← pow_succ', ← zpow_natCast]; push_cast; ring_nf] at h2
  have hne : ((pp : K⸨X⸩) ^ ((r : ℤ) + 2); pp)_∞ ≠ 0 := fun h0 ↦
    pochInf_ne (K := K) (by rw [h2, h0, mul_zero])
  rw [h2, qPochhammer_succ']
  have := one_sub_ne (K := K) (r + 1) (by omega)
  rw [pow_succ'] at this
  field_simp [poch_ne, hne]
  ring_nf
  field_simp
  ring

/-- **Theorem 113 (i)** (v105): for `φ` with `𝒯₁φ = x^{1−a}(1 + x^α)/(1 + x)`, `α = 2a + 1`,
`A[φ] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}(q)_{n−1}φ(qⁿ)β_n` equals
`−Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν}q^{pn²/2−αn/2−(p′ν²+βν)/2}(1 + q^{αn})`, with `p = 2k + 3`,
`p′ = 2k + 1`, `β = 2(k − ℓ) + 1`.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology over `n + 1`,
`n ≥ 0` (both sides have the same sum `S`). `φ = c·x + Σ_{j<J} c_j x^{−j}(x)_{j+1}` is given by
its coefficients, and `𝒯₁φ = x^{1−a}(1 + x^α)/(1 + x)` is a hypothesis at the points `x = qⁿ`,
`n ≥ 1`, so `φ_α` of v105 is any such `φ`; its existence and uniqueness (D2) are not
formalised. `β_n` is defined from the `α_n` of Lemma 3.1 of the paper (relative to `a = 1`) by
the Bailey relation (`β1`); that this `β_n` is `H_n(k, ℓ; 1; q)` (Lemma 3.1, Hikami–Lovejoy) is
not formalised. Bailey's lemma at `ρ₁ = q^{1+j}` and `ρ₁ → 1`, `ρ₂ → ∞` is proved here
(`transfer`, `gamma1'`, `gamma0'`, from `hasSum_T`). Not formalised: the analytic statement for
`|q| < 1`.

[formalises: v105 Theorem 113 (i)] -/
theorem theorem113_i (k ℓ : ℕ) (hℓ : ℓ ≤ k) (a : ℕ) (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩)
    (hφ : ∀ n : ℕ, 1 ≤ n → T1val c J cj ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (a : ℤ)) *
      (1 + ((pp : K⸨X⸩) ^ n) ^ (2 * a + 1)) / (1 + pp ^ n)) :
    ∃ S, HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
        φval c J cj ((pp : K⸨X⸩) ^ (n + 1)) * β1 k ℓ (n + 1)) S ∧
      HasSum (fun n : ℕ ↦ -∑ ν ∈ Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
        (-1 : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) + ν) * (pp : K⸨X⸩) ^ (E1 k ℓ a (n + 1) ν) *
          (1 + pp ^ ((2 * a + 1) * (n + 1)))) S := by
  have hu : ∀ s, Valued.v (1 / ((pp : K⸨X⸩); pp)_s) ≤ 1 := v_inv_poch
  have key := fun j : ℕ ↦ transfer (α := α1 (K := K) k ℓ) (δ := δ1 j)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ 1 / (pp; pp)_s)
    (γ := fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) - j * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) - j); pp)_(2 * j + 1))
    hu hu (((k : ℤ) + 2) ^ 2) (((j : ℤ) + 2) ^ 2)
    (fun n ↦ (n.choose 2 : ℤ) - j * n) (v_α1 k ℓ hℓ) (fun n ↦ v_δ n _ _)
    (fun n ↦ by
      have := two_choose n
      nlinarith [sq_nonneg ((n : ℤ) - j - 2)])
    (fun r _ ↦ gamma1' j r)
  choose S hβ hα using key
  obtain ⟨S0, hβ0, hα0⟩ := transfer (α := α1 (K := K) k ℓ) (δ := δ0)
    (u := fun s ↦ 1 / (pp; pp)_s) (w := fun s ↦ 1 / (pp; pp)_s)
    (γ := fun r ↦ (-1) ^ r * (pp : K⸨X⸩) ^ (((r.choose 2 : ℕ) : ℤ) + (r : ℕ)) / (1 - pp ^ r))
    hu hu (((k : ℤ) + 2) ^ 2) 0 (fun n ↦ (n.choose 2 : ℤ) + n) (v_α1 k ℓ hℓ)
    (fun n ↦ v_δ n _ _) (fun n ↦ by
      have := two_choose n
      nlinarith)
    (fun r hr ↦ by
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
        rcases r with _ | r
        · exact absurd (α1_zero k ℓ) hr
        · omega⟩
      exact gamma0' r)
  set f : ℕ → K⸨X⸩ := fun n ↦ c * (δ0 n * β1 k ℓ n) + ∑ j ∈ range J, cj j * (δ1 j n * β1 k ℓ n)
    with hf
  set g : ℕ → K⸨X⸩ := fun r ↦ c * (α1 k ℓ r * ((-1) ^ r *
      (pp : K⸨X⸩) ^ (((r.choose 2 : ℕ) : ℤ) + (r : ℕ)) / (1 - pp ^ r))) +
    ∑ j ∈ range J, cj j * (α1 k ℓ r * ((-1) ^ r * (pp : K⸨X⸩) ^ ((r.choose 2 : ℤ) - j * r) *
        ((pp : K⸨X⸩) ^ ((r : ℤ) - j); pp)_(2 * j + 1))) with hg
  have hF : HasSum f (c * S0 + ∑ j ∈ range J, cj j * S j) :=
    (hβ0.mul_left c).add (hasSum_sum fun j (_ : j ∈ range J) ↦ (hβ j).mul_left (cj j))
  have hG : HasSum g (c * S0 + ∑ j ∈ range J, cj j * S j) :=
    (hα0.mul_left c).add (hasSum_sum fun j (_ : j ∈ range J) ↦ (hα j).mul_left (cj j))
  have hβ10 : β1 (K := K) k ℓ 0 = 0 := by simp [β1, α1_zero]
  have hf0 : f 0 = 0 := by simp [hf, hβ10]
  have hg0 : g 0 = 0 := by simp [hg, α1_zero]
  have hF' := (hasSum_nat_add_iff' 1).mpr hF
  have hG' := (hasSum_nat_add_iff' 1).mpr hG
  simp only [range_one, sum_singleton, hf0, hg0, sub_zero] at hF' hG'
  refine ⟨c * S0 + ∑ j ∈ range J, cj j * S j, ?_, ?_⟩
  · convert hF' using 1
    funext n
    simp only [hf, φval, mul_add, add_mul, mul_sum, sum_mul]
    congr 1
    · simp only [δ0]
      rw [show n + 1 - 1 = n by omega, ← zpow_natCast (pp : K⸨X⸩) ((n + 1).choose 2),
        zpow_add₀ pp_ne_zero]
      simp only [zpow_natCast]
      ring
    · refine sum_congr rfl fun j _ ↦ ?_
      have hA := qPochhammer_add' (a := (pp : K⸨X⸩)) (q := pp) n (j + 1)
      rw [← pow_succ'] at hA
      simp only [δ1]
      rw [show n + 1 + j = n + (j + 1) by ring, hA,
        ← zpow_natCast (pp : K⸨X⸩) ((n + 1).choose 2), ← zpow_natCast (pp : K⸨X⸩) (n + 1),
        ← zpow_mul, zp (((n + 1).choose 2 : ℕ) - j * ((n + 1 : ℕ) : ℤ))
          ((n + 1).choose 2 : ℕ) (((n + 1 : ℕ) : ℤ) * -(j : ℤ)) (by ring)]
      ring
  · convert hG' using 1
    funext r
    have hφr := hφ (r + 1) (by omega)
    have h1 := one_sub_ne (K := K) (r + 1) (by omega)
    have h2 := one_add_ne (K := K) (r + 1) (by omega)
    have hsum : g (r + 1) = α1 k ℓ (r + 1) * (-1) ^ (r + 1) *
        (pp : K⸨X⸩) ^ (((r + 1).choose 2 : ℕ) : ℤ) *
          T1val c J cj ((pp : K⸨X⸩) ^ (r + 1)) / (1 - pp ^ (r + 1)) := by
      simp only [hg, T1val, mul_add, add_div, mul_sum, sum_div]
      congr 1
      · rw [zpow_add₀ pp_ne_zero]
        simp only [zpow_natCast]
        field_simp
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [← zpow_natCast (pp : K⸨X⸩) (r + 1), ← zpow_mul, ← zpow_add₀ pp_ne_zero,
          zp (((r + 1).choose 2 : ℕ) - j * ((r + 1 : ℕ) : ℤ)) ((r + 1).choose 2 : ℕ)
            (((r + 1 : ℕ) : ℤ) * -(j : ℤ)) (by ring)]
        push_cast
        have h1z : (1 : K⸨X⸩) - pp ^ ((r : ℤ) + 1) ≠ 0 := by
          rw [zpow_add₀ pp_ne_zero, zpow_one, zpow_natCast, ← pow_succ]; exact h1
        field_simp
        ring
    have hx1 : ((pp : K⸨X⸩) ^ (r + 1)) ^ (1 - (a : ℤ)) = pp ^ (((r + 1 : ℕ) : ℤ) * (1 - a)) := by
      rw [← zpow_natCast (pp : K⸨X⸩) (r + 1), ← zpow_mul]
    have hx2 : ((pp : K⸨X⸩) ^ (r + 1)) ^ (2 * a + 1) = pp ^ ((2 * a + 1) * (r + 1)) := by
      rw [← pow_mul, mul_comm]
    rw [hsum, hφr, hx1, hx2, α1]
    simp only [neg_mul, neg_div, mul_sum, sum_mul, sum_div]
    congr 1
    refine sum_congr rfl fun ν _ ↦ ?_
    have hE : E1 k ℓ a (r + 1) ν = ((((r + 1).choose 2 : ℕ) : ℤ)) + ((r + 1 : ℕ) : ℤ) * (1 - a) +
        (((k : ℤ) + 1) * ((r + 1 : ℕ) : ℤ) ^ 2 - ((r + 1 : ℕ) : ℤ)) + (-eν k ℓ ν) := by
      have h3 := two_E1 k ℓ a (r + 1) ν
      have h4 := two_eν k ℓ ν
      have h5 := two_choose (r + 1)
      linarith
    rw [neg_one_zpow_add, hE, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero, zpow_add₀ pp_ne_zero]
    field_simp
    ring

/-! ## The end cases (D3): `φ₁ = x` and `ψ₁ = 1` -/

/-- `A₁ = A[x]` (the series of `F₃`, Proposition 3.2 of the paper):
`Σ_{n≥1} (−1)ⁿq^{n(n+1)/2}(q)_{n−1}β_n = −Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν}
q^{pn²/2−n/2−(p′ν²+βν)/2}(1 + qⁿ)`. -/
theorem theorem113_A1 (k ℓ : ℕ) (hℓ : ℓ ≤ k) :
    ∃ S, HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
        (pp : K⸨X⸩) ^ (n + 1) * β1 k ℓ (n + 1)) S ∧
      HasSum (fun n : ℕ ↦ -∑ ν ∈ Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
        (-1 : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) + ν) * (pp : K⸨X⸩) ^ (E1 k ℓ 0 (n + 1) ν) *
          (1 + pp ^ ((2 * 0 + 1) * (n + 1)))) S := by
  obtain ⟨S, h1, h2⟩ := theorem113_i (K := K) k ℓ hℓ 0 1 0 (fun _ ↦ 0) fun n hn ↦ by
    have := one_add_ne (K := K) n hn
    simp only [T1val, range_zero, sum_empty, add_zero, one_mul, Nat.cast_zero, sub_zero,
      zpow_one, mul_zero, zero_add, pow_one]
    field_simp
  refine ⟨S, ?_, h2⟩
  convert h1 using 2 with n
  simp [φval]

/-- `B[1]` (`ψ₁ = 1`, `m = 1`, `α = 2k + 1`; the series of `F₁`, Proposition 3.2 of the paper):
`Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙβ_n = Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν}
q^{pn²/2+(p−2)n/2−(p′ν²+βν)/2}(1 − q^{2n+1})`. -/
theorem theorem113_B1 (k ℓ : ℕ) (hℓ : ℓ ≤ k) :
    ∃ S, HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n.choose 2 + n) * (pp; pp)_n *
        β2 k ℓ n) S ∧
      HasSum (fun n : ℕ ↦ ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ((n : ℤ) + ν) *
        (pp : K⸨X⸩) ^ (E2 k ℓ 1 n ν) * (1 - pp ^ (1 * (2 * n + 1)))) S := by
  obtain ⟨S, h1, h2⟩ := theorem113_ii (K := K) k ℓ hℓ 1 1 (fun _ ↦ 1) fun n ↦ by
    have := one_sub_ne (K := K) (2 * n + 1) (by omega)
    rw [show (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ n) ^ 2 = pp ^ (2 * n + 1) by ring]
    simp only [T2val, range_one, sum_singleton, Nat.cast_zero, neg_zero, zpow_zero, mul_one,
      Nat.cast_one, sub_self, mul_zero, qPochhammer_zero, pow_one]
    rw [show (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ n) ^ 2 = pp ^ (2 * n + 1) by ring]
    field_simp
  refine ⟨S, ?_, h2⟩
  convert h1 using 2 with n
  simp [ψval]

/-- **Theorem 113** (v105), both parts: `A[φ_α]` and `B[ψ_m]` are the Hecke-type double sums of
`theorem113_i` and `theorem113_ii`.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology. Given Lemma 3.1
of the paper (`β_n = H_n(k, ℓ; b; q)`), as in the addendum: `β_n` is defined from the `α_n` of
Lemma 3.1 by the Bailey relation (`β1`, `β2`), and that identification is not formalised. `φ_α`,
`ψ_m` are any Laurent polynomials with the defining property at the points `x = qⁿ`;
their existence (D2) is Lemma P104 (`MockTheta.V128.theorem113_closed`). Bailey's lemma at
`ρ₁ = q^{1+j}` and `ρ₁ → 1` is proved here. Not formalised: the analytic statement for `|q| < 1`.

[formalises: v105 Theorem 113] -/
theorem theorem113 (k ℓ : ℕ) (hℓ : ℓ ≤ k) (a : ℕ) (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩)
    (hφ : ∀ n : ℕ, 1 ≤ n → T1val c J cj ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (a : ℤ)) *
      (1 + ((pp : K⸨X⸩) ^ n) ^ (2 * a + 1)) / (1 + pp ^ n))
    (m J' : ℕ) (c' : ℕ → K⸨X⸩)
    (hψ : ∀ n : ℕ, T2val J' c' ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (m : ℤ)) *
      (1 - pp ^ m * ((pp : K⸨X⸩) ^ n) ^ (2 * m)) / (1 - pp * ((pp : K⸨X⸩) ^ n) ^ 2)) :
    (∃ S, HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
        φval c J cj ((pp : K⸨X⸩) ^ (n + 1)) * β1 k ℓ (n + 1)) S ∧
      HasSum (fun n : ℕ ↦ -∑ ν ∈ Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
        (-1 : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) + ν) * (pp : K⸨X⸩) ^ (E1 k ℓ a (n + 1) ν) *
          (1 + pp ^ ((2 * a + 1) * (n + 1)))) S) ∧
    (∃ S, HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n.choose 2 + n) * (pp; pp)_n *
        ψval J' c' ((pp : K⸨X⸩) ^ n) * β2 k ℓ n) S ∧
      HasSum (fun n : ℕ ↦ ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ((n : ℤ) + ν) *
        (pp : K⸨X⸩) ^ (E2 k ℓ m n ν) * (1 - pp ^ (m * (2 * n + 1)))) S) :=
  ⟨theorem113_i k ℓ hℓ a c J cj hφ, theorem113_ii k ℓ hℓ m J' c' hψ⟩

end MockTheta.V105
