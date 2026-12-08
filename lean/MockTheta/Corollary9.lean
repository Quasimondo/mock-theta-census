module

public import MockTheta.Theorem113
import Mathlib.Tactic

/-!
# Corollary 9 (v105): the series `A_α`, `B_α` as cone sums

With `p = 2k + 3`, `p′ = 2k + 1`, `β = 2(k − ℓ) + 1`, `X = 2pn + α`, `Y = 2p′ν + β`,
`𝒩⁺ = Σ_{p′|X| > p|Y|} (−1)^{n+ν}q^{X²/(8p)−Y²/(8p′)−Q(a)}`; the exponent is
`(pn² + αn)/2 − (p′ν² + βν)/2` (`eP`). The Hecke forms of Theorem 113 are sums over the domains
`D = {−|n| ≤ ν < |n|}` (for `A_α`, after `n ↦ −n`) and `D₂`, which differ from the cone only on
a diagonal; the diagonal sums give the Laurent polynomials.

The comparison of `D` with the cone (`cone_iff_A`) is integer arithmetic: the cone condition is
`(Pu < P′t ∧ −Pu < P′t) ∨ (Pu < −P′t ∧ −Pu < −P′t)` (`abs_cone`), and each of the four
inequalities is `c < 2pp′z` or `2pp′z < c` for `z = n ± ν` and `c = p′α ± pβ` with
`|c| < 2pp′` (`Lp`, `Ln`).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V105

open Theorem31 PropN V107 V104

variable {K : Type*} [Field K]

/-- `(pn² + αn)/2` with `p = 2k + 3`, `α = 2a + 1`. -/
def en (k a : ℕ) (n : ℤ) : ℤ := ((2 * k + 3) * n ^ 2 + (2 * a + 1) * n) / 2

lemma two_en (k a : ℕ) (n : ℤ) : 2 * en k a n = (2 * k + 3) * n ^ 2 + (2 * a + 1) * n := by
  apply Int.mul_ediv_cancel'
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self n
  exact ⟨(k + 1) * n ^ 2 + a * n + t, by linear_combination ht⟩

/-- The exponent `X²/(8p) − Y²/(8p′) − Q(a) = (pn² + αn)/2 − (p′ν² + βν)/2`. -/
def eP (k ℓ a : ℕ) (n ν : ℤ) : ℤ := en k a n - eν k ℓ ν

/-- The term `(−1)^{n+ν}q^{eP(n, ν)}` of `𝒩⁺`. -/
noncomputable def gP (k ℓ a : ℕ) (n ν : ℤ) : K⸨X⸩ := (-1) ^ (n + ν) * (pp : K⸨X⸩) ^ eP k ℓ a n ν

/-- The cone `p′|X| > p|Y|`. -/
abbrev coneP (k ℓ a : ℕ) (n ν : ℤ) : Prop :=
  (2 * k + 3 : ℤ) * |2 * (2 * k + 1) * ν + (2 * ((k : ℤ) - ℓ) + 1)| <
    (2 * k + 1) * |2 * (2 * k + 3) * n + (2 * a + 1)|

/-- `𝒩⁺ = Σ_{p′|X| > p|Y|} (−1)^{n+ν}q^{X²/(8p)−Y²/(8p′)−Q(a)}` for the component `(α, β)`,
`α = 2a + 1`, `β = 2(k − ℓ) + 1`. -/
noncomputable def Nplus (k ℓ a : ℕ) : K⸨X⸩ :=
  ∑' x : ℤ × ℤ, if coneP k ℓ a x.1 x.2 then gP k ℓ a x.1 x.2 else 0

/-! ## Integer lemmas -/

lemma Lp (M c z : ℤ) (hM : 0 < M) (h0 : 0 < c) (h1 : c < 2 * M) :
    (c < 2 * M * z ↔ 1 ≤ z) ∧ (2 * M * z < c ↔ z ≤ 0) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩, ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩⟩
  · by_contra h'; push Not at h'; nlinarith
  · by_contra h'; push Not at h'; nlinarith

lemma Ln (M c z : ℤ) (hM : 0 < M) (h0 : c < 0) (h1 : -(2 * M) < c) :
    (c < 2 * M * z ↔ 0 ≤ z) ∧ (2 * M * z < c ↔ z ≤ -1) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩, ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩⟩
  · by_contra h'; push Not at h'; nlinarith
  · by_contra h'; push Not at h'; nlinarith

lemma abs_cone (A B t u : ℤ) (hA : 0 < A) (hB : 0 < B) :
    A * |u| < B * |t| ↔ (A * u < B * t ∧ -(A * u) < B * t) ∨
      (A * u < -(B * t) ∧ -(A * u) < -(B * t)) := by
  rcases abs_cases u with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ <;>
  rcases abs_cases t with ⟨ht, ht'⟩ | ⟨ht, ht'⟩ <;> rw [hu, ht] <;>
  constructor <;> intro h <;>
  first
  | (left; constructor <;> nlinarith)
  | (right; constructor <;> nlinarith)
  | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith)

/-- The domain `{−|n| ≤ ν < |n|}` of the Hecke form of `A_α` (after `n ↦ −n`). -/
abbrev DA (n ν : ℤ) : Prop := (1 ≤ n ∧ -n ≤ ν ∧ ν < n) ∨ (n ≤ -1 ∧ n ≤ ν ∧ ν < -n)

/-- The cone of `(−α, β)` is `D`, except on the diagonal `ν = −n` when `α > β`. -/
lemma cone_iff_A (k ℓ a : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (n ν : ℤ) :
    coneP k ℓ a (-n) ν ↔ (DA n ν ∧ ¬(k < a + ℓ ∧ 1 ≤ n ∧ ν = -n)) ∨
      (k < a + ℓ ∧ n ≤ 0 ∧ ν = -n) := by
  have hP : (0 : ℤ) < 2 * k + 3 := by positivity
  have hP' : (0 : ℤ) < 2 * k + 1 := by positivity
  have hM : (0 : ℤ) < (2 * k + 3) * (2 * k + 1) := by positivity
  have hk : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have hl : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ1
  have hak : (a : ℤ) ≤ k := by exact_mod_cast ha
  have ha0 : (0 : ℤ) ≤ a := by positivity
  rw [coneP, abs_cone _ _ _ _ hP hP']
  set P : ℤ := 2 * k + 3
  set P' : ℤ := 2 * k + 1
  set α : ℤ := 2 * a + 1
  set β : ℤ := 2 * ((k : ℤ) - ℓ) + 1
  have e1 : P * (2 * P' * ν + β) < P' * (2 * P * -n + α) ↔
      2 * (P * P') * (n + ν) < P' * α - P * β := by constructor <;> intro h <;> linarith
  have e2 : -(P * (2 * P' * ν + β)) < P' * (2 * P * -n + α) ↔
      2 * (P * P') * (n - ν) < P' * α + P * β := by constructor <;> intro h <;> linarith
  have e3 : P * (2 * P' * ν + β) < -(P' * (2 * P * -n + α)) ↔
      P' * α + P * β < 2 * (P * P') * (n - ν) := by constructor <;> intro h <;> linarith
  have e4 : -(P * (2 * P' * ν + β)) < -(P' * (2 * P * -n + α)) ↔
      P' * α - P * β < 2 * (P * P') * (n + ν) := by constructor <;> intro h <;> linarith
  have hc := Lp (P * P') (P' * α + P * β) (n - ν) hM (by positivity) (by nlinarith)
  rw [e1, e2, e3, e4, hc.1, hc.2]
  rcases lt_or_ge k (a + ℓ) with hd | hd
  · have hd' : (k : ℤ) < a + ℓ := by exact_mod_cast hd
    have hc' := Lp (P * P') (P' * α - P * β) (n + ν) hM (by nlinarith) (by nlinarith)
    rw [hc'.1, hc'.2]
    omega
  · have hd' : (a : ℤ) + ℓ ≤ k := by exact_mod_cast hd
    have hc' := Ln (P * P') (P' * α - P * β) (n + ν) hM (by nlinarith) (by nlinarith)
    rw [hc'.1, hc'.2]
    omega

/-! ## Summability on `ℤ × ℤ` -/

lemma summable_Z2 (F : ℤ × ℤ → K⸨X⸩) (E : ℤ × ℤ → ℤ) (C : ℤ)
    (hF : ∀ x, F x ≠ 0 → |x.2| ≤ |x.1| ∧ Valued.v (F x) ≤ exp (-E x) ∧ |x.1| ≤ E x + C) :
    Summable F := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {x : ℤ × ℤ | F x ≠ 0 ∧ E x < D}.Finite := by
    refine ((Set.finite_Icc (-(D + C)) (D + C)).prod (Set.finite_Icc (-(D + C)) (D + C))).subset
      fun x hx ↦ ?_
    obtain ⟨h0, hE⟩ := hx
    obtain ⟨h1, -, h3⟩ := hF x h0
    have b1 := abs_le.mp (show |x.1| ≤ D + C by linarith)
    have b2 := abs_le.mp (show |x.2| ≤ D + C by linarith)
    simp only [Set.mem_prod, Set.mem_Icc]
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  by_cases h0 : F x = 0
  · rw [h0, map_zero]; exact zero_le
  · obtain ⟨-, h2, -⟩ := hF x h0
    simp only [not_and, not_lt] at hx
    exact h2.trans (exp_le_exp.mpr (by linarith [hx h0]))

lemma v_gP (k ℓ a : ℕ) (n ν : ℤ) : Valued.v (gP (K := K) k ℓ a n ν) = exp (-eP k ℓ a n ν) := by
  rw [gP, map_mul, v_neg_one_zpow, one_mul, V61.v_pp_zpow]

/-- On `|ν| ≤ |n|` the exponent of the coset `(−α, β)` grows like `n²`. -/
lemma eP_bound (k ℓ a : ℕ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (n ν : ℤ) (h : |ν| ≤ |n|) :
    |n| ≤ eP k ℓ a (-n) ν + (2 * k + 4) ^ 2 := by
  have h1 := two_en k a (-n)
  have h2 := two_eν k ℓ ν
  have hk : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have hak : (a : ℤ) ≤ k := by exact_mod_cast ha
  have hsq : ν ^ 2 ≤ n ^ 2 := by rw [← sq_abs ν, ← sq_abs n]; nlinarith [abs_nonneg ν]
  have hnu : ν ≤ |n| := by linarith [le_abs_self ν]
  have hn : n ≤ |n| := le_abs_self n
  have hn' : -n ≤ |n| := neg_le_abs n
  have hsq' : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
  have q1 : (k : ℤ) * ν ^ 2 ≤ k * n ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have q2 : ((k : ℤ) - ℓ) * ν ≤ ((k : ℤ) - ℓ) * |n| :=
    mul_le_mul_of_nonneg_left hnu (by linarith)
  have q3 : (a : ℤ) * n ≤ a * |n| := mul_le_mul_of_nonneg_left hn (by positivity)
  have q4 : (k : ℤ) * |n| ≥ a * |n| := mul_le_mul_of_nonneg_right hak (abs_nonneg n)
  have q5 : (k : ℤ) * |n| ≥ ((k : ℤ) - ℓ) * |n| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg n)
  have q6 := sq_nonneg (|n| - k - 1)
  have q7 : (k : ℤ) * n ^ 2 = k * |n| ^ 2 := by rw [hsq']
  have q8 : (0 : ℤ) ≤ (k : ℤ) ^ 2 := sq_nonneg _
  have q9 : (0 : ℤ) ≤ (k : ℤ) := by positivity
  have q10 : (0 : ℤ) ≤ (ℓ : ℤ) * |n| := by positivity
  simp only [eP]
  ring_nf at h1 h2 q1 q2 q3 q4 q5 q6 q7 q10 hsq hsq' ⊢
  linarith

/-! ## Exponents and signs -/

lemma eP_neg_E1 (k ℓ a n : ℕ) (ν : ℤ) : eP k ℓ a (-(n : ℤ)) ν = E1 k ℓ a n ν := by
  have h1 := two_en k a (-(n : ℤ))
  have h2 := two_eν k ℓ ν
  have h3 := two_E1 k ℓ a n ν
  simp only [eP]
  ring_nf at h1 h2 h3 ⊢
  linarith

lemma eP_pos_E1 (k ℓ a n : ℕ) (ν : ℤ) :
    eP k ℓ a n ν = E1 k ℓ a n ν + (((2 * a + 1) * n : ℕ) : ℤ) := by
  have h1 := two_en k a n
  have h2 := two_eν k ℓ ν
  have h3 := two_E1 k ℓ a n ν
  simp only [eP]
  push_cast
  ring_nf at h1 h2 h3 ⊢
  linarith

lemma eP_diag1 (k ℓ a : ℕ) (N : ℤ) :
    eP k ℓ a (-N) (-N) = N ^ 2 - ((a : ℤ) + ℓ - k) * N := by
  have h1 := two_en k a (-N)
  have h2 := two_eν k ℓ (-N)
  simp only [eP]
  ring_nf at h1 h2 ⊢
  linarith

lemma eP_diag2 (k ℓ a : ℕ) (m : ℤ) :
    eP k ℓ a m m = m ^ 2 + ((a : ℤ) + ℓ - k) * m := by
  have h1 := two_en k a m
  have h2 := two_eν k ℓ m
  simp only [eP]
  ring_nf at h1 h2 ⊢
  linarith

lemma neg_one_zpow_neg_add (N ν : ℤ) : (-1 : K⸨X⸩) ^ (-N + ν) = (-1) ^ (N + ν) := by
  rw [show -N + ν = (N + ν) + (-N + -N) by ring, zpow_add₀ (by norm_num),
    Even.neg_one_zpow ⟨-N, rfl⟩, mul_one]

lemma DA_abs {n ν : ℤ} (h : DA n ν) : |ν| ≤ |n| := by
  rcases abs_cases n with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, abs_le] <;> omega

lemma DA_iff (n ν : ℤ) : DA n ν ↔ ν ∈ Ico (-|n|) |n| := by
  rw [mem_Ico]
  rcases abs_cases n with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

lemma summable_diag (d : ℤ) (s : ℤ) :
    Summable fun n : ℕ ↦ (pp : K⸨X⸩) ^ (((n : ℤ) + s) ^ 2 - d * ((n : ℤ) + s)) :=
  (isBase_pp (K := K)).summable ((d + 1) ^ 2 + s ^ 2 + 1) fun n ↦ by
    rw [V61.v_pp_zpow, exp_le_exp]
    nlinarith [sq_nonneg (2 * ((n : ℤ) + s) - d - 1), sq_nonneg (2 * s + 1), sq_nonneg (d + 1)]

/-! ## Corollary 9 for `A_α` -/

/-- **Corollary 9** (v105), the series `A_α`: `A_α = −𝒩⁺ − Σ_{i=1}^{d−1} q^{−i(d−i)}`,
`d = (α − β)/2`, for `α = 2a + 1 ≤ 2k + 1`, `1 ≤ ℓ ≤ k`.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology; `𝒩⁺` is an
unconditional sum over `ℤ²` (`Nplus`). Rests on Theorem 113 (i) as formalised here: `φ_α` is any
Laurent polynomial with the defining property at the points `x = qⁿ` (its existence (D2) is not
formalised), and `β_n` is defined from the `α_n` of Lemma 3.1 by the Bailey relation, so the
identification with `H_n(k, ℓ; 1; q)` (Lemma 3.1) is not formalised. The comparison of the Hecke
domain with the cone (D4) is proved for all `k` (`cone_iff_A`). Not formalised: `|q| < 1`.

[formalises: v105 Corollary 9 (A_α)] -/
theorem corollary9_A (k ℓ a : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (c : K⸨X⸩) (J : ℕ)
    (cj : ℕ → K⸨X⸩)
    (hφ : ∀ n : ℕ, 1 ≤ n → T1val c J cj ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (a : ℤ)) *
      (1 + ((pp : K⸨X⸩) ^ n) ^ (2 * a + 1)) / (1 + pp ^ n)) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
        φval c J cj ((pp : K⸨X⸩) ^ (n + 1)) * β1 k ℓ (n + 1))
      (-Nplus k ℓ a - ∑ i ∈ Ico 1 (a + ℓ - k),
        (pp : K⸨X⸩) ^ (-((i : ℤ) * (((a + ℓ - k : ℕ) : ℤ) - i)))) := by
  obtain ⟨S, hA, hH⟩ := theorem113_i (K := K) k ℓ hℓ a c J cj hφ
  set gA : ℤ × ℤ → K⸨X⸩ := fun x ↦ gP k ℓ a (-x.1) x.2 with hgA
  set hD : ℤ × ℤ → K⸨X⸩ := fun x ↦ if DA x.1 x.2 then gA x else 0 with hhD
  set hC : ℤ × ℤ → K⸨X⸩ := fun x ↦ if coneP k ℓ a (-x.1) x.2 then gA x else 0 with hhC
  have hcone_abs : ∀ x : ℤ × ℤ, coneP k ℓ a (-x.1) x.2 → |x.2| ≤ |x.1| := fun x h ↦ by
    rcases (cone_iff_A k ℓ a hℓ1 hℓ ha x.1 x.2).mp h with ⟨h', -⟩ | ⟨-, -, h'⟩
    · exact DA_abs h'
    · rw [h', abs_neg]
  have sD : Summable hD := summable_Z2 hD (fun x ↦ eP k ℓ a (-x.1) x.2) ((2 * k + 4) ^ 2)
    fun x hx ↦ by
      simp only [hhD] at hx ⊢
      split_ifs at hx ⊢ with h
      · exact ⟨DA_abs h, (v_gP _ _ _ _ _).le, eP_bound k ℓ a hℓ ha _ _ (DA_abs h)⟩
      · exact absurd rfl hx
  have sC : Summable hC := summable_Z2 hC (fun x ↦ eP k ℓ a (-x.1) x.2) ((2 * k + 4) ^ 2)
    fun x hx ↦ by
      simp only [hhC] at hx ⊢
      split_ifs at hx ⊢ with h
      · exact ⟨hcone_abs x h, (v_gP _ _ _ _ _).le, eP_bound k ℓ a hℓ ha _ _ (hcone_abs x h)⟩
      · exact absurd rfl hx
  -- the rows of `hD` are the Hecke form
  set r : ℤ → K⸨X⸩ := fun n ↦ ∑ ν ∈ Ico (-|n|) |n|, gA (n, ν) with hr
  have hrow : ∀ n : ℤ, HasSum (fun ν ↦ hD (n, ν)) (r n) := fun n ↦ by
    have e : r n = ∑ ν ∈ Ico (-|n|) |n|, hD (n, ν) := by
      refine sum_congr rfl fun ν hν ↦ ?_
      simp only [hhD]
      exact (ite_eq_left_of_eq_true _ _ (eq_true ((DA_iff n ν).mpr hν))).symm
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun ν hν ↦ by
      simp only [hhD]
      exact ite_eq_right_of_eq_false _ _ (eq_false (by rwa [DA_iff]))
  have hN := (sD.hasSum.prod_fiberwise hrow).nat_add_neg
  have hr0 : r 0 = 0 := by simp [hr]
  have hN1 := (hasSum_nat_add_iff' 1).mpr (by rwa [hr0, add_zero] at hN)
  simp only [range_one, sum_singleton, Nat.cast_zero, neg_zero, hr0, add_zero,
    sub_zero] at hN1
  have hHT : HasSum (fun n : ℕ ↦ -∑ ν ∈ Ico (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ),
      (-1 : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) + ν) * (pp : K⸨X⸩) ^ (E1 k ℓ a (n + 1) ν) *
        (1 + pp ^ ((2 * a + 1) * (n + 1)))) (-∑' x, hD x) := by
    convert hN1.neg using 1
    funext n
    simp only [hr, hgA, abs_neg, Nat.abs_cast, neg_neg, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [gP]
    rw [eP_neg_E1, eP_pos_E1, neg_one_zpow_neg_add, zpow_add₀ pp_ne_zero, zpow_natCast]
    ring
  have hST : S = -∑' x, hD x := hH.unique hHT
  have hNC : Nplus (K := K) k ℓ a = ∑' x, hC x := by
    rw [Nplus, ← ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).tsum_eq]
    rfl
  rcases lt_or_ge k (a + ℓ) with hd | hd
  · -- `α > β`: the two diagonals
    set dN := a + ℓ - k with hdN
    have hdN' : ((dN : ℕ) : ℤ) = (a : ℤ) + ℓ - k := by rw [hdN]; push_cast [hd.le]; omega
    set c1 : ℤ × ℤ → K⸨X⸩ := fun x ↦ if 1 ≤ x.1 ∧ x.2 = -x.1 then gA x else 0 with hc1
    set c2 : ℤ × ℤ → K⸨X⸩ := fun x ↦ if x.1 ≤ 0 ∧ x.2 = -x.1 then gA x else 0 with hc2
    have hpt : ∀ x, hD x = hC x + c1 x - c2 x := fun x ↦ by
      have hiff := cone_iff_A k ℓ a hℓ1 hℓ ha x.1 x.2
      simp only [hhD, hhC, hc1, hc2, hiff]
      split_ifs <;> simp only [DA] at * <;> first | ring1 | (exfalso; omega)
    set f1 : ℕ → K⸨X⸩ := fun n ↦ (pp : K⸨X⸩) ^ (((n : ℤ) + 1) ^ 2 - dN * ((n : ℤ) + 1))
      with hf1
    set f2 : ℕ → K⸨X⸩ := fun m ↦ (pp : K⸨X⸩) ^ (((m : ℤ) + 0) ^ 2 - (-(dN : ℤ)) * ((m : ℤ) + 0))
      with hf2
    have hs1 := (summable_diag (K := K) dN 1).hasSum
    have hs2 := (summable_diag (K := K) (-(dN : ℤ)) 0).hasSum
    have hι1 : Injective fun n : ℕ ↦ ((n : ℤ) + 1, -((n : ℤ) + 1)) := fun m n h ↦ by
      simp only [Prod.mk.injEq] at h; omega
    have hι2 : Injective fun m : ℕ ↦ (-(m : ℤ), (m : ℤ)) := fun m n h ↦ by
      simp only [Prod.mk.injEq] at h; omega
    have hC1 : HasSum c1 (∑' n, f1 n) := by
      refine (hι1.hasSum_iff fun x hx ↦ ?_).mp ?_
      · simp only [hc1]
        refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx ⟨(x.1 - 1).toNat, ?_⟩)
        ext <;> simp only <;> omega
      · convert hs1 using 1
        funext n
        simp only [comp_apply, hc1, hgA, gP]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by simp⟩), eP_diag1, hdN',
          Even.neg_one_zpow ⟨-((n : ℤ) + 1), by ring⟩, one_mul]
    have hC2 : HasSum c2 (∑' m, f2 m) := by
      refine (hι2.hasSum_iff fun x hx ↦ ?_).mp ?_
      · simp only [hc2]
        refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx ⟨(-x.1).toNat, ?_⟩)
        ext <;> simp only <;> omega
      · convert hs2 using 1
        funext m
        simp only [comp_apply, hc2, hgA, gP, neg_neg]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by simp⟩), eP_diag2, hdN',
          Even.neg_one_zpow ⟨(m : ℤ), by ring⟩, one_mul]
        ring_nf
    have hT : ∑' x, hD x = Nplus k ℓ a + (∑' n, f1 n) - ∑' m, f2 m := by
      rw [hNC]
      exact ((sC.hasSum.add hC1).sub hC2 |>.congr_fun fun x ↦ hpt x) |>.tsum_eq
    -- the Laurent polynomial
    have hpoly : (∑' n, f1 n) - ∑' m, f2 m = ∑ i ∈ Ico 1 dN,
        (pp : K⸨X⸩) ^ (-((i : ℤ) * ((dN : ℤ) - i))) := by
      have h := (hasSum_nat_add_iff' (dN - 1)).mpr hs1
      have h2 : (fun m ↦ f1 (m + (dN - 1))) = f2 := by
        funext m
        simp only [hf1, hf2]
        congr 1
        push_cast [show 1 ≤ dN by omega]
        ring
      rw [h2] at h
      rw [h.tsum_eq, Finset.sum_Ico_eq_sum_range]
      rw [sub_sub_cancel]
      refine sum_congr rfl fun i _ ↦ ?_
      show (pp : K⸨X⸩) ^ _ = (pp : K⸨X⸩) ^ _
      congr 1
      push_cast
      ring
    rw [hST, hT, add_sub_assoc, hpoly] at hA
    convert hA using 1
    ring
  · -- `α ≤ β`: `D` is the cone
    have hpt : ∀ x, hD x = hC x := fun x ↦ by
      have hiff := cone_iff_A k ℓ a hℓ1 hℓ ha x.1 x.2
      simp only [hhD, hhC, hiff]
      split_ifs <;> first | rfl | (simp only [DA] at *; omega)
    rw [hST, show (∑' x, hD x) = ∑' x, hC x from tsum_congr hpt, ← hNC] at hA
    rw [show a + ℓ - k = 0 by omega, Finset.Ico_eq_empty_of_le (by omega), sum_empty, sub_zero]
    exact hA

/-! ## Corollary 9 for `B_α` -/

/-- The domain `D₂ = {|ν| ≤ n} ∪ {|ν| ≤ −n − 1}` of the Hecke form of `B_α`. -/
abbrev DB (n ν : ℤ) : Prop := (0 ≤ n ∧ -n ≤ ν ∧ ν ≤ n) ∨ (n ≤ -1 ∧ n + 1 ≤ ν ∧ ν ≤ -n - 1)

/-- The rows of `D₂`. -/
def IB (n : ℤ) : Finset ℤ := if 0 ≤ n then Icc (-n) n else Icc (n + 1) (-n - 1)

lemma DB_iff (n ν : ℤ) : DB n ν ↔ ν ∈ IB n := by
  unfold IB
  split_ifs with h <;> rw [mem_Icc] <;> omega

lemma DB_abs {n ν : ℤ} (h : DB n ν) : |ν| ≤ |n| := by
  rcases abs_cases n with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, abs_le] <;> omega

/-- The cone of `(α, β)` is `D₂`, except on the diagonal `ν = n` when `β > α`. -/
lemma cone_iff_B (k ℓ a : ℕ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (n ν : ℤ) :
    coneP k ℓ a n ν ↔ (DB n ν ∧ ¬(a + ℓ ≤ k ∧ 0 ≤ n ∧ ν = n)) ∨
      (a + ℓ ≤ k ∧ n ≤ -1 ∧ ν = n) := by
  have hP : (0 : ℤ) < 2 * k + 3 := by positivity
  have hP' : (0 : ℤ) < 2 * k + 1 := by positivity
  have hM : (0 : ℤ) < (2 * k + 3) * (2 * k + 1) := by positivity
  have hk : (ℓ : ℤ) ≤ k := by exact_mod_cast hℓ
  have hl : (0 : ℤ) ≤ ℓ := by positivity
  have hak : (a : ℤ) ≤ k := by exact_mod_cast ha
  have ha0 : (0 : ℤ) ≤ a := by positivity
  rw [coneP, abs_cone _ _ _ _ hP hP']
  set P : ℤ := 2 * k + 3
  set P' : ℤ := 2 * k + 1
  set α : ℤ := 2 * a + 1
  set β : ℤ := 2 * ((k : ℤ) - ℓ) + 1
  have e1 : P * (2 * P' * ν + β) < P' * (2 * P * n + α) ↔
      P * β - P' * α < 2 * (P * P') * (n - ν) := by constructor <;> intro h <;> linarith
  have e2 : -(P * (2 * P' * ν + β)) < P' * (2 * P * n + α) ↔
      -(P' * α + P * β) < 2 * (P * P') * (n + ν) := by constructor <;> intro h <;> linarith
  have e3 : P * (2 * P' * ν + β) < -(P' * (2 * P * n + α)) ↔
      2 * (P * P') * (n + ν) < -(P' * α + P * β) := by constructor <;> intro h <;> linarith
  have e4 : -(P * (2 * P' * ν + β)) < -(P' * (2 * P * n + α)) ↔
      2 * (P * P') * (n - ν) < P * β - P' * α := by constructor <;> intro h <;> linarith
  have hc := Ln (P * P') (-(P' * α + P * β)) (n + ν) hM (by nlinarith) (by nlinarith)
  rw [e1, e2, e3, e4, hc.1, hc.2]
  rcases le_or_gt (a + ℓ) k with hd | hd
  · have hd' : (a : ℤ) + ℓ ≤ k := by exact_mod_cast hd
    have hc' := Lp (P * P') (P * β - P' * α) (n - ν) hM (by nlinarith) (by nlinarith)
    rw [hc'.1, hc'.2]
    omega
  · have hd' : (k : ℤ) < a + ℓ := by exact_mod_cast hd
    have hc' := Ln (P * P') (P * β - P' * α) (n - ν) hM (by nlinarith) (by nlinarith)
    rw [hc'.1, hc'.2]
    omega

lemma eP_bound' (k ℓ a : ℕ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (n ν : ℤ) (h : |ν| ≤ |n|) :
    |n| ≤ eP k ℓ a n ν + (2 * k + 4) ^ 2 := by
  have := eP_bound k ℓ a hℓ ha (-n) ν (by rwa [abs_neg])
  rwa [neg_neg, abs_neg] at this

lemma eP_E2 (k ℓ a n : ℕ) (ha : a ≤ k) (ν : ℤ) :
    eP k ℓ a n ν = E2 k ℓ (k + 1 - a) n ν := by
  have hm : ((k + 1 - a : ℕ) : ℤ) = k + 1 - a := by omega
  have h1 := two_en k a n
  have h2 := two_eν k ℓ ν
  have h3 := two_E2 k ℓ (k + 1 - a) n ν
  rw [hm] at h3
  simp only [eP]
  ring_nf at h1 h2 h3 ⊢
  linarith

lemma eP_E2' (k ℓ a n : ℕ) (ha : a ≤ k) (ν : ℤ) :
    eP k ℓ a (-((n : ℤ) + 1)) ν =
      E2 k ℓ (k + 1 - a) n ν + (((k + 1 - a) * (2 * n + 1) : ℕ) : ℤ) := by
  have hm : ((k + 1 - a : ℕ) : ℤ) = k + 1 - a := by omega
  have h1 := two_en k a (-((n : ℤ) + 1))
  have h2 := two_eν k ℓ ν
  have h3 := two_E2 k ℓ (k + 1 - a) n ν
  rw [hm] at h3
  simp only [eP]
  push_cast
  rw [hm]
  ring_nf at h1 h2 h3 ⊢
  linarith

lemma neg_one_zpow_negSucc_add (n ν : ℤ) :
    (-1 : K⸨X⸩) ^ (-(n + 1) + ν) = -(-1) ^ (n + ν) := by
  rw [show -(n + 1) + ν = (n + ν) + (-(2 * n + 1)) by ring, zpow_add₀ (by norm_num),
    (Odd.neg_one_zpow (n := -(2 * n + 1)) ⟨-n - 1, by ring⟩), mul_neg_one]

/-- **Corollary 9** (v105), the series `B_α`: `B_α = 𝒩⁺ + Σ_{i=0}^{e} q^{−i(e−i)}`,
`e = (β − α)/2` (the sum is empty when `β < α`), for `α = 2a + 1 ≤ 2k + 1`, i.e.
`m = k + 1 − a` in Theorem 113 (ii).

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology; `𝒩⁺` is an
unconditional sum over `ℤ²` (`Nplus`). Rests on Theorem 113 (ii) as formalised here: `ψ_m` is any
Laurent polynomial with the defining property at the points `x = qⁿ` (its existence (D2) is not
formalised), and `β_n` is defined from the `α_n` of Lemma 3.1 by the Bailey relation, so the
identification with `H_n(k, ℓ; 0; q)` (Lemma 3.1) is not formalised. The comparison of the Hecke
domain with the cone (D4) is proved for all `k` (`cone_iff_B`). Not formalised: `|q| < 1`.

[formalises: v105 Corollary 9 (B_α)] -/
theorem corollary9_B (k ℓ a : ℕ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (J : ℕ) (c : ℕ → K⸨X⸩)
    (hψ : ∀ n : ℕ, T2val J c ((pp : K⸨X⸩) ^ n) =
      ((pp : K⸨X⸩) ^ n) ^ (1 - ((k + 1 - a : ℕ) : ℤ)) *
      (1 - pp ^ (k + 1 - a) * ((pp : K⸨X⸩) ^ n) ^ (2 * (k + 1 - a))) /
        (1 - pp * ((pp : K⸨X⸩) ^ n) ^ 2)) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n.choose 2 + n) * (pp; pp)_n *
        ψval J c ((pp : K⸨X⸩) ^ n) * β2 k ℓ n)
      (Nplus k ℓ a + ∑ i ∈ range (k + 1 - (a + ℓ)),
        (pp : K⸨X⸩) ^ (-((i : ℤ) * (((k - ℓ - a : ℕ) : ℤ) - i)))) := by
  obtain ⟨S, hB, hH⟩ := theorem113_ii (K := K) k ℓ hℓ (k + 1 - a) J c hψ
  set gA : ℤ × ℤ → K⸨X⸩ := fun x ↦ gP k ℓ a x.1 x.2 with hgA
  set hD : ℤ × ℤ → K⸨X⸩ := fun x ↦ if DB x.1 x.2 then gA x else 0 with hhD
  set hC : ℤ × ℤ → K⸨X⸩ := fun x ↦ if coneP k ℓ a x.1 x.2 then gA x else 0 with hhC
  have hcone_abs : ∀ x : ℤ × ℤ, coneP k ℓ a x.1 x.2 → |x.2| ≤ |x.1| := fun x h ↦ by
    rcases (cone_iff_B k ℓ a hℓ ha x.1 x.2).mp h with ⟨h', -⟩ | ⟨-, -, h'⟩
    · exact DB_abs h'
    · rw [h']
  have sD : Summable hD := summable_Z2 hD (fun x ↦ eP k ℓ a x.1 x.2) ((2 * k + 4) ^ 2)
    fun x hx ↦ by
      simp only [hhD] at hx ⊢
      split_ifs at hx ⊢ with h
      · exact ⟨DB_abs h, (v_gP _ _ _ _ _).le, eP_bound' k ℓ a hℓ ha _ _ (DB_abs h)⟩
      · exact absurd rfl hx
  have sC : Summable hC := summable_Z2 hC (fun x ↦ eP k ℓ a x.1 x.2) ((2 * k + 4) ^ 2)
    fun x hx ↦ by
      simp only [hhC] at hx ⊢
      split_ifs at hx ⊢ with h
      · exact ⟨hcone_abs x h, (v_gP _ _ _ _ _).le, eP_bound' k ℓ a hℓ ha _ _ (hcone_abs x h)⟩
      · exact absurd rfl hx
  -- the rows of `hD` are the Hecke form
  set r : ℤ → K⸨X⸩ := fun n ↦ ∑ ν ∈ IB n, gA (n, ν) with hr
  have hrow : ∀ n : ℤ, HasSum (fun ν ↦ hD (n, ν)) (r n) := fun n ↦ by
    have e : r n = ∑ ν ∈ IB n, hD (n, ν) := by
      refine sum_congr rfl fun ν hν ↦ ?_
      simp only [hhD]
      exact (ite_eq_left_of_eq_true _ _ (eq_true ((DB_iff n ν).mpr hν))).symm
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun ν hν ↦ by
      simp only [hhD]
      exact ite_eq_right_of_eq_false _ _ (eq_false (by rwa [DB_iff]))
  have hN := (sD.hasSum.prod_fiberwise hrow).nat_add_neg_add_one
  have hHT : HasSum (fun n : ℕ ↦ ∑ ν ∈ Icc (-(n : ℤ)) n, (-1 : K⸨X⸩) ^ ((n : ℤ) + ν) *
      (pp : K⸨X⸩) ^ (E2 k ℓ (k + 1 - a) n ν) * (1 - pp ^ ((k + 1 - a) * (2 * n + 1))))
      (∑' x, hD x) := by
    convert hN using 1
    funext n
    have i1 : IB (n : ℤ) = Icc (-(n : ℤ)) n :=
      ite_eq_left_of_eq_true _ _ (eq_true (by positivity))
    have i2 : IB (-((n : ℤ) + 1)) = Icc (-(n : ℤ)) n := by
      rw [IB, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      congr 1 <;> ring
    simp only [hr, hgA, i1, i2, ← sum_add_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [gP]
    rw [eP_E2 k ℓ a n ha, eP_E2' k ℓ a n ha, neg_one_zpow_negSucc_add, zpow_add₀ pp_ne_zero,
      zpow_natCast]
    ring
  have hST : S = ∑' x, hD x := hH.unique hHT
  have hNC : Nplus (K := K) k ℓ a = ∑' x, hC x := rfl
  rcases le_or_gt (a + ℓ) k with hd | hd
  · -- `β > α`: the diagonal `ν = n`
    set eN := k - ℓ - a with heN
    have heN' : ((eN : ℕ) : ℤ) = k - ℓ - a := by rw [heN]; omega
    set c1 : ℤ × ℤ → K⸨X⸩ := fun x ↦ if 0 ≤ x.1 ∧ x.2 = x.1 then gA x else 0 with hc1
    set c2 : ℤ × ℤ → K⸨X⸩ := fun x ↦ if x.1 ≤ -1 ∧ x.2 = x.1 then gA x else 0 with hc2
    have hpt : ∀ x, hD x = hC x + c1 x - c2 x := fun x ↦ by
      have hiff := cone_iff_B k ℓ a hℓ ha x.1 x.2
      simp only [hhD, hhC, hc1, hc2, hiff]
      split_ifs <;> simp only [DB] at * <;> first | ring1 | (exfalso; omega)
    set f1 : ℕ → K⸨X⸩ := fun n ↦ (pp : K⸨X⸩) ^ (((n : ℤ) + 0) ^ 2 - eN * ((n : ℤ) + 0))
      with hf1
    set f2 : ℕ → K⸨X⸩ := fun m ↦ (pp : K⸨X⸩) ^ (((m : ℤ) + 1) ^ 2 - (-(eN : ℤ)) * ((m : ℤ) + 1))
      with hf2
    have hs1 := (summable_diag (K := K) eN 0).hasSum
    have hs2 := (summable_diag (K := K) (-(eN : ℤ)) 1).hasSum
    have hι1 : Injective fun n : ℕ ↦ ((n : ℤ), (n : ℤ)) := fun m n h ↦ by
      simp only [Prod.mk.injEq] at h; omega
    have hι2 : Injective fun m : ℕ ↦ (-((m : ℤ) + 1), -((m : ℤ) + 1)) := fun m n h ↦ by
      simp only [Prod.mk.injEq] at h; omega
    have hC1 : HasSum c1 (∑' n, f1 n) := by
      refine (hι1.hasSum_iff fun x hx ↦ ?_).mp ?_
      · simp only [hc1]
        refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx ⟨x.1.toNat, ?_⟩)
        ext <;> simp only <;> omega
      · convert hs1 using 1
        funext n
        simp only [comp_apply, hc1, hgA, gP]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by simp⟩), eP_diag2,
          Even.neg_one_zpow ⟨(n : ℤ), rfl⟩, one_mul, heN']
        congr 1
        ring
    have hC2 : HasSum c2 (∑' m, f2 m) := by
      refine (hι2.hasSum_iff fun x hx ↦ ?_).mp ?_
      · simp only [hc2]
        refine ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hx ⟨(-x.1 - 1).toNat, ?_⟩)
        ext <;> simp only <;> omega
      · convert hs2 using 1
        funext m
        simp only [comp_apply, hc2, hgA, gP]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by simp⟩), eP_diag1,
          Even.neg_one_zpow ⟨-((m : ℤ) + 1), rfl⟩, one_mul, heN']
        congr 1
        ring
    have hT : ∑' x, hD x = Nplus k ℓ a + (∑' n, f1 n) - ∑' m, f2 m := by
      rw [hNC]
      exact ((sC.hasSum.add hC1).sub hC2 |>.congr_fun fun x ↦ hpt x) |>.tsum_eq
    -- the Laurent polynomial
    have hpoly : (∑' n, f1 n) - ∑' m, f2 m = ∑ i ∈ range (eN + 1),
        (pp : K⸨X⸩) ^ (-((i : ℤ) * ((eN : ℤ) - i))) := by
      have h := (hasSum_nat_add_iff' (eN + 1)).mpr hs1
      have h2 : (fun m ↦ f1 (m + (eN + 1))) = f2 := by
        funext m
        simp only [hf1, hf2]
        congr 1
        push_cast
        ring
      rw [h2] at h
      rw [h.tsum_eq, sub_sub_cancel]
      refine sum_congr rfl fun i _ ↦ ?_
      show (pp : K⸨X⸩) ^ _ = (pp : K⸨X⸩) ^ _
      congr 1
      ring
    rw [hST, hT, add_sub_assoc, hpoly] at hB
    rwa [show k + 1 - (a + ℓ) = eN + 1 by omega]
  · -- `β < α`: `D₂` is the cone
    have hpt : ∀ x, hD x = hC x := fun x ↦ by
      have hiff := cone_iff_B k ℓ a hℓ ha x.1 x.2
      simp only [hhD, hhC, hiff]
      split_ifs <;> first | rfl | (simp only [DB] at *; omega)
    rw [hST, show (∑' x, hD x) = ∑' x, hC x from tsum_congr hpt, ← hNC] at hB
    rw [show k + 1 - (a + ℓ) = 0 by omega, range_zero, sum_empty, add_zero]
    exact hB

/-- **Corollary 9** (v105), both series: `A_α = −𝒩⁺ − Σ_{i=1}^{d−1} q^{−i(d−i)}` and
`B_α = 𝒩⁺ + Σ_{i=0}^{e} q^{−i(e−i)}` for `α = 2a + 1 ≤ 2k + 1`, `1 ≤ ℓ ≤ k`.

Scope: in `K⸨X⸩` (`K` any field) at `q = X` (`pp`), sums in the `X`-adic topology; `𝒩⁺` is an
unconditional sum over `ℤ²`. Given Theorem 113 as formalised (`theorem113`): given Lemma 3.1 of the
paper (`β_n = H_n`), with `φ_α`, `ψ_m` any Laurent polynomials with the defining property (D2 not
formalised). (D4) is proved for all `k`. Not formalised: `|q| < 1`.

[formalises: v105 Corollary 9] -/
theorem corollary9 (k ℓ a : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ha : a ≤ k) (c : K⸨X⸩) (J : ℕ)
    (cj : ℕ → K⸨X⸩)
    (hφ : ∀ n : ℕ, 1 ≤ n → T1val c J cj ((pp : K⸨X⸩) ^ n) = ((pp : K⸨X⸩) ^ n) ^ (1 - (a : ℤ)) *
      (1 + ((pp : K⸨X⸩) ^ n) ^ (2 * a + 1)) / (1 + pp ^ n))
    (J' : ℕ) (c' : ℕ → K⸨X⸩)
    (hψ : ∀ n : ℕ, T2val J' c' ((pp : K⸨X⸩) ^ n) =
      ((pp : K⸨X⸩) ^ n) ^ (1 - ((k + 1 - a : ℕ) : ℤ)) *
      (1 - pp ^ (k + 1 - a) * ((pp : K⸨X⸩) ^ n) ^ (2 * (k + 1 - a))) /
        (1 - pp * ((pp : K⸨X⸩) ^ n) ^ 2)) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (pp; pp)_n *
        φval c J cj ((pp : K⸨X⸩) ^ (n + 1)) * β1 k ℓ (n + 1))
      (-Nplus k ℓ a - ∑ i ∈ Ico 1 (a + ℓ - k),
        (pp : K⸨X⸩) ^ (-((i : ℤ) * (((a + ℓ - k : ℕ) : ℤ) - i)))) ∧
    HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n.choose 2 + n) * (pp; pp)_n *
        ψval J' c' ((pp : K⸨X⸩) ^ n) * β2 k ℓ n)
      (Nplus k ℓ a + ∑ i ∈ range (k + 1 - (a + ℓ)),
        (pp : K⸨X⸩) ^ (-((i : ℤ) * (((k - ℓ - a : ℕ) : ℤ) - i)))) :=
  ⟨corollary9_A k ℓ a hℓ1 hℓ ha c J cj hφ, corollary9_B k ℓ a hℓ ha J' c' hψ⟩

end MockTheta.V105
