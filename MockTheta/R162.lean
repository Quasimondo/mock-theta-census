module

public import MockTheta.R161
import Mathlib.Tactic

/-!
# v162 Theorem 153: d1243 = 𝔉(2, 2) of the class of d1151

`T_d(j) = Σ_{n≥0} q^{n²+(d+j)n}/((−q)_n (−q)_{n+d})`, `S_d = T_d(0)`, `f = S₀`, `g = T₀(1)`,
`h = T₀(2)`, `P_d = Σ_{k<d} (−1)^k/(−q)_k`; the relations (A), (B), (U) and
`S_d = (−1)^d(f − 2P_d)` (`docs/d1151-identity.md`, steps 2 and 3).
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-- `(−q)_n`. -/
noncomputable abbrev rk_p (n : ℕ) : K⸨X⸩ := (-pp; pp)_n

lemma rk_p_succ (n : ℕ) : (rk_p (n + 1) : K⸨X⸩) = rk_p n * (1 + pp ^ (n + 1)) := by
  rw [rk_p, rk_p, qPochhammer_succ']; ring

lemma rk_one_add_ne (n : ℕ) : (1 + pp ^ (n + 1) : K⸨X⸩) ≠ 0 := by
  have h := rk_poch_ne (K := K) (n + 1)
  rw [← rk_p, rk_p_succ] at h
  exact right_ne_zero_of_mul h

lemma rk_summable_nat {f : ℕ → K⸨X⸩} (e : ℕ → ℤ) (c : ℤ)
    (hv : ∀ n, Valued.v (f n) ≤ exp (-e n)) (he : ∀ n : ℕ, (n : ℤ) - c ≤ e n) : Summable f :=
  LaurentSeries.summable_of_valuation_le c fun n ↦ (hv n).trans (exp_le_exp.2 (by
    linarith [he n]))

lemma rk_summable_prod {f : ℕ × ℕ → K⸨X⸩} (e : ℕ × ℕ → ℤ) (c : ℤ)
    (hv : ∀ p, Valued.v (f p) ≤ exp (-e p)) (he : ∀ p : ℕ × ℕ, (p.1 : ℤ) + p.2 - c ≤ e p) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {p : ℕ × ℕ | e p < D}.Finite := by
    refine ((Set.finite_Iio (D + c).toNat).prod (Set.finite_Iio (D + c).toNat)).subset
      fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq] at hp
    have := he p
    simp only [Set.mem_prod, Set.mem_Iio]
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_lt] at hp
  exact (hv p).trans (exp_le_exp.2 (neg_le_neg hp))

lemma rk_v_frac {x : K⸨X⸩} (hx : Valued.v x ≤ 1) (k : ℤ) (a b : ℕ) :
    Valued.v (x * (pp : K⸨X⸩) ^ k / (rk_p a * rk_p b)) ≤ exp (-k) := by
  rw [map_div₀, map_mul, map_mul, rk_p, rk_p, rk_v_poch, rk_v_poch, mul_one, div_one,
    rk_v_pp_zpow]
  calc _ ≤ 1 * exp (-k) := by gcongr
    _ = _ := one_mul _

/-- The terms of `T_d(j)`. -/
noncomputable def rk_τ (d j n : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (n ^ 2 + (d + j) * n) / (rk_p n * rk_p (n + d))

/-- `T_d(j)`. -/
noncomputable def rk_T (d j : ℕ) : K⸨X⸩ := ∑' n, rk_τ d j n

lemma rk_summable_τ (d j : ℕ) : Summable (rk_τ (K := K) d j) := by
  refine rk_summable_nat (fun n ↦ ((n ^ 2 + (d + j) * n : ℕ) : ℤ)) 0 (fun n ↦ ?_) fun n ↦ ?_
  · have := rk_v_frac (K := K) (x := 1) (by simp) ((n ^ 2 + (d + j) * n : ℕ) : ℤ) n (n + d)
    rwa [zpow_natCast, one_mul] at this
  · push_cast; nlinarith

/-- (A): `T_d(j + 1) + T_d(j) = 2/(−q)_d + q^{1+d+j}·T_{d+1}(j + 1)`. -/
lemma rk_A (d j : ℕ) : (rk_T d (j + 1) : K⸨X⸩) + rk_T d j =
    2 / rk_p d + pp ^ (1 + d + j) * rk_T (d + 1) (j + 1) := by
  have hs : Summable fun n ↦ (rk_τ d (j + 1) n + rk_τ d j n : K⸨X⸩) :=
    (rk_summable_τ d (j + 1)).add (rk_summable_τ d j)
  rw [rk_T, rk_T, rk_T, ← (rk_summable_τ d (j + 1)).tsum_add (rk_summable_τ d j),
    hs.tsum_eq_zero_add, ← tsum_mul_left]
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun n ↦ ?_)
  · simp only [rk_τ, rk_p, qPochhammer_zero]; ring
  · have h1 := rk_one_add_ne (K := K) n
    have h2 := rk_poch_ne (K := K) n
    have h3 := rk_poch_ne (K := K) (n + (d + 1))
    simp only [rk_τ]
    rw [show n + 1 + d = n + (d + 1) by ring, rk_p_succ n,
      show (n + 1) ^ 2 + (d + (j + 1)) * (n + 1) = ((n + 1) ^ 2 + (d + j) * (n + 1)) + (n + 1) by
        ring]
    have e1 : (pp : K⸨X⸩) ^ ((n + 1) ^ 2 + (d + j) * (n + 1) + (n + 1)) =
        pp ^ ((n + 1) ^ 2 + (d + j) * (n + 1)) * pp ^ (n + 1) := pow_add _ _ _
    have e2 : (pp : K⸨X⸩) ^ (1 + d + j) * pp ^ (n ^ 2 + (d + 1 + (j + 1)) * n) =
        pp ^ ((n + 1) ^ 2 + (d + j) * (n + 1)) := by rw [← pow_add]; congr 1; ring
    rw [e1, ← mul_div_assoc, e2]
    rw [← rk_p] at h2 h3
    generalize (pp : K⸨X⸩) ^ ((n + 1) ^ 2 + (d + j) * (n + 1)) = P at *
    generalize (pp : K⸨X⸩) ^ (n + 1) = x at *
    generalize rk_p (K := K) n = A at *
    generalize rk_p (K := K) (n + (d + 1)) = B at *
    field_simp
    ring

/-- (B): `q^{d+1}·T_{d+1}(j + 1) + T_{d+1}(j) = T_d(j + 1)`. -/
lemma rk_B (d j : ℕ) : (pp : K⸨X⸩) ^ (d + 1) * rk_T (d + 1) (j + 1) + rk_T (d + 1) j =
    rk_T d (j + 1) := by
  rw [rk_T, rk_T, rk_T, ← tsum_mul_left, ← ((rk_summable_τ _ _).mul_left _).tsum_add
    (rk_summable_τ _ _)]
  refine tsum_congr fun n ↦ ?_
  have h1 := rk_one_add_ne (K := K) (n + d)
  have h2 := rk_poch_ne (K := K) n
  have h3 := rk_poch_ne (K := K) (n + d)
  simp only [rk_τ]
  rw [show n + (d + 1) = n + d + 1 by ring, rk_p_succ]
  field_simp
  ring

/-- (U): `f + 2g + (1 − q)h = 4`. -/
lemma rk_U : (rk_T 0 0 : K⸨X⸩) + 2 * rk_T 0 1 + (1 - pp) * rk_T 0 2 = 4 := by
  have hs := ((rk_summable_τ (K := K) 0 0).add ((rk_summable_τ 0 1).mul_left 2)).add
    (rk_summable_τ 0 2)
  have key : (rk_T 0 0 : K⸨X⸩) + 2 * rk_T 0 1 + rk_T 0 2 = 4 + pp * rk_T 0 2 := by
    rw [rk_T, rk_T, rk_T, ← tsum_mul_left, ← (rk_summable_τ 0 0).tsum_add
      ((rk_summable_τ 0 1).mul_left 2), ← ((rk_summable_τ 0 0).add
      ((rk_summable_τ 0 1).mul_left 2)).tsum_add (rk_summable_τ 0 2), hs.tsum_eq_zero_add,
      ← tsum_mul_left]
    congr 1
    · simp only [rk_τ, rk_p, qPochhammer_zero]; norm_num
    · refine tsum_congr fun n ↦ ?_
      have h1 := rk_one_add_ne (K := K) n
      have h2 := rk_poch_ne (K := K) n
      simp only [rk_τ, add_zero, rk_p_succ]
      field_simp
      ring
  linear_combination key

/-- `S_d + S_{d+1} = 2/(−q)_d`. -/
lemma rk_S_add (d : ℕ) : (rk_T d 0 : K⸨X⸩) + rk_T (d + 1) 0 = 2 / rk_p d := by
  have hA := rk_A (K := K) d 0
  have hB := rk_B (K := K) d 0
  linear_combination hA + hB

/-- `P_d = Σ_{k<d} (−1)^k/(−q)_k`. -/
noncomputable def rk_Pd (d : ℕ) : K⸨X⸩ := ∑ k ∈ range d, (-1) ^ k / rk_p k

/-- `S_d = (−1)^d (f − 2P_d)`. -/
lemma rk_S_eq (d : ℕ) : (rk_T d 0 : K⸨X⸩) = (-1) ^ d * (rk_T 0 0 - 2 * rk_Pd d) := by
  induction d with
  | zero => simp [rk_Pd]
  | succ d ih =>
    have h := rk_S_add (K := K) d
    rw [rk_Pd, sum_range_succ, ← rk_Pd]
    rw [ih] at h
    rw [eq_sub_of_add_eq' h, pow_succ]
    field_simp
    ring_nf
    rw [show ((-1 : K⸨X⸩)) ^ (d * 2) = 1 by rw [mul_comm, pow_mul]; norm_num]
    ring

/-! ## (a): the diagonals of `X = 𝔉(2, 2)` -/

lemma rk_X_term (m n : ℕ) : rk_t 2 (-1) 2 (1 : K) 1 2 2 (m, n) =
    (pp : K⸨X⸩) ^ ((m : ℤ) ^ 2 - m * n + n ^ 2 + m + n) / (rk_p m * rk_p n) := by
  have : rk_E 2 (-1) 2 2 2 m n = (m : ℤ) ^ 2 - m * n + n ^ 2 + m + n := by
    rw [rk_E, show 2 * (m : ℤ) ^ 2 + 2 * -1 * m * n + 2 * n ^ 2 + 2 * m + 2 * n =
      2 * ((m : ℤ) ^ 2 - m * n + n ^ 2 + m + n) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
  simp only [rk_t, map_one, one_pow, one_mul, this]

lemma rk_X_diag (d n : ℕ) : rk_t 2 (-1) 2 (1 : K) 1 2 2 (n + d, n) =
    pp ^ (d ^ 2 + d) * rk_τ d 2 n := by
  rw [rk_X_term, show ((n + d : ℕ) : ℤ) ^ 2 - (n + d : ℕ) * n + n ^ 2 + (n + d : ℕ) + n =
    ((d ^ 2 + d + (n ^ 2 + (d + 2) * n) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_add,
    rk_τ, show n + d = n + d from rfl]
  ring

lemma rk_X_diag' (d n : ℕ) : rk_t 2 (-1) 2 (1 : K) 1 2 2 (n, n + (d + 1)) =
    pp ^ ((d + 1) ^ 2 + (d + 1)) * rk_τ (d + 1) 2 n := by
  rw [rk_X_term, show (n : ℤ) ^ 2 - n * (n + (d + 1) : ℕ) + (n + (d + 1) : ℕ) ^ 2 + n +
    (n + (d + 1) : ℕ) = (((d + 1) ^ 2 + (d + 1) + (n ^ 2 + (d + 1 + 2) * n) : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, pow_add, rk_τ, mul_div_assoc]

/-- `X = Σ_{d≥0} q^{d²+d} T_d(2) + Σ_{d≥0} q^{(d+1)²+(d+1)} T_{d+1}(2)`. -/
lemma rk_X_split : ∃ a₁ a₂ : K⸨X⸩,
    HasSum (fun d : ℕ ↦ (pp : K⸨X⸩) ^ (d ^ 2 + d) * rk_T d 2) a₁ ∧
    HasSum (fun d : ℕ ↦ (pp : K⸨X⸩) ^ ((d + 1) ^ 2 + (d + 1)) * rk_T (d + 1) 2) a₂ ∧
    rk_G 2 2 = a₁ + a₂ := by
  have hS := rk_summable (K := K) (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) 1 1
    (d := 2) (e := 2) (by norm_num) (by norm_num)
  let g₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 + p.1, p.2)
  let g₂ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.2 + (p.1 + 1))
  have i₁ : g₁.Injective := fun p p' h ↦ by
    simp only [g₁, Prod.mk.injEq] at h; ext <;> omega
  have i₂ : g₂.Injective := fun p p' h ↦ by
    simp only [g₂, Prod.mk.injEq] at h; ext <;> omega
  have hc : IsCompl (Set.range g₁) (Set.range g₂) := by
    constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', h⟩
      simp only [g₁, g₂, Prod.mk.injEq] at h; omega
    · rw [codisjoint_iff, Set.top_eq_univ, Set.eq_univ_iff_forall]
      intro p
      rcases le_or_gt p.2 p.1 with h | h
      · exact Or.inl ⟨(p.1 - p.2, p.2), by simp only [g₁]; ext <;> simp; omega⟩
      · exact Or.inr ⟨(p.2 - p.1 - 1, p.1), by simp only [g₂]; ext <;> simp; omega⟩
  have h₁ : HasSum (rk_t 2 (-1) 2 (1 : K) 1 2 2 ∘ g₁)
      (∑' p, rk_t 2 (-1) 2 (1 : K) 1 2 2 (g₁ p)) := (hS.comp_injective i₁).hasSum
  have h₂ : HasSum (rk_t 2 (-1) 2 (1 : K) 1 2 2 ∘ g₂)
      (∑' p, rk_t 2 (-1) 2 (1 : K) 1 2 2 (g₂ p)) := (hS.comp_injective i₂).hasSum
  have f₁ := h₁.prod_fiberwise fun d ↦
    ((((rk_summable_τ d 2).mul_left (pp ^ (d ^ 2 + d))).hasSum).congr_fun fun n ↦ by
      dsimp only [Function.comp_apply, g₁]; rw [rk_X_diag])
  have f₂ := h₂.prod_fiberwise fun d ↦
    ((((rk_summable_τ (d + 1) 2).mul_left (pp ^ ((d + 1) ^ 2 + (d + 1)))).hasSum).congr_fun
      fun n ↦ by dsimp only [Function.comp_apply, g₂]; rw [rk_X_diag'])
  have hX : HasSum (rk_t 2 (-1) 2 (1 : K) 1 2 2) (rk_G 2 2) := hS.hasSum
  have := HasSum.add_isCompl hc (i₁.hasSum_range_iff.mpr h₁) (i₂.hasSum_range_iff.mpr h₂)
  refine ⟨_, _, ?_, ?_, hX.unique this⟩
  · convert f₁ using 2 with d; simp only [rk_T, tsum_mul_left]
  · convert f₂ using 2 with d; simp only [rk_T, tsum_mul_left]

lemma rk_v_T (d j : ℕ) : Valued.v (rk_T d j : K⸨X⸩) ≤ 1 := by
  have := LaurentSeries.valuation_le_of_hasSum (rk_summable_τ (K := K) d j).hasSum 0 fun n ↦ by
    have h := rk_v_frac (K := K) (x := 1) (by simp) ((n ^ 2 + (d + j) * n : ℕ) : ℤ) n (n + d)
    rw [zpow_natCast, one_mul] at h
    exact h.trans (exp_le_exp.2 (by omega))
  rw [rk_T]; simpa using this

lemma rk_v_pow_mul {x : K⸨X⸩} (hx : Valued.v x ≤ 1) (k : ℕ) :
    Valued.v ((pp : K⸨X⸩) ^ k * x) ≤ exp (-(k : ℤ)) := by
  rw [map_mul, ← zpow_natCast, rk_v_pp_zpow]
  calc _ ≤ exp (-(k : ℤ)) * 1 := by gcongr
    _ = _ := mul_one _

lemma rk_v_inv_p (k : ℕ) : Valued.v ((rk_p k)⁻¹ : K⸨X⸩) = 1 := by
  rw [map_inv₀, rk_p, rk_v_poch, inv_one]

/-- **Theorem 153 (a)** (v162): `X = T₀(2) + 2·Σ_{d≥1} q^{d²+d}·T_d(2)`. -/
lemma rk_T153a : (rk_G 2 2 : K⸨X⸩) =
    rk_T 0 2 + 2 * ∑' d : ℕ, (pp : K⸨X⸩) ^ ((d + 1) ^ 2 + (d + 1)) * rk_T (d + 1) 2 := by
  obtain ⟨a₁, a₂, h₁, h₂, hX⟩ := rk_X_split (K := K)
  rw [hX, h₁.tsum_eq.symm, h₁.summable.tsum_eq_zero_add, h₂.tsum_eq]
  simp; ring

/-- The exponent `e(d, k) = (d + 1) + … + (d + k)` of (b). -/
def rk_e (d k : ℕ) : ℕ := ∑ l ∈ range k, (d + 1 + l)

lemma rk_e_two (d k : ℕ) : 2 * rk_e d k = k * (2 * d + 1 + k) := by
  induction k with
  | zero => simp [rk_e]
  | succ k ih => rw [rk_e, sum_range_succ, ← rk_e, mul_add, ih]; ring

lemma rk_e_ge (d k : ℕ) : k ≤ rk_e d k := by
  have := rk_e_two d k; nlinarith

lemma rk_b_finite (d K' : ℕ) : (rk_T d 1 : K⸨X⸩) =
    ∑ k ∈ range K', pp ^ rk_e d k * rk_T (d + 1 + k) 0 +
      pp ^ rk_e d K' * rk_T (d + K') 1 := by
  induction K' with
  | zero => simp [rk_e]
  | succ K' ih =>
    have hB := rk_B (K := K) (d + K') 0
    have he : rk_e d (K' + 1) = rk_e d K' + (d + K' + 1) := by
      simp only [rk_e, sum_range_succ]; ring
    norm_num at hB
    rw [ih, sum_range_succ, he, pow_add, show d + (K' + 1) = d + K' + 1 by ring,
      show d + 1 + K' = d + K' + 1 by ring, ← hB]
    ring

/-- **Theorem 153 (b)** (v162): `T_d(1) = Σ_{i>d} q^{(i−d−1)(i+d)/2}·S_i`, with `i = d + 1 + k`
and `(i − d − 1)(i + d)/2 = e(d, k)`. -/
lemma rk_T153b (d : ℕ) :
    HasSum (fun k ↦ (pp : K⸨X⸩) ^ rk_e d k * rk_T (d + 1 + k) 0) (rk_T d 1) := by
  have hs : Summable fun k ↦ (pp : K⸨X⸩) ^ rk_e d k * rk_T (d + 1 + k) 0 :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ (rk_v_pow_mul (rk_v_T _ _) _).trans
      (exp_le_exp.2 (by have := rk_e_ge d k; omega))
  have h1 := hs.hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun K' ↦ (pp : K⸨X⸩) ^ rk_e d K' * rk_T (d + K') 1) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop D.toNat] with K' hK'
    refine (rk_v_pow_mul (rk_v_T _ _) _).trans (exp_le_exp.2 ?_)
    have := rk_e_ge d K'; omega
  have h2 : Tendsto (fun K' ↦ ∑ k ∈ range K', (pp : K⸨X⸩) ^ rk_e d k * rk_T (d + 1 + k) 0)
      atTop (𝓝 (rk_T d 1)) := by
    have := (tendsto_const_nhds (x := (rk_T d 1 : K⸨X⸩))).sub hrem
    rw [sub_zero] at this
    refine this.congr fun K' ↦ ?_
    rw [rk_b_finite d K']; ring
  rw [tendsto_nhds_unique h2 h1]
  exact hs.hasSum

lemma rk_v_Pd (d : ℕ) : Valued.v (rk_Pd d : K⸨X⸩) ≤ 1 := by
  rw [rk_Pd]
  refine (Valuation.map_sum_le _ fun k _ ↦ ?_)
  rw [div_eq_mul_inv, map_mul, rk_v_inv_p, mul_one, map_pow, Valuation.map_neg, map_one, one_pow]

lemma rk_v_neg_one_pow (k : ℕ) : Valued.v ((-1) ^ k : K⸨X⸩) = 1 := by
  rw [map_pow, Valuation.map_neg, map_one, one_pow]

lemma rk_e_zero (k : ℕ) : rk_e 0 k = k * (k + 1) / 2 := by
  have := rk_e_two 0 k
  generalize rk_e 0 k = E at *
  have : k * (2 * 0 + 1 + k) = k * (k + 1) := by ring
  omega

/-- The partial theta function `ϑ_p = Σ_{j≥0} (−1)^j q^{j(j+1)/2}`. -/
noncomputable def rk_thp : K⸨X⸩ := ∑' j : ℕ, (-1) ^ j * pp ^ (j * (j + 1) / 2)

/-- **Theorem 153 (b)**, the case `d = 0`:
`g = −ϑ_p·f − 2·Σ_{i≥1} (−1)^i q^{i(i−1)/2}·P_i` (here `i = k + 1`). -/
lemma rk_T153b_g : (rk_T 0 1 : K⸨X⸩) = -rk_thp * rk_T 0 0 -
    2 * ∑' k : ℕ, (-1) ^ (k + 1) * pp ^ ((k + 1) * k / 2) * rk_Pd (k + 1) := by
  have h := rk_T153b (K := K) 0
  have hs1 : Summable fun j : ℕ ↦ ((-1) ^ j * pp ^ (j * (j + 1) / 2) : K⸨X⸩) :=
    LaurentSeries.summable_of_valuation_le 0 fun j ↦ by
      rw [map_mul, rk_v_neg_one_pow, one_mul, ← zpow_natCast, rk_v_pp_zpow]
      refine exp_le_exp.2 ?_
      have := rk_e_ge 0 j; rw [rk_e_zero] at this; omega
  have hs2 : Summable fun k : ℕ ↦
      ((-1) ^ (k + 1) * pp ^ ((k + 1) * k / 2) * rk_Pd (k + 1) : K⸨X⸩) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [map_mul, map_mul, rk_v_neg_one_pow, one_mul, ← zpow_natCast, rk_v_pp_zpow]
      calc _ ≤ exp (-(((k + 1) * k / 2 : ℕ) : ℤ)) * 1 := by gcongr; exact rk_v_Pd _
        _ ≤ _ := by
          rw [mul_one]; refine exp_le_exp.2 ?_
          have := rk_e_ge 0 k; rw [rk_e_zero, mul_comm] at this; omega
  refine h.unique (((hs1.hasSum.mul_right (rk_T 0 0)).neg.sub
    (hs2.hasSum.mul_left 2)).congr_fun fun k ↦ ?_) |>.trans ?_
  · rw [rk_S_eq, rk_e_zero, show 0 + 1 + k = k + 1 by ring, mul_comm (k + 1) k]
    rw [pow_succ]; ring
  · rw [rk_thp]; ring

/-- `q^{d}(1 − q)·T_d(2) = 2/(−q)_{d−1} − T_{d−1}(1) − T_d(1)` (`d = k + 1`). -/
lemma rk_rel (k : ℕ) : (pp : K⸨X⸩) ^ (k + 1) * (1 - pp) * rk_T (k + 1) 2 =
    2 / rk_p k - rk_T k 1 - rk_T (k + 1) 1 := by
  have hA := rk_A (K := K) k 1
  have hB := rk_B (K := K) k 1
  linear_combination hA + hB

/-- **Theorem 153 (c)** (v162): `(1 − q)·X = 4 − f − 2g + 4·Σ_{d≥1} q^{d²}/(−q)_{d−1} −
2·Σ_{d≥1} q^{d²}·(T_{d−1}(1) + T_d(1))` (here `d = k + 1`). -/
lemma rk_T153c : (1 - pp) * (rk_G 2 2 : K⸨X⸩) = 4 - rk_T 0 0 - 2 * rk_T 0 1 +
    4 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / rk_p k -
    2 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_T k 1 + rk_T (k + 1) 1) := by
  have hs1 : Summable fun k : ℕ ↦ (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / rk_p k :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [div_eq_mul_inv]
      refine (rk_v_pow_mul (rk_v_inv_p k).le _).trans (exp_le_exp.2 ?_)
      push_cast; nlinarith
  have hs2 : Summable fun k : ℕ ↦ (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_T k 1 + rk_T (k + 1) 1) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      refine (rk_v_pow_mul ((Valuation.map_add _ _ _).trans
        (max_le (rk_v_T _ _) (rk_v_T _ _))) _).trans (exp_le_exp.2 ?_)
      push_cast; nlinarith
  have key : (1 - pp) * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2 + (k + 1)) * rk_T (k + 1) 2 =
      2 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / rk_p k -
        ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_T k 1 + rk_T (k + 1) 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left 2).tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    have := rk_rel (K := K) k
    rw [pow_add]
    linear_combination pp ^ ((k + 1) ^ 2) * this
  rw [rk_T153a, mul_add, mul_left_comm, key]
  linear_combination (rk_U (K := K))

/-! ## (d): the cone sum `Θ` -/

/-- The terms of `a_d = Σ_{i>d} (−1)^i q^{(i−d−1)(i+d)/2}` (`i = d + 1 + k`). -/
noncomputable def rk_αt (d k : ℕ) : K⸨X⸩ := (-1) ^ (d + 1 + k) * pp ^ rk_e d k

/-- `a_d`. -/
noncomputable def rk_a (d : ℕ) : K⸨X⸩ := ∑' k, rk_αt d k

/-- `b_d = Σ_{i>d} (−1)^i q^{(i−d−1)(i+d)/2}·P_i`. -/
noncomputable def rk_b (d : ℕ) : K⸨X⸩ := ∑' k, rk_αt d k * rk_Pd (d + 1 + k)

lemma rk_v_αt (d k : ℕ) : Valued.v (rk_αt (K := K) d k) ≤ exp (-(rk_e d k : ℤ)) := by
  rw [rk_αt, map_mul, rk_v_neg_one_pow, one_mul, ← zpow_natCast, rk_v_pp_zpow]

lemma rk_v_βt (d k : ℕ) :
    Valued.v (rk_αt (K := K) d k * rk_Pd (d + 1 + k)) ≤ exp (-(rk_e d k : ℤ)) := by
  rw [map_mul]
  calc _ ≤ exp (-(rk_e d k : ℤ)) * 1 := by gcongr; exacts [rk_v_αt d k, rk_v_Pd _]
    _ = _ := mul_one _

lemma rk_summable_αt (d : ℕ) : Summable (rk_αt (K := K) d) :=
  LaurentSeries.summable_of_valuation_le 0 fun k ↦ (rk_v_αt d k).trans
    (exp_le_exp.2 (by have := rk_e_ge d k; omega))

lemma rk_summable_βt (d : ℕ) : Summable fun k ↦ rk_αt (K := K) d k * rk_Pd (d + 1 + k) :=
  LaurentSeries.summable_of_valuation_le 0 fun k ↦ (rk_v_βt d k).trans
    (exp_le_exp.2 (by have := rk_e_ge d k; omega))

lemma rk_v_a (d : ℕ) : Valued.v (rk_a (K := K) d) ≤ 1 := by
  have := LaurentSeries.valuation_le_of_hasSum (rk_summable_αt (K := K) d).hasSum 0 fun k ↦
    (rk_v_αt d k).trans (exp_le_exp.2 (by omega))
  simpa [rk_a] using this

lemma rk_v_b (d : ℕ) : Valued.v (rk_b (K := K) d) ≤ 1 := by
  have := LaurentSeries.valuation_le_of_hasSum (rk_summable_βt (K := K) d).hasSum 0 fun k ↦
    (rk_v_βt d k).trans (exp_le_exp.2 (by omega))
  simpa [rk_b] using this

/-- `T_d(1) = a_d·f − 2b_d`. -/
lemma rk_T1_eq (d : ℕ) : (rk_T d 1 : K⸨X⸩) = rk_a d * rk_T 0 0 - 2 * rk_b d := by
  have h := ((rk_summable_αt (K := K) d).hasSum.mul_right (rk_T 0 0)).sub
    ((rk_summable_βt d).hasSum.mul_left 2)
  have h' : HasSum (fun k ↦ (pp : K⸨X⸩) ^ rk_e d k * rk_T (d + 1 + k) 0)
      (rk_a d * rk_T 0 0 - 2 * rk_b d) := by
    convert h using 1
    · funext k
      rw [rk_S_eq, rk_αt]; ring
    · rfl
  exact (rk_T153b d).unique h'

/-- The terms of the cone sum, indexed by `(d, j)`:
`([j > d] + [j ≥ d − 1])·(−1)^j q^{t_j + t_d}`. -/
noncomputable def rk_cone (p : ℕ × ℕ) : K⸨X⸩ :=
  ((if p.1 < p.2 then 1 else 0) + (if p.1 ≤ p.2 + 1 then 1 else 0)) *
    ((-1) ^ p.2 * pp ^ (p.2 * (p.2 + 1) / 2 + p.1 * (p.1 + 1) / 2))

/-- `Θ = −1 + 2·Σ_{j,d≥0} ([j > d] + [j ≥ d − 1])·(−1)^j q^{t_j+t_d}`. -/
noncomputable def rk_Θ : K⸨X⸩ := -1 + 2 * ∑' p, rk_cone p

/-- `R = 1 + b₀ + Σ_{d≥1} q^{d²}·(1/(−q)_{d−1} + b_{d−1} + b_d)`. -/
noncomputable def rk_R : K⸨X⸩ :=
  1 + rk_b 0 + ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (1 / rk_p k + rk_b k + rk_b (k + 1))

lemma rk_e0_eq (j : ℕ) : j * (j + 1) / 2 = rk_e 0 j := (rk_e_zero j).symm

lemma rk_two_inj {x y : ℕ} (h : 2 * x = 2 * y) : x = y := by omega

/-- `(−1)^j q^{t_j + t_d}`. -/
noncomputable def rk_Fc (d j : ℕ) : K⸨X⸩ := (-1) ^ j * pp ^ (j * (j + 1) / 2 + d * (d + 1) / 2)

lemma rk_cone_eq (p : ℕ × ℕ) : rk_cone (K := K) p =
    (if p.1 < p.2 then rk_Fc p.1 p.2 else 0) + (if p.1 ≤ p.2 + 1 then rk_Fc p.1 p.2 else 0) := by
  rw [rk_cone, rk_Fc]; split_ifs <;> ring

lemma rk_summable_ite (P : ℕ × ℕ → Prop) [DecidablePred P] :
    Summable fun p : ℕ × ℕ ↦ if P p then rk_Fc (K := K) p.1 p.2 else 0 := by
  refine rk_summable_prod (fun p ↦ ((p.2 * (p.2 + 1) / 2 + p.1 * (p.1 + 1) / 2 : ℕ) : ℤ)) 0
    (fun p ↦ ?_) fun p ↦ ?_
  · split_ifs
    · rw [rk_Fc, map_mul, rk_v_neg_one_pow, one_mul, ← zpow_natCast, rk_v_pp_zpow]
    · simp
  · have h1 := rk_e_ge 0 p.1; have h2 := rk_e_ge 0 p.2
    rw [rk_e0_eq, rk_e0_eq]; push_cast; omega

lemma rk_Fc_shift (d k : ℕ) :
    rk_Fc (K := K) d (k + (d + 1)) = -((pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_αt (d + 1) k) := by
  have he : (k + (d + 1)) * (k + (d + 1) + 1) / 2 + d * (d + 1) / 2 =
      (d + 1) ^ 2 + rk_e (d + 1) k := by
    rw [rk_e0_eq, rk_e0_eq]
    refine rk_two_inj ?_
    rw [mul_add, mul_add, rk_e_two, rk_e_two, rk_e_two]; ring
  rw [rk_Fc, rk_αt, he, pow_add]; ring

lemma rk_Fc_shift' (d m : ℕ) :
    rk_Fc (K := K) (d + 1) (m + d) = -((pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_αt d m) := by
  have he : (m + d) * (m + d + 1) / 2 + (d + 1) * (d + 1 + 1) / 2 =
      (d + 1) ^ 2 + rk_e d m := by
    rw [rk_e0_eq, rk_e0_eq]
    refine rk_two_inj ?_
    rw [mul_add, mul_add, rk_e_two, rk_e_two, rk_e_two]; ring
  rw [rk_Fc, rk_αt, he, pow_add]; ring

lemma rk_fib1 (d : ℕ) : HasSum (fun j ↦ if d < j then rk_Fc (K := K) d j else 0)
    (-((pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_a (d + 1))) := by
  rw [← hasSum_nat_add_iff' (d + 1)]
  rw [sum_eq_zero fun i hi ↦ by simp only [mem_range] at hi; simp; omega, sub_zero]
  have h := (rk_summable_αt (K := K) (d + 1)).hasSum.mul_left (-(pp ^ ((d + 1) ^ 2)))
  convert h using 1
  · funext k
    split_ifs with hk
    · rw [rk_Fc_shift]; ring
    · omega
  · rw [rk_a]; ring

lemma rk_fib2_zero : HasSum (fun j ↦ if 0 ≤ j + 1 then rk_Fc (K := K) 0 j else 0)
    (-rk_a 0) := by
  have h := (rk_summable_αt (K := K) 0).hasSum.neg
  convert h using 1
  · funext k
    split_ifs with hk
    · rw [rk_Fc, rk_αt, rk_e0_eq]; ring_nf
    · omega
  · rw [rk_a]

lemma rk_fib2_succ (d : ℕ) : HasSum (fun j ↦ if d + 1 ≤ j + 1 then rk_Fc (K := K) (d + 1) j else 0)
    (-((pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_a d)) := by
  rw [← hasSum_nat_add_iff' d]
  rw [sum_eq_zero fun i hi ↦ by simp only [mem_range] at hi; simp; omega, sub_zero]
  have h := (rk_summable_αt (K := K) d).hasSum.mul_left (-(pp ^ ((d + 1) ^ 2)))
  convert h using 1
  · funext k
    split_ifs with hk
    · rw [rk_Fc_shift']; ring
    · omega
  · rw [rk_a]; ring

lemma rk_summable_sq_mul {x : ℕ → K⸨X⸩} (hx : ∀ k, Valued.v (x k) ≤ 1) :
    Summable fun k : ℕ ↦ (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * x k :=
  LaurentSeries.summable_of_valuation_le 0 fun k ↦ (rk_v_pow_mul (hx k) _).trans
    (exp_le_exp.2 (by push_cast; nlinarith))

lemma rk_v_add_le {x y : K⸨X⸩} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    Valued.v (x + y) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hx hy)

/-- `Θ = −1 − 2a₀ − 2·Σ_{d≥1} q^{d²}(a_{d−1} + a_d)`. -/
lemma rk_Θ_eq : (rk_Θ : K⸨X⸩) = -1 - 2 * rk_a 0 -
    2 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_a k + rk_a (k + 1)) := by
  have s1 := rk_summable_ite (K := K) fun p ↦ p.1 < p.2
  have s2 := rk_summable_ite (K := K) fun p ↦ p.1 ≤ p.2 + 1
  have h1 := s1.hasSum.prod_fiberwise rk_fib1
  let v2 : ℕ → K⸨X⸩ := fun d ↦ if d = 0 then -rk_a 0 else -(pp ^ (d ^ 2) * rk_a (d - 1))
  have h2 := s2.hasSum.prod_fiberwise (g := v2) fun d ↦ by
    rcases d with _ | d
    · simpa [v2] using rk_fib2_zero (K := K)
    · simpa [v2] using rk_fib2_succ (K := K) d
  have sa0 := rk_summable_sq_mul (K := K) (x := rk_a) fun k ↦ rk_v_a k
  have sa1 := rk_summable_sq_mul (K := K) (x := fun k ↦ rk_a (k + 1)) fun k ↦ rk_v_a _
  have e1 : ∑' p, rk_cone (K := K) p = (∑' p : ℕ × ℕ, if p.1 < p.2 then rk_Fc (K := K) p.1 p.2
      else 0) + ∑' p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then rk_Fc (K := K) p.1 p.2 else 0 := by
    rw [← s1.tsum_add s2]; exact tsum_congr rk_cone_eq
  have e2 := h2.summable.tsum_eq_zero_add
  have e3 : ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_a k + rk_a (k + 1)) =
      ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * rk_a k +
        ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * rk_a (k + 1) := by
    rw [← sa0.tsum_add sa1]; simp only [mul_add]
  rw [rk_Θ, e1, ← h1.tsum_eq, ← h2.tsum_eq, e2, tsum_neg, e3]
  simp only [v2, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [tsum_neg]
  ring

/-- **Theorem 153 (d)** (v162): `(1 − q)·X = Θ·f + 4R`. -/
lemma rk_T153d : (1 - pp) * (rk_G 2 2 : K⸨X⸩) = rk_Θ * rk_T 0 0 + 4 * rk_R := by
  have sA := rk_summable_sq_mul (K := K) (x := fun k ↦ rk_a k + rk_a (k + 1)) fun k ↦
    rk_v_add_le (rk_v_a _) (rk_v_a _)
  have sB := rk_summable_sq_mul (K := K) (x := fun k ↦ rk_b k + rk_b (k + 1)) fun k ↦
    rk_v_add_le (rk_v_b _) (rk_v_b _)
  have s1 := rk_summable_sq_mul (K := K) (x := fun k ↦ 1 / rk_p k) fun k ↦ by
    rw [one_div, rk_v_inv_p]
  have eT : ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_T k 1 + rk_T (k + 1) 1) =
      (∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_a k + rk_a (k + 1))) * rk_T 0 0 -
        2 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_b k + rk_b (k + 1)) := by
    rw [← tsum_mul_right, ← tsum_mul_left, ← (sA.mul_right _).tsum_sub (sB.mul_left 2)]
    refine tsum_congr fun k ↦ ?_
    rw [rk_T1_eq, rk_T1_eq]; ring
  have eR : (rk_R : K⸨X⸩) = 1 + rk_b 0 + ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / rk_p k +
      ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_b k + rk_b (k + 1)) := by
    have : ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / rk_p k =
        ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (1 / rk_p k) :=
      tsum_congr fun k ↦ by ring
    rw [rk_R, this, add_assoc _ (∑' k : ℕ, _), ← s1.tsum_add sB]
    congr 1
    exact tsum_congr fun k ↦ by ring
  rw [rk_T153c, eT, eR, rk_Θ_eq, rk_T1_eq 0]
  ring

/-- **Theorem 153** (v162): for `X = d1243 = 𝔉(2, 2)` of the class of d1151, with
`T_d(j) = Σ_{n≥0} q^{n²+(d+j)n}/((−q)_n (−q)_{n+d})`, `f = T₀(0)`, `g = T₀(1)`:
(a) `X = T₀(2) + 2·Σ_{d≥1} q^{d²+d}·T_d(2)`;
(b) `T_d(1) = Σ_{i>d} q^{(i−d−1)(i+d)/2}·S_i` for every `d ≥ 0`, and
`g = −ϑ_p·f − 2·Σ_{i≥1} (−1)^i q^{i(i−1)/2}·P_i`;
(c) `(1 − q)·X = 4 − f − 2g + 4·Σ_{d≥1} q^{d²}/(−q)_{d−1} − 2·Σ_{d≥1} q^{d²}(T_{d−1}(1) + T_d(1))`;
(d) `(1 − q)·X = Θ·f + 4R`.

Scope: in `K((q))`, `K` any field. `X = rk_G 2 2`, `T_d(j) = rk_T d j`, `S_d = rk_T d 0`,
`P_d = rk_Pd d`, `ϑ_p = rk_thp`, `Θ = rk_Θ`, `R = rk_R` (with `a_d = rk_a d`, `b_d = rk_b d`);
sums over `d ≥ 1` or `i > d` are indexed from `0` (`d = k + 1`, `i = d + 1 + k`), and the
exponent `(i − d − 1)(i + d)/2` is `rk_e d k` with `2·rk_e d k = k(2d + 1 + k)` (`rk_e_two`);
`t_j = j(j + 1)/2` in `ℕ`. The cone sum is a `tsum` over pairs `(d, j)`. The input
`S_d = (−1)^d(f − 2P_d)` is proved here (`rk_S_eq`), not assumed. The series expansion of `Θ`
(`1 − 2q − 2q² + …`) and the remarks of §2 are not formalised.

[formalises: v162 Theorem 153] -/
theorem theorem153 :
    (rk_G 2 2 : K⸨X⸩) =
      rk_T 0 2 + 2 * ∑' d : ℕ, (pp : K⸨X⸩) ^ ((d + 1) ^ 2 + (d + 1)) * rk_T (d + 1) 2 ∧
    (∀ d : ℕ, HasSum (fun k ↦ (pp : K⸨X⸩) ^ rk_e d k * rk_T (d + 1 + k) 0) (rk_T d 1)) ∧
    (rk_T 0 1 : K⸨X⸩) = -rk_thp * rk_T 0 0 -
      2 * ∑' k : ℕ, (-1) ^ (k + 1) * pp ^ ((k + 1) * k / 2) * rk_Pd (k + 1) ∧
    (1 - pp) * (rk_G 2 2 : K⸨X⸩) = 4 - rk_T 0 0 - 2 * rk_T 0 1 +
      4 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / rk_p k -
      2 * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) * (rk_T k 1 + rk_T (k + 1) 1) ∧
    (1 - pp) * (rk_G 2 2 : K⸨X⸩) = rk_Θ * rk_T 0 0 + 4 * rk_R :=
  ⟨rk_T153a, rk_T153b, rk_T153b_g, rk_T153c, rk_T153d⟩

end MockTheta.RK
