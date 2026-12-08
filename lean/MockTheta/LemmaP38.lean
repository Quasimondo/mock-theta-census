module

public import MockTheta.LemmaP37
import Mathlib.Tactic

/-!
# Lemma P38 (v73): recurrences, limits and Casoratians of `ν`, `Υ`, `Ψ`

Notation of v73, in a base `Q` that is any Laurent series over a field `K` with
`v(Q) = exp(−d)`, `d > 0` (for example `Q = pp⁴` of v72, `d = 4`):

* `N_i[g] = Σ_{j≥0} (−1)ʲQ^{j²+ij}·g_j/(Q;Q)_j` (`NN`), `ν_i = N_i[1]`;
* `α_n = Σ_{m=0}^{n} (−1)^mQ^{−m(m+1)/2}`, `β_n = Σ_{m=0}^{n} Q^{−m(m+1)/2}`, `α₋₁ = β₋₁ = 0`;
  in Lean `wS ε n = Σ_{m<n} ε^mQ^{−m(m+1)/2}`, so `α_{n−1} = wS (−1) n`, `β_{n−1} = wS 1 n`;
* `Ψ_i = N_i[α_{j+i−1}]` (`PsiV`), `Υ_i = N_i[β_{j+i−1}]` (`UpsV`);
* `L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}`.

The analytic statements for complex `|Q| < 1` are not formalised.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V73

open Theorem31 PropN

variable {K : Type*} [Field K]

/-! ## The base -/

/-- `Q` is a base: `v(Q) = exp(−d)` with `d > 0`. -/
def IsBase (Q : K⸨X⸩) (d : ℤ) : Prop := 0 < d ∧ Valued.v Q = exp (-d)

variable {Q : K⸨X⸩} {d : ℤ}

namespace IsBase

variable (hB : IsBase Q d)
include hB

lemma ne_zero : Q ≠ 0 := fun h ↦ by
  have := hB.2; rw [h, map_zero] at this; exact exp_ne_zero this.symm

lemma v_pow (n : ℕ) : Valued.v (Q ^ n) = exp (-(d * n)) := by
  rw [map_pow, hB.2, ← exp_nsmul]; congr 1; simp; ring

lemma v_zpow (z : ℤ) : Valued.v (Q ^ z) = exp (-(d * z)) := by
  rw [map_zpow₀, hB.2, ← exp_zsmul]; congr 1; simp; ring

lemma v_le : Valued.v Q ≤ exp (-1) := by
  rw [hB.2, exp_le_exp]; linarith [hB.1]

lemma v_lt_one : Valued.v Q < 1 := V73.v_lt_one hB.v_le

lemma isTopNil : IsTopologicallyNilpotent Q := isTopNil_of_v hB.v_le

lemma v_poch (j : ℕ) : Valued.v ((Q; Q)_j) = 1 := v_qPoch hB.v_lt_one hB.v_lt_one.le j

lemma poch_ne_zero (j : ℕ) : (Q; Q)_j ≠ 0 := qPoch_ne_zero' hB.v_lt_one hB.v_lt_one.le j

lemma exp_le {a b : ℤ} (h : a ≤ b) : exp (-(d * b)) ≤ exp (-(d * a)) := by
  rw [exp_le_exp]; nlinarith [hB.1]

/-- A series in `Q` whose terms have valuation `≤ exp(−d·(n − c))` is summable. -/
lemma summable {f : ℕ → K⸨X⸩} (c : ℤ) (h : ∀ n, Valued.v (f n) ≤ exp (-(d * (n - c)))) :
    Summable f :=
  LaurentSeries.summable_of_valuation_le (d * c) fun n ↦ (h n).trans (by
    rw [exp_le_exp]; nlinarith [hB.1])

end IsBase

/-! ## Definitions -/

/-- The `j`-th term of `N_i[g]`. -/
noncomputable def NNt (Q : K⸨X⸩) (i : ℕ) (g : ℕ → K⸨X⸩) (j : ℕ) : K⸨X⸩ :=
  (-1) ^ j * Q ^ (j ^ 2 + i * j) * g j / (Q; Q)_j

/-- `N_i[g] = Σ_{j≥0} (−1)ʲQ^{j²+ij}·g_j/(Q;Q)_j`. -/
noncomputable def NN (Q : K⸨X⸩) (i : ℕ) (g : ℕ → K⸨X⸩) : K⸨X⸩ := ∑' j, NNt Q i g j

/-- `wS ε n = Σ_{m<n} ε^m Q^{−m(m+1)/2}`: `α_{n−1}` for `ε = −1`, `β_{n−1}` for `ε = 1`. -/
noncomputable def wS (Q ε : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  ∑ m ∈ range n, ε ^ m * Q ^ (-(((m + 1).choose 2 : ℕ) : ℤ))

/-- `Υ_i = N_i[β_{j+i−1}]`. -/
noncomputable def UpsV (Q : K⸨X⸩) (i : ℕ) : K⸨X⸩ := NN Q i fun j ↦ wS Q 1 (j + i)

/-- `Ψ_i = N_i[α_{j+i−1}]`. -/
noncomputable def PsiV (Q : K⸨X⸩) (i : ℕ) : K⸨X⸩ := NN Q i fun j ↦ wS Q (-1) (j + i)

/-- `Λ = Σ_{j≥1} (−1)ʲQ^{j²+j}/((Q;Q)_j(1 + Qʲ))`. -/
noncomputable def Lam (Q : K⸨X⸩) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ (j + 1) * Q ^ ((j + 1) ^ 2 + (j + 1)) / ((Q; Q)_(j + 1) * (1 + Q ^ (j + 1)))

/-- `𝒮 = Σ_{j≥1} (−1)ʲQ^{j²+j}·β_{j−1}/((Q;Q)_j(1 + Qʲ))`. -/
noncomputable def SS (Q : K⸨X⸩) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ (j + 1) * Q ^ ((j + 1) ^ 2 + (j + 1)) * wS Q 1 (j + 1) /
    ((Q; Q)_(j + 1) * (1 + Q ^ (j + 1)))

/-! ## The series `N_i[g]` -/

/-- Growth of the weights: `v(g_j) ≤ exp(d·(j(j−1)/2 + ij + C))`. -/
def Growth (d : ℤ) (i : ℕ) (g : ℕ → K⸨X⸩) (C : ℤ) : Prop :=
  ∀ j : ℕ, Valued.v (g j) ≤ exp (d * ((j.choose 2 : ℕ) + i * j + C))

lemma choose_two_cast (j : ℕ) : ((j.choose 2 : ℕ) : ℤ) * 2 = j ^ 2 - j := by
  have := congrArg (Nat.cast : ℕ → ℤ) (V61.two_mul_choose_two j)
  push_cast at this
  linarith

lemma v_NNt (hB : IsBase Q d) {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth d i g C) (j : ℕ) :
    Valued.v (NNt Q i g j) ≤ exp (-(d * (j - C))) := by
  rw [NNt, map_div₀, map_mul, map_mul, V61.v_sign_pow, one_mul, hB.v_poch, div_one, hB.v_pow]
  calc exp (-(d * ((j ^ 2 + i * j : ℕ) : ℤ))) * Valued.v (g j)
      ≤ exp (-(d * ((j ^ 2 + i * j : ℕ) : ℤ))) * exp (d * ((j.choose 2 : ℕ) + i * j + C)) :=
        mul_le_mul_right (hg j) _
    _ = exp (-(d * ((j ^ 2 + i * j : ℕ) : ℤ)) + d * ((j.choose 2 : ℕ) + i * j + C)) :=
        (exp_add _ _).symm
    _ ≤ exp (-(d * (j - C))) := by
        rw [exp_le_exp]
        have h1 := choose_two_cast j
        have h2 : (0 : ℤ) ≤ ((j.choose 2 : ℕ) : ℤ) := by positivity
        push_cast
        nlinarith [hB.1]

lemma hasSum_NN (hB : IsBase Q d) {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth d i g C) :
    HasSum (NNt Q i g) (NN Q i g) :=
  (hB.summable C (v_NNt hB hg)).hasSum

lemma Growth.mono {i i' : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hd : 0 < d) (hg : Growth d i g C)
    (h : i ≤ i') : Growth d i' g C := fun j ↦ (hg j).trans (exp_le_exp.mpr (by
  have : (i : ℤ) ≤ i' := by exact_mod_cast h
  have : (i : ℤ) * j ≤ i' * j := by nlinarith
  nlinarith))

lemma Growth.shift {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hd : 0 < d) (hg : Growth d i g C) :
    Growth d (i + 2) (fun j ↦ g (j + 1)) (C + i) := fun j ↦ (hg (j + 1)).trans
  (exp_le_exp.mpr (by
    have e : (((j + 1).choose 2 : ℕ) : ℤ) = (j.choose 2 : ℕ) + j := by
      rw [choose_two_succ]; push_cast; ring
    rw [e]; push_cast; nlinarith))

lemma growth_one (hd : 0 < d) (i : ℕ) : Growth (K := K) d i (fun _ ↦ 1) 0 := fun j ↦ by
  rw [map_one, ← exp_zero, exp_le_exp]; positivity

lemma v_wS (hB : IsBase Q d) {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    Valued.v (wS Q ε n) ≤ exp (d * (n.choose 2 : ℕ)) := by
  refine Valuation.map_sum_le _ fun m hm ↦ ?_
  rw [map_mul, map_pow, v_sign hε, one_pow, one_mul, hB.v_zpow, neg_mul_eq_mul_neg, neg_neg,
    exp_le_exp]
  have := mem_range.mp hm
  have : (m + 1).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  have : (((m + 1).choose 2 : ℕ) : ℤ) ≤ (n.choose 2 : ℕ) := by exact_mod_cast this
  nlinarith [hB.1]

lemma growth_wS (hB : IsBase Q d) {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (i k : ℕ) (hk : k ≤ i) :
    Growth d i (fun j ↦ wS Q ε (j + k)) (k.choose 2 : ℕ) := fun j ↦ (v_wS hB hε _).trans
  (exp_le_exp.mpr (by
    have e : (((j + k).choose 2 : ℕ) : ℤ) = (j.choose 2 : ℕ) + j * k + (k.choose 2 : ℕ) := by
      have h1 := choose_two_cast (j + k)
      have h2 := choose_two_cast j
      have h3 := choose_two_cast k
      push_cast at h1
      nlinarith
    rw [e]
    have : (j : ℤ) * k ≤ i * j := by
      have : (k : ℤ) ≤ i := by exact_mod_cast hk
      nlinarith
    nlinarith [hB.1]))

lemma NN_sub (hB : IsBase Q d) {i : ℕ} {g h : ℕ → K⸨X⸩} {C D : ℤ} (hg : Growth d i g C)
    (hh : Growth d i h D) : NN Q i g - NN Q i h = NN Q i (fun j ↦ g j - h j) :=
  ((hasSum_NN hB hg).sub (hasSum_NN hB hh)).tsum_eq.symm.trans
    (tsum_congr fun j ↦ by simp only [NNt]; ring)

/-- `N_i[g_j] − N_{i+1}[g_j] = −Q^{i+1}·N_{i+2}[g_{j+1}]`. -/
lemma NN_sub_succ (hB : IsBase Q d) {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth d i g C) :
    NN Q i g - NN Q (i + 1) g = -(Q ^ (i + 1) * NN Q (i + 2) (fun j ↦ g (j + 1))) := by
  have h1 := (hasSum_NN hB hg).sub (hasSum_NN hB (hg.mono hB.1 (by omega : i ≤ i + 1)))
  have h2 := ((hasSum_NN hB (hg.shift hB.1)).mul_left (Q ^ (i + 1))).neg
  refine h1.unique ?_
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, NNt]
  simp only [pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, mul_one, one_mul, qPochhammer_zero, div_one, sub_self, sub_zero]
  convert h2 using 1
  funext j
  simp only [NNt]
  rw [qPochhammer_succ']
  have hx : (1 : K⸨X⸩) - Q * Q ^ j ≠ 0 := by
    intro h
    have := v_one_sub_lt (y := Q * Q ^ j) (by
      rw [← pow_succ', hB.v_pow, ← exp_zero, exp_lt_exp]; push_cast; nlinarith [hB.1])
    rw [h, map_zero] at this
    exact zero_ne_one this
  have := hB.poch_ne_zero j
  field_simp
  ring

/-! ## Lemma P38 (i) -/

/-- `L(ν)_i = 0`. -/
theorem L_nu (hB : IsBase Q d) (i : ℕ) :
    NN Q i (fun _ ↦ 1) - NN Q (i + 1) (fun _ ↦ 1) + Q ^ (i + 1) * NN Q (i + 2) (fun _ ↦ 1) = 0 := by
  rw [NN_sub_succ hB (growth_one hB.1 i)]; ring

/-- `d_n = ε^n Q^{−n(n+1)/2}`, the steps of `wS`. -/
lemma wS_succ (ε : K⸨X⸩) (n : ℕ) :
    wS Q ε (n + 1) = wS Q ε n + ε ^ n * Q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) := by
  simp only [wS, sum_range_succ]

/-- `N_{i+1}[d_{j+i}] = εⁱQ^{−i(i+1)/2}(εQ;Q)∞`. -/
lemma NN_step (hB : IsBase Q d) {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (i : ℕ) :
    NN Q (i + 1) (fun j ↦ ε ^ (j + i) * Q ^ (-(((j + i + 1).choose 2 : ℕ) : ℤ))) =
      ε ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * (ε * Q; Q)_∞ := by
  have hg : Growth d (i + 1) (fun j ↦ ε ^ (j + i) * Q ^ (-(((j + i + 1).choose 2 : ℕ) : ℤ)))
      ((i + 1).choose 2 : ℕ) := fun j ↦ by
    rw [map_mul, map_pow, v_sign hε, one_pow, one_mul, hB.v_zpow, neg_mul_eq_mul_neg, neg_neg,
      exp_le_exp]
    have h1 := choose_two_cast (j + i + 1)
    have h2 := choose_two_cast j
    have h3 := choose_two_cast (i + 1)
    push_cast at h1 h3
    have e : (((j + i + 1).choose 2 : ℕ) : ℤ) =
        (j.choose 2 : ℕ) + (i + 1) * j + ((i + 1).choose 2 : ℕ) := by
      have : (((j + i + 1).choose 2 : ℕ) : ℤ) * 2 =
          ((j.choose 2 : ℕ) + (i + 1) * j + ((i + 1).choose 2 : ℕ)) * 2 := by
        linear_combination h1 - h2 - h3
      linarith
    rw [e]; push_cast; exact le_rfl
  refine (hasSum_NN hB hg).unique ?_
  convert (hasSum_qPochhammerInf (ε * Q) hB.isTopNil).mul_left
    (ε ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ))) using 1
  funext j
  rw [qPochhammerInfInner, bInv_eq_inv (hB.poch_ne_zero j)]
  simp only [NNt]
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have e : Q ^ (j ^ 2 + (i + 1) * j) * Q ^ (-(((j + i + 1).choose 2 : ℕ) : ℤ)) =
      Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * (Q ^ j * Q ^ j.choose 2) := by
    rw [← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hB.ne_zero,
      ← zpow_add₀ hB.ne_zero]
    congr 1
    have h1 := choose_two_cast (j + i + 1)
    have h2 := choose_two_cast j
    have h3 := choose_two_cast (i + 1)
    push_cast at h1 h3 ⊢
    nlinarith
  have := hB.poch_ne_zero j
  rw [neg_pow (ε * Q) j, mul_pow ε Q j]
  calc _ = (-1 : K⸨X⸩) ^ j * ε ^ (j + i) *
        (Q ^ (j ^ 2 + (i + 1) * j) * Q ^ (-(((j + i + 1).choose 2 : ℕ) : ℤ))) / (Q; Q)_j := by
        ring
    _ = _ := by rw [e]; field_simp; ring

/-- `L(Y)_i` for `Y_i = N_i[wS ε (j+i)]`: `(ε − 1)εⁱQ^{−i(i+1)/2}(εQ;Q)∞`. -/
theorem L_wS (hB : IsBase Q d) {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (i : ℕ) :
    NN Q i (fun j ↦ wS Q ε (j + i)) - NN Q (i + 1) (fun j ↦ wS Q ε (j + (i + 1))) +
        Q ^ (i + 1) * NN Q (i + 2) (fun j ↦ wS Q ε (j + (i + 2))) =
      (ε - 1) * ε ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * (ε * Q; Q)_∞ := by
  have s1 := NN_sub_succ hB (growth_wS hB hε i i le_rfl)
  have e1 : (fun j ↦ wS Q ε (j + 1 + i)) = fun j ↦ wS Q ε (j + (i + 1)) := by
    funext j; congr 1; ring
  rw [e1] at s1
  have s2 := NN_sub hB (growth_wS hB hε (i + 1) i (by omega))
    (growth_wS hB hε (i + 1) (i + 1) le_rfl)
  have s3 := NN_sub hB (growth_wS hB hε (i + 2) (i + 1) (by omega))
    (growth_wS hB hε (i + 2) (i + 2) le_rfl)
  have e2 : ∀ k, (fun j ↦ wS Q ε (j + k) - wS Q ε (j + (k + 1))) =
      fun j ↦ -(ε ^ (j + k) * Q ^ (-(((j + k + 1).choose 2 : ℕ) : ℤ))) := by
    intro k; funext j; rw [← add_assoc, wS_succ]; ring
  rw [e2] at s2 s3
  have hneg : ∀ k (g : ℕ → K⸨X⸩), NN Q k (fun j ↦ -g j) = -NN Q k g := fun k g ↦ by
    rw [NN, NN, ← tsum_neg]; exact tsum_congr fun j ↦ by simp only [NNt]; ring
  rw [hneg] at s2 s3
  have d1 := NN_step hB hε i
  have d2 := NN_step hB hε (i + 1)
  have e3 : (fun j ↦ ε ^ (j + (i + 1)) * Q ^ (-(((j + (i + 1) + 1).choose 2 : ℕ) : ℤ))) =
      fun j ↦ ε ^ (j + (i + 1)) * Q ^ (-(((j + (i + 1) + 1).choose 2 : ℕ) : ℤ)) := rfl
  rw [show i + 1 + 1 = i + 2 by ring] at d2
  have ez : Q ^ (i + 1) * Q ^ (-(((i + 2).choose 2 : ℕ) : ℤ)) =
      Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ hB.ne_zero]
    congr 1
    rw [show i + 2 = i + 1 + 1 by ring, choose_two_succ (i + 1)]
    push_cast; ring
  linear_combination s1 + s2 - Q ^ (i + 1) * s3 - d1 + Q ^ (i + 1) * d2 +
    ε ^ (i + 1) * (ε * Q; Q)_∞ * ez

/-! ## Lemma P38 (ii): the limits, as valuation bounds -/

lemma v_NN (hB : IsBase Q d) {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth d i g C) :
    Valued.v (NN Q i g) ≤ exp (d * C) :=
  LaurentSeries.valuation_le_of_hasSum (hasSum_NN hB hg) _ fun j ↦ (v_NNt hB hg j).trans
    (exp_le_exp.mpr (by nlinarith [hB.1]))

/-- A Laurent series with `v(x) ≤ exp(−d(I − c))` for every `I` is zero. -/
lemma eq_zero_of_v (hB : IsBase Q d) {x : K⸨X⸩} (c : ℤ)
    (h : ∀ I : ℕ, Valued.v x ≤ exp (-(d * (I - c)))) : x = 0 := by
  have ht : Tendsto (fun _ : ℕ ↦ x) atTop (nhds 0) := by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop (D.toNat + c.toNat)] with I hI
    refine (h I).trans (exp_le_exp.mpr ?_)
    have h1 := Int.self_le_toNat D
    have h2 := Int.self_le_toNat c
    have h3 : ((D.toNat + c.toNat : ℕ) : ℤ) ≤ I := by exact_mod_cast hI
    push_cast at h3
    nlinarith [hB.1]
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- `ν_I = 1 + O(Q^{I+1})`. -/
theorem v_nu_sub_one (hB : IsBase Q d) (I : ℕ) :
    Valued.v (NN Q I (fun _ ↦ 1) - 1) ≤ exp (-(d * (I + 1))) := by
  have h := hasSum_NN hB (growth_one (K := K) hB.1 I)
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, NNt] at h
  simp only [pow_zero, zero_pow two_ne_zero, mul_zero, add_zero, mul_one, qPochhammer_zero,
    div_one] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun j ↦ ?_
  rw [map_div₀, map_mul, V61.v_sign_pow, one_mul, hB.v_poch, div_one, hB.v_pow]
  refine hB.exp_le ?_
  push_cast
  nlinarith

/-- `Q^{I(I+1)/2}·Y_{I+1} = ε^I(εQ;Q)∞ + O(Q^I)` for `Y_i = N_i[wS ε (j+i)]`: the limits of
`Υ` (`ε = 1`) and `Ψ` (`ε = −1`). -/
theorem v_lim_wS (hB : IsBase Q d) {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (I : ℕ) :
    Valued.v (Q ^ ((I + 1).choose 2) * NN Q (I + 1) (fun j ↦ wS Q ε (j + (I + 1))) -
      ε ^ I * (ε * Q; Q)_∞) ≤ exp (-(d * I)) := by
  have h1 := (hasSum_NN hB (growth_wS hB hε (I + 1) (I + 1) le_rfl)).mul_left
    (Q ^ ((I + 1).choose 2))
  have h2 := (hasSum_qPochhammerInf (ε * Q) hB.isTopNil).mul_left (ε ^ I)
  refine LaurentSeries.valuation_le_of_hasSum (h1.sub h2) _ fun j ↦ ?_
  have := hB.poch_ne_zero j
  have e : Q ^ ((I + 1).choose 2) * NNt Q (I + 1) (fun j ↦ wS Q ε (j + (I + 1))) j -
      ε ^ I * qPochhammerInfInner (-(ε * Q)) Q j =
      (-1) ^ j * Q ^ ((I + 1).choose 2 + (j ^ 2 + (I + 1) * j)) * wS Q ε (j + I) / (Q; Q)_j := by
    rw [qPochhammerInfInner, bInv_eq_inv this, NNt, show j + (I + 1) = j + I + 1 by ring,
      wS_succ]
    have ex : Q ^ ((I + 1).choose 2) * Q ^ (j ^ 2 + (I + 1) * j) *
        Q ^ (-(((j + I + 1).choose 2 : ℕ) : ℤ)) = Q ^ j * Q ^ j.choose 2 := by
      rw [← pow_add, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hB.ne_zero]
      congr 1
      have h1 := choose_two_cast (j + I + 1)
      have h2 := choose_two_cast j
      have h3 := choose_two_cast (I + 1)
      push_cast at h1 h3 ⊢
      have : (((j + I + 1).choose 2 : ℕ) : ℤ) * 2 =
          (((I + 1).choose 2 : ℕ) + (j ^ 2 + (I + 1) * j) - (j + (j.choose 2 : ℕ))) * 2 := by
        linear_combination h1 + h2 - h3
      linarith
    rw [neg_pow (ε * Q) j, mul_pow ε Q j]
    calc _ = (-1) ^ j * Q ^ ((I + 1).choose 2 + (j ^ 2 + (I + 1) * j)) * wS Q ε (j + I) /
          (Q; Q)_j + (-1) ^ j * ε ^ (j + I) * (Q ^ ((I + 1).choose 2) *
            Q ^ (j ^ 2 + (I + 1) * j) * Q ^ (-(((j + I + 1).choose 2 : ℕ) : ℤ))) / (Q; Q)_j -
          ε ^ I * (((Q; Q)_j)⁻¹ * ((-1) ^ j * (ε ^ j * Q ^ j) * Q ^ j.choose 2)) := by
          rw [pow_add Q]; ring
      _ = _ := by rw [ex, pow_add ε]; field_simp; ring
  rw [e, map_div₀, map_mul, map_mul, V61.v_sign_pow, one_mul, hB.v_poch, div_one, hB.v_pow]
  calc exp (-(d * (((I + 1).choose 2 + (j ^ 2 + (I + 1) * j) : ℕ) : ℤ))) *
        Valued.v (wS Q ε (j + I))
      ≤ exp (-(d * (((I + 1).choose 2 + (j ^ 2 + (I + 1) * j) : ℕ) : ℤ))) *
          exp (d * ((j + I).choose 2 : ℕ)) := mul_le_mul_right (v_wS hB hε _) _
    _ = exp (-(d * (((I + 1).choose 2 + (j ^ 2 + (I + 1) * j) : ℕ) : ℤ)) +
          d * ((j + I).choose 2 : ℕ)) := (exp_add _ _).symm
    _ ≤ exp (-(d * I)) := by
        rw [exp_le_exp]
        have h1 := choose_two_cast (j + I)
        have h2 := choose_two_cast (I + 1)
        have h3 := choose_two_cast j
        have h4 : (0 : ℤ) ≤ (j.choose 2 : ℕ) := by positivity
        push_cast at h1 h2 ⊢
        have : (((I + 1).choose 2 : ℕ) + (j ^ 2 + (I + 1) * j) - ((j + I).choose 2 : ℕ) : ℤ) -
            I ≥ 0 := by nlinarith
        nlinarith [hB.1]

/-! ## Lemma P38 (iii): tools -/

section Casoratian

variable {R : Type*} [CommRing R]

/-- If `L(Y) = r` and `L(Z) = s`, then `w_i = Y_iZ_{i+1} − Y_{i+1}Z_i` satisfies
`w₀ = Σ_{i<I} Q^{i(i+1)/2}[r_iZ_{i+1} − s_iY_{i+1}] + Q^{I(I+1)/2}w_I`. -/
theorem casoratian_finite (q : R) (Y Z r s : ℕ → R)
    (hY : ∀ i, Y i - Y (i + 1) + q ^ (i + 1) * Y (i + 2) = r i)
    (hZ : ∀ i, Z i - Z (i + 1) + q ^ (i + 1) * Z (i + 2) = s i) (I : ℕ) :
    Y 0 * Z 1 - Y 1 * Z 0 =
      ∑ i ∈ range I, q ^ ((i + 1).choose 2) * (r i * Z (i + 1) - s i * Y (i + 1)) +
        q ^ ((I + 1).choose 2) * (Y I * Z (I + 1) - Y (I + 1) * Z I) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [ih, sum_range_succ, show I + 1 + 1 = I + 2 by ring, choose_two_succ (I + 1), pow_add]
    have h1 := hY I
    have h2 := hZ I
    linear_combination (q ^ ((I + 1).choose 2)) *
      (Z (I + 1) * h1 - Y (I + 1) * h2)

lemma two_mul_sum_alt (I : ℕ) :
    2 * ∑ i ∈ range I, (-1 : R) ^ i = 1 - (-1) ^ I := by
  induction I with
  | zero => simp
  | succ I ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

end Casoratian

lemma v_add_le {x y : K⸨X⸩} {e : ℤᵐ⁰} (hx : Valued.v x ≤ e) (hy : Valued.v y ≤ e) :
    Valued.v (x + y) ≤ e := (Valuation.map_add _ _ _).trans (max_le hx hy)

lemma v_sub_le {x y : K⸨X⸩} {e : ℤᵐ⁰} (hx : Valued.v x ≤ e) (hy : Valued.v y ≤ e) :
    Valued.v (x - y) ≤ e := (Valuation.map_sub _ _ _).trans (max_le hx hy)

lemma v_mul_le {x y : K⸨X⸩} {e : ℤᵐ⁰} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ e) :
    Valued.v (x * y) ≤ e := by rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans hy

lemma v_qPochInf_le {a q : K⸨X⸩} (hq : IsTopologicallyNilpotent q) (hqv : Valued.v q < 1)
    (ha : Valued.v a ≤ 1) : Valued.v ((a; q)_∞) ≤ 1 := by
  rw [← exp_zero]
  refine LaurentSeries.valuation_le_of_hasSum (hasSum_qPochhammerInf a hq) 0 fun j ↦ ?_
  rw [exp_zero, qPochhammerInfInner, bInv_eq_inv (qPoch_ne_zero' hqv hqv.le j), map_mul,
    map_inv₀, v_qPoch hqv hqv.le, inv_one, one_mul, map_mul, map_pow, map_pow,
    Valuation.map_neg]
  exact mul_le_one' (pow_le_one₀ zero_le ha) (pow_le_one₀ zero_le hqv.le)

lemma v_nu_le (hB : IsBase Q d) (i : ℕ) : Valued.v (NN Q i (fun _ ↦ 1)) ≤ 1 := by
  simpa using v_NN hB (growth_one (K := K) hB.1 i)

lemma IsBase.v_pow_le_one (hB : IsBase Q d) (n : ℕ) : Valued.v (Q ^ n) ≤ 1 := by
  rw [hB.v_pow, ← exp_zero, exp_le_exp]; nlinarith [hB.1]

/-- `v(Q^{I(I−1)/2}·Y_I) ≤ 1` for `I ≥ 1`, from (ii). -/
lemma v_lim_le (hB : IsBase Q d) {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (I : ℕ) :
    Valued.v (Q ^ ((I + 1).choose 2) * NN Q (I + 1) (fun j ↦ wS Q ε (j + (I + 1)))) ≤ 1 := by
  have h := v_lim_wS hB hε I
  have hM : Valued.v (ε ^ I * (ε * Q; Q)_∞) ≤ 1 :=
    v_mul_le (by rw [map_pow, v_sign hε, one_pow]) (v_qPochInf_le hB.isTopNil hB.v_lt_one
      (by rw [map_mul, v_sign hε, one_mul]; exact hB.v_lt_one.le))
  have := v_add_le (h.trans (by rw [← exp_zero, exp_le_exp]; nlinarith [hB.1])) hM
  rwa [sub_add_cancel] at this

lemma hasSum_geom_of_v {x : K⸨X⸩} (hx : Valued.v x ≤ exp (-1)) :
    HasSum (fun i : ℕ ↦ x ^ i) (1 - x)⁻¹ := by
  have hs : Summable fun i : ℕ ↦ x ^ i :=
    LaurentSeries.summable_of_valuation_le 0 fun i ↦ by simpa using v_pow_le hx i
  have h0 : Tendsto (fun n : ℕ ↦ x ^ n) atTop (nhds 0) := by
    simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero
  have h1 := hs.hasSum.tendsto_sum_nat.const_mul (1 - x)
  simp only [mul_neg_geom_sum] at h1
  have h2 := (tendsto_const_nhds (x := (1 : K⸨X⸩))).sub h0
  rw [sub_zero] at h2
  have h3 := tendsto_nhds_unique h1 h2
  rw [← eq_inv_of_mul_eq_one_right h3]
  exact hs.hasSum

lemma one_add_pow_ne_zero (hB : IsBase Q d) (j : ℕ) : (1 : K⸨X⸩) + Q ^ (j + 1) ≠ 0 := by
  intro h
  have := v_one_sub_lt (y := -Q ^ (j + 1)) (by
    rw [Valuation.map_neg, hB.v_pow, ← exp_zero, exp_lt_exp]; push_cast; nlinarith [hB.1])
  rw [sub_neg_eq_add, h, map_zero] at this
  exact zero_ne_one this

/-- `Σ_{i≥0} (−1)ⁱN_{i+1}[g] = Σ_{j≥1} (−1)ʲQ^{j²+j}g_j/((Q;Q)_j(1 + Qʲ))` if `g₀ = 0`. -/
theorem hasSum_alt_NN (hB : IsBase Q d) {g : ℕ → K⸨X⸩} (hg0 : g 0 = 0)
    (hg : ∀ j, Valued.v (g j) ≤ exp (d * (j.choose 2 : ℕ))) :
    HasSum (fun i ↦ (-1) ^ i * NN Q (i + 1) g)
      (∑' j : ℕ, (-1) ^ (j + 1) * Q ^ ((j + 1) ^ 2 + (j + 1)) * g (j + 1) /
        ((Q; Q)_(j + 1) * (1 + Q ^ (j + 1)))) := by
  have hG : ∀ i, Growth d (i + 1) g 0 := fun i j ↦ (hg j).trans (exp_le_exp.mpr (by
    have : (0 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) * j := by positivity
    nlinarith [hB.1]))
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-1) ^ x.1 * NNt Q (x.1 + 1) g (x.2 + 1) with hF
  have hvF : ∀ x : ℕ × ℕ, Valued.v (F x) ≤ exp (-(d * (x.1 + x.2))) := fun x ↦ by
    rw [hF]
    dsimp only
    rw [map_mul, V61.v_sign_pow, one_mul, NNt, map_div₀, map_mul, map_mul, V61.v_sign_pow,
      one_mul, hB.v_poch, div_one, hB.v_pow]
    calc exp (-(d * (((x.2 + 1) ^ 2 + (x.1 + 1) * (x.2 + 1) : ℕ) : ℤ))) * Valued.v (g (x.2 + 1))
        ≤ exp (-(d * (((x.2 + 1) ^ 2 + (x.1 + 1) * (x.2 + 1) : ℕ) : ℤ))) *
          exp (d * ((x.2 + 1).choose 2 : ℕ)) := mul_le_mul_right (hg _) _
      _ = exp (-(d * (((x.2 + 1) ^ 2 + (x.1 + 1) * (x.2 + 1) : ℕ) : ℤ)) +
          d * ((x.2 + 1).choose 2 : ℕ)) := (exp_add _ _).symm
      _ ≤ _ := by
          rw [exp_le_exp]
          have h1 := choose_two_cast (x.2 + 1)
          push_cast at h1 ⊢
          have key : (0 : ℤ) ≤ ((x.2 : ℤ) + 1) ^ 2 + ((x.1 : ℤ) + 1) * ((x.2 : ℤ) + 1) -
              (((x.2 + 1).choose 2 : ℕ) : ℤ) - (x.1 + x.2) := by nlinarith
          nlinarith [mul_nonneg hB.1.le key]
  have hD : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    refine (hvF x).trans (exp_le_exp.mpr ?_)
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    nlinarith [hB.1]
  have hrow : ∀ i : ℕ, HasSum (fun j ↦ F (i, j)) ((-1) ^ i * NN Q (i + 1) g) := fun i ↦ by
    have h := hasSum_NN hB (hG i)
    rw [← hasSum_nat_add_iff' 1] at h
    have h0 : NNt Q (i + 1) g 0 = 0 := by simp [NNt, hg0]
    rw [range_one, sum_singleton, h0, sub_zero] at h
    rw [hF]
    exact h.mul_left ((-1 : K⸨X⸩) ^ i)
  have hcol : ∀ j : ℕ, HasSum (fun i ↦ F (i, j))
      ((-1) ^ (j + 1) * Q ^ ((j + 1) ^ 2 + (j + 1)) * g (j + 1) /
        ((Q; Q)_(j + 1) * (1 + Q ^ (j + 1)))) := fun j ↦ by
    have hx : Valued.v (-Q ^ (j + 1)) ≤ exp (-1) := by
      rw [Valuation.map_neg, hB.v_pow, exp_le_exp]; push_cast; nlinarith [hB.1]
    have := (hasSum_geom_of_v hx).mul_left
      ((-1) ^ (j + 1) * Q ^ ((j + 1) ^ 2 + (j + 1)) * g (j + 1) / (Q; Q)_(j + 1))
    convert this using 1
    · funext i
      simp only [hF, NNt]
      rw [neg_pow (Q ^ (j + 1)) i, ← pow_mul]
      ring
    · rw [sub_neg_eq_add, ← div_eq_mul_inv, div_div]
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hD.hasSum).prod_fiberwise fun j ↦ hcol j
  rw [h2.tsum_eq]
  exact h1

/-- `Σ_{i≥0} (−1)ⁱ(ν_{i+1} − 1) = Λ`. -/
theorem hasSum_Lam (hB : IsBase Q d) :
    HasSum (fun i ↦ (-1) ^ i * (NN Q (i + 1) (fun _ ↦ 1) - 1)) (Lam Q) := by
  set g : ℕ → K⸨X⸩ := fun j ↦ if j = 0 then 0 else 1 with hg
  have h := hasSum_alt_NN hB (g := g) (by simp [hg]) fun j ↦ by
    rw [hg]; dsimp only; split_ifs
    · simp
    · rw [map_one, ← exp_zero, exp_le_exp]; exact mul_nonneg hB.1.le (by positivity)
  have e : ∀ i, NN Q (i + 1) g = NN Q (i + 1) (fun _ ↦ 1) - 1 := fun i ↦ by
    have h1 := hasSum_NN hB (growth_one (K := K) hB.1 (i + 1))
    have h2 := hasSum_NN hB (g := g) (C := 0) (i := i + 1) fun j ↦ by
      rw [hg]; dsimp only; split_ifs
      · simp
      · rw [map_one, ← exp_zero, exp_le_exp]
        exact mul_nonneg hB.1.le (by positivity)
    rw [← hasSum_nat_add_iff' 1] at h1 h2
    simp only [range_one, sum_singleton, NNt, hg] at h1 h2
    simp only [add_eq_zero, one_ne_zero, and_false, ↓reduceIte, ↓reduceIte] at h2
    simp only [mul_one, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, qPochhammer_zero, one_ne_zero, div_self, div_one, sub_zero] at h1 h2
    exact (h2.unique (by simpa using h1))
  simp only [e] at h
  convert h using 1
  exact tsum_congr fun j ↦ by simp [hg]

/-! ## Lemma P38 (iii): the first two Casoratians -/

lemma L_Ups (hB : IsBase Q d) (i : ℕ) :
    UpsV Q i - UpsV Q (i + 1) + Q ^ (i + 1) * UpsV Q (i + 2) = 0 := by
  have := L_wS hB (Or.inl rfl) i
  simp only [sub_self, zero_mul] at this
  rw [UpsV, UpsV, UpsV, this]

lemma L_Psi (hB : IsBase Q d) (i : ℕ) :
    PsiV Q i - PsiV Q (i + 1) + Q ^ (i + 1) * PsiV Q (i + 2) =
      -2 * (-1) ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * (-Q; Q)_∞ := by
  have := L_wS hB (Or.inr rfl) i
  rw [neg_one_mul] at this
  rw [PsiV, PsiV, PsiV, this]
  ring

lemma v_M_le (hB : IsBase Q d) : Valued.v ((-Q; Q)_∞) ≤ 1 :=
  v_qPochInf_le hB.isTopNil hB.v_lt_one (by rw [Valuation.map_neg]; exact hB.v_lt_one.le)

lemma v_P_le (hB : IsBase Q d) : Valued.v ((Q; Q)_∞) ≤ 1 :=
  v_qPochInf_le hB.isTopNil hB.v_lt_one hB.v_lt_one.le

lemma zpow_cancel (hB : IsBase Q d) (i : ℕ) :
    Q ^ ((i + 1).choose 2) * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ hB.ne_zero, add_neg_cancel, zpow_zero]

/-- **Lemma P38 (iii)**, first Casoratian: `ν₀Υ₁ − ν₁Υ₀ = (Q;Q)∞`. -/
theorem casoratian_nu_Ups (hB : IsBase Q d) :
    NN Q 0 (fun _ ↦ 1) * UpsV Q 1 - NN Q 1 (fun _ ↦ 1) * UpsV Q 0 = (Q; Q)_∞ := by
  set nu := fun i ↦ NN Q i (fun _ ↦ 1)
  have hfin := casoratian_finite Q nu (UpsV Q) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun i ↦ L_nu hB i) (fun i ↦ L_Ups hB i)
  rw [← sub_eq_zero]
  refine eq_zero_of_v hB (-1) fun J ↦ ?_
  have h := hfin (J + 1)
  simp only [zero_mul, sub_zero, mul_zero, sum_const_zero, zero_add] at h
  rw [h]
  have hA := v_lim_wS hB (Or.inl rfl) (J + 1)
  have hB' := v_lim_le hB (Or.inl rfl) J
  simp only [one_pow, one_mul] at hA
  have hn := v_nu_sub_one hB (J + 1)
  have e : Q ^ ((J + 1 + 1).choose 2) * (nu (J + 1) * UpsV Q (J + 1 + 1) -
      nu (J + 1 + 1) * UpsV Q (J + 1)) - (Q; Q)_∞ =
      nu (J + 1) * (Q ^ ((J + 1 + 1).choose 2) * UpsV Q (J + 1 + 1) - (Q; Q)_∞) +
        (nu (J + 1) - 1) * (Q; Q)_∞ -
        nu (J + 1 + 1) * (Q ^ (J + 1) * (Q ^ ((J + 1).choose 2) * UpsV Q (J + 1))) := by
    rw [choose_two_succ (J + 1), pow_add]; ring
  rw [e]
  have hE : exp (-(d * (((J + 1 : ℕ) : ℤ)))) ≤ exp (-(d * ((J : ℤ) - -1))) := by
    push_cast; exact le_rfl
  refine v_sub_le (v_add_le (v_mul_le (v_nu_le hB _) (hA.trans hE)) ?_) ?_
  · rw [mul_comm]
    exact v_mul_le (v_P_le hB) (hn.trans (hB.exp_le (by push_cast; linarith)))
  · refine v_mul_le (v_nu_le hB _) ?_
    rw [map_mul, hB.v_pow]
    exact (mul_le_of_le_one_right' hB').trans (hB.exp_le (by push_cast; linarith))

/-- **Lemma P38 (iii)**, second Casoratian: `ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞·(1 + 2Λ)`. -/
theorem casoratian_nu_Psi (hB : IsBase Q d) :
    NN Q 0 (fun _ ↦ 1) * PsiV Q 1 - NN Q 1 (fun _ ↦ 1) * PsiV Q 0 =
      (-Q; Q)_∞ * (1 + 2 * Lam Q) := by
  set nu := fun i ↦ NN Q i (fun _ ↦ 1)
  set M := ((-Q; Q)_∞ : K⸨X⸩)
  have hfin := casoratian_finite Q nu (PsiV Q) (fun _ ↦ 0)
    (fun i ↦ -2 * (-1) ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * M)
    (fun i ↦ L_nu hB i) (fun i ↦ L_Psi hB i)
  have hL := hasSum_Lam hB
  rw [← sub_eq_zero]
  refine eq_zero_of_v hB (-1) fun J ↦ ?_
  have h := hfin (J + 1)
  have hs : ∀ i, Q ^ ((i + 1).choose 2) * (0 * PsiV Q (i + 1) -
      -2 * (-1) ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * M * nu (i + 1)) =
      2 * M * ((-1) ^ i * (nu (i + 1) - 1)) + M * (2 * (-1) ^ i) := fun i ↦ by
    have := zpow_cancel hB i
    linear_combination (2 * (-1) ^ i * M * nu (i + 1)) * this
  simp only [hs, sum_add_distrib, ← mul_sum] at h
  rw [two_mul_sum_alt] at h
  -- the tail of `Λ`
  have ht := (hasSum_nat_add_iff' (J + 1)).mpr hL
  have hvt : Valued.v (Lam Q - ∑ i ∈ range (J + 1), (-1) ^ i * (nu (i + 1) - 1)) ≤
      exp (-(d * ((J : ℤ) - -1))) :=
    LaurentSeries.valuation_le_of_hasSum ht _ fun i ↦ v_mul_le (by simp)
      ((v_nu_sub_one hB _).trans (hB.exp_le (by push_cast; linarith)))
  have hA := v_lim_wS hB (Or.inr rfl) (J + 1)
  have hB' := v_lim_le hB (Or.inr rfl) J
  rw [neg_one_mul] at hA
  have hn := v_nu_sub_one hB (J + 1)
  have e : M * (1 + 2 * Lam Q) = M * 1 + 2 * M * Lam Q := by ring
  rw [h, e]
  have e2 : 2 * M * ∑ i ∈ range (J + 1), (-1) ^ i * (nu (i + 1) - 1) + M * (1 - (-1) ^ (J + 1)) +
      Q ^ ((J + 1 + 1).choose 2) * (nu (J + 1) * PsiV Q (J + 1 + 1) -
        nu (J + 1 + 1) * PsiV Q (J + 1)) - (M * 1 + 2 * M * Lam Q) =
      -(2 * M) * (Lam Q - ∑ i ∈ range (J + 1), (-1) ^ i * (nu (i + 1) - 1)) +
      (nu (J + 1) * (Q ^ ((J + 1 + 1).choose 2) * PsiV Q (J + 1 + 1) - (-1) ^ (J + 1) * M) +
        (nu (J + 1) - 1) * ((-1) ^ (J + 1) * M) -
        nu (J + 1 + 1) * (Q ^ (J + 1) * (Q ^ ((J + 1).choose 2) * PsiV Q (J + 1)))) := by
    rw [choose_two_succ (J + 1), pow_add]; ring
  rw [e2]
  have hM := v_M_le hB
  have hsM : Valued.v ((-1 : K⸨X⸩) ^ (J + 1) * M) ≤ 1 := v_mul_le (by simp) hM
  have h2M : Valued.v (-(2 * M)) ≤ 1 := by
    rw [Valuation.map_neg]; exact v_mul_le V61.v_two_le hM
  have hE : exp (-(d * (((J + 1 : ℕ) : ℤ)))) ≤ exp (-(d * ((J : ℤ) - -1))) := by
    push_cast; exact le_rfl
  refine v_add_le (v_mul_le h2M hvt) (v_sub_le (v_add_le
    (v_mul_le (v_nu_le hB _) (hA.trans hE)) ?_) ?_)
  · rw [mul_comm]
    exact v_mul_le hsM (hn.trans (hB.exp_le (by push_cast; linarith)))
  · refine v_mul_le (v_nu_le hB _) ?_
    rw [map_mul, hB.v_pow]
    exact (mul_le_of_le_one_right' hB').trans (hB.exp_le (by push_cast; linarith))

/-! ## Lemma P38 (iii): the third Casoratian -/

/-- `N_k[Q^{−j(j+1)/2}] = (Q^k;Q)∞` for `k ≥ 1`. -/
lemma NN_powQ (hB : IsBase Q d) {k : ℕ} (hk : 1 ≤ k) :
    NN Q k (fun j ↦ Q ^ (-(((j + 1).choose 2 : ℕ) : ℤ))) = (Q ^ k; Q)_∞ := by
  have hg : Growth d k (fun j ↦ Q ^ (-(((j + 1).choose 2 : ℕ) : ℤ))) 0 := fun j ↦ by
    rw [hB.v_zpow, neg_mul_eq_mul_neg, neg_neg, exp_le_exp, choose_two_succ]
    have : (j : ℤ) ≤ k * j := by
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    push_cast
    nlinarith [hB.1]
  refine (hasSum_NN hB hg).unique ?_
  convert hasSum_qPochhammerInf (Q ^ k) hB.isTopNil using 1
  funext j
  rw [qPochhammerInfInner, bInv_eq_inv (hB.poch_ne_zero j), NNt]
  have e : Q ^ (j ^ 2 + k * j) * Q ^ (-(((j + 1).choose 2 : ℕ) : ℤ)) =
      (Q ^ k) ^ j * Q ^ j.choose 2 := by
    rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hB.ne_zero]
    congr 1
    have h1 := choose_two_cast j
    rw [choose_two_succ]
    push_cast
    linarith
  rw [neg_pow (Q ^ k) j]
  have := hB.poch_ne_zero j
  calc _ = (-1) ^ j * (Q ^ (j ^ 2 + k * j) * Q ^ (-(((j + 1).choose 2 : ℕ) : ℤ))) /
        (Q; Q)_j := by ring
    _ = _ := by rw [e]; field_simp

/-- `Υ′_i = N_i[β_{j−1}]`, the bounded companion of `Υ`. -/
noncomputable def UpsP (Q : K⸨X⸩) (i : ℕ) : K⸨X⸩ := NN Q i fun j ↦ wS Q 1 j

lemma growth_wS0 (hB : IsBase Q d) (i : ℕ) : Growth d i (fun j ↦ wS Q 1 j) 0 := by
  simpa using growth_wS hB (Or.inl rfl) i 0 (Nat.zero_le _)

lemma wS_one_succ (n : ℕ) : wS Q 1 (n + 1) - wS Q 1 n = Q ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) := by
  rw [wS_succ, one_pow, one_mul]; ring

/-- `L(Υ′)_i = −Q^{i+1}(Q^{i+2};Q)∞`. -/
lemma L_UpsP (hB : IsBase Q d) (i : ℕ) :
    UpsP Q i - UpsP Q (i + 1) + Q ^ (i + 1) * UpsP Q (i + 2) =
      -Q ^ (i + 1) * (Q ^ (i + 2); Q)_∞ := by
  have s1 := NN_sub_succ hB (growth_wS0 hB i)
  have s2 := NN_sub hB (growth_wS hB (Or.inl rfl) (i + 2) 1 (by omega)) (growth_wS0 hB (i + 2))
  have e : (fun j ↦ wS Q 1 (j + 1) - wS Q 1 j) = fun j ↦ Q ^ (-(((j + 1).choose 2 : ℕ) : ℤ)) := by
    funext j; exact wS_one_succ j
  rw [e, NN_powQ hB (by omega)] at s2
  simp only [UpsP]
  linear_combination s1 - Q ^ (i + 1) * s2

lemma UpsP_zero : UpsP Q 0 = UpsV Q 0 := by simp [UpsP, UpsV]

lemma UpsP_one (hB : IsBase Q d) : UpsP Q 1 = UpsV Q 1 - (Q; Q)_∞ := by
  have s := NN_sub hB (growth_wS hB (Or.inl rfl) 1 1 le_rfl) (growth_wS0 hB 1)
  have e : (fun j ↦ wS Q 1 (j + 1) - wS Q 1 j) = fun j ↦ Q ^ (-(((j + 1).choose 2 : ℕ) : ℤ)) := by
    funext j; exact wS_one_succ j
  rw [e, NN_powQ hB le_rfl, pow_one] at s
  simp only [UpsP, UpsV]
  linear_combination -s

lemma v_UpsP (hB : IsBase Q d) (i : ℕ) : Valued.v (UpsP Q i) ≤ exp (-(d * (i + 1))) := by
  have h := hasSum_NN hB (growth_wS0 hB i)
  rw [← hasSum_nat_add_iff' 1] at h
  have h0 : NNt Q i (fun j ↦ wS Q 1 j) 0 = 0 := by simp [NNt, wS]
  rw [range_one, sum_singleton, h0, sub_zero] at h
  refine LaurentSeries.valuation_le_of_hasSum h _ fun j ↦ ?_
  rw [NNt, map_div₀, map_mul, map_mul, V61.v_sign_pow, one_mul, hB.v_poch, div_one, hB.v_pow]
  calc exp (-(d * (((j + 1) ^ 2 + i * (j + 1) : ℕ) : ℤ))) * Valued.v (wS Q 1 (j + 1))
      ≤ exp (-(d * (((j + 1) ^ 2 + i * (j + 1) : ℕ) : ℤ))) * exp (d * ((j + 1).choose 2 : ℕ)) :=
        mul_le_mul_right (v_wS hB (Or.inl rfl) _) _
    _ = exp (-(d * (((j + 1) ^ 2 + i * (j + 1) : ℕ) : ℤ)) + d * ((j + 1).choose 2 : ℕ)) :=
        (exp_add _ _).symm
    _ ≤ _ := by
        rw [exp_le_exp]
        have h1 := choose_two_cast (j + 1)
        push_cast at h1 ⊢
        have key : (0 : ℤ) ≤ ((j : ℤ) + 1) ^ 2 + i * ((j : ℤ) + 1) -
            (((j + 1).choose 2 : ℕ) : ℤ) - (i + 1) := by nlinarith
        nlinarith [mul_nonneg hB.1.le key]

/-- `Z = Σ_{i≥0} Q^{i(i+1)/2}Ψ_i/(Q;Q)_i = 0`. -/
theorem hasSum_Z (hB : IsBase Q d) :
    HasSum (fun i ↦ Q ^ ((i + 1).choose 2) * PsiV Q i / (Q; Q)_i) 0 := by
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ Q ^ ((x.1 + 1).choose 2) / (Q; Q)_x.1 *
    NNt Q x.1 (fun j ↦ wS Q (-1) (j + x.1)) x.2 with hF
  have hvF : ∀ x : ℕ × ℕ, Valued.v (F x) ≤ exp (-(d * (x.1 + x.2))) := fun x ↦ by
    rw [hF]
    dsimp only
    rw [map_mul, map_div₀, hB.v_poch, div_one, hB.v_pow, NNt, map_div₀, map_mul, map_mul,
      V61.v_sign_pow, one_mul, hB.v_poch, div_one, hB.v_pow]
    calc exp (-(d * (((x.1 + 1).choose 2 : ℕ) : ℤ))) *
          (exp (-(d * ((x.2 ^ 2 + x.1 * x.2 : ℕ) : ℤ))) * Valued.v (wS Q (-1) (x.2 + x.1)))
        ≤ exp (-(d * (((x.1 + 1).choose 2 : ℕ) : ℤ))) *
          (exp (-(d * ((x.2 ^ 2 + x.1 * x.2 : ℕ) : ℤ))) * exp (d * ((x.2 + x.1).choose 2 : ℕ))) :=
          mul_le_mul_right (mul_le_mul_right (v_wS hB (Or.inr rfl) _) _) _
      _ = exp (-(d * (((x.1 + 1).choose 2 : ℕ) : ℤ)) +
          (-(d * ((x.2 ^ 2 + x.1 * x.2 : ℕ) : ℤ)) + d * ((x.2 + x.1).choose 2 : ℕ))) := by
          rw [exp_add, exp_add]
      _ ≤ _ := by
          rw [exp_le_exp]
          have h1 := choose_two_cast (x.2 + x.1)
          have h2 := choose_two_cast (x.1 + 1)
          have h3 := choose_two_cast x.2
          have h4 : (0 : ℤ) ≤ (x.2.choose 2 : ℕ) := by positivity
          push_cast at h1 h2 ⊢
          have key : (0 : ℤ) ≤ (((x.1 + 1).choose 2 : ℕ) : ℤ) + (x.2 ^ 2 + x.1 * x.2) -
              (((x.2 + x.1).choose 2 : ℕ) : ℤ) - (x.1 + x.2) := by nlinarith
          nlinarith [mul_nonneg hB.1.le key]
  have hD : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    refine (hvF x).trans (exp_le_exp.mpr ?_)
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    nlinarith [hB.1]
  have hrow : ∀ i : ℕ, HasSum (fun j ↦ F (i, j)) (Q ^ ((i + 1).choose 2) * PsiV Q i / (Q; Q)_i) :=
    fun i ↦ by
      have := (hasSum_NN hB (growth_wS hB (Or.inr rfl) i i le_rfl)).mul_left
        (Q ^ ((i + 1).choose 2) / (Q; Q)_i)
      rw [hF]
      convert this using 1
      rw [PsiV]; ring
  have h1 := hD.hasSum.prod_fiberwise hrow
  have hanti : ∀ s : ℕ, ∑ x ∈ antidiagonal s, F x = 0 := by
    intro s
    have hc : ∀ j ∈ range (s + 1), F (s - j, j) = Q ^ ((s + 1).choose 2) * wS Q (-1) s /
        (Q; Q)_s * (qChoose Q s j * (-1) ^ j * Q ^ j.choose 2) := by
      intro j hj
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      obtain ⟨k, rfl⟩ : ∃ k, s = k + j := ⟨s - j, by omega⟩
      rw [show k + j - j = k by omega, qChoose_eq_div (fun m ↦ hB.poch_ne_zero m) hjs,
        show k + j - j = k by omega]
      have he : Q ^ ((k + 1).choose 2) * Q ^ (j ^ 2 + k * j) =
          Q ^ ((k + j + 1).choose 2) * Q ^ j.choose 2 := by
        rw [← pow_add, ← pow_add]
        congr 1
        have h1 := choose_two_cast (k + 1)
        have h2 := choose_two_cast (k + j + 1)
        have h3 := choose_two_cast j
        have : (((k + 1).choose 2 + (j ^ 2 + k * j) : ℕ) : ℤ) =
            (((k + j + 1).choose 2 + j.choose 2 : ℕ) : ℤ) := by
          push_cast at h1 h2 ⊢; nlinarith
        exact_mod_cast this
      have := hB.poch_ne_zero k
      have := hB.poch_ne_zero j
      have := hB.poch_ne_zero (k + j)
      simp only [hF, NNt]
      rw [show j + k = k + j by ring]
      calc _ = (-1 : K⸨X⸩) ^ j * (Q ^ ((k + 1).choose 2) * Q ^ (j ^ 2 + k * j)) *
            wS Q (-1) (k + j) / ((Q; Q)_k * (Q; Q)_j) := by ring
        _ = _ := by rw [he]; field_simp
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Prod.swap_prod_mk]
    rw [sum_congr rfl hc, ← mul_sum]
    have hq := qPochhammer_eq_sum_qChoose (a := (1 : K⸨X⸩)) (q := Q) (n := s)
    simp only [mul_assoc] at hq ⊢
    rcases s with _ | s
    · simp [wS]
    · rw [← hq]
      simp [qPochhammer_succ]
  have h2 := HasSum.sigma
    (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun s ↦ Finset.hasSum (antidiagonal s) fun x ↦ F x
  simp only [hanti] at h2
  rw [← (hasSum_zero.unique h2)] at h1
  exact h1

/-- `Σ_{i≥0} (−1)ⁱΥ′_{i+1} = 𝒮`. -/
theorem hasSum_SS (hB : IsBase Q d) : HasSum (fun i ↦ (-1) ^ i * UpsP Q (i + 1)) (SS Q) :=
  hasSum_alt_NN hB (by simp [wS]) (v_wS hB (Or.inl rfl))

/-- **Lemma P38 (iii)**, third Casoratian: `Υ₀Ψ₁ − Υ₁Ψ₀ = 2(−Q;Q)∞·𝒮`. -/
theorem casoratian_Ups_Psi (hB : IsBase Q d) :
    UpsV Q 0 * PsiV Q 1 - UpsV Q 1 * PsiV Q 0 = 2 * (-Q; Q)_∞ * SS Q := by
  set M := ((-Q; Q)_∞ : K⸨X⸩)
  set P := ((Q; Q)_∞ : K⸨X⸩)
  set z := fun i : ℕ ↦ Q ^ ((i + 1).choose 2) * PsiV Q i / (Q; Q)_i with hz
  have hfin := casoratian_finite Q (UpsP Q) (PsiV Q) (fun i ↦ -Q ^ (i + 1) * (Q ^ (i + 2); Q)_∞)
    (fun i ↦ -2 * (-1) ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * M)
    (fun i ↦ L_UpsP hB i) (fun i ↦ L_Psi hB i)
  have hs : ∀ i, Q ^ ((i + 1).choose 2) * (-Q ^ (i + 1) * (Q ^ (i + 2); Q)_∞ * PsiV Q (i + 1) -
      -2 * (-1) ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * M * UpsP Q (i + 1)) =
      -P * z (i + 1) + 2 * M * ((-1) ^ i * UpsP Q (i + 1)) := fun i ↦ by
    have hc := zpow_cancel hB i
    have hP : P = (Q; Q)_(i + 1) * (Q ^ (i + 2); Q)_∞ := by
      change (Q; Q)_∞ = _
      rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (i + 1) hB.isTopNil,
        show Q * Q ^ (i + 1) = Q ^ (i + 2) by ring]
    have hne := hB.poch_ne_zero (i + 1)
    have hz1 : z (i + 1) =
        Q ^ ((i + 1).choose 2) * Q ^ (i + 1) * PsiV Q (i + 1) / (Q; Q)_(i + 1) := by
      rw [hz]; dsimp only; rw [choose_two_succ (i + 1), pow_add]
    rw [hz1, hP]
    field_simp
    linear_combination (2 * (-1) ^ i * M * UpsP Q (i + 1)) * hc
  have hZ := hasSum_Z hB
  have hS := hasSum_SS hB
  have e0 := UpsP_zero (Q := Q)
  have e1 := UpsP_one hB
  rw [← sub_eq_zero]
  refine eq_zero_of_v hB (-1) fun J ↦ ?_
  have h := hfin (J + 1)
  simp only [hs, sum_add_distrib, ← mul_sum] at h
  rw [e0, e1] at h
  -- the tails
  have hZt := (hasSum_nat_add_iff' (J + 2)).mpr hZ
  have hSt := (hasSum_nat_add_iff' (J + 1)).mpr hS
  have hzs : ∑ i ∈ range (J + 1), z (i + 1) = ∑ i ∈ range (J + 2), z i - PsiV Q 0 := by
    rw [sum_range_succ' z (J + 1)]
    simp [hz]
  rw [hzs] at h
  have hvz : Valued.v (0 - ∑ i ∈ range (J + 2), z i) ≤ exp (-(d * ((J : ℤ) - -1))) := by
    refine LaurentSeries.valuation_le_of_hasSum hZt _ fun k ↦ ?_
    have hl := v_lim_le hB (Or.inr rfl) (k + J + 1)
    have e : z (k + (J + 2)) = Q ^ (k + J + 2) *
        (Q ^ ((k + J + 1 + 1).choose 2) * PsiV Q (k + J + 1 + 1)) / (Q; Q)_(k + J + 2) := by
      simp only [hz]
      rw [show k + (J + 2) = k + J + 2 by ring, show k + J + 1 + 1 = k + J + 2 by ring,
        choose_two_succ (k + J + 2), pow_add]
      ring
    change Valued.v (z (k + (J + 2))) ≤ _
    rw [e, map_div₀, hB.v_poch, div_one, map_mul, hB.v_pow]
    exact (mul_le_of_le_one_right' hl).trans (hB.exp_le (by push_cast; linarith))
  have hvs : Valued.v (SS Q - ∑ i ∈ range (J + 1), (-1) ^ i * UpsP Q (i + 1)) ≤
      exp (-(d * ((J : ℤ) - -1))) :=
    LaurentSeries.valuation_le_of_hasSum hSt _ fun k ↦ v_mul_le (by simp)
      ((v_UpsP hB _).trans (hB.exp_le (by push_cast; linarith)))
  have hA := v_lim_le hB (Or.inr rfl) (J + 1)
  have hB' := v_lim_le hB (Or.inr rfl) J
  have e : UpsV Q 0 * PsiV Q 1 - UpsV Q 1 * PsiV Q 0 - 2 * M * SS Q =
      (UpsV Q 0 * PsiV Q 1 - (UpsV Q 1 - P) * PsiV Q 0) - P * PsiV Q 0 - 2 * M * SS Q := by ring
  rw [e, h]
  have e2 : -P * (∑ i ∈ range (J + 2), z i - PsiV Q 0) +
      2 * M * ∑ i ∈ range (J + 1), (-1) ^ i * UpsP Q (i + 1) +
      Q ^ ((J + 1 + 1).choose 2) * (UpsP Q (J + 1) * PsiV Q (J + 1 + 1) -
        UpsP Q (J + 1 + 1) * PsiV Q (J + 1)) - P * PsiV Q 0 - 2 * M * SS Q =
      P * (0 - ∑ i ∈ range (J + 2), z i) +
      (-(2 * M) * (SS Q - ∑ i ∈ range (J + 1), (-1) ^ i * UpsP Q (i + 1)) +
      (UpsP Q (J + 1) * (Q ^ ((J + 1 + 1).choose 2) * PsiV Q (J + 1 + 1)) -
        UpsP Q (J + 1 + 1) * (Q ^ (J + 1) * (Q ^ ((J + 1).choose 2) * PsiV Q (J + 1))))) := by
    rw [choose_two_succ (J + 1), pow_add]; ring
  rw [e2]
  have h2M : Valued.v (-(2 * M)) ≤ 1 := by
    rw [Valuation.map_neg]; exact v_mul_le V61.v_two_le (v_M_le hB)
  have hU1 := (v_UpsP hB (J + 1)).trans (hB.exp_le (by push_cast; linarith) :
    exp (-(d * (((J + 1 : ℕ) : ℤ) + 1))) ≤ exp (-(d * ((J : ℤ) - -1))))
  have hU2 := (v_UpsP hB (J + 1 + 1)).trans (hB.exp_le (by push_cast; linarith) :
    exp (-(d * (((J + 1 + 1 : ℕ) : ℤ) + 1))) ≤ exp (-(d * ((J : ℤ) - -1))))
  refine v_add_le (v_mul_le (v_P_le hB) hvz) (v_add_le (v_mul_le h2M hvs) (v_sub_le ?_ ?_))
  · rw [mul_comm]; exact v_mul_le hA hU1
  · rw [mul_comm]
    exact v_mul_le (v_mul_le (hB.v_pow_le_one _) hB') hU2

/-- **Lemma P38** (v73). With `L(Y)_i = Y_i − Y_{i+1} + Q^{i+1}Y_{i+2}`:
(i) `L(ν) = 0`, `L(Υ) = 0`, `L(Ψ)_i = σ_i = −2(−1)ⁱQ^{−i(i+1)/2}(−Q;Q)∞`;
(ii) `ν_I → 1`, `Q^{I(I−1)/2}Υ_I → (Q;Q)∞`, `Q^{I(I−1)/2}Ψ_I = (−1)^{I−1}(−Q;Q)∞ + o(1)`,
stated as the bounds `v(ν_I − 1) ≤ exp(−d(I+1))` and, at `I + 1`,
`v(Q^{I(I+1)/2}Υ_{I+1} − (Q;Q)∞) ≤ exp(−dI)`, `v(Q^{I(I+1)/2}Ψ_{I+1} − (−1)^I(−Q;Q)∞) ≤ exp(−dI)`;
(iii) `ν₀Υ₁ − ν₁Υ₀ = (Q;Q)∞`, `ν₀Ψ₁ − ν₁Ψ₀ = (−Q;Q)∞(1 + 2Λ)`, `Υ₀Ψ₁ − Υ₁Ψ₀ = 2(−Q;Q)∞𝒮`.

Scope: Laurent series over a field `K` (`X`-adic topology) in a base `Q` with `v(Q) = exp(−d)`,
`d > 0` (`IsBase`; `Q = pp⁴` of v72 is one); `ν_i = N_i[1]`, `Υ_i = UpsV`, `Ψ_i = PsiV` with
`α_{n−1} = wS (−1) n`, `β_{n−1} = wS 1 n`; the limits of (ii) are given as explicit
`X`-adic error bounds (they imply the limits); no hypotheses beyond the addendum's; the analytic
statement for complex `|Q| < 1` (with its `O(n|Q|ⁿ)` estimates) is not formalised.

[formalises: v73 Lemma P38] -/
theorem lemmaP38 (hB : IsBase Q d) :
    (∀ i, NN Q i (fun _ ↦ 1) - NN Q (i + 1) (fun _ ↦ 1) + Q ^ (i + 1) * NN Q (i + 2) (fun _ ↦ 1) = 0
      ∧ UpsV Q i - UpsV Q (i + 1) + Q ^ (i + 1) * UpsV Q (i + 2) = 0
      ∧ PsiV Q i - PsiV Q (i + 1) + Q ^ (i + 1) * PsiV Q (i + 2) =
          -2 * (-1) ^ i * Q ^ (-(((i + 1).choose 2 : ℕ) : ℤ)) * (-Q; Q)_∞) ∧
    (∀ I : ℕ, Valued.v (NN Q I (fun _ ↦ 1) - 1) ≤ exp (-(d * (I + 1)))
      ∧ Valued.v (Q ^ ((I + 1).choose 2) * UpsV Q (I + 1) - (Q; Q)_∞) ≤ exp (-(d * I))
      ∧ Valued.v (Q ^ ((I + 1).choose 2) * PsiV Q (I + 1) - (-1) ^ I * (-Q; Q)_∞) ≤
          exp (-(d * I))) ∧
    NN Q 0 (fun _ ↦ 1) * UpsV Q 1 - NN Q 1 (fun _ ↦ 1) * UpsV Q 0 = (Q; Q)_∞ ∧
    NN Q 0 (fun _ ↦ 1) * PsiV Q 1 - NN Q 1 (fun _ ↦ 1) * PsiV Q 0 =
      (-Q; Q)_∞ * (1 + 2 * Lam Q) ∧
    UpsV Q 0 * PsiV Q 1 - UpsV Q 1 * PsiV Q 0 = 2 * (-Q; Q)_∞ * SS Q := by
  refine ⟨fun i ↦ ⟨L_nu hB i, L_Ups hB i, L_Psi hB i⟩, fun I ↦ ⟨v_nu_sub_one hB I, ?_, ?_⟩,
    casoratian_nu_Ups hB, casoratian_nu_Psi hB, casoratian_Ups_Psi hB⟩
  · have := v_lim_wS hB (Or.inl rfl) I
    simp only [one_pow, one_mul] at this
    exact this
  · have := v_lim_wS hB (Or.inr rfl) I
    rw [neg_one_mul] at this
    exact this

/-- The limits of Lemma P38 (ii) as limits in the `X`-adic topology. -/
theorem lemmaP38_ii_tendsto (hB : IsBase Q d) :
    Tendsto (fun I ↦ NN Q I (fun _ ↦ 1)) atTop (nhds 1) ∧
    Tendsto (fun I ↦ Q ^ (I.choose 2) * UpsV Q I) atTop (nhds ((Q; Q)_∞)) ∧
    Tendsto (fun I ↦ Q ^ (I.choose 2) * PsiV Q I + (-1) ^ I * (-Q; Q)_∞) atTop (nhds 0) := by
  have hlim : ∀ f : ℕ → K⸨X⸩, (∀ I, Valued.v (f I) ≤ exp (-(d * I))) →
      Tendsto f atTop (nhds 0) := fun f hf ↦ by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop D.toNat] with I hI
    refine (hf I).trans (exp_le_exp.mpr ?_)
    have h1 := Int.self_le_toNat D
    have h2 : ((D.toNat : ℕ) : ℤ) ≤ I := by exact_mod_cast hI
    nlinarith [hB.1]
  refine ⟨?_, ?_, ?_⟩
  · have := hlim (fun I ↦ NN Q I (fun _ ↦ 1) - 1) fun I ↦ (v_nu_sub_one hB I).trans
      (hB.exp_le (by linarith))
    simpa using this.add_const 1
  · rw [← tendsto_add_atTop_iff_nat 1]
    have := hlim (fun I ↦ Q ^ ((I + 1).choose 2) * UpsV Q (I + 1) - (Q; Q)_∞) fun I ↦ by
      have := v_lim_wS hB (Or.inl rfl) I
      simp only [one_pow, one_mul] at this
      exact this
    simpa using this.add_const ((Q; Q)_∞)
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine hlim _ fun I ↦ ?_
    have := v_lim_wS hB (Or.inr rfl) I
    rw [neg_one_mul] at this
    convert this using 2
    rw [pow_succ]; simp [PsiV]; ring

end MockTheta.V73
