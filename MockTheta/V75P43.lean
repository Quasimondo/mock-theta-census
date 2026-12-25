module

public import MockTheta.Theorem31
public import QSeries.Identities.Theta
public import QSeries.Identities.QPochhammerSplit
public import MockTheta.ForMathlib.ValuedStrong
import Mathlib.Tactic

/-!
# v75 Lemma P43: the bilateral sum of the pair

In `K⸨X⸩` with `p = r^{1/2} = X`, `r = p²` (the setting of `MockTheta/Theorem31.lean`) and
`i ∈ K` with `i² = −1`: the bilateral sum `𝒰(z) = Σ_{n∈ℤ} zⁿ r^{n(n+1)} (−r; r²)_n` (with
`(−r; r²)_{−m} = r^{m²}/(−r; r²)_m`) satisfies `𝒰(−1) = ϑ̂·A₁` and `𝒰(−r²) = −ϑ̂·A₂/r`, where
`ϑ̂ = (r; r²)∞(r⁴; r⁴)∞/(−r; r²)∞ = (r²; r²)∞/(−r; r²)²∞`.

The proof follows v75: the recurrence `𝒰_j + r^{2j+2}𝒰_{j+1} + r^{2j+3}𝒰_{j+2} = 0` for
`𝒰_j = 𝒰(−r^{2j})`; the solutions `(∓i)ʲ r^{−j(j+1)/2} G(±i rʲ)` with Casoratian `2i`
(Theorem 31 (b)); the constants from the `X`-adic limits of `r^{j(j+1)/2}𝒰_j` as `j → ∞`
(Jacobi's triple product for `ϑ`).
-/

open Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V75

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-! ### Valuations -/

lemma ve_rr_ne : (rr : K⸨X⸩) ≠ 0 := pow_ne_zero 2 pp_ne_zero

lemma ve_v_rr_zpow (z : ℤ) : Valued.v ((rr : K⸨X⸩) ^ z) = exp (-(2 * z)) := by
  rw [rr, ← zpow_natCast, ← zpow_mul, map_zpow₀, v_pp, ← exp_zsmul]
  congr 1; simp

lemma ve_v_rr_pow (k : ℕ) : Valued.v ((rr : K⸨X⸩) ^ k) = exp (-(2 * (k : ℤ))) := by
  rw [← zpow_natCast, ve_v_rr_zpow]

lemma ve_v_rr_lt : Valued.v (rr : K⸨X⸩) < 1 := by
  have := ve_v_rr_pow (K := K) 1
  rw [pow_one] at this
  rw [this, ← exp_zero, exp_lt_exp]; norm_num

lemma ve_v_poch (k : ℕ) : Valued.v ((-(rr : K⸨X⸩); (rr : K⸨X⸩) ^ 2)_k) = 1 :=
  valuation_qPochhammer (by rw [Valuation.map_neg]; exact ve_v_rr_lt)
    (by rw [map_pow]; exact pow_le_one₀ zero_le ve_v_rr_lt.le) k

lemma ve_one_add_ne {x : K⸨X⸩} (hx : Valued.v x < 1) : 1 + x ≠ 0 := by
  intro h0
  have : Valued.v (1 + x) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> simp [hx]
  rw [h0, map_zero] at this; exact zero_ne_one this

lemma ve_v_rr_pow_lt {k : ℕ} (hk : 0 < k) : Valued.v ((rr : K⸨X⸩) ^ k) < 1 := by
  rw [map_pow]; exact pow_lt_one₀ zero_le ve_v_rr_lt hk.ne'

lemma ve_poch_ne (k : ℕ) : ((-rr : K⸨X⸩); rr ^ 2)_k ≠ 0 := fun h ↦ by
  simpa [h] using ve_v_poch (K := K) k

/-- A family over any index type with `v(f x) ≤ e^{−E(x)}`, `E → ∞` cofinitely, is summable. -/
lemma ve_summable {ι : Type*} {f : ι → K⸨X⸩} (E : ι → ℤ) (hE : Tendsto E cofinite atTop)
    (h : ∀ x, Valued.v (f x) ≤ exp (-E x)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [hE.eventually_ge_atTop D] with x hx
  exact (h x).trans (exp_le_exp.mpr (by omega))

/-- The ultrametric bound for a convergent sum over any index type. -/
lemma ve_v_le_of_hasSum {ι : Type*} {f : ι → K⸨X⸩} {s : K⸨X⸩} (hf : HasSum f s) (a : ℤ)
    (h : ∀ x, Valued.v (f x) ≤ exp a) : Valued.v s ≤ exp a := by
  have hy : Valued.v (HahnSeries.single (-a) (1 : K) : K⸨X⸩) = exp a := by
    simpa using LaurentSeries.valuation_single_zpow K (-a)
  have hC := Valued.isClosed_closedBall (Γ₀ := ℤᵐ⁰) K⸨X⸩
    (Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩))
  have hmem : ∀ S : Finset ι, ∑ i ∈ S, f i ∈
      {x : K⸨X⸩ | Valued.v.restrict x ≤
        Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩)} := by
    intro S
    rw [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy]
    exact Valuation.map_sum_le _ fun i _ ↦ h i
  have := hC.mem_of_tendsto hf (Eventually.of_forall hmem)
  rwa [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy] at this

lemma ve_tendsto_int {E : ℤ → ℤ} (C : ℤ) (h : ∀ n, |n| - C ≤ E n) :
    Tendsto E cofinite atTop := by
  rw [tendsto_atTop]
  intro D
  filter_upwards [(Set.finite_Icc (-(D + C)) (D + C)).eventually_cofinite_notMem] with n hn
  simp only [Set.mem_Icc, not_and_or, not_le] at hn
  have : D + C < |n| := lt_abs.mpr (by omega)
  linarith [h n]

/-! ### The bilateral sum -/

/-- `(−r; r²)_n` for `n ∈ ℤ`: `(−r; r²)_{−m} = r^{m²}/(−r; r²)_m`. -/
noncomputable def ve_P (n : ℤ) : K⸨X⸩ :=
  if 0 ≤ n then (-rr; (rr : K⸨X⸩) ^ 2)_n.toNat
  else rr ^ (n.natAbs ^ 2) / (-rr; (rr : K⸨X⸩) ^ 2)_n.natAbs

lemma ve_P_nat (k : ℕ) : ve_P (k : ℤ) = (-rr; (rr : K⸨X⸩) ^ 2)_k := by simp [ve_P]

lemma ve_P_neg (m : ℕ) (hm : 0 < m) :
    ve_P (-(m : ℤ)) = (rr : K⸨X⸩) ^ (m ^ 2) / (-rr; (rr : K⸨X⸩) ^ 2)_m := by
  simp only [ve_P, show ¬ (0 : ℤ) ≤ -(m : ℤ) by omega, ↓reduceIte, Int.natAbs_neg,
    Int.natAbs_natCast]

/-- `(−r; r²)_n = (−r; r²)_{n−1}(1 + r^{2n−1})` for all `n ∈ ℤ`. -/
lemma ve_P_rec (n : ℤ) :
    ve_P n = ve_P (n - 1) * (1 + (rr : K⸨X⸩) ^ (2 * n - 1)) := by
  have hr := ve_rr_ne (K := K)
  rcases lt_trichotomy n 0 with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have hs : (-(rr : K⸨X⸩); (rr : K⸨X⸩) ^ 2)_(m + 2) =
        (-rr; (rr : K⸨X⸩) ^ 2)_(m + 1) * (1 + rr ^ (2 * m + 3)) := by
      rw [qPochhammer_succ']; ring
    rw [show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by push_cast; ring,
      ve_P_neg _ (by omega), ve_P_neg _ (by omega), hs,
      show (2 : ℤ) * -((m + 1 : ℕ) : ℤ) - 1 = -((2 * m + 3 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
    have := ve_poch_ne (K := K) (m + 1)
    have h1 := ve_one_add_ne (ve_v_rr_pow_lt (K := K) (k := 2 * m + 3) (by omega))
    have hp : (rr : K⸨X⸩) ^ (2 * m + 3) ≠ 0 := pow_ne_zero _ hr
    field_simp
    rw [show (m + 2) ^ 2 = (m + 1) ^ 2 + (2 * m + 3) by ring, pow_add]
    ring
  · rw [show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, ve_P_neg 1 one_pos]
    simp only [ve_P, le_refl, ↓reduceIte, Int.toNat_zero, qPochhammer_zero]
    rw [show (2 : ℤ) * 0 - 1 = -1 by norm_num, zpow_neg_one]
    simp only [qPochhammer, Finset.range_one, Finset.prod_singleton, pow_zero, mul_one, one_pow]
    have : (1 : K⸨X⸩) - -rr ≠ 0 := by
      rw [sub_neg_eq_add]; exact ve_one_add_ne ve_v_rr_lt
    field_simp
    ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, ve_P_nat, ve_P_nat,
      qPochhammer_succ', show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) - 1 = ((2 * k + 1 : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast]
    ring

/-- `𝒰(z) = Σ_{n∈ℤ} zⁿ r^{n(n+1)} (−r; r²)_n`. -/
noncomputable def ve_bU (z : K⸨X⸩) : K⸨X⸩ := ∑' n : ℤ, z ^ n * rr ^ (n * (n + 1)) * ve_P n

/-- The terms of `𝒰_j = 𝒰(−r^{2j})`: `(−1)ⁿ r^{2jn + n(n+1)} (−r; r²)_n`. -/
noncomputable def ve_t (j : ℤ) (n : ℤ) : K⸨X⸩ :=
  (-1) ^ n * (rr : K⸨X⸩) ^ (2 * j * n + n * (n + 1)) * ve_P n

lemma ve_t_eq (j n : ℤ) :
    (-(rr : K⸨X⸩) ^ (2 * j)) ^ n * rr ^ (n * (n + 1)) * ve_P n = ve_t j n := by
  rw [ve_t, neg_eq_neg_one_mul, mul_zpow, ← zpow_mul, mul_assoc ((-1) ^ n),
    ← zpow_add₀ ve_rr_ne]

lemma ve_v_P (n : ℤ) :
    Valued.v (ve_P n : K⸨X⸩) ≤ exp (-(if n < 0 then 2 * n ^ 2 else 0)) := by
  rcases lt_or_ge n 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [ve_P_neg m (by omega), map_div₀, ve_v_poch, div_one, ve_v_rr_pow, exp_le_exp]
    split_ifs <;> push_cast <;> nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, by omega⟩
    rw [ve_P_nat, ve_v_poch, ← exp_zero, exp_le_exp]
    split_ifs <;> omega

lemma ve_v_t (j n : ℤ) : Valued.v (ve_t j n : K⸨X⸩) ≤
    exp (-(2 * (2 * j * n + n * (n + 1)) + (if n < 0 then 2 * n ^ 2 else 0))) := by
  rw [ve_t, map_mul, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul,
    ve_v_rr_zpow, neg_add, exp_add]
  gcongr
  exact ve_v_P n

lemma ve_summable_t (j : ℤ) : Summable (ve_t j : ℤ → K⸨X⸩) := by
  refine ve_summable _ (ve_tendsto_int (4 * (|j| + 1) ^ 2) fun n ↦ ?_) (ve_v_t j)
  rcases lt_or_ge n 0 with h | h
  · rw [abs_of_neg h]; simp only [h, ↓reduceIte]
    rcases abs_cases j with ⟨hj, _⟩ | ⟨hj, _⟩ <;> rw [hj] <;>
      nlinarith [sq_nonneg (n + 2 * j), sq_nonneg (2 * n + j + 1), sq_nonneg (2 * n - j - 1)]
  · rw [abs_of_nonneg h]; simp only [show ¬ n < 0 by omega, ↓reduceIte]
    rcases abs_cases j with ⟨hj, _⟩ | ⟨hj, _⟩ <;> rw [hj] <;>
      nlinarith [sq_nonneg (n + 2 * j), sq_nonneg (n - 2 * j)]

/-- `𝒰_j`, as a sum over `ℤ`. -/
noncomputable def ve_U (j : ℤ) : K⸨X⸩ := ∑' n : ℤ, ve_t j n

lemma ve_bU_eq (j : ℤ) : ve_bU (-(rr : K⸨X⸩) ^ (2 * j)) = ve_U j := by
  simp only [ve_bU, ve_U, ve_t_eq]

lemma ve_t_rec (j n : ℤ) : (ve_t j n : K⸨X⸩) =
    -(rr ^ (2 * j + 2) * ve_t (j + 1) (n - 1)) - rr ^ (2 * j + 3) * ve_t (j + 2) (n - 1) := by
  have hr := ve_rr_ne (K := K)
  have e1 := zpow_add₀ hr (2 * j + 2) (2 * (j + 1) * (n - 1) + (n - 1) * (n - 1 + 1))
  have e2 := zpow_add₀ hr (2 * j + 3) (2 * (j + 2) * (n - 1) + (n - 1) * (n - 1 + 1))
  have e3 := zpow_add₀ hr (2 * j * n + n * (n + 1)) (2 * n - 1)
  rw [show 2 * j + 2 + (2 * (j + 1) * (n - 1) + (n - 1) * (n - 1 + 1)) =
    2 * j * n + n * (n + 1) by ring] at e1
  rw [show 2 * j + 3 + (2 * (j + 2) * (n - 1) + (n - 1) * (n - 1 + 1)) =
    2 * j * n + n * (n + 1) + (2 * n - 1) by ring] at e2
  have s1 : (-1 : K⸨X⸩) ^ (n - 1) = -(-1) ^ n := by
    rw [zpow_sub_one₀ (by norm_num), inv_neg_one, mul_neg_one]
  simp only [ve_t]
  rw [ve_P_rec n, s1]
  linear_combination ((-1 : K⸨X⸩) ^ n * ve_P (n - 1)) * (e1 - e3 + e2)

/-- **Step 1**: `𝒰_j + r^{2j+2}𝒰_{j+1} + r^{2j+3}𝒰_{j+2} = 0`. -/
lemma ve_U_rec (j : ℤ) : (ve_U j : K⸨X⸩) + rr ^ (2 * j + 2) * ve_U (j + 1) +
    rr ^ (2 * j + 3) * ve_U (j + 2) = 0 := by
  have h1 := (ve_summable_t (K := K) (j + 1)).hasSum
  have h2 := (ve_summable_t (K := K) (j + 2)).hasSum
  rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at h1 h2
  have h := ((h1.mul_left (rr ^ (2 * j + 2))).neg.sub (h2.mul_left (rr ^ (2 * j + 3))))
  have h0 := (ve_summable_t (K := K) j).hasSum
  have := h0.unique (h.congr_fun fun n ↦ by
    simp only [comp_apply, Equiv.subRight_apply]; exact ve_t_rec j n)
  rw [ve_U, ve_U, ve_U, this]
  ring

/-! ### The scaled recurrence and its solutions -/

/-- `r^{j(j+1)/2}·𝒰_j`. -/
noncomputable def ve_s (j : ℕ) : K⸨X⸩ := rr ^ ((j + 1).choose 2) * ve_U (j : ℤ)

/-- The recurrence of the scaled sequences: `y_{j+2} = −y_j − r^{j+1} y_{j+1}`. -/
def ve_Rec (y : ℕ → K⸨X⸩) : Prop := ∀ j, y (j + 2) = -y j - rr ^ (j + 1) * y (j + 1)

lemma ve_choose_succ (j : ℕ) : (j + 2).choose 2 = (j + 1).choose 2 + (j + 1) := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

lemma ve_s_rec : ve_Rec (ve_s (K := K)) := by
  intro j
  have h := ve_U_rec (K := K) (j : ℤ)
  rw [show 2 * (j : ℤ) + 2 = ((2 * j + 2 : ℕ) : ℤ) by push_cast; ring,
    show 2 * (j : ℤ) + 3 = ((2 * j + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zpow_natCast] at h
  have t1 : (j + 1 + 1).choose 2 = (j + 1).choose 2 + (j + 1) := ve_choose_succ j
  have t2 : (j + 2 + 1).choose 2 = (j + 1).choose 2 + (2 * j + 3) := by
    have := ve_choose_succ (j + 1)
    rw [show j + 1 + 2 = j + 2 + 1 by ring] at this
    omega
  simp only [ve_s]
  push_cast
  rw [t1, t2]
  linear_combination rr ^ ((j + 1).choose 2) * h

lemma ve_rec_unique {a b : ℕ → K⸨X⸩} (ha : ve_Rec a) (hb : ve_Rec b) (h0 : a 0 = b 0)
    (h1 : a 1 = b 1) (j : ℕ) : a j = b j := by
  have : ∀ j, a j = b j ∧ a (j + 1) = b (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih => exact ⟨ih.2, by rw [ha, hb, ih.1, ih.2]⟩
  exact (this j).1

lemma ve_rec_comb {a b : ℕ → K⸨X⸩} (ha : ve_Rec a) (hb : ve_Rec b) (α β : K⸨X⸩) :
    ve_Rec (fun j ↦ α * a j + β * b j) := by
  intro j; simp only [ha j, hb j]; ring

lemma ve_mem_C_mul (c : K) (j : ℕ) : HahnSeries.C c * (rr : K⸨X⸩) ^ j ∈ intLS K :=
  mul_mem (C_mem c) (pow_mem rr_mem j)

/-- `G(x) = G(xr²) + x·r·G(xr)`. -/
lemma ve_G_rec {x : K⸨X⸩} (hx : x ∈ intLS K) :
    G x = G (x * rr ^ 2) + x * rr * G (x * rr) := by
  have hA := (summable_G hx).hasSum
  have hB := (summable_G (mul_mem hx (pow_mem rr_mem 2))).hasSum
  have hC := ((summable_G (mul_mem hx rr_mem)).hasSum).mul_left (x * rr)
  have hD : HasSum (fun m : ℕ ↦ x ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m -
      (x * rr ^ 2) ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m)
      (x * rr * G (x * rr)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, sub_self, sub_zero]
    refine hC.congr_fun fun m ↦ ?_
    have hm := qPoch_ne_zero (K := K) m
    rw [show ((rr : K⸨X⸩) ^ 2; rr ^ 2)_m = (pp ^ 4; pp ^ 4)_m by rw [rr_sq]] at *
    rw [qPochhammer_succ', ve_choose_succ m, rr_sq]
    have hm' : (1 : K⸨X⸩) - pp ^ 4 * (pp ^ 4) ^ m ≠ 0 := by
      have := v_one_sub (K := K) (k := 4 * (m + 1)) (by omega)
      intro h0
      rw [show (pp : K⸨X⸩) ^ 4 * (pp ^ 4) ^ m = pp ^ (4 * (m + 1)) by ring] at h0
      rw [h0, map_zero] at this
      exact zero_ne_one this
    simp only [rr]
    field_simp
    ring
  have := (hA.sub hB).unique hD
  simp only [G] at this ⊢
  linear_combination this

/-- The solutions `H^c_j = (−c)ʲ G(c rʲ)` for `c² = −1`. -/
noncomputable def ve_H (c : K) (j : ℕ) : K⸨X⸩ :=
  (-HahnSeries.C c) ^ j * G (HahnSeries.C c * rr ^ j)

lemma ve_H_rec {c : K} (hc : c ^ 2 = -1) : ve_Rec (ve_H (K := K) c) := by
  intro j
  have e := ve_G_rec (ve_mem_C_mul (K := K) c j)
  rw [show HahnSeries.C c * (rr : K⸨X⸩) ^ j * rr ^ 2 = HahnSeries.C c * rr ^ (j + 2) by ring,
    show HahnSeries.C c * (rr : K⸨X⸩) ^ j * rr = HahnSeries.C c * rr ^ (j + 1) by ring] at e
  have hc' : (HahnSeries.C c : K⸨X⸩) ^ 2 = -1 := by rw [← map_pow, hc, map_neg, map_one]
  simp only [ve_H]
  rw [e]
  linear_combination ((-HahnSeries.C c : K⸨X⸩) ^ j * G (HahnSeries.C c * rr ^ (j + 2))) * hc'

/-! ### The Casoratian and the coefficients -/

section Cramer

variable {i : K}

lemma ve_Ci_sq (hi : i ^ 2 = -1) : (HahnSeries.C i : K⸨X⸩) ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma ve_negi_sq (hi : i ^ 2 = -1) : (-i) ^ 2 = -1 := by rw [neg_sq, hi]

/-- The Casoratian `H⁺_0 H⁻_1 − H⁺_1 H⁻_0 = 2i` (Theorem 31 (b)). -/
lemma ve_casoratian : ve_H i 0 * ve_H (-i) 1 - ve_H i 1 * ve_H (-i) 0 =
    2 * (HahnSeries.C i : K⸨X⸩) := by
  have h := theorem31_b_general (C_mem (K := K) i)
  simp only [ve_H, pow_zero, pow_one, one_mul, mul_one, map_neg, neg_neg]
  rw [show -HahnSeries.C i * (rr : K⸨X⸩) = -(HahnSeries.C i * rr) by ring]
  linear_combination HahnSeries.C i * h

lemma ve_two_ne (hK : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  intro h
  apply hK
  apply HahnSeries.C_injective (Γ := ℤ)
  rw [map_ofNat, map_zero]
  exact h

lemma ve_Ci_ne (hi : i ^ 2 = -1) : (HahnSeries.C i : K⸨X⸩) ≠ 0 := by
  intro h
  have := ve_Ci_sq hi
  rw [h] at this
  norm_num at this

/-- The coefficients `α`, `β` of `s = α H⁺ + β H⁻`. -/
noncomputable def ve_α (i : K) : K⸨X⸩ :=
  (ve_s 0 * ve_H (-i) 1 - ve_s 1 * ve_H (-i) 0) / (2 * HahnSeries.C i)

noncomputable def ve_β (i : K) : K⸨X⸩ :=
  (ve_H i 0 * ve_s 1 - ve_H i 1 * ve_s 0) / (2 * HahnSeries.C i)

lemma ve_s_eq (hi : i ^ 2 = -1) (hK : (2 : K) ≠ 0) (j : ℕ) :
    ve_s j = ve_α i * ve_H i j + ve_β i * ve_H (-i) j := by
  have hW := ve_casoratian (K := K) (i := i)
  have h2 := ve_two_ne (K := K) hK
  have hc := ve_Ci_ne (K := K) hi
  refine ve_rec_unique ve_s_rec (ve_rec_comb (ve_H_rec hi) (ve_H_rec (ve_negi_sq hi)) _ _)
    ?_ ?_ j <;> simp only [ve_α, ve_β] <;> field_simp <;> linear_combination (-ve_s _) * hW

end Cramer

/-! ### Estimates -/

/-- A limit of elements of valuation at most `exp a` has valuation at most `exp a`. -/
lemma ve_v_le_of_tendsto {f : ℕ → K⸨X⸩} {L : K⸨X⸩} (hf : Tendsto f atTop (nhds L)) (a : ℤ)
    (h : ∀ n, Valued.v (f n) ≤ exp a) : Valued.v L ≤ exp a := by
  have hy : Valued.v (HahnSeries.single (-a) (1 : K) : K⸨X⸩) = exp a := by
    simpa using LaurentSeries.valuation_single_zpow K (-a)
  have hC := Valued.isClosed_closedBall (Γ₀ := ℤᵐ⁰) K⸨X⸩
    (Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩))
  have hmem : ∀ n, f n ∈ {x : K⸨X⸩ | Valued.v.restrict x ≤
        Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩)} := by
    intro n
    rw [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy]
    exact h n
  have := hC.mem_of_tendsto hf (Eventually.of_forall hmem)
  rwa [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy] at this

lemma ve_tn_rr2 : IsTopologicallyNilpotent ((rr : K⸨X⸩) ^ 2) :=
  isTopologicallyNilpotent_of_valuation_le (by rw [ve_v_rr_pow, exp_le_exp]; norm_num)

lemma ve_v_poch_sub (m : ℕ) : ∀ M, m ≤ M → Valued.v ((-(rr : K⸨X⸩); (rr : K⸨X⸩) ^ 2)_M -
    (-rr; (rr : K⸨X⸩) ^ 2)_m) ≤ exp (-(2 * (2 * m + 1 : ℤ))) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [qPochhammer_succ', show (-(rr : K⸨X⸩); rr ^ 2)_M * (1 - -rr * (rr ^ 2) ^ M) -
      (-rr; rr ^ 2)_m = ((-rr; rr ^ 2)_M - (-rr; rr ^ 2)_m) +
        (-rr; rr ^ 2)_M * rr ^ (2 * M + 1) by ring]
    refine Valuation.map_add_le _ ih ?_
    rw [map_mul, ve_v_poch, one_mul, ve_v_rr_pow, exp_le_exp]
    push_cast; omega

/-- `(−r; r²)∞` -/
noncomputable abbrev ve_Pinf : K⸨X⸩ := (-(rr : K⸨X⸩); (rr : K⸨X⸩) ^ 2)_∞

lemma ve_v_Pinf_sub (m : ℕ) : Valued.v ((ve_Pinf : K⸨X⸩) - (-rr; (rr : K⸨X⸩) ^ 2)_m) ≤
    exp (-(2 * (2 * m + 1 : ℤ))) := by
  have ht := ((tendsto_qPochhammer_qPochhammerInf (a := -(rr : K⸨X⸩)) ve_tn_rr2).comp
    (tendsto_add_atTop_nat m)).sub_const ((-rr; (rr : K⸨X⸩) ^ 2)_m)
  exact ve_v_le_of_tendsto ht _ fun n ↦ ve_v_poch_sub m (n + m) (by omega)

lemma ve_v_Pinf : Valued.v (ve_Pinf : K⸨X⸩) = 1 := by
  have h := ve_v_Pinf_sub (K := K) 0
  simp only [qPochhammer_zero] at h
  rw [show (ve_Pinf : K⸨X⸩) = 1 + (ve_Pinf - 1) by ring,
    Valuation.map_add_eq_of_lt_left] <;> simp only [map_one]
  exact h.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)

lemma ve_Pinf_ne : (ve_Pinf : K⸨X⸩) ≠ 0 := fun h ↦ by simpa [h] using ve_v_Pinf (K := K)

/-- `L = 1/(−r; r²)∞`. -/
noncomputable abbrev ve_L : K⸨X⸩ := (ve_Pinf)⁻¹

lemma ve_v_L : Valued.v (ve_L : K⸨X⸩) = 1 := by rw [map_inv₀, ve_v_Pinf, inv_one]

lemma ve_v_D_sub (m : ℕ) : Valued.v (((-rr; (rr : K⸨X⸩) ^ 2)_m)⁻¹ - ve_L) ≤
    exp (-(2 * (2 * m + 1 : ℤ))) := by
  rw [inv_sub_inv (ve_poch_ne m) ve_Pinf_ne, map_div₀, map_mul, ve_v_Pinf, ve_v_poch,
    mul_one, div_one]
  exact ve_v_Pinf_sub m

lemma ve_v_qPoch_rr2 (m : ℕ) : Valued.v ((rr ^ 2 : K⸨X⸩); rr ^ 2)_m = 1 :=
  valuation_qPochhammer (by rw [ve_v_rr_pow, ← exp_zero, exp_lt_exp]; norm_num)
    (by rw [ve_v_rr_pow, ← exp_zero, exp_le_exp]; norm_num) m

/-- `v(G(c rʲ) − 1) ≤ e^{−2(j+1)}`. -/
lemma ve_v_G_sub (c : K) (j : ℕ) :
    Valued.v (G (HahnSeries.C c * (rr : K⸨X⸩) ^ j) - 1) ≤ exp (-(2 * (j + 1 : ℤ))) := by
  have h := (summable_G (ve_mem_C_mul (K := K) c j)).hasSum
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, zero_add,
    Nat.choose_succ_self, qPochhammer_zero, div_one] at h
  refine ve_v_le_of_hasSum h _ fun m ↦ ?_
  have hc : Valued.v (HahnSeries.C c : K⸨X⸩) ≤ 1 := C_mem c
  rw [show (HahnSeries.C c * (rr : K⸨X⸩) ^ j) ^ (m + 1) * rr ^ ((m + 1 + 1).choose 2) =
    HahnSeries.C c ^ (m + 1) * rr ^ (j * (m + 1) + (m + 2).choose 2) by ring,
    map_div₀, ve_v_qPoch_rr2, div_one, map_mul, map_pow, ve_v_rr_pow]
  calc Valued.v (HahnSeries.C c : K⸨X⸩) ^ (m + 1) * exp (-(2 * ((j * (m + 1) +
        (m + 2).choose 2 : ℕ) : ℤ))) ≤ 1 * exp (-(2 * ((j * (m + 1) +
        (m + 2).choose 2 : ℕ) : ℤ))) := by gcongr; exact pow_le_one₀ zero_le hc
    _ ≤ _ := by
      rw [one_mul, exp_le_exp]
      have : 1 ≤ (m + 2).choose 2 := Nat.one_le_iff_ne_zero.mpr (by simp [Nat.choose_eq_zero_iff])
      push_cast; nlinarith

/-! ### The limits of `r^{j(j+1)/2}𝒰_j` -/

lemma ve_choose_two (j : ℕ) : 2 * (((j + 1).choose 2 : ℕ) : ℤ) = j * (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [ve_choose_succ]; push_cast at *; linarith

/-- The exponent `j(j+1)/2 − 2jm + 2m² − m = w(w−1)/2`, `w = 2m − j`. -/
def ve_E (j : ℕ) (m : ℤ) : ℤ := ((j + 1).choose 2 : ℕ) - 2 * j * m + 2 * m ^ 2 - m

lemma ve_two_E (j : ℕ) (m : ℤ) : 2 * ve_E j m = (2 * m - j) ^ 2 - (2 * m - j) := by
  have := ve_choose_two j; simp only [ve_E]; linarith

/-- The terms `(−1)^m r^{E_j(m)}` of the theta series `Θ_j`. -/
noncomputable def ve_th (j : ℕ) (m : ℤ) : K⸨X⸩ := (-1) ^ m * (rr : K⸨X⸩) ^ ve_E j m

lemma ve_v_th (j : ℕ) (m : ℤ) : Valued.v (ve_th j m : K⸨X⸩) = exp (-(2 * ve_E j m)) := by
  rw [ve_th, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul, ve_v_rr_zpow]

lemma ve_summable_th (j : ℕ) : Summable (ve_th j : ℤ → K⸨X⸩) := by
  refine ve_summable _ (ve_tendsto_int (4 * (j + 1) ^ 2) fun m ↦ ?_) fun m ↦ (ve_v_th j m).le
  have := ve_two_E j m
  rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (2 * m - j - 1), sq_nonneg (2 * m - j + 1)]

/-- `Θ_j = Σ_{m∈ℤ} (−1)^m r^{E_j(m)}`. -/
noncomputable def ve_Th (j : ℕ) : K⸨X⸩ := ∑' m : ℤ, ve_th j m

lemma ve_P_neg' (k : ℕ) :
    ve_P (-(k : ℤ)) = (rr : K⸨X⸩) ^ (k ^ 2) / (-rr; (rr : K⸨X⸩) ^ 2)_k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ve_P]
  · exact ve_P_neg k hk

lemma ve_neg_one_zpow_neg (m : ℤ) : (-1 : K⸨X⸩) ^ (-m) = (-1) ^ m := by
  rw [zpow_neg, ← inv_zpow, inv_neg_one]

lemma ve_term_nat (j k : ℕ) : (rr : K⸨X⸩) ^ ((j + 1).choose 2) * ve_t j (-(k : ℤ)) =
    ve_th j k * ((-rr; (rr : K⸨X⸩) ^ 2)_k)⁻¹ := by
  have hr := ve_rr_ne (K := K)
  rw [ve_t, ve_P_neg', ve_th, ve_neg_one_zpow_neg, ve_E, ← zpow_natCast rr ((j + 1).choose 2),
    ← zpow_natCast rr (k ^ 2), div_eq_mul_inv]
  have key : (rr : K⸨X⸩) ^ (((j + 1).choose 2 : ℕ) : ℤ) *
      rr ^ (2 * (j : ℤ) * -(k : ℤ) + -(k : ℤ) * (-(k : ℤ) + 1)) * rr ^ ((k ^ 2 : ℕ) : ℤ) =
      rr ^ ((((j + 1).choose 2 : ℕ) : ℤ) - 2 * j * k + 2 * k ^ 2 - k) := by
    rw [← zpow_add₀ hr, ← zpow_add₀ hr]; congr 1; push_cast; ring
  rw [← key]
  generalize (rr : K⸨X⸩) ^ (((j + 1).choose 2 : ℕ) : ℤ) = A
  generalize (rr : K⸨X⸩) ^ (2 * (j : ℤ) * -(k : ℤ) + -(k : ℤ) * (-(k : ℤ) + 1)) = B
  generalize (rr : K⸨X⸩) ^ ((k ^ 2 : ℕ) : ℤ) = C
  ring

/-- `v(r^{j(j+1)/2}𝒰_j − Θ_j/(−r; r²)∞) ≤ e^{−2j}`. -/
lemma ve_s_approx (j : ℕ) :
    Valued.v (ve_s j - ve_Th j * ve_L : K⸨X⸩) ≤ exp (-(2 * (j : ℤ))) := by
  have h1 := ((ve_summable_t (K := K) j).hasSum.mul_left (rr ^ ((j + 1).choose 2)))
  rw [← (Equiv.neg ℤ).hasSum_iff] at h1
  have h2 := (ve_summable_th (K := K) j).hasSum.mul_right ve_L
  have h := h1.sub h2
  rw [show (rr : K⸨X⸩) ^ ((j + 1).choose 2) * ∑' n, ve_t (j : ℤ) n = ve_s j from rfl] at h
  refine ve_v_le_of_hasSum h _ fun m ↦ ?_
  simp only [comp_apply, Equiv.neg_apply]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
    rw [ve_term_nat, ← mul_sub, map_mul, ve_v_th]
    calc _ ≤ exp (-(2 * ve_E j k)) * exp (-(2 * (2 * k + 1 : ℤ))) := by
          gcongr; exact ve_v_D_sub k
      _ ≤ _ := by
          rw [← exp_add, exp_le_exp]
          nlinarith [ve_two_E j k, sq_nonneg (2 * (k : ℤ) - j + 1)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    rw [neg_neg]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, ve_v_rr_pow]
      refine (mul_le_mul_of_nonneg_left (ve_v_t j _) zero_le).trans ?_
      rw [← exp_add, exp_le_exp]
      simp only [show ¬ ((k + 1 : ℕ) : ℤ) < 0 by omega, ↓reduceIte, add_zero]
      nlinarith [ve_choose_two j]
    · rw [map_mul, ve_v_L, mul_one, ve_v_th, exp_le_exp]
      nlinarith [ve_two_E j (-((k + 1 : ℕ) : ℤ))]

/-! ### The theta series -/

lemma ve_E_shift (J e : ℕ) (m : ℤ) : ve_E (2 * J + e) (m + J) = ve_E e m := by
  have h1 := ve_choose_two (2 * J + e)
  have h2 := ve_choose_two e
  simp only [ve_E]
  push_cast at *
  linarith

lemma ve_Th_shift (J e : ℕ) : (ve_Th (2 * J + e) : K⸨X⸩) = (-1) ^ J * ve_Th e := by
  rw [ve_Th, ← (Equiv.addRight (J : ℤ)).tsum_eq, ve_Th, ← tsum_mul_left]
  congr 1; funext m
  simp only [Equiv.coe_addRight, ve_th, ve_E_shift]
  rw [zpow_add₀ (by norm_num), zpow_natCast]
  ring

lemma ve_Th_one : (ve_Th 1 : K⸨X⸩) = -ve_Th 0 := by
  rw [ve_Th, ← (Equiv.subLeft (1 : ℤ)).tsum_eq, ve_Th, ← tsum_neg]
  congr 1; funext m
  have e : ve_E 1 (1 - m) = ve_E 0 m := by simp [ve_E]; ring
  simp only [Equiv.subLeft_apply, ve_th, e]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one, ve_neg_one_zpow_neg]
  ring

lemma ve_choose_two' (k : ℕ) : 2 * ((k.choose 2 : ℕ) : ℤ) = k * (k - 1) := by
  rcases k with _ | k
  · simp
  · rw [ve_choose_two]; push_cast; ring

/-- `ϑ = (r; r²)∞ (r⁴; r⁴)∞`. -/
noncomputable def ve_vt : K⸨X⸩ := ((rr : K⸨X⸩); rr ^ 2)_∞ * ((rr : K⸨X⸩) ^ 4; rr ^ 4)_∞

/-- Jacobi's triple product: `Θ_0 = Σ (−1)^m r^{2m²−m} = (r; r²)∞ (r⁴; r⁴)∞`. -/
lemma ve_Th_zero : (ve_Th 0 : K⸨X⸩) = ve_vt := by
  have h4 : IsTopologicallyNilpotent ((rr : K⸨X⸩) ^ 4) :=
    isTopologicallyNilpotent_of_valuation_le (by rw [ve_v_rr_pow, exp_le_exp]; norm_num)
  have h := jacobi_triple_product_hasSum' h4 (show (rr : K⸨X⸩) * rr ^ 3 = rr ^ 4 by ring)
  have hs := qPochhammerInf_eq_mul_sq (rr : K⸨X⸩) (ve_tn_rr2 (K := K))
  rw [← pow_mul, show (rr : K⸨X⸩) * rr ^ 2 = rr ^ 3 by ring,
    show 2 * 2 = 4 from rfl] at hs
  rw [ve_vt, hs, ve_Th, show ((rr : K⸨X⸩); rr ^ 4)_∞ * (rr ^ 3; rr ^ 4)_∞ * (rr ^ 4; rr ^ 4)_∞ =
    (rr ^ 4; rr ^ 4)_∞ * (rr; rr ^ 4)_∞ * (rr ^ 3; rr ^ 4)_∞ by ring, ← h.tsum_eq]
  congr 1; funext n
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have e : ve_E 0 (k : ℤ) = ((k + 4 * k.choose 2 : ℕ) : ℤ) := by
      have := ve_choose_two' k
      simp only [ve_E, zero_add, show Nat.choose 1 2 = 0 from rfl]; push_cast; linarith
    rw [abPow_nat, Int.natAbs_natCast, ve_th, e, zpow_natCast, zpow_natCast]
    ring
  · have e : ve_E 0 (-(k : ℤ)) = ((3 * k + 4 * k.choose 2 : ℕ) : ℤ) := by
      have := ve_choose_two' k
      simp only [ve_E, zero_add, show Nat.choose 1 2 = 0 from rfl]; push_cast; linarith
    rw [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, ve_th, e, zpow_natCast,
      ve_neg_one_zpow_neg, zpow_natCast]
    ring

/-! ### The constants -/

lemma ve_eq_zero_of_le {x : K⸨X⸩} (c : ℤᵐ⁰) (h : ∀ J : ℕ, Valued.v x ≤ c * exp (-(J : ℤ))) :
    x = 0 := by
  by_contra hx
  have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rcases eq_or_ne c 0 with rfl | hc
  · exact hv (le_antisymm (by simpa using h 0) zero_le)
  obtain ⟨a, ha⟩ : ∃ a, Valued.v x = exp a := ⟨_, (exp_log hv).symm⟩
  obtain ⟨b, hb⟩ : ∃ b, c = exp b := ⟨_, (exp_log hc).symm⟩
  have := h (b - a + 1).toNat
  rw [ha, hb, ← exp_add, exp_le_exp] at this
  omega

lemma ve_bnd {c : ℤᵐ⁰} {u a δ : K⸨X⸩} {J : ℕ} (hu : Valued.v u ≤ 1) (ha : Valued.v a ≤ c)
    (hδ : Valued.v δ ≤ exp (-(J : ℤ))) : Valued.v (u * a * δ) ≤ c * exp (-(J : ℤ)) := by
  rw [map_mul, map_mul]
  simpa using mul_le_mul' (mul_le_mul' hu ha) hδ

lemma ve_pow4 {c : K} (hc : c ^ 2 = -1) (J : ℕ) :
    (-HahnSeries.C c : K⸨X⸩) ^ (4 * J) = 1 ∧
      (-HahnSeries.C c : K⸨X⸩) ^ (4 * J + 1) = -HahnSeries.C c := by
  have h4 : (-HahnSeries.C c : K⸨X⸩) ^ 4 = 1 := by
    linear_combination (HahnSeries.C c ^ 2 - 1 : K⸨X⸩) * ve_Ci_sq hc
  rw [pow_succ, pow_mul, h4, one_pow, one_mul]
  exact ⟨rfl, rfl⟩

/-- `ϑ̂ = ϑ/(−r; r²)∞`. -/
noncomputable def ve_vth : K⸨X⸩ := ve_vt * ve_L

lemma ve_v_C (c : K) : Valued.v (HahnSeries.C c : K⸨X⸩) ≤ 1 := C_mem c

/-- **Step 3**: `α = ½(1 − i)ϑ̂`, `β = ½(1 + i)ϑ̂`. -/
lemma ve_consts {i : K} (hi : i ^ 2 = -1) (hK : (2 : K) ≠ 0) :
    2 * ve_α i = (1 - HahnSeries.C i) * ve_vth ∧ 2 * ve_β i = (1 + HahnSeries.C i) * ve_vth := by
  have hi' := ve_negi_sq hi
  set c : ℤᵐ⁰ := max (max (Valued.v (ve_α i)) (Valued.v (ve_β i))) 1
  have hα : Valued.v (ve_α i) ≤ c := le_max_of_le_left (le_max_left _ _)
  have hβ : Valued.v (ve_β i) ≤ c := le_max_of_le_left (le_max_right _ _)
  have hc1 : (1 : ℤᵐ⁰) ≤ c := le_max_right _ _
  have hA : ∀ j J : ℕ, J ≤ j → Valued.v (ve_s j - ve_Th j * ve_L : K⸨X⸩) ≤ c * exp (-(J : ℤ)) :=
    fun j J hJ ↦ ((ve_s_approx j).trans (exp_le_exp.mpr (by omega))).trans
      (le_mul_of_one_le_left' hc1)
  have hG : ∀ (u : K) (j J : ℕ), J ≤ j →
      Valued.v (G (HahnSeries.C u * (rr : K⸨X⸩) ^ j) - 1) ≤ exp (-(J : ℤ)) :=
    fun u j J hJ ↦ (ve_v_G_sub u j).trans (exp_le_exp.mpr (by omega))
  have h1 : ve_α i + ve_β i - ve_vth = 0 := by
    refine ve_eq_zero_of_le c fun J ↦ ?_
    have hT : (ve_Th (4 * J) : K⸨X⸩) = ve_vt := by
      rw [show 4 * J = 2 * (2 * J) + 0 by ring, ve_Th_shift, ve_Th_zero, pow_mul]; norm_num
    have e : ve_α i + ve_β i - ve_vth = (ve_s (4 * J) - ve_Th (4 * J) * ve_L) -
        1 * ve_α i * (G (HahnSeries.C i * (rr : K⸨X⸩) ^ (4 * J)) - 1) -
        1 * ve_β i * (G (HahnSeries.C (-i) * (rr : K⸨X⸩) ^ (4 * J)) - 1) := by
      rw [ve_s_eq hi hK, hT]
      simp only [ve_H, (ve_pow4 hi J).1, (ve_pow4 hi' J).1, ve_vth]
      ring
    rw [e]
    apply Valuation.map_sub_le
    · apply Valuation.map_sub_le
      · exact hA (4 * J) J (by omega)
      · exact ve_bnd (by simp) hα (hG i (4 * J) J (by omega))
    · exact ve_bnd (by simp) hβ (hG (-i) (4 * J) J (by omega))
  have h2 : -HahnSeries.C i * ve_α i + -HahnSeries.C (-i) * ve_β i + ve_vth = 0 := by
    refine ve_eq_zero_of_le c fun J ↦ ?_
    have hT : (ve_Th (4 * J + 1) : K⸨X⸩) = -ve_vt := by
      rw [show 4 * J + 1 = 2 * (2 * J) + 1 by ring, ve_Th_shift, ve_Th_one, ve_Th_zero, pow_mul]
      norm_num
    have e : -HahnSeries.C i * ve_α i + -HahnSeries.C (-i) * ve_β i + ve_vth =
        (ve_s (4 * J + 1) - ve_Th (4 * J + 1) * ve_L) -
        -HahnSeries.C i * ve_α i * (G (HahnSeries.C i * (rr : K⸨X⸩) ^ (4 * J + 1)) - 1) -
        -HahnSeries.C (-i) * ve_β i *
          (G (HahnSeries.C (-i) * (rr : K⸨X⸩) ^ (4 * J + 1)) - 1) := by
      rw [ve_s_eq hi hK, hT]
      simp only [ve_H, (ve_pow4 hi J).2, (ve_pow4 hi' J).2, ve_vth]
      ring
    rw [e]
    apply Valuation.map_sub_le
    · apply Valuation.map_sub_le
      · exact hA (4 * J + 1) J (by omega)
      · exact ve_bnd (by rw [Valuation.map_neg]; exact ve_v_C _) hα
          (hG i (4 * J + 1) J (by omega))
    · exact ve_bnd (by rw [Valuation.map_neg]; exact ve_v_C _) hβ
        (hG (-i) (4 * J + 1) J (by omega))
  have hc' := ve_Ci_sq (K := K) hi
  rw [map_neg, neg_neg] at h2
  constructor
  · linear_combination h1 + HahnSeries.C i * h2 + (ve_α i - ve_β i) * hc'
  · linear_combination h1 - HahnSeries.C i * h2 - (ve_α i - ve_β i) * hc'

/-! ### Step 4: the series `A₁`, `A₂` -/

/-- `ε = (+, +, −, −)` of period 4 (v39). -/
def ve_eps (m : ℕ) : ℤ := if m % 4 < 2 then 1 else -1

/-- `ε' = (+, −, −, +)` of period 4. -/
def ve_eps' (m : ℕ) : ℤ := if m % 4 = 1 ∨ m % 4 = 2 then -1 else 1

/-- `A₁ = Σ ε_m r^{m(m+1)/2}/(r²; r²)_m`. -/
noncomputable def ve_A1 : K⸨X⸩ :=
  ∑' m : ℕ, (ve_eps m : K⸨X⸩) * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m

/-- `A₂ = Σ ε'_m r^{m(m+3)/2}/(r²; r²)_m`. -/
noncomputable def ve_A2 : K⸨X⸩ :=
  ∑' m : ℕ, (ve_eps' m : K⸨X⸩) * rr ^ ((m + 1).choose 2 + m) / (rr ^ 2; rr ^ 2)_m

lemma ve_coef {I : K⸨X⸩} (hI : I ^ 2 = -1) (m : ℕ) :
    (1 - I) * I ^ m + (1 + I) * (-I) ^ m = 2 * (ve_eps m : K⸨X⸩) ∧
      I * (1 - I) * I ^ m - I * (1 + I) * (-I) ^ m = 2 * (ve_eps' m : K⸨X⸩) := by
  have h4 : I ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI
  have h4' : (-I) ^ 4 = 1 := by linear_combination (I ^ 2 - 1) * hI
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ m = 4 * q + t :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod m 4).symm⟩
  have hm : (4 * q + t) % 4 = t := by omega
  simp only [ve_eps, ve_eps', hm, pow_add, pow_mul, h4, h4', one_pow, one_mul]
  interval_cases t <;> norm_num <;> (try constructor) <;>
    first
    | linear_combination
    | linear_combination (2 : K⸨X⸩) * hI
    | linear_combination (-2 : K⸨X⸩) * hI
    | linear_combination (2 - 2 * I ^ 2 : K⸨X⸩) * hI
    | linear_combination (2 * I ^ 2 - 2 : K⸨X⸩) * hI

lemma ve_A1_eq {i : K} (hi : i ^ 2 = -1) (hK : (2 : K) ≠ 0) :
    (ve_A1 : K⸨X⸩) = (1 - HahnSeries.C i) / 2 * G (HahnSeries.C i) +
      (1 + HahnSeries.C i) / 2 * G (HahnSeries.C (-i)) := by
  have h2 := ve_two_ne (K := K) hK
  have h := ((summable_G (C_mem (K := K) i)).hasSum.mul_left ((1 - HahnSeries.C i) / 2)).add
    ((summable_G (C_mem (K := K) (-i))).hasSum.mul_left ((1 + HahnSeries.C i) / 2))
  refine (h.congr_fun fun m ↦ ?_).tsum_eq
  have e := (ve_coef (ve_Ci_sq (K := K) hi) m).1
  have hQ : ((rr : K⸨X⸩) ^ 2; rr ^ 2)_m ≠ 0 := fun h0 ↦ by
    simpa [h0] using ve_v_qPoch_rr2 (K := K) m
  rw [map_neg]
  field_simp
  first
  | linear_combination (2 * rr ^ ((m + 1).choose 2) : K⸨X⸩) * e
  | linear_combination (-2 * rr ^ ((m + 1).choose 2) : K⸨X⸩) * e
  | linear_combination (-rr ^ ((m + 1).choose 2) : K⸨X⸩) * e

lemma ve_A2_eq {i : K} (hi : i ^ 2 = -1) (hK : (2 : K) ≠ 0) :
    (ve_A2 : K⸨X⸩) = HahnSeries.C i * (1 - HahnSeries.C i) / 2 * G (HahnSeries.C i * rr) -
      HahnSeries.C i * (1 + HahnSeries.C i) / 2 * G (HahnSeries.C (-i) * rr) := by
  have h2 := ve_two_ne (K := K) hK
  have h := ((summable_G (ve_mem_C_mul (K := K) i 1)).hasSum.mul_left
    (HahnSeries.C i * (1 - HahnSeries.C i) / 2)).sub
    ((summable_G (ve_mem_C_mul (K := K) (-i) 1)).hasSum.mul_left
      (HahnSeries.C i * (1 + HahnSeries.C i) / 2))
  simp only [pow_one] at h
  refine (h.congr_fun fun m ↦ ?_).tsum_eq
  have e := (ve_coef (ve_Ci_sq (K := K) hi) m).2
  have hQ : ((rr : K⸨X⸩) ^ 2; rr ^ 2)_m ≠ 0 := fun h0 ↦ by
    simpa [h0] using ve_v_qPoch_rr2 (K := K) m
  rw [map_neg, pow_add]
  field_simp
  first
  | linear_combination (2 * rr ^ ((m + 1).choose 2) * rr ^ m : K⸨X⸩) * e
  | linear_combination (-2 * rr ^ ((m + 1).choose 2) * rr ^ m : K⸨X⸩) * e
  | linear_combination (-rr ^ ((m + 1).choose 2) * rr ^ m : K⸨X⸩) * e

/-- `ϑ̂ = (r; r²)∞(r⁴; r⁴)∞/(−r; r²)∞ = (r²; r²)∞/(−r; r²)∞²` (the Weber form). -/
lemma ve_vth_weber :
    (ve_vth : K⸨X⸩) = ((rr : K⸨X⸩) ^ 2; rr ^ 2)_∞ / (-(rr : K⸨X⸩); rr ^ 2)_∞ ^ 2 := by
  have h1 := qPochhammerInf_mul_neg (rr : K⸨X⸩) (ve_tn_rr2 (K := K))
  have h2 := qPochhammerInf_eq_mul_sq ((rr : K⸨X⸩) ^ 2) (ve_tn_rr2 (K := K))
  simp only [show (2 : ℕ) * 2 = 4 from rfl, show (rr : K⸨X⸩) ^ 2 * rr ^ 2 = rr ^ 4 by ring,
    ← pow_mul] at h1 h2
  have hP := ve_Pinf_ne (K := K)
  simp only [ve_vth, ve_vt, ve_L, ve_Pinf] at hP ⊢
  rw [h2, ← h1]
  field_simp

/-- **Lemma P43** (v75): `𝒰(−1) = ϑ̂·A₁` and `𝒰(−r²) = −ϑ̂·A₂/r`, where
`𝒰(z) = Σ_{n∈ℤ} zⁿ r^{n(n+1)} (−r; r²)_n` (`ve_bU`, with `(−r; r²)_{−m} = r^{m²}/(−r; r²)_m`),
`ϑ̂ = (r; r²)∞(r⁴; r⁴)∞/(−r; r²)∞ = (r²; r²)∞/(−r; r²)∞²` (`ve_vth`, `ve_vth_weber`),
`A₁ = Σ ε_m r^{m(m+1)/2}/(r²; r²)_m`, `A₂ = Σ ε'_m r^{m(m+3)/2}/(r²; r²)_m` with
`ε = (+, +, −, −)`, `ε' = (+, −, −, +)` of period 4.

Scope: formal Laurent series `K⸨X⸩` in `X = r^{1/2}` (`rr = X²`, as in Theorem 31) over a
field `K` with `2 ≠ 0` containing a square root `i` of `−1`; the identities do not involve `i`,
which enters the proof through the solutions `G(±i rʲ)` and their Casoratian (Theorem 31 (b),
proved). No hypotheses.

[formalises: v75 Lemma P43] -/
theorem lemmaP43 {i : K} (hi : i ^ 2 = -1) (hK : (2 : K) ≠ 0) :
    ve_bU (-1 : K⸨X⸩) = ve_vth * ve_A1 ∧
      ve_bU (-(rr : K⸨X⸩) ^ 2) = -(ve_vth * ve_A2) / rr := by
  have h2 := ve_two_ne (K := K) hK
  have hr := ve_rr_ne (K := K)
  obtain ⟨hα, hβ⟩ := ve_consts hi hK
  have s0 := ve_s_eq hi hK 0
  have s1 := ve_s_eq hi hK 1
  simp only [ve_s, ve_H, pow_zero, one_mul, mul_one, pow_one, show Nat.choose (0 + 1) 2 = 0 from
    rfl, show Nat.choose (1 + 1) 2 = 1 from rfl, Nat.cast_zero, Nat.cast_one, map_neg,
    neg_neg] at s0 s1
  have e0 := ve_bU_eq (K := K) 0
  have e1 := ve_bU_eq (K := K) 1
  simp only [mul_zero, mul_one, zpow_ofNat, pow_zero] at e0 e1
  rw [e0, e1, ve_A1_eq hi hK, ve_A2_eq hi hK, map_neg]
  constructor
  · rw [s0]
    linear_combination (norm := (field_simp; ring)) (G (HahnSeries.C i) / 2) * hα +
      (G (-HahnSeries.C i)) / 2 * hβ
  · rw [eq_div_iff hr, mul_comm, s1]
    linear_combination (norm := (field_simp; ring))
      (-HahnSeries.C i * G (HahnSeries.C i * rr) / 2) * hα +
      (HahnSeries.C i * G (-HahnSeries.C i * rr)) / 2 * hβ

end MockTheta.V75
