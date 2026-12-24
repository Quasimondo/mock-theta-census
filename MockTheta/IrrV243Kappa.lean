module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v243 Theorem 261: the optimisation over `κ`

For each of the five families of v243 Theorem 261 the irrationality-exponent bound is
`μ(κ) = E(κ)/β(κ)` with `β(κ) = E(κ) − D(κ) + C(κ)`, where `C(κ)` is the normalised degree
of the cyclotomic divisor. This file proves the real-analysis part of the theorem: in each
case `μ` has a unique global minimum on `{κ > 0 : β(κ) > 0}`, at the stated `κ*`, with the
stated value.

The step-function constants are the series of the text, indexed from `m = 0` (the text's
`m + 1`):
* (a) `C₁(κ) = (3/π²) Σ min(⌈m/2⌉⁻², κ² m⁻²)`;
* (b), (e) `C₂(κ) = (2/π²) Σ x_m⁻²`, `x_m = max(⌈m/2⌉, (m − 1/2)/κ)`;
* (c) `C(κ) = min(1, κ)²/3`;
* (d) `C(κ) = (2/π²) Σ x_m⁻²`, `x_m = max(m/2, (m − 1/2)/κ)`.

Only upper bounds on `C` are needed away from `κ*`: keeping the first term of a finite set
`S` of indices and the `κ²`-term elsewhere bounds `C` by a quadratic in `κ`
(`kap243_tsum_min_le`), and at `κ*` that bound is exact (`kap243_tsum_min_eq`). Then
`E − μ* β` is, after clearing `π²`, a quadratic in `κ` that factors through `κ − κ*`.
In (e) it is `4(π² + 8)(κ − κ*)²/T` on `(0, 1]`, with `T = 5π² + 8 − √((π²+8)(35π²+96)/3)`.
-/

@[expose] public section

open Real Finset

namespace MockTheta.V243

/-! ### Generic tools -/

lemma kap243_pi_sq_bounds : 9.8696 < π ^ 2 ∧ π ^ 2 < 9.8697 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor <;> nlinarith

/-- `⌈(m + 1)/2⌉`, as a real number. -/
noncomputable def kap243_ceil (m : ℕ) : ℝ := (((m + 2) / 2 : ℕ) : ℝ)

lemma kap243_ceil_pos (m : ℕ) : 0 < kap243_ceil m := by
  unfold kap243_ceil
  exact_mod_cast Nat.div_pos (by omega) (by norm_num)

lemma kap243_two_ceil_le (m : ℕ) : 2 * kap243_ceil m ≤ m + 2 := by
  unfold kap243_ceil
  have h : 2 * ((m + 2) / 2) ≤ m + 2 := by omega
  exact_mod_cast h

/-- `Σ_{m ≥ 0} 1/(m + 1)² = π²/6`. -/
lemma kap243_hasSum_succ : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
  simpa using h

/-- `Σ_{m ≥ 0} 1/(m + 1/2)² = π²/2`. -/
lemma kap243_hasSum_half : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 1 / 2) ^ 2) (π ^ 2 / 2) := by
  set f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2 with hf
  have he : HasSum (fun k ↦ f (2 * k)) (π ^ 2 / 24) := by
    have := hasSum_zeta_two.mul_left (1 / 4)
    convert this using 1
    · funext k
      simp only [hf]
      push_cast
      ring
    · ring
  have hs : Summable (fun k ↦ f (2 * k + 1)) :=
    hasSum_zeta_two.summable.comp_injective (i := fun k ↦ 2 * k + 1)
      (fun a b h ↦ by simp only at h; omega)
  have hodd : ∑' k, f (2 * k + 1) = π ^ 2 / 8 := by
    have := (he.even_add_odd hs.hasSum).unique hasSum_zeta_two
    linarith
  have h4 := hs.hasSum.mul_left 4
  rw [hodd] at h4
  convert h4 using 1
  · funext m
    simp only [hf]
    have : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · ring

/-- `Σ min(a_m, b_m) ≤ Σ b + Σ_{m ∈ S} (a_m − b_m)`. -/
lemma kap243_tsum_min_le {a b : ℕ → ℝ} {B : ℝ} (ha : ∀ m, 0 ≤ a m) (hb0 : ∀ m, 0 ≤ b m)
    (hb : HasSum b B) (S : Finset ℕ) :
    ∑' m, min (a m) (b m) ≤ B + ∑ m ∈ S, (a m - b m) := by
  have hs : Summable (fun m ↦ min (a m) (b m)) :=
    Summable.of_nonneg_of_le (fun m ↦ le_min (ha m) (hb0 m)) (fun m ↦ min_le_right _ _)
      hb.summable
  have hf := hasSum_sum_of_ne_finset_zero (f := fun m ↦ if m ∈ S then a m - b m else 0)
    (s := S) (L := .unconditional ℕ) (fun m hm ↦ ite_eq_right hm)
  rw [Finset.sum_congr rfl (fun m hm ↦ ite_eq_left hm)] at hf
  refine hasSum_le (fun m ↦ ?_) hs.hasSum (hb.add hf)
  split_ifs <;> linarith [min_le_left (a m) (b m), min_le_right (a m) (b m)]

/-- If `min(a_m, b_m)` is `a_m` exactly on `S`, then `Σ min(a_m, b_m) = Σ b + Σ_S (a − b)`. -/
lemma kap243_tsum_min_eq {a b : ℕ → ℝ} {B : ℝ} (hb : HasSum b B) (S : Finset ℕ)
    (h : ∀ m, min (a m) (b m) = if m ∈ S then a m else b m) :
    ∑' m, min (a m) (b m) = B + ∑ m ∈ S, (a m - b m) := by
  have hf := hasSum_sum_of_ne_finset_zero (f := fun m ↦ if m ∈ S then a m - b m else 0)
    (s := S) (L := .unconditional ℕ) (fun m hm ↦ ite_eq_right hm)
  rw [Finset.sum_congr rfl (fun m hm ↦ ite_eq_left hm)] at hf
  apply HasSum.tsum_eq
  convert hb.add hf using 1
  funext m
  rw [h m]
  split_ifs <;> ring

lemma kap243_inv_sq_max {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    1 / max u v ^ 2 = min (1 / u ^ 2) (1 / v ^ 2) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_right]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hu.le h 2)
  · rw [max_eq_left h, min_eq_left]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hv.le h 2)

lemma kap243_le_inv_sq {κ c x : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c) (hx : 0 < x) (h : κ * c ≤ x) :
    κ ^ 2 / x ^ 2 ≤ 1 / c ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [this]

lemma kap243_inv_sq_le {κ c x : ℝ} (hc : 0 < c) (hx : 0 < x) (h : x ≤ κ * c) :
    1 / c ^ 2 ≤ κ ^ 2 / x ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := pow_le_pow_left₀ hx.le h 2
  nlinarith [this]

lemma kap243_lt_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra h'
  push Not at h'
  nlinarith

/-- The final step: from `P β ≤ X` and `N X < E Dn`, `N P/Dn < E/β`. -/
lemma kap243_final {E β N Dn P X : ℝ} (hβ : 0 < β) (hle : P * β ≤ X) (hN : 0 ≤ N)
    (hDn : 0 < Dn) (key : N * X < E * Dn) : N * P / Dn < E / β := by
  rw [div_lt_div_iff₀ hDn hβ]
  nlinarith [mul_le_mul_of_nonneg_left hle hN]

/-! ### (a) Euler's product -/

/-- `C₁(κ) = (3/π²) Σ_{m ≥ 1} min(⌈m/2⌉⁻², κ² m⁻²)`. -/
noncomputable def kap243_C1 (κ : ℝ) : ℝ :=
  3 / π ^ 2 * ∑' m : ℕ, min (1 / kap243_ceil m ^ 2) (κ ^ 2 / ((m : ℝ) + 1) ^ 2)

/-- `E(κ) = 1 + 2κ + κ²/2` for Euler's product. -/
noncomputable def kap243_Ea (κ : ℝ) : ℝ := 1 + 2 * κ + κ ^ 2 / 2

/-- `D(κ) = 1 + κ + κ²/2` (so `E − D = κ`). -/
noncomputable def kap243_Da (κ : ℝ) : ℝ := 1 + κ + κ ^ 2 / 2

noncomputable def kap243_betaA (κ : ℝ) : ℝ := kap243_Ea κ - kap243_Da κ + kap243_C1 κ

noncomputable def kap243_muA (κ : ℝ) : ℝ := kap243_Ea κ / kap243_betaA κ

lemma kap243_hasSum_b1 (κ : ℝ) :
    HasSum (fun m : ℕ ↦ κ ^ 2 / ((m : ℝ) + 1) ^ 2) (κ ^ 2 * (π ^ 2 / 6)) := by
  convert kap243_hasSum_succ.mul_left (κ ^ 2) using 1
  funext m
  ring

lemma kap243_C1_le (κ : ℝ) (S : Finset ℕ) :
    π ^ 2 * kap243_C1 κ ≤ 3 * (κ ^ 2 * (π ^ 2 / 6) +
      ∑ m ∈ S, (1 / kap243_ceil m ^ 2 - κ ^ 2 / ((m : ℝ) + 1) ^ 2)) := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  rw [kap243_C1, ← mul_assoc, show π ^ 2 * (3 / π ^ 2) = 3 by field_simp]
  exact mul_le_mul_of_nonneg_left (kap243_tsum_min_le (fun m ↦ by positivity)
    (fun m ↦ by positivity) (kap243_hasSum_b1 κ) S) (by norm_num)

lemma kap243_C1_three_halves :
    π ^ 2 * kap243_C1 (3 / 2) = 3 * ((3 / 2) ^ 2 * (π ^ 2 / 6) + (1 - (3 / 2) ^ 2)) := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hmin : ∀ m : ℕ, min (1 / kap243_ceil m ^ 2) ((3 / 2 : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2) =
      if m ∈ ({0} : Finset ℕ) then 1 / kap243_ceil m ^ 2
      else (3 / 2 : ℝ) ^ 2 / ((m : ℝ) + 1) ^ 2 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [ite_eq_left (by simp), min_eq_left]
      norm_num [kap243_ceil]
    · rw [ite_eq_right (by simp; omega), min_eq_right]
      refine kap243_le_inv_sq (by norm_num) (kap243_ceil_pos m) (by positivity) ?_
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · obtain rfl : m = 1 := by omega
        norm_num [kap243_ceil]
      · have := kap243_two_ceil_le m
        have : (2 : ℝ) ≤ m := by exact_mod_cast h2
        linarith
  rw [kap243_C1, ← mul_assoc, show π ^ 2 * (3 / π ^ 2) = 3 by field_simp,
    kap243_tsum_min_eq (kap243_hasSum_b1 (3 / 2)) {0} hmin]
  norm_num [kap243_ceil]

/-- **v243 Theorem 261 (a), the optimisation over `κ`.** For Euler's product, `μ(κ)` has its
unique global minimum on `{κ > 0 : β(κ) > 0}` at `κ* = 3/2`, with value
`41π²/(21π² − 30)`. [formalises: v243 Theorem 261 (a, κ-optimality)] -/
theorem kap243_thm261a :
    0 < kap243_betaA (3 / 2) ∧ kap243_muA (3 / 2) = 41 * π ^ 2 / (21 * π ^ 2 - 30) ∧
    ∀ κ, 0 < κ → κ ≠ 3 / 2 → 0 < kap243_betaA κ → kap243_muA (3 / 2) < kap243_muA κ := by
  obtain ⟨hP1, hP2⟩ := kap243_pi_sq_bounds
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hD : 21 * π ^ 2 - 30 ≠ 0 := by nlinarith
  have hb : π ^ 2 * kap243_betaA (3 / 2) = (21 * π ^ 2 - 30) / 8 := by
    have := kap243_C1_three_halves
    unfold kap243_betaA kap243_Ea kap243_Da
    linear_combination this
  have hb' : kap243_betaA (3 / 2) = (21 * π ^ 2 - 30) / 8 / π ^ 2 := by
    rw [eq_div_iff hπ, mul_comm, hb]
  have hmu : kap243_muA (3 / 2) = 41 * π ^ 2 / (21 * π ^ 2 - 30) := by
    rw [kap243_muA, hb', kap243_Ea]
    field_simp
    ring
  refine ⟨by rw [hb']; apply div_pos <;> nlinarith, hmu, fun κ hκ hne hβ ↦ ?_⟩
  rw [hmu, kap243_muA]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hC := (kap243_C1_le κ {0}).trans_eq (show _ = 3 * (κ ^ 2 * (π ^ 2 / 6) +
      (1 - κ ^ 2)) by norm_num [kap243_ceil])
    refine kap243_final hβ (X := π ^ 2 * κ + 3 * (κ ^ 2 * (π ^ 2 / 6) + (1 - κ ^ 2)))
      ?_ (by norm_num) (by nlinarith) ?_
    · unfold kap243_betaA kap243_Ea kap243_Da
      linarith
    · have h1 : 0 < 3 - 2 * κ := by linarith
      have h2 : 0 < 5 * π ^ 2 * κ + 7 * π ^ 2 - 54 * κ - 51 := by
        nlinarith [mul_lt_mul_of_pos_left hlt (by nlinarith : (0 : ℝ) < 54 - 5 * π ^ 2)]
      unfold kap243_Ea
      nlinarith [mul_pos h1 h2]
  · have hC := (kap243_C1_le κ {0, 2}).trans_eq (show _ = 3 * (κ ^ 2 * (π ^ 2 / 6) +
      ((1 - κ ^ 2) + (1 / 4 - κ ^ 2 / 9))) by norm_num [kap243_ceil]; ring)
    refine kap243_final hβ
      (X := π ^ 2 * κ + 3 * (κ ^ 2 * (π ^ 2 / 6) + ((1 - κ ^ 2) + (1 / 4 - κ ^ 2 / 9))))
      ?_ (by norm_num) (by nlinarith) ?_
    · unfold kap243_betaA kap243_Ea kap243_Da
      linarith
    · have h1 : 0 < 2 * κ - 3 := by linarith
      have h2 : 0 < 735 + 730 * κ - 60 * π ^ 2 * κ - 84 * π ^ 2 := by
        nlinarith [mul_lt_mul_of_pos_left hgt (by nlinarith : (0 : ℝ) < 730 - 60 * π ^ 2)]
      unfold kap243_Ea
      nlinarith [mul_pos h1 h2]

/-! ### (b) Cohen's `σ*` -/

/-- `x_m = max(⌈m/2⌉, (m − 1/2)/κ)` (index shifted: `m ↦ m + 1`). -/
noncomputable def kap243_xB (κ : ℝ) (m : ℕ) : ℝ := max (kap243_ceil m) (((m : ℝ) + 1 / 2) / κ)

/-- `C₂(κ) = (2/π²) Σ_{m ≥ 1} x_m⁻²`. -/
noncomputable def kap243_C2 (κ : ℝ) : ℝ := 2 / π ^ 2 * ∑' m : ℕ, 1 / kap243_xB κ m ^ 2

/-- `E(κ) = 2 + 4κ + κ²`, for (b), (c), (d). -/
noncomputable def kap243_Eb (κ : ℝ) : ℝ := 2 + 4 * κ + κ ^ 2

/-- `D(κ) = 2 + 2κ + κ²` (so `E − D = 2κ`), for (b), (c), (d). -/
noncomputable def kap243_Db (κ : ℝ) : ℝ := 2 + 2 * κ + κ ^ 2

noncomputable def kap243_betaB (κ : ℝ) : ℝ := kap243_Eb κ - kap243_Db κ + kap243_C2 κ

noncomputable def kap243_muB (κ : ℝ) : ℝ := kap243_Eb κ / kap243_betaB κ

lemma kap243_hasSum_b2 (κ : ℝ) :
    HasSum (fun m : ℕ ↦ κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2) (κ ^ 2 * (π ^ 2 / 2)) := by
  convert kap243_hasSum_half.mul_left (κ ^ 2) using 1
  funext m
  ring

lemma kap243_C2_eq {κ : ℝ} (hκ : 0 < κ) : kap243_C2 κ =
    2 / π ^ 2 * ∑' m : ℕ, min (1 / kap243_ceil m ^ 2) (κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2) := by
  unfold kap243_C2
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [kap243_xB, kap243_inv_sq_max (kap243_ceil_pos m) (div_pos (by positivity) hκ), div_pow,
    one_div_div]

lemma kap243_C2_le {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ) :
    π ^ 2 * kap243_C2 κ ≤ 2 * (κ ^ 2 * (π ^ 2 / 2) +
      ∑ m ∈ S, (1 / kap243_ceil m ^ 2 - κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2)) := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  rw [kap243_C2_eq hκ, ← mul_assoc, show π ^ 2 * (2 / π ^ 2) = 2 by field_simp]
  exact mul_le_mul_of_nonneg_left (kap243_tsum_min_le (fun m ↦ by positivity)
    (fun m ↦ by positivity) (kap243_hasSum_b2 κ) S) (by norm_num)

lemma kap243_C2_three_halves : π ^ 2 * kap243_C2 (3 / 2) = 2 * ((3 / 2) ^ 2 * (π ^ 2 / 2) +
    ((1 - 9) + (1 / 4 - 9 / 25))) := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hmin : ∀ m : ℕ, min (1 / kap243_ceil m ^ 2) ((3 / 2 : ℝ) ^ 2 / ((m : ℝ) + 1 / 2) ^ 2) =
      if m ∈ ({0, 2} : Finset ℕ) then 1 / kap243_ceil m ^ 2
      else (3 / 2 : ℝ) ^ 2 / ((m : ℝ) + 1 / 2) ^ 2 := by
    intro m
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | rfl | h4
    · rw [ite_eq_left (by simp), min_eq_left]
      norm_num [kap243_ceil]
    · rw [ite_eq_right (by simp), min_eq_right]
      norm_num [kap243_ceil]
    · rw [ite_eq_left (by simp), min_eq_left]
      norm_num [kap243_ceil]
    · rw [ite_eq_right (by simp), min_eq_right]
      norm_num [kap243_ceil]
    · rw [ite_eq_right (by simp; omega), min_eq_right]
      refine kap243_le_inv_sq (by norm_num) (kap243_ceil_pos m) (by positivity) ?_
      have := kap243_two_ceil_le m
      have : (4 : ℝ) ≤ m := by exact_mod_cast h4
      linarith
  rw [kap243_C2_eq (by norm_num), ← mul_assoc, show π ^ 2 * (2 / π ^ 2) = 2 by field_simp,
    kap243_tsum_min_eq (kap243_hasSum_b2 (3 / 2)) {0, 2} hmin]
  norm_num [kap243_ceil]

/-- **v243 Theorem 261 (b), the optimisation over `κ`.** For Cohen's `σ*`, `μ(κ)` has its
unique global minimum on `{κ > 0 : β(κ) > 0}` at `κ* = 3/2`, with value
`1025π²/(525π² − 1622)`. [formalises: v243 Theorem 261 (b, κ-optimality)] -/
theorem kap243_thm261b :
    0 < kap243_betaB (3 / 2) ∧ kap243_muB (3 / 2) = 1025 * π ^ 2 / (525 * π ^ 2 - 1622) ∧
    ∀ κ, 0 < κ → κ ≠ 3 / 2 → 0 < kap243_betaB κ → kap243_muB (3 / 2) < kap243_muB κ := by
  obtain ⟨hP1, hP2⟩ := kap243_pi_sq_bounds
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hD : 525 * π ^ 2 - 1622 ≠ 0 := by nlinarith
  have hb : π ^ 2 * kap243_betaB (3 / 2) = (525 * π ^ 2 - 1622) / 100 := by
    have := kap243_C2_three_halves
    unfold kap243_betaB kap243_Eb kap243_Db
    linear_combination this
  have hb' : kap243_betaB (3 / 2) = (525 * π ^ 2 - 1622) / 100 / π ^ 2 := by
    rw [eq_div_iff hπ, mul_comm, hb]
  have hmu : kap243_muB (3 / 2) = 1025 * π ^ 2 / (525 * π ^ 2 - 1622) := by
    rw [kap243_muB, hb', kap243_Eb]
    field_simp
    ring
  refine ⟨by rw [hb']; apply div_pos <;> nlinarith, hmu, fun κ hκ hne hβ ↦ ?_⟩
  rw [hmu, kap243_muB]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hC := (kap243_C2_le hκ {0, 2}).trans_eq (show _ = 2 * (κ ^ 2 * (π ^ 2 / 2) +
      ((1 - 4 * κ ^ 2) + (1 / 4 - 4 * κ ^ 2 / 25))) by norm_num [kap243_ceil]; ring)
    refine kap243_final hβ
      (X := π ^ 2 * (2 * κ) + 2 * (κ ^ 2 * (π ^ 2 / 2) +
        ((1 - 4 * κ ^ 2) + (1 / 4 - 4 * κ ^ 2 / 25)))) ?_ (by norm_num) (by nlinarith) ?_
    · unfold kap243_betaB kap243_Eb kap243_Db
      linarith
    · have h1 : 0 < 3 - 2 * κ := by linarith
      have h2 : 0 < 500 * π ^ 2 * κ + 700 * π ^ 2 - 6906 * κ - 3871 := by
        nlinarith [mul_lt_mul_of_pos_left hlt (by nlinarith : (0 : ℝ) < 6906 - 500 * π ^ 2)]
      unfold kap243_Eb
      nlinarith [mul_pos h1 h2]
  · have hC := (kap243_C2_le hκ {0, 1, 2}).trans_eq (show _ = 2 * (κ ^ 2 * (π ^ 2 / 2) +
      ((1 - 4 * κ ^ 2) + (1 - 4 * κ ^ 2 / 9) + (1 / 4 - 4 * κ ^ 2 / 25))) by
        norm_num [kap243_ceil]; ring)
    refine kap243_final hβ
      (X := π ^ 2 * (2 * κ) + 2 * (κ ^ 2 * (π ^ 2 / 2) +
        ((1 - 4 * κ ^ 2) + (1 - 4 * κ ^ 2 / 9) + (1 / 4 - 4 * κ ^ 2 / 25)))) ?_
      (by norm_num) (by nlinarith) ?_
    · unfold kap243_betaB kap243_Eb kap243_Db
      linarith
    · have h1 : 0 < 2 * κ - 3 := by linarith
      have h2 : 0 < 47139 + 70354 * κ - 4500 * π ^ 2 * κ - 6300 * π ^ 2 := by
        nlinarith [mul_lt_mul_of_pos_left hgt (by nlinarith : (0 : ℝ) < 70354 - 4500 * π ^ 2)]
      unfold kap243_Eb
      nlinarith [mul_pos h1 h2]

/-! ### (c) Ramanujan's `ψ`, `φ`, `ν` -/

/-- `C(κ) = min(1, κ)²/3` for `ψ`, `φ`, `ν`. -/
noncomputable def kap243_Cc (κ : ℝ) : ℝ := min 1 κ ^ 2 / 3

noncomputable def kap243_betaC (κ : ℝ) : ℝ := kap243_Eb κ - kap243_Db κ + kap243_Cc κ

noncomputable def kap243_muC (κ : ℝ) : ℝ := kap243_Eb κ / kap243_betaC κ

/-- **v243 Theorem 261 (c), the optimisation over `κ`.** For `ψ`, `φ`, `ν`, `μ(κ)` has its
unique global minimum on `κ > 0` at `κ* = 1`, with value `3`.
[formalises: v243 Theorem 261 (c, κ-optimality)] -/
theorem kap243_thm261c :
    0 < kap243_betaC 1 ∧ kap243_muC 1 = 3 ∧
    ∀ κ, 0 < κ → κ ≠ 1 → 0 < kap243_betaC κ → kap243_muC 1 < kap243_muC κ := by
  have hb : kap243_betaC 1 = 7 / 3 := by
    norm_num [kap243_betaC, kap243_Eb, kap243_Db, kap243_Cc]
  have hmu : kap243_muC 1 = 3 := by
    rw [kap243_muC, hb]
    norm_num [kap243_Eb]
  refine ⟨by rw [hb]; norm_num, hmu, fun κ hκ hne hβ ↦ ?_⟩
  rw [hmu, kap243_muC, lt_div_iff₀ hβ]
  unfold kap243_betaC kap243_Eb kap243_Db kap243_Cc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_right hlt.le]
    nlinarith
  · rw [min_eq_left hgt.le]
    nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < κ - 1)]

/-! ### (d) Ramanujan's false theta value `Ψ₃` -/

/-- `x_m = max(m/2, (m − 1/2)/κ)` (index shifted: `m ↦ m + 1`). -/
noncomputable def kap243_xD (κ : ℝ) (m : ℕ) : ℝ :=
  max (((m : ℝ) + 1) / 2) (((m : ℝ) + 1 / 2) / κ)

/-- `C(κ) = (2/π²) Σ_{m ≥ 1} x_m⁻²` for `Ψ₃`. -/
noncomputable def kap243_Cd (κ : ℝ) : ℝ := 2 / π ^ 2 * ∑' m : ℕ, 1 / kap243_xD κ m ^ 2

noncomputable def kap243_betaD (κ : ℝ) : ℝ := kap243_Eb κ - kap243_Db κ + kap243_Cd κ

noncomputable def kap243_muD (κ : ℝ) : ℝ := kap243_Eb κ / kap243_betaD κ

lemma kap243_Cd_eq {κ : ℝ} (hκ : 0 < κ) : kap243_Cd κ =
    2 / π ^ 2 * ∑' m : ℕ, min (1 / (((m : ℝ) + 1) / 2) ^ 2) (κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2) := by
  unfold kap243_Cd
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [kap243_xD, kap243_inv_sq_max (by positivity) (div_pos (by positivity) hκ),
    div_pow ((m : ℝ) + 1 / 2) κ 2, one_div_div]

lemma kap243_Cd_le {κ : ℝ} (hκ : 0 < κ) (S : Finset ℕ) :
    π ^ 2 * kap243_Cd κ ≤ 2 * (κ ^ 2 * (π ^ 2 / 2) +
      ∑ m ∈ S, (1 / (((m : ℝ) + 1) / 2) ^ 2 - κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2)) := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  rw [kap243_Cd_eq hκ, ← mul_assoc, show π ^ 2 * (2 / π ^ 2) = 2 by field_simp]
  exact mul_le_mul_of_nonneg_left (kap243_tsum_min_le (fun m ↦ by positivity)
    (fun m ↦ by positivity) (kap243_hasSum_b2 κ) S) (by norm_num)

lemma kap243_Cd_one : kap243_Cd 1 = 1 := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hmin : ∀ m : ℕ, min (1 / (((m : ℝ) + 1) / 2) ^ 2) ((1 : ℝ) ^ 2 / ((m : ℝ) + 1 / 2) ^ 2) =
      if m ∈ (∅ : Finset ℕ) then 1 / (((m : ℝ) + 1) / 2) ^ 2
      else (1 : ℝ) ^ 2 / ((m : ℝ) + 1 / 2) ^ 2 := by
    intro m
    rw [ite_eq_right (by simp), min_eq_right]
    refine kap243_le_inv_sq (by norm_num) (by positivity) (by positivity) ?_
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  rw [kap243_Cd_eq (by norm_num), kap243_tsum_min_eq (kap243_hasSum_b2 1) ∅ hmin]
  field_simp
  simp

/-- **v243 Theorem 261 (d), the optimisation over `κ`.** For `Ψ₃`, `μ(κ)` has its unique
global minimum on `{κ > 0 : β(κ) > 0}` at `κ* = 1`, with value `7/3`.
[formalises: v243 Theorem 261 (d, κ-optimality)] -/
theorem kap243_thm261d :
    0 < kap243_betaD 1 ∧ kap243_muD 1 = 7 / 3 ∧
    ∀ κ, 0 < κ → κ ≠ 1 → 0 < kap243_betaD κ → kap243_muD 1 < kap243_muD κ := by
  obtain ⟨hP1, hP2⟩ := kap243_pi_sq_bounds
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hb : kap243_betaD 1 = 3 := by
    rw [kap243_betaD, kap243_Cd_one, kap243_Eb, kap243_Db]
    norm_num
  have hmu : kap243_muD 1 = 7 / 3 := by
    rw [kap243_muD, hb, kap243_Eb]
    norm_num
  refine ⟨by rw [hb]; norm_num, hmu, fun κ hκ hne hβ ↦ ?_⟩
  rw [hmu, kap243_muD, show (7 / 3 : ℝ) = 7 * π ^ 2 / (3 * π ^ 2) by field_simp]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hC := (kap243_Cd_le hκ ∅).trans_eq (show _ = 2 * (κ ^ 2 * (π ^ 2 / 2)) by simp)
    refine kap243_final hβ (X := π ^ 2 * (2 * κ) + 2 * (κ ^ 2 * (π ^ 2 / 2))) ?_
      (by norm_num) (by positivity) ?_
    · unfold kap243_betaD kap243_Eb kap243_Db
      linarith
    · unfold kap243_Eb
      have h1 : 0 < 1 - κ := by linarith
      nlinarith [mul_pos (mul_pos h1 (by linarith : (0 : ℝ) < 3 + 2 * κ)) (by positivity :
        (0 : ℝ) < π ^ 2)]
  · have hC := (kap243_Cd_le hκ {0}).trans_eq (show _ = 2 * (κ ^ 2 * (π ^ 2 / 2) +
      (4 - 4 * κ ^ 2)) by norm_num; ring)
    refine kap243_final hβ (X := π ^ 2 * (2 * κ) + 2 * (κ ^ 2 * (π ^ 2 / 2) + (4 - 4 * κ ^ 2)))
      ?_ (by norm_num) (by positivity) ?_
    · unfold kap243_betaD kap243_Eb kap243_Db
      linarith
    · have h1 : 0 < κ - 1 := by linarith
      have h2 : 0 < 28 * κ + 28 - 2 * π ^ 2 * κ - 3 * π ^ 2 := by
        nlinarith [mul_lt_mul_of_pos_left hgt (by nlinarith : (0 : ℝ) < 28 - 2 * π ^ 2)]
      unfold kap243_Eb
      nlinarith [mul_pos h1 h2]

/-! ### (e) The `ℚ(√2)` Maass companions `W₂` and `L` -/

/-- `E(κ) = 2 + 4κ` for `W₂` and `L`. -/
noncomputable def kap243_Ee (κ : ℝ) : ℝ := 2 + 4 * κ

/-- `D(κ) = 4 + 2κ²` for `κ ≤ 1` and `3 + 2κ + κ²` for `κ ≥ 1`. -/
noncomputable def kap243_De (κ : ℝ) : ℝ := if κ ≤ 1 then 4 + 2 * κ ^ 2 else 3 + 2 * κ + κ ^ 2

/-- The `κ`-independent part `C₀ = 4/3 − 8/π²` of the divisor (v240 Lemma P324). -/
noncomputable def kap243_C0 : ℝ := 4 / 3 - 8 / π ^ 2

noncomputable def kap243_betaE (κ : ℝ) : ℝ :=
  kap243_Ee κ - kap243_De κ + kap243_C0 + kap243_C2 κ

noncomputable def kap243_muE (κ : ℝ) : ℝ := kap243_Ee κ / kap243_betaE κ

/-- `κ* = (−1 + √((35π² + 96)/(3(π² + 8))))/2 = 0.9347…`. -/
noncomputable def kap243_kstarE : ℝ := (-1 + √((35 * π ^ 2 + 96) / (3 * (π ^ 2 + 8)))) / 2

lemma kap243_C2_eq_S0 {κ : ℝ} (h1 : 1 / 2 ≤ κ) (h2 : κ ≤ 1) :
    π ^ 2 * kap243_C2 κ = 2 * (κ ^ 2 * (π ^ 2 / 2) + (1 - 4 * κ ^ 2)) := by
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hκ : 0 < κ := by linarith
  have hmin : ∀ m : ℕ, min (1 / kap243_ceil m ^ 2) (κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2) =
      if m ∈ ({0} : Finset ℕ) then 1 / kap243_ceil m ^ 2
      else κ ^ 2 / ((m : ℝ) + 1 / 2) ^ 2 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [ite_eq_left (by simp), min_eq_left]
      refine kap243_inv_sq_le (kap243_ceil_pos 0) (by norm_num) ?_
      norm_num [kap243_ceil]
      linarith
    · rw [ite_eq_right (by simp; omega), min_eq_right]
      refine kap243_le_inv_sq hκ.le (kap243_ceil_pos m) (by positivity) ?_
      have := kap243_two_ceil_le m
      have := kap243_ceil_pos m
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  rw [kap243_C2_eq hκ, ← mul_assoc, show π ^ 2 * (2 / π ^ 2) = 2 by field_simp,
    kap243_tsum_min_eq (kap243_hasSum_b2 κ) {0} hmin]
  norm_num [kap243_ceil]
  ring

/-- **v243 Theorem 261 (e), the optimisation over `κ`.** For `W₂` and `L`, `μ(κ)` has its
unique global minimum on `{κ > 0 : β(κ) > 0}` at
`κ* = (−1 + √((35π² + 96)/(3(π² + 8))))/2`, with value
`4π²/(5π² + 8 − √((π² + 8)(35π² + 96)/3))`.
[formalises: v243 Theorem 261 (e, κ-optimality)] -/
theorem kap243_thm261e :
    0 < kap243_betaE kap243_kstarE ∧
    kap243_muE kap243_kstarE =
      4 * π ^ 2 / (5 * π ^ 2 + 8 - √((π ^ 2 + 8) * (35 * π ^ 2 + 96) / 3)) ∧
    ∀ κ, 0 < κ → κ ≠ kap243_kstarE → 0 < kap243_betaE κ →
      kap243_muE kap243_kstarE < kap243_muE κ := by
  obtain ⟨hP1, hP2⟩ := kap243_pi_sq_bounds
  have hπ : π ^ 2 ≠ 0 := by positivity
  have hC0 : π ^ 2 * kap243_C0 = 4 * π ^ 2 / 3 - 8 := by
    unfold kap243_C0
    field_simp
  set P := π ^ 2 with hPdef
  have hP0 : 0 < P := by linarith
  set s := √((35 * P + 96) / (3 * (P + 8))) with hsdef
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = (35 * P + 96) / (3 * (P + 8)) := sq_sqrt (by positivity)
  have hrel : 3 * (P + 8) * s ^ 2 = 35 * P + 96 := by
    rw [hs2]
    field_simp
  have hs_lo : 2 < s := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 h 2)
      (by linarith : (0 : ℝ) ≤ 3 * (P + 8))]
  have hs_hi : s < 3 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2)
      (by linarith : (0 : ℝ) ≤ 3 * (P + 8))]
  have hk : kap243_kstarE = (s - 1) / 2 := by
    rw [kap243_kstarE, ← hPdef, ← hsdef]
    ring
  have hX : ((P + 8) * s) ^ 2 = (P + 8) * (35 * P + 96) / 3 := by
    linear_combination ((P + 8) / 3) * hrel
  have hsq : √((P + 8) * (35 * P + 96) / 3) = (P + 8) * s := by
    rw [← hX]
    exact sqrt_sq (by positivity)
  have hT : (P + 8) * s < 5 * P + 8 :=
    kap243_lt_of_sq (by linarith) (by rw [hX]; nlinarith)
  have hg1 : 6 * ((P + 8) * s) < 104 + 62 * P / 3 :=
    kap243_lt_of_sq (by linarith) (by rw [mul_pow, hX]; nlinarith)
  have hg1' : 4 * ((P + 8) * s) < 96 + 12 * P :=
    kap243_lt_of_sq (by linarith) (by rw [mul_pow, hX]; nlinarith)
  set T := 5 * P + 8 - (P + 8) * s with hTdef
  have hT0 : 0 < T := by linarith
  -- the value at `κ*`
  have hks1 : (s - 1) / 2 ≤ 1 := by linarith
  have hks2 : 1 / 2 ≤ (s - 1) / 2 := by linarith
  have hβs : P * kap243_betaE ((s - 1) / 2) = T * s / 2 := by
    have hC := kap243_C2_eq_S0 hks2 hks1
    rw [← hPdef] at hC
    unfold kap243_betaE kap243_Ee kap243_De
    rw [ite_eq_left hks1]
    linear_combination hC0 + hC + (1 / 12) * hrel
  have hβs' : kap243_betaE ((s - 1) / 2) = T * s / 2 / P := by
    rw [eq_div_iff hP0.ne', mul_comm, hβs]
  have hmu : kap243_muE ((s - 1) / 2) = 4 * P / T := by
    rw [kap243_muE, hβs', kap243_Ee]
    field_simp
    ring
  rw [hk, hsq]
  refine ⟨by rw [hβs']; positivity, hmu, fun κ hκ hne hβ ↦ ?_⟩
  rw [hmu, kap243_muE]
  rcases le_or_gt κ 1 with h1 | h1
  · have hC := (kap243_C2_le hκ {0}).trans_eq (show _ = 2 * (κ ^ 2 * (P / 2) +
      (1 - 4 * κ ^ 2)) by norm_num [kap243_ceil]; ring)
    refine kap243_final hβ
      (X := -P * κ ^ 2 + 4 * P * κ - 2 * P / 3 - 8 * κ ^ 2 - 6) ?_ (by norm_num) hT0 ?_
    · unfold kap243_betaE kap243_Ee kap243_De
      rw [ite_eq_left h1]
      linear_combination hC0 + hC
    · have hne' : κ - (s - 1) / 2 ≠ 0 := sub_ne_zero.2 hne
      have hpos : 0 < 4 * (P + 8) * (κ - (s - 1) / 2) ^ 2 := by positivity
      have hid : kap243_Ee κ * T - 4 * (-P * κ ^ 2 + 4 * P * κ - 2 * P / 3 - 8 * κ ^ 2 - 6) =
          4 * (P + 8) * (κ - (s - 1) / 2) ^ 2 := by
        unfold kap243_Ee
        linear_combination (-1 / 3) * hrel
      linarith
  · have hC := (kap243_C2_le hκ {0}).trans_eq (show _ = 2 * (κ ^ 2 * (P / 2) +
      (1 - 4 * κ ^ 2)) by norm_num [kap243_ceil]; ring)
    refine kap243_final hβ (X := 2 * P * κ + P / 3 - 8 * κ ^ 2 - 6) ?_ (by norm_num) hT0 ?_
    · unfold kap243_betaE kap243_Ee kap243_De
      rw [ite_eq_right (not_le.2 h1)]
      linear_combination hC0 + hC
    · unfold kap243_Ee
      have hk1 : 0 < κ - 1 := by linarith
      nlinarith [mul_pos hk1 (by linarith : (0 : ℝ) < 96 + 12 * P - 4 * ((P + 8) * s)),
        sq_nonneg (κ - 1)]

end MockTheta.V243
