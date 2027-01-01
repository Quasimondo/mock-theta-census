module

public import MockTheta.K154Moments
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.JacobiTriangular
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v158: the reciprocal of the theta function (Lemma P153)

`h(μ) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nμ}` (`km_hh`), `r_{−μ} = h(μ)` and `r_m = Q^m·h(m)` for
`m ≥ 1` (`km_rr`), `T_c = (−1)^c Q^{c(c+1)/2}` (`km_T`), with `Q = s²` in `K⟦s⟧`.
Lemma P153: `Q^m r_m + Q r_{m−1} = Q^m`, and `Σ_c T_c r_{N−c} = δ_{N,0}·(Q)∞³` (Θ″·R = (Q)∞³),
the latter from Jacobi's identity (RogersRamanujan's `hasSum_qPochhammerInf_self_pow_three`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `h(μ) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nμ}` (v157), `Q = s²`. -/
noncomputable def km_hh (μ : ℕ) : K⟦X⟧ :=
  ∑' n : ℕ, (-1) ^ n * X ^ (n * (n + 1) + 2 * n * μ)

/-- `r_m` of v158: `r_{−μ} = h(μ)` for `μ ≥ 0`, and for `m ≥ 1`
`r_m = −Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+nm}`, which is `Q^m·h(m)` (`n ↦ n + 1`). -/
noncomputable def km_rr (m : ℤ) : K⟦X⟧ :=
  if m ≤ 0 then km_hh (-m).toNat else X ^ (2 * m.toNat) * km_hh m.toNat

/-- `T_c = (−1)^c Q^{c(c+1)/2}`, the coefficients of `Θ″ = Σ_c T_c w^c`. -/
noncomputable def km_T (c : ℤ) : K⟦X⟧ := (c.negOnePow : K⟦X⟧) * X ^ (c * (c + 1)).toNat

/-- `T_c·Q^{−c} = (−1)^c Q^{c(c−1)/2}`. -/
noncomputable def km_T' (c : ℤ) : K⟦X⟧ := (c.negOnePow : K⟦X⟧) * X ^ (c * (c - 1)).toNat

lemma km_tendsto_tri (a : ℤ) : Tendsto (fun c : ℤ ↦ (c * (c + a)).toNat) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ) - |a|) (b + |a|)).subset fun c hc ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hc
  have h1 : c * (c + a) < b := by omega
  have ha := abs_nonneg a
  rw [Set.mem_Icc]
  have h0 := neg_abs_le a
  have h0' := le_abs_self a
  constructor
  · by_contra h
    have h3 : 1 ≤ -(c + a) := by omega
    have h4 : (b : ℤ) ≤ -c := by omega
    nlinarith [mul_le_mul_of_nonneg_left h3 (by omega : (0 : ℤ) ≤ -c)]
  · by_contra h
    have h3 : 1 ≤ c + a := by omega
    have h4 : (b : ℤ) ≤ c := by omega
    nlinarith [mul_le_mul_of_nonneg_left h3 (by omega : (0 : ℤ) ≤ c)]

lemma km_summable_hh (μ : ℕ) :
    Summable (fun n : ℕ ↦ (-1 : K⟦X⟧) ^ n * X ^ (n * (n + 1) + 2 * n * μ)) :=
  km_summable (n := fun n ↦ n) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) fun n ↦
    Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _

lemma km_hasSum_hh (μ : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : K⟦X⟧) ^ n * X ^ (n * (n + 1) + 2 * n * μ)) (km_hh μ) :=
  (km_summable_hh μ).hasSum

/-- `h(μ) + Q^{μ+1}·h(μ + 1) = 1`. -/
lemma km_hh_rel (μ : ℕ) : km_hh (K := K) μ + X ^ (2 * (μ + 1)) * km_hh (μ + 1) = 1 := by
  have h := (hasSum_nat_add_iff' 1).2 (km_hasSum_hh (K := K) μ)
  simp only [range_one, sum_singleton, pow_zero, one_mul, zero_mul, mul_zero, add_zero] at h
  have h2 := ((km_hasSum_hh (K := K) (μ + 1)).mul_left (X ^ (2 * (μ + 1)))).neg
  have e : (fun n : ℕ ↦ -(X ^ (2 * (μ + 1)) * ((-1 : K⟦X⟧) ^ n *
      X ^ (n * (n + 1) + 2 * n * (μ + 1))))) =
      fun n : ℕ ↦ (-1 : K⟦X⟧) ^ (n + 1) * X ^ ((n + 1) * (n + 1 + 1) + 2 * (n + 1) * μ) := by
    funext n
    rw [show (n + 1) * (n + 1 + 1) + 2 * (n + 1) * μ =
      2 * (μ + 1) + (n * (n + 1) + 2 * n * (μ + 1)) by ring, pow_add, pow_succ]
    ring
  rw [e] at h2
  linear_combination h.unique h2

lemma km_rr_neg (μ : ℕ) : km_rr (K := K) (-μ) = km_hh μ := by
  simp [km_rr]

lemma km_rr_nat (μ : ℕ) : km_rr (K := K) μ = X ^ (2 * μ) * km_hh μ := by
  rcases Nat.eq_zero_or_pos μ with h | h
  · subst h; simp [km_rr]
  · simp only [km_rr, show ¬ ((μ : ℤ) ≤ 0) by omega, ↓reduceIte, Int.toNat_natCast]

/-- `↑(Xⁿ) = sⁿ` in `K((s))`. -/
lemma km_coe_X_pow (e : ℤ) (he : 0 ≤ e) :
    HahnSeries.ofPowerSeries ℤ K ((X : K⟦X⟧) ^ e.toNat) = sL ^ e := by
  rw [map_pow, show HahnSeries.ofPowerSeries ℤ K X = sL from rfl, ← zpow_natCast,
    Int.toNat_of_nonneg he]

lemma km_Qt_zpow (m : ℤ) : (Qt : K⸨X⸩) ^ m = sL ^ (2 * m) := by
  rw [Qt_eq, ← zpow_mul]

/-- **Lemma P153 (i)** (v158). `Q^m·r_m + Q·r_{m−1} = Q^m` for every integer `m`.

Scope: in `K((s))`, `K` any field, `Q = s²` (`Qt`), `r_m` as power series in `s` (`km_rr`,
coerced); for `m ≥ 1`, `r_m` is written `Q^m·h(m)`, equal to the addendum's
`−Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+nm}` after `n ↦ n + 1`.

[formalises: v158 Lemma P153 (i)] -/
theorem lemmaP153_i (m : ℤ) :
    (Qt : K⸨X⸩) ^ m * HahnSeries.ofPowerSeries ℤ K (km_rr m) +
      Qt * HahnSeries.ofPowerSeries ℤ K (km_rr (m - 1)) = Qt ^ m := by
  rcases le_or_gt m 0 with hm | hm
  · obtain ⟨μ, rfl⟩ : ∃ μ : ℕ, m = -μ := ⟨(-m).toNat, by omega⟩
    rw [show -(μ : ℤ) - 1 = -((μ + 1 : ℕ) : ℤ) by push_cast; ring, km_rr_neg, km_rr_neg]
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (km_hh_rel (K := K) μ)
    simp only [map_add, map_mul, map_one, map_pow] at h
    rw [show HahnSeries.ofPowerSeries ℤ K X = sL from rfl] at h
    have e1 : (Qt : K⸨X⸩) ^ (-(μ : ℤ)) * sL ^ (2 * (μ + 1)) = Qt := by
      rw [km_Qt_zpow, Qt_eq, ← zpow_natCast, ← zpow_add₀ sL_ne_zero]
      congr 1; push_cast; ring
    linear_combination (Qt : K⸨X⸩) ^ (-(μ : ℤ)) * h -
      HahnSeries.ofPowerSeries ℤ K (km_hh (μ + 1)) * e1
  · obtain ⟨μ, rfl⟩ : ∃ μ : ℕ, m = μ + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [show (μ : ℤ) + 1 - 1 = μ by ring, show (μ : ℤ) + 1 = ((μ + 1 : ℕ) : ℤ) by push_cast; ring,
      km_rr_nat, km_rr_nat]
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (km_hh_rel (K := K) μ)
    simp only [map_add, map_mul, map_one, map_pow] at h ⊢
    rw [show HahnSeries.ofPowerSeries ℤ K X = sL from rfl] at h ⊢
    have e1 : (Qt : K⸨X⸩) ^ (((μ + 1 : ℕ) : ℤ)) = sL ^ (2 * (μ + 1)) := by
      rw [km_Qt_zpow, ← zpow_natCast]; congr 1
    have e2 : (Qt : K⸨X⸩) * sL ^ (2 * μ) = sL ^ (2 * (μ + 1)) := by
      rw [Qt_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ sL_ne_zero]
      congr 1; push_cast; ring
    rw [e1]
    linear_combination (sL : K⸨X⸩) ^ (2 * (μ + 1)) * h +
      HahnSeries.ofPowerSeries ℤ K (km_hh μ) * e2

lemma km_negOnePow_nat (n : ℕ) : (((n : ℤ).negOnePow : ℤ) : K⟦X⟧) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, ih, pow_succ,
      mul_neg_one]

lemma km_tri_nonneg (c : ℤ) : 0 ≤ c * (c + 1) := by
  rcases le_or_gt 0 c with h | h <;> nlinarith

lemma km_coe_T (c : ℤ) : HahnSeries.ofPowerSeries ℤ K (km_T c) =
    (((c.negOnePow : ℤ) : K⟦X⟧) : K⸨X⸩) * sL ^ (c * (c + 1)) := by
  rw [km_T, map_mul, km_coe_X_pow _ (km_tri_nonneg c)]

lemma km_coe_T' (c : ℤ) : HahnSeries.ofPowerSeries ℤ K (km_T' c) =
    (((c.negOnePow : ℤ) : K⟦X⟧) : K⸨X⸩) * sL ^ (c * (c - 1)) := by
  rw [km_T', map_mul, km_coe_X_pow _ (by nlinarith [km_tri_nonneg (c - 1)])]

lemma km_summable_T (N : ℤ) : Summable (fun c : ℤ ↦ km_T (K := K) c * km_rr (N - c)) :=
  km_summable (n := fun c ↦ (c * (c + 1)).toNat) (km_tendsto_tri 1) fun c ↦ by
    unfold km_T
    exact Dvd.dvd.mul_right (dvd_mul_left ((X : K⟦X⟧) ^ (c * (c + 1)).toNat)
      (((c.negOnePow : ℤ) : K⟦X⟧))) _

lemma km_hasSum_T' : HasSum (km_T' (K := K)) 0 := by
  have hs : Summable (km_T' (K := K)) :=
    km_summable (n := fun c ↦ (c * (c - 1)).toNat)
      (by simpa [sub_eq_add_neg] using km_tendsto_tri (-1)) fun c ↦ dvd_mul_left _ _
  have hb := (hs.comp_injective (f := km_T' (K := K))
    (i := fun n : ℕ ↦ -((n : ℤ) + 1)) fun a b h ↦ by simp at h; omega).hasSum
  have h2 : HasSum (fun n : ℕ ↦ km_T' (K := K) ((n + 2 : ℕ) : ℤ))
      (-(∑' n : ℕ, km_T' (K := K) (-((n : ℤ) + 1))) - ∑ i ∈ range 2, km_T' (K := K) i) := by
    have : ∑ i ∈ range 2, km_T' (K := K) i = 0 := by
      simp [km_T', Finset.sum_range_succ]
    rw [this, sub_zero]
    refine hb.neg.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, km_T']
    rw [show ((n + 2 : ℕ) : ℤ) * ((n + 2 : ℕ) - 1) = -((n : ℤ) + 1) * (-((n : ℤ) + 1) - 1) by
      push_cast; ring, show ((n + 2 : ℕ) : ℤ) = -((n : ℤ) + 1) + 1 + 2 * (n + 1) by
      push_cast; ring, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul,
      Int.negOnePow_one]
    simp
  have := ((hasSum_nat_add_iff' 2).1 h2).of_nat_of_neg_add_one hb
  simp only [Function.comp_def] at this
  rwa [neg_add_cancel] at this

/-- The relation behind Lemma P153 (ii): `Q^N·p_N = p_N` in `K((s))`. -/
lemma km_Qt_p (N : ℤ) : (Qt : K⸨X⸩) ^ N * HahnSeries.ofPowerSeries ℤ K
    (∑' c : ℤ, km_T c * km_rr (N - c)) =
      HahnSeries.ofPowerSeries ℤ K (∑' c : ℤ, km_T c * km_rr (N - c)) := by
  set p := ∑' c : ℤ, km_T (K := K) c * km_rr (N - c)
  have hA := hasSum_coe (km_summable_T (K := K) N).hasSum
  have hL := hA.mul_left ((Qt : K⸨X⸩) ^ N)
  have hR1 : HasSum (fun c : ℤ ↦ HahnSeries.ofPowerSeries ℤ K
      (km_T (c + 1) * km_rr (N - (c + 1)))) (HahnSeries.ofPowerSeries ℤ K p) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.2 hA
  have hR2 : HasSum (fun c : ℤ ↦ -((Qt : K⸨X⸩) ^ N * HahnSeries.ofPowerSeries ℤ K
      (km_T' (c + 1)))) 0 := by
    have := ((hasSum_coe (km_hasSum_T' (K := K))).mul_left ((Qt : K⸨X⸩) ^ N)).neg
    rw [map_zero, mul_zero, neg_zero] at this
    exact (Equiv.addRight (1 : ℤ)).hasSum_iff.2 this
  have hS := hR2.add hR1
  rw [zero_add] at hS
  refine hL.unique (hS.congr_fun fun c ↦ ?_)
  have hi := lemmaP153_i (K := K) (N - c)
  rw [show N - c - 1 = N - (c + 1) by ring] at hi
  simp only [map_mul, km_coe_T, km_coe_T', km_Qt_zpow] at hi ⊢
  rw [Qt_eq] at hi
  rw [Int.negOnePow_succ, Units.val_neg, Int.cast_neg, map_neg]
  have e1 : (sL : K⸨X⸩) ^ (2 * N) * sL ^ (c * (c + 1)) =
      sL ^ (c * (c + 1) + 2 * c) * sL ^ (2 * (N - c)) := by
    rw [← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero]; ring_nf
  have e2 : (sL : K⸨X⸩) ^ (c * (c + 1) + 2 * c) * sL ^ (2 : ℤ) =
      sL ^ ((c + 1) * (c + 1 + 1)) := by
    rw [← zpow_add₀ sL_ne_zero]; ring_nf
  have e3 : (sL : K⸨X⸩) ^ (2 * N) * sL ^ ((c + 1) * (c + 1 - 1)) =
      sL ^ (c * (c + 1) + 2 * c) * sL ^ (2 * (N - c)) := by
    rw [← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero]; ring_nf
  set ε : K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K ((c.negOnePow : ℤ) : K⟦X⟧)
  linear_combination ε * sL ^ (c * (c + 1) + 2 * c) * hi +
    ε * HahnSeries.ofPowerSeries ℤ K (km_rr (N - c)) * e1 -
    ε * HahnSeries.ofPowerSeries ℤ K (km_rr (N - (c + 1))) * e2 - ε * e3

lemma km_eq_zero_of_Qt (n : ℕ) (hn : 0 < n) (p : K⟦X⟧)
    (h : (Qt : K⸨X⸩) ^ (n : ℤ) * HahnSeries.ofPowerSeries ℤ K p =
      HahnSeries.ofPowerSeries ℤ K p) : p = 0 := by
  rw [zpow_natCast, Qt, ← map_pow, ← map_mul] at h
  have h' := HahnSeries.ofPowerSeries_injective h
  have hne : (1 : K⟦X⟧) - (X ^ 2) ^ n ≠ 0 := fun h0 ↦ by
    have := congrArg constantCoeff h0
    simp [hn.ne'] at this
  have : ((1 : K⟦X⟧) - (X ^ 2) ^ n) * p = 0 := by linear_combination -h'
  exact (mul_eq_zero.1 this).resolve_left hne

/-- The double sums of `p₀`. -/
noncomputable def km_F1 (q : ℕ × ℕ) : K⟦X⟧ :=
  (-1) ^ (q.1 + q.2) * X ^ ((q.1 + q.2) * (q.1 + q.2 + 1))

noncomputable def km_F2 (q : ℕ × ℕ) : K⟦X⟧ :=
  -((-1) ^ (q.1 + q.2) * X ^ ((q.1 + q.2 + 1) * (q.1 + q.2 + 2)))

lemma km_summable_F1 : Summable (km_F1 (K := K)) :=
  km_summable (n := fun q ↦ q.1 + q.2) tendsto_add_cofinite fun q ↦
    Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _

lemma km_summable_F2 : Summable (km_F2 (K := K)) :=
  km_summable (n := fun q ↦ q.1 + q.2) tendsto_add_cofinite fun q ↦
    (Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _).neg_right

lemma km_fiber1 (n : ℕ) :
    HasSum (fun j ↦ km_F1 (K := K) (n, j)) (km_T n * km_rr (0 - n)) := by
  rw [zero_sub, km_rr_neg]
  refine ((km_hasSum_hh (K := K) n).mul_left (km_T n)).congr_fun fun j ↦ ?_
  rw [km_T, km_negOnePow_nat, show ((n : ℤ) * (n + 1)).toNat = n * (n + 1) by
    rw [show (n : ℤ) * (n + 1) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast],
    km_F1]
  simp only
  rw [show (n + j) * (n + j + 1) = n * (n + 1) + (j * (j + 1) + 2 * j * n) by ring, pow_add,
    pow_add]
  ring

lemma km_fiber2 (n : ℕ) :
    HasSum (fun j ↦ km_F2 (K := K) (n, j))
      (km_T (K := K) (-((n : ℤ) + 1)) * km_rr (0 - -((n : ℤ) + 1))) := by
  rw [show (0 : ℤ) - -((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, km_rr_nat,
    ← mul_assoc]
  refine ((km_hasSum_hh (K := K) (n + 1)).mul_left
    (km_T (K := K) (-((n : ℤ) + 1)) * X ^ (2 * (n + 1)))).congr_fun fun j ↦ ?_
  rw [km_T, Int.negOnePow_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    km_negOnePow_nat, show (-((n + 1 : ℕ) : ℤ) * (-((n + 1 : ℕ) : ℤ) + 1)).toNat = (n + 1) * n by
    rw [show -((n + 1 : ℕ) : ℤ) * (-((n + 1 : ℕ) : ℤ) + 1) = (((n + 1) * n : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast], km_F2]
  simp only
  rw [show (n + j + 1) * (n + j + 2) =
    (n + 1) * n + (2 * (n + 1) + (j * (j + 1) + 2 * j * (n + 1))) by ring, pow_add, pow_add,
    pow_add, pow_succ]
  ring

/-- Jacobi's identity with `q = Q = s²`: `Σ_M (−1)^M (2M + 1)·Q^{M(M+1)/2} = (Q)∞³`. -/
lemma km_jacobi : HasSum (fun M : ℕ ↦ (-1 : K⟦X⟧) ^ M * (2 * (M : K⟦X⟧) + 1) * X ^ (M * (M + 1)))
    (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3) := by
  refine (hasSum_qPochhammerInf_self_pow_three (q := (X : K⟦X⟧) ^ 2) isTopNil_X2).congr_fun
    fun M ↦ ?_
  rw [← pow_mul, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self M).two_dvd)]
  ring

lemma km_p0 : HasSum (fun c : ℤ ↦ km_T (K := K) c * km_rr (0 - c))
    (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3) := by
  have h1 := km_summable_F1 (K := K) |>.hasSum.prod_fiberwise (km_fiber1 (K := K))
  have h2 := km_summable_F2 (K := K) |>.hasSum.prod_fiberwise (km_fiber2 (K := K))
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun c : ℤ ↦ km_T (K := K) c * km_rr (0 - c)) h1 h2
  convert h using 1
  -- the value
  set u : ℕ → K⟦X⟧ := fun M ↦ (-1) ^ M * X ^ (M * (M + 1)) with hu
  have hsA : Summable (fun M : ℕ ↦ ((M : K⟦X⟧) + 1) * u M) :=
    km_summable (n := fun M ↦ M) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) fun M ↦
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _) _
  have hsB : Summable (fun M : ℕ ↦ (M : K⟦X⟧) * u M) :=
    km_summable (n := fun M ↦ M) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id) fun M ↦
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _) _
  have hJ := (hsA.hasSum.add hsB.hasSum).unique
    (km_jacobi.congr_fun fun M ↦ by simp only [hu]; ring)
  have hB1 := (hasSum_nat_add_iff' 1).2 hsB.hasSum
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at hB1
  have hT := hsA.hasSum.add hB1
  have hD := hasSum_antidiag
    ((km_summable_F1 (K := K)).hasSum.add (km_summable_F2 (K := K)).hasSum)
  rw [← hJ]
  refine (hD.unique (hT.congr_fun fun M ↦ ?_)).symm
  rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : K⟦X⟧) ^ M * X ^ (M * (M + 1)) -
      (-1) ^ M * X ^ ((M + 1) * (M + 2))) fun q hq ↦ by
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    simp only [km_F1, km_F2, hq]
    ring, sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  simp only [hu]
  push_cast
  rw [show (M + 1) * (M + 1 + 1) = (M + 1) * (M + 2) by ring, pow_succ (-1 : K⟦X⟧) M]
  ring

/-- **Lemma P153 (ii)** (v158). For every integer `N`, `Σ_c (−1)^c Q^{c(c+1)/2}·r_{N−c}` (the
coefficient of `w^N` in `Θ″·R`) is `(Q)∞³` for `N = 0` and `0` otherwise.

Scope: in `K⟦s⟧`, `K` any field, `Q = s²`; `T_c` is `km_T`, `r_m` is `km_rr` (for `m ≥ 1` as
`Q^m·h(m)`); the sum over `c ∈ ℤ` is a `HasSum`. Jacobi's identity is RogersRamanujan's
`hasSum_qPochhammerInf_self_pow_three`, so nothing is assumed.

[formalises: v158 Lemma P153 (ii)] -/
theorem lemmaP153_ii (N : ℤ) : HasSum (fun c : ℤ ↦ km_T (K := K) c * km_rr (N - c))
    (if N = 0 then ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 else 0) := by
  split_ifs with hN
  · subst hN; exact km_p0
  convert (km_summable_T (K := K) N).hasSum using 1
  have h := km_Qt_p (K := K) N
  set p := ∑' c : ℤ, km_T (K := K) c * km_rr (N - c)
  rcases lt_or_gt_of_ne hN with hN | hN
  · refine (km_eq_zero_of_Qt (-N).toNat (by omega) p ?_).symm
    rw [show ((-N).toNat : ℤ) = -N by omega]
    conv_lhs => rw [← h]
    rw [← mul_assoc, ← zpow_add₀ Qt_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  · refine (km_eq_zero_of_Qt N.toNat (by omega) p ?_).symm
    rwa [show (N.toNat : ℤ) = N by omega]

/-- **Lemma P153** (v158), both parts: (i) `Q^m r_m + Q r_{m−1} = Q^m`, (ii) `Θ″·R = (Q)∞³`
coefficient by coefficient.

Scope: as in `lemmaP153_i` (in `K((s))`) and `lemmaP153_ii` (in `K⟦s⟧`); `K` any field,
`Q = s²`; Jacobi's identity from RogersRamanujan.

[formalises: v158 Lemma P153] -/
theorem lemmaP153 :
    (∀ m : ℤ, (Qt : K⸨X⸩) ^ m * HahnSeries.ofPowerSeries ℤ K (km_rr m) +
      Qt * HahnSeries.ofPowerSeries ℤ K (km_rr (m - 1)) = Qt ^ m) ∧
    ∀ N : ℤ, HasSum (fun c : ℤ ↦ km_T (K := K) c * km_rr (N - c))
      (if N = 0 then ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 else 0) :=
  ⟨lemmaP153_i, lemmaP153_ii⟩

end MockTheta.KM
