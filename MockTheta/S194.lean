module

public import MockTheta.S201
public import MockTheta.ZSeries
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v194 Theorem 204: identity (VII), `𝒥(r) + 𝒦(r) = ψ(r)·(r²; r⁴)∞·𝒪(r)`

In `K[[r]]` (`r = X`, `Q = r²`):
`𝒥 = Σ_{m≥0} r^{2m²+m}/(−Q; Q)_m`, `𝒦 = 2Σ_{n≥0} r^{(n+1)²}(−Q; Q)_n`,
`ψ = Σ_{n≥0} r^{n(n+1)/2}`, `𝒪 = Σ_k r^{k(k+1)/2}/(Q; Q)_k`.

The proof of v194 (Lemma P201 at `z = r`): the double series
`F(m, k) = r^{m² + (m+k)(m+k+1)}/(Q; Q)_k` over `m ∈ ℤ`, `k ≥ 0`. Its rows are
`(−Q; Q)∞` times the terms of `𝒥` (`m ≥ 0`, Euler) and of `𝒦` (`m = −n−1`, Euler at
`x = Q^{−n}`, here the recurrence `L_{a+1} = (1 + Q^a)L_a` of `L_a = Σ_k Q^{T(k+1−a)}/(Q)_k`);
its columns are `r^{k(k+1)/2}ψ(r)/(Q)_k` (a shift of the theta series `Σ_{n∈ℤ} r^{2n²+n} = ψ`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma rk_int_tri (x : ℤ) : 0 ≤ x * (x + 1) := by
  rcases le_or_gt 0 x with h | h
  · positivity
  · nlinarith

lemma rk_pow_toNat (a : ℕ) (w z : ℤ) (hw : 0 ≤ w) (h : (a : ℤ) + w = z) :
    (X : K⟦X⟧) ^ a * X ^ w.toNat = X ^ z.toNat := by
  rw [← pow_add]; congr 1; omega

/-! ## Euler's `(−Q; Q)∞(Q; Q²)∞ = 1` -/

lemma rk_isTopNil_X4 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 4) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 4).mpr (by norm_num)

lemma rk_euler_odd : (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ * ((X : K⟦X⟧) ^ 2; X ^ 4)_∞ = 1 := by
  have hq := isTopNil_X2 (K := K)
  have hq2 : IsTopologicallyNilpotent (((X : K⟦X⟧) ^ 2) ^ 2) := by
    rw [← pow_mul]; exact rk_isTopNil_X4
  set Q : K⟦X⟧ := X ^ 2 with hQ
  have e1 : (-Q; Q)_∞ * (Q; Q)_∞ = (Q ^ 2; Q ^ 2)_∞ := by
    rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2,
      ← (multipliable_one_sub_mul_pow hq).tprod_mul (multipliable_one_sub_mul_pow hq)]
    exact tprod_congr fun i ↦ by ring
  have e2 : (Q; Q)_∞ = (Q; Q ^ 2)_∞ * (Q ^ 2; Q ^ 2)_∞ := by
    have he : Multipliable fun k : ℕ ↦ 1 - Q * Q ^ (2 * k) :=
      (multipliable_one_sub_mul_pow hq2 (a := Q)).congr fun k ↦ by rw [pow_mul]
    have ho : Multipliable fun k : ℕ ↦ 1 - Q * Q ^ (2 * k + 1) :=
      (multipliable_one_sub_mul_pow hq2 (a := Q ^ 2)).congr fun k ↦ by ring
    rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2, qPochhammerInf_eq_tprod hq2,
      ← tprod_even_mul_odd (f := fun i ↦ 1 - Q * Q ^ i) he ho]
    congr 1 <;> exact tprod_congr fun i ↦ by ring
  have hne : (Q ^ 2; Q ^ 2)_∞ ≠ 0 := (isUnit_qPochhammerInf hq2 hq2).ne_zero
  have h4 : (X : K⟦X⟧) ^ 4 = Q ^ 2 := by rw [hQ, ← pow_mul]
  rw [h4]
  refine mul_right_cancel₀ hne ?_
  rw [one_mul, mul_assoc, ← e2, e1]

/-! ## The theta series `Σ_{n∈ℤ} r^{2n²+n} = ψ` -/

/-- `ψ(r) = Σ_{n≥0} r^{n(n+1)/2}`. -/
noncomputable def rk_ψ : K⟦X⟧ := ∑' n : ℕ, X ^ (n * (n + 1) / 2)

lemma rk_hasSum_ψ : HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (n * (n + 1) / 2)) rk_ψ :=
  (summable_of_dvd fun n ↦ pow_dvd_pow _ (by
    rcases n with _ | n
    · simp
    · rw [Nat.le_div_iff_mul_le two_pos]; nlinarith)).hasSum

lemma rk_tri_even (j : ℕ) : 2 * j * (2 * j + 1) / 2 = j * (2 * j + 1) := by
  rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]

lemma rk_tri_odd (j : ℕ) : (2 * j + 1) * (2 * j + 1 + 1) / 2 = (2 * j + 1) * (j + 1) := by
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, mul_left_comm,
    Nat.mul_div_cancel_left _ two_pos]

lemma rk_hasSum_theta : HasSum (fun n : ℤ ↦ (X : K⟦X⟧) ^ (2 * n ^ 2 + n).toNat) rk_ψ := by
  have hA : Summable fun j : ℕ ↦ (X : K⟦X⟧) ^ (j * (2 * j + 1)) :=
    summable_of_dvd fun j ↦ pow_dvd_pow _ (by nlinarith)
  have hB : Summable fun j : ℕ ↦ (X : K⟦X⟧) ^ ((2 * j + 1) * (j + 1)) :=
    summable_of_dvd fun j ↦ pow_dvd_pow _ (by nlinarith)
  have h1 : HasSum (fun n : ℕ ↦ (X : K⟦X⟧) ^ (n * (n + 1) / 2)) (∑' j, (X : K⟦X⟧) ^
      (j * (2 * j + 1)) + ∑' j, (X : K⟦X⟧) ^ ((2 * j + 1) * (j + 1))) :=
    HasSum.even_add_odd (hA.hasSum.congr_fun fun j ↦ by simp only [rk_tri_even])
      (hB.hasSum.congr_fun fun j ↦ by simp only [rk_tri_odd])
  rw [rk_hasSum_ψ.unique h1]
  refine HasSum.of_nat_of_neg_add_one (hA.hasSum.congr_fun fun j ↦ ?_)
    (hB.hasSum.congr_fun fun j ↦ ?_)
  · congr 1
    have : (2 * ((j : ℕ) : ℤ) ^ 2 + (j : ℤ)) = ((j * (2 * j + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  · congr 1
    have : (2 * (-((j : ℤ) + 1)) ^ 2 + -((j : ℤ) + 1)) = (((2 * j + 1) * (j + 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]

lemma rk_theta_nonneg (n : ℤ) : 0 ≤ 2 * n ^ 2 + n := by nlinarith [rk_int_tri n]

/-! ## The double series -/

/-- The exponent `m² + (m+k)(m+k+1)`. -/
noncomputable def rk_E204 (p : ℤ × ℕ) : ℕ := (p.1 ^ 2 + (p.1 + p.2) * (p.1 + p.2 + 1)).toNat

/-- `F(m, k) = r^{m² + (m+k)(m+k+1)}/(Q; Q)_k`. -/
noncomputable def rk_F204 (p : ℤ × ℕ) : K⟦X⟧ := X ^ rk_E204 p * Pinv p.2

lemma rk_summable_F204 : Summable (rk_F204 (K := K)) := by
  refine summable_of_dvd' (n := rk_E204) ?_ fun p ↦ dvd_mul_right _ _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine ((Set.finite_Icc (-(b : ℤ)) b).prod (Set.finite_Iic b)).subset fun p hp ↦ ?_
  obtain ⟨m, k⟩ := p
  simp only [Set.mem_ofPred_eq, not_le, rk_E204] at hp
  have h1 := rk_int_tri m
  have h2 := rk_int_tri (m - 1)
  have h3 := sq_nonneg (m + k)
  have h4 : m + k ≤ (m + k) * (m + k + 1) := by nlinarith
  have h5 := rk_int_tri (m + k)
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  generalize (m + k) * (m + k + 1) = P at *
  have : m ≤ m ^ 2 := by nlinarith
  have : -m ≤ m ^ 2 := by nlinarith
  generalize m ^ 2 = S at *
  omega

lemma rk_choose2 (k : ℕ) : k.choose 2 * 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith [ih]

/-- The rows `m ≥ 0` (Euler). -/
lemma rk_row_pos (M : ℕ) : HasSum (fun k : ℕ ↦ rk_F204 (K := K) ((M : ℤ), k))
    (X ^ (2 * M ^ 2 + M) * (-(X : K⟦X⟧) ^ (2 * (M + 1)); X ^ 2)_∞) := by
  refine ((hasSum_qPochhammerInf_neg ((X : K⟦X⟧) ^ (2 * (M + 1))) isTopNil_X2).mul_left
    (X ^ (2 * M ^ 2 + M))).congr_fun fun k ↦ ?_
  simp only [rk_F204, rk_E204, qPochhammerInfInner, bInv_poch_X, ← pow_mul]
  have hC := rk_choose2 k
  have e : ((M : ℤ) ^ 2 + ((M : ℤ) + (k : ℕ)) * ((M : ℤ) + (k : ℕ) + 1)) =
      ((2 * M ^ 2 + M + (2 * (M + 1) * k + 2 * k.choose 2) : ℕ) : ℤ) := by
    have hC' : ((k.choose 2 : ℕ) : ℤ) * 2 + k = k * k := by exact_mod_cast hC
    push_cast; linear_combination -hC'
  rw [e, Int.toNat_natCast, pow_add, pow_add]
  ring

/-- `L_a = Σ_k Q^{T(k+1−a)}/(Q)_k`, with `2T(j) = j(j−1)`. -/
noncomputable def rk_e204 (a k : ℕ) : ℕ := (((k : ℤ) - a) * ((k : ℤ) - a + 1)).toNat

noncomputable def rk_L204 (a : ℕ) : K⟦X⟧ := ∑' k, X ^ rk_e204 a k * Pinv k

lemma rk_hasSum_L204 (a : ℕ) :
    HasSum (fun k ↦ (X : K⟦X⟧) ^ rk_e204 a k * Pinv k) (rk_L204 a) := by
  refine (summable_of_dvd' (n := fun k ↦ k - a)
    ((tendsto_sub_atTop_nat a).mono_left Nat.cofinite_eq_atTop.le) fun k ↦ ?_).hasSum
  refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
  simp only [rk_e204]
  have h := sq_nonneg ((k : ℤ) - a)
  have : (k : ℤ) - a ≤ ((k : ℤ) - a) * ((k : ℤ) - a + 1) := by nlinarith
  generalize ((k : ℤ) - a) * ((k : ℤ) - a + 1) = P at *
  omega

lemma rk_L204_zero : rk_L204 (K := K) 0 = (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ := by
  have h := rk_row_pos (K := K) 0
  simp only [zero_add, mul_one, pow_two 0, mul_zero, add_zero, pow_zero, one_mul] at h
  refine (rk_hasSum_L204 0).unique (h.congr_fun fun k ↦ ?_)
  simp [rk_F204, rk_E204, rk_e204]

lemma rk_L204_succ (a : ℕ) : rk_L204 (K := K) (a + 1) = (1 + X ^ (2 * a)) * rk_L204 a := by
  have H1 := rk_hasSum_L204 (K := K) (a + 1)
  have H0 := rk_hasSum_L204 (K := K) a
  have hs : HasSum (fun k ↦ (X : K⟦X⟧) ^ rk_e204 (a + 1) k * Pinv k * (1 - X ^ (2 * k)))
      (rk_L204 a) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, mul_zero, pow_zero, sub_self, mul_zero, sub_zero]
    refine H0.congr_fun fun k ↦ ?_
    rw [mul_assoc, mul_comm (Pinv (k + 1)), rk_Pinv_succ]
    congr 2
    simp only [rk_e204]; congr 1; push_cast; ring
  have ht : ∀ k, (X : K⟦X⟧) ^ rk_e204 (a + 1) k * Pinv k * (1 - X ^ (2 * k)) =
      X ^ rk_e204 (a + 1) k * Pinv k - X ^ (2 * a) * (X ^ rk_e204 a k * Pinv k) := fun k ↦ by
    have : (X : K⟦X⟧) ^ rk_e204 (a + 1) k * X ^ (2 * k) = X ^ (2 * a) * X ^ rk_e204 a k := by
      rw [← pow_add, ← pow_add]; congr 1
      simp only [rk_e204]
      have h0 := rk_int_tri ((k : ℤ) - a)
      have h1 := rk_int_tri ((k : ℤ) - (a + 1 : ℕ))
      have e : ((k : ℤ) - (a + 1 : ℕ)) * ((k : ℤ) - (a + 1 : ℕ) + 1) + 2 * k =
          ((k : ℤ) - a) * ((k : ℤ) - a + 1) + 2 * a := by push_cast; ring
      generalize ((k : ℤ) - (a + 1 : ℕ)) * ((k : ℤ) - (a + 1 : ℕ) + 1) = P at *
      generalize ((k : ℤ) - a) * ((k : ℤ) - a + 1) = R at *
      omega
    linear_combination -Pinv k * this
  have := hs.unique ((H1.sub (H0.mul_left (X ^ (2 * a)))).congr_fun fun k ↦ ht k)
  linear_combination -this

lemma rk_L204_val (n : ℕ) : rk_L204 (K := K) (n + 1) =
    2 * (-(X : K⟦X⟧) ^ 2; X ^ 2)_n * (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ := by
  induction n with
  | zero => rw [rk_L204_succ, rk_L204_zero]; simp only [mul_zero, pow_zero, qPochhammer_zero]; ring
  | succ n ih =>
    rw [rk_L204_succ, ih, qPochhammer_succ']
    rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]; ring

/-- The rows `m = −n−1` (`𝒦`). -/
lemma rk_row_neg (n : ℕ) : HasSum (fun k : ℕ ↦ rk_F204 (K := K) (-((n : ℤ) + 1), k))
    (X ^ ((n + 1) ^ 2) * (2 * (-(X : K⟦X⟧) ^ 2; X ^ 2)_n * (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞)) := by
  rw [← rk_L204_val]
  refine ((rk_hasSum_L204 (K := K) (n + 1)).mul_left _).congr_fun fun k ↦ ?_
  simp only [rk_F204, rk_E204, rk_e204]
  rw [← mul_assoc, rk_pow_toNat _ _ _ (rk_int_tri _)]
  push_cast; ring_nf

/-- The columns: `Σ_{m∈ℤ} F(m, k) = r^{k(k+1)/2}ψ(r)/(Q)_k`. -/
lemma rk_col (k : ℕ) : HasSum (fun m : ℤ ↦ rk_F204 (K := K) (m, k))
    (X ^ (k * (k + 1) / 2) * rk_ψ * Pinv k) := by
  have hθ := rk_hasSum_theta (K := K)
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [rk_tri_even]
    have h := ((Equiv.addRight (j : ℤ)).hasSum_iff.2 hθ).mul_left (X ^ (j * (2 * j + 1)))
    refine (h.mul_right (Pinv (2 * j))).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, rk_F204, rk_E204]
    rw [rk_pow_toNat _ _ _ (rk_theta_nonneg _)]
    push_cast; ring
  · rw [rk_tri_odd]
    have h := ((((Equiv.addRight ((j : ℤ) + 1)).trans (Equiv.neg ℤ))).hasSum_iff.2 hθ).mul_left
      (X ^ ((2 * j + 1) * (j + 1)))
    refine (h.mul_right (Pinv (2 * j + 1))).congr_fun fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.coe_addRight, Equiv.neg_apply,
      rk_F204, rk_E204]
    rw [rk_pow_toNat _ _ _ (rk_theta_nonneg _)]
    push_cast; ring

/-- `𝒥(r) = Σ_{m≥0} r^{2m²+m}/(−Q; Q)_m`. -/
noncomputable def rk_J204 : K⟦X⟧ :=
  ∑' m : ℕ, X ^ (2 * m ^ 2 + m) * ((-(X : K⟦X⟧) ^ 2; X ^ 2)_m)⁻¹

/-- `𝒦(r) = 2Σ_{n≥0} r^{(n+1)²}(−Q; Q)_n`. -/
noncomputable def rk_K204 : K⟦X⟧ :=
  ∑' n : ℕ, 2 * X ^ ((n + 1) ^ 2) * (-(X : K⟦X⟧) ^ 2; X ^ 2)_n

/-- `𝒪(r) = Σ_k r^{k(k+1)/2}/(Q; Q)_k`. -/
noncomputable def rk_O204 : K⟦X⟧ := ∑' k : ℕ, X ^ (k * (k + 1) / 2) * Pinv k

lemma rk_hasSum_J204 : HasSum (fun m : ℕ ↦
    (X : K⟦X⟧) ^ (2 * m ^ 2 + m) * ((-(X : K⟦X⟧) ^ 2; X ^ 2)_m)⁻¹) rk_J204 :=
  (summable_of_dvd fun m ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _).hasSum

lemma rk_hasSum_K204 : HasSum (fun n : ℕ ↦
    2 * (X : K⟦X⟧) ^ ((n + 1) ^ 2) * (-(X : K⟦X⟧) ^ 2; X ^ 2)_n) rk_K204 :=
  (summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (by nlinarith)) _) _).hasSum

lemma rk_hasSum_O204 : HasSum (fun k : ℕ ↦ (X : K⟦X⟧) ^ (k * (k + 1) / 2) * Pinv k) rk_O204 :=
  (summable_of_dvd fun k ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by
    rcases k with _ | k
    · simp
    · rw [Nat.le_div_iff_mul_le two_pos]; nlinarith)) _).hasSum

lemma rk_negpoch_inv (M : ℕ) : (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ *
    ((-(X : K⟦X⟧) ^ 2; X ^ 2)_M)⁻¹ = (-(X : K⟦X⟧) ^ (2 * (M + 1)); X ^ 2)_∞ := by
  have hc : constantCoeff (-(X : K⟦X⟧) ^ 2; X ^ 2)_M = 1 := by
    rw [map_qPochhammer]; simp [qPochhammer]
  have hu := PowerSeries.mul_inv_cancel ((-(X : K⟦X⟧) ^ 2; X ^ 2)_M)
    (by rw [hc]; exact one_ne_zero)
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf M isTopNil_X2,
    show -(X : K⟦X⟧) ^ 2 * (X ^ 2) ^ M = -X ^ (2 * (M + 1)) by ring]
  linear_combination (-(X : K⟦X⟧) ^ (2 * (M + 1)); X ^ 2)_∞ * hu

/-- **Theorem 204** (v194), identity (VII): `𝒥(r) + 𝒦(r) = ψ(r)·(r²; r⁴)∞·𝒪(r)`, with
`𝒥 = Σ_{m≥0} r^{2m²+m}/(−r²; r²)_m`, `𝒦 = 2Σ_{n≥0} r^{(n+1)²}(−r²; r²)_n`,
`ψ = Σ_{n≥0} r^{n(n+1)/2}`, `𝒪 = Σ_k r^{k(k+1)/2}/(r²; r²)_k`.

[formalises: v194 Theorem 204]

Scope: in `K[[r]]` (`K` any field); the four series as `HasSum`s (`rk_hasSum_J204`,
`rk_hasSum_K204`, `rk_hasSum_ψ`, `rk_hasSum_O204`). Proved by the double series of the
proof of v194 at `z = r`, directly in `r` (Lemma P201 itself is `lemmaP201`). -/
theorem theorem204 : (rk_J204 + rk_K204 : K⟦X⟧) =
    rk_ψ * ((X : K⟦X⟧) ^ 2; X ^ 4)_∞ * rk_O204 := by
  have hF := (rk_summable_F204 (K := K)).hasSum
  -- rows
  set P : K⟦X⟧ := (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ with hP
  have hrows := hF.prod_fiberwise fun m ↦ (rk_summable_F204 (K := K)).prod_factor m |>.hasSum
  have hR := HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ ↦ ∑' k : ℕ, rk_F204 (K := K) (m, k))
    (((rk_hasSum_J204 (K := K)).mul_left P).congr_fun fun M ↦ by
      rw [(rk_row_pos (K := K) M).tsum_eq, ← rk_negpoch_inv]; ring)
    (((rk_hasSum_K204 (K := K)).mul_left P).congr_fun fun n ↦ by
      rw [(rk_row_neg (K := K) n).tsum_eq]; ring)
  have e1 := hrows.unique hR
  -- columns
  have hF' := (Equiv.prodComm ℕ ℤ).hasSum_iff.2 hF
  have hcols := hF'.prod_fiberwise fun k ↦ rk_col (K := K) k
  have e2 := hcols.unique (((rk_hasSum_O204 (K := K)).mul_left rk_ψ).congr_fun fun k ↦ by ring)
  have he := rk_euler_odd (K := K)
  rw [← hP] at he
  have : P * (rk_J204 + rk_K204) = rk_ψ * rk_O204 := by rw [mul_add, ← e1, ← e2]
  linear_combination ((X : K⟦X⟧) ^ 2; X ^ 4)_∞ * this - (rk_J204 + rk_K204) * he

/-! ## Lemma P201: the same with a variable `z` -/

lemma rk_summable_ZR {α : Type*} {n : α → ℕ} (hn : Tendsto n cofinite atTop) (c : α → K⟦X⟧)
    (w : α → ℤ) : Summable fun a ↦ ι (X ^ n a * c a) * z (w a) := by
  have := PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop hn
    (f := fun a ↦ ι (c a) * z (w a)) (q := (X : ZR K))
  refine this.congr fun a ↦ ?_
  rw [map_mul, map_pow, ι_X]; ring

lemma rk_tendsto_int {n : ℤ → ℕ} (h : ∀ m, |m| ≤ n m + 1) : Tendsto n cofinite atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-(b : ℤ)) b).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Icc] at hm ⊢
  have := h m
  rw [abs_le] at this
  omega

/-- `ϑ(z) = Σ_m Q^{m²}z^m`. -/
noncomputable def rk_θ0 : ZR K := ∑' m : ℤ, ι (X ^ (2 * m ^ 2).toNat * 1) * z m

/-- `ϑ(zQ) = Σ_m Q^{m²+m}z^m`. -/
noncomputable def rk_θ1 : ZR K := ∑' m : ℤ, ι (X ^ (2 * m ^ 2 + 2 * m).toNat * 1) * z m

lemma rk_abs_le_sq (m : ℤ) : |m| ≤ m ^ 2 := by
  rcases eq_or_ne m 0 with rfl | h
  · simp
  · have h1 : 1 ≤ |m| := Int.one_le_abs h
    nlinarith [sq_abs m]

lemma rk_tendsto_θ (c : ℤ) (hc : c = 0 ∨ c = 1) :
    Tendsto (fun m : ℤ ↦ (2 * m ^ 2 + c * (2 * m)).toNat) cofinite atTop := by
  refine rk_tendsto_int fun m ↦ ?_
  have h1 := rk_abs_le_sq m
  have h2 : 0 ≤ m ^ 2 + c * (2 * m) + 1 := by
    rcases hc with rfl | rfl <;> nlinarith [sq_nonneg (m + 1)]
  generalize m ^ 2 = S at *
  generalize c * (2 * m) = R at *
  generalize |m| = A at *
  omega

lemma rk_hasSum_θ0 : HasSum (fun m : ℤ ↦ ι (X ^ (2 * m ^ 2).toNat * 1) * z m) (rk_θ0 (K := K)) :=
  (rk_summable_ZR ((rk_tendsto_θ 0 (.inl rfl)).congr fun m ↦ by simp) _ _).hasSum

lemma rk_hasSum_θ1 :
    HasSum (fun m : ℤ ↦ ι (X ^ (2 * m ^ 2 + 2 * m).toNat * 1) * z m) (rk_θ1 (K := K)) :=
  (rk_summable_ZR ((rk_tendsto_θ 1 (.inr rfl)).congr fun m ↦ by simp) _ _).hasSum

lemma rk_pow_toNat' (a : ℕ) (w z : ℤ) (hw : 0 ≤ w) (h : w + (a : ℤ) = z) :
    (X : K⟦X⟧) ^ w.toNat * X ^ a = X ^ z.toNat := by
  rw [mul_comm]; exact rk_pow_toNat a w z hw (by linarith)

lemma rk_D_nonneg (m : ℤ) (k : ℕ) : 0 ≤ 2 * m ^ 2 + 2 * m * k + (k : ℤ) ^ 2 + k := by
  nlinarith [sq_nonneg (m + k), sq_nonneg m]

/-- The exponent `2m² + 2mk + k² + k` (of `Q^{m²+mk+k(k+1)/2}`, in `s`). -/
noncomputable def rk_D201 (p : ℤ × ℕ) : ℕ :=
  (2 * p.1 ^ 2 + 2 * p.1 * p.2 + (p.2 : ℤ) ^ 2 + p.2).toNat

lemma rk_summable_Drow (m : ℤ) :
    Summable fun k : ℕ ↦ (X : K⟦X⟧) ^ rk_D201 (m, k) * Pinv k := by
  refine summable_of_dvd fun k ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
  simp only [rk_D201]
  have := sq_nonneg (m + k); have := sq_nonneg m
  have : (k : ℤ) ≤ 2 * m ^ 2 + 2 * m * k + (k : ℤ) ^ 2 + k := by nlinarith
  omega

lemma rk_rowD_pos (M : ℕ) : HasSum (fun k : ℕ ↦ (X : K⟦X⟧) ^ rk_D201 ((M : ℤ), k) * Pinv k)
    (X ^ (2 * M ^ 2) * (-(X : K⟦X⟧) ^ (2 * (M + 1)); X ^ 2)_∞) := by
  have hs := (rk_summable_Drow (K := K) M).hasSum
  have h1 := (hs.mul_left (X ^ M)).unique ((rk_row_pos (K := K) M).congr_fun fun k ↦ ?_)
  · have h2 : (X : K⟦X⟧) ^ M * (X ^ (2 * M ^ 2) * (-(X : K⟦X⟧) ^ (2 * (M + 1)); X ^ 2)_∞) =
        X ^ (2 * M ^ 2 + M) * (-(X : K⟦X⟧) ^ (2 * (M + 1)); X ^ 2)_∞ := by ring
    rw [← h2] at h1
    rwa [mul_left_cancel₀ (pow_ne_zero M X_ne_zero) h1] at hs
  · simp only [rk_F204, rk_E204, rk_D201]
    rw [← mul_assoc, rk_pow_toNat _ _ _ (rk_D_nonneg _ _)]
    ring_nf

lemma rk_rowD_neg (n : ℕ) :
    HasSum (fun k : ℕ ↦ (X : K⟦X⟧) ^ rk_D201 (-((n : ℤ) + 1), k) * Pinv k)
      (X ^ ((n + 1) * (n + 2)) * (2 * (-(X : K⟦X⟧) ^ 2; X ^ 2)_n *
        (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞)) := by
  have h := (rk_row_neg (K := K) n).mul_left (X ^ (n + 1))
  rw [← mul_assoc, ← pow_add, show n + 1 + (n + 1) ^ 2 = (n + 1) * (n + 2) by ring] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [rk_F204, rk_E204, rk_D201]
  have h0 : (0 : ℤ) ≤ (-((n : ℤ) + 1)) ^ 2 + (-((n : ℤ) + 1) + k) * (-((n : ℤ) + 1) + k + 1) := by
    nlinarith [rk_int_tri (-((n : ℤ) + 1) + k)]
  rw [← mul_assoc, rk_pow_toNat _ _ _ h0]
  push_cast; ring_nf

/-- The double series `G(m, k) = z^m Q^{m²+mk+k(k+1)/2}/(Q; Q)_k`. -/
noncomputable def rk_G201 (p : ℤ × ℕ) : ZR K := ι (X ^ rk_D201 p * Pinv p.2) * z p.1

lemma rk_summable_G201 : Summable (rk_G201 (K := K)) := by
  refine rk_summable_ZR (n := rk_D201) ?_ (fun p ↦ Pinv p.2) (fun p ↦ p.1)
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine ((Set.finite_Icc (-(b : ℤ)) b).prod (Set.finite_Iic b)).subset fun p hp ↦ ?_
  obtain ⟨m, k⟩ := p
  simp only [Set.mem_ofPred_eq, not_le, rk_D201] at hp
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iic]
  have h1 := rk_abs_le_sq m
  rw [abs_le] at h1
  have h2 := sq_nonneg (m + k)
  have e : 2 * m ^ 2 + 2 * m * k + (k : ℤ) ^ 2 + k = m ^ 2 + (m + k) ^ 2 + k := by ring
  rw [e] at hp
  generalize (m + k) ^ 2 = P at *
  generalize m ^ 2 = S at *
  omega

/-- `Σ_j Q^{j²+j}z^{−j}/(Q; Q)_{2j}`. -/
noncomputable def rk_A201 : ZR K := ∑' j : ℕ, ι (X ^ (2 * j * (j + 1)) * Pinv (2 * j)) * z (-j)

/-- `Σ_j Q^{(j+1)²}z^{−j}/(Q; Q)_{2j+1}`. -/
noncomputable def rk_B201 : ZR K :=
  ∑' j : ℕ, ι (X ^ (2 * (j + 1) ^ 2) * Pinv (2 * j + 1)) * z (-j)

lemma rk_hasSum_A201 : HasSum (fun j : ℕ ↦ ι (X ^ (2 * j * (j + 1)) * Pinv (2 * j)) * z (-j))
    (rk_A201 (K := K)) :=
  (rk_summable_ZR (tendsto_atTop_mono (fun j ↦ by simp only [id]; nlinarith) tendsto_id
    |>.mono_left Nat.cofinite_eq_atTop.le) _ _).hasSum

lemma rk_hasSum_B201 : HasSum (fun j : ℕ ↦ ι (X ^ (2 * (j + 1) ^ 2) * Pinv (2 * j + 1)) * z (-j))
    (rk_B201 (K := K)) :=
  (rk_summable_ZR (tendsto_atTop_mono (fun j ↦ by simp only [id]; nlinarith) tendsto_id
    |>.mono_left Nat.cofinite_eq_atTop.le) _ _).hasSum

lemma rk_colG_even (j : ℕ) : HasSum (fun m : ℤ ↦ rk_G201 (K := K) (m, 2 * j))
    (rk_θ0 * (ι (X ^ (2 * j * (j + 1)) * Pinv (2 * j)) * z (-j))) := by
  have h := ((Equiv.addRight (j : ℤ)).hasSum_iff.2 (rk_hasSum_θ0 (K := K))).mul_right
    (ι (X ^ (2 * j * (j + 1)) * Pinv (2 * j)) * z (-j))
  refine h.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, rk_G201, rk_D201]
  rw [mul_mul_mul_comm, ← map_mul, ← z_add, show m + j + -(j : ℤ) = m by ring, mul_one,
    ← mul_assoc, rk_pow_toNat' _ _ _ (by positivity)]
  push_cast; ring_nf

lemma rk_colG_odd (j : ℕ) : HasSum (fun m : ℤ ↦ rk_G201 (K := K) (m, 2 * j + 1))
    (rk_θ1 * (ι (X ^ (2 * (j + 1) ^ 2) * Pinv (2 * j + 1)) * z (-j))) := by
  have h := ((Equiv.addRight (j : ℤ)).hasSum_iff.2 (rk_hasSum_θ1 (K := K))).mul_right
    (ι (X ^ (2 * (j + 1) ^ 2) * Pinv (2 * j + 1)) * z (-j))
  refine h.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, rk_G201, rk_D201]
  have h0 : (0 : ℤ) ≤ 2 * (m + j) ^ 2 + 2 * (m + j) := by
    nlinarith [rk_int_tri (m + j), sq_nonneg (m + j)]
  rw [mul_mul_mul_comm, ← map_mul, ← z_add, show m + j + -(j : ℤ) = m by ring, mul_one,
    ← mul_assoc, rk_pow_toNat' _ _ _ h0]
  push_cast; ring_nf

/-- The left side of Lemma P201: `z^m Q^{m²}/(−Q; Q)_m`, written for `m = −n−1 < 0` as
`2z^m Q^{(n+1)(n+2)/2}(−Q; Q)_n` (`Q^{m²}/(−Q; Q)_m` for negative `m`). -/
noncomputable def rk_t201 (m : ℤ) : ZR K :=
  if 0 ≤ m then ι (X ^ (2 * m.toNat ^ 2) * ((-(X : K⟦X⟧) ^ 2; X ^ 2)_(m.toNat))⁻¹) * z m
  else ι (2 * X ^ ((-m).toNat * ((-m).toNat + 1)) * (-(X : K⟦X⟧) ^ 2; X ^ 2)_((-m - 1).toNat)) *
    z m

/-- **Lemma P201** (v194): for `z ≠ 0` and `|Q| < 1`, with `ϑ(x) = Σ_{m∈ℤ} Q^{m²}x^m`,
`Σ_{m∈ℤ} z^m Q^{m²}/(−Q; Q)_m = (Q; Q²)∞·[ϑ(z)·Σ_{j≥0} Q^{j²+j}z^{−j}/(Q; Q)_{2j}
  + ϑ(zQ)·Σ_{j≥0} Q^{(j+1)²}z^{−j}/(Q; Q)_{2j+1}]`.

[formalises: v194 Lemma P201]

Scope: in `K[z, z⁻¹][[s]]` (`K` any field, `Q = s²`, `z` the variable), sum in the topology of
coefficientwise convergence (formal, in place of `|Q| < 1`); the terms with `m < 0` written as
`2z^m Q^{(n+1)(n+2)/2}(−Q; Q)_n`, `m = −n−1` (`rk_t201`); `ϑ(z) = rk_θ0`, `ϑ(zQ) = rk_θ1`. -/
theorem lemmaP201 : HasSum (rk_t201 (K := K))
    (ι (((X : K⟦X⟧) ^ 2; X ^ 4)_∞) * (rk_θ0 * rk_A201 + rk_θ1 * rk_B201)) := by
  have hG := rk_summable_G201 (K := K)
  set P : K⟦X⟧ := (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ with hP
  have hc : Continuous (ι (K := K)) := PowerSeries.DiscreteTopology.continuous_map
  -- rows
  have hrows := hG.hasSum.prod_fiberwise fun m ↦ (hG.prod_factor m).hasSum
  have hrow : ∀ m : ℤ, ∑' k : ℕ, rk_G201 (K := K) (m, k) = ι P * rk_t201 m := fun m ↦ by
    rcases m with M | n
    · have h : HasSum (fun k ↦ rk_G201 (K := K) ((M : ℤ), k)) _ :=
        ((rk_rowD_pos (K := K) M).map ι hc).mul_right (z M)
      change ∑' k, rk_G201 ((M : ℤ), k) = ι P * rk_t201 (M : ℤ)
      rw [h.tsum_eq]
      simp only [rk_t201, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      rw [← mul_assoc, ← map_mul, ← rk_negpoch_inv]
      congr 2; ring
    · have h : HasSum (fun k ↦ rk_G201 (K := K) (-((n : ℤ) + 1), k)) _ :=
        ((rk_rowD_neg (K := K) n).map ι hc).mul_right (z (-((n : ℤ) + 1)))
      rw [Int.negSucc_eq]
      have hn : ¬ (0 ≤ -((n : ℤ) + 1)) := by omega
      rw [h.tsum_eq]
      simp only [rk_t201, hn, ↓reduceIte]
      rw [show (-(-((n : ℤ) + 1))).toNat = n + 1 by omega,
        show (-(-((n : ℤ) + 1)) - 1).toNat = n by omega, ← mul_assoc (ι P), ← map_mul]
      congr 2; ring
  have hT : HasSum (fun m ↦ ι P * rk_t201 m) (∑' p, rk_G201 (K := K) p) :=
    hrows.congr_fun fun m ↦ (hrow m).symm
  -- columns
  have hF' := (Equiv.prodComm ℕ ℤ).hasSum_iff.2 hG.hasSum
  have hcols := hF'.prod_fiberwise fun k ↦ (hF'.summable.prod_factor k).hasSum
  have hcv : HasSum (fun k : ℕ ↦ ∑' m : ℤ, rk_G201 (K := K) (m, k))
      (rk_θ0 * rk_A201 + rk_θ1 * rk_B201) :=
    HasSum.even_add_odd ((rk_hasSum_A201.mul_left rk_θ0).congr_fun fun j ↦
        (rk_colG_even (K := K) j).tsum_eq)
      ((rk_hasSum_B201.mul_left rk_θ1).congr_fun fun j ↦ (rk_colG_odd (K := K) j).tsum_eq)
  have e2 : ∑' p, rk_G201 (K := K) p = rk_θ0 * rk_A201 + rk_θ1 * rk_B201 := hcols.unique hcv
  have he : ι P * ι (((X : K⟦X⟧) ^ 2; X ^ 4)_∞) = 1 := by
    rw [← map_mul, hP, rk_euler_odd, map_one]
  rw [← e2]
  refine (hT.mul_left (ι (((X : K⟦X⟧) ^ 2; X ^ 4)_∞))).congr_fun fun m ↦ ?_
  rw [← mul_assoc, mul_comm (ι _), he, one_mul]

end MockTheta.RK
