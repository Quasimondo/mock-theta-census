module

public import MockTheta.Theorem213
public import MockTheta.Theorem141c
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v201 Lemma P219: `H·g* − G·h* = −1` exactly

In `K[[s]]`, `Q = s²`. `F(x) = Σ_n xⁿQ^{n²}/(Q)_n`, `G = F(1)`, `H = F(Q)` (the Rogers–Ramanujan
series), `h_κ`, `g_κ` the solutions of `x_{κ+2} = x_{κ+1} + Q^κx_κ` with `(h₀, h₁) = (1, 0)`,
`(g₀, g₁) = (0, 1)` (`sch 1 0`, `sch 0 1`), and `h* = Σ Q^κh_κ/(Q)_κ`, `g* = Σ Q^κg_κ/(Q)_κ`
(`schS 1 0`, `schS 0 1`). The proof of v201: `r_κ = (−1)^κQ^{κ(κ−1)/2}F(Q^κ)` satisfies the
recurrence with `r₀ = G`, `r₁ = −H`, so `r_κ = G·h_κ − H·g_κ`, and `Σ Q^κr_κ/(Q)_κ = 1` by Euler's
expansion of `(Q^{n+1})∞` and the Durfee identity `Σ Q^{n²}/(Q)_n² = 1/(Q)∞` (`V152.cauchyQ`,
in `K⸨X⸩`, carried back along `K[[s]] → K⸨X⸩`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.RK

open MockTheta.ZS MockTheta.V152 MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The terms of `F(x) = Σ_n xⁿQ^{n²}/(Q)_n`. -/
noncomputable def rk_Ft219 (x : K⟦X⟧) (n : ℕ) : K⟦X⟧ := x ^ n * X ^ (2 * n ^ 2) * Pinv n

/-- `F(x) = Σ_n xⁿQ^{n²}/(Q)_n`. -/
noncomputable def rk_F219 (x : K⟦X⟧) : K⟦X⟧ := ∑' n, rk_Ft219 x n

lemma rk_summable_Ft219 (x : K⟦X⟧) : Summable (rk_Ft219 x) :=
  summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (by nlinarith)) _) _

lemma rk_Pinv_succ (m : ℕ) : (1 - X ^ (2 * (m + 1))) * Pinv (m + 1) = (Pinv m : K⟦X⟧) := by
  have h1 := poch_mul_Pinv (K := K) (m + 1)
  have h0 := poch_mul_Pinv (K := K) m
  rw [qPochhammer_succ'] at h1
  calc _ = ((X : K⟦X⟧) ^ 2; X ^ 2)_m * Pinv m * ((1 - X ^ (2 * (m + 1))) * Pinv (m + 1)) := by
        rw [h0, one_mul]
    _ = Pinv m * (((X : K⟦X⟧) ^ 2; X ^ 2)_m * (1 - X ^ 2 * (X ^ 2) ^ m) * Pinv (m + 1)) := by
        rw [← pow_mul, ← pow_add, show 2 + 2 * m = 2 * (m + 1) by ring]; ring
    _ = _ := by rw [h1, mul_one]

lemma rk_Ft_diff (x y z : K⟦X⟧) (hy : y = x * X ^ 2) (hz : z = x * X ^ 4) (m : ℕ) :
    rk_Ft219 x (m + 1) - rk_Ft219 y (m + 1) = y * rk_Ft219 z m := by
  subst hy hz
  simp only [rk_Ft219]
  rw [← rk_Pinv_succ m]
  ring

/-- `F(x) = F(xQ) + xQ·F(xQ²)`, with `y = xQ`, `z = xQ²`. -/
lemma rk_FF_fe (x y z : K⟦X⟧) (hy : y = x * X ^ 2) (hz : z = x * X ^ 4) :
    rk_F219 x = rk_F219 y + y * rk_F219 z := by
  have H := (rk_summable_Ft219 x).hasSum.sub (rk_summable_Ft219 y).hasSum
  have H1 := (hasSum_nat_add_iff' 1).2 H
  have H2 := ((rk_summable_Ft219 z).hasSum.mul_left y).congr_fun (rk_Ft_diff x y z hy hz)
  have h0 : rk_Ft219 x 0 - rk_Ft219 y 0 = 0 := by simp [rk_Ft219]
  have := H1.unique H2
  simp only [range_one, sum_singleton, h0, sub_zero] at this
  rw [rk_F219, rk_F219, rk_F219]
  linear_combination this

/-- `r_κ = (−1)^κQ^{κ(κ−1)/2}F(Q^κ)`. -/
noncomputable def rk_r (κ : ℕ) : K⟦X⟧ := (-1) ^ κ * X ^ (2 * κ.choose 2) * rk_F219 (X ^ (2 * κ))

lemma rk_r_rec (κ : ℕ) : (rk_r (κ + 2) : K⟦X⟧) = rk_r (κ + 1) + X ^ (2 * κ) * rk_r κ := by
  have h := rk_FF_fe (K := K) (X ^ (2 * κ)) (X ^ (2 * (κ + 1))) (X ^ (2 * (κ + 2)))
    (by ring) (by ring)
  have c1 : (κ + 1).choose 2 = κ.choose 2 + κ := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  have c2 : (κ + 2).choose 2 = κ.choose 2 + 2 * κ + 1 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, c1]; ring
  simp only [rk_r, c1, c2, h]
  ring

lemma rk_r_sch (κ : ℕ) :
    (rk_r κ : K⟦X⟧) = sch (rk_F219 1) (-rk_F219 (X ^ 2)) κ := by
  induction κ using Nat.strong_induction_on with
  | _ κ ih =>
    rcases κ with _ | _ | κ
    · simp [rk_r, sch]
    · simp [rk_r, sch]
    · rw [rk_r_rec, sch, ih _ (by omega), ih _ (by omega)]

/-- `(Q^{n+1})∞ = (Q)∞/(Q)_n`. -/
lemma rk_pochInf_shift (n : ℕ) :
    ((X : K⟦X⟧) ^ (2 * (n + 1)); X ^ 2)_∞ = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * Pinv n := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (X : K⟦X⟧) ^ 2) (q := X ^ 2) n
    isTopNil_X2, ← pow_mul, ← pow_add, show 2 + 2 * n = 2 * (n + 1) by ring,
    mul_comm (((X : K⟦X⟧) ^ 2; X ^ 2)_n), mul_assoc, poch_mul_Pinv, mul_one]

/-- Durfee in `K[[s]]`: `(Q)∞·Σ_n Q^{n²}/(Q)_n² = 1`. -/
lemma rk_durfee :
    HasSum (fun n : ℕ ↦ ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (X ^ (2 * n ^ 2) * Pinv n * Pinv n)) 1 := by
  have hs : Summable fun n : ℕ ↦ ((X : K⟦X⟧) ^ (2 * n ^ 2) * Pinv n * Pinv n) :=
    summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow _ (by nlinarith)) _) _
  convert hs.hasSum.mul_left (((X : K⟦X⟧) ^ 2; X ^ 2)_∞) using 1
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) ?_
  · -- the value, through `K⸨X⸩`
    have hL : ∀ n, 𝓛 (Pinv n : K⟦X⟧) = (((Qt : K⸨X⸩); Qt)_n)⁻¹ := fun n ↦ by
      have := congrArg 𝓛 (poch_mul_Pinv (K := K) n)
      rw [map_mul, map_one, map_qPochhammer] at this
      exact (eq_inv_of_mul_eq_one_right this)
    have hD := cauchyQ (isBase_Qt (K := K)) 0
    have e : (𝓛 ∘ fun n : ℕ ↦ ((X : K⟦X⟧) ^ (2 * n ^ 2) * Pinv n * Pinv n)) =
        fun n ↦ (Qt : K⸨X⸩) ^ (n ^ 2 + n * 0) / ((Qt; Qt)_n * (Qt; Qt)_(n + 0)) := by
      funext n
      rw [Function.comp_apply, pow_mul, map_mul, map_mul, map_pow, hL,
        show (𝓛 (X ^ 2 : K⟦X⟧)) = Qt from rfl, mul_zero, add_zero, add_zero, div_eq_mul_inv,
        mul_inv, mul_assoc]
    have hinf : 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_∞) = ((Qt : K⸨X⸩); Qt)_∞ :=
      map_qPochhammerInf_of_isTopologicallyNilpotent _ continuous_coe isTopNil_X2 isTopNil_X2
    have hne : ((Qt : K⸨X⸩); Qt)_∞ ≠ 0 := by
      intro h0
      have := congrArg 𝓛 (Qinf_mul_inv (K := K))
      rw [map_mul, show (Qinf : K⟦X⟧) = ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ from rfl, hinf, h0, zero_mul,
        map_one] at this
      exact zero_ne_one this
    rw [map_mul, hinf, ← (hs.hasSum.map 𝓛 continuous_coe).tsum_eq, e, hD.tsum_eq, map_one,
      one_div, mul_inv_cancel₀ hne]

/-- The double series `Σ_{κ,n} (−1)^κQ^{κ(κ+1)/2+κn+n²}/((Q)_κ(Q)_n)`. -/
noncomputable def rk_T219 (p : ℕ × ℕ) : K⟦X⟧ :=
  (-1) ^ p.1 * X ^ (2 * p.1.choose 2) * X ^ (2 * p.1) *
    Pinv p.1 * (X ^ (2 * p.1 * p.2) * X ^ (2 * p.2 ^ 2) * Pinv p.2)

lemma rk_summable_T219 : Summable (rk_T219 (K := K)) := by
  refine summable_of_dvd' (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite fun p ↦ ?_
  have : (X : K⟦X⟧) ^ (p.1 + p.2) ∣ X ^ (2 * p.1) * X ^ (2 * p.2 ^ 2) := by
    rw [← pow_add]; exact pow_dvd_pow _ (by nlinarith)
  obtain ⟨c, hc⟩ := this
  exact ⟨(-1) ^ p.1 * X ^ (2 * p.1.choose 2) * Pinv p.1 * X ^ (2 * p.1 * p.2) * Pinv p.2 * c, by
    rw [rk_T219]
    linear_combination ((-1) ^ p.1 * X ^ (2 * p.1.choose 2) * Pinv p.1 *
      X ^ (2 * p.1 * p.2) * Pinv p.2) * hc⟩

lemma rk_hasSum_mul (c y : K⟦X⟧) : HasSum (fun n ↦ c * rk_Ft219 y n) (c * rk_F219 y) :=
  (rk_summable_Ft219 y).hasSum.mul_left c

lemma rk_T219_row_eq (κ n : ℕ) : rk_T219 (κ, n) = ((-1) ^ κ * X ^ (2 * κ.choose 2) * X ^ (2 * κ) *
    Pinv κ : K⟦X⟧) * rk_Ft219 (X ^ (2 * κ)) n := by
  simp only [rk_T219, rk_Ft219, ← pow_mul]

lemma rk_T219_row (κ : ℕ) :
    HasSum (fun n ↦ rk_T219 (κ, n)) (X ^ (2 * κ) * rk_r κ * Pinv κ : K⟦X⟧) := by
  have h := (rk_hasSum_mul ((-1) ^ κ * X ^ (2 * κ.choose 2) * X ^ (2 * κ) * Pinv κ : K⟦X⟧)
    (X ^ (2 * κ))).congr_fun (rk_T219_row_eq κ)
  convert h using 1
  rw [rk_r]; ring

lemma rk_hasSum_euler (n : ℕ) : HasSum (fun κ ↦ qPochhammerInfInner (-(X : K⟦X⟧) ^ (2 * (n + 1)))
    (X ^ 2) κ) (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * Pinv n) := by
  rw [← rk_pochInf_shift]
  exact hasSum_qPochhammerInf _ isTopNil_X2

lemma rk_T219_col_eq (κ n : ℕ) : rk_T219 (κ, n) = (X ^ (2 * n ^ 2) * Pinv n : K⟦X⟧) *
    qPochhammerInfInner (-(X : K⟦X⟧) ^ (2 * (n + 1))) (X ^ 2) κ := by
  simp only [rk_T219, qPochhammerInfInner, bInv_poch_X, neg_pow (X ^ (2 * (n + 1)) : K⟦X⟧),
    ← pow_mul]
  rw [show 2 * (n + 1) * κ = 2 * κ * n + 2 * κ by ring, pow_add]
  ring

lemma rk_T219_col (n : ℕ) : HasSum (fun κ ↦ rk_T219 (κ, n))
    (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (X ^ (2 * n ^ 2) * Pinv n * Pinv n)) := by
  have h := ((rk_hasSum_euler (K := K) n).mul_left (X ^ (2 * n ^ 2) * Pinv n)).congr_fun
    fun κ ↦ rk_T219_col_eq κ n
  convert h using 1
  ring

/-- `Σ_κ Q^κr_κ/(Q)_κ = 1`. -/
lemma rk_sum_r : HasSum (fun κ : ℕ ↦ (X ^ (2 * κ) * rk_r κ * Pinv κ : K⟦X⟧)) 1 := by
  have h1 := (rk_summable_T219 (K := K)).hasSum.prod_fiberwise rk_T219_row
  have hsw : HasSum (fun p : ℕ × ℕ ↦ rk_T219 (K := K) p.swap) (∑' p, rk_T219 p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (rk_summable_T219 (K := K)).hasSum
  have h2 := hsw.prod_fiberwise fun n ↦ rk_T219_col n
  rw [h2.unique rk_durfee] at h1
  exact h1

/-- **Lemma P219** (v201): `H·g* − G·h* = −1` exactly.

[formalises: v201 Lemma P219]

Scope: in `K[[s]]`, `Q = s²`, `K` any field; `G = F(1)`, `H = F(Q)` with
`F(x) = Σ xⁿQ^{n²}/(Q)_n` (`rk_F219`), `h*`, `g*` the weighted sums of v201 (`ZS.schS 1 0`,
`ZS.schS 0 1`). The Durfee identity (classical in the text) is `V152.cauchyQ` at `N = 0`. -/
theorem lemmaP219 :
    rk_F219 ((X : K⟦X⟧) ^ 2) * schS 0 1 - rk_F219 1 * schS 1 0 = -1 := by
  have h := rk_sum_r (K := K)
  have e : (fun κ : ℕ ↦ (X ^ (2 * κ) * rk_r κ * Pinv κ : K⟦X⟧)) = fun κ ↦
      rk_F219 1 * (X ^ (2 * κ) * sch 1 0 κ * Pinv κ) +
        -rk_F219 (X ^ 2) * (X ^ (2 * κ) * sch 0 1 κ * Pinv κ) := funext fun κ ↦ by
    rw [rk_r_sch, sch_lin]; ring
  rw [e] at h
  have h' := ((summable_sch (1 : K⟦X⟧) 0 Pinv).hasSum.mul_left (rk_F219 1)).add
    ((summable_sch (0 : K⟦X⟧) 1 Pinv).hasSum.mul_left (-rk_F219 (X ^ 2)))
  have := h'.unique h
  rw [schS, schS]
  linear_combination -this

end MockTheta.RK
