module

public import MockTheta.V115P96
import Mathlib.Tactic

/-!
# v114 Lemma P95 (ii): special values of `ℱ̃`

Formal setting of `MockTheta.V115` (`p = X` in `K⸨X⸩`), with
`ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k}p^{k(k−1)}/(−p/y; p²)_k` (`V115.ve_Ftil`) and Ramanujan's
third-order `ν(p) = Σ_{n≥0} p^{n(n+1)}/(−p; p²)_{n+1}`, `φ(p) = Σ_{n≥0} p^{n²}/(−p²; p²)_n`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

noncomputable section

namespace MockTheta.N55

open MockTheta.Theorem31 QSeries.Identities MockTheta.V115

variable {K : Type*} [Field K]

/-- Ramanujan's third-order `ν(p) = Σ_{n≥0} p^{n(n+1)}/(−p; p²)_{n+1}`, formally. -/
def n55e_nu : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (n + 1)) / (-(pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_(n + 1)

/-- Ramanujan's third-order `φ(p) = Σ_{n≥0} p^{n²}/(−p²; p²)_n`, formally. -/
def n55e_phi : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (n ^ 2) / (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n

theorem n55e_v_negpp2 : Valued.v (-(pp : K⸨X⸩) ^ 2) < 1 := by
  rw [Valuation.map_neg, v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num

theorem n55e_phi_hasSum : HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n ^ 2) /
    (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n) (n55e_phi (K := K)) := by
  refine (LaurentSeries.summable_of_valuation_le 0 fun n ↦ ?_).hasSum
  rw [map_div₀, valuation_qPochhammer n55e_v_negpp2 ve_vp2, div_one, v_pp_pow, exp_le_exp]
  push_cast; nlinarith

theorem n55e_poch_neg_ne (n : ℕ) : (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n ≠ 0 := by
  intro h
  have := valuation_qPochhammer (n55e_v_negpp2 (K := K)) ve_vp2 n
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `ℱ̃(1) = −(1 − p)·ν(p)`. -/
theorem n55e_P95_one : ve_Ftil (K := K) 1 = -(1 - pp) * n55e_nu := by
  have h : ∀ k : ℕ, (1 : K⸨X⸩)⁻¹ ^ (k + 1) * (pp : K⸨X⸩) ^ ((k + 1) * k) /
      (-(pp : K⸨X⸩) / 1; (pp : K⸨X⸩) ^ 2)_(k + 1) =
      (pp : K⸨X⸩) ^ (k * (k + 1)) / (-(pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_(k + 1) := fun k ↦ by
    rw [inv_one, one_pow, one_mul, div_one, mul_comm (k + 1) k]
  unfold ve_Ftil n55e_nu
  rw [tsum_congr h]

/-- `ℱ̃(1/p) = −(1 − p)·(φ(p) − 1)`. -/
theorem n55e_P95_inv : ve_Ftil (K := K) (pp⁻¹) = -(1 - pp) * (n55e_phi - 1) := by
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h0 := (n55e_phi_hasSum (K := K)).summable.tsum_eq_zero_add
  have e0 : (pp : K⸨X⸩) ^ (0 ^ 2) / (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_0 = 1 := by
    rw [qPochhammer_zero]; simp
  rw [e0] at h0
  have h : ∀ k : ℕ, (pp : K⸨X⸩)⁻¹⁻¹ ^ (k + 1) * (pp : K⸨X⸩) ^ ((k + 1) * k) /
      (-(pp : K⸨X⸩) / pp⁻¹; (pp : K⸨X⸩) ^ 2)_(k + 1) =
      (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(k + 1) := fun k ↦ by
    rw [inv_inv, div_inv_eq_mul, show -(pp : K⸨X⸩) * pp = -pp ^ 2 by ring, ← pow_add]
    congr 2
    ring
  unfold ve_Ftil
  rw [tsum_congr h, show n55e_phi (K := K) = _ from h0, add_sub_cancel_left]

/-- `ℱ̃(p) = −(1 − p)·φ(p)/(2p)` (characteristic `≠ 2`). -/
theorem n55e_P95_pp (h2 : (2 : K) ≠ 0) :
    ve_Ftil (K := K) pp = -(1 - pp) * (n55e_phi / (2 * pp)) := by
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    have := (map_ne_zero (algebraMap K K⸨X⸩)).mpr h2
    rwa [map_ofNat] at this
  rw [ve_Ftil, n55e_phi, ← tsum_div_const]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [show -(pp : K⸨X⸩) / pp = -1 by field_simp, qPochhammer_succ,
    show (1 : K⸨X⸩) - -1 = 2 by ring, show -1 * (pp : K⸨X⸩) ^ 2 = -pp ^ 2 by ring]
  have hq := n55e_poch_neg_ne (K := K) k
  rw [inv_pow, show (k + 1) * k = k ^ 2 + k by ring, pow_add, pow_succ]
  field_simp
  ring

/-- `ℱ̃(−1/p) = −(1 − p)·((p; p²)∞ − 1)` (Euler). -/
theorem n55e_P95_neginv :
    ve_Ftil (K := K) (-pp⁻¹) = -(1 - pp) * (((pp : K⸨X⸩); pp ^ 2)_∞ - 1) := by
  have hpp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have H := hasSum_qPochhammerInf (pp : K⸨X⸩) (q := (pp : K⸨X⸩) ^ 2) ve_tn2
  have H1 := (hasSum_nat_add_iff' 1).mpr H
  simp only [Finset.range_one, Finset.sum_singleton, qPochhammerInfInner, qPochhammer_zero,
    pow_zero, Nat.choose_zero_succ, mul_one] at H1
  rw [bInv_one] at H1
  rw [ve_Ftil, ← H1.tsum_eq]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hu : IsUnit (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(k + 1)) :=
    isUnit_iff_ne_zero.mpr (ve_c2_ne (K := K) (k + 1))
  rw [hu.bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  rw [show -(pp : K⸨X⸩) / -pp⁻¹ = pp ^ 2 by field_simp, inv_neg, inv_inv, ← pow_mul]
  have e : (k + 1) * k = 2 * (k + 1).choose 2 := by
    have := ve_two_choose_add (k + 1)
    nlinarith
  rw [e, div_eq_mul_inv]
  ring

/-- **Lemma P95 (ii)** (v114): `ℱ̃(1) = −(1 − p)·ν(p)`, `ℱ̃(1/p) = −(1 − p)·(φ(p) − 1)`,
`ℱ̃(p) = −(1 − p)·φ(p)/(2p)`, `ℱ̃(−1/p) = −(1 − p)·((p; p²)∞ − 1)`.

Scope: formal, in `K⸨X⸩` with `p = X` (`K` a field of characteristic `≠ 2`, needed for the
value at `p`); `ℱ̃` is `V115.ve_Ftil` (the series of §0 item 1 of v114, each value an `X`-adic
sum), `ν`, `φ` are Ramanujan's third-order functions as formal series (`n55e_nu`, `n55e_phi`).
The first three values are rearrangements of the series; the last is Euler's identity
`Σ_n (−1)ⁿp^{n²}/(p²; p²)_n = (p; p²)∞`.
[formalises: v114 Lemma P95 (ii)] -/
theorem n55e_lemmaP95_ii (h2 : (2 : K) ≠ 0) :
    ve_Ftil (K := K) 1 = -(1 - pp) * n55e_nu ∧
    ve_Ftil (K := K) (pp⁻¹) = -(1 - pp) * (n55e_phi - 1) ∧
    ve_Ftil (K := K) pp = -(1 - pp) * (n55e_phi / (2 * pp)) ∧
    ve_Ftil (K := K) (-pp⁻¹) = -(1 - pp) * (((pp : K⸨X⸩); pp ^ 2)_∞ - 1) :=
  ⟨n55e_P95_one, n55e_P95_inv, n55e_P95_pp h2, n55e_P95_neginv⟩

end MockTheta.N55
