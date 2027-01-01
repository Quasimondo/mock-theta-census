module

public import MockTheta.N63GCoef
public import QSeries.Analytic.EulerianSigmoid
import Mathlib.Tactic

/-!
# v248 §2: the derivatives of `V₀` and `Li_{−2j}(−e^w)` as Eulerian-type polynomials in `u`

On the strip `|Im w| < π`, with `u = σ(w) = e^w/(1 + e^w)` (`QSeries.Analytic.eul_sig`) and the
Eulerian-type polynomials `P₀ = X`, `P_{m+1} = X(1 − X)P_m′` (`QSeries.Analytic.eul_P`, in
`ℤ[X]`), for `V₀ = N51.n51_dV 0 = −w²/2 + Li₂(−e^w)`:

* `n68_e_dV0_two`: `V₀″(w) = −(1 + u)`;
* `n68_e_dV0`: `V₀^{(j+3)}(w) = −P_{j+1}(u)` (i.e. `V^{(k)} = −P_{k−2}(u)` for `k ≥ 3`);
* `n68_e_Li`: `Li_{−2j}(−e^w) = n63_f_Li (j + 1) w = −P_{2j}(u)`
  (i.e. `Li_{2−2j}(−e^w) = −P_{2j−2}(u)` for `j ≥ 1`);
* `n68_e_amp_eq`: on the strip the amplitudes `a_m = n63_g_amp N m` are `A_{N,m}(u)` for fixed
  polynomials `n68_e_ampP N m ∈ ℚ[X]`, where
  `Σ_m A_{N,m}t^m = exp(−Σ_{j<N} b_{j+1}t^{2j+1}P_{2j}(X))` truncated, `b_j = B_{2j}(½)/(2j)!`.
-/

@[expose] public section

open Complex Polynomial QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.N49 MockTheta.N51 MockTheta.N63

lemma n68_e_strip_ne {w : ℂ} (hw : w ∈ {w : ℂ | |w.im| < π}) : 1 + cexp w ≠ 0 :=
  n63_f_one_add_exp_ne hw

/-- `V₀″(w) = −(1 + u)` on the strip. -/
theorem n68_e_dV0_two {w : ℂ} (hw : |w.im| < π) :
    iteratedDeriv 2 (n51_dV 0) w = -(1 + eul_sig w) := by
  rw [n63_g_dV0_d2 hw, eul_sig]; ring

/-- `V₀‴ = −P₁(u)` on the strip, as an identity of functions there. -/
lemma n68_e_dV0_three {w : ℂ} (hw : |w.im| < π) :
    iteratedDeriv 3 (n51_dV 0) w = aeval (eul_sig w) (-eul_P 1) := by
  have hne := n63_f_one_add_exp_ne hw
  rw [n63_g_dV0_d3 hw, map_neg, eul_P_one]
  simp only [map_mul, map_sub, aeval_X, map_one, eul_sig]
  field_simp
  ring

/-- **`V₀^{(j+3)}(w) = −P_{j+1}(u)`** on the strip `|Im w| < π`, `u = e^w/(1 + e^w)`. -/
theorem n68_e_dV0 {w : ℂ} (hw : |w.im| < π) (j : ℕ) :
    iteratedDeriv (j + 3) (n51_dV 0) w = -aeval (eul_sig w) (eul_P (j + 1)) := by
  have h := eul_iteratedDeriv n63_g_strip_open (fun v hv ↦ n68_e_strip_ne hv) (-eul_P 1)
    (f := iteratedDeriv 3 (n51_dV 0)) (fun v hv ↦ n68_e_dV0_three hv) j w hw
  rw [eul_op_iterate_neg, eul_op_iterate_P, map_neg, add_comm 1 j] at h
  rw [← h, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
    iteratedDeriv_eq_iterate]

/-- **`Li_{−2j}(−e^w) = −P_{2j}(u)`** on the strip (`n63_f_Li (j + 1) w = Li_{2−2(j+1)}(−e^w)`). -/
theorem n68_e_Li {w : ℂ} (hw : |w.im| < π) (j : ℕ) :
    n63_f_Li (j + 1) w = -aeval (eul_sig w) (eul_P (2 * j)) := by
  have h := eul_iteratedDeriv n63_g_strip_open (fun v hv ↦ n68_e_strip_ne hv) (-eul_P 0)
    (f := n63_f_L0) (fun v _ ↦ by simp [n63_f_L0, eul_P_zero, eul_sig, neg_div]) (2 * j) w hw
  rw [eul_op_iterate_neg, eul_op_iterate_P, map_neg, zero_add] at h
  rw [n63_f_Li_succ, h]

/-! ### The amplitudes as polynomials in `u` -/

/-- `b_j = B_{2j}(½)/(2j)!` as a rational number. -/
def n68_e_bq (j : ℕ) : ℚ := (Polynomial.bernoulli (2 * j)).eval (1 / 2) / ((2 * j)! : ℚ)

lemma n68_e_bq_eq (j : ℕ) : n63_b_coef j = (n68_e_bq j : ℂ) := by
  simp [n63_b_coef, n68_e_bq]

/-- `c_j = b_{j+1}·Li_{−2j}(−e^w) = −b_{j+1}P_{2j}(u)` as a polynomial in `u`. -/
def n68_e_cP (j : ℕ) : ℚ[X] := -(C (n68_e_bq (j + 1)) * (eul_P (2 * j)).map (algebraMap ℤ ℚ))

/-- The amplitude polynomial: `a_m = A_{N,m}(u)` (`n63_g_ampc` with `c_j = n68_e_cP j`). -/
def n68_e_ampP (N m : ℕ) : ℚ[X] :=
  ∑ p ∈ Finset.range N, ∑ g : Fin p → Fin N,
    if n63_g_deg g = m then (∏ i, n68_e_cP (g i)) * C ((p ! : ℚ)⁻¹) else 0

lemma n68_e_c_eq {w : ℂ} (hw : |w.im| < π) (j : ℕ) :
    n63_g_c j w = aeval (eul_sig w) (n68_e_cP j) := by
  rw [n63_g_c, n68_e_Li hw, n68_e_bq_eq, n68_e_cP, map_neg, map_mul, aeval_C,
    aeval_map_algebraMap]
  simp

/-- **The amplitudes are polynomials in `u`**: `a_m(w) = A_{N,m}(u)` on the strip. -/
theorem n68_e_amp_eq (N m : ℕ) {w : ℂ} (hw : |w.im| < π) :
    n63_g_amp N m w = aeval (eul_sig w) (n68_e_ampP N m) := by
  rw [n63_g_amp, n63_g_ampc, n68_e_ampP]
  simp only [map_sum, n68_e_c_eq hw]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  split_ifs
  · simp [map_prod, div_eq_mul_inv]
  · simp

end MockTheta.N68
