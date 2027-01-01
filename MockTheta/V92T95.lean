module

public import MockTheta.V92T94
public import QSeries.Identities.Theta
public import MockTheta.Durfee
import Mathlib.Tactic

/-!
# v92 Theorem 95: forms of `𝔐`

Setting of `MockTheta/V85T86.lean` and `MockTheta/V92T94.lean`: `Q = X⁴` in `K⸨X⸩`,
`𝔐 = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}` (`ve_M`). Notation of v92:
`h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j` (`ve_h`), `D_j = Σ_{A,B>j} Q^{AB}` (`ve_Dj`).
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85

variable {K : Type*} [Field K]

/-- `h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j`. -/
noncomputable def ve_h (j : ℕ) : K⸨X⸩ :=
  (-1) ^ j * (ve_Q ^ ((j + 1).choose 2))⁻¹ / (ve_Q; ve_Q)_j

/-- `D_j = Σ_{A,B>j} Q^{AB}`, written with `A = a + 1 + j`, `B = b + 1 + j`. -/
noncomputable def ve_Dj (j : ℕ) : K⸨X⸩ :=
  ∑' p : ℕ × ℕ, ve_Q ^ ((p.1 + 1 + j) * (p.2 + 1 + j))

/-- The terms `h_j·Q^{(a+1+j)(b+1+j)}` of the triple series. -/
noncomputable def ve_t3 (x : (ℕ × ℕ) × ℕ) : K⸨X⸩ :=
  ve_h x.2 * ve_Q ^ ((x.1.1 + 1 + x.2) * (x.1.2 + 1 + x.2))

lemma ve_choose_le (a b j : ℕ) :
    a + b + j + (j + 1).choose 2 ≤ (a + 1 + j) * (b + 1 + j) := by
  have : 2 * (j + 1).choose 2 = (j + 1) * j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith
  nlinarith

lemma ve_v_t3 (x : (ℕ × ℕ) × ℕ) :
    Valued.v (ve_t3 (K := K) x) ≤ exp (-((x.1.1 + x.1.2 + x.2 : ℕ) : ℤ)) := by
  have hc := ve_choose_le x.1.1 x.1.2 x.2
  have hv : Valued.v ((-1 : K⸨X⸩) ^ x.2) = 1 := by simp
  rw [ve_t3, ve_h, map_mul, map_div₀, map_mul, map_inv₀, v_qPoch, div_one, hv, one_mul,
    ← pow_mul, ← pow_mul, v_pp_pow, v_pp_pow, ← exp_neg, ← exp_add, exp_le_exp]
  push_cast
  have := (by exact_mod_cast hc : ((x.1.1 + x.1.2 + x.2 : ℕ) : ℤ) + ((x.2 + 1).choose 2 : ℕ) ≤
    (((x.1.1 + 1 + x.2) * (x.1.2 + 1 + x.2) : ℕ) : ℤ))
  push_cast at this
  nlinarith

lemma ve_summable_t3 : Summable (ve_t3 (K := K)) := by
  refine QSeries.Identities.summable_of_valuation_le_exp (fun x ↦ x.1.1 + x.1.2 + x.2) ?_ ve_v_t3
  rw [tendsto_atTop]
  intro D
  have hfin : ((Set.Iic D ×ˢ Set.Iic D) ×ˢ Set.Iic D : Set ((ℕ × ℕ) × ℕ)).Finite :=
    ((Set.finite_Iic D).prod (Set.finite_Iic D)).prod (Set.finite_Iic D)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hx
  omega

/-- Euler: `(Q)∞·Q^{ab}/(Q)_{a+b−1} = Σ_j h_j Q^{(a+j)(b+j)}`. -/
lemma ve_hasSum_row (p : ℕ × ℕ) :
    HasSum (fun j ↦ ve_t3 (K := K) (p, j)) (ve_E * ve_g p) := by
  have hq := ve_tn (K := K)
  have hqa : IsTopologicallyNilpotent ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2)) :=
    QSeries.Identities.isTopologicallyNilpotent_of_valuation_le
      (by rw [← pow_mul, v_pp_pow, exp_le_exp]; omega)
  have h := (hasSum_qPochhammerInf ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2)) hq).mul_left
    (ve_Q ^ ((p.1 + 1) * (p.2 + 1)))
  have hE : (ve_E : K⸨X⸩) = (ve_Q; ve_Q)_(p.1 + p.2 + 1) *
      ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2); ve_Q)_∞ := by
    change ((ve_Q : K⸨X⸩); ve_Q)_∞ = _
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (p.1 + p.2 + 1) hq, ← pow_succ']
  have hne := qPoch_ne_zero (K := K) (p.1 + p.2 + 1)
  rw [show ve_E * ve_g p = ve_Q ^ ((p.1 + 1) * (p.2 + 1)) *
      ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2); ve_Q)_∞ by
    rw [hE, ve_g]; field_simp]
  refine h.congr_fun fun k ↦ ?_
  have hk := qPoch_ne_zero (K := K) k
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr hk).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val, ve_t3, ve_h]
  have h1 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  have h2 := ve_two_choose k
  have he : (ve_Q : K⸨X⸩) ^ ((p.1 + 1 + k) * (p.2 + 1 + k)) = ve_Q ^ ((p.1 + 1) * (p.2 + 1)) *
      (ve_Q ^ (p.1 + p.2 + 2)) ^ k * ve_Q ^ k.choose 2 * ve_Q ^ ((k + 1).choose 2) := by
    simp only [← pow_mul, ← pow_add]; congr 1; nlinarith
  have hQ : (ve_Q : K⸨X⸩) ^ ((k + 1).choose 2) ≠ 0 := pow_ne_zero _ ve_pp4_ne
  rw [he, neg_pow]
  field_simp
  rw [neg_pow]
  ring

lemma ve_summable_Dj (j : ℕ) :
    Summable (fun p : ℕ × ℕ ↦ (ve_Q : K⸨X⸩) ^ ((p.1 + 1 + j) * (p.2 + 1 + j))) :=
  ve_summable_prod fun p ↦ by
    rw [← pow_mul, v_pp_pow, exp_le_exp]; push_cast; nlinarith

lemma ve_tsum_t3 : ∑' x, ve_t3 (K := K) x = ve_M := by
  have hA := (ve_summable_t3 (K := K)).hasSum.prod_fiberwise fun p ↦ ve_hasSum_row p
  rw [ve_M, ← tsum_mul_left]
  exact hA.tsum_eq.symm ▸ rfl

/-- **Theorem 95 (iii)** (v92): `𝔐 = Σ_{j≥0} h_j·D_j`, `h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j`,
`D_j = Σ_{A,B>j} Q^{AB}`.

Scope: in `K⸨X⸩`, `Q = X⁴`; the sums are `X`-adic; `D_j` is `ve_Dj` (with `A = a + 1 + j`,
`B = b + 1 + j`, `a, b ≥ 0`).

[formalises: v92 Theorem 95 (iii)] -/
theorem theorem95_iii : HasSum (fun j ↦ ve_h j * ve_Dj j) (ve_M : K⸨X⸩) := by
  have hsw := (Equiv.prodComm ℕ (ℕ × ℕ)).hasSum_iff.mpr (ve_summable_t3 (K := K)).hasSum
  rw [ve_tsum_t3] at hsw
  refine hsw.prod_fiberwise fun j ↦ ?_
  exact ((ve_summable_Dj j).hasSum.mul_left (ve_h j))

/-! ### Theorem 95 (iv) -/

/-- `H_k = Σ_{j≤k} h_j`. -/
noncomputable def ve_H (k : ℕ) : K⸨X⸩ := ∑ j ∈ range (k + 1), ve_h j

/-- The triangle swap `Σ_j u_j Σ_{i≥0} v_{j+i} = Σ_N v_N Σ_{j≤N} u_j`. -/
lemma ve_tri (u v : ℕ → K⸨X⸩) (hs : Summable fun x : ℕ × ℕ ↦ u x.1 * v (x.1 + x.2))
    (hv : ∀ j, Summable fun i ↦ v (j + i)) :
    HasSum (fun N ↦ v N * ∑ j ∈ range (N + 1), u j) (∑' j, u j * ∑' i, v (j + i)) := by
  have h1 := hs.hasSum.prod_fiberwise fun j ↦ ((hv j).hasSum.mul_left (u j))
  have h2 := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hs.hasSum).sigma fun N ↦ hasSum_fintype _
  rw [← h1.tsum_eq] at h2
  convert h2 using 1
  funext N
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal N) (fun x : ℕ × ℕ ↦ u x.1 * v (x.1 + x.2)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  simp only
  rw [Nat.add_sub_cancel' (by omega)]; ring

/-- `2·Σ_{b≥a} f = Σ f + Σ_{a=b} f` for symmetric `f`. -/
lemma ve_upper_gen (f : ℕ × ℕ → K⸨X⸩) (hsym : ∀ a b, f (a, b) = f (b, a))
    (hf : Summable f) (hu : Summable fun p : ℕ × ℕ ↦ f (p.1, p.1 + p.2))
    (hu1 : Summable fun p : ℕ × ℕ ↦ f (p.1, p.1 + (p.2 + 1)))
    (hd : Summable fun a ↦ f (a, a)) :
    2 * ∑' p : ℕ × ℕ, f (p.1, p.1 + p.2) = ∑' p, f p + ∑' a : ℕ, f (a, a) := by
  -- `u` splits into `i = 0` and `i ≥ 1`
  have h3 : HasSum (fun p : ℕ × ℕ ↦ if p.2 = 0 then f (p.1, p.1 + p.2) else 0)
      (∑' a : ℕ, f (a, a)) := by
    have e : Function.Injective (fun N : ℕ ↦ ((N, 0) : ℕ × ℕ)) := fun a b h ↦ by simpa using h
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · exact absurd ⟨x.1, by ext <;> simp [h]⟩ hx
      · rfl
    · convert hd.hasSum using 1
      funext N; simp
  have h4 : HasSum (fun p : ℕ × ℕ ↦ if p.2 = 0 then 0 else f (p.1, p.1 + p.2))
      (∑' p : ℕ × ℕ, f (p.1, p.1 + (p.2 + 1))) := by
    have e : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · rfl
      · exact absurd ⟨(x.1, x.2 - 1), by ext <;> simp; omega⟩ hx
    · convert hu1.hasSum using 1
      funext p; simp
  have hA := (h3.add h4).unique (by
    convert hu.hasSum using 1; funext p; split_ifs <;> simp)
  -- `g` splits into `a ≤ b` and `a > b`
  have h1 : HasSum (fun p : ℕ × ℕ ↦ if p.1 ≤ p.2 then f p else 0)
      (∑' p : ℕ × ℕ, f (p.1, p.1 + p.2)) := by
    have e : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.1 + p.2)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (by omega)
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · exact absurd ⟨(x.1, x.2 - x.1), by ext <;> simp; omega⟩ hx
      · rfl
    · convert hu.hasSum using 1
      funext p; simp
  have h2 : HasSum (fun p : ℕ × ℕ ↦ if p.1 ≤ p.2 then 0 else f p)
      (∑' p : ℕ × ℕ, f (p.1, p.1 + (p.2 + 1))) := by
    have e : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + p.2 + 1, p.1)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (by omega)
    refine (e.hasSum_iff fun x hx ↦ ?_).mp ?_
    · split_ifs with h
      · rfl
      · exact absurd ⟨(x.2, x.1 - x.2 - 1), by ext <;> simp; omega⟩ hx
    · convert hu1.hasSum using 1
      funext p
      simp only [Function.comp_apply, show ¬ (p.1 + p.2 + 1 ≤ p.1) by omega, ↓reduceIte]
      rw [hsym]; congr 2
  have hT := (h1.add h2).unique (by
    convert hf.hasSum using 1; funext p; split_ifs <;> simp)
  rw [← hT, ← hA]
  ring

lemma ve_v_Qpow (n : ℕ) : Valued.v ((ve_Q : K⸨X⸩) ^ n) = exp (-((4 * n : ℕ) : ℤ)) := by
  rw [← pow_mul, v_pp_pow]

lemma ve_summ_Qpow {e : ℕ × ℕ → ℕ} (h : ∀ p, p.1 + p.2 ≤ e p) :
    Summable (fun p ↦ (ve_Q : K⸨X⸩) ^ e p) :=
  ve_summable_prod fun p ↦ by rw [ve_v_Qpow, exp_le_exp]; have := h p; push_cast; omega

lemma ve_one_sub_Q_ne {A : ℕ} (hA : 0 < A) : (1 : K⸨X⸩) - ve_Q ^ A ≠ 0 := by
  intro h
  have := v_one_sub (K := K) (k := 4 * A) (by omega)
  rw [pow_mul, ← ve_Q] at this
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `Σ_{k≥0} (Q^A)^k = 1/(1 − Q^A)`, `A ≥ 1`. -/
lemma ve_geom {A : ℕ} (hA : 0 < A) :
    HasSum (fun k : ℕ ↦ ((ve_Q : K⸨X⸩) ^ A) ^ k) (1 - ve_Q ^ A)⁻¹ := by
  have hs : Summable (fun k : ℕ ↦ ((ve_Q : K⸨X⸩) ^ A) ^ k) :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [← pow_mul, ve_v_Qpow, exp_le_exp]; push_cast; nlinarith
  set x : K⸨X⸩ := ve_Q ^ A with hx
  have h1 := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have h2 := hs.hasSum.mul_left x
  have e := h1.unique (by simpa only [pow_succ'] using h2)
  simp only [range_one, sum_singleton, pow_zero] at e
  convert hs.hasSum using 1
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination e

/-- `L_A = Q^{A²}(1 + Q^A)/(1 − Q^A)` at `A = N + 1`. -/
noncomputable def ve_L (N : ℕ) : K⸨X⸩ :=
  ve_Q ^ ((N + 1) * (N + 1)) * (1 + ve_Q ^ (N + 1)) / (1 - ve_Q ^ (N + 1))

/-- `D_j = Σ_{A>j} Q^{A²}(1 + Q^A)/(1 − Q^A)`. -/
lemma ve_hasSum_Dj (j : ℕ) : HasSum (fun a ↦ ve_L (K := K) (j + a)) (ve_Dj j) := by
  set f : ℕ × ℕ → K⸨X⸩ := fun p ↦ ve_Q ^ ((p.1 + 1 + j) * (p.2 + 1 + j)) with hf
  have hsym : ∀ a b, f (a, b) = f (b, a) := fun a b ↦ by simp only [hf, mul_comm]
  have hfs : Summable f := ve_summ_Qpow fun p ↦ by nlinarith
  have hu : Summable fun p : ℕ × ℕ ↦ f (p.1, p.1 + p.2) := ve_summ_Qpow fun p ↦ by nlinarith
  have hu1 : Summable fun p : ℕ × ℕ ↦ f (p.1, p.1 + (p.2 + 1)) :=
    ve_summ_Qpow fun p ↦ by nlinarith
  have hd : Summable fun a ↦ f (a, a) :=
    LaurentSeries.summable_of_valuation_le 0 fun a ↦ by
      simp only [hf]; rw [ve_v_Qpow, exp_le_exp]; push_cast; nlinarith
  have hup := ve_upper_gen f hsym hfs hu hu1 hd
  have hrow : ∀ a : ℕ, HasSum (fun k ↦ f (a, a + k))
      (ve_Q ^ ((a + 1 + j) * (a + 1 + j)) * (1 - ve_Q ^ (a + 1 + j))⁻¹) := fun a ↦ by
    convert (ve_geom (K := K) (A := a + 1 + j) (by omega)).mul_left
      (ve_Q ^ ((a + 1 + j) * (a + 1 + j))) using 1
    funext k
    simp only [hf, ← pow_mul, ← pow_add]
    congr 1; ring
  have hU := hu.hasSum.prod_fiberwise hrow
  have hD := (hU.mul_left 2).sub hd.hasSum
  rw [hup, add_sub_cancel_right] at hD
  convert hD using 1
  swap; · rfl
  funext a
  have hne := ve_one_sub_Q_ne (K := K) (A := a + 1 + j) (by omega)
  simp only [ve_L, hf, show j + a + 1 = a + 1 + j by ring]
  field_simp
  ring

lemma ve_v_h (j : ℕ) : Valued.v (ve_h (K := K) j) = exp (((4 * (j + 1).choose 2 : ℕ) : ℤ)) := by
  have hv : Valued.v ((-1 : K⸨X⸩) ^ j) = 1 := by simp
  rw [ve_h, map_div₀, map_mul, map_inv₀, v_qPoch, div_one, hv, one_mul, ve_v_Qpow, ← exp_neg,
    neg_neg]

lemma ve_v_L (N : ℕ) : Valued.v (ve_L (K := K) N) ≤ exp (-((4 * ((N + 1) * (N + 1)) : ℕ) : ℤ)) := by
  have h1 : Valued.v (1 - (ve_Q : K⸨X⸩) ^ (N + 1)) = 1 := by
    have := v_one_sub (K := K) (k := 4 * (N + 1)) (by omega)
    rwa [pow_mul] at this
  have h2 : Valued.v (1 + (ve_Q : K⸨X⸩) ^ (N + 1)) ≤ 1 := by
    refine (Valuation.map_add _ _ _).trans (max_le (by simp) ?_)
    rw [ve_v_Qpow, ← exp_zero, exp_le_exp]; omega
  rw [ve_L, map_div₀, map_mul, h1, div_one, ve_v_Qpow]
  exact mul_le_of_le_one_right' h2

/-- **Theorem 95 (iv)** (v92), first form: `𝔐 = Σ_{A≥1} Q^{A²}·(1 + Q^A)/(1 − Q^A)·H_{A−1}`.

Scope: in `K⸨X⸩`, `Q = X⁴`; `A = N + 1`; `H_k = Σ_{j≤k} h_j` (`ve_H`); `X`-adic sums.

[formalises: v92 Theorem 95 (iv, 𝔐)] -/
theorem theorem95_iv_M : HasSum (fun N ↦ ve_L N * ve_H N) (ve_M : K⸨X⸩) := by
  have hs : Summable fun x : ℕ × ℕ ↦ ve_h (K := K) x.1 * ve_L (x.1 + x.2) :=
    ve_summable_prod fun x ↦ by
      rw [map_mul, ve_v_h]
      calc _ ≤ exp (((4 * (x.1 + 1).choose 2 : ℕ) : ℤ)) *
            exp (-((4 * ((x.1 + x.2 + 1) * (x.1 + x.2 + 1)) : ℕ) : ℤ)) := by
            gcongr; exact ve_v_L _
        _ ≤ _ := by
          rw [← exp_add, exp_le_exp]
          have := ve_two_choose x.1
          push_cast at this ⊢
          nlinarith
  have h := ve_tri ve_h ve_L hs fun j ↦ (ve_hasSum_Dj (K := K) j).summable
  simp only [fun j ↦ (ve_hasSum_Dj (K := K) j).tsum_eq, (theorem95_iii (K := K)).tsum_eq] at h
  exact h

lemma ve_summable_diag3 : Summable fun x : ℕ × ℕ ↦ ve_t3 (K := K) ((x.1, x.1), x.2) :=
  ve_summable_prod fun x ↦ (ve_v_t3 _).trans (exp_le_exp.mpr (by push_cast; omega))

lemma ve_summable_sq (j : ℕ) :
    Summable fun a : ℕ ↦ (ve_Q : K⸨X⸩) ^ ((a + 1 + j) * (a + 1 + j)) :=
  LaurentSeries.summable_of_valuation_le 0 fun a ↦ by
    rw [ve_v_Qpow, exp_le_exp]; push_cast; nlinarith

/-- **Theorem 95 (iv)** (v92), second form: `𝔇 = Σ_{A≥1} Q^{A²}·H_{A−1}`.

Scope: as `theorem95_iv_M`; `𝔇 = (Q)∞·Σ_{a≥1} Q^{a²}/(Q)_{2a−1}` (`ve_D`).

[formalises: v92 Theorem 95 (iv, 𝔇)] -/
theorem theorem95_iv_D :
    HasSum (fun N ↦ (ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1)) * ve_H N) (ve_D : K⸨X⸩) := by
  have hF := (ve_summable_diag3 (K := K))
  have hA := hF.hasSum.prod_fiberwise fun a ↦ ve_hasSum_row (K := K) (a, a)
  have hval : ∑' x : ℕ × ℕ, ve_t3 (K := K) ((x.1, x.1), x.2) = ve_D := by
    rw [← hA.tsum_eq, tsum_mul_left]; rfl
  have hsw := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF.hasSum
  rw [hval] at hsw
  have hB := hsw.prod_fiberwise fun j ↦ (ve_summable_sq (K := K) j).hasSum.mul_left (ve_h j)
  have hs : Summable fun x : ℕ × ℕ ↦
      ve_h (K := K) x.1 * ve_Q ^ ((x.1 + x.2 + 1) * (x.1 + x.2 + 1)) := by
    refine ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hF).congr fun x ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ve_t3]
    congr 2; ring
  have h := ve_tri ve_h (fun N ↦ (ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1))) hs fun j ↦
    (ve_summable_sq (K := K) j).congr fun a ↦ by ring_nf
  have e : ∑' j, ve_h (K := K) j * ∑' a : ℕ, (ve_Q : K⸨X⸩) ^ ((a + 1 + j) * (a + 1 + j)) =
      ∑' j, ve_h (K := K) j * ∑' i : ℕ, (ve_Q : K⸨X⸩) ^ ((j + i + 1) * (j + i + 1)) :=
    tsum_congr fun j ↦ by congr 1; exact tsum_congr fun a ↦ by ring_nf
  rw [← hB.tsum_eq, e]
  exact h

/-- **Theorem 95 (iv)** (v92), third form: `C(1) = −Σ_{A≥1} Q^{A²}·H_{A−1}/(1 − Q^A)`, stated
for `2C(1) = Hi(−1)Tt(1) + Hi(1)Tt(−1)`.

Scope: as `theorem95_iv_M`; `Hi`, `Tt` at `ζ = ±1` as in `MockTheta/V85T86.lean`.

[formalises: v92 Theorem 95 (iv, C(1))] -/
theorem theorem95_iv_C :
    HasSum (fun N ↦ -(2 * ((ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1)) * ve_H N /
      (1 - ve_Q ^ (N + 1))))) (ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1)) := by
  rw [theorem94_c1]
  convert (theorem95_iv_M (K := K)).add theorem95_iv_D |>.neg using 1
  funext N
  have hne := ve_one_sub_Q_ne (K := K) (A := N + 1) (by omega)
  simp only [ve_L]
  field_simp
  ring

/-- **Theorem 95 (iv)** (v92): the three forms.

Scope: as `theorem95_iv_M`, `theorem95_iv_D`, `theorem95_iv_C`.

[formalises: v92 Theorem 95 (iv)] -/
theorem theorem95_iv :
    HasSum (fun N ↦ ve_L N * ve_H N) (ve_M : K⸨X⸩) ∧
      HasSum (fun N ↦ (ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1)) * ve_H N) (ve_D : K⸨X⸩) ∧
      HasSum (fun N ↦ -(2 * ((ve_Q : K⸨X⸩) ^ ((N + 1) * (N + 1)) * ve_H N /
        (1 - ve_Q ^ (N + 1))))) (ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1)) :=
  ⟨theorem95_iv_M, theorem95_iv_D, theorem95_iv_C⟩

/-! ### Theorem 95 (ii) -/

/-- The Durfee weights `w_m = (Q)∞·Q^{m²}/(Q)_m²`. -/
noncomputable def ve_w (m : ℕ) : K⸨X⸩ := ve_E * ve_Q ^ (m * m) / ((ve_Q; ve_Q)_m) ^ 2

/-- `Φ_L = Σ_{n=0}^{L} Q^{−n(n+1)}(Q)ₙ`. -/
noncomputable def ve_Φ (L : ℕ) : K⸨X⸩ :=
  ∑ n ∈ range (L + 1), (ve_Q ^ (n * (n + 1)))⁻¹ * (ve_Q; ve_Q)_n

lemma ve_E_ne : (ve_E : K⸨X⸩) ≠ 0 := by
  simpa using (isUnit_qPochhammerInf (ve_tn (K := K)) ve_tn).ne_zero

/-- Durfee: `Σ_m Q^{m²}/(Q)_m² = 1/(Q)∞`. -/
lemma ve_durfee : HasSum (fun m : ℕ ↦ (ve_Q : K⸨X⸩) ^ (m * m) / ((ve_Q; ve_Q)_m) ^ 2)
    (ve_E⁻¹) := by
  have h := MockTheta.V152.cauchyQ (K := K) (q := ve_Q) (d := 4)
    ⟨by norm_num, by rw [v_pp_pow]; norm_num⟩ 0
  simp only [mul_zero, add_zero, one_div] at h
  convert h using 2 with m
  rw [sq, sq]

lemma ve_hasSum_w : HasSum (ve_w (K := K)) 1 := by
  have := (ve_durfee (K := K)).mul_left ve_E
  rw [mul_inv_cancel₀ ve_E_ne] at this
  convert this using 2 with m
  rw [ve_w, mul_div_assoc]

lemma ve_T_rec (n : ℕ) :
    ∑ N ∈ range (n + 2), (ve_Q : K⸨X⸩) ^ ((n + 2) * N) / (ve_Q; ve_Q)_N =
      (1 - ve_Q ^ (n + 1)) * ∑ N ∈ range (n + 1), (ve_Q : K⸨X⸩) ^ ((n + 1) * N) / (ve_Q; ve_Q)_N +
        ve_Q ^ ((n + 1) * (n + 1)) / (ve_Q; ve_Q)_(n + 1) := by
  have key : ∀ M : ℕ, (ve_Q : K⸨X⸩) ^ ((n + 2) * (M + 1)) / (ve_Q; ve_Q)_(M + 1) +
      ve_Q ^ ((n + 1) * (M + 1)) / (ve_Q; ve_Q)_M =
      ve_Q ^ ((n + 1) * (M + 1)) / (ve_Q; ve_Q)_(M + 1) := fun M ↦ by
    have h1 := qPoch_ne_zero (K := K) M
    have h2 := ve_one_sub_ne (K := K) M
    rw [qPochhammer_succ', show (n + 2) * (M + 1) = (n + 1) * (M + 1) + (M + 1) by ring,
      pow_add]
    field_simp
    ring
  rw [Finset.mul_sum]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ',
    Finset.sum_range_succ' (fun N ↦ (ve_Q : K⸨X⸩) ^ ((n + 1) * N) / (ve_Q; ve_Q)_N)]
  have e2 : ∑ N ∈ range (n + 1), (ve_Q : K⸨X⸩) ^ (n + 1) *
      ((ve_Q : K⸨X⸩) ^ ((n + 1) * N) / (ve_Q; ve_Q)_N) =
      ∑ N ∈ range (n + 1), (ve_Q : K⸨X⸩) ^ ((n + 1) * (N + 1)) / (ve_Q; ve_Q)_N :=
    Finset.sum_congr rfl fun N _ ↦ by rw [mul_div_assoc', ← pow_add]; congr 2; ring
  have e3 : ∑ i ∈ range (n + 1), (ve_Q : K⸨X⸩) ^ ((n + 2) * (i + 1)) / (ve_Q; ve_Q)_(i + 1) =
      ∑ i ∈ range (n + 1), ((ve_Q : K⸨X⸩) ^ ((n + 1) * (i + 1)) / (ve_Q; ve_Q)_(i + 1) -
        ve_Q ^ ((n + 1) * (i + 1)) / (ve_Q; ve_Q)_i) :=
    Finset.sum_congr rfl fun M _ ↦ by rw [← key M]; ring
  rw [e2, e3, Finset.sum_sub_distrib, Finset.sum_range_succ
    (fun i ↦ (ve_Q : K⸨X⸩) ^ ((n + 1) * (i + 1)) / (ve_Q; ve_Q)_(i + 1))]
  simp only [mul_zero, pow_zero, qPochhammer_zero, div_one]
  ring

/-- The finite identity `Σ_{N≤n} Q^{(n+1)N}/(Q)_N = (Q)ₙ·Σ_{m≤n} Q^{m²}/(Q)_m²`. -/
lemma ve_fin (n : ℕ) : ∑ N ∈ range (n + 1), (ve_Q : K⸨X⸩) ^ ((n + 1) * N) / (ve_Q; ve_Q)_N =
    (ve_Q; ve_Q)_n * ∑ m ∈ range (n + 1), (ve_Q : K⸨X⸩) ^ (m * m) / ((ve_Q; ve_Q)_m) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := qPoch_ne_zero (K := K) n
    have h2 := ve_one_sub_ne (K := K) n
    rw [ve_T_rec, ih, Finset.sum_range_succ _ (n + 1), qPochhammer_succ' (n := n)]
    field_simp
    ring

lemma ve_bracket (n : ℕ) : ((ve_Q : K⸨X⸩); ve_Q)_n - ve_E * ∑ N ∈ range (n + 1),
    ve_Q ^ ((n + 1) * N) / (ve_Q; ve_Q)_N = (ve_Q; ve_Q)_n * ∑' i, ve_w (n + i + 1) := by
  have h := ((hasSum_nat_add_iff' (n + 1)).mpr (ve_hasSum_w (K := K))).tsum_eq
  have e : ∑' i, ve_w (K := K) (n + i + 1) = ∑' i, ve_w (i + (n + 1)) :=
    tsum_congr fun i ↦ by congr 1; ring
  rw [e, h, ve_fin, mul_left_comm, Finset.mul_sum]
  simp only [ve_w, mul_div_assoc]
  ring

lemma ve_v_E : Valued.v (ve_E : K⸨X⸩) ≤ 1 := by
  have := LaurentSeries.valuation_le_of_hasSum (ve_hasSum_eu (K := K)) 0 fun j ↦ by
    rw [ve_v_eu, exp_le_exp]; omega
  simpa using this

lemma ve_v_w (m : ℕ) : Valued.v (ve_w (K := K) m) ≤ exp (-((4 * (m * m) : ℕ) : ℤ)) := by
  rw [ve_w, map_div₀, map_mul, map_pow (Valued.v) ((ve_Q; ve_Q)_m), v_qPoch, one_pow, div_one,
    ve_v_Qpow]
  exact mul_le_of_le_one_left' ve_v_E

/-- **Theorem 95 (ii)** (v92): `𝔐 = Σ_{m≥1} w_m·Φ_{m−1}` with `w_m = (Q)∞Q^{m²}/(Q)_m²`, and
`Σ_{m≥0} w_m = 1`.

Scope: in `K⸨X⸩`, `Q = X⁴`; `m = N + 1`; `Φ_L = Σ_{n≤L} Q^{−n(n+1)}(Q)ₙ` (`ve_Φ`); `X`-adic
sums. The Durfee identity is `MockTheta.V152.cauchyQ` at `N = 0`.

[formalises: v92 Theorem 95 (ii)] -/
theorem theorem95_ii :
    HasSum (fun N ↦ ve_w (N + 1) * ve_Φ N) (ve_M : K⸨X⸩) ∧ HasSum (ve_w (K := K)) 1 := by
  refine ⟨?_, ve_hasSum_w⟩
  have hs : Summable fun x : ℕ × ℕ ↦ ((ve_Q : K⸨X⸩) ^ (x.1 * (x.1 + 1)))⁻¹ *
      (ve_Q; ve_Q)_x.1 * ve_w (x.1 + x.2 + 1) :=
    ve_summable_prod fun x ↦ by
      rw [map_mul, map_mul, map_inv₀, v_qPoch, mul_one, ve_v_Qpow, ← exp_neg, neg_neg]
      calc _ ≤ exp (((4 * (x.1 * (x.1 + 1)) : ℕ) : ℤ)) *
            exp (-((4 * ((x.1 + x.2 + 1) * (x.1 + x.2 + 1)) : ℕ) : ℤ)) := by
            gcongr; exact ve_v_w _
        _ ≤ _ := by
          rw [← exp_add, exp_le_exp]; push_cast; nlinarith
  have h := ve_tri (fun n ↦ ((ve_Q : K⸨X⸩) ^ (n * (n + 1)))⁻¹ * (ve_Q; ve_Q)_n)
    (fun N ↦ ve_w (N + 1)) hs fun j ↦
      ((summable_nat_add_iff (j + 1)).mpr (ve_hasSum_w (K := K)).summable).congr fun i ↦ by
        congr 1; ring
  have hi := (theorem95_i (K := K)).tsum_eq
  simp only [ve_bracket, ← mul_assoc] at hi
  rw [hi] at h
  exact h

end MockTheta.V92
