module

public import MockTheta.Theorem42
public import MockTheta.Stage3Finite
import Mathlib.Tactic

/-!
# v61: Lemma P15, Lemma P16 (limit) and Theorem 44, the identity (I2)

Notation of v61 (base `p`, `Q = p²`, `Π = (p;p²)∞`), all in the field of Laurent series in `p`
with the `X`-adic topology:

* `θ_j = Σ_{|n|≤j} (−1)ⁿ p^{−n²} = 1 + 2 Σ_{n=1}^{j} (−1)ⁿ p^{−n²}` (`thetaJ`),
* `ψ_j = Σ_{n=0}^{j} (−1)ⁿ p^{−n(n+1)}`, `ψ₋₁ = 0`; `psiS n = ψ_{n−1}`,
* `N_i[g] = Σ_{j≥0} p^{2j²+(2i+1)j} g_j/(Q;Q)_j` (`NN`), `n_i = N_i[1]`, `Υ_i = N_i[θ_j]`,
  `Ψ_i = N_i[ψ_{j+i−1}]`,
* `L(Y)_i = Y_i − Y_{i+1} − p^{2i+3} Y_{i+2}`.

The analytic statements (for complex `|p| < 1`) are in `MockTheta/N20I2*.lean`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V61

open Theorem31 PropN

variable {K : Type*} [Field K]

/-! ## Definitions -/

/-- The `j`-th term of `N_i[g]`. -/
noncomputable def NNt (i : ℕ) (g : ℕ → K⸨X⸩) (j : ℕ) : K⸨X⸩ :=
  pp ^ (2 * j ^ 2 + (2 * i + 1) * j) * g j / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j

/-- `N_i[g] = Σ_{j≥0} p^{2j²+(2i+1)j} g_j/(Q;Q)_j`. -/
noncomputable def NN (i : ℕ) (g : ℕ → K⸨X⸩) : K⸨X⸩ := ∑' j, NNt i g j

/-- `θ_j = 1 + 2 Σ_{n=1}^{j} (−1)ⁿ p^{−n²}`. -/
noncomputable def thetaJ (j : ℕ) : K⸨X⸩ :=
  1 + 2 * ∑ m ∈ range j, (-1) ^ (m + 1) * (pp : K⸨X⸩) ^ (-(((m + 1) ^ 2 : ℕ) : ℤ))

/-- `psiS n = ψ_{n−1} = Σ_{m<n} (−1)^m p^{−m(m+1)}`. -/
noncomputable def psiS (n : ℕ) : K⸨X⸩ :=
  ∑ m ∈ range n, (-1) ^ m * (pp : K⸨X⸩) ^ (-((m * (m + 1) : ℕ) : ℤ))

/-- `n_i = N_i[1]`. -/
noncomputable def nI (i : ℕ) : K⸨X⸩ := NN i fun _ ↦ 1

/-- `Υ_i = N_i[θ_j]`. -/
noncomputable def Ups (i : ℕ) : K⸨X⸩ := NN i thetaJ

/-- `Ψ_i = N_i[ψ_{j+i−1}]`. -/
noncomputable def PsiI (i : ℕ) : K⸨X⸩ := NN i fun j ↦ psiS (j + i)

/-- `Π = (p;p²)∞`. -/
noncomputable def PiP : K⸨X⸩ := ((pp : K⸨X⸩); pp ^ 2)_∞

/-! ## Valuations -/

lemma v_pp_zpow (z : ℤ) : Valued.v ((pp : K⸨X⸩) ^ z) = exp (-z) := by
  rw [map_zpow₀, v_pp, ← exp_zsmul]
  simp

lemma v_sign_pow (n : ℕ) : Valued.v ((-1 : K⸨X⸩) ^ n) = 1 := by simp

lemma v_two_le : Valued.v (2 : K⸨X⸩) ≤ 1 := by
  rw [show (2 : K⸨X⸩) = 1 + 1 by norm_num]
  exact (Valuation.map_add _ _ _).trans (by simp)

lemma hQv (j : ℕ) : Valued.v (((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) = 1 :=
  v_qPoch v_pp_sq_lt_one v_pp_sq_lt_one.le j

lemma hQ0 (j : ℕ) : ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j ≠ 0 :=
  qPoch_ne_zero' v_pp_sq_lt_one v_pp_sq_lt_one.le j

lemma v_thetaJ (j : ℕ) : Valued.v (thetaJ (K := K) j) ≤ exp ((j : ℤ) ^ 2) := by
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_one, ← exp_zero, exp_le_exp]; positivity
  · rw [map_mul]
    refine (mul_le_of_le_one_left' v_two_le).trans ?_
    refine Valuation.map_sum_le _ fun m hm ↦ ?_
    rw [map_mul, v_sign_pow, one_mul, v_pp_zpow, exp_le_exp, neg_neg]
    have := mem_range.mp hm
    push_cast
    nlinarith

lemma v_psiS (n : ℕ) : Valued.v (psiS (K := K) n) ≤ exp ((n : ℤ) ^ 2 - n) := by
  refine Valuation.map_sum_le _ fun m hm ↦ ?_
  rw [map_mul, v_sign_pow, one_mul, v_pp_zpow, exp_le_exp, neg_neg]
  have := mem_range.mp hm
  push_cast
  nlinarith

/-! ## The series `N_i[g]` -/

/-- The growth condition on the weights: `v(g_j) ≤ exp(j² + 2ij + C)`. -/
def Growth (i : ℕ) (g : ℕ → K⸨X⸩) (C : ℤ) : Prop :=
  ∀ j : ℕ, Valued.v (g j) ≤ exp ((j : ℤ) ^ 2 + 2 * i * j + C)

lemma v_NNt {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth i g C) (j : ℕ) :
    Valued.v (NNt i g j) ≤ exp (-(j : ℤ) ^ 2 - j + C) := by
  rw [NNt, map_div₀, map_mul, hQv, div_one, v_pp_pow]
  calc exp (-((2 * j ^ 2 + (2 * i + 1) * j : ℕ) : ℤ)) * Valued.v (g j)
      ≤ exp (-((2 * j ^ 2 + (2 * i + 1) * j : ℕ) : ℤ)) * exp ((j : ℤ) ^ 2 + 2 * i * j + C) :=
        mul_le_mul_right (hg j) _
    _ = exp (-((2 * j ^ 2 + (2 * i + 1) * j : ℕ) : ℤ) + ((j : ℤ) ^ 2 + 2 * i * j + C)) :=
        (exp_add _ _).symm
    _ ≤ exp (-(j : ℤ) ^ 2 - j + C) := by
        rw [exp_le_exp]; push_cast; nlinarith

lemma hasSum_NN {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth i g C) :
    HasSum (NNt i g) (NN i g) :=
  (LaurentSeries.summable_of_valuation_le C fun j ↦ (v_NNt hg j).trans
    (exp_le_exp.mpr (by nlinarith))).hasSum

lemma v_NN {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth i g C) :
    Valued.v (NN i g) ≤ exp C :=
  LaurentSeries.valuation_le_of_hasSum (hasSum_NN hg) C fun j ↦ (v_NNt hg j).trans
    (exp_le_exp.mpr (by nlinarith))

lemma Growth.mono {i i' : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth i g C) (h : i ≤ i') :
    Growth i' g C := fun j ↦ (hg j).trans (exp_le_exp.mpr (by
  have : (i : ℤ) ≤ i' := by exact_mod_cast h
  nlinarith))

lemma Growth.shift {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth i g C) :
    Growth (i + 2) (fun j ↦ g (j + 1)) (C + 2 * i + 1) := fun j ↦ (hg (j + 1)).trans
  (exp_le_exp.mpr (by push_cast; nlinarith))

lemma growth_one (i : ℕ) : Growth (K := K) i (fun _ ↦ 1) 0 := fun j ↦ by
  rw [map_one, ← exp_zero, exp_le_exp]; positivity

lemma growth_theta (i : ℕ) : Growth (K := K) i thetaJ 0 := fun j ↦ (v_thetaJ j).trans
  (exp_le_exp.mpr (by have : (0 : ℤ) ≤ 2 * i * j := by positivity
                      linarith))

lemma growth_psi (i k : ℕ) (hk : k ≤ i) :
    Growth (K := K) i (fun j ↦ psiS (j + k)) ((k : ℤ) ^ 2 - k) := fun j ↦ (v_psiS _).trans
  (exp_le_exp.mpr (by
    have : (k : ℤ) ≤ i := by exact_mod_cast hk
    push_cast; nlinarith))

lemma NN_sub {i : ℕ} {g h : ℕ → K⸨X⸩} {C D : ℤ} (hg : Growth i g C) (hh : Growth i h D) :
    NN i g - NN i h = NN i (fun j ↦ g j - h j) := by
  exact ((hasSum_NN hg).sub (hasSum_NN hh)).tsum_eq.symm.trans
    (tsum_congr fun j ↦ by simp only [NNt]; ring)

lemma one_sub_pp_ne_zero {e : ℕ} (he : e ≠ 0) : (1 : K⸨X⸩) - pp ^ e ≠ 0 := by
  intro h
  have := v_one_sub_lt (y := (pp : K⸨X⸩) ^ e) (by
    rw [v_pp_pow, ← exp_zero, exp_lt_exp]; omega)
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- `N_i[g_j] − N_{i+1}[g_j] = p^{2i+3} N_{i+2}[g_{j+1}]`. -/
lemma NN_sub_succ {i : ℕ} {g : ℕ → K⸨X⸩} {C : ℤ} (hg : Growth i g C) :
    NN i g - NN (i + 1) g = pp ^ (2 * i + 3) * NN (i + 2) (fun j ↦ g (j + 1)) := by
  have h1 := (hasSum_NN hg).sub (hasSum_NN (hg.mono (by omega : i ≤ i + 1)))
  have h2 := (hasSum_NN hg.shift).mul_left ((pp : K⸨X⸩) ^ (2 * i + 3))
  refine h1.unique ?_
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, NNt, mul_zero, add_zero, sub_self]
  simp only [sub_zero]
  convert h2 using 1
  funext j
  simp only [NNt]
  rw [qPochhammer_succ']
  have hx : (1 : K⸨X⸩) - pp ^ 2 * (pp ^ 2) ^ j ≠ 0 := by
    rw [← pow_mul, ← pow_add]; exact one_sub_pp_ne_zero (by omega)
  have := hQ0 (K := K) j
  field_simp
  ring

/-- **Lemma P15 (i)** (v61): `L(n)_i = 0`. -/
theorem lemmaP15_i (i : ℕ) :
    nI (K := K) i - nI (i + 1) - pp ^ (2 * i + 3) * nI (i + 2) = 0 := by
  rw [nI, nI, NN_sub_succ (growth_one i), nI, sub_self]

/-! ## Euler's identity in the base `Q = p²` -/

lemma two_mul_choose_two (j : ℕ) : 2 * j.choose 2 + j = j ^ 2 := by
  have h1 := choose_two_add_choose_two_succ j
  have h2 := choose_two_succ j
  linarith

/-- `(a;Q)∞ = Σ_j (−a)^j Q^{j(j−1)/2}/(Q;Q)_j`. -/
lemma euler_Q (a : K⸨X⸩) :
    HasSum (fun j : ℕ ↦ (-a) ^ j * ((pp : K⸨X⸩) ^ 2) ^ (j.choose 2) /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) ((a; (pp : K⸨X⸩) ^ 2)_∞) := by
  convert hasSum_qPochhammerInf a isTopNil_pp_sq using 1
  funext j
  rw [qPochhammerInfInner, bInv_eq_inv (hQ0 j)]
  ring

/-- `p^{N} · p^{−M} = p^{z} · (p^{a} · (p²)^{j(j−1)/2})` from an equality of exponents. -/
lemma pp_exp_eq {N M a j : ℕ} {z : ℤ}
    (h : (N : ℤ) - M = z + a + 2 * (j.choose 2 : ℕ)) :
    (pp : K⸨X⸩) ^ N * pp ^ (-(M : ℤ)) = pp ^ z * (pp ^ a * ((pp : K⸨X⸩) ^ 2) ^ (j.choose 2)) := by
  have hp0 := pp_ne_zero (K := K)
  rw [← pow_mul, ← pow_add, ← zpow_natCast, ← zpow_natCast _ (a + _), ← zpow_add₀ hp0,
    ← zpow_add₀ hp0]
  congr 1
  push_cast
  linarith

lemma NN_neg (i : ℕ) (g : ℕ → K⸨X⸩) : NN i (fun j ↦ -g j) = -NN i g := by
  rw [NN, NN, ← tsum_neg]
  exact tsum_congr fun j ↦ by simp only [NNt]; ring

/-- `d_n = ψ_n − ψ_{n−1} = (−1)ⁿ p^{−n(n+1)}`. -/
noncomputable def dS (n : ℕ) : K⸨X⸩ := (-1) ^ n * (pp : K⸨X⸩) ^ (-((n * (n + 1) : ℕ) : ℤ))

lemma psiS_succ (n : ℕ) : psiS (K := K) (n + 1) = psiS n + dS n := by
  simp only [psiS, dS, sum_range_succ]

lemma growth_dS (i : ℕ) : Growth (K := K) (i + 1) (fun j ↦ dS (j + i)) ((i : ℤ) ^ 2 + i) :=
  fun j ↦ by
    simp only [dS]
    rw [map_mul, v_sign_pow, one_mul, v_pp_zpow, neg_neg, exp_le_exp]
    push_cast; nlinarith

/-- `N_{i+1}[d_{j+i}] = (−1)^i p^{−i(i+1)} (p³;Q)∞`. -/
lemma NN_dS (i : ℕ) :
    NN (i + 1) (fun j ↦ dS (K := K) (j + i)) =
      (-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * ((pp : K⸨X⸩) ^ 3; pp ^ 2)_∞ := by
  refine (hasSum_NN (growth_dS i)).unique ?_
  convert (euler_Q ((pp : K⸨X⸩) ^ 3)).mul_left
    ((-1) ^ i * (pp : K⸨X⸩) ^ (-((i * (i + 1) : ℕ) : ℤ))) using 1
  funext j
  have e := pp_exp_eq (K := K) (N := 2 * j ^ 2 + (2 * (i + 1) + 1) * j)
    (M := (j + i) * (j + i + 1)) (a := 3 * j) (j := j) (z := -((i * (i + 1) : ℕ) : ℤ)) (by
      have := congrArg (Nat.cast : ℕ → ℤ) (two_mul_choose_two j)
      push_cast at this ⊢
      linarith)
  simp only [NNt, dS]
  rw [neg_pow, ← pow_mul, pow_add (-1 : K⸨X⸩) j i]
  linear_combination ((-1) ^ j * (-1) ^ i / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) * e

lemma qPochInf_pp : ((pp : K⸨X⸩); pp ^ 2)_∞ = (1 - pp) * ((pp : K⸨X⸩) ^ 3; pp ^ 2)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 isTopNil_pp_sq]
  simp [qPochhammer_succ', qPochhammer_zero, ← pow_succ']

/-- **Lemma P15 (iii)** (v61): `L(Ψ)_i = σ_i = −(−1)^i p^{−i(i+1)} Π`. -/
theorem lemmaP15_iii (i : ℕ) :
    PsiI (K := K) i - PsiI (i + 1) - pp ^ (2 * i + 3) * PsiI (i + 2) =
      -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP := by
  have hp0 := pp_ne_zero (K := K)
  have s1 := NN_sub_succ (growth_psi (K := K) i i le_rfl)
  have e1 : (fun j ↦ psiS (K := K) (j + 1 + i)) = fun j ↦ psiS (j + (i + 1)) := by
    funext j; congr 1; ring
  rw [e1] at s1
  have s2 := NN_sub (growth_psi (K := K) (i + 1) i (by omega))
    (growth_psi (K := K) (i + 1) (i + 1) le_rfl)
  have s3 := NN_sub (growth_psi (K := K) (i + 2) (i + 1) (by omega))
    (growth_psi (K := K) (i + 2) (i + 2) le_rfl)
  have e2 : ∀ k, (fun j ↦ psiS (K := K) (j + k) - psiS (j + (k + 1))) = fun j ↦ -dS (j + k) := by
    intro k; funext j; rw [← add_assoc, psiS_succ]; ring
  rw [e2, NN_neg] at s2 s3
  have d1 := NN_dS (K := K) i
  have d2 := NN_dS (K := K) (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at d2
  have ePi := qPochInf_pp (K := K)
  have ez : (pp : K⸨X⸩) ^ (2 * i + 3) * pp ^ (-(((i + 1) * (i + 2) : ℕ) : ℤ)) =
      pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * pp := by
    rw [← zpow_natCast, ← zpow_add₀ hp0, ← zpow_add_one₀ hp0]
    congr 1; push_cast; ring
  simp only [PsiI, PiP]
  rw [ePi]
  linear_combination s1 + s2 + pp ^ (2 * i + 3) * s3 - d1 - pp ^ (2 * i + 3) * d2 +
    (-1) ^ i * ((pp : K⸨X⸩) ^ 3; pp ^ 2)_∞ * ez

/-- `θ_{j+1} − θ_j = 2(−1)^{j+1} p^{−(j+1)²}`. -/
lemma thetaJ_succ (j : ℕ) : thetaJ (K := K) (j + 1) - thetaJ j =
    2 * ((-1) ^ (j + 1) * (pp : K⸨X⸩) ^ (-(((j + 1) ^ 2 : ℕ) : ℤ))) := by
  rw [thetaJ, thetaJ, sum_range_succ]; ring

/-- `N_{i+1}[θ_{j+1} − θ_j] = −2p^{−1}(p^{2i+2};Q)∞`. -/
lemma NN_theta_diff (i : ℕ) :
    NN (i + 1) (fun j ↦ thetaJ (K := K) (j + 1) - thetaJ j) =
      -2 * pp ^ (-1 : ℤ) * ((pp : K⸨X⸩) ^ (2 * i + 2); pp ^ 2)_∞ := by
  have hg : Growth (K := K) (i + 1) (fun j ↦ thetaJ (j + 1) - thetaJ j) 1 := fun j ↦ by
    dsimp only
    rw [thetaJ_succ, map_mul]
    refine (mul_le_of_le_one_left' v_two_le).trans ?_
    rw [map_mul, v_sign_pow, one_mul, v_pp_zpow, neg_neg, exp_le_exp]
    push_cast; nlinarith
  refine (hasSum_NN hg).unique ?_
  convert (euler_Q ((pp : K⸨X⸩) ^ (2 * i + 2))).mul_left (-2 * (pp : K⸨X⸩) ^ (-1 : ℤ)) using 1
  funext j
  have e := pp_exp_eq (K := K) (N := 2 * j ^ 2 + (2 * (i + 1) + 1) * j)
    (M := (j + 1) ^ 2) (a := (2 * i + 2) * j) (j := j) (z := -1) (by
      have := congrArg (Nat.cast : ℕ → ℤ) (two_mul_choose_two j)
      push_cast at this ⊢
      linarith)
  simp only [NNt]
  rw [thetaJ_succ, neg_pow, ← pow_mul, pow_succ (-1 : K⸨X⸩) j]
  linear_combination (-2 * (-1) ^ j / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) * e

/-- **Lemma P15 (ii)** (v61): `L(Υ)_i = τ̂_i = −2 p^{2i+2} (Q;Q)∞/(Q;Q)_{i+1}`. -/
theorem lemmaP15_ii (i : ℕ) :
    Ups (K := K) i - Ups (i + 1) - pp ^ (2 * i + 3) * Ups (i + 2) =
      -2 * pp ^ (2 * i + 2) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(i + 1) := by
  have hp0 := pp_ne_zero (K := K)
  have s1 := NN_sub_succ (growth_theta (K := K) i)
  have s2 := NN_sub ((growth_theta (K := K) i).shift) (growth_theta (K := K) (i + 2))
  have d := NN_theta_diff (K := K) (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring, show 2 * (i + 1) + 2 = 2 * i + 4 by ring] at d
  have hQi : ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ = ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(i + 1) *
      ((pp : K⸨X⸩) ^ (2 * i + 4); pp ^ 2)_∞ := by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (i + 1) isTopNil_pp_sq]
    congr 2; ring
  have ez : (pp : K⸨X⸩) ^ (2 * i + 3) * pp ^ (-1 : ℤ) = pp ^ (2 * i + 2) := by
    rw [← zpow_natCast, ← zpow_add₀ hp0, ← zpow_natCast]; congr 1; push_cast; ring
  rw [hQi, mul_div_assoc, mul_div_cancel_left₀ _ (hQ0 (i + 1))]
  simp only [Ups]
  linear_combination s1 + pp ^ (2 * i + 3) * s2 + pp ^ (2 * i + 3) * d -
    2 * ((pp : K⸨X⸩) ^ (2 * i + 4); pp ^ 2)_∞ * ez

/-! ## Lemma P16, the limit -/

/-- **Lemma P16** (v61), the limit `I → ∞`: if `Y` is bounded (`v(Y_i) ≤ 1`) and
`v(Ψ_i) ≤ exp(i² − i)` (the formal counterparts of v61's bounds), then
`W₀ = Σ_{i≥0} (−1)ⁱ p^{i²+2i} [r_iΨ_{i+1} − σ_iY_{i+1}]`.

Scope: Laurent series in `p` over a field `K` (`X`-adic topology); "Y bounded" and the bound on
`Ψ` are replaced by `v(Y_i) ≤ 1` and `v(Ψ_i) ≤ exp(i² − i)`; the analytic statement for complex
`|p| < 1` follows by absolute convergence; over `ℂ` in `N20I2*.lean`.

[formalises: v61 Lemma P16 (limit, formal bounds)] -/
theorem lemmaP16_limit (Y Ψ r σ : ℕ → K⸨X⸩)
    (hY : ∀ i, Y i = Y (i + 1) + pp ^ (2 * i + 3) * Y (i + 2) + r i)
    (hΨ : ∀ i, Ψ i = Ψ (i + 1) + pp ^ (2 * i + 3) * Ψ (i + 2) + σ i)
    (hYv : ∀ i, Valued.v (Y i) ≤ 1) (hΨv : ∀ i, Valued.v (Ψ i) ≤ exp ((i : ℤ) ^ 2 - i)) :
    HasSum (fun i ↦ (-1) ^ i * pp ^ (i ^ 2 + 2 * i) * (r i * Ψ (i + 1) - σ i * Y (i + 1)))
      (Y 0 * Ψ 1 - Y 1 * Ψ 0) := by
  set f := fun i ↦ (-1) ^ i * (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * (r i * Ψ (i + 1) - σ i * Y (i + 1))
  set T := fun I : ℕ ↦ (-1) ^ I * (pp : K⸨X⸩) ^ (I ^ 2 + 2 * I) *
    (Y I * Ψ (I + 1) - Y (I + 1) * Ψ I)
  have hfin : ∀ I, Y 0 * Ψ 1 - Y 1 * Ψ 0 = ∑ i ∈ range I, f i + T I :=
    lemmaP16_finite pp Y Ψ r σ hY hΨ
  have hT : Tendsto T atTop (nhds 0) := by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop D.toNat] with I hI
    have hW : Valued.v (Y I * Ψ (I + 1) - Y (I + 1) * Ψ I) ≤ exp (((I : ℤ) + 1) ^ 2 - (I + 1)) := by
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        refine (mul_le_of_le_one_left' (hYv I)).trans ((hΨv (I + 1)).trans ?_)
        push_cast; exact le_rfl
      · rw [map_mul]
        refine (mul_le_of_le_one_left' (hYv (I + 1))).trans ((hΨv I).trans ?_)
        rw [exp_le_exp]; nlinarith
    simp only [T]
    rw [map_mul, map_mul, v_sign_pow, one_mul, v_pp_pow]
    calc exp (-((I ^ 2 + 2 * I : ℕ) : ℤ)) * Valued.v (Y I * Ψ (I + 1) - Y (I + 1) * Ψ I)
        ≤ exp (-((I ^ 2 + 2 * I : ℕ) : ℤ)) * exp (((I : ℤ) + 1) ^ 2 - (I + 1)) :=
          mul_le_mul_right hW _
      _ = exp (-((I ^ 2 + 2 * I : ℕ) : ℤ) + (((I : ℤ) + 1) ^ 2 - (I + 1))) := (exp_add _ _).symm
      _ ≤ exp (-D) := by
          rw [exp_le_exp]
          have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
          have h4 : ((D.toNat : ℕ) : ℤ) ≤ I := by exact_mod_cast hI
          push_cast; nlinarith
  have hf : ∀ I, f I = T I - T (I + 1) := fun I ↦ by
    have h1 := hfin I
    have h2 := hfin (I + 1)
    rw [sum_range_succ] at h2
    linear_combination h1 - h2
  have hs : Summable f := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    have := hT.sub (hT.comp (tendsto_add_atTop_nat 1))
    simp only [sub_zero] at this
    exact this.congr fun I ↦ (hf I).symm
  have hlim : Tendsto (fun I ↦ ∑ i ∈ range I, f i) atTop (nhds (Y 0 * Ψ 1 - Y 1 * Ψ 0)) := by
    have := (tendsto_const_nhds (x := Y 0 * Ψ 1 - Y 1 * Ψ 0)).sub hT
    simp only [sub_zero] at this
    exact this.congr fun I ↦ by rw [hfin I]; ring
  rw [← tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim]
  exact hs.hasSum

/-! ## Geometric double sums -/

lemma hasSum_geom_pp {e : ℕ} (he : e ≠ 0) :
    HasSum (fun i : ℕ ↦ ((pp : K⸨X⸩) ^ e) ^ i) (1 - pp ^ e)⁻¹ := by
  have hs : Summable fun i : ℕ ↦ ((pp : K⸨X⸩) ^ e) ^ i :=
    LaurentSeries.summable_of_valuation_le 0 fun i ↦ by
      rw [← pow_mul, v_pp_pow, exp_le_exp]
      have : (i : ℤ) ≤ (e * i : ℕ) := by
        push_cast; nlinarith [show (1 : ℤ) ≤ e by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he]
      linarith
  have h0 : Tendsto (fun n : ℕ ↦ ((pp : K⸨X⸩) ^ e) ^ n) atTop (nhds 0) := by
    simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero
  have h1 := hs.hasSum.tendsto_sum_nat.const_mul (1 - (pp : K⸨X⸩) ^ e)
  simp only [mul_neg_geom_sum] at h1
  have h2 := (tendsto_const_nhds (x := (1 : K⸨X⸩))).sub h0
  rw [sub_zero] at h2
  have h3 := tendsto_nhds_unique h1 h2
  rw [← eq_inv_of_mul_eq_one_right h3]
  exact hs.hasSum

/-- `Σ_i p^i N_{i+1}[g] = Σ_k p^{2k²+3k} g_k/((Q;Q)_k(1 − p^{2k+1}))`. -/
lemma hasSum_pow_NN {g : ℕ → K⸨X⸩} (hg : ∀ k, Valued.v (g k) ≤ exp ((k : ℤ) ^ 2)) :
    HasSum (fun i ↦ (pp : K⸨X⸩) ^ i * NN (i + 1) g)
      (∑' k, pp ^ (2 * k ^ 2 + 3 * k) * g k /
        (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1)))) := by
  have hG : ∀ i, Growth (i + 1) g 0 := fun i k ↦ (hg k).trans (exp_le_exp.mpr (by
    have : (0 : ℤ) ≤ 2 * ((i + 1 : ℕ) : ℤ) * k := by positivity
    linarith))
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ pp ^ x.1 * NNt (x.1 + 1) g x.2 with hF
  have hvF : ∀ x : ℕ × ℕ, Valued.v (F x) ≤ exp (-(x.1 : ℤ) - x.2) := fun x ↦ by
    rw [hF, map_mul, v_pp_pow]
    calc exp (-(x.1 : ℤ)) * Valued.v (NNt (x.1 + 1) g x.2)
        ≤ exp (-(x.1 : ℤ)) * exp (-(x.2 : ℤ) ^ 2 - x.2 + 0) := mul_le_mul_right (v_NNt (hG _) _) _
      _ ≤ exp (-(x.1 : ℤ) - x.2) := by
          rw [← exp_add, exp_le_exp]; nlinarith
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
    linarith
  have hrow : ∀ i : ℕ, HasSum (fun k ↦ F (i, k)) ((pp : K⸨X⸩) ^ i * NN (i + 1) g) := fun i ↦ by
    have := (hasSum_NN (hG i)).mul_left ((pp : K⸨X⸩) ^ i)
    convert this using 1
  have hcol : ∀ k : ℕ, HasSum (fun i ↦ F (i, k)) (pp ^ (2 * k ^ 2 + 3 * k) * g k /
      (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1)))) := fun k ↦ by
    have := (hasSum_geom_pp (K := K) (e := 2 * k + 1) (by omega)).mul_left
      ((pp : K⸨X⸩) ^ (2 * k ^ 2 + 3 * k) * g k / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_k)
    convert this using 1
    · funext i
      simp only [hF, NNt]
      ring
    · rw [← div_eq_mul_inv, div_div]
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hD.hasSum).prod_fiberwise fun k ↦ hcol k
  rw [h2.tsum_eq]
  exact h1

/-! ## `Z = 0` -/

/-- `Z = Σ_k (−1)^k p^{k²+2k} Ψ_k/(Q;Q)_k = 0`: the regrouping by `s = j + k` and the
`q`-binomial theorem `Σ_j [s; j](−1)^j Q^{j(j−1)/2} = (1;Q)_s = 0` (`s ≥ 1`), `ψ₋₁ = 0`. -/
theorem hasSum_Z :
    HasSum (fun k ↦ (-1) ^ k * (pp : K⸨X⸩) ^ (k ^ 2 + 2 * k) * PsiI k /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_k) 0 := by
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-1) ^ x.1 * pp ^ (x.1 ^ 2 + 2 * x.1) /
    ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.1 * NNt x.1 (fun j ↦ psiS (j + x.1)) x.2 with hF
  have hvF : ∀ x : ℕ × ℕ, Valued.v (F x) ≤ exp (-(x.1 : ℤ) - x.2) := fun x ↦ by
    rw [hF]
    dsimp only
    rw [map_mul, map_div₀, map_mul, v_sign_pow, one_mul, hQv, div_one, v_pp_pow]
    calc exp (-((x.1 ^ 2 + 2 * x.1 : ℕ) : ℤ)) * Valued.v (NNt x.1 (fun j ↦ psiS (j + x.1)) x.2)
        ≤ exp (-((x.1 ^ 2 + 2 * x.1 : ℕ) : ℤ))
          * exp (-(x.2 : ℤ) ^ 2 - x.2 + ((x.1 : ℤ) ^ 2 - x.1)) :=
          mul_le_mul_right (v_NNt (growth_psi x.1 x.1 le_rfl) _) _
      _ ≤ exp (-(x.1 : ℤ) - x.2) := by
          rw [← exp_add, exp_le_exp]; push_cast; nlinarith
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
    linarith
  have hrow : ∀ k : ℕ, HasSum (fun j ↦ F (k, j)) ((-1) ^ k * (pp : K⸨X⸩) ^ (k ^ 2 + 2 * k) *
      PsiI k / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_k) := fun k ↦ by
    have := (hasSum_NN (growth_psi (K := K) k k le_rfl)).mul_left
      ((-1) ^ k * (pp : K⸨X⸩) ^ (k ^ 2 + 2 * k) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_k)
    convert this using 1
    rw [PsiI]; ring
  have h1 := hD.hasSum.prod_fiberwise hrow
  -- the antidiagonal sums vanish
  have hanti : ∀ s : ℕ, ∑ x ∈ antidiagonal s, F x = 0 := by
    intro s
    have hc : ∀ j ∈ range (s + 1), F (s - j, j) = (-1) ^ s * pp ^ (s ^ 2 + 2 * s) * psiS s /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_s *
        (qChoose ((pp : K⸨X⸩) ^ 2) s j * (-1) ^ j * ((pp : K⸨X⸩) ^ 2) ^ j.choose 2) := by
      intro j hj
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
      obtain ⟨k, rfl⟩ : ∃ k, s = k + j := ⟨s - j, by omega⟩
      rw [show k + j - j = k by omega, qChoose_eq_div (fun m ↦ hQ0 m) hjs,
        show k + j - j = k by omega]
      have he : (pp : K⸨X⸩) ^ (k ^ 2 + 2 * k) * pp ^ (2 * j ^ 2 + (2 * k + 1) * j) =
          pp ^ ((k + j) ^ 2 + 2 * (k + j)) * ((pp : K⸨X⸩) ^ 2) ^ j.choose 2 := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        have := two_mul_choose_two j
        nlinarith
      have hsq : ((-1 : K⸨X⸩) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      have := hQ0 (K := K) k
      have := hQ0 (K := K) j
      have := hQ0 (K := K) (k + j)
      have hsign : (-1 : K⸨X⸩) ^ k = (-1) ^ (k + j) * (-1) ^ j := by
        rw [pow_add, mul_assoc, ← pow_two, hsq, mul_one]
      simp only [hF, NNt]
      rw [show j + k = k + j by ring]
      calc _ = (-1 : K⸨X⸩) ^ k * ((pp : K⸨X⸩) ^ (k ^ 2 + 2 * k) *
              pp ^ (2 * j ^ 2 + (2 * k + 1) * j)) * psiS (k + j) /
            (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_j) := by ring
        _ = _ := by
          rw [he, hsign]
          field_simp
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Prod.swap_prod_mk]
    rw [sum_congr rfl hc, ← mul_sum]
    have hq := qPochhammer_eq_sum_qChoose (a := (1 : K⸨X⸩)) (q := (pp : K⸨X⸩) ^ 2) (n := s)
    simp only [mul_assoc] at hq ⊢
    rcases s with _ | s
    · simp [psiS]
    · rw [← hq]
      simp [qPochhammer_succ]
  have h2 := HasSum.sigma
    (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun s ↦ Finset.hasSum (antidiagonal s) fun x ↦ F x
  simp only [hanti] at h2
  rw [← (hasSum_zero.unique h2)] at h1
  exact h1

/-! ## Lemma P15 and Theorem 44 -/

/-- **Lemma P15** (v61): `L(n) = 0`, `L(Υ)_i = −2p^{2i+2}(Q;Q)∞/(Q;Q)_{i+1}`,
`L(Ψ)_i = −(−1)^i p^{−i(i+1)} Π`.

Scope: Laurent series in `p` over a field `K` (`X`-adic topology), `Q = p²`, with `θ_j = 1 +
2Σ_{n=1}^{j}(−1)ⁿp^{−n²}` and `psiS n = ψ_{n−1}`; no hypotheses beyond the addendum's; the
analytic statement for complex `|p| < 1` follows by absolute convergence; over `ℂ` in `N20I2*.lean`.

[formalises: v61 Lemma P15] -/
theorem lemmaP15 (i : ℕ) :
    nI (K := K) i - nI (i + 1) - pp ^ (2 * i + 3) * nI (i + 2) = 0 ∧
    Ups (K := K) i - Ups (i + 1) - pp ^ (2 * i + 3) * Ups (i + 2) =
      -2 * pp ^ (2 * i + 2) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(i + 1) ∧
    PsiI (K := K) i - PsiI (i + 1) - pp ^ (2 * i + 3) * PsiI (i + 2) =
      -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP :=
  ⟨lemmaP15_i i, lemmaP15_ii i, lemmaP15_iii i⟩

lemma sign_sq (i : ℕ) : ((-1 : K⸨X⸩) ^ i) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

lemma ez_sigma (i : ℕ) :
    (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) = pp ^ i := by
  rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero, ← zpow_natCast]
  congr 1; push_cast; ring

lemma v_Ups_le (i : ℕ) : Valued.v (Ups (K := K) i) ≤ 1 :=
  (v_NN (growth_theta i)).trans_eq exp_zero

lemma v_nI_le (i : ℕ) : Valued.v (nI (K := K) i) ≤ 1 :=
  (v_NN (growth_one i)).trans_eq exp_zero

lemma v_PsiI_le (i : ℕ) : Valued.v (PsiI (K := K) i) ≤ exp ((i : ℤ) ^ 2 - i) :=
  v_NN (growth_psi i i le_rfl)

/-- **Theorem 44 (I2−)** (v61): `n₀Ψ₁ − n₁Ψ₀ = Π·Σ_k p^{2k²+3k}/((Q;Q)_k(1 − p^{2k+1}))`.

Scope: Laurent series in `p` over a field `K` (`X`-adic topology), `Q = p²`, `Π = (p;p²)∞`; no
hypotheses beyond the addendum's; the analytic statement for complex `|p| < 1` follows by
absolute convergence; over `ℂ` in `N20I2*.lean`.

[formalises: v61 Theorem 44 (I2−)] -/
theorem theorem44_minus :
    nI (K := K) 0 * PsiI 1 - nI 1 * PsiI 0 =
      PiP * ∑' k : ℕ, (pp : K⸨X⸩) ^ (2 * k ^ 2 + 3 * k) /
        (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1))) := by
  have hP := lemmaP16_limit nI PsiI (fun _ ↦ 0)
    (fun i ↦ -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP)
    (fun i ↦ by linear_combination lemmaP15_i (K := K) i)
    (fun i ↦ by linear_combination lemmaP15_iii (K := K) i) v_nI_le v_PsiI_le
  have hS := (hasSum_pow_NN (K := K) (g := fun _ ↦ 1) fun k ↦ by
    rw [map_one, ← exp_zero, exp_le_exp]; positivity).mul_left PiP
  simp only [mul_one] at hS
  refine hP.unique ?_
  convert hS using 1
  funext i
  simp only [nI]
  linear_combination (PiP * NN (i + 1) (fun _ ↦ (1 : K⸨X⸩)) * pp ^ (i ^ 2 + 2 * i) *
    pp ^ (-((i * (i + 1) : ℕ) : ℤ))) * sign_sq (K := K) i +
    PiP * NN (i + 1) (fun _ ↦ (1 : K⸨X⸩)) * ez_sigma (K := K) i

/-- `N₁[θ_{j+1}] = Υ₁ − 2p^{−1}(Q;Q)∞`. -/
lemma NN_one_theta_succ :
    NN 1 (fun j ↦ thetaJ (K := K) (j + 1)) =
      Ups 1 - 2 * pp ^ (-1 : ℤ) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ := by
  have hg : Growth (K := K) 1 (fun j ↦ thetaJ (j + 1)) 1 := fun j ↦ (v_thetaJ (j + 1)).trans
    (exp_le_exp.mpr (by push_cast; nlinarith))
  have h := NN_sub hg (growth_theta (K := K) 1)
  have d := NN_theta_diff (K := K) 0
  simp only [mul_zero, zero_add] at d
  rw [Ups]
  linear_combination h + d

/-- **Theorem 44 (I2+)** (v61):
`N₀[θ_j]Ψ₁ − N₁[θ_{j+1}]Ψ₀ = Π·Σ_k p^{2k²+3k} θ_k/((Q;Q)_k(1 − p^{2k+1}))`.

Scope: Laurent series in `p` over a field `K` (`X`-adic topology), `Q = p²`, `Π = (p;p²)∞`, `θ_j
= 1 + 2Σ_{n=1}^{j}(−1)ⁿp^{−n²}`; no hypotheses beyond the addendum's; the analytic statement for
complex `|p| < 1` follows by absolute convergence; over `ℂ` in `N20I2*.lean`.

[formalises: v61 Theorem 44 (I2+)] -/
theorem theorem44_plus :
    NN 0 (thetaJ (K := K)) * PsiI 1 - NN 1 (fun j ↦ thetaJ (K := K) (j + 1)) * PsiI 0 =
      PiP * ∑' k : ℕ, (pp : K⸨X⸩) ^ (2 * k ^ 2 + 3 * k) * thetaJ k /
        (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1))) := by
  have hP := lemmaP16_limit Ups PsiI
    (fun i ↦ -2 * pp ^ (2 * i + 2) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞
      / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(i + 1))
    (fun i ↦ -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP)
    (fun i ↦ by linear_combination lemmaP15_ii (K := K) i)
    (fun i ↦ by linear_combination lemmaP15_iii (K := K) i) v_Ups_le v_PsiI_le
  have hZ1 : HasSum (fun i : ℕ ↦ (-1) ^ (i + 1) * (pp : K⸨X⸩) ^ ((i + 1) ^ 2 + 2 * (i + 1)) *
      PsiI (i + 1) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(i + 1)) (-PsiI 0) := by
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_Z (K := K))
    rw [range_one, sum_singleton] at this
    convert this using 1
    simp [qPochhammer_zero]
  have hB := (hasSum_pow_NN (K := K) (g := thetaJ) v_thetaJ).mul_left PiP
  have hsum := (hZ1.mul_left (2 * (pp : K⸨X⸩) ^ (-1 : ℤ) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞)).add hB
  have hW : Ups (K := K) 0 * PsiI 1 - Ups 1 * PsiI 0 =
      2 * (pp : K⸨X⸩) ^ (-1 : ℤ) * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ * -PsiI 0 +
      PiP * ∑' k : ℕ, (pp : K⸨X⸩) ^ (2 * k ^ 2 + 3 * k) * thetaJ k /
        (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1))) := by
    refine hP.unique ?_
    convert hsum using 1
    funext i
    have ez2 : (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * pp ^ (2 * i + 2) =
        pp ^ (-1 : ℤ) * pp ^ ((i + 1) ^ 2 + 2 * (i + 1)) := by
      rw [← pow_add, ← zpow_natCast, ← zpow_natCast _ ((i + 1) ^ 2 + 2 * (i + 1)),
        ← zpow_add₀ pp_ne_zero]
      congr 1; push_cast; ring
    simp only [Ups]
    rw [pow_succ (-1 : K⸨X⸩) i]
    linear_combination (-2 * (-1) ^ i * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ * PsiI (K := K) (i + 1) /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(i + 1)) * ez2 +
      (PiP * NN (i + 1) (thetaJ (K := K)) * pp ^ (i ^ 2 + 2 * i) *
        pp ^ (-((i * (i + 1) : ℕ) : ℤ))) * sign_sq (K := K) i +
      PiP * NN (i + 1) (thetaJ (K := K)) * ez_sigma (K := K) i
  rw [NN_one_theta_succ, show NN 0 (thetaJ (K := K)) = Ups 0 from rfl]
  linear_combination hW

/-- **Lemma P16** (v61), the last display: with `σ_i = −(−1)ⁱp^{−i(i+1)}Π` as in Lemma P15 (iii),
`W₀ = Π·Σ_{i≥0} pⁱ·Y_{i+1} + Σ_{i≥0} (−1)ⁱp^{i²+2i}·r_i·Ψ_{i+1}`.

Scope: Laurent series in `p` over a field `K` (`X`-adic topology); "Y bounded" and the bound
on `Ψ` are replaced by `v(Y_i) ≤ 1` and `v(Ψ_i) ≤ exp(i² − i)`; the analytic statement for
complex `|p| < 1` is in `N20I2*.lean`. -/
theorem lemmaP16_display (Y Ψ r : ℕ → K⸨X⸩)
    (hY : ∀ i, Y i = Y (i + 1) + pp ^ (2 * i + 3) * Y (i + 2) + r i)
    (hΨ : ∀ i, Ψ i = Ψ (i + 1) + pp ^ (2 * i + 3) * Ψ (i + 2) +
      -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP)
    (hYv : ∀ i, Valued.v (Y i) ≤ 1) (hΨv : ∀ i, Valued.v (Ψ i) ≤ exp ((i : ℤ) ^ 2 - i)) :
    Y 0 * Ψ 1 - Y 1 * Ψ 0 = PiP * ∑' i : ℕ, (pp : K⸨X⸩) ^ i * Y (i + 1) +
      ∑' i : ℕ, (-1) ^ i * (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * r i * Ψ (i + 1) := by
  have hP := lemmaP16_limit Y Ψ r (fun i ↦ -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP)
    hY hΨ hYv hΨv
  have hs : Summable fun i : ℕ ↦ (pp : K⸨X⸩) ^ i * Y (i + 1) :=
    LaurentSeries.summable_of_valuation_le 0 fun i ↦ by
      rw [map_mul, v_pp_pow, add_zero]
      exact mul_le_of_le_one_right' (hYv _)
  have hB := hs.hasSum.mul_left PiP
  have hA := hP.sub hB
  have e : (fun i ↦ (-1) ^ i * (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * (r i * Ψ (i + 1) -
      (-(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP) * Y (i + 1)) -
      PiP * (pp ^ i * Y (i + 1))) =
      fun i ↦ (-1) ^ i * (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * r i * Ψ (i + 1) := by
    funext i
    linear_combination (PiP * Y (i + 1) * pp ^ (i ^ 2 + 2 * i) *
      pp ^ (-((i * (i + 1) : ℕ) : ℤ))) * sign_sq (K := K) i +
      PiP * Y (i + 1) * ez_sigma (K := K) i
  rw [e] at hA
  rw [hA.tsum_eq]
  ring

/-- **Lemma P16** (v61), as a whole: (a) the step
`W_i = −p^{2i+3}W_{i+1} + r_iΨ_{i+1} − σ_iY_{i+1}`; (b) the finite identity for every `I`;
(c) the limit `W₀ = Σ_i (−1)ⁱp^{i²+2i}[r_iΨ_{i+1} − σ_iY_{i+1}]`;
(d) for `σ_i = −(−1)ⁱp^{−i(i+1)}Π` (Lemma P15 (iii)),
`W₀ = Π·Σ_i pⁱY_{i+1} + Σ_i (−1)ⁱp^{i²+2i}r_iΨ_{i+1}`.

Scope: (a), (b) in any commutative ring, here stated in Laurent series in `p` over a field `K`
(`X`-adic topology); (c), (d) with "Y bounded" and the bound on `Ψ` replaced by
`v(Y_i) ≤ 1` and `v(Ψ_i) ≤ exp(i² − i)`; the analytic identities for complex `|p| < 1` are in
`N20I2*.lean` (the bound `|ψ_m| ≤ (m+1)|p|^{−m(m+1)}` is not stated there).

[formalises: v61 Lemma P16] -/
theorem lemmaP16 (Y Ψ r σ : ℕ → K⸨X⸩)
    (hY : ∀ i, Y i = Y (i + 1) + pp ^ (2 * i + 3) * Y (i + 2) + r i)
    (hΨ : ∀ i, Ψ i = Ψ (i + 1) + pp ^ (2 * i + 3) * Ψ (i + 2) + σ i)
    (hYv : ∀ i, Valued.v (Y i) ≤ 1) (hΨv : ∀ i, Valued.v (Ψ i) ≤ exp ((i : ℤ) ^ 2 - i)) :
    (∀ i, Y i * Ψ (i + 1) - Y (i + 1) * Ψ i =
      -pp ^ (2 * i + 3) * (Y (i + 1) * Ψ (i + 2) - Y (i + 2) * Ψ (i + 1)) +
        r i * Ψ (i + 1) - σ i * Y (i + 1)) ∧
    (∀ I, Y 0 * Ψ 1 - Y 1 * Ψ 0 =
      ∑ i ∈ range I, (-1) ^ i * pp ^ (i ^ 2 + 2 * i) * (r i * Ψ (i + 1) - σ i * Y (i + 1)) +
        (-1) ^ I * pp ^ (I ^ 2 + 2 * I) * (Y I * Ψ (I + 1) - Y (I + 1) * Ψ I)) ∧
    HasSum (fun i ↦ (-1) ^ i * pp ^ (i ^ 2 + 2 * i) * (r i * Ψ (i + 1) - σ i * Y (i + 1)))
      (Y 0 * Ψ 1 - Y 1 * Ψ 0) ∧
    ((∀ i, σ i = -(-1) ^ i * pp ^ (-((i * (i + 1) : ℕ) : ℤ)) * PiP) →
      Y 0 * Ψ 1 - Y 1 * Ψ 0 = PiP * ∑' i : ℕ, (pp : K⸨X⸩) ^ i * Y (i + 1) +
        ∑' i : ℕ, (-1) ^ i * (pp : K⸨X⸩) ^ (i ^ 2 + 2 * i) * r i * Ψ (i + 1)) :=
  ⟨lemmaP16_step pp Y Ψ r σ hY hΨ, lemmaP16_finite pp Y Ψ r σ hY hΨ,
    lemmaP16_limit Y Ψ r σ hY hΨ hYv hΨv,
    fun hσ ↦ lemmaP16_display Y Ψ r hY (fun i ↦ (hΨ i).trans (by rw [hσ i])) hYv hΨv⟩

/-- **Theorem 44** (v61), the identity (I2): both parts.

Scope: Laurent series in `p` over a field `K` (`X`-adic topology); the two parts (I2−) and
(I2+); the analytic statement for complex `|p| < 1` follows by absolute convergence; not
formalised.

[formalises: v61 Theorem 44] -/
theorem theorem44 :
    type_of% (theorem44_minus (K := K)) ∧ type_of% (theorem44_plus (K := K)) :=
  ⟨theorem44_minus, theorem44_plus⟩

end MockTheta.V61
