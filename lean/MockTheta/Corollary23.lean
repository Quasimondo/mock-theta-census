module

public import MockTheta.LemmaP118
public import MockTheta.Corollary28
import Mathlib.Tactic

/-!
# Corollary 23 (a) of v146: `R^{(3)}_{k,ℓ}` and the rows `B_{2k+1}`, `A₃`, `A₁`

The row sums `𝔑_{k+1,ρ}` and `𝔑_{k,ρ}` of v144 are `𝔐³_ρ` up to a power of `Q` (Lemma P118 of
v144: `frakN_top`, `frakN_k`), which gives the three rows of Corollary 23 (a) from Corollary 21 (a).
`R^{(3)}_{k,ℓ}` is the rule of `F₃(k, ℓ)` = `A₁(k, ℓ)` (v105), the rule of `A_α` with weight
`φ₁ = x`; `T³_ℓ[s, κ]` is its coefficient of `u_{−κ}` from the terms with `j = s` (`T3`,
`R3_hasSum`), and Observation M29 (b) holds in the text's form (`m29b_T3`).
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.Paths

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

lemma phiV_zero (q : K⸨X⸩) : phiV q 0 = LaurentPolynomial.T 1 := by simp [phiV]

lemma phiV_one (q : K⸨X⸩) : phiV q 1 = 1 := by
  simp [phiV, V128.Aφ_one_zero]

/-- `(1 − Q^{n+1})/(Q)_{n+1} = 1/(Q)_n`. -/
lemma Pinv_succ (n : ℕ) :
    𝓛 (Pinv (n + 1)) * (1 - (sL : K⸨X⸩) ^ (2 * (n + 1))) = 𝓛 (Pinv n) := by
  have h1 := poch_mul_Pinv (K := K) (n + 1)
  have h2 := poch_mul_Pinv (K := K) n
  rw [qPochhammer_succ'] at h1
  have e : (sL : K⸨X⸩) ^ (2 * (n + 1)) = 𝓛 ((X : K⟦X⟧) ^ 2 * (X ^ 2) ^ n) := by
    rw [pow_mul, sq_sL, ← map_pow, ← pow_succ']
  rw [e, ← map_one 𝓛, ← map_sub, ← map_mul]
  congr 1
  linear_combination Pinv n * h1 - (Pinv (n + 1) * (1 - X ^ 2 * (X ^ 2) ^ n)) * h2

/-- `Λ[Q·x^M·φ̃₁(x/Q)] = u_{−(M+1)}`: the weight of `𝔐³_ρ = 𝔐³_ρ[φ₁]`. -/
lemma Lam_phiV_zero (M : ℕ) :
    Lam uZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (M : ℤ) *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0)) =
      𝓛 (uK (M + 1)) := by
  rw [phiV_zero, sb_T, Units.val_zpow_eq_zpow_val, qv_eq, zpow_one,
    show LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (M : ℤ) *
      (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2)⁻¹ * LaurentPolynomial.T 1) =
      LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2 * (sL ^ 2)⁻¹) * LaurentPolynomial.T ((M + 1 : ℕ) : ℤ) by
        rw [map_mul, Nat.cast_succ, LaurentPolynomial.T_add]; ring,
    Lam_CT, uZ_neg, mul_inv_cancel₀ (pow_ne_zero 2 sL_ne_zero), one_mul]

/-- `Λ[Q·x^M·φ̃₃(x/Q)] = Q·u_{−M}`: the weight of `𝔐³_ρ[φ₃]`. -/
lemma Lam_phiV_one (M : ℕ) :
    Lam uZ (LaurentPolynomial.C ((sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (M : ℤ) *
      sb ((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1)) =
      (sL : K⸨X⸩) ^ 2 * 𝓛 (uK M) := by
  rw [phiV_one, map_one, mul_one, Lam_CT, uZ_neg]

/-- The terms of `𝔑_{k+1,ρ}` and `Q^{(k+1)/2}·𝔐³_ρ` (Lemma P118 of v144): the term `κ = M + 1` of
`𝔑_{k+1,ρ}` is `Q^{(k+1)/2}` times the term `λ = M` of `𝔐³_ρ`. -/
lemma frakT_top (k M : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    frakT (K := K) k ((k : ℤ) + 1) ρ (M + 1) = sL ^ ((k : ℤ) + 1) * frakM3t k 0 ρ M := by
  rw [frakT, frakM3t, Lam_phiV_zero, Xt_eq, Xt_eq,
    lemmaP118_X _ (inv_ne_zero sL_ne_zero) k M ρ hρ]
  set X0 := XX ((sL : K⸨X⸩)⁻¹ ^ 2) k M 1 ((k : ℤ) + 1 - ρ)
  by_cases hd : (2 : ℤ) ∣ (M : ℤ) + ((k : ℤ) + 1 - ρ) - 1
  · obtain ⟨d, hd⟩ := hd
    have hρ' : ρ = (M : ℤ) + k - 2 * d := by omega
    have hP := Pinv_succ (K := K) M
    have h1 : (((M + 1 : ℕ) : ℤ) ^ 2 - 2 * ((M + 1 : ℕ) : ℤ) - (ρ - ((k : ℤ) + 1)) ^ 2) =
        (-1 - 2 * d ^ 2 + 2 * d * M + M - 2 * d) * 2 := by rw [hρ']; push_cast; ring
    have h2 : ((((M : ℤ) + 1) ^ 2 - 6 * ((M : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2)) =
        (-3 * (M : ℤ) - 2 - 2 * d ^ 2 + 2 * d * M + 2 * d - k) * 2 := by rw [hρ']; ring
    rw [Int.ediv_eq_of_eq_mul_left two_ne_zero h1, Int.ediv_eq_of_eq_mul_left two_ne_zero h2]
    have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
    have f1 : ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (ρ - k - 1) = sL ^ (-2 * (ρ - k - 1)) := by
      rw [sq_zpow, inv_zpow', neg_mul]
    have f2 : ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (M + 1) * sL ^ (2 * (M + 1)) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hs, one_pow]
    have f3 : (sL : K⸨X⸩) ^ (-1 - 2 * d ^ 2 + 2 * d * M + M - 2 * d) *
        sL ^ (-2 * (ρ - k - 1)) = sL ^ ((k : ℤ) + 1) *
          sL ^ (-3 * (M : ℤ) - 2 - 2 * d ^ 2 + 2 * d * M + 2 * d - k) * sL ^ (2 * (M + 1)) := by
      rw [← zpow_natCast, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, hρ']
      congr 1; push_cast; ring
    rw [f1, ← hP]
    linear_combination (-(1 - ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (M + 1)) * (X0 * 𝓛 (uK (M + 1)) *
      𝓛 (Pinv (M + 1)))) * f3 + (sL ^ ((k : ℤ) + 1) *
        sL ^ (-3 * (M : ℤ) - 2 - 2 * d ^ 2 + 2 * d * M + 2 * d - k) *
          (X0 * 𝓛 (uK (M + 1)) * 𝓛 (Pinv (M + 1)))) * f2
  · have h0 : X0 = 0 := XX_odd _ k M 1 _ (by convert hd using 1)
    rw [h0]; simp

/-- The terms of `𝔑_{k,ρ}` and `Q^{k/2}·𝔐³_ρ[φ₃]` (Lemma P116 (d) of v143, as in the proof of Lemma
P118 of v144). -/
lemma frakT_k (k l : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    frakT (K := K) k (k : ℤ) ρ l = sL ^ (k : ℤ) * frakM3t k 1 ρ l := by
  rw [frakT, frakM3t, Lam_phiV_one, Xt_eq, Xt_eq, XX_top _ (inv_ne_zero sL_ne_zero) k l ρ hρ]
  set X0 := XX ((sL : K⸨X⸩)⁻¹ ^ 2) k l 1 ((k : ℤ) + 1 - ρ)
  by_cases hd : (2 : ℤ) ∣ (l : ℤ) + ((k : ℤ) + 1 - ρ) - 1
  · obtain ⟨d, hd⟩ := hd
    have hρ' : ρ = (l : ℤ) + k - 2 * d := by omega
    have h1 : ((l : ℤ) ^ 2 - 2 * l - (ρ - k) ^ 2) = (-(l : ℤ) + 2 * d * l - 2 * d ^ 2) * 2 := by
      rw [hρ']; ring
    have h2 : ((((l : ℤ) + 1) ^ 2 - 6 * ((l : ℤ) + 1) - (ρ - k + 1) ^ 2 - 2 * k + 2)) =
        (-3 * (l : ℤ) - 2 - 2 * d ^ 2 + 2 * d * l + 2 * d - k) * 2 := by rw [hρ']; ring
    rw [Int.ediv_eq_of_eq_mul_left two_ne_zero h1, Int.ediv_eq_of_eq_mul_left two_ne_zero h2]
    have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
    have f : (sL : K⸨X⸩) ^ (-(l : ℤ) + 2 * d * l - 2 * d ^ 2) * (sL⁻¹) ^ ((l : ℤ) - k + ρ) =
        sL ^ (k : ℤ) * (sL ^ (-3 * (l : ℤ) - 2 - 2 * d ^ 2 + 2 * d * l + 2 * d - k) * sL ^ 2) := by
      rw [inv_zpow', ← zpow_natCast sL 2, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs, hρ']
      congr 1; push_cast; ring
    linear_combination (X0 * 𝓛 (uK l) * 𝓛 (Pinv l)) * f
  · have h0 : X0 = 0 := XX_odd _ k l 1 _ (by convert hd using 1)
    rw [h0]; simp

/-- **Lemma P118** (v144), the row `k + 1`: `𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ` for `1 ≤ ρ ≤ k`.

Scope: in `K((s))`, `Q = s²`, over a field `K` with `2 ≠ 0` (for the convergence of `𝔑_{k+1,ρ}`,
Lemma P137 (i)); every `k`. `𝔑_{r,ρ}` is `frakN`, `𝔐³_ρ` is `frakM3 k 0 ρ` (`φ₁ = x`). Term by
term from `lemmaP118_X` at `1/Q` (`frakT_top`); the term `κ = 0` is `0` (`XX_zero_top`).
The case `k = 1` of the text (`X^{(1)}_L(1, 1) = δ_{L,0}`, `𝔑_{1,1} = u₀`, `𝔑_{2,1} = Q^{−1/2}u₋₁`)
is not formalised.

[formalises: v144 Lemma P118 (the row sum 𝔑_k+1,ρ)] -/
theorem frakN_top (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    frakN (K := K) k ((k : ℤ) + 1) ρ = sL ^ ((k : ℤ) + 1) * frakM3 k 0 ρ := by
  have hs := (lemmaP137_i (K := K) h2 k ((k : ℤ) + 1) ρ hρ.1 hρ.2).1
  have h0 : frakT (K := K) k ((k : ℤ) + 1) ρ 0 = 0 := by
    rw [frakT, Xt_eq, XX_zero_top _ k ρ hρ]; simp
  have h1 := (hasSum_nat_add_iff' 1).2 hs
  rw [sum_range_one, h0, sub_zero] at h1
  simp only [frakT_top k _ ρ hρ] at h1
  rw [← h1.tsum_eq, tsum_mul_left, frakM3]

/-- **Lemma P118** (v144), the row `k`: `𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1]` for `1 ≤ ρ ≤ k`.

Scope: in `K((s))`, `Q = s²`, over a field `K` with `2 ≠ 0`; every `k`. `𝔐³_ρ[1]` is
`frakM3 k 1 ρ`, the sum `𝔐³_ρ[φ₃]` with the weight `φ₃ = 1`. Term by term from Lemma P116 (d)
at `1/Q` (`XX_top`, `frakT_k`).

[formalises: v144 Lemma P118 (the row sum 𝔑_k,ρ)] -/
theorem frakN_k (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    frakN (K := K) k (k : ℤ) ρ = sL ^ (k : ℤ) * frakM3 k 1 ρ := by
  have hs := (lemmaP137_i (K := K) h2 k (k : ℤ) ρ hρ.1 hρ.2).1
  rw [show frakT (K := K) k (k : ℤ) ρ = fun l ↦ sL ^ (k : ℤ) * frakM3t k 1 ρ l from
    funext (frakT_k k · ρ hρ)] at hs
  rw [← hs.tsum_eq, tsum_mul_left, frakM3]

lemma Pinv_zero' : (Pinv 0 : K⟦X⟧) = 1 := by
  have h := poch_mul_Pinv (K := K) 0
  rwa [qPochhammer_zero, one_mul] at h

/-- The ratio form of Lemma P118 (v144):
`X̃_κ(k + 1, ρ)/(Q)_κ = Q^{k+1−ρ−κ}·X̃_{κ−1}(1, k + 1 − ρ)/(Q)_{κ−1}` for `κ ≥ 1` (written `M + 1`)
and `1 ≤ ρ ≤ k`. -/
lemma Xt_top_ratio (k M : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ k) :
    Xt (K := K) k (M + 1) ((k : ℤ) + 1) ρ * 𝓛 (Pinv (M + 1)) =
      ((sL : K⸨X⸩) ^ 2) ^ ((k : ℤ) + 1 - ρ - (M + 1 : ℕ)) * Xt k M 1 ((k : ℤ) + 1 - ρ) *
        𝓛 (Pinv M) := by
  rw [Xt_eq, Xt_eq, lemmaP118_X _ (inv_ne_zero sL_ne_zero) k M ρ hρ, ← Pinv_succ M]
  set X0 := XX ((sL : K⸨X⸩)⁻¹ ^ 2) k M 1 ((k : ℤ) + 1 - ρ)
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have f1 : ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (ρ - k - 1) = sL ^ (2 * ((k : ℤ) + 1 - ρ)) := by
    rw [sq_zpow, inv_zpow', show -(2 * (ρ - k - 1)) = 2 * ((k : ℤ) + 1 - ρ) by ring]
  have f2 : ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (M + 1) * sL ^ (2 * (M + 1)) = 1 := by
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hs, one_pow]
  have f3 : ((sL : K⸨X⸩) ^ 2) ^ ((k : ℤ) + 1 - ρ - (M + 1 : ℕ)) * sL ^ (2 * (M + 1)) =
      sL ^ (2 * ((k : ℤ) + 1 - ρ)) := by
    rw [sq_zpow, ← zpow_natCast sL (2 * (M + 1)), ← zpow_add₀ hs]; congr 1; push_cast; ring
  rw [f1]
  linear_combination ((1 - ((sL : K⸨X⸩)⁻¹ ^ 2) ^ (M + 1)) * (X0 * 𝓛 (Pinv (M + 1)))) * f3 +
    (((sL : K⸨X⸩) ^ 2) ^ ((k : ℤ) + 1 - ρ - (M + 1 : ℕ)) * (X0 * 𝓛 (Pinv (M + 1)))) * f2

/-- `𝔑_{1,1} = u₀` for `k = 1` (Lemma P118 of v144). -/
lemma frakN_one_one (h2 : (2 : K) ≠ 0) : frakN (K := K) 1 1 1 = 𝓛 (uK 0) := by
  have hs := (lemmaP137_i (K := K) h2 1 1 1 le_rfl (by norm_num)).1
  have h0 : ∀ b ≠ 0, frakT (K := K) 1 1 1 b = 0 := fun b hb ↦ by
    rw [frakT, Xt_eq, XX_one_one _ (inv_ne_zero sL_ne_zero), ite_eq_right hb]; simp
  rw [hs.unique (hasSum_single 0 h0), frakT, Xt_eq, XX_one_one _ (inv_ne_zero sL_ne_zero),
    Pinv_zero']
  simp

/-- `𝔑_{2,1} = Q^{−1/2}·u₋₁` for `k = 1` (Lemma P118 of v144). -/
lemma frakN_two_one (h2 : (2 : K) ≠ 0) : frakN (K := K) 1 2 1 = (sL : K⸨X⸩)⁻¹ * 𝓛 (uK 1) := by
  have h := frakN_top (K := K) h2 1 1 (by norm_num)
  norm_num at h
  rw [h, frakM3, tsum_eq_single 0 fun b hb ↦ by
    rw [frakM3t, Xt_eq, show ((1 : ℕ) : ℤ) + 1 - 1 = 1 by norm_num,
      XX_one_one _ (inv_ne_zero sL_ne_zero), ite_eq_right hb]; simp]
  rw [frakM3t, Xt_eq, show ((1 : ℕ) : ℤ) + 1 - 1 = 1 by norm_num,
    XX_one_one _ (inv_ne_zero sL_ne_zero), Lam_phiV_zero, Pinv_zero']
  norm_num
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  field_simp

/-- **Lemma P118** (v144). For `1 ≤ s ≤ k` and `L ≥ 1`:
`X_L(k + 1, s) = −Q^{s−k−1}(1 − Q^L)·X_{L−1}(1, k + 1 − s)`, so
`X̃_κ(k + 1, ρ)/(Q)_κ = Q^{k+1−ρ−κ}·X̃_{κ−1}(1, k + 1 − ρ)/(Q)_{κ−1}`; for `1 ≤ ρ ≤ k`,
`𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ` and `𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1]`; and for `k = 1`:
`X^{(1)}_L(1, 1) = δ_{L,0}`, `𝔑_{1,1} = u₀`, `𝔑_{2,1} = Q^{−1/2}u₋₁`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0` (convergence of the row sums); every `k`
(the identity also over any field at `Q = t²`: `lemmaP118_X`); `L = M + 1`, `κ = M + 1`, no
parity condition (for the other parity both sides are `0`). `X_L = Xq` at `Q`, `X̃ = Xt` at
`1/Q`; `𝔑_{r,ρ} = frakN`, `𝔐³_ρ = frakM3 k 0 ρ`, `𝔐³_ρ[1] = frakM3 k 1 ρ`, `u_{−κ} = uK κ`.
The closing remark (M30 (a) at `k = 1` reads `u₀ = −𝒩⁻_{(3,1)}`, `u₋₁ = −Q𝒩⁻_{(1,1)}`) is
Theorem 146 (`theorem146`) at `k = 1` and is not restated.

[formalises: v144 Lemma P118] -/
theorem lemmaP118 (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (∀ (M : ℕ) (s : ℤ), 1 ≤ s ∧ s ≤ k →
      Xq (K := K) k (M + 1) ((k : ℤ) + 1) s = -((sL : K⸨X⸩) ^ 2) ^ (s - k - 1) *
        (1 - ((sL : K⸨X⸩) ^ 2) ^ (M + 1)) * Xq k M 1 ((k : ℤ) + 1 - s) ∧
      Xt (K := K) k (M + 1) ((k : ℤ) + 1) s * 𝓛 (Pinv (M + 1)) =
        ((sL : K⸨X⸩) ^ 2) ^ ((k : ℤ) + 1 - s - (M + 1 : ℕ)) * Xt k M 1 ((k : ℤ) + 1 - s) *
          𝓛 (Pinv M)) ∧
    (∀ ρ : ℤ, 1 ≤ ρ ∧ ρ ≤ k →
      frakN (K := K) k ((k : ℤ) + 1) ρ = sL ^ ((k : ℤ) + 1) * frakM3 k 0 ρ ∧
      frakN (K := K) k (k : ℤ) ρ = sL ^ (k : ℤ) * frakM3 k 1 ρ) ∧
    (k = 1 → (∀ L : ℕ, Xq (K := K) 1 L 1 1 = if L = 0 then 1 else 0) ∧
      frakN (K := K) 1 1 1 = 𝓛 (uK 0) ∧ frakN (K := K) 1 2 1 = (sL : K⸨X⸩)⁻¹ * 𝓛 (uK 1)) :=
  ⟨fun M s hs ↦ ⟨by rw [Xq_eq, Xq_eq]; exact lemmaP118_X _ sL_ne_zero k M s hs,
      Xt_top_ratio k M s hs⟩,
    fun ρ hρ ↦ ⟨frakN_top h2 k ρ hρ, frakN_k h2 k ρ hρ⟩,
    fun _ ↦ ⟨fun L ↦ by rw [Xq_eq]; exact XX_one_one _ sL_ne_zero L, frakN_one_one h2,
      frakN_two_one h2⟩⟩

/-- `R^{(3)}_{k,ℓ}` (v101 §1), `k = K' + 2`: the rule of `F₃(k, ℓ) = A₁(k, ℓ)` (v105), that is the
rule of `A_α` with the weight `φ₁ = x`: `F₃ = Σ_{n≥1}(q)_{n−1}(−1)ⁿq^{n(n+1)/2}H_n(k, ℓ; 1; q)`, and
`Σ_{n≥1} Q^{jn}Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}`. -/
noncomputable def R3 (K' ℓ : ℕ) : K⸨X⸩ := ruleA K' ℓ (LaurentPolynomial.T 1)

/-- `T³_ℓ[s, κ]` (v143, v146), `κ ≥ 1`: the coefficient of `u_{−κ}` in the terms of `R^{(3)}_{k,ℓ}`
with `j = s` (`c = s + κ − 1`), that is `−Q^{−κ}` times the grouped coefficient
`Tgen ℓ 1 K' (s + κ − 1) (κ − 1)` of these tuples (the rule gives `Λ[−x⁻¹·x·x^{κ−1}] =
−Q^{−κ}u_{−κ}`); `R3_hasSum` is the expansion `R^{(3)} = Σ_{s≥0, κ≥1} T³_ℓ[s, κ]·u_{−κ}`. -/
noncomputable def T3 (ℓ K' s κ : ℕ) : K⸨X⸩ :=
  -((sL : K⸨X⸩) ^ 2) ^ (-(κ : ℤ)) * Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ - 1) ((κ : ℤ) - 1)

/-- `Tgen ℓ 1 K' (s + κ) κ = −Q^{κ+1}·T³_ℓ[s, κ + 1]`: the normalisation of `M29b`. -/
lemma Tgen_eq_T3 (ℓ K' s κ : ℕ) :
    Tgen (K := K) ℓ 1 K' ((s : ℤ) + κ) κ =
      -((sL : K⸨X⸩) ^ 2) ^ ((κ : ℤ) + 1) * T3 ℓ K' s (κ + 1) := by
  rw [T3, show ((s : ℤ) + ((κ + 1 : ℕ) : ℤ) - 1) = s + κ by push_cast; ring,
    show (((κ + 1 : ℕ) : ℤ) - 1) = κ by push_cast; ring, ← mul_assoc, neg_mul_neg,
    ← zpow_add₀ (pow_ne_zero 2 sL_ne_zero), show (κ : ℤ) + 1 + -((κ + 1 : ℕ) : ℤ) = 0 by
      push_cast; ring, zpow_zero, one_mul]

/-- `R^{(3)}_{k,ℓ} = Σ_{s≥0, κ≥1} T³_ℓ[s, κ]·u_{−κ}`, summed over `(s, κ − 1) ∈ ℕ²`. -/
theorem R3_hasSum (K' ℓ : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦ T3 (K := K) ℓ K' p.1 (p.2 + 1) * 𝓛 (uK (p.2 + 1))) (R3 K' ℓ) := by
  set f := fun q : ℤ × ℤ ↦ Tgen (K := K) ℓ 1 K' (q.1 + q.2) q.2 *
    Lam uRA (-LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 * LaurentPolynomial.T q.2)
  set g : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have hg : Function.Injective g := fun p q h ↦ by
    simp only [g, Prod.ext_iff, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have hf : ∀ x ∉ Set.range g, f x = 0 := by
    rintro ⟨σ, κ⟩ hx
    have : σ < 0 ∨ κ < 0 := by
      by_contra h
      push Not at h
      exact hx ⟨(σ.toNat, κ.toNat), by simp [g, Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2]⟩
    simp only [f]
    rw [Tgen_eq_zero _ _ _ (by omega), zero_mul]
  have hN := (hg.hasSum_iff hf).2 (ruleA_group (K := K) K' ℓ (LaurentPolynomial.T 1))
  rw [R3]
  convert hN using 1
  funext p
  simp only [f, g, Function.comp_apply]
  rw [Lam_uRA_eq, ← phiV_zero ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩), Lam_phiV_zero,
    Tgen_eq_T3, show -(p.2 : ℤ) - 1 = -((p.2 : ℤ) + 1) by ring]
  have h := zpow_add₀ (pow_ne_zero 2 (sL_ne_zero (K := K))) ((p.2 : ℤ) + 1) (-((p.2 : ℤ) + 1))
  rw [add_neg_cancel, zpow_zero] at h
  linear_combination (T3 (K := K) ℓ K' p.1 (p.2 + 1) * 𝓛 (uK (p.2 + 1))) * h

/-- `(T)` of v146 for `F₃`: `(−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] =
Q^{s(s+1)/2−κ}·Σ_m Q^{−ms}·Φ³(m, s + κ − 1)` for `κ ≥ 1` (written `κ + 1`), `Φ³ = Φ` with `b = 1`
(`PhiR`, the recursion `(R)` of v146). -/
theorem T_eq_T3 (ℓ K' s κ : ℕ) :
    (-1 : K⸨X⸩) ^ (s + 1) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        T3 ℓ K' s (κ + 1) =
      ((sL : K⸨X⸩) ^ 2) ^ (-((κ : ℤ) + 1)) * (((sL : K⸨X⸩) ^ 2) ^ (s + 1).choose 2 *
        ∑ m ∈ range (s + κ + K' + 2), (((sL : K⸨X⸩) ^ 2) ^ (m * s))⁻¹ *
          PhiR ((sL : K⸨X⸩) ^ 2) ℓ 1 (K' + 1) m ((s + κ : ℕ) : ℤ)) := by
  rw [← T_eq ℓ 1 K' le_rfl s κ, Tgen_eq_T3]
  have h := zpow_add₀ (pow_ne_zero 2 (sL_ne_zero (K := K))) (-((κ : ℤ) + 1)) ((κ : ℤ) + 1)
  rw [neg_add_cancel, zpow_zero] at h
  linear_combination ((-1 : K⸨X⸩) ^ (s + 1) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
    𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) * T3 ℓ K' s (κ + 1)) * h

/-- **Observation M29 (b)** (v143), **Theorem 143 (b)** of v146 for `F₃`, in the text's form:
`(−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_ρ Q^{E}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ)` for `κ ≥ 1`,
`E = (s² + κ² − 6κ + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k² + 1)/4`.

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`, all `s ≥ 0`,
`κ ≥ 1` (written `κ + 1`); the sum over `1 ≤ ρ ≤ k` (the terms with the wrong parity are `0`).
`T³_ℓ[s, κ]` is `T3`: the coefficient of `u_{−κ}` in the terms of `R^{(3)}_{k,ℓ}` with `j = s`
(`R3_hasSum`). From `m29b` (`M29.lean`) by `Tgen_eq_T3`.

[formalises: v143 Observation M29 (b)]
[formalises: v146 Theorem 143 (b, F₃)] -/
theorem m29b_T3 (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) (s κ : ℕ) :
    (-1 : K⸨X⸩) ^ (s + 1) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        T3 ℓ K' s (κ + 1) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        sL ^ (((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2 + 2 * ℓ
          - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2 + 1) / 2) *
          Xq (K' + 2) s ℓ ρ * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ) := by
  have h := m29b (K := K) K' ℓ hℓ hℓk s κ
  rw [Tgen_eq_T3] at h
  have hq : ((sL : K⸨X⸩) ^ 2) ^ ((κ : ℤ) + 1) ≠ 0 := zpow_ne_zero _ (pow_ne_zero 2 sL_ne_zero)
  apply mul_left_cancel₀ hq
  rw [mul_sum]
  have e : ∀ ρ : ℤ, ((sL : K⸨X⸩) ^ 2) ^ ((κ : ℤ) + 1) *
      sL ^ (((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2 + 2 * ℓ
          - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2 + 1) / 2) =
      sL ^ (((s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + (ℓ : ℤ) ^ 2 + 2 * ℓ - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ
        - ((K' : ℤ) + 2) ^ 2) / 2) := fun ρ ↦ by
    rw [sq_zpow, ← zpow_add₀ sL_ne_zero]
    congr 1
    rw [show (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 + (ℓ : ℤ) ^ 2 + 2 * ℓ - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ
        - ((K' : ℤ) + 2) ^ 2 = ((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2
          + 2 * ℓ - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2 + 1) +
          (2 * ((κ : ℤ) + 1)) * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero]
    ring
  simp only [← mul_assoc, e]
  rw [← h]
  ring

/-- **Corollary 23 (a)** (v146), the parts for `R^{(3)}_{k,ℓ}` and the rows `B_{2k+1}`, `A₃`, `A₁`:
`R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ`, `rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}`,
`rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k,ρ}` and `rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k+1,ρ}`.

Scope: in `K((s))`, `Q = s²`, over a field `K` with `2 ≠ 0`; `k = K' + 2`, `1 ≤ ℓ ≤ k`.
`R^{(3)}_{k,ℓ}` is `R3` (the rule of `A₁ = F₃`, weight `φ₁ = x`), `𝔐³_ρ = frakM3 k 0 ρ`,
`𝔑_{r,ρ} = frakN k r ρ`; `B_{2k+1}` has the weight `ψ₁ = 1`, `A₃` the weight `φ₃ = 1`, `A₁` the
weight `φ₁ = x`. From Corollary 21 (a) (`corollary21_a`, `corollary23_a`) and Lemma P118 of v144
(`frakN_top`, `frakN_k`). With `corollary23_a` this is all of Corollary 23 (a).

[formalises: v146 Corollary 23 (a, R³_k,ℓ and the rows B_2k+1, A₃, A₁)] -/
theorem corollary23_a_rows (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    R3 K' ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ ∧
    ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) *
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
      -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ := by
  have hA := (corollary21_a h2 K' ℓ hℓ1 hℓ).2
  have hB := (corollary23_a h2 K' ℓ hℓ1 hℓ).1
  have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
  have hρ : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), 1 ≤ ρ ∧ ρ ≤ ((K' + 2 : ℕ) : ℤ) := fun ρ h ↦ by
    rw [mem_Icc] at h; push_cast; omega
  refine ⟨by rw [R3, ← phiV_zero ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩)]; exact hA 0,
    by rw [psiV_one]; exact hB, ?_, ?_⟩
  · rw [hA 1, mul_sum, mul_sum]
    refine sum_congr rfl fun ρ h ↦ ?_
    rw [frakN_k h2 (K' + 2) ρ (hρ ρ h)]
    have e : (sL : K⸨X⸩) ^ (1 - ((K' + 2 : ℕ) : ℤ)) * sL ^ ((K' + 2 : ℕ) : ℤ) = sL := by
      rw [← zpow_add₀ hs, sub_add_cancel, zpow_one]
    linear_combination (-(𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 1 ρ)) * e.symm
  · rw [hA 0, mul_sum, mul_sum]
    refine sum_congr rfl fun ρ h ↦ ?_
    rw [frakN_top h2 (K' + 2) ρ (hρ ρ h)]
    have e : (sL : K⸨X⸩) ^ (-((K' + 2 : ℕ) : ℤ)) * sL ^ (((K' + 2 : ℕ) : ℤ) + 1) = sL := by
      rw [← zpow_add₀ hs, neg_add_cancel_left, zpow_one]
    linear_combination (-(𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ)) * e.symm

/-- **Corollary 21 (b)** (v144): `rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}`,
`rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k,ρ}`, `rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k+1,ρ}`.

Scope: as `corollary23_a_rows` (the same three rows): `K` a field with `2 ≠ 0`, `k = K' + 2`,
`1 ≤ ℓ ≤ k`; the weights `ψ₁ = 1`, `φ₃ = 1`, `φ₁ = x` at `q = 1/Q`.

[formalises: v144 Corollary 21 (b)] -/
theorem corollary21_b (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) *
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
      -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ :=
  (corollary23_a_rows h2 K' ℓ hℓ1 hℓ).2

/-- **Corollary 21** (v144), (a) and (b): `corollary21_a` and `corollary21_b`.

Scope: as the two parts: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`, `k = K' + 2`,
`1 ≤ ℓ ≤ k`, every `r` and `α = 2n + 1`.

[formalises: v144 Corollary 21] -/
theorem corollary21 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ((∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
    ∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ) ∧
    (ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) *
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
      -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ) :=
  ⟨corollary21_a h2 K' ℓ hℓ1 hℓ, corollary21_b h2 K' ℓ hℓ1 hℓ⟩

/-- **Observation M29** (v143), (a) and (b): `m29a` (`F₁`, in the form `M29a`, which is the
text's) and `m29b_T3` (`F₃`, with `T³_ℓ[s, κ]` as `T3`).

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = K' + 2`, `1 ≤ ℓ ≤ k`, all `s ≥ 0`, `κ ≥ 0`
for (a), `κ ≥ 1` (written `κ + 1`) for (b); the sums over all `1 ≤ ρ ≤ k` (the terms of the other
parity are `0`).

[formalises: v143 Observation M29] -/
theorem observationM29 (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) :
    M29a K K' ℓ ∧ ∀ s κ : ℕ,
      (-1 : K⸨X⸩) ^ (s + 1) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
          T3 ℓ K' s (κ + 1) =
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          sL ^ (((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2 + 2 * ℓ
            - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2 + 1) / 2) *
            Xq (K' + 2) s ℓ ρ * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ) :=
  ⟨m29a K' ℓ hℓ hℓk, m29b_T3 K' ℓ hℓ hℓk⟩

/-- **Theorem 143** (v146), (a) and (b): (a) is `theorem143_a` (`Φ` and `Φ³` as sums over the
paths), (b) is `observationM29` (Observation M29 (a), (b) of v143).

Scope: as the parts: (a) at `Q = t²` over any field (`t ≠ 0`), here at `t = s` in `K((s))`
(`theorem143_a` holds for every field and `t`); (b) in `K((s))` over any field; `k = K' + 2`,
`1 ≤ ℓ ≤ k`.

[formalises: v146 Theorem 143] -/
theorem theorem143 (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (∀ {F : Type*} [Field F] (t : F), t ≠ 0 → ∀ m N : ℕ,
      PhiR (t ^ 2) ℓ 0 (K' + 1) m N =
        t ^ (((ℓ : ℤ) - 1 - N) / 2) * pS t ((K' + 2 : ℕ) : ℤ) ℓ 1 m N ∧
      PhiR (t ^ 2) ℓ 1 (K' + 1) m N =
        t ^ (((N : ℤ) - ((K' + 2 : ℕ) - ℓ)) / 2) *
          pS t ((K' + 2 : ℕ) : ℤ) ℓ ((K' + 2 : ℕ) : ℤ) m N) ∧
    M29a K K' ℓ ∧ ∀ s κ : ℕ,
      (-1 : K⸨X⸩) ^ (s + 1) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
          T3 ℓ K' s (κ + 1) =
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
          sL ^ (((s : ℤ) ^ 2 + ((κ : ℤ) + 1) ^ 2 - 6 * ((κ : ℤ) + 1) + (ℓ : ℤ) ^ 2 + 2 * ℓ
            - 2 * ℓ * ρ + 2 * ((K' : ℤ) + 1) * ρ - ((K' : ℤ) + 2) ^ 2 + 1) / 2) *
            Xq (K' + 2) s ℓ ρ * Xt (K' + 2) κ 1 ((K' : ℤ) + 2 + 1 - ρ) :=
  ⟨fun t ht m N ↦ theorem143_a t ht K' ℓ hℓ1 hℓ m N, observationM29 K' ℓ hℓ1 hℓ⟩

/-- **Corollary 23 (a)** (v146), whole: `R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ`,
`R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ`, `rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]`,
`rule(A_α) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]`, and the rows `B_{2k+1}`, `A₃`, `A₁`.

Scope: as `corollary23_a` and `corollary23_a_rows`: in `K((s))`, `Q = s²`, `K` a field with
`2 ≠ 0`, `k = K' + 2`, `1 ≤ ℓ ≤ k`, every `r` and `α = 2n + 1`; `R^{(3)}_{k,ℓ}` is `R3`.

[formalises: v146 Corollary 23 (a)] -/
theorem corollary23_a_whole (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
    ∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
      -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ) ∧
    (R3 K' ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ ∧
    ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
      -sL ^ (1 - ((K' + 2 : ℕ) : ℤ)) *
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) ((K' + 2 : ℕ) : ℤ) ρ ∧
    ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
      -sL ^ (-((K' + 2 : ℕ) : ℤ)) * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
        𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) (((K' + 2 : ℕ) : ℤ) + 1) ρ) :=
  ⟨corollary23_a h2 K' ℓ hℓ1 hℓ, corollary23_a_rows h2 K' ℓ hℓ1 hℓ⟩

/-- **Theorem 141** (v145): (a) the exponents of the terms of the rules and their summability
(`theorem141_a`); (b) the convergence of `𝔑_{r,ρ}` and of the weighted sums (`theorem141_b`);
(c) given Observation M29 (a), `R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ` and `rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]`;
given M29 (b), `R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ` and
`rule(A_α) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α]`.

Scope: as the parts, in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0` (used for `A_α` in (c));
`k = K' + 2`, `1 ≤ ℓ ≤ k`. (a) for every Laurent polynomial weight `W` and in the form of
`theorem141_a` (the bound of the coefficients in place of the factorisation `Q^E·ℚ[[Q]]`);
(b) for every integer `r` and `0 ≤ ρ ≤ k + 1`; (c) with M29 (a), (b) as the hypotheses `M29a`,
`M29b` (both proved: `observationM29`, `m29b`), `R^{(3)}_{k,ℓ}` is `R3 = rule(A₁)`.

[formalises: v145 Theorem 141] -/
theorem theorem141 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (∀ W : LaurentPolynomial K⸨X⸩,
      (∀ b ≤ 1, ∀ (e : ℕ → ℕ) (j : ℤ), expo ℓ b K' e j =
        -(2 * ∑ i ∈ range K', ((nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i) +
          ((nN e K' : ℤ) ^ 2 - 2 * nN e K') + (cN ℓ b e K' - j - nN e K') ^ 2 +
          (cN ℓ b e K' - j) + 2 * chiR ℓ K' * nN e K')) ∧
      (∀ b ≤ 1, ∀ (e : ℕ → ℕ) (j : ℤ), j ≤ cN ℓ b e K' → expo ℓ b K' e j ≤ 0) ∧
      (∀ b : ℕ, ∀ (e : ℕ → ℕ) (j : ℤ),
        Valued.v ((LaurentPolynomial.C (constH (K := K) ℓ b K' e) *
          nPoly (cN ℓ b e K') (nN e K')).coeff j) ≤
          if 0 ≤ j ∧ j ≤ cN ℓ b e K' then WithZero.exp (expo ℓ b K' e j) else 0) ∧
      Summable (ruleBt (K := K) (K' := K') ℓ W) ∧ Summable (ruleAt (K := K) (K' := K') ℓ W)) ∧
    (∀ (r ρ : ℤ), 0 ≤ ρ → ρ ≤ ((K' + 2 : ℕ) : ℤ) + 1 →
      (∀ κ : ℕ, Valued.v (frakT (K := K) (K' + 2) r ρ κ) ≤ WithZero.exp (-(κ : ℤ))) ∧
      Summable (frakT (K := K) (K' + 2) r ρ) ∧
      (∀ r' : ℕ, Summable (frakMt (K := K) (K' + 2) r' ρ)) ∧
      (∀ W : LaurentPolynomial K⸨X⸩, Summable (frakNwt (K := K) (K' + 2) r ρ W))) ∧
    (M29a K K' ℓ →
      ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
      ∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
        ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
    (M29b K K' ℓ →
      R3 K' ℓ = -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) 0 ρ ∧
      ∀ n : ℕ, ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
        -sL * ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ) :=
  ⟨fun W ↦ theorem141_a K' ℓ W, fun r ρ h0 h1 ↦ theorem141_b (K' + 2) r ρ h0 h1,
    fun h29 ↦ ⟨(theorem141_c_B K' ℓ hℓ1 hℓ h29).1, (theorem141_c_B K' ℓ hℓ1 hℓ h29).2.1⟩,
    fun h29 ↦ ⟨by
        rw [R3, ← phiV_zero ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩)]
        exact theorem141_c_A h2 K' ℓ hℓ1 hℓ h29 0,
      theorem141_c_A h2 K' ℓ hℓ1 hℓ h29⟩⟩

end MockTheta.V152
