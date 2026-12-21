module

public import MockTheta.LemmaP221
public import MockTheta.Theorem147
import Mathlib.Tactic

/-!
# Theorem 214 (v202): the middle rows of the second family

The rule of the tilted series `B²_r(k, ℓ) = Σ_n (−1)ⁿ(q²; q²)_n·ψ_r(qⁿ)·H_n(k, ℓ; 0; q)` (v202) is
the rule of `B_α` with the weight `ψ̃_r` (`psiW`) and the lattice values `V_j` of the second family
(v196 §4, v202 §0), as in v105 for the first family. The weight `ψ̃_r` contains `x^{−i}` for
`i ≤ r − 1`, so the rule reads `V_j` also at `0 < j ≤ r − 1`; these are fixed by the lattice
relation `(R₂)` read backwards, `V_{j+2} = (Q^jV_j + 1)/(Q^{j+2} + 1)` (`uVF`). With Lemma P222
(`lemmaP222`), the collapse of `ruleBg_collapse`, Theorem 211 of v200 and Theorem 208 of v198
(`theorem208_rows`), the proof is the one of Theorem 147 of v152 (`theorem147`) with `γ̃` for `γ`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## The lattice values `V_j` on all of `ℤ` -/

/-- `Vpos n = V_{n+1}` in `K[[s]]`: `V₁ = (Q⁻¹V₋₁ + 1)/(1 + Q)`, `V₂ = (V₀ + 1)/(1 + Q²)`,
`V_{j+2} = (Q^jV_j + 1)/(1 + Q^{j+2})`, the relation `(R₂)` at `e = −j − 2` read backwards. -/
noncomputable def Vpos : ℕ → K⟦X⟧
  | 0 => (C (2⁻¹ : K) * Acal (-1) + 1) * (1 + X ^ 2)⁻¹
  | 1 => (uV 0 + 1) * (1 + X ^ 4)⁻¹
  | n + 2 => (X ^ (2 * (n + 1)) * Vpos n + 1) * (1 + X ^ (2 * (n + 3)))⁻¹

/-- The lattice values of the second family on `ℤ`: `V_{−κ} = ½Q^κ𝒜_{−κ}` (`uV`) and
`V_{n+1} = Vpos n`. -/
noncomputable def uVF (j : ℤ) : K⸨X⸩ := if j ≤ 0 then 𝓛 (uV (-j).toNat) else 𝓛 (Vpos (j - 1).toNat)

lemma uVF_neg (κ : ℕ) : uVF (K := K) (-(κ : ℤ)) = 𝓛 (uV κ) := by
  simp only [uVF, show -(κ : ℤ) ≤ 0 by omega, ↓reduceIte, neg_neg, Int.toNat_natCast]

lemma uVF_pos (n : ℕ) : uVF (K := K) ((n : ℤ) + 1) = 𝓛 (Vpos n) := by
  simp only [uVF, show ¬ ((n : ℤ) + 1 ≤ 0) by omega, ↓reduceIte, add_sub_cancel_right,
    Int.toNat_natCast]

lemma uVF_eq_uVZ (j : ℤ) (h : j ≤ 0) : uVF (K := K) j = uVZ j := by
  simp only [uVF, uVZ, h, ↓reduceIte]

lemma one_add_X_pow_mul_inv (n : ℕ) (hn : n ≠ 0) :
    (1 + X ^ n : K⟦X⟧) * (1 + X ^ n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [zero_pow hn])

/-- `V₋₁ = (Q² + Q)·V₁ − Q`, `V₀ = (Q² + 1)·V₂ − 1` and `Q^{n+1}V_{n+1} = (Q^{n+3} + 1)V_{n+3} − 1`
in `K[[s]]`. -/
lemma Vpos_rel :
    (uV 1 : K⟦X⟧) = (X ^ 4 + X ^ 2) * Vpos 0 - X ^ 2 ∧ (uV 0 : K⟦X⟧) = (X ^ 4 + 1) * Vpos 1 - 1 ∧
    ∀ n : ℕ, (X : K⟦X⟧) ^ (2 * (n + 1)) * Vpos n = (X ^ (2 * (n + 3)) + 1) * Vpos (n + 2) - 1 := by
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · have h := one_add_X_pow_mul_inv (K := K) 2 (by norm_num)
    rw [Vpos, uV]
    linear_combination (-(X ^ 2 * (C (2⁻¹ : K) * Acal (-1) + 1))) * h
  · have h := one_add_X_pow_mul_inv (K := K) 4 (by norm_num)
    rw [Vpos]
    linear_combination (-(uV 0 + 1)) * h
  · have h := one_add_X_pow_mul_inv (K := K) (2 * (n + 3)) (by omega)
    rw [Vpos]
    linear_combination (-(X ^ (2 * (n + 1)) * Vpos n + 1)) * h

/-- The `V_j` satisfy `(R₂)`, `V_{−e−2} = (Q² + Q^{e+2})V_{−e} − Q^{e+2}`, for every `e ∈ ℤ`:
for `e ≥ 0` this is Lemma P209 (i) of v196 (`lemmaP209_i`), for `e ≤ −1` the definition. -/
lemma isSol2_uVF (h2 : (2 : K) ≠ 0) : IsSol2 (sU : (K⸨X⸩)ˣ) uVF := by
  intro e
  rw [sU_val]
  have hQ : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero _ sL_ne_zero
  have hX : (𝓛 X : K⸨X⸩) = sL := rfl
  obtain ⟨h1, h0, hn⟩ := Vpos_rel (K := K)
  rcases le_or_gt 0 e with he | he
  · obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, e = κ := ⟨e.toNat, by omega⟩
    rw [show -(κ : ℤ) - 2 = -((κ + 2 : ℕ) : ℤ) by push_cast; ring, uVF_neg, uVF_neg,
      show (κ : ℤ) + 2 = ((κ + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hA := lemmaP209_i (K := K) κ
    have hC : (2 : K⟦X⟧) * C (2⁻¹ : K) = 1 := two_mul_C_inv h2
    have : (uV (κ + 2) : K⟦X⟧) = (X ^ 4 + X ^ (2 * (κ + 2))) * uV κ - X ^ (2 * (κ + 2)) := by
      rw [uV, uV]
      push_cast
      rw [show -(κ : ℤ) - 2 = -((κ : ℤ) + 2) by ring] at hA
      rw [hA]
      linear_combination (-(X : K⟦X⟧) ^ (2 * (κ + 2))) * hC
    rw [this]
    simp only [map_sub, map_mul, map_add, map_pow, hX]
    ring
  rcases lt_or_eq_of_le (show e ≤ -1 by omega) with he' | rfl
  · rcases lt_or_eq_of_le (show e ≤ -2 by omega) with he'' | rfl
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, e = -(n : ℤ) - 3 := ⟨(-e - 3).toNat, by omega⟩
      rw [show -(-(n : ℤ) - 3) - 2 = (n : ℤ) + 1 by ring, uVF_pos,
        show -(-(n : ℤ) - 3) = ((n + 2 : ℕ) : ℤ) + 1 by push_cast; ring, uVF_pos,
        show -(n : ℤ) - 3 + 2 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      have h := congrArg 𝓛 (hn n)
      simp only [map_sub, map_mul, map_add, map_pow, map_one, hX] at h
      have hp : ((sL : K⸨X⸩) ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ hQ
      field_simp
      linear_combination h
    · rw [show -(-2 : ℤ) - 2 = -((0 : ℕ) : ℤ) by norm_num, uVF_neg,
        show -(-2 : ℤ) = ((1 : ℕ) : ℤ) + 1 by norm_num, uVF_pos, show (-2 : ℤ) + 2 = 0 by norm_num,
        zpow_zero, h0]
      simp only [map_sub, map_mul, map_add, map_pow, map_one, hX]
      ring
  · rw [show -(-1 : ℤ) - 2 = -((1 : ℕ) : ℤ) by norm_num, uVF_neg,
      show -(-1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by norm_num, uVF_pos, show (-1 : ℤ) + 2 = 1 by norm_num,
      zpow_one, h1]
    simp only [map_sub, map_mul, map_add, map_pow, hX]
    ring

lemma v_uVF_le (j : ℤ) : Valued.v (uVF (K := K) j) ≤ exp (2 * j) := by
  rcases le_or_gt j 0 with h | h
  · rw [uVF_eq_uVZ j h]; exact v_uVZ_le j
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    rw [uVF_pos]
    exact (v_coe_le_one _).trans (by rw [← exp_zero, exp_le_exp]; omega)

lemma v_uVF_le_one (j : ℤ) : Valued.v (uVF (K := K) j) ≤ 1 := by
  rcases le_or_gt j 0 with h | h
  · rw [uVF_eq_uVZ j h]; exact v_uVZ_le_one j
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = (n : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    rw [uVF_pos]
    exact v_coe_le_one _

/-! ## `M_V[f] = Λ_V[τf]` and the terms of `𝔐_ρ[ψ_r]` -/

/-- `M_V[f] = Λ_V[τf] = −½·CT[Θ·E·L̃(sz)·f]` for `f = Σ b_λH_λ` (Theorem 211 of v200). -/
lemma Lam_tau_mapV (h2 : (2 : K) ≠ 0) (b : Polynomial K⟦X⟧) :
    Lam uVF (tau sU (b.map 𝓛)) = 𝓛 (-C (2⁻¹ : K) * CT (Θ * (E * (Hsum b * LszG γt)))) := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, hp, hq, Hsum_add, ← map_add]
    congr 1
    rw [add_mul, mul_add, mul_add, map_add]; ring
  | monomial n c =>
    rw [Polynomial.map_monomial, tau_monomial, Lam_CT, uVF_neg, uV_eq h2, Hsum_monomial,
      show (Θ * (E * (ι c * H n * LszG γt)) : ZR K) = ι c * (Θ * (H n * (E * LszG γt))) by ring,
      CT_ι_mul, Units.val_inv_eq_inv_val, sU_val]
    simp only [map_mul, map_neg, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl]
    have : (sL : K⸨X⸩)⁻¹ ^ n * sL ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ sL_ne_zero, one_pow]
    linear_combination (-(𝓛 c * 𝓛 (C (2⁻¹ : K)) * 𝓛 (CT (Θ * (H n * (E * LszG γt)))))) * this

lemma calU_lamV (h2 : (2 : K) ≠ 0) (n : ℕ) (b : Polynomial K⟦X⟧) :
    Lam uVF (tau sU (calU sU (n + 1) (b.map 𝓛))) =
      sL ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K) * CT (Θ * (E * (Uz n * Hsum b * LszG γt)))) := by
  rw [calU, map_mul, tau_C, Lam_C_mul, Uop_eq, sU_val, sq_sL, ← map_UopA, Lam_tau_mapV h2,
    Hsum_UopA]

/-- `γ̃_m` in `K((s))`. -/
lemma γtR_eq (m : ℕ) : γtR (sL : K⸨X⸩) m = 𝓛 (γt m) := by
  simp only [γtR, γt, map_sum, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl]

/-- The term `κ` of `𝔐_ρ[ψ_{n+1}]` with `V` by Lemma P222 and Lemma P139 (ii). -/
lemma frakMtV_eq (h2 : (2 : K) ≠ 0) (k n : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (κ : ℕ) :
    frakNwg uVF k 1 ρ (psiW ((sL : K⸨X⸩) ^ 2) (n + 1)) κ = sL ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K)) *
      𝓛 (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz n * (E * LszG γt))))) +
      ∑ m ∈ range (n + 1), 𝓛 (γt m) * sL ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (Y k κ 1 ρ * Pinv κ * CT (Θ * (H κ * (Uz (n - m) * E)))) := by
  set p : Polynomial K⸨X⸩ := (Polynomial.X ^ κ : Polynomial K⟦X⟧).map 𝓛 with hp
  have hτ : tau sU p = LaurentPolynomial.C ((sL : K⸨X⸩) ^ (-(κ : ℤ))) * LaurentPolynomial.T κ := by
    rw [hp, Polynomial.X_pow_eq_monomial, Polynomial.map_monomial, map_one, tau_monomial, one_mul,
      Units.val_inv_eq_inv_val, sU_val, zpow_neg, zpow_natCast, inv_pow]
  have h1 : (sL : K⸨X⸩) ^ (-(κ : ℤ)) *
      Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) (n + 1) * LaurentPolynomial.T κ) =
      Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) (n + 1) * tau sU p) := by
    rw [hτ, mul_left_comm, Lam_C_mul]
  have h4 : Lam uVF (tau sU (calU sU (n + 1) p)) =
      sL ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K) * CT (Θ * (H κ * (Uz n * (E * LszG γt))))) := by
    rw [hp, calU_lamV h2, Hsum_X_pow,
      show (Θ * (E * (Uz n * H κ * LszG γt)) : ZR K) = Θ * (H κ * (Uz n * (E * LszG γt))) by
        ring]
  have h5 : evU (sU ^ 2) (tau sU (PopG sU (γtR (sL : K⸨X⸩)) (n + 1) p)) =
      ∑ m ∈ range (n + 1), 𝓛 (γt m) * (sL ^ (-((n - m : ℕ) : ℤ)) *
        𝓛 (C (2⁻¹ : K) * CT (Θ * (H κ * (Uz (n - m) * E))))) := by
    rw [evU_tau, PopG, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' := mem_range.1 hm
    rw [Polynomial.eval_mul, Polynomial.eval_C, γtR_eq, sU_val,
      show n + 1 - m = (n - m) + 1 by omega, hp, calU_eval h2, Hsum_X_pow,
      show (Θ * (E * (Uz (n - m) * H κ)) : ZR K) = Θ * (H κ * (Uz (n - m) * E)) by ring]
  have h6 := lemmaP222 sU (isSol2_uVF h2) (n + 1) p
  rw [sU_val] at h6
  rw [frakNwg, sL_Xt k κ 1 ρ hρ1 hρ,
    show (sL : K⸨X⸩) ^ (-(κ : ℤ)) * 𝓛 (Y k κ 1 ρ) *
      Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) (n + 1) * LaurentPolynomial.T κ) *
      𝓛 (Pinv κ) = 𝓛 (Y k κ 1 ρ) * 𝓛 (Pinv κ) * ((sL : K⸨X⸩) ^ (-(κ : ℤ)) *
      Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) (n + 1) * LaurentPolynomial.T κ)) by ring,
    h1, h6, h4, h5, mul_add, mul_sum]
  congr 1
  · simp only [map_mul (HahnSeries.ofPowerSeries ℤ K)]; ring
  · refine sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul (HahnSeries.ofPowerSeries ℤ K)]; ring

/-- `𝔐_ρ[ψ_{n+1}] = Q^{−n/2}·𝔑_{n+1,ρ}[V] + Σ_{m≤n} γ̃_m·Q^{−(n−m)/2}·½·CT[G_{n−m+1,ρ}·E]`. -/
lemma hasSum_frakMtV (h2 : (2 : K) ≠ 0) (k n : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (frakNwg uVF k 1 ρ (psiW ((sL : K⸨X⸩) ^ 2) (n + 1)))
      (sL ^ (-(n : ℤ)) * frakNV k ((n + 1 : ℕ) : ℤ) ρ +
      ∑ m ∈ range (n + 1), 𝓛 (γt m) * sL ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (CT (G k (((n - m : ℕ) : ℤ) + 1) ρ * E))) := by
  have h1 := (hasSum_kappa_U h2 k ρ hρ1 hρ n
    ((isCone_E (K := K)).mul (isCone_LszG γt))).mul_left
    ((sL : K⸨X⸩) ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K)))
  have hm := hasSum_sum (s := range (n + 1)) fun m _ ↦
    (hasSum_kappa_U h2 k ρ hρ1 hρ (n - m) (isCone_E (K := K))).mul_left
      (𝓛 (γt m) * (sL : K⸨X⸩) ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)))
  have hv : (sL : K⸨X⸩) ^ (-(n : ℤ)) * 𝓛 (-C (2⁻¹ : K)) *
      𝓛 (CT (G k ((n : ℤ) + 1) ρ * (E * LszG γt))) =
      sL ^ (-(n : ℤ)) * frakNV k ((n + 1 : ℕ) : ℤ) ρ := by
    rw [(lemmaP137V_i h2 k _ ρ hρ1 hρ).2.2, Nat.cast_succ,
      show (E * G k ((n : ℤ) + 1) ρ * LszG γt : ZR K) = G k ((n : ℤ) + 1) ρ * (E * LszG γt) by
        ring,
      map_mul (HahnSeries.ofPowerSeries ℤ K) (-C (2⁻¹ : K))]
    ring
  rw [← hv, show frakNwg uVF k 1 ρ (psiW ((sL : K⸨X⸩) ^ 2) (n + 1)) = _ from
    funext (frakMtV_eq h2 k n ρ hρ1 hρ)]
  exact h1.add hm

/-! ## Theorem 214 -/

/-- **Theorem 214** (v202), the collapsed form: for `k ≥ 1`, `1 ≤ ℓ ≤ k`, `1 ≤ r ≤ k + 1`,
`Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −½·𝒩⁻_{(2k+2−2r, β)} + γ̃_{r−ℓ}` with the lattice values `V`. -/
theorem theorem214_rows (h2 : (2 : K) ≠ 0) (k ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hr1 : 1 ≤ r)
    (hr : r ≤ k + 1) :
    ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * ∑' κ, frakNwg uVF k 1 ρ (psiW ((sL : K⸨X⸩) ^ 2) r) κ =
      -𝓛 (C (2⁻¹ : K) * NminusS k (2 * k + 2 - 2 * r) (2 * k + 1 - 2 * ℓ)) + 𝓛 (γt (r - ℓ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hM : ∀ ρ ∈ Icc 1 k, ∑' κ, frakNwg uVF k 1 (ρ : ℤ) (psiW ((sL : K⸨X⸩) ^ 2) (n + 1)) κ =
      _ := fun ρ hρ ↦
    (hasSum_frakMtV h2 k n ρ (by exact_mod_cast (mem_Icc.1 hρ).1)
      (by exact_mod_cast (mem_Icc.1 hρ).2)).tsum_eq
  rw [sum_congr rfl fun ρ hρ ↦ by rw [hM ρ hρ]]
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  have hP1 : ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(n : ℤ)) *
      frakNV k ((n + 1 : ℕ) : ℤ) ρ) =
      -𝓛 (C (2⁻¹ : K) * NminusS k (2 * k + 2 - 2 * ((n + 1 : ℕ) : ℤ)) (2 * k + 1 - 2 * ℓ)) := by
    rw [show ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * ((sL : K⸨X⸩) ^ (-(n : ℤ)) *
      frakNV k ((n + 1 : ℕ) : ℤ) ρ) = (sL : K⸨X⸩) ^ (-(n : ℤ)) *
        ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNV k ((n + 1 : ℕ) : ℤ) ρ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      theorem208_rows h2 k ℓ (n + 1) hℓ1 hℓ hr1 hr, Nat.add_sub_cancel]
    simp only [map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero n sL_ne_zero]
  have hP2 : ∀ m ∈ range (n + 1), ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) *
      (𝓛 (γt m) * sL ^ (-((n - m : ℕ) : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (CT (G k (((n - m : ℕ) : ℤ) + 1) ρ * E))) =
      if m = n + 1 - ℓ then 𝓛 (γt (n + 1 - ℓ)) else 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      split_ifs with h
      · rw [← h, γt_zero]; simp
      · simp [γt_zero]
    set c := n - m with hc
    have hs : ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * 𝓛 (CT (G k ((c : ℤ) + 1) ρ * E)) =
        𝓛 (bβ k ℓ c - bβ k ℓ (-(c : ℤ) - 2)) := by
      rw [show ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * 𝓛 (CT (G k ((c : ℤ) + 1) ρ * E)) =
          𝓛 (CT (E * ∑ ρ ∈ Icc 1 k, ι (Cm k ℓ ρ) * G k ((c : ℤ) + 1) ρ)) by
        rw [mul_sum, map_sum, map_sum]
        refine sum_congr rfl fun ρ _ ↦ ?_
        rw [show (E * (ι (Cm k ℓ ρ) * G k ((c : ℤ) + 1) ρ) : ZR K) =
          ι (Cm k ℓ ρ) * (G k ((c : ℤ) + 1) ρ * E) by ring, CT_ι_mul,
          map_mul (HahnSeries.ofPowerSeries ℤ K)],
        (lemmaP136 (K := K) k ℓ hℓ1 hℓ).2.2, sub_mul, map_sub, mul_comm (z _), mul_comm (z _),
        CT_Bβ_z, CT_Bβ_z, show (c : ℤ) + 1 - 1 = c by ring,
        show -((c : ℤ) + 1) - 1 = -(c : ℤ) - 2 by ring]
    rw [show ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * (𝓛 (γt m) * sL ^ (-(c : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        𝓛 (CT (G k ((c : ℤ) + 1) ρ * E))) = 𝓛 (γt m) * sL ^ (-(c : ℤ)) * 𝓛 (C (2⁻¹ : K)) *
        ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * 𝓛 (CT (G k ((c : ℤ) + 1) ρ * E)) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      hs, bβ_small k ℓ hℓ1 hℓ c (by omega)]
    by_cases h : c + 1 = ℓ
    · have hm2 : m = n + 1 - ℓ := by omega
      have hl : ℓ - 1 = c := by omega
      simp only [h, hm2, ↓reduceIte, hl]
      have h2' : (C (2⁻¹ : K) : K⟦X⟧) * 2 = 1 := by
        rw [show (2 : K⟦X⟧) = C (2 : K) from (map_ofNat C 2).symm, ← map_mul,
          inv_mul_cancel₀ h2, map_one]
      have hs' : (sL : K⸨X⸩) ^ (-(c : ℤ)) * 𝓛 (X ^ c) = 1 := by
        rw [map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, zpow_neg, zpow_natCast,
          inv_mul_cancel₀ (pow_ne_zero _ sL_ne_zero)]
      rw [← hm2]
      calc 𝓛 (γt m) * sL ^ (-(c : ℤ)) * 𝓛 (C (2⁻¹ : K)) * 𝓛 (2 * X ^ c)
          = 𝓛 (γt m) * 𝓛 (C (2⁻¹ : K) * 2) * (sL ^ (-(c : ℤ)) * 𝓛 (X ^ c)) := by
            rw [map_mul (HahnSeries.ofPowerSeries ℤ K) 2, map_mul (HahnSeries.ofPowerSeries ℤ K)]
            ring
        _ = 𝓛 (γt m) := by rw [h2', hs', map_one, mul_one, mul_one]
    · have hm2 : m ≠ n + 1 - ℓ := by omega
      simp [h, hm2]
  rw [sum_congr rfl hP2, sum_ite_eq', hP1]
  simp only [mem_range, show n + 1 - ℓ < n + 1 by omega, ↓reduceIte]

/-- `rule(B²_r(k, ℓ))` (v202), `k = K' + 2`: the rule of `B_α` with the weight `ψ̃_r` and the
lattice values `V_j` of the second family on all of `ℤ`. -/
noncomputable def ruleB2 (K' ℓ r : ℕ) : K⸨X⸩ := ruleBg uVF K' ℓ (psiW ((sL : K⸨X⸩) ^ 2) r)

/-- **Theorem 214** (v202) for `k ≥ 2`: for `1 ≤ ℓ ≤ k`, `1 ≤ r ≤ k + 1`, `β = 2k + 1 − 2ℓ`,
`rule(B²_r(k, ℓ)) = −½·𝒩⁻_{(2k+2−2r, β)} + γ̃_{r−ℓ}`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `k = K' + 2`. `rule(B²_r)` is `ruleB2`:
the tuple sums of v101 (`Rule.lean`) with the weight `ψ̃_r` (`psiW`, Lemma P223 of v203) and the
lattice values `V_j` (`uVF`: `V_{−κ} = ½Q^κ𝒜_{−κ}`, and for `j > 0` the relation `(R₂)` read
backwards; `(R₂)` holds on all of `ℤ`, `isSol2_uVF`). This identification of the rule of the
series `B²_r` of v202 with the rule of `B_α` with the weight `ψ̃_r` is the one of v202 §0, as in
v105; it is not derived from the series. `𝒩⁻` is `NminusS`, `γ̃` is `γt`. The collapse of
Corollary 21 of v144 is `ruleBg_collapse`, Lemma P222 is `lemmaP222`, the row sums are
Theorem 208 (`theorem208_rows`) with Theorem 211; `r = 1` is the first statement of Corollary 63
with the `V_j` of positive index read too.

[formalises: v202 Theorem 214 (k ≥ 2)] -/
theorem theorem214 (h2 : (2 : K) ≠ 0) (K' ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2)
    (hr1 : 1 ≤ r) (hr : r ≤ K' + 3) :
    ruleB2 K' ℓ r = -𝓛 (C (2⁻¹ : K) * NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 2 - 2 * r)
      (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) + 𝓛 (γt (r - ℓ)) := by
  have hI : Icc (1 : ℤ) ((K' : ℤ) + 2) = Icc (1 : ℤ) ((K' + 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [ruleB2, ruleBg_collapse v_uVF_le_one v_uVF_le K' ℓ hℓ1 hℓ (m29a K' ℓ hℓ1 hℓ), hI,
    sum_Icc_int]
  exact theorem214_rows h2 (K' + 2) ℓ r hℓ1 hℓ hr1 (by omega)

/-- **Theorem 214** (v202) at `k = 1` (`ℓ = 1`, `β = 1`, `(p, P) = (4, 3)`): the rule of `B²[w]`
is `Λ[w̃]` (v196 §4, there are no tuples), and `rule(B²_1) = V₀ = −½·𝒩⁻_{(2,1)}`,
`rule(B²_2) = (1 + Q)V₁ = Q⁻¹V₋₁ + 1 = −½·𝒩⁻_{(0,1)} + γ̃₁`.

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `Λ` with the lattice values `uVF`,
the weights `psiW`; `𝒩⁻` is `NminusS 1`. From Corollary 63 at `k = 1` (`corollary63_one`) and
`(R₂)` at `e = −1`.

[formalises: v202 Theorem 214 (k = 1)] -/
theorem theorem214_one (h2 : (2 : K) ≠ 0) :
    Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) 1) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) + 𝓛 (γt 0) ∧
    Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) 2) = -𝓛 (C (2⁻¹ : K) * NminusS 1 0 1) + 𝓛 (γt 1) := by
  obtain ⟨c1, c2⟩ := corollary63_one (K := K) h2
  have hT0 : (1 : LaurentPolynomial K⸨X⸩) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by
    rw [map_one, LaurentPolynomial.T_zero, one_mul]
  refine ⟨?_, ?_⟩
  · rw [psiW_one, hT0, Lam_CT, one_mul, show -(0 : ℤ) = -((0 : ℕ) : ℤ) by simp, uVF_neg, c1,
      γt_zero, map_zero, add_zero]
  · have hv := isSol2_uVF (K := K) h2 (-1)
    rw [sU_val, show -(-1 : ℤ) - 2 = -((1 : ℕ) : ℤ) by norm_num, uVF_neg,
      show (-1 : ℤ) + 2 = 1 by norm_num, zpow_one, show -(-1 : ℤ) = 1 by norm_num] at hv
    have hp : psiW ((sL : K⸨X⸩) ^ 2) 2 =
        LaurentPolynomial.C (1 + (sL : K⸨X⸩) ^ 2) * LaurentPolynomial.T (-1) := by
      rw [psiW, sum_range_succ, sum_range_one, cψ_eq_zero _ 2 1 (by norm_num), map_zero,
        zero_mul, add_zero, show cψ ((sL : K⸨X⸩) ^ 2) 2 0 = Pm ((sL : K⸨X⸩) ^ 2) 1 from
          cψ_zero_right _ 1]
      simp [Pm]
    rw [hp, Lam_CT, show -(-1 : ℤ) = 1 by norm_num, γt_succ, γt_zero, mul_zero, add_zero,
      map_one]
    have hQ : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero 2 sL_ne_zero
    have hC : (2 : K⸨X⸩) * 𝓛 (C (2⁻¹ : K)) = 1 := by
      rw [← map_ofNat 𝓛 2, ← map_mul, two_mul_C_inv h2, map_one]
    have hL : ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) = (1 + (sL : K⸨X⸩) ^ 2) * uVF 1 - 1 := by
      have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
      rw [hv]; field_simp; ring
    rw [map_mul, ← c2]
    linear_combination -hL - ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) * hC

/-- **Theorem 214** (v202): for every `k ≥ 1`, `1 ≤ ℓ ≤ k` and `1 ≤ r ≤ k + 1`,
`rule(B²_r(k, ℓ)) = −½·𝒩⁻_{(2k+2−2r, β)} + γ̃_{r−ℓ}`, `β = 2k + 1 − 2ℓ`.

Scope: as the parts: `theorem214_one` (`k = 1`, the rule `Λ[ψ̃_r]`) and `theorem214`
(`k = K' + 2 ≥ 2`, the rule `ruleB2`); `K` a field with `2 ≠ 0`, `Q = s²`, in `K((s))`.

[formalises: v202 Theorem 214] -/
theorem theorem214_whole (h2 : (2 : K) ≠ 0) :
    (Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) 1) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) + 𝓛 (γt 0) ∧
      Lam uVF (psiW ((sL : K⸨X⸩) ^ 2) 2) = -𝓛 (C (2⁻¹ : K) * NminusS 1 0 1) + 𝓛 (γt 1)) ∧
    ∀ K' ℓ r : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 → 1 ≤ r → r ≤ K' + 3 →
      ruleB2 K' ℓ r = -𝓛 (C (2⁻¹ : K) * NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 2 - 2 * r)
        (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) + 𝓛 (γt (r - ℓ)) :=
  ⟨theorem214_one h2, fun K' ℓ r h1 h hr1 hr ↦ theorem214 h2 K' ℓ r h1 h hr1 hr⟩

end MockTheta.V152
