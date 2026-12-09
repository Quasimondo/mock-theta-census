module

public import MockTheta.RuleGroup
import Mathlib.Tactic

/-!
# Theorem 141 (c) of v145, for the rules of `B_α`: the collapse given Observation M29 (a)

With `T_ℓ[s, κ]` the coefficients of the grouped rule (`Tgen`, `MockTheta.RuleGroup`), Observation
M29 (a) of v143 says

  `(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_ρ Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ)`,
  `E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4`

(`M29a`; proved for every `k` in v146, Theorem 143, not formalised). Given it, the rule of `B_α`
with any weight `W` is `Σ_ρ A_{ℓ,ρ}·𝔐_ρ[W]` with `A_{ℓ,ρ} = Σ_s (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}
·X_s(ℓ, ρ)/(Q)_s` (`ruleB_collapse`); by Lemma P117 of v143, `A_{ℓ,ρ} = C_{ℓ,ρ}`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## `X_L(r, ρ)` at `Q` -/

/-- `X_L(r, ρ)`: the finitized character of `M(k, k+1)` (v143), at `Q`, in `K((s))`; the sum is
written over `|j| ≤ L + |r| + |ρ|` as for `Xt` (the other terms vanish). -/
noncomputable def Xq (k L : ℕ) (r ρ : ℤ) : K⸨X⸩ :=
  ∑ j ∈ win (L + r.natAbs + ρ.natAbs),
    (Qt ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) * gbq Qt L (ρ - r - 2 * (k + 1) * j)
      - Qt ^ ((k * j + r) * ((k + 1) * j + ρ)) * gbq Qt L (-ρ - r - 2 * (k + 1) * j))

lemma v_Qt_zpow_le_one {n : ℤ} (hn : 0 ≤ n) : Valued.v ((Qt : K⸨X⸩) ^ n) ≤ 1 := by
  rw [Qt_eq, ← zpow_mul, v_sL_zpow, ← exp_zero, exp_le_exp]; omega

lemma v_gbq_Qt (L : ℕ) (t : ℤ) : Valued.v (gbq (Qt : K⸨X⸩) L t) ≤ 1 := by
  rw [← map_gb]; exact v_coe_le_one _

/-- `X_L(r, ρ) ∈ ℤ[Q]` for `1 ≤ r, ρ ≤ k` (Lemma P119 (b) of v145): order `≥ 0`. -/
lemma v_Xq_le_one (k L : ℕ) (r ρ : ℤ) (hr1 : 1 ≤ r) (hr : r ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Valued.v (Xq (K := K) k L r ρ) ≤ 1 := by
  refine Valuation.map_sum_le _ fun j _ ↦ Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine mul_le_one' (v_Qt_zpow_le_one ?_) (v_gbq_Qt _ _)
    have hk0 : (0 : ℤ) ≤ k := by positivity
    rcases lt_trichotomy j 0 with h | rfl | h
    · refine mul_nonneg_of_nonpos_of_nonpos h.le ?_
      nlinarith [mul_nonneg (mul_nonneg hk0 (by linarith : (0 : ℤ) ≤ k + 1))
        (by linarith : (0 : ℤ) ≤ -j - 1), mul_nonneg (by linarith : (0 : ℤ) ≤ k + 1)
        (by linarith : (0 : ℤ) ≤ k - r), mul_nonneg hk0 (by linarith : (0 : ℤ) ≤ ρ - 1)]
    · simp
    · refine mul_nonneg h.le ?_
      nlinarith [mul_nonneg (mul_nonneg hk0 (by linarith : (0 : ℤ) ≤ k + 1))
        (by linarith : (0 : ℤ) ≤ j - 1), mul_nonneg (by linarith : (0 : ℤ) ≤ k + 1)
        (by linarith : (0 : ℤ) ≤ r - 1), mul_nonneg hk0 (by linarith : (0 : ℤ) ≤ k - ρ)]
  · rw [map_mul]
    refine mul_le_one' (v_Qt_zpow_le_one ?_) (v_gbq_Qt _ _)
    rcases le_or_gt 0 j with h | h
    · exact mul_nonneg (by nlinarith) (by nlinarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)

/-! ## Parity -/

lemma gbq_eq_zero_of_not_dvd {R : Type*} [CommSemiring R] (q : R) (κ : ℕ) (t : ℤ)
    (h : ¬ (2 : ℤ) ∣ κ + t) : gbq q κ t = 0 := by
  rw [gbq, ite_eq_right_iff]
  exact fun h' ↦ absurd (Int.dvd_of_emod_eq_zero h'.1) h

/-- `X̃_κ(1, ρ) = 0` unless `κ ≡ ρ + 1 mod 2`. -/
lemma Xt_eq_zero_of_not_dvd (k κ : ℕ) (ρ : ℤ) (h : ¬ (2 : ℤ) ∣ κ + ρ - 1) :
    Xt (K := K) k κ 1 ρ = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [gbq_eq_zero_of_not_dvd _ _ _ fun h' ↦ h ?_, gbq_eq_zero_of_not_dvd _ _ _ fun h' ↦ h ?_]
  · ring
  · have : (κ : ℤ) + ρ - 1 = (κ + (-ρ - 1 - 2 * (k + 1) * j)) + 2 * (ρ + (k + 1) * j) := by ring
    rw [this]; exact dvd_add h' (dvd_mul_right _ _)
  · have : (κ : ℤ) + ρ - 1 = (κ + (ρ - 1 - 2 * (k + 1) * j)) + 2 * ((k + 1) * j) := by ring
    rw [this]; exact dvd_add h' (dvd_mul_right _ _)

/-- The exponent `E₁` splits into the parts in `s` and in `κ` wherever `X̃_κ(1, ρ) ≠ 0`. -/
lemma sL_E₁_Xt (k κ : ℕ) (a ρ : ℤ) :
    (sL : K⸨X⸩) ^ ((a + ((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2)) / 2) * Xt k κ 1 ρ =
      sL ^ (a / 2) * sL ^ (((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) / 2) * Xt k κ 1 ρ := by
  by_cases hd : (2 : ℤ) ∣ κ + ρ - 1
  · obtain ⟨w, hw⟩ := hd
    have hb : (2 : ℤ) ∣ (κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2 :=
      ⟨w * (κ - ρ + 1) - κ, by linear_combination (κ - ρ + 1 : ℤ) * hw⟩
    rw [← zpow_add₀ sL_ne_zero, ← Int.add_ediv_of_dvd_right hb]
  · rw [Xt_eq_zero_of_not_dvd k κ ρ hd, mul_zero, mul_zero]

/-! ## The collapse -/

variable (K) in
/-- **Observation M29 (a)** (v143) for `k = K + 2` and `ℓ`, in the form of the text:
`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k} Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ)` for all `s, κ ≥ 0`
(the terms with `ρ ≢ κ + 1 mod 2` vanish). -/
def M29a (K' ℓ : ℕ) : Prop :=
  ∀ s κ : ℕ, (-1 : K⸨X⸩) ^ s * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
      Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ =
    ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      sL ^ (((s : ℤ) ^ 2 + (κ : ℤ) ^ 2 - 2 * κ + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ)) / 2) *
        Xq (K' + 2) s ℓ ρ * Xt (K' + 2) κ 1 ρ

/-- The terms of the coefficient
`A_{ℓ,ρ} = Σ_s (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s`. -/
noncomputable def alphaS (k ℓ : ℕ) (ρ : ℤ) (s : ℕ) : K⸨X⸩ :=
  (-1) ^ s * 𝓛 (Pinv s) *
    sL ^ (((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) / 2) * Xq k s ℓ ρ

/-- `A_{ℓ,ρ}`; it is `C_{ℓ,ρ}` by Lemma P117 of v143. -/
noncomputable def Aco (k ℓ : ℕ) (ρ : ℤ) : K⸨X⸩ := ∑' s, alphaS k ℓ ρ s

lemma summable_alphaS (k ℓ : ℕ) (ρ : ℤ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ k) : Summable (alphaS (K := K) k ℓ ρ) := by
  set A : ℤ := ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2
  refine LaurentSeries.summable_of_valuation_le (|A| + 1) fun s ↦ ?_
  have hX := v_Xq_le_one (K := K) k s ℓ ρ (by exact_mod_cast hℓ1) (by exact_mod_cast hℓ) hρ1 hρ
  rw [alphaS, map_mul, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    v_sL_zpow]
  calc _ ≤ 1 * exp (-(((s : ℤ) ^ 2 + A) / 2)) * 1 :=
        mul_le_mul' (mul_le_mul' (v_coe_le_one _) (le_of_eq (by rw [add_assoc]))) hX
    _ ≤ _ := by
      rw [one_mul, mul_one, exp_le_exp]
      have hS : (s : ℤ) ^ 2 ≥ 2 * s - 1 := by nlinarith [sq_nonneg ((s : ℤ) - 1)]
      have h1 := le_abs_self A
      have h2 := neg_abs_le A
      generalize (s : ℤ) ^ 2 = S at hS
      generalize |A| = B at h1 h2
      omega

/-- The term of `rule(B_α)` of index `(s, κ)` is the bilinear form `Σ_ρ α_ρ(s)·β_ρ(κ)`, given
M29 (a), with `β_ρ(κ)` the term `κ` of `𝔐_ρ[W] = 𝔑_{1,ρ}[W]`. -/
lemma Tgen_mul_eq (K' ℓ : ℕ) (h29 : M29a K K' ℓ) (W : LaurentPolynomial K⸨X⸩) (s κ : ℕ) :
    Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ * Lam uZ (W * LaurentPolynomial.T (κ : ℤ)) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), alphaS (K' + 2) ℓ ρ s * frakNwt (K' + 2) 1 ρ W κ := by
  have hP : ∀ n : ℕ, 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_n) * 𝓛 (Pinv n) = 1 := fun n ↦ by
    rw [← map_mul, poch_mul_Pinv, map_one]
  have hT : Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ = (-1) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) *
      ((-1 : K⸨X⸩) ^ s * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ) := by
    have h1 : ((-1 : K⸨X⸩) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    calc _ = ((-1 : K⸨X⸩) ^ s) ^ 2 * (𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_s) * 𝓛 (Pinv s)) *
          (𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) * 𝓛 (Pinv κ)) * Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ := by
          rw [hP, hP, h1]; ring
      _ = _ := by ring
  rw [hT, h29 s κ, mul_sum, sum_mul]
  refine sum_congr rfl fun ρ _ ↦ ?_
  have key := sL_E₁_Xt (K := K) (K' + 2) κ
    ((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) ρ
  rw [show (s : ℤ) ^ 2 + (κ : ℤ) ^ 2 - 2 * κ + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) =
    (s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2 +
      ((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2) by ring]
  calc _ = (-1) ^ s * 𝓛 (Pinv s) * 𝓛 (Pinv κ) * Xq (K' + 2) s ℓ ρ *
        Lam uZ (W * LaurentPolynomial.T (κ : ℤ)) *
        ((sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2 +
          ((κ : ℤ) ^ 2 - 2 * κ - (ρ - 1) ^ 2)) / 2) * Xt (K' + 2) κ 1 ρ) := by ring
    _ = _ := by rw [key, alphaS, frakNwt]; ring

/-- The collapse of `rule(B_α)` given Observation M29 (a) (Theorem 141 (c) of v145, first half, with
`A_{ℓ,ρ}` in place of `C_{ℓ,ρ}`): `rule = Σ_ρ A_{ℓ,ρ}·𝔐_ρ[W]` for every weight `W`, with
`𝔐_ρ[W] = 𝔑_{1,ρ}[W] = Σ_κ frakNwt k 1 ρ W κ`. -/
theorem ruleB_collapse (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) (h29 : M29a K K' ℓ)
    (W : LaurentPolynomial K⸨X⸩) :
    ruleB K' ℓ W =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K' + 2) ℓ ρ * ∑' κ, frakNwt (K' + 2) 1 ρ W κ := by
  set f := fun q : ℤ × ℤ ↦
    Tgen (K := K) ℓ 0 K' (q.1 + q.2) q.2 * Lam uZ (W * LaurentPolynomial.T q.2) with hf_def
  set g : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ)) with hg_def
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
  have hN := (hg.hasSum_iff hf).2 (ruleB_group (K := K) K' ℓ W)
  have hR : HasSum (fun p : ℕ × ℕ ↦ ∑ ρ ∈ Icc (1 : ℤ) (K' + 2),
      alphaS (K' + 2) ℓ ρ p.1 * frakNwt (K' + 2) 1 ρ W p.2)
      (∑ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K' + 2) ℓ ρ * ∑' κ, frakNwt (K' + 2) 1 ρ W κ) :=
    hasSum_sum fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
      exact (summable_alphaS (K := K) _ ℓ ρ hℓ1 hℓ h1
        (by push_cast; omega)).hasSum.mul_of_nonarchimedean
        (summable_frakNwt _ 1 ρ (by omega) (by push_cast; omega) W).hasSum
  refine hN.unique ?_
  convert hR using 1
  funext p
  exact Tgen_mul_eq K' ℓ h29 W p.1 p.2

/-- The case `W = ψ̃_r` of `ruleB_collapse`: `rule(B_α) = Σ_ρ A_{ℓ,ρ}·𝔐_ρ[ψ_r]`, given M29 (a). -/
theorem ruleB_collapse_psi (K' ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) (h29 : M29a K K' ℓ) :
    ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K' + 2) ℓ ρ * frakM (K' + 2) r ρ := by
  rw [ruleB_collapse K' ℓ hℓ1 hℓ h29]
  refine sum_congr rfl fun ρ _ ↦ ?_
  rw [frakM]
  rfl

end MockTheta.V152
