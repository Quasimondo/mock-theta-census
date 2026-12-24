module

public import MockTheta.RuleGroup
public import MockTheta.Durfee
public import MockTheta.LemmaP136
import Mathlib.Tactic

/-!
# Theorem 141 (c) of v145, for the rules of `B_α`: the collapse given Observation M29 (a)

With `T_ℓ[s, κ]` the coefficients of the grouped rule (`Tgen`, `MockTheta.RuleGroup`), Observation
M29 (a) of v143 says

  `(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_ρ Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ)`,
  `E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4`

(`M29a`; proved for every `k` in v146, Theorem 143, formalised as `m29a` in `M29.lean`). Given
it, the rule of `B_α` with any weight `W` is `Σ_ρ A_{ℓ,ρ}·𝔐_ρ[W]` with
`A_{ℓ,ρ} = Σ_s (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}·X_s(ℓ, ρ)/(Q)_s` (`ruleB_collapse`); by
Lemma P117 of v143, `A_{ℓ,ρ} = C_{ℓ,ρ}` (`lemmaP117`,
from the Durfee rectangle identity `cauchyQ`). Together: `theorem141_c_B`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## `X_L(r, ρ)` at `Q` -/

/-- The term `j` of `X_L(r, ρ)`. -/
noncomputable def xT (k L : ℕ) (r ρ j : ℤ) : K⸨X⸩ :=
  Qt ^ (j * (k * (k + 1) * j + (k + 1) * r - k * ρ)) * gbq Qt L (ρ - r - 2 * (k + 1) * j)
    - Qt ^ ((k * j + r) * ((k + 1) * j + ρ)) * gbq Qt L (-ρ - r - 2 * (k + 1) * j)

/-- `X_L(r, ρ)`: the finitized character of `M(k, k+1)` (v143), at `Q`, in `K((s))`; the sum is
written over `|j| ≤ L + |r| + |ρ|` as for `Xt` (the other terms vanish). -/
noncomputable def Xq (k L : ℕ) (r ρ : ℤ) : K⸨X⸩ :=
  ∑ j ∈ win (L + r.natAbs + ρ.natAbs), xT k L r ρ j

lemma v_Qt_zpow_le_one {n : ℤ} (hn : 0 ≤ n) : Valued.v ((Qt : K⸨X⸩) ^ n) ≤ 1 := by
  rw [Qt_eq, ← zpow_mul, v_sL_zpow, ← exp_zero, exp_le_exp]; omega

lemma v_gbq_Qt (L : ℕ) (t : ℤ) : Valued.v (gbq (Qt : K⸨X⸩) L t) ≤ 1 := by
  rw [← map_gb]; exact v_coe_le_one _

lemma xa_nonneg (k : ℕ) (r ρ j : ℤ) (hr1 : 1 ≤ r) (hr : r ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    0 ≤ j * (k * (k + 1) * j + (k + 1) * r - k * ρ) := by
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

lemma xb_nonneg (k : ℕ) (r ρ j : ℤ) (hr1 : 1 ≤ r) (hr : r ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    0 ≤ (k * j + r) * ((k + 1) * j + ρ) := by
  rcases le_or_gt 0 j with h | h
  · exact mul_nonneg (by nlinarith) (by nlinarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)

lemma v_xT_le_one (k L : ℕ) (r ρ j : ℤ) (hr1 : 1 ≤ r) (hr : r ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Valued.v (xT (K := K) k L r ρ j) ≤ 1 := by
  refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul]
  · exact mul_le_one' (v_Qt_zpow_le_one (xa_nonneg k r ρ j hr1 hr hρ1 hρ)) (v_gbq_Qt _ _)
  · exact mul_le_one' (v_Qt_zpow_le_one (xb_nonneg k r ρ j hr1 hr hρ1 hρ)) (v_gbq_Qt _ _)

/-- `X_L(r, ρ) ∈ ℤ[Q]` for `1 ≤ r, ρ ≤ k` (Lemma P119 (b) of v145): order `≥ 0`. -/
lemma v_Xq_le_one (k L : ℕ) (r ρ : ℤ) (hr1 : 1 ≤ r) (hr : r ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Valued.v (Xq (K := K) k L r ρ) ≤ 1 :=
  Valuation.map_sum_le _ fun j _ ↦ v_xT_le_one k L r ρ j hr1 hr hρ1 hρ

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

/-! ## Observation M29 (a) and the coefficients `A_{ℓ,ρ}` -/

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

/-! ## Lemma P117 of v143: `A_{ℓ,ρ} = C_{ℓ,ρ}`

`A_{ℓ,ρ}` is a double sum over `s ≥ 0` and `j ∈ ℤ` (`dF`). Summed over `s` first, each column is
Cauchy's summation (`cauchyQ`, the Durfee rectangles) for `|t| = |ρ ∓ ℓ − 2(k+1)j|`; the columns
are then the terms of `N^{(k)}(ρ, 2ℓ)` (`e1` at `−j`, `e2` at `j`). -/

lemma continuous_coe : Continuous (𝓛 : K⟦X⟧ → K⸨X⸩) := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  have h := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (nhds a) a).1
    tendsto_id
  simp only [id] at h
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [(Filter.eventually_all_finset (range D.toNat)).2 fun m _ ↦ h m] with f hf
  rw [← map_sub]
  have hv := (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K (f - a)
    (d := D.toNat)).2 fun m hm ↦ by rw [map_sub, hf m (mem_range.2 hm), sub_self]
  refine hv.trans (WithZero.exp_le_exp.2 ?_)
  omega

lemma isBase_Qt : V73.IsBase (Qt : K⸨X⸩) 2 := ⟨by norm_num, by rw [Qt_eq, v_sL_zpow]⟩

lemma map_poch (n : ℕ) : 𝓛 (((X : K⟦X⟧) ^ 2; X ^ 2)_n) = ((Qt : K⸨X⸩); Qt)_n := by
  rw [map_qPochhammer]; rfl

lemma map_Pinv (n : ℕ) : 𝓛 (Pinv n) = (((Qt : K⸨X⸩); Qt)_n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_poch, ← map_mul, poch_mul_Pinv, map_one]

lemma map_Qinf_inv : 𝓛 ((Qinf : K⟦X⟧)⁻¹) = (((Qt : K⸨X⸩); Qt)_∞)⁻¹ := by
  have hQ : 𝓛 (Qinf : K⟦X⟧) = ((Qt : K⸨X⸩); Qt)_∞ :=
    map_qPochhammerInf_of_isTopologicallyNilpotent _ continuous_coe isTopNil_X2 isTopNil_X2
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hQ, ← map_mul, Qinf_mul_inv, map_one]

/-- The Durfee sum: `Σ_s (−1)ˢQ^{(s²−t²)/4}[s; (s+t)/2]/(Q)_s = (−1)ᵗ/(Q)∞`. -/
lemma hasSum_inner (t : ℤ) :
    HasSum (fun s : ℕ ↦ (-1 : K⸨X⸩) ^ s * 𝓛 (Pinv s) * sL ^ (((s : ℤ) ^ 2 - t ^ 2) / 2) *
      gbq Qt s t) ((t.negOnePow : K⸨X⸩) * 𝓛 ((Qinf : K⟦X⟧)⁻¹)) := by
  set N := t.natAbs with hN
  have hB := isBase_Qt (K := K)
  have hNt : |t| = (N : ℤ) := Int.abs_eq_natAbs t
  have hg : Function.Injective (fun n : ℕ ↦ 2 * n + N) := fun a b h ↦ by simp at h; omega
  have hf : ∀ s ∉ Set.range (fun n : ℕ ↦ 2 * n + N), (-1 : K⸨X⸩) ^ s * 𝓛 (Pinv s) *
      sL ^ (((s : ℤ) ^ 2 - t ^ 2) / 2) * gbq Qt s t = 0 := by
    intro s hs
    have : gbq (Qt : K⸨X⸩) s t = 0 := by
      rw [gbq, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      rw [hNt] at h2
      have := Int.natAbs_eq t
      exact absurd ⟨(s - N) / 2, show 2 * ((s - N) / 2) + N = s by omega⟩ hs
    rw [this, mul_zero]
  rw [← hg.hasSum_iff hf]
  have h := (cauchyQ hB N).mul_left ((t.negOnePow : K⸨X⸩))
  rw [map_Qinf_inv, ← one_div]
  convert h using 1
  funext n
  simp only [Function.comp_apply]
  have hs : (-1 : K⸨X⸩) ^ (2 * n + N) = (t.negOnePow : K⸨X⸩) := by
    rw [← Int.negOnePow_abs, hNt, Int.cast_negOnePow_natCast, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have hE : (((2 * n + N : ℕ) : ℤ) ^ 2 - t ^ 2) / 2 = 2 * ((n ^ 2 + n * N : ℕ) : ℤ) := by
    rw [show ((2 * n + N : ℕ) : ℤ) ^ 2 - t ^ 2 = 2 * (2 * ((n ^ 2 + n * N : ℕ) : ℤ)) by
      rw [← Int.natAbs_sq t, ← hN]; push_cast; ring, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hQ : (sL : K⸨X⸩) ^ (2 * ((n ^ 2 + n * N : ℕ) : ℤ)) = Qt ^ (n ^ 2 + n * N) := by
    rw [Qt_eq, ← zpow_natCast, ← zpow_mul]
  obtain ⟨a, ha, hab, hq⟩ : ∃ a, a ≤ 2 * n + N ∧
      ((a = n + N ∧ 2 * n + N - a = n) ∨ (a = n ∧ 2 * n + N - a = n + N)) ∧
      gbq (Qt : K⸨X⸩) (2 * n + N) t = qChoose Qt (2 * n + N) a := by
    have hc : (((2 * n + N : ℕ) : ℤ) + t) % 2 = 0 ∧ |t| ≤ ((2 * n + N : ℕ) : ℤ) := by
      constructor <;> push_cast <;> omega
    rw [gbq, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    rcases le_or_gt 0 t with ht | ht
    · refine ⟨n + N, by omega, Or.inl ⟨rfl, by omega⟩, ?_⟩
      rw [show (((2 * n + N : ℕ) : ℤ) + t) / 2 = ((n + N : ℕ) : ℤ) by push_cast; omega,
        Int.toNat_natCast]
    · refine ⟨n, by omega, Or.inr ⟨rfl, by omega⟩, ?_⟩
      rw [show (((2 * n + N : ℕ) : ℤ) + t) / 2 = ((n : ℕ) : ℤ) by push_cast; omega,
        Int.toNat_natCast]
  have hP := qChoose_mul_qPochhammer_mul_qPochhammer (q := (Qt : K⸨X⸩)) ha
  have hc : qChoose (Qt : K⸨X⸩) (2 * n + N) a ≠ 0 := fun h ↦
    hB.poch_ne_zero (2 * n + N) (by rw [← hP, h]; ring)
  rw [hs, hE, hQ, hq, map_Pinv, ← hP]
  have h1 := hB.poch_ne_zero n
  have h2 := hB.poch_ne_zero (n + N)
  rcases hab with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ <;> rw [h3] <;> field_simp

/-- `Q^{(s²+c)/4}[s; (s+t)/2] = Q^{(t²+c)/4}·Q^{(s²−t²)/4}[s; (s+t)/2]`. -/
lemma split_sL (s : ℕ) (t c : ℤ) :
    (sL : K⸨X⸩) ^ (((s : ℤ) ^ 2 + c) / 2) * gbq Qt s t =
      sL ^ ((t ^ 2 + c) / 2) * (sL ^ (((s : ℤ) ^ 2 - t ^ 2) / 2) * gbq Qt s t) := by
  by_cases hd : (2 : ℤ) ∣ s + t
  · obtain ⟨w, hw⟩ := hd
    have hB : (2 : ℤ) ∣ (s : ℤ) ^ 2 - t ^ 2 :=
      ⟨w * (s - t), by linear_combination ((s : ℤ) - t) * hw⟩
    rw [← mul_assoc, ← zpow_add₀ sL_ne_zero, ← Int.add_ediv_of_dvd_right hB,
      show t ^ 2 + c + ((s : ℤ) ^ 2 - t ^ 2) = (s : ℤ) ^ 2 + c by ring]
  · rw [gbq_eq_zero_of_not_dvd _ _ _ hd]; ring

/-- The constant `(ℓ − 1)(ℓ + 3 − 2ρ) + (ρ − 1)²` in the exponent of `α_ρ(s)`. -/
def cAl (ℓ : ℕ) (ρ : ℤ) : ℤ := ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2

/-- The double family: `dF (s, j)` is the term `j` of `α_ρ(s)`. -/
noncomputable def dF (k ℓ : ℕ) (ρ : ℤ) (p : ℕ × ℤ) : K⸨X⸩ :=
  (-1) ^ p.1 * 𝓛 (Pinv p.1) *
    sL ^ (((p.1 : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) / 2) * xT k p.1 ℓ ρ p.2

lemma dF_out (k ℓ : ℕ) (ρ : ℤ) (s : ℕ) (j : ℤ) (h : j ∉ win (s + (ℓ : ℤ).natAbs + ρ.natAbs)) :
    dF (K := K) k ℓ ρ (s, j) = 0 := by
  have hj := win_far h
  rw [dF, xT, gbq_out _ _ _ (far_t k s ℓ ρ j hj ρ (Or.inl rfl)),
    gbq_out _ _ _ (far_t k s ℓ ρ j hj (-ρ) (Or.inr rfl))]
  ring

lemma hasSum_dF_row (k ℓ : ℕ) (ρ : ℤ) (s : ℕ) :
    HasSum (fun j ↦ dF (K := K) k ℓ ρ (s, j)) (alphaS k ℓ ρ s) := by
  rw [alphaS, Xq, mul_sum]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦ dF_out k ℓ ρ s j hj

lemma v_dF (k ℓ : ℕ) (ρ : ℤ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k)
    (p : ℕ × ℤ) : Valued.v (dF (K := K) k ℓ ρ p) ≤ exp (-(((p.1 : ℤ) ^ 2 + cAl ℓ ρ) / 2)) := by
  rw [dF, map_mul, map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    v_sL_zpow, cAl, ← add_assoc]
  calc _ ≤ 1 * exp (-(((p.1 : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2) / 2)) * 1 :=
        mul_le_mul' (mul_le_mul' (v_coe_le_one _) le_rfl)
          (v_xT_le_one k _ ℓ ρ _ (by exact_mod_cast hℓ1) (by exact_mod_cast hℓ) hρ1 hρ)
    _ = _ := by rw [one_mul, mul_one]

lemma summable_dF (k ℓ : ℕ) (ρ : ℤ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Summable (dF (K := K) k ℓ ρ) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set M : ℕ := (2 * D + |cAl ℓ ρ|).toNat with hM
  set B : ℕ := M + ℓ + ρ.natAbs with hB
  have hfin : {p : ℕ × ℤ | p.1 < M ∧ |p.2| ≤ B}.Finite := by
    refine ((Set.finite_Iio M).prod (Set.finite_Icc (-(B : ℤ)) B)).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, abs_le] at hp
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simp only [not_and, not_le] at hp
  by_cases hs : M ≤ p.1
  · refine (v_dF k ℓ ρ hℓ1 hℓ hρ1 hρ p).trans (exp_le_exp.2 ?_)
    have hS : (p.1 : ℤ) ≤ (p.1 : ℤ) ^ 2 := by nlinarith
    have h1 := le_abs_self (cAl ℓ ρ)
    have h2 := neg_abs_le (cAl ℓ ρ)
    have h3 : 2 * D + |cAl ℓ ρ| ≤ (M : ℤ) := Int.self_le_toNat _
    have h4 : (M : ℤ) ≤ p.1 := by exact_mod_cast hs
    generalize (p.1 : ℤ) ^ 2 = S at hS ⊢
    generalize |cAl ℓ ρ| = C at h1 h2 h3
    omega
  · obtain ⟨s, j⟩ := p
    have hj := hp (by omega)
    dsimp only at hj
    rw [dF_out k ℓ ρ s j ?_, map_zero]
    · exact zero_le
    simp only [win, mem_Icc, not_and_or, not_le, Int.natAbs_natCast]
    rw [lt_abs] at hj
    have : (ρ.natAbs : ℤ) = ρ := Int.natAbs_of_nonneg (by omega)
    have h5 : |ρ| = ρ := abs_of_nonneg (by omega)
    push_cast at hj ⊢
    omega

lemma hasSum_dF_col (k ℓ : ℕ) (ρ j : ℤ) :
    HasSum (fun s : ℕ ↦ dF (K := K) k ℓ ρ (s, j))
      ((Qt ^ (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ)) *
          sL ^ (((ρ - ℓ - 2 * (k + 1) * j) ^ 2 + cAl ℓ ρ) / 2) *
          ((ρ - ℓ - 2 * (k + 1) * j).negOnePow : K⸨X⸩) -
        Qt ^ ((k * j + ℓ) * ((k + 1) * j + ρ)) *
          sL ^ (((-ρ - ℓ - 2 * (k + 1) * j) ^ 2 + cAl ℓ ρ) / 2) *
          ((-ρ - ℓ - 2 * (k + 1) * j).negOnePow : K⸨X⸩)) * 𝓛 ((Qinf : K⟦X⟧)⁻¹)) := by
  have h := ((hasSum_inner (K := K) (ρ - ℓ - 2 * (k + 1) * j)).mul_left
    (Qt ^ (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ)) *
      sL ^ (((ρ - ℓ - 2 * (k + 1) * j) ^ 2 + cAl ℓ ρ) / 2))).sub
    ((hasSum_inner (K := K) (-ρ - ℓ - 2 * (k + 1) * j)).mul_left
    (Qt ^ ((k * j + ℓ) * ((k + 1) * j + ρ)) *
      sL ^ (((-ρ - ℓ - 2 * (k + 1) * j) ^ 2 + cAl ℓ ρ) / 2)))
  convert h using 1
  · funext s
    have e1 := split_sL (K := K) s (ρ - ℓ - 2 * (k + 1) * j) (cAl ℓ ρ)
    have e2 := split_sL (K := K) s (-ρ - ℓ - 2 * (k + 1) * j) (cAl ℓ ρ)
    simp only [dF, xT]
    rw [show (s : ℤ) ^ 2 + ((ℓ : ℤ) - 1) * (ℓ + 3 - 2 * ρ) + (ρ - 1) ^ 2 =
      (s : ℤ) ^ 2 + cAl ℓ ρ by rw [cAl]; ring]
    linear_combination ((-1 : K⸨X⸩) ^ s * 𝓛 (Pinv s) *
      Qt ^ (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ))) * e1 -
      ((-1 : K⸨X⸩) ^ s * 𝓛 (Pinv s) * Qt ^ ((k * j + ℓ) * ((k + 1) * j + ρ))) * e2
  · ring

lemma coeX_pow (n : ℕ) : 𝓛 ((X : K⟦X⟧) ^ n) = sL ^ (n : ℤ) := by
  rw [zpow_natCast, map_pow]; rfl

lemma col1_eq (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (j : ℤ) :
    (Qt : K⸨X⸩) ^ (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ)) *
        sL ^ (((ρ - ℓ - 2 * (k + 1) * j) ^ 2 + cAl ℓ ρ) / 2) *
        ((ρ - ℓ - 2 * (k + 1) * j).negOnePow : K⸨X⸩) =
      ((((ℓ : ℤ) - ρ).negOnePow : ℤ) : K⸨X⸩) * 𝓛 (X ^ ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat)) *
        𝓛 (X ^ (2 * (e1 k ρ (2 * ℓ) (-j)).toNat)) := by
  have he := e1_ge k ρ ℓ (-j) hρ1 hρ (by omega) (by omega)
  have hc : 0 ≤ ((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 := by nlinarith [sq_nonneg ((ℓ : ℤ) - ρ)]
  rw [show ρ - ℓ - 2 * (k + 1) * j = (ℓ - ρ) + 2 * (ρ - ℓ - (k + 1) * j) by ring,
    Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, coeX_pow, coeX_pow, Qt_eq, ← zpow_mul,
    Int.natCast_mul, Int.toNat_of_nonneg hc, Int.toNat_of_nonneg ((abs_nonneg _).trans he)]
  push_cast
  rw [show ((ℓ - ρ + 2 * (ρ - ℓ - (k + 1) * j)) ^ 2 + cAl ℓ ρ : ℤ) =
      2 * (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 + 2 * e1 k ρ (2 * ℓ) (-j) -
        2 * (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ))) by rw [cAl, e1]; ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  have key : (sL : K⸨X⸩) ^ (2 * (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ) : ℤ)) *
      sL ^ (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 + 2 * e1 k ρ (2 * ℓ) (-j)
        - 2 * (j * (k * (k + 1) * j + (k + 1) * ℓ - k * ρ) : ℤ)) =
      sL ^ (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1) * sL ^ (2 * e1 k ρ (2 * ℓ) (-j)) := by
    rw [← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero]
    congr 1
    ring
  linear_combination ((((ℓ : ℤ) - ρ).negOnePow : ℤ) : K⸨X⸩) * key

lemma col2_eq (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (j : ℤ) :
    (Qt : K⸨X⸩) ^ ((k * j + ℓ) * ((k + 1) * j + ρ)) *
        sL ^ (((-ρ - ℓ - 2 * (k + 1) * j) ^ 2 + cAl ℓ ρ) / 2) *
        ((-ρ - ℓ - 2 * (k + 1) * j).negOnePow : K⸨X⸩) =
      ((((ℓ : ℤ) - ρ).negOnePow : ℤ) : K⸨X⸩) * 𝓛 (X ^ ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat)) *
        𝓛 (X ^ (2 * (e2 k ρ (2 * ℓ) j).toNat)) := by
  have he := e2_ge k ρ ℓ j hρ1 hρ (by omega) (by omega)
  have hc : 0 ≤ ((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 := by nlinarith [sq_nonneg ((ℓ : ℤ) - ρ)]
  rw [show -ρ - ℓ - 2 * (k + 1) * j = (ℓ - ρ) + 2 * (-ℓ - (k + 1) * j) by ring,
    Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, coeX_pow, coeX_pow, Qt_eq, ← zpow_mul,
    Int.natCast_mul, Int.toNat_of_nonneg hc, Int.toNat_of_nonneg ((abs_nonneg _).trans he)]
  push_cast
  rw [show ((ℓ - ρ + 2 * (-ℓ - (k + 1) * j)) ^ 2 + cAl ℓ ρ : ℤ) =
      2 * (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 + 2 * e2 k ρ (2 * ℓ) j -
        2 * ((k * j + ℓ) * ((k + 1) * j + ρ))) by rw [cAl, e2]; ring,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  have key : (sL : K⸨X⸩) ^ (2 * ((k * j + ℓ) * ((k + 1) * j + ρ) : ℤ)) *
      sL ^ (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1 + 2 * e2 k ρ (2 * ℓ) j
        - 2 * ((k * j + ℓ) * ((k + 1) * j + ρ) : ℤ)) =
      sL ^ (((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1) * sL ^ (2 * e2 k ρ (2 * ℓ) j) := by
    rw [← zpow_add₀ sL_ne_zero, ← zpow_add₀ sL_ne_zero]
    congr 1
    ring
  linear_combination ((((ℓ : ℤ) - ρ).negOnePow : ℤ) : K⸨X⸩) * key

/-- **Lemma P117** (v143), in the form needed for Theorem 141 (c):
`A_{ℓ,ρ} = Σ_s (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s = C_{ℓ,ρ}`. -/
theorem Aco_eq (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Aco (K := K) k ℓ ρ = 𝓛 (Cm k ℓ ρ) := by
  have hS := summable_dF (K := K) k ℓ ρ hℓ1 hℓ hρ1 hρ
  have hrow := hS.hasSum.prod_fiberwise (hasSum_dF_row k ℓ ρ)
  have hcol := ((Equiv.prodComm ℤ ℕ).hasSum_iff.2 hS.hasSum).prod_fiberwise
    (fun j ↦ hasSum_dF_col (K := K) k ℓ ρ j)
  have h1 := (Equiv.neg ℤ).hasSum_iff.2 (hasSum_coe (hasSum_N1 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ))
  have h2 := hasSum_coe (hasSum_N2 (K := K) k ℓ hℓ1 hℓ ρ hρ1 hρ)
  have hC := ((h1.sub h2).mul_left ((((((ℓ : ℤ) - ρ).negOnePow : ℤ) : K⸨X⸩) *
    𝓛 (X ^ ((((ℓ : ℤ) - ρ) ^ 2 + ℓ - 1).toNat))))).mul_right (𝓛 ((Qinf : K⟦X⟧)⁻¹))
  rw [Aco, hrow.tsum_eq]
  refine hcol.unique ?_
  convert hC using 1
  · funext j
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [col1_eq k ℓ hℓ1 hℓ ρ hρ1 hρ j, col2_eq k ℓ hℓ1 hℓ ρ hρ1 hρ j]
    ring
  · rw [Cm, Cco, Nk_eq k ℓ hℓ1 hℓ ρ hρ1 hρ, map_mul, map_mul, map_mul, map_sub, map_intCast]

/-! ## The collapse -/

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

/-! ## Theorem 141 (c) for `R_{k,ℓ}` and `rule(B_α)` -/

/-- **Lemma P117** (v143) for `1 ≤ r, s ≤ k`, in the form used in Theorem 141 (c): with
`α_ρ(s) = (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s`,
`Σ_s α_ρ(s) = C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞`. This is the lemma for
`(r, s) = (ℓ, ρ)` times `(−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+2ℓ−2)/4}` (only `L ≡ ℓ − ρ mod 2` contributes).

Scope: in `K((s))`, `Q = s²`, over any field `K`; for `k ≥ 1` and `1 ≤ r, s ≤ k` only (the text:
all integers `r, s`); the Durfee rectangle identity is proved (`cauchyQ`, from Cauchy's summation
as in `MockTheta.V104.cauchy`).

[formalises: v143 Lemma P117 (1 ≤ r, s ≤ k)] -/
theorem lemmaP117 (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    HasSum (alphaS (K := K) k ℓ ρ) (𝓛 (Cm k ℓ ρ)) := by
  rw [← Aco_eq k ℓ hℓ1 hℓ ρ hρ1 hρ]
  exact (summable_alphaS k ℓ ρ (by omega) hℓ hρ1 hρ).hasSum

/-- **Theorem 141 (c)** (v145), for the rules of `F₁(k, ℓ)` and of `B_α`: if Observation M29 (a)
holds for `k` and `ℓ`, then `R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ` and `rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]`;
more generally the rule with any Laurent polynomial weight `w` is `Σ_ρ C_{ℓ,ρ}𝔐_ρ[w]`.

Scope: in `K((s))`, `Q = s²`, over any field `K`; `k = K' + 2 ≥ 2`, `1 ≤ ℓ ≤ k`; M29 (a) is the
hypothesis `M29a` (Theorem 143 of v146: `m29a` in `M29.lean`), stated for the grouped coefficients
`Tgen` of the rule; `R_{k,ℓ}` is `ruleB` with weight `1`, `𝔐_ρ = frakN k 1 ρ`. The half for
`A_α` is `theorem141_c_A`; `R^{(3)}_{k,ℓ}` (the rule of `F₃(k, ℓ)`) is not formalised.

[formalises: v145 Theorem 141 (c, the rules of F₁ and B_α)] -/
theorem theorem141_c_B (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) (h29 : M29a K K' ℓ) :
    ruleB K' ℓ 1 = ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) 1 ρ ∧
    (∀ r : ℕ, ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ) ∧
    (∀ W : LaurentPolynomial K⸨X⸩, ruleB K' ℓ W =
      ∑ ρ ∈ Icc (1 : ℤ) (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * ∑' κ, frakNwt (K' + 2) 1 ρ W κ) := by
  have hA : ∀ ρ ∈ Icc (1 : ℤ) (K' + 2), Aco (K := K) (K' + 2) ℓ ρ = 𝓛 (Cm (K' + 2) ℓ ρ) :=
    fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := mem_Icc.1 hρ
      exact Aco_eq _ ℓ hℓ1 hℓ ρ h1 (by push_cast; omega)
  refine ⟨?_, fun r ↦ ?_, fun W ↦ ?_⟩
  · rw [ruleB_collapse K' ℓ hℓ1 hℓ h29]
    refine sum_congr rfl fun ρ hρ ↦ ?_
    rw [hA ρ hρ, frakN]
    congr 1
    exact tsum_congr fun κ ↦ (frakT_eq_frakNwt _ 1 ρ κ).symm
  · rw [ruleB_collapse_psi K' ℓ r hℓ1 hℓ h29]
    exact sum_congr rfl fun ρ hρ ↦ by rw [hA ρ hρ]
  · rw [ruleB_collapse K' ℓ hℓ1 hℓ h29]
    exact sum_congr rfl fun ρ hρ ↦ by rw [hA ρ hρ]

end MockTheta.V152
