module

public import MockTheta.N74BT162
public import QSeries.Cyclotomic.SqrtFive
import Mathlib.Tactic

/-!
# v169 Theorem 162 (ii), (iii) and the whole theorem

`ζ` a primitive root of unity of even order `N = 2M` with `5 ∤ N`, `ρ(ζ) = Λ₂/Λ₀`.
(ii) `ρ = (1/φ − 𝑴₁₁)/𝑴₁₂` with `𝑴₁₂ ≠ 0`, a number of `ℚ(ζ, √5) = ℚ(ζ)(√5)`;
(iii) `ρ·σ(ρ̄) = −1` for the conjugation `σ : √5 ↦ −√5` over `ℚ(ζ)`.
The field input is `QSeries.Cyclotomic.sqrt_five_not_mem_adjoin` (`√5 ∉ ℚ(ζ_N)` for `5 ∤ N`).
For (iii) the closed form of `ρ` of v170 Theorem 164 (i) is used in place of the text's
argument through the eigenvector of `𝑴(ζ̄)` for `−φ`.
-/

@[expose] public section

open Finset Complex IntermediateField

noncomputable section

namespace MockTheta.N74

open MockTheta.RK MockTheta.N6 QSeries.Cyclotomic

/-- `ℚ(ζ)(√5)`, as an intermediate field of `ℂ` over `ℚ(ζ)`. -/
abbrev n74_g_L (ζ : ℂ) : IntermediateField (ℚ⟮ζ⟯) ℂ := (ℚ⟮ζ⟯)⟮((Real.sqrt 5 : ℝ) : ℂ)⟯

lemma n74_g_memL {ζ a : ℂ} (ha : a ∈ ℚ⟮ζ⟯) : a ∈ n74_g_L ζ :=
  (n74_g_L ζ).algebraMap_mem ⟨a, ha⟩

lemma n74_g_sqrt5_memL (ζ : ℂ) : ((Real.sqrt 5 : ℝ) : ℂ) ∈ n74_g_L ζ :=
  mem_adjoin_simple_self _ _

lemma n74_g_phi_eq : ((Real.goldenRatio : ℝ) : ℂ) = (1 + ((Real.sqrt 5 : ℝ) : ℂ)) / 2 := by
  rw [Real.goldenRatio]; push_cast; ring

lemma n74_g_phi_memL (ζ : ℂ) : ((Real.goldenRatio : ℝ) : ℂ) ∈ n74_g_L ζ := by
  rw [n74_g_phi_eq]
  exact div_mem (add_mem (one_mem _) (n74_g_sqrt5_memL ζ)) (by simp)

lemma n74_g_zeta_mem (ζ : ℂ) : ζ ∈ ℚ⟮ζ⟯ := mem_adjoin_simple_self ℚ ζ

/-- The entries of the monodromy `𝑴(ζ)` lie in `ℚ(ζ)`. -/
lemma n74_g_M_mem (ζ : ℂ) (n : ℕ) (i j : Fin 2) : rk_M163 ζ n i j ∈ ℚ⟮ζ⟯ := by
  induction n generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [rk_M163, one_mem, zero_mem]
  | succ n ih =>
    have hz : (ζ ^ (n + 1))⁻¹ ∈ ℚ⟮ζ⟯ := inv_mem (pow_mem (n74_g_zeta_mem ζ) _)
    fin_cases i <;> fin_cases j <;>
      simp only [rk_M163, rk_S163, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.mk_one, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add] <;>
      first
      | exact ih _ _
      | exact add_mem (mul_mem hz (ih _ _)) (mul_mem hz (ih _ _))

/-- The solutions `D_κ`, `e_κ` of `y_{κ+2} = y_{κ+1} + ζ^κ y_κ` lie in `ℚ(ζ)`. -/
lemma n74_g_ySeq_mem (ζ : ℂ) {a b : ℂ} (ha : a ∈ ℚ⟮ζ⟯) (hb : b ∈ ℚ⟮ζ⟯) (κ : ℕ) :
    V107.ySeq ζ a b κ ∈ ℚ⟮ζ⟯ ∧ V107.ySeq ζ a b (κ + 1) ∈ ℚ⟮ζ⟯ := by
  induction κ with
  | zero => exact ⟨ha, hb⟩
  | succ κ ih =>
    refine ⟨ih.2, ?_⟩
    change V107.ySeq ζ a b (κ + 1) + ζ ^ κ * V107.ySeq ζ a b κ ∈ ℚ⟮ζ⟯
    exact add_mem ih.2 (mul_mem (pow_mem (n74_g_zeta_mem ζ) _) ih.1)

lemma n74_g_D_mem (ζ : ℂ) (κ : ℕ) : n6_v170_D ζ κ ∈ ℚ⟮ζ⟯ :=
  (n74_g_ySeq_mem ζ (zero_mem _) (one_mem _) κ).1

lemma n74_g_e_mem (ζ : ℂ) (κ : ℕ) : n6_v170_e ζ κ ∈ ℚ⟮ζ⟯ :=
  (n74_g_ySeq_mem ζ (one_mem _) (zero_mem _) κ).1

/-- For `5 ∤ N`: `D_{N+1} ∈ {0, 1}` and `e_{N+1}` is a power of `ζ` or its inverse, so it is a
nonzero element of `ℚ(ζ)` with `ē = e⁻¹`. -/
lemma n74_g_De {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    (n6_v170_D ζ (2 * M + 1) = 0 ∨ n6_v170_D ζ (2 * M + 1) = 1) ∧
    n6_v170_e ζ (2 * M + 1) ≠ 0 ∧
    (starRingEnd ℂ) (n6_v170_e ζ (2 * M + 1)) = (n6_v170_e ζ (2 * M + 1))⁻¹ := by
  have hz0 : ζ ≠ 0 := rk_zeta163_ne hM hζ
  have hn1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have key : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 0 ∧ (starRingEnd ℂ) w = w⁻¹ := fun w hw ↦
    ⟨norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero), by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp⟩
  have pw : ∀ k, ‖ζ ^ k‖ = 1 := fun k ↦ by rw [norm_pow, hn1, one_pow]
  have pwi : ∀ k, ‖(ζ ^ k)⁻¹‖ = 1 := fun k ↦ by rw [norm_inv, pw, inv_one]
  have hr : 2 * M % 10 = 2 ∨ 2 * M % 10 = 4 ∨ 2 * M % 10 = 6 ∨ 2 * M % 10 = 8 := by omega
  rcases hr with hr | hr | hr | hr
  · obtain ⟨hD, he⟩ := n6_v170_c2 hM hζ (2 * M / 10) (by omega)
    rw [he]; exact ⟨Or.inl hD, key _ (pw _)⟩
  · obtain ⟨hD, he⟩ := n6_v170_c4 hM hζ (2 * M / 10) (by omega)
    rw [he]; exact ⟨Or.inr hD, key _ (pwi _)⟩
  · obtain ⟨hD, he⟩ := n6_v170_c6 hM hζ (2 * M / 10) (by omega)
    rw [he]; exact ⟨Or.inr hD, key _ (pw _)⟩
  · obtain ⟨hD, he⟩ := n6_v170_c8 hM hζ (2 * M / 10) (by omega)
    rw [he]; exact ⟨Or.inl hD, key _ (pwi _)⟩

/-- **v169 Theorem 162 (ii).** Let `5 ∤ N`, `ζ` a primitive root of unity of even order `N = 2M`.
Then `ρ(ζ) = Λ₂/Λ₀ = (1/φ − 𝑴₁₁)/𝑴₁₂` with `𝑴₁₂ ≠ 0`, a number of `ℚ(ζ, √5)`.

Scope: `Λ_{2k} = n74_a_Lam M ζ k` as in Theorem 161, `𝑴 = rk_M163 ζ N` the monodromy of v169
(entries indexed from `0`, so `𝑴₁₁ = 𝑴 0 0`, `𝑴₁₂ = 𝑴 0 1`); `ℚ(ζ, √5)` is `n74_g_L ζ`
`= ℚ(ζ)(√5)`; also the entries of `𝑴` lie in `ℚ(ζ)`. `𝑴₁₂ ≠ 0` uses `φ ∉ ℚ(ζ)`
(`QSeries.Cyclotomic.goldenRatio_not_mem_adjoin`), as in the text.
[formalises: v169 Theorem 162 (ii)] -/
theorem n74_g_theorem162_ii {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    rk_M163 ζ (2 * M) 0 1 ≠ 0 ∧
    n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 =
      (((Real.goldenRatio : ℝ) : ℂ)⁻¹ - rk_M163 ζ (2 * M) 0 0) / rk_M163 ζ (2 * M) 0 1 ∧
    n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 ∈ n74_g_L ζ ∧
    (∀ i j, rk_M163 ζ (2 * M) i j ∈ ℚ⟮ζ⟯) := by
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  have hφ0 : ((Real.goldenRatio : ℝ) : ℂ) ≠ 0 := rk_phi163_ne hx
  have hv := rk_M163_fix hM hζ hφ hx
  have E1 := congrFun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at E1
  rw [← n74_b_Lam_eq_rk hM, ← n74_b_Lam_eq_rk hM] at E1
  have h0 : n74_a_Lam M ζ 0 ≠ 0 := (n74_b_theorem162_i hζ hM h5).1
  have h01 : rk_M163 ζ (2 * M) 0 1 ≠ 0 := by
    intro h
    rw [h, zero_mul, add_zero] at E1
    have h00 : rk_M163 ζ (2 * M) 0 0 = ((Real.goldenRatio : ℝ) : ℂ)⁻¹ :=
      mul_right_cancel₀ h0 E1
    apply goldenRatio_not_mem_adjoin hζ (by omega) h5
    rw [← inv_inv ((Real.goldenRatio : ℝ) : ℂ), ← h00]
    exact inv_mem (n74_g_M_mem ζ _ 0 0)
  have hρ : n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 =
      (((Real.goldenRatio : ℝ) : ℂ)⁻¹ - rk_M163 ζ (2 * M) 0 0) / rk_M163 ζ (2 * M) 0 1 := by
    rw [div_eq_div_iff h0 h01]
    linear_combination E1
  refine ⟨h01, hρ, ?_, n74_g_M_mem ζ _⟩
  rw [hρ]
  exact div_mem (sub_mem (inv_mem (n74_g_phi_memL ζ)) (n74_g_memL (n74_g_M_mem ζ _ 0 0)))
    (n74_g_memL (n74_g_M_mem ζ _ 0 1))

/-- The closed form `ρ = −e_{N+1}/(D_{N+1} + 1/φ)` of v170 Theorem 164 (i), for `Λ = n74_a_Lam`. -/
lemma n74_g_rho_eq {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 =
      -n6_v170_e ζ (2 * M + 1) / (n6_v170_D ζ (2 * M + 1) + ((Real.goldenRatio : ℝ) : ℂ)⁻¹) := by
  have h := (n6_v170_theorem164_i M hM ζ hζ h5).2.2.1
  rw [n74_b_Lam_eq_rk hM, n74_b_Lam_eq_rk hM]
  exact h

/-- **v169 Theorem 162 (iii).** Let `5 ∤ N`, `ζ` a primitive root of unity of even order `N = 2M`,
`ρ = Λ₂/Λ₀`. The conjugation `σ` of `ℚ(ζ, √5)` over `ℚ(ζ)` with `σ(√5) = −√5` exists, `ρ̄` lies in
`ℚ(ζ, √5)`, and `ρ·σ(ρ̄) = −1`.

Scope: `ℚ(ζ, √5) = n74_g_L ζ = ℚ(ζ)(√5)`; `σ` is any `ℚ(ζ)`-algebra map `ℚ(ζ)(√5) → ℂ` with
`√5 ↦ −√5` (its existence is the first claim, from `√5 ∉ ℚ(ζ)`); the bar is complex
conjugation. The proof uses the closed form of v170 Theorem 164 (i) (`n6_v170_theorem164_i`)
instead of the eigenvector of `𝑴(ζ̄)` for `−φ`.
[formalises: v169 Theorem 162 (iii)] -/
theorem n74_g_theorem162_iii {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    (∃ σ : n74_g_L ζ →ₐ[ℚ⟮ζ⟯] ℂ,
      σ (AdjoinSimple.gen (ℚ⟮ζ⟯) ((Real.sqrt 5 : ℝ) : ℂ)) = -((Real.sqrt 5 : ℝ) : ℂ)) ∧
    ∃ h : (starRingEnd ℂ) (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0) ∈ n74_g_L ζ,
      ∀ σ : n74_g_L ζ →ₐ[ℚ⟮ζ⟯] ℂ,
        σ (AdjoinSimple.gen (ℚ⟮ζ⟯) ((Real.sqrt 5 : ℝ) : ℂ)) = -((Real.sqrt 5 : ℝ) : ℂ) →
        n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 *
          σ ⟨(starRingEnd ℂ) (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0), h⟩ = -1 := by
  set s : ℂ := ((Real.sqrt 5 : ℝ) : ℂ) with hs
  have hs2 : s ^ 2 = 5 := by
    rw [hs, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have hφs : ((Real.goldenRatio : ℝ) : ℂ)⁻¹ = (s - 1) / 2 := by
    rw [n74_g_phi_eq, ← hs]
    have : (1 + s) ≠ 0 := by
      intro h
      have : s = -1 := by linear_combination h
      rw [this] at hs2; norm_num at hs2
    field_simp
    linear_combination -hs2
  obtain ⟨hD, he0, hec⟩ := n74_g_De hζ hM h5
  set D := n6_v170_D ζ (2 * M + 1)
  set e := n6_v170_e ζ (2 * M + 1)
  have hρ := n74_g_rho_eq hζ hM h5
  rw [hφs] at hρ
  set ρ := n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0
  have hDD : D ^ 2 = D := by rcases hD with h | h <;> rw [h] <;> norm_num
  have hDr : (starRingEnd ℂ) D = D := by rcases hD with h | h <;> rw [h] <;> simp
  have hsr : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  have hX : D + (s - 1) / 2 ≠ 0 := by
    intro h
    have : (2 * D - 1) ^ 2 = 5 := by
      rw [← hs2]; linear_combination (2 * D - 1 - s) * (2 : ℂ) * h
    rcases hD with h' | h' <;> rw [h'] at this <;> norm_num at this
  have hcρ : (starRingEnd ℂ) ρ = -e⁻¹ / (D + (s - 1) / 2) := by
    rw [hρ, map_div₀, map_neg, hec, map_add, map_div₀, map_sub, hDr, hsr, map_one,
      map_ofNat]
  have hDmem : D ∈ ℚ⟮ζ⟯ := n74_g_D_mem ζ _
  have hemem : e⁻¹ ∈ ℚ⟮ζ⟯ := inv_mem (n74_g_e_mem ζ _)
  have hmem : (starRingEnd ℂ) ρ ∈ n74_g_L ζ := by
    rw [hcρ]
    exact div_mem (neg_mem (n74_g_memL hemem)) (add_mem (n74_g_memL hDmem)
      (div_mem (sub_mem (n74_g_sqrt5_memL ζ) (one_mem _)) (by simp)))
  refine ⟨exists_sqrt_five_conj_cyclotomic hζ (by omega) h5, hmem, fun σ hσ ↦ ?_⟩
  set g := AdjoinSimple.gen (ℚ⟮ζ⟯) s
  have hcL : (⟨(starRingEnd ℂ) ρ, hmem⟩ : n74_g_L ζ) *
      (algebraMap (ℚ⟮ζ⟯) (n74_g_L ζ) ⟨D, hDmem⟩ + (g - 1) / 2) =
      -algebraMap (ℚ⟮ζ⟯) (n74_g_L ζ) ⟨e⁻¹, hemem⟩ := by
    apply Subtype.ext
    change (starRingEnd ℂ) ρ * (D + (s - 1) / 2) = -e⁻¹
    rw [hcρ, div_mul_cancel₀ _ hX]
  have hσc := congrArg σ hcL
  simp only [map_mul, map_add, map_div₀, map_sub, map_neg, map_one, map_ofNat,
    AlgHom.commutes, hσ] at hσc
  change σ ⟨(starRingEnd ℂ) ρ, hmem⟩ * (D + (-s - 1) / 2) = -e⁻¹ at hσc
  set a := σ ⟨(starRingEnd ℂ) ρ, hmem⟩
  have Eρ : ρ * (D + (s - 1) / 2) = -e := by rw [hρ]; exact div_mul_cancel₀ _ hX
  have hee : e * e⁻¹ = 1 := mul_inv_cancel₀ he0
  linear_combination (-a * (D + (-s - 1) / 2)) * Eρ + e * hσc - hee + ρ * a * hDD -
    ρ * a / 4 * hs2

/-- **v169 Theorem 162**, whole: (i), (ii) and (iii). Let `5 ∤ N`, `ζ` a primitive root of unity
of even order `N = 2M`. (i) `Λ₀(ζ), Λ₂(ζ) ≠ 0`, at `q = ζe^{−t}` both `|f₀|` and `|f₁|` are at
least `c·t·e^{π²/(15N²t)}`, and `f₁/f₀ → ρ(ζ) = Λ₂/Λ₀ ≠ 0`. (ii) `ρ = (1/φ − 𝑴₁₁)/𝑴₁₂`, a number
of `ℚ(ζ, √5)`. (iii) `ρ·σ(ρ̄) = −1`, `σ` the conjugation `√5 ↦ −√5` over `ℚ(ζ)`.

Scope: the conjunction of `n74_b_theorem162_i`, `n74_g_theorem162_ii` and
`n74_g_theorem162_iii`, with their scope notes (`Λ_{2k} = n74_a_Lam M ζ k`, `f₀`, `f₁` as in
Theorem 161, `ℚ(ζ, √5) = ℚ(ζ)(√5)`, `σ` any `ℚ(ζ)`-algebra map with `√5 ↦ −√5`, which exists).
[formalises: v169 Theorem 162] -/
theorem n74_g_theorem162 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    (n74_a_Lam M ζ 0 ≠ 0 ∧ n74_a_Lam M ζ 1 ≠ 0 ∧
      (∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
        c * t * Real.exp (Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) ≤
          ‖n74_a_Phi ζ t 0‖ ∧
        c * t * Real.exp (Real.pi ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) ≤
          ‖n74_a_Phi ζ t 1‖) ∧
      Filter.Tendsto (fun t ↦ n74_a_Phi ζ t 1 / n74_a_Phi ζ t 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0)) ∧
      n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 ≠ 0) ∧
    (rk_M163 ζ (2 * M) 0 1 ≠ 0 ∧
      n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 =
        (((Real.goldenRatio : ℝ) : ℂ)⁻¹ - rk_M163 ζ (2 * M) 0 0) / rk_M163 ζ (2 * M) 0 1 ∧
      n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 ∈ n74_g_L ζ ∧
      (∀ i j, rk_M163 ζ (2 * M) i j ∈ ℚ⟮ζ⟯)) ∧
    ((∃ σ : n74_g_L ζ →ₐ[ℚ⟮ζ⟯] ℂ,
      σ (AdjoinSimple.gen (ℚ⟮ζ⟯) ((Real.sqrt 5 : ℝ) : ℂ)) = -((Real.sqrt 5 : ℝ) : ℂ)) ∧
    ∃ h : (starRingEnd ℂ) (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0) ∈ n74_g_L ζ,
      ∀ σ : n74_g_L ζ →ₐ[ℚ⟮ζ⟯] ℂ,
        σ (AdjoinSimple.gen (ℚ⟮ζ⟯) ((Real.sqrt 5 : ℝ) : ℂ)) = -((Real.sqrt 5 : ℝ) : ℂ) →
        n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 *
          σ ⟨(starRingEnd ℂ) (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0), h⟩ = -1) :=
  ⟨n74_b_theorem162_i hζ hM h5, n74_g_theorem162_ii hζ hM h5, n74_g_theorem162_iii hζ hM h5⟩

end MockTheta.N74
