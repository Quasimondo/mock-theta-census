module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Tactic

/-!
# A lower bound for singular values (one half of the Courant–Fischer min-max principle)

For a linear map `T : E → F` between finite-dimensional inner product spaces, if `‖T x‖ ≥ c‖x‖` on
a subspace `U` of dimension at least `j + 1`, then the singular value number `j` (counted from
`0`, in decreasing order; Mathlib's `LinearMap.singularValues`) is at least `c`
(`le_singularValues_of_forall_le`). Proof: some `x ≠ 0` in `U` is orthogonal to the first `j`
eigenvectors of `T*T`, and there `‖T x‖² ≤ λ_j‖x‖² = σ_j²‖x‖²`.
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Module InnerProductSpace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- **Min-max, lower bound.** If `c‖x‖ ≤ ‖T x‖` on a subspace of dimension `≥ j + 1`, then
`c ≤ σ_j(T)`. -/
theorem le_singularValues_of_forall_le (T : E →ₗ[𝕜] F) (U : Submodule 𝕜 E) {j : ℕ}
    (hU : j + 1 ≤ finrank 𝕜 U) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ U, c * ‖x‖ ≤ ‖T x‖) :
    c ≤ T.singularValues j := by
  set n := finrank 𝕜 E
  have hjn : j < n := (Nat.lt_succ_self j).trans_le (hU.trans (Submodule.finrank_le U))
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis (rfl : finrank 𝕜 E = n)
  set lam := hS.eigenvalues (rfl : finrank 𝕜 E = n)
  -- a nonzero `x ∈ U` orthogonal to the first `j` eigenvectors
  let L : U →ₗ[𝕜] (Fin j → 𝕜) :=
    LinearMap.pi fun i : Fin j ↦ (innerₛₗ 𝕜 (b ⟨i, i.2.trans hjn⟩)).comp U.subtype
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_fin_fun]; omega)
  obtain ⟨⟨x, hxU⟩, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hx0' : x ≠ 0 := fun h ↦ hx0 (by simp [h])
  have hx : ∀ i : Fin n, (i : ℕ) < j → ⟪b i, x⟫ = 0 := fun i hi ↦ by
    have := congrFun (LinearMap.mem_ker.1 hxk) ⟨i, hi⟩
    simpa [L] using this
  -- `‖T x‖² = Σ_i λ_i |⟨b_i, x⟩|²`
  have hsum : ‖T x‖ ^ 2 = ∑ i, lam i * ‖⟪b i, x⟫‖ ^ 2 := by
    have h1 : ((‖T x‖ ^ 2 : ℝ) : 𝕜) = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
        ofReal_pow]
    have h3 : ∀ i, ⟪b i, (LinearMap.adjoint T ∘ₗ T) x⟫ = (lam i : 𝕜) * ⟪b i, x⟫ := fun i ↦ by
      rw [← hS (b i) x, hS.apply_eigenvectorBasis, inner_smul_left, conj_ofReal]
    have h4 : ∀ i, ⟪x, b i⟫ * ⟪b i, x⟫ = ((‖⟪b i, x⟫‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
      rw [← inner_conj_symm, RCLike.conj_mul, ofReal_pow]
    have h2 := (b.sum_inner_mul_inner x ((LinearMap.adjoint T ∘ₗ T) x)).symm
    rw [← h1] at h2
    apply ofReal_injective (K := 𝕜)
    rw [h2, ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h3, mul_left_comm, h4, ofReal_mul]
  have hle : ‖T x‖ ^ 2 ≤ lam ⟨j, hjn⟩ * ‖x‖ ^ 2 := by
    rw [hsum, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < j
    · rw [hx i hi]; simp
    · exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone rfl (by
        change (⟨j, hjn⟩ : Fin n) ≤ i; exact Fin.le_def.2 (by simp only; omega)))
        (by positivity)
  have hcx := h x hxU
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0'
  have hsq : c ^ 2 ≤ T.singularValues j ^ 2 := by
    rw [T.sq_singularValues_of_lt rfl hjn]
    have : c ^ 2 * ‖x‖ ^ 2 ≤ lam ⟨j, hjn⟩ * ‖x‖ ^ 2 := by
      calc c ^ 2 * ‖x‖ ^ 2 = (c * ‖x‖) ^ 2 := by ring
        _ ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hcx 2
        _ ≤ _ := hle
    exact le_of_mul_le_mul_right this (by positivity)
  exact (pow_le_pow_iff_left₀ hc (T.singularValues_nonneg j) two_ne_zero).1 hsq

end QSeries.LinearAlgebra
