module

public import MockTheta.K157P151
public import MockTheta.K157U
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v157 Theorem 151: the homogeneous parts are the kernel coefficients times theta series
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `CT[F·𝒳_{r,ρ}] = Σ_κ Y_κ(r, ρ)·CT[F·H_κ]/(Q)_κ`. -/
lemma km_hasSum_CT_Xk (F : ZR K) (k : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) :
    HasSum (fun κ : ℕ ↦ Y k κ r ρ * Pinv κ * CT (F * H κ)) (CT (F * km_Xk k r ρ)) := by
  have h := hasSum_CT ((km_hasSum_Xk (K := K) k r ρ hρ).mul_left F)
  refine h.congr_fun fun κ ↦ ?_
  rw [mul_left_comm, CT_ι_mul]

/-- `CT[F·G] = Σ_d [z^{−d}]F·[z^d]G`. -/
lemma km_hasSum_CT_mul (F G : ZR K) :
    HasSum (fun d ↦ km_co F (-d) * km_co G d) (CT (F * G)) := by
  have h := km_hasSum_co_mul' F G 0
  rw [show km_co (F * G) 0 = CT (F * G) by rw [km_co, neg_zero, z_zero, mul_one]] at h
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  refine h.congr_fun fun d ↦ ?_
  simp

/-- `ξ^{(r)}_d = Σ_{i<r} ξ_{d−(r−1)+2i}`. -/
lemma km_co_Xk_r (h2 : (2 : K) ≠ 0) (k r : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_co (km_Xk k r ρ : ZR K) d = ∑ i ∈ range r, km_ξ k ρ (d - (r - 1) + 2 * i) := by
  rw [km_Xk_U h2 k r ρ hρ1 hρ, km_Ur, sum_mul]
  rw [show km_co (∑ i ∈ range r, z ((r : ℤ) - 1 - 2 * i) * km_Xk k 1 ρ : ZR K) d =
    ∑ i ∈ range r, km_co (z ((r : ℤ) - 1 - 2 * i) * km_Xk k 1 ρ : ZR K) d by
      simp only [km_co, sum_mul, map_sum]]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [km_co_z_mul]; congr 1; ring

lemma km_summable_of_tendsto {α : Type*} {f : α → K⟦X⟧} (h : Tendsto f cofinite (𝓝 0)) :
    Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h

/-- Theorem 151 (ii), generic in `F`: with `φ(d) = [z^{−d}]F`, `N = 2(k − 1)`,
`CT[F·𝒳_{r,ρ}] = Σ_{d₀<N} Σ_n ξ_{d₀}Q^{(k−1)n²+d₀n}·Σ_{i<r} φ(d₀ + Nn + r − 1 − 2i)`. -/
lemma km_T151_ii (h2 : (2 : K) ≠ 0) (F : ZR K) {k : ℕ} (hk : 2 ≤ k) (r : ℕ) {ρ : ℤ}
    (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    ∃ T : Fin (2 * (k - 1)) → K⸨X⸩,
      (∀ d₀ : Fin (2 * (k - 1)), HasSum (fun n : ℤ ↦ km_Lp (km_ξ k ρ d₀) *
        ((sL : K⸨X⸩) ^ 2) ^ (((k : ℤ) - 1) * n ^ 2 + d₀ * n) *
        ∑ i ∈ range r, km_Lp (km_co F (-((d₀ : ℤ) + 2 * ((k : ℤ) - 1) * n + (r - 1) - 2 * i))))
        (T d₀)) ∧
      km_Lp (CT (F * km_Xk k r ρ)) = ∑ d₀, T d₀ := by
  have : NeZero (2 * (k - 1)) := ⟨by omega⟩
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  set N : ℕ := 2 * (k - 1) with hN
  have hNk : (N : ℤ) = 2 * ((k : ℤ) - 1) := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hS := km_hasSum_CT_mul F (km_Xk k r ρ)
  -- split `ξ^{(r)}` into its `r` shifted copies
  have hg : ∀ i ∈ range r, Summable (fun d ↦ km_co F (-d) * km_ξ k ρ (d - (r - 1) + 2 * i)) :=
    fun i _ ↦ km_summable_of_tendsto (by
      have h1 := (km_co_tendsto F).comp (show Tendsto (fun d : ℤ ↦ -d) cofinite cofinite from
        neg_injective.tendsto_cofinite)
      simpa [mul_comm] using km_tendsto_mul_left (fun d ↦ km_ξ k ρ (d - (r - 1) + 2 * i)) h1)
  have hsum := hasSum_sum fun i hi ↦ (hg i hi).hasSum
  have e1 : (fun d ↦ ∑ i ∈ range r, km_co F (-d) * km_ξ k ρ (d - (r - 1) + 2 * i)) =
      fun d ↦ km_co F (-d) * km_co (km_Xk k r ρ : ZR K) d := by
    funext d; rw [km_co_Xk_r h2 k r ρ hρ1 hρ, mul_sum]
  rw [e1] at hsum
  have hS1 := hS.unique hsum
  -- reindex each copy by `d' = d − (r − 1) + 2i`
  have hg' : ∀ i ∈ range r, HasSum (fun d' ↦ km_ξ k ρ d' * km_co F (-(d' + (r - 1) - 2 * i)))
      (∑' d, km_co F (-d) * km_ξ k ρ (d - (r - 1) + 2 * i)) := fun i hi ↦ by
    have := (Equiv.addRight ((r : ℤ) - 1 - 2 * i)).hasSum_iff.2 (hg i hi).hasSum
    refine this.congr_fun fun d' ↦ ?_
    simp only [Function.comp, Equiv.coe_addRight]
    rw [mul_comm]; congr 2 <;> ring_nf
  have hh := hasSum_sum hg'
  rw [← hS1] at hh
  -- decompose `d' = nN + d₀`
  set h : ℤ → K⟦X⟧ := fun d' ↦ ∑ i ∈ range r, km_ξ k ρ d' * km_co F (-(d' + (r - 1) - 2 * i))
  have hh2 := ((Int.divModEquiv N).symm.hasSum_iff.2 hh)
  have hh3 := (Equiv.prodComm (Fin N) ℤ).hasSum_iff.2 hh2
  have hfib : ∀ d₀ : Fin N, HasSum (fun n : ℤ ↦ h (n * N + d₀))
      (∑' n : ℤ, h (n * N + d₀)) := fun d₀ ↦ by
    refine Summable.hasSum ?_
    have hinj : Function.Injective (fun n : ℤ ↦ (Int.divModEquiv N).symm (n, d₀)) := by
      intro a b hab
      simpa using congrArg Prod.fst ((Int.divModEquiv N).symm.injective hab)
    exact (hh.summable.comp_injective hinj)
  have hT := hh3.prod_fiberwise fun d₀ ↦ by
    simpa [Function.comp, Equiv.prodComm] using hfib d₀
  refine ⟨fun d₀ ↦ km_Lp (∑' n : ℤ, h (n * N + d₀)), fun d₀ ↦ ?_, ?_⟩
  · refine (hasSum_coe (hfib d₀)).congr_fun fun n ↦ ?_
    have e : (n * N + d₀ : ℤ) = d₀ + 2 * ((k : ℤ) - 1) * n := by rw [hNk]; ring
    simp only [h, map_sum, map_mul]
    rw [e, km_cor30_a h2 hρ1 hρ, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  · rw [← (hasSum_fintype _).unique hT, map_sum]

/-- `𝔑_{r,ρ}[x] = Σ_κ s^{−κ}·Y_κ(r, ρ)·x_κ/(Q)_κ` for a sequence `x` in `K((s))`. -/
noncomputable def km_Nx (k : ℕ) (r ρ : ℤ) (x : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' κ : ℕ, sL ^ (-(κ : ℤ)) * km_Lp (Y k κ r ρ) * x κ * km_Lp (Pinv κ)

lemma km_hasSum_Nx (k : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) (x : ℕ → K⸨X⸩) (F : ZR K) (c : K⸨X⸩)
    (e : ℤ) (hx : ∀ κ : ℕ, x κ = c * sL ^ ((κ : ℤ) + e) * km_Lp (CT (F * H κ))) :
    HasSum (fun κ : ℕ ↦ sL ^ (-(κ : ℤ)) * km_Lp (Y k κ r ρ) * x κ * km_Lp (Pinv κ))
      (c * sL ^ e * km_Lp (CT (F * km_Xk k r ρ))) := by
  refine ((hasSum_coe (km_hasSum_CT_Xk F k r ρ hρ)).mul_left (c * sL ^ e)).congr_fun fun κ ↦ ?_
  rw [hx, zpow_add₀ km_sL_ne]
  simp only [map_mul]
  have : (sL : K⸨X⸩) ^ (-(κ : ℤ)) * sL ^ (κ : ℤ) = 1 := by
    rw [← zpow_add₀ km_sL_ne, neg_add_cancel, zpow_zero]
  linear_combination (c * sL ^ e * km_Lp (Y k κ r ρ) * km_Lp (CT (F * H κ)) *
    km_Lp (Pinv κ)) * this

/-- `𝒟_ℓ = Σ_ρ C_{ℓ,ρ}·𝒳_{1,ρ}`. -/
noncomputable def km_Dℓ (k ℓ : ℕ) : ZR K := ∑ ρ ∈ Icc (1 : ℤ) k, ι (Cm k ℓ ρ) * km_Xk k 1 ρ

/-- **Theorem 151** (v157): (i) `𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·α(d)` and
`𝔑_{r,ρ}[b] = CT[ℬ·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·β(d)`, `ξ^{(r)}_d = Σ_{i<r} ξ_{d−(r−1)+2i}`;
(ii) for `k ≥ 2`, `𝔑_{r,ρ}[a] = Σ_{d₀<2k−2} ξ_{d₀}·𝔞_{r,d₀}`,
`𝔞_{r,d₀} = Σ_n Q^{(k−1)n²+d₀n}·Σ_{i<r} α(d₀ + 2(k−1)n + r − 1 − 2i)`, and the same for `b`;
(iii) `Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[a] = CT[𝒜·U_{r−1}·𝒟_ℓ]`, `𝒟_ℓ = Σ_ρ C_{ℓ,ρ}·𝒳_{1,ρ}`, the same for
`b`, and `𝒟_ℓ(Qz) = Q^{1−k}z^{−2(k−1)}𝒟_ℓ(z)` (coefficientwise:
`[z^{d+2(k−1)}]𝒟_ℓ = Q^{d+k−1}[z^d]𝒟_ℓ`).

Scope: in `K((s))`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `r ≥ 1` (`r : ℕ`; the
statements hold for `r = 0` too), `1 ≤ ρ ≤ k`; `a`, `b` are `aSeq`, `bSeq` at `q = Q`;
`𝔑_{r,ρ}[x]` is `km_Nx` in the form `Σ_κ s^{−κ}Y_κ(r, ρ)x_κ/(Q)_κ` used in the proof;
`α(d) = [z^{−d}]𝒜`, and `ℬ = s⁻¹·(s·ℬ)` with `s·ℬ = km_sℬ` in `K[z, z⁻¹][[s]]`, so the
`b`-statements carry the factor `s⁻¹` and `β(d) = s⁻¹·[z^{−d}](s·ℬ)`; the sums over `d` and `n`
as `HasSum` (in `K[[s]]` resp. `K((s))`); `C_{ℓ,ρ}` is `Cm k ℓ ρ` of Lemma P136.
From Lemma P151, Lemma P135 (iv) and Theorem 150 (Corollary 30 (a)).

[formalises: v157 Theorem 151] -/
theorem theorem151 (h2 : (2 : K) ≠ 0) (k r : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    -- (i)
    (km_Nx k r ρ (MockTheta.V107.aSeq (Qt : K⸨X⸩)) = km_Lp (CT (km_𝒜 * km_Xk k r ρ)) ∧
      HasSum (fun d ↦ km_co (km_Xk k r ρ) d * km_co (km_𝒜 : ZR K) (-d))
        (CT (km_𝒜 * km_Xk k r ρ)) ∧
      (∀ d, km_co (km_Xk k r ρ : ZR K) d = ∑ i ∈ range r, km_ξ k ρ (d - (r - 1) + 2 * i)) ∧
      km_Nx k r ρ (MockTheta.V107.bSeq (Qt : K⸨X⸩)) =
        sL⁻¹ * km_Lp (CT (km_sℬ * km_Xk k r ρ)) ∧
      HasSum (fun d ↦ km_co (km_Xk k r ρ) d * km_co (km_sℬ : ZR K) (-d))
        (CT (km_sℬ * km_Xk k r ρ))) ∧
    -- (ii)
    (2 ≤ k → ∀ F ∈ ({km_𝒜, km_sℬ} : Set (ZR K)),
      ∃ T : Fin (2 * (k - 1)) → K⸨X⸩,
      (∀ d₀ : Fin (2 * (k - 1)), HasSum (fun n : ℤ ↦ km_Lp (km_ξ k ρ d₀) *
        ((sL : K⸨X⸩) ^ 2) ^ (((k : ℤ) - 1) * n ^ 2 + d₀ * n) *
        ∑ i ∈ range r, km_Lp (km_co F (-((d₀ : ℤ) + 2 * ((k : ℤ) - 1) * n + (r - 1) - 2 * i))))
        (T d₀)) ∧
      km_Lp (CT (F * km_Xk k r ρ)) = ∑ d₀, T d₀) ∧
    -- (iii)
    (∀ ℓ : ℕ, ∀ F : ZR K, ∑ ρ' ∈ Icc (1 : ℤ) k, Cm k ℓ ρ' * CT (F * km_Xk k r ρ') =
        CT (F * (km_Ur r * km_Dℓ k ℓ)) ∧
      ∀ d : ℤ, km_Lp (km_co (km_Dℓ (K := K) k ℓ) (d + 2 * ((k : ℤ) - 1))) =
        ((sL : K⸨X⸩) ^ 2) ^ (d + k - 1) * km_Lp (km_co (km_Dℓ (K := K) k ℓ) d)) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  refine ⟨⟨?_, ?_, km_co_Xk_r h2 k r ρ hρ1 hρ, ?_, ?_⟩, fun hk F _ ↦ km_T151_ii h2 F hk r hρ1 hρ,
    fun ℓ F ↦ ⟨?_, fun d ↦ ?_⟩⟩
  · have := km_hasSum_Nx k r ρ hρa (MockTheta.V107.aSeq (Qt : K⸨X⸩)) km_𝒜 1 0 fun κ ↦ by
      rw [(lemmaP151 κ).1, add_zero, one_mul, zpow_natCast]
    rw [km_Nx, this.tsum_eq, one_mul, zpow_zero, one_mul]
  · exact (km_hasSum_CT_mul km_𝒜 (km_Xk k r ρ)).congr_fun fun d ↦ mul_comm _ _
  · have := km_hasSum_Nx k r ρ hρa (MockTheta.V107.bSeq (Qt : K⸨X⸩)) km_sℬ 1 (-1) fun κ ↦ by
      rw [(lemmaP151 κ).2, one_mul, sub_eq_add_neg]
    rw [km_Nx, this.tsum_eq, one_mul, zpow_neg_one]
  · exact (km_hasSum_CT_mul km_sℬ (km_Xk k r ρ)).congr_fun fun d ↦ mul_comm _ _
  · rw [km_Dℓ, mul_sum, mul_sum, map_sum]
    refine sum_congr rfl fun ρ' hρ' ↦ ?_
    obtain ⟨h1, h1'⟩ := mem_Icc.1 hρ'
    rw [km_Xk_U h2 k r ρ' h1 h1', ← CT_ι_mul]
    congr 1; ring
  · simp only [km_Dℓ, km_co, sum_mul, map_sum, mul_assoc, CT_ι_mul, map_mul]
    rw [mul_sum]
    refine sum_congr rfl fun ρ' hρ' ↦ ?_
    obtain ⟨h1, h1'⟩ := mem_Icc.1 hρ'
    have := (theorem150 (K := K) h2 k ρ' h1 h1').1 d
    simp only [km_ξ, km_co] at this
    rw [this]; ring

end MockTheta.KM
