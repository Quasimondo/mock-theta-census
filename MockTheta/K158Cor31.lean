module

public import MockTheta.K157T151
public import MockTheta.K158T152b
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v158 Corollary 31: the homogeneous parts for `k = 2` and `k = 3`
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- The coefficients of a series `Σ_n c_n z^{e(n)}`. -/
lemma km_co_of_hasSum {α : Type*} {c : α → K⟦X⟧} {e : α → ℤ} {F : ZR K}
    (h : HasSum (fun n ↦ ι (c n) * z (e n)) F) (d : ℤ) :
    HasSum (fun n ↦ if e n = d then c n else 0) (km_co F d) := by
  refine (hasSum_CT (h.mul_right (z (-d)))).congr_fun fun n ↦ ?_
  rw [mul_assoc, ← z_add, CT_ι_mul_z]
  by_cases hn : e n = d
  · simp only [hn, add_neg_cancel, ↓reduceIte]
  · have : ¬ e n + -d = 0 := fun h' ↦ hn (by linarith)
    simp only [hn, this, ↓reduceIte]

lemma km_co_at {α : Type*} {c : α → K⟦X⟧} {e : α → ℤ} (he : Function.Injective e)
    {F : ZR K} (h : HasSum (fun n ↦ ι (c n) * z (e n)) F) (n : α) : km_co F (e n) = c n := by
  classical
  refine (km_co_of_hasSum h (e n)).unique ((hasSum_ite_eq n (c n)).congr_fun fun m ↦ ?_)
  simp only [he.eq_iff]
  split_ifs with hm <;> simp [hm]

lemma km_Q_pow (m : ℕ) : (Q : ZR K) ^ m = ι (X ^ (2 * m)) := by
  rw [map_pow, ι_X, pow_mul]; rfl

lemma km_hasSum_thp :
    HasSum (fun c : ℤ ↦ ι ((X : K⟦X⟧) ^ (c.natAbs ^ 2)) * z (2 * c)) (km_thp : ZR K) := by
  have h := (km_hasSum_Vf (K := K) (ε := -X) (by simp)).summable.hasSum
  rw [← km_thp_eq] at h
  refine h.congr_fun fun c ↦ ?_
  rw [km_Vf_negX, map_pow, ι_X]

lemma km_hasSum_thm :
    HasSum (fun c : ℤ ↦ ι ((c.negOnePow : K⟦X⟧) * X ^ (c.natAbs ^ 2)) * z (2 * c))
      (km_thm : ZR K) := by
  have h := (km_hasSum_Vf (K := K) (ε := X) isTopNil_X).summable.hasSum
  refine h.congr_fun fun c ↦ ?_
  rw [km_Vf, map_mul, map_pow, ι_X, map_intCast]

lemma km_hasSum_tht :
    HasSum (fun c : ℤ ↦ ι ((X : K⟦X⟧) ^ (2 * km_tri c)) * z (2 * c + 1)) (km_tht : ZR K) := by
  rw [km_tht_eq]
  refine ((km_hasSum_Tf (K := K)).summable.hasSum.mul_left (z 1)).congr_fun fun c ↦ ?_
  rw [km_Tf, km_Q_pow, mul_left_comm, ← z_add, add_comm (1 : ℤ)]

lemma km_e_inj (p : ℤ) : Function.Injective (fun c : ℤ ↦ 2 * c + p) := fun a b h ↦ by
  simp only at h; omega

lemma km_co_thp_0 : km_co (km_thp : ZR K) 0 = 1 := by
  simpa using km_co_at (fun a b h ↦ by simpa using h) (km_hasSum_thp (K := K)) (0 : ℤ)

lemma km_co_thp_2 : km_co (km_thp : ZR K) 2 = X := by
  simpa using km_co_at (fun a b h ↦ by simpa using h) (km_hasSum_thp (K := K)) (1 : ℤ)

lemma km_co_thm_0 : km_co (km_thm : ZR K) 0 = 1 := by
  simpa using km_co_at (fun a b h ↦ by simpa using h) (km_hasSum_thm (K := K)) (0 : ℤ)

lemma km_co_thm_2 : km_co (km_thm : ZR K) 2 = -X := by
  simpa using km_co_at (fun a b h ↦ by simpa using h) (km_hasSum_thm (K := K)) (1 : ℤ)

lemma km_co_tht_1 : km_co (km_tht : ZR K) 1 = 1 := by
  simpa [km_tri] using km_co_at (km_e_inj 1) (km_hasSum_tht (K := K)) (0 : ℤ)

lemma km_co_tht_3 : km_co (km_tht : ZR K) 3 = X ^ 2 := by
  simpa [km_tri] using km_co_at (km_e_inj 1) (km_hasSum_tht (K := K)) (1 : ℤ)

/-- `(Q; Q)_∞`, `(∓s; Q)_∞`, `(−Q; Q)_∞` in `K[[s]]`. -/
noncomputable abbrev km_Pinf : K⟦X⟧ := ((X : K⟦X⟧) ^ 2; X ^ 2)_∞
noncomputable abbrev km_Am : K⟦X⟧ := (-X; (X : K⟦X⟧) ^ 2)_∞
noncomputable abbrev km_Ap : K⟦X⟧ := (X; (X : K⟦X⟧) ^ 2)_∞
noncomputable abbrev km_Cq : K⟦X⟧ := (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞

lemma km_ι_Pinf : ι (km_Pinf (K := K)) = (Q; Q)_∞ := by
  rw [map_qPochhammerInf (ι (K := K)) km_continuous_ι _ isTopNil_X2, map_pow, ι_X, ← Q]

lemma km_ι_Am : ι (km_Am (K := K)) = (-X; Q)_∞ := by
  rw [map_qPochhammerInf (ι (K := K)) km_continuous_ι _ isTopNil_X2, map_pow, map_neg, ι_X, ← Q]

lemma km_ι_Ap : ι (km_Ap (K := K)) = (X; Q)_∞ := by
  rw [map_qPochhammerInf (ι (K := K)) km_continuous_ι _ isTopNil_X2, map_pow, ι_X, ← Q]

lemma km_ι_Cq : ι (km_Cq (K := K)) = (-Q; Q)_∞ := by
  rw [map_qPochhammerInf (ι (K := K)) km_continuous_ι _ isTopNil_X2, map_pow, map_neg, map_pow,
    ι_X, ← Q]

lemma km_Pinf_ne : (km_Pinf : K⟦X⟧) ≠ 0 := fun h ↦ by
  have hu := ((isUnit_qPochhammerInf (isTopNil_X2 (K := K)) isTopNil_X2).map constantCoeff)
  rw [← km_Pinf, h, map_zero] at hu
  exact not_isUnit_zero hu

lemma km_X_ne : (X : K⟦X⟧) ≠ 0 := X_ne_zero

/-- `k = 2`: `(Q)∞·ξ_{ρ−1} = 1`. -/
lemma km_xi_k2 (h2 : (2 : K) ≠ 0) (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = 2) :
    (km_Pinf : K⟦X⟧) * km_ξ 2 ρ (ρ - 1) = 1 := by
  have hT := theorem152_k2 h2 ρ hρ
  rw [← km_ι_Pinf] at hT
  have hS : HasSum (fun n : ℤ ↦ ι ((X : K⟦X⟧) ^ (2 * (n ^ 2 + (ρ - 1) * n).toNat)) *
      z (2 * n + (ρ - 1))) (∑' n, km_thf (ρ - 1) n) :=
    (km_hasSum_thf (K := K) (by omega)).congr_fun fun n ↦ by rw [km_thf, km_Q_pow]
  have h := km_co_at (km_e_inj (ρ - 1)) hS 0
  rw [show (∑' n, km_thf (ρ - 1) n : ZR K) = ∑' n : ℤ, (Q : ZR K) ^ (n ^ 2 +
    (ρ - 1) * n).toNat * z (2 * n + (ρ - 1)) from rfl, ← hT, km_co_ι_mul] at h
  simpa using h

/-- `k = 3`, `ρ = 1`: `2(Q)∞ξ₀ = (−s; Q)∞ + (s; Q)∞`, `2(Q)∞ξ₂ = s((−s; Q)∞ − (s; Q)∞)`. -/
lemma km_xi_k3_1 (h2 : (2 : K) ≠ 0) :
    2 * (km_Pinf : K⟦X⟧) * km_ξ 3 1 0 = km_Am + km_Ap ∧
      2 * (km_Pinf : K⟦X⟧) * km_ξ 3 1 2 = X * (km_Am - km_Ap) := by
  have hT := (theorem152_k3 (K := K) h2).1
  rw [← km_ι_Pinf, ← km_ι_Am, ← km_ι_Ap, show (2 : ZR K) = ι 2 from (map_ofNat ι 2).symm,
    ← map_mul] at hT
  have key : ∀ d, 2 * (km_Pinf : K⟦X⟧) * km_ξ 3 1 d =
      km_Am * km_co km_thp d + km_Ap * km_co km_thm d :=
    fun d ↦ by
      have := congrArg (fun F ↦ km_co F d) hT
      simpa only [km_co_add, km_co_ι_mul, km_ξ] using this
  refine ⟨?_, ?_⟩
  · rw [key, km_co_thp_0, km_co_thm_0, mul_one, mul_one]
  · rw [key, km_co_thp_2, km_co_thm_2]; ring

/-- `k = 3`, `ρ = 3`: `2s(Q)∞ξ₀ = (−s; Q)∞ − (s; Q)∞`, `2(Q)∞ξ₂ = (−s; Q)∞ + (s; Q)∞`. -/
lemma km_xi_k3_3 (h2 : (2 : K) ≠ 0) :
    2 * X * (km_Pinf : K⟦X⟧) * km_ξ 3 3 0 = km_Am - km_Ap ∧
      2 * (km_Pinf : K⟦X⟧) * km_ξ 3 3 2 = km_Am + km_Ap := by
  have hT := (theorem152_k3 (K := K) h2).2.1
  rw [← km_ι_Pinf, ← km_ι_Am, ← km_ι_Ap, ← ι_X, show (2 : ZR K) = ι 2 from (map_ofNat ι 2).symm,
    ← map_mul, ← map_mul] at hT
  have key : ∀ d, 2 * X * (km_Pinf : K⟦X⟧) * km_ξ 3 3 d =
      km_Am * km_co km_thp d - km_Ap * km_co km_thm d :=
    fun d ↦ by
      have := congrArg (fun F ↦ km_co F d) hT
      simpa only [km_co_sub, km_co_ι_mul, km_ξ] using this
  refine ⟨?_, ?_⟩
  · rw [key, km_co_thp_0, km_co_thm_0, mul_one, mul_one]
  · have h := key 2
    rw [km_co_thp_2, km_co_thm_2] at h
    refine mul_left_cancel₀ (km_X_ne (K := K)) ?_
    linear_combination h

/-- `k = 3`, `ρ = 2`: `(Q)∞ξ₁ = (−Q; Q)∞`, `ξ₃ = Q·ξ₁`. -/
lemma km_xi_k3_2 (h2 : (2 : K) ≠ 0) :
    (km_Pinf : K⟦X⟧) * km_ξ 3 2 1 = km_Cq ∧ km_ξ (K := K) 3 2 3 = X ^ 2 * km_ξ 3 2 1 := by
  have hT := (theorem152_k3 (K := K) h2).2.2
  rw [← km_ι_Pinf, ← km_ι_Cq] at hT
  have key : ∀ d, (km_Pinf : K⟦X⟧) * km_ξ 3 2 d = km_Cq * km_co km_tht d := fun d ↦ by
    have := congrArg (fun F ↦ km_co F d) hT
    simpa only [km_co_ι_mul, km_ξ] using this
  have h1 := key 1
  rw [km_co_tht_1, mul_one] at h1
  refine ⟨h1, mul_left_cancel₀ (km_Pinf_ne (K := K)) ?_⟩
  rw [key, km_co_tht_3]; linear_combination (-X ^ 2 : K⟦X⟧) * h1

lemma km_xi_par (h2 : (2 : K) ≠ 0) {k : ℕ} {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ)
    (hd : (d - (ρ - 1)) % 2 = 1) : km_ξ (K := K) k ρ d = 0 :=
  (theorem150 h2 k ρ hρ1 hρ).2.2 d (by omega)

/-- Corollary 31 (a): for `k = 2`, `(Q)∞·𝔑_{r,ρ}[F] = 𝔞_{r,ρ−1}`, generic in `F`. -/
lemma km_cor31_a (h2 : (2 : K) ≠ 0) (F : ZR K) (r : ℕ) (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = 2) :
    HasSum (fun n : ℤ ↦ ((sL : K⸨X⸩) ^ 2) ^ (n ^ 2 + (ρ - 1) * n) *
      ∑ i ∈ range r, km_Lp (km_co F (-((ρ - 1) + 2 * n + (r - 1) - 2 * i))))
      (km_Lp km_Pinf * km_Lp (CT (F * km_Xk 2 r ρ))) := by
  have hρ1 : 1 ≤ ρ := by omega
  have hρ2 : ρ ≤ (2 : ℕ) := by push_cast; omega
  obtain ⟨T, hT, hsum⟩ := km_T151_ii h2 F (le_refl 2) r hρ1 hρ2
  set d₁ : Fin (2 * (2 - 1)) := ⟨(ρ - 1).toNat, by omega⟩
  have hd₁ : ((d₁ : ℕ) : ℤ) = ρ - 1 := by simp only [d₁]; omega
  have h0 : ∀ d₀ : Fin (2 * (2 - 1)), d₀ ≠ d₁ → T d₀ = 0 := fun d₀ hne ↦ by
    have hx : km_ξ (K := K) 2 ρ d₀ = 0 := km_xi_par h2 hρ1 hρ2 _ (by
      have := d₀.2
      have : (d₀ : ℕ) ≠ d₁ := fun h ↦ hne (Fin.ext h)
      simp only [d₁] at this
      omega)
    refine (hT d₀).unique (hasSum_zero.congr_fun fun n ↦ ?_)
    rw [hx, map_zero, zero_mul, zero_mul]
  rw [hsum, Finset.sum_eq_single d₁ (fun d₀ _ h ↦ h0 d₀ h) (by simp)]
  refine ((hT d₁).mul_left (km_Lp km_Pinf)).congr_fun fun n ↦ ?_
  have h1 : km_Lp (km_Pinf (K := K)) * km_Lp (km_ξ 2 ρ (d₁ : ℕ)) = 1 := by
    rw [← map_mul, hd₁, km_xi_k2 h2 ρ hρ, map_one]
  rw [hd₁]
  rw [hd₁] at h1
  push_cast
  rw [one_mul]
  linear_combination (-(((sL : K⸨X⸩) ^ 2) ^ (n ^ 2 + (ρ - 1) * n) *
    ∑ i ∈ range r, km_Lp (km_co F (-((ρ - 1) + 2 * n + (r - 1) - 2 * i))))) * h1

/-- **Corollary 31** (v158): (a) `k = 2`: `𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞`,
`𝔑_{r,ρ}[b] = 𝔟_{r,ρ−1}/(Q)∞` with the single theta series `𝔞`, `𝔟` of Theorem 151 (ii)
(`(Q)∞ξ_{ρ−1} = 1`); (b) `k = 3`: `𝔑_{r,ρ}[a] = Σ_{d₀=0}^{3} ξ_{d₀}·𝔞_{r,d₀}` (and the same
for `b`) with `ξ₀ = χ₊/(Q)∞`, `ξ₂ = Q·χ₋/(Q)∞` for `ρ = 1`; `ξ₁ = (−Q; Q)∞/(Q)∞`, `ξ₃ = Q·ξ₁`
for `ρ = 2`; `ξ₀ = χ₋/(Q)∞`, `ξ₂ = χ₊/(Q)∞` for `ρ = 3`; the other `ξ_{d₀}` vanish.

Scope: in `K((s))` and `K[[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `r ≥ 0`; stated for
`CT[F·𝒳_{r,ρ}]` with `F = 𝒜` (`= 𝔑_{r,ρ}[a]`) or `F = s·ℬ` (`= s·𝔑_{r,ρ}[b]`), see
`theorem151` (i); in (a) multiplied by `(Q)∞`, with `α(d) = [z^{−d}]F`; in (b)
`χ₊ = ((−s; Q)∞ + (s; Q)∞)/2`, `χ₋ = ((−s; Q)∞ − (s; Q)∞)/(2s)` enter through
`2(Q)∞ξ₀ = (−s; Q)∞ + (s; Q)∞` etc. (`km_Am = (−s; Q)∞`, `km_Ap = (s; Q)∞`, `km_Cq = (−Q; Q)∞`,
`km_Pinf = (Q)∞`); the sum over `d₀` as in `theorem151` (ii). From Theorem 151 and Theorem 152.

[formalises: v158 Corollary 31] -/
theorem corollary31 (h2 : (2 : K) ≠ 0) :
    -- (a)
    (∀ ρ : ℤ, ρ = 1 ∨ ρ = 2 → (km_Pinf : K⟦X⟧) * km_ξ 2 ρ (ρ - 1) = 1 ∧
      ∀ r : ℕ, ∀ F ∈ ({km_𝒜, km_sℬ} : Set (ZR K)),
      HasSum (fun n : ℤ ↦ ((sL : K⸨X⸩) ^ 2) ^ (n ^ 2 + (ρ - 1) * n) *
        ∑ i ∈ range r, km_Lp (km_co F (-((ρ - 1) + 2 * n + (r - 1) - 2 * i))))
        (km_Lp km_Pinf * km_Lp (CT (F * km_Xk 2 r ρ)))) ∧
    -- (b)
    ((2 * (km_Pinf : K⟦X⟧) * km_ξ 3 1 0 = km_Am + km_Ap ∧
        2 * (km_Pinf : K⟦X⟧) * km_ξ 3 1 2 = X * (km_Am - km_Ap) ∧
        km_ξ (K := K) 3 1 1 = 0 ∧ km_ξ (K := K) 3 1 3 = 0) ∧
      ((km_Pinf : K⟦X⟧) * km_ξ 3 2 1 = km_Cq ∧ km_ξ (K := K) 3 2 3 = X ^ 2 * km_ξ 3 2 1 ∧
        km_ξ (K := K) 3 2 0 = 0 ∧ km_ξ (K := K) 3 2 2 = 0) ∧
      (2 * X * (km_Pinf : K⟦X⟧) * km_ξ 3 3 0 = km_Am - km_Ap ∧
        2 * (km_Pinf : K⟦X⟧) * km_ξ 3 3 2 = km_Am + km_Ap ∧
        km_ξ (K := K) 3 3 1 = 0 ∧ km_ξ (K := K) 3 3 3 = 0) ∧
      ∀ ρ : ℤ, 1 ≤ ρ → ρ ≤ 3 → ∀ r : ℕ, ∀ F ∈ ({km_𝒜, km_sℬ} : Set (ZR K)),
        ∃ T : Fin 4 → K⸨X⸩,
        (∀ d₀ : Fin 4, HasSum (fun n : ℤ ↦ km_Lp (km_ξ 3 ρ d₀) *
          ((sL : K⸨X⸩) ^ 2) ^ (2 * n ^ 2 + d₀ * n) *
          ∑ i ∈ range r, km_Lp (km_co F (-((d₀ : ℤ) + 4 * n + (r - 1) - 2 * i)))) (T d₀)) ∧
        km_Lp (CT (F * km_Xk 3 r ρ)) = ∑ d₀, T d₀) := by
  have p3 : ∀ ρ : ℤ, 1 ≤ ρ → ρ ≤ 3 → ∀ d, (d - (ρ - 1)) % 2 = 1 → km_ξ (K := K) 3 ρ d = 0 :=
    fun ρ h1 h3 d hd ↦ km_xi_par h2 h1 (by push_cast; omega) d hd
  refine ⟨fun ρ hρ ↦ ⟨km_xi_k2 h2 ρ hρ, fun r F _ ↦ km_cor31_a h2 F r ρ hρ⟩,
    ⟨(km_xi_k3_1 h2).1, (km_xi_k3_1 h2).2, p3 1 le_rfl (by norm_num) 1 (by norm_num),
      p3 1 le_rfl (by norm_num) 3 (by norm_num)⟩,
    ⟨(km_xi_k3_2 h2).1, (km_xi_k3_2 h2).2, p3 2 (by norm_num) (by norm_num) 0 (by norm_num),
      p3 2 (by norm_num) (by norm_num) 2 (by norm_num)⟩,
    ⟨(km_xi_k3_3 h2).1, (km_xi_k3_3 h2).2, p3 3 (by norm_num) le_rfl 1 (by norm_num),
      p3 3 (by norm_num) le_rfl 3 (by norm_num)⟩, fun ρ h1 h3 r F _ ↦ ?_⟩
  obtain ⟨T, hT, hs⟩ := km_T151_ii h2 F (show 2 ≤ 3 by norm_num) r h1 (by push_cast; omega)
  refine ⟨T, fun d₀ ↦ (hT d₀).congr_fun fun n ↦ ?_, hs⟩
  congr 4

end MockTheta.KM
