module

public import MockTheta.K150Bridge
public import MockTheta.Theorem114
import Mathlib.Tactic

/-!
# Corollary 26 (b) of v150 for `𝔴_±` and `𝔳_±`

In `K((s))`, `Q = s²`: the row sums `𝔑_{2,ρ}`, `𝔑_{3,ρ}` of `k = 2` are the single sums `𝔴_±`
(v105) and `𝔳_±` (v104) over the lattice values of `k = 1`, in the base `Q = s²`
(`kf_frakN22`, `kf_frakN21`, `kf_frakN31`, `kf_frakN32`); with the rows of Observation M30 (a)
solved for `𝔑_{r,ρ}` (`kf_rows_inv`) this gives (★₃) of v105 and its analogue for `𝔳_±`.
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.Theorem31 MockTheta.V104
open QSeries.Identities

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K
local notation "𝔷" a:max b:max => expandL (K := K) 2 (zR a b)

/-- `𝔴₊ = Σ_i q^{i²−2i}u_{−2i}/(q)_{2i}` in the base `q`. -/
noncomputable def kf_wPq (q : K⸨X⸩) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, q ^ ((i : ℤ) ^ 2 - 2 * i) * u (2 * i) / (q; q)_(2 * i)

/-- `𝔴₋ = Σ_i q^{i²−i}u_{−2i−1}/(q)_{2i+1}` in the base `q`. -/
noncomputable def kf_wMq (q : K⸨X⸩) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, q ^ ((i : ℤ) ^ 2 - i) * u (2 * i + 1) / (q; q)_(2 * i + 1)

/-- `𝔳₊ = Σ_{i≥1} q^{(i−1)(i−2)}u_{−2i}/(q)_{2i−1}` in the base `q` (`i + 1` for `i`). -/
noncomputable def kf_vPq (q : K⸨X⸩) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, q ^ ((i : ℤ) * (i - 1)) * u (2 * i + 2) / (q; q)_(2 * i + 1)

/-- `𝔳₋ = Σ_i q^{(i−1)²}u_{−2i−1}/(q)_{2i}` in the base `q`. -/
noncomputable def kf_vMq (q : K⸨X⸩) (u : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' i : ℕ, q ^ (((i : ℤ) - 1) ^ 2) * u (2 * i + 1) / (q; q)_(2 * i)

lemma kf_wP_pp (u : ℕ → K⸨X⸩) : V105.wP u = kf_wPq pp u := rfl
lemma kf_wM_pp (u : ℕ → K⸨X⸩) : V105.wM u = kf_wMq pp u := rfl
lemma kf_vP_pp (u : ℕ → K⸨X⸩) : vP u = kf_vPq pp u := rfl
lemma kf_vM_pp (u : ℕ → K⸨X⸩) : vM u = kf_vMq pp u := rfl

lemma kf_Xt_zero (k κ : ℕ) (r ρ : ℤ) (h : ¬ (2 : ℤ) ∣ κ + ρ - r) :
    Xt (K := K) k κ r ρ = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rw [gbq_eq_zero_of_not_dvd _ _ _ fun h' ↦ h ?_, gbq_eq_zero_of_not_dvd _ _ _ fun h' ↦ h ?_]
  · ring
  · have : (κ : ℤ) + ρ - r = (κ + (-ρ - r - 2 * (k + 1) * j)) + 2 * (ρ + (k + 1) * j) := by ring
    rw [this]; exact dvd_add h' (dvd_mul_right _ _)
  · have : (κ : ℤ) + ρ - r = (κ + (ρ - r - 2 * (k + 1) * j)) + 2 * ((k + 1) * j) := by ring
    rw [this]; exact dvd_add h' (dvd_mul_right _ _)

lemma kf_Xt_two (κ : ℕ) (ρ : ℤ) (hρ : ρ = 1 ∨ ρ = 2) (h : (2 : ℤ) ∣ κ + ρ - 2) :
    Xt (K := K) 2 κ 2 ρ = sL ^ (-((κ : ℤ) - 2 + ρ)) := by
  rw [Xt_eq, XX_two_two _ (inv_ne_zero sL_ne_zero) κ ρ hρ h, inv_zpow', zpow_neg]

lemma kf_div2' {a b : ℤ} (h : a = 2 * b) : a / 2 = b := by omega

/-- `𝔑_{2,2} = 𝔴₊`. -/
lemma kf_frakN22 : frakN (K := K) 2 2 2 = kf_wPq Qt kf_U := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i) := fun a b h ↦ by simp only at h; omega
  rw [frakN, ← hinj.tsum_eq, kf_wPq]
  · refine tsum_congr fun i ↦ ?_
    rw [frakT, kf_Xt_two _ _ (Or.inr rfl) (by push_cast; omega), map_Pinv, kf_U, Qt_eq,
      ← zpow_mul, div_eq_mul_inv, kf_div2' (b := 2 * (i : ℤ) ^ 2 - 2 * i) (by push_cast; ring),
      ← zpow_add₀ sL_ne_zero]
    congr 3
    push_cast; ring
  · intro κ hκ
    by_contra h
    refine hκ ?_
    rw [frakT, kf_Xt_zero]
    · simp
    · rintro ⟨d, hd⟩
      exact h ⟨d.toNat, by simp only; omega⟩

/-- `𝔑_{2,1} = Q^{−1/2}𝔴₋`. -/
lemma kf_frakN21 : frakN (K := K) 2 2 1 = sL⁻¹ * kf_wMq Qt kf_U := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b h ↦ by simp only at h; omega
  rw [frakN, ← hinj.tsum_eq, kf_wMq, ← tsum_mul_left]
  · refine tsum_congr fun i ↦ ?_
    rw [frakT, kf_Xt_two _ _ (Or.inl rfl) (by push_cast; omega), map_Pinv, kf_U, Qt_eq,
      ← zpow_mul, div_eq_mul_inv, kf_div2' (b := 2 * (i : ℤ) ^ 2 - 1) (by push_cast; ring),
      ← zpow_add₀ sL_ne_zero,
      show (2 * (i : ℤ) ^ 2 - 1 + -(((2 * i + 1 : ℕ) : ℤ) - 2 + 1)) = -1 + 2 * ((i : ℤ) ^ 2 - i)
        by push_cast; ring, zpow_add₀ sL_ne_zero, zpow_neg_one]
    ring
  · intro κ hκ
    by_contra h
    refine hκ ?_
    rw [frakT, kf_Xt_zero]
    · simp
    · rintro ⟨d, hd⟩
      exact h ⟨d.toNat, by simp only; omega⟩

lemma kf_ratio3 (M : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ 2) :
    Xt (K := K) 2 (M + 1) 3 ρ * 𝓛 (Pinv (M + 1)) =
      ((sL : K⸨X⸩) ^ 2) ^ (3 - ρ - (M + 1 : ℕ)) * Xt 2 M 1 (3 - ρ) * 𝓛 (Pinv M) := by
  have h := Xt_top_ratio (K := K) 2 M ρ (by exact_mod_cast hρ)
  rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num] at h
  exact h

lemma kf_Xt30 (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ 2) : Xt (K := K) 2 0 3 ρ = 0 := by
  rw [Xt_eq]
  have h := XX_zero_top ((sL : K⸨X⸩)⁻¹ ^ 2) 2 ρ (by exact_mod_cast hρ)
  rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num] at h
  exact h

/-- The term `κ = M + 1` of `𝔑_{3,ρ}`. -/
lemma kf_frakT3 (M : ℕ) (ρ : ℤ) (hρ : 1 ≤ ρ ∧ ρ ≤ 2) :
    frakT (K := K) 2 3 ρ (M + 1) =
      sL ^ (((((M + 1 : ℕ) : ℤ) ^ 2 - 2 * (M + 1 : ℕ) - (ρ - 3) ^ 2) / 2)) *
        ((sL : K⸨X⸩) ^ 2) ^ (3 - ρ - (M + 1 : ℕ)) * Xt 2 M 1 (3 - ρ) * kf_U (M + 1) *
        (((Qt : K⸨X⸩); Qt)_M)⁻¹ := by
  rw [frakT, ← map_Pinv, show ∀ a b c d : K⸨X⸩, a * b * c * d = a * c * (b * d) by
    intros; ring, kf_ratio3 M ρ hρ, kf_U]
  ring

/-- `𝔑_{3,1} = Q⁻¹𝔳₊`. -/
lemma kf_frakN31 : frakN (K := K) 2 3 1 = sL ^ (-2 : ℤ) * kf_vPq Qt kf_U := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + 2) := fun a b h ↦ by simp only at h; omega
  rw [frakN, ← hinj.tsum_eq, kf_vPq, ← tsum_mul_left]
  · refine tsum_congr fun i ↦ ?_
    rw [show 2 * i + 2 = (2 * i + 1) + 1 by ring, kf_frakT3 _ 1 (by norm_num),
      show (3 : ℤ) - 1 = 2 by norm_num,
      kf_Xt_one (2 * i + 1) 2 (Or.inr rfl) (by push_cast; omega), Qt_eq,
      ← zpow_natCast (sL : K⸨X⸩) 2,
      ← zpow_mul, ← zpow_mul, mul_one, div_eq_mul_inv,
      kf_div2' (b := 2 * (i : ℤ) ^ 2 + 2 * i - 2) (by push_cast; ring), ← zpow_add₀ sL_ne_zero,
      show 2 * (i : ℤ) ^ 2 + 2 * i - 2 + ((2 : ℕ) : ℤ) * (2 - ((2 * i + 1 + 1 : ℕ) : ℤ)) =
        -2 + 2 * ((i : ℤ) * (i - 1)) by push_cast; ring, zpow_add₀ sL_ne_zero]
    ring
  · intro κ hκ
    by_contra h
    refine hκ ?_
    rcases Nat.even_or_odd κ with ⟨d, hd⟩ | ⟨d, hd⟩
    · obtain rfl | ⟨e, rfl⟩ : d = 0 ∨ ∃ e, d = e + 1 := by
        rcases d with _ | e
        · exact Or.inl rfl
        · exact Or.inr ⟨e, rfl⟩
      · rw [hd, frakT, show 0 + 0 = 0 by rfl, kf_Xt30 1 (by norm_num)]; simp
      · exact absurd ⟨e, by simp only; omega⟩ h
    · rw [frakT, kf_Xt_zero]
      · simp
      · rintro ⟨c, hc⟩; omega

/-- `𝔑_{3,2} = Q^{−3/2}𝔳₋`. -/
lemma kf_frakN32 : frakN (K := K) 2 3 2 = sL ^ (-3 : ℤ) * kf_vMq Qt kf_U := by
  have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + 1) := fun a b h ↦ by simp only at h; omega
  rw [frakN, ← hinj.tsum_eq, kf_vMq, ← tsum_mul_left]
  · refine tsum_congr fun i ↦ ?_
    rw [kf_frakT3 _ 2 (by norm_num), show (3 : ℤ) - 2 = 1 by norm_num,
      kf_Xt_one (2 * i) 1 (Or.inl rfl) (by push_cast; omega), Qt_eq,
      ← zpow_natCast (sL : K⸨X⸩) 2, ← zpow_mul, ← zpow_mul, mul_one, div_eq_mul_inv,
      kf_div2' (b := 2 * (i : ℤ) ^ 2 - 1) (by push_cast; ring), ← zpow_add₀ sL_ne_zero,
      show 2 * (i : ℤ) ^ 2 - 1 + ((2 : ℕ) : ℤ) * (1 - ((2 * i + 1 : ℕ) : ℤ)) =
        -3 + 2 * ((i : ℤ) - 1) ^ 2 by push_cast; ring, zpow_add₀ sL_ne_zero]
    ring
  · intro κ hκ
    by_contra h
    refine hκ ?_
    rw [frakT, kf_Xt_zero]
    · simp
    · rintro ⟨d, hd⟩
      exact h ⟨d.toNat, by simp only; omega⟩

/-- (★₃) of v105 and its analogue for `𝔳_±`, in `K((s))`, `Q = s²`. -/
lemma kf_star3 (h2 : (2 : K) ≠ 0) :
    (kf_wPq Qt kf_U = -(Qt * 𝔷 1 1 * 𝓛 (NminusG 2 3 3)) - 𝔷 0 0 * 𝓛 (NminusG 2 3 1) ∧
      kf_wMq Qt kf_U = -(Qt * 𝔷 1 0 * 𝓛 (NminusG 2 3 3)) - Qt * 𝔷 0 1 * 𝓛 (NminusG 2 3 1)) ∧
    (kf_vPq Qt kf_U = -(Qt ^ 2 * 𝔷 1 0 * 𝓛 (NminusG 2 1 3)) - Qt ^ 2 * 𝔷 0 1 * 𝓛 (NminusG 2 1 1) ∧
      kf_vMq Qt kf_U =
        -(Qt ^ 3 * 𝔷 1 1 * 𝓛 (NminusG 2 1 3)) - Qt ^ 2 * 𝔷 0 0 * 𝓛 (NminusG 2 1 1)) := by
  have hs := sL_ne_zero (K := K)
  obtain ⟨a1, a2⟩ := kf_rows_inv (K := K) h2 2 (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := kf_rows_inv (K := K) h2 3 (by norm_num) (by norm_num)
  norm_num at a1 a2 b1 b2
  rw [kf_frakN21] at a1
  rw [kf_frakN22] at a2
  rw [kf_frakN31] at b1
  rw [kf_frakN32] at b2
  have ew : kf_wMq Qt kf_U = sL * (sL⁻¹ * kf_wMq (K := K) Qt kf_U) := by field_simp
  have ev1 : kf_vPq Qt kf_U = sL ^ 2 * (sL ^ (-2 : ℤ) * kf_vPq (K := K) Qt kf_U) := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have ev2 : kf_vMq Qt kf_U = sL ^ 3 * (sL ^ (-3 : ℤ) * kf_vMq (K := K) Qt kf_U) := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [a2, Qt_eq]; field_simp; ring
  · rw [ew, a1, Qt_eq]; field_simp; ring
  · rw [ev1, b1, Qt_eq]; field_simp; ring
  · rw [ev2, b2, Qt_eq]; field_simp; ring

/-- **Corollary 26 (b)** (v150): (★) of v104,
`𝔲₊ = −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)}`, `𝔲₋ = −Q·z₁₁𝒩⁻_{(5,3)} − z₀₀𝒩⁻_{(5,1)}`, and its analogues:
(★₃) of v105, `𝔴₊ = −Q·z₁₁𝒩⁻_{(3,3)} − z₀₀𝒩⁻_{(3,1)}`, `𝔴₋ = −Q·z₁₀𝒩⁻_{(3,3)} − Q·z₀₁𝒩⁻_{(3,1)}`,
and for `𝔳_±`: `𝔳₊ = −Q²z₁₀𝒩⁻_{(1,3)} − Q²z₀₁𝒩⁻_{(1,1)}`,
`𝔳₋ = −Q³z₁₁𝒩⁻_{(1,3)} − Q²z₀₀𝒩⁻_{(1,1)}` (the rules of `F₃(2, ℓ)` of Theorem 111 solved for
`𝔳_±`).

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `𝔲_±`, `𝔴_±`, `𝔳_±` are the single sums of
v104, v105 over the lattice values of `k = 1` (`uK`) in the base `Q = s²` (`kf_uPq`, `kf_wPq`,
`kf_vPq`, … at `Qt`; at the base `Q = X` these are `uP`, `V105.wP`, `vP`, …, `kf_wP_pp` etc.);
`z_{ab}` Rogers' series at `X ↦ s²`, `𝒩⁻` as `NminusG`. Proof: the rows `r = 1, 2, 3` of
Observation M30 (a) (`corollary26_c`) solved with `C_{ℓ,ρ}` (`kf_rows_inv`) and the row sums
`𝔑_{1,ρ}`, `𝔑_{2,ρ}`, `𝔑_{3,ρ}` identified with `𝔲_±`, `𝔴_±`, `𝔳_±` (`kf_frakN11`, …,
`kf_frakN32`).

[formalises: v150 Corollary 26 (b)] -/
theorem corollary26_b_whole (h2 : (2 : K) ≠ 0) :
    (kf_uPq Qt kf_U = -(𝔷 1 0 * 𝓛 (NminusG 2 5 3)) - 𝔷 0 1 * 𝓛 (NminusG 2 5 1) ∧
      kf_uMq Qt kf_U = -(Qt * 𝔷 1 1 * 𝓛 (NminusG 2 5 3)) - 𝔷 0 0 * 𝓛 (NminusG 2 5 1)) ∧
    (kf_wPq Qt kf_U = -(Qt * 𝔷 1 1 * 𝓛 (NminusG 2 3 3)) - 𝔷 0 0 * 𝓛 (NminusG 2 3 1) ∧
      kf_wMq Qt kf_U = -(Qt * 𝔷 1 0 * 𝓛 (NminusG 2 3 3)) - Qt * 𝔷 0 1 * 𝓛 (NminusG 2 3 1)) ∧
    (kf_vPq Qt kf_U = -(Qt ^ 2 * 𝔷 1 0 * 𝓛 (NminusG 2 1 3)) - Qt ^ 2 * 𝔷 0 1 * 𝓛 (NminusG 2 1 1) ∧
      kf_vMq Qt kf_U =
        -(Qt ^ 3 * 𝔷 1 1 * 𝓛 (NminusG 2 1 3)) - Qt ^ 2 * 𝔷 0 0 * 𝓛 (NminusG 2 1 1)) :=
  ⟨corollary26_b h2, kf_star3 h2⟩

end MockTheta.V152
