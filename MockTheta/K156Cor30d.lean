module

public import MockTheta.K157T151
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156 Corollary 30 (d): the lower bounds for the orders of `ξ_d` and `Y_κ(r, ρ)`; Corollary 30
whole
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma km_dvd_of_Lp {a g : K⟦X⟧} {j : ℤ} {e : ℕ} (he : (e : ℤ) ≤ j)
    (h : km_Lp a = sL ^ j * km_Lp g) : (X : K⟦X⟧) ^ e ∣ a := by
  refine ⟨X ^ (j - e).toNat * g, km_Lp_injective ?_⟩
  rw [h, map_mul, map_mul, map_pow, map_pow, km_Lp_X, ← mul_assoc, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add₀ km_sL_ne, Int.toNat_of_nonneg (by omega)]
  congr 2; ring

/-- Orthogonality: `CT[Θ·H_κ·𝒳_{r,ρ}] = 2Y_κ(r, ρ)`. -/
lemma km_CT_Θ_H_Xk (k κ : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) :
    CT (Θ * H κ * km_Xk k r ρ : ZR K) = 2 * Y k κ r ρ := by
  have h := hasSum_CT ((km_hasSum_Xk (K := K) k r ρ hρ).mul_left (Θ * H κ))
  have e : ∀ j, CT (Θ * H κ * (ι (Y k j r ρ * Pinv j) * H j) : ZR K) =
      Y k j r ρ * Pinv j * CT (Θ * (H κ * H j)) := fun j ↦ by
    rw [← CT_ι_mul]; congr 1; ring
  simp only [e] at h
  have hs := hasSum_single (f := fun j ↦ Y k j r ρ * Pinv j * CT (Θ * (H κ * H j) : ZR K)) κ
    fun j hj ↦ by
      rcases lt_or_gt_of_ne hj with hj | hj
      · rw [CT_Θ_H_H_lt _ _ hj, mul_zero]
      · rw [mul_comm (H κ), CT_Θ_H_H_lt _ _ hj, mul_zero]
  rw [h.unique hs, CT_Θ_H_sq, mul_comm (2 : K⟦X⟧), ← mul_assoc, mul_assoc (Y k κ r ρ),
    mul_comm (Pinv κ), poch_mul_Pinv, mul_one, mul_comm]

/-- Corollary 30 (d), first half: from lower bounds `m(d₀)` (in `s`) for the orders of the
`ξ_{d₀}`, `0 ≤ d₀ < 2(k−1)`, and `C ≥ d₀² − 2(k−1)m(d₀)`: `ord_s ξ_d ≥ (d² − C)/(2(k−1))`. -/
lemma km_cor30_d1 (h2 : (2 : K) ≠ 0) {k : ℕ} (hk : 2 ≤ k) {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k)
    (m : ℤ → ℕ) (Cb : ℤ)
    (hm : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → (X : K⟦X⟧) ^ m d₀ ∣ km_ξ k ρ d₀)
    (hC : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → d₀ ^ 2 - 2 * ((k : ℤ) - 1) * m d₀ ≤ Cb)
    (d : ℤ) (e : ℕ) (he : 2 * ((k : ℤ) - 1) * e ≤ d ^ 2 - Cb) :
    (X : K⟦X⟧) ^ e ∣ km_ξ k ρ d := by
  set N : ℤ := (k : ℤ) - 1 with hN
  have hN1 : 1 ≤ N := by omega
  set d₀ := d % (2 * N)
  set n := d / (2 * N)
  have h0 : 0 ≤ d₀ := Int.emod_nonneg _ (by omega)
  have h1 : d₀ < 2 * N := Int.emod_lt_of_pos _ (by omega)
  have hd : d = d₀ + 2 * N * n := (Int.emod_add_mul_ediv d (2 * N)).symm
  obtain ⟨g, hg⟩ := hm d₀ h0 h1
  have hC0 := hC d₀ h0 h1
  have hrel := km_cor30_a h2 hρ1 hρ d₀ n
  rw [← hd, hg, map_mul, map_pow, km_Lp_X, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← mul_assoc, ← zpow_add₀ km_sL_ne] at hrel
  refine km_dvd_of_Lp ?_ hrel
  have key : d ^ 2 - d₀ ^ 2 = 4 * N * (N * n ^ 2 + d₀ * n) := by rw [hd]; ring
  have : 2 * N * (e : ℤ) ≤ 2 * N * ((2 : ℕ) * (N * n ^ 2 + d₀ * n) + m d₀) := by
    push_cast; nlinarith
  have := le_of_mul_le_mul_left this (by omega)
  push_cast at this ⊢
  linarith

/-- Corollary 30 (d), second half: `ord_s Y_κ(r, ρ) ≥ ((κ − r + 1)² − C)/(2(k−1))` for `r ≥ 1`,
`κ ≥ r − 1`. -/
lemma km_cor30_d2 (h2 : (2 : K) ≠ 0) {k : ℕ} (hk : 2 ≤ k) {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k)
    (m : ℤ → ℕ) (Cb : ℤ)
    (hm : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → (X : K⟦X⟧) ^ m d₀ ∣ km_ξ k ρ d₀)
    (hC : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → d₀ ^ 2 - 2 * ((k : ℤ) - 1) * m d₀ ≤ Cb)
    (r κ : ℕ) (hr : 1 ≤ r) (hκ : r - 1 ≤ κ) (e : ℕ)
    (he : 2 * ((k : ℤ) - 1) * e ≤ ((κ : ℤ) - r + 1) ^ 2 - Cb) :
    (X : K⟦X⟧) ^ e ∣ Y k κ r ρ := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have hS := hasSum_CT ((km_hasSum_co (km_Xk (K := K) k r ρ)).mul_left (Θ * H κ))
  rw [km_CT_Θ_H_Xk k κ r ρ hρa] at hS
  have h2Y : (X : K⟦X⟧) ^ e ∣ 2 * Y k κ r ρ := by
    refine km_dvd_of_hasSum hS fun N ↦ ?_
    rw [show (Θ * H κ * (ι (km_co (km_Xk k r ρ) N) * z N) : ZR K) =
      Θ * (H κ * (ι (km_co (km_Xk k r ρ) N) * z N)) by ring, CT_Θ_H_ι_z]
    by_cases hN : |N| < κ
    · rw [μ_small _ _ hN, mul_zero]; exact dvd_zero _
    refine dvd_mul_of_dvd_left ?_ _
    rw [km_co_Xk_r h2 k r ρ hρ1 hρ]
    refine dvd_sum fun i hi ↦ km_cor30_d1 h2 hk hρ1 hρ m Cb hm hC _ e (he.trans ?_)
    have hi' := mem_range.1 hi
    have hκr : (0 : ℤ) ≤ (κ : ℤ) - r + 1 := by omega
    have hb : (κ : ℤ) - r + 1 ≤ |N - (r - 1) + 2 * i| := by
      rw [not_lt] at hN
      rcases abs_cases N with ⟨hN1, _⟩ | ⟨hN1, _⟩ <;> rw [le_abs] <;> omega
    nlinarith [abs_nonneg (N - (r - 1) + 2 * (i : ℤ)), sq_abs (N - (r - 1) + 2 * (i : ℤ))]
  obtain ⟨g, hg⟩ := h2Y
  refine ⟨PowerSeries.C (2⁻¹ : K) * g, ?_⟩
  have h2' : (PowerSeries.C (2⁻¹ : K) : K⟦X⟧) * 2 = 1 := by
    rw [show (2 : K⟦X⟧) = PowerSeries.C (2 : K) from rfl, ← map_mul, inv_mul_cancel₀ h2, map_one]
  calc Y k κ r ρ = PowerSeries.C (2⁻¹ : K) * 2 * Y k κ r ρ := by rw [h2', one_mul]
    _ = _ := by rw [mul_assoc, hg]; ring

/-- **Corollary 30 (d)** (v156): with `C` at least `d₀²/(4(k−1)) − ord ξ_{d₀}` for every
`0 ≤ d₀ ≤ 2k − 3` with `ξ_{d₀} ≠ 0` (in particular the maximum of the text):
`ord ξ_d ≥ d²/(4(k−1)) − C` for every `d`, and `ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k−1)) − C`
for `r ≥ 1`, `κ ≥ r − 1`.

Scope: in `K[[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 2`, `1 ≤ ρ ≤ k`; orders in `s`
(twice those in `Q`) and cleared of denominators: the hypothesis is given by lower bounds
`m(d₀)` for `ord_s ξ_{d₀}` (`s^{m(d₀)} ∣ ξ_{d₀}`; for `ξ_{d₀} = 0` every `m(d₀)` is allowed,
which is the restriction to `ξ_{d₀} ≠ 0`) and an integer `C' ≥ d₀² − 2(k−1)m(d₀)`
(`C' = 4(k−1)C`), the conclusions as `s^e ∣ ξ_d` whenever `2(k−1)e ≤ d² − C'` and
`s^e ∣ Y_κ(r, ρ)` whenever `2(k−1)e ≤ (κ − r + 1)² − C'`. The second half uses
`𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ}` (`km_Xk_U`) and the orthogonality `CT[Θ·H_κ·𝒳_{r,ρ}] = 2Y_κ(r, ρ)`.

[formalises: v156 Corollary 30 (d)] -/
theorem corollary30_d (h2 : (2 : K) ≠ 0) {k : ℕ} (hk : 2 ≤ k) {ρ : ℤ} (hρ1 : 1 ≤ ρ)
    (hρ : ρ ≤ k) (m : ℤ → ℕ) (Cb : ℤ)
    (hm : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → (X : K⟦X⟧) ^ m d₀ ∣ km_ξ k ρ d₀)
    (hC : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → d₀ ^ 2 - 2 * ((k : ℤ) - 1) * m d₀ ≤ Cb) :
    (∀ (d : ℤ) (e : ℕ), 2 * ((k : ℤ) - 1) * e ≤ d ^ 2 - Cb → (X : K⟦X⟧) ^ e ∣ km_ξ k ρ d) ∧
    (∀ (r κ e : ℕ), 1 ≤ r → r - 1 ≤ κ → 2 * ((k : ℤ) - 1) * e ≤ ((κ : ℤ) - r + 1) ^ 2 - Cb →
      (X : K⟦X⟧) ^ e ∣ Y k κ r ρ) :=
  ⟨fun d e he ↦ km_cor30_d1 h2 hk hρ1 hρ m Cb hm hC d e he,
    fun r κ e hr hκ he ↦ km_cor30_d2 h2 hk hρ1 hρ m Cb hm hC r κ hr hκ e he⟩

/-- **Corollary 30** (v156), all parts: (a)–(c) and `k = 1` as in `corollary30`, (d) as in
`corollary30_d`.

Scope: as in `corollary30` and `corollary30_d` (`K` a field with `2 ≠ 0`, `Q = s²`,
`1 ≤ ρ ≤ k`; (d) for `k ≥ 2`, with orders in `s`, cleared of denominators).

[formalises: v156 Corollary 30] -/
theorem corollary30_whole (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    type_of% (corollary30 (K := K) h2 k ρ hρ1 hρ) ∧
    ∀ (hk : 2 ≤ k) (m : ℤ → ℕ) (Cb : ℤ)
      (hm : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) → (X : K⟦X⟧) ^ m d₀ ∣ km_ξ k ρ d₀)
      (hC : ∀ d₀ : ℤ, 0 ≤ d₀ → d₀ < 2 * ((k : ℤ) - 1) →
        d₀ ^ 2 - 2 * ((k : ℤ) - 1) * m d₀ ≤ Cb),
      type_of% (corollary30_d (K := K) h2 hk hρ1 hρ m Cb hm hC) :=
  ⟨corollary30 h2 k ρ hρ1 hρ, fun hk m Cb hm hC ↦ corollary30_d h2 hk hρ1 hρ m Cb hm hC⟩

end MockTheta.KM
