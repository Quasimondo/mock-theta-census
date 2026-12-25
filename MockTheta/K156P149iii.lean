module

public import MockTheta.K156P149
public import MockTheta.K156Cor30d
public import MockTheta.K158Cor31
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem

/-!
# v156 Lemma P149 (iii): `N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂` with `N₂ ∈ 𝒢`; Lemma P149 whole

`N₂ = L·𝒳_{1,ρ}` (Lemma P150) is Gaussian: `L` is a product of three Gaussian series (Euler's
expansion of `(x; Q)∞`), `𝒳_{1,ρ}` is Gaussian by Corollary 30 (d) (`𝒳_{1,1} = 1` for `k = 1`),
and `𝒢` is closed under products.
-/

@[expose] public section

open PowerSeries Finset Filter Topology WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- Gaussian elements of `K[z, z⁻¹][[s]]`: `s^e ∣ [z^d]F` whenever `αe + C ≤ d²`. -/
def km_GZ (F : ZR K) : Prop :=
  ∃ α C : ℕ, 0 < α ∧ ∀ (d : ℤ) (e : ℕ), (α * e + C : ℤ) ≤ d ^ 2 → (X : K⟦X⟧) ^ e ∣ km_co F d

lemma km_GZ_IsG {F : ZR K} (h : km_GZ F) : km_IsG (fun d ↦ km_Lp (km_co F d)) := by
  obtain ⟨α, C, hα, h⟩ := h
  refine ⟨α, C, hα, fun d e he ↦ ?_⟩
  rcases le_or_gt e 0 with h0 | h0
  · exact (km_v_Lp_le_one _).trans (by rw [← exp_zero, exp_le_exp]; omega)
  · obtain ⟨g, hg⟩ := h d e.toNat (by rw [Int.toNat_of_nonneg h0.le]; linarith)
    change Valued.v (km_Lp (km_co F d)) ≤ _
    rw [hg, map_mul, map_pow, km_Lp_X, map_mul, ← zpow_natCast, km_v_sL_zpow,
      Int.toNat_of_nonneg h0.le]
    exact mul_le_of_le_one_right' (km_v_Lp_le_one g)

/-- The floor of a Gaussian bound. -/
lemma km_GZ_dvd {F : ZR K} {α C : ℕ} (hα : 0 < α)
    (h : ∀ (d : ℤ) (e : ℕ), (α * e + C : ℤ) ≤ d ^ 2 → (X : K⟦X⟧) ^ e ∣ km_co F d) (d : ℤ) :
    (X : K⟦X⟧) ^ ((d ^ 2 - C) / α).toNat ∣ km_co F d := by
  rcases le_or_gt ((d ^ 2 - C) / α) 0 with h0 | h0
  · rw [Int.toNat_of_nonpos h0, pow_zero]; exact one_dvd _
  · refine h d _ ?_
    rw [Int.toNat_of_nonneg h0.le]
    have := Int.ediv_mul_le (d ^ 2 - C) (show (α : ℤ) ≠ 0 by omega)
    linarith

lemma km_GZ_mul {F G : ZR K} (hF : km_GZ F) (hG : km_GZ G) : km_GZ (F * G) := by
  obtain ⟨α₁, C₁, h1, hF⟩ := hF
  obtain ⟨α₂, C₂, h2, hG⟩ := hG
  refine ⟨2 * α₁ * α₂, 2 * α₂ * C₁ + 2 * α₁ * C₂ + 4 * α₁ * α₂, by positivity, fun d e he ↦ ?_⟩
  refine km_dvd_of_hasSum (km_hasSum_co_mul' F G d) fun t ↦ ?_
  set E₁ := ((t ^ 2 - C₁) / α₁).toNat
  set E₂ := (((d - t) ^ 2 - C₂) / α₂).toNat
  refine (pow_dvd_pow _ (show e ≤ E₁ + E₂ from ?_)).trans
    (pow_add (X : K⟦X⟧) E₁ E₂ ▸ mul_dvd_mul (km_GZ_dvd h1 hF t) (km_GZ_dvd h2 hG (d - t)))
  have a1 := Int.lt_ediv_add_one_mul_self (t ^ 2 - C₁) (show (0 : ℤ) < α₁ by omega)
  have a2 := Int.lt_ediv_add_one_mul_self ((d - t) ^ 2 - C₂) (show (0 : ℤ) < α₂ by omega)
  have b1 : ((t ^ 2 - C₁) / α₁ : ℤ) ≤ E₁ := Int.self_le_toNat _
  have b2 : (((d - t) ^ 2 - C₂) / α₂ : ℤ) ≤ E₂ := Int.self_le_toNat _
  have c1 : (t ^ 2 - C₁ : ℤ) < (E₁ + 1) * α₁ := a1.trans_le (by nlinarith)
  have c2 : ((d - t) ^ 2 - C₂ : ℤ) < (E₂ + 1) * α₂ := a2.trans_le (by nlinarith)
  have hα1 : (1 : ℤ) ≤ α₁ := by exact_mod_cast h1
  have hα2 : (1 : ℤ) ≤ α₂ := by exact_mod_cast h2
  have q1 : (t ^ 2 : ℤ) ≤ α₂ * t ^ 2 := by nlinarith [sq_nonneg t]
  have q2 : ((d - t) ^ 2 : ℤ) ≤ α₁ * (d - t) ^ 2 := by nlinarith [sq_nonneg (d - t)]
  have q3 : (d ^ 2 : ℤ) ≤ 2 * (t ^ 2 + (d - t) ^ 2) := by nlinarith [sq_nonneg (2 * t - d)]
  have m1 : α₂ * (t ^ 2 - C₁ : ℤ) ≤ α₂ * ((E₁ + 1) * α₁) := by nlinarith
  have m2 : α₁ * ((d - t) ^ 2 - C₂ : ℤ) ≤ α₁ * ((E₂ + 1) * α₂) := by nlinarith
  push_cast at he
  have : (2 * α₁ * α₂ : ℤ) * e ≤ 2 * α₁ * α₂ * (E₁ + E₂) := by nlinarith
  have hp : (0 : ℤ) < 2 * α₁ * α₂ := by positivity
  exact_mod_cast le_of_mul_le_mul_left this hp

lemma km_GZ_ι (c : K⟦X⟧) : km_GZ (ι c) := by
  refine ⟨1, 1, one_pos, fun d e he ↦ ?_⟩
  have h := km_co_of_hasSum (c := fun _ : Unit ↦ c) (e := fun _ ↦ 0) (F := ι c)
    (by simp [z_zero]) d
  refine km_dvd_of_hasSum h fun _ ↦ ?_
  split_ifs with hd
  · exfalso; rw [← hd] at he; push_cast at he; omega
  · exact dvd_zero _

/-- `(Q²z^{2σ}; Q)∞` is Gaussian (Euler's expansion). -/
lemma km_GZ_poch (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : km_GZ ((z (2 * σ) * Q ^ 2; Q)_∞ : ZR K) := by
  have h := hasSum_qPochhammerInf (z (2 * σ) * Q ^ 2 : ZR K) isTopNil_Q
  have hs : HasSum (fun n : ℕ ↦ ι ((-1) ^ n * Pinv n * X ^ (4 * n + 2 * n.choose 2)) *
      z (2 * σ * n)) ((z (2 * σ) * Q ^ 2; Q)_∞ : ZR K) := by
    refine h.congr_fun fun n ↦ ?_
    rw [qPochhammerInfInner, km_bInv_poch, neg_pow (z (2 * σ) * Q ^ 2), km_zQ2_pow, km_Q_pow]
    simp only [map_mul, map_pow, map_neg, map_one, pow_add, pow_mul]
    ring
  refine ⟨4, 0, by norm_num, fun d e he ↦ ?_⟩
  refine km_dvd_of_hasSum (km_co_of_hasSum hs d) fun n ↦ ?_
  split_ifs with hd
  · refine dvd_mul_of_dvd_right ((pow_dvd_pow _ ?_)) _
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [← hd] at he
    have h4 : (e : ℤ) ≤ n ^ 2 := by
      push_cast at he
      have : (2 * σ * n) ^ 2 = 4 * σ ^ 2 * (n : ℤ) ^ 2 := by ring
      rw [this, hσ2] at he; linarith
    have h5 : e ≤ n ^ 2 := by exact_mod_cast h4
    have hc : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have h6 : n ^ 2 ≤ 4 * n + 2 * n.choose 2 := by
      rw [hc]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]; nlinarith
    omega
  · exact dvd_zero _

/-- `L = (Q)∞(Q²z⁻²; Q)∞(Q²z²; Q)∞` is Gaussian. -/
lemma km_GZ_Lam : km_GZ (km_Lam : ZR K) := by
  rw [km_Lam, ← km_ι_Pinf]
  refine (km_GZ_mul (km_GZ_mul (km_GZ_ι _) ?_) ?_)
  · simpa using km_GZ_poch (K := K) (-1) (by norm_num)
  · simpa using km_GZ_poch (K := K) 1 (by norm_num)

/-- `𝒳_{1,ρ}` is Gaussian. -/
lemma km_GZ_Xk (h2 : (2 : K) ≠ 0) {k : ℕ} {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    km_GZ (km_Xk k 1 ρ : ZR K) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    obtain rfl : ρ = 1 := by push_cast at hρ; omega
    rw [km_X_one h2, ← map_one ι]
    exact km_GZ_ι 1
  · have hd := (corollary30_d (K := K) h2 hk hρ1 hρ (fun _ ↦ 0) (4 * ((k : ℤ) - 1) ^ 2)
      (fun _ _ _ ↦ by rw [pow_zero]; exact one_dvd _) (fun d₀ h0 h1 ↦ by
        push_cast; nlinarith)).1
    refine ⟨2 * (k - 1), 4 * (k - 1) ^ 2, by omega, fun d e he ↦ hd d e ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at he
    linarith

/-- **Lemma P149 (iii)** (v156): there is `N₂ ∈ 𝒢` with
`N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `1 ≤ ρ ≤ k`; `N` is
`km_Nn k ρ`; `𝒢` as `km_IsG` of the coefficient sequence in `K((s))` (`ord_s ≥ (d² − C)/α`), so
`N₂ ∈ 𝒢 ∩ K[z, z⁻¹][[s]]`. The proof is not the addendum's (three divisions by (i) with the zeros
from (ii) and (L3)): `N₂ = L·𝒳_{1,ρ}` from Lemma P150, and `L`, `𝒳_{1,ρ}` (Corollary 30 (d)) are
Gaussian.

[formalises: v156 Lemma P149 (iii)] -/
theorem lemmaP149_iii (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    ∃ N₂ : ZR K, km_IsG (fun d ↦ km_Lp (km_co N₂ d)) ∧
      (km_Nn k ρ : ZR K) = (1 - z (-2)) * ((1 - z 2 * Q) * ((1 - z (-2) * Q) * N₂)) := by
  refine ⟨km_N2 k ρ, km_GZ_IsG (km_GZ_mul km_GZ_Lam (km_GZ_Xk h2 hρ1 hρ)), ?_⟩
  rw [(lemmaP150 (K := K) h2 k ρ hρ1 hρ).2.2.2.2.2.1]
  ring

/-- **Lemma P149** (v156), all three parts: (i) as in `lemmaP149_i`, (ii) as in `lemmaP149_ii`,
(iii) as in `lemmaP149_iii`.

Scope: as in the parts (`K` a field with `2 ≠ 0`, `Q = s²`; (i) coefficientwise in `K((s))`,
(ii), (iii) for `k ≥ 1`, `|ρ| ≤ k` resp. `1 ≤ ρ ≤ k`).

[formalises: v156 Lemma P149] -/
theorem lemmaP149 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (∀ (A : ℤ → K⸨X⸩) (hA : km_IsG A) (m : ℤ), type_of% (lemmaP149_i h2 A hA m)) ∧
    (∀ m b : ℤ, type_of% (lemmaP149_ii (K := K) k ρ (by rw [abs_of_pos (by omega)]; exact hρ)
      m b)) ∧
    type_of% (lemmaP149_iii (K := K) h2 k ρ hρ1 hρ) :=
  ⟨fun A hA m ↦ lemmaP149_i h2 A hA m,
    fun m b ↦ lemmaP149_ii k ρ (by rw [abs_of_pos (by omega)]; exact hρ) m b,
    lemmaP149_iii h2 k ρ hρ1 hρ⟩

end MockTheta.KM
