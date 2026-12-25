module

public import MockTheta.K156P150
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156 Theorem 150: the quasi-periodicity, symmetry and parity of the first row of the kernel

With the bound of Lemma P150 the two shifted series `P = Σ_d s^{d+2C}ξ_d z^d` (that is
`s^{2C}σ₊𝒳`) and `M = Σ_d s^{2C−d−2(k−1)}ξ_{d+2(k−1)} z^d` (that is `s^{2C}y^{2(k−1)}σ₋𝒳`) are
elements of `K[z, z⁻¹][[s]]`; with `T = Σ_c (−1)^c s^{(c+1)(c+2)} z^{2c}` (`s²σ₊Θ″`) the
relations (RΘ), (RN) give `T·P = T·M` coefficientwise, and `T ≠ 0`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma km_dvd_trade {f : K⟦X⟧} {A B A' B' : ℕ} (h : (X : K⟦X⟧) ^ A ∣ X ^ B * f)
    (hA : A' + B ≤ A + B') : (X : K⟦X⟧) ^ A' ∣ X ^ B' * f := by
  have h1 : (X : K⟦X⟧) ^ (A + B') ∣ X ^ B * (X ^ B' * f) := by
    have := mul_dvd_mul_right h (X ^ B')
    rw [pow_add]; convert this using 1; ring
  have h2 : (X : K⟦X⟧) ^ (B + A') ∣ X ^ B * (X ^ B' * f) :=
    (pow_dvd_pow _ (by omega)).trans h1
  rw [pow_add] at h2
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).1 h2

/-- `s^u·f` (a power series when `s^{−u} ∣ f` for `u < 0`). -/
noncomputable def km_sh (u : ℤ) (f : K⟦X⟧) : K⟦X⟧ := km_dn (-u).toNat (X ^ u.toNat * f)

lemma km_sh_spec {u : ℤ} {f : K⟦X⟧} (h : (X : K⟦X⟧) ^ (-u).toNat ∣ X ^ u.toNat * f) :
    km_Lp (km_sh u f) = (sL : K⸨X⸩) ^ u * km_Lp f := by
  have e := congrArg km_Lp (km_dn_spec h)
  rw [map_mul, map_mul, map_pow, map_pow, km_Lp_X] at e
  rw [km_sh]
  refine mul_left_cancel₀ (pow_ne_zero ((-u).toNat) km_sL_ne) ?_
  rw [e, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ km_sL_ne]
  congr 2; omega

lemma km_sh_dvd {u : ℤ} {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ ((-u).toNat + n) ∣ X ^ u.toNat * f) :
    (X : K⟦X⟧) ^ n ∣ km_sh u f := km_dn_dvd h

section T150

variable (k : ℕ) (ρ : ℤ)

/-- `ξ_d`, the coefficient of `z^d` in `𝒳_{1,ρ}`. -/
noncomputable abbrev km_ξ (d : ℤ) : K⟦X⟧ := km_co (km_Xk k 1 ρ : ZR K) d

/-- The constant of Lemma P150. -/
abbrev km_C (k : ℕ) : ℕ := 4 * k + 4

/-- The coefficients of `P = s^{2C}σ₊𝒳`. -/
noncomputable def km_Pc (d : ℤ) : K⟦X⟧ := km_sh (d + 2 * km_C k) (km_ξ k ρ d)

/-- The coefficients of `M = s^{2C}y^{2(k−1)}σ₋𝒳`. -/
noncomputable def km_Mc (d : ℤ) : K⟦X⟧ :=
  km_sh (2 * km_C k - (d + 2 * (k - 1))) (km_ξ k ρ (d + 2 * (k - 1)))

/-- The coefficients of `T = s²σ₊Θ″`. -/
noncomputable def km_τ (c : ℤ) : K⟦X⟧ :=
  ((c.negOnePow : ℤ) : K⟦X⟧) * X ^ ((c + 1) * (c + 2)).toNat

noncomputable def km_Tσ : ZR K := ∑' c : ℤ, ι (km_τ c) * z (2 * c)

lemma km_hasSum_Tσ : HasSum (fun c : ℤ ↦ ι (km_τ c) * z (2 * c)) (km_Tσ : ZR K) := by
  refine (km_summable (n := fun c : ℤ ↦ ((c + 1) * (c + 2)).toNat) ?_ fun c ↦ ?_).hasSum
  · have := km_tendsto_quad 1 3 2 le_rfl
    refine tendsto_atTop.2 fun b ↦ (tendsto_atTop.1 this b).mono fun c hc ↦ ?_
    rw [show (c + 1) * (c + 2) = 1 * c ^ 2 + 3 * c + 2 by ring]; omega
  · exact ⟨ι (((c.negOnePow : ℤ) : K⟦X⟧)) * z (2 * c), by
      rw [km_τ, map_mul, km_ι_X_pow]; ring⟩

variable {k ρ}

lemma km_dvd_ξ (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    (X : K⟦X⟧) ^ (2 * d.natAbs) ∣ X ^ (2 * km_C k) * km_ξ k ρ d :=
  (lemmaP150 h2 k ρ hρ1 hρ).2.2.2.2.2.2 d

lemma km_Pc_spec (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_Lp (km_Pc k ρ d) = (sL : K⸨X⸩) ^ (d + 2 * km_C k) * km_Lp (km_ξ k ρ d) :=
  km_sh_spec (km_dvd_trade (km_dvd_ξ h2 hρ1 hρ d) (by omega))

lemma km_Pc_dvd (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    (X : K⟦X⟧) ^ d.natAbs ∣ km_Pc k ρ d :=
  km_sh_dvd (km_dvd_trade (km_dvd_ξ h2 hρ1 hρ d) (by omega))

lemma km_Mc_spec (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_Lp (km_Mc k ρ d) = (sL : K⸨X⸩) ^ (2 * km_C k - (d + 2 * (k - 1))) *
      km_Lp (km_ξ k ρ (d + 2 * (k - 1))) :=
  km_sh_spec (km_dvd_trade (km_dvd_ξ h2 hρ1 hρ _) (by omega))

lemma km_Mc_dvd (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    (X : K⟦X⟧) ^ (d + 2 * (k - 1)).natAbs ∣ km_Mc k ρ d :=
  km_sh_dvd (km_dvd_trade (km_dvd_ξ h2 hρ1 hρ _) (by omega))

lemma km_tendsto_natAbs (c : ℤ) : Tendsto (fun d : ℤ ↦ (d + c).natAbs) cofinite atTop := by
  refine tendsto_atTop.2 fun b ↦ eventually_cofinite.2 ?_
  refine (Set.finite_Icc (-c - b) (-c + b)).subset fun d hd ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hd
  rw [Set.mem_Icc]; omega

/-- The coefficients `t_c = (−1)^c Q^{c(c+1)/2}` of `Θ″`. -/
noncomputable def km_tΘ (c : ℤ) : K⟦X⟧ := ((c.negOnePow : ℤ) : K⟦X⟧) * X ^ (2 * km_tri c)

lemma km_hasSum_Θ₀' : HasSum (fun c : ℤ ↦ ι (km_tΘ c) * z (2 * c)) (Θ₀ : ZR K) :=
  km_Θ₀_hasSum.congr_fun fun c ↦ by
    simp [km_Jf, km_tΘ, Q, ← pow_mul, map_mul, km_ι_X_pow]

lemma km_Lp_t (c : ℤ) : km_Lp (km_tΘ (K := K) c) =
    ((c.negOnePow : ℤ) : K⸨X⸩) * (sL : K⸨X⸩) ^ (c * (c + 1)) := by
  rw [km_tΘ, map_mul, map_intCast, map_pow, km_Lp_X, ← zpow_natCast]
  congr 2
  push_cast; rw [km_tri_two]

lemma km_Lp_τ (c : ℤ) : km_Lp (km_τ (K := K) c) =
    ((c.negOnePow : ℤ) : K⸨X⸩) * (sL : K⸨X⸩) ^ ((c + 1) * (c + 2)) := by
  rw [km_τ, map_mul, map_intCast, map_pow, km_Lp_X, ← zpow_natCast]
  congr 2
  have : 0 ≤ (c + 1) * (c + 2) := by
    rcases le_or_gt 0 (c + 1) with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  omega

lemma km_hasSum_N (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (D : ℤ) :
    HasSum (fun c ↦ km_tΘ c * km_ξ k ρ (D - 2 * c)) (km_co (km_Nn k ρ : ZR K) D) := by
  have h := km_hasSum_co_mul km_hasSum_Θ₀' (km_Xk k 1 ρ : ZR K) D
  rwa [km_Θ₀_Xk h2 k ρ hρ1 hρ, ← km_Nn] at h

noncomputable def km_Pσ (k : ℕ) (ρ : ℤ) : ZR K := km_mk (km_Pc k ρ)

noncomputable def km_Mσ (k : ℕ) (ρ : ℤ) : ZR K := km_mk (km_Mc k ρ)

lemma km_co_P (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_co (km_Pσ k ρ : ZR K) d = km_Pc k ρ d :=
  km_co_mk (by simpa using km_tendsto_natAbs (0 : ℤ)) (km_Pc_dvd h2 hρ1 hρ) d

lemma km_co_M (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_co (km_Mσ k ρ : ZR K) d = km_Mc k ρ d :=
  km_co_mk (km_tendsto_natAbs _) (km_Mc_dvd h2 hρ1 hρ) d

/-- `[z^D](T·P) = s^{D+2C+2}·N_D`. -/
lemma km_co_TP (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (D : ℤ) :
    km_Lp (km_co (km_Tσ * km_Pσ k ρ : ZR K) D) =
      (sL : K⸨X⸩) ^ (D + 2 * km_C k + 2) * km_Lp (km_co (km_Nn k ρ : ZR K) D) := by
  have h := hasSum_coe (km_hasSum_co_mul km_hasSum_Tσ (km_Pσ k ρ : ZR K) D)
  have hN := (hasSum_coe (km_hasSum_N h2 hρ1 hρ D)).mul_left ((sL : K⸨X⸩) ^ (D + 2 * km_C k + 2))
  refine h.unique (hN.congr_fun fun c ↦ ?_)
  rw [km_co_P h2 hρ1 hρ, map_mul, map_mul, km_Pc_spec h2 hρ1 hρ, km_Lp_τ, km_Lp_t]
  have e : (sL : K⸨X⸩) ^ ((c + 1) * (c + 2)) * (sL : K⸨X⸩) ^ (D - 2 * c + 2 * km_C k) =
      (sL : K⸨X⸩) ^ (D + 2 * km_C k + 2) * (sL : K⸨X⸩) ^ (c * (c + 1)) := by
    rw [← zpow_add₀ km_sL_ne, ← zpow_add₀ km_sL_ne]; congr 1; ring
  linear_combination (((c.negOnePow : ℤ) : K⸨X⸩) * km_Lp (km_ξ k ρ (D - 2 * c))) * e

/-- `[z^D](T·M) = s^{D+2C+2}·N_D`, by (RΘ) and (RN). -/
lemma km_co_TM (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (D : ℤ) :
    km_Lp (km_co (km_Tσ * km_Mσ k ρ : ZR K) D) =
      (sL : K⸨X⸩) ^ (D + 2 * km_C k + 2) * km_Lp (km_co (km_Nn k ρ : ZR K) D) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have h := hasSum_coe (km_hasSum_co_mul km_hasSum_Tσ (km_Mσ k ρ : ZR K) D)
  have hN := hasSum_coe (km_hasSum_N h2 hρ1 hρ (D + 2 * (k + 1)))
  rw [km_co_Nn_shift k ρ hρa D] at hN
  have hN2 := ((Equiv.addRight (2 : ℤ)).hasSum_iff.2 hN).mul_left
    ((sL : K⸨X⸩) ^ (2 * km_C k - D - 2 * k - 2))
  rw [← mul_assoc, ← zpow_add₀ km_sL_ne,
    show 2 * (km_C k : ℤ) - D - 2 * k - 2 + 2 * (D + k + 2) = D + 2 * km_C k + 2 by ring] at hN2
  refine h.unique (hN2.congr_fun fun c ↦ ?_)
  simp only [Function.comp, Equiv.coe_addRight]
  rw [km_co_M h2 hρ1 hρ, map_mul, map_mul, km_Mc_spec h2 hρ1 hρ, km_Lp_τ, km_Lp_t,
    show D + 2 * ((k : ℤ) + 1) - 2 * (c + 2) = D - 2 * c + 2 * ((k : ℤ) - 1) by ring,
    Int.negOnePow_add, Int.negOnePow_even 2 even_two, mul_one]
  have e : (sL : K⸨X⸩) ^ ((c + 1) * (c + 2)) *
      (sL : K⸨X⸩) ^ (2 * km_C k - (D - 2 * c + 2 * ((k : ℤ) - 1))) =
      (sL : K⸨X⸩) ^ (2 * km_C k - D - 2 * k - 2) * (sL : K⸨X⸩) ^ ((c + 2) * (c + 2 + 1)) := by
    rw [← zpow_add₀ km_sL_ne, ← zpow_add₀ km_sL_ne]; congr 1; ring
  linear_combination (((c.negOnePow : ℤ) : K⸨X⸩) *
    km_Lp (km_ξ k ρ (D - 2 * c + 2 * ((k : ℤ) - 1)))) * e

lemma km_co_T_zero : km_co (km_Tσ : ZR K) 0 = X ^ 2 := by
  have h := hasSum_CT ((km_hasSum_Tσ (K := K)).mul_right (z (-0)))
  rw [← km_co] at h
  refine h.unique ?_
  convert hasSum_ite_eq (0 : ℤ) ((X : K⟦X⟧) ^ 2) using 1
  funext c
  rw [mul_assoc, ← z_add, CT_ι_mul_z]
  by_cases hc : c = 0
  · subst hc; simp [km_τ]
  · simp [hc]

lemma km_T_ne : (km_Tσ : ZR K) ≠ 0 := by
  intro h
  have := km_co_T_zero (K := K)
  rw [h, km_co, zero_mul, map_zero] at this
  exact pow_ne_zero 2 X_ne_zero this.symm

lemma km_P_eq_M (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (km_Pσ k ρ : ZR K) = km_Mσ k ρ := by
  refine mul_left_cancel₀ km_T_ne (km_co_ext fun D ↦ km_Lp_injective ?_)
  rw [km_co_TP h2 hρ1 hρ, km_co_TM h2 hρ1 hρ]

/-- The quasi-periodicity `ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d` (in `K((s))`). -/
lemma km_T150_rel (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_Lp (km_ξ k ρ (d + 2 * ((k : ℤ) - 1))) =
      ((sL : K⸨X⸩) ^ 2) ^ (d + k - 1) * km_Lp (km_ξ k ρ d) := by
  have h := congrArg (fun F ↦ km_Lp (km_co F d)) (km_P_eq_M (K := K) h2 hρ1 hρ)
  rw [km_co_P h2 hρ1 hρ, km_co_M h2 hρ1 hρ, km_Pc_spec h2 hρ1 hρ, km_Mc_spec h2 hρ1 hρ] at h
  refine mul_left_cancel₀ (zpow_ne_zero (2 * (km_C k : ℤ) - (d + 2 * ((k : ℤ) - 1)))
    km_sL_ne) ?_
  rw [← h, ← mul_assoc]
  congr 1
  rw [← zpow_natCast (sL : K⸨X⸩) 2, ← zpow_mul, ← zpow_add₀ km_sL_ne]
  congr 1; push_cast; ring

/-- The symmetry `ξ_{−d} = ξ_d`. -/
lemma km_T150_symm (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) : km_ξ (K := K) k ρ (-d) = km_ξ k ρ d := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  change km_co (km_Xk k 1 ρ : ZR K) (-d) = km_co (km_Xk k 1 ρ) d
  conv_rhs => rw [← km_flip_Xk k 1 ρ hρa]
  rw [km_co_flip]

lemma km_dvd_ξ' (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    (X : K⟦X⟧) ^ (2 * (d.natAbs : ℤ) - 2 * km_C k).toNat ∣ km_ξ k ρ d := by
  rcases le_or_gt (2 * (d.natAbs : ℤ)) (2 * km_C k) with hl | hl
  · rw [show (2 * (d.natAbs : ℤ) - 2 * km_C k).toNat = 0 by omega, pow_zero]; exact one_dvd _
  have h := km_dvd_trade (A' := (2 * (d.natAbs : ℤ) - 2 * km_C k).toNat) (B' := 0)
    (km_dvd_ξ h2 hρ1 hρ d) (by omega)
  rwa [pow_zero, one_mul] at h

/-- The parity: `ξ_d = 0` unless `d ≡ ρ − 1 mod 2`. -/
lemma km_T150_parity (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) {d : ℤ}
    (hd : ¬ 2 ∣ d - (ρ - 1)) : km_ξ (K := K) k ρ d = 0 := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  classical
  let a : ℤ → K⟦X⟧ := fun e ↦ if 2 ∣ e - ρ then km_ξ k ρ e else 0
  have hn : Tendsto (fun e : ℤ ↦ (2 * (e.natAbs : ℤ) - 2 * km_C k).toNat) cofinite atTop := by
    refine tendsto_atTop.2 fun b ↦ (tendsto_atTop.1 (km_tendsto_natAbs 0)
      (b + km_C k)).mono fun e he ↦ ?_
    simp only [add_zero] at he; omega
  have ha : ∀ e, (X : K⟦X⟧) ^ (2 * (e.natAbs : ℤ) - 2 * km_C k).toNat ∣ a e := fun e ↦ by
    simp only [a]; split_ifs
    · exact km_dvd_ξ' h2 hρ1 hρ e
    · exact dvd_zero _
  have hz : (Θ₀ : ZR K) * km_mk a = 0 := by
    refine km_co_ext fun D ↦ ?_
    have h := km_hasSum_co_mul km_hasSum_Θ₀' (km_mk a : ZR K) D
    rw [show km_co (0 : ZR K) D = 0 by simp [km_co]]
    refine h.unique ?_
    by_cases hD : 2 ∣ D - ρ
    · have hN := km_hasSum_N h2 hρ1 hρ D
      rw [km_co_Nn_parity k ρ hρa (d := D) (by
        rintro ⟨c, hc⟩; obtain ⟨c', hc'⟩ := hD; omega)] at hN
      refine hN.congr_fun fun c ↦ ?_
      rw [km_co_mk hn ha]
      have hc : 2 ∣ D - 2 * c - ρ := by obtain ⟨c', hc'⟩ := hD; exact ⟨c' - c, by omega⟩
      simp only [a, hc, ↓reduceIte]
    · convert (hasSum_zero : HasSum (fun _ : ℤ ↦ (0 : K⟦X⟧)) 0) using 1
      funext c
      rw [km_co_mk hn ha]
      have hc : ¬ 2 ∣ D - 2 * c - ρ := by rintro ⟨c', hc'⟩; exact hD ⟨c' + c, by omega⟩
      simp only [a, hc, ↓reduceIte, mul_zero]
  have h0 := (mul_eq_zero.1 hz).resolve_left (km_Θ₀_ne_zero h2)
  have := km_co_mk hn ha d
  rw [h0, show km_co (0 : ZR K) d = 0 by simp [km_co]] at this
  have hc : 2 ∣ d - ρ := by
    rcases Int.emod_two_eq_zero_or_one (d - ρ) with h | h
    · exact Int.dvd_of_emod_eq_zero h
    · exact absurd ⟨(d - ρ) / 2, by omega⟩ hd
  simp only [a, hc, ↓reduceIte] at this
  exact this.symm

end T150

/-- **Theorem 150** (v156): for `k ≥ 1`, `1 ≤ ρ ≤ k` and every integer `d`:
`ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d`, `ξ_{−d} = ξ_d`, and `ξ_d = 0` unless `d ≡ ρ − 1 mod 2`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; `ξ_d = km_ξ k ρ d` is the
coefficient of `z^d` in `𝒳_{1,ρ} = km_Xk k 1 ρ`; the first relation is stated in `K((s))`
(`km_Lp`), since `Q^{d+k−1}` may be a negative power. The proof is that of §3 with
`σ₊𝒳`, `σ₋𝒳`, `σ₊Θ″` replaced by the shifted series `km_Pσ`, `km_Mσ`, `km_Tσ` in
`K[z, z⁻¹][[s]]` (possible by the bound of Lemma P150, `lemmaP150`).

[formalises: v156 Theorem 150] -/
theorem theorem150 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (∀ d : ℤ, km_Lp (km_ξ k ρ (d + 2 * ((k : ℤ) - 1))) =
      ((sL : K⸨X⸩) ^ 2) ^ (d + k - 1) * km_Lp (km_ξ k ρ d)) ∧
    (∀ d : ℤ, km_ξ (K := K) k ρ (-d) = km_ξ k ρ d) ∧
    (∀ d : ℤ, ¬ 2 ∣ d - (ρ - 1) → km_ξ (K := K) k ρ d = 0) :=
  ⟨km_T150_rel h2 hρ1 hρ, km_T150_symm hρ1 hρ, fun _ hd ↦ km_T150_parity h2 hρ1 hρ hd⟩

end MockTheta.KM
