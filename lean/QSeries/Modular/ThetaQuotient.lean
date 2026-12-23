module

public import QSeries.Modular.ThetaProduct
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic

/-!
# Theta quotients on `Γ(N)`

Let `L ≥ 1`, `M ≥ 1` and `N = 2L²`. For `γ ∈ Γ(MN)`:

* `exists_thetaChar_Gamma`: there is one nowhere vanishing `J` with
  `Θ_{(r/L, s/L)}(γτ) = J(τ) Θ_{(r/L, s/L)}(τ)` for all `r, s ∈ ℤ` (`M = 1`): the characteristic
  moves by an integer vector `(λ, μ) ∈ 2Lℤ × 2Lℤ` and the phase of `thetaChar_add_int` is `1`;
* `scaleSL`: `γ' = (a, Mb; c/M, d) ∈ Γ(N)` with `M·(γτ) = γ'(Mτ)` and `c'(Mτ) + d' = cτ + d`;
* `thetaQuotient_transform`: for exponents `eᵢ ∈ ℤ` and `k ∈ ℤ` with `Σ eᵢ + k = 0`,
  `F(τ) = thetaD(Mτ)^k Πᵢ Θ_{(rᵢ/L, sᵢ/L)}(Mτ)^{eᵢ}` satisfies `F(γτ) = (cτ + d)^k F(τ)`.

Since `thetaD = −2πη³`, the last statement says that every quotient of theta functions with
characteristics in `(1/L)ℤ²` (all at the same argument `Mτ`) and of `η(Mτ)³` is a modular
form of weight `k` for `Γ(2ML²)` with trivial multiplier on `ℍ` (holomorphy and the behaviour
at the cusps are separate statements). The multiplier `J` of the individual factors is never
computed; it cancels because the exponents add up to `−k`.
-/

@[expose] public section

open Complex CongruenceSubgroup
open scoped Real
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

lemma exists_Gamma_entries {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    ∃ x y z w : ℤ, γ 0 0 = 1 + N * x ∧ γ 0 1 = N * y ∧ γ 1 0 = N * z ∧ γ 1 1 = 1 + N * w := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  obtain ⟨h1, h2, h3, h4⟩ := hγ
  have h1' : ((γ 0 0 : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) := by simpa using h1
  have h4' : ((γ 1 1 : ℤ) : ZMod N) = ((1 : ℤ) : ZMod N) := by simpa using h4
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1' h4'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 h3
  obtain ⟨x, hx⟩ := h1'
  obtain ⟨y, hy⟩ := h2
  obtain ⟨z, hz⟩ := h3
  obtain ⟨w, hw⟩ := h4'
  exact ⟨-x, y, z, -w, by linarith, hy, hz, by linarith⟩

/-- **Theta functions with characteristics in `(1/L)ℤ²` on `Γ(2L²)`**: one multiplier for all. -/
theorem exists_thetaChar_Gamma {L : ℕ} (hL : 0 < L) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * L ^ 2)) :
    ∃ J : ℍ → ℂ, (∀ τ, J τ ≠ 0) ∧ ThetaLaw γ J ∧ ∀ (r s : ℤ) (τ : ℍ),
      thetaChar (r / L) (s / L) ((γ • τ : ℍ) : ℂ) = J τ * thetaChar (r / L) (s / L) τ := by
  obtain ⟨J, hJ, hlaw, h⟩ := exists_thetaChar_transform γ
  refine ⟨J, hJ, hlaw, fun r s τ ↦ ?_⟩
  obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set l : ℤ := 2 * L * (r * x + s * z)
  set m : ℤ := 2 * L * (r * y + s * w)
  have e1 : (r / L : ℂ) * (γ 0 0 : ℤ) + (s / L : ℂ) * (γ 1 0 : ℤ) = r / L + l := by
    rw [hA, hC]; simp only [l]; push_cast; field_simp; ring
  have e2 : (r / L : ℂ) * (γ 0 1 : ℤ) + (s / L : ℂ) * (γ 1 1 : ℤ) = s / L + m := by
    rw [hB, hD]; simp only [m]; push_cast; field_simp; ring
  rw [h, e1, e2, thetaChar_add_int]
  congr 1
  conv_rhs => rw [← one_mul (thetaChar _ _ _)]
  congr 1
  set k : ℤ := (r * y + s * w) * r - (r * x + s * z) * s -
    2 * L ^ 2 * (r * x + s * z) * (r * y + s * w) + L * (r * x + s * z) + L * (r * y + s * w)
  rw [← Complex.exp_zero, ← cexp_add_int_mul 0 k]
  congr 1
  simp only [k, l, m]
  push_cast
  field_simp
  ring

/-- `γ' = (a, Mb; c/M, d)` for `γ = (a b; c d)` with `M ∣ c`. -/
def scaleSL (M : ℤ) (γ : SL(2, ℤ)) (h : M ∣ γ 1 0) : SL(2, ℤ) :=
  ⟨!![γ 0 0, M * γ 0 1; γ 1 0 / M, γ 1 1], by
    obtain ⟨c, hc⟩ := h
    rcases eq_or_ne M 0 with rfl | hM
    · simp only [zero_mul] at hc
      have := det_entries γ
      rw [hc, mul_zero, sub_zero] at this
      simp [Matrix.det_fin_two, this]
    · have := det_entries γ
      rw [Matrix.det_fin_two_of, hc, Int.mul_ediv_cancel_left _ hM]
      rw [hc] at this; linarith⟩

lemma scaleSL_apply (M : ℤ) (γ : SL(2, ℤ)) (h : M ∣ γ 1 0) :
    scaleSL M γ h 0 0 = γ 0 0 ∧ scaleSL M γ h 0 1 = M * γ 0 1 ∧
      scaleSL M γ h 1 0 = γ 1 0 / M ∧ scaleSL M γ h 1 1 = γ 1 1 := by
  simp [scaleSL]

/-- `Mτ` as a point of `ℍ`. -/
def scaleH (M : ℕ) (hM : 0 < M) (τ : ℍ) : ℍ :=
  ⟨(M : ℂ) * τ, by
    have : ((M : ℂ) * τ).im = M * τ.im := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hM) τ.im_pos⟩

lemma coe_scaleH (M : ℕ) (hM : 0 < M) (τ : ℍ) : ((scaleH M hM τ : ℍ) : ℂ) = M * τ := rfl

lemma scaleSL_smul (M : ℕ) (hM : 0 < M) (γ : SL(2, ℤ)) (h : (M : ℤ) ∣ γ 1 0) (τ : ℍ) :
    ((scaleSL M γ h • scaleH M hM τ : ℍ) : ℂ) = M * ((γ • τ : ℍ) : ℂ) ∧
      dnm (scaleSL M γ h) (scaleH M hM τ) = dnm γ τ := by
  obtain ⟨c, hc⟩ := h
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨h00, h01, h10, h11⟩ := scaleSL_apply M γ ⟨c, hc⟩
  have hd : dnm (scaleSL M γ ⟨c, hc⟩) (scaleH M hM τ) = dnm γ τ := by
    rw [dnm, dnm, h10, h11, hc, Int.mul_ediv_cancel_left _ hM0, coe_scaleH]
    push_cast; ring
  refine ⟨?_, hd⟩
  rw [coe_smul_eq, coe_smul_eq, hd, h00, h01, coe_scaleH]
  push_cast
  ring

lemma scaleSL_mem {M N : ℕ} (hM : 0 < M) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (M * N))
    (h : (M : ℤ) ∣ γ 1 0) : scaleSL M γ h ∈ CongruenceSubgroup.Gamma N := by
  obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
  obtain ⟨h00, h01, h10, h11⟩ := scaleSL_apply M γ h
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [CongruenceSubgroup.Gamma_mem, h00, h01, h10, h11, hA, hB, hC,
    show ((M * N : ℕ) : ℤ) * z = M * (N * z) by push_cast; ring,
    Int.mul_ediv_cancel_left _ hM0, hD]
  push_cast
  simp

lemma dvd_of_mem_Gamma_mul {M N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma (M * N)) :
    (M : ℤ) ∣ γ 1 0 := by
  obtain ⟨x, y, z, w, -, -, hC, -⟩ := exists_Gamma_entries hγ
  exact ⟨N * z, by rw [hC]; push_cast; ring⟩

lemma prod_zpow_const {ι : Type*} {a : ℂ} (ha : a ≠ 0) (S : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ S, a ^ e i = a ^ ∑ i ∈ S, e i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

/-- **Theta quotients of weight `k` on `Γ(2ML²)`**: if `Σᵢ eᵢ + k = 0`, then
`F(τ) = thetaD(Mτ)^k Πᵢ Θ_{(rᵢ/L, sᵢ/L)}(Mτ)^{eᵢ}` satisfies `F(γτ) = (cτ + d)^k F(τ)` for all
`γ ∈ Γ(2ML²)`. -/
theorem thetaQuotient_transform {M L : ℕ} (hM : 0 < M) (hL : 0 < L) {ι : Type*} (S : Finset ι)
    (r s e : ι → ℤ) (k : ℤ) (he : ∑ i ∈ S, e i + k = 0) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (M * (2 * L ^ 2))) (τ : ℍ) :
    thetaD (M * ((γ • τ : ℍ) : ℂ)) ^ k *
        ∏ i ∈ S, thetaChar (r i / L) (s i / L) (M * ((γ • τ : ℍ) : ℂ)) ^ e i =
      dnm γ τ ^ k * (thetaD (M * (τ : ℂ)) ^ k *
        ∏ i ∈ S, thetaChar (r i / L) (s i / L) (M * (τ : ℂ)) ^ e i) := by
  have hdvd := dvd_of_mem_Gamma_mul hγ
  set γ' := scaleSL M γ hdvd
  have hγ' : γ' ∈ CongruenceSubgroup.Gamma (2 * L ^ 2) := scaleSL_mem hM hγ hdvd
  obtain ⟨J, hJ, hlaw, hth⟩ := exists_thetaChar_Gamma hL hγ'
  obtain ⟨hs, hd⟩ := scaleSL_smul M hM γ hdvd τ
  set σ := scaleH M hM τ
  have hD := thetaD_transform hlaw σ
  rw [hs, hd, coe_scaleH] at hD
  have hT : ∀ i, thetaChar (r i / L) (s i / L) (M * ((γ • τ : ℍ) : ℂ)) =
      J σ * thetaChar (r i / L) (s i / L) (M * (τ : ℂ)) := by
    intro i
    have := hth (r i) (s i) σ
    rwa [hs, coe_scaleH] at this
  simp_rw [hT, hD, mul_zpow, Finset.prod_mul_distrib, prod_zpow_const (hJ σ)]
  have hJk : J σ ^ k * J σ ^ (∑ i ∈ S, e i) = 1 := by
    rw [← zpow_add₀ (hJ σ), add_comm, he, zpow_zero]
  calc dnm γ τ ^ k * J σ ^ k * thetaD (M * (τ : ℂ)) ^ k *
        (J σ ^ (∑ i ∈ S, e i) * ∏ i ∈ S, thetaChar (r i / L) (s i / L) (M * (τ : ℂ)) ^ e i)
      = dnm γ τ ^ k * (J σ ^ k * J σ ^ (∑ i ∈ S, e i)) * (thetaD (M * (τ : ℂ)) ^ k *
        ∏ i ∈ S, thetaChar (r i / L) (s i / L) (M * (τ : ℂ)) ^ e i) := by ring
    _ = _ := by rw [hJk, mul_one]

end QSeries.Modular
