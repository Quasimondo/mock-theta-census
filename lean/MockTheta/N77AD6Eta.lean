module

public import MockTheta.N77AD6Phi
public import QSeries.Modular.EtaGamma0
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): modularity of the eta quotient `E` and the `S`-law of `𝒞̂ⱼ`

For `τ ∈ ℍ`, `q = e^{2πiτ}`, `E(q) = (−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`:

* `n77_ad6_E_eta`: `E = η(2τ)⁴/(η(τ)²η(6τ))` (no `q`-power: `8 − 2 − 6 = 0`);
* `n77_ad6_E_gamma0`: `E` is a weight-`1/2` modular form on `Γ₀(6)` with a multiplier of
  order dividing `24`: for `γ = (a b; c d) ∈ SL₂(ℤ)`, `6 ∣ c`, there is `ε` with `ε²⁴ = 1` and
  `E(γτ) = ε(cτ + d)^{1/2}E(τ)`;
* `n77_ad6_E_S`: `E(−1/τ) = (√6/4)(−iτ)^{1/2}η(τ/2)⁴/(η(τ)²η(τ/6))`;
* `n77_ad6_Chat_S`: the `S`-laws of `𝒞̂₁ = E + ½D̂`, `𝒞̂₂ = E − ½D̂`:
  `𝒞̂ⱼ(−1/τ) = (√6/4)(−iτ)^{1/2}η(τ/2)⁴/(η(τ)²η(τ/6)) ±
  i(−iτ/2)^{1/2}(e^{−2πi/3}Φ_{2,0,0,1}(τ/2) − e^{−πi/3}Φ_{1,0,0,1}(τ/2))`.
-/

@[expose] public section

open Complex Real
open scoped QTheory MatrixGroups

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Modular QSeries.Analytic

lemma n77_ad6_poch_qOf (τ : ℂ) (k : ℕ) :
    (cexp (2 * π * I * τ) ^ k; cexp (2 * π * I * τ) ^ k)_∞ = (qOf (k * τ); qOf (k * τ))_∞ := by
  rw [show cexp (2 * π * I * τ) = qOf τ from rfl, qOf_pow]

/-- `(qOf w; qOf w)_∞ = e^{−2πiw/24}η(w)`. -/
lemma n77_ad6_poch_eta {w : ℂ} (hw : 0 < w.im) :
    (qOf w; qOf w)_∞ = cexp (-(2 * π * I * w / 24)) * ModularForm.eta w := by
  rw [eta_eq_qPochhammerInf hw, ← mul_assoc, ← Complex.exp_add]; simp [qPochhammerInf]

/-- `E(q) = η(2τ)⁴/(η(τ)²η(6τ))`. -/
theorem n77_ad6_E_eta {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_E (cexp (2 * π * I * τ)) =
      ModularForm.eta (2 * τ) ^ 4 / (ModularForm.eta τ ^ 2 * ModularForm.eta (6 * τ)) := by
  set q := cexp (2 * π * I * τ) with hq
  have hq1 : ‖q‖ < 1 := norm_qOf_lt_one hτ
  have hneg := qPochhammerInf_mul_neg_sq q hq1
  have hE1 : (q; q)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq1
  have h1 := n77_ad6_poch_qOf τ 1
  have h2 := n77_ad6_poch_qOf τ 2
  have h6 := n77_ad6_poch_qOf τ 6
  rw [pow_one, ← hq] at h1
  rw [← hq] at h2 h6
  have hτ2 : 0 < ((2 : ℕ) * τ).im := by simp; linarith
  have hτ6 : 0 < ((6 : ℕ) * τ).im := by simp; linarith
  have hτ1 : 0 < ((1 : ℕ) * τ).im := by simpa using hτ
  have hnb : (-q; q)_∞ = (q ^ 2; q ^ 2)_∞ / (q; q)_∞ := by
    rw [eq_div_iff hE1, mul_comm, hneg]
  rw [n77_ad3_E, hnb, h1, h2, h6, n77_ad6_poch_eta hτ1, n77_ad6_poch_eta hτ2,
    n77_ad6_poch_eta hτ6]
  push_cast
  have he1 := ModularForm.eta_ne_zero (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)
  have he6 := ModularForm.eta_ne_zero
    (show 6 * τ ∈ UpperHalfPlane.upperHalfPlaneSet by simpa using hτ6)
  rw [one_mul]
  set e := cexp (-(2 * π * I * τ / 24))
  have k2 : cexp (-(2 * π * I * (2 * τ) / 24)) = e ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have k6 : cexp (-(2 * π * I * (6 * τ) / 24)) = e ^ 6 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he : e ≠ 0 := Complex.exp_ne_zero _
  rw [k2, k6]
  field_simp

/-- **`E` on `Γ₀(6)`**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `6 ∣ c` there is `ε`, `ε²⁴ = 1`,
with `E(γτ) = ε(cτ + d)^{1/2}E(τ)` for all `τ ∈ ℍ`. -/
theorem n77_ad6_E_gamma0 (γ : SL(2, ℤ)) (hc : (6 : ℤ) ∣ γ 1 0) :
    ∃ ε : ℂ, ε ^ 24 = 1 ∧ ∀ τ : ℂ, 0 < τ.im →
      n77_ad3_E (cexp (2 * π * I * ((γ 0 0 * τ + γ 0 1) / dnm γ τ))) =
        ε * dnm γ τ ^ (1 / 2 : ℂ) * n77_ad3_E (cexp (2 * π * I * τ)) := by
  obtain ⟨k1, hk1, h1⟩ := eta_mul_transform (M := 1) one_pos γ (one_dvd _)
  obtain ⟨k2, hk2, h2⟩ := eta_mul_transform (M := 2) two_pos γ
    (dvd_trans (by norm_num) hc)
  obtain ⟨k6, hk6, h6⟩ := eta_mul_transform (M := 6) (by norm_num) γ (by exact_mod_cast hc)
  have hk0 : k1 ≠ 0 ∧ k6 ≠ 0 := ⟨fun h ↦ by simp [h] at hk1, fun h ↦ by simp [h] at hk6⟩
  refine ⟨k2 ^ 4 / (k1 ^ 2 * k6), ?_, fun τ hτ ↦ ?_⟩
  · rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [show 4 * 24 = 24 * 4 by rfl, show 2 * 24 = 24 * 2 by rfl, pow_mul, pow_mul, hk1, hk2,
      hk6]
    norm_num
  set w := (γ 0 0 * τ + γ 0 1) / dnm γ τ with hw
  have hwτ : 0 < w.im := by
    have := (γ • (⟨τ, hτ⟩ : UpperHalfPlane)).im_pos
    rwa [← UpperHalfPlane.coe_im, coe_smul_eq] at this
  rw [n77_ad6_E_eta hwτ, n77_ad6_E_eta hτ]
  have e1 := h1 τ hτ
  have e2 := h2 τ hτ
  have e6 := h6 τ hτ
  push_cast at e1 e2 e6
  rw [one_mul, one_mul] at e1
  rw [← hw] at e1 e2 e6
  rw [e1, e2, e6]
  have hd := dnm_ne_zero γ ⟨τ, hτ⟩
  set s := dnm γ τ ^ (1 / 2 : ℂ)
  have hs2 : s ^ 2 = dnm γ τ := sqrt_dnm_sq γ τ
  have hs : s ≠ 0 := fun h ↦ by rw [h] at hs2; simp at hs2; exact hd hs2.symm
  have he1 := ModularForm.eta_ne_zero (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)
  have he6 := ModularForm.eta_ne_zero
    (show 6 * τ ∈ UpperHalfPlane.upperHalfPlaneSet by simp; linarith)
  field_simp

/-- `(−i(τ/k))^{1/2} = √(1/k)(−iτ)^{1/2}` for real `k > 0`. -/
lemma n77_ad6_cpow_half_div (τ : ℂ) {k : ℝ} (hk : 0 < k) :
    (-I * (τ / k)) ^ (1 / 2 : ℂ) = (√(1 / k) : ℝ) * (-I * τ) ^ (1 / 2 : ℂ) := by
  have h2 : ((1 / k : ℝ) : ℂ).arg + (-I * τ).arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity), zero_add]
    exact Complex.arg_mem_Ioc _
  rw [show -I * (τ / k) = ((1 / k : ℝ) : ℂ) * (-I * τ) by push_cast; ring, Complex.mul_cpow h2,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

/-- **`S`-law of `E`**: `E(−1/τ) = (√6/4)(−iτ)^{1/2}η(τ/2)⁴/(η(τ)²η(τ/6))`. -/
theorem n77_ad6_E_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_E (cexp (2 * π * I * (-1 / τ))) = ((√6 / 4 : ℝ) : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
      (ModularForm.eta (τ / 2) ^ 4 / (ModularForm.eta τ ^ 2 * ModularForm.eta (τ / 6))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hi : 0 < (-1 / τ).im := by
    rw [zw_inv_im]; exact div_pos hτ (by positivity)
  have h2 : 0 < (τ / 2).im := by simp; linarith
  have h6 : 0 < (τ / 6).im := by simp; linarith
  rw [n77_ad6_E_eta hi, show 2 * (-1 / τ) = -1 / (τ / 2) by field_simp,
    show 6 * (-1 / τ) = -1 / (τ / 6) by field_simp, eta_neg_inv h2, eta_neg_inv hτ,
    eta_neg_inv h6]
  have c2 := n77_ad6_cpow_half_div τ (k := 2) two_pos
  have c6 := n77_ad6_cpow_half_div τ (k := 6) (by norm_num)
  push_cast at c2 c6
  rw [c2, c6]
  set s := (-I * τ) ^ (1 / 2 : ℂ)
  have hs2 : s ^ 2 = -I * τ := zw_sqrt_sq τ
  have hs : s ≠ 0 := zw_sqrt_ne_zero hτ
  have r2 : ((√(1 / 2) : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have r6 : ((√6 : ℝ) : ℂ) * ((√(1 / 6) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hr6 : ((√(1 / 6) : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero] at r6; exact zero_ne_one r6
  have he1 := ModularForm.eta_ne_zero (show τ ∈ UpperHalfPlane.upperHalfPlaneSet from hτ)
  have he6 := ModularForm.eta_ne_zero (show τ / 6 ∈ UpperHalfPlane.upperHalfPlaneSet from h6)
  field_simp
  rw [show ((√(1 / 2) : ℝ) : ℂ) ^ 4 = (((√(1 / 2) : ℝ) : ℂ) ^ 2) ^ 2 by ring, r2]
  push_cast
  linear_combination (-(ModularForm.eta (τ / 2) ^ 4) / 4) * r6

/-- `D̂(−1/τ) = 2i(−iτ/2)^{1/2}(e^{−2πi/3}Φ_{2,0,0,1}(τ/2) − e^{−πi/3}Φ_{1,0,0,1}(τ/2))`. -/
theorem n77_ad6_Dhat_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_Dhat (-1 / τ) = 2 * I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) *
      (cexp (-(2 * π * I / 3)) * n77_ad6_Phi 2 0 0 1 (τ / 2) -
        cexp (-(π * I / 3)) * n77_ad6_Phi 1 0 0 1 (τ / 2)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hi : 0 < (-1 / τ).im := by
    rw [zw_inv_im]; exact div_pos hτ (by positivity)
  have h2 : 0 < (τ / 2).im := by simp; linarith
  have i1 : n77_ad6_Idx (0, 2, 1, 0) := by simp only [n77_ad6_Idx]; omega
  have i2 : n77_ad6_Idx (0, 1, 1, 0) := by simp only [n77_ad6_Idx]; omega
  have c1 := (n77_ad6_Phi_closed i1 h2).2.2.1
  have c2 := (n77_ad6_Phi_closed i2 h2).2.2.1
  simp only [n77_ad6_PhiI, n77_ad6_idxS, n77_ad6_cS] at c1 c2
  norm_num at c1 c2
  rw [n77_ad6_Dhat_Phi hi, show 2 * (-1 / τ) = -1 / (τ / 2) by field_simp, c1, c2]
  have e1 : cexp (-(2 * π * I * (1 / 2) * (2 / 3))) = cexp (-(2 * π * I / 3)) := by
    congr 1; ring
  have e2 : cexp (-(2 * π * I * (1 / 2) * (1 / 3))) = cexp (-(π * I / 3)) := by
    congr 1; ring
  rw [e1, e2, show -(I * (τ / 2)) = -I * (τ / 2) by ring]
  ring

/-- **`S`-laws of `𝒞̂₁`, `𝒞̂₂`**: `𝒞̂ⱼ(−1/τ) = (√6/4)(−iτ)^{1/2}η(τ/2)⁴/(η(τ)²η(τ/6)) ±
i(−iτ/2)^{1/2}(e^{−2πi/3}Φ_{2,0,0,1}(τ/2) − e^{−πi/3}Φ_{1,0,0,1}(τ/2))`. -/
theorem n77_ad6_Chat_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_C1hat (-1 / τ) = ((√6 / 4 : ℝ) : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
      (ModularForm.eta (τ / 2) ^ 4 / (ModularForm.eta τ ^ 2 * ModularForm.eta (τ / 6))) +
      I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) * (cexp (-(2 * π * I / 3)) * n77_ad6_Phi 2 0 0 1 (τ / 2) -
        cexp (-(π * I / 3)) * n77_ad6_Phi 1 0 0 1 (τ / 2)) ∧
    n77_ad3_C2hat (-1 / τ) = ((√6 / 4 : ℝ) : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
      (ModularForm.eta (τ / 2) ^ 4 / (ModularForm.eta τ ^ 2 * ModularForm.eta (τ / 6))) -
      I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) * (cexp (-(2 * π * I / 3)) * n77_ad6_Phi 2 0 0 1 (τ / 2) -
        cexp (-(π * I / 3)) * n77_ad6_Phi 1 0 0 1 (τ / 2)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hi : 0 < (-1 / τ).im := by
    rw [zw_inv_im]; exact div_pos hτ (by positivity)
  obtain ⟨h1, h2, -⟩ := n77_ad3_lemmaP409_three_consequently hi
  rw [h1, h2, n77_ad6_E_S hτ, n77_ad6_Dhat_S hτ]
  constructor <;> ring

end MockTheta.N77
