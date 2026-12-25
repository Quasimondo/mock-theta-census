module

public import MockTheta.N74DC13
public import MockTheta.N74DC14
import Mathlib.Tactic

/-!
# v116 Observation M23: the parts that follow from Theorems 122–124

Notation of v116: `p = −e^{−t′}`, `t′ = r·e^{−iα}`, `T = 2t′`; in the notation of v118–v121
(`MockTheta.N74DC13`) `T = t = −2πix` and `α = π/2 − arg x`, so the rays `1.107 ≤ α < π/2`
(`1.107 = arctan 2`) are `0 < arg x ≤ arctan ½`.

* `n74_d_M23a` (part tag): (a) on the rays `1.107 ≤ α < π/2`: the growing block
  `W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/T)·(1 + O(|t|))` (`σ = −1`), and the decaying block
  `W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/T)·(1 + O(|t|))` (`σ = +1`) where `tan(arg x) > Cl₂/π²`
  (`α < 1.468`), from Corollary 13 of v120, given Theorems 122 and 123;
* `n74_d_M23bc` (part tag): (b), (c) on the ray `α = 1.107` with `o(1)`, given Theorem 124.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- The decaying block on the rays `tan(arg x) > Cl₂/π²`: `A_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·
(1 + O(|t|))`, uniformly for `ε₂ ≤ arg x ≤ arctan ½`. -/
theorem n74_d_decaying (h122 : n74_d_thm122) (h123 : n74_d_thm123) (c : ℝ) {ε₂ : ℝ}
    (hε₂ : 0 < ε₂) (hd : Cl2 (π / 3) * Real.cos ε₂ < π ^ 2 * Real.sin ε₂) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₂ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨C, r₁, hC, hr₁, h1⟩ := n74_d_cor13_ii h122 h123 c hε₂
  obtain ⟨R₁, K₂, r₃, hR₁, hK₂, hr₃, h3⟩ := n74_d_sector hε₂
  set δ := 2 * (π ^ 2 * Real.sin ε₂ - Cl2 (π / 3) * Real.cos ε₂)
  have hδ : 0 < δ := by simp only [δ]; linarith
  refine ⟨C + C / δ + n74_d_κ / δ, min r₁ r₃, by positivity, lt_min hr₁ hr₃,
    fun x hx he1 he2 hxr ↦ ?_⟩
  have hx1 : ‖x‖ ≤ r₁ := hxr.trans (min_le_left _ _)
  have hx3 : ‖x‖ ≤ r₃ := hxr.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hrh, hrT, heT, he1', hef⟩ := h3 x hx he1 he2 hx3
  have hA := h1 x hx he1 he2 hx1
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set T := ‖n74_d_t x‖
  set e := ‖n74_d_eC x‖
  set F := ‖n74_d_fC x‖
  have hT : T = 2 * π * ‖x‖ := n74_d_t_norm x
  have hT0 : 0 < T := by rw [hT]; positivity
  have he0 : 0 ≤ e := norm_nonneg _
  have hF0 : 0 ≤ F := norm_nonneg _
  -- `|Q̃|^{1/2}·F ≤ (T/δ)·e`
  have haπ : arg x < π / 2 := he2.trans_lt n74_d_arctan_lt
  have hsin : Real.sin ε₂ ≤ Real.sin (arg x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) haπ.le he1
  have hcos : Real.cos (arg x) ≤ Real.cos ε₂ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hε₂.le (by linarith) he1
  have hCl := n74_d_Cl2_ge
  have hr2 : ‖crt x ^ 2 * n74_d_fC x‖ =
      e * Real.exp (-((2 * π ^ 2 * Real.sin (arg x) - 2 * Cl2 (π / 3) * Real.cos (arg x)) / T))
      := by
    rw [norm_mul, norm_pow, n74_d_crt_norm hx, show e = ‖n74_d_eC x‖ from rfl, n74_d_eC_norm hx,
      n74_d_fC_norm hx, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hT]
    congr 1; field_simp; ring
  have hq : Real.exp (-((2 * π ^ 2 * Real.sin (arg x) - 2 * Cl2 (π / 3) * Real.cos (arg x)) / T))
      ≤ T / δ := by
    refine le_trans (Real.exp_le_exp.2 ?_) (n74_d_exp_neg_div_le hδ hT0)
    rw [neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ hT0.le
    simp only [δ]
    nlinarith [mul_le_mul_of_nonneg_left hcos (by linarith : (0 : ℝ) ≤ Cl2 (π / 3)),
      mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ π ^ 2)]
  have hm2 : ‖I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ =
      n74_d_κ * ‖crt x ^ 2 * n74_d_fC x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      norm_exp]
    simp
  set q := Real.exp (-((2 * π ^ 2 * Real.sin (arg x) - 2 * Cl2 (π / 3) * Real.cos (arg x)) / T))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have t1 := norm_le_insert' (cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x)
    (I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x))
  rw [hm2, hr2] at t1
  rw [hr2] at hA
  have hTδ : T * (T / δ) ≤ T / δ := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
  have b1 : C * T * (e + e * q) ≤ C * T * e + C / δ * T * e := by
    have : C * T * (e * q) ≤ C * (T / δ) * e := by
      have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ C * T * e)
      calc C * T * (e * q) = C * T * e * q := by ring
        _ ≤ C * T * e * (T / δ) := this
        _ = C * (T * (T / δ)) * e := by ring
        _ ≤ C * (T / δ) * e := by gcongr
    have e5 : C * (T / δ) * e = C / δ * T * e := by ring
    nlinarith
  have b2 : n74_d_κ * (e * q) ≤ n74_d_κ / δ * T * e := by
    calc n74_d_κ * (e * q) ≤ n74_d_κ * (e * (T / δ)) := by gcongr
      _ = n74_d_κ / δ * T * e := by ring
  have e6 : (C + C / δ + n74_d_κ / δ) * T * e = C * T * e + C / δ * T * e + n74_d_κ / δ * T * e :=
    by ring
  rw [e6]
  have : ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
      I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤ C * T * (e + e * q) :=
    hA
  linarith

/-- **v116 Observation M23 (a) on the rays `1.107 ≤ α < π/2`, given Theorems 122 and 123.**
For real `c` and `x → 0` with `0 < arg x ≤ arctan ½` (`α = π/2 − arg x ∈ [1.107, π/2)`):
the block with `σ = −sign α = −1` satisfies
`W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/T)·(1 + O(|t|))`, and the decaying block (`σ = +1`) satisfies
`W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/T)·(1 + O(|t|))` on the rays with `tan(arg x) > Cl₂/π²`
(`α < 1.468`, the range of the correction of v118).

Scope: `T = t = −2πix`, `W(±i·Q^c) = cA x c`, `cB x c`; only `α > 0` (the rays `α < 0` would
follow by complex conjugation, which is not formalised); the errors are uniform on
`ε₁ ≤ arg x ≤ arctan ½` for each `ε₁ > 0` (resp. `ε₂ ≤ arg x ≤ arctan ½` with
`Cl₂·cos ε₂ < π²·sin ε₂`); Theorems 122, 123 are the hypotheses `n74_d_thm122`, `n74_d_thm123`.
The numerical table of (a) is not formalised.
[formalises: v116 Observation M23 (a on the rays 1.107 ≤ α < π/2, given Theorems 122, 123)] -/
theorem n74_d_M23a (h122 : n74_d_thm122) (h123 : n74_d_thm123) (c : ℝ) :
    (∀ {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ {ε₂ : ℝ}, 0 < ε₂ → Cl2 (π / 3) * Real.cos ε₂ < π ^ 2 * Real.sin ε₂ →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₂ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_eC x‖) :=
  ⟨fun hε₁ ↦ n74_d_cor13_i h122 h123 c hε₁, fun hε₂ hd ↦ n74_d_decaying h122 h123 c hε₂ hd⟩

/-- `p₀ = e^{πix} → 1` along the ray `arg x = arctan ½`. -/
lemma n74_d_p0_tendsto : Tendsto (fun ρ : ℝ ↦ cexp (π * I * n74_d_xr ρ)) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun ρ : ℝ ↦ cexp (π * I * n74_d_xr ρ) := by
    unfold n74_d_xr; fun_prop
  have h0 : cexp (π * I * n74_d_xr 0) = 1 := by simp [n74_d_xr]
  rw [← h0]
  exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **v116 Observation M23 (b), (c) on the ray `α = 1.107` with `o(1)`, given Theorem 124.**
On the ray `arg x = arctan ½` (`α = arctan 2 = 1.107`, `σ = −sign α = −1`, `𝔄_ε^σ = 𝔄_ε`),
for `ε = ±1`: `G′(ε)/(𝔄_ε·(1 + p₀)/2·exp(−i·Cl₂/T)) → 1` and `G(ε)/(𝔄_ε·exp(−i·Cl₂/T)) → 1`.

Scope: `T = t = −2πix`, `p₀ = e^{πix}`, `exp(−i·Cl₂/T) = n74_d_fC x = (n74_d_eC x)⁻¹`;
Theorem 124 of v121 is the hypothesis `n74_d_thm124`; the error is `o(1)`, not the measured
`O(t)`; the other rays and the numerical tables are not formalised.
[formalises: v116 Observation M23 (b and c on the ray α = 1.107 with o(1), given Theorem 124)] -/
theorem n74_d_M23bc (h : n74_d_thm124) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ n74_d_Gp ε (n74_d_p (n74_d_xr ρ)) /
      (n74_d_A ε * ((1 + cexp (π * I * n74_d_xr ρ)) / 2) * n74_d_fC (n74_d_xr ρ)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ : ℝ ↦ n74_d_G ε (n74_d_p (n74_d_xr ρ)) /
      (n74_d_A ε * n74_d_fC (n74_d_xr ρ))) (𝓝[>] 0) (𝓝 1) := by
  have hA := n74_d_A_ne hε
  have hfe : ∀ x, n74_d_fC x = (n74_d_eC x)⁻¹ := fun x ↦ by
    rw [n74_d_fC, n74_d_eC, Complex.exp_neg]
  have he : ∀ x, n74_d_eC x ≠ 0 := fun x ↦ Complex.exp_ne_zero _
  obtain ⟨h1, h2⟩ := h ε hε
  constructor
  · have hp := ((n74_d_p0_tendsto.const_add 1).div_const 2)
    have hlim := (h2.div_const (n74_d_A ε)).div hp (by norm_num)
    rw [show n74_d_A ε / n74_d_A ε / ((1 + 1) / 2) = 1 by field_simp; norm_num] at hlim
    refine hlim.congr fun ρ ↦ ?_
    simp only [Pi.div_apply]
    rw [hfe]
    field_simp
  · have hlim := h1.div_const (n74_d_A ε)
    rw [div_self hA] at hlim
    refine hlim.congr fun ρ ↦ ?_
    rw [hfe]
    field_simp

end MockTheta.N74
