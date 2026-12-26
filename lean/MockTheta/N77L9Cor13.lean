module

public import MockTheta.N77L9DC13
public import MockTheta.N74DM23
import Mathlib.Tactic

/-!
# v120 Corollary 13 and v116 Observation M23 (a) on the rays `arctan(5/4) ≤ α < π/2`

Theorems 122 and 123 of v118, v120 on the sector `0 < arg x ≤ arctan(4/5)` (`n77_l9_thm122`,
`n77_l9_thm123`) discharge the hypotheses of the copies of Corollary 13 in
`MockTheta.N77L9DC13`. In the notation of v116, `α = π/2 − arg x`, this sector is
`α ≥ π/2 − arctan(4/5) = arctan(5/4) = 0.89606`, which contains the ray `α = 0.9`.

* `n77_l9_cor13`: Corollary 13 (i), (ii), (iii) of v120 on every sector `ε₁ ≤ arg x ≤ arctan(4/5)`;
* `n77_l9_decaying`: the decaying block where moreover `tan(arg x) > Cl₂/π²`;
* `n77_l9_M23a` (part tag): Observation M23 (a) on the rays `0.8961 ≤ α < π/2`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V118C MockTheta.V189 MockTheta.N74

/-- **v120 Corollary 13 (i)–(iii) on `ε₁ ≤ arg x ≤ arctan(4/5)`.** (i) `W(−i·Q^c) =
κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`; (ii) `W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) +
i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)·(1 + O(|t|))`; (iii) at `p = −e^{−t/2}`,
`ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·(1 + O(|t|))`, `s = (−1)^{n+1}`;
uniformly for `ε₁ ≤ arg x ≤ arctan(4/5)`, conventions of `MockTheta.N74.n74_f_cor13`. -/
theorem n77_l9_cor13 :
    (∀ (c : ℝ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ (c : ℝ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        C * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
    (∀ (n : ℤ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ r₀ →
      ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) :=
  ⟨fun c _ hε₁ ↦ n77_l9_d_cor13_i n77_l9_thm122 n77_l9_thm123 c hε₁,
    fun c _ hε₁ ↦ n77_l9_d_cor13_ii n77_l9_thm122 n77_l9_thm123 c hε₁,
    fun n _ hε₁ ↦ n77_l9_d_cor13_iii n77_l9_thm122 n77_l9_thm123 n hε₁⟩

/-- The decaying block on the rays `tan(arg x) > Cl₂/π²`: `A_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·
(1 + O(|t|))`, uniformly for `ε₂ ≤ arg x ≤ arctan(4/5)`. -/
theorem n77_l9_decaying (c : ℝ) {ε₂ : ℝ}
    (hε₂ : 0 < ε₂) (hd : Cl2 (π / 3) * Real.cos ε₂ < π ^ 2 * Real.sin ε₂) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₂ ≤ arg x →
      arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨C, r₁, hC, hr₁, h1⟩ := n77_l9_d_cor13_ii n77_l9_thm122 n77_l9_thm123 c hε₂
  obtain ⟨R₁, K₂, r₃, hR₁, hK₂, hr₃, h3⟩ := n77_l9_d_sector hε₂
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
  have haπ : arg x < π / 2 := he2.trans_lt n77_l9_arctan_lt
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

/-- **v116 Observation M23 (a) on the rays `0.8961 ≤ α < π/2`.** For real `c` and `x → 0`
with `0 < arg x ≤ arctan(4/5)` (`α = π/2 − arg x ≥ arctan(5/4) = 0.89606`; this contains the
ray `α = 0.9`): the block with `σ = −sign α = −1` satisfies
`W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/T)·(1 + O(|t|))`, and the decaying block (`σ = +1`) satisfies
`W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/T)·(1 + O(|t|))` on the rays with `tan(arg x) > Cl₂/π²`
(`α < 1.468`, the range of the correction of v118).

Scope: `T = t = −2πix`, `W(±i·Q^c) = cA x c`, `cB x c`; only `α > 0`; errors uniform on
`ε₁ ≤ arg x ≤ arctan(4/5)` for each `ε₁ > 0` (resp. `ε₂ ≤ arg x ≤ arctan(4/5)` with
`Cl₂·cos ε₂ < π²·sin ε₂`); Theorems 122, 123 are proved on this sector here (the text proves
them for `arg x ≤ arctan ½`); the numerical table of (a) is not formalised.
[formalises: v116 Observation M23 (a on the rays 0.8961 ≤ α < π/2)] -/
theorem n77_l9_M23a (c : ℝ) :
    (∀ {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ {ε₂ : ℝ}, 0 < ε₂ → Cl2 (π / 3) * Real.cos ε₂ < π ^ 2 * Real.sin ε₂ →
      ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₂ ≤ arg x →
      arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_eC x‖) :=
  ⟨fun hε₁ ↦ n77_l9_d_cor13_i n77_l9_thm122 n77_l9_thm123 c hε₁,
    fun hε₂ hd ↦ n77_l9_decaying c hε₂ hd⟩

end MockTheta.N77
