module

public import MockTheta.N27Pair
import Mathlib.Tactic

/-!
# v39 Observation T and v57 Observation S1: the continued law of the pair below the axis

Notation of v39 §1 and v57–v61 below the axis (as in `MockTheta.N27Pair`): `Im τ < 0`,
`R = e^{−πiτ}`, `P = e^{πi/τ}`, the kernel integrals `N(τ)` and the matrix `M(τ)` of state
integrals (`n27_N`, `n27_M`), a prime means "at `−1/τ`", `E = M·M′`, and

  `w_c = ¾N + ¼E·N + ½M·N′`   (`n73b_wc`).

* `n73b_obsT_wc_law`: `N + M·w_c′ − w_c = ¼(1 + E)(N + M·N′)` for every `τ` (only `M″ = M`,
  `N″ = N` are used), so `w_c` solves the continued law once `(1 + E)(N + M·N′) = 0`;
* `n73b_observationT`: Observation T of v39, with the solutions `w_c + s·V₊(R)`;
* `n73b_observationS1`: Observation S1 of v57.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 QSeries.Modular

variable {τ : ℂ}

/-- `w_c = ¾N + ¼E·N + ½M·N′`, `E = M·M′` (v39 §4, below the axis). -/
def n73b_wc (τ : ℂ) : ℂ × ℂ :=
  (3 / 4 : ℂ) • n27_N τ + (1 / 4 : ℂ) • n27_M τ (n27_M (-1 / τ) (n27_N τ)) +
    (1 / 2 : ℂ) • n27_M τ (n27_N (-1 / τ))

/-- `N + M·w_c′ − w_c = ¼(1 + E)(N + M·N′)`, `E = M·M′`, for `Im τ < 0`. -/
theorem n73b_obsT_wc_law (hτ : τ.im < 0) :
    n27_N τ + n27_M τ (n73b_wc (-1 / τ)) - n73b_wc τ = (1 / 4 : ℂ) •
      ((n27_N τ + n27_M τ (n27_N (-1 / τ))) +
        n27_M τ (n27_M (-1 / τ) (n27_N τ + n27_M τ (n27_N (-1 / τ))))) := by
  rw [n73b_wc, n73b_wc, n27_g_neg_inv_neg_inv hτ]
  simp only [map_add, map_smul]
  module

/-- **Observation T** (v39): for `Im τ < 0`, `(1 + E)(N + M·N′) = 0`, and
`w_c = ¾N + ¼E·N + ½M·N′` satisfies the continued law `w_c = N + M·w_c′`. Hence (by the
structure of the law) its solutions are exactly `G = w_c + s·V₊(R)` with `s(τ) = ρ₊(τ)·s(−1/τ)`.

Scope: `N`, `M`, `ρ₊`, `V₊` are `n27_N`, `n27_M`, `n27_rhoP`, `n20_Vp` (see `n27_theorem41`);
`E = M(τ)·M(−1/τ)` and `(1 + E)(x)` is written `x + M(M′(x))`. The first clause is Theorem 45
(iii) of v61 (`n27_theorem45`, proved without hypotheses); the second is the text's computation
(`n73b_obsT_wc_law`). The description of the solutions (the text's appeal to Proposition H) is
rendered for functions `𝒢 : ℂ → ℂ × ℂ` on the lower half-plane and proved from Theorem 50 of
v65 (`n27_theorem50`); `V`, `ρ` of v39 are `V₊`, `ρ₊`.
[formalises: v39 Observation T] -/
theorem n73b_observationT :
    (∀ τ : ℂ, τ.im < 0 →
      (n27_N τ + n27_M τ (n27_N (-1 / τ))) +
        n27_M τ (n27_M (-1 / τ) (n27_N τ + n27_M τ (n27_N (-1 / τ)))) = 0 ∧
      n73b_wc τ = n27_N τ + n27_M τ (n73b_wc (-1 / τ))) ∧
    ∀ 𝒢 : ℂ → ℂ × ℂ,
      (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) ↔
        ∃ s : ℂ → ℂ, (∀ τ : ℂ, τ.im < 0 → s τ = n27_rhoP τ * s (-1 / τ)) ∧
          ∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n73b_wc τ + s τ • n20_Vp (n27_R τ) := by
  have hT : ∀ τ : ℂ, τ.im < 0 → (n27_N τ + n27_M τ (n27_N (-1 / τ))) +
      n27_M τ (n27_M (-1 / τ) (n27_N τ + n27_M τ (n27_N (-1 / τ)))) = 0 :=
    fun τ hτ ↦ (n27_theorem45 hτ).2.2.2
  have hw : ∀ τ : ℂ, τ.im < 0 → n73b_wc τ = n27_N τ + n27_M τ (n73b_wc (-1 / τ)) := by
    intro τ hτ
    have h := n73b_obsT_wc_law hτ
    rw [hT τ hτ, smul_zero, sub_eq_zero] at h
    exact h.symm
  refine ⟨fun τ hτ ↦ ⟨hT τ hτ, hw τ hτ⟩, fun 𝒢 ↦ ?_⟩
  obtain ⟨s₀, hs₀, hws₀⟩ := (n27_theorem50.2 n73b_wc).1 hw
  rw [n27_theorem50.2 𝒢]
  constructor
  · rintro ⟨s, hs, h𝒢⟩
    refine ⟨fun τ ↦ s τ - s₀ τ, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · simp only; rw [hs τ hτ, hs₀ τ hτ]; ring
    · simp only; rw [h𝒢 τ hτ, hws₀ τ hτ, sub_smul]; abel
  · rintro ⟨s, hs, h𝒢⟩
    refine ⟨fun τ ↦ s τ + s₀ τ, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · simp only; rw [hs τ hτ, hs₀ τ hτ]; ring
    · simp only; rw [h𝒢 τ hτ, hws₀ τ hτ, add_smul]; abel

/-- **Observation S1** (v57): for `Im τ < 0`, `n₋ + ρ₋·n₋′ = 𝔱(R)`, that is
`N + M·N′ = 𝔱(R)·V₋(R)`; and the rigid component of every solution of the continued law
`G = N + M·G′` is `g₋ = ½𝔱(R)`.

Scope: `N`, `M`, `ρ_±`, `𝔱`, `V_±` as in `n27_theorem41`. The first clause is stated for the
coordinates `n₋`, `n₋′` of `N` and of `N′ = N(−1/τ)` in the bases `V_±(R)` and
`V_±(R(−1/τ)) = V_±(P)`; the second is Theorem 45 (iii) of v61 (`n27_theorem45`); the third is
rendered for functions `𝒢 : ℂ → ℂ × ℂ` on the lower half-plane (every solution has a
`V₋(R)`-coordinate `½𝔱(R)`, from Theorem 50 of v65). The numerical remarks ("how it was found",
the divergent termwise image of `μ₊`, the size of the coefficients of `𝔱`) are not formalised.
[formalises: v57 Observation S1] -/
theorem n73b_observationS1 :
    (∀ τ : ℂ, τ.im < 0 → ∀ np nm np' nm' : ℂ,
      n27_N τ = np • n20_Vp (n27_R τ) + nm • n20_Vm (n27_R τ) →
      n27_N (-1 / τ) = np' • n20_Vp (n27_R (-1 / τ)) + nm' • n20_Vm (n27_R (-1 / τ)) →
      nm + n27_rhoM τ * nm' = n20_frt (n27_R τ)) ∧
    (∀ τ : ℂ, τ.im < 0 →
      n27_N τ + n27_M τ (n27_N (-1 / τ)) = n20_frt (n27_R τ) • n20_Vm (n27_R τ)) ∧
    ∀ 𝒢 : ℂ → ℂ × ℂ,
      (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) →
        ∀ τ : ℂ, τ.im < 0 → ∃ a : ℂ,
          𝒢 τ = a • n20_Vp (n27_R τ) + (1 / 2 * n20_frt (n27_R τ)) • n20_Vm (n27_R τ) := by
  refine ⟨fun τ hτ np nm np' nm' hN hN' ↦ ?_, fun τ hτ ↦ (n27_theorem45 hτ).2.2.1,
    fun 𝒢 h𝒢 τ hτ ↦ ?_⟩
  · have hτ' := n27_g_neg_inv_im hτ
    have hc := (n27_theorem50.1 τ hτ).1
    have hc' := (n27_theorem50.1 _ hτ').1
    rw [hN] at hc
    rw [hN'] at hc'
    have e := (n27_g_coord_unique (n27_g_R_ne τ) (n27_g_norm_R hτ) hc).2
    have e' := (n27_g_coord_unique (n27_g_R_ne _) (n27_g_norm_R hτ') hc').2
    rw [n27_g_R_neg_inv, n27_g_P_neg_inv hτ] at e'
    have hM := n27_g_rhoM_mul hτ
    rw [e, e']
    linear_combination (-(1 / 2 * n20_frt (n27_R τ))) * hM
  · obtain ⟨s, -, hs⟩ := (n27_theorem50.2 𝒢).1 h𝒢
    refine ⟨1 / 2 * n18_W (n27_R τ) + s τ, ?_⟩
    rw [hs τ hτ, n20_G, add_smul]
    abel

end MockTheta.N73
