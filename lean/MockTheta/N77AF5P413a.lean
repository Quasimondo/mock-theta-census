module

public import MockTheta.N77AF5Gev
public import MockTheta.N77AF3Sokal
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v290 Lemma P413 (1): uniform Gevrey-1 bounds for `I₊`, `I₋` on descent patches

Setting of v290 §2: `F₊(u) = Φ(u)` (`n76_gp_Phi`), `u₊ = −π/6`; `F₋(u) = Ψ(u) − π²`
(`n69_f_Psi`), `u₋ = 7π/6`; `h_{σ,θ,φ}(λ) = Re(e^{−iφ}(F_σ(u_σ) − F_σ(u_σ + λe^{iθ})))`
(`n77_af5_hp`, `n77_af5_hm`). A descent patch (`n77_af5_Patch h θ φ₁ φ₂ κ`): `0 < θ < π`,
`−π/2 < φ₁ ≤ φ₂ < 3π/2`, `κ > 0`, `cos(φ − θ) > 0`, `cos(2θ − φ) > 0` and
`h_{σ,θ,φ}(λ) ≥ κmin(λ², |λ|)` for `φ ∈ [φ₁, φ₂]`, `λ ∈ ℝ`.

* `n77_af5_P413_one`: on a patch, `F₊ = I₊/((2/√3)^{1/2}e^{iV/(2τ)})` (`n77_af3_Fp`), resp.
  `F₋ = I₋/((2/√3)^{1/2}e^{−iV/(2τ)})` (`n77_af3_Fm`), has uniform Gevrey-1 bounds on
  `𝒮(φ₁, φ₂; 1/2)` (`n77_af3_Gev`) with some coefficients; the coefficients of two patches
  with a common direction agree (`n77_af5_Gev_unique`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N69 MockTheta.N76

/-- `h_{+,θ,φ}(λ) = Re(e^{−iφ}(Φ(u₊) − Φ(u₊ + λe^{iθ})))`, `u₊ = −π/6`. -/
def n77_af5_hp (θ φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * (n76_gp_Phi (-(π / 6)) - n76_gp_Phi (-(π / 6) + l * cexp (θ * I)))).re

/-- `h_{−,θ,φ}(λ) = Re(e^{−iφ}(F₋(u₋) − F₋(u₋ + λe^{iθ})))`, `F₋ = Ψ − π²`, `u₋ = 7π/6`. -/
def n77_af5_hm (θ φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * ((n69_f_Psi (7 * π / 6) - π ^ 2) -
    (n69_f_Psi (7 * π / 6 + l * cexp (θ * I)) - π ^ 2))).re

/-- A descent patch `(θ, [φ₁, φ₂], κ)` for the phase `h`. -/
def n77_af5_Patch (h : ℝ → ℝ → ℝ → ℝ) (θ φ₁ φ₂ κ : ℝ) : Prop :=
  0 < θ ∧ θ < π ∧ -(π / 2) < φ₁ ∧ φ₁ ≤ φ₂ ∧ φ₂ < 3 * π / 2 ∧ 0 < κ ∧
    (∀ φ ∈ Icc φ₁ φ₂, 0 < Real.cos (φ - θ) ∧ 0 < Real.cos (2 * θ - φ)) ∧
    ∀ φ ∈ Icc φ₁ φ₂, ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ h θ φ l

lemma n77_af5_hp_eq (θ φ l : ℝ) : n77_af5_hp θ φ l =
    (cexp (-(φ * I)) * n77_af5_g n77_af2_Ep (π / 3) (l * cexp (θ * I))).re := by
  rw [n77_af5_hp, n77_af5_g, n77_af2_Ep, n77_af2_Ep,
    show ((π / 3 : ℝ) : ℂ) - π / 2 = -(π / 6) by push_cast; ring,
    show ((π / 3 : ℝ) : ℂ) + l * cexp (θ * I) - π / 2 = -(π / 6) + l * cexp (θ * I) by
      push_cast; ring]

lemma n77_af5_hm_eq (θ φ l : ℝ) : n77_af5_hm θ φ l =
    (cexp (-(φ * I)) * n77_af5_g n77_af2_Em (5 * π / 3) (l * cexp (θ * I))).re := by
  rw [n77_af5_hm, n77_af5_g, n77_af2_Em, n77_af2_Em,
    show ((5 * π / 3 : ℝ) : ℂ) - π / 2 = 7 * π / 6 by push_cast; ring,
    show ((5 * π / 3 : ℝ) : ℂ) + l * cexp (θ * I) - π / 2 = 7 * π / 6 + l * cexp (θ * I) by
      push_cast; ring]

/-- The generic step: a normalised line integral on a patch. -/
lemma n77_af5_Gev_gen {E : ℂ → ℂ} (hE : n77_af2_Good E) {x₀ : ℝ}
    (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|) (hx0 : 0 < x₀) (hx1 : x₀ < 2 * π)
    (hd : HasDerivAt E 0 (x₀ : ℂ)) {F : ℂ → ℂ} {ε : ℂ}
    (hF : ∀ τ ∈ n77_af2_CP, ∀ θ ∈ n77_af2_Th (n77_af2_phi τ),
      F τ = ε * (n77_af2_c0 τ * n77_af2_LI E x₀ θ τ / cexp (E x₀ / τ)))
    {θ φ₁ φ₂ κ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) (hr1 : -(π / 2) < φ₁) (h12 : φ₁ ≤ φ₂)
    (hr2 : φ₂ < 3 * π / 2) (hκ : 0 < κ)
    (hcos : ∀ φ ∈ Icc φ₁ φ₂, 0 < Real.cos (φ - θ) ∧ 0 < Real.cos (2 * θ - φ))
    (hh : ∀ φ ∈ Icc φ₁ φ₂, ∀ l : ℝ, κ * min (l ^ 2) |l| ≤
      (cexp (-(φ * I)) * n77_af5_g E x₀ (l * cexp (θ * I))).re) :
    ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ F γ := by
  have hTh : ∀ φ ∈ Icc φ₁ φ₂, θ ∈ n77_af2_Th φ := fun φ hφ ↦
    ((n77_af2_P412_three.1 φ (by linarith [hφ.1]) (by linarith [hφ.2])).2 θ hθ0 hθ1).1
      (hcos φ hφ)
  have h2 : ∀ φ ∈ Icc φ₁ φ₂, |2 * θ - φ| < π / 2 := fun φ hφ ↦
    ((n77_af2_Th_iff (by linarith [hφ.1])).1 (hTh φ hφ)).2.2.2
  obtain ⟨γ, C, A, hb⟩ := n77_af5_patch hE hx hx0 hx1 hd hθ0 hθ1 h12 hr1 hr2
    (fun φ hφ ↦ (hcos φ hφ).1) h2 hκ hh
  refine ⟨fun j ↦ ε * γ j, ‖ε‖ * C, A, fun τ hτ hφ1 hφ2 hτ2 J hJ ↦ ?_⟩
  obtain ⟨h0, h1, hρ, he⟩ := n77_af2_CP_facts hτ
  have hφ : n77_af2_phi τ ∈ Icc φ₁ φ₂ := ⟨hφ1, hφ2⟩
  have hb' := hb ‖τ‖ (n77_af2_phi τ) hρ hτ2 hφ J hJ
  rw [← he] at hb'
  rw [hF τ hτ θ (hTh _ hφ)]
  have e : ε * (n77_af2_c0 τ * n77_af2_LI E x₀ θ τ / cexp (E x₀ / τ)) -
      ∑ j ∈ Finset.range J, ε * γ j * τ ^ j = ε * (n77_af2_c0 τ * n77_af2_LI E x₀ θ τ /
        cexp (E x₀ / τ) - ∑ j ∈ Finset.range J, γ j * τ ^ j) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e, norm_mul]
  calc ‖ε‖ * _ ≤ ‖ε‖ * (C * A ^ J * J.factorial * ‖τ‖ ^ J) := by gcongr
    _ = _ := by ring

lemma n77_af5_Fp_eq {τ : ℂ} (hτ : τ ∈ n77_af2_CP) {θ : ℝ} (hθ : θ ∈ n77_af2_Th (n77_af2_phi τ)) :
    n77_af3_Fp τ = n77_af3_c⁻¹ * (n77_af2_c0 τ * n77_af2_LI n77_af2_Ep (π / 3) θ τ /
      cexp (n77_af2_Ep ((π / 3 : ℝ) : ℂ) / τ)) := by
  rw [n77_af3_Fp, ((n77_af2_P412_three).2.1 τ hτ θ hθ).2.2.1, n77_af5_Ep_x,
    show I * Vcl / 2 / τ = I * Vcl / (2 * τ) by ring]
  have := n77_af3_c_ne
  field_simp

lemma n77_af5_Fm_eq {τ : ℂ} (hτ : τ ∈ n77_af2_CP) {θ : ℝ} (hθ : θ ∈ n77_af2_Th (n77_af2_phi τ)) :
    n77_af3_Fm τ = (-I * n77_af3_c⁻¹) * (n77_af2_c0 τ * n77_af2_LI n77_af2_Em (5 * π / 3) θ τ /
      cexp (n77_af2_Em ((5 * π / 3 : ℝ) : ℂ) / τ)) := by
  rw [n77_af3_Fm, ((n77_af2_P412_three).2.1 τ hτ θ hθ).2.2.2, n77_af5_Em_x,
    show -(I * Vcl) / 2 / τ = -(I * Vcl) / (2 * τ) by ring]
  have := n77_af3_c_ne
  field_simp

/-- Uniform Gevrey-1 bounds for `F₊` on a patch of `h₊`. -/
theorem n77_af5_Gev_p {θ φ₁ φ₂ κ : ℝ} (hP : n77_af5_Patch n77_af5_hp θ φ₁ φ₂ κ) :
    ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ n77_af3_Fp γ := by
  obtain ⟨hθ0, hθ1, hr1, h12, hr2, hκ, hcos, hh⟩ := hP
  have hpi := Real.pi_pos
  exact n77_af5_Gev_gen n77_af2_Ep_good n77_af5_dist_pi3 (by positivity) (by linarith)
    n77_af5_Ep_deriv (fun τ hτ θ hθ ↦ n77_af5_Fp_eq hτ hθ) hθ0 hθ1 hr1 h12 hr2 hκ hcos
    (fun φ hφ l ↦ by rw [← n77_af5_hp_eq]; exact hh φ hφ l)

/-- Uniform Gevrey-1 bounds for `F₋` on a patch of `h₋`. -/
theorem n77_af5_Gev_m {θ φ₁ φ₂ κ : ℝ} (hP : n77_af5_Patch n77_af5_hm θ φ₁ φ₂ κ) :
    ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ n77_af3_Fm γ := by
  obtain ⟨hθ0, hθ1, hr1, h12, hr2, hκ, hcos, hh⟩ := hP
  have hpi := Real.pi_pos
  exact n77_af5_Gev_gen n77_af2_Em_good n77_af5_dist_5pi3 (by positivity) (by linarith)
    n77_af5_Em_deriv (fun τ hτ θ hθ ↦ n77_af5_Fm_eq hτ hθ) hθ0 hθ1 hr1 h12 hr2 hκ hcos
    (fun φ hφ l ↦ by rw [← n77_af5_hm_eq]; exact hh φ hφ l)

/-- Gevrey bounds along one ray `arg τ = φ`. -/
lemma n77_af5_Gev_ray {φ₁ φ₂ : ℝ} {F : ℂ → ℂ} {γ : ℕ → ℂ} (h : n77_af3_Gev φ₁ φ₂ F γ) {φ : ℝ}
    (hφ : φ ∈ Icc φ₁ φ₂) (h0 : -(π / 2) < φ) (h1 : φ < 3 * π / 2) (J : ℕ) (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      ‖F (x * cexp (φ * I)) - ∑ j ∈ Finset.range J, γ j * (cexp (φ * I) * x) ^ j‖ ≤ C * x ^ J := by
  obtain ⟨C, A, hC⟩ := h
  refine ⟨C * A ^ J * J.factorial, fun x hx hx2 ↦ ?_⟩
  obtain ⟨hCP, hph, hn⟩ := n77_af5_polar hx h0 h1
  have := hC _ hCP (by rw [hph]; exact hφ.1) (by rw [hph]; exact hφ.2) (by rw [hn]; exact hx2) J hJ
  rw [hn] at this
  simpa only [mul_comm (cexp (φ * I)) (x : ℂ)] using this

/-- The coefficients of Gevrey bounds on two sectors with a common direction agree. -/
theorem n77_af5_Gev_unique {φ₁ φ₂ ψ₁ ψ₂ : ℝ} {F : ℂ → ℂ} {γ γ' : ℕ → ℂ}
    (h : n77_af3_Gev φ₁ φ₂ F γ) (h' : n77_af3_Gev ψ₁ ψ₂ F γ') {φ : ℝ} (hφ : φ ∈ Icc φ₁ φ₂)
    (hψ : φ ∈ Icc ψ₁ ψ₂) (h0 : -(π / 2) < φ) (h1 : φ < 3 * π / 2) : γ = γ' := by
  funext k
  obtain ⟨C, hC⟩ := n77_af5_Gev_ray h hφ h0 h1 (k + 1) (by omega)
  obtain ⟨C', hC'⟩ := n77_af5_Gev_ray h' hψ h0 h1 (k + 1) (by omega)
  exact QSeries.Analytic.apu_coeff_eq (F := fun x : ℝ ↦ F (x * cexp (φ * I))) le_rfl le_rfl
    (Complex.exp_ne_zero _) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    hC hC' k (by omega)

/-- **Lemma P413 (1)** of v290: on every descent patch `(θ, [φ₁, φ₂], κ)` of `h₊` (resp. `h₋`),
`I₊/((2/√3)^{1/2}e^{iV/(2τ)})` (resp. `I₋/((2/√3)^{1/2}e^{−iV/(2τ)})`) satisfies uniform Gevrey-1
bounds `|F(τ) − Σ_{j<J}γ_jτ^j| ≤ C·A^J·J!·|τ|^J` for all `τ` with `φ₁ ≤ arg τ ≤ φ₂`,
`0 < |τ| ≤ 1/2`, and all `J ≥ 1`; the coefficients of two patches with a common direction
are the same.

Scope: `I₊ = n77_af2_Ip`, `I₋ = n77_af2_Im` (Lemma P412 (3)), `arg τ = n77_af2_phi τ ∈
(−π/2, 3π/2)`, `F₊ = n77_af3_Fp`, `F₋ = n77_af3_Fm`, Gevrey bounds `n77_af3_Gev`; the patch
hypothesis includes `cos(2θ − φ) > 0`, which the text derives from the `h`-bound as `λ → ∞`
(only `≥ 0` follows). The text's claim that the `γ_j` do not depend on the patch at all is proved
for patches with a common direction (uniqueness of asymptotic expansions, the text's argument);
`γ₀ = 1` and the values `β_j`, `conj β_j` are part (2) (`n77_af5_P413_two`).

[formalises: v290 Lemma P413 (1)] -/
theorem n77_af5_P413_one :
    (∀ θ φ₁ φ₂ κ : ℝ, n77_af5_Patch n77_af5_hp θ φ₁ φ₂ κ →
      ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ n77_af3_Fp γ) ∧
    (∀ θ φ₁ φ₂ κ : ℝ, n77_af5_Patch n77_af5_hm θ φ₁ φ₂ κ →
      ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ n77_af3_Fm γ) ∧
    ∀ (F : ℂ → ℂ) (γ γ' : ℕ → ℂ) (φ₁ φ₂ ψ₁ ψ₂ φ : ℝ), n77_af3_Gev φ₁ φ₂ F γ →
      n77_af3_Gev ψ₁ ψ₂ F γ' → φ ∈ Icc φ₁ φ₂ → φ ∈ Icc ψ₁ ψ₂ → -(π / 2) < φ →
      φ < 3 * π / 2 → γ = γ' :=
  ⟨fun _ _ _ _ hP ↦ n77_af5_Gev_p hP, fun _ _ _ _ hP ↦ n77_af5_Gev_m hP,
    fun _ _ _ _ _ _ _ _ h h' hφ hψ h0 h1 ↦ n77_af5_Gev_unique h h' hφ hψ h0 h1⟩

end MockTheta.N77
