module

public import MockTheta.N74MT124
public import MockTheta.N74DM23
import Mathlib.Tactic

/-!
# Consequences of v121 Theorem 124 for `G`, without hypotheses

* `n74_m_cor14_S`: `S₊ = G(1)` and `S₋ = −G(−1)` do not have modular growth at `p = −1`
  (the part of v121 Corollary 14 for `S_±`, from `n74_m_thm124_G`);
* `n74_m_M23c`: v116 Observation M23 (c) on the ray `α = arctan 2 = 1.107` with `o(1)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

/-- The `S_±` part of Corollary 14 for one sign. -/
lemma n74_m_two {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G ε (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ -n74_d_G ε (n74_d_p x)) := by
  have hεn := n74_d_eps_norm hε
  have hG := n74_d_low_of_tendsto (n74_d_A_ne hε) (n74_m_thm124_G hε)
  obtain ⟨hd1, -⟩ := n74_d_diff_G hεn
  refine ⟨n74_d_not_modGrowth_P101 one_pos hd1 (n74_d_G_rad hεn) n74_d_KG hG, ?_⟩
  refine n74_d_not_modGrowth_P101 one_pos (fun x hx h1 ↦ (hd1 x hx h1).neg) ?_ n74_d_KG
    (fun η hη ↦ (hG η hη).mono fun ρ h ↦ by rwa [norm_neg])
  obtain ⟨C₁, B₁, r₁, hr₁, h⟩ := n74_d_G_rad hεn
  exact ⟨C₁, B₁, r₁, hr₁, fun y hy hyr ↦ by rw [norm_neg]; exact h y hy hyr⟩

/-- **v121 Corollary 14 for `S₊` and `S₋`.** The functions `S₊ = G(1)` and `S₋ = −G(−1)` of `p`
on the unit disc do not have modular growth at the cusp `p = −1`.

Scope: `p = −e^{πix}`, modular growth in the variable `x` is `n74_d_modGrowth` (v121 §2), as in
`n74_d_cor14`, but without hypotheses: Theorem 124 for `G` is `n74_m_thm124_G`. Not formalised:
the statement for `G′(±1)` (it needs Theorem 124 for `G′`, i.e. Step 5 of its proof) and the
conclusion about the classes of functions, which needs the Lemma of v28.
[formalises: v121 Corollary 14 (the growth statement for S₊ and S₋)] -/
theorem n74_m_cor14_S :
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ -n74_d_G (-1) (n74_d_p x)) :=
  ⟨(n74_m_two (Or.inl rfl)).1, (n74_m_two (Or.inr rfl)).2⟩

/-- **v116 Observation M23 (c) on the ray `α = 1.107` with `o(1)`.** On the ray
`arg x = arctan ½` (`α = arctan 2 = 1.107`, `σ = −1`, `𝔄_ε^σ = 𝔄_ε`), for `ε = ±1`:
`G(ε)/(𝔄_ε·exp(−i·Cl₂/T)) → 1`.

Scope: `T = t = −2πix`, `exp(−i·Cl₂/T) = n74_d_fC x`; the error is `o(1)`, not the measured
`O(t)`; the other rays and the numerical table are not formalised; without hypotheses
(Theorem 124 for `G` is `n74_m_thm124_G`). Part (b) (for `G′`) is `n74_d_M23bc` given the full
Theorem 124.
[formalises: v116 Observation M23 (c on the ray α = 1.107 with o(1))] -/
theorem n74_m_M23c {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ n74_d_G ε (n74_d_p (n74_d_xr ρ)) /
      (n74_d_A ε * n74_d_fC (n74_d_xr ρ))) (𝓝[>] 0) (𝓝 1) := by
  have hA := n74_d_A_ne hε
  have hfe : ∀ x, n74_d_fC x = (n74_d_eC x)⁻¹ := fun x ↦ by
    rw [n74_d_fC, n74_d_eC, Complex.exp_neg]
  have he : ∀ x, n74_d_eC x ≠ 0 := fun x ↦ Complex.exp_ne_zero _
  have hlim := (n74_m_thm124_G hε).div_const (n74_d_A ε)
  rw [div_self hA] at hlim
  refine hlim.congr fun ρ ↦ ?_
  rw [hfe]
  field_simp

end MockTheta.N74
