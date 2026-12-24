module

public import MockTheta.N9C101b
public import MockTheta.N12Watson
import Mathlib.Tactic

/-!
# v236 Corollary 101 with Watson's relations proved

`n9_c101_a`, `n9_c101_b`, `n9_c101` (`N9C101b.lean`) with Watson's relations between the
fifth-order mock theta functions supplied by `N12Watson.lean` (`n12_watson_W0`, `n12_watson_W1`,
`n12_watson_A0`, `n12_watson_A1`). Part (a) has no hypotheses left; for (b) the two decay
statements of Lemma P315 (c) of v236 remain.

Also the relations (R3), (R4) of `docs/addendum-v30.md` §1 (`n12_v30_R3`, `n12_v30_R4`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N12

open MockTheta.N6 MockTheta.N9

/-- **(R4)** of `docs/addendum-v30.md` §1 (v24): `ψ₀(q) − f₀(q) + 2 = χ₀(q²)` for `|q| < 1`, with
`χ₀(q) = 2F₀(q) − φ₀(−q)` (`n6_c101_chi0`, (R1)). -/
theorem n12_v30_R4 {q : ℂ} (hq : ‖q‖ < 1) :
    n6_c101_psi0 q - n6_c101_f0 q + 2 = n6_c101_chi0 (q ^ 2) := by
  rw [n6_c101_chi0]
  linear_combination -n12_watson_A0 hq

/-- **(R3)** of `docs/addendum-v30.md` §1 (v24): `ψ₁(q) − f₁(q) = qχ₁(q²)` for `|q| < 1`, with
`χ₁(q) = 2F₁(q) + φ₁(−q)/q` (`n6_c101_chi1`, (R2)). -/
theorem n12_v30_R3 {q : ℂ} (hq : ‖q‖ < 1) :
    n6_c101_psi1 q - n6_c101_f1 q = q * n6_c101_chi1 (q ^ 2) := by
  rw [n6_c101_chi1]
  rcases eq_or_ne q 0 with rfl | hq0
  · have h := n12_watson_A1 (q := 0) (by simp)
    simp only [div_zero, sub_zero, zero_mul, mul_zero, add_zero] at h
    rw [h, sub_self, zero_mul]
  · have h := n12_watson_A1 hq
    field_simp at h ⊢
    linear_combination -h

/-- **Corollary 101 (a)** (v236): at every primitive root of unity `ζ = e(h/m)` of odd order
`m`, `φ₀(−ζ²)` and `φ₁(−ζ²)` terminate at `n = (m − 1)/2` and
`φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ)`, `φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ)`.

Scope: no hypotheses beyond those of the text. Watson's relations
`2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q)` and `f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q)` for `|q| < 1`, which
the text quotes from the literature, are proved (`n12_watson_W0`, `n12_watson_W1`). The bound
`|G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(60m²t)}` of the text is false (`n9_rr_hG_false`); it is
replaced by the proved bound `Ce^{π²/(5m²t)}`, which is enough since `1/5 < 1/4` (see
`n9_c101_a`). All series are the literal `tsum`s `n6_c101_phi0`, … of `MockTheta/N6C101.lean`;
the termination is stated as `φ_j(−ζ²) = zf_phi_j m (ζ²)`, the finite sums over `n ≤ (m − 1)/2`.

[formalises: v236 Corollary 101 (a)] -/
theorem n12_c101_a {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    n6_c101_phi0 (-ζ ^ 2) = Z2.zf_phi0 m (ζ ^ 2) ∧
    n6_c101_phi1 (-ζ ^ 2) = Z2.zf_phi1 m (ζ ^ 2) ∧
    n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ / 2 ∧ n6_c101_f0 ζ / 2 = n6_c101_psi0m m ζ ∧
    n6_c101_phi1 (-ζ ^ 2) = -(ζ / 2) * n6_c101_f1 ζ ∧
    -(ζ / 2) * n6_c101_f1 ζ = -ζ * n6_c101_psi1m m ζ :=
  n9_c101_a hm hh hζ (fun _ hq ↦ n12_watson_W0 hq) (fun _ hq ↦ n12_watson_W1 hq)

/-- **Corollary 101 (b)** (v236), given Lemma P315 (c): for `5 | m`, `ζ = e(h/m)`, `ω = ζ²`: if
`h ≡ ±1 (mod 5)`, `F₀(rω) → 1 − (ψ₀)_{[m]}(ζ) = 1 − φ₀(−ω)` and
`χ₀(rω) → 2 − 3(ψ₀)_{[m]}(ζ) = 2 − 3φ₀(−ω)`; if `h ≡ ±2 (mod 5)`,
`F₁(rω) → −ζ⁻¹(ψ₁)_{[m]}(ζ) = ω⁻¹φ₁(−ω)` and `χ₁(rω) → −3ζ⁻¹(ψ₁)_{[m]}(ζ) = 3ω⁻¹φ₁(−ω)`, as
`r → 1⁻`.

Scope: what remains are the two decay statements of Lemma P315 (c) of v236 for `2ψ₀ + f₀`
(`h ≡ ±1`) and `2ψ₁ + f₁` (`h ≡ ±2`), the hypotheses `hD0`, `hD1` in the `O`-form
`n9_decay m (71/60) ζ (·)`; Lemma P315 is not formalised. Watson's relations (`hW0`, `hW1`,
`hA0`, `hA1` of `n9_c101_b`) are proved (`n12_watson_W0`, `n12_watson_W1`, `n12_watson_A0`,
`n12_watson_A1`). The bound for `G`, `H` is corrected as in `n12_c101_a`. The classes are stated
through `h` (the text's `k ≡ ±2` resp. `k ≡ ±1 (mod 5)` for `ω = e(k/m)`, `k ≡ 2h`).

[formalises: v236 Corollary 101 (b, given Lemma P315)] -/
theorem n12_c101_b {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hD0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi0 q + n6_c101_f0 q))
    (hD1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi1 q + n6_c101_f1 q)) :
    (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_F0 (r * ζ ^ 2)) (𝓝[<] 1) (𝓝 (1 - n6_c101_psi0m m ζ)) ∧
      1 - n6_c101_psi0m m ζ = 1 - n6_c101_phi0 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi0 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * n6_c101_psi0m m ζ)) ∧
      2 - 3 * n6_c101_psi0m m ζ = 2 - 3 * n6_c101_phi0 (-ζ ^ 2)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_F1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -ζ⁻¹ * n6_c101_psi1m m ζ = (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -3 * ζ⁻¹ * n6_c101_psi1m m ζ = 3 * (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2)) :=
  n9_c101_b hm hm5 hh hζ (fun _ hq ↦ n12_watson_W0 hq) (fun _ hq ↦ n12_watson_W1 hq)
    (fun _ hq ↦ n12_watson_A0 hq) (fun _ hq ↦ n12_watson_A1 hq) hD0 hD1

/-- **Corollary 101** (v236), (a) and (b), given Lemma P315 (c): the statements of `n12_c101_a`
and `n12_c101_b`.

Scope: as in `n12_c101_a` and `n12_c101_b`. Watson's relations are proved (`N12Watson.lean`), so
(a) has no hypotheses left. What remains for (b): the two decay statements of Lemma P315 (c) of
v236 (`hD0`, `hD1`, `n9_decay`; not formalised).

[formalises: v236 Corollary 101 (a and b, given Lemma P315)] -/
theorem n12_c101 {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hD0 : h % 5 = 1 ∨ h % 5 = 4 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi0 q + n6_c101_f0 q))
    (hD1 : h % 5 = 2 ∨ h % 5 = 3 →
      n9_decay m (71 / 60) ζ (fun q ↦ 2 * n6_c101_psi1 q + n6_c101_f1 q)) :
    (n6_c101_phi0 (-ζ ^ 2) = Z2.zf_phi0 m (ζ ^ 2) ∧
    n6_c101_phi1 (-ζ ^ 2) = Z2.zf_phi1 m (ζ ^ 2) ∧
    n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ / 2 ∧ n6_c101_f0 ζ / 2 = n6_c101_psi0m m ζ ∧
    n6_c101_phi1 (-ζ ^ 2) = -(ζ / 2) * n6_c101_f1 ζ ∧
    -(ζ / 2) * n6_c101_f1 ζ = -ζ * n6_c101_psi1m m ζ) ∧
    (5 ∣ m → (h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_F0 (r * ζ ^ 2)) (𝓝[<] 1) (𝓝 (1 - n6_c101_psi0m m ζ)) ∧
      1 - n6_c101_psi0m m ζ = 1 - n6_c101_phi0 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi0 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * n6_c101_psi0m m ζ)) ∧
      2 - 3 * n6_c101_psi0m m ζ = 2 - 3 * n6_c101_phi0 (-ζ ^ 2)) ∧
    (h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_F1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -ζ⁻¹ * n6_c101_psi1m m ζ = (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2) ∧
      Tendsto (fun r : ℝ ↦ n6_c101_chi1 (r * ζ ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * n6_c101_psi1m m ζ)) ∧
      -3 * ζ⁻¹ * n6_c101_psi1m m ζ = 3 * (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2))) :=
  ⟨n12_c101_a hm hh hζ, fun hm5 ↦ n12_c101_b hm hm5 hh hζ hD0 hD1⟩

end MockTheta.N12
