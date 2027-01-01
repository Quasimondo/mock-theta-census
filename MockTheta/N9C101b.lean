module

public import MockTheta.N9C101
public import MockTheta.N9RR
import Mathlib.Tactic

/-!
# v236 Corollary 101, given Watson's relations (and Lemma P315 (c) for (b))

`n9_c101_a_core`, `n9_c101_b_core` (`N9C101.lean`) with the radial decay of `θ₄G`, `θ₄H`
supplied by `n9_rr_decay_G`, `n9_rr_decay_H` (`N9RR.lean`: the `θ₄` bound of the text and the
bound `|G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(5m²t)}`). The remaining hypotheses are Watson's
relations (literature) and, for (b), the decay statements of Lemma P315 (c).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N9

open MockTheta.N6

/-- **Corollary 101 (a)** (v236), given Watson's relations: at every primitive root of unity
`ζ = e(h/m)` of odd order `m`, `φ₀(−ζ²)` and `φ₁(−ζ²)` terminate at `n = (m − 1)/2` and
`φ₀(−ζ²) = ½f₀(ζ) = (ψ₀)_{[m]}(ζ)`, `φ₁(−ζ²) = −(ζ/2)f₁(ζ) = −ζ(ψ₁)_{[m]}(ζ)`.

Scope: the only hypotheses are Watson's relations
`2φ₀(−q²) − f₀(q) = θ₄(0, q)G(q)` and `f₁(q) + 2φ₁(−q²)/q = θ₄(0, q)H(q)` for `|q| < 1` (`hW0`,
`hW1`; literature, Watson 1937, as quoted in `docs/addendum-v30.md` §1; the text of the
corollary is itself "given Watson's relations"). Lemma P314 (b) is `n9_p314_b`. The bound
`|θ₄(0, ζe^{−t})| ≤ Ct^{−1/2}e^{−π²/(4m²t)}` is proved (`n9_th4_bound`). The bound
`|G(ζe^{−t})|, |H(ζe^{−t})| ≤ Ce^{π²/(60m²t)}` of the text is false (`n9_rr_hG_false` for
`m = 1`; the true order is `e^{π²/(15m²t)}`); it is replaced by the proved bound
`Ce^{π²/(5m²t)}` (`n9_rr_G_bound`, `n9_rr_H_bound`), which is enough since `1/5 < 1/4`. All
series are the literal `tsum`s `n6_c101_phi0`, … of `MockTheta/N6C101.lean`; the termination
is stated as `φ_j(−ζ²) = zf_phi_j m (ζ²)`, the finite sums over `n ≤ (m − 1)/2`.

[formalises: v236 Corollary 101 (a, given Watson's relations)] -/
theorem n9_c101_a {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q) :
    n6_c101_phi0 (-ζ ^ 2) = Z2.zf_phi0 m (ζ ^ 2) ∧
    n6_c101_phi1 (-ζ ^ 2) = Z2.zf_phi1 m (ζ ^ 2) ∧
    n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ / 2 ∧ n6_c101_f0 ζ / 2 = n6_c101_psi0m m ζ ∧
    n6_c101_phi1 (-ζ ^ 2) = -(ζ / 2) * n6_c101_f1 ζ ∧
    -(ζ / 2) * n6_c101_f1 ζ = -ζ * n6_c101_psi1m m ζ :=
  n9_c101_a_core hm hh hζ hW0 hW1 (n9_rr_decay_G hm hh hζ) (n9_rr_decay_H hm hh hζ)

/-- **Corollary 101 (b)** (v236), given Lemma P315 (c) and Watson's relations: for `5 | m`,
`ζ = e(h/m)`, `ω = ζ²`: if `h ≡ ±1 (mod 5)`,
`F₀(rω) → 1 − (ψ₀)_{[m]}(ζ) = 1 − φ₀(−ω)` and `χ₀(rω) → 2 − 3(ψ₀)_{[m]}(ζ) = 2 − 3φ₀(−ω)`; if
`h ≡ ±2 (mod 5)`, `F₁(rω) → −ζ⁻¹(ψ₁)_{[m]}(ζ) = ω⁻¹φ₁(−ω)` and
`χ₁(rω) → −3ζ⁻¹(ψ₁)_{[m]}(ζ) = 3ω⁻¹φ₁(−ω)`, as `r → 1⁻`.

Scope: Lemma P314 (b) and Theorem 248 (a) are `n9_p314_b`, `n9_t248_a`. Theorem 248 (a) rests
on Lemma P315 (c) of v236, which is not formalised: its decay statements for `2ψ₀ + f₀`
(`h ≡ ±1`) and `2ψ₁ + f₁` (`h ≡ ±2`) are the hypotheses `hD0`, `hD1`, in the `O`-form
`n9_decay m (71/60) ζ (·)`. The other hypotheses are Watson's relations (literature, Watson
1937, as quoted in `docs/addendum-v30.md` §1): `hW0`, `hW1` as in `n9_c101_a`, (A0)
`f₀(q) + 2F₀(q²) − 2 = φ₀(−q²) + ψ₀(q)` and (A1) `f₁(q) + 2qF₁(q²) = ψ₁(q) − φ₁(−q²)/q` for
`|q| < 1` (`hA0`, `hA1`). The bounds for `θ₄`, `G`, `H` are proved, with the exponent of the
`G`, `H` bound corrected as in `n9_c101_a`. The classes are stated through `h` (the text's
`k ≡ ±2` resp. `k ≡ ±1 (mod 5)` for `ω = e(k/m)`, `k ≡ 2h`).

[formalises: v236 Corollary 101 (b, given Lemma P315, Watson's relations)] -/
theorem n9_c101_b {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q)
    (hA0 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f0 q + 2 * n6_c101_F0 (q ^ 2) - 2 = n6_c101_phi0 (-q ^ 2) + n6_c101_psi0 q)
    (hA1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * q * n6_c101_F1 (q ^ 2) = n6_c101_psi1 q - n6_c101_phi1 (-q ^ 2) / q)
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
  n9_c101_b_core hm hm5 hh hζ hW0 hW1 hA0 hA1 (n9_rr_decay_G hm hh hζ)
    (n9_rr_decay_H hm hh hζ) hD0 hD1

/-- **Corollary 101** (v236), (a) and (b), given Lemma P315 (c) and Watson's relations: the
statements of `n9_c101_a` and `n9_c101_b`.

Scope: as in `n9_c101_a` and `n9_c101_b`. Lemma P314, Theorem 248 (a) and the bounds for `θ₄`,
`G`, `H` are no longer hypotheses (the `G`, `H` bound of the text, which is false, is replaced
by a correct one, see `n9_c101_a`). What remains: the two decay statements of Lemma P315 (c) of
v236 used for (b) (`hD0`, `hD1`, `n9_decay`; not formalised) and Watson's relations (`hW0`,
`hW1`, `hA0`, `hA1`; literature, Watson 1937).

[formalises: v236 Corollary 101 (a and b, given Lemma P315, Watson's relations)] -/
theorem n9_c101 {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q)
    (hA0 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f0 q + 2 * n6_c101_F0 (q ^ 2) - 2 = n6_c101_phi0 (-q ^ 2) + n6_c101_psi0 q)
    (hA1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * q * n6_c101_F1 (q ^ 2) = n6_c101_psi1 q - n6_c101_phi1 (-q ^ 2) / q)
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
  ⟨n9_c101_a hm hh hζ hW0 hW1,
    fun hm5 ↦ n9_c101_b hm hm5 hh hζ hW0 hW1 hA0 hA1 hD0 hD1⟩

end MockTheta.N9
