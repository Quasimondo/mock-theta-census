module

public import MockTheta.N9T248
import Mathlib.Tactic

/-!
# v236 Corollary 101 from the radial decay of `θ₄G`, `θ₄H`

`n6_c101_a`, `n6_c101_b` (`MockTheta/N6C101.lean`) assume `|G(ζe^{−t})|, |H(ζe^{−t})| ≤
Ce^{π²/(60m²t)}`, as the text of Corollary 101 does. That bound is false (already at `m = 1`:
`G(e^{−t}) ~ 0.85·e^{π²/(15t)}`; `n9_rr_hG_false` in `N9RR.lean`): the Rogers–Ramanujan modular
law gives the exponent `π²/(15m²t)` (the transformed nome has modulus `e^{−4π²/(m²t)}`, and
`4·(1/60) = 1/15`). The argument of the text is unaffected, since `1/4 − 1/15 = 11/60 > 0`.

Here Corollary 101 is proved from what the argument uses: Watson's relations and
`θ₄(0, rζ)G(rζ) → 0`, `θ₄(0, rζ)H(rζ) → 0` as `r → 1⁻` (`n9_c101_a_core`, `n9_c101_b_core`),
with Lemma P314 (b) (`n9_p314_b`) and Theorem 248 (a) (`n9_t248_a`) inserted. The two limits
are proved in `N9RR.lean` (`n9_rr_decay_G`, `n9_rr_decay_H`), and the tagged statements are in
`N9C101b.lean`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N9

open MockTheta.N6

/-- Corollary 101 (a) from Watson's relations and the radial decay of `θ₄G`, `θ₄H`. -/
theorem n9_c101_a_core {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q)
    (hdec0 : Tendsto (fun r : ℝ ↦ n6_c101_theta4 (r * ζ) * n6_c101_G (r * ζ)) (𝓝[<] 1) (𝓝 0))
    (hdec1 : Tendsto (fun r : ℝ ↦ n6_c101_theta4 (r * ζ) * n6_c101_H (r * ζ)) (𝓝[<] 1)
      (𝓝 0)) :
    n6_c101_phi0 (-ζ ^ 2) = Z2.zf_phi0 m (ζ ^ 2) ∧
    n6_c101_phi1 (-ζ ^ 2) = Z2.zf_phi1 m (ζ ^ 2) ∧
    n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ / 2 ∧ n6_c101_f0 ζ / 2 = n6_c101_psi0m m ζ ∧
    n6_c101_phi1 (-ζ ^ 2) = -(ζ / 2) * n6_c101_f1 ζ ∧
    -(ζ / 2) * n6_c101_f1 ζ = -ζ * n6_c101_psi1m m ζ := by
  obtain ⟨-, -, -, -, hP1, hP0⟩ := n9_p314_b hm hh hζ
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hω : (ζ ^ 2) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hm0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0.ne'
  obtain ⟨ht0, ht1⟩ := n6_c101_phi_root hm hω
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  -- `φ₀`
  have hL0 : Tendsto (fun s : ℝ ↦ 2 * n6_c101_phi0 (-((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
      (𝓝 (n6_c101_f0 ζ + 0)) := by
    refine (hP0.1.add hdec0).congr' ?_
    filter_upwards [hev] with s hs
    have := hW0 _ (n6_c101_norm_lt hζn hs)
    linear_combination (-1 : ℂ) * this
  have e0 : 2 * n6_c101_phi0 (-ζ ^ 2) = n6_c101_f0 ζ + 0 :=
    tendsto_nhds_unique ((n6_c101_phi0_radial hm hprim).const_mul 2) hL0
  -- `φ₁`
  have hq := n6_c101_ofReal_tendsto ζ
  have hL1 : Tendsto (fun s : ℝ ↦ 2 * n6_c101_phi1 (-((s : ℂ) * ζ) ^ 2) / ((s : ℂ) * ζ))
      (𝓝[<] 1) (𝓝 (0 - n6_c101_f1 ζ)) := by
    refine (hdec1.sub hP1.1).congr' ?_
    filter_upwards [hev] with s hs
    have := hW1 _ (n6_c101_norm_lt hζn hs)
    linear_combination (-1 : ℂ) * this
  have e1 : 2 * n6_c101_phi1 (-ζ ^ 2) / ζ = 0 - n6_c101_f1 ζ :=
    tendsto_nhds_unique (((n6_c101_phi1_radial hm hprim).const_mul 2).div hq hζ0) hL1
  refine ⟨ht0, ht1, by linear_combination e0 / 2, by rw [hP0.2]; ring, ?_,
    by rw [hP1.2]; ring⟩
  field_simp at e1
  linear_combination e1 / 2

/-- Corollary 101 (b) from Watson's relations, the radial decay of `θ₄G`, `θ₄H` and the decay
statements of Lemma P315 (c). -/
theorem n9_c101_b_core {m h : ℕ} (hm : Odd m) (hm5 : 5 ∣ m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m)))
    (hW0 : ∀ q : ℂ, ‖q‖ < 1 →
      2 * n6_c101_phi0 (-q ^ 2) - n6_c101_f0 q = n6_c101_theta4 q * n6_c101_G q)
    (hW1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * n6_c101_phi1 (-q ^ 2) / q = n6_c101_theta4 q * n6_c101_H q)
    (hA0 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f0 q + 2 * n6_c101_F0 (q ^ 2) - 2 = n6_c101_phi0 (-q ^ 2) + n6_c101_psi0 q)
    (hA1 : ∀ q : ℂ, ‖q‖ < 1 →
      n6_c101_f1 q + 2 * q * n6_c101_F1 (q ^ 2) = n6_c101_psi1 q - n6_c101_phi1 (-q ^ 2) / q)
    (hdec0 : Tendsto (fun r : ℝ ↦ n6_c101_theta4 (r * ζ) * n6_c101_G (r * ζ)) (𝓝[<] 1) (𝓝 0))
    (hdec1 : Tendsto (fun r : ℝ ↦ n6_c101_theta4 (r * ζ) * n6_c101_H (r * ζ)) (𝓝[<] 1)
      (𝓝 0))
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
      -3 * ζ⁻¹ * n6_c101_psi1m m ζ = 3 * (ζ ^ 2)⁻¹ * n6_c101_phi1 (-ζ ^ 2)) := by
  obtain ⟨-, -, -, -, hP1, hP0⟩ := n9_p314_b hm hh hζ
  obtain ⟨hT1', hT0'⟩ := n9_t248_a hm hm5 hh hζ hD1 hD0
  have hT0 : h % 5 = 1 ∨ h % 5 = 4 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi0 (r * ζ)) (𝓝[<] 1) (𝓝 (-n6_c101_psi0m m ζ)) :=
    fun hc ↦ by
      obtain ⟨h1, h2, -⟩ := hT0' hc
      rwa [h2] at h1
  have hT1 : h % 5 = 2 ∨ h % 5 = 3 →
      Tendsto (fun r : ℝ ↦ n6_c101_psi1 (r * ζ)) (𝓝[<] 1) (𝓝 (-n6_c101_psi1m m ζ)) :=
    fun hc ↦ by
      obtain ⟨h1, h2, -⟩ := hT1' hc
      rwa [h2] at h1
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hm0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0.ne'
  obtain ⟨-, -, a0, a0', a1, a1'⟩ := n9_c101_a_core hm hh hζ hW0 hW1 hdec0 hdec1
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  have hq := n6_c101_ofReal_tendsto ζ
  have hφ0 := n6_c101_phi0_radial hm hprim
  have hφ1 := n6_c101_phi1_radial hm hprim
  set X := n6_c101_psi0m m ζ
  set Y := n6_c101_psi1m m ζ
  have hX : n6_c101_phi0 (-ζ ^ 2) = X := a0.trans a0'
  have hY : n6_c101_phi1 (-ζ ^ 2) = -ζ * Y := a1.trans a1'
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · -- `F₀(q²) = (φ₀(−q²) + ψ₀(q) − f₀(q) + 2)/2`
    have hF : Tendsto (fun s : ℝ ↦ n6_c101_F0 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1) (𝓝 (1 - X)) := by
      have hlim := ((((hφ0.add (hT0 hc)).sub hP0.1).add_const 2).div_const 2)
      rw [hX, hP0.2, show (X + -X - 2 * X + 2) / 2 = 1 - X by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev] with s hs
      have := hA0 _ (n6_c101_norm_lt hζn hs)
      linear_combination (-1 / 2 : ℂ) * this
    have hχ : Tendsto (fun s : ℝ ↦ n6_c101_chi0 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
        (𝓝 (2 - 3 * X)) := by
      have hlim := (hF.const_mul 2).sub hφ0
      rw [hX, show 2 * (1 - X) - X = 2 - 3 * X by ring] at hlim
      refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
      simp only [n6_c101_chi0]
    exact ⟨n6_c101_sqrt_comp hF, by rw [hX], n6_c101_sqrt_comp hχ, by rw [hX]⟩
  · -- `F₁(q²) = (ψ₁(q) − φ₁(−q²)/q − f₁(q))/(2q)`
    have hF : Tendsto (fun s : ℝ ↦ n6_c101_F1 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
        (𝓝 (-ζ⁻¹ * Y)) := by
      have hlim := (((hT1 hc).sub (hφ1.div hq hζ0)).sub hP1.1).div (hq.const_mul 2)
        (mul_ne_zero two_ne_zero hζ0)
      rw [hY, hP1.2, show (-Y - -ζ * Y / ζ - 2 * Y) / (2 * ζ) = -ζ⁻¹ * Y by
        field_simp; ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [hev] with s hs
      have hs0 : (s : ℂ) * ζ ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.2 hs.1.ne') hζ0
      have := hA1 _ (n6_c101_norm_lt hζn hs)
      simp only [Pi.div_apply]
      rw [div_eq_iff (mul_ne_zero two_ne_zero hs0)]
      linear_combination (-1 : ℂ) * this
    have hχ : Tendsto (fun s : ℝ ↦ n6_c101_chi1 (((s : ℂ) * ζ) ^ 2)) (𝓝[<] 1)
        (𝓝 (-3 * ζ⁻¹ * Y)) := by
      have hlim := (hF.const_mul 2).add (hφ1.div (hq.pow 2) (pow_ne_zero 2 hζ0))
      rw [hY, show 2 * (-ζ⁻¹ * Y) + -ζ * Y / ζ ^ 2 = -3 * ζ⁻¹ * Y by
        field_simp; ring] at hlim
      refine hlim.congr' (Eventually.of_forall fun s ↦ ?_)
      simp only [n6_c101_chi1, Pi.div_apply]
    refine ⟨n6_c101_sqrt_comp hF, ?_, n6_c101_sqrt_comp hχ, ?_⟩
    · rw [hY]; field_simp
    · rw [hY]; field_simp

end MockTheta.N9
