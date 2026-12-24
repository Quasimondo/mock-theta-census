module

public import MockTheta.N34ELemma
public import MockTheta.N39Adm
import Mathlib.Tactic

/-!
# v30 Lemma E: bounds on the line `e^{−iδ₀}ℝ`

The case `y₀ = 0`, `w̃ = 1` of Lemma E′ of v35 (`N34.n34_lemmaE`): for a compact set `K` of
moduli `x` in the cut plane with `|arg b| < π/2 − δ₀` there is one constant `C` bounding
`1/Φ_b(y)` for `s ≤ 0`, `e^{πiy²}/Φ_b(y)` for `s ≥ 0` and `1/(1 + e^{2πy/b})`, `y = s·e^{−iδ₀}`.
The line meets no zero of `Φ_b` and no kernel pole: its height is `0`, the zeros of `Φ_b` lie
below the height of `−c_b < 0`, and the kernel poles `ib(k + ½)` have heights `(k + ½)·h(ib)`.
-/

@[expose] public section

open Complex Set

noncomputable section

namespace MockTheta.N73

open scoped Real
open MockTheta.Z9 MockTheta.N28 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39

/-- The line through `0` is admissible for the strip `0` at `c₀ = 0`, `h₀ = 0`. -/
lemma n73g_adm_zero {x : ℂ} (hx : x ∈ slitPlane) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) : n34_l_adm x 0 0 δ 0 := by
  have hI := (n33_m_ht_pos (n33_b_ne hx) hδ hδ').1
  have e : ∀ k : ℤ, n34_l_s x 0 k = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (I * z9_b x) := fun k ↦ by
    rw [n34_l_s]; push_cast; ring
  refine ⟨hδ, hδ', ?_, n39_ht_cb_neg hx hδ hδ', ?_⟩
  · rw [e, n33_m_ht_smul]; push_cast; nlinarith
  · rw [e, n33_m_ht_smul]; push_cast; nlinarith

/-- **v30 Lemma E (bounds on the line).** Let `0 < δ₀` and let `K` be a compact subset of
`{x ∈ ℂ ∖ (−∞, 0] : |arg b| < π/2 − δ₀}`. There is `C` with `|1/Φ_b(y)| ≤ C` for
`y = s·e^{−iδ₀}`, `s ≤ 0`, `|e^{πiy²}/Φ_b(y)| ≤ C` for `s ≥ 0`, and `|1/(1 + e^{2πy/b})| ≤ C`,
for all `x ∈ K`.

Scope: everything is covered. `1/Φ_b` is `n34_e_iPhi` (the product at the modulus `x` or
`1/x`, and Faddeev's integral on the positive axis), `b = z9_b x`; the condition `δ₀ < π/2`
of the text follows from `|arg b| < π/2 − δ₀`. Lemma Φ of v16, on which the text rests, is
not a hypothesis: the inversion relation and `Φ_b = Φ_{1/b}` enter through `N34.n34_lemmaE`.
[formalises: v30 Lemma E] -/
theorem n73g_lemmaE {δ₀ : ℝ} (hδ : 0 < δ₀) {K : Set ℂ} (hK : IsCompact K)
    (hKs : ∀ x ∈ K, x ∈ slitPlane ∧ |arg (z9_b x)| < π / 2 - δ₀) :
    ∃ C > 0, ∀ x ∈ K, ∀ s : ℝ,
      (s ≤ 0 → ‖n34_e_iPhi x (s * cexp (-(δ₀ * I)))‖ ≤ C) ∧
      (0 ≤ s → ‖cexp (π * I * (s * cexp (-(δ₀ * I))) ^ 2) *
        n34_e_iPhi x (s * cexp (-(δ₀ * I)))‖ ≤ C) ∧
      ‖(1 + cexp (2 * π * (s * cexp (-(δ₀ * I))) / z9_b x))⁻¹‖ ≤ C := by
  set f : ℂ → ℂ × ℝ × ℂ := fun x ↦ (x, δ₀, 0)
  set g : ℂ → (ℂ × ℝ × ℂ) × ℂ := fun x ↦ ((x, δ₀, 0), 1)
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hadm : ∀ x ∈ K, n34_l_adm x 0 0 δ₀ 0 := fun x hx ↦
    n73g_adm_zero (hKs x hx).1 hδ (by linarith [(hKs x hx).2])
  have hy0 : n33_m_y0 δ₀ 0 = 0 := by simp [n33_m_y0]
  obtain ⟨C, hC, hb, hk⟩ := n34_lemmaE (𝒦 := f '' K) (hK.image hf) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(hKs x hx).1, hδ, by linarith [(hKs x hx).2], fun s ↦ ?_⟩
      have := n39_line_good (hKs x hx).1 (hadm x hx) s
      rw [hy0, zero_add] at this
      simpa [f] using this)
    (W := g '' K) (hK.image hg) (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨one_ne_zero, fun s ↦ ?_⟩
      have := n39_ker_ne (hKs x hx).1 (hadm x hx) s
      simpa [g, hy0] using this)
  refine ⟨C, hC, fun x hx s ↦ ⟨?_, ?_, ?_⟩⟩
  · have := (hb (f x) ⟨x, hx, rfl⟩ s).1
    simpa [f] using this
  · have := (hb (f x) ⟨x, hx, rfl⟩ s).2
    simpa [f] using this
  · have := hk (g x) ⟨x, hx, rfl⟩ s
    simpa [g] using this

end MockTheta.N73

end
