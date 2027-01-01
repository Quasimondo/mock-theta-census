module

public import MockTheta.N62UScheme
public import MockTheta.N62SThm4
import Mathlib.Tactic

/-!
# v28 Theorem 19 (a), (b): growth of `ψ₁*`, `ψ₀*`, `f₁*`, `f₀*` along the rays `arg x = ε`

Notation of v28 §1: `x = r·e^{iε}`, `q = e(x)`, `t = −2πix` (so `|t| = 2πr`),
`A = (π/√3)^{1/2}` (`n62_A`), `Cl₂ = Cl₂(π/3)`, `λ₁(ε) = Cl₂cos ε − (π²/3)sin ε`,
`λ₂(ε) = Cl₂cos ε − (7π²/3)sin ε`. The four functions are `ψ₁* = n21_F q (−1)`,
`ψ₀* = q·n21_F q (−q)`, `f₁* = n21_Fc q (−1)`, `f₀* = n21_Fc q (−q⁻¹)`.

* `n62_u_thm19a` (**v28 Theorem 19 (a)**): for `0 < ε ≤ 10°`,
  `|ψ₁*|, |ψ₀*| = A·|t|^{−1/2}·e^{λ₁(ε)/|t|}·(1 + o(1))` as `r → 0⁺`;
* `n62_u_thm19b` (**v28 Theorem 19 (b)**): for `0 < ε ≤ 2.5°`,
  `|f₁*|, |f₀*| = 2A·|t|^{−1/2}·e^{λ₂(ε)/|t|}·(1 + o(1))`;
* `n62_u_thm19`: both.

The proof follows the text: the laws of v19 Theorem 8 (`n62_thm8`), the bounded kernel term
(`n62_s_thm4` with `K = 0`) and the schemes `n62_u_psi_scheme`, `n62_u_f_scheme`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.V189

/-- The four laws of v19 Theorem 8 (`n62_thm8`) at `x` with the errors `e₁, …, e₄`. -/
def n62_u_laws (x e₁ e₂ e₃ e₄ : ℂ) : Prop :=
    let δ : ℝ := π / 18
    let t : ℂ := -2 * π * I * x
    let p := n21_p x
    let E := cexp (t / 6)
    n21_F (qOf x) (-1) = n21_P x * n21_J x δ (1 / (2 * z9_b x)) +
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₃) * E)) ∧
    qOf x * n21_F (qOf x) (-qOf x) =
      qOf (x / 2) * n21_P x * n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₄) * E * qOf (x / 2))) ∧
    n21_Fc (qOf x) (-1) = 2 * (n21_P x * n21_J x δ (1 / (2 * z9_b x))) -
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * ((1 + e₃) * E)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) =
      2 * (qOf (x / 2) * n21_P x * n21_J x δ (z9_b x + 1 / (2 * z9_b x))) +
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * n21_Fb p *
            ((1 + e₄) * E * qOf (x / 2)))

/-- On the ray `arg x = ε`, `0 < ε ≤ 10°`, the laws of v19 Theorem 8 hold for small `r` with
errors `eⱼ(r) → 0`. -/
lemma n62_u_data {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π / 18) :
    ∃ e₁ e₂ e₃ e₄ : ℝ → ℂ, Tendsto e₁ (𝓝[>] 0) (𝓝 0) ∧ Tendsto e₂ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto e₃ (𝓝[>] 0) (𝓝 0) ∧ Tendsto e₄ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] 0, n62_u_laws (n62_u_x ε r) (e₁ r) (e₂ r) (e₃ r) (e₄ r) := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h8⟩ := n62_thm8
  have h8' : ∀ x : ℂ, ∃ e₁ e₂ e₃ e₄ : ℂ, ‖x‖ ≤ x₁ → 0 < arg x → arg x ≤ π / 18 →
      ‖e₁‖ ≤ C * ‖x‖ ∧ ‖e₂‖ ≤ C * ‖x‖ ∧ ‖e₃‖ ≤ C * ‖x‖ ∧ ‖e₄‖ ≤ C * ‖x‖ ∧
        n62_u_laws x e₁ e₂ e₃ e₄ := by
    intro x
    by_cases hx : ‖x‖ ≤ x₁ ∧ 0 < arg x ∧ arg x ≤ π / 18
    · obtain ⟨e₁, e₂, e₃, e₄, b₁, b₂, b₃, b₄, hL⟩ := h8 x hx.1 hx.2.1 hx.2.2
      exact ⟨e₁, e₂, e₃, e₄, fun _ _ _ ↦ ⟨b₁, b₂, b₃, b₄, hL⟩⟩
    · exact ⟨0, 0, 0, 0, fun a b c ↦ absurd ⟨a, b, c⟩ hx⟩
  choose e₁ e₂ e₃ e₄ he using h8'
  have hreg : ∀ᶠ r in 𝓝[>] 0, ‖e₁ (n62_u_x ε r)‖ ≤ C * r ∧ ‖e₂ (n62_u_x ε r)‖ ≤ C * r ∧
      ‖e₃ (n62_u_x ε r)‖ ≤ C * r ∧ ‖e₄ (n62_u_x ε r)‖ ≤ C * r ∧
        n62_u_laws (n62_u_x ε r) (e₁ (n62_u_x ε r)) (e₂ (n62_u_x ε r)) (e₃ (n62_u_x ε r))
          (e₄ (n62_u_x ε r)) := by
    filter_upwards [n62_u_ev_pos, n62_u_ev_lt hx₁] with r hr hrx
    have hn := n62_u_norm_x (ε := ε) hr
    have ha := n62_u_arg_x (ε := ε) hr (by linarith) (by linarith)
    have := he (n62_u_x ε r) (by rw [hn]; exact hrx.le) (by rw [ha]; exact h0)
      (by rw [ha]; exact h1)
    rw [hn] at this
    exact this
  have hCr : Tendsto (fun r : ℝ ↦ C * r) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ⟨fun r ↦ e₁ (n62_u_x ε r), fun r ↦ e₂ (n62_u_x ε r), fun r ↦ e₃ (n62_u_x ε r),
    fun r ↦ e₄ (n62_u_x ε r), squeeze_zero_norm' ?_ hCr, squeeze_zero_norm' ?_ hCr,
    squeeze_zero_norm' ?_ hCr, squeeze_zero_norm' ?_ hCr, ?_⟩
  · filter_upwards [hreg] with r h using h.1
  · filter_upwards [hreg] with r h using h.2.1
  · filter_upwards [hreg] with r h using h.2.2.1
  · filter_upwards [hreg] with r h using h.2.2.2.1
  · filter_upwards [hreg] with r h using h.2.2.2.2

/-- The kernel terms `P·J(1/(2b))` and `q^{1/2}·P·J(b + 1/(2b))` are bounded on the ray
(v17 Theorem 4 with `K = 0`). -/
lemma n62_u_kernel_bd {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π / 18) :
    ∃ B : ℝ, ∀ᶠ r in 𝓝[>] 0,
      ‖n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18) (1 / (2 * z9_b (n62_u_x ε r)))‖ ≤ B ∧
      ‖qOf (n62_u_x ε r / 2) * n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18)
        (z9_b (n62_u_x ε r) + 1 / (2 * z9_b (n62_u_x ε r)))‖ ≤ B := by
  have hpi := Real.pi_pos
  obtain ⟨B, -, hB⟩ := n62_s_thm4
  refine ⟨B, ?_⟩
  filter_upwards [n62_u_ev_pos, n62_u_ev_lt (show (0 : ℝ) < 1 / (200 * π) by positivity)]
    with r hr hrx
  set x := n62_u_x ε r
  have hn : ‖x‖ = r := n62_u_norm_x hr
  have ha : arg x = ε := n62_u_arg_x hr (by linarith) (by linarith)
  have hxi : 0 < x.im := n62_f_im_pos (by rw [ha]; exact h0) (by rw [ha]; linarith)
  have hcone : x ∈ n62_s_cone :=
    ⟨n62_u_x_ne hr, by rw [hn]; exact hrx.le, by rw [ha, abs_of_pos h0]; linarith⟩
  obtain ⟨b1, b2⟩ := hB x hcone 0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.factorial_zero, Nat.cast_one,
    pow_zero, mul_one] at b1 b2
  have hP : n21_P x = n33_P x := n21_m_P hxi
  have hJ : ∀ u, n29_FJ (π / 18) x u = n21_J x (π / 18) u := fun u ↦ by
    simp only [n29_FJ, hxi, ↓reduceIte]
  rw [← hP, hJ] at b1 b2
  refine ⟨b1, ?_⟩
  rwa [mul_comm (n21_P x)] at b2

lemma n62_u_norm_phase (z : ℂ) (hz : z.re = 0) : ‖cexp z‖ = 1 := by
  rw [norm_exp, hz, Real.exp_zero]

/-- **v28 Theorem 19 (a).** For `0 < ε ≤ 10°` and `x = r·e^{iε}`, `r → 0⁺`:
`|ψ₁*(q)| = A·|t|^{−1/2}·e^{λ₁(ε)/|t|}·(1 + o(1))` and the same for `ψ₀*`, where
`λ₁(ε) = Cl₂(π/3)·cos ε − (π²/3)·sin ε`, `A = (π/√3)^{1/2}`, `|t| = 2πr`.

Scope: `ψ₁* = n21_F q (−1)`, `ψ₀* = q·n21_F q (−q)`, `q = e(r·e^{iε})`, and `1 + o(1)` is the
limit of the ratio as `r → 0⁺`. Hypotheses as in the text. Everything in (a) is formalised.
[formalises: v28 Theorem 19 (a)] -/
theorem n62_u_thm19a {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π / 18) :
    Tendsto (fun r : ℝ ↦ ‖n21_F (qOf (r * cexp (ε * I))) (-1)‖ /
      (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ ‖qOf (r * cexp (ε * I)) *
        n21_F (qOf (r * cexp (ε * I))) (-qOf (r * cexp (ε * I)))‖ /
      (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, hL⟩ := n62_u_data h0 h1
  obtain ⟨B, hB⟩ := n62_u_kernel_bd h0 h1
  have hE := n62_u_tendsto_E ε
  have hq := n62_u_tendsto_qh ε
  have hu : ∀ {e : ℝ → ℂ}, Tendsto e (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun r ↦ (1 + e r) * cexp (n62_u_t ε r / 6)) (𝓝[>] 0) (𝓝 1) := fun he ↦ by
    simpa using (tendsto_const_nhds.add he).mul hE
  have hu' : ∀ {e : ℝ → ℂ}, Tendsto e (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun r ↦ (1 + e r) * cexp (n62_u_t ε r / 6) * qOf (n62_u_x ε r / 2))
        (𝓝[>] 0) (𝓝 1) := fun he ↦ by
    simpa using ((tendsto_const_nhds.add he).mul hE).mul hq
  have h5 : ‖cexp (5 * π * I / 12)‖ = 1 := n62_u_norm_phase _ (by simp)
  have h5' : ‖cexp (-(5 * π * I / 12))‖ = 1 := n62_u_norm_phase _ (by simp)
  have h1' : ‖cexp (π * I / 12)‖ = 1 := n62_u_norm_phase _ (by simp)
  have h1'' : ‖cexp (-(π * I / 12))‖ = 1 := n62_u_norm_phase _ (by simp)
  constructor
  · have h := n62_u_psi_scheme h0 h1 (G := fun r ↦ n21_F (qOf (n62_u_x ε r)) (-1))
      (K := fun r ↦ n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18)
        (1 / (2 * z9_b (n62_u_x ε r))))
      (σ := 1) one_ne_zero h5 h5' (hB.mono fun r h ↦ h.1) (hu he₁) (hu he₃) ?_
    · simpa [n62_u_x] using h
    · filter_upwards [hL] with r hr
      dsimp only [n62_u_laws] at hr
      simp only [n62_u_t]
      rw [hr.1]
      ring
  · have h := n62_u_psi_scheme h0 h1
      (G := fun r ↦ qOf (n62_u_x ε r) * n21_F (qOf (n62_u_x ε r)) (-qOf (n62_u_x ε r)))
      (K := fun r ↦ qOf (n62_u_x ε r / 2) * n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18)
        (z9_b (n62_u_x ε r) + 1 / (2 * z9_b (n62_u_x ε r))))
      (σ := -1) (by norm_num) h1' h1'' (hB.mono fun r h ↦ h.2) (hu' he₂) (hu' he₄) ?_
    · simpa [n62_u_x] using h
    · filter_upwards [hL] with r hr
      dsimp only [n62_u_laws] at hr
      simp only [n62_u_t]
      rw [hr.2.1]
      ring

/-- **v28 Theorem 19 (b).** For `0 < ε ≤ 2.5°` and `x = r·e^{iε}`, `r → 0⁺`:
`|f₁*(q)| = 2A·|t|^{−1/2}·e^{λ₂(ε)/|t|}·(1 + o(1))` and the same for `f₀*`, where
`λ₂(ε) = Cl₂(π/3)·cos ε − (7π²/3)·sin ε`, `A = (π/√3)^{1/2}`, `|t| = 2πr`.

Scope: `f₁* = n21_Fc q (−1)`, `f₀* = n21_Fc q (−q⁻¹)`, `q = e(r·e^{iε})`, and `1 + o(1)` is the
limit of the ratio as `r → 0⁺`. Hypotheses as in the text. Everything in (b) is formalised.
[formalises: v28 Theorem 19 (b)] -/
theorem n62_u_thm19b {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π / 72) :
    Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-1)‖ /
      (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-(qOf (r * cexp (ε * I)))⁻¹)‖ /
      (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 1) := by
  have hpi := Real.pi_pos
  have h18 : ε ≤ π / 18 := by linarith
  obtain ⟨e₁, e₂, e₃, e₄, he₁, he₂, he₃, he₄, hL⟩ := n62_u_data h0 h18
  obtain ⟨B, hB⟩ := n62_u_kernel_bd h0 h18
  have hE := n62_u_tendsto_E ε
  have hq := n62_u_tendsto_qh ε
  have hu : ∀ {e : ℝ → ℂ}, Tendsto e (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun r ↦ (1 + e r) * cexp (n62_u_t ε r / 6)) (𝓝[>] 0) (𝓝 1) := fun he ↦ by
    simpa using (tendsto_const_nhds.add he).mul hE
  have hu' : ∀ {e : ℝ → ℂ}, Tendsto e (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun r ↦ (1 + e r) * cexp (n62_u_t ε r / 6) * qOf (n62_u_x ε r / 2))
        (𝓝[>] 0) (𝓝 1) := fun he ↦ by
    simpa using ((tendsto_const_nhds.add he).mul hE).mul hq
  have hB2 : ∀ᶠ r in 𝓝[>] 0, ‖2 * (n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18)
      (1 / (2 * z9_b (n62_u_x ε r))))‖ ≤ 2 * B ∧
      ‖2 * (qOf (n62_u_x ε r / 2) * n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18)
        (z9_b (n62_u_x ε r) + 1 / (2 * z9_b (n62_u_x ε r))))‖ ≤ 2 * B := by
    filter_upwards [hB] with r h
    rw [norm_mul, norm_mul (2 : ℂ), Complex.norm_two]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h5 : ‖cexp (5 * π * I / 12)‖ = 1 := n62_u_norm_phase _ (by simp)
  have h5' : ‖cexp (-(5 * π * I / 12))‖ = 1 := n62_u_norm_phase _ (by simp)
  have h1' : ‖cexp (π * I / 12)‖ = 1 := n62_u_norm_phase _ (by simp)
  have h1'' : ‖cexp (-(π * I / 12))‖ = 1 := n62_u_norm_phase _ (by simp)
  constructor
  · have h := n62_u_f_scheme h0 h1 (G := fun r ↦ n21_Fc (qOf (n62_u_x ε r)) (-1))
      (K := fun r ↦ 2 * (n21_P (n62_u_x ε r) * n21_J (n62_u_x ε r) (π / 18)
        (1 / (2 * z9_b (n62_u_x ε r)))))
      (σ := -2) (by norm_num) h5 h5' (hB2.mono fun r h ↦ h.1) (hu he₁) (hu he₃) ?_
    · simpa [n62_u_x] using h
    · filter_upwards [hL] with r hr
      dsimp only [n62_u_laws] at hr
      simp only [n62_u_t]
      rw [hr.2.2.1]
      ring
  · have h := n62_u_f_scheme h0 h1
      (G := fun r ↦ n21_Fc (qOf (n62_u_x ε r)) (-(qOf (n62_u_x ε r))⁻¹))
      (K := fun r ↦ 2 * (qOf (n62_u_x ε r / 2) * n21_P (n62_u_x ε r) *
        n21_J (n62_u_x ε r) (π / 18) (z9_b (n62_u_x ε r) + 1 / (2 * z9_b (n62_u_x ε r)))))
      (σ := 2) (by norm_num) h1' h1'' (hB2.mono fun r h ↦ h.2) (hu' he₂) (hu' he₄) ?_
    · simpa [n62_u_x] using h
    · filter_upwards [hL] with r hr
      dsimp only [n62_u_laws] at hr
      simp only [n62_u_t]
      rw [hr.2.2.2]
      ring

/-- **v28 Theorem 19 (a), (b).** Along the ray `x = r·e^{iε}`, `r → 0⁺`, with `|t| = 2πr`,
`A = (π/√3)^{1/2}`, `λ₁(ε) = Cl₂(π/3)·cos ε − (π²/3)·sin ε` and
`λ₂(ε) = Cl₂(π/3)·cos ε − (7π²/3)·sin ε`:
for `0 < ε ≤ 10°`, `|ψ₁*|, |ψ₀*| = A·|t|^{−1/2}·e^{λ₁(ε)/|t|}·(1 + o(1))`, and for `0 < ε ≤ 2.5°`,
`|f₁*|, |f₀*| = 2A·|t|^{−1/2}·e^{λ₂(ε)/|t|}·(1 + o(1))`.

Scope: `ψ₁* = n21_F q (−1)`, `ψ₀* = q·n21_F q (−q)`, `f₁* = n21_Fc q (−1)`,
`f₀* = n21_Fc q (−q⁻¹)` at `q = e(r·e^{iε})`, with `1 + o(1)` as the limit of the ratio as
`r → 0⁺`. Hypotheses as in the text. Not formalised: (c), the exclusion of modular growth, which
needs the Lemma of v28 §1 on modular, mock modular and false theta functions.
[formalises: v28 Theorem 19 (a and b)] -/
theorem n62_u_thm19 {ε : ℝ} (h0 : 0 < ε) :
    (ε ≤ π / 18 →
      Tendsto (fun r : ℝ ↦ ‖n21_F (qOf (r * cexp (ε * I))) (-1)‖ /
        (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
          Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ ‖qOf (r * cexp (ε * I)) *
          n21_F (qOf (r * cexp (ε * I))) (-qOf (r * cexp (ε * I)))‖ /
        (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
          Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
        (𝓝[>] 0) (𝓝 1)) ∧
    (ε ≤ π / 72 →
      Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-1)‖ /
        (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
          Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
        (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-(qOf (r * cexp (ε * I)))⁻¹)‖ /
        (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
          Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
        (𝓝[>] 0) (𝓝 1)) :=
  ⟨n62_u_thm19a h0, n62_u_thm19b h0⟩

end MockTheta.N62
