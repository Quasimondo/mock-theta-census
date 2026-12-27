module

public import MockTheta.N77Q20Bent
import Mathlib.Tactic

/-!
# v280 Lemma P387: the patch statement

* `n77_q20_Patch`: on a patch (half-block lists `Ls`, `Rs`, straight block list `P` of the patch
  function, parameter set `S`, `ε`-sector `[e₁/2 °, e₂/2 °]`, decay `κ`): Theorem 307 (3) for
  `F(a; ·) = n77_q10_Fp P (c a)` (analytic on the open sector, equal to the target on the real
  axis and the unique such continuation), the half-block lists cover the sector with overlaps
  `≥ ½°`, and `n77_q20_PB` (integrand bounds and block independence);
* `n77_q20_P0`: the `ψ₀*` integrands `H_{c(a)}e^{w}` obey `|·| ≤ Ce^{−κ|s|/2}` on every half-block,
  `n77_q20_P0_of` (from `n77_q20_PB` when `t₀ ≤ κ/2`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- **Lemma P387 on one patch** (constants `C_U = C`, `t₀`). -/
def n77_q20_Patch (Ls Rs : List n77_q20_HB) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ)
    (tgt : ℝ → ℝ → ℂ) (e1 e2 : ℤ) (κ C t0 : ℝ) : Prop :=
  n77_q10_T307F P S c tgt e1 e2 ∧ n77_q20_chain Ls ((e1 : ℝ) / 2) ((e2 : ℝ) / 2) ∧
    n77_q20_chain Rs ((e1 : ℝ) / 2) ((e2 : ℝ) / 2) ∧ n77_q20_PB Ls Rs P S c e1 e2 κ C t0

lemma n77_q20_Patch_mono {Ls Rs : List n77_q20_HB} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ} {e1 e2 : ℤ} {κ C t0 C' t0' : ℝ}
    (h : n77_q20_Patch Ls Rs P S c tgt e1 e2 κ C t0) (hC : C ≤ C') (ht : t0' ≤ t0) :
    n77_q20_Patch Ls Rs P S c tgt e1 e2 κ C' t0' :=
  ⟨h.1, h.2.1, h.2.2.1, n77_q20_PB_mono h.2.2.2 hC ht⟩

/-- The `ψ₀*` integrands `H_{c(a)}(s)e^{its}` on every half-block. -/
def n77_q20_P0 (Ls Rs : List n77_q20_HB) (S : Set ℝ) (c : ℝ → ℝ) (e1 e2 : ℤ) (κ C t0 : ℝ) :
    Prop :=
  ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t0 → n77_q10_hd e1 ≤ arg x →
    arg x ≤ n77_q10_hd e2 →
    (∀ L ∈ Ls, n77_q20_inR L x → ∀ s : ℂ, n77_q20_onL L x s →
      ‖n77_m9_H x (c a) s * cexp (I * n62_s_t x * s)‖ ≤ C * Real.exp (-(κ / 2 * ‖s‖))) ∧
    (∀ R ∈ Rs, n77_q20_inR R x → ∀ s : ℂ, n77_q20_onR R x s →
      ‖n77_m9_H x (c a) s * cexp (I * n62_s_t x * s)‖ ≤ C * Real.exp (-(κ / 2 * ‖s‖)))

theorem n77_q20_P0_of {Ls Rs : List n77_q20_HB} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    {c : ℝ → ℝ} {e1 e2 : ℤ} {κ C t0 : ℝ} (h : n77_q20_PB Ls Rs P S c e1 e2 κ C t0)
    (ht : t0 ≤ κ / 2) : n77_q20_P0 Ls Rs S c e1 e2 κ C t0 := by
  intro a ha x hx hxt h1 h2
  obtain ⟨hL, hR, -⟩ := h a ha x hx hxt h1 h2
  exact ⟨fun L hL' hxL s hs ↦ n77_q20_psi0 (hL L hL' hxL s hs) (hxt.trans ht),
    fun R hR' hxR s hs ↦ n77_q20_psi0 (hR R hR' hxR s hs) (hxt.trans ht)⟩

lemma n77_q20_small {x : ℂ} {x0 : ℝ} (ht : ‖n62_s_t x‖ ≤ 2 * π * min x0 (1 / 800)) :
    ‖x‖ ≤ x0 ∧ ‖x‖ ≤ 1 / 800 := by
  rw [n62_s_norm_t] at ht
  have hpi := Real.pi_pos
  have : ‖x‖ ≤ min x0 (1 / 800) := le_of_mul_le_mul_left ht (by positivity)
  exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩

end MockTheta.N77
