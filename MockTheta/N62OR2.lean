module

public import MockTheta.N62ORPath
public import MockTheta.N62OIdent
import Mathlib.Tactic

/-!
# v21 Lemma R2′: the dual series `W`, `p·W₃` at `p = −1`

Notation of v21 §1: `X` odd, `x = 1/X + iε`, `p = e^{−πi/x}` (`n21_p`), `W(p) = 𝒲(1; p)`,
`W₃(p) = 𝒲(p²; p)` (`n21_W`), `F_a`, `F_b` (`n21_Fa`, `n21_Fb`), `ψ(p) = Σ p^{n(n+1)/2}`,
`P_±(p) = Σ p^{2k²±k}/(p²; p²)_k` (`n62_o_psi`, `n62_o_Pp`, `n62_o_Pm`).

* `n62_o_R2_region`: as `w → 0` in `R = {Re w > 0, |Im w| ≤ (Re w)²}`, with `p = −e^{−w}`:
  `F_a → −⅓`, `F_b → ⅓`, `ψP_± → 0`, hence `W → ⅓`, `p·W₃ → −⅓`, by the identities (V), (VI)
  of v4 (`n62_o_identV`, `n62_o_identVI`);
* `n62_o_lemmaR2b` (**Lemma R2′**): the same along the path `x = 1/X + iε`, `ε → 0⁺`, for every
  odd `X` (`n62_o_p_path`, `n62_o_w_tendsto`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N47

lemma n62_o_le_e_plus (k : ℕ) : k ≤ 2 * k ^ 2 + k := Nat.le_add_left _ _

lemma n62_o_le_e_minus (k : ℕ) : k ≤ 2 * k ^ 2 - k := by
  have : 2 * k ≤ 2 * k ^ 2 := by nlinarith
  omega

lemma n62_o_psiPp_tendsto :
    Tendsto (fun w ↦ n62_o_psi (n62_o_pw w) * n62_o_Pp (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 0) :=
  n62_o_psi_series_tendsto (fun k ↦ 2 * k ^ 2 + k) n62_o_le_e_plus

lemma n62_o_psiPm_tendsto :
    Tendsto (fun w ↦ n62_o_psi (n62_o_pw w) * n62_o_Pm (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 0) :=
  n62_o_psi_series_tendsto (fun k ↦ 2 * k ^ 2 - k) n62_o_le_e_minus

/-- Lemma R2′ in the tangential region `R` (`p = −e^{−w}`, `w → 0`, `|Im w| ≤ (Re w)²`). -/
theorem n62_o_R2_region :
    Tendsto (fun w ↦ n21_Fa (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 (-(1 / 3))) ∧
    Tendsto (fun w ↦ n21_Fb (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun w ↦ n62_o_psi (n62_o_pw w) * n62_o_Pp (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 0) ∧
    Tendsto (fun w ↦ n62_o_psi (n62_o_pw w) * n62_o_Pm (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 0) ∧
    Tendsto (fun w ↦ n21_W (n62_o_pw w) 1) (𝓝[n62_o_R] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun w ↦ n62_o_pw w * n21_W (n62_o_pw w) (n62_o_pw w ^ 2)) (𝓝[n62_o_R] 0)
      (𝓝 (-(1 / 3))) := by
  refine ⟨n62_o_Fa_tendsto, n62_o_Fb_tendsto, n62_o_psiPp_tendsto, n62_o_psiPm_tendsto, ?_, ?_⟩
  · have h := n62_o_psiPp_tendsto.sub n62_o_Fa_tendsto
    rw [zero_sub, neg_neg] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have := n62_o_identV (n62_o_pw_ne w) (n62_o_norm_pw_lt hw.1)
    linear_combination -this
  · have h := n62_o_psiPm_tendsto.sub n62_o_Fb_tendsto
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have := n62_o_identVI (n62_o_pw_ne w) (n62_o_norm_pw_lt hw.1)
    linear_combination -this

/-- **Lemma R2′** of v21: let `X ≥ 1` be odd and `p = e^{−πi/x}` on the path `x = 1/X + iε`.
As `ε → 0⁺`: `F_a(p) → −⅓`, `F_b(p) → ⅓`, `ψ(p)·P_±(p) → 0`; hence `W(p) → ⅓` and
`p·W₃(p) → −⅓`.

Scope: every odd `X ≥ 1` (the text: odd `X ≥ 5`, from Theorem 11). On the path
`p = −e^{−w}` with `|Im w| ≤ (Re w)²` (`n62_o_w_tendsto`; the text: `0 < φ ≤ δ²`). The proof
follows the text except for the bounds: `|(p; p²)_n| ≥ 2^{−n}` for the factors with
`kℓ > 1` (the text: `e^{−0.3/δ}`), and `|P_±| ≤ e^{π²/(12ℓ)}/(1 − e^{−ℓ})` from
`(Q; Q)_∞ ≥ e^{−π²/(12ℓ)}` instead of the Rogers–Ramanujan product, which suffices against
`|ψ(p)| ≤ Kℓ^{−1/2}e^{−π²/(10ℓ)}`; `ψ`, `P_±` are `n62_o_psi`, `n62_o_Pp`, `n62_o_Pm`.
[formalises: v21 Lemma R2′] -/
theorem n62_o_lemmaR2b {X : ℕ} (hX : Odd X) :
    Tendsto (fun ε ↦ n21_Fa (n21_p (n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 (-(1 / 3))) ∧
    Tendsto (fun ε ↦ n21_Fb (n21_p (n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun ε ↦ n62_o_psi (n21_p (n47_xe (1 / X) ε)) *
      n62_o_Pp (n21_p (n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ n62_o_psi (n21_p (n47_xe (1 / X) ε)) *
      n62_o_Pm (n21_p (n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε ↦ n21_W (n21_p (n47_xe (1 / X) ε)) 1) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun ε ↦ n21_p (n47_xe (1 / X) ε) *
      n21_W (n21_p (n47_xe (1 / X) ε)) (n21_p (n47_xe (1 / X) ε) ^ 2)) (𝓝[>] 0)
      (𝓝 (-(1 / 3))) := by
  have hw := n62_o_w_tendsto hX
  have hp : ∀ ε, n21_p (n47_xe (1 / X) ε) = n62_o_pw (n62_o_wpath X ε) := n62_o_p_path hX
  simp only [hp]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := n62_o_R2_region
  exact ⟨h1.comp hw, h2.comp hw, h3.comp hw, h4.comp hw, h5.comp hw, h6.comp hw⟩

end MockTheta.N62
