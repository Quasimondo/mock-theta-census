module

public import MockTheta.N71DPer
public import MockTheta.LemmaP192a
public import MockTheta.LemmaP192b
public import MockTheta.Theorem226
import Mathlib.Tactic

/-!
# v217 Theorem 230 (c), (d): `𝒪` near `q = −1` and `q = 1` in the wide sector

Lemma P267 (b), (c) of v217 are not yet available; their consequences used here are the explicit
hypotheses `n71_d_HypP267b1` (the expansion of `g_i` for `0 ≤ σ ≤ Λ`), `n71_d_HypP267b2` (the
bound `|g_i| ≤ C·t^{−k}·e^{0.035/t}` for `−Λ ≤ σ ≤ 0`) and `n71_d_HypP267c2` (the bound
`|g₁| ≤ C·t^{−k}·e^{b(σ)/t}` for `|σ| ≤ Λ`), `Λ = √224`, `τ = n71_tau t σ = t(1 + iσ)`.

* (c): `𝒪(−e^{−τ}) = g₁(τ − πi) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ)` (`V189.gc_sub_pi_I`) and
  `g_{−i}(τ) = conj g_i(τ̄)` (`V189.gc_conj`);
* (d): Lemma P192 (b) of v190 (`V190.lemmaP192_b`) with the coefficients of Theorem 226 /
  Corollary 75 of v213 (`V213.corollary75`), and `n71_d_HypP267c2`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-- Lemma P267 (b) of v217, the expansion at `q = −1` (hypothesis): for every `J ≥ 1` there are
`t₀ > 0`, `C` with `g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} β_jτ^j + ε)`, `|ε| ≤ C|τ|^J`, for
`0 < t ≤ t₀`, `0 ≤ σ ≤ Λ = √224`. -/
def n71_d_HypP267b1 : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ > 0, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √224 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * ‖n71_tau t σ‖ ^ J ∧
      gc I (n71_tau t σ) = cexp (I * V210.Vcl / (2 * n71_tau t σ)) *
        (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ range J, V190.bP j * n71_tau t σ ^ j + ε))

/-- Lemma P267 (b) of v217, the bound for `−Λ ≤ σ ≤ 0` (hypothesis):
`|g_i(τ)| ≤ C·t^{−k}·e^{0.035/t}`. -/
def n71_d_HypP267b2 : Prop :=
  ∃ t₀ > 0, ∃ C k : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√224 ≤ σ → σ ≤ 0 →
    ‖gc I (n71_tau t σ)‖ ≤ C / t ^ k * Real.exp (0.035 / t)

/-- Lemma P267 (c) of v217, the bound at `q = 1` (hypothesis): `|g₁(τ)| ≤ C·t^{−k}·e^{b(σ)/t}`
for `|σ| ≤ Λ`, `b(σ) = (π²/12 + (π/6)|σ|·e^{−π/(2|σ|)})/(1 + σ²)`. -/
def n71_d_HypP267c2 : Prop :=
  ∃ t₀ > 0, ∃ C k : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √224 →
    ‖gc 1 (n71_tau t σ)‖ ≤ C / t ^ k *
      Real.exp ((π ^ 2 / 12 + π / 6 * |σ| * Real.exp (-(π / (2 * |σ|)))) / (1 + σ ^ 2) / t)

lemma n71_d_conj_tau (t σ : ℝ) : starRingEnd ℂ (n71_tau t σ) = n71_tau t (-σ) := by
  simp only [n71_tau, map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma n71_d_norm_tau_neg (t σ : ℝ) : ‖n71_tau t (-σ)‖ = ‖n71_tau t σ‖ := by
  rw [← n71_d_conj_tau, Complex.norm_conj]

/-- `C·t^{−k} ≤ D·t^{−D}` for `0 < t ≤ 1`, `|C| ≤ D`, `k ≤ D`. -/
lemma n71_d_rpow_conv {t C k D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC : |C| ≤ D) (hk : k ≤ D) :
    C / t ^ k ≤ D * t ^ (-D) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
  have h1 : t ^ (-k) ≤ t ^ (-D) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have h0 : 0 < t ^ (-k) := Real.rpow_pos_of_pos ht _
  calc C * t ^ (-k) ≤ |C| * t ^ (-k) := mul_le_mul_of_nonneg_right (le_abs_self C) h0.le
    _ ≤ D * t ^ (-D) := mul_le_mul hC h1 h0.le ((abs_nonneg C).trans hC)

/-- `𝒪(−e^{−τ}) = conj 𝒪(−e^{−τ̄})`, i.e. `g₁(τ − πi) = conj g₁(τ̄ − πi)`. -/
lemma n71_d_gc_minus_conj (τ : ℂ) :
    gc 1 (τ - π * I) = starRingEnd ℂ (gc 1 (starRingEnd ℂ τ - π * I)) := by
  rw [← gc_conj, map_one]
  have e : starRingEnd ℂ (starRingEnd ℂ τ - π * I) = (τ - π * I) + 2 * π * I * ((1 : ℤ) : ℂ) := by
    simp only [map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, n71_d_gc_add]

/-- **Theorem 230 (c)** of v217 (near `q = −1`), given Lemma P267 (b): for every `J ≥ 1` there
are `t₀`, `C` such that for `0 < t ≤ t₀`, `0 ≤ σ ≤ Λ`, `τ = t(1 + iσ)`:
`𝒪(−e^{−τ}) = ½(1 + i)·(2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε) + 𝔈`, `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{0.035/t}`; and `𝒪(−e^{−τ}) = conj 𝒪(−e^{−τ̄})` for every `τ` (the statement
for `−Λ ≤ σ ≤ 0`).

Scope: `Λ = √224`, `𝒪(−e^{−τ}) = g₁(τ − πi)` (`V189.gc 1`), `β_j = V190.bP j` (the coefficients
of Lemma P192 (a) of v190, those of the note by Corollary 75 of v213); Lemma P267 (b) of v217 is
the pair of hypotheses `n71_d_HypP267b1`, `n71_d_HypP267b2`; the text's `O(t^{−C}e^{0.035/t})`
with the same `C` as the expansion.
[formalises: v217 Theorem 230 (c, given Lemma P267)] -/
theorem n71_d_T230c (H1 : n71_d_HypP267b1) (H2 : n71_d_HypP267b2) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √224 →
      ∃ ε E : ℂ, gc 1 (n71_tau t σ - π * I) =
        (1 + I) / 2 * (((√(2 / √3) : ℝ) : ℂ) * cexp (I * V210.Vcl / (2 * n71_tau t σ)) *
          (∑ j ∈ range J, V190.bP j * n71_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n71_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.035 / t)) ∧
    ∀ τ : ℂ, gc 1 (τ - π * I) = starRingEnd ℂ (gc 1 (starRingEnd ℂ τ - π * I)) := by
  refine ⟨fun J hJ ↦ ?_, n71_d_gc_minus_conj⟩
  obtain ⟨t₁, ht₁, C₁, h₁⟩ := H1 J hJ
  obtain ⟨t₂, ht₂, C₂, k, h₂⟩ := H2
  set D := max (max |C₁| |C₂|) k
  refine ⟨min (min t₁ t₂) 1, D, lt_min (lt_min ht₁ ht₂) one_pos, fun t σ ht htt h0 hl ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htt₁ : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₂ : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨ε, hε, he⟩ := h₁ t σ ht htt₁ h0 hl
  have hb := h₂ t (-σ) ht htt₂ (by linarith) (by linarith)
  have hre : 0 < (n71_tau t σ).re := by simp [n71_tau, ht]
  have hgm : gc (-I) (n71_tau t σ) = starRingEnd ℂ (gc I (n71_tau t (-σ))) := by
    rw [← gc_conj, Complex.conj_I, ← n71_d_conj_tau, Complex.conj_conj]
  refine ⟨ε, (1 - I) / 2 * starRingEnd ℂ (gc I (n71_tau t (-σ))), ?_, ?_, ?_⟩
  · rw [gc_sub_pi_I hre, he, hgm]; ring
  · exact hε.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))) (by positivity))
  · have h12 : ‖(1 - I) / 2‖ ≤ 1 := by
      rw [norm_div, RCLike.norm_ofNat, div_le_one (by norm_num)]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_one, Complex.norm_I]; norm_num
    rw [norm_mul, Complex.norm_conj]
    have hconv := n71_d_rpow_conv (C := C₂) (k := k) (D := D) ht ht1
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
    calc ‖(1 - I) / 2‖ * ‖gc I (n71_tau t (-σ))‖ ≤ 1 * (C₂ / t ^ k * Real.exp (0.035 / t)) :=
          mul_le_mul h12 hb (norm_nonneg _) zero_le_one
      _ ≤ D * t ^ (-D) * Real.exp (0.035 / t) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hconv (Real.exp_pos _).le

/-- **Theorem 230 (d)** of v217 (near `q = 1`), given Lemma P267 (c): for `|σ| ≤ 1`,
`𝒪(e^{−τ}) = (2/√5)^{1/2}·e^{π²/(20τ)}·(Σ_{j<J} α_jτ^j + ε)` with `|ε| ≤ C·t^J` (`≤ C|τ|^J`),
where `α_j = 2^j·a_j(½, ¼; (√5 − 1)/2)` (Theorem 226 of v213); for `1 ≤ |σ| ≤ Λ`,
`|𝒪(e^{−τ})| ≤ C·t^{−k}·e^{b(σ)/t}`.

Scope: `τ = n71_tau t σ = t(1 + iσ)`, `Λ = √224`, `𝒪(e^{−τ}) = g₁(τ)` (`V189.gc 1`); the
first part is Lemma P192 (b) of v190 (`V190.lemmaP192_b`, with `t₀ = 1/2`), its coefficients
`a_j = V190.aP j` identified with `α_j` by Corollary 75 of v213 (`V213.corollary75`, from Theorem
226); the second part is the hypothesis `n71_d_HypP267c2` (Lemma P267 (c)) restricted to
`1 ≤ |σ|`, with the power `t^{−k}` (real `k`) in place of `t^{−C}`.
[formalises: v217 Theorem 230 (d, given Lemma P267)] -/
theorem n71_d_T230d (H : n71_d_HypP267c2) :
    (∀ J : ℕ, ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 1 →
      ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
        gc 1 (n71_tau t σ) = cexp (π ^ 2 / (20 * n71_tau t σ)) *
          (((√(2 / √5) : ℝ) : ℂ) * (∑ j ∈ range J, V190.aP j * n71_tau t σ ^ j + ε))) ∧
    (∀ j : ℕ, V190.aP j = 2 ^ j * V213.aS (1 / 2) (1 / 4) (((√5 - 1) / 2 : ℝ) : ℂ) j) ∧
    ∃ t₀ > 0, ∃ C k : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 1 ≤ |σ| → |σ| ≤ √224 →
      ‖gc 1 (n71_tau t σ)‖ ≤ C / t ^ k *
        Real.exp ((π ^ 2 / 12 + π / 6 * |σ| * Real.exp (-(π / (2 * |σ|)))) / (1 + σ ^ 2) / t) := by
  refine ⟨fun J ↦ ?_, fun j ↦ (V213.corollary75 j).1, ?_⟩
  · obtain ⟨C, hC⟩ := V190.lemmaP192_b J
    exact ⟨C, fun t σ ht ht2 hσ ↦ hC t σ ht ht2 hσ⟩
  · obtain ⟨t₀, ht₀, C, k, h⟩ := H
    exact ⟨t₀, ht₀, C, k, fun t σ ht htt _ hσ ↦ h t σ ht htt hσ⟩

end MockTheta.N71
