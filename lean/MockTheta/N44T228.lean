module

public import MockTheta.N44T227
import Mathlib.Tactic

/-!
# v216 Theorem 228: `𝒪` near the roots of unity of the order 3

Given Lemma P264 of v216 (the hypothesis `n44_Hyp264`: the expansions and bounds of the three
functions `G^{ω²}_{ω^k}(τ)`, with any constants `𝔠_k` and coefficients `b_{k,j}`), Lemma P261 (a)
writes `𝒪(ω·e^{−τ}) = Σ_k a_k·G^{ω²}_{ω^k}(τ)`, so
`𝒪(ω·e^{−τ}) = e^{π²/(180τ)}(Σ_{j<J} d_jτ^j + ε)` for `|σ| ≤ 1`, `d_j = Σ_k a_k𝔠_k b_{k,j}`,
and `|𝒪(ω·e^{−τ})| ≤ C·t^{−C}·e^{0.0537/t}` for `1 ≤ |σ| ≤ λ`; (c) is Lemma P261 (d).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189 MockTheta.V215 MockTheta.V216 MockTheta.V210

/-- A combination of expansions with a common exponential. -/
lemma n44_lin_exp {n J : ℕ} (a cc : Fin n → ℂ) (b : Fin n → ℕ → ℂ) {G εk : Fin n → ℂ} {e τ : ℂ}
    (hG : ∀ k, G k = e * cc k * (∑ j ∈ range J, b k j * τ ^ j + εk k)) :
    ∑ k, a k * G k = e * (∑ j ∈ range J, (∑ k, a k * cc k * b k j) * τ ^ j +
      ∑ k, a k * cc k * εk k) := by
  simp only [hG, sum_mul, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm]
  congr 1 <;> refine sum_congr rfl fun k _ ↦ ?_
  · exact sum_congr rfl fun j _ ↦ by ring
  · ring

lemma n44_norm_comb {n : ℕ} (a cc εk : Fin n → ℂ) {X C : ℝ} (hX : 0 ≤ X)
    (h : ∀ k, ‖εk k‖ ≤ C * X) :
    ‖∑ k, a k * cc k * εk k‖ ≤ (∑ k, ‖a k‖ * ‖cc k‖) * |C| * X := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [norm_mul, norm_mul, mul_assoc (‖a k‖ * ‖cc k‖)]
  exact mul_le_mul_of_nonneg_left ((h k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hX))
    (by positivity)

lemma n44_norm_comb2 {n : ℕ} (a G : Fin n → ℂ) {B : ℝ} (h : ∀ k, ‖G k‖ ≤ B) :
    ‖∑ k, a k * G k‖ ≤ (∑ k, ‖a k‖) * B := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun k _ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

/-- **Lemma P264** of v216 for `ξ = ω²`, `c = ω^k`, as a hypothesis (the constants `t₀`, `C`
uniform in the three `c`), with constants `𝔠_k` and coefficients `b_{k,j}`. -/
def n44_Hyp264 (cc : Fin 3 → ℂ) (b : Fin 3 → ℕ → ℂ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    (|σ| ≤ 1 → ∃ ε : ℂ, Gx (om ^ 2) (om ^ (k : ℕ)) (n44_tau t σ) =
      cexp (π ^ 2 / (180 * n44_tau t σ)) * cc k * (∑ j ∈ range J, b k j * n44_tau t σ ^ j + ε) ∧
      ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
    (1 ≤ |σ| → |σ| ≤ √15 →
      ‖Gx (om ^ 2) (om ^ (k : ℕ)) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.0537 / t))

/-- `d_j = Σ_k a_k·𝔠_k·b_{k,j}`. -/
def n44_d3 (cc : Fin 3 → ℂ) (b : Fin 3 → ℕ → ℂ) (j : ℕ) : ℂ := ∑ k, a3 k * cc k * b k j

/-- **Theorem 228** of v216, given Lemma P264: for every `J ≥ 1` there are `t₀`, `C` such that
for `0 < t ≤ t₀`: (a) for `|σ| ≤ 1`: `𝒪(ω·e^{−τ}) = e^{π²/(180τ)}(Σ_{j<J} d_jτ^j + ε)`,
`|ε| ≤ C|τ|^J`; (b) for `1 ≤ |σ| ≤ λ`: `|𝒪(ω·e^{−τ})| ≤ C·t^{−C}·e^{0.0537/t}`;
(c) `𝒪(ω²·e^{−τ}) = conj 𝒪(ω·e^{−τ̄})`.

[formalises: v216 Theorem 228 (given Lemma P264)]

Scope: Lemma P264 for `ξ = ω²` is the hypothesis `n44_Hyp264`, with any constants `𝔠_k` and
coefficients `b_{k,j}` (the recipe `(R₃)` is not formalised) and with `t₀`, `C` uniform in the
three `c = ω^k`; `d_j = Σ_k a_k𝔠_k b_{k,j}` (`n44_d3`); Lemma P261 (a), (d) are
`V216.lemmaP261_a`, `V216.lemmaP261_d`; `λ = √15`; (c) for every complex `τ`. -/
theorem n44_T228 {cc : Fin 3 → ℂ} {b : Fin 3 → ℕ → ℂ} (H : n44_Hyp264 cc b) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (|σ| ≤ 1 → ∃ ε : ℂ, oeF (om * cexp (-n44_tau t σ)) =
        cexp (π ^ 2 / (180 * n44_tau t σ)) * (∑ j ∈ range J, n44_d3 cc b j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
      (1 ≤ |σ| → |σ| ≤ √15 →
        ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.0537 / t))) ∧
    ∀ τ : ℂ, oeF (om ^ 2 * cexp (-τ)) = starRingEnd ℂ (oeF (om * cexp (-starRingEnd ℂ τ))) := by
  refine ⟨fun J hJ ↦ ?_, fun τ ↦ ?_⟩
  · obtain ⟨t₀, C, ht₀, h⟩ := H J hJ
    set A1 := (∑ k, ‖a3 k‖ * ‖cc k‖) * |C|
    set A2 := (∑ k, ‖a3 k‖) * |C|
    set D := max (max A1 A2) |C|
    refine ⟨min t₀ 1, D, lt_min ht₀ one_pos, fun t σ ht htt ↦ ?_⟩
    have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
    have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
    have hsplit := lemmaP261_a.2 (n44_tau t σ) (by rw [n44_tau_re]; exact ht)
    constructor
    · intro hσ
      choose εk hεk using fun k ↦ (h k t σ ht ht0).1 hσ
      refine ⟨∑ k, a3 k * cc k * εk k, ?_, ?_⟩
      · rw [hsplit, n44_lin_exp a3 cc b (fun k ↦ (hεk k).1)]; rfl
      · refine (n44_norm_comb a3 cc εk (by positivity) fun k ↦ (hεk k).2).trans ?_
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
          (by positivity)
    · intro h1 h2
      rw [hsplit]
      refine (n44_norm_comb2 a3 _ fun k ↦ (h k t σ ht ht0).2 h1 h2).trans ?_
      have he := Real.exp_pos (0.0537 / t)
      have hr := n44_rpow_abs (C := C) ht ht1
      have hp : 0 < t ^ (-|C|) := Real.rpow_pos_of_pos ht _
      have hs : 0 ≤ ∑ k, ‖a3 k‖ := by positivity
      have h3 : A2 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
      have h4 : t ^ (-|C|) ≤ t ^ (-D) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [le_max_right (max A1 A2) |C|])
      calc (∑ k, ‖a3 k‖) * (C * t ^ (-C) * Real.exp (0.0537 / t)) ≤
            (∑ k, ‖a3 k‖) * (|C| * t ^ (-|C|) * Real.exp (0.0537 / t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr he.le) hs
        _ = A2 * t ^ (-|C|) * Real.exp (0.0537 / t) := by ring
        _ ≤ D * t ^ (-D) * Real.exp (0.0537 / t) := by
            refine mul_le_mul_of_nonneg_right ?_ he.le
            exact mul_le_mul h3 h4 hp.le ((by positivity : (0 : ℝ) ≤ A2).trans h3)
  · rw [← n44_conj_om, (lemmaP261_d 1 1 τ om).2]

end MockTheta.N44
