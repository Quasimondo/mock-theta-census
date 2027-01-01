module

public import MockTheta.N44T228
import Mathlib.Tactic

/-!
# v216 Theorem 229: `𝒪` near the roots of unity of the order 6

Given Lemma P263 of v216 (the hypothesis `n44_Hyp263`: expansions for `0 ≤ σ ≤ λ` and bounds for
`−λ ≤ σ ≤ 0` of the six functions `G^ω_{−iω^k}` and `G^{ω²}_{−iω^{−k}}`, with any constants and
coefficients), Lemma P261 (b), (d) give, with `ζ = e^{iπ/3}`,
`𝒪(ζ·e^{−τ}) = ½(1 − i)Σ_k a′_k G^ω_{−iω^k}(τ) + ½(1 + i)Σ_k a′_k·conj G^{ω²}_{−iω^{−k}}(τ̄)`;
for `σ ≥ 0` the first sum is expanded and the second bounded, for `σ ≤ 0` the other way round,
and on the radius both are expanded.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189 MockTheta.V215 MockTheta.V216 MockTheta.V210

/-- **Lemma P263** of v216 as a hypothesis, for `G^ω_{−iω^k}` (constants `𝔠⁺_k`, coefficients
`b⁺_{k,j}`) and `G^{ω²}_{−iω^{−k}}` (`𝔠⁻_k`, `b⁻_{k,j}`), `ω^{−k} = (ω²)^k`; `t₀`, `C` uniform. -/
def n44_Hyp263 (ccp : Fin 3 → ℂ) (bp : Fin 3 → ℕ → ℂ) (ccm : Fin 3 → ℂ) (bm : Fin 3 → ℕ → ℂ) :
    Prop :=
  ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    (0 ≤ σ → σ ≤ √15 →
      (∃ ε : ℂ, Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ) = cexp (I * Vcl / (18 * n44_tau t σ)) *
        ccp k * (∑ j ∈ range J, bp k j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
      (∃ ε : ℂ, Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ) =
        cexp (I * Vcl / (18 * n44_tau t σ)) * ccm k *
          (∑ j ∈ range J, bm k j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J)) ∧
    (-√15 ≤ σ → σ ≤ 0 →
      ‖Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)) ∧
      ‖Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ)‖ ≤
        C * t ^ (-C) * Real.exp (Vcl / (72 * t)))

/-- `d⁺_j = ½(1 − i)Σ_k a′_k𝔠⁺_k b⁺_{k,j}`. -/
def n44_d6p (ccp : Fin 3 → ℂ) (bp : Fin 3 → ℕ → ℂ) (j : ℕ) : ℂ :=
  (1 - I) / 2 * ∑ k, a6 k * ccp k * bp k j

/-- `d⁻_j = ½(1 + i)Σ_k a′_k·conj(𝔠⁻_k b⁻_{k,j})`. -/
def n44_d6m (ccm : Fin 3 → ℂ) (bm : Fin 3 → ℕ → ℂ) (j : ℕ) : ℂ :=
  (1 + I) / 2 * ∑ k, a6 k * starRingEnd ℂ (ccm k * bm k j)

lemma n44_om_cube : om ^ 3 = 1 := by linear_combination (om - 1) * om_sq_add

lemma n44_conj_om2 : starRingEnd ℂ (om ^ 2) = om := by
  rw [map_pow, n44_conj_om, ← pow_mul]; linear_combination om * n44_om_cube

/-- The split of `𝒪(ζ·e^{−τ})`. -/
lemma n44_oe6_split {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    oeF (n44_z6 * cexp (-n44_tau t σ)) =
      (1 - I) / 2 * ∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ) +
      (1 + I) / 2 * ∑ k : Fin 3, a6 k *
        starRingEnd ℂ (Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t (-σ))) := by
  rw [n44_z6, lemmaP261_b.2.2 _ (by rw [n44_tau_re]; exact ht)]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← (lemmaP261_d _ _ _ 1).1, n44_conj_om2, ← n44_conj_tau, Complex.conj_conj, map_mul,
    map_pow, n44_conj_om2, map_neg, Complex.conj_I, neg_neg]

lemma n44_conj_exp18 (t σ : ℝ) :
    starRingEnd ℂ (cexp (I * Vcl / (18 * n44_tau t (-σ)))) =
      cexp (-(I * Vcl) / (18 * n44_tau t σ)) := by
  rw [← Complex.exp_conj]; congr 1
  rw [← n44_conj_tau]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
    Complex.conj_conj]
  ring

lemma n44_norm_half_pm : ‖(1 + I) / 2‖ ≤ 1 ∧ ‖(1 - I) / 2‖ ≤ 1 := by
  have h1 : ‖(1 : ℂ) + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  have h2 : ‖(1 : ℂ) - I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  rw [norm_div, norm_div, RCLike.norm_ofNat]
  constructor <;> linarith

lemma n44_bound_half {s x : ℂ} (hs : ‖s‖ ≤ 1) {B : ℝ} (hx : ‖x‖ ≤ B) : ‖s * x‖ ≤ B := by
  rw [norm_mul]
  calc ‖s‖ * ‖x‖ ≤ 1 * B := mul_le_mul hs hx (norm_nonneg _) zero_le_one
    _ = B := one_mul B

/-- The conjugated expansion of `G^{ω²}_{−iω^{−k}}(τ̄)`. -/
lemma n44_conj_G {J : ℕ} {t σ : ℝ} {G c ε : ℂ} {b : ℕ → ℂ}
    (hG : G = cexp (I * Vcl / (18 * n44_tau t (-σ))) * c *
      (∑ j ∈ range J, b j * n44_tau t (-σ) ^ j + ε)) :
    starRingEnd ℂ G = cexp (-(I * Vcl) / (18 * n44_tau t σ)) * starRingEnd ℂ c *
      (∑ j ∈ range J, starRingEnd ℂ (b j) * n44_tau t σ ^ j + starRingEnd ℂ ε) := by
  rw [hG, ← n44_conj_exp18]
  simp only [map_mul, map_add, map_sum, map_pow, ← n44_conj_tau, Complex.conj_conj]

/-- **Theorem 229** of v216, given Lemma P263: with `ζ = e^{iπ/3}`, for every `J ≥ 1` there are
`t₀`, `C` such that for `0 < t ≤ t₀`: (a) for `0 ≤ σ ≤ λ`:
`𝒪(ζe^{−τ}) = e^{iV/(18τ)}(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈`, `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{V/(72t)}`; (b) for `−λ ≤ σ ≤ 0` the same with `e^{−iV/(18τ)}` and `d⁻_j`;
(c) `𝒪(ζe^{−t}) = e^{iV/(18t)}Σ_{j<J} d⁺_jt^j + e^{−iV/(18t)}Σ_{j<J} d⁻_jt^j + O(t^J)`;
(d) `𝒪(ζ̄e^{−τ}) = conj 𝒪(ζe^{−τ̄})`.

[formalises: v216 Theorem 229 (given Lemma P263)]

Scope: Lemma P263 for the six functions is the hypothesis `n44_Hyp263`, with any constants
`𝔠(ξ, c)` and coefficients `c⁽³⁾_j(ξ, c)` (the recipe `(R₃)` is not formalised) and `t₀`, `C`
uniform in `k`; `d^±_j` are `n44_d6p`, `n44_d6m`; Lemma P261 (b), (d) are `V216.lemmaP261_b`,
`V216.lemmaP261_d`; `λ = √15`, `V = Cl₂(π/3)` (`V210.Vcl`); (d) for every complex `τ`. -/
theorem n44_T229 {ccp ccm : Fin 3 → ℂ} {bp bm : Fin 3 → ℕ → ℂ} (H : n44_Hyp263 ccp bp ccm bm) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6p ccp bp j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6m ccm bm j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖oeF (n44_z6 * cexp (-(t : ℂ))) -
        (cexp (I * Vcl / (18 * (t : ℂ))) * ∑ j ∈ range J, n44_d6p ccp bp j * (t : ℂ) ^ j +
          cexp (-(I * Vcl) / (18 * (t : ℂ))) * ∑ j ∈ range J, n44_d6m ccm bm j * (t : ℂ) ^ j)‖ ≤
        C * t ^ J) ∧
    ∀ τ : ℂ, oeF (starRingEnd ℂ n44_z6 * cexp (-τ)) =
      starRingEnd ℂ (oeF (n44_z6 * cexp (-starRingEnd ℂ τ))) := by
  obtain ⟨hp1, hm1⟩ := n44_norm_half_pm
  have hsum_p : ∀ (J : ℕ) (τ : ℂ), ∑ j ∈ range J, n44_d6p ccp bp j * τ ^ j =
      (1 - I) / 2 * ∑ j ∈ range J, (∑ k, a6 k * ccp k * bp k j) * τ ^ j := fun J τ ↦ by
    rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [n44_d6p]; ring
  have hsum_m : ∀ (J : ℕ) (τ : ℂ), ∑ j ∈ range J, n44_d6m ccm bm j * τ ^ j =
      (1 + I) / 2 * ∑ j ∈ range J,
        (∑ k, a6 k * starRingEnd ℂ (ccm k) * starRingEnd ℂ (bm k j)) * τ ^ j := fun J τ ↦ by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    simp only [n44_d6m, map_mul]; ring_nf
  refine ⟨fun J hJ ↦ ?_, fun J hJ ↦ ?_, fun τ ↦ (lemmaP261_d 1 1 τ n44_z6).2⟩
  · obtain ⟨t₀, C, ht₀, h⟩ := H J hJ
    set A1 := (∑ k, ‖a6 k‖ * ‖ccp k‖ + ∑ k, ‖a6 k‖ * ‖ccm k‖) * |C|
    set A2 := (∑ k, ‖a6 k‖) * |C|
    set D := max (max A1 A2) |C|
    refine ⟨min t₀ 1, D, lt_min ht₀ one_pos, fun t σ ht htt ↦ ?_⟩
    have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
    have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
    have h0 : 0 ≤ ‖n44_tau t σ‖ ^ J := by positivity
    have hnt : ‖n44_tau t (-σ)‖ = ‖n44_tau t σ‖ := by rw [← n44_conj_tau, Complex.norm_conj]
    have hA1 : A1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
    have hs1 : 0 ≤ ∑ k, ‖a6 k‖ * ‖ccp k‖ := by positivity
    have hs2 : 0 ≤ ∑ k, ‖a6 k‖ * ‖ccm k‖ := by positivity
    have hE : ∀ G : Fin 3 → ℂ, (∀ k, ‖G k‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) →
        ∀ s : ℂ, ‖s‖ ≤ 1 → ‖s * ∑ k, a6 k * G k‖ ≤ D * t ^ (-D) * Real.exp (Vcl / (72 * t)) := by
      intro G hG s hs
      refine n44_bound_half hs ((n44_norm_comb2 a6 G hG).trans ?_)
      have he := Real.exp_pos (Vcl / (72 * t))
      have hr := n44_rpow_abs (C := C) ht ht1
      have hp : 0 < t ^ (-|C|) := Real.rpow_pos_of_pos ht _
      have hs0 : 0 ≤ ∑ k, ‖a6 k‖ := by positivity
      have h3 : A2 ≤ D := (le_max_right _ _).trans (le_max_left _ _)
      have h4 : t ^ (-|C|) ≤ t ^ (-D) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [le_max_right (max A1 A2) |C|])
      calc (∑ k, ‖a6 k‖) * (C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ≤
            (∑ k, ‖a6 k‖) * (|C| * t ^ (-|C|) * Real.exp (Vcl / (72 * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr he.le) hs0
        _ = A2 * t ^ (-|C|) * Real.exp (Vcl / (72 * t)) := by ring
        _ ≤ D * t ^ (-D) * Real.exp (Vcl / (72 * t)) := by
            refine mul_le_mul_of_nonneg_right ?_ he.le
            exact mul_le_mul h3 h4 hp.le ((by positivity : (0 : ℝ) ≤ A2).trans h3)
    constructor
    · intro hσ hl
      choose εk hεk using fun k ↦ ((h k t σ ht ht0).1 hσ hl).1
      refine ⟨(1 - I) / 2 * ∑ k, a6 k * ccp k * εk k,
        (1 + I) / 2 * ∑ k : Fin 3, a6 k *
          starRingEnd ℂ (Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t (-σ))), ?_, ?_, ?_⟩
      · rw [n44_oe6_split ht, n44_lin_exp a6 ccp bp (fun k ↦ (hεk k).1), hsum_p]; ring
      · refine n44_bound_half hm1 ((n44_norm_comb a6 ccp εk h0 fun k ↦ (hεk k).2).trans ?_)
        refine mul_le_mul_of_nonneg_right ((le_trans ?_ hA1)) h0
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg C)
      · refine hE _ (fun k ↦ ?_) _ hp1
        rw [Complex.norm_conj]
        exact ((h k t (-σ) ht ht0).2 (by linarith) (by linarith)).2
    · intro hl hσ
      choose εk hεk using fun k ↦ ((h k t (-σ) ht ht0).1 (by linarith) (by linarith)).2
      refine ⟨(1 + I) / 2 * ∑ k, a6 k * starRingEnd ℂ (ccm k) * starRingEnd ℂ (εk k),
        (1 - I) / 2 * ∑ k : Fin 3, a6 k * Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ), ?_, ?_, ?_⟩
      · rw [n44_oe6_split ht, n44_lin_exp a6 (fun k ↦ starRingEnd ℂ (ccm k))
          (fun k j ↦ starRingEnd ℂ (bm k j)) (fun k ↦ n44_conj_G (hεk k).1), hsum_m]; ring
      · refine n44_bound_half hp1 ((n44_norm_comb a6 _ _ h0 (C := C) fun k ↦ ?_).trans ?_)
        · rw [Complex.norm_conj, ← hnt]; exact (hεk k).2
        · simp only [Complex.norm_conj]
          refine mul_le_mul_of_nonneg_right ((le_trans ?_ hA1)) h0
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg C)
      · exact hE _ (fun k ↦ ((h k t σ ht ht0).2 hl hσ).1) _ hm1
  · obtain ⟨t₀, C, ht₀, h⟩ := H J hJ
    set A1 := (∑ k, ‖a6 k‖ * ‖ccp k‖ + ∑ k, ‖a6 k‖ * ‖ccm k‖) * |C|
    refine ⟨t₀, A1, ht₀, fun t ht htt ↦ ?_⟩
    have h0 : (0 : ℝ) ≤ t ^ J := by positivity
    have hτ : ‖(t : ℂ)‖ ^ J = t ^ J := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    choose εp hεp using fun k ↦ ((h k t 0 ht htt).1 le_rfl (by positivity)).1
    choose εm hεm using fun k ↦ ((h k t 0 ht htt).1 le_rfl (by positivity)).2
    have hsplit := n44_oe6_split ht 0
    rw [neg_zero] at hsplit
    have hm : ∀ k : Fin 3, starRingEnd ℂ (Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t 0)) =
        cexp (-(I * Vcl) / (18 * n44_tau t 0)) * starRingEnd ℂ (ccm k) *
          (∑ j ∈ range J, starRingEnd ℂ (bm k j) * n44_tau t 0 ^ j + starRingEnd ℂ (εm k)) :=
      fun k ↦ n44_conj_G (σ := 0) (by rw [neg_zero]; exact (hεm k).1)
    simp only [n44_tau_zero] at hsplit hm hεp hεm
    rw [hsplit, n44_lin_exp a6 ccp bp (fun k ↦ (hεp k).1), n44_lin_exp a6 _ _ hm, hsum_p,
      hsum_m]
    have he1 : ‖cexp (I * Vcl / (18 * (t : ℂ)))‖ = 1 := by
      rw [show I * (Vcl : ℂ) / (18 * (t : ℂ)) = ((Vcl / (18 * t) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖cexp (-(I * Vcl) / (18 * (t : ℂ)))‖ = 1 := by
      rw [show -(I * (Vcl : ℂ)) / (18 * (t : ℂ)) = ((-(Vcl / (18 * t)) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    set Xp := ∑ k, a6 k * ccp k * εp k
    set Xm := ∑ k, a6 k * starRingEnd ℂ (ccm k) * starRingEnd ℂ (εm k)
    have key : cexp (I * Vcl / (18 * (t : ℂ))) *
          ((1 - I) / 2 * ∑ j ∈ range J, (∑ k, a6 k * ccp k * bp k j) * (t : ℂ) ^ j +
            (1 - I) / 2 * Xp) - 0 + 0 + 0 + (cexp (-(I * Vcl) / (18 * (t : ℂ))) *
          ((1 + I) / 2 * ∑ j ∈ range J, (∑ k, a6 k * starRingEnd ℂ (ccm k) *
            starRingEnd ℂ (bm k j)) * (t : ℂ) ^ j + (1 + I) / 2 * Xm)) -
        (cexp (I * Vcl / (18 * (t : ℂ))) * ((1 - I) / 2 * ∑ j ∈ range J,
            (∑ k, a6 k * ccp k * bp k j) * (t : ℂ) ^ j) +
          cexp (-(I * Vcl) / (18 * (t : ℂ))) * ((1 + I) / 2 * ∑ j ∈ range J,
            (∑ k, a6 k * starRingEnd ℂ (ccm k) * starRingEnd ℂ (bm k j)) * (t : ℂ) ^ j)) =
        cexp (I * Vcl / (18 * (t : ℂ))) * ((1 - I) / 2 * Xp) +
          cexp (-(I * Vcl) / (18 * (t : ℂ))) * ((1 + I) / 2 * Xm) := by ring
    have hXp : ‖Xp‖ ≤ (∑ k, ‖a6 k‖ * ‖ccp k‖) * |C| * t ^ J := by
      have := n44_norm_comb a6 ccp εp (pow_nonneg (norm_nonneg (t : ℂ)) J)
        fun k ↦ (hεp k).2
      rwa [hτ] at this
    have hXm : ‖Xm‖ ≤ (∑ k, ‖a6 k‖ * ‖ccm k‖) * |C| * t ^ J := by
      have := n44_norm_comb a6 (fun k ↦ starRingEnd ℂ (ccm k)) (fun k ↦ starRingEnd ℂ (εm k))
        (pow_nonneg (norm_nonneg (t : ℂ)) J) fun k ↦ by
          rw [Complex.norm_conj]; exact (hεm k).2
      simp only [Complex.norm_conj] at this
      rwa [hτ] at this
    have e1 : ‖cexp (I * Vcl / (18 * (t : ℂ))) * ((1 - I) / 2 * Xp)‖ ≤ ‖Xp‖ := by
      rw [norm_mul, he1, one_mul]; exact n44_bound_half hm1 le_rfl
    have e2 : ‖cexp (-(I * Vcl) / (18 * (t : ℂ))) * ((1 + I) / 2 * Xm)‖ ≤ ‖Xm‖ := by
      rw [norm_mul, he2, one_mul]; exact n44_bound_half hp1 le_rfl
    calc _ = ‖cexp (I * Vcl / (18 * (t : ℂ))) * ((1 - I) / 2 * Xp) +
          cexp (-(I * Vcl) / (18 * (t : ℂ))) * ((1 + I) / 2 * Xm)‖ := by
          rw [← key]; congr 1; ring
      _ ≤ ‖Xp‖ + ‖Xm‖ := (norm_add_le _ _).trans (add_le_add e1 e2)
      _ ≤ A1 * t ^ J := by
          have := add_le_add hXp hXm
          linarith [show A1 * t ^ J = (∑ k, ‖a6 k‖ * ‖ccp k‖) * |C| * t ^ J +
            (∑ k, ‖a6 k‖ * ‖ccm k‖) * |C| * t ^ J by ring]

end MockTheta.N44
