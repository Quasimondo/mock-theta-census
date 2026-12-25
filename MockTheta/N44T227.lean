module

public import MockTheta.N44C77
import Mathlib.Tactic

/-!
# v215 Theorem 227: the odd-even partitions at `q = i`

Given Lemma P259 of v215 (the hypotheses `n44_Hyp259a`, `n44_Hyp259b`), with Lemma P256 (b), (d):
`𝒪(i·e^{−τ}) = (z/2)(G_z(τ) − G_{−z}(τ)) + ½·conj(G_{−z}(τ̄) + G_z(τ̄))`. For `σ ≥ 0` the first
bracket has the expansion of Lemma P259 (a) and the second is bounded by Lemma P259 (b) at
`τ̄`; for `σ ≤ 0` the other way round.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189 MockTheta.V215 MockTheta.V210

/-- **Lemma P259 (b)** of v215 for `c = ±z`, as a hypothesis:
`|G_c(τ)| ≤ C·t^{−C}·e^{V/(32t)}` for `−λ ≤ σ ≤ 0`. -/
def n44_Hyp259b : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
    ‖Gx (-1) zq (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t)) ∧
    ‖Gx (-1) (-zq) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t))

/-- `𝒪(i·e^{−τ}) = (z·G_z(τ) + conj G_{−z}(τ̄) − z·G_{−z}(τ) + conj G_z(τ̄))/2`. -/
lemma n44_oe_split {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    oeF (I * cexp (-n44_tau t σ)) = (zq * Gx (-1) zq (n44_tau t σ) +
      starRingEnd ℂ (Gx (-1) (-zq) (n44_tau t (-σ))) - zq * Gx (-1) (-zq) (n44_tau t σ) +
      starRingEnd ℂ (Gx (-1) zq (n44_tau t (-σ)))) / 2 := by
  have hd := lemmaP256_d zq (n44_tau t σ)
  rw [n44_conj_tau] at hd
  rw [lemmaP256_b (by rw [n44_tau_re]; exact ht), hd.2.2.2.1, hd.2.2.2.2.1]

lemma n44_conj_exp_tau (t σ : ℝ) :
    starRingEnd ℂ (cexp (I * Vcl / (8 * n44_tau t (-σ)))) =
      cexp (-(I * Vcl) / (8 * n44_tau t σ)) := by
  rw [← Complex.exp_conj]; congr 1
  rw [← n44_conj_tau]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
    Complex.conj_conj]
  ring

lemma n44_sum_dp (bp bm : ℕ → ℂ) (J : ℕ) (τ : ℂ) :
    ∑ j ∈ range J, n44_dp bp bm j * τ ^ j = zq / 2 * (n44_cc n44_w6 *
      ∑ j ∈ range J, bp j * τ ^ j - n44_cc (-n44_w6) * ∑ j ∈ range J, bm j * τ ^ j) := by
  simp only [n44_dp, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

lemma n44_sum_dm (bp bm : ℕ → ℂ) (J : ℕ) (t σ : ℝ) :
    ∑ j ∈ range J, n44_dm bp bm j * n44_tau t σ ^ j = starRingEnd ℂ (n44_cc n44_w6 *
      ∑ j ∈ range J, bp j * n44_tau t (-σ) ^ j +
        n44_cc (-n44_w6) * ∑ j ∈ range J, bm j * n44_tau t (-σ) ^ j) / 2 := by
  simp only [mul_sum, ← sum_add_distrib, map_sum, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [n44_dm, map_add, map_mul, map_pow, ← n44_conj_tau, Complex.conj_conj]
  ring

/-- `C·t^{−C}` with the largest constant, for `0 < t ≤ 1`. -/
lemma n44_rpow_mono {t C D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hCD : |C| ≤ D) :
    C * t ^ (-C) ≤ D * t ^ (-D) := by
  refine (n44_rpow_abs ht ht1).trans ?_
  have h1 : t ^ (-|C|) ≤ t ^ (-D) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  exact mul_le_mul hCD h1 (Real.rpow_pos_of_pos ht _).le ((abs_nonneg C).trans hCD)

/-- **Theorem 227** of v215, given Lemma P259: for every `J ≥ 1` there are `t₀`, `C` such that
for `τ = t(1 + iσ)`, `0 < t ≤ t₀`: (a) for `0 ≤ σ ≤ λ`:
`𝒪(i·e^{−τ}) = e^{iV/(8τ)}(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈`, `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{V/(32t)}`; (b) for `−λ ≤ σ ≤ 0` the same with `e^{−iV/(8τ)}` and `d⁻_j`;
(c) `𝒪(−i·e^{−τ}) = conj 𝒪(i·e^{−τ̄})`.

[formalises: v215 Theorem 227 (given Lemma P259)]

Scope: Lemma P259 for `c = ±z` is the pair of hypotheses `n44_Hyp259a` (a) and `n44_Hyp259b`
(b), with `𝔠_± = (2/√3)^{1/2}e^{−iπ/8}(1 ∓ e^{iπ/6})^{−1/2}` (`n44_cc`) and any coefficients
`b^±_j`; `d^±_j` are `n44_dp`, `n44_dm`; `λ = √15`, `V = Cl₂(π/3)` (`V210.Vcl`), `𝒪` is
`V215.oeF`; (c) for every complex `τ` (Lemma P256 (d)). -/
theorem n44_T227 {bp bm : ℕ → ℂ} (Ha : n44_Hyp259a bp bm) (Hb : n44_Hyp259b) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n44_dp bp bm j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_dm bp bm j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (32 * t)))) ∧
    ∀ τ : ℂ, oeF (-I * cexp (-τ)) = starRingEnd ℂ (oeF (I * cexp (-starRingEnd ℂ τ))) := by
  refine ⟨fun J hJ ↦ ?_, fun τ ↦ (lemmaP256_d zq τ).2.2.2.2.2⟩
  obtain ⟨t₁, C₁, ht₁, h₁⟩ := Ha J hJ
  obtain ⟨t₂, C₂, ht₂, h₂⟩ := Hb
  set cp := n44_cc n44_w6
  set cm := n44_cc (-n44_w6)
  set A := (‖cp‖ + ‖cm‖) * |C₁|
  set D := max A |C₂|
  refine ⟨min (min t₁ t₂) 1, D, lt_min (lt_min ht₁ ht₂) one_pos, fun t σ ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htt₁ : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₂ : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hAD : A ≤ D := le_max_left _ _
  have hCD : |C₂| ≤ D := le_max_right _ _
  have hA0 : 0 ≤ A := by positivity
  have hE : ∀ x y : ℂ, ‖x‖ ≤ C₂ * t ^ (-C₂) * Real.exp (Vcl / (32 * t)) →
      ‖y‖ ≤ C₂ * t ^ (-C₂) * Real.exp (Vcl / (32 * t)) →
      ‖(x + y) / 2‖ ≤ D * t ^ (-D) * Real.exp (Vcl / (32 * t)) := fun x y hx hy ↦ by
    have hm := mul_le_mul_of_nonneg_right (n44_rpow_mono ht ht1 hCD)
      (Real.exp_pos (Vcl / (32 * t))).le
    rw [norm_div, RCLike.norm_ofNat]
    have := norm_add_le x y
    linarith
  have hε : ∀ εp εm : ℂ, ‖εp‖ ≤ C₁ * ‖n44_tau t σ‖ ^ J → ‖εm‖ ≤ C₁ * ‖n44_tau t σ‖ ^ J →
      ‖cp * εp + cm * εm‖ ≤ D * ‖n44_tau t σ‖ ^ J := fun εp εm hp hm ↦ by
    have h0 : 0 ≤ ‖n44_tau t σ‖ ^ J := by positivity
    have hp' : ‖εp‖ ≤ |C₁| * ‖n44_tau t σ‖ ^ J :=
      hp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    have hm' : ‖εm‖ ≤ |C₁| * ‖n44_tau t σ‖ ^ J :=
      hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    calc ‖cp * εp + cm * εm‖ ≤ ‖cp‖ * ‖εp‖ + ‖cm‖ * ‖εm‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖cp‖ * (|C₁| * ‖n44_tau t σ‖ ^ J) + ‖cm‖ * (|C₁| * ‖n44_tau t σ‖ ^ J) :=
          add_le_add (mul_le_mul_of_nonneg_left hp' (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hm' (norm_nonneg _))
      _ = A * ‖n44_tau t σ‖ ^ J := by ring
      _ ≤ D * ‖n44_tau t σ‖ ^ J := mul_le_mul_of_nonneg_right hAD h0
  have hnt : ‖n44_tau t (-σ)‖ = ‖n44_tau t σ‖ := by rw [← n44_conj_tau, Complex.norm_conj]
  constructor
  · intro h0 hl
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ := h₁ t σ ht htt₁ h0 hl
    obtain ⟨b1, b2⟩ := h₂ t (-σ) ht htt₂ (by linarith) (by linarith)
    refine ⟨zq / 2 * (cp * εp - cm * εm), (starRingEnd ℂ (Gx (-1) (-zq) (n44_tau t (-σ))) +
      starRingEnd ℂ (Gx (-1) zq (n44_tau t (-σ)))) / 2, ?_, ?_, ?_⟩
    · rw [n44_oe_split ht, hp, hm, n44_sum_dp]; ring
    · rw [norm_mul, norm_div, norm_zq, RCLike.norm_ofNat, sub_eq_add_neg, ← neg_mul]
      have := hε εp (-εm) hεp (by rwa [norm_neg])
      rw [show cp * εp + -cm * εm = cp * εp + cm * -εm by ring]
      nlinarith [norm_nonneg (cp * εp + cm * -εm)]
    · exact hE _ _ (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj])
  · intro hl h0
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ := h₁ t (-σ) ht htt₁ (by linarith) (by linarith)
    obtain ⟨b1, b2⟩ := h₂ t σ ht htt₂ hl h0
    rw [hnt] at hεp hεm
    refine ⟨starRingEnd ℂ (cp * εp + cm * εm) / 2,
      zq / 2 * (Gx (-1) zq (n44_tau t σ) - Gx (-1) (-zq) (n44_tau t σ)), ?_, ?_, ?_⟩
    · rw [n44_oe_split ht, hp, hm, n44_sum_dm, ← n44_conj_exp_tau]
      simp only [map_add, map_mul]; ring
    · rw [norm_div, Complex.norm_conj, RCLike.norm_ofNat]
      have := hε εp εm hεp hεm
      nlinarith [norm_nonneg (cp * εp + cm * εm)]
    · rw [show zq / 2 * (Gx (-1) zq (n44_tau t σ) - Gx (-1) (-zq) (n44_tau t σ)) =
        (zq * Gx (-1) zq (n44_tau t σ) + (-zq) * Gx (-1) (-zq) (n44_tau t σ)) / 2 by ring]
      exact hE _ _ (by rw [norm_mul, norm_zq, one_mul]; exact b1)
        (by rw [norm_mul, norm_neg, norm_zq, one_mul]; exact b2)

end MockTheta.N44
