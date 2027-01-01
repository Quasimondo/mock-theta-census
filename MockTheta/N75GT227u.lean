module

public import MockTheta.N75GDefs
import Mathlib.Tactic

/-!
# Theorem 227 of v215 uniformly in the cut `J`, given Lemma P273 (c) of v219

The proof of Theorem 227 of v215 (`N44.n44_T227`, from Lemma P256 and Lemma P259) with Lemma
P259 (a) replaced by Lemma P273 (c) (`n75_g_H273c`): for `0 < t ≤ t₀`, every `J ≥ 1` and
`τ = t(1 + iσ)`, `ϰ = 1/(t(1 + σ²))`:

* for `0 ≤ σ ≤ λ`: `𝒪(ie^{−τ}) = e^{iV/(8τ)}(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈`;
* for `−λ ≤ σ ≤ 0`: `𝒪(ie^{−τ}) = e^{−iV/(8τ)}(Σ_{j<J} d⁻_jτ^j + ε) + 𝔈`;

with `|ε| ≤ D·t^{−k}(e^{−0.0392ϰ} + J𝔐⁽⁴⁾_J(ϰ))`, `|𝔈| ≤ D·t^{−D}e^{V/(32t)}` (Lemma P259 (b),
`N48.n48_P259b`), and `|d^±_j| ≤ K·j!·0.096^{−j}` (`n75_g_d_bound`).
-/

@[expose] public section

open Complex Real Set Finset

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N44 MockTheta.N48

/-- The bound of Lemma P273 (c): `e^{−0.0392ϰ} + J𝔐⁽⁴⁾_J(ϰ)`, `ϰ = 1/(t(1 + σ²))`. -/
def n75_g_W (t σ : ℝ) (J : ℕ) : ℝ :=
  Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) + J * n75_g_MJ J (1 / (t * (1 + σ ^ 2)))

lemma n75_g_W_nonneg {t : ℝ} (ht : 0 < t) (σ : ℝ) (J : ℕ) : 0 ≤ n75_g_W t σ J := by
  have := n75_g_MJ_nonneg (J := J) (κ := 1 / (t * (1 + σ ^ 2))) (by positivity)
  unfold n75_g_W; positivity

lemma n75_g_W_neg (t σ : ℝ) (J : ℕ) : n75_g_W t (-σ) J = n75_g_W t σ J := by
  simp only [n75_g_W, neg_sq]

/-- `|d^±_j| ≤ K·j!·0.096^{−j}` from the bound on `b^±_j` in Lemma P273 (c). -/
theorem n75_g_d_bound (H : n75_g_H273c) : ∃ K : ℝ, ∀ j : ℕ,
    ‖n48_dp227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j ∧
      ‖n48_dm227 j‖ ≤ K * j.factorial * (1 / 0.096) ^ j := by
  obtain ⟨⟨K, hK⟩, -⟩ := H
  set cp := n44_cc n44_w6
  set cm := n44_cc (-n44_w6)
  refine ⟨(‖cp‖ + ‖cm‖) / 2 * K, fun j ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hK j
  set X := K * j.factorial * (1 / 0.096 : ℝ) ^ j
  have hX : (‖cp‖ + ‖cm‖) / 2 * K * j.factorial * (1 / 0.096) ^ j = (‖cp‖ + ‖cm‖) / 2 * X := by
    simp only [X]; ring
  rw [hX]
  have hsum : ‖cp * N48.n48_cb 2 (-1) zq j‖ + ‖cm * N48.n48_cb 2 (-1) (-zq) j‖ ≤
      (‖cp‖ + ‖cm‖) * X := by
    rw [norm_mul, norm_mul]
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg cp)
    have := mul_le_mul_of_nonneg_left h2 (norm_nonneg cm)
    linarith
  constructor
  · rw [n48_dp227, n44_dp, norm_mul, norm_div, norm_zq, RCLike.norm_ofNat]
    have := norm_sub_le (cp * N48.n48_cb 2 (-1) zq j) (cm * N48.n48_cb 2 (-1) (-zq) j)
    nlinarith
  · rw [n48_dm227, n44_dm, norm_div, Complex.norm_conj, RCLike.norm_ofNat]
    have := norm_add_le (cp * N48.n48_cb 2 (-1) zq j) (cm * N48.n48_cb 2 (-1) (-zq) j)
    nlinarith

/-- **Theorem 227 of v215 uniformly in `J`**, given Lemma P273 (c) of v219. -/
theorem n75_g_T227u (H : n75_g_H273c) : ∃ t₀ > 0, ∃ D : ℝ, ∃ k : ℕ, 0 ≤ D ∧
    ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 1 ≤ J →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n48_dp227 j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ D / t ^ k * n75_g_W t σ J ∧
          ‖E‖ ≤ D * t ^ (-D) * Real.exp (Vcl / (32 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n48_dm227 j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ D / t ^ k * n75_g_W t σ J ∧
          ‖E‖ ≤ D * t ^ (-D) * Real.exp (Vcl / (32 * t))) := by
  obtain ⟨-, t₁, ht₁, C₁, k, h₁⟩ := H
  obtain ⟨t₂, C₂, ht₂, h₂⟩ := n48_P259b
  set cp := n44_cc n44_w6
  set cm := n44_cc (-n44_w6)
  set A := (‖cp‖ + ‖cm‖) * |C₁|
  set D := max A |C₂|
  refine ⟨min (min t₁ t₂) 1, lt_min (lt_min ht₁ ht₂) one_pos, D, k,
    (abs_nonneg _).trans (le_max_right _ _), fun t σ J ht htt hJ ↦ ?_⟩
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
  set W := n75_g_W t σ J
  have hε : ∀ εp εm : ℂ, ‖εp‖ ≤ C₁ / t ^ k * W → ‖εm‖ ≤ C₁ / t ^ k * W →
      ‖cp * εp + cm * εm‖ ≤ D / t ^ k * W := fun εp εm hp hm ↦ by
    have h0 : 0 ≤ W / t ^ k := div_nonneg (n75_g_W_nonneg ht σ J) (by positivity)
    have e1 : C₁ / t ^ k * W = C₁ * (W / t ^ k) := by ring
    have e2 : D / t ^ k * W = D * (W / t ^ k) := by ring
    rw [e1] at hp hm; rw [e2]
    have hp' : ‖εp‖ ≤ |C₁| * (W / t ^ k) :=
      hp.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    have hm' : ‖εm‖ ≤ |C₁| * (W / t ^ k) :=
      hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
    calc ‖cp * εp + cm * εm‖ ≤ ‖cp‖ * ‖εp‖ + ‖cm‖ * ‖εm‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖cp‖ * (|C₁| * (W / t ^ k)) + ‖cm‖ * (|C₁| * (W / t ^ k)) :=
          add_le_add (mul_le_mul_of_nonneg_left hp' (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hm' (norm_nonneg _))
      _ = A * (W / t ^ k) := by ring
      _ ≤ D * (W / t ^ k) := mul_le_mul_of_nonneg_right hAD h0
  constructor
  · intro h0 hl
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ := h₁ t σ J ht htt₁ h0 hl hJ
    obtain ⟨b1, b2⟩ := h₂ t (-σ) ht htt₂ (by linarith) (by linarith)
    refine ⟨zq / 2 * (cp * εp - cm * εm), (starRingEnd ℂ (Gx (-1) (-zq) (n44_tau t (-σ))) +
      starRingEnd ℂ (Gx (-1) zq (n44_tau t (-σ)))) / 2, ?_, ?_, ?_⟩
    · rw [n44_oe_split ht, hp, hm]; simp only [n48_dp227]; rw [n44_sum_dp]; ring
    · rw [norm_mul, norm_div, norm_zq, RCLike.norm_ofNat, sub_eq_add_neg, ← neg_mul]
      have := hε εp (-εm) hεp (by rwa [norm_neg])
      rw [show cp * εp + -cm * εm = cp * εp + cm * -εm by ring]
      nlinarith [norm_nonneg (cp * εp + cm * -εm)]
    · exact hE _ _ (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj])
  · intro hl h0
    obtain ⟨⟨εp, hp, hεp⟩, ⟨εm, hm, hεm⟩⟩ :=
      h₁ t (-σ) J ht htt₁ (by linarith) (by linarith) hJ
    obtain ⟨b1, b2⟩ := h₂ t σ ht htt₂ hl h0
    have hWn : C₁ / t ^ k * (Real.exp (-(0.0392 * (1 / (t * (1 + (-σ) ^ 2))))) +
        J * n75_g_MJ J (1 / (t * (1 + (-σ) ^ 2)))) = C₁ / t ^ k * W := by
      simp only [W, n75_g_W, neg_sq]
    rw [hWn] at hεp hεm
    refine ⟨starRingEnd ℂ (cp * εp + cm * εm) / 2,
      zq / 2 * (Gx (-1) zq (n44_tau t σ) - Gx (-1) (-zq) (n44_tau t σ)), ?_, ?_, ?_⟩
    · rw [n44_oe_split ht, hp, hm]; simp only [n48_dm227]; rw [n44_sum_dm, ← n44_conj_exp_tau]
      simp only [map_add, map_mul]; ring
    · rw [norm_div, Complex.norm_conj, RCLike.norm_ofNat]
      have := hε εp εm hεp hεm
      nlinarith [norm_nonneg (cp * εp + cm * εm)]
    · rw [show zq / 2 * (Gx (-1) zq (n44_tau t σ) - Gx (-1) (-zq) (n44_tau t σ)) =
        (zq * Gx (-1) zq (n44_tau t σ) + (-zq) * Gx (-1) (-zq) (n44_tau t σ)) / 2 by ring]
      exact hE _ _ (by rw [norm_mul, norm_zq, one_mul]; exact b1)
        (by rw [norm_mul, norm_neg, norm_zq, one_mul]; exact b2)

end MockTheta.N75
