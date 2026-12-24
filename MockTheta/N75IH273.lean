module

public import MockTheta.N75IGen
public import MockTheta.N75GDefs
public import MockTheta.N48T227
import Mathlib.Tactic

/-!
# v219 Lemma P273 (c) from (a), (b)

`n75_i_H273b`: Lemma P273 (a), (b) of v219 for `c = ±z` as a proposition: functions `𝔟_±`
holomorphic on a disc of radius `> ρ⁽⁴⁾ = 0.096` (`V211.BD` with `ρ = 0.096`, `σ₁ = 0.05`) with
the Laplace form `G_{±z}(τ) = (2πτ)^{−1/2}e^{τ/8}e^{iV/(8τ)}(∫₀^{0.05} e^{−ξ/τ}ξ^{−1/2}𝔟_±(ξ)dξ
+ ε)`, `|ε| ≤ C·t^{−1}e^{−0.0392ϰ}`, for `0 < t ≤ t₀`, `0 ≤ σ ≤ √15`.

`n75_i_H273c`: from it, Lemma P273 (c) (`N75.n75_g_H273c`), by the proof of Lemma P247 of v211
for an abstract function (`N75IGen.lean`): the expansion of Lemma P259 (a) of v215
(`N48.n48_P259a`) on the ray `σ = 0` identifies `𝔠_±b^±_j` with the coefficients of the Laplace
integral, which gives the factorial bounds, and the remainder bound is uniform in `J`.
-/

@[expose] public section

open Complex Real Set Finset

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N44 MockTheta.N71

/-- **Lemma P273 (a), (b)** of v219 for `c = ±z` (with `t^{−1}` for the `t^{−C}` of the text), as
a proposition: `𝔟_± = B_±.b` holomorphic on a disc of radius `ρ′ > ρ⁽⁴⁾ = 0.096`, `σ₁⁽⁴⁾ = 0.05`,
and the Laplace form of `G_{±z}` with the exponent `κ₀⁽⁴⁾ = 0.0392`. -/
def n75_i_H273b : Prop :=
  ∃ Bp Bm : V211.BD, Bp.ρ = 0.096 ∧ Bp.s1 = 0.05 ∧ Bm.ρ = 0.096 ∧ Bm.s1 = 0.05 ∧
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
      n75_i_HForm Bp (Gx (-1) zq) (I * Vcl / 8) t₀ 0.0392 ∧
      n75_i_HForm Bm (Gx (-1) (-zq)) (I * Vcl / 8) t₀ 0.0392

lemma n75_i_cc_ne_p : n44_cc n44_w6 ≠ 0 := by
  rw [n44_ccp]
  obtain ⟨hs, -, -, -, -⟩ := n44_sc
  refine mul_ne_zero (ofReal_ne_zero.2 (div_pos (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_pos.2 (by positivity))).ne') (Complex.exp_ne_zero _)

lemma n75_i_cc_ne_m : n44_cc (-n44_w6) ≠ 0 := by
  rw [n44_ccm]
  obtain ⟨-, hc, -, -, -⟩ := n44_sc
  refine mul_ne_zero (ofReal_ne_zero.2 (div_pos (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_pos.2 (by positivity))).ne') (Complex.exp_ne_zero _)

lemma n75_i_tau0 (t : ℝ) : n44_tau t 0 = t := by simp [n44_tau]

lemma n75_i_exp_eq (τ : ℂ) : cexp (I * Vcl / 8 / τ) = cexp (I * Vcl / (8 * τ)) := by
  congr 1; rw [div_div]

/-- The real expansion of `G_c` from Lemma P259 (a): a generic step. -/
lemma n75_i_realExp_of {g : ℂ → ℂ} {w : ℂ} {b : ℕ → ℂ}
    (h : ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ →
      σ ≤ √15 → ∃ ε : ℂ, g (n44_tau t σ) = cexp (I * Vcl / (8 * n44_tau t σ)) * n44_cc w *
        (∑ j ∈ range J, b j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) :
    n75_i_RealExp g (I * Vcl / 8) (fun k ↦ n44_cc w * b k) := by
  intro J
  obtain ⟨t₁, C, ht₁, hC⟩ := h (J + 1) (by omega)
  refine ⟨min t₁ 1, ‖n44_cc w‖ * (‖b J‖ + |C|), lt_min ht₁ one_pos, fun t ht htt ↦ ?_⟩
  obtain ⟨ε, he, hε⟩ := hC t 0 ht (htt.trans (min_le_left _ _)) le_rfl (Real.sqrt_nonneg _)
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  rw [n75_i_tau0] at he hε
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at hε
  refine ⟨n44_cc w * (b J * (t : ℂ) ^ J + ε), ?_, ?_⟩
  · rw [he, n75_i_exp_eq, Finset.sum_range_succ]
    have hs : ∑ k ∈ range J, (fun k ↦ n44_cc w * b k) k * (t : ℂ) ^ k =
        n44_cc w * ∑ k ∈ range J, b k * (t : ℂ) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs]; ring
  · rw [norm_mul]
    have h1 : ‖b J * (t : ℂ) ^ J + ε‖ ≤ (‖b J‖ + |C|) * t ^ J := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have : C * t ^ (J + 1) ≤ |C| * t ^ J := by
        rw [pow_succ]
        calc C * (t ^ J * t) ≤ |C| * (t ^ J * t) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C| * (t ^ J * 1) := by gcongr
          _ = _ := by ring
      nlinarith
    calc ‖n44_cc w‖ * ‖b J * (t : ℂ) ^ J + ε‖ ≤ ‖n44_cc w‖ * ((‖b J‖ + |C|) * t ^ J) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring

lemma n75_i_realExp_p :
    n75_i_RealExp (Gx (-1) zq) (I * Vcl / 8) (fun k ↦ n44_cc n44_w6 * N48.n48_cb 2 (-1) zq k) :=
  n75_i_realExp_of fun J hJ ↦ by
    obtain ⟨t₀, C, ht₀, h⟩ := N48.n48_P259a.1 J hJ
    exact ⟨t₀, C, ht₀, fun t σ a b c d ↦ (h t σ a b c d).1⟩

lemma n75_i_realExp_m :
    n75_i_RealExp (Gx (-1) (-zq)) (I * Vcl / 8)
      (fun k ↦ n44_cc (-n44_w6) * N48.n48_cb 2 (-1) (-zq) k) :=
  n75_i_realExp_of fun J hJ ↦ by
    obtain ⟨t₀, C, ht₀, h⟩ := N48.n48_P259a.1 J hJ
    exact ⟨t₀, C, ht₀, fun t σ a b c d ↦ (h t σ a b c d).2⟩

lemma n75_i_MJ_eq (B : V211.BD) (hρ : B.ρ = 0.096) (hs : B.s1 = 0.05) (J : ℕ) (κ : ℝ) :
    B.MJ J κ = n75_g_MJ J κ := by
  rw [V211.BD.MJ, hρ, hs, n75_g_MJ]

/-- One sign of Lemma P273 (c) from the Laplace form. -/
lemma n75_i_one {g : ℂ → ℂ} {w : ℂ} {b : ℕ → ℂ} (hw : n44_cc w ≠ 0) (B : V211.BD)
    (hρ : B.ρ = 0.096) (hs : B.s1 = 0.05) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1 / 2)
    (hF : n75_i_HForm B g (I * Vcl / 8) t₀ 0.0392)
    (hE : n75_i_RealExp g (I * Vcl / 8) (fun k ↦ n44_cc w * b k)) :
    (∃ K : ℝ, ∀ j : ℕ, ‖b j‖ ≤ K * j.factorial * (1 / 0.096) ^ j) ∧
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ∃ ε : ℂ, g (n44_tau t σ) = cexp (I * Vcl / (8 * n44_tau t σ)) * n44_cc w *
          (∑ j ∈ range J, b j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C / t ^ 2 * (Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
          J * n75_g_MJ J (1 / (t * (1 + σ ^ 2)))) := by
  have hcn : 0 < ‖n44_cc w‖ := norm_pos_iff.2 hw
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK⟩ := n75_i_a_bound B ht₀ (by norm_num) hF hE
    refine ⟨K / ‖n44_cc w‖, fun j ↦ ?_⟩
    have h := hK j
    rw [norm_mul, hρ, show (0.096 : ℝ)⁻¹ = 1 / 0.096 by norm_num] at h
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcn]
    linarith
  · obtain ⟨C, hC⟩ := n75_i_P247b B ht₀ ht₀1 (by norm_num) hF hE
    refine ⟨C / ‖n44_cc w‖, fun t σ J ht htt h0 h1 hJ ↦ ?_⟩
    have h := hC t σ J ht htt h0 h1 hJ
    rw [hs, show min (0.0392 : ℝ) 0.05 = 0.0392 by norm_num, V210.re_inv_tau ht,
      n75_i_MJ_eq B hρ hs] at h
    set τ := n44_tau t σ with hτ
    have hτ' : (t : ℂ) * (1 + σ * I) = τ := rfl
    rw [hτ', n75_i_exp_eq] at h
    set E := cexp (I * Vcl / (8 * τ))
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    set D := g τ - E * ∑ j ∈ range J, n44_cc w * b j * τ ^ j
    refine ⟨D / (E * n44_cc w), ?_, ?_⟩
    · have : E * n44_cc w * (D / (E * n44_cc w)) = D := by field_simp
      rw [mul_add, this]
      have hs : E * n44_cc w * ∑ j ∈ range J, b j * τ ^ j =
          E * ∑ j ∈ range J, n44_cc w * b j * τ ^ j := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs]; simp only [D]; ring
    · rw [norm_div, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.2 hE0) hcn)]
      calc ‖D‖ ≤ C / t ^ 2 * ‖E‖ * (Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
            J * n75_g_MJ J (1 / (t * (1 + σ ^ 2)))) := h
        _ = _ := by field_simp

/-- **Lemma P273 (c)** of v219 from (a), (b): `n75_i_H273b → n75_g_H273c`.

Scope: (a), (b) are the hypothesis `n75_i_H273b` (Laplace form of `G_{±z}` with `ρ⁽⁴⁾ = 0.096`,
`σ₁⁽⁴⁾ = 0.05`, `κ₀⁽⁴⁾ = 0.0392`, error `C·t^{−1}e^{−κ₀ϰ}` in place of `t^{−C}`); (c) is in the
multiplicative form `n75_g_H273c` (factorial bounds `K·j!·0.096^{−j}` for `b^±_j = N48.n48_cb`,
remainder `C·t^{−2}·(e^{−0.0392ϰ} + J·M_J(ϰ))` uniformly in `J`), as used by `N75.n75_g_T232`.
[formalises: v219 Lemma P273 (c, given a and b)] -/
theorem n75_i_H273c (H : n75_i_H273b) : n75_g_H273c := by
  obtain ⟨Bp, Bm, hρp, hsp, hρm, hsm, t₀, ht₀, ht₀1, hFp, hFm⟩ := H
  obtain ⟨⟨Kp, hKp⟩, Cp, hCp⟩ := n75_i_one n75_i_cc_ne_p Bp hρp hsp ht₀ ht₀1 hFp n75_i_realExp_p
  obtain ⟨⟨Km, hKm⟩, Cm, hCm⟩ := n75_i_one n75_i_cc_ne_m Bm hρm hsm ht₀ ht₀1 hFm n75_i_realExp_m
  refine ⟨⟨max Kp Km, fun j ↦ ⟨(hKp j).trans ?_, (hKm j).trans ?_⟩⟩,
    t₀, ht₀, max Cp Cm, 2, fun t σ J ht htt h0 h1 hJ ↦ ⟨?_, ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
  · obtain ⟨ε, he, hε⟩ := hCp t σ J ht htt h0 h1 hJ
    refine ⟨ε, he, hε.trans ?_⟩
    have : 0 ≤ Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
        J * n75_g_MJ J (1 / (t * (1 + σ ^ 2))) :=
      add_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _)
        (n75_g_MJ_nonneg (by positivity)))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _)
      (by positivity)) this
  · obtain ⟨ε, he, hε⟩ := hCm t σ J ht htt h0 h1 hJ
    refine ⟨ε, he, hε.trans ?_⟩
    have : 0 ≤ Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
        J * n75_g_MJ J (1 / (t * (1 + σ ^ 2))) :=
      add_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _)
        (n75_g_MJ_nonneg (by positivity)))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
      (by positivity)) this

end MockTheta.N75
