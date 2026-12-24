module

public import MockTheta.N48T227
public import MockTheta.N48EP266
import Mathlib.Tactic

/-!
# v217 Theorem 230 (b): `𝒪` near `±i` with the error `e^{0.00875/t}`

Lemma P266 of v217 (`N48.n48_eP266`) at `2u` gives, since `Φ⁽⁴⁾(u) = Φ⁽²⁾_i(u) = ¼Φ_i(2u)`
(`N48.n48_bPhi_I2_real`), `Re Φ⁽²⁾_i − s·Im Φ⁽²⁾_i ≤ 0.00875(1 + s²)` for all `s ≥ 0`
(`n71_d_P258b`), in place of Lemma P258 (b) of v215 (`V/32`, for `s ≤ λ`). The proof of Lemma
P259 (b) (`N48.n48_P259b`, the bound (★₂)) then gives `|G_{±z}(τ)| ≤ C·t^{−C}·e^{0.00875/t}` for
`−λ ≤ σ ≤ 0` (`n71_d_P259b`), and the proof of Theorem 227 (`N44.n44_T227`, here with a general
exponent, `n71_d_T227gen`) gives Theorem 230 (b).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V215 MockTheta.V210 MockTheta.N44 MockTheta.N48

/-- Lemma P258 (b) of v215 with the constant of Lemma P266 of v217: for all real `u` and `s ≥ 0`,
`Re Φ⁽²⁾_i(u) − s·Im Φ⁽²⁾_i(u) ≤ (1 + s²)·0.00875`. -/
lemma n71_d_P258b (u s : ℝ) (hs : 0 ≤ s) :
    (n48_Phi 2 I u).re - s * (n48_Phi 2 I u).im ≤ (1 + s ^ 2) * 0.00875 := by
  have := n48_eP266 (2 * u) s hs
  rw [n48_bPhi_I2_real, Complex.div_ofNat_re, Complex.div_ofNat_im]
  linarith

/-- Lemma P259 (b) of v215 with the error `e^{0.00875/t}` (`0.00875 = 0.035/4`). -/
theorem n71_d_P259b : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
    ‖Gx (-1) zq (N44.n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t) ∧
    ‖Gx (-1) (-zq) (N44.n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t) := by
  obtain ⟨t₀, C, p, ht₀, ht₀2, hC, hS⟩ := n48_bStar (N := 2) two_pos n48_prim_neg_one
    (by norm_num) (κ := 3 / 128) (K := 1 / 8) (by norm_num)
  refine ⟨t₀, max C p, ht₀, fun t σ ht htt h1 h2 ↦ ?_⟩
  have hσ : |σ| ≤ √15 := abs_le.2 ⟨h1, by linarith [Real.sqrt_nonneg 15]⟩
  have hσ2 := n48_bsigma hσ
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hp := Real.pi_lt_d4
  obtain ⟨hre, -, hIm, -⟩ := n48_P258a
  have key : ∀ c : ℂ, c ^ 2 = I → ‖c‖ = 1 → ‖Gx (-1) c (N44.n44_tau t σ)‖ ≤
      max C p * t ^ (-max C p) * Real.exp (0.00875 / t) := fun c hc2 hc ↦ by
    refine (hS c t σ 0.00875 hc ht htt hσ fun x ↦ ?_).trans
      (n48_bConv ht (by linarith) hC (le_max_left _ _) (le_max_right _ _) (by positivity))
    rw [hc2, n48_bre_div _ ht]
    have hb := n71_d_P258b x (-σ) (by linarith)
    rw [neg_sq] at hb
    have hl := (abs_le.1 (hIm x).2).1
    have hr := hre x
    have hX : (n48_Phi 2 I x).re + σ * (n48_Phi 2 I x).im ≤ -(3 / 16) * x ^ 2 + 1 := by
      have e1 : -(3 / 8) * (x + π / 12) ^ 2 ≤ -(3 / 16) * x ^ 2 + (3 / 8) * (π / 12) ^ 2 := by
        nlinarith [sq_nonneg (x + 2 * (π / 12))]
      have e2 : σ * (n48_Phi 2 I x).im ≤ -σ * (V210.Vcl / 8) := by nlinarith
      have e3 : -σ * (V210.Vcl / 8) ≤ 0.5 := by nlinarith
      have e4 : (3 / 8) * (π / 12) ^ 2 ≤ 0.1 := by nlinarith [Real.pi_pos]
      linarith
    have := n48_bExpo (x := x) (E := 0.00875) ht (by linarith) hσ2 (by linarith)
      (by rw [show (n48_Phi 2 I x).re + σ * (n48_Phi 2 I x).im = (n48_Phi 2 I x).re -
        -σ * (n48_Phi 2 I x).im by ring]; exact hb.trans_eq (by ring)) hX
    linarith
  exact ⟨key zq zq_sq norm_zq, key (-zq) (by rw [neg_sq, zq_sq]) (by rw [norm_neg, norm_zq])⟩


/-- Theorem 227 of v215 (`N44.n44_T227`) with any exponent `e` in the error term: from Lemma
P259 (a) and a bound `|G_{±z}(τ)| ≤ C·t^{−C}·e^{e/t}` for `−λ ≤ σ ≤ 0`. -/
theorem n71_d_T227gen {bp bm : ℕ → ℂ} {e : ℝ} (Ha : n44_Hyp259a bp bm)
    (Hb : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → -√15 ≤ σ → σ ≤ 0 →
      ‖Gx (-1) zq (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t) ∧
      ‖Gx (-1) (-zq) (n44_tau t σ)‖ ≤ C * t ^ (-C) * Real.exp (e / t)) :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n44_dp bp bm j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (e / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_dm bp bm j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (e / t))) ∧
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
  have hE : ∀ x y : ℂ, ‖x‖ ≤ C₂ * t ^ (-C₂) * Real.exp (e / t) →
      ‖y‖ ≤ C₂ * t ^ (-C₂) * Real.exp (e / t) →
      ‖(x + y) / 2‖ ≤ D * t ^ (-D) * Real.exp (e / t) := fun x y hx hy ↦ by
    have hm := mul_le_mul_of_nonneg_right (n44_rpow_mono ht ht1 hCD)
      (Real.exp_pos (e / t)).le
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


/-- **Theorem 230 (b)** of v217 (near `±i`): Theorem 227 of v215 with the error term
`O(t^{−C}·e^{0.00875/t})` in place of `O(t^{−C}·e^{V/(32t)})`: for every `J ≥ 1` there are `t₀`,
`C` such that for `τ = t(1 + iσ)`, `0 < t ≤ t₀`: for `0 ≤ σ ≤ λ`,
`𝒪(i·e^{−τ}) = e^{iV/(8τ)}(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈`, `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{0.00875/t}`; for `−λ ≤ σ ≤ 0` the same with `e^{−iV/(8τ)}` and `d⁻_j`;
`𝒪(−i·e^{−τ}) = conj 𝒪(i·e^{−τ̄})`.

Scope: `𝒪` is `V215.oeF`, `λ = √15`, `V = Cl₂(π/3)` (`V210.Vcl`), `d^±_j` the coefficients
`N48.n48_dp227`, `N48.n48_dm227` of the formalised Theorem 227 (`N48.n48_T227`); the text's
`O(t^{−C}e^{0.00875/t})` with the same `C` as the expansion. The remark of the proof about
Lemma P263 (b) and Theorem 229 of v216 (`0.035/(9t)`) is not formalised.
[formalises: v217 Theorem 230 (b)] -/
theorem n71_d_T230b :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * (∑ j ∈ range J, n48_dp227 j * n44_tau t σ ^ j + ε) +
          E ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t)) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (I * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (8 * n44_tau t σ)) *
          (∑ j ∈ range J, n48_dm227 j * n44_tau t σ ^ j + ε) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (0.00875 / t))) ∧
    ∀ τ : ℂ, oeF (-I * cexp (-τ)) = starRingEnd ℂ (oeF (I * cexp (-starRingEnd ℂ τ))) :=
  n71_d_T227gen n48_P259a.1 n71_d_P259b

end MockTheta.N71
