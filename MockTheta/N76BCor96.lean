module

public import MockTheta.Z10Thm241c
public import MockTheta.N44P302
import Mathlib.Tactic

/-!
# v231 Corollary 96: the conjecture of 16 Dec, parts 1 and 2

From Theorem 241 of v231 (`theorem241_a`, `theorem241_b_text`), Theorem 242 (`theorem242`) and
Lemma P302 (b) (`n44_Phi`): for odd `m`, `4π²κ₁(m·a) = Φ*(|α|)` (`n44_Phi`); for `κ₁ > 0` and
`A ≠ 0`, `log|F| = Φ*(|α|)/(m²t) + ½·log(1/t) + O(1)`; for `κ₁ < 0`, `F = O(1)`; for even `m`,
`F = O(1)` with the radial limit of Theorem 242; `κ₁ > 0` exactly for `|α| < a₀`.
-/

@[expose] public section

open Complex Finset Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.Z10 MockTheta.N44 MockTheta.Z2

/-- `Φ*(|α|) > 0 ↔ |α| < a₀` and `Φ*(|α|) < 0 ↔ a₀ < |α|` for `|α| ≤ ½`, with `Φ*` of
Lemma P302 (b) on `[0, ½]` (`n44_Phi`). -/
lemma n76_Phi_sign {α : ℝ} (hα : |α| ≤ 1 / 2) :
    (0 < n44_Phi |α| ↔ |α| < z10_a0) ∧ (n44_Phi |α| < 0 ↔ z10_a0 < |α|) := by
  obtain ⟨h0, h1, h2⟩ := z10_a0_spec
  have hz : n44_Phi z10_a0 = 0 := by rw [n44_Phi_of_lt (by linarith), h2]
  have hA : |α| ∈ Icc (0 : ℝ) (1 / 2) := ⟨abs_nonneg α, hα⟩
  have hB : z10_a0 ∈ Icc (0 : ℝ) (1 / 2) := ⟨h0.le, by linarith⟩
  have hanti := n44_Phi_anti
  rw [← hz]
  exact ⟨hanti.lt_iff_gt hB hA, hanti.lt_iff_gt hA hB⟩

/-- **Corollary 96** of v231. Let `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `z = e^{2πia}`,
`α = m·a − N ∈ (−½, ½]`, and `4π²κ₁(m·a) = Φ*(|α|)` (`n44_Phi`).
(a) For odd `m`: if `κ₁(m·a) > 0` and `A(h/m; z) ≠ 0` (for the root `w`, `|w| < 1`), then
`log|F(z; ζe^{−t})| = (4π²/m²)κ₁(m·a)/t + ½·log(1/t) + O(1)`; if `κ₁(m·a) < 0`, `F = O(1)`.
(b) For even `m`: `F = O(1)` for every `z` on the unit circle, and `F` has the radial limit of
Theorem 242 (with error `O(t)`).
(c) For odd `m` and `|α| < ½` the leading term of `F` carries the factor `A(h/m; z)`
(Theorem 241 (a)), and `κ₁(m·a) > 0` exactly for `|α| < a₀`, `a₀` the zero of Lemma P302 (b).

Scope: `F(z; q)` is `Fz z q`, `A(h/m; z)` is `zf_Wc m ζ z y 0` with `y = e^{−X*/m}`,
`X* = −log w`; `κ₁` is written through `Φ*(|α|) = 4π²κ₁(m·a)` (the notation of v231); the
conjecture's own wording (in `docs/open-questions.md`) is not restated, only the three
mathematical statements. Part 3 of the conjecture is not claimed (as in the text).
[formalises: v231 Corollary 96] -/
theorem n76_cor96 :
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → h.Coprime m → ζ = cexp (2 * π * I * (h / m)) →
      ∀ {a : ℝ} {N : ℤ}, -(1 / 2) < m * a - N → m * a - N ≤ 1 / 2 →
      (0 < n44_Phi |m * a - N| → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
        ‖w‖ < 1 → zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0 ≠ 0 →
        ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
          |Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
            (n44_Phi |m * a - N| / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t))| ≤ C) ∧
      (n44_Phi |m * a - N| < 0 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C)) ∧
    (∀ m : ℕ, 0 < m → Even m → ∃ t₀ > 0, ∃ C C₁ : ℝ, ∀ h : ℕ, h.Coprime m → ∀ z : ℂ, ‖z‖ = 1 →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz z (zeta h m * cexp (-t)) -
          ∑ n ∈ range (m / 2), z ^ n * zeta h m ^ (n * (n + 1) / 2) * pochN (zeta h m) n‖ ≤
          C * t ∧ ‖Fz z (zeta h m * cexp (-t))‖ ≤ C₁) ∧
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → h.Coprime m → ζ = cexp (2 * π * I * (h / m)) →
      ∀ {a : ℝ} {N : ℤ}, -(1 / 2) < m * a - N → m * a - N ≤ 1 / 2 →
      (|m * a - N| < 1 / 2 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
        ‖w‖ < 1 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
            cexp (z10_V (m * a - N) (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
            (zf_g m ζ (cexp (-z10_Xs w / m)) *
              zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0)‖ ≤
          C * (√t * Real.exp ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + 1)) ∧
      (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
        (z10_V (m * a - N) (z10_Xs w)).re = n44_Phi |m * a - N|) ∧
      (0 < n44_Phi |m * a - N| ↔ |m * a - N| < z10_a0) ∧
      z10_a0 ∈ Set.Ioo 0 (1 / 2) ∧ n44_Phi z10_a0 = 0) := by
  obtain ⟨ha0, ha1, ha2⟩ := z10_a0_spec
  refine ⟨fun {m h ζ} hodd hcop hζd {a N} hα1 hα2 ↦ ?_, fun m hm0 hm ↦ ?_,
    fun {m h ζ} hodd hcop hζd {a N} hα1 hα2 ↦ ?_⟩
  · have hαh : |(m * a - N : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨hα1.le, hα2⟩
    obtain ⟨hs1, hs2⟩ := n76_Phi_sign hαh
    obtain ⟨-, hb2, hb3, -, hb5⟩ := theorem241_b_text hodd hcop hζd hα1 hα2
    refine ⟨fun hpos w hw hw1 hA ↦ ?_, fun hneg ↦ hb5 (hs2.1 hneg)⟩
    have hlt := hs1.1 hpos
    obtain ⟨C, t₀, ht₀, hC⟩ := hb3 hlt w hw hw1 hA
    have hα : |(m * a - N : ℝ)| < 1 / 2 := by linarith
    have hre : (z10_V (m * a - N) (z10_Xs w)).re = n44_Phi |m * a - N| := by
      rw [hb2 w hw hw1, n44_Phi_of_lt hα]
    refine ⟨|C| * t₀ + |Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w)|, t₀, ht₀,
      fun t ht htt ↦ ?_⟩
    have h1 := (hC t ht htt).2
    rw [hre] at h1
    have h2 : C * t ≤ |C| * t₀ := by
      calc C * t ≤ |C| * t := by gcongr; exact le_abs_self C
        _ ≤ |C| * t₀ := by gcongr
    have h3 := abs_sub_abs_le_abs_sub
      (Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
        (n44_Phi |m * a - N| / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t)))
      (Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w))
    rw [show Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
        (n44_Phi |m * a - N| / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t)) -
        Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w) =
      Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
        (n44_Phi |m * a - N| / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) +
          Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w)) by ring] at h3
    linarith
  · obtain ⟨t₀, ht₀, C, hC⟩ := theorem242 m hm0 hm
    refine ⟨t₀, ht₀, C, |C| * t₀ + ∑ n ∈ range (m / 2), 2 ^ n, fun h hh z hz t ht htt ↦
      ⟨hC h hh z hz t ht htt, ?_⟩⟩
    have hζ := zeta_prim hm0 hh
    have hζ1 : ‖zeta h m‖ = 1 := hζ.norm'_eq_one hm0.ne'
    have hS : ‖∑ n ∈ range (m / 2), z ^ n * zeta h m ^ (n * (n + 1) / 2) *
        pochN (zeta h m) n‖ ≤ ∑ n ∈ range (m / 2), 2 ^ n := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, hζ1, one_pow, one_pow, one_mul, one_mul,
        pochN, norm_prod]
      calc ∏ k ∈ range n, ‖1 + zeta h m ^ (k + 1)‖ ≤ ∏ _k ∈ range n, (2 : ℝ) := by
            gcongr with k hk
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_pow, hζ1, one_pow]; norm_num
        _ = 2 ^ n := by rw [prod_const, card_range]
    have h1 := hC h hh z hz t ht htt
    have h2 : C * t ≤ |C| * t₀ := by
      calc C * t ≤ |C| * t := by gcongr; exact le_abs_self C
        _ ≤ |C| * t₀ := by gcongr
    have h3 := norm_sub_norm_le (Fz z (zeta h m * cexp (-t)))
      (∑ n ∈ range (m / 2), z ^ n * zeta h m ^ (n * (n + 1) / 2) * pochN (zeta h m) n)
    linarith
  · have hαh : |(m * a - N : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨hα1.le, hα2⟩
    obtain ⟨-, hb2, -, -, -⟩ := theorem241_b_text hodd hcop hζd hα1 hα2
    refine ⟨fun hα w hw hw1 ↦ theorem241_a hodd hcop hζd hα hw hw1, fun w hw hw1 ↦ ?_,
      (n76_Phi_sign hαh).1, ⟨ha0, by linarith⟩, by rw [n44_Phi_of_lt (by linarith), ha2]⟩
    have hα : |(m * a - N : ℝ)| < 1 / 2 := by
      rcases lt_or_eq_of_le hα2 with h2 | h2
      · exact abs_lt.2 ⟨hα1, h2⟩
      · exact absurd hw1 (z10_no_root_half (by rw [← h2]; exact hw))
    rw [hb2 w hw hw1, n44_Phi_of_lt hα]

end MockTheta.N76
