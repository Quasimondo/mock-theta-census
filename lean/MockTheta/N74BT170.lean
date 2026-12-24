module

public import MockTheta.N74BT170g
import Mathlib.Tactic

/-!
# v174 Theorem 170: even order, two factors `1/(−q)`

`f = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+2bmn+cn²+dm+en)/2}/((−q)_m(−q)_n)` at `q = ζe^{−t}`, `ζ` a
primitive root of unity of even order `N = 2M`, `d = 2k`, `e = 2l`, `a`, `c` even. The proof is
the window argument of the text (files `N74BT170a` to `N74BT170g`): the maximiser of `H_even`
(`n74_b_He_max`), the blocks `term(Nb + c) = τ_b·B_c(y_b, t)` (`n74_b_term_block`), the phases of
the `τ_b` in the window (`n74_b_phase2`), the largest block (`n74_b_central`) and the terms
outside (`n74_b_tail`, from Lemma P167).
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.V189 MockTheta.K159

/-- The limit statement: `f/E₂ → L`, with the lower bound of `|E₂|`. -/
lemma n74_b_T170_lim {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s₁ s₂ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hb : b ^ 2 < a * c) (hae : Even a) (hce : Even c) (k l : ℤ) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₀ * t ^ 2 * Real.exp (n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 /
        (((2 * M : ℕ) : ℝ) ^ 2 * t)) ≤ ‖n74_b_E2 M ζ t a b c‖) ∧
    Tendsto (fun t ↦ n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 / n74_b_E2 M ζ t a b c)
      (𝓝[>] 0) (𝓝 (n74_b_L M ζ s₁ s₂ a b c k l)) := by
  obtain ⟨t₀, c₀, ht₀, hc₀, hw⟩ := n74_b_window hζ hM hs₁ hs₂ ha hc hb hae hce k l one_pos le_rfl
  refine ⟨⟨c₀, hc₀, Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀) fun t ht ↦
    (hw t ht.1 ht.2).2⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₁, c₁, ht₁, hc₁, hw₁⟩ := n74_b_window hζ hM hs₁ hs₂ ha hc hb hae hce k l
    (η := min (ε / 2) 1) (lt_min (by positivity) one_pos) (min_le_right _ _)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₁) fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := hw₁ t ht.1 ht.2
  have hE : 0 < ‖n74_b_E2 M ζ t a b c‖ := lt_of_lt_of_le (by have := ht.1; positivity) h2
  have hE0 : n74_b_E2 M ζ t a b c ≠ 0 := norm_pos_iff.1 hE
  rw [dist_eq_norm]
  have e : n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 / n74_b_E2 M ζ t a b c -
      n74_b_L M ζ s₁ s₂ a b c k l = (n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 -
        n74_b_L M ζ s₁ s₂ a b c k l * n74_b_E2 M ζ t a b c) / n74_b_E2 M ζ t a b c := by
    field_simp
  rw [e, norm_div]
  have h3 := h1.trans (mul_le_mul_of_nonneg_right (min_le_left (ε / 2) 1) hE.le)
  rw [div_lt_iff₀ hE]; nlinarith

/-- **v174 Theorem 170.** Let `F₁ = F₂ = 1/(−q)`, `d = 2k`, `e = 2l` even, `N = 2M` even, `ζ` a
primitive root of unity of order `N`, `q = ζe^{−t}`. Then:
`H_even` has a maximiser `(U*, V*)` in the open quadrant with
`H_even(U, V) ≤ H_even(U*, V*) − Q(U − U*, V − V*)` (so it is the only one), and
`μ = H_even(U*, V*) = max H_even = 4π²κ_term`; `c·t²·e^{μ/(N²t)} ≤ |E₂|` for small `t`;
`f/E₂ → x₁^{d/2}x₂^{e/2}·Ξ_f(ζ)` with `x₁ = e^{−U*/N}`, `x₂ = e^{−V*/N}`; where `Ξ_f(ζ) ≠ 0`,
`t·log|f| → μ/N²`; and at `ζ = −1` (`N = 2`):
`Ξ_f(−1) = 1 + σ₁r₁ + σ₂r₂ + (−1)^b σ₁σ₂r₁r₂` with `r_i = ((1 + x_i)/(1 − x_i))^{1/2} > 1`,
`σ₁ = s₁(−1)^{(a+d)/2}`, `σ₂ = s₂(−1)^{(c+e)/2}`, and this is `0` exactly when `b` is odd,
`σ₁ = σ₂ = 1` and `(r₁ − 1)(r₂ − 1) = 2`.

Scope: `f` is `n74_b_f` with `ε₁ = ε₂ = 1`, integers `a, c > 0`, `b² < ac`, `s_i = ±1`; `a`, `c`
are assumed even (the exponent `(am² + dm)/2` is an integer for even `d` only then; the text uses
this implicitly); `E₂` is `n74_b_E2`, `Ξ_f` is `n74_b_Xif`; the maximiser is `n74_b_pstar`;
`κ(ζ) = κ_term` is stated as `t·log|f| → μ/N²`; the remark that this is Theorem 165 for every
such form and the census count (four classes, 30 functions) are not formalised here.
[formalises: v174 Theorem 170] -/
theorem n74_b_theorem170 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {a b c : ℤ} (ha : 0 < a)
    (hc : 0 < c) (hb : b ^ 2 < a * c) (hae : Even a) (hce : Even c) (k l : ℤ) :
    (0 < (n74_b_pstar a b c).1 ∧ 0 < (n74_b_pstar a b c).2 ∧ ∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
      n74_b_H (2 * M) a b c 1 1 U V ≤
        n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 -
          n74_b_Q a b c (U - (n74_b_pstar a b c).1) (V - (n74_b_pstar a b c).2)) ∧
    n74_b_Hmax (2 * M) a b c 1 1 = n74_b_He a b c (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₀ * t ^ 2 * Real.exp (n74_b_Hmax (2 * M) a b c 1 1 / (((2 * M : ℕ) : ℝ) ^ 2 * t)) ≤
        ‖n74_b_E2 M ζ t a b c‖) ∧
    Tendsto (fun t ↦ n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 / n74_b_E2 M ζ t a b c)
      (𝓝[>] 0) (𝓝 ((n74_b_x1 M a b c : ℂ) ^ k * (n74_b_x2 M a b c : ℂ) ^ l *
        n74_b_Xif M ζ s₁ s₂ a b c k l)) ∧
    (n74_b_Xif M ζ s₁ s₂ a b c k l ≠ 0 →
      Tendsto (fun t ↦ t * Real.log ‖n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1‖) (𝓝[>] 0)
        (𝓝 (n74_b_Hmax (2 * M) a b c 1 1 / ((2 * M : ℕ) : ℝ) ^ 2))) ∧
    (M = 1 → ζ = -1 ∧
      n74_b_Xif M ζ s₁ s₂ a b c k l =
        1 + s₁ * (-1) ^ ((a + 2 * k) / 2) * n74_b_r1 a b c +
          s₂ * (-1) ^ ((c + 2 * l) / 2) * n74_b_r2 a b c +
          (-1) ^ b * (s₁ * (-1) ^ ((a + 2 * k) / 2)) * (s₂ * (-1) ^ ((c + 2 * l) / 2)) *
            n74_b_r1 a b c * n74_b_r2 a b c ∧
      1 < n74_b_r1 a b c ∧ 1 < n74_b_r2 a b c ∧
      (n74_b_Xif M ζ s₁ s₂ a b c k l = 0 ↔ Odd b ∧ s₁ * (-1) ^ ((a + 2 * k) / 2) = 1 ∧
        s₂ * (-1) ^ ((c + 2 * l) / 2) = 1 ∧ (n74_b_r1 a b c - 1) * (n74_b_r2 a b c - 1) = 2)) := by
  have hev : Even (2 * M) := even_two_mul M
  obtain ⟨h1, h2, h3⟩ := n74_b_pstar_spec ha hc hb
  have hHm := n74_b_Hmax_eq hev ha hc hb
  obtain ⟨⟨c₀, hc₀, hlow⟩, hlim⟩ := n74_b_T170_lim hζ hM hs₁ hs₂ ha hc hb hae hce k l
  refine ⟨⟨h1, h2, fun U V hU hV ↦ by rw [n74_b_H_even_eq hev]; exact h3 U V hU hV⟩, hHm,
    ⟨c₀, hc₀, by rw [hHm]; exact hlow⟩, hlim, ?_, ?_⟩
  · intro hΞ
    have hL : n74_b_L M ζ s₁ s₂ a b c k l ≠ 0 := by
      unfold n74_b_L
      refine mul_ne_zero (mul_ne_zero ?_ ?_) hΞ <;>
        exact zpow_ne_zero _ (by exact_mod_cast (Real.exp_pos _).ne')
    have hLp : 0 < ‖n74_b_L M ζ s₁ s₂ a b c k l‖ := norm_pos_iff.2 hL
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖n74_b_L M ζ s₁ s₂ a b c k l‖ / 2 <
        ‖n74_b_f ζ t s₁ s₂ a b c (2 * k) (2 * l) 1 1 / n74_b_E2 M ζ t a b c‖ :=
      (tendsto_order.1 hlim.norm).1 _ (by linarith)
    obtain ⟨C, hC, hup⟩ := n74_b_theorem167 (by omega : 0 < 2 * M) hζ hs₁ hs₂ (2 * k) (2 * l)
      ha hc hb (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (Or.inl rfl)
    refine n74_b_tlog (c₁ := ‖n74_b_L M ζ s₁ s₂ a b c k l‖ / 2 * c₀) (C₂ := C)
      (by positivity) hC (by positivity) ?_ ?_
    · filter_upwards [hev1, hlow, self_mem_nhdsWithin] with t h hl ht
      have hE : 0 < ‖n74_b_E2 M ζ t a b c‖ := lt_of_lt_of_le (by
        have : (0 : ℝ) < t := ht; positivity) hl
      rw [norm_div, lt_div_iff₀ hE] at h
      rw [hHm]
      have : ‖n74_b_L M ζ s₁ s₂ a b c k l‖ / 2 * (c₀ * t ^ 2 * Real.exp (n74_b_He a b c
          (n74_b_pstar a b c).1 (n74_b_pstar a b c).2 / (((2 * M : ℕ) : ℝ) ^ 2 * t))) ≤
          ‖n74_b_L M ζ s₁ s₂ a b c k l‖ / 2 * ‖n74_b_E2 M ζ t a b c‖ :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      nlinarith
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
      exact (hup t ht ht'.2.le).2
  · intro hM1
    subst hM1
    have hζ1 : ζ = -1 := hζ.eq_neg_one_of_two_right
    subst hζ1
    have hX := n74_b_Xif_neg_one (s₁ := s₁) (s₂ := s₂) ha hc hb hae hce k l
    have hx1 : 0 < n74_b_x1 1 a b c ∧ n74_b_x1 1 a b c < 1 := ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.2 (by
        have : 0 < (n74_b_pstar a b c).1 / ((2 * 1 : ℕ) : ℝ) := by positivity
        linarith)⟩
    have hx2 : 0 < n74_b_x2 1 a b c ∧ n74_b_x2 1 a b c < 1 := ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.2 (by
        have : 0 < (n74_b_pstar a b c).2 / ((2 * 1 : ℕ) : ℝ) := by positivity
        linarith)⟩
    have hr1 : 1 < n74_b_r1 a b c := n74_b_r_gt_one hx1.1 hx1.2
    have hr2 : 1 < n74_b_r2 a b c := n74_b_r_gt_one hx2.1 hx2.2
    have hσ : ∀ (s : ℂ), (s = 1 ∨ s = -1) → ∀ j : ℤ, s * (-1) ^ j = 1 ∨ s * (-1) ^ j = -1 := by
      intro s hs j
      rcases Int.even_or_odd j with hj | hj
      · rw [hj.neg_one_zpow, mul_one]; exact hs
      · rw [hj.neg_one_zpow]; rcases hs with rfl | rfl
        · right; ring
        · left; ring
    refine ⟨rfl, hX, hr1, hr2, ?_⟩
    rw [hX]
    have := n74_b_zero_iff (hσ s₁ hs₁ ((a + 2 * k) / 2)) (hσ s₂ hs₂ ((c + 2 * l) / 2)) b hr1 hr2
    rw [← this]

end MockTheta.N74
