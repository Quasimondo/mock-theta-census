module

public import MockTheta.N75JT189d
import Mathlib.Tactic

/-!
# v181 Theorem 189: two factors `(−q)` without signs at the roots of unity of odd order

`f = Σ_{m,n≥0} q^{E(m,n)}(−q)_m(−q)_n` at `q = ζe^{−t}`, `ζ` a primitive root of unity of odd
order `N`, `E_τ = Σ_{k,l} τ_{Nk,Nl}`. `H_odd` has one maximiser `(U*, V*)` on the closed quadrant,
interior for `b ≤ 0` (`N75JT189a`); if it is interior, then `c₁e^{μ/(N²t)} ≤ |E_τ|`,
`Σ|τ_{m,n}| ≤ (C/t)e^{μ/(N²t)}`, `f/E_τ → Ξ⁺(ζ)` and, where `Ξ⁺(ζ) ≠ 0`, `N²t·log|f| → μ`
(`n75_j_thm189`).
-/

@[expose] public section

open Finset Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N60 MockTheta.N74 MockTheta.K159

/-- The limit `f/E_τ → Ξ⁺(ζ)` with the lower bound of `|E_τ|`. -/
lemma n75_j_lim {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e))
    (hU : 0 < (n75_j_pstar a b c).1) (hV : 0 < (n75_j_pstar a b c).2) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₀ * Real.exp (n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 /
        ((N : ℝ) ^ 2 * t)) ≤ ‖n75_j_Et N ζ t a b c d e‖) ∧
    Tendsto (fun t ↦ n75_j_f ζ t a b c d e / n75_j_Et N ζ t a b c d e) (𝓝[>] 0)
      (𝓝 (n75_j_Xi N ζ a b c d e)) := by
  obtain ⟨t₀, c₀, ht₀, hc₀, hw⟩ := n75_j_window hN hζ ha hc hb had hce hU hV one_pos le_rfl
  refine ⟨⟨c₀, hc₀, Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀) fun t ht ↦
    (hw t ht.1 ht.2).2⟩, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₁, c₁, ht₁, hc₁, hw₁⟩ := n75_j_window hN hζ ha hc hb had hce hU hV
    (η := min (ε / 2) 1) (lt_min (by positivity) one_pos) (min_le_right _ _)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₁) fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := hw₁ t ht.1 ht.2
  have hE : 0 < ‖n75_j_Et N ζ t a b c d e‖ := lt_of_lt_of_le (by positivity) h2
  have hE0 : n75_j_Et N ζ t a b c d e ≠ 0 := norm_pos_iff.1 hE
  rw [dist_eq_norm]
  have e : n75_j_f ζ t a b c d e / n75_j_Et N ζ t a b c d e - n75_j_Xi N ζ a b c d e =
      (n75_j_f ζ t a b c d e - n75_j_Xi N ζ a b c d e * n75_j_Et N ζ t a b c d e) /
        n75_j_Et N ζ t a b c d e := by
    field_simp
  rw [e, norm_div]
  have h3 := h1.trans (mul_le_mul_of_nonneg_right (min_le_left (ε / 2) 1) hE.le)
  rw [div_lt_iff₀ hE]; nlinarith

/-- **v181 Theorem 189.** Two factors `(−q)` without signs, `ζ` a primitive root of unity of odd
order `N`, `q = ζe^{−t}`, `τ_{m,n} = q^{E(m,n)}(−q)_m(−q)_n`, `f = Σ τ_{m,n}`,
`E_τ = Σ_{k,l} τ_{Nk,Nl}`. `H_odd` is strictly concave with one maximiser `(U*, V*)` on the closed
quadrant (`H_odd(U, V) ≤ μ − Q(U − U*, V − V*)`, `μ = max H_odd`); for `b ≤ 0` it is interior.
If it is interior: `x₁^{aN}x₂^{bN}(1 + x₁^N) = 1`, `x₁^{bN}x₂^{cN}(1 + x₂^N) = 1`;
`c₁e^{μ/(N²t)} ≤ |E_τ|` for small `t`; `Σ|τ_{m,n}| ≤ (C/t)e^{μ/(N²t)}` (so `|E_τ|` and `|f|`
are at most this); `f/E_τ → Ξ⁺(ζ)`; and where `Ξ⁺(ζ) ≠ 0`, `N²t·log|f| → μ`. For `(2, −1, 2)`:
`U* = V* = log φ`, `μ = π²/30`, `x₁ = x₂ = φ^{−1/N}`, `μ/(4π²) = 1/120`. For `N = 1`: `E_τ = f`
and `Ξ⁺ = 1`.

Scope: integers `a, c > 0`, `b, d, e` with `b² < ac`, `a + d`, `c + e` even; `f` is `n75_j_f`
(`N74.n74_b_f` with `s₁ = s₂ = 1`, `ε₁ = ε₂ = −1`), `E_τ` is `n75_j_Et`, `Ξ⁺` is `n75_j_Xi`,
`(U*, V*)` is `n75_j_pstar`, `H_odd` is `n75_j_H`, `x_i` are `n75_j_x1`, `n75_j_x2`; the upper
bound is for `0 < t ≤ 1`; `κ(ζ) = μ/(4π²)` is stated as `N²t·log|f| → μ`. Not formalised: the
remark on `q = 1` (Theorem 168 of v173).
[formalises: v181 Theorem 189] -/
theorem n75_j_thm189 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c) (had : Even (a + d)) (hce : Even (c + e)) :
    (0 ≤ (n75_j_pstar a b c).1 ∧ 0 ≤ (n75_j_pstar a b c).2 ∧
      (∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
        n75_j_H a b c U V ≤ n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 -
          n74_b_Q a b c (U - (n75_j_pstar a b c).1) (V - (n75_j_pstar a b c).2)) ∧
      (∀ U V : ℝ, 0 ≤ U → 0 ≤ V →
        n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 ≤ n75_j_H a b c U V →
        (U, V) = n75_j_pstar a b c) ∧
      n74_b_Hmax N a b c (-1) (-1) =
        n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2) ∧
    (b ≤ 0 → 0 < (n75_j_pstar a b c).1 ∧ 0 < (n75_j_pstar a b c).2) ∧
    (0 < (n75_j_pstar a b c).1 → 0 < (n75_j_pstar a b c).2 →
      (n75_j_x1 N a b c ^ (a * N) * n75_j_x2 N a b c ^ (b * N) * (1 + n75_j_x1 N a b c ^ N) = 1 ∧
        n75_j_x1 N a b c ^ (b * N) * n75_j_x2 N a b c ^ (c * N) *
          (1 + n75_j_x2 N a b c ^ N) = 1) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c₁ * Real.exp (n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 /
          ((N : ℝ) ^ 2 * t)) ≤ ‖n75_j_Et N ζ t a b c d e‖) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        Summable (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) ∧
        ∑' p, ‖n75_j_term ζ t a b c d e p‖ ≤
          C / t * Real.exp (n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 /
            ((N : ℝ) ^ 2 * t)) ∧
        ‖n75_j_Et N ζ t a b c d e‖ ≤ ∑' p, ‖n75_j_term ζ t a b c d e p‖ ∧
        ‖n75_j_f ζ t a b c d e‖ ≤ ∑' p, ‖n75_j_term ζ t a b c d e p‖) ∧
      Tendsto (fun t ↦ n75_j_f ζ t a b c d e / n75_j_Et N ζ t a b c d e) (𝓝[>] 0)
        (𝓝 (n75_j_Xi N ζ a b c d e)) ∧
      (n75_j_Xi N ζ a b c d e ≠ 0 →
        Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_j_f ζ t a b c d e‖) (𝓝[>] 0)
          (𝓝 (n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2)))) ∧
    ((a, b, c) = (2, -1, 2) →
      n75_j_pstar a b c = (Real.log Real.goldenRatio, Real.log Real.goldenRatio) ∧
      n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 = π ^ 2 / 30 ∧
      n75_j_x1 N a b c = Real.goldenRatio ^ (-(1 / (N : ℝ))) ∧
      n75_j_x2 N a b c = Real.goldenRatio ^ (-(1 / (N : ℝ))) ∧
      n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 / (4 * π ^ 2) = 1 / 120) ∧
    (N = 1 → (∀ t : ℝ, n75_j_Et N ζ t a b c d e = n75_j_f ζ t a b c d e) ∧
      n75_j_Xi N ζ a b c d e = 1) := by
  obtain ⟨h1, h2, h3⟩ := n75_j_pstar_spec ha hc hb
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  refine ⟨⟨h1, h2, h3, fun U V hU hV hm ↦ n75_j_pstar_unique ha hc hb hU hV hm,
    n75_j_Hmax_eq hN ha hc hb⟩, n75_j_pstar_pos ha hc hb, fun hU hV ↦ ?_, ?_, ?_⟩
  · set μ := n75_j_H a b c (n75_j_pstar a b c).1 (n75_j_pstar a b c).2 with hμ
    obtain ⟨⟨c₀, hc₀, hlow⟩, hlim⟩ := n75_j_lim hN hζ ha hc hb had hce hU hV
    obtain ⟨Cg, hCg, hg⟩ := n75_j_term_gauss hN hζ ha hc hb had hce
    have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (N * p.1, N * p.2)) := by
      intro p q hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hN.pos hpq.1)
        (Nat.eq_of_mul_eq_mul_left hN.pos hpq.2)
    have hup : ∀ t : ℝ, 0 < t → t ≤ 1 →
        Summable (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) ∧
        ∑' p, ‖n75_j_term ζ t a b c d e p‖ ≤ Cg / t * Real.exp (μ / ((N : ℝ) ^ 2 * t)) ∧
        ‖n75_j_Et N ζ t a b c d e‖ ≤ ∑' p, ‖n75_j_term ζ t a b c d e p‖ ∧
        ‖n75_j_f ζ t a b c d e‖ ≤ ∑' p, ‖n75_j_term ζ t a b c d e p‖ := by
      intro t ht ht1
      obtain ⟨hs, hle⟩ := hg t ht ht1 univ 0 (fun U V _ _ _ ↦ by positivity)
      have hind : ∀ p : ℕ × ℕ, {p : ℕ × ℕ | ((N : ℝ) * (p.1 * t), (N : ℝ) * (p.2 * t)) ∈
          (univ : Set (ℝ × ℝ))}.indicator (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) p =
          ‖n75_j_term ζ t a b c d e p‖ := fun p ↦ Set.indicator_of_mem (by simp) _
      have hsn : Summable (fun p ↦ ‖n75_j_term ζ t a b c d e p‖) := hs.congr hind
      refine ⟨hsn, ?_, ?_, ?_⟩
      · rw [tsum_congr hind] at hle
        simpa using hle
      · refine (norm_tsum_le_tsum_norm (hsn.comp_injective hinj)).trans ?_
        exact (hsn.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ norm_nonneg _)
          (fun _ ↦ le_rfl) hsn
      · exact norm_tsum_le_tsum_norm hsn
    refine ⟨n75_j_x_eqs hN.pos ha hc hb hU hV, ⟨c₀, hc₀, hlow⟩, ⟨Cg, hCg, hup⟩, hlim, ?_⟩
    intro hΞ
    have hLp : 0 < ‖n75_j_Xi N ζ a b c d e‖ := norm_pos_iff.2 hΞ
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖n75_j_Xi N ζ a b c d e‖ / 2 <
        ‖n75_j_f ζ t a b c d e / n75_j_Et N ζ t a b c d e‖ :=
      (tendsto_order.1 hlim.norm).1 _ (by linarith)
    have htl := n74_b_tlog (F := fun t ↦ n75_j_f ζ t a b c d e)
      (c₁ := ‖n75_j_Xi N ζ a b c d e‖ / 2 * c₀) (C₂ := Cg) (μ := μ) (K := (N : ℝ) ^ 2)
      (by positivity) hCg (by positivity) ?_ ?_
    · have := htl.const_mul ((N : ℝ) ^ 2)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      refine this.congr fun t ↦ ?_
      ring
    · filter_upwards [hev1, hlow, self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t h hl ht ht'
      have ht0 : (0 : ℝ) < t := ht
      have hE : 0 < ‖n75_j_Et N ζ t a b c d e‖ := lt_of_lt_of_le (by positivity) hl
      rw [norm_div, lt_div_iff₀ hE] at h
      have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht'.2.le
      have hX := Real.exp_pos (μ / ((N : ℝ) ^ 2 * t))
      have : ‖n75_j_Xi N ζ a b c d e‖ / 2 * (c₀ * Real.exp (μ / ((N : ℝ) ^ 2 * t))) ≤
          ‖n75_j_Xi N ζ a b c d e‖ / 2 * ‖n75_j_Et N ζ t a b c d e‖ :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      have h4 : ‖n75_j_Xi N ζ a b c d e‖ / 2 * c₀ * t ^ 2 * Real.exp (μ / ((N : ℝ) ^ 2 * t)) ≤
          ‖n75_j_Xi N ζ a b c d e‖ / 2 * c₀ * Real.exp (μ / ((N : ℝ) ^ 2 * t)) := by
        have : 0 ≤ ‖n75_j_Xi N ζ a b c d e‖ / 2 * c₀ * Real.exp (μ / ((N : ℝ) ^ 2 * t)) := by
          positivity
        nlinarith
      nlinarith
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with t ht ht'
      have ht0 : (0 : ℝ) < t := ht
      obtain ⟨-, hle, -, hf⟩ := hup t ht0 ht'.2.le
      refine hf.trans (hle.trans ?_)
      have h4 : Cg / t ≤ Cg / t ^ 4 := by
        refine div_le_div_of_nonneg_left hCg.le (by positivity) ?_
        calc t ^ 4 = t * t ^ 3 := by ring
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht'.2.le) ht0.le
          _ = t := mul_one t
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  · intro habc
    simp only [Prod.mk.injEq] at habc
    obtain ⟨rfl, rfl, rfl⟩ := habc
    obtain ⟨hp, hv⟩ := n75_j_gold
    have hx : Real.exp (-(Real.log Real.goldenRatio / N)) =
        Real.goldenRatio ^ (-(1 / (N : ℝ))) := by
      rw [Real.rpow_def_of_pos Real.goldenRatio_pos]; congr 1; ring
    refine ⟨hp, by rw [hp]; exact hv, ?_, ?_, ?_⟩
    · rw [n75_j_x1, hp]; exact hx
    · rw [n75_j_x2, hp]; exact hx
    · rw [hp, hv]; field_simp; ring
  · intro hN1
    subst hN1
    refine ⟨fun t ↦ ?_, ?_⟩
    · simp [n75_j_Et, n75_j_f_eq]
    · simp [n75_j_Xi, kf_E]

end MockTheta.N75
