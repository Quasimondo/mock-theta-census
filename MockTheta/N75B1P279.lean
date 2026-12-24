module

public import MockTheta.N75B1P276
public import MockTheta.N75B1P278a
public import MockTheta.N75B1P278bc
public import MockTheta.LemmaP261
import Mathlib.Tactic

/-!
# v221 Lemma P279: `P` and `v₁` on the circle at the level of the sixth roots

(a) `|v₁(ξe^{−τ})| ≤ C·t^{−C}·e^{0.02/(ν²t)}` for `|σ| ≤ 70`, `ξ = 1` (`ν = 1`) or `ξ` a primitive
third root of unity (`ν = 3`): `n75_b1_sharpV` with Lemma P278 (a).

(b) `|P(e^{−t+iθ})| ≤ exp(0.0275/t + C·t^{−1/2}log(1/t))` outside the sector of the width `20t` at
`q = −1` and the sectors of the width `√15·t` at `e^{±iπ/3}`: the frame `n75_b1_circle` with
`K = 9`, `σ_max = 70`, and for `k ≤ 9` the bounds `0.02/k²` (`ε = −1`, Lemma P278 (a)),
`0.0275` (`k = 1`, Lemma P278 (b)), `0.135/9` (`k = 3`, Lemma P278 (c)), `(π²/20)/k²`
(`k = 5, 7, 9`, Lemma P275 (c) of v220).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V189 MockTheta.N52 MockTheta.N69 MockTheta.N48 MockTheta.V216

/-- The side conditions of Lemma P279 (b) at `ζ = e^{iπh/k}`. -/
def n75_b1_good279 (h : ℤ) (k : ℕ) (σ : ℝ) : Prop :=
  (k = 1 → Odd h → 20 ≤ |σ|) ∧ (k = 3 → Odd h → √15 ≤ |σ|)

lemma n75_b1_good279_emod {h : ℤ} {k : ℕ} {σ : ℝ} (hg : n75_b1_good279 h k σ) :
    n75_b1_good279 (h % (2 * k)) k σ :=
  ⟨fun h1 h2 ↦ hg.1 h1 (n75_b1_odd_emod.1 h2), fun h1 h2 ↦ hg.2 h1 (n75_b1_odd_emod.1 h2)⟩

/-- The sharp bound of Lemma P279 (b) at one `ζ = e^{iπh/k}`. -/
lemma n75_b1_hk279 (h : ℤ) (k : ℕ) (hk : 1 ≤ k) (hc : IsCoprime h k) :
    ∃ C, 0 ≤ C ∧ ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 70 → n75_b1_good279 h k σ →
      ‖n75_b1_P (cexp (π * I * h / k) * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.0275 / t) := by
  obtain ⟨hfin, hord, hε⟩ := n48_e_root_hk h k (by omega) hc
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  rcases n75_b1_zpow_cases (h + k) with he | ho
  · have hodd := (n48_e_sign_hk h k hc).1 he
    rw [he] at hε
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 70 0.0275 {σ | |σ| ≤ 70 ∧ 20 ≤ |σ|} (by norm_num)
        (fun σ hσ ↦ hσ.1) (fun Y σ hY hσ ↦ by
          rw [hε, n75_b1_E_one]; exact n75_b1_Em_le_b hY hσ.2)
      refine ⟨|C|, abs_nonneg _, fun t σ ht ht2 hσ hg ↦ ?_⟩
      have := hC t σ ht ht2 ⟨hσ, hg.1 rfl hodd.1⟩
      rw [hord, show (0.0275 : ℝ) / (((1 : ℕ) : ℝ) ^ 2 * t) = 0.0275 / t by simp] at this
      exact n75_b1_fin_mono ht (by linarith) le_rfl this
    by_cases hk3 : k = 3
    · subst hk3
      obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 70 0.135 {σ | |σ| ≤ 70 ∧ √15 ≤ |σ|} (by norm_num)
        (fun σ hσ ↦ hσ.1) (fun Y σ hY hσ ↦ by
          rw [hε, n75_b1_E_one]; exact n75_b1_Em_le_c hY hσ.2)
      refine ⟨|C|, abs_nonneg _, fun t σ ht ht2 hσ hg ↦ ?_⟩
      have := hC t σ ht ht2 ⟨hσ, hg.2 rfl hodd.1⟩
      rw [hord, show (0.135 : ℝ) / (((3 : ℕ) : ℝ) ^ 2 * t) = 0.015 / t by
        rw [div_eq_div_iff (by positivity) ht.ne']; push_cast; ring] at this
      exact n75_b1_fin_mono ht (by linarith) (by norm_num) this
    · have hk5 : (5 : ℝ) ≤ k := by
        obtain ⟨j, hj⟩ := hodd.2
        have : (5 : ℕ) ≤ k := by omega
        exact_mod_cast this
      obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 70 (π ^ 2 / 20) {σ | |σ| ≤ 70} (by positivity)
        (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
          rw [hε, n75_b1_E_one]; exact n52_ca_P275c hY σ)
      refine ⟨|C|, abs_nonneg _, fun t σ ht ht2 hσ _ ↦ ?_⟩
      have := hC t σ ht ht2 hσ
      rw [hord] at this
      refine n75_b1_fin_mono ht (by linarith) ?_
        (by rwa [show π ^ 2 / 20 / ((k : ℝ) ^ 2 * t) = π ^ 2 / 20 / (k : ℝ) ^ 2 / t by
          field_simp] at this)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  · rw [ho] at hε
    obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 70 0.02 {σ | |σ| ≤ 70} (by norm_num)
      (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
        rw [hε, n75_b1_E_neg_one]; exact n75_b1_Ep_le hY σ)
    refine ⟨|C|, abs_nonneg _, fun t σ ht ht2 hσ _ ↦ ?_⟩
    have := hC t σ ht ht2 hσ
    rw [hord] at this
    refine n75_b1_fin_mono ht (by linarith) ?_
      (by rwa [show (0.02 : ℝ) / ((k : ℝ) ^ 2 * t) = 0.02 / (k : ℝ) ^ 2 / t by
        field_simp] at this)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- A root of `ξ² + ξ + 1` is `ω` or `ω²`. -/
lemma n75_b1_third_root {ξ : ℂ} (hξ : ξ ^ 2 + ξ + 1 = 0) : ξ = om ∨ ξ = om ^ 2 := by
  have h : (ξ - om) * (ξ - om ^ 2) = 0 := by
    linear_combination hξ - ξ * om_sq_add + om_cube
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- `v₁` at a primitive third root `ξ`: the bound with `ν = 3`. -/
lemma n75_b1_v1_third {ξ : ℂ} (hξ : ξ ^ 2 + ξ + 1 = 0) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 70 →
      ‖n75_b1_v1 (ξ * cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.02 / (9 * t)) := by
  have h3 : ξ ^ 3 = 1 := by linear_combination (ξ - 1) * hξ
  have h1 : ξ ≠ 1 := by
    rintro rfl; norm_num at hξ
  have hfin : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, h3⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ho : orderOf ξ = 3 := orderOf_eq_prime h3 h1
  have ho2 : orderOf (ξ ^ 2) = 3 := by
    rw [Nat.Coprime.orderOf_pow (by rw [ho]; norm_num), ho]
  obtain ⟨C, hC⟩ := n75_b1_sharpV ξ hfin 70 0.02 {σ | |σ| ≤ 70} (by norm_num)
    (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
      rw [ho2, show ((-1 : ℂ) ^ 3) = -1 by norm_num, n75_b1_E_neg_one]
      exact n75_b1_Ep_le hY σ)
  refine ⟨C, fun t σ ht ht2 hσ ↦ ?_⟩
  have := hC t σ ht ht2 hσ
  rwa [ho2, show ((3 : ℕ) : ℝ) ^ 2 * t = 9 * t by push_cast; ring] at this

/-- **Lemma P279 (a)** of v221: there is `C` such that for `0 < t ≤ ½`, `|σ| ≤ 70`,
`τ = t(1 + iσ)`: `|v₁(e^{−τ})| ≤ C·t^{−C}·e^{0.02/t}`, and `|v₁(ξe^{−τ})| ≤ C·t^{−C}·e^{0.02/(9t)}`
for every primitive third root of unity `ξ` (`ξ² + ξ + 1 = 0`).

Scope: `v₁` is `n75_b1_v1`, `t₀ = ½`; the proof is that of the text (Lemma P277 through
`n75_b1_sharpV`, Lemma P278 (a) by `n75_b1_Ep_le`, the sum over `m`). Nothing is left out.
[formalises: v221 Lemma P279 (a)] -/
theorem n75_b1_P279a : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 70 →
    ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.02 / t) ∧
    ∀ ξ : ℂ, ξ ^ 2 + ξ + 1 = 0 →
      ‖n75_b1_v1 (ξ * cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.02 / (9 * t)) := by
  obtain ⟨C₀, hC₀⟩ := n75_b1_sharpV 1 IsOfFinOrder.one 70 0.02 {σ | |σ| ≤ 70} (by norm_num)
    (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
      simp only [one_pow, orderOf_one, pow_one]
      rw [n75_b1_E_neg_one]; exact n75_b1_Ep_le hY σ)
  have h1 : om ^ 2 + om + 1 = 0 := om_sq_add
  have h2 : (om ^ 2) ^ 2 + om ^ 2 + 1 = 0 := by linear_combination (om ^ 2 - om + 1) * om_sq_add
  obtain ⟨C₁, hC₁⟩ := n75_b1_v1_third h1
  obtain ⟨C₂, hC₂⟩ := n75_b1_v1_third h2
  set D := max (max |C₀| |C₁|) |C₂|
  have hD0 : |C₀| ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD1 : |C₁| ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD2 : |C₂| ≤ D := le_max_right _ _
  refine ⟨D, fun t σ ht ht2 hσ ↦ ⟨?_, fun ξ hξ ↦ ?_⟩⟩
  · have := hC₀ t σ ht ht2 hσ
    simp only [one_pow, orderOf_one, one_mul, Nat.cast_one] at this
    refine (n75_b1_fin_mono ht (by linarith) le_rfl this).trans ?_
    exact mul_le_mul_of_nonneg_right (n75_b1_rpow_le ht (by linarith) (abs_nonneg _) hD0 hD0)
      (Real.exp_pos _).le
  · have key : ∀ C, |C| ≤ D → (‖n75_b1_v1 (ξ * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.02 / (9 * t))) →
        ‖n75_b1_v1 (ξ * cexp (-(t * (1 + σ * I))))‖ ≤
          D * t ^ (-D) * Real.exp (0.02 / (9 * t)) := by
      intro C hC h
      have e : (0.02 : ℝ) / (9 * t) = 0.02 / 9 / t := by rw [div_div]
      rw [e] at h ⊢
      refine (n75_b1_fin_mono ht (by linarith) le_rfl h).trans ?_
      exact mul_le_mul_of_nonneg_right (n75_b1_rpow_le ht (by linarith) (abs_nonneg _) hC hC)
        (Real.exp_pos _).le
    rcases n75_b1_third_root hξ with rfl | rfl
    · exact key C₁ hD1 (hC₁ t σ ht ht2 hσ)
    · exact key C₂ hD2 (hC₂ t σ ht ht2 hσ)

/-- **Lemma P279 (b)** of v221: there are `t₀ > 0` and `C` such that for `0 < t ≤ t₀` and
`q = e^{−t+iθ}` with `|θ − π| ≥ 20t` and `|θ ∓ π/3| ≥ √15·t` (modulo `2π`):
`|P(q)| ≤ exp(0.0275/t + C·t^{−1/2}·log(1/t))`.

Scope: `P` is `n75_b1_P`; "modulo `2π`" is the inequality for `θ − 2πj`, all integers `j`;
`t^{−1/2} = (√t)⁻¹`, `t₀ = ¼`. The proof is that of the text (Dirichlet approximation, the crude
bound by Lemma P265 of v217, the sharp bound by Lemma P274 (a) of v220, Lemma P278 and Lemma
P275 (c) of v220 for `k ≤ 9`, `|σ| ≤ 70`). Nothing is left out.
[formalises: v221 Lemma P279 (b)] -/
theorem n75_b1_P279b : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
    (∀ j : ℤ, 20 * t ≤ |θ - π - 2 * π * j|) → (∀ j : ℤ, √15 * t ≤ |θ - π / 3 - 2 * π * j|) →
    (∀ j : ℤ, √15 * t ≤ |θ + π / 3 - 2 * π * j|) →
    ‖n75_b1_P (cexp (-t + θ * I))‖ ≤ Real.exp (0.0275 / t + C * (√t)⁻¹ * Real.log (1 / t)) := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  obtain ⟨C₁, -, hC₁⟩ := n75_b1_unif_hk 9
    (fun h k C ↦ ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 70 → n75_b1_good279 h k σ →
      ‖n75_b1_P (cexp (π * I * h / k) * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.0275 / t))
    (fun h k C C' h0 h1 hq t σ ht ht2 hσ hg ↦ (hq t σ ht ht2 hσ hg).trans
      (mul_le_mul_of_nonneg_right (n75_b1_rpow_le ht (by linarith) h0 h1 h1)
        (Real.exp_pos _).le))
    (fun h k hk _ hc ↦ n75_b1_hk279 h k hk hc)
    (fun h k C hk hq t σ ht ht2 hσ hg ↦ by
      rw [n75_b1_root_emod h (by omega)]
      exact hq t σ ht ht2 hσ (n75_b1_good279_emod hg))
  obtain ⟨t₀, ht₀, C, hC⟩ := n75_b1_circle 9 70 0.0275 (by norm_num) (by norm_num)
    (by rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    n75_b1_good279 ⟨C₁, hC₁⟩
  refine ⟨t₀, ht₀, C, fun t θ ht htt hθ1 hθ2 hθ3 ↦
    hC t θ ht htt fun h k _ _ hc _ ↦ ⟨fun hk1 hodd ↦ ?_, fun hk3 hodd ↦ ?_⟩⟩
  · subst hk1
    obtain ⟨j, rfl⟩ := hodd
    have := hθ1 j
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, abs_sub_comm]
    convert this using 2
    push_cast; ring
  · subst hk3
    have h3 : ¬ (3 : ℤ) ∣ h := by
      rintro ⟨c, rfl⟩
      obtain ⟨u, v, huv⟩ := hc
      have : 3 * (u * c + v) = 1 := by rw [← huv]; push_cast; ring
      omega
    obtain ⟨a, ha⟩ := hodd
    have h6 : h % 6 = 1 ∨ h % 6 = 5 := by omega
    rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, abs_sub_comm]
    rcases h6 with h6 | h6
    · have hj : h = 6 * (h / 6) + 1 := by omega
      have := hθ2 (h / 6)
      convert this using 2
      conv_lhs => rw [hj]
      push_cast; ring
    · have hj : h = 6 * (h / 6 + 1) - 1 := by omega
      have := hθ3 (h / 6 + 1)
      convert this using 2
      conv_lhs => rw [hj]
      push_cast; ring

/-- **Lemma P279** of v221, both parts (see `n75_b1_P279a`, `n75_b1_P279b`).

Scope: `v₁`, `P` the series `n75_b1_v1`, `n75_b1_P`; `t₀ = ½` in (a), `t₀ = ¼` in (b); nothing
is left out.
[formalises: v221 Lemma P279] -/
theorem n75_b1_P279 :
    (∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 70 →
      ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.02 / t) ∧
      ∀ ξ : ℂ, ξ ^ 2 + ξ + 1 = 0 →
        ‖n75_b1_v1 (ξ * cexp (-(t * (1 + σ * I))))‖ ≤
          C * t ^ (-C) * Real.exp (0.02 / (9 * t))) ∧
    (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
      (∀ j : ℤ, 20 * t ≤ |θ - π - 2 * π * j|) → (∀ j : ℤ, √15 * t ≤ |θ - π / 3 - 2 * π * j|) →
      (∀ j : ℤ, √15 * t ≤ |θ + π / 3 - 2 * π * j|) →
      ‖n75_b1_P (cexp (-t + θ * I))‖ ≤ Real.exp (0.0275 / t + C * (√t)⁻¹ * Real.log (1 / t))) :=
  ⟨n75_b1_P279a, n75_b1_P279b⟩

/-- **Lemma P278** of v221, all three parts: for all `Y ≥ 0`, (a) `E⁺(Y; σ) ≤ 0.02` for
`|σ| ≤ 70`; (b) `E⁻(Y; σ) ≤ 0.0275` for `20 ≤ |σ| ≤ 70`; (c) `E⁻(Y; σ) ≤ 0.135` for
`√15 ≤ |σ| ≤ 70`.

Scope: `E^±` as in `n75_b1_P278a`, `n75_b1_Em_le_b`; analytic proofs instead of the cell
certificate of the text; nothing of the statement is left out.
[formalises: v221 Lemma P278] -/
theorem n75_b1_P278 :
    (∀ Y σ : ℝ, 0 ≤ Y → |σ| ≤ 70 → n69_f_Ep Y σ ≤ 0.02) ∧
    (∀ Y σ : ℝ, 0 ≤ Y → 20 ≤ |σ| → |σ| ≤ 70 → n52_ca_Em Y σ ≤ 0.0275) ∧
    (∀ Y σ : ℝ, 0 ≤ Y → √15 ≤ |σ| → |σ| ≤ 70 → n52_ca_Em Y σ ≤ 0.135) :=
  ⟨fun _ _ hY hσ ↦ n75_b1_P278a hY hσ, fun _ _ hY hσ _ ↦ n75_b1_Em_le_b hY hσ,
    fun _ _ hY hσ _ ↦ n75_b1_Em_le_c hY hσ⟩

end MockTheta.N75
