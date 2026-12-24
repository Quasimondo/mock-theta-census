module

public import MockTheta.N75B1Circle
import Mathlib.Tactic

/-!
# v220 Lemma P276: `P` and `v₁` on the circle

(a) `|v₁(e^{−τ})| ≤ C·t^{−C}·e^{0.03/t}` for `|σ| ≤ 30`: the termwise bound `n75_b1_sharpV` at
`ζ = 1` (Lemma P274 (b) of v220) with `E⁺ ≤ 0.03` (Lemma P275 (a)).

(b) `|P(e^{−t+iθ})| ≤ exp(0.058/t + C·t^{−1/2}log(1/t))` for `|θ − π| ≥ 10t`: the frame
`n75_b1_circle` with `K = 5`, `σ_max = 30`; for `ζ = e^{iπh/k}`, `k ≤ 5`, the termwise bound
`n75_b1_sharpP` with `ε = (−1)^{h+k}`: `E⁺ ≤ 0.03` if `ε = −1`, `E⁻ ≤ 0.058` for `|σ| ≥ 10` if
`k = 1`, `ε = 1` (`ζ = −1`), `E⁻ ≤ π²/20` if `k = 3, 5` (Lemma P275 (b), (c)).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V189 MockTheta.N52 MockTheta.N69 MockTheta.N48

/-- `C·t^{−C}·e^{a/t} ≤ |C|·t^{−|C|}·e^{b/t}` for `a ≤ b`, `0 < t ≤ 1`. -/
lemma n75_b1_fin_mono {x C a b t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hab : a ≤ b)
    (hx : x ≤ C * t ^ (-C) * Real.exp (a / t)) : x ≤ |C| * t ^ (-|C|) * Real.exp (b / t) := by
  refine hx.trans ?_
  have h1 := N44.n44_rpow_abs (C := C) ht ht1
  have h2 : Real.exp (a / t) ≤ Real.exp (b / t) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right hab ht.le)
  have h3 : 0 ≤ |C| * t ^ (-|C|) := by positivity
  calc C * t ^ (-C) * Real.exp (a / t) ≤ |C| * t ^ (-|C|) * Real.exp (a / t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3

/-- The sign `ε = (−1)^{h+k}` is `1` or `−1`. -/
lemma n75_b1_zpow_cases (n : ℤ) : (-1 : ℂ) ^ n = 1 ∨ (-1 : ℂ) ^ n = -1 := by
  rcases Int.even_or_odd n with he | ho
  · exact Or.inl he.neg_one_zpow
  · exact Or.inr ho.neg_one_zpow

/-- The sharp bound of Lemma P276 (b) at one `ζ = e^{iπh/k}`. -/
lemma n75_b1_hk276 (h : ℤ) (k : ℕ) (hk : 1 ≤ k) (hc : IsCoprime h k) :
    ∃ C, 0 ≤ C ∧ ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 → (k = 1 → Odd h → 10 ≤ |σ|) →
      ‖n75_b1_P (cexp (π * I * h / k) * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.058 / t) := by
  obtain ⟨hfin, hord, hε⟩ := n48_e_root_hk h k (by omega) hc
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  rcases n75_b1_zpow_cases (h + k) with he | ho
  · -- `ε = 1`: `h`, `k` odd
    have hodd := (n48_e_sign_hk h k hc).1 he
    rw [he] at hε
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 30 0.058 {σ | |σ| ≤ 30 ∧ 10 ≤ |σ|} (by norm_num)
        (fun σ hσ ↦ hσ.1) (fun Y σ hY hσ ↦ by
          rw [hε, n75_b1_E_one]; exact n69_f_Em_le hY hσ.2)
      refine ⟨|C|, abs_nonneg _, fun t σ ht ht2 hσ h10 ↦ ?_⟩
      have := hC t σ ht ht2 ⟨hσ, h10 rfl hodd.1⟩
      rw [hord, show (0.058 : ℝ) / (((1 : ℕ) : ℝ) ^ 2 * t) = 0.058 / t by simp] at this
      exact n75_b1_fin_mono ht (by linarith) le_rfl this
    · have hk3 : (3 : ℝ) ≤ k := by
        obtain ⟨j, hj⟩ := hodd.2
        have : (3 : ℤ) ≤ k := by omega
        exact_mod_cast this
      obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 30 (π ^ 2 / 20) {σ | |σ| ≤ 30} (by positivity)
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
  · -- `ε = −1`
    rw [ho] at hε
    obtain ⟨C, hC⟩ := n75_b1_sharpP _ hfin 30 0.03 {σ | |σ| ≤ 30} (by norm_num)
      (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
        rw [hε, n75_b1_E_neg_one]; exact n69_f_Ep_le hY σ)
    refine ⟨|C|, abs_nonneg _, fun t σ ht ht2 hσ _ ↦ ?_⟩
    have := hC t σ ht ht2 hσ
    rw [hord] at this
    refine n75_b1_fin_mono ht (by linarith) ?_
      (by rwa [show (0.03 : ℝ) / ((k : ℝ) ^ 2 * t) = 0.03 / (k : ℝ) ^ 2 / t by
        field_simp] at this)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **Lemma P276 (a)** of v220: there is `C` such that for `q = e^{−τ}`, `τ = t(1 + iσ)`,
`0 < t ≤ ½` and `|σ| ≤ 30`: `|v₁(q)| ≤ C·t^{−C}·e^{0.03/t}`.

Scope: `v₁(q) = Σ_{m≥0} q^{m(m+1)/2}/(−q²; q²)_m` (`n75_b1_v1`), `t^{−C}` the real power,
`t₀ = ½`; the proof is that of the text (Lemma P274 (b) termwise, Lemma P275 (a) with the
analytic `N69.n69_f_Ep_le`, the sum over `m`). Nothing is left out.
[formalises: v220 Lemma P276 (a)] -/
theorem n75_b1_P276a : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
    ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.03 / t) := by
  obtain ⟨C, hC⟩ := n75_b1_sharpV 1 IsOfFinOrder.one 30 0.03 {σ | |σ| ≤ 30} (by norm_num)
    (fun σ hσ ↦ hσ) (fun Y σ hY _ ↦ by
      simp only [one_pow, orderOf_one, pow_one]
      rw [n75_b1_E_neg_one]; exact n69_f_Ep_le hY σ)
  refine ⟨C, fun t σ ht ht2 hσ ↦ ?_⟩
  have := hC t σ ht ht2 hσ
  simpa only [one_pow, orderOf_one, one_mul, Nat.cast_one] using this

/-- **Lemma P276 (b)** of v220: there are `t₀ > 0` and `C` such that for `0 < t ≤ t₀` and
`q = e^{−t+iθ}` with `|θ − π| ≥ 10t` (modulo `2π`):
`|P(q)| ≤ exp(0.058/t + C·t^{−1/2}·log(1/t))`.

Scope: `P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m}` (`n75_b1_P`); "`|θ − π| ≥ 10t` modulo
`2π`" is `10t ≤ |θ − π − 2πj|` for all integers `j`; `t^{−1/2} = (√t)⁻¹`, `t₀ = ¼`. The proof is
that of the text (Dirichlet approximation, the crude bound by Lemma P265 of v217 for `k ≥ 6` or
`|σ| ≥ 30`, the sharp bound by Lemmas P274 (a), P275 for `k ≤ 5`). Nothing is left out.
[formalises: v220 Lemma P276 (b)] -/
theorem n75_b1_P276b : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
    (∀ j : ℤ, 10 * t ≤ |θ - π - 2 * π * j|) →
    ‖n75_b1_P (cexp (-t + θ * I))‖ ≤ Real.exp (0.058 / t + C * (√t)⁻¹ * Real.log (1 / t)) := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  obtain ⟨C₁, -, hC₁⟩ := n75_b1_unif_hk 5
    (fun h k C ↦ ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 → (k = 1 → Odd h → 10 ≤ |σ|) →
      ‖n75_b1_P (cexp (π * I * h / k) * cexp (-(t * (1 + σ * I))))‖ ≤
        C * t ^ (-C) * Real.exp (0.058 / t))
    (fun h k C C' h0 h1 hq t σ ht ht2 hσ hg ↦ (hq t σ ht ht2 hσ hg).trans
      (mul_le_mul_of_nonneg_right (n75_b1_rpow_le ht (by linarith) h0 h1 h1)
        (Real.exp_pos _).le))
    (fun h k hk _ hc ↦ n75_b1_hk276 h k hk hc)
    (fun h k C hk hq t σ ht ht2 hσ hg ↦ by
      rw [n75_b1_root_emod h (by omega)]
      exact hq t σ ht ht2 hσ fun h1 h2 ↦ hg h1 (n75_b1_odd_emod.1 h2))
  obtain ⟨t₀, ht₀, C, hC⟩ := n75_b1_circle 5 30 0.058 (by norm_num) (by norm_num)
    (by rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    (fun h k σ ↦ k = 1 → Odd h → 10 ≤ |σ|) ⟨C₁, hC₁⟩
  refine ⟨t₀, ht₀, C, fun t θ ht htt hθ ↦ hC t θ ht htt fun h k _ _ _ _ hk1 hodd ↦ ?_⟩
  subst hk1
  obtain ⟨j, rfl⟩ := hodd
  have := hθ j
  rw [abs_div, abs_of_pos ht, le_div_iff₀ ht, abs_sub_comm]
  convert this using 2
  push_cast; ring

/-- **Lemma P276** of v220, both parts (see `n75_b1_P276a`, `n75_b1_P276b` and their scope lines).

Scope: `v₁`, `P` the series `n75_b1_v1`, `n75_b1_P`; one statement with `t₀ = ¼` for (b) and
`t₀ = ½` for (a); nothing is left out.
[formalises: v220 Lemma P276] -/
theorem n75_b1_P276 :
    (∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
      ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.03 / t)) ∧
    (∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
      (∀ j : ℤ, 10 * t ≤ |θ - π - 2 * π * j|) →
      ‖n75_b1_P (cexp (-t + θ * I))‖ ≤ Real.exp (0.058 / t + C * (√t)⁻¹ * Real.log (1 / t))) :=
  ⟨n75_b1_P276a, n75_b1_P276b⟩

end MockTheta.N75
