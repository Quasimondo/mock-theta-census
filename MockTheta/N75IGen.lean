module

public import MockTheta.MinusP247
import Mathlib.Tactic

/-!
# Lemma P247 of v211 for an abstract function: the bounds with factorials from a Laplace form

The proof of Lemma P247 of v211 (`V211.BD.P247_b`, `V211.BD.bP_bound`) uses of `g_i` only the
Laplace form of Lemma P246 (b) (`V211.BD.HForm`) and the expansion of Lemma P192 (a) of v190 on
the ray `σ = 0`. Here the same proof for any `g : ℂ → ℂ`, exponent `A` and coefficients `a_j`:
`n75_i_HForm B g A t₀ κ₀` is the Laplace form
`g(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A/τ}(∫₀^{σ₁} e^{−ξ/τ}ξ^{−1/2}𝔟(ξ)dξ + ε)`, `|ε| ≤ C·t^{−1}e^{−κ₀ϰ}`
for `0 ≤ σ ≤ √15`, `n75_i_RealExp g A a` the expansion `g(t) = e^{A/t}(Σ_{k<J} a_kt^k + O(t^J))`
on the real ray; then `a_k = B.dK k` (`n75_i_coeff_eq`), `|a_j| ≤ K·j!·ρ^{−j}` (`n75_i_a_bound`)
and `|g(τ) − e^{A/τ}Σ_{j<J} a_jτ^j| ≤ C·t^{−2}|e^{A/τ}|(e^{−min(κ₀, σ₁)ϰ} + J·𝔐_J(ϰ))`
(`n75_i_P247b`), uniformly in `J ≥ 1`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open V211

open V210 (gI norm_gI integrableOn_rpow_exp integrable_gI intgI_tau realGamma_int rpow_half_eq
  gI_eq half_pos' cpow_combine exp_neg_div_le poly_zero exp_tail_le sum_reindex gamma_half_le
  sum_refl_le_exp fact_le_gamma inv_re_pos)

/-- The Laplace form of Lemma P246 (b) of v211 for a function `g` with the exponent `A`. -/
def n75_i_HForm (B : BD) (g : ℂ → ℂ) (A : ℂ) (t₀ κ₀ : ℝ) : Prop :=
  ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
    g ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
      cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A / ((t : ℂ) * (1 + σ * I))) *
      (B.mainI ((t : ℂ) * (1 + σ * I)) + ε) ∧
    ‖ε‖ ≤ C / t * Real.exp (-(κ₀ * (1 / (t * (1 + σ ^ 2)))))

/-- The expansion of `g` on the real ray: `g(t) = e^{A/t}(Σ_{k<J} a_kt^k + ε)`, `|ε| ≤ C·t^J`. -/
def n75_i_RealExp (g : ℂ → ℂ) (A : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ J : ℕ, ∃ t₁ C : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∃ ε : ℂ,
    g t = cexp (A / t) * (∑ k ∈ range J, a k * (t : ℂ) ^ k + ε) ∧ ‖ε‖ ≤ C * t ^ J

lemma n75_i_formula1 (B : BD) (A : ℂ) {τ : ℂ} (hτ0 : τ ≠ 0) {g ε : ℂ}
    (h : g = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * cexp (A / τ) * (B.mainI τ + ε))
    (J : ℕ) :
    g = cexp (A / τ) * (((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) +
      (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * (B.DJ τ J + ε)) := by
  have hm : B.mainI τ = (∑ j ∈ Finset.range J, B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) + B.DJ τ J := by
    rw [BD.DJ]; ring
  rw [h, hm]
  have hc : ∀ j : ℕ, (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) := fun j ↦ by
    have := cpow_combine hτ0 j
    linear_combination (cexp (τ / 8) * B.bj j * Real.Gamma ((j : ℝ) + 1 / 2)) * this
  have hs : (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        ∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hc j
  linear_combination cexp (A / τ) * hs

/-- The expansion of `g` at real `τ = t` with the coefficients `dK`, to order `t^J`. -/
lemma n75_i_key_real (B : BD) {g : ℂ → ℂ} {A : ℂ} {a : ℕ → ℂ} {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀)
    (hκ₀ : 0 < κ₀) (hF : n75_i_HForm B g A t₀ κ₀) (hE : n75_i_RealExp g A a) (J : ℕ) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ‖∑ k ∈ Finset.range J, (a k - B.dK k) * (t : ℂ) ^ k‖ ≤ M * t ^ J := by
  obtain ⟨t₂, C1, ht₂, hC1⟩ := hE J
  obtain ⟨C2, hC2⟩ := hF
  obtain ⟨CD, t1, ht1, hD⟩ := B.DJ_small J
  set M := (∑ i ∈ Finset.range J, 2 * ‖B.cB i‖) +
    Real.exp 1 * (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) + |C1|
  refine ⟨M, min (min (1 / 20) t₀) (min t1 t₂),
    lt_min (lt_min (by norm_num) ht₀) (lt_min ht1 ht₂), fun t ht htd ↦ ?_⟩
  have ht20 : t ≤ 1 / 20 := htd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt0 : t ≤ t₀ := htd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htt1 : t ≤ t1 := htd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htt2 : t ≤ t₂ := htd.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht12 : t ≤ 1 / 2 := by linarith
  have ht1' : t ≤ 1 := by linarith
  obtain ⟨ε, h192, hε⟩ := hC1 t ht htt2
  obtain ⟨ε₁, h3, h1⟩ := hC2 t 0 ht htt0 le_rfl (Real.sqrt_nonneg _)
  have hτ0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [V210.tau_real] at h3
  have h3J := n75_i_formula1 B A hτ0 h3 J
  rw [show (1 : ℝ) / (t * (1 + 0 ^ 2)) = 1 / t by norm_num] at h1
  set E := cexp (A / (t : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  set P := (2 * π * (t : ℂ)) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) / 8)
  have hF' : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) / 8) *
      (∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * (t : ℂ) ^ j) =
      cexp ((t : ℂ) / 8) * ∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [BD.cB]; ring
  rw [hF'] at h3J
  have hid : ∑ k ∈ Finset.range J, (a k - B.dK k) * (t : ℂ) ^ k =
      (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k) + P * (B.DJ t J + ε₁) - ε := by
    have e1 : ∑ k ∈ Finset.range J, (a k - B.dK k) * (t : ℂ) ^ k =
        ∑ k ∈ Finset.range J, a k * (t : ℂ) ^ k -
          ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1]
    have e2 : E * (∑ k ∈ Finset.range J, a k * (t : ℂ) ^ k + ε) =
        E * (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) +
          P * (B.DJ t J + ε₁)) := by rw [← h192, h3J]
    have e3 := mul_left_cancel₀ hE e2
    linear_combination e3
  rw [hid]
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsq1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1' |>.trans le_rfl
  have hst2 : √t * √t = t := Real.mul_self_sqrt ht.le
  have b1 := B.F_minus_d J ht ht1'
  have hP : ‖P‖ ≤ Real.exp 1 * (√t)⁻¹ := by
    have := V210.norm_pref_le (σ := 0) ht ht12
    rwa [V210.tau_real] at this
  have hDt : ‖B.DJ t J‖ ≤ CD * (t ^ J * √t) := by
    have := hD t ht htt1
    rwa [Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at this
  have he1 : ‖ε₁‖ ≤ |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * √t) := by
    have hx := exp_neg_div_le hκ₀ ht (J + 2)
    have hC : 0 ≤ |C2| := abs_nonneg _
    calc ‖ε₁‖ ≤ C2 / t * Real.exp (-(κ₀ * (1 / t))) := h1
      _ ≤ |C2| / t * Real.exp (-(κ₀ / t)) := by
          rw [mul_one_div]; gcongr; exact le_abs_self _
      _ ≤ |C2| / t * ((J + 2).factorial * (t / κ₀) ^ (J + 2)) := by gcongr
      _ = |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * t) := by
          rw [div_pow, one_div_pow, pow_succ, pow_succ]
          field_simp
      _ = |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * √t) * √t := by
          have e : t ^ J * t = t ^ J * √t * √t := by rw [mul_assoc, hst2]
          rw [e]; ring
      _ ≤ |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * √t) * 1 := by
          have : 0 ≤ 1 / κ₀ := by positivity
          gcongr
      _ = _ := by ring
  have bP : ‖P * (B.DJ t J + ε₁)‖ ≤
      Real.exp 1 * (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) * t ^ J := by
    rw [norm_mul]
    have hsum : ‖B.DJ t J + ε₁‖ ≤
        (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) * (t ^ J * √t) := by
      refine (norm_add_le _ _).trans ?_; linarith
    calc ‖P‖ * ‖B.DJ t J + ε₁‖
        ≤ Real.exp 1 * (√t)⁻¹ * ((CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) *
            (t ^ J * √t)) :=
          mul_le_mul hP hsum (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) * t ^ J := by
          field_simp
  have bS : ‖ε‖ ≤ |C1| * t ^ J :=
    hε.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc ‖(cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k) + P * (B.DJ t J + ε₁) - ε‖
      ≤ ‖cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k‖ + ‖P * (B.DJ t J + ε₁)‖ + ‖ε‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ M * t ^ J := by simp only [M]; nlinarith


/-- The coefficients of the real expansion are those of the Laplace form: `a_j = dK_j`. -/
lemma n75_i_coeff_eq (B : BD) {g : ℂ → ℂ} {A : ℂ} {a : ℕ → ℂ} {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀)
    (hκ₀ : 0 < κ₀) (hF : n75_i_HForm B g A t₀ κ₀) (hE : n75_i_RealExp g A a) (j : ℕ) :
    a j = B.dK j := by
  obtain ⟨M, δ, hδ, h⟩ := n75_i_key_real B ht₀ hκ₀ hF hE (j + 1)
  have := poly_zero (d := fun k ↦ a k - B.dK k) hδ h j (Nat.lt_succ_self j)
  exact sub_eq_zero.1 this

/-- `|a_j| ≤ K·j!·ρ^{−j}` (Lemma P247 (a) of v211 for `g`). -/
lemma n75_i_a_bound (B : BD) {g : ℂ → ℂ} {A : ℂ} {a : ℕ → ℂ} {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀)
    (hκ₀ : 0 < κ₀) (hF : n75_i_HForm B g A t₀ κ₀) (hE : n75_i_RealExp g A a) :
    ∃ K, ∀ j : ℕ, ‖a j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j := by
  obtain ⟨Kb, hK0, -, hbj⟩ := B.bj_bound
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  have hρ := B.ρ_pos
  refine ⟨c2 * Kb * √π * Real.exp (B.ρ / 8), fun j ↦ ?_⟩
  have hd : ‖B.dK j‖ ≤ c2 * Kb * √π * Real.exp (B.ρ / 8) * (j.factorial * B.ρ⁻¹ ^ j) := by
    rw [BD.dK]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), ‖B.cB i * ((1 / 8 : ℂ) ^ (j - i) /
        (j - i).factorial)‖ ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
          ((B.ρ / 8) ^ (j - i) / (j - i).factorial) := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hn8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
      rw [hn8]
      have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hij
      have hρ' : B.ρ⁻¹ ^ i = B.ρ⁻¹ ^ j * B.ρ ^ (j - i) := by
        have hρ0 := hρ.ne'
        rw [inv_pow, inv_pow, ← Nat.add_sub_cancel' hij, pow_add, Nat.add_sub_cancel_left]
        field_simp
      calc ‖B.cB i‖ * ((1 / 8) ^ (j - i) / (j - i).factorial)
          ≤ c2 * Kb * √π * (i.factorial * B.ρ⁻¹ ^ i) *
              ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr; exact B.cB_bound hK0 hbj i
        _ ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ i) *
            ((1 / 8) ^ (j - i) / (j - i).factorial) := by gcongr
        _ = c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
            ((B.ρ / 8) ^ (j - i) / (j - i).factorial) := by
            rw [hρ']; simp only [div_pow, one_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range (j + 1), (B.ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ) ≤
        Real.exp (B.ρ / 8) := by
      rw [Finset.sum_range_reflect (fun m ↦ (B.ρ / 8) ^ m / (m.factorial : ℝ)) (j + 1)
        |>.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
          simp only [Nat.add_sub_cancel] ) |>.symm]
      exact Real.sum_le_exp_of_nonneg (by positivity) _
    have h0 : 0 ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) := by positivity
    calc c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
          ∑ i ∈ Finset.range (j + 1), (B.ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ)
        ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) * Real.exp (B.ρ / 8) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = _ := by ring
  rw [n75_i_coeff_eq B ht₀ hκ₀ hF hE j]
  calc ‖B.dK j‖ ≤ c2 * Kb * √π * Real.exp (B.ρ / 8) * (j.factorial * B.ρ⁻¹ ^ j) := hd
    _ = _ := by ring

/-- Lemma P247 (b) of v211 for `g`: `|g(τ) − e^{A/τ}Σ_{j<J} a_jτ^j| ≤
C·t^{−2}·|e^{A/τ}|·(e^{−κ₁ϰ} + J·𝔐_J(ϰ))`, `κ₁ = min(κ₀, σ₁)`, uniformly in `J ≥ 1`. -/
theorem n75_i_P247b (B : BD) {g : ℂ → ℂ} {A : ℂ} {a : ℕ → ℂ} {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀1 : t₀ ≤ 1 / 2) (hκ₀ : 0 < κ₀) (hF : n75_i_HForm B g A t₀ κ₀)
    (hE : n75_i_RealExp g A a) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ‖g ((t : ℂ) * (1 + σ * I)) - cexp (A / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, a j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C / t ^ 2 * ‖cexp (A / ((t : ℂ) * (1 + σ * I)))‖ *
          (Real.exp (-(min κ₀ B.s1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  have hcoef := n75_i_coeff_eq B ht₀ hκ₀ hF hE
  obtain ⟨C2, hC2⟩ := hF
  obtain ⟨Kb, hK0, hKb, hbj⟩ := B.bj_bound
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  set CX := 4 * (c2 * Kb * √π) * Real.exp (B.ρ / 8)
  set e := Real.exp 1
  set s' := (√B.s1)⁻¹
  have hCX : 0 ≤ CX := by positivity
  have hs' : 0 ≤ s' := by positivity
  have hG := B.G_pos
  set C := CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s' + e * |C2|
  refine ⟨C, fun t σ J ht ht0 hσ0 hσ hJ ↦ ?_⟩
  have ht1 : t ≤ 1 / 2 := ht0.trans ht₀1
  have hσl : |σ| ≤ V210.lamB := by rw [abs_of_nonneg hσ0]; exact hσ
  obtain ⟨ε, h3, h1⟩ := hC2 t σ ht ht0 hσ0 hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  set κ := (1 / τ).re
  have hκdef : 1 / (t * (1 + σ ^ 2)) = κ := (V210.re_inv_tau ht).symm
  rw [hκdef] at h1
  obtain ⟨hκ, hτκ, hτ2, hq4, hq16⟩ := V210.tau_facts ht ht1 hσl
  have hτre : 0 < τ.re := by simpa [τ] using ht
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_re] at hτre; exact lt_irrefl _ hτre
  have h3J := n75_i_formula1 B A hτ0 h3 J
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM := B.MJ_nonneg (J := J) hκ
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  set E := cexp (A / τ)
  set P := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  have hP : ‖P‖ ≤ e * (√t)⁻¹ := V210.norm_pref_le ht ht1
  set X := cexp (τ / 8) * (∑ i ∈ Finset.range J, B.cB i * τ ^ i) -
    ∑ k ∈ Finset.range J, B.dK k * τ ^ k
  have hF' : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) =
      cexp (τ / 8) * ∑ i ∈ Finset.range J, B.cB i * τ ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [BD.cB]; ring
  rw [hF'] at h3J
  have hsq : ∑ j ∈ Finset.range J, a j * τ ^ j =
      ∑ k ∈ Finset.range J, B.dK k * τ ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcoef k]
  have hid : g τ - E * ∑ j ∈ Finset.range J, a j * τ ^ j =
      E * (X + P * (B.DJ τ J + ε)) := by
    rw [h3J]; simp only [X, P]
    linear_combination (-E) * hsq
  rw [hid, norm_mul]
  -- the pieces
  set k1 := min κ₀ B.s1
  set W := Real.exp (-(k1 * κ)) + J * B.MJ J κ
  have hJM : 0 ≤ (J : ℝ) * B.MJ J κ := by positivity
  have hEk : 0 ≤ Real.exp (-(k1 * κ)) := (Real.exp_pos _).le
  have hW1 : Real.exp (-(k1 * κ)) ≤ W := by linarith
  have hW2 : (J : ℝ) * B.MJ J κ ≤ W := by linarith
  have ht2 : 1 ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsqt : (√t)⁻¹ ≤ 1 / t := by
    rw [one_div]
    refine inv_anti₀ ht ?_
    calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (by linarith) |>.trans le_rfl)
          (Real.sqrt_nonneg _)
      _ = √t := mul_one _
  have hst2 : (√t)⁻¹ / t ≤ 1 / t ^ 2 := by
    calc (√t)⁻¹ / t ≤ (1 / t) / t := by gcongr
      _ = 1 / t ^ 2 := by field_simp
  have hX := B.X_bound hK0 hbj hτ2 hκ hτκ hJ
  have hX' : ‖X‖ ≤ CX * W := by
    have : ‖X‖ ≤ CX * (J * B.MJ J κ) := by simp only [CX, X] at hX ⊢; linarith
    exact this.trans (by gcongr)
  have hD := B.DJ_bound2 hK0 hKb hbj hτre J
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hs1e : Real.exp (-(B.s1 * κ)) ≤ Real.exp (-(k1 * κ)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right κ₀ B.s1) hκ.le; linarith)
  have hPD : ‖P‖ * ‖B.DJ τ J‖ ≤ (4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W := by
    have hb1 : (√t)⁻¹ * ‖B.DJ τ J‖ ≤ 4 * Kb * (B.G + 1) * (J * B.MJ J κ) +
        160 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) := by
      have hsi : 0 ≤ (√t)⁻¹ := by positivity
      refine (mul_le_mul_of_nonneg_left hD hsi).trans ?_
      have ea : (√t)⁻¹ * (Kb * (B.G + J) * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) +
          10 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) / κ) =
          Kb * (B.G + J) * B.MJ J κ * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          10 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) * ((√t)⁻¹ / κ) := by ring
      rw [ea]
      have hA : 0 ≤ Kb * (B.G + J) * B.MJ J κ := by positivity
      have hB : 0 ≤ 10 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) := by positivity
      have i1 := mul_le_mul_of_nonneg_left hq4 hA
      have i2 := mul_le_mul_of_nonneg_left hq16 hB
      have i3 : Kb * (B.G + J) * B.MJ J κ * 4 ≤ 4 * Kb * (B.G + 1) * (J * B.MJ J κ) := by
        have h0 : 0 ≤ 4 * (Kb * B.MJ J κ) := by positivity
        have e : (B.G + 1) * J - (B.G + J) = B.G * (J - 1) := by ring
        have hGJ : B.G + J ≤ (B.G + 1) * J := by
          have := mul_nonneg hG.le (sub_nonneg.2 hJ1); linarith
        have := mul_le_mul_of_nonneg_left hGJ h0
        calc Kb * (B.G + J) * B.MJ J κ * 4 = 4 * (Kb * B.MJ J κ) * (B.G + J) := by ring
          _ ≤ 4 * (Kb * B.MJ J κ) * ((B.G + 1) * J) := this
          _ = _ := by ring
      linarith
    have hb2 : 4 * Kb * (B.G + 1) * (J * B.MJ J κ) +
        160 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) ≤
        (4 * Kb * (B.G + 1) + 160 * B.G * Kb * s') * W := by
      have h1' : 160 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) ≤ 160 * B.G * Kb * s' * W :=
        mul_le_mul_of_nonneg_left (hs1e.trans hW1) (by positivity)
      have h2' : 4 * Kb * (B.G + 1) * (J * B.MJ J κ) ≤ 4 * Kb * (B.G + 1) * W :=
        mul_le_mul_of_nonneg_left hW2 (by positivity)
      linarith
    calc ‖P‖ * ‖B.DJ τ J‖ ≤ e * (√t)⁻¹ * ‖B.DJ τ J‖ :=
          mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = e * ((√t)⁻¹ * ‖B.DJ τ J‖) := by ring
      _ ≤ e * ((4 * Kb * (B.G + 1) + 160 * B.G * Kb * s') * W) :=
          mul_le_mul_of_nonneg_left (hb1.trans hb2) (by positivity)
      _ = _ := by ring
  have hPe : ‖P‖ * ‖ε‖ ≤ e * |C2| * (1 / t ^ 2) * W := by
    have hk0e : Real.exp (-(κ₀ * κ)) ≤ Real.exp (-(k1 * κ)) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right (min_le_left κ₀ B.s1) hκ.le; linarith)
    have hC : ‖ε‖ ≤ |C2| / t * Real.exp (-(k1 * κ)) :=
      h1.trans (mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) ht.le) hk0e
        (Real.exp_pos _).le (by positivity))
    calc ‖P‖ * ‖ε‖ ≤ (e * (√t)⁻¹) * (|C2| / t * Real.exp (-(k1 * κ))) :=
          mul_le_mul hP hC (norm_nonneg _) (by positivity)
      _ = e * |C2| * ((√t)⁻¹ / t) * Real.exp (-(k1 * κ)) := by ring
      _ ≤ e * |C2| * (1 / t ^ 2) * W := by gcongr
  have hsum : ‖X + P * (B.DJ τ J + ε)‖ ≤ C / t ^ 2 * W := by
    have h0 : ‖X + P * (B.DJ τ J + ε)‖ ≤ ‖X‖ + (‖P‖ * ‖B.DJ τ J‖ + ‖P‖ * ‖ε‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    have hW0 : 0 ≤ W := by positivity
    have hA0 : 0 ≤ CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s' := by positivity
    have hT : (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W ≤
        (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * (1 / t ^ 2) * W := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hA0) hW0
      rwa [mul_one] at this
    have e2 : C / t ^ 2 * W = (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') *
        (1 / t ^ 2) * W + e * |C2| * (1 / t ^ 2) * W := by simp only [C]; ring
    rw [e2]
    have hPD' := hPD
    have hsplit : (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W =
        CX * W + (4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W := by ring
    linarith
  calc ‖E‖ * ‖X + P * (B.DJ τ J + ε)‖ ≤ ‖E‖ * (C / t ^ 2 * W) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = _ := by ring

end MockTheta.N75
