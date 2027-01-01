module

public import MockTheta.N54FLemmaU0
import Mathlib.Tactic

/-!
# Lemma U of v31: a Laurent matrix commuting with the `q`-shift is `1` (`|q| > 1`)

* `n54_f_A`: `𝐀(z) = [1, 0, −1/(zq²); 0, 0, 1/(zq²); 0, 1, −1/q]`;
* `n54_f_coeff_eq`: a linear relation `Σ_t κ_t·z^{k_t}·y_t(z·w_t) = 0` on `|z| = 1` between
  everywhere absolutely convergent Laurent series gives the relation
  `Σ_t κ_t·a_t(n − k_t)·w_t^{n−k_t} = 0` between their coefficients;
* `n54_f_U_u`: the recursion for the coefficients of the entry `u` forces `u = 0`;
* `n54_f_lemmaU`: **Lemma U** of v31.
-/

@[expose] public section

open Complex Filter Topology

noncomputable section

namespace MockTheta.N54

open QSeries.Analytic

/-- `𝐀(z) = [1, 0, −1/(zq²); 0, 0, 1/(zq²); 0, 1, −1/q]` (v30 §2.2, v31 §2). -/
def n54_f_A (q z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, -(1 / (z * q ^ 2)); 0, 0, 1 / (z * q ^ 2); 0, 1, -(1 / q)]

/-- The Laurent coefficients of the constant `1`. -/
def n54_f_one : ℤ → ℂ := fun n ↦ if n = 0 then 1 else 0

lemma n54_f_L_single (g : ℂ) (z : ℂ) : n54_f_L (fun n ↦ if n = 0 then g else 0) z = g := by
  unfold n54_f_L
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

lemma n54_f_summable_one (r : ℝ) : Summable fun n ↦ ‖n54_f_one n‖ * r ^ n :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [n54_f_one, hn]

/-- **Coefficients of a linear relation** between everywhere convergent Laurent series. -/
lemma n54_f_coeff_eq {m : ℕ} (κ : Fin m → ℂ) (k : Fin m → ℤ) (w : Fin m → ℂ)
    (a : Fin m → ℤ → ℂ) (hw : ∀ t, w t ≠ 0)
    (hs : ∀ t, ∀ r : ℝ, 0 < r → Summable fun n ↦ ‖a t n‖ * r ^ n)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∑ t, κ t * (z ^ k t * n54_f_L (a t) (z * w t)) = 0) (n : ℤ) :
    ∑ t, κ t * (a t (n - k t) * w t ^ (n - k t)) = 0 := by
  set b : ℤ → ℂ := fun n ↦ ∑ t, κ t * (a t (n - k t) * w t ^ (n - k t)) with hb
  have hsh : ∀ t, Summable fun n ↦ ‖a t (n - k t) * w t ^ (n - k t)‖ * (1 : ℝ) ^ n := fun t ↦
    n54_f_summable_shift one_pos (k t) (hs t _ (by simpa using norm_pos_iff.2 (hw t)))
  have hsb : Summable fun n ↦ ‖b n‖ * (1 : ℝ) ^ n := by
    refine (summable_sum (s := Finset.univ) fun t _ ↦ (hsh t).mul_left ‖κ t‖).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    simp only [hb, one_zpow, mul_one]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_mul]
  have hzero : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun n ↦ b n * z ^ n) 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have H : HasSum (fun n ↦ ∑ t, κ t * (a t (n - k t) * w t ^ (n - k t) * z ^ n))
        (∑ t, κ t * (z ^ k t * n54_f_L (a t) (z * w t))) :=
      hasSum_sum fun t _ ↦ (n54_f_hasSum_shift hz0 (k t)
        (by rw [hz, one_mul]; exact hs t _ (norm_pos_iff.2 (hw t)))).mul_left (κ t)
    rw [h z hz] at H
    refine H.congr_fun fun n ↦ ?_
    simp only [hb, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  exact laurent_coeff_eq_zero one_pos hsb hzero n

/-! ### The entry `u` -/

lemma n54_f_ne_one_of_norm {P : ℂ} (h : ‖P‖ ≠ 1) : P ≠ 1 := fun h' ↦ h (by rw [h', norm_one])

lemma n54_f_ne_neg_one_of_norm {P : ℂ} (h : ‖P‖ ≠ 1) : 1 + P ≠ 0 := fun h' ↦ h (by
  rw [show P = -1 by linear_combination h', norm_neg, norm_one])

lemma n54_f_norm_zpow_ne_one {q : ℂ} (hq : 1 < ‖q‖) {n : ℤ} (hn : n ≠ 0) : ‖q ^ n‖ ≠ 1 := by
  have hq1 : (0 : ℝ) < ‖q‖ := by linarith
  intro h'
  rw [norm_zpow] at h'
  exact hn ((zpow_right_injective₀ hq1 (by linarith) : Function.Injective (‖q‖ ^ · : ℤ → ℝ))
    (show ‖q‖ ^ n = ‖q‖ ^ (0 : ℤ) by rw [h', zpow_zero]))

/-- **The entry `u`.** For `|q| > 1`, the recursion
`uₙ(1 + qⁿ)(q^{2n+1} − 1) = q^{n+1}(1 − qⁿ)u_{n−1}` (`n ≠ 0`), `u₀ = 0`, and `Σ‖uₙ‖ < ∞` give
`u = 0`. -/
lemma n54_f_U_u {q : ℂ} (hq : 1 < ‖q‖) {u : ℤ → ℂ}
    (hrec : ∀ n : ℤ, n ≠ 0 → u n * (1 + q ^ n) * (q ^ n * q ^ n * q - 1) =
      q * q ^ n * (1 - q ^ n) * u (n - 1))
    (h0 : u 0 = 0) (hs : Summable fun n ↦ ‖u n‖ * (1 : ℝ) ^ n) : ∀ n, u n = 0 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  have hq1 : (0 : ℝ) < ‖q‖ := by linarith
  -- `‖qⁿ‖ > 1` for `n ≥ 1`, `< 1` for `n ≤ −1`
  have hpos : ∀ n : ℕ, 1 ≤ n → 1 < ‖q ^ (n : ℤ)‖ := fun n hn ↦ by
    rw [norm_zpow, zpow_natCast]; exact one_lt_pow₀ hq (by omega)
  have hneg : ∀ m : ℕ, 1 ≤ m → ‖q ^ (-(m : ℤ))‖ < 1 := fun m hm ↦ by
    rw [norm_zpow, zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))
  -- the denominators
  have hden : ∀ n : ℤ, n ≠ 0 → (1 + q ^ n) * (q ^ n * q ^ n * q - 1) ≠ 0 := by
    intro n hn
    have h2 : ‖q ^ n * q ^ n * q‖ ≠ 1 := by
      have : q ^ n * q ^ n * q = q ^ (2 * n + 1) := by
        rw [zpow_add_one₀ hq0, two_mul, zpow_add₀ hq0]
      rw [this, norm_zpow]
      intro h'
      have := (zpow_right_injective₀ hq1 (by linarith) : Function.Injective (‖q‖ ^ · : ℤ → ℝ))
        (show ‖q‖ ^ (2 * n + 1) = ‖q‖ ^ (0 : ℤ) by rw [h', zpow_zero])
      omega
    have h1 : ‖q ^ n‖ ≠ 1 := by
      intro h'
      rw [norm_zpow] at h'
      have := (zpow_right_injective₀ hq1 (by linarith) : Function.Injective (‖q‖ ^ · : ℤ → ℝ))
        (show ‖q‖ ^ n = ‖q‖ ^ (0 : ℤ) by rw [h', zpow_zero])
      exact hn this
    exact mul_ne_zero (n54_f_ne_neg_one_of_norm h1) (sub_ne_zero.2 (n54_f_ne_one_of_norm h2))
  -- positive side
  have hp : ∀ n : ℕ, u n = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h := hrec ((n + 1 : ℕ) : ℤ) (by omega)
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, ih, mul_zero, mul_assoc] at h
      exact (mul_eq_zero.1 h).resolve_right (hden _ (by omega))
  -- negative side: growth
  have hβ := n54_f_tendsto_neg hs
  have hev : ∀ᶠ k : ℕ in atTop, ‖u (-k)‖ * (1 : ℝ) ^ (-(k : ℤ)) = 0 := by
    refine n54_f_zero_of_growth hβ (fun k ↦ by positivity)
      (r := fun k ↦ (1 - ‖q‖⁻¹) ^ 2 * ‖q‖ ^ k / (2 * ‖q‖)) ?_ ?_
    · refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
      have h := hrec (-(k : ℤ)) (by omega)
      rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      simp only [one_zpow, mul_one]
      set P := q ^ (-(k : ℤ))
      have hP : ‖P‖ = (‖q‖ ^ k)⁻¹ := by simp [P]
      have hqk : 1 ≤ ‖q‖ ^ k := one_le_pow₀ hq.le
      have hqk' : ‖q‖ ≤ ‖q‖ ^ k := by simpa using pow_le_pow_right₀ hq.le hk
      have hPle : ‖P‖ ≤ ‖q‖⁻¹ := by rw [hP]; exact inv_anti₀ hq1 hqk'
      have hn := congrArg norm h
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul] at hn
      -- lower bounds for the factors
      have f1 : 1 - ‖q‖⁻¹ ≤ ‖1 + P‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-P)
        rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
      have f2 : 1 - ‖q‖⁻¹ ≤ ‖P * P * q - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (P * P * q)
        rw [norm_one, norm_sub_rev] at this
        have : ‖P * P * q‖ ≤ ‖q‖⁻¹ := by
          rw [norm_mul, norm_mul]
          have : ‖P‖ * ‖P‖ * ‖q‖ ≤ ‖q‖⁻¹ * ‖q‖⁻¹ * ‖q‖ := by gcongr
          rwa [show ‖q‖⁻¹ * ‖q‖⁻¹ * ‖q‖ = ‖q‖⁻¹ by field_simp] at this
        linarith
      have f3 : ‖1 - P‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]
        have : ‖P‖ ≤ 1 := hPle.trans (inv_le_one_of_one_le₀ hq.le)
        linarith
      have hc : 0 ≤ 1 - ‖q‖⁻¹ := by
        have := inv_le_one_of_one_le₀ hq.le; linarith
      set A := ‖u (-((k + 1 : ℕ) : ℤ))‖
      set B := ‖u (-(k : ℤ))‖
      -- `B·(1 − 1/|q|)² ≤ |q|·|P|·2·A`
      have key : B * (1 - ‖q‖⁻¹) ^ 2 ≤ ‖q‖ * ‖P‖ * 2 * A := by
        have e1 : B * (1 - ‖q‖⁻¹) ^ 2 ≤ B * ‖1 + P‖ * ‖P * P * q - 1‖ := by
          rw [mul_assoc]; gcongr
          calc (1 - ‖q‖⁻¹) ^ 2 = (1 - ‖q‖⁻¹) * (1 - ‖q‖⁻¹) := by ring
            _ ≤ ‖1 + P‖ * ‖P * P * q - 1‖ := by gcongr
        rw [hn] at e1
        calc B * (1 - ‖q‖⁻¹) ^ 2 ≤ ‖q‖ * ‖P‖ * ‖1 - P‖ * A := e1
          _ ≤ ‖q‖ * ‖P‖ * 2 * A := by gcongr
      rw [hP] at key
      have hqk0 : 0 < ‖q‖ ^ k := by positivity
      calc (1 - ‖q‖⁻¹) ^ 2 * ‖q‖ ^ k / (2 * ‖q‖) * B
          = B * (1 - ‖q‖⁻¹) ^ 2 * (‖q‖ ^ k / (2 * ‖q‖)) := by ring
        _ ≤ ‖q‖ * (‖q‖ ^ k)⁻¹ * 2 * A * (‖q‖ ^ k / (2 * ‖q‖)) := by gcongr
        _ = A := by field_simp
    · have hc : 0 < (1 - ‖q‖⁻¹) ^ 2 := by
        have := inv_lt_one_of_one_lt₀ hq; nlinarith
      exact (Filter.Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 2 * ‖q‖)
        ((n54_f_tendsto_pow hq).const_mul_atTop hc)).congr fun k ↦ by ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hz : ∀ k ≥ N, u (-k) = 0 := fun k hk ↦ by simpa using hN k hk
  have hup : ∀ j m, m + j ≥ N → 1 ≤ m → u (-m) = 0 := by
    intro j
    induction j with
    | zero => intro m hm _; exact hz m (by omega)
    | succ j ih =>
      intro m hm h1
      have h2 := hrec (-(m : ℤ)) (by omega)
      rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
        ih (m + 1) (by omega) (by omega), mul_zero, mul_assoc] at h2
      exact (mul_eq_zero.1 h2).resolve_right (hden _ (by omega))
  intro n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hp m
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simpa using h0
    · exact hup N m (by omega) hm

/-- **Lemma U** of v31. Let `|q| > 1`. Let `𝐕(z) = [1, v; 0, V]` (`v` a row of length 2, `V` a
`2 × 2` matrix) have entries holomorphic on `ℂ \ {0}`, and let `𝐀(z)·𝐕(zq) = 𝐕(z)·𝐀(z)`. Then
`𝐕 = 1`.

Scope: Mathlib has no Laurent expansion on `ℂ \ {0}`; "holomorphic on `ℂ \ {0}`" is replaced by:
every entry is an everywhere absolutely convergent Laurent series `Σ_{n∈ℤ} cᵢⱼ(n)zⁿ` on
`ℂ \ {0}` (`Σ‖cᵢⱼ(n)‖rⁿ < ∞` for all `r > 0`), which is what Laurent's theorem gives. The
equation is required for `z ≠ 0` (only `|z| = 1` is used).
[formalises: v31 Lemma U] -/
theorem n54_f_lemmaU {q : ℂ} (hq : 1 < ‖q‖) (V : ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (c : Fin 3 → Fin 3 → ℤ → ℂ) (hc : ∀ i j, ∀ r : ℝ, 0 < r → Summable fun n ↦ ‖c i j n‖ * r ^ n)
    (hV : ∀ z : ℂ, z ≠ 0 → ∀ i j, V z i j = n54_f_L (c i j) z)
    (h00 : ∀ z : ℂ, z ≠ 0 → V z 0 0 = 1) (h10 : ∀ z : ℂ, z ≠ 0 → V z 1 0 = 0)
    (h20 : ∀ z : ℂ, z ≠ 0 → V z 2 0 = 0)
    (heq : ∀ z : ℂ, z ≠ 0 → n54_f_A q z * V (z * q) = V z * n54_f_A q z) :
    ∀ z : ℂ, z ≠ 0 → V z = 1 := by
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq; linarith
  have hq1 : q ≠ 1 := fun h ↦ by rw [h, norm_one] at hq; exact lt_irrefl _ hq
  have hone : ∀ r : ℝ, 0 < r → Summable fun n ↦ ‖n54_f_one n‖ * r ^ n :=
    fun r _ ↦ n54_f_summable_one r
  -- the six entry equations, multiplied out, on `|z| = 1`
  have ent : ∀ z : ℂ, ‖z‖ = 1 →
      n54_f_L (c 2 1) (z * q) - q ^ 2 * (z * n54_f_L (c 1 2) z) = 0 ∧
      n54_f_L (c 2 2) (z * q) - n54_f_L (c 1 1) z + q * (z * n54_f_L (c 1 2) z) = 0 ∧
      q * (z * n54_f_L (c 1 1) (z * q)) - z * n54_f_L (c 2 1) (z * q) -
        q * (z * n54_f_L (c 2 2) z) = 0 ∧
      q ^ 2 * (z * n54_f_L (c 1 2) (z * q)) - q * (z * n54_f_L (c 2 2) (z * q)) -
        n54_f_L (c 2 1) z + q * (z * n54_f_L (c 2 2) z) = 0 ∧
      q ^ 2 * (z * n54_f_L (c 0 1) (z * q)) - n54_f_L (c 2 1) (z * q) -
        q ^ 2 * (z * n54_f_L (c 0 2) z) = 0 ∧
      q ^ 2 * (z * n54_f_L (c 0 2) (z * q)) - n54_f_L (c 2 2) (z * q) + n54_f_L n54_f_one z -
        n54_f_L (c 0 1) z + q * (z * n54_f_L (c 0 2) z) = 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hzq : z * q ≠ 0 := mul_ne_zero hz0 hq0
    have hL1 : n54_f_L n54_f_one z = 1 := n54_f_L_single 1 z
    have E := heq z hz0
    have E11 := congrFun (congrFun E 1) 1
    have E12 := congrFun (congrFun E 1) 2
    have E21 := congrFun (congrFun E 2) 1
    have E22 := congrFun (congrFun E 2) 2
    have E01 := congrFun (congrFun E 0) 1
    have E02 := congrFun (congrFun E 0) 2
    simp only [n54_f_A, Matrix.mul_apply, Fin.sum_univ_three] at E11 E12 E21 E22 E01 E02
    simp at E11 E12 E21 E22 E01 E02
    rw [h10 z hz0] at E12
    rw [h20 z hz0] at E22
    rw [h00 z hz0] at E02
    simp only [hV z hz0, hV (z * q) hzq] at E11 E12 E21 E22 E01 E02
    rw [hL1]
    field_simp at E11 E12 E21 E22 E01 E02
    simp only [show q * z = z * q from mul_comm q z] at E11 E12 E21 E22 E01 E02
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination E11
    · linear_combination E12
    · linear_combination z * E21
    · linear_combination E22
    · linear_combination E01
    · linear_combination E02
  have hw : ∀ {m : ℕ} (w : Fin m → ℂ), (∀ t, w t = 1 ∨ w t = q) → ∀ t, w t ≠ 0 :=
    fun w h t ↦ by rcases h t with h | h <;> rw [h] <;> simp [hq0]
  -- the coefficient equations
  have C1 : ∀ n, c 2 1 n * q ^ n - q ^ 2 * c 1 2 (n - 1) = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![1, -q ^ 2] ![0, 1] ![q, 1] ![c 2 1, c 1 2]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).1) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C2 : ∀ n, c 2 2 n * q ^ n - c 1 1 n + q * c 1 2 (n - 1) = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![1, -1, q] ![0, 0, 1] ![q, 1, 1] ![c 2 2, c 1 1, c 1 2]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.1) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C3 : ∀ n, q * (c 1 1 n * q ^ n) - c 2 1 n * q ^ n - q * c 2 2 n = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![q, -1, -q] ![1, 1, 1] ![q, q, 1] ![c 1 1, c 2 1, c 2 2]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.1) (n + 1)
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C4 : ∀ n, q ^ 2 * (c 1 2 n * q ^ n) - q * (c 2 2 n * q ^ n) - c 2 1 (n + 1) +
      q * c 2 2 n = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![q ^ 2, -q, -1, q] ![1, 1, 0, 1] ![q, q, 1, 1]
      ![c 1 2, c 2 2, c 2 1, c 2 2]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.2.1) (n + 1)
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C5 : ∀ n, q ^ 2 * (c 0 1 n * q ^ n) - c 2 1 (n + 1) * q ^ (n + 1) - q ^ 2 * c 0 2 n = 0 :=
    fun n ↦ by
    have := n54_f_coeff_eq ![q ^ 2, -1, -q ^ 2] ![1, 0, 1] ![q, q, 1] ![c 0 1, c 2 1, c 0 2]
      (hw _ fun t ↦ by fin_cases t <;> simp) (fun t ↦ by fin_cases t <;> exact hc _ _)
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.2.2.1) (n + 1)
    simp [Fin.sum_univ_succ] at this; linear_combination this
  have C6 : ∀ n, q ^ 2 * (c 0 2 (n - 1) * q ^ (n - 1)) - c 2 2 n * q ^ n + n54_f_one n -
      c 0 1 n + q * c 0 2 (n - 1) = 0 := fun n ↦ by
    have := n54_f_coeff_eq ![q ^ 2, -1, 1, -1, q] ![1, 0, 0, 0, 1] ![q, q, 1, 1, 1]
      ![c 0 2, c 2 2, n54_f_one, c 0 1, c 0 2]
      (hw _ fun t ↦ by fin_cases t <;> simp)
      (fun t ↦ by fin_cases t; exacts [hc 0 2, hc 2 2, hone, hc 0 1, hc 0 2])
      (fun z hz ↦ by simp [Fin.sum_univ_succ]; linear_combination (ent z hz).2.2.2.2.2) n
    simp [Fin.sum_univ_succ] at this; linear_combination this
  -- the block
  have hP0 : ∀ n : ℤ, q ^ n ≠ 0 := fun n ↦ zpow_ne_zero n hq0
  have hr1 : ∀ n, c 2 1 (n + 1) * q ^ n = q * c 1 2 n := fun n ↦ by
    have h := C1 (n + 1)
    rw [zpow_add_one₀ hq0, add_sub_cancel_right] at h
    have : q * (c 2 1 (n + 1) * q ^ n - q * c 1 2 n) = 0 := by linear_combination h
    linear_combination (mul_eq_zero.1 this).resolve_left hq0
  have hs : ∀ n, c 2 2 n = c 1 1 n * q ^ n - q * c 1 2 (n - 1) := fun n ↦ by
    have : q * (c 2 2 n - (c 1 1 n * q ^ n - q * c 1 2 (n - 1))) = 0 := by
      linear_combination -C3 n - C1 n
    linear_combination (mul_eq_zero.1 this).resolve_left hq0
  have he : ∀ n, c 1 2 n * (q * (q ^ n) ^ 2 - 1) = c 2 2 n * q ^ n * (q ^ n - 1) := fun n ↦ by
    have : q * (c 1 2 n * (q * (q ^ n) ^ 2 - 1) - c 2 2 n * q ^ n * (q ^ n - 1)) = 0 := by
      linear_combination q ^ n * C4 n + hr1 n
    linear_combination (mul_eq_zero.1 this).resolve_left hq0
  have hg : ∀ n, n ≠ 0 → c 1 1 n * (q ^ n + 1) = q * c 1 2 (n - 1) := fun n hn ↦ by
    have hP1 : q ^ n - 1 ≠ 0 :=
      sub_ne_zero.2 (n54_f_ne_one_of_norm (n54_f_norm_zpow_ne_one hq hn))
    have : (q ^ n - 1) * (c 1 1 n * (q ^ n + 1) - q * c 1 2 (n - 1)) = 0 := by
      linear_combination C2 n - q ^ n * hs n
    linear_combination (mul_eq_zero.1 this).resolve_left hP1
  have hu : ∀ n, c 1 2 n = 0 := by
    refine n54_f_U_u hq (fun n hn ↦ ?_) ?_ (hc 1 2 1 one_pos)
    · linear_combination (1 + q ^ n) * he n + q ^ n * (q ^ n - 1) * (1 + q ^ n) * hs n +
        q ^ n * (q ^ n - 1) * q ^ n * hg n hn
    · have h := he 0
      simp only [zpow_zero, one_pow, mul_one, sub_self, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hq1)
  have hr : ∀ n, c 2 1 n = 0 := fun n ↦ by
    have h := C1 n
    rw [hu, mul_zero, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (hP0 n)
  have hg0 : ∀ n, n ≠ 0 → c 1 1 n = 0 := fun n hn ↦ by
    have h := hg n hn
    rw [hu, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (by
      rw [add_comm]; exact n54_f_ne_neg_one_of_norm (n54_f_norm_zpow_ne_one hq hn))
  have hs0 : ∀ n, c 2 2 n = if n = 0 then c 1 1 0 else 0 := fun n ↦ by
    rw [hs, hu, mul_zero, sub_zero]
    split_ifs with h
    · subst h; simp
    · rw [hg0 n h, zero_mul]
  -- the row
  have hv2 : ∀ n, c 0 2 n = c 0 1 n * q ^ n := fun n ↦ by
    have h := C5 n
    rw [hr, zero_mul, sub_zero] at h
    have : q ^ 2 * (c 0 2 n - c 0 1 n * q ^ n) = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hq0)
  have hv1 := n54_f_U0_coeff (c := 1 - c 1 1 0) hq one_pos (a := c 0 1) (fun n ↦ ?_)
    (hc 0 1 1 one_pos)
  · obtain ⟨hg1, hv1⟩ := hv1
    intro z hz0
    have e1 : c 1 1 = fun n ↦ if n = 0 then 1 else 0 := by
      funext n; split_ifs with h
      · subst h; linear_combination -hg1
      · exact hg0 n h
    have e2 : c 2 2 = fun n ↦ if n = 0 then 1 else 0 := by
      funext n; rw [hs0]; split_ifs with h
      · linear_combination -hg1
      · rfl
    have ez : ∀ a : ℤ → ℂ, (∀ n, a n = 0) → n54_f_L a z = 0 := fun a ha ↦ by
      simp [n54_f_L, ha]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00 z hz0
    · simpa [hV z hz0] using ez _ hv1
    · simpa [hV z hz0] using ez _ fun n ↦ by rw [hv2, hv1, zero_mul]
    · simpa using h10 z hz0
    · simpa [hV z hz0, e1] using n54_f_L_single 1 z
    · simpa [hV z hz0] using ez _ hu
    · simpa using h20 z hz0
    · simpa [hV z hz0] using ez _ hr
    · simpa [hV z hz0, e2] using n54_f_L_single 1 z
  · have h := C6 n
    rw [hv2, hs0] at h
    have e1 : q * q ^ (n - 1) = q ^ n := by rw [zpow_sub_one₀ hq0]; field_simp
    have e3 : (if n = 0 then c 1 1 0 else 0) * q ^ n = if n = 0 then c 1 1 0 else 0 := by
      split_ifs with h' <;> simp [h']
    have e4 : n54_f_one n - (if n = 0 then c 1 1 0 else 0) = if n = 0 then 1 - c 1 1 0 else 0 := by
      unfold n54_f_one; split_ifs <;> ring
    rw [e3] at h
    linear_combination -h + (q * q ^ (n - 1) + q ^ n) * c 0 1 (n - 1) * e1 + c 0 1 (n - 1) * e1 +
      e4
