module

public import MockTheta.N67ABound
import Mathlib.Tactic

/-!
# v17 Proposition 2, Corollary R, Theorem 4, v15 Lemma 3′ and Theorem 2 on `−210° ≤ arg t ≤ 10°`

Notation of `MockTheta.N62SDefs`, `MockTheta.N67APsi`: `t = −2πix`, `P = n33_P x`,
`J(u) = n29_FJ δ x u`, `H = n67_a_H x`, `H₀ = n67_a_H0 x` (with `1/Φ_b = n34_e_iPhi x` on the cut
plane: the product formulas for `Im x ≠ 0`, Faddeev's integral for `x > 0`), `τₙ`, `τ⁰ₙ`,
`ãₖ = n62_s_a k`, `ã⁰ₖ = n62_s_a0 k`, `ν = n62_s_nu`. The sector of the text,
`𝕊 = {−210° ≤ arg t ≤ 10°, 0 < |t| ≤ t₀}` with `t₀ = 0.01`, is
`n67_a_S = {0 < |x| ≤ 1/(200π), −120° ≤ arg x ≤ 100°}`; it is the union of the cone
`|arg x| ≤ 60°` (`N62.n62_s_cone`, v16 §4) and the wedge `n67_a_W` (product formulas).

* `n67_a_corR_gen`, `n67_a_corR0_gen`, `n67_a_thm4_gen`: Corollary R and Theorem 4 from the
  uniform bound, for `Im x ≠ 0` (the analogues of `N62.n62_s_corR_gen` etc.);
* `n67_a_prop2_whole` (v17 Proposition 2), `n67_a_lemma3` (v15 Lemma 3′), `n67_a_corR`
  (v17 Corollary R), `n67_a_thm4` (v17 Theorem 4), `n67_a_thm2` (v15 Theorem 2).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Nat

noncomputable section

namespace MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N49
  MockTheta.N62 MockTheta.N66 QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-! ### Corollary R and Theorem 4 from the uniform bound, `Im x ≠ 0` -/

lemma n67_a_norm_w_div (h : n67_a_adm x δ) (r : ℝ) :
    ‖((2 * π * ‖x‖ * r : ℝ) : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I)‖ / ‖n62_s_t x‖ =
      |r| := by
  have hx := norm_pos_iff.2 (n67_a_x_ne h)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    n62_s_norm_t, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * ‖x‖)]
  field_simp

/-- The integral bound shared by the two versions of Corollary R. -/
lemma n67_a_int_bound (h : n67_a_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1 / 25)
    {G : ℂ → ℂ} {C κ : ℝ} (hκ : n43_L / 25 < κ)
    (hG : ∀ r : ℝ, ‖G (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) :
    ‖∫ r : ℝ, G (r * n62_s_eg x δ) * n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
        n62_s_eg x δ‖ ≤ 2 * C / (κ - n43_L / 25) * Real.exp (-(n62_s_nu * N)) := by
  have ht : n62_s_t x ≠ 0 := n62_s_t_ne (n67_a_x_ne h)
  set a := κ - n43_L / 25
  have ha : 0 < a := by simp only [a]; linarith
  have hD : ∀ r : ℝ, ‖n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N‖ ≤
      Real.exp (-(n62_s_nu * N) + n43_L * (1 / 25) * |r|) := fun r ↦ by
    have := n43_corG ht hN (α := arg x / 2 - δ) (ρ := 2 * π * ‖x‖ * r) h.2.2.2.2
    rw [n67_a_norm_w_div h] at this
    rw [n62_s_w_polar]
    convert this using 2; unfold n62_s_nu; ring
  have hint : Integrable (fun r : ℝ ↦ C * Real.exp (-(n62_s_nu * N)) * Real.exp (-(a * |r|))) :=
    (integrable_exp_neg_mul_abs ha).const_mul _
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hG 0)
    simpa using this
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun r ↦ ?_)).trans ?_
  · have he : ‖n62_s_eg x δ‖ = 1 := by
      rw [n62_s_eg, show -((n62_s_gam x δ : ℂ) * I) = ((-(n62_s_gam x δ) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, he, mul_one]
    calc _ ≤ C * Real.exp (-(κ * |r|)) * Real.exp (-(n62_s_nu * N) + n43_L * (1 / 25) * |r|) :=
          mul_le_mul (hG r) (hD r) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]; congr 2
          simp only [a]; ring
  · rw [integral_const_mul, integral_exp_neg_mul_abs ha]
    apply le_of_eq; field_simp

/-! ### Corollary R and Theorem 4 from the uniform bound -/

/-- **Corollary R, `ψ₁*`, from the uniform bound** `|H| ≤ C·e^{−κ|s|}` on `Γ` (`κ > L·c₁`):
for `N|t| ≤ c₁`, `|P·J − Σ_{n<N} (−1)ⁿτₙ| ≤ e^{|t|/8}·(2C/(κ − L·c₁))·e^{−νN}`. -/
theorem n67_a_corR_gen (h : n67_a_adm x δ) {C κ : ℝ} (hκ : n43_L / 25 < κ)
    (hH : ∀ r : ℝ, ‖n67_a_H x (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) {N : ℕ}
    (hN : N * ‖n62_s_t x‖ ≤ 1 / 25) :
    ‖n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) -
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x)‖ ≤
      Real.exp (‖n62_s_t x‖ / 8) * (2 * C / (κ - n43_L / 25)) *
        Real.exp (-(n62_s_nu * N)) := by
  rw [n67_a_prop2 h (by linarith), add_sub_cancel_left, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, mul_assoc]
  refine mul_le_mul ((n62_s_norm_exp_le _).trans (Real.exp_le_exp.2 (by
    rw [norm_div, Complex.norm_ofNat]))) (n67_a_int_bound h hN hκ hH) (norm_nonneg _)
    (Real.exp_pos _).le

/-- **Corollary R, `ψ₀*`, from the uniform bound** (`|t| ≤ 1/100`, `κ > L·c₁ + 1/100`):
`|P·q^{1/2}·J(b + 1/(2b)) − Σ_{n<N} (−1)ⁿτ⁰ₙ| ≤ e^{5|t|/8 + c₁}·(2C/(κ − 1/100 − L·c₁))·e^{−νN}`. -/
theorem n67_a_corR0_gen (h : n67_a_adm x δ) (ht : ‖n62_s_t x‖ ≤ 1 / 100) {C κ : ℝ}
    (hκ : n43_L / 25 + 1 / 100 < κ)
    (hH : ∀ r : ℝ, ‖n67_a_H x (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) {N : ℕ}
    (hN : N * ‖n62_s_t x‖ ≤ 1 / 25) :
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
      Real.exp (5 * ‖n62_s_t x‖ / 8 + 1 / 25) * (2 * C / (κ - 1 / 100 - n43_L / 25)) *
        Real.exp (-(n62_s_nu * N)) := by
  have hH0 : ∀ r : ℝ, ‖n67_a_H0 x (r * n62_s_eg x δ)‖ ≤
      C * Real.exp (-((κ - 1 / 100) * |r|)) := fun r ↦ by
    rw [n67_a_H0, norm_mul]
    have h1 : ‖cexp (I * n62_s_t x * (r * n62_s_eg x δ))‖ ≤ Real.exp (1 / 100 * |r|) := by
      refine (n62_s_norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        n62_s_eg, show -((n62_s_gam x δ : ℂ) * I) = ((-(n62_s_gam x δ) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg r)
    calc _ ≤ C * Real.exp (-(κ * |r|)) * Real.exp (1 / 100 * |r|) :=
          mul_le_mul (hH r) h1 (norm_nonneg _) (by
            have := (norm_nonneg _).trans (hH 0); simp at this; positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [n67_a_prop2_zero h (by linarith), add_sub_cancel_left, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have e1 : ‖cexp (n62_s_t x / 8 - n62_s_t x / 2)‖ * ‖cexp (n62_s_t x * N)‖ ≤
      Real.exp (5 * ‖n62_s_t x‖ / 8 + 1 / 25) := by
    refine (mul_le_mul (n62_s_norm_exp_le _) (n62_s_norm_exp_le _) (norm_nonneg _)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have a1 : ‖n62_s_t x / 8 - n62_s_t x / 2‖ ≤ 5 * ‖n62_s_t x‖ / 8 := by
      calc _ ≤ ‖n62_s_t x / 8‖ + ‖n62_s_t x / 2‖ := norm_sub_le _ _
        _ = 5 * ‖n62_s_t x‖ / 8 := by
          rw [norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; ring
    have a2 : ‖n62_s_t x * N‖ ≤ 1 / 25 := by
      rw [norm_mul, Complex.norm_natCast]; linarith
    linarith
  have hκ' : n43_L / 25 < κ - 1 / 100 := by linarith
  have hb := n67_a_int_bound h hN hκ' hH0
  rw [show κ - 1 / 100 - n43_L / 25 = κ - 1 / 100 - n43_L / 25 from rfl] at hb ⊢
  calc _ ≤ Real.exp (5 * ‖n62_s_t x‖ / 8 + 1 / 25) *
        (2 * C / (κ - 1 / 100 - n43_L / 25) * Real.exp (-(n62_s_nu * N))) :=
        mul_le_mul e1 hb (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **Theorem 4 from the uniform bound**: if `n67_a_UB S δ C κ` with `κ > L·c₁ + 1/100` and every
`x ∈ S` satisfies `n67_a_adm x δ` and `|t| ≤ 1/100`, then there is `A` with
`|P·J − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240|t|)ᴷ` for all `x ∈ S`, `K ≥ 0`, for both versions. -/
theorem n67_a_thm4_gen {S : Set ℂ} {C κ : ℝ} (hS : ∀ x ∈ S, n67_a_adm x δ ∧
    ‖n62_s_t x‖ ≤ 1 / 100) (hκ : n43_L / 25 + 1 / 100 < κ) (hUB : n67_a_UB S δ C κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ S, ∀ K : ℕ,
      ‖n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) -
          ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤
        A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
      ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) -
          ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
        A * K ! * (240 * ‖n62_s_t x‖) ^ K := by
  rcases S.eq_empty_or_nonempty with hE | ⟨x₁, hx₁⟩
  · exact ⟨0, le_rfl, fun _ hx ↦ by simp [hE] at hx⟩
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hUB x₁ hx₁ 0); simpa using this
  have hκ1 : n43_L / 25 < κ := by linarith
  set C₂ := Real.exp (1 / 800) * (2 * C / (κ - n43_L / 25))
  set C₃ := Real.exp (5 / 800 + 1 / 25) * (2 * C / (κ - 1 / 100 - n43_L / 25))
  have hC₂ : 0 ≤ C₂ := mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  have hC₃ : 0 ≤ C₃ := mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  obtain ⟨A₁, hA₁, hf⟩ := n62_s_fact C₂ hC₂
  obtain ⟨A₂, hA₂, hf0⟩ := n62_s_fact0 C₃ hC₃
  refine ⟨max A₁ A₂, le_max_of_le_left hA₁, fun x hx K ↦ ?_⟩
  obtain ⟨h, ht⟩ := hS x hx
  have ht0 : n62_s_t x ≠ 0 := n62_s_t_ne (n67_a_x_ne h)
  have hN := n62_s_floor_N ht0
  have hfac : 0 ≤ (K ! : ℝ) * (240 * ‖n62_s_t x‖) ^ K := by positivity
  constructor
  · refine (hf (n62_s_t x) _ ht0 ht ?_ K).trans ?_
    · refine (n67_a_corR_gen h hκ1 (hUB x hx) hN).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
      exact Real.exp_le_exp.2 (by linarith)
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfac
  · refine (hf0 (n62_s_t x) _ ht0 ht ?_ K).trans ?_
    · refine (n67_a_corR0_gen h ht hκ (hUB x hx) hN).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
      exact Real.exp_le_exp.2 (by linarith)
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hfac


/-! ### The wedge -/

/-- The uniform bound on the wedge `n67_a_W`. -/
lemma n67_a_UB_W : n67_a_UB n67_a_W (π / 18) n67_a_CW (37 / 200) := fun _ hx r ↦ n67_a_bound_W hx r

/-- Corollary R on the wedge `n67_a_W`. -/
lemma n67_a_corR_W : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ n67_a_W, ∀ N : ℕ,
    N * ‖n62_s_t x‖ ≤ 1 / 25 →
      ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) ∧
      ‖n33_P x * QSeries.Modular.qOf (x / 2) *
            n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) := by
  set C := n67_a_CW
  have hC : 0 ≤ C :=
    mul_nonneg (inv_nonneg.2 (n66_c_pos (by norm_num)).le) (Real.exp_pos _).le
  have hκ := n62_s_kappa_gt
  set C₂ := Real.exp (5 / 800 + 1 / 25) * (2 * C / (37 / 200 - 1 / 100 - n43_L / 25)) +
    Real.exp (1 / 800) * (2 * C / (37 / 200 - n43_L / 25))
  have h1 : 0 ≤ Real.exp (5 / 800 + 1 / 25) * (2 * C / (37 / 200 - 1 / 100 - n43_L / 25)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  have h2 : 0 ≤ Real.exp (1 / 800) * (2 * C / (37 / 200 - n43_L / 25)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  refine ⟨C₂, add_nonneg h1 h2, fun x hx N hN ↦ ?_⟩
  obtain ⟨h, ht⟩ := n67_a_W_adm hx
  have hE := (Real.exp_pos (-(n62_s_nu * N))).le
  constructor
  · refine (n67_a_corR_gen h (by linarith) (n67_a_UB_W x hx) hN).trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    refine le_trans ?_ (le_add_of_nonneg_left h1)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
    exact Real.exp_le_exp.2 (by linarith)
  · refine (n67_a_corR0_gen h ht hκ (n67_a_UB_W x hx) hN).trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    refine le_trans ?_ (le_add_of_nonneg_right h2)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
    exact Real.exp_le_exp.2 (by linarith)

/-- Theorem 4 on the wedge `n67_a_W`. -/
lemma n67_a_thm4_W : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ n67_a_W, ∀ K : ℕ,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K :=
  n67_a_thm4_gen (fun _ hx ↦ n67_a_W_adm hx) n62_s_kappa_gt n67_a_UB_W

/-! ### The sector `−210° ≤ arg t ≤ 10°` -/

/-- The sector `𝕊`: `0 < |x| ≤ 1/(200π)`, `−120° ≤ arg x ≤ 100°` (`0 < |t| ≤ 0.01`,
`−210° ≤ arg t ≤ 10°`). -/
def n67_a_S : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ 1 / (200 * π) ∧ -(2 * π / 3) ≤ arg x ∧ arg x ≤ 5 * π / 9}

/-- `|sin θ| ≥ ½` for `π/3 < |θ| ≤ 2π/3`. -/
lemma n67_a_abs_sin_ge {θ : ℝ} (h1 : π / 3 < |θ|) (h2 : |θ| ≤ 2 * π / 3) :
    1 / 2 ≤ |Real.sin θ| := by
  have hpi := Real.pi_pos
  have key : 1 / 2 ≤ Real.sin |θ| := by
    rcases le_total |θ| (π / 2) with h | h
    · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := |θ|)
        (by linarith) h (by linarith)
      rwa [Real.sin_pi_div_six] at this
    · rw [← Real.sin_pi_sub]
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π - |θ|)
        (by linarith) (by linarith) (by linarith)
      rwa [Real.sin_pi_div_six] at this
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at key; exact key.trans (le_abs_self _)
  · rw [abs_of_nonpos h, Real.sin_neg] at key; exact key.trans (neg_le_abs _)

lemma n67_a_S_split (hx : x ∈ n67_a_S) : x ∈ n62_s_cone ∨ x ∈ n67_a_W := by
  obtain ⟨hx0, hxn, h1, h2⟩ := hx
  by_cases h : |arg x| ≤ π / 3
  · exact Or.inl ⟨hx0, hxn, h⟩
  · right
    push Not at h
    have hpi := Real.pi_pos
    have hs := n67_a_abs_sin_ge h (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨hx0, hxn, ?_, h1, h2⟩
    have him : |x.im| = ‖x‖ * |Real.sin (arg x)| := by
      rw [← Complex.norm_mul_sin_arg, abs_mul, abs_norm]
    rw [him]; nlinarith [norm_nonneg x]

/-- On the contour `H` (with `1/Φ_b = n34_e_iPhi`) is the integrand `N62.n62_s_H` (with Faddeev's
continuation `Ψ`) wherever the latter is defined (`Re x > 0`, `Re(1/x) > ½`). -/
lemma n67_a_H_eq (h : n62_s_adm x δ) (r : ℝ) :
    n67_a_H x (r * n62_s_eg x δ) = n62_s_H x (r * n62_s_eg x δ) := by
  have hy : z9_b x * (r * n62_s_eg x δ) = ((‖z9_b x‖ * r : ℝ) : ℂ) * cexp (-(δ * I)) := by
    rw [show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring, n62_s_b_eg h]
    push_cast; ring
  have hg := n29_good_line h.1 h.2.2.2.1 (n62_s_dadm h) (‖z9_b x‖ * r)
  rw [← hy] at hg
  unfold n67_a_H n62_s_H n62_s_Psi
  rw [n34_e_iPhi_eq_Psi h.1 (c := 1 / 2) (by norm_num) (by norm_num) h.2.1 hg]

lemma n67_a_H0_eq (h : n62_s_adm x δ) (r : ℝ) :
    n67_a_H0 x (r * n62_s_eg x δ) = n62_s_H0 x (r * n62_s_eg x δ) := by
  rw [n67_a_H0, n62_s_H0, n67_a_H_eq h]

/-- The constant of the uniform bound on `𝕊`. -/
def n67_a_CU : ℝ := max (Real.exp 1 * (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π))) n67_a_CW

lemma n67_a_CU_pos : 0 < n67_a_CU := lt_max_of_lt_left (by positivity)

/-- The uniform bound on `𝕊`. -/
theorem n67_a_UB_S : n67_a_UB n67_a_S (π / 18) n67_a_CU (37 / 200) := by
  intro x hx r
  rcases n67_a_S_split hx with h | h
  · have e := n67_a_H_eq (n62_s_cone_adm h).1 r
    rw [n62_s_eg] at e
    rw [e]
    exact (n62_s_cone_UB x h r).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (n67_a_bound_W h r).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-! ### The tagged results -/

/-- **v17 Proposition 2 (the shift identity)** on the whole cut plane, both versions: for
`x ∈ ℂ \ (−∞, 0]`, `|x| ≤ ¼`, an admissible contour angle `δ` with `|α| ≤ 70°` and `N|t| ≤ 1`,
`P·J(1/(2b)) = Σ_{n<N} (−1)ⁿτₙ(t) + (−1)^N·e^{t/8}·∫_Γ H(s)·D_N(w) ds` and
`P·q^{1/2}·J(b + 1/(2b)) = Σ_{n<N} (−1)ⁿτ⁰ₙ(t) + (−1)^N·e^{t/8 − t/2}·q^{−N}·∫_Γ H₀(s)·D_N(w) ds`,
`Γ: s = r·e^{−iγ}`, `w = i·t·s`.

Scope: `x = b²` ranges over the cut plane (this contains the text's `𝕊`,
`−120° ≤ arg x ≤ 100°`, with `Re x ≤ 0`), `|x| ≤ ¼`, `J = n29_FJ δ x`, and `1/Φ_b` in `H` is
`n34_e_iPhi` (product formulas for `Im x ≠ 0`, as v15 §2.1 defines `Φ_b` for `Im x < 0`;
Faddeev's integral for `x > 0`). The text's hypothesis `(N − ½)|t|cos γ < π cos α` is
replaced by its special case `N|t| ≤ 1`.
[formalises: v17 Proposition 2 (N|t| ≤ 1)] -/
theorem n67_a_prop2_whole (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (hα : |arg x / 2 - δ| ≤ 7 * π / 18) {N : ℕ}
    (hN : N * ‖n62_s_t x‖ ≤ 1) :
    n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8) * ∫ r : ℝ, n67_a_H x (r * n62_s_eg x δ) *
          n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ ∧
    n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          ∫ r : ℝ, n67_a_H0 x (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  by_cases hi : x.im = 0
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hi h
    have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hinv : (1 / 2 : ℝ) < (x⁻¹).re := by
      have h1 : x.re ≤ 1 / 4 := (re_le_norm x).trans hx4
      rw [hxr, ← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hre]; linarith
    have h : n62_s_adm x δ := ⟨hre, hinv, hx4, hδ, hδ', hα⟩
    obtain ⟨e1, e2⟩ := n62_s_prop2_whole h hN
    refine ⟨e1.trans ?_, e2.trans ?_⟩
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      simp only; rw [n67_a_H_eq h]
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      simp only; rw [n67_a_H0_eq h]
  · have h : n67_a_adm x δ := ⟨hi, hx4, hδ, hδ', hα⟩
    exact ⟨n67_a_prop2 h hN, n67_a_prop2_zero h hN⟩

/-- **v15 Lemma 3′ (the uniform bound)** on the whole sector: there is `C` with
`|H(r·e^{−iγ})| ≤ C·e^{−0.185|r|}` for all `x ∈ 𝕊` and all real `r` (`γ = arg x/2 + 10°`,
`|s| = |r|`).

Scope: the setting is `𝕊 = n67_a_S` (`0 < |t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`), `δ = 10°`, `1/Φ_b`
by the product formulas off the real `x`-axis and Faddeev's integral on it (`n34_e_iPhi`); the
text's proof does not reach the wedge `|arg t + 90°| < ε` (v15 §4 item 1), which is covered here
by v16 §4 (`N62.n62_s_bound`). The intermediate bound `C·e^{ψ(ρ)/|t|}` appears in the proof
(`n67_a_left`, `n67_a_right`, `N62.n62_s_left`, `N62.n62_s_right`) and is not stated separately.
[formalises: v15 Lemma 3′ (the bound C·e^{−κ|s|} only)] -/
theorem n67_a_lemma3 : ∃ C : ℝ, 0 < C ∧ n67_a_UB n67_a_S (π / 18) C (37 / 200) :=
  ⟨n67_a_CU, n67_a_CU_pos, n67_a_UB_S⟩

/-- **v17 Corollary R** on the whole sector: there is `C₂` with
`|P·J − Σ_{n<N} (−1)ⁿτₙ(t)| ≤ C₂·e^{−νN}` and the same for `P·q^{1/2}·J(b + 1/(2b))` and `τ⁰ₙ`,
for all `x ∈ 𝕊` and all `N` with `N|t| ≤ c₁ = 0.04`.

Scope: `𝕊 = n67_a_S` (`t₀ = 0.01`, `−210° ≤ arg t ≤ 10°`), `δ = 10°`, `J = n29_FJ (π/18) x`
(for `Im x < 0` the kernel integral at the modulus `1/x`, which is the text's definition of
`P·J` there by Proposition 2); the uniform bound is proved (`n67_a_lemma3`), not assumed.
[formalises: v17 Corollary R] -/
theorem n67_a_corR : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ n67_a_S, ∀ N : ℕ,
    N * ‖n62_s_t x‖ ≤ 1 / 25 →
      ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) ∧
      ‖n33_P x * QSeries.Modular.qOf (x / 2) *
            n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) := by
  obtain ⟨C₁, hC₁, h1⟩ := n62_s_corR
  obtain ⟨C₃, hC₃, h3⟩ := n67_a_corR_W
  refine ⟨max C₁ C₃, le_max_of_le_left hC₁, fun x hx N hN ↦ ?_⟩
  have hE := (Real.exp_pos (-(n62_s_nu * N))).le
  rcases n67_a_S_split hx with h | h
  · obtain ⟨a, b⟩ := h1 x h N hN
    exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE),
      b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)⟩
  · obtain ⟨a, b⟩ := h3 x h N hN
    exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE),
      b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)⟩

/-- **v17 Theorem 4** on the whole sector: there is `A` such that for all `x ∈ 𝕊` and all
`K ≥ 0`, `|P·J − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240|t|)ᴷ`, for the `ψ₁*` and the `ψ₀*` integral.

Scope: `𝕊 = n67_a_S` (`t₀ = 0.01`, `−210° ≤ arg t ≤ 10°`, including `Re x ≤ 0`), `δ = 10°`,
`J = n29_FJ (π/18) x`. The coefficients are `ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (`n62_s_a`, `n62_s_a0`);
`N67ABorel.n67_a_thm4_whole` adds `ãₖ = aₖ` (the coefficients of `Φ` of v13). -/
theorem n67_a_thm4 : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ n67_a_S, ∀ K : ℕ,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K := by
  obtain ⟨A₁, hA₁, h1⟩ := n62_s_thm4
  obtain ⟨A₃, hA₃, h3⟩ := n67_a_thm4_W
  refine ⟨max A₁ A₃, le_max_of_le_left hA₁, fun x hx K ↦ ?_⟩
  have hF : 0 ≤ (K ! : ℝ) * (240 * ‖n62_s_t x‖) ^ K := by positivity
  rcases n67_a_S_split hx with h | h
  · obtain ⟨a, b⟩ := h1 x h K
    refine ⟨a.trans ?_, b.trans ?_⟩ <;> rw [mul_assoc, mul_assoc] <;>
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hF
  · obtain ⟨a, b⟩ := h3 x h K
    refine ⟨a.trans ?_, b.trans ?_⟩ <;> rw [mul_assoc, mul_assoc] <;>
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hF

/-- **v15 Theorem 2** on the whole sector: for every `K` there is `C` with
`|P·J − Σ_{k<K} aₖtᵏ| ≤ C·|t|ᴷ` for all `x ∈ 𝕊`, for `ψ₁*` and `ψ₀*`.

Scope: `𝕊 = n67_a_S` (`|t| ≤ t₀ = 0.01`, `−210° ≤ arg t ≤ 10°`), `δ = 10°`,
`J = n29_FJ (π/18) x`; the text's sector without the wedge `|arg t + 90°| < ε`, which is covered
here as well. The coefficients are `aₖ := ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (v17 §7 item 6), not those of
v13 (`N67ABorel.n67_a_thm2_whole` has those). A corollary of `n67_a_thm4`. -/
theorem n67_a_thm2 (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n67_a_S,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  obtain ⟨A, hA, hT⟩ := n67_a_thm4
  refine ⟨A * K ! * 240 ^ K, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hT x hx K
  rw [mul_pow] at h1 h2
  exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring))⟩

end MockTheta.N67
