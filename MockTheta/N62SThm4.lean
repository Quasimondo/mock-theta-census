module

public import MockTheta.N62SProp2
public import MockTheta.N62SBound
public import MockTheta.N62SFact
import Mathlib.Tactic

/-!
# v17 Corollary R and Theorem 4, and v16 Theorem 3, on the sector `|arg x| ≤ 60°`

Notation of `MockTheta.N62SDefs`, `MockTheta.N62SProp2`: `t = −2πix`, `P = n33_P x`,
`J(u) = n29_FJ δ x u`, `H`, `H₀` the integrands on `Γ: s = r·e^{−iγ}`, `γ = arg x/2 + δ`,
`τₙ`, `τ⁰ₙ` (Lemma T), `ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (`n62_s_a`, `n62_s_a0`), `ν = ln 2 − L·c₁`,
`c₁ = 1/25`, and the uniform bound `n62_s_UB S δ C κ`: `|H(r·e^{−iγ})| ≤ C·e^{−κ|r|}` on `Γ` for
`x ∈ S`.

**Interface for other sectors.** `n62_s_corR_gen`, `n62_s_thm4_gen` take the uniform bound as a
hypothesis on a set `S` of `x` with `n62_s_adm x δ` (`Re x > 0`, `Re(1/x) > ½`, `|x| ≤ ¼`,
admissible `δ`, `|α| ≤ 70°`) and `|t| ≤ 1/100`, with `κ > L/25 + 1/100`. The cone
`|arg x| ≤ 60°` is supplied by `N62SBound.n62_s_bound` (v16 §4); another file can extend the
sector (to `|arg x| < 90°`) by supplying `n62_s_UB` from v15 Lemma 3′.

* `n62_s_corR_gen`, `n62_s_corR0_gen`: Corollary R from the uniform bound;
* `n62_s_thm4_gen`: Theorem 4 from the uniform bound (both versions);
* `n62_s_cone`, `n62_s_cone_adm`, `n62_s_cone_UB`: the cone `0 < |x| ≤ 1/(200π)`,
  `|arg x| ≤ 60°` (`|t| ≤ 1/100`, `−150° ≤ arg t ≤ −30°`);
* `n62_s_prop2_whole` (tagged: Proposition 2), `n62_s_corR` (tagged: Corollary R),
  `n62_s_thm4` (tagged: Theorem 4), `n62_s_thm3` (tagged: v16 Theorem 3).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Nat

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N49 QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-! ### Constants -/

lemma n62_s_L_le : n43_L ≤ 15 / 4 := by
  have hs : (23 / 48 : ℝ) ≤ Real.sin (1 / 2) := by
    have := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num); norm_num at this; linarith
  have he : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : Real.exp (1 / 2) ≤ 5 / 3 := by nlinarith [Real.exp_pos (1 / 2)]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num; linarith
  have hc : (23 / 40 : ℝ) ≤ n43_c3 := by unfold n43_c3; nlinarith
  unfold n43_L
  have : 1 / n43_c3 ≤ 7 / 4 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma n62_s_kappa_gt : n43_L / 25 + 1 / 100 < 37 / 200 := by
  have := n62_s_L_le; linarith

lemma n62_s_norm_exp_le (z : ℂ) : ‖cexp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (Complex.re_le_norm z)

/-- `w = i·t·r·e^{−iγ} = (2π|x|r)·e^{iα}`, `‖w‖/‖t‖ = |r|`. -/
lemma n62_s_w_polar (x : ℂ) (δ r : ℝ) :
    I * n62_s_t x * (r * n62_s_eg x δ) =
      ((2 * π * ‖x‖ * r : ℝ) : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I) := by
  rw [n62_s_its, n62_s_eg, n62_s_w_eq]

lemma n62_s_norm_w_div (h : n62_s_adm x δ) (r : ℝ) :
    ‖((2 * π * ‖x‖ * r : ℝ) : ℂ) * cexp (((arg x / 2 - δ : ℝ) : ℂ) * I)‖ / ‖n62_s_t x‖ =
      |r| := by
  have hx := norm_pos_iff.2 (n62_s_x_ne h)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    n62_s_norm_t, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * ‖x‖)]
  field_simp

/-- The integral bound shared by the two versions of Corollary R. -/
lemma n62_s_int_bound (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1 / 25)
    {G : ℂ → ℂ} {C κ : ℝ} (hκ : n43_L / 25 < κ)
    (hG : ∀ r : ℝ, ‖G (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) :
    ‖∫ r : ℝ, G (r * n62_s_eg x δ) * n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N *
        n62_s_eg x δ‖ ≤ 2 * C / (κ - n43_L / 25) * Real.exp (-(n62_s_nu * N)) := by
  have ht : n62_s_t x ≠ 0 := n62_s_t_ne (n62_s_x_ne h)
  set a := κ - n43_L / 25
  have ha : 0 < a := by simp only [a]; linarith
  have hD : ∀ r : ℝ, ‖n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N‖ ≤
      Real.exp (-(n62_s_nu * N) + n43_L * (1 / 25) * |r|) := fun r ↦ by
    have := n43_corG ht hN (α := arg x / 2 - δ) (ρ := 2 * π * ‖x‖ * r) h.2.2.2.2.2
    rw [n62_s_norm_w_div h] at this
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
theorem n62_s_corR_gen (h : n62_s_adm x δ) {C κ : ℝ} (hκ : n43_L / 25 < κ)
    (hH : ∀ r : ℝ, ‖n62_s_H x (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) {N : ℕ}
    (hN : N * ‖n62_s_t x‖ ≤ 1 / 25) :
    ‖n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) -
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x)‖ ≤
      Real.exp (‖n62_s_t x‖ / 8) * (2 * C / (κ - n43_L / 25)) *
        Real.exp (-(n62_s_nu * N)) := by
  rw [n62_s_prop2 h (by linarith), add_sub_cancel_left, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, mul_assoc]
  refine mul_le_mul ((n62_s_norm_exp_le _).trans (Real.exp_le_exp.2 (by
    rw [norm_div, Complex.norm_ofNat]))) (n62_s_int_bound h hN hκ hH) (norm_nonneg _)
    (Real.exp_pos _).le

/-- **Corollary R, `ψ₀*`, from the uniform bound** (`|t| ≤ 1/100`, `κ > L·c₁ + 1/100`):
`|P·q^{1/2}·J(b + 1/(2b)) − Σ_{n<N} (−1)ⁿτ⁰ₙ| ≤ e^{5|t|/8 + c₁}·(2C/(κ − 1/100 − L·c₁))·e^{−νN}`. -/
theorem n62_s_corR0_gen (h : n62_s_adm x δ) (ht : ‖n62_s_t x‖ ≤ 1 / 100) {C κ : ℝ}
    (hκ : n43_L / 25 + 1 / 100 < κ)
    (hH : ∀ r : ℝ, ‖n62_s_H x (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) {N : ℕ}
    (hN : N * ‖n62_s_t x‖ ≤ 1 / 25) :
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
      Real.exp (5 * ‖n62_s_t x‖ / 8 + 1 / 25) * (2 * C / (κ - 1 / 100 - n43_L / 25)) *
        Real.exp (-(n62_s_nu * N)) := by
  have hH0 : ∀ r : ℝ, ‖n62_s_H0 x (r * n62_s_eg x δ)‖ ≤
      C * Real.exp (-((κ - 1 / 100) * |r|)) := fun r ↦ by
    rw [n62_s_H0, norm_mul]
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
  rw [n62_s_prop2_zero h (by linarith), add_sub_cancel_left, norm_mul, norm_mul, norm_mul,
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
  have hb := n62_s_int_bound h hN hκ' hH0
  rw [show κ - 1 / 100 - n43_L / 25 = κ - 1 / 100 - n43_L / 25 from rfl] at hb ⊢
  calc _ ≤ Real.exp (5 * ‖n62_s_t x‖ / 8 + 1 / 25) *
        (2 * C / (κ - 1 / 100 - n43_L / 25) * Real.exp (-(n62_s_nu * N))) :=
        mul_le_mul e1 hb (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

lemma n62_s_floor_N (ht0 : n62_s_t x ≠ 0) :
    (⌊1 / 25 / ‖n62_s_t x‖⌋₊ : ℝ) * ‖n62_s_t x‖ ≤ 1 / 25 := by
  have hp := norm_pos_iff.2 ht0
  have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / 25 / ‖n62_s_t x‖)
  rw [le_div_iff₀ hp] at this; exact this

/-- **Theorem 4 from the uniform bound**: if `n62_s_UB S δ C κ` with `κ > L·c₁ + 1/100` and every
`x ∈ S` satisfies `n62_s_adm x δ` and `|t| ≤ 1/100`, then there is `A` with
`|P·J − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240|t|)ᴷ` for all `x ∈ S`, `K ≥ 0`, for both versions. -/
theorem n62_s_thm4_gen {S : Set ℂ} {C κ : ℝ} (hS : ∀ x ∈ S, n62_s_adm x δ ∧
    ‖n62_s_t x‖ ≤ 1 / 100) (hκ : n43_L / 25 + 1 / 100 < κ) (hUB : n62_s_UB S δ C κ) :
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
  have ht0 : n62_s_t x ≠ 0 := n62_s_t_ne (n62_s_x_ne h)
  have hN := n62_s_floor_N ht0
  have hfac : 0 ≤ (K ! : ℝ) * (240 * ‖n62_s_t x‖) ^ K := by positivity
  constructor
  · refine (hf (n62_s_t x) _ ht0 ht ?_ K).trans ?_
    · refine (n62_s_corR_gen h hκ1 (hUB x hx) hN).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
      exact Real.exp_le_exp.2 (by linarith)
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfac
  · refine (hf0 (n62_s_t x) _ ht0 ht ?_ K).trans ?_
    · refine (n62_s_corR0_gen h ht hκ (hUB x hx) hN).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
      exact Real.exp_le_exp.2 (by linarith)
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hfac

/-! ### The cone `|arg x| ≤ 60°` -/

/-- The cone `0 < |x| ≤ 1/(200π)`, `|arg x| ≤ 60°` (so `|t| ≤ 1/100`, `−150° ≤ arg t ≤ −30°`). -/
def n62_s_cone : Set ℂ := {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ 1 / (200 * π) ∧ |arg x| ≤ π / 3}

lemma n62_s_cone_small {x : ℂ} (hx : x ∈ n62_s_cone) : ‖x‖ ≤ 1 / 400 := by
  have := hx.2.1
  have hpi := Real.pi_gt_three
  refine this.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma n62_s_cone_adm {x : ℂ} (hx : x ∈ n62_s_cone) :
    n62_s_adm x (π / 18) ∧ ‖n62_s_t x‖ ≤ 1 / 100 := by
  obtain ⟨hx0, hxn, harg⟩ := hx
  have hpi := Real.pi_pos
  have h400 := n62_s_cone_small ⟨hx0, hxn, harg⟩
  have hcone := n49_cone_of_arg harg
  have hre : 0 < x.re := by
    have := norm_pos_iff.2 hx0; linarith
  have h4 : ‖x‖ ≤ 1 / 4 := by linarith
  refine ⟨⟨hre, half_lt_inv_re_cone hx0 h4 hcone, h4, by positivity, ?_, ?_⟩, ?_⟩
  · rw [abs_div, abs_two]; linarith
  · rw [abs_le] at harg ⊢; constructor <;> linarith
  · rw [n62_s_norm_t]
    calc 2 * π * ‖x‖ ≤ 2 * π * (1 / (200 * π)) := by gcongr
      _ = 1 / 100 := by field_simp; ring

lemma n62_s_cone_UB : n62_s_UB n62_s_cone (π / 18)
    (Real.exp 1 * (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π))) (37 / 200) :=
  fun x hx r ↦ n62_s_bound hx.1 (n62_s_cone_small hx) hx.2.2 r

/-! ### The tagged results -/

/-- **v17 Proposition 2 (the shift identity)**, both versions: for `n62_s_adm x δ` and `N|t| ≤ 1`,
`P·J(1/(2b)) = Σ_{n<N} (−1)ⁿτₙ(t) + (−1)^N·e^{t/8}·∫_Γ H(s)·D_N(w) ds` and
`P·q^{1/2}·J(b + 1/(2b)) = Σ_{n<N} (−1)ⁿτ⁰ₙ(t) + (−1)^N·e^{t/8 − t/2}·q^{−N}·∫_Γ H₀(s)·D_N(w) ds`,
`Γ: s = r·e^{−iγ}`, `w = i·t·s`.

Scope: the setting is `x = b²` with `Re x > 0`, `Re(1/x) > ½`, `|x| ≤ ¼` (all three cases
`Im x > 0`, `< 0`, `= 0`; `J = n29_FJ δ x`), any admissible contour angle `δ` with `|α| ≤ 70°`.
The text's hypothesis `(N − ½)|t|cos γ < π cos α` is replaced by its special case `N|t| ≤ 1`
(with `|α| ≤ 70°`), and the sector is `Re x > 0` (`−180° < arg t < 0°`) instead of
`−210° ≤ arg t ≤ 10°`. Not formalised: the directions with `Re x ≤ 0`.
[formalises: v17 Proposition 2 (for Re x > 0 and N|t| ≤ 1)] -/
theorem n62_s_prop2_whole (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8) * ∫ r : ℝ, n62_s_H x (r * n62_s_eg x δ) *
          n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ ∧
    n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          ∫ r : ℝ, n62_s_H0 x (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ :=
  ⟨n62_s_prop2 h hN, n62_s_prop2_zero h hN⟩

/-- **v17 Corollary R** on the cone: there is `C₂` with
`|P·J − Σ_{n<N} (−1)ⁿτₙ(t)| ≤ C₂·e^{−νN}` and the same for `P·q^{1/2}·J(b + 1/(2b))` and `τ⁰ₙ`,
for all `x` in the cone and all `N` with `N|t| ≤ c₁ = 0.04`.

Scope: the setting is `0 < |x| ≤ 1/(200π)` (`|t| ≤ 0.01`), `|arg x| ≤ 60°`
(`−150° ≤ arg t ≤ −30°`), contour angle `δ = 10°`, `J = n29_FJ (π/18) x`; the uniform bound is
v16 §4 (`n62_s_bound`, `κ = 0.185`). Not formalised: the rest of `𝕊` (v15 Lemma 3′); for that
`n62_s_corR_gen` takes the uniform bound as a hypothesis.
[formalises: v17 Corollary R (for |arg x| ≤ 60°)] -/
theorem n62_s_corR : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x ∈ n62_s_cone, ∀ N : ℕ,
    N * ‖n62_s_t x‖ ≤ 1 / 25 →
      ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) ∧
      ‖n33_P x * QSeries.Modular.qOf (x / 2) *
            n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
          ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x)‖ ≤
        C₂ * Real.exp (-(n62_s_nu * N)) := by
  set C := Real.exp 1 * (2 * (1 + 10 * Real.exp 10) * Real.exp (1 + 63 * π))
  have hC : 0 ≤ C := by positivity
  have hκ := n62_s_kappa_gt
  set C₂ := Real.exp (5 / 800 + 1 / 25) * (2 * C / (37 / 200 - 1 / 100 - n43_L / 25)) +
    Real.exp (1 / 800) * (2 * C / (37 / 200 - n43_L / 25))
  have h1 : 0 ≤ Real.exp (5 / 800 + 1 / 25) * (2 * C / (37 / 200 - 1 / 100 - n43_L / 25)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  have h2 : 0 ≤ Real.exp (1 / 800) * (2 * C / (37 / 200 - n43_L / 25)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (by positivity) (by linarith))
  refine ⟨C₂, add_nonneg h1 h2, fun x hx N hN ↦ ?_⟩
  obtain ⟨h, ht⟩ := n62_s_cone_adm hx
  have hE := (Real.exp_pos (-(n62_s_nu * N))).le
  constructor
  · refine (n62_s_corR_gen h (by linarith) (n62_s_cone_UB x hx) hN).trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    refine le_trans ?_ (le_add_of_nonneg_left h1)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
    exact Real.exp_le_exp.2 (by linarith)
  · refine (n62_s_corR0_gen h ht hκ (n62_s_cone_UB x hx) hN).trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    refine le_trans ?_ (le_add_of_nonneg_right h2)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (by linarith))
    exact Real.exp_le_exp.2 (by linarith)

/-- **v17 Theorem 4** on the cone: there is `A` such that for all `x` in the cone and all `K ≥ 0`,
`|P·J − Σ_{k<K} ãₖtᵏ| ≤ A·K!·(240|t|)ᴷ`, for the `ψ₁*` and the `ψ₀*` integral, with
`ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (resp. `τ⁰ₙ`).

Scope: the setting is `0 < |x| ≤ 1/(200π)` (`|t| ≤ 0.01`), `|arg x| ≤ 60°`
(`−150° ≤ arg t ≤ −30°`) instead of `−210° ≤ arg t ≤ 10°`, `δ = 10°`, `J = n29_FJ (π/18) x`.
The coefficients are `ãₖ` (`n62_s_a`, `n62_s_a0`); the text's last claim `ãₖ = aₖ` (the
coefficients of `Φ` of v13) is not formalised. `n62_s_thm4_gen` gives the other sectors from the
uniform bound.
[formalises: v17 Theorem 4 (for |arg x| ≤ 60°)] -/
theorem n62_s_thm4 : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ n62_s_cone, ∀ K : ℕ,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
      A * K ! * (240 * ‖n62_s_t x‖) ^ K :=
  n62_s_thm4_gen (fun _ hx ↦ n62_s_cone_adm hx) n62_s_kappa_gt n62_s_cone_UB

/-- **v16 Theorem 3**: for every `K` there is `C` with `|P·J − Σ_{k<K} aₖtᵏ| ≤ C·|t|ᴷ` for
`−150° ≤ arg t ≤ −30°` (`|arg x| ≤ 60°`), `|t| ≤ t₀ = 0.01`, both versions.

Scope: the setting is `0 < |x| ≤ 1/(200π)`, `|arg x| ≤ 60°`, `δ = 10°`, `J = n29_FJ (π/18) x`,
`Φ_b` Faddeev's integral (`n29_Psi`). The coefficients are defined as
`aₖ := ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (v17 §7 item 6); their identification with the coefficients of
`Φ` (v13) is not formalised. A corollary of `n62_s_thm4` (`C = A·K!·240ᴷ`).
[formalises: v16 Theorem 3 (with aₖ := Σ (−1)ⁿ[tᵏ]τₙ)] -/
theorem n62_s_thm3 (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n62_s_cone,
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  obtain ⟨A, hA, hT⟩ := n62_s_thm4
  refine ⟨A * K ! * 240 ^ K, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hT x hx K
  rw [mul_pow] at h1 h2
  exact ⟨h1.trans (le_of_eq (by ring)), h2.trans (le_of_eq (by ring))⟩

end MockTheta.N62
