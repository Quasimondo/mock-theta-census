module

public import QSeries.AppellLerch.Mordell
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The indefinite theta function of `5a² − 2b²`: definitions and convergence

With `e(x) = e^{2πix}`, `sg(x) = 1` for `x ≥ 0`, `sg(x) = −1` for `x < 0` (`n19_sg`), `Im τ > 0`:

* `n19_Theta τ u₁ u₂ = ∑_{a,b} ½(sg(a + b) + sg(a − b))·e((5a² − 2b²)τ/2 + au₁ − bu₂)`,
* `n19_line τ u₁ u₂ k = e(−k²τ + ku₂)·ϑ(u₁ − u₂ + 2kτ; 3τ)`: the sum of the terms with
  `a − b = k` (`ϑ` is `jacobiTheta₂`),
* `n19_P τ u₁ u₂ m = ∑_{k=0}^{2} ϑ_k(u)·𝔐₀(2u₁ − 5u₂ + 10kτ + m; 30τ)` with the normalised
  Mordell integral `𝔐₀` (`QSeries.AppellLerch.mordellM`),
* `n19_S τ u₁ u₂ m₁ m₂ = (√10·τ)⁻¹∑_{a,b} ½(sg(2a − 5b + m₁) + sg(2a + 5b + m₂))·
  e(−(u₁ − a)²/(10τ) + (u₂ − b)²/(4τ))`.

This file: both double series converge absolutely (`n19_Theta_summable`, `n19_S_summable`),
locally uniformly in `u₂`, so that they are entire functions of `u₂`
(`n19_Theta_differentiable`, `n19_S_differentiable`). The transformation law is
`MockTheta.N19.n19_indef_S` in `MockTheta.N19Indef`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N19

open QSeries.AppellLerch

/-- `sg(x) = 1` for `x ≥ 0` and `−1` for `x < 0`. -/
def n19_sg (x : ℤ) : ℂ := if 0 ≤ x then 1 else -1

/-- The indefinite theta function of the form `5a² − 2b²`. -/
def n19_Theta (τ u₁ u₂ : ℂ) : ℂ := ∑' p : ℤ × ℤ, (n19_sg (p.1 + p.2) + n19_sg (p.1 - p.2)) / 2 *
  cexp (2 * π * I * ((5 * p.1 ^ 2 - 2 * p.2 ^ 2) * τ / 2 + p.1 * u₁ - p.2 * u₂))

/-- `ϑ_k`: the sum of the terms of `n19_Theta` (without sign) on the line `a − b = k`. -/
def n19_line (τ u₁ u₂ : ℂ) (k : ℤ) : ℂ :=
  cexp (2 * π * I * (-(k ^ 2) * τ + k * u₂)) * jacobiTheta₂ (u₁ - u₂ + 2 * k * τ) (3 * τ)

/-- The Mordell part of the `S`-law. -/
def n19_P (τ u₁ u₂ : ℂ) (m : ℤ) : ℂ := ∑ k ∈ Finset.range 3,
  n19_line τ u₁ u₂ k * mordellM (2 * u₁ - 5 * u₂ + 10 * k * τ + m) (30 * τ)

/-- The indefinite theta function on the other side of the `S`-law. -/
def n19_S (τ u₁ u₂ : ℂ) (m₁ m₂ : ℤ) : ℂ := 1 / (Real.sqrt 10 * τ) * ∑' p : ℤ × ℤ,
  (n19_sg (2 * p.1 - 5 * p.2 + m₁) + n19_sg (2 * p.1 + 5 * p.2 + m₂)) / 2 *
  cexp (2 * π * I * (-(u₁ - p.1) ^ 2 / (10 * τ) + (u₂ - p.2) ^ 2 / (4 * τ)))

/-! ### The terms -/

/-- The coefficient `½(sg(a + b) + sg(a − b))` of `n19_Theta`. -/
def n19_cT (p : ℤ × ℤ) : ℂ := (n19_sg (p.1 + p.2) + n19_sg (p.1 - p.2)) / 2

/-- The term `e((5a² − 2b²)τ/2 + au₁ − bu₂)` of `n19_Theta`. -/
def n19_tT (τ u₁ u₂ : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * ((5 * p.1 ^ 2 - 2 * p.2 ^ 2) * τ / 2 + p.1 * u₁ - p.2 * u₂))

/-- The coefficient `½(sg(2a − 5b + m₁) + sg(2a + 5b + m₂))` of `n19_S`. -/
def n19_cS (m₁ m₂ : ℤ) (p : ℤ × ℤ) : ℂ :=
  (n19_sg (2 * p.1 - 5 * p.2 + m₁) + n19_sg (2 * p.1 + 5 * p.2 + m₂)) / 2

/-- The term `e(−(u₁ − a)²/(10τ) + (u₂ − b)²/(4τ))` of `n19_S`. -/
def n19_G (τ u₁ u₂ : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * (-(u₁ - p.1) ^ 2 / (10 * τ) + (u₂ - p.2) ^ 2 / (4 * τ)))

lemma n19_Theta_eq (τ u₁ u₂ : ℂ) :
    n19_Theta τ u₁ u₂ = ∑' p : ℤ × ℤ, n19_cT p * n19_tT τ u₁ u₂ p := rfl

lemma n19_S_eq (τ u₁ u₂ : ℂ) (m₁ m₂ : ℤ) : n19_S τ u₁ u₂ m₁ m₂ =
    1 / (Real.sqrt 10 * τ) * ∑' p : ℤ × ℤ, n19_cS m₁ m₂ p * n19_G τ u₁ u₂ p := rfl

lemma n19_cT_norm_le (p : ℤ × ℤ) : ‖n19_cT p‖ ≤ 1 := by
  unfold n19_cT n19_sg
  split_ifs <;> norm_num

lemma n19_cS_norm_le (m₁ m₂ : ℤ) (p : ℤ × ℤ) : ‖n19_cS m₁ m₂ p‖ ≤ 1 := by
  unfold n19_cS n19_sg
  split_ifs <;> norm_num

lemma n19_cT_supp {p : ℤ × ℤ} (h : n19_cT p ≠ 0) : p.2 ^ 2 ≤ p.1 ^ 2 := by
  unfold n19_cT n19_sg at h
  split_ifs at h with h1 h2 h2
  · nlinarith
  · exact absurd (by norm_num) h
  · exact absurd (by norm_num) h
  · nlinarith

lemma n19_cS_supp {m₁ m₂ : ℤ} {p : ℤ × ℤ} (h : n19_cS m₁ m₂ p ≠ 0) :
    5 * |p.2| ≤ 2 * |p.1| + (|m₁| + |m₂|) := by
  have a1 := le_abs_self p.1
  have a2 := neg_abs_le p.1
  have b1 := le_abs_self m₁
  have b2 := neg_abs_le m₁
  have c1 := le_abs_self m₂
  have c2 := neg_abs_le m₂
  unfold n19_cS n19_sg at h
  split_ifs at h with h1 h2 h2
  · rcases abs_cases p.2 with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> linarith
  · exact absurd (by norm_num) h
  · exact absurd (by norm_num) h
  · rcases abs_cases p.2 with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> linarith

/-! ### The Gaussian bound -/

/-- The bound `K·e^{−π(Ta² − 2S|a|)}·e^{−π(Tb² − 2S|b|)}`. -/
def n19_gb (T S K : ℝ) (p : ℤ × ℤ) : ℝ :=
  K * (Real.exp (-π * (T * (p.1 : ℝ) ^ 2 - 2 * S * |(p.1 : ℝ)|)) *
    Real.exp (-π * (T * (p.2 : ℝ) ^ 2 - 2 * S * |(p.2 : ℝ)|)))

lemma n19_gb_nonneg {T S K : ℝ} (hK : 0 ≤ K) (p : ℤ × ℤ) : 0 ≤ n19_gb T S K p := by
  unfold n19_gb
  positivity

lemma n19_summable_gb {T : ℝ} (hT : 0 < T) (S K : ℝ) : Summable (n19_gb T S K) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound S hT 0
  simp only [pow_zero, one_mul, Int.cast_abs] at h
  exact (h.mul_of_nonneg h (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left K

/-- The absolute value of `e(qσ + av₁ + bv₂ + c₀)` when `q ≥ κ(a² + b²) − M|a| − M`. -/
lemma n19_norm_le {σ v₁ v₂ c₀ : ℂ} {q κ M R K : ℝ} {a b : ℤ} (hσ : 0 ≤ σ.im) (hM : 0 ≤ M)
    (hq : κ * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) - M * |(a : ℝ)| - M ≤ q)
    (h1 : ‖v₁‖ ≤ R) (h2 : ‖v₂‖ ≤ R) (h0 : ‖c₀‖ ≤ K) :
    ‖cexp (2 * π * I * (q * σ + a * v₁ + b * v₂ + c₀))‖ ≤
      n19_gb (2 * κ * σ.im) (R + M * σ.im) (Real.exp (2 * π * (K + M * σ.im))) (a, b) := by
  unfold n19_gb
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have e : (2 * π * I * (q * σ + a * v₁ + b * v₂ + c₀)).re =
      -(2 * π * (q * σ.im + a * v₁.im + b * v₂.im + c₀.im)) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  rw [e]
  have i1 : |v₁.im| ≤ R := (abs_im_le_norm v₁).trans h1
  have i2 : |v₂.im| ≤ R := (abs_im_le_norm v₂).trans h2
  have i0 : |c₀.im| ≤ K := (abs_im_le_norm c₀).trans h0
  have j1 : -(|(a : ℝ)| * R) ≤ a * v₁.im := by
    have := neg_abs_le ((a : ℝ) * v₁.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (a : ℝ)]
  have j2 : -(|(b : ℝ)| * R) ≤ b * v₂.im := by
    have := neg_abs_le ((b : ℝ) * v₂.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (b : ℝ)]
  have j0 : -K ≤ c₀.im := (neg_le_neg i0).trans (neg_abs_le _)
  have jq := mul_le_mul_of_nonneg_right hq hσ
  have jb : 0 ≤ M * σ.im * |(b : ℝ)| := by positivity
  have hY : 0 ≤ q * σ.im + a * v₁.im + b * v₂.im + c₀.im + K + M * σ.im -
      κ * σ.im * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) +
      (R + M * σ.im) * (|(a : ℝ)| + |(b : ℝ)|) := by
    nlinarith
  nlinarith [mul_nonneg Real.pi_pos.le hY]

/-- A summable bound for the terms of `n19_Theta`, uniform for bounded `u₂`. -/
lemma n19_Theta_bound {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) (ρ : ℝ) :
    ∃ g : ℤ × ℤ → ℝ, Summable g ∧
      ∀ u₂ : ℂ, ‖u₂‖ ≤ ρ → ∀ p, ‖n19_cT p * n19_tT τ u₁ u₂ p‖ ≤ g p := by
  refine ⟨_, n19_summable_gb (T := 2 * (3 / 4) * τ.im) (by positivity)
    (max ‖u₁‖ ρ + 0 * τ.im) (Real.exp (2 * π * (0 + 0 * τ.im))), fun u₂ hu p ↦ ?_⟩
  by_cases hc : n19_cT p = 0
  · rw [hc, zero_mul, norm_zero]
    exact n19_gb_nonneg (Real.exp_pos _).le _
  have hs : ((p.2 : ℝ)) ^ 2 ≤ (p.1 : ℝ) ^ 2 := by exact_mod_cast n19_cT_supp hc
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (n19_cT_norm_le p)).trans ?_
  have e : n19_tT τ u₁ u₂ p = cexp (2 * π * I * (((5 * (p.1 : ℝ) ^ 2 - 2 * (p.2 : ℝ) ^ 2) / 2 :
      ℝ) * τ + p.1 * u₁ + p.2 * (-u₂) + 0)) := by
    unfold n19_tT
    congr 1
    push_cast
    ring
  rw [e]
  exact n19_norm_le hτ.le le_rfl (by linarith) (le_max_left _ _)
    ((norm_neg u₂).le.trans (hu.trans (le_max_right _ _))) (by simp)

/-- A summable bound for the terms of `n19_S`, uniform for bounded `u₂`. -/
lemma n19_S_bound {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) (m₁ m₂ : ℤ) (ρ : ℝ) :
    ∃ g : ℤ × ℤ → ℝ, Summable g ∧
      ∀ u₂ : ℂ, ‖u₂‖ ≤ ρ → ∀ p, ‖n19_cS m₁ m₂ p * n19_G τ u₁ u₂ p‖ ≤ g p := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hσ := mordell_inv_im hτ
  set σ : ℂ := -1 / τ with hσd
  set M₀ : ℝ := |(m₁ : ℝ)| + |(m₂ : ℝ)| with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨_, n19_summable_gb (T := 2 * (1 / 40) * σ.im) (by positivity)
    (‖σ‖ * (‖u₁‖ + ρ) + (M₀ ^ 2 + M₀) * σ.im)
    (Real.exp (2 * π * (‖σ‖ * (‖u₁‖ ^ 2 + ρ ^ 2) + (M₀ ^ 2 + M₀) * σ.im))), fun u₂ hu p ↦ ?_⟩
  by_cases hc : n19_cS m₁ m₂ p = 0
  · rw [hc, zero_mul, norm_zero]
    exact n19_gb_nonneg (Real.exp_pos _).le _
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hu
  have hs : 5 * |(p.2 : ℝ)| ≤ 2 * |(p.1 : ℝ)| + M₀ := by
    have := n19_cS_supp hc
    rw [hM₀]
    exact_mod_cast this
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (n19_cS_norm_le m₁ m₂ p)).trans ?_
  have e : n19_G τ u₁ u₂ p = cexp (2 * π * I * ((((p.1 : ℝ) ^ 2 / 10 - (p.2 : ℝ) ^ 2 / 4 : ℝ) : ℂ)
      * σ + p.1 * (-(σ * u₁ / 5)) + p.2 * (σ * u₂ / 2) + σ * (u₁ ^ 2 / 10 - u₂ ^ 2 / 4))) := by
    unfold n19_G
    congr 1
    rw [hσd]
    push_cast
    field_simp
    ring
  rw [e]
  have hA := abs_nonneg (p.1 : ℝ)
  have hB := abs_nonneg (p.2 : ℝ)
  have hn := norm_nonneg σ
  have hn1 := norm_nonneg u₁
  have hn2 := norm_nonneg u₂
  refine n19_norm_le hσ.le (by positivity) ?_ ?_ ?_ ?_
  · rw [← sq_abs (p.1 : ℝ), ← sq_abs (p.2 : ℝ)]
    nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 5 * |(p.2 : ℝ)|) hs,
      mul_nonneg hA hM₀0, mul_nonneg (sq_nonneg M₀) hA, sq_nonneg M₀, sq_nonneg |(p.1 : ℝ)|]
  · rw [norm_neg, norm_div, norm_mul]
    norm_num
    nlinarith [mul_nonneg hn hn1, mul_nonneg hn hρ]
  · rw [norm_div, norm_mul]
    norm_num
    nlinarith [mul_nonneg hn hn1, mul_nonneg hn hρ, mul_le_mul_of_nonneg_left hu hn]
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ hn
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_pow, norm_pow]
    norm_num
    nlinarith [sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖, mul_self_le_mul_self hn2 hu]

/-! ### Convergence and holomorphy -/

/-- The series `n19_Theta` converges absolutely. -/
theorem n19_Theta_summable {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) :
    Summable fun p : ℤ × ℤ ↦ ‖(n19_sg (p.1 + p.2) + n19_sg (p.1 - p.2)) / 2 *
      cexp (2 * π * I * ((5 * p.1 ^ 2 - 2 * p.2 ^ 2) * τ / 2 + p.1 * u₁ - p.2 * u₂))‖ := by
  obtain ⟨g, hg, hb⟩ := n19_Theta_bound hτ u₁ ‖u₂‖
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hb u₂ le_rfl) hg

/-- The series `n19_S` converges absolutely. -/
theorem n19_S_summable {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    Summable fun p : ℤ × ℤ ↦
      ‖(n19_sg (2 * p.1 - 5 * p.2 + m₁) + n19_sg (2 * p.1 + 5 * p.2 + m₂)) / 2 *
        cexp (2 * π * I * (-(u₁ - p.1) ^ 2 / (10 * τ) + (u₂ - p.2) ^ 2 / (4 * τ)))‖ := by
  obtain ⟨g, hg, hb⟩ := n19_S_bound hτ u₁ m₁ m₂ ‖u₂‖
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hb u₂ le_rfl) hg

lemma n19_Theta_hasSum {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) :
    HasSum (fun p : ℤ × ℤ ↦ n19_cT p * n19_tT τ u₁ u₂ p) (n19_Theta τ u₁ u₂) :=
  (Summable.of_norm (n19_Theta_summable hτ u₁ u₂)).hasSum

lemma n19_S_hasSum {τ : ℂ} (hτ : 0 < τ.im) (u₁ u₂ : ℂ) (m₁ m₂ : ℤ) :
    HasSum (fun p : ℤ × ℤ ↦ n19_cS m₁ m₂ p * n19_G τ u₁ u₂ p)
      (Real.sqrt 10 * τ * n19_S τ u₁ u₂ m₁ m₂) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := (Summable.of_norm (n19_S_summable hτ u₁ u₂ m₁ m₂)).hasSum
  have e : (Real.sqrt 10 : ℂ) * τ * n19_S τ u₁ u₂ m₁ m₂ =
      ∑' p : ℤ × ℤ, n19_cS m₁ m₂ p * n19_G τ u₁ u₂ p := by
    have h10 : (Real.sqrt 10 : ℂ) ≠ 0 := by
      rw [Ne, ofReal_eq_zero]
      positivity
    rw [n19_S_eq]
    field_simp
  rw [e]
  exact h

/-- `n19_Theta` is an entire function of `u₂`. -/
theorem n19_Theta_differentiable {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) :
    Differentiable ℂ fun u₂ ↦ n19_Theta τ u₁ u₂ := by
  intro z
  obtain ⟨g, hg, hb⟩ := n19_Theta_bound hτ u₁ (‖z‖ + 1)
  have h := differentiableOn_tsum_of_summable_norm
    (F := fun p w ↦ n19_cT p * n19_tT τ u₁ w p) (U := Metric.ball 0 (‖z‖ + 1)) hg
    (fun p ↦ by unfold n19_tT; fun_prop) Metric.isOpen_ball
    (fun p w hw ↦ hb w (mem_ball_zero_iff.1 hw).le p)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- `n19_S` is an entire function of `u₂`. -/
theorem n19_S_differentiable {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) (m₁ m₂ : ℤ) :
    Differentiable ℂ fun u₂ ↦ n19_S τ u₁ u₂ m₁ m₂ := by
  intro z
  obtain ⟨g, hg, hb⟩ := n19_S_bound hτ u₁ m₁ m₂ (‖z‖ + 1)
  have h := differentiableOn_tsum_of_summable_norm
    (F := fun p w ↦ n19_cS m₁ m₂ p * n19_G τ u₁ w p) (U := Metric.ball 0 (‖z‖ + 1)) hg
    (fun p ↦ by unfold n19_G; fun_prop) Metric.isOpen_ball
    (fun p w hw ↦ hb w (mem_ball_zero_iff.1 hw).le p)
  have h' : DifferentiableAt ℂ (fun w ↦ ∑' p : ℤ × ℤ, n19_cS m₁ m₂ p * n19_G τ u₁ w p) z :=
    h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
  simp only [n19_S_eq]
  exact h'.const_mul _

end MockTheta.N19
