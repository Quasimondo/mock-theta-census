module

public import MockTheta.N65ATheorem55D
public import QSeries.Analytic.TsumHolo
public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.QPochhammerExpLower
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# v68 Corollary J: the law of order 3 for `F₃₃ = 2R^{2/3}ω(−R)`

`ω(q) = Σ_{n ≥ 0} q^{2n(n+1)}/(q; q²)²_{n+1}` (`n73b_om`), `F₃₃(τ) = 2R^{2/3}ω(−R)` with
`R = e^{πiτ}` (`n73b_F33`). For any `N₃₃` with `F₃₃(τ) = −(−iτ)^{−1/2}F₃₃(−1/τ) + N₃₃(τ)` (the
third line of (W3) of v54), the functions of the shape `R^{2/3}·ps(R)` with this law are
`F₃₃ + E(Z)·θ₃χ₀𝔣^{−16}`, `E` entire; `|ω(−R)| ≤ (1 − |R|)^{−1}e^{2/ε}`; and `F₃₃` is the only
solution with `|R^{−2/3}y| ≤ C·e^{κ/ε}` for some `κ ≤ 25π²/12` (`n73b_corollaryJ`).
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N73

open MockTheta.N65

/-! ### `ω` -/

/-- Ramanujan's third-order `ω(q) = Σ_{n ≥ 0} q^{2n(n+1)}/(q; q²)²_{n+1}`. -/
def n73b_om (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n * (n + 1)) / qPochhammer q (q ^ 2) (n + 1) ^ 2

/-- `F₃₃(τ) = 2R^{2/3}ω(−R)`, `R = e^{πiτ}`. -/
def n73b_F33 (u : ℂ) : ℂ := 2 * cexp (2 * π * I * u / 3) * n73b_om (-cexp (π * I * u))

/-- `θ₃χ₀𝔣^{−16} = y_{2/3,−}`. -/
def n73b_yJ (u : ℂ) : ℂ := jacobiTheta u * n65a_chi0 u * (weberF u ^ 16)⁻¹

lemma n73b_yJ_eq {u : ℂ} (hu : 0 < u.im) : n73b_yJ u = n65a_y (2 / 3) 1 u := by
  have h := weberFpow_intCast (-16) hu
  rw [show ((-16 : ℤ) : ℝ) = -24 * (2 / 3) by norm_num] at h
  rw [n73b_yJ, n65a_y, h, zpow_neg, pow_one]; norm_cast

/-! ### Real bounds for `(ρ; ρ²)` -/

lemma n73b_poch_real_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {p : ℂ} (hp : ‖p‖ ≤ ρ) (n : ℕ) :
    qPochhammer ρ (ρ ^ 2) n ≤ ‖qPochhammer p (p ^ 2) n‖ := by
  rw [qPochhammer, qPochhammer, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ρ * (ρ ^ 2) ^ i ≤ 1 := QSeries.Analytic.mul_pow_le_one'
      h1.le (by positivity) (pow_le_one₀ h0 h1.le) i
    linarith
  · have := norm_sub_norm_le (1 : ℂ) (p * (p ^ 2) ^ i)
    rw [norm_one, norm_mul, norm_pow, norm_pow] at this
    have : ‖p‖ * (‖p‖ ^ 2) ^ i ≤ ρ * (ρ ^ 2) ^ i := by gcongr
    linarith

lemma n73b_inf_le_poch {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    qPochhammerInf ρ (ρ ^ 2) ≤ qPochhammer ρ (ρ ^ 2) n := by
  have h2 : ρ ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have h2n : ‖ρ ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  rw [QSeries.Analytic.qPochhammerInf_eq_qPochhammer_mul _ h2n n]
  have hx := QSeries.Analytic.qPochhammerInf_real_mem (b := ρ * (ρ ^ 2) ^ n) (r := ρ ^ 2)
    (by positivity) (QSeries.Analytic.mul_pow_le_one' h1.le (by positivity) h2.le n)
    (by positivity) h2
  have hp := QSeries.Analytic.qPochhammer_real_mem (b := ρ) (r := ρ ^ 2) h0 h1.le
    (by positivity) h2.le n
  calc qPochhammer ρ (ρ ^ 2) n * qPochhammerInf (ρ * (ρ ^ 2) ^ n) (ρ ^ 2)
      ≤ qPochhammer ρ (ρ ^ 2) n * 1 := by gcongr; exacts [hp.1, hx.2]
    _ = _ := mul_one _

/-- Euler: `(−ρ; ρ)_∞ = 1/(ρ; ρ²)_∞`, and `(ρ; ρ²)_∞ > 0`. -/
lemma n73b_euler_real {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    0 < qPochhammerInf ρ (ρ ^ 2) ∧ qPochhammerInf (-ρ) ρ = (qPochhammerInf ρ (ρ ^ 2))⁻¹ := by
  have hE := QSeries.AppellLerch.qPochhammerInf_neg_mul_odd (q := ρ)
    (by rwa [Real.norm_of_nonneg h0])
  have hm := (QSeries.Analytic.qPochhammerInf_real_mem (b := ρ) (r := ρ ^ 2) h0 h1.le
    (by positivity) (pow_lt_one₀ h0 h1 two_ne_zero)).1
  refine ⟨lt_of_le_of_ne hm fun h ↦ ?_, eq_inv_of_mul_eq_one_left hE⟩
  rw [← h, mul_zero] at hE; exact zero_ne_one hE

/-- `(−ρ; ρ)_∞ ≤ e^{ρ/(1−ρ)}`. -/
lemma n73b_negpoch_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    qPochhammerInf (-ρ) ρ ≤ Real.exp (ρ / (1 - ρ)) := by
  have h := QSeries.Analytic.norm_qPochhammerInf_le_exp_of_le (a := -ρ) (q := ρ) (α := ρ)
    (ρ := ρ) (by rw [norm_neg, Real.norm_of_nonneg h0]) (by rw [Real.norm_of_nonneg h0]) h1
  exact (Real.le_norm_self _).trans h

/-- `‖q^{2n(n+1)}/(q; q²)²_{n+1}‖ ≤ ρ^{2n(n+1)}(−ρ; ρ)²_∞` for `‖q‖ ≤ ρ < 1`. -/
lemma n73b_term_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {p : ℂ} (hp : ‖p‖ ≤ ρ) (n : ℕ) :
    ‖p ^ (2 * n * (n + 1)) / qPochhammer p (p ^ 2) (n + 1) ^ 2‖ ≤
      ρ ^ (2 * n * (n + 1)) * qPochhammerInf (-ρ) ρ ^ 2 := by
  obtain ⟨hpos, hinv⟩ := n73b_euler_real h0 h1
  have hP := (n73b_inf_le_poch h0 h1 (n + 1)).trans (n73b_poch_real_le h0 h1 hp (n + 1))
  rw [hinv, inv_pow, ← div_eq_mul_inv, norm_div, norm_pow, norm_pow]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hp _) (by positivity)
    (pow_le_pow_left₀ hpos.le hP 2)

lemma n73b_poch_ne {p : ℂ} (hp : ‖p‖ < 1) (n : ℕ) : qPochhammer p (p ^ 2) n ≠ 0 := by
  obtain ⟨hpos, -⟩ := n73b_euler_real (norm_nonneg p) hp
  have hP := (n73b_inf_le_poch (norm_nonneg p) hp n).trans
    (n73b_poch_real_le (norm_nonneg p) hp le_rfl n)
  intro h; rw [h, norm_zero] at hP; linarith

lemma n73b_term_summable {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ ρ ^ n * qPochhammerInf (-ρ) ρ ^ 2)
      ((1 - ρ)⁻¹ * qPochhammerInf (-ρ) ρ ^ 2) :=
  (hasSum_geometric_of_lt_one h0 h1).mul_right _

lemma n73b_term_le_geom {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {p : ℂ} (hp : ‖p‖ ≤ ρ) (n : ℕ) :
    ‖p ^ (2 * n * (n + 1)) / qPochhammer p (p ^ 2) (n + 1) ^ 2‖ ≤
      ρ ^ n * qPochhammerInf (-ρ) ρ ^ 2 :=
  (n73b_term_le h0 h1 hp n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one h0 h1.le (by nlinarith)) (by positivity))

/-- `|ω(p)| ≤ (1 − ρ)^{−1}(−ρ; ρ)²_∞` for `‖p‖ ≤ ρ < 1`. -/
lemma n73b_om_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {p : ℂ} (hp : ‖p‖ ≤ ρ) :
    ‖n73b_om p‖ ≤ (1 - ρ)⁻¹ * qPochhammerInf (-ρ) ρ ^ 2 :=
  tsum_of_norm_bounded (n73b_term_summable h0 h1) (n73b_term_le_geom h0 h1 hp)

/-- **The bound** of Corollary J: `|ω(p)| ≤ (1 − |p|)^{−1}e^{2/ε}`, `ε = log(1/|p|)`. -/
lemma n73b_om_bound {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    ‖n73b_om p‖ ≤ (1 - ‖p‖)⁻¹ * Real.exp (2 / Real.log (1 / ‖p‖)) := by
  set ρ := ‖p‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hp0
  have hε : 0 < Real.log (1 / ρ) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ0, hp⟩)
  have hle : Real.log (1 / ρ) ≤ 1 / ρ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hq : ρ / (1 - ρ) ≤ 1 / Real.log (1 / ρ) := by
    rw [div_le_div_iff₀ (by linarith) hε]
    have : ρ * (1 / ρ - 1) = 1 - ρ := by field_simp
    nlinarith
  have hN := n73b_negpoch_le hρ0.le hp
  have hNn : 0 ≤ qPochhammerInf (-ρ) ρ := by
    rw [(n73b_euler_real hρ0.le hp).2]; exact (inv_pos.2 (n73b_euler_real hρ0.le hp).1).le
  refine (n73b_om_le hρ0.le hp le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by
    have : 0 < 1 - ρ := by linarith
    positivity))
  calc qPochhammerInf (-ρ) ρ ^ 2 ≤ Real.exp (ρ / (1 - ρ)) ^ 2 := pow_le_pow_left₀ hNn hN 2
    _ = Real.exp (2 * (ρ / (1 - ρ))) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (2 / Real.log (1 / ρ)) := Real.exp_le_exp.2 (by
        rw [show 2 / Real.log (1 / ρ) = 2 * (1 / Real.log (1 / ρ)) by ring]; linarith)

lemma n73b_om_diff : DifferentiableOn ℂ n73b_om (ball 0 1) := by
  refine QSeries.Analytic.differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
  have hx1 : ‖x‖ < 1 := by simpa using hx
  set ρ₁ := (1 + ‖x‖) / 2
  have hρ₁ : ρ₁ < 1 := by simp only [ρ₁]; linarith
  have hρ₀ : 0 ≤ ρ₁ := by positivity
  refine ⟨(1 - ‖x‖) / 2, by linarith, fun n ↦ ρ₁ ^ n * qPochhammerInf (-ρ₁) ρ₁ ^ 2,
    (n73b_term_summable hρ₀ hρ₁).summable, fun n y hy ↦ ?_, fun n y hy ↦ ?_⟩
  all_goals
    have hyρ : ‖y‖ ≤ ρ₁ := by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy; simp only [ρ₁]; linarith
    have hy1 : ‖y‖ < 1 := lt_of_le_of_lt hyρ hρ₁
  · have hd : DifferentiableAt ℂ (fun y : ℂ ↦ qPochhammer y (y ^ 2) (n + 1)) y := by
      unfold qPochhammer; fun_prop
    exact (((differentiableAt_pow _).div (hd.pow 2)
      (pow_ne_zero _ (n73b_poch_ne hy1 _)))).differentiableWithinAt
  · exact n73b_term_le_geom hρ₀ hρ₁ hyρ n

/-! ### The shape and the growth of `F₃₃` -/

lemma n73b_exp_l (τ : ℂ) :
    cexp (2 * π * I * τ / 3) = cexp (π * I * ((2 / 3 : ℝ) : ℂ) * τ) := by
  congr 1; push_cast; ring

lemma n73b_F33_shape : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
    ∀ τ : ℂ, 0 < τ.im →
      n73b_F33 τ = cexp (π * I * ((2 / 3 : ℝ) : ℂ) * τ) * F (cexp (π * I * τ)) := by
  refine ⟨fun r ↦ 2 * n73b_om (-r), fun r hr ↦ ?_, fun τ _ ↦ ?_⟩
  · have hr' : -r ∈ ball (0 : ℂ) 1 := by simpa using hr
    exact ((differentiableAt_const _).mul ((n73b_om_diff.differentiableAt
      (isOpen_ball.mem_nhds hr')).comp r differentiableAt_id.neg)).differentiableWithinAt
  · rw [n73b_F33, n73b_exp_l]; ring

/-- `(1 − ρ)^{−1} ≤ e^{1/ε}`, `ε = log(1/ρ)`. -/
lemma n73b_inv_one_sub_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (1 - ρ)⁻¹ ≤ Real.exp (1 / Real.log (1 / ρ)) := by
  set ε := Real.log (1 / ρ) with hε
  have hεpos : 0 < ε := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨h0, h1⟩)
  have hρ : ρ = Real.exp (-ε) := by
    rw [hε, Real.log_div one_ne_zero h0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log h0]
  have h2 : ρ ≤ 1 / (1 + ε) := by
    rw [hρ, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp ε])
  have h3 : ε / (1 + ε) ≤ 1 - ρ := by
    have : ε / (1 + ε) = 1 - 1 / (1 + ε) := by field_simp; ring
    linarith
  calc (1 - ρ)⁻¹ ≤ (ε / (1 + ε))⁻¹ := inv_anti₀ (by positivity) h3
    _ = 1 / ε + 1 := by field_simp
    _ ≤ Real.exp (1 / ε) := Real.add_one_le_exp _

/-- `|R^{−2/3}F₃₃| ≤ 2e^{3/ε}`, `ε = π·Im τ`. -/
lemma n73b_F33_bound {τ : ℂ} (hτ : 0 < τ.im) :
    Real.exp (π * (2 / 3 : ℝ) * τ.im) * ‖n73b_F33 τ‖ ≤ 2 * Real.exp (3 / (π * τ.im)) := by
  have hR : ‖-cexp (π * I * τ)‖ = Real.exp (-(π * τ.im)) := by
    rw [norm_neg, Complex.norm_exp]; congr 1; simp
  have h1 : ‖-cexp (π * I * τ)‖ < 1 := by
    rw [hR, Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith
  have h0 : -cexp (π * I * τ) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hε : Real.log (1 / ‖-cexp (π * I * τ)‖) = π * τ.im := by
    rw [hR, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hc : Real.exp (π * (2 / 3 : ℝ) * τ.im) * ‖n73b_F33 τ‖ =
      2 * ‖n73b_om (-cexp (π * I * τ))‖ := by
    have hre : (2 * π * I * τ / 3).re = -(π * (2 / 3 : ℝ) * τ.im) := by simp; ring
    rw [n73b_F33, norm_mul, norm_mul, Complex.norm_exp, hre, Real.exp_neg]
    have := Real.exp_pos (π * (2 / 3 : ℝ) * τ.im)
    field_simp; norm_num
  rw [hc]
  have hb := n73b_om_bound h0 h1
  have hi := n73b_inv_one_sub_le (norm_pos_iff.2 h0) h1
  rw [hε] at hb hi
  have he : Real.exp (3 / (π * τ.im)) =
      Real.exp (1 / (π * τ.im)) * Real.exp (2 / (π * τ.im)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have : 0 ≤ (1 - ‖-cexp (π * I * τ)‖)⁻¹ := inv_nonneg.2 (by linarith)
  nlinarith [Real.exp_pos (2 / (π * τ.im))]

lemma n73b_three_le : (3 : ℝ) ≤ π ^ 2 * (1 - 1 / 4 + 2 * (2 / 3)) := by
  nlinarith [Real.pi_gt_three]

/-! ### Corollary J -/

/-- The solutions of a law `y = −c·y′ + N` of which `F₃₃` is one, with the shape
`R^{2/3}·ps(R)`. -/
lemma n73b_corJ_iff {N : ℂ → ℂ}
    (hW : ∀ τ : ℂ, 0 < τ.im → n73b_F33 τ = -((-I * τ) ^ (-(1 / 2) : ℂ) * n73b_F33 (-1 / τ)) + N τ)
    (y : ℂ → ℂ) :
    ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → y τ = cexp (2 * π * I * τ / 3) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im → y τ = -((-I * τ) ^ (-(1 / 2) : ℂ) * y (-1 / τ)) + N τ) ↔
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ τ : ℂ, 0 < τ.im → y τ = n73b_F33 τ + E (weberZ τ) * n73b_yJ τ := by
  obtain ⟨FY, hFY, hYF⟩ := n73b_F33_shape
  have hb := n65a_theorem55_b (2 / 3) (le_refl 1) (fun τ ↦ y τ - n73b_F33 τ)
  constructor
  · rintro ⟨⟨F, hF, hyF⟩, hlaw⟩
    obtain ⟨E, hE, hD⟩ := hb.1 ⟨⟨fun r ↦ F r - FY r, hF.sub hFY, fun τ hτ ↦ by
      simp only; rw [hyF τ hτ, hYF τ hτ, n73b_exp_l]; push_cast; ring⟩, fun τ hτ ↦ by
      have h1 := hlaw τ hτ
      have h2 := hW τ hτ
      simp only [pow_one]
      linear_combination h1 - h2⟩
    refine ⟨E, hE, fun τ hτ ↦ ?_⟩
    have := hD τ hτ
    rw [n73b_yJ_eq hτ]; linear_combination this
  · rintro ⟨E, hE, hY⟩
    obtain ⟨⟨F, hF, hDF⟩, hDlaw⟩ := hb.2 ⟨E, hE, fun τ hτ ↦ by
      rw [hY τ hτ, ← n73b_yJ_eq hτ]; ring⟩
    refine ⟨⟨fun r ↦ FY r + F r, hFY.add hF, fun τ hτ ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · have := hDF τ hτ
      simp only at this ⊢
      rw [n73b_exp_l, mul_add]
      have h2 := hYF τ hτ
      push_cast at this h2 ⊢
      linear_combination this + h2
    · have h1 := hDlaw τ hτ
      have h2 := hW τ hτ
      simp only [pow_one] at h1
      linear_combination h2 + h1

/-- **Corollary J** of v68 (order 3). Let `ω(q) = Σ q^{2n(n+1)}/(q; q²)²_{n+1}`,
`F₃₃(τ) = 2R^{2/3}ω(−R)`, `R = e^{πiτ}`, `c(τ) = (−iτ)^{−1/2}`, and let `N₃₃` be a function with
`F₃₃(τ) = −c(τ)F₃₃(−1/τ) + N₃₃(τ)` (the third line of (W3) of v54). Then
(i) the functions `y` of the shape `R^{2/3}·ps(R)` with the law `y = −c·y(−1/·) + N₃₃` are
exactly `F₃₃ + E(Z)·θ₃χ₀𝔣^{−16}`, `E` entire (and `F₃₃` has this shape);
(ii) `|ω(−R)| ≤ (1 − |R|)^{−1}e^{2/ε}`, `ε = log(1/|R|)`;
(iii) `F₃₃` is the only solution with `|R^{−2/3}y| ≤ C·e^{κ/ε}` for some `κ ≤ 25π²/12` (and
`F₃₃` has this property: `|R^{−2/3}F₃₃| ≤ 2e^{3/ε}`, `3 ≤ 25π²/12`).

Scope: `R^{2/3} = e^{2πiτ/3}`, `ε = π·Im τ` in (iii), `ps(R)` a function holomorphic in the unit
disc, `Z = 𝔣^{−24}`, the bound (ii) for `R ≠ 0`. (W3) enters only through the existence of
`N₃₃`, which is a hypothesis for an arbitrary function `N₃₃`; its form as an integral is not used.
[formalises: v68 Corollary J] -/
theorem n73b_corollaryJ {N : ℂ → ℂ}
    (hW : ∀ τ : ℂ, 0 < τ.im → n73b_F33 τ = -((-I * τ) ^ (-(1 / 2) : ℂ) * n73b_F33 (-1 / τ)) + N τ) :
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → n73b_F33 τ = cexp (2 * π * I * τ / 3) * F (cexp (π * I * τ))) ∧
    (∀ y : ℂ → ℂ, ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → y τ = cexp (2 * π * I * τ / 3) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im → y τ = -((-I * τ) ^ (-(1 / 2) : ℂ) * y (-1 / τ)) + N τ) ↔
      ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
        ∀ τ : ℂ, 0 < τ.im → y τ = n73b_F33 τ + E (weberZ τ) * n73b_yJ τ) ∧
    (∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 →
      ‖n73b_om (-R)‖ ≤ (1 - ‖R‖)⁻¹ * Real.exp (2 / Real.log (1 / ‖R‖))) ∧
    ((∀ τ : ℂ, 0 < τ.im →
        Real.exp (π * (2 / 3 : ℝ) * τ.im) * ‖n73b_F33 τ‖ ≤ 2 * Real.exp (3 / (π * τ.im))) ∧
      (3 : ℝ) ≤ 25 * π ^ 2 / 12 ∧
      ∀ y : ℂ → ℂ, (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
          ∀ τ : ℂ, 0 < τ.im → y τ = cexp (2 * π * I * τ / 3) * F (cexp (π * I * τ))) →
        (∀ τ : ℂ, 0 < τ.im → y τ = -((-I * τ) ^ (-(1 / 2) : ℂ) * y (-1 / τ)) + N τ) →
        ∀ C κ : ℝ, κ ≤ 25 * π ^ 2 / 12 → (∀ τ : ℂ, 0 < τ.im →
          Real.exp (π * (2 / 3 : ℝ) * τ.im) * ‖y τ‖ ≤ C * Real.exp (κ / (π * τ.im))) →
        ∀ τ : ℂ, 0 < τ.im → y τ = n73b_F33 τ) := by
  obtain ⟨FY, hFY, hYF⟩ := n73b_F33_shape
  have h3 := n73b_three_le
  refine ⟨⟨FY, hFY, fun τ hτ ↦ by rw [hYF τ hτ, n73b_exp_l]⟩, n73b_corJ_iff hW,
    fun R hR0 hR ↦ by
      have := n73b_om_bound (neg_ne_zero.2 hR0) (by rwa [norm_neg])
      rwa [norm_neg] at this,
    ⟨fun τ hτ ↦ n73b_F33_bound hτ, by linarith, ?_⟩⟩
  intro y hshape hlaw C κ hκ hbd
  obtain ⟨E, hE, hY⟩ := (n73b_corJ_iff hW y).1 ⟨hshape, hlaw⟩
  set κ' := max κ 3
  have hd := (n65a_theorem55_d (2 / 3) 1 hE (C := max C 0 + 2) (κ := κ') (fun u hu ↦ ?_)).2
    (by
      have : κ' ≤ 25 * π ^ 2 / 12 := max_le hκ (by linarith)
      push_cast; linarith)
  · intro τ hτ
    rw [hY τ hτ, hd]; simp
  · have hD : E (weberZ u) * n65a_y (2 / 3) 1 u = y u - n73b_F33 u := by
      rw [hY u hu, n73b_yJ_eq hu]; ring
    rw [hD]
    have hn := norm_sub_le (y u) (n73b_F33 u)
    have h1 := hbd u hu
    have h2 := n73b_F33_bound hu
    have hk1 : Real.exp (κ / (π * u.im)) ≤ Real.exp (κ' / (π * u.im)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hk2 : Real.exp (3 / (π * u.im)) ≤ Real.exp (κ' / (π * u.im)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    have hC : C * Real.exp (κ / (π * u.im)) ≤ max C 0 * Real.exp (κ' / (π * u.im)) := by
      calc C * Real.exp (κ / (π * u.im)) ≤ max C 0 * Real.exp (κ / (π * u.im)) := by
            gcongr; exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (κ' / (π * u.im)) := by gcongr
    have hpos := Real.exp_pos (π * (2 / 3 : ℝ) * u.im)
    have : Real.exp (π * (2 / 3 : ℝ) * u.im) * ‖y u - n73b_F33 u‖ ≤
        Real.exp (π * (2 / 3 : ℝ) * u.im) * ‖y u‖ +
          Real.exp (π * (2 / 3 : ℝ) * u.im) * ‖n73b_F33 u‖ := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hn hpos.le
    have hm : 0 ≤ max C 0 := le_max_right _ _
    nlinarith

end MockTheta.N73
