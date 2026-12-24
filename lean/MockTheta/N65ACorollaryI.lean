module

public import MockTheta.N65ATheorem55D
public import MockTheta.N55BPropM2
public import MockTheta.N60BLemmaP27
public import QSeries.Analytic.TsumHolo
import Mathlib.Tactic

/-!
# v68 Corollary I: the law of order 2 for `Ŷ = R^{−1/8}𝔪(−R)`

`Ŷ(τ) = R^{−1/8}𝔪(−R)` (`n65a_Yhat`) satisfies the law of Theorem 51,
`Ŷ(τ) + (−iτ)^{−1/2}Ŷ(−1/τ) = N₂(τ)`. The functions of the shape `R^{−1/8}·ps(R)` with this law
are `Ŷ + E(Z)·𝔣³θ₃χ₀`, `E` entire; `|𝔪(−R)| ≤ (5/4)(1 − |R|)^{−2}e^{(½+π²/12)/ε}`; and `Ŷ` is
the only solution with `|R^{1/8}Ŷ₁| ≤ C·e^{κ/ε}` for some `κ ≤ π²/2` (`n65a_corollaryI`).
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N65

open MockTheta.N14 MockTheta.N55 MockTheta.N60

/-! ### The bound for `𝔪` -/

/-- `|𝔪(p)| ≤ (5/4)(1 − |p|)^{−2}·e^{(½+π²/12)/ε}`, `ε = log(1/|p|)` (as `n60b_frakm_le`, with
`|(p; p²)_∞| ≤ e^{1/(2ε)}` in place of the factor `|(p; p²)_∞|²`). -/
lemma n65a_frakm_le {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    ‖n14_frakm p‖ ≤
      5 / (4 * (1 - ‖p‖) ^ 2) * Real.exp ((1 / 2 + π ^ 2 / 12) / Real.log (1 / ‖p‖)) := by
  set ρ := ‖p‖ with hρdef
  have hρ0 : 0 < ρ := norm_pos_iff.2 hp0
  set ε := Real.log (1 / ρ) with hε
  have hεpos : 0 < ε := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ0, hp⟩)
  set B : ℂ := 1 + 4 * ∑' n : ℕ, p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1)) with hB
  have hE := QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hp
  have hS := QSeries.Analytic.qPochhammerInf_split_sq p hp
  have hS' : qPochhammerInf p p = qPochhammerInf p (p ^ 2) * qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [hS, show p * p = p ^ 2 by ring]
  have hQ2 := QSeries.AppellLerch.qPochhammerInf_sq_ne_zero hp
  have hO : qPochhammerInf p (p ^ 2) ≠ 0 := by
    intro h; rw [h, mul_zero] at hE; exact zero_ne_one hE
  have hid : n14_frakm p = B * qPochhammerInf p (p ^ 2) / (4 * qPochhammerInf (p ^ 2) (p ^ 2)) := by
    rw [n14_frakm_eq hp0 hp, hS', ← hB]
    have hN' : qPochhammerInf (-p) p = (qPochhammerInf p (p ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left hE
    rw [hN']
    field_simp
  have hBle : ‖B‖ ≤ 5 / (1 - ρ) ^ 2 := by
    have h1ρ : 0 < 1 - ρ := by linarith
    have hterm : ∀ n : ℕ, ‖p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1))‖ ≤
        ρ ^ (n + 1) / (1 - ρ) := by
      intro n
      rw [norm_div, norm_pow]
      have hden : 1 - ρ ≤ ‖1 + p ^ (n + 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-(p ^ (n + 1)))
        rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
        have : ρ ^ (n + 1) ≤ ρ := pow_le_of_le_one hρ0.le hp.le (by omega)
        linarith
      have hexp : n + 1 ≤ (n + 1) * (n + 2) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
      exact div_le_div₀ (pow_nonneg hρ0.le _) (pow_le_pow_of_le_one hρ0.le hp.le hexp) h1ρ hden
    have hg : HasSum (fun n : ℕ ↦ ρ ^ (n + 1) / (1 - ρ)) (ρ / (1 - ρ) / (1 - ρ)) := by
      have := (hasSum_geometric_of_lt_one hρ0.le hp).mul_left ρ
      have := this.div_const (1 - ρ)
      convert this using 1
      · ext n; rw [pow_succ]; ring
      · field_simp
    have hs := tsum_of_norm_bounded hg hterm
    calc ‖B‖ ≤ 1 + 4 * (ρ / (1 - ρ) / (1 - ρ)) := by
          rw [hB]
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
          gcongr
      _ ≤ 5 / (1 - ρ) ^ 2 := by
          rw [div_div, ← pow_two, ← sub_nonneg]
          have : 5 / (1 - ρ) ^ 2 - (1 + 4 * (ρ / (1 - ρ) ^ 2)) =
              (5 - (1 - ρ) ^ 2 - 4 * ρ) / (1 - ρ) ^ 2 := by field_simp; ring
          rw [this]
          apply div_nonneg _ (by positivity)
          nlinarith
  have hOle : ‖qPochhammerInf p (p ^ 2)‖ ≤ Real.exp (1 / (2 * ε)) := by
    have h := QSeries.Analytic.norm_qPochhammerInf_le_exp_of_le (a := p) (q := p ^ 2) (α := ρ)
      (ρ := ρ ^ 2) le_rfl (by rw [norm_pow]) (by nlinarith)
    refine h.trans (Real.exp_le_exp.2 ?_)
    have := n60b_geom2_le hρ0 hp
    rw [← hε] at this
    have h2 : ρ / (1 - ρ ^ 2) = (2 * ρ / (1 - ρ ^ 2)) / 2 := by ring
    rw [h2, show 1 / (2 * ε) = (1 / ε) / 2 by field_simp]
    linarith
  have hQle := n60b_qPochInf_sq_ge hp0 hp
  rw [← hρdef, ← hε] at hQle
  rw [hid, norm_div, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hexp : Real.exp ((1 / 2 + π ^ 2 / 12) / ε) =
      Real.exp (1 / (2 * ε)) / Real.exp (-(π ^ 2 / (12 * ε))) := by
    rw [← Real.exp_sub]; congr 1; field_simp; ring
  rw [hexp]
  have h1ρ : 0 < 1 - ρ := by linarith
  calc ‖B‖ * ‖qPochhammerInf p (p ^ 2)‖ / (4 * ‖qPochhammerInf (p ^ 2) (p ^ 2)‖)
      ≤ 5 / (1 - ρ) ^ 2 * Real.exp (1 / (2 * ε)) / (4 * Real.exp (-(π ^ 2 / (12 * ε)))) := by
        gcongr
    _ = _ := by field_simp

/-! ### `𝔪` as a holomorphic function of `p` -/

/-- `𝔪(p) = [1 + 4Σ p^{(n+1)(n+2)/2}/(1 + p^{n+1})]/(4(−p; p)²_∞(p; p)_∞)`, holomorphic for
`|p| < 1` (including `p = 0`). -/
def n65a_frakmR (p : ℂ) : ℂ :=
  (1 + 4 * ∑' n : ℕ, p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1))) /
    (4 * qPochhammerInf (-p) p ^ 2 * qPochhammerInf p p)

lemma n65a_one_add_pow_ne_zero {p : ℂ} (hp : ‖p‖ < 1) (n : ℕ) : 1 + p ^ (n + 1) ≠ 0 := by
  intro h
  have h1 : p ^ (n + 1) = -1 := by linear_combination h
  have h2 : ‖p ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  rw [h1, norm_neg, norm_one] at h2; exact lt_irrefl _ h2

lemma n65a_differentiableOn_lambert : DifferentiableOn ℂ
    (fun p : ℂ ↦ ∑' n : ℕ, p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1))) (ball 0 1) := by
  refine QSeries.Analytic.differentiableOn_tsum_of_locally_bounded fun x hx ↦ ?_
  have hx1 : ‖x‖ < 1 := by simpa using hx
  set ρ₁ := (1 + ‖x‖) / 2
  have hρ₁ : ρ₁ < 1 := by simp only [ρ₁]; linarith
  have hρ₀ : 0 ≤ ρ₁ := by positivity
  refine ⟨(1 - ‖x‖) / 2, by linarith, fun n ↦ ρ₁ ^ (n + 1) / (1 - ρ₁), ?_, fun n ↦ ?_,
    fun n y hy ↦ ?_⟩
  · exact ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left ρ₁).div_const (1 - ρ₁) |>.congr
      fun n ↦ by rw [pow_succ]; ring
  · intro y hy
    have hy1 : ‖y‖ < 1 := by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy; linarith
    have : DifferentiableAt ℂ (fun p : ℂ ↦ p ^ ((n + 1) * (n + 2) / 2) / (1 + p ^ (n + 1))) y :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) (n65a_one_add_pow_ne_zero hy1 n)
    exact this.differentiableWithinAt
  · have hyρ : ‖y‖ ≤ ρ₁ := by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy; simp only [ρ₁]; linarith
    have hy1 : ‖y‖ < 1 := lt_of_le_of_lt hyρ hρ₁
    rw [norm_div, norm_pow]
    have hden : 1 - ρ₁ ≤ ‖1 + y ^ (n + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(y ^ (n + 1)))
      rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
      have : ‖y‖ ^ (n + 1) ≤ ‖y‖ := pow_le_of_le_one (norm_nonneg _) hy1.le (by omega)
      linarith
    have hexp : n + 1 ≤ (n + 1) * (n + 2) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    calc ‖y‖ ^ ((n + 1) * (n + 2) / 2) / ‖1 + y ^ (n + 1)‖ ≤ ‖y‖ ^ (n + 1) / (1 - ρ₁) :=
          div_le_div₀ (pow_nonneg (norm_nonneg _) _)
            (pow_le_pow_of_le_one (norm_nonneg _) hy1.le hexp) (by linarith) hden
      _ ≤ ρ₁ ^ (n + 1) / (1 - ρ₁) := by gcongr

lemma n65a_qPoch_self_ne_zero {p : ℂ} (hp : ‖p‖ < 1) : qPochhammerInf p p ≠ 0 := by
  refine QSeries.Analytic.qPochhammerInf_ne_zero p hp fun i h ↦ ?_
  have : ‖p * p ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖p‖ * ‖p‖ ^ i ≤ ‖p‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
      _ < 1 := by simpa using hp
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n65a_differentiableOn_frakmR : DifferentiableOn ℂ n65a_frakmR (ball 0 1) := by
  intro p hp
  have hp1 : ‖p‖ < 1 := by simpa using hp
  have hd1 : DifferentiableAt ℂ (fun p : ℂ ↦ qPochhammerInf (-p) p) p :=
    n65a_differentiableAt_poch (a := fun p ↦ -p) (q := id) (by fun_prop) differentiableAt_id hp1
  have hd2 : DifferentiableAt ℂ (fun p : ℂ ↦ qPochhammerInf p p) p :=
    n65a_differentiableAt_poch (a := id) (q := id) differentiableAt_id differentiableAt_id hp1
  have hL := n65a_differentiableOn_lambert.differentiableAt (isOpen_ball.mem_nhds hp)
  have hne : 4 * qPochhammerInf (-p) p ^ 2 * qPochhammerInf p p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (n65a_P2_ne_zero hp)))
      (n65a_qPoch_self_ne_zero hp1)
  exact (((differentiableAt_const _).add ((differentiableAt_const _).mul hL)).div
    (((differentiableAt_const _).mul (hd1.pow 2)).mul hd2) hne).differentiableWithinAt

/-! ### `Ŷ` -/

/-- `Ŷ(τ) = R^{−1/8}𝔪(−R)`, `R = e^{πiτ}`. -/
def n65a_Yhat (u : ℂ) : ℂ := cexp (-(π * I * u / 8)) * n14_frakm (-cexp (π * I * u))

/-- `𝔣³θ₃χ₀ = y_{−1/8,−}`. -/
def n65a_yI (u : ℂ) : ℂ := weberF u ^ 3 * jacobiTheta u * n65a_chi0 u

lemma n65a_yI_eq {u : ℂ} (hu : 0 < u.im) : n65a_yI u = n65a_y (-1 / 8) 1 u := by
  have h := weberFpow_intCast 3 hu
  rw [show ((3 : ℤ) : ℝ) = -24 * (-1 / 8) by norm_num] at h
  rw [n65a_yI, n65a_y, h]; simp; ring

lemma n65a_Yhat_law {u : ℂ} (hu : 0 < u.im) :
    n65a_Yhat u + (-I * u) ^ (-(1 / 2) : ℂ) * n65a_Yhat (-1 / u) = n55b_N2 u := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hu; exact lt_irrefl _ hu
  rw [← n55b_theorem51 hu, n65a_Yhat, n65a_Yhat]
  have h1 : cexp (-(π * I * (-1 / u) / 8)) = cexp (π * I / (8 * u)) := by
    congr 1; field_simp
  have h2 : cexp (π * I * (-1 / u)) = cexp (-(π * I / u)) := by congr 1; field_simp
  rw [h1, h2]; ring

lemma n65a_cexp_ne_zero_mem {u : ℂ} (hu : 0 < u.im) :
    -cexp (π * I * u) ≠ 0 ∧ ‖-cexp (π * I * u)‖ < 1 := by
  refine ⟨neg_ne_zero.2 (Complex.exp_ne_zero _), ?_⟩
  rw [norm_neg]; simpa using cexp_pi_mem_ball hu

lemma n65a_Yhat_shape : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
    ∀ τ : ℂ, 0 < τ.im →
      n65a_Yhat τ = cexp (π * I * ((-1 / 8 : ℝ) : ℂ) * τ) * F (cexp (π * I * τ)) := by
  refine ⟨fun r ↦ n65a_frakmR (-r), fun r hr ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hr' : -r ∈ ball (0 : ℂ) 1 := by simpa using hr
    exact ((n65a_differentiableOn_frakmR.differentiableAt (isOpen_ball.mem_nhds hr')).comp r
      differentiableAt_id.neg).differentiableWithinAt
  · obtain ⟨h0, h1⟩ := n65a_cexp_ne_zero_mem hτ
    rw [n65a_Yhat, n14_frakm_eq h0 h1]
    simp only [n65a_frakmR]
    congr 2; push_cast; ring

/-- `(1 − |R|)^{−2} ≤ 4e^{1/ε}`, `ε = log(1/|R|)`. -/
lemma n65a_inv_one_sub_sq_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    1 / (1 - ρ) ^ 2 ≤ 4 * Real.exp (1 / Real.log (1 / ρ)) := by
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
  have h4 : 1 / (1 - ρ) ^ 2 ≤ (1 + 1 / ε) ^ 2 := by
    have hpos : 0 < ε / (1 + ε) := by positivity
    calc 1 / (1 - ρ) ^ 2 ≤ 1 / (ε / (1 + ε)) ^ 2 := by gcongr
      _ = (1 + 1 / ε) ^ 2 := by field_simp; ring
  have h5 := Real.quadratic_le_exp_of_nonneg (x := 1 / ε) (by positivity)
  nlinarith [sq_nonneg (1 / ε)]

/-- `|R^{1/8}Ŷ| ≤ 5e^{(3/2+π²/12)/ε}`. -/
lemma n65a_Yhat_bound {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (π * I * τ / 8) * n65a_Yhat τ‖ ≤ 5 * Real.exp ((3 / 2 + π ^ 2 / 12) / (π * τ.im)) := by
  obtain ⟨h0, h1⟩ := n65a_cexp_ne_zero_mem hτ
  have hR : ‖-cexp (π * I * τ)‖ = Real.exp (-(π * τ.im)) := by
    rw [norm_neg, Complex.norm_exp]; congr 1; simp
  have hε : Real.log (1 / ‖-cexp (π * I * τ)‖) = π * τ.im := by
    rw [hR, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hc : cexp (π * I * τ / 8) * n65a_Yhat τ = n14_frakm (-cexp (π * I * τ)) := by
    rw [n65a_Yhat, ← mul_assoc, ← Complex.exp_add]; simp
  rw [hc]
  refine (n65a_frakm_le h0 h1).trans ?_
  have hρ0 : 0 < ‖-cexp (π * I * τ)‖ := norm_pos_iff.2 h0
  have h4 := n65a_inv_one_sub_sq_le hρ0 h1
  rw [hε] at h4 ⊢
  have he : Real.exp ((3 / 2 + π ^ 2 / 12) / (π * τ.im)) =
      Real.exp (1 / (π * τ.im)) * Real.exp ((1 / 2 + π ^ 2 / 12) / (π * τ.im)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [he]
  have hpos := Real.exp_pos ((1 / 2 + π ^ 2 / 12) / (π * τ.im))
  calc 5 / (4 * (1 - ‖-cexp (π * I * τ)‖) ^ 2) * Real.exp ((1 / 2 + π ^ 2 / 12) / (π * τ.im)) =
      5 / 4 * (1 / (1 - ‖-cexp (π * I * τ)‖) ^ 2) *
        Real.exp ((1 / 2 + π ^ 2 / 12) / (π * τ.im)) := by
          have : (1 - ‖-cexp (π * I * τ)‖) ≠ 0 := by linarith
          field_simp
    _ ≤ 5 / 4 * (4 * Real.exp (1 / (π * τ.im))) *
        Real.exp ((1 / 2 + π ^ 2 / 12) / (π * τ.im)) := by gcongr
    _ = _ := by ring

lemma n65a_three_halves_le : 3 / 2 + π ^ 2 / 12 ≤ π ^ 2 / 2 := by
  nlinarith [Real.pi_gt_three]

lemma n65a_exp_l (τ : ℂ) :
    cexp (-(π * I * τ / 8)) = cexp (π * I * ((-1 / 8 : ℝ) : ℂ) * τ) := by
  congr 1; push_cast; ring

/-- The solutions of the law of order 2 with the shape `R^{−1/8}·ps(R)`. -/
lemma n65a_corI_iff (Y₁ : ℂ → ℂ) :
    ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → Y₁ τ = cexp (-(π * I * τ / 8)) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im → Y₁ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * Y₁ (-1 / τ) = n55b_N2 τ) ↔
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ τ : ℂ, 0 < τ.im → Y₁ τ = n65a_Yhat τ + E (weberZ τ) * n65a_yI τ := by
  obtain ⟨FY, hFY, hYF⟩ := n65a_Yhat_shape
  have hb := n65a_theorem55_b (-1 / 8) (le_refl 1) (fun τ ↦ Y₁ τ - n65a_Yhat τ)
  constructor
  · rintro ⟨⟨F, hF, hYF₁⟩, hlaw⟩
    obtain ⟨E, hE, hD⟩ := hb.1 ⟨⟨fun r ↦ F r - FY r, hF.sub hFY, fun τ hτ ↦ by
      simp only; rw [hYF₁ τ hτ, hYF τ hτ, n65a_exp_l]; ring⟩, fun τ hτ ↦ by
      have h1 := hlaw τ hτ
      have h2 := n65a_Yhat_law hτ
      linear_combination h1 - h2⟩
    refine ⟨E, hE, fun τ hτ ↦ ?_⟩
    have := hD τ hτ
    rw [n65a_yI_eq hτ]; linear_combination this
  · rintro ⟨E, hE, hY⟩
    obtain ⟨⟨F, hF, hDF⟩, hDlaw⟩ := hb.2 ⟨E, hE, fun τ hτ ↦ by
      rw [hY τ hτ, ← n65a_yI_eq hτ]; ring⟩
    refine ⟨⟨fun r ↦ FY r + F r, hFY.add hF, fun τ hτ ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · have := hDF τ hτ
      simp only at this ⊢
      rw [← n65a_exp_l] at this
      rw [mul_add, ← this, hYF τ hτ, ← n65a_exp_l]; ring
    · have h1 := hDlaw τ hτ
      have h2 := n65a_Yhat_law hτ
      linear_combination h2 + h1

/-- **Corollary I** of v68. Let `Ŷ(τ) = R^{−1/8}𝔪(−R)`, `R = e^{πiτ}`, `c(τ) = (−iτ)^{−1/2}`.
(o) `Ŷ` has the shape `R^{−1/8}·ps(R)` and satisfies the law `Ŷ(τ) + c(τ)Ŷ(−1/τ) = N₂(τ)` of
Theorem 51;
(i) the functions `Ŷ₁` of this shape with this law are exactly `Ŷ + E(Z)·𝔣³θ₃χ₀`, `E` entire;
(ii) `|𝔪(−R)| ≤ (5/4)(1 − |R|)^{−2}e^{(½+π²/12)/ε}`, `ε = log(1/|R|)`;
(iii) `Ŷ` is the only solution with `|R^{1/8}Ŷ₁| ≤ C·e^{κ/ε}` for some `κ ≤ π²/2`
(and `Ŷ` has this property: `|R^{1/8}Ŷ| ≤ 5e^{(3/2+π²/12)/ε}`, `3/2 + π²/12 ≤ π²/2`).

Scope: `R^{±1/8} = e^{±πiτ/8}`, `ε = π·Im τ`, `ps(R)` a function holomorphic in the unit disc,
`𝔪 = n14_frakm`, `N₂ = n55b_N2`, `Z = 𝔣^{−24}`; the bound (ii) for `R ≠ 0`.
[formalises: v68 Corollary I] -/
theorem n65a_corollaryI :
    ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → n65a_Yhat τ = cexp (-(π * I * τ / 8)) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im →
        n65a_Yhat τ + (-I * τ) ^ (-(1 / 2) : ℂ) * n65a_Yhat (-1 / τ) = n55b_N2 τ) ∧
    (∀ Y₁ : ℂ → ℂ, ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → Y₁ τ = cexp (-(π * I * τ / 8)) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im → Y₁ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * Y₁ (-1 / τ) = n55b_N2 τ) ↔
      ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
        ∀ τ : ℂ, 0 < τ.im → Y₁ τ = n65a_Yhat τ + E (weberZ τ) * n65a_yI τ) ∧
    (∀ R : ℂ, R ≠ 0 → ‖R‖ < 1 → ‖n14_frakm (-R)‖ ≤
      5 / (4 * (1 - ‖R‖) ^ 2) * Real.exp ((1 / 2 + π ^ 2 / 12) / Real.log (1 / ‖R‖))) ∧
    ((∀ τ : ℂ, 0 < τ.im →
        ‖cexp (π * I * τ / 8) * n65a_Yhat τ‖ ≤ 5 * Real.exp ((3 / 2 + π ^ 2 / 12) / (π * τ.im))) ∧
      3 / 2 + π ^ 2 / 12 ≤ π ^ 2 / 2 ∧
      ∀ Y₁ : ℂ → ℂ, (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
          ∀ τ : ℂ, 0 < τ.im → Y₁ τ = cexp (-(π * I * τ / 8)) * F (cexp (π * I * τ))) →
        (∀ τ : ℂ, 0 < τ.im → Y₁ τ + (-I * τ) ^ (-(1 / 2) : ℂ) * Y₁ (-1 / τ) = n55b_N2 τ) →
        ∀ C κ : ℝ, κ ≤ π ^ 2 / 2 → (∀ τ : ℂ, 0 < τ.im →
          ‖cexp (π * I * τ / 8) * Y₁ τ‖ ≤ C * Real.exp (κ / (π * τ.im))) →
        ∀ τ : ℂ, 0 < τ.im → Y₁ τ = n65a_Yhat τ) := by
  obtain ⟨FY, hFY, hYF⟩ := n65a_Yhat_shape
  refine ⟨⟨⟨FY, hFY, fun τ hτ ↦ by rw [hYF τ hτ, n65a_exp_l]⟩, fun τ hτ ↦ n65a_Yhat_law hτ⟩,
    n65a_corI_iff, fun R hR0 hR ↦ n65a_frakm_le (neg_ne_zero.2 hR0) (by rwa [norm_neg]) |>.trans
      (by rw [norm_neg]), ⟨fun τ hτ ↦ n65a_Yhat_bound hτ, n65a_three_halves_le, ?_⟩⟩
  intro Y₁ hshape hlaw C κ hκ hbd
  obtain ⟨E, hE, hY⟩ := (n65a_corI_iff Y₁).1 ⟨hshape, hlaw⟩
  set κ' := max κ (3 / 2 + π ^ 2 / 12)
  have hd := (n65a_theorem55_d (-1 / 8) 1 hE (C := max C 0 + 5) (κ := κ') (fun u hu ↦ ?_)).2
    (by
      have : κ' ≤ π ^ 2 / 2 := max_le hκ n65a_three_halves_le
      norm_num; linarith)
  · intro τ hτ
    rw [hY τ hτ, hd]; simp
  · have hn : Real.exp (π * (-1 / 8 : ℝ) * u.im) = ‖cexp (π * I * u / 8)‖ := by
      rw [Complex.norm_exp]; congr 1; simp; ring
    have hD : cexp (π * I * u / 8) * (E (weberZ u) * n65a_y (-1 / 8) 1 u) =
        cexp (π * I * u / 8) * Y₁ u - cexp (π * I * u / 8) * n65a_Yhat u := by
      rw [hY u hu, n65a_yI_eq hu]; ring
    rw [hn, ← norm_mul, hD]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hbd u hu
    have h2 := n65a_Yhat_bound hu
    have hk1 : Real.exp (κ / (π * u.im)) ≤ Real.exp (κ' / (π * u.im)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    have hk2 : Real.exp ((3 / 2 + π ^ 2 / 12) / (π * u.im)) ≤ Real.exp (κ' / (π * u.im)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    have hC : C * Real.exp (κ / (π * u.im)) ≤ max C 0 * Real.exp (κ' / (π * u.im)) := by
      calc C * Real.exp (κ / (π * u.im)) ≤ max C 0 * Real.exp (κ / (π * u.im)) := by
            gcongr; exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (κ' / (π * u.im)) := by gcongr
    nlinarith

end MockTheta.N65
