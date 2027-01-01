module

public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# The `S`-transformation of theta pairs `(z; q)_∞(q/z; q)_∞`

For `Im σ > 0`, `q = e(σ)`, `q' = e(σ')`, `σ' = −1/σ`, `e(x) = e^{2πix}` (`qOf`) and any
`c ∈ ℂ`, with `B₂(c) = c² − c + 1/6`:

* `pairPlus_S`: `(e(cσ); q)_∞(e((1 − c)σ); q)_∞ =
  2 sin(πc)·e^{πiσ'/6 − πiσB₂(c)}·(q'e(c); q')_∞(q'e(−c); q')_∞`;
* `pairMinus_S`: `(−e(cσ); q)_∞(−e((1 − c)σ); q)_∞ =
  e^{−πiσ'/12 − πiσB₂(c)}·(q'^{1/2}e(c); q')_∞(q'^{1/2}e(−c); q')_∞`.

Both follow from the `S`-law of the odd Jacobi theta function (`oddTheta_S`), Jacobi's triple
product (`oddTheta_eq_jtp`) and `η(−1/σ) = (−iσ)^{1/2}η(σ)` (`qPochhammerInf_self_dual`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic

lemma im_neg_one_div_pos_aux {σ : ℂ} (hσ : 0 < σ.im) : 0 < (-1 / σ).im := by
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h, zero_im] at hσ; exact lt_irrefl _ hσ
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hσ (normSq_pos.2 hσ0)

lemma qOf_eq_cexp (x : ℂ) : qOf x = cexp (2 * π * I * x) := rfl

lemma qPochhammerInf_qOf_ne_zero_aux {σ : ℂ} (hσ : 0 < σ.im) : (qOf σ; qOf σ)_∞ ≠ 0 := by
  have hq := norm_qOf_lt_one hσ
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have : ‖qOf σ * qOf σ ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hq
  rw [h, norm_one] at this; exact lt_irrefl _ this

/-- `(−iσ)^{1/2}·(q; q)_∞ ≠ 0`. -/
lemma sqrt_mul_eta_ne_zero {σ : ℂ} (hσ : 0 < σ.im) :
    (-I * σ) ^ (1 / 2 : ℂ) * (qOf σ; qOf σ)_∞ ≠ 0 := by
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h, zero_im] at hσ; exact lt_irrefl _ hσ
  refine mul_ne_zero ?_ (qPochhammerInf_qOf_ne_zero_aux hσ)
  rw [Ne, cpow_eq_zero_iff]
  exact fun h ↦ hσ0 (by simpa using h.1)

/-- The theta pair at `z = e(u + σ)` in terms of the dual variable. -/
lemma jtp_S_aux (u : ℂ) {σ : ℂ} (hσ : 0 < σ.im) :
    -I * (-I * σ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / σ) *
        cexp (π * I * σ / 4 + π * I * (u + 1 / 2)) * jtp (qOf σ * qOf u) (qOf σ) =
      cexp (π * I * (-1 / σ) / 4 + π * I * (u / σ + 1 / 2)) *
        jtp (qOf (-1 / σ) * qOf (u / σ)) (qOf (-1 / σ)) := by
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h, zero_im] at hσ; exact lt_irrefl _ hσ
  have h1 := oddTheta_eq_jtp u hσ
  have h2 := oddTheta_eq_jtp (u / σ) (im_neg_one_div_pos_aux hσ)
  have h3 := oddTheta_S u hσ0
  rw [← h2, h3, h1]; ring

/-- `1 − e(−c) = 2i·sin(πc)·e^{−πic}`. -/
lemma one_sub_qOf_neg (c : ℂ) :
    1 - qOf (-c) = 2 * I * Complex.sin (π * c) * cexp (-(π * I * c)) := by
  rw [Complex.sin]
  have e1 : cexp (-(π * c) * I) * cexp (-(π * I * c)) = qOf (-c) := by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  have e2 : cexp (π * c * I) * cexp (-(π * I * c)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  linear_combination (-(I ^ 2)) * e1 + I ^ 2 * e2 + (1 - qOf (-c)) * Complex.I_sq

lemma cexp_pi_half_I : cexp (π * I / 2) = I := by
  rw [show π * I / 2 = (π / 2 : ℂ) * I by ring]; exact Complex.exp_pi_div_two_mul_I

/-- `(e(cσ); q)_∞(e((1 − c)σ); q)_∞ = 2 sin(πc)·e^{πiσ'/6 − πiσB₂(c)}·(q'e(c); q')_∞(q'e(−c);
q')_∞` with `q = e(σ)`, `q' = e(−1/σ)`. -/
theorem pairPlus_S (c : ℂ) {σ : ℂ} (hσ : 0 < σ.im) :
    (qOf (c * σ); qOf σ)_∞ * (qOf ((1 - c) * σ); qOf σ)_∞ =
      2 * Complex.sin (π * c) *
        cexp (π * I * (-1 / σ) / 6 - π * I * σ * (c ^ 2 - c + 1 / 6)) *
        ((qOf (-1 / σ) * qOf c; qOf (-1 / σ))_∞ * (qOf (-1 / σ) * qOf (-c); qOf (-1 / σ))_∞) := by
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h, zero_im] at hσ; exact lt_irrefl _ hσ
  have hq' := norm_qOf_lt_one (im_neg_one_div_pos_aux hσ)
  set σ' := -1 / σ with hσ'
  have hA := jtp_S_aux ((c - 1) * σ) hσ
  have hE := qPochhammerInf_self_dual hσ
  rw [← hσ'] at hE hA
  have hz : qOf σ * qOf ((c - 1) * σ) = qOf (c * σ) := by rw [← qOf_add]; congr 1; ring
  have hz' : qOf σ' * qOf ((c - 1) * σ / σ) = qOf σ' * qOf c := by
    rw [show (c - 1) * σ / σ = c - 1 by field_simp, ← qOf_add_one_eq (c - 1), sub_add_cancel]
  rw [hz, hz'] at hA
  have j1 : jtp (qOf (c * σ)) (qOf σ) =
      (qOf σ; qOf σ)_∞ * ((qOf (c * σ); qOf σ)_∞ * (qOf ((1 - c) * σ); qOf σ)_∞) := by
    rw [jtp, mul_assoc]; congr 3
    rw [div_eq_iff (qOf_ne_zero _), ← qOf_add]; congr 1; ring
  have j2 : jtp (qOf σ' * qOf c) (qOf σ') = (qOf σ'; qOf σ')_∞ * (1 - qOf (-c)) *
      ((qOf σ' * qOf c; qOf σ')_∞ * (qOf σ' * qOf (-c); qOf σ')_∞) := by
    have e : qOf σ' / (qOf σ' * qOf c) = qOf (-c) := by
      rw [div_eq_iff (mul_ne_zero (qOf_ne_zero _) (qOf_ne_zero _)),
        show qOf (-c) * (qOf σ' * qOf c) = qOf σ' * (qOf (-c) * qOf c) by ring, ← qOf_add,
        neg_add_cancel, show qOf 0 = 1 by simp [qOf], mul_one]
    rw [jtp, e, qPochhammerInf_eq_one_sub_mul (qOf (-c)) hq', mul_comm (qOf (-c)) (qOf σ')]
    ring
  rw [j1, j2, one_sub_qOf_neg] at hA
  set P := (qOf (c * σ); qOf σ)_∞ * (qOf ((1 - c) * σ); qOf σ)_∞
  set R := (qOf σ' * qOf c; qOf σ')_∞ * (qOf σ' * qOf (-c); qOf σ')_∞
  set s := (-I * σ) ^ (1 / 2 : ℂ)
  set η := (qOf σ; qOf σ)_∞
  set η' := (qOf σ'; qOf σ')_∞
  have hne : s * η ≠ 0 := sqrt_mul_eta_ne_zero hσ
  -- the exponential identity
  have hX : cexp (π * I * σ' / 4 + π * I * ((c - 1) * σ / σ + 1 / 2)) *
      (qOf (σ / 24) * (2 * I * Complex.sin (π * c) * cexp (-(π * I * c)))) =
      -I * cexp (π * I * ((c - 1) * σ) ^ 2 / σ) *
        cexp (π * I * σ / 4 + π * I * ((c - 1) * σ + 1 / 2)) * qOf (σ' / 24) *
        (2 * Complex.sin (π * c) * cexp (π * I * σ' / 6 - π * I * σ * (c ^ 2 - c + 1 / 6))) := by
    have hL : cexp (π * I * σ' / 4 + π * I * ((c - 1) * σ / σ + 1 / 2)) *
        (qOf (σ / 24) * (2 * I * Complex.sin (π * c) * cexp (-(π * I * c)))) =
        2 * Complex.sin (π * c) * I * cexp (π * I * σ' / 4 + π * I * ((c - 1) * σ / σ + 1 / 2) +
          2 * π * I * (σ / 24) + -(π * I * c)) := by
      rw [qOf_eq_cexp]; simp only [Complex.exp_add]; ring
    have hR : -I * cexp (π * I * ((c - 1) * σ) ^ 2 / σ) *
        cexp (π * I * σ / 4 + π * I * ((c - 1) * σ + 1 / 2)) * qOf (σ' / 24) *
        (2 * Complex.sin (π * c) * cexp (π * I * σ' / 6 - π * I * σ * (c ^ 2 - c + 1 / 6))) =
        2 * Complex.sin (π * c) * I * -cexp (π * I * ((c - 1) * σ) ^ 2 / σ +
          (π * I * σ / 4 + π * I * ((c - 1) * σ + 1 / 2)) + 2 * π * I * (σ' / 24) +
          (π * I * σ' / 6 - π * I * σ * (c ^ 2 - c + 1 / 6))) := by
      rw [qOf_eq_cexp]; simp only [Complex.exp_add]; ring
    rw [hL, hR, neg_cexp']
    congr 2
    rw [hσ']; field_simp; ring
  -- combine
  set eA2 := cexp (π * I * σ' / 4 + π * I * ((c - 1) * σ / σ + 1 / 2))
  set eX := cexp (π * I * ((c - 1) * σ) ^ 2 / σ)
  set eA1 := cexp (π * I * σ / 4 + π * I * ((c - 1) * σ + 1 / 2))
  set eZ := cexp (π * I * σ' / 6 - π * I * σ * (c ^ 2 - c + 1 / 6))
  set sn := 2 * I * Complex.sin (π * c) * cexp (-(π * I * c))
  have hu : -I * eX * eA1 * qOf (σ' / 24) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (qOf_ne_zero _)
    simp
  have key : (s * η) * (-I * eX * eA1 * qOf (σ' / 24)) *
      (P - 2 * Complex.sin (π * c) * eZ * R) = 0 := by
    linear_combination (qOf (σ' / 24)) * hA + (eA2 * sn * R) * hE + (s * η * R) * hX
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (mul_ne_zero hne hu)
  · exact sub_eq_zero.1 h

/-- `(−e(cσ); q)_∞(−e((1 − c)σ); q)_∞ = e^{−πiσ'/12 − πiσB₂(c)}·(q'^{1/2}e(c); q')_∞
(q'^{1/2}e(−c); q')_∞` with `q = e(σ)`, `q' = e(σ')`, `σ' = −1/σ`, `q'^{1/2} = e(σ'/2)`
(and `−e(x) = e(x + 1/2)`). -/
theorem pairMinus_S (c : ℂ) {σ : ℂ} (hσ : 0 < σ.im) :
    (qOf (c * σ + 1 / 2); qOf σ)_∞ * (qOf ((1 - c) * σ + 1 / 2); qOf σ)_∞ =
      cexp (-(π * I * (-1 / σ) / 12) - π * I * σ * (c ^ 2 - c + 1 / 6)) *
        ((qOf (-1 / σ / 2) * qOf c; qOf (-1 / σ))_∞ *
          (qOf (-1 / σ / 2) * qOf (-c); qOf (-1 / σ))_∞) := by
  have hσ0 : σ ≠ 0 := fun h ↦ by rw [h, zero_im] at hσ; exact lt_irrefl _ hσ
  set σ' := -1 / σ with hσ'
  have hA := jtp_S_aux ((c - 1) * σ + 1 / 2) hσ
  have hE := qPochhammerInf_self_dual hσ
  rw [← hσ'] at hE hA
  have hz : qOf σ * qOf ((c - 1) * σ + 1 / 2) = qOf (c * σ + 1 / 2) := by
    rw [← qOf_add]; congr 1; ring
  have hz' : qOf σ' * qOf (((c - 1) * σ + 1 / 2) / σ) = qOf (σ' / 2) * qOf c := by
    rw [← qOf_add, ← qOf_add, show σ' + ((c - 1) * σ + 1 / 2) / σ = σ' / 2 + c - 1 by
      rw [hσ']; field_simp; ring, ← qOf_add_one_eq (σ' / 2 + c - 1), sub_add_cancel]
  rw [hz, hz'] at hA
  have j1 : jtp (qOf (c * σ + 1 / 2)) (qOf σ) = (qOf σ; qOf σ)_∞ *
      ((qOf (c * σ + 1 / 2); qOf σ)_∞ * (qOf ((1 - c) * σ + 1 / 2); qOf σ)_∞) := by
    rw [jtp, mul_assoc]; congr 3
    rw [div_eq_iff (qOf_ne_zero _), ← qOf_add,
      show (1 - c) * σ + 1 / 2 + (c * σ + 1 / 2) = σ + 1 by ring, qOf_add_one_eq]
  have j2 : jtp (qOf (σ' / 2) * qOf c) (qOf σ') = (qOf σ'; qOf σ')_∞ *
      ((qOf (σ' / 2) * qOf c; qOf σ')_∞ * (qOf (σ' / 2) * qOf (-c); qOf σ')_∞) := by
    rw [jtp, mul_assoc]; congr 3
    rw [div_eq_iff (mul_ne_zero (qOf_ne_zero _) (qOf_ne_zero _))]
    simp only [← qOf_add]; congr 1; ring
  rw [j1, j2] at hA
  set P := (qOf (c * σ + 1 / 2); qOf σ)_∞ * (qOf ((1 - c) * σ + 1 / 2); qOf σ)_∞
  set R := (qOf (σ' / 2) * qOf c; qOf σ')_∞ * (qOf (σ' / 2) * qOf (-c); qOf σ')_∞
  set s := (-I * σ) ^ (1 / 2 : ℂ)
  set η := (qOf σ; qOf σ)_∞
  set η' := (qOf σ'; qOf σ')_∞
  have hne : s * η ≠ 0 := sqrt_mul_eta_ne_zero hσ
  have hX : cexp (π * I * σ' / 4 + π * I * (((c - 1) * σ + 1 / 2) / σ + 1 / 2)) * qOf (σ / 24) =
      -I * cexp (π * I * ((c - 1) * σ + 1 / 2) ^ 2 / σ) *
        cexp (π * I * σ / 4 + π * I * ((c - 1) * σ + 1 / 2 + 1 / 2)) * qOf (σ' / 24) *
        cexp (-(π * I * σ' / 12) - π * I * σ * (c ^ 2 - c + 1 / 6)) := by
    rw [neg_I_eq, qOf_eq_cexp, qOf_eq_cexp]
    simp only [← Complex.exp_add]
    congr 1
    rw [hσ']; field_simp; ring
  set eA2 := cexp (π * I * σ' / 4 + π * I * (((c - 1) * σ + 1 / 2) / σ + 1 / 2))
  set eX := cexp (π * I * ((c - 1) * σ + 1 / 2) ^ 2 / σ)
  set eA1 := cexp (π * I * σ / 4 + π * I * ((c - 1) * σ + 1 / 2 + 1 / 2))
  set eZ := cexp (-(π * I * σ' / 12) - π * I * σ * (c ^ 2 - c + 1 / 6))
  have hu : -I * eX * eA1 * qOf (σ' / 24) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)) (qOf_ne_zero _)
    simp
  have key : (s * η) * (-I * eX * eA1 * qOf (σ' / 24)) * (P - eZ * R) = 0 := by
    linear_combination (qOf (σ' / 24)) * hA + (eA2 * R) * hE + (s * η * R) * hX
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (mul_ne_zero hne hu)
  · exact sub_eq_zero.1 h

/-! ### The forms in `t`: `q = e^{−λt}`, `Re t > 0` -/

section TForm

variable {l : ℝ} {t : ℂ}

/-- `σ = λit/(2π)`, so that `e(σ) = e^{−λt}`. -/
def sigT (l : ℝ) (t : ℂ) : ℂ := l * I * t / (2 * π)

lemma sigT_im_pos (hl : 0 < l) (ht : 0 < t.re) : 0 < (sigT l t).im := by
  have : (sigT l t).im = l * t.re / (2 * π) := by
    simp [sigT, Complex.div_im, Complex.mul_im, Complex.mul_re]
    field_simp
  rw [this]; positivity

lemma qOf_mul_sigT (x : ℂ) : qOf (x * sigT l t) = cexp (-(x * l * t)) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [qOf, sigT]; congr 1; field_simp; ring_nf; rw [I_sq]; ring

lemma neg_one_div_sigT (hl : 0 < l) (ht : t ≠ 0) : -1 / sigT l t = 2 * π * I / (l * t) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [sigT]; field_simp; ring_nf; simp [I_sq]

lemma qOf_mul_dual (hl : 0 < l) (ht : t ≠ 0) (y : ℂ) :
    qOf (y * (-1 / sigT l t)) = cexp (-(4 * π ^ 2 * y / (l * t))) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [neg_one_div_sigT hl ht, qOf]; congr 1; field_simp; ring_nf; rw [I_sq]; ring

lemma t_ne_zero_of_re (ht : 0 < t.re) : t ≠ 0 := fun h ↦ by
  rw [h, zero_re] at ht; exact lt_irrefl _ ht

/-- `(e^{−cλt}; e^{−λt})_∞(e^{−(1−c)λt}; e^{−λt})_∞ = 2 sin(πc)·e^{−π²/(3λt) + λB₂(c)t/2}·R₊`,
`R₊ = (q'e(c); q')_∞(q'e(−c); q')_∞`, `q' = e^{−4π²/(λt)}`. -/
theorem pairPlus_t (hl : 0 < l) (ht : 0 < t.re) (c : ℂ) :
    (cexp (-(c * l * t)); cexp (-(l * t)))_∞ * (cexp (-((1 - c) * l * t)); cexp (-(l * t)))_∞ =
      2 * Complex.sin (π * c) *
        cexp (-(π ^ 2 / (3 * l * t)) + l * (c ^ 2 - c + 1 / 6) / 2 * t) *
        ((cexp (-(4 * π ^ 2 / (l * t))) * qOf c; cexp (-(4 * π ^ 2 / (l * t))))_∞ *
          (cexp (-(4 * π ^ 2 / (l * t))) * qOf (-c); cexp (-(4 * π ^ 2 / (l * t))))_∞) := by
  have ht0 := t_ne_zero_of_re ht
  have h := pairPlus_S c (sigT_im_pos hl ht)
  have hq : qOf (sigT l t) = cexp (-(l * t)) := by
    rw [← one_mul (sigT l t), qOf_mul_sigT]; ring_nf
  have hq' : qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) := by
    rw [← one_mul (-1 / sigT l t), qOf_mul_dual hl ht0]; ring_nf
  rw [qOf_mul_sigT, qOf_mul_sigT, hq, hq'] at h
  rw [h]; congr 3
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [neg_one_div_sigT hl ht0, sigT]; field_simp; ring_nf; rw [I_sq]; ring

/-- `(−e^{−cλt}; e^{−λt})_∞(−e^{−(1−c)λt}; e^{−λt})_∞ = e^{π²/(6λt) + λB₂(c)t/2}·R₋`,
`R₋ = (q'^{1/2}e(c); q')_∞(q'^{1/2}e(−c); q')_∞`, `q'^{1/2} = e^{−2π²/(λt)}`. -/
theorem pairMinus_t (hl : 0 < l) (ht : 0 < t.re) (c : ℂ) :
    (-cexp (-(c * l * t)); cexp (-(l * t)))_∞ * (-cexp (-((1 - c) * l * t)); cexp (-(l * t)))_∞ =
      cexp (π ^ 2 / (6 * l * t) + l * (c ^ 2 - c + 1 / 6) / 2 * t) *
        ((cexp (-(2 * π ^ 2 / (l * t))) * qOf c; cexp (-(4 * π ^ 2 / (l * t))))_∞ *
          (cexp (-(2 * π ^ 2 / (l * t))) * qOf (-c); cexp (-(4 * π ^ 2 / (l * t))))_∞) := by
  have ht0 := t_ne_zero_of_re ht
  have h := pairMinus_S c (sigT_im_pos hl ht)
  have hq : qOf (sigT l t) = cexp (-(l * t)) := by
    rw [← one_mul (sigT l t), qOf_mul_sigT]; ring_nf
  have hq' : qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) := by
    rw [← one_mul (-1 / sigT l t), qOf_mul_dual hl ht0]; ring_nf
  have hq2 : qOf (-1 / sigT l t / 2) = cexp (-(2 * π ^ 2 / (l * t))) := by
    rw [show -1 / sigT l t / 2 = (1 / 2) * (-1 / sigT l t) by ring, qOf_mul_dual hl ht0]; ring_nf
  have hh : ∀ x : ℂ, qOf (x * sigT l t + 1 / 2) = -cexp (-(x * l * t)) := fun x ↦ by
    rw [qOf_add, qOf_mul_sigT, show qOf (1 / 2) = -1 by
      rw [qOf, show 2 * π * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]]; ring
  rw [hh, hh, hq, hq', hq2] at h
  rw [h]; congr 2
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [neg_one_div_sigT hl ht0, sigT]; field_simp; ring_nf; rw [I_sq]; ring

/-- `(e^{−λt/2}; e^{−λt})_∞ = √2·e^{−π²/(6λt) − λt/48}·(−q'; q')_∞`, `q' = e^{−4π²/(λt)}`. -/
theorem weberOne_t (hl : 0 < l) (ht : 0 < t.re) :
    (cexp (-(1 / 2 * l * t)); cexp (-(l * t)))_∞ =
      (√2 : ℝ) * cexp (-(π ^ 2 / (6 * l * t)) - l * t / 48) *
        (-cexp (-(4 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ := by
  have ht0 := t_ne_zero_of_re ht
  have hσ := sigT_im_pos hl ht
  have h := weberF1_neg_inv (im_neg_one_div_pos_aux hσ)
  rw [show -1 / (-1 / sigT l t) = sigT l t by field_simp, weberF2, weberF1] at h
  have hq : qOf (sigT l t) = cexp (-(l * t)) := by
    rw [← one_mul (sigT l t), qOf_mul_sigT]; ring_nf
  have hq' : qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) := by
    rw [← one_mul (-1 / sigT l t), qOf_mul_dual hl ht0]; ring_nf
  have h2 : qOf (sigT l t / 2) = cexp (-(1 / 2 * l * t)) := by
    rw [show sigT l t / 2 = (1 / 2) * sigT l t by ring, qOf_mul_sigT]
  have h3 : qOf (-1 / sigT l t / 24) = cexp (-(π ^ 2 / (6 * l * t))) := by
    rw [show -1 / sigT l t / 24 = (1 / 24) * (-1 / sigT l t) by ring, qOf_mul_dual hl ht0]
    congr 1; ring
  have h4 : qOf (-(sigT l t) / 48) = cexp (l * t / 48) := by
    rw [show -(sigT l t) / 48 = (-1 / 48) * sigT l t by ring, qOf_mul_sigT]; congr 1; ring
  rw [hq, hq', h2, h3, h4] at h
  have he : cexp (l * t / 48) * cexp (-(l * t / 48)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [sub_eq_add_neg, Complex.exp_add]
  linear_combination (cexp (-(l * t / 48))) * h - (cexp (-(1 / 2 * l * t)); cexp (-(l * t)))_∞ * he

/-- `(−e^{−λt/2}; e^{−λt})_∞ = e^{π²/(12λt) − λt/48}·(−q'^{1/2}; q')_∞`. -/
theorem weber_t (hl : 0 < l) (ht : 0 < t.re) :
    (-cexp (-(1 / 2 * l * t)); cexp (-(l * t)))_∞ =
      cexp (π ^ 2 / (12 * l * t) - l * t / 48) *
        (-cexp (-(2 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ := by
  have ht0 := t_ne_zero_of_re ht
  have hσ := sigT_im_pos hl ht
  have h := weberF_neg_inv hσ
  rw [weberF, weberF] at h
  have hq : qOf (sigT l t) = cexp (-(l * t)) := by
    rw [← one_mul (sigT l t), qOf_mul_sigT]; ring_nf
  have hq' : qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) := by
    rw [← one_mul (-1 / sigT l t), qOf_mul_dual hl ht0]; ring_nf
  have h2 : qOf (sigT l t / 2) = cexp (-(1 / 2 * l * t)) := by
    rw [show sigT l t / 2 = (1 / 2) * sigT l t by ring, qOf_mul_sigT]
  have h2' : qOf (-1 / sigT l t / 2) = cexp (-(2 * π ^ 2 / (l * t))) := by
    rw [show -1 / sigT l t / 2 = (1 / 2) * (-1 / sigT l t) by ring, qOf_mul_dual hl ht0]
    congr 1; ring
  have h3 : qOf (-(-1 / sigT l t) / 48) = cexp (π ^ 2 / (12 * l * t)) := by
    rw [show -(-1 / sigT l t) / 48 = (-1 / 48) * (-1 / sigT l t) by ring, qOf_mul_dual hl ht0]
    congr 1; ring
  have h4 : qOf (-(sigT l t) / 48) = cexp (l * t / 48) := by
    rw [show -(sigT l t) / 48 = (-1 / 48) * sigT l t by ring, qOf_mul_sigT]; congr 1; ring
  rw [hq, hq', h2, h2', h3, h4] at h
  have he : cexp (l * t / 48) * cexp (-(l * t / 48)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [sub_eq_add_neg, Complex.exp_add]
  linear_combination (-cexp (-(l * t / 48))) * h -
    (-cexp (-(1 / 2 * l * t)); cexp (-(l * t)))_∞ * he

/-- `(λt/(2π))^{1/2}·(e^{−λt}; e^{−λt})_∞ = e^{−π²/(6λt) + λt/24}·(q'; q')_∞`. -/
theorem eta_t (hl : 0 < l) (ht : 0 < t.re) :
    (l * t / (2 * π)) ^ (1 / 2 : ℂ) * (cexp (-(l * t)); cexp (-(l * t)))_∞ =
      cexp (-(π ^ 2 / (6 * l * t)) + l * t / 24) *
        (cexp (-(4 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ := by
  have ht0 := t_ne_zero_of_re ht
  have hσ := sigT_im_pos hl ht
  have h := qPochhammerInf_self_dual hσ
  have hq : qOf (sigT l t) = cexp (-(l * t)) := by
    rw [← one_mul (sigT l t), qOf_mul_sigT]; ring_nf
  have hq' : qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) := by
    rw [← one_mul (-1 / sigT l t), qOf_mul_dual hl ht0]; ring_nf
  have h3 : qOf (-1 / sigT l t / 24) = cexp (-(π ^ 2 / (6 * l * t))) := by
    rw [show -1 / sigT l t / 24 = (1 / 24) * (-1 / sigT l t) by ring, qOf_mul_dual hl ht0]
    congr 1; ring
  have h4 : qOf (sigT l t / 24) = cexp (-(l * t / 24)) := by
    rw [show sigT l t / 24 = (1 / 24) * sigT l t by ring, qOf_mul_sigT]; congr 1; ring
  have hs : -I * sigT l t = l * t / (2 * π) := by
    rw [sigT]; ring_nf; rw [I_sq]; ring
  rw [hq, hq', h3, h4, hs] at h
  have he : cexp (l * t / 24) * cexp (-(l * t / 24)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Complex.exp_add]
  linear_combination (cexp (l * t / 24)) * h.symm -
    ((l * t / (2 * π)) ^ (1 / 2 : ℂ) * (cexp (-(l * t)); cexp (-(l * t)))_∞) * he

end TForm

end QSeries.Modular
