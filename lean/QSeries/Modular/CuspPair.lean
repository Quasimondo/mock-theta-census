module

public import QSeries.Modular.ThetaPairS
public import QSeries.Modular.BernTwoSum
public import QSeries.Analytic.CuspRate
public import QSeries.Analytic.QPochhammerDissect
import Mathlib.Tactic

/-!
# Rates of theta pairs and `η` at every rational cusp

For `Re t > 0`, `λ > 0` and `θ, c ∈ ℂ` (`e(x) = e^{2πix}`, `B₂(u) = u² − u + 1/6`):

* `pairTwist_t`: the twisted theta pair
  `(e(θ)e^{−cλt}; e^{−λt})_∞(e(−θ)e^{−(1−c)λt}; e^{−λt})_∞ =
  −i e^{πi(c − θ(2c−1))}·e^{−2π²B₂(θ)/(λt)}·e^{λB₂(c)t/2}·
  (e(−c)e^{−4π²θ/(λt)}; q')_∞(e(c)e^{−4π²(1−θ)/(λt)}; q')_∞`, `q' = e^{−4π²/(λt)}`
  (`pairPlus_S` at `c + θ/σ`);
* `cuspRate_pairTwist`: for real `θ ∈ [0, 1)`, `c ∈ (0, 1)` this pair has rate
  `(−2π²B₂(θ)/λ, 0)` (`CuspRate`);
* `cuspQ h k t = e(h/k)e^{−t}`, the variable at the cusp `h/k`, and
  `cuspRate_cuspPair`: `(qⁿ; q^L)_∞(q^{L−n}; q^L)_∞` (`0 < n < L`, `k ∣ L`) has rate
  `(−2π²B₂({hn/k})/L, 0)`;
* `cuspRate_eta`: `(e^{−λt}; e^{−λt})_∞` has rate `(−π²/(6λ), −1/2)`;
* `cuspRate_euler`: `(q; q)_∞` at `q = e(h/k)e^{−t}` (any `h ∈ ℤ`, `k ≥ 1`, `g = gcd(h, k)`)
  has rate `(−π²g²/(6k²), −1/2)`;
* `cuspRate_pairProd`: `(q^a; q^M)_∞(q^{M−a}; q^M)_∞` (`0 < a < M`) at the cusp `h/k` with
  `gcd(h, k) = 1` has rate `(−2π²g²B₂({ha/g})/(Mk²), 0)`, `g = gcd(M, k)`.
-/

@[expose] public section

open Complex Finset QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

section Twist

variable {l : ℝ} {t : ℂ}

/-- `2 sin(πz) = −i e^{πiz}(1 − e(−z))`. -/
lemma two_sin_eq_qOf (z : ℂ) :
    2 * Complex.sin (π * z) = -I * cexp (π * I * z) * (1 - qOf (-z)) := by
  have h : cexp (π * I * z) * qOf (-z) = cexp (-(π * z) * I) := by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  rw [Complex.sin, show π * z * I = π * I * z by ring]
  linear_combination (-I) * h

/-- **The twisted theta pair in the cusp variable.** -/
theorem pairTwist_t (hl : 0 < l) (ht : 0 < t.re) (θ c : ℂ) :
    (qOf θ * cexp (-(c * l * t)); cexp (-(l * t)))_∞ *
      (qOf (-θ) * cexp (-((1 - c) * l * t)); cexp (-(l * t)))_∞ =
      -I * cexp (π * I * (c - θ * (2 * c - 1))) *
        cexp (-(2 * π ^ 2 * (θ ^ 2 - θ + 1 / 6) / (l * t))) *
        cexp (l * (c ^ 2 - c + 1 / 6) / 2 * t) *
        ((qOf (-c) * cexp (-(4 * π ^ 2 * θ / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ *
          (qOf c * cexp (-(4 * π ^ 2 * (1 - θ) / (l * t)));
            cexp (-(4 * π ^ 2 / (l * t))))_∞) := by
  have ht0 := t_ne_zero_of_re ht
  have hσ := sigT_im_pos hl ht
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hσ0 : sigT l t ≠ 0 := fun h ↦ by rw [h, zero_im] at hσ; exact lt_irrefl _ hσ
  have hinv : θ / sigT l t = -θ * (-1 / sigT l t) := by field_simp
  have h := pairPlus_S (c + θ / sigT l t) hσ
  have e1 : qOf ((c + θ / sigT l t) * sigT l t) = qOf θ * cexp (-(c * l * t)) := by
    rw [show (c + θ / sigT l t) * sigT l t = θ + c * sigT l t by field_simp; ring, qOf_add,
      qOf_mul_sigT]
  have e2 : qOf ((1 - (c + θ / sigT l t)) * sigT l t) =
      qOf (-θ) * cexp (-((1 - c) * l * t)) := by
    rw [show (1 - (c + θ / sigT l t)) * sigT l t = -θ + (1 - c) * sigT l t by field_simp; ring,
      qOf_add, qOf_mul_sigT]
  have e3 : qOf (sigT l t) = cexp (-(l * t)) := by
    rw [← one_mul (sigT l t), qOf_mul_sigT]; ring_nf
  have q' : qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) := by
    rw [← one_mul (-1 / sigT l t), qOf_mul_dual hl ht0]; ring_nf
  have e4 : qOf (-1 / sigT l t) * qOf (c + θ / sigT l t) =
      qOf c * cexp (-(4 * π ^ 2 * (1 - θ) / (l * t))) := by
    rw [← qOf_add, show -1 / sigT l t + (c + θ / sigT l t) = c + (1 - θ) * (-1 / sigT l t) by
      rw [hinv]; ring, qOf_add, qOf_mul_dual hl ht0]
  have e5 : qOf (-(c + θ / sigT l t)) = qOf (-c) * cexp (-(4 * π ^ 2 * θ / (l * t))) := by
    rw [show -(c + θ / sigT l t) = -c + θ * (-1 / sigT l t) by rw [hinv]; ring, qOf_add,
      qOf_mul_dual hl ht0]
  have e6 := qPochhammerInf_eq_one_sub_mul (qOf (-(c + θ / sigT l t)))
    (norm_qOf_lt_one (im_neg_one_div_pos_aux hσ))
  have hexp : cexp (π * I * (c + θ / sigT l t)) *
      cexp (π * I * (-1 / sigT l t) / 6 - π * I * sigT l t *
        ((c + θ / sigT l t) ^ 2 - (c + θ / sigT l t) + 1 / 6)) =
      cexp (π * I * (c - θ * (2 * c - 1))) *
        cexp (-(2 * π ^ 2 * (θ ^ 2 - θ + 1 / 6) / (l * t))) *
        cexp (l * (c ^ 2 - c + 1 / 6) / 2 * t) := by
    simp only [← Complex.exp_add]
    congr 1
    simp only [sigT]
    field_simp
    ring_nf
    simp only [I_sq]
    ring_nf
  rw [e1, e2, e3, two_sin_eq_qOf] at h
  rw [h, mul_comm (qOf (-1 / sigT l t)) (qOf (-(c + θ / sigT l t))), e4]
  rw [show qOf (-1 / sigT l t) = cexp (-(4 * π ^ 2 / (l * t))) from q'] at e6
  rw [q']
  rw [e5] at e6 ⊢
  rw [e6]
  linear_combination (-I) * (qOf (-c) * cexp (-(4 * π ^ 2 * θ / (l * t))) *
    cexp (-(4 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ *
    (qOf c * cexp (-(4 * π ^ 2 * (1 - θ) / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ *
    (1 - qOf (-c) * cexp (-(4 * π ^ 2 * θ / (l * t)))) * hexp

lemma norm_qOf_ofReal (c : ℝ) : ‖qOf (c : ℂ)‖ = 1 := by
  rw [norm_qOf]; simp

lemma norm_cexp_neg_div_le (A : ℝ) (t : ℂ) :
    ‖cexp (-((A : ℂ) / t))‖ ≤ Real.exp (-(A * (1 / t).re)) := by
  rw [show -((A : ℂ) / t) = ((-A : ℝ) : ℂ) / t by push_cast; ring, OnePlusO.norm_cexp_div]
  rw [neg_mul]

lemma qOf_ne_one_of_mem_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : qOf (-(c : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := exists_int_of_qOf_eq_one h
  have hn' : -c = n := by exact_mod_cast hn
  have h1 : (n : ℝ) < 0 := by linarith
  have h2 : (-1 : ℝ) < n := by linarith
  have h1' : n < 0 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  omega

/-- **Rate of the twisted theta pair**: for real `θ ∈ [0, 1)`, `c ∈ (0, 1)`, `λ > 0`, the pair
`(e(θ)e^{−cλt}; e^{−λt})_∞(e(−θ)e^{−(1−c)λt}; e^{−λt})_∞` has rate `(−2π²B₂(θ)/λ, 0)`. -/
theorem cuspRate_pairTwist (hl : 0 < l) {θ c : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hc0 : 0 < c)
    (hc1 : c < 1) :
    CuspRate (fun t ↦ (qOf θ * cexp (-(c * l * t)); cexp (-(l * t)))_∞ *
      (qOf (-θ) * cexp (-((1 - c) * l * t)); cexp (-(l * t)))_∞)
      (-(2 * π ^ 2 * bernTwo θ / l)) 0 := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hB : (0 : ℝ) < 4 * π ^ 2 / l := by positivity
  have hq : ∀ t : ℂ, 0 < t.re → ‖cexp (-(4 * π ^ 2 / (l * t)))‖ ≤
      Real.exp (-((4 * π ^ 2 / l) * (1 / t).re)) := fun t _ ↦ by
    have := norm_cexp_neg_div_le (4 * π ^ 2 / l) t
    rwa [show ((4 * π ^ 2 / l : ℝ) : ℂ) / t = 4 * π ^ 2 / (l * t) by push_cast; field_simp] at this
  -- the second dual factor
  have hP2 : OnePlusO fun t ↦ (qOf c * cexp (-(4 * π ^ 2 * (1 - θ) / (l * t)));
      cexp (-(4 * π ^ 2 / (l * t))))_∞ := by
    refine OnePlusO.poch (A := 4 * π ^ 2 * (1 - θ) / l) (by
      have : 0 < 1 - θ := by linarith
      positivity) hB (fun t _ ↦ ?_) hq
    rw [norm_mul, norm_qOf_ofReal, one_mul]
    have := norm_cexp_neg_div_le (4 * π ^ 2 * (1 - θ) / l) t
    rwa [show ((4 * π ^ 2 * (1 - θ) / l : ℝ) : ℂ) / t = 4 * π ^ 2 * (1 - θ) / (l * t) by
      push_cast; field_simp] at this
  -- the first dual factor: rate `(0, 0)`
  have hP1 : CuspRate (fun t ↦ (qOf (-c) * cexp (-(4 * π ^ 2 * θ / (l * t)));
      cexp (-(4 * π ^ 2 / (l * t))))_∞) 0 0 := by
    rcases hθ0.eq_or_lt with h0 | h0
    · subst h0
      have hc : (1 : ℂ) - qOf (-(c : ℂ)) ≠ 0 := sub_ne_zero.2 (qOf_ne_one_of_mem_Ioo hc0 hc1).symm
      have hpo : OnePlusO fun t ↦ (qOf (-c) * cexp (-(4 * π ^ 2 / (l * t)));
          cexp (-(4 * π ^ 2 / (l * t))))_∞ := by
        refine OnePlusO.poch hB hB (fun t ht ↦ ?_) hq
        rw [norm_mul, show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; ring, norm_qOf_ofReal,
          one_mul]
        exact hq t ht
      refine ((CuspRate.of_onePlusO hpo).const_mul hc).congr fun t ht ↦ ?_
      have hq1 : ‖cexp (-(4 * π ^ 2 / (l * t)))‖ < 1 := by
        refine (hq t ht).trans_lt ?_
        rw [Real.exp_lt_one_iff, neg_lt_zero]
        have : 0 < (1 / t).re := by
          rw [one_div, inv_re]; exact div_pos ht (normSq_pos.2 (t_ne_zero_of_re ht))
        positivity
      have e0 : cexp (-(4 * π ^ 2 * ((0 : ℝ) : ℂ) / (l * t))) = 1 := by simp
      rw [e0, mul_one]
      conv_rhs => rw [qPochhammerInf_eq_one_sub_mul _ hq1]
    · refine CuspRate.of_onePlusO (OnePlusO.poch (A := 4 * π ^ 2 * θ / l) (by positivity) hB
        (fun t _ ↦ ?_) hq)
      rw [norm_mul, show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; ring, norm_qOf_ofReal,
        one_mul]
      have := norm_cexp_neg_div_le (4 * π ^ 2 * θ / l) t
      rwa [show ((4 * π ^ 2 * θ / l : ℝ) : ℂ) / t = 4 * π ^ 2 * θ / (l * t) by
        push_cast; field_simp] at this
  have hK : -I * cexp (π * I * (c - θ * (2 * c - 1))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (Complex.exp_ne_zero _)
  have hrate := (((((CuspRate.const hK).mul (CuspRate.cexp_div (-(2 * π ^ 2 * bernTwo θ / l)))).mul
    (CuspRate.of_onePlusO (OnePlusO.cexp_mul ((l * (c ^ 2 - c + 1 / 6) / 2 : ℝ) : ℂ)))).mul
    (hP1.mul (CuspRate.of_onePlusO hP2)))).of_eq (x' := -(2 * π ^ 2 * bernTwo θ / l))
    (b' := 0) (by ring) (by ring)
  refine hrate.congr fun t ht ↦ ?_
  rw [pairTwist_t hl ht]
  have : cexp (((-(2 * π ^ 2 * bernTwo θ / l) : ℝ) : ℂ) / t) =
      cexp (-(2 * π ^ 2 * ((θ : ℂ) ^ 2 - θ + 1 / 6) / (l * t))) := by
    congr 1; simp only [bernTwo]; push_cast; field_simp
  rw [this]; push_cast; ring

end Twist

/-- The variable `q = e(h/k)e^{−t}` at the cusp `h/k`. -/
def cuspQ (h : ℤ) (k : ℕ) (t : ℂ) : ℂ := qOf ((h : ℂ) / k) * cexp (-t)

lemma norm_cuspQ (h : ℤ) (k : ℕ) (t : ℂ) : ‖cuspQ h k t‖ = Real.exp (-t.re) := by
  rw [cuspQ, norm_mul, show ((h : ℂ) / k) = ((h / k : ℝ) : ℂ) by push_cast; ring,
    norm_qOf_ofReal, one_mul, Complex.norm_exp, neg_re]

lemma norm_cuspQ_lt_one (h : ℤ) (k : ℕ) {t : ℂ} (ht : 0 < t.re) : ‖cuspQ h k t‖ < 1 := by
  rw [norm_cuspQ, Real.exp_lt_one_iff]; linarith

lemma cuspQ_pow (h : ℤ) (k : ℕ) (t : ℂ) (n : ℕ) :
    cuspQ h k t ^ n = qOf ((h : ℂ) / k) ^ n * cexp (-(n * t)) := by
  rw [cuspQ, mul_pow, ← Complex.exp_nat_mul]; ring_nf

/-- `qOf(m/k)` only depends on the fractional part of `m/k`. -/
lemma qOf_div_eq_fract (m : ℤ) (k : ℕ) :
    qOf ((m : ℂ) / k) = qOf ((Int.fract ((m : ℝ) / k) : ℝ) : ℂ) := by
  rw [← Int.self_sub_floor, show (((m : ℝ) / k - ⌊(m : ℝ) / k⌋ : ℝ) : ℂ) =
    (m : ℂ) / k + ((-⌊(m : ℝ) / k⌋ : ℤ) : ℂ) by push_cast; ring, qOf_add]
  rw [show qOf (((-⌊(m : ℝ) / k⌋ : ℤ) : ℂ)) = 1 by
    rw [qOf, show 2 * π * I * (((-⌊(m : ℝ) / k⌋ : ℤ) : ℂ)) =
      ((-⌊(m : ℝ) / k⌋ : ℤ) : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I _, mul_one]

lemma qOf_div_pow (h : ℤ) (k : ℕ) (n : ℕ) :
    qOf ((h : ℂ) / k) ^ n = qOf (((h * n : ℤ) : ℂ) / k) := by
  rw [qOf_pow]; congr 1; push_cast; ring

lemma qOf_neg (x : ℂ) : qOf (-x) = (qOf x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← qOf_add, neg_add_cancel]; simp [qOf]

lemma qOf_int (m : ℤ) : qOf (m : ℂ) = 1 := by
  rw [qOf, show 2 * π * I * (m : ℂ) = m * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- **The pair `(qⁿ; q^L)_∞(q^{L−n}; q^L)_∞` at the cusp `h/k`** (`0 < n < L`, `k ∣ L`) has rate
`(−2π²B₂({hn/k})/L, 0)`. -/
theorem cuspRate_cuspPair (h : ℤ) {k n L : ℕ} (hkL : k ∣ L) (hn0 : 0 < n) (hnL : n < L) :
    CuspRate (fun t ↦ (cuspQ h k t ^ n; cuspQ h k t ^ L)_∞ *
      (cuspQ h k t ^ (L - n); cuspQ h k t ^ L)_∞)
      (-(2 * π ^ 2 * bernTwo (Int.fract ((h * n : ℤ) / (k : ℝ))) / L)) 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast hn0.trans hnL
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set θ := Int.fract (((h * n : ℤ) : ℝ) / k) with hθ
  have hc0 : (0 : ℝ) < (n : ℝ) / L := div_pos (by exact_mod_cast hn0) hL
  have hc1 : (n : ℝ) / L < 1 := by
    rw [div_lt_one hL]; exact_mod_cast hnL
  refine (cuspRate_pairTwist hL (Int.fract_nonneg _) (Int.fract_lt_one _) hc0 hc1).congr
    fun t ht ↦ ?_
  obtain ⟨m, hm⟩ := hkL
  have hqL : cuspQ h k t ^ L = cexp (-(L * t)) := by
    rw [cuspQ_pow, qOf_div_pow]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk] at hm; omega
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [show (((h * L : ℤ) : ℂ) / k) = ((h * m : ℤ) : ℂ) by rw [hm]; push_cast; field_simp,
      qOf_int, one_mul]
  have hqn : cuspQ h k t ^ n = qOf (θ : ℂ) * cexp (-((n / L : ℝ) * L * t)) := by
    rw [cuspQ_pow, qOf_div_pow, qOf_div_eq_fract]
    congr 2; push_cast; field_simp
  have hqLn : cuspQ h k t ^ (L - n) =
      qOf (-(θ : ℂ)) * cexp (-((1 - (n / L : ℝ)) * L * t)) := by
    rw [cuspQ_pow, qOf_div_pow]
    have e : (((h * (L - n : ℕ) : ℤ) : ℂ) / k) = ((h * m : ℤ) : ℂ) + -(((h * n : ℤ) : ℂ) / k) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk] at hm; omega
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [Nat.cast_sub hnL.le, hm]; push_cast; field_simp; ring
    rw [e, qOf_add, qOf_int, one_mul, qOf_neg, qOf_neg (θ : ℂ), qOf_div_eq_fract]
    congr 3; rw [Nat.cast_sub hnL.le]; push_cast; field_simp
  rw [hqL, hqn, hqLn]
  congr 1

/-- `(λt/(2π))^{1/2}` has rate `(0, 1/2)`. -/
lemma cuspRate_sqrt {l : ℝ} (hl : 0 < l) :
    CuspRate (fun t ↦ ((l : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ)) 0 (1 / 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (l : ℂ) / (2 * π) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hl.ne') (mul_ne_zero two_ne_zero hπ)
  have h2 : CuspRate (fun t ↦ (((l : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ)) ^ 2) 0 1 := by
    refine (CuspRate.id.const_mul hc).congr fun t _ ↦ ?_
    rw [one_div, cpow_ofNat_inv_pow]; ring
  simpa using h2.of_pow (n := 2) two_pos

/-- **`(e^{−λt}; e^{−λt})_∞` has rate `(−π²/(6λ), −1/2)`.** -/
theorem cuspRate_eta {l : ℝ} (hl : 0 < l) :
    CuspRate (fun t ↦ (cexp (-(l * t)); cexp (-(l * t)))_∞) (-(π ^ 2 / (6 * l))) (-(1 / 2)) := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hB : (0 : ℝ) < 4 * π ^ 2 / l := by positivity
  have hq : ∀ t : ℂ, 0 < t.re → ‖cexp (-(4 * π ^ 2 / (l * t)))‖ ≤
      Real.exp (-((4 * π ^ 2 / l) * (1 / t).re)) := fun t _ ↦ by
    have := norm_cexp_neg_div_le (4 * π ^ 2 / l) t
    rwa [show ((4 * π ^ 2 / l : ℝ) : ℂ) / t = 4 * π ^ 2 / (l * t) by push_cast; field_simp] at this
  have hQ : OnePlusO fun t ↦ (cexp (-(4 * π ^ 2 / (l * t))); cexp (-(4 * π ^ 2 / (l * t))))_∞ :=
    OnePlusO.poch hB hB hq hq
  have hrate := (((CuspRate.cexp_div (-(π ^ 2 / (6 * l)))).mul
    (CuspRate.of_onePlusO (OnePlusO.cexp_mul ((l / 24 : ℝ) : ℂ)))).mul
    (CuspRate.of_onePlusO hQ)).div (cuspRate_sqrt hl)
  refine (hrate.of_eq (by ring) (by ring)).congr fun t ht ↦ ?_
  have h := eta_t hl ht
  have hs : ((l : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have h2 : (((l : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ)) ^ 2 = (l : ℂ) * t / (2 * π) := by
      rw [one_div, cpow_ofNat_inv_pow]
    rw [h0] at h2
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (l : ℂ) * t / (2 * π) ≠ 0 :=
      div_ne_zero (mul_ne_zero hl' (t_ne_zero_of_re ht)) (mul_ne_zero two_ne_zero hπ)
    simp_all
  rw [div_eq_iff hs, mul_comm _ (((l : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ)), h, Complex.exp_add]
  have ht0 := t_ne_zero_of_re ht
  congr 2
  · congr 1; push_cast; field_simp
  · congr 1; push_cast; ring

/-- `(q; q)_∞ = (q^k; q^k)_∞·∏_{j<k−1}(q^{j+1}; q^k)_∞`. -/
lemma euler_split {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) :
    (q; q)_∞ = (q ^ k; q ^ k)_∞ * ∏ j ∈ range (k - 1), (q ^ (j + 1); q ^ k)_∞ := by
  rw [qPochhammerInf_dissect q hq hk]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [prod_range_succ, Nat.add_sub_cancel, mul_comm]
  congr 1
  · rw [← pow_succ']
  · refine prod_congr rfl fun j _ ↦ ?_; rw [← pow_succ']

/-- **`(q; q)_∞` at the cusp `h/k`** (`q = e(h/k)e^{−t}`, any `h ∈ ℤ`, `k ≥ 1`) has rate
`(−π²g²/(6k²), −1/2)` with `g = gcd(h, k)`. -/
theorem cuspRate_euler (h : ℤ) {k : ℕ} (hk : 0 < k) :
    CuspRate (fun t ↦ (cuspQ h k t; cuspQ h k t)_∞)
      (-(π ^ 2 * ((Int.gcd h k : ℕ) : ℝ) ^ 2 / (6 * k ^ 2))) (-(1 / 2)) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  -- the square
  have hP : CuspRate (fun t ↦ ∏ j ∈ range (k - 1), ((cuspQ h k t ^ (j + 1); cuspQ h k t ^ k)_∞ *
      (cuspQ h k t ^ (k - (j + 1)); cuspQ h k t ^ k)_∞))
      (∑ j ∈ range (k - 1), -(2 * π ^ 2 * bernTwo (Int.fract ((h * (j + 1 : ℕ) : ℤ) / (k : ℝ))) /
        k)) (∑ j ∈ range (k - 1), (0 : ℝ)) :=
    CuspRate.finset_prod _ fun j hj ↦
      cuspRate_cuspPair h dvd_rfl (Nat.succ_pos j) (by have := mem_range.1 hj; omega)
  have hE : CuspRate (fun t ↦ (cexp (-(k * t)); cexp (-(k * t)))_∞ ^ 2) _ _ :=
    (cuspRate_eta (l := k) hkr).pow 2
  have h2 := hE.mul hP
  have hsum : ∑ j ∈ range (k - 1), bernTwo (Int.fract ((h * (j + 1 : ℕ) : ℤ) / (k : ℝ))) =
      ((Int.gcd h k : ℕ) : ℝ) ^ 2 / (6 * k) - 1 / 6 := by
    have hp := sum_bernTwo_fract_progression hk h h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ] at hp
    have hg : Int.fract ((h : ℝ) / ((Int.gcd h (k' + 1 : ℕ) : ℕ) : ℝ)) = 0 := by
      obtain ⟨c, hc⟩ := Int.gcd_dvd_left h (k' + 1 : ℕ)
      have hg0 : 0 < Int.gcd h (k' + 1 : ℕ) := Int.gcd_pos_of_ne_zero_right _ (by omega)
      have : (h : ℝ) / ((Int.gcd h (k' + 1 : ℕ) : ℕ) : ℝ) = c := by
        rw [div_eq_iff (by exact_mod_cast hg0.ne')]
        exact_mod_cast hc.trans (mul_comm _ _)
      rw [this, Int.fract_intCast]
    have hlast : Int.fract (((h : ℝ) + h * (k' : ℕ)) / ((k' + 1 : ℕ) : ℝ)) = 0 := by
      rw [show ((h : ℝ) + h * (k' : ℕ)) / ((k' + 1 : ℕ) : ℝ) = (h : ℤ) by
        push_cast; field_simp; ring, Int.fract_intCast]
    have b0 : bernTwo 0 = 1 / 6 := by simp [bernTwo]
    rw [hg, hlast, b0] at hp
    simp only [Nat.add_sub_cancel]
    have e : ∀ j : ℕ, Int.fract ((h * (j + 1 : ℕ) : ℤ) / ((k' + 1 : ℕ) : ℝ)) =
        Int.fract (((h : ℝ) + h * (j : ℕ)) / ((k' + 1 : ℕ) : ℝ)) := fun j ↦ by
      congr 1; push_cast; ring
    simp only [e]
    have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ((Int.gcd h (k' + 1 : ℕ) : ℕ) : ℝ) ^ 2 / ((k' + 1 : ℕ) : ℝ) * (1 / 6) =
        ((Int.gcd h (k' + 1 : ℕ) : ℕ) : ℝ) ^ 2 / (6 * ((k' + 1 : ℕ) : ℝ)) := by
      field_simp
    linarith
  have h3 : CuspRate (fun t ↦ (cuspQ h k t; cuspQ h k t)_∞ ^ 2) _ _ := h2.congr fun t ht ↦ by
    have hq := norm_cuspQ_lt_one h k ht
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [euler_split hq hk, mul_pow]
    have hqk : cuspQ h k t ^ k = cexp (-(k * t)) := by
      rw [cuspQ_pow, qOf_div_pow, show (((h * k : ℤ) : ℂ) / k) = (h : ℂ) by
        push_cast; field_simp, qOf_int, one_mul]
    congr 1
    · rw [hqk]
    · rw [sq]
      conv_rhs => arg 2; rw [← prod_range_reflect
        (fun j ↦ (cuspQ h k t ^ (j + 1); cuspQ h k t ^ k)_∞) (k - 1)]
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j hj ↦ ?_
      have := mem_range.1 hj
      show _ = _
      rw [show k - 1 - 1 - j + 1 = k - (j + 1) by omega]
  refine (h3.of_pow two_pos).of_eq ?_ ?_
  · rw [show ∑ j ∈ range (k - 1), (-(2 * π ^ 2 * bernTwo (Int.fract ((h * (j + 1 : ℕ) : ℤ) /
      (k : ℝ))) / k)) = -(2 * π ^ 2 / k) * ∑ j ∈ range (k - 1),
        bernTwo (Int.fract ((h * (j + 1 : ℕ) : ℤ) / (k : ℝ))) by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; ring, hsum]
    push_cast; field_simp; ring
  · simp; norm_num

/-- **The pair `(q^a; q^M)_∞(q^{M−a}; q^M)_∞` at the cusp `h/k`** (`0 < a < M`, `k ≥ 1`) has rate
`(−2π²g²B₂({ha/g})/(Mk²), 0)` with `g = gcd(hM, k)` (`= gcd(M, k)` when `gcd(h, k) = 1`). -/
theorem cuspRate_pairProd (h : ℤ) {k M a : ℕ} (hk : 0 < k) (ha0 : 0 < a) (haM : a < M) :
    CuspRate (fun t ↦ (cuspQ h k t ^ a; cuspQ h k t ^ M)_∞ *
      (cuspQ h k t ^ (M - a); cuspQ h k t ^ M)_∞)
      (-(2 * π ^ 2 * ((Int.gcd (h * M) k : ℕ) : ℝ) ^ 2 *
        bernTwo (Int.fract ((h * a : ℤ) / ((Int.gcd (h * M) k : ℕ) : ℝ))) / (M * k ^ 2))) 0 := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hMr : (0 : ℝ) < M := by exact_mod_cast (ha0.trans haM)
  have hP : CuspRate (fun t ↦ ∏ j ∈ range k, ((cuspQ h k t ^ (a + M * j); cuspQ h k t ^ (M * k))_∞ *
      (cuspQ h k t ^ (M * k - (a + M * j)); cuspQ h k t ^ (M * k))_∞))
      (∑ j ∈ range k, -(2 * π ^ 2 * bernTwo (Int.fract ((h * (a + M * j : ℕ) : ℤ) / (k : ℝ))) /
        (M * k : ℕ))) (∑ j ∈ range k, (0 : ℝ)) :=
    CuspRate.finset_prod _ fun j hj ↦ by
      have hj' := mem_range.1 hj
      refine cuspRate_cuspPair h (dvd_mul_left k M) (by omega) ?_
      have : M * j + M ≤ M * k := by rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hj'
      omega
  have hsum : ∑ j ∈ range k, bernTwo (Int.fract ((h * (a + M * j : ℕ) : ℤ) / (k : ℝ))) =
      ((Int.gcd (h * M) k : ℕ) : ℝ) ^ 2 / k *
        bernTwo (Int.fract ((h * a : ℤ) / ((Int.gcd (h * M) k : ℕ) : ℝ))) := by
    rw [← sum_bernTwo_fract_progression hk (h * a) (h * M)]
    refine sum_congr rfl fun j _ ↦ ?_
    congr 2; push_cast; ring
  refine (hP.of_eq ?_ (by simp)).congr fun t ht ↦ ?_
  · rw [show ∑ j ∈ range k, (-(2 * π ^ 2 * bernTwo (Int.fract ((h * (a + M * j : ℕ) : ℤ) /
      (k : ℝ))) / (M * k : ℕ))) = -(2 * π ^ 2 / (M * k : ℕ)) * ∑ j ∈ range k,
        bernTwo (Int.fract ((h * (a + M * j : ℕ) : ℤ) / (k : ℝ))) by
      rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_; ring, hsum]
    push_cast; field_simp
  · have hq := norm_cuspQ_lt_one h k ht
    have hqM : ‖cuspQ h k t ^ M‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [qPochhammerInf_dissect _ hqM hk, qPochhammerInf_dissect _ hqM hk,
      ← prod_range_reflect (fun j ↦ (cuspQ h k t ^ (M - a) * (cuspQ h k t ^ M) ^ j;
        (cuspQ h k t ^ M) ^ k)_∞) k, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.1 hj
    simp only [← pow_mul, ← pow_add]
    congr 3
    obtain ⟨r, hr⟩ : ∃ r, k = j + r + 1 := ⟨k - 1 - j, by omega⟩
    subst hr
    rw [show j + r + 1 - 1 - j = r by omega, show M * (j + r + 1) = M * j + M * r + M by ring]
    generalize M * j = X; generalize M * r = Y
    omega

end QSeries.Modular
