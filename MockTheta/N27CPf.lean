module

public import MockTheta.N27Defs
public import QSeries.Analytic.InvQPochhammerPF
import Mathlib.Tactic

/-!
# The partial fractions of Lemma P10 (i) of v55 (and of the proof of Theorem 38 of v56)

For `Im x < 0`, `P = e^{πi/x}` (so `0 < |P| < 1`):

* `n27_p10_hasSum_pf2`: `1/(−Pw; P²)_∞ = Σ_k ρ″_k/(1 + P^{2k+1}w)` for every `w` with
  `1 + P^{2k+1}w ≠ 0` (`k ≥ 0`), from the partial fractions of `1/(w; q)_∞` of
  `QSeries.Analytic.hasSum_inv_qPochhammerInf_pf` at the base `q = P²`;
* `n27_p10_hasSum_pf1`: `1/((1 + w/w̃)(−Pw; P²)_∞) = (1/(Pw̃; P²)_∞)/(1 + w/w̃) +
  Σ_k ρ_k(w̃)/(1 + P^{2k+1}w)` (as a `HasSum` of the series with the value minus the first term),
  for `w̃P^{2k+1} ≠ 1`, from the first expansion and
  `1/((1 + w/w̃)(1 + P^{2k+1}w)) = [1/(1 + w/w̃) − w̃P^{2k+1}/(1 + P^{2k+1}w)]/(1 − w̃P^{2k+1})`;
* the absolute convergence `Σ_k |ρ″_k| < ∞`, `Σ_k |ρ_k(w̃)| < ∞` (`n27_p10_summable_rho2`,
  `n27_p10_summable_rho`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.Analytic

variable {x : ℂ}

lemma n27_p10_x_ne (hx : x.im < 0) : x ≠ 0 := fun h ↦ by simp [h] at hx

/-- `|P| < 1` for `Im x < 0`. -/
lemma n27_p10_normP (hx : x.im < 0) : ‖n27_P x‖ < 1 := by
  rw [n27_P, Complex.norm_exp, Real.exp_lt_one_iff]
  have hx0 := n27_p10_x_ne hx
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  have : (↑π * I / x).re = π * x.im / Complex.normSq x := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp
    ring
  rw [this]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hx) hn

lemma n27_p10_P_ne (x : ℂ) : n27_P x ≠ 0 := Complex.exp_ne_zero _

lemma n27_p10_normP2 (hx : x.im < 0) : ‖n27_P x ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (n27_p10_normP hx) two_ne_zero

lemma n27_p10_P2_ne (x : ℂ) : n27_P x ^ 2 ≠ 0 := pow_ne_zero _ (n27_p10_P_ne x)

lemma n27_p10_P2inf_ne (hx : x.im < 0) : (n27_P x ^ 2; n27_P x ^ 2)_∞ ≠ 0 := by
  refine qPochhammerInf_ne_zero _ (n27_p10_normP2 hx) fun i h ↦ ?_
  have h1 : ‖n27_P x ^ 2 * (n27_P x ^ 2) ^ i‖ < 1 := by
    rw [← pow_succ']
    exact (norm_pow _ _).trans_lt (pow_lt_one₀ (norm_nonneg _) (n27_p10_normP2 hx) (by omega))
  rw [h] at h1
  simp at h1

lemma n27_p10_choose (k : ℕ) : k.choose 2 * 2 + 2 * k = k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

/-- `ρ″_k = (−1)ᵏq^{k(k−1)/2}qᵏ/((q; q)_k(q; q)_∞)` at `q = P²`. -/
lemma n27_p10_rho2_eq (x : ℂ) (k : ℕ) :
    n27_rho2 x k = eulerCoeff (n27_P x ^ 2) k * (n27_P x ^ 2) ^ k /
      (n27_P x ^ 2; n27_P x ^ 2)_∞ := by
  rw [n27_rho2, eulerCoeff]
  have e : n27_P x ^ (k ^ 2 + k) = (n27_P x ^ 2) ^ k.choose 2 * (n27_P x ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← n27_p10_choose k]
    ring_nf
  rw [e]
  ring

lemma n27_p10_pow_odd (x : ℂ) (k : ℕ) :
    n27_P x * (n27_P x ^ 2) ^ k = n27_P x ^ (2 * k + 1) := by
  rw [← pow_mul, pow_succ']

/-- **The second expansion of Lemma P10 (i):** `1/(−Pw; P²)_∞ = Σ_k ρ″_k/(1 + P^{2k+1}w)`. -/
theorem n27_p10_hasSum_pf2 (hx : x.im < 0) {w : ℂ}
    (hw : ∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * w ≠ 0) :
    HasSum (fun k : ℕ ↦ n27_rho2 x k / (1 + n27_P x ^ (2 * k + 1) * w))
      (1 / (-n27_P x * w; n27_P x ^ 2)_∞) := by
  have hw' : ∀ j : ℕ, -n27_P x * w * (n27_P x ^ 2) ^ j ≠ 1 := fun j h ↦ by
    apply hw j
    rw [← n27_p10_pow_odd]
    linear_combination -h
  have h := (hasSum_inv_qPochhammerInf_pf (n27_p10_P2_ne x) (n27_p10_normP2 hx) hw').div_const
    (n27_P x ^ 2; n27_P x ^ 2)_∞
  have h0 := n27_p10_P2inf_ne hx
  have hv : (n27_P x ^ 2; n27_P x ^ 2)_∞ / (-n27_P x * w; n27_P x ^ 2)_∞ /
      (n27_P x ^ 2; n27_P x ^ 2)_∞ = 1 / (-n27_P x * w; n27_P x ^ 2)_∞ := by
    rw [div_right_comm, div_self h0]
  rw [hv] at h
  · convert h using 1
    funext k
    rw [pfTerm, n27_p10_rho2_eq, ← n27_p10_pow_odd]
    have : (1 : ℂ) - -n27_P x * w * (n27_P x ^ 2) ^ k = 1 + n27_P x * (n27_P x ^ 2) ^ k * w := by
      ring
    rw [this]
    field_simp

/-- **The first expansion of Lemma P10 (i)** (general `w̃`, proof of Theorem 38 of v56):
`Σ_k ρ_k(w̃)/(1 + P^{2k+1}w) = 1/((1 + w/w̃)(−Pw; P²)_∞) − (1/(Pw̃; P²)_∞)/(1 + w/w̃)`. -/
theorem n27_p10_hasSum_pf1 (hx : x.im < 0) {ω w : ℂ} (hω0 : ω ≠ 0)
    (hω : ∀ k : ℕ, ω * n27_P x ^ (2 * k + 1) ≠ 1)
    (hw : ∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * w ≠ 0) (hwω : 1 + w / ω ≠ 0) :
    HasSum (fun k : ℕ ↦ n27_rho x ω k / (1 + n27_P x ^ (2 * k + 1) * w))
      (1 / ((1 + w / ω) * (-n27_P x * w; n27_P x ^ 2)_∞) -
        1 / (n27_P x * ω; n27_P x ^ 2)_∞ / (1 + w / ω)) := by
  have hA := (n27_p10_hasSum_pf2 hx hw).div_const (1 + w / ω)
  have hω' : ∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * -ω ≠ 0 := fun k h ↦ by
    apply hω k; linear_combination -h
  have hB := (n27_p10_hasSum_pf2 hx hω').div_const (1 + w / ω)
  have e : -n27_P x * -ω = n27_P x * ω := by ring
  rw [e] at hB
  have h := hA.sub hB
  have ev : 1 / (-n27_P x * w; n27_P x ^ 2)_∞ / (1 + w / ω) =
      1 / ((1 + w / ω) * (-n27_P x * w; n27_P x ^ 2)_∞) := by
    rw [div_div, mul_comm]
  rw [ev] at h
  convert h using 1
  funext k
  have h0 := n27_p10_P2inf_ne hx
  have hk : (n27_P x ^ 2; n27_P x ^ 2)_k ≠ 0 :=
    qPochhammer_self_ne_zero (n27_p10_normP2 hx) k
  have h1 : 1 - ω * n27_P x ^ (2 * k + 1) ≠ 0 := sub_ne_zero.mpr (hω k).symm
  have h2 := hw k
  have h3 := hω' k
  rw [n27_rho, n27_rho2]
  have ep : n27_P x ^ (k ^ 2 + 3 * k + 1) = n27_P x ^ (k ^ 2 + k) * n27_P x ^ (2 * k + 1) := by
    rw [← pow_add]; ring_nf
  rw [ep]
  set p := n27_P x ^ (2 * k + 1)
  have e3 : 1 + p * -ω = 1 - ω * p := by ring
  rw [e3]
  have hwω' : ω + w ≠ 0 := by
    intro h; apply hwω; field_simp; linear_combination h
  field_simp
  ring

/-- `Σ_k |ρ″_k| < ∞`. -/
lemma n27_p10_summable_rho2 (hx : x.im < 0) : Summable fun k : ℕ ↦ ‖n27_rho2 x k‖ := by
  have := (summable_norm_eulerCoeff_mul_pow (n27_p10_P2_ne x) (n27_p10_normP2 hx)
    (n27_P x ^ 2)).div_const ‖(n27_P x ^ 2; n27_P x ^ 2)_∞‖
  refine this.congr fun k ↦ ?_
  rw [n27_p10_rho2_eq, norm_div]

/-- `Σ_k |ρ_k(w̃)| < ∞` for `w̃P^{2k+1} ≠ 1`. -/
lemma n27_p10_summable_rho (hx : x.im < 0) {ω : ℂ} (hω : ∀ k : ℕ, ω * n27_P x ^ (2 * k + 1) ≠ 1) :
    Summable fun k : ℕ ↦ ‖n27_rho x ω k‖ := by
  have hw : ∀ j : ℕ, ω * n27_P x * (n27_P x ^ 2) ^ j ≠ 1 := fun j ↦ by
    rw [mul_assoc, n27_p10_pow_odd]; exact hω j
  obtain ⟨c, hc, hb⟩ := exists_le_norm_one_sub_mul_pow (n27_p10_normP2 hx) hw
  refine ((n27_p10_summable_rho2 hx).mul_left (‖ω‖ / c)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hk := hb k
  rw [mul_assoc, n27_p10_pow_odd] at hk
  have e : n27_rho x ω k = -(n27_rho2 x k * (ω * n27_P x ^ (2 * k + 1)) /
      (1 - ω * n27_P x ^ (2 * k + 1))) := by
    rw [n27_rho, n27_rho2]
    have ep : n27_P x ^ (k ^ 2 + 3 * k + 1) =
        n27_P x ^ (k ^ 2 + k) * n27_P x ^ (2 * k + 1) := by
      rw [← pow_add]; ring_nf
    have h0 := n27_p10_P2inf_ne hx
    have hk0 : (n27_P x ^ 2; n27_P x ^ 2)_k ≠ 0 :=
      qPochhammer_self_ne_zero (n27_p10_normP2 hx) k
    have h1 : 1 - ω * n27_P x ^ (2 * k + 1) ≠ 0 := sub_ne_zero.mpr (hω k).symm
    rw [ep, pow_succ (-1 : ℂ) k]
    field_simp
  rw [e, norm_neg, norm_div, norm_mul, norm_mul]
  have hP : ‖n27_P x ^ (2 * k + 1)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (n27_p10_normP hx).le
  have hc' : 0 < ‖1 - ω * n27_P x ^ (2 * k + 1)‖ := hc.trans_le hk
  rw [div_le_iff₀ hc']
  calc ‖n27_rho2 x k‖ * (‖ω‖ * ‖n27_P x ^ (2 * k + 1)‖)
      ≤ ‖n27_rho2 x k‖ * (‖ω‖ * 1) := by gcongr
    _ = ‖ω‖ / c * ‖n27_rho2 x k‖ * c := by field_simp
    _ ≤ ‖ω‖ / c * ‖n27_rho2 x k‖ * ‖1 - ω * n27_P x ^ (2 * k + 1)‖ := by gcongr

end MockTheta.N27
