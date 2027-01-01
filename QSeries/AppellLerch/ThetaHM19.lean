module

public import QSeries.AppellLerch.ThetaZeroCount
public import QSeries.AppellLerch.JThetaParity
public import QSeries.AppellLerch.ThetaPairProduct
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Hickerson–Mortenson's theta function identity (1.9)

For `0 < |q| < 1` and `x ≠ 0` (Hickerson–Mortenson, *Hecke-type double sums, Appell–Lerch sums,
and mock theta functions, I*, Proc. LMS 109 (2014), Proposition 1.7, (1.9)):
`J̄_{5,20}·j(−q⁶x; q³⁰)·j(−q³x³; q³⁰) − q²x²·J̄_{30,120}·j(−qx; q⁵)·j(−q²⁷x²; q³⁰)
  = j(q²x²; q²⁰)·j(q⁶x; q¹⁵)·j(q¹²x²; q⁶⁰)` (`jTheta_hm19`), `J̄_{a,m} = j(−qᵃ; qᵐ)`.

Proof as in H–M: with `q = s²`, the difference `hm19F s x` satisfies
`F(q³⁰x)·x¹⁰ = q⁻¹⁰⁵·F(x)` (`hm19F_fe`) and vanishes at the eleven points
`−q⁹, −q¹⁹, −q²⁴, −q²⁹` (all three terms vanish), `q⁹, q¹⁹, q²⁹, q²⁴` (by `J̄_{0,m} = 2J̄_{m,4m}`,
`jTheta_neg_one_eq_two`), `±iq^{3/2}, iq^{33/2}` (by `jTheta_pair_I`:
`j(z; t⁴)j(−z; t⁴) = j(it; t²)j(z²; t⁸)`), which lie in distinct `q³⁰`-orbits; zero counting
(`eq_zero_of_theta_zeros`) gives `F = 0`. (H–M list `±q^{3/2}`, `±q^{33/2}` instead of
`±iq^{3/2}`, `±iq^{33/2}`.)

General tools: `jTheta_pow_mul_eq_div` (`j(Qᵏz; Q) = (−1)ᵏj(z; Q)/(Q^{k(k−1)/2}zᵏ)`),
`jTheta_eq_of_mul_eq` (`j(z; Q) = j(Q/z; Q)`).
-/

@[expose] public section

namespace QSeries.AppellLerch

noncomputable section

open Complex

/-- `j(Qᵏz; Q) = (−1)ᵏ·j(z; Q)/(Q^{k(k−1)/2}·zᵏ)`. -/
theorem jTheta_pow_mul_eq_div {Q z : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) (k : ℕ) :
    jTheta Q (Q ^ k * z) = (-1) ^ k * jTheta Q z / (Q ^ (k.choose 2) * z ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : Q ^ k * z ≠ 0 := mul_ne_zero (pow_ne_zero k hQ0) hz
    rw [show Q ^ (k + 1) * z = Q * (Q ^ k * z) by ring, jTheta_mul_q hQ0 hQ hw, ih,
      Nat.choose_succ_succ, Nat.choose_one_right]
    field_simp
    ring

/-- `j(z; Q) = j(w; Q)` for `zw = Q`. -/
theorem jTheta_eq_of_mul_eq {Q z w : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0)
    (h : z * w = Q) : jTheta Q z = jTheta Q w := by
  have hw : w = Q * z⁻¹ := by rw [← h]; field_simp
  rw [hw, jTheta_mul_q hQ0 hQ (inv_ne_zero hz), jTheta_inv hQ hz]
  field_simp

/-- `j(Qᵏ; Q) = 0`. -/
theorem jTheta_pow_eq_zero {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (k : ℕ) :
    jTheta Q (Q ^ k) = 0 := by
  have := jTheta_zpow hQ0 hQ k
  rwa [zpow_natCast] at this

/-- `j(−1; Q) = 2j(−Q; Q⁴)`. -/
theorem jTheta_neg_one_eq_two {Q P : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hP : P = Q ^ 4) :
    jTheta Q (-1) = 2 * jTheta P (-Q) := by
  have h := jTheta_add_neg hQ0 hQ one_ne_zero
  have h1 : jTheta Q 1 = 0 := by simpa using jTheta_pow_eq_zero hQ0 hQ 0
  rw [h1, zero_add, one_pow, mul_one] at h
  rw [h, hP]

/-- `j(it; t²) = (t⁴; t⁴)∞(t⁴; t⁸)∞`. -/
theorem jTheta_I_mul {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    jTheta (t ^ 2) (I * t) = qPochhammerInf (t ^ 4) (t ^ 4) * qPochhammerInf (t ^ 4) (t ^ 8) := by
  have ht2 : ‖t ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero
  have ht4 : ‖t ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  have h1 := qPochhammerInf_mul_neg ht2 (I * t)
  have h2 := qPochhammerInf_even_mul_odd ht2 (t ^ 2)
  have h3 := qPochhammerInf_mul_neg ht4 (t ^ 2)
  have e1 : t ^ 2 / (I * t) = -(I * t) := by
    field_simp; rw [I_sq]; ring
  have e2 : (I * t) ^ 2 = -t ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [e2, show (t ^ 2) ^ 2 = t ^ 4 by ring] at h1
  rw [show t ^ 2 * t ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 2 = t ^ 4 by ring] at h2
  rw [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 4) ^ 2 = t ^ 8 by ring] at h3
  rw [jTheta, e1, h1, h2]
  linear_combination qPochhammerInf (t ^ 4) (t ^ 4) * h3

/-- `j(z; t⁴)·j(−z; t⁴) = j(it; t²)·j(z²; t⁸)`. -/
theorem jTheta_pair_I {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (z : ℂ) :
    jTheta (t ^ 4) z * jTheta (t ^ 4) (-z) = jTheta (t ^ 2) (I * t) * jTheta (t ^ 8) (z ^ 2) := by
  have ht4 : ‖t ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by norm_num)
  rw [jTheta_mul_jTheta_neg ht4, jTheta_I_mul ht0 ht, show (t ^ 4) ^ 2 = t ^ 8 by ring]

/-! ### The identity in terms of `s`, `q = s²` -/

variable {s : ℂ}

lemma hm19_norm (hs : ‖s‖ < 1) {N : ℕ} (hN : N ≠ 0) : ‖s ^ N‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hN

lemma hm19_sh (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (N : ℕ) {z : ℂ} (hz : z ≠ 0) (k c : ℕ)
    (hc : k.choose 2 = c := by decide) (hN : N ≠ 0 := by norm_num) :
    jTheta (s ^ N) ((s ^ N) ^ k * z) = (-1) ^ k * jTheta (s ^ N) z / ((s ^ N) ^ c * z ^ k) := by
  rw [jTheta_pow_mul_eq_div (pow_ne_zero N hs0) (hm19_norm hs hN) hz, hc]

lemma hm19_zero (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (N : ℕ) {k : ℕ} (hN : N ≠ 0 := by norm_num) :
    jTheta (s ^ N) ((s ^ N) ^ k) = 0 :=
  jTheta_pow_eq_zero (pow_ne_zero N hs0) (hm19_norm hs hN) k

lemma hm19_refl (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (N : ℕ) {z w : ℂ} (hz : z ≠ 0) (h : z * w = s ^ N)
    (hN : N ≠ 0 := by norm_num) : jTheta (s ^ N) z = jTheta (s ^ N) w :=
  jTheta_eq_of_mul_eq (pow_ne_zero N hs0) (hm19_norm hs hN) hz h

lemma hm19_half1 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    jTheta (s ^ 10) (-1) = 2 * jTheta (s ^ 40) (-s ^ 10) :=
  jTheta_neg_one_eq_two (pow_ne_zero _ hs0) (hm19_norm hs (by norm_num)) (by ring)

lemma hm19_half2 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    jTheta (s ^ 60) (-1) = 2 * jTheta (s ^ 240) (-s ^ 60) :=
  jTheta_neg_one_eq_two (pow_ne_zero _ hs0) (hm19_norm hs (by norm_num)) (by ring)

lemma hm19_pair (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    jTheta (s ^ 60) (I * s ^ 15) * jTheta (s ^ 60) (-I * s ^ 15) =
      jTheta (s ^ 30) (I * s ^ 15) * jTheta (s ^ 120) (-s ^ 30) := by
  have h := jTheta_pair_I (pow_ne_zero 15 hs0) (hm19_norm hs (N := 15) (by norm_num))
    (I * s ^ 15)
  rw [← pow_mul, ← pow_mul, ← pow_mul, show -(I * s ^ 15) = -I * s ^ 15 by ring,
    show (I * s ^ 15) ^ 2 = -s ^ 30 by rw [mul_pow, I_sq]; ring] at h
  exact h

/-- The difference of the two sides of H–M (1.9) at `q = s²`. -/
def hm19F (s x : ℂ) : ℂ :=
  jTheta (s ^ 40) (-s ^ 10) * jTheta (s ^ 60) (-s ^ 12 * x) * jTheta (s ^ 60) (-s ^ 6 * x ^ 3) -
    s ^ 4 * x ^ 2 * jTheta (s ^ 240) (-s ^ 60) * jTheta (s ^ 10) (-s ^ 2 * x) *
      jTheta (s ^ 60) (-s ^ 54 * x ^ 2) -
    jTheta (s ^ 40) (s ^ 4 * x ^ 2) * jTheta (s ^ 30) (s ^ 12 * x) *
      jTheta (s ^ 120) (s ^ 24 * x ^ 2)

lemma hm19F_fe (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    hm19F s (s ^ 60 * x) * x ^ 10 = (s ^ 210)⁻¹ * hm19F s x := by
  have h1 : -s ^ 12 * x ≠ 0 := by simp [hs0, hx]
  have h2 : -s ^ 6 * x ^ 3 ≠ 0 := by simp [hs0, hx]
  have h3 : -s ^ 2 * x ≠ 0 := by simp [hs0, hx]
  have h4 : -s ^ 54 * x ^ 2 ≠ 0 := by simp [hs0, hx]
  have h5 : s ^ 4 * x ^ 2 ≠ 0 := by simp [hs0, hx]
  have h6 : s ^ 12 * x ≠ 0 := by simp [hs0, hx]
  have h7 : s ^ 24 * x ^ 2 ≠ 0 := by simp [hs0, hx]
  unfold hm19F
  rw [show -s ^ 12 * (s ^ 60 * x) = (s ^ 60) ^ 1 * (-s ^ 12 * x) by ring,
    show -s ^ 6 * (s ^ 60 * x) ^ 3 = (s ^ 60) ^ 3 * (-s ^ 6 * x ^ 3) by ring,
    show -s ^ 2 * (s ^ 60 * x) = (s ^ 10) ^ 6 * (-s ^ 2 * x) by ring,
    show -s ^ 54 * (s ^ 60 * x) ^ 2 = (s ^ 60) ^ 2 * (-s ^ 54 * x ^ 2) by ring,
    show s ^ 4 * (s ^ 60 * x) ^ 2 = (s ^ 40) ^ 3 * (s ^ 4 * x ^ 2) by ring,
    show s ^ 12 * (s ^ 60 * x) = (s ^ 30) ^ 2 * (s ^ 12 * x) by ring,
    show s ^ 24 * (s ^ 60 * x) ^ 2 = (s ^ 120) ^ 1 * (s ^ 24 * x ^ 2) by ring,
    hm19_sh hs0 hs 60 h1 1 0, hm19_sh hs0 hs 60 h2 3 3, hm19_sh hs0 hs 10 h3 6 15,
    hm19_sh hs0 hs 60 h4 2 1, hm19_sh hs0 hs 40 h5 3 3, hm19_sh hs0 hs 30 h6 2 1,
    hm19_sh hs0 hs 120 h7 1 0]
  field_simp

lemma hm19_dpow {Q c : ℂ} (hQ : ‖Q‖ < 1) (hc : c ≠ 0) (k : ℕ) :
    DifferentiableOn ℂ (fun x : ℂ ↦ jTheta Q (c * x ^ k)) {0}ᶜ :=
  (differentiableOn_jTheta hQ).comp
    ((differentiable_const c).mul (differentiable_pow k)).differentiableOn
    fun _ hx ↦ mul_ne_zero hc (pow_ne_zero k hx)

lemma hm19F_diff (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : DifferentiableOn ℂ (hm19F s) {0}ᶜ := by
  have n : ∀ {N : ℕ}, N ≠ 0 → ‖s ^ N‖ < 1 := fun h ↦ hm19_norm hs h
  have hA2 := differentiableOn_jTheta_mul (n (N := 60) (by norm_num)) (a := -s ^ 12) (by simp [hs0])
  have hA3 := hm19_dpow (n (N := 60) (by norm_num)) (c := -s ^ 6) (by simp [hs0]) 3
  have hB2 := differentiableOn_jTheta_mul (n (N := 10) (by norm_num)) (a := -s ^ 2) (by simp [hs0])
  have hB3 := hm19_dpow (n (N := 60) (by norm_num)) (c := -s ^ 54) (by simp [hs0]) 2
  have hC1 := hm19_dpow (n (N := 40) (by norm_num)) (c := s ^ 4) (by simp [hs0]) 2
  have hC2 := differentiableOn_jTheta_mul (n (N := 30) (by norm_num)) (a := s ^ 12) (by simp [hs0])
  have hC3 := hm19_dpow (n (N := 120) (by norm_num)) (c := s ^ 24) (by simp [hs0]) 2
  have hx2 : DifferentiableOn ℂ (fun x : ℂ ↦ s ^ 4 * x ^ 2) {0}ᶜ :=
    ((differentiable_const _).mul (differentiable_pow 2)).differentiableOn
  exact ((((differentiableOn_const _).mul hA2).mul hA3).sub
    (((hx2.mul (differentiableOn_const _)).mul hB2).mul hB3)).sub ((hC1.mul hC2).mul hC3)

/-! ### The eleven zeros -/

lemma hm19F_neg18 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = -s ^ 18) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 1 by rw [hx]; ring, hm19_zero hs0 hs 60]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 2 by rw [hx]; ring, hm19_zero hs0 hs 10]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 1 by rw [hx]; ring, hm19_zero hs0 hs 40]
  subst hx
  simp

lemma hm19F_neg38 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = -s ^ 38) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 2 by rw [hx]; ring, hm19_zero hs0 hs 60]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 4 by rw [hx]; ring, hm19_zero hs0 hs 10]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 2 by rw [hx]; ring, hm19_zero hs0 hs 40]
  subst hx
  simp

lemma hm19F_neg48 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = -s ^ 48) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = (s ^ 60) ^ 1 by rw [hx]; ring, hm19_zero hs0 hs 60]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 5 by rw [hx]; ring, hm19_zero hs0 hs 10]
  rw [show s ^ 24 * x ^ 2 = (s ^ 120) ^ 1 by rw [hx]; ring, hm19_zero hs0 hs 120]
  subst hx
  simp

lemma hm19F_neg58 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = -s ^ 58) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 3 by rw [hx]; ring, hm19_zero hs0 hs 60]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 6 by rw [hx]; ring, hm19_zero hs0 hs 10]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 3 by rw [hx]; ring, hm19_zero hs0 hs 40]
  subst hx
  simp

lemma hm19F_pos18 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = s ^ 18) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = -s ^ 30 by rw [hx]; ring]
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 1 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp) 1 0]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 2 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 10 (by simp) 2 1]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 1 * (-s ^ 30) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp [hs0]) 1 0]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 1 by rw [hx]; ring, hm19_zero hs0 hs 40]
  subst hx
  rw [hm19_half1 hs0 hs, hm19_half2 hs0 hs]
  field_simp
  ring

lemma hm19F_pos38 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = s ^ 38) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = -s ^ 50 by rw [hx]; ring]
  rw [hm19_refl hs0 hs 60 (z := -s ^ 50) (w := -s ^ 10) (by simp [hs0])
    (by ring)]
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 2 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp) 2 1]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 4 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 10 (by simp) 4 6]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 2 * (-s ^ 10) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp [hs0]) 2 1]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 2 by rw [hx]; ring, hm19_zero hs0 hs 40]
  subst hx
  rw [hm19_half1 hs0 hs, hm19_half2 hs0 hs]
  field_simp
  ring

lemma hm19F_pos58 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = s ^ 58) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = (s ^ 60) ^ 1 * (-s ^ 10) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp [hs0]) 1 0]
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 3 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp) 3 3]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 6 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 10 (by simp) 6 15]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 2 * (-s ^ 50) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp [hs0]) 2 1]
  rw [hm19_refl hs0 hs 60 (z := -s ^ 50) (w := -s ^ 10) (by simp [hs0])
    (by ring)]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 3 by rw [hx]; ring, hm19_zero hs0 hs 40]
  subst hx
  rw [hm19_half1 hs0 hs, hm19_half2 hs0 hs]
  field_simp
  ring

lemma hm19F_pos48 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = s ^ 48) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = (s ^ 60) ^ 1 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp) 1 0]
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 2 * (-s ^ 30) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp [hs0]) 2 1]
  rw [show -s ^ 2 * x = (s ^ 10) ^ 5 * (-1) by rw [hx]; ring,
    hm19_sh hs0 hs 10 (by simp) 5 10]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 2 * (-s ^ 30) by rw [hx]; ring,
    hm19_sh hs0 hs 60 (by simp [hs0]) 2 1]
  rw [show s ^ 12 * x = (s ^ 30) ^ 2 by rw [hx]; ring, hm19_zero hs0 hs 30]
  subst hx
  rw [hm19_half1 hs0 hs, hm19_half2 hs0 hs]
  field_simp
  ring

lemma hm19F_i3 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = I * s ^ 3) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = -I * s ^ 15 by rw [hx]; ring]
  rw [show -s ^ 6 * x ^ 3 = I * s ^ 15 by rw [hx]; linear_combination (-I*s ^ 15) * I_sq]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 1 by
      rw [hx]; linear_combination (-s ^ 60) * I_sq, hm19_zero hs0 hs 60]
  rw [show s ^ 4 * x ^ 2 = -s ^ 10 by rw [hx]; linear_combination (s ^ 10) * I_sq]
  rw [show s ^ 12 * x = I * s ^ 15 by rw [hx]; ring]
  rw [show s ^ 24 * x ^ 2 = -s ^ 30 by rw [hx]; linear_combination (s ^ 30) * I_sq]
  subst hx
  -- A factors: -I * s ^ 15, I * s ^ 15
  linear_combination (norm := skip)
    (jTheta (s ^ 40) (-s ^ 10) * 1 * 1) * hm19_pair hs0 hs
  field_simp
  ring_nf

lemma hm19F_negi3 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = -I * s ^ 3) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = I * s ^ 15 by rw [hx]; ring]
  rw [show -s ^ 6 * x ^ 3 = -I * s ^ 15 by rw [hx]; linear_combination (I*s ^ 15) * I_sq]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 1 by
      rw [hx]; linear_combination (-s ^ 60) * I_sq, hm19_zero hs0 hs 60]
  rw [show s ^ 4 * x ^ 2 = -s ^ 10 by rw [hx]; linear_combination (s ^ 10) * I_sq]
  rw [show s ^ 12 * x = -I * s ^ 15 by rw [hx]; ring]
  rw [hm19_refl hs0 hs 30 (z := -I * s ^ 15) (w := I * s ^ 15) (by simp [hs0])
    (by linear_combination (-s ^ 30) * I_sq)]
  rw [show s ^ 24 * x ^ 2 = -s ^ 30 by rw [hx]; linear_combination (s ^ 30) * I_sq]
  subst hx
  -- A factors: I * s ^ 15, -I * s ^ 15
  linear_combination (norm := skip)
    (jTheta (s ^ 40) (-s ^ 10) * 1 * 1) * hm19_pair hs0 hs
  field_simp
  ring_nf

lemma hm19F_i33 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x = I * s ^ 33) :
    hm19F s x = 0 := by
  unfold hm19F
  rw [show -s ^ 12 * x = -I * s ^ 45 by rw [hx]; ring]
  rw [hm19_refl hs0 hs 60 (z := -I * s ^ 45) (w := I * s ^ 15) (by simp [hs0])
    (by linear_combination (-s ^ 60) * I_sq)]
  rw [show -s ^ 6 * x ^ 3 = (s ^ 60) ^ 1 * (I * s ^ 45) by
      rw [hx]; linear_combination (-I*s ^ 105) * I_sq,
    hm19_sh hs0 hs 60 (by simp [hs0]) 1 0]
  rw [hm19_refl hs0 hs 60 (z := I * s ^ 45) (w := -I * s ^ 15) (by simp [hs0])
    (by linear_combination (-s ^ 60) * I_sq)]
  rw [show -s ^ 54 * x ^ 2 = (s ^ 60) ^ 2 by
      rw [hx]; linear_combination (-s ^ 120) * I_sq, hm19_zero hs0 hs 60]
  rw [show s ^ 4 * x ^ 2 = (s ^ 40) ^ 1 * (-s ^ 30) by rw [hx]; linear_combination (s ^ 70) * I_sq,
    hm19_sh hs0 hs 40 (by simp [hs0]) 1 0]
  rw [hm19_refl hs0 hs 40 (z := -s ^ 30) (w := -s ^ 10) (by simp [hs0])
    (by ring)]
  rw [show s ^ 12 * x = (s ^ 30) ^ 1 * (I * s ^ 15) by rw [hx]; ring,
    hm19_sh hs0 hs 30 (by simp [hs0]) 1 0]
  rw [show s ^ 24 * x ^ 2 = -s ^ 90 by rw [hx]; linear_combination (s ^ 90) * I_sq]
  rw [hm19_refl hs0 hs 120 (z := -s ^ 90) (w := -s ^ 30) (by simp [hs0])
    (by ring)]
  subst hx
  -- A factors: I * s ^ 15, -I * s ^ 15
  linear_combination (norm := skip)
    (jTheta (s ^ 40) (-s ^ 10) * 1 * ((-1) ^ 1 / ((s ^ 60) ^ 0 * (I * s ^ 45) ^ 1)))
      * hm19_pair hs0 hs
  field_simp
  ring_nf


/-- `hm19F s x = 0`: H–M (1.9) at `q = s²`, by zero counting. -/
theorem hm19F_eq_zero (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {x : ℂ} (hx : x ≠ 0) : hm19F s x = 0 := by
  let cc : Fin 11 → ℕ := ![2, 2, 2, 2, 0, 0, 0, 0, 1, 3, 1]
  let ee : Fin 11 → ℕ := ![18, 38, 48, 58, 18, 38, 58, 48, 3, 3, 33]
  have hcc : ∀ i, cc i < 4 := by decide
  have hee : ∀ i, ee i < 60 := by decide
  have hne : ∀ i j, i ≠ j → cc i ≠ cc j ∨ ee i ≠ ee j := by decide
  refine eq_zero_of_theta_zeros (pow_ne_zero 60 hs0) (hm19_norm hs (by norm_num)) (n := 10)
    (hm19F_diff hs0 hs) (fun y hy ↦ hm19F_fe hs0 hs hy) (fun i ↦ I ^ cc i * s ^ ee i)
    (fun i ↦ mul_ne_zero (pow_ne_zero _ I_ne_zero) (pow_ne_zero _ hs0))
    (fun i j hij m ↦ orbit_ne_of_pow hs0 hs (hcc i) (hcc j) (hee i) (hee j) (hne i j hij) m)
    (fun i ↦ ?_) hx
  have i2 : I ^ 2 = -1 := I_sq
  have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  fin_cases i
  · exact hm19F_neg18 hs0 hs (by simp [cc, ee, i2])
  · exact hm19F_neg38 hs0 hs (by simp [cc, ee, i2])
  · exact hm19F_neg48 hs0 hs (by simp [cc, ee, i2])
  · exact hm19F_neg58 hs0 hs (by simp [cc, ee, i2])
  · exact hm19F_pos18 hs0 hs (by simp [cc, ee])
  · exact hm19F_pos38 hs0 hs (by simp [cc, ee])
  · exact hm19F_pos58 hs0 hs (by simp [cc, ee])
  · exact hm19F_pos48 hs0 hs (by simp [cc, ee])
  · exact hm19F_i3 hs0 hs (by simp [cc, ee])
  · exact hm19F_negi3 hs0 hs (by simp [cc, ee, i3])
  · exact hm19F_i33 hs0 hs (by simp [cc, ee])

/-- **Hickerson–Mortenson (1.9)**: for `0 < |q| < 1`, `x ≠ 0`,
`J̄_{5,20}·j(−q⁶x; q³⁰)·j(−q³x³; q³⁰) − q²x²·J̄_{30,120}·j(−qx; q⁵)·j(−q²⁷x²; q³⁰)
  = j(q²x²; q²⁰)·j(q⁶x; q¹⁵)·j(q¹²x²; q⁶⁰)`. -/
theorem jTheta_hm19 {q x : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    jTheta (q ^ 20) (-q ^ 5) * jTheta (q ^ 30) (-q ^ 6 * x) * jTheta (q ^ 30) (-q ^ 3 * x ^ 3) -
        q ^ 2 * x ^ 2 * jTheta (q ^ 120) (-q ^ 30) * jTheta (q ^ 5) (-q * x) *
          jTheta (q ^ 30) (-q ^ 27 * x ^ 2) =
      jTheta (q ^ 20) (q ^ 2 * x ^ 2) * jTheta (q ^ 15) (q ^ 6 * x) *
        jTheta (q ^ 60) (q ^ 12 * x ^ 2) := by
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq q (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs2; exact hq0 hs2.symm
  have hs : ‖s‖ < 1 := by
    have h : ‖s‖ ^ 2 < 1 := by rw [← norm_pow, hs2]; exact hq
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).mp h
  have h := hm19F_eq_zero hs0 hs hx
  unfold hm19F at h
  subst hs2
  simp only [← pow_mul]
  norm_num at h ⊢
  linear_combination h

end

end QSeries.AppellLerch
