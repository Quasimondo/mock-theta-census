module

public import MockTheta.N77R12Near
public import QSeries.Analytic.QPochEulerMaclaurin
public import QSeries.Analytic.QPochhammerDissect
public import QSeries.Analytic.QPochhammerParam
public import QSeries.Modular.ThetaPairS
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v281 Lemma P391: the gap in a cone and the class splitting of `(xq; q)_∞`

* `n77_r12_gap_cone`: for `¬ k ∣ d` and `Re s ≥ |s|·3/10`, `|1 − ζ^{2d}e^{−s}| ≥ c > 0`
  (a cone of half-angle `> 72°`, wider than the sector of `n77_r11_gap`).
* `n77_r12_q_pow`: `q^j = η^j e^{−2tj}`, `η = ζ²`; `n77_r12_dissect`: `(aq; q)_∞` is the product
  over the classes `b = 1, …, k` of `(aη^b e^{−bτ/k}; e^{−τ})_∞`, `τ = 2kt`.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- **The gap in the cone `Re s ≥ (3/10)|s|`**, uniformly over `ζ^{2d} ≠ 1`. -/
lemma n77_r12_gap_cone {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ c > 0, c ≤ 1 ∧ ∀ d : ℕ, ¬ k ∣ d → ∀ s : ℂ, 3 / 10 * ‖s‖ ≤ s.re →
      c ≤ ‖1 - qOf ((h : ℂ) / k) ^ (2 * d) * cexp (-s)‖ := by
  obtain ⟨g, hg0, hg⟩ := n77_r11_gap hk hc
  set g₀ := min g 1
  have hg₀ : 0 < g₀ := lt_min hg0 one_pos
  have hg₀1 : g₀ ≤ 1 := min_le_right _ _
  set c := min (g₀ / 2) (1 - Real.exp (-(3 / 20 * g₀)))
  have hc1 : 0 < 1 - Real.exp (-(3 / 20 * g₀)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  refine ⟨c, lt_min (by positivity) hc1, (min_le_left _ _).trans (by linarith), fun d hd s hs ↦ ?_⟩
  have hζ : ‖qOf ((h : ℂ) / k) ^ (2 * d)‖ = 1 := by
    rw [norm_pow, show ((h : ℂ) / k) = ((h / k : ℝ) : ℂ) by push_cast; ring,
      norm_qOf_ofReal, one_pow]
  have h1 : g₀ ≤ ‖1 - qOf ((h : ℂ) / k) ^ (2 * d)‖ := by
    have := hg d hd 0 (by simp)
    rw [neg_zero, Complex.exp_zero, mul_one] at this
    exact (min_le_left _ _).trans this
  have hsre : 0 ≤ s.re := le_trans (by positivity) hs
  rcases le_or_gt ‖s‖ (g₀ / 2) with hsm | hsm
  · -- small `s`: perturb `1 − ζ^{2d}`
    have h2 := n77_r11_norm_one_sub_exp_le hsre
    have e : 1 - qOf ((h : ℂ) / k) ^ (2 * d) * cexp (-s) =
        (1 - qOf ((h : ℂ) / k) ^ (2 * d)) + qOf ((h : ℂ) / k) ^ (2 * d) * (1 - cexp (-s)) := by
      ring
    have h3 := norm_sub_norm_le (1 - qOf ((h : ℂ) / k) ^ (2 * d))
      (-(qOf ((h : ℂ) / k) ^ (2 * d) * (1 - cexp (-s))))
    rw [sub_neg_eq_add, norm_neg, norm_mul, hζ, one_mul, ← e] at h3
    have : c ≤ g₀ / 2 := min_le_left _ _
    linarith
  · -- large `s`: `|e^{−s}| ≤ e^{−3g₀/20}`
    have h2 : ‖qOf ((h : ℂ) / k) ^ (2 * d) * cexp (-s)‖ ≤ Real.exp (-(3 / 20 * g₀)) := by
      rw [norm_mul, hζ, one_mul, Complex.norm_exp, neg_re]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 := norm_sub_norm_le (1 : ℂ) (qOf ((h : ℂ) / k) ^ (2 * d) * cexp (-s))
    rw [norm_one] at h3
    have : c ≤ 1 - Real.exp (-(3 / 20 * g₀)) := min_le_right _ _
    linarith

/-- The gap at the trivial class: `|1 − e^{−s}| ≥ 1 − e^{−Re s}`. -/
lemma n77_r12_gap_one (s : ℂ) : 1 - Real.exp (-s.re) ≤ ‖1 - cexp (-s)‖ := by
  have h3 := norm_sub_norm_le (1 : ℂ) (cexp (-s))
  rw [norm_one, Complex.norm_exp, neg_re] at h3
  exact h3

/-- `η = ζ²`. -/
def n77_r12_eta (h : ℤ) (k : ℕ) : ℂ := qOf ((h : ℂ) / k) ^ 2

lemma n77_r12_norm_eta (h : ℤ) (k : ℕ) : ‖n77_r12_eta h k‖ = 1 := by
  rw [n77_r12_eta, norm_pow, show ((h : ℂ) / k) = ((h / k : ℝ) : ℂ) by push_cast; ring,
    norm_qOf_ofReal, one_pow]

lemma n77_r12_eta_pow_k {h : ℤ} {k : ℕ} (hk : k ≠ 0) : n77_r12_eta h k ^ k = 1 := by
  rw [n77_r12_eta, ← pow_mul, mul_comm, pow_mul, n77_r12_zeta_pow_k hk, one_pow]

/-- `q^j = η^j e^{−2tj}`. -/
lemma n77_r12_q_pow (h : ℤ) (k : ℕ) (t : ℂ) (j : ℕ) :
    n77_r12_q h k t ^ j = n77_r12_eta h k ^ j * cexp (-(2 * t * j)) := by
  rw [n77_r12_q, ← pow_mul, cuspQ_pow, n77_r12_eta, ← pow_mul]
  congr 2; push_cast; ring

/-- `q^k = e^{−τ}`, `τ = 2kt`. -/
lemma n77_r12_q_pow_k {h : ℤ} {k : ℕ} (hk : k ≠ 0) (t : ℂ) :
    n77_r12_q h k t ^ k = cexp (-(2 * k * t)) := by
  rw [n77_r12_q_pow, n77_r12_eta_pow_k hk, one_mul]; congr 2; ring

/-- **Class splitting**: `(aq; q)_∞ = ∏_{j<k} (aη^{j+1}e^{−(j+1)τ/k}; e^{−τ})_∞`. -/
lemma n77_r12_dissect {h : ℤ} {k : ℕ} (hk : k ≠ 0) {t : ℂ} (ht : 0 < t.re) (a : ℂ) :
    qPochhammerInf (a * n77_r12_q h k t) (n77_r12_q h k t) =
      ∏ j ∈ range k, qPochhammerInf (a * n77_r12_eta h k ^ (j + 1) *
        cexp (-((((j + 1 : ℕ) : ℝ) / k : ℝ) * (2 * k * t)))) (cexp (-(2 * k * t))) := by
  rw [qPochhammerInf_dissect _ (n77_r12_norm_q_lt h k ht) (Nat.pos_of_ne_zero hk)]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n77_r12_q_pow_k hk, mul_assoc, ← pow_succ', n77_r12_q_pow, ← mul_assoc]
  congr 3
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp

/-- `η = ζ²` is a primitive `k`-th root of unity (`k` odd, `gcd(h, k) = 1`). -/
lemma n77_r12_eta_prim {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    IsPrimitiveRoot (n77_r12_eta h k) k := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  refine IsPrimitiveRoot.mk_of_lt _ (Nat.pos_of_ne_zero hk0) (n77_r12_eta_pow_k hk0)
    fun l hl hlk ↦ ?_
  rw [n77_r12_eta, ← pow_mul]
  exact n77_r11_zeta_pow_ne hk hc fun hd ↦ by have := Nat.le_of_dvd hl hd; omega

/-- The distribution relation over the classes `b = 1, …, k`. -/
lemma n77_r12_li2_sum {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∑ j ∈ range k, li2 (y * n77_r12_eta h k ^ (j + 1)) = li2 (y ^ k) / k := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  rw [← sum_li2_root_mul (n77_r12_eta_prim hk hc) (Nat.pos_of_ne_zero hk0) hy]
  have e := sum_range_succ' (fun b ↦ li2 (n77_r12_eta h k ^ b * y)) k
  rw [sum_range_succ, n77_r12_eta_pow_k hk0, pow_zero] at e
  have e2 : ∑ j ∈ range k, li2 (y * n77_r12_eta h k ^ (j + 1)) =
      ∑ j ∈ range k, li2 (n77_r12_eta h k ^ (j + 1) * y) :=
    sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [e2]; linear_combination e.symm

/-- **Euler–Maclaurin on one class** `(a e^{−cτ}; e^{−τ})_∞`, `τ = 2kt`, `c = (j+1)/k`. -/
lemma n77_r12_class_em {k : ℕ} {t : ℂ} (ht : n77_r10_Sec t) {a : ℂ} (ha : ‖a‖ ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 - a * cexp (-((y : ℂ) * (2 * k * t)))‖)
    {j : ℕ} (hj : j < k) :
    ∃ E : ℂ, ‖E‖ ≤ 2 * k * ‖t‖ * (1 / (12 * δ) + 1 / (6 * δ ^ 2)) ∧
      qPochhammerInf (a * cexp (-((((j + 1 : ℕ) : ℝ) / k : ℝ) * (2 * k * t))))
        (cexp (-(2 * k * t))) =
      cexp (-(li2 a / (2 * k * t)) + (1 / 2 - ((((j + 1 : ℕ) : ℝ) / k : ℝ) : ℂ)) *
        Complex.log (1 - a) + E) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htre := n77_r10_Sec_re ht
  have htn := n77_r10_Sec_norm ht
  have hτn : ‖(2 * k * t : ℂ)‖ = 2 * k * ‖t‖ := by
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_natCast]
  have hτre : (2 * k * t : ℂ).re = 2 * k * t.re := by
    rw [show (2 * k * t : ℂ) = ((2 * k : ℝ) : ℂ) * t by push_cast; ring, re_ofReal_mul]
  have hκ : 1 / 2 * ‖(2 * k * t : ℂ)‖ ≤ (2 * k * t : ℂ).re := by
    rw [hτn, hτre]; nlinarith
  have hτ0 : (2 * k * t : ℂ) ≠ 0 := by
    have h1 : t ≠ 0 := ht.1
    have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero h2) h1
  have ha1 : a ≠ 1 := by
    intro h1
    have := hgap 0 le_rfl
    rw [h1] at this; simp at this; linarith
  obtain ⟨E, hE, heq⟩ := qPochhammerInf_em (c := (((j + 1 : ℕ) : ℝ) / k)) (κ := 1 / 2) (δ := δ)
    (by norm_num) hκ hτ0 ha ha1 (by positivity)
    (by rw [div_le_one hk0]; exact_mod_cast hj) hδ hgap
  refine ⟨E, hE.trans (le_of_eq ?_), heq⟩
  rw [hτn]; field_simp; ring

/-- `s = v + yτ` stays in the cone `Re s ≥ (3/10)|s|`. -/
lemma n77_r12_cone_add {k : ℕ} {t v : ℂ} (ht : n77_r10_Sec t) (hv : 3 / 10 * ‖v‖ ≤ v.re) {y : ℝ}
    (hy : 0 ≤ y) : 3 / 10 * ‖v + (y : ℂ) * (2 * k * t)‖ ≤ (v + (y : ℂ) * (2 * k * t)).re := by
  have htn := n77_r10_Sec_norm ht
  have e : (y : ℂ) * (2 * k * t) = ((y * (2 * k) : ℝ) : ℂ) * t := by push_cast; ring
  rw [e, add_re, re_ofReal_mul]
  have h1 := norm_add_le v (((y * (2 * k) : ℝ) : ℂ) * t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : 0 ≤ y * (2 * k) := by positivity
  have h3 : y * (2 * k) * (3 / 10 * ‖t‖) ≤ y * (2 * k) * t.re := by
    apply mul_le_mul_of_nonneg_left _ h2; linarith [norm_nonneg t, n77_r10_Sec_re ht]
  nlinarith

/-- The uniform gap `δ` of the numerator classes `e^{−W/k}η^b`, `|W| ≥ ε` in the cone. -/
lemma n77_r12_num_gap {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ t : ℂ, n77_r10_Sec t → ∀ W : ℂ, 3 / 10 * ‖W‖ ≤ W.re → ε ≤ ‖W‖ →
      ∀ j : ℕ, j < k → ∀ y : ℝ, 0 ≤ y →
        δ ≤ ‖1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1) *
          cexp (-((y : ℂ) * (2 * k * t)))‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨c, hc0, hc1, hgap⟩ := n77_r12_gap_cone hk hc
  have hd1 : 0 < 1 - Real.exp (-(3 / 10 * ε / k)) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  refine ⟨min c (1 - Real.exp (-(3 / 10 * ε / k))), lt_min hc0 hd1,
    (min_le_left _ _).trans hc1, fun t ht W hW hWε j hj y hy ↦ ?_⟩
  have hWk : 3 / 10 * ‖W / k‖ ≤ (W / k).re := by
    rw [norm_div, Complex.norm_natCast, show (W / k) = ((1 / k : ℝ) : ℂ) * W by push_cast; ring,
      re_ofReal_mul]
    rw [show 3 / 10 * (‖W‖ / k) = 1 / k * (3 / 10 * ‖W‖) by ring]
    exact mul_le_mul_of_nonneg_left hW (by positivity)
  have hs := n77_r12_cone_add (k := k) ht hWk hy
  have e : cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1) * cexp (-((y : ℂ) * (2 * k * t))) =
      qOf ((h : ℂ) / k) ^ (2 * (j + 1)) * cexp (-(W / k + (y : ℂ) * (2 * k * t))) := by
    rw [n77_r12_eta, ← pow_mul, neg_add, Complex.exp_add]; ring
  rw [e]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj' | hj'
  · exact (min_le_left _ _).trans (hgap (j + 1) (fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega) _ hs)
  · rw [show 2 * (j + 1) = k * 2 by rw [Nat.succ_eq_add_one] at hj'; omega, pow_mul,
      n77_r12_zeta_pow_k hk0, one_pow, one_mul]
    refine (min_le_right _ _).trans ((sub_le_sub_left (Real.exp_le_exp.2 ?_) 1).trans
      (n77_r12_gap_one _))
    have h1 : 3 / 10 * ε / k ≤ (W / k).re := by
      have : 3 / 10 * ε / k ≤ 3 / 10 * ‖W / k‖ := by
        rw [norm_div, Complex.norm_natCast, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hWε hkr.le) (by norm_num)
      linarith
    have h2 : 0 ≤ ((y : ℂ) * (2 * k * t)).re := by
      rw [show (y : ℂ) * (2 * k * t) = ((y * (2 * k) : ℝ) : ℂ) * t by push_cast; ring,
        re_ofReal_mul]
      have := n77_r10_Sec_re ht; positivity
    rw [add_re]; linarith

/-- The class weights `c_j = (j+1)/k`. -/
def n77_r12_cw (k j : ℕ) : ℂ := ((((j + 1 : ℕ) : ℝ) / k : ℝ) : ℂ)

/-- **The numerator** `(xq; q)_∞`, `x = e^{−W/k}`, `|W| ≥ ε` in the cone:
`exp(−Li₂(e^{−W})/(kτ) + Σ_b (½ − b/k) log(1 − η^b x) + O(|t|))`. -/
theorem n77_r12_num {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, n77_r10_Sec t → ∀ W : ℂ, 3 / 10 * ‖W‖ ≤ W.re → ε ≤ ‖W‖ →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖t‖ ∧
        qPochhammerInf (cexp (-(W / k)) * n77_r12_q h k t) (n77_r12_q h k t) =
          cexp (-(li2 (cexp (-W)) / (k * (2 * k * t))) + ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) *
            Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) + E) := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨δ, hδ, -, hgap⟩ := n77_r12_num_gap hk hc hε
  set B : ℝ := 2 * k * (1 / (12 * δ) + 1 / (6 * δ ^ 2))
  have hB : 0 ≤ B := by positivity
  refine ⟨k * B, by positivity, fun t ht W hW hWε ↦ ?_⟩
  have htre := n77_r10_Sec_re ht
  have hx : ‖cexp (-(W / k))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos,
      show (W / k) = ((1 / k : ℝ) : ℂ) * W by push_cast; ring, re_ofReal_mul]
    exact mul_nonneg (by positivity) (le_trans (by positivity) hW)
  have ha : ∀ j : ℕ, ‖cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, norm_pow, n77_r12_norm_eta, one_pow, mul_one]; exact hx
  have H : ∀ j : ℕ, ∃ E : ℂ, j < k → ‖E‖ ≤ B * ‖t‖ ∧
      qPochhammerInf (cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1) *
        cexp (-((((j + 1 : ℕ) : ℝ) / k : ℝ) * (2 * k * t)))) (cexp (-(2 * k * t))) =
      cexp (-(li2 (cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) / (2 * k * t)) +
        (1 / 2 - n77_r12_cw k j) * Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) +
          E) := by
    intro j
    by_cases hj : j < k
    · obtain ⟨E, hE, heq⟩ := n77_r12_class_em (k := k) ht (ha j) hδ (fun y hy ↦
        hgap t ht W hW hWε j hj y hy) hj
      exact ⟨E, fun _ ↦ ⟨hE.trans (le_of_eq (by ring)), heq⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose E hE using H
  refine ⟨∑ j ∈ range k, E j, ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range k, ‖E j‖ ≤ ∑ _j ∈ range k, B * ‖t‖ :=
          sum_le_sum fun j hj ↦ (hE j (mem_range.1 hj)).1
      _ = k * B * ‖t‖ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [show cexp (-(W / k)) * n77_r12_q h k t = cexp (-(W / k)) * n77_r12_q h k t from rfl,
    n77_r12_dissect hk0 htre, prod_congr rfl fun j hj ↦ (hE j (mem_range.1 hj)).2,
    ← Complex.exp_sum]
  congr 1
  rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← sum_div,
    n77_r12_li2_sum hk hc hx, ← Complex.exp_nat_mul,
    show (k : ℂ) * -(W / k) = -W by field_simp]
  have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  field_simp

/-- **The denominator** `(q; q)_∞ = exp(π²(1 − 1/k)/(6τ) + Σ_{b<k}(½ − b/k) log(1 − η^b) + O(|t|))
·(e^{−τ}; e^{−τ})_∞`. -/
theorem n77_r12_den {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, n77_r10_Sec t → ∃ E : ℂ, ‖E‖ ≤ C * ‖t‖ ∧
      qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) =
        cexp (((π ^ 2 / 6 : ℝ) : ℂ) * (1 - 1 / k) / (2 * k * t) +
          ∑ j ∈ range (k - 1), (1 / 2 - n77_r12_cw k j) *
            Complex.log (1 - n77_r12_eta h k ^ (j + 1)) + E) *
          qPochhammerInf (cexp (-(2 * k * t))) (cexp (-(2 * k * t))) := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  obtain ⟨δ, hδ, -, hgap⟩ := n77_r12_gap_cone hk hc
  set B : ℝ := 2 * k * (1 / (12 * δ) + 1 / (6 * δ ^ 2))
  have hB : 0 ≤ B := by positivity
  refine ⟨k * B, by positivity, fun t ht ↦ ?_⟩
  have htre := n77_r10_Sec_re ht
  have H : ∀ j : ℕ, ∃ E : ℂ, j < k - 1 → ‖E‖ ≤ B * ‖t‖ ∧
      qPochhammerInf (1 * n77_r12_eta h k ^ (j + 1) *
        cexp (-((((j + 1 : ℕ) : ℝ) / k : ℝ) * (2 * k * t)))) (cexp (-(2 * k * t))) =
      cexp (-(li2 (n77_r12_eta h k ^ (j + 1)) / (2 * k * t)) +
        (1 / 2 - n77_r12_cw k j) * Complex.log (1 - n77_r12_eta h k ^ (j + 1)) + E) := by
    intro j
    by_cases hj : j < k - 1
    · have hgj : ∀ y : ℝ, 0 ≤ y →
          δ ≤ ‖1 - n77_r12_eta h k ^ (j + 1) * cexp (-((y : ℂ) * (2 * k * t)))‖ := by
        intro y hy
        have hs := n77_r12_cone_add (k := k) (v := 0) ht (by simp) hy
        rw [zero_add] at hs
        rw [n77_r12_eta, ← pow_mul]
        exact hgap (j + 1) (fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega) _ hs
      obtain ⟨E, hE, heq⟩ := n77_r12_class_em (k := k) ht
        (by rw [norm_pow, n77_r12_norm_eta, one_pow]) hδ hgj (j := j) (by omega)
      exact ⟨E, fun _ ↦ ⟨hE.trans (le_of_eq (by ring)), by rw [one_mul]; exact heq⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose E hE using H
  refine ⟨∑ j ∈ range (k - 1), E j, ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range (k - 1), ‖E j‖ ≤ ∑ _j ∈ range (k - 1), B * ‖t‖ :=
          sum_le_sum fun j hj ↦ (hE j (mem_range.1 hj)).1
      _ = (k - 1 : ℕ) * B * ‖t‖ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ k * B * ‖t‖ := by
          gcongr; exact_mod_cast Nat.sub_le k 1
  have hq1 := n77_r12_dissect (h := h) hk0 htre 1
  rw [one_mul] at hq1
  rw [hq1]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hkm : k - 1 = m := by omega
  rw [hkm]
  rw [show range k = range (m + 1) by rw [hm], prod_range_succ,
    prod_congr rfl fun j hj ↦ (hE j (by rw [hkm]; exact mem_range.1 hj)).2, ← Complex.exp_sum]
  have hlast : 1 * n77_r12_eta h k ^ (m + 1) * cexp (-((((m + 1 : ℕ) : ℝ) / k : ℝ) *
      (2 * k * t))) = cexp (-(2 * k * t)) := by
    rw [← hm, n77_r12_eta_pow_k hk0, one_mul, one_mul, div_self hkr.ne', ofReal_one, one_mul]
  rw [hlast]
  congr 2
  -- the dilogarithm sum
  have hl := n77_r12_li2_sum hk hc (y := 1) (by simp)
  rw [hm, sum_range_succ, ← hm, n77_r12_eta_pow_k hk0, one_mul] at hl
  simp only [one_mul, one_pow] at hl
  rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, ← sum_div]
  have e : ∑ j ∈ range m, li2 (n77_r12_eta h k ^ (j + 1)) = li2 1 / k - li2 1 := by
    rw [← hl]; ring
  rw [e, li2_one]
  have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  have ht0 : t ≠ 0 := ht.1
  field_simp
  ring

/-- **Dedekind** for `(e^{−τ}; e^{−τ})_∞`, `τ = 2kt`:
`(τ/2π)^{1/2}(e^{−τ}; e^{−τ})_∞ = exp(−π²/(6τ) + τ/24 + L)`, `|L| ≤ C|t|` for `|t| < 1/k`. -/
lemma n77_r12_eta_Q {k : ℕ} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < 1 / k → ∃ L : ℂ, ‖L‖ ≤ C * ‖t‖ ∧
      ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) *
          qPochhammerInf (cexp (-(2 * k * t))) (cexp (-(2 * k * t))) =
        cexp (-(π ^ 2 / (6 * (2 * k * t))) + 2 * k * t / 24 + L) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hpi := Real.pi_gt_three
  refine ⟨3 / 2 * (2 * Real.exp 2) * (2 * k ^ 2 / π ^ 4), by positivity, fun t ht htk ↦ ?_⟩
  have htre := n77_r10_Sec_re ht
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have htk' : ‖t‖ * k < 1 := by rwa [lt_div_iff₀ hkr] at htk
  have ht1 : ‖t‖ ≤ 1 := by nlinarith
  have h := eta_t (l := 2 * k) (by positivity) htre
  push_cast at h
  set Qt := cexp (-(4 * π ^ 2 / (2 * k * t)))
  -- `|Q̃| ≤ 2k²|t|²/π⁴`
  have hQt : ‖Qt‖ ≤ 2 * k ^ 2 * ‖t‖ ^ 2 / π ^ 4 := by
    rw [Complex.norm_exp, neg_re]
    have e : (4 * (π : ℂ) ^ 2 / (2 * k * t)) = ((2 * π ^ 2 / k : ℝ) : ℂ) * (1 / t) := by
      push_cast; field_simp; ring
    rw [e, re_ofReal_mul]
    have h1 := n77_r10_re_inv ht
    calc Real.exp (-(2 * π ^ 2 / k * (1 / t).re)) ≤ Real.exp (-((π ^ 2 / k) / ‖t‖)) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          calc (π ^ 2 / k) / ‖t‖ = 2 * π ^ 2 / k * (1 / (2 * ‖t‖)) := by field_simp
            _ ≤ _ := by gcongr
      _ ≤ 2 * ‖t‖ ^ 2 / (π ^ 2 / k) ^ 2 := n77_r10_exp_neg_le (by positivity) ht0
      _ = 2 * k ^ 2 * ‖t‖ ^ 2 / π ^ 4 := by field_simp
  have hsq : 2 * k ^ 2 * ‖t‖ ^ 2 / π ^ 4 ≤ 2 / π ^ 4 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have h0 : 0 ≤ ‖t‖ * k := by positivity
    have : (‖t‖ * k) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hpi4 : (81 : ℝ) < π ^ 4 := by nlinarith [sq_nonneg (π ^ 2 - 9)]
  have hQt2 : ‖Qt‖ ≤ 1 / 2 := by
    refine hQt.trans (hsq.trans ?_); rw [div_le_iff₀ (by positivity)]; linarith
  have hv := norm_qPochhammerInf_sub_one_le_mul (a := Qt) (q := Qt) (by linarith) hQt2
  set v := qPochhammerInf Qt Qt - 1
  have he2 : Real.exp 2 < 8 := by
    have : Real.exp 1 < 2.8 := by
      have := Real.exp_one_lt_d9; linarith
    calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 8 := by nlinarith [Real.exp_pos 1]
  have hv2 : ‖v‖ ≤ 1 / 2 := by
    refine hv.trans ?_
    have : 2 * Real.exp 2 * ‖Qt‖ ≤ 2 * 8 * (2 / π ^ 4) := by
      gcongr; exact hQt.trans hsq
    refine this.trans ?_
    rw [show (2 : ℝ) * 8 * (2 / π ^ 4) = 32 / π ^ 4 by ring, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Complex.log (1 + v), ?_, ?_⟩
  · refine (norm_log_one_add_half_le_self hv2).trans ?_
    calc 3 / 2 * ‖v‖ ≤ 3 / 2 * (2 * Real.exp 2 * (2 * k ^ 2 * ‖t‖ ^ 2 / π ^ 4)) := by
          gcongr; exact hv.trans (by gcongr)
      _ ≤ 3 / 2 * (2 * Real.exp 2) * (2 * k ^ 2 / π ^ 4) * ‖t‖ := by
          rw [show 3 / 2 * (2 * Real.exp 2 * (2 * k ^ 2 * ‖t‖ ^ 2 / π ^ 4)) =
            3 / 2 * (2 * Real.exp 2) * (2 * k ^ 2 / π ^ 4) * ‖t‖ * ‖t‖ by ring]
          have : 0 ≤ 3 / 2 * (2 * Real.exp 2) * (2 * k ^ 2 / π ^ 4) * ‖t‖ := by positivity
          nlinarith
  · have h1v : 1 + v ≠ 0 := fun h0 ↦ by
      have : ‖v‖ = 1 := by rw [show v = -1 by linear_combination h0]; simp
      linarith
    rw [Complex.exp_add, Complex.exp_log h1v, show 1 + v = qPochhammerInf Qt Qt by ring]
    convert h using 3 <;> ring_nf

end MockTheta.N77
