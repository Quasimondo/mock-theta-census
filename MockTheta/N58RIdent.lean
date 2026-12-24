module

public import MockTheta.T4244C
public import MockTheta.K2N3
public import MockTheta.N47R
public import MockTheta.N6C101
public import QSeries.Analytic.LaurentEvalPoch
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# Identities (I), (II) of v2 for complex `|q| < 1`

`ψ₁*(q) = Σ (−1)ⁿq^{n(n+1)/2}(−q; q)_n`, `ψ₀*(q) = Σ (−1)ⁿq^{(n+1)(n+2)/2}(−q; q)_n`
(`n47_psi1s`, `n47_psi0s`), `f_s*(q) = Σ (−1)ⁿq^{n²+sn}/(−q; q)_n` (`n58_r_f`),
`R_s(q) = Σ (−1)ⁿq^{n²+sn}/(q; q)_n` (`n58_r_R`) and `θ₄(q) = 1 + 2Σ_{n≥1}(−1)ⁿq^{n²}`
(`n6_c101_theta4`). For `|q| < 1`:

* `n58_r_identity_II`: (II) `2ψ₁* = f₁* + θ₄R₁`;
* `n58_r_identity_I`: (I) `2ψ₀* = f₀* − θ₄R₀`.

They are the formal identities `K2N3.identity_II`, `K2N3.identity_I` (in `ℂ⸨X⸩`), multiplied by
`(−q; q)_∞` and evaluated with `QSeries.Analytic.LEv`; `θ₄ = (q; q)_∞/(−q; q)_∞` is Gauss's
`QSeries.Analytic.theta4_eq_qPochhammerInf_div`.
-/

@[expose] public section

open Complex Finset Filter WithZero QSeries.Analytic
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N58

open QSeries.Identities MockTheta.Theorem31 MockTheta.PropN MockTheta.K2N3 MockTheta.T4
  MockTheta.N47 MockTheta.N6

/-- `f_s*(q) = Σ (−1)ⁿq^{n²+sn}/(−q; q)_n`. -/
def n58_r_f (s : ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + s * n) / (-q; q)_n

/-- `R_s(q) = Σ (−1)ⁿq^{n²+sn}/(q; q)_n`. -/
def n58_r_R (s : ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + s * n) / (q; q)_n

lemma n58_r_neg_one_pow (n : ℕ) : (-1 : ℂ⸨X⸩) ^ n = HahnSeries.C ((-1 : ℂ) ^ n) := by
  rw [map_pow, map_neg, map_one]

lemma n58_r_pp : (pp : ℂ⸨X⸩) = HahnSeries.C (1 : ℂ) * HahnSeries.single 1 1 := by
  simp [pp]

lemma n58_r_neg_pp : (-pp : ℂ⸨X⸩) = HahnSeries.C (-1 : ℂ) * HahnSeries.single 1 1 := by
  simp [pp]

/-- The bound `‖Q‖ⁿ/(‖Q‖; ‖Q‖)_∞` for the terms with an inverse Pochhammer symbol. -/
lemma n58_r_bound_le {Q : ℂ} (hQ : ‖Q‖ < 1) (n e : ℕ) (he : n ≤ e) :
    ‖(-1 : ℂ) ^ n‖ * ‖Q‖ ^ e * ∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1))⁻¹ ≤
      ‖Q‖ ^ n * (qPochhammerInf ‖Q‖ ‖Q‖)⁻¹ := by
  have hr0 := norm_nonneg Q
  have hn : ‖(‖Q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hP := qPochhammerInf_norm_pos hn
  rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine mul_le_mul (pow_le_pow_of_le_one hr0 hQ.le he) ?_ (prod_nonneg fun i _ ↦
    inv_nonneg.2 (sub_nonneg.2 (pow_le_one₀ hr0 hQ.le))) (by positivity)
  rw [prod_inv_distrib]
  have h := qPochhammerInf_norm_le_norm_qPochhammer hn n
  simp only [Real.norm_of_nonneg hr0] at h hP
  refine inv_anti₀ hP (h.trans ?_)
  rw [qPochhammer, Real.norm_of_nonneg (prod_nonneg fun i _ ↦ by
    have : ‖Q‖ * ‖Q‖ ^ i ≤ 1 := mul_pow_le_one' hQ.le hr0 hQ.le i
    linarith)]
  exact le_of_eq (prod_congr rfl fun i _ ↦ by rw [pow_succ'])

/-- The series `Σ (−1)ⁿ q^{e_n}/(cq; q)_n` (`|c| ≤ 1`, `e_n ≥ n`) evaluates at `|Q| < 1`. -/
lemma n58_r_series_lev {Q : ℂ} (hQ : ‖Q‖ < 1) {c : ℂ} (hc : ‖c‖ ≤ 1) (e : ℕ → ℕ)
    (he : ∀ n, n ≤ e n) :
    ∃ B, LEv (∑' n, (-1 : ℂ⸨X⸩) ^ n * (pp : ℂ⸨X⸩) ^ e n /
        (HahnSeries.C c * HahnSeries.single 1 1; (pp : ℂ⸨X⸩))_n) Q
      (∑' n, (-1 : ℂ) ^ n * Q ^ e n / (c * Q; Q)_n) B := by
  have hr0 := norm_nonneg Q
  have hs : Summable fun n ↦ (-1 : ℂ⸨X⸩) ^ n * (pp : ℂ⸨X⸩) ^ e n /
      (HahnSeries.C c * HahnSeries.single 1 1; (pp : ℂ⸨X⸩))_n := by
    refine t4_summable_nat _ fun n ↦ ?_
    have hv : Valued.v (HahnSeries.C c * HahnSeries.single 1 1 : ℂ⸨X⸩) < 1 :=
      (v_C_mul_single_le c).trans_lt exp_neg_one_lt_one
    rw [map_div₀, map_mul, valuation_qPochhammer hv v_pp_lt_one.le, div_one,
      t4_v_neg_one_pow, one_mul, v_pp_pow, exp_le_exp]
    have := he n
    omega
  have hl : ∀ n, LEv ((-1 : ℂ⸨X⸩) ^ n * (pp : ℂ⸨X⸩) ^ e n /
      (HahnSeries.C c * HahnSeries.single 1 1; (pp : ℂ⸨X⸩))_n) Q
      ((-1 : ℂ) ^ n * Q ^ e n / (c * Q; Q)_n) (‖Q‖ ^ n * (qPochhammerInf ‖Q‖ ‖Q‖)⁻¹) := by
    intro n
    rw [div_eq_mul_inv, div_eq_mul_inv, n58_r_neg_one_pow]
    exact (((LEv.C _ Q).mul (LEv.X_pow Q (e n))).mul
      (LEv.inv_qPochhammer_C hc hQ n)).mono (n58_r_bound_le hQ n (e n) (he n))
  have hB : Summable fun n : ℕ ↦ ‖Q‖ ^ n * (qPochhammerInf ‖Q‖ ‖Q‖)⁻¹ :=
    (summable_geometric_of_lt_one hr0 hQ).mul_right _
  obtain ⟨h1, -, -⟩ := LEv.hasSum hs.hasSum hl hB
  exact ⟨_, h1⟩

lemma n58_r_le_sq (s n : ℕ) : n ≤ n ^ 2 + s * n := by nlinarith

lemma n58_r_lev_f {Q : ℂ} (hQ : ‖Q‖ < 1) (s : ℕ) :
    ∃ B, LEv (fStar (K := ℂ) s) Q (n58_r_f s Q) B := by
  obtain ⟨B, h⟩ := n58_r_series_lev hQ (c := -1) (by simp) _ (n58_r_le_sq s)
  refine ⟨B, ?_⟩
  rw [← n58_r_neg_pp] at h
  rw [fStar]
  convert h using 2
  unfold n58_r_f
  exact tsum_congr fun n ↦ by ring_nf

lemma n58_r_lev_R {Q : ℂ} (hQ : ‖Q‖ < 1) (s : ℕ) :
    ∃ B, LEv (Rs (K := ℂ) s) Q (n58_r_R s Q) B := by
  obtain ⟨B, h⟩ := n58_r_series_lev hQ (c := 1) (by simp) _ (n58_r_le_sq s)
  refine ⟨B, ?_⟩
  rw [← n58_r_pp] at h
  rw [Rs]
  convert h using 2
  unfold n58_r_R
  exact tsum_congr fun n ↦ by ring_nf

lemma n58_r_choose_one (n : ℕ) : (n + 1).choose 2 = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

lemma n58_r_choose_two (n : ℕ) : (n + 2).choose 2 = (n + 1) * (n + 2) / 2 := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

lemma n58_r_lev_psi {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ → ℕ) (hm : ∀ n, (n + 1).choose 2 ≤ m n) :
    ∃ B, LEv (∑' n, (-1 : ℂ⸨X⸩) ^ n * (pp : ℂ⸨X⸩) ^ m n * (-pp; pp)_n) Q
      (∑' n, (-1 : ℂ) ^ n * Q ^ m n * (-Q; Q)_n) B := by
  obtain ⟨B, h, -⟩ := t4_series_lev hQ (fun n ↦ (-1 : ℂ⸨X⸩) ^ n) (fun n ↦ (-1 : ℂ) ^ n)
    n58_r_neg_one_pow (fun n ↦ by simp) (fun n ↦ t4_v_neg_one_pow n) (-pp) (-1) (-Q)
    t4_C_neg_one.symm (by simp) (by ring) t4_v_neg_pp m hm
  exact ⟨B, h⟩

lemma n58_r_lev_psi1 {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ B, LEv (psiStar1 (K := ℂ)) Q (n47_psi1s Q) B := by
  obtain ⟨B, h⟩ := n58_r_lev_psi hQ (fun n ↦ (n + 1).choose 2) fun n ↦ le_rfl
  refine ⟨B, ?_⟩
  rw [psiStar1]
  convert h using 2
  unfold n47_psi1s
  exact tsum_congr fun n ↦ by rw [n58_r_choose_one]

lemma n58_r_lev_psi0 {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ B, LEv (psiStar0 (K := ℂ)) Q (n47_psi0s Q) B := by
  obtain ⟨B, h⟩ := n58_r_lev_psi hQ (fun n ↦ (n + 2).choose 2) fun n ↦
    Nat.choose_le_choose 2 (Nat.le_succ _)
  refine ⟨B, ?_⟩
  rw [psiStar0]
  convert h using 2
  unfold n47_psi0s
  exact tsum_congr fun n ↦ by rw [n58_r_choose_two]

lemma n58_r_lev_M {Q : ℂ} (hQ : ‖Q‖ < 1) : ∃ B, LEv (Mq (K := ℂ)) Q ((-Q; Q)_∞) B := by
  obtain ⟨B, h⟩ := LEv.qPochhammerInf_C (c := -1) (by simp) hQ
  rw [← n58_r_neg_pp, neg_one_mul] at h
  exact ⟨B, h⟩

lemma n58_r_lev_P {Q : ℂ} (hQ : ‖Q‖ < 1) :
    ∃ B, LEv (((pp : ℂ⸨X⸩); pp)_∞) Q ((Q; Q)_∞) B := by
  obtain ⟨B, h⟩ := LEv.qPochhammerInf_C (c := 1) (by simp) hQ
  rw [← n58_r_pp, one_mul] at h
  exact ⟨B, h⟩

/-- `θ₄ = (q; q)_∞/(−q; q)_∞` and `(−q; q)_∞ ≠ 0` for `|q| < 1`. -/
lemma n58_r_theta4 {q : ℂ} (hq : ‖q‖ < 1) :
    n6_c101_theta4 q = (q; q)_∞ / (-q; q)_∞ ∧ (-q; q)_∞ ≠ 0 :=
  ⟨theta4_eq_qPochhammerInf_div hq, qPochhammerInf_neg_self_ne_zero hq⟩

/-- **Identity (II)** of v2 for complex `|q| < 1`: `2ψ₁*(q) = f₁*(q) + θ₄(q)R₁(q)`. -/
theorem n58_r_identity_II {q : ℂ} (hq : ‖q‖ < 1) :
    2 * n47_psi1s q = n58_r_f 1 q + n6_c101_theta4 q * n58_r_R 1 q := by
  have hF : Mq (K := ℂ) * psiStar1 + Mq * psiStar1 = Mq * fStar 1 + (pp; pp)_∞ * Rs 1 := by
    have h := identity_II (K := ℂ) two_ne_zero
    have hM := Mq_ne_zero (K := ℂ)
    rw [theta4] at h
    field_simp at h
    linear_combination h
  obtain ⟨_, hM⟩ := n58_r_lev_M hq
  obtain ⟨_, hP⟩ := n58_r_lev_P hq
  obtain ⟨_, hψ⟩ := n58_r_lev_psi1 hq
  obtain ⟨_, hf⟩ := n58_r_lev_f hq 1
  obtain ⟨_, hR⟩ := n58_r_lev_R hq 1
  have h1 := ((hM.mul hψ).add (hM.mul hψ))
  rw [hF] at h1
  have hv := h1.unique ((hM.mul hf).add (hP.mul hR))
  obtain ⟨hθ, hM0⟩ := n58_r_theta4 hq
  rw [hθ]
  field_simp
  linear_combination hv

/-- **Identity (I)** of v2 for complex `|q| < 1`: `2ψ₀*(q) = f₀*(q) − θ₄(q)R₀(q)`. -/
theorem n58_r_identity_I {q : ℂ} (hq : ‖q‖ < 1) :
    2 * n47_psi0s q = n58_r_f 0 q - n6_c101_theta4 q * n58_r_R 0 q := by
  have hF : Mq (K := ℂ) * psiStar0 + Mq * psiStar0 = Mq * fStar 0 - (pp; pp)_∞ * Rs 0 := by
    have h := identity_I (K := ℂ) two_ne_zero
    have hM := Mq_ne_zero (K := ℂ)
    rw [theta4] at h
    field_simp at h
    linear_combination h
  obtain ⟨_, hM⟩ := n58_r_lev_M hq
  obtain ⟨_, hP⟩ := n58_r_lev_P hq
  obtain ⟨_, hψ⟩ := n58_r_lev_psi0 hq
  obtain ⟨_, hf⟩ := n58_r_lev_f hq 0
  obtain ⟨_, hR⟩ := n58_r_lev_R hq 0
  have h1 := ((hM.mul hψ).add (hM.mul hψ))
  rw [hF] at h1
  have hv := h1.unique ((hM.mul hf).sub (hP.mul hR))
  obtain ⟨hθ, hM0⟩ := n58_r_theta4 hq
  rw [hθ]
  field_simp
  linear_combination hv

end MockTheta.N58
