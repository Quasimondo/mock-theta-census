module

public import MockTheta.N76MLaplace
public import MockTheta.N76FCor95c
import Mathlib.Tactic

/-!
# v230 Lemma P298 (a) at the conjugate saddle; Theorem 240 and Corollary 95

For the inverse `u = n76_kk_U` of `𝗌` at `û^σ = π − i·log φ` (Lemma P299 (b)) and the Borel
function `𝔟^σ = bB u` built as in v210: `T^σ_j = 𝔟^σ_jΓ(j + ½)/(𝔟^σ_0Γ(½)) = ϱ_j(−1/φ)`.

The proof compares two expansions of `e^{t/8}t^{−1/2}∫₀^{σ₁}e^{−σ/t}σ^{−1/2}𝔟^σ(σ) dσ` as
`t → 0⁺`: Watson's lemma (the chain of Lemma P243 of v210, `n76_m_DJ_small`) gives
`Σ_k(Σ_{i≤k}𝔟_iΓ(i + ½)(1/8)^{k−i}/(k−i)!)t^k`; the integral is the local integral in `𝗌`
(`n76_m_mainI_eq`), deformed to the path `𝗌 = σ(û^σ + v)` (`n76_m_contour`), where Lemma P190
of v190 with the recipe (R) gives `(2π/β)^{1/2}A(û^σ)Σ_k c_k(−1/φ)t^k` (`n76_m_laplace`).
Uniqueness of the coefficients and `e^{τ/8}Σϱ_jτ^j = Σc_jτ^j` give the claim.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.V190 MockTheta.Z7

/-- `(2π/β)^{1/2}A(û^σ)`. -/
def n76_mK0 : ℂ := ((√(2 * π / n76_mcr ^ 2) : ℝ) : ℂ) * Aamp n76_kk_u

lemma n76_m_K0_ne : n76_mK0 ≠ 0 := by
  have hc := n76_m_cr_pos
  refine mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') ?_
  have h := n76_m_Aamp_eq (x := 0) (by simp [n76_mWd, n76_kk_u_strip])
  rw [add_zero] at h
  rw [h]; exact Complex.exp_ne_zero _

lemma n76_m_bB_diff : DifferentiableOn ℂ (bB n76_kk_U) (ball 0 n76_fR) :=
  n76_lemP299_d_full.1.differentiableOn.mono ball_subset_closedBall

lemma n76_m_rhoB_lt : rhoB < n76_fR := by norm_num [rhoB, n76_fR]

lemma n76_m_rpow_half {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (t : ℂ) ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) = ((t ^ j * √t : ℝ) : ℂ) := by
  rw [← ofReal_cpow ht.le, Real.rpow_add ht, Real.rpow_natCast, Real.sqrt_eq_rpow]

lemma n76_m_norm_exp8 {t : ℝ} (ht1 : t ≤ 1) : ‖cexp ((t : ℂ) / 8)‖ ≤ 3 := by
  rw [show (t : ℂ) / 8 = ((t / 8 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  calc Real.exp (t / 8) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    _ ≤ 3 := by norm_num

/-- `𝔟_iΓ(i + ½)`. -/
def n76_md (i : ℕ) : ℂ := bj n76_kk_U i * (Real.Gamma ((i : ℝ) + 1 / 2) : ℂ)

/-- **The two expansions agree**:
`Σ_{i≤k}𝔟^σ_iΓ(i + ½)(1/8)^{k−i}/(k−i)! = (2π/β)^{1/2}A(û^σ)c_k(−1/φ)`. -/
theorem n76_m_coeff (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), n76_md i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial) =
      n76_mK0 * cR (-1 / goldenRatio) k := by
  set J := k + 1
  obtain ⟨δ, hδ, hδ4, hv⟩ := n76_m_delta
  obtain ⟨m, M, hm, hcont⟩ := n76_m_contour hδ hδ4 hv
  obtain ⟨CL, tL, htL, hlap⟩ := n76_m_laplace hδ hδ4 hv J
  obtain ⟨CD, tD, htD, hDJ⟩ := n76_m_DJ_small n76_m_rhoB_lt n76_m_bB_diff J
  set Fn : ℝ → ℂ := fun t ↦ cexp ((t : ℂ) / 8) * mainI n76_kk_U t / ((√t : ℝ) : ℂ)
  set Dk : ℕ → ℂ := fun k ↦ ∑ i ∈ Finset.range (k + 1),
    n76_md i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)
  have hsq0 : ∀ t : ℝ, 0 < t → ((√t : ℝ) : ℂ) ≠ 0 := fun t ht ↦
    ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  -- the expansion from Watson's lemma
  have hLeft : ∀ t : ℝ, 0 < t → t ≤ min 1 tD →
      ‖Fn t - ∑ j ∈ Finset.range J, Dk j * (1 * (t : ℂ)) ^ j‖ ≤
        ((∑ i ∈ Finset.range J, 2 * ‖n76_md i‖) + 3 * max CD 0) * t ^ J := by
    intro t ht htt
    have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
    have htD' : t ≤ tD := htt.trans (min_le_right _ _)
    simp only [one_mul]
    have hsqt : 0 < √t := Real.sqrt_pos.2 ht
    have hmI : mainI n76_kk_U t = ((√t : ℝ) : ℂ) * ∑ j ∈ Finset.range J, n76_md j * (t : ℂ) ^ j +
        DJ n76_kk_U t J := by
      rw [DJ, Finset.mul_sum]
      have : ∀ j ∈ Finset.range J, bj n76_kk_U j * ((t : ℂ) ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
          Real.Gamma ((j : ℝ) + 1 / 2)) = ((√t : ℝ) : ℂ) * (n76_md j * (t : ℂ) ^ j) :=
        fun j _ ↦ by rw [n76_m_rpow_half ht, n76_md]; push_cast; ring
      rw [Finset.sum_congr rfl this]; ring
    have hF : Fn t = cexp ((t : ℂ) / 8) * ∑ j ∈ Finset.range J, n76_md j * (t : ℂ) ^ j +
        cexp ((t : ℂ) / 8) * (DJ n76_kk_U t J / ((√t : ℝ) : ℂ)) := by
      have hs := hsq0 t ht
      simp only [Fn]; rw [hmI]; field_simp
    rw [hF, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 := n76_m_exp8_mul n76_md J ht ht1
    have h2 : ‖cexp ((t : ℂ) / 8) * (DJ n76_kk_U t J / ((√t : ℝ) : ℂ))‖ ≤
        3 * max CD 0 * t ^ J := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqt.le]
      have hD := hDJ t ht htD'
      rw [Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hD
      have hD' : ‖DJ n76_kk_U t J‖ / √t ≤ max CD 0 * t ^ J := by
        rw [div_le_iff₀ hsqt]
        calc ‖DJ n76_kk_U t J‖ ≤ CD * (t ^ J * √t) := hD
          _ ≤ max CD 0 * (t ^ J * √t) := by gcongr; exact le_max_left _ _
          _ = _ := by ring
      calc ‖cexp ((t : ℂ) / 8)‖ * (‖DJ n76_kk_U t J‖ / √t) ≤ 3 * (max CD 0 * t ^ J) :=
            mul_le_mul (n76_m_norm_exp8 ht1) hD' (by positivity) (by norm_num)
        _ = _ := by ring
    have e : Dk = fun k ↦ ∑ i ∈ Finset.range (k + 1),
        n76_md i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial) := rfl
    rw [e]
    calc _ ≤ (∑ i ∈ Finset.range J, 2 * ‖n76_md i‖) * t ^ J + 3 * max CD 0 * t ^ J :=
          add_le_add h1 h2
      _ = _ := by ring
  -- the expansion from Lemma P190
  have hRight : ∀ t : ℝ, 0 < t → t ≤ min 1 tL →
      ‖Fn t - ∑ j ∈ Finset.range J, n76_mK0 * cR (-1 / goldenRatio) j * (1 * (t : ℂ)) ^ j‖ ≤
        (√(2 * π / n76_mcr ^ 2) * max CL 0 +
          3 * max M 0 * ((J + 1).factorial / m ^ (J + 1))) * t ^ J := by
    intro t ht htt
    have ht1 : t ≤ 1 := htt.trans (min_le_left _ _)
    have htL' : t ≤ tL := htt.trans (min_le_right _ _)
    simp only [one_mul]
    have hsqt : 0 < √t := Real.sqrt_pos.2 ht
    obtain ⟨e, he, hl⟩ := hlap t ht htL'
    set G := ∫ v in (-δ)..δ, n76_mGl t v
    set a := √(2 * π / n76_mcr ^ 2)
    have hF : Fn t = (a : ℂ) * (∑ j ∈ Finset.range J, Aamp n76_kk_u *
        cR (-1 / goldenRatio) j * (t : ℂ) ^ j + e) +
        cexp ((t : ℂ) / 8) * ((mainI n76_kk_U t - G) / ((√t : ℝ) : ℂ)) := by
      have e1 : Fn t = cexp ((t : ℂ) / 8) * G / ((√t : ℝ) : ℂ) +
          cexp ((t : ℂ) / 8) * ((mainI n76_kk_U t - G) / ((√t : ℝ) : ℂ)) := by
        have hs := hsq0 t ht
        simp only [Fn]; field_simp; ring
      have hs := hsq0 t ht
      rw [e1, hl]
      push_cast
      field_simp
    have hK : ∑ j ∈ Finset.range J, n76_mK0 * cR (-1 / goldenRatio) j * (t : ℂ) ^ j =
        (a : ℂ) * ∑ j ∈ Finset.range J, Aamp n76_kk_u * cR (-1 / goldenRatio) j * (t : ℂ) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [n76_mK0]; ring
    rw [hF, hK]
    have e2 : (a : ℂ) * (∑ j ∈ Finset.range J, Aamp n76_kk_u * cR (-1 / goldenRatio) j *
        (t : ℂ) ^ j + e) + cexp ((t : ℂ) / 8) * ((mainI n76_kk_U t - G) / ((√t : ℝ) : ℂ)) -
        (a : ℂ) * ∑ j ∈ Finset.range J, Aamp n76_kk_u * cR (-1 / goldenRatio) j * (t : ℂ) ^ j =
        (a : ℂ) * e + cexp ((t : ℂ) / 8) * ((mainI n76_kk_U t - G) / ((√t : ℝ) : ℂ)) := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have b1 : ‖(a : ℂ) * e‖ ≤ a * max CL 0 * t ^ J := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, mul_assoc]
      gcongr
      exact he.trans (by gcongr; exact le_max_left _ _)
    have b2 : ‖cexp ((t : ℂ) / 8) * ((mainI n76_kk_U t - G) / ((√t : ℝ) : ℂ))‖ ≤
        3 * max M 0 * ((J + 1).factorial / m ^ (J + 1)) * t ^ J := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqt.le]
      have hc := hcont t ht
      have hex := exp_neg_div_le hm ht (J + 1)
      have hsq1 : t / √t ≤ 1 := by
        rw [div_le_one hsqt]
        calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
          _ ≤ √t * 1 := by gcongr; exact Real.sqrt_le_one.2 ht1
          _ = √t := mul_one _
      have hb : ‖mainI n76_kk_U t - G‖ / √t ≤
          max M 0 * ((J + 1).factorial / m ^ (J + 1)) * t ^ J := by
        rw [div_le_iff₀ hsqt]
        calc ‖mainI n76_kk_U t - G‖ ≤ max M 0 * Real.exp (-(m / t)) :=
              hc.trans (by gcongr; exact le_max_left _ _)
          _ ≤ max M 0 * ((J + 1).factorial * (t / m) ^ (J + 1)) := by gcongr
          _ = max M 0 * ((J + 1).factorial / m ^ (J + 1)) * t ^ J * (t / √t) * √t := by
              have := hm.ne'
              have hs := hsq0 t ht
              rw [div_pow]
              field_simp
              ring
          _ ≤ max M 0 * ((J + 1).factorial / m ^ (J + 1)) * t ^ J * 1 * √t := by gcongr
          _ = _ := by ring
      calc ‖cexp ((t : ℂ) / 8)‖ * (‖mainI n76_kk_U t - G‖ / √t) ≤
            3 * (max M 0 * ((J + 1).factorial / m ^ (J + 1)) * t ^ J) :=
            mul_le_mul (n76_m_norm_exp8 ht1) hb (by positivity) (by norm_num)
        _ = _ := by ring
    calc _ ≤ a * max CL 0 * t ^ J + 3 * max M 0 * ((J + 1).factorial / m ^ (J + 1)) * t ^ J :=
          add_le_add b1 b2
      _ = _ := by ring
  exact QSeries.Analytic.apu_coeff_eq (F := Fn) (d := Dk)
    (e := fun j ↦ n76_mK0 * cR (-1 / goldenRatio) j) le_rfl le_rfl one_ne_zero
    (lt_min one_pos htD) (lt_min one_pos htL) hLeft hRight k (Nat.lt_succ_self k)

/-- **Lemma P298 (a)** of v230 at the conjugate saddle: `T^σ_j = ϱ_j(−1/φ)`.

Scope: `T^σ_j = n76_fT n76_kk_U j` for the inverse `n76_kk_U` of `𝗌 = σ(û)` at
`û^σ = π − i·log φ` constructed in Lemma P299 (b) (`n76_kk_inverse`), with `𝔟^σ = bB n76_kk_U`
built as in Lemma P242 of v210 (amplitude `A` on the principal branch, `E` of Lemma P239 of
v210); `ϱ_j = n76_rho · j` as in `n76_lemP298_b`. The other settings of (a) (other saddles,
sheets, `ℓ`, `c`) are not formalised; `y* = φ` is `n76_lemP298_a_v210`.

[formalises: v230 Lemma P298 (a, at the conjugate saddle)] -/
theorem n76_lemP298_a_conj (j : ℕ) : n76_fT n76_kk_U j = n76_rho (-1 / goldenRatio) j := by
  have hK := n76_m_K0_ne
  set e : ℕ → ℂ := fun i ↦ n76_md i / n76_mK0
  have hser : PowerSeries.mk e * n76_eS (1 / 8) = n76_cSer (-1 / goldenRatio) := by
    ext k
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.mk e) *
        PowerSeries.coeff b (n76_eS (1 / 8))), n76_cSer, PowerSeries.coeff_mk]
    have h := n76_m_coeff k
    apply mul_left_cancel₀ hK
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_mk, n76_coeff_eS]
    simp only [e]; field_simp
  have hrho : PowerSeries.mk e = n76_rhoSer (-1 / goldenRatio) := by
    rw [n76_rhoSer, ← hser, mul_comm (PowerSeries.mk e), ← mul_assoc, n76_eS_mul,
      show (-1 / 8 : ℂ) + 1 / 8 = 0 by ring, n76_eS_zero, one_mul]
  have he : ∀ i, e i = n76_rho (-1 / goldenRatio) i := fun i ↦ by
    rw [n76_rho, ← hrho, PowerSeries.coeff_mk]
  have h0 : n76_md 0 = n76_mK0 := by
    have := he 0
    rw [n76_rho_zero] at this
    simp only [e] at this
    rwa [div_eq_one_iff_eq hK] at this
  have hj : n76_md j = n76_mK0 * n76_rho (-1 / goldenRatio) j := by
    rw [← he j]; simp only [e]; field_simp
  have hd0 : bj n76_kk_U 0 * (Real.Gamma (1 / 2) : ℂ) = n76_md 0 := by
    simp [n76_md]
  rw [n76_fT, hd0, h0]
  have : bj n76_kk_U j * (Real.Gamma ((j : ℝ) + 1 / 2) : ℂ) = n76_md j := rfl
  rw [this, hj]; field_simp

/-- **Theorem 240** of v230, (a), (b) and (c) together, without hypotheses (see `n76_thm240`
for the scope): Lemma P298 (a) at the conjugate saddle is `n76_lemP298_a_conj`, the inverse is
that of Lemma P299 (b).

[formalises: v230 Theorem 240] -/
theorem n76_thm240_full :
    PowerSeries.mk (n76_fT n76_kk_U) =
      n76_eS (-1 / 4) * PowerSeries.rescale (-1 : ℂ) (PowerSeries.mk (n76_fT uL)) ∧
    (∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      (∀ σ ∈ ball (0 : ℂ) n76_fR, ‖n76_fB σ‖ ≤ K / (1 - ‖σ‖ / n76_fR)) ∧
      ∀ σ ∈ ball (0 : ℂ) n76_fR, ∀ J : ℕ,
        ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤
          K * (‖σ‖ / n76_fR) ^ J / (1 - ‖σ‖ / n76_fR)) ∧
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j ∧
      ‖V190.cR goldenRatio j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j :=
  n76_thm240_of_P298 n76_lemP298_a_conj

/-- **Corollary 95** of v230, (a), (b) and (c), without hypotheses (see `n76_cor95` for the
scope; Theorem 240 (b) is `n76_thm240_full`).

[formalises: v230 Corollary 95] -/
theorem n76_cor95_full :
    (∃ C, ∀ n : ℝ, 0 ≤ n → (Summable fun j ↦ ‖V190.aP j * z7_bess A0 n j‖) ∧
      ∀ J : ℕ, ‖n76_fM n - MJn J n‖ ≤ C * (A0 / n76_fR) ^ J * Real.exp (2 * √(A0 * n))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - n76_fM n - (-1) ^ n * (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤
        C * Real.exp (0.994 * √(n : ℝ))) ∧
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.2445 / t) +
        C * Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
          (Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n76_gMJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨K, -, hK, -⟩ := n76_thm240_full.2.1
  exact n76_cor95 ⟨K, hK⟩

end MockTheta.N76
