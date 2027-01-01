module

public import MockTheta.N75MP172
import Mathlib.Tactic

/-!
# v178 Lemma P172 (c), (d): the bounds for `D_r(k)`

Real and dilogarithm inequalities, the general bound `n75_m_D_le` (a finite part times the tail
`(a; q)_∞`, divided by `(−q; q)_∞`, both through
`QSeries.Analytic.abs_log_norm_qPochhammerInf_add_li2_le`), and the two estimates.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-! ### The dilogarithm -/

lemma n75_m_Li2_eq : V210.Li2 = li2 := rfl

lemma n75_m_norm_li2_term_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ (n + 1) / ((n : ℂ) + 1) ^ 2‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [norm_div, norm_pow, norm_pow,
    show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

lemma n75_m_li2_summable {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ z ^ (n + 1) / ((n : ℂ) + 1) ^ 2 :=
  Summable.of_norm_bounded summable_inv_sq' (n75_m_norm_li2_term_le hz)

/-- `Re Li₂(z) ≤ π²/6` for `‖z‖ ≤ 1`. -/
lemma n75_m_re_li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : (li2 z).re ≤ π ^ 2 / 6 := by
  have hs := (n75_m_li2_summable hz).norm
  have h1 : ‖li2 z‖ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 :=
    (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (n75_m_norm_li2_term_le hz)
      summable_inv_sq')
  have h2 : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
    rw [← hasSum_Li2R_one.tsum_eq]; simp
  linarith [Complex.re_le_norm (li2 z)]

/-- `A(L) = Σ (1 − e^{−(n+1)L})/(n+1)²`. -/
lemma n75_m_A_hasSum {L : ℝ} (hL : 0 ≤ L) :
    HasSum (fun n : ℕ ↦ (1 - Real.exp (-L) ^ (n + 1)) / ((n : ℝ) + 1) ^ 2) (n57c_A L) := by
  have hx0 : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
  have hx1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hs : Summable fun n : ℕ ↦ Real.exp (-L) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ div_le_div_of_nonneg_right (pow_le_one₀ hx0 hx1) (by positivity)) summable_inv_sq'
  have h := (hasSum_Li2R_one.sub hs.hasSum)
  simp only [one_pow] at h
  rw [n57c_A, Li2R]
  convert h using 1
  funext n; ring

lemma n75_m_A_mono {L L' : ℝ} (hL : 0 ≤ L) (hLL : L ≤ L') : n57c_A L ≤ n57c_A L' := by
  refine hasSum_le (fun n ↦ ?_) (n75_m_A_hasSum hL) (n75_m_A_hasSum (hL.trans hLL))
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : Real.exp (-L') ^ (n + 1) ≤ Real.exp (-L) ^ (n + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) _
  linarith

/-- `Re Li₂(e^{−U−iΘ}) − Re Li₂(e^{−U′−iΘ}) ≤ A(U′ − U)` for `0 ≤ U ≤ U′`. -/
lemma n75_m_li2_shift {U U' : ℝ} (hU : 0 ≤ U) (hUU : U ≤ U') (Θ : ℝ) :
    (li2 (cexp (-(U : ℂ) - Θ * I))).re - (li2 (cexp (-(U' : ℂ) - Θ * I))).re ≤
      n57c_A (U' - U) := by
  set z₁ := cexp (-(U : ℂ) - Θ * I)
  set z₂ := cexp (-(U' : ℂ) - Θ * I)
  have hn1 : ‖z₁‖ = Real.exp (-U) := n75_e_norm_w U Θ
  have hn2 : ‖z₂‖ = Real.exp (-U') := n75_e_norm_w U' Θ
  have h1 : ‖z₁‖ ≤ 1 := by rw [hn1]; exact Real.exp_le_one_iff.2 (by linarith)
  have h2 : ‖z₂‖ ≤ 1 := by rw [hn2]; exact Real.exp_le_one_iff.2 (by linarith)
  have hs1 := n75_m_li2_summable h1
  have hs2 := n75_m_li2_summable h2
  have hd : li2 z₁ - li2 z₂ = ∑' n : ℕ, (z₁ ^ (n + 1) - z₂ ^ (n + 1)) / ((n : ℂ) + 1) ^ 2 := by
    rw [li2, li2, ← hs1.tsum_sub hs2]
    congr 1; funext n; ring
  have hterm : ∀ n : ℕ, ‖(z₁ ^ (n + 1) - z₂ ^ (n + 1)) / ((n : ℂ) + 1) ^ 2‖ ≤
      (1 - Real.exp (-(U' - U)) ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hz : ∀ V : ℝ, cexp (-(V : ℂ) - Θ * I) ^ (n + 1) =
        cexp (-(((n + 1 : ℕ) : ℂ) * (Θ * I))) * ((Real.exp (-V) ^ (n + 1) : ℝ) : ℂ) := by
      intro V
      rw [← Complex.exp_nat_mul, Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have e : z₁ ^ (n + 1) - z₂ ^ (n + 1) =
        cexp (-(((n + 1 : ℕ) : ℂ) * (Θ * I))) *
          ((Real.exp (-U) ^ (n + 1) - Real.exp (-U') ^ (n + 1) : ℝ) : ℂ) := by
      simp only [z₁, z₂]
      rw [hz U, hz U']
      push_cast; ring
    have hnorm1 : ‖cexp (-(((n + 1 : ℕ) : ℂ) * (Θ * I)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hle : Real.exp (-U') ^ (n + 1) ≤ Real.exp (-U) ^ (n + 1) :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) _
    have hdiff : Real.exp (-U) ^ (n + 1) - Real.exp (-U') ^ (n + 1) ≤
        1 - Real.exp (-(U' - U)) ^ (n + 1) := by
      have e2 : Real.exp (-U') ^ (n + 1) = Real.exp (-U) ^ (n + 1) * Real.exp (-(U' - U)) ^ (n + 1)
          := by rw [← mul_pow, ← Real.exp_add]; ring_nf
      rw [e2]
      have : Real.exp (-U) ^ (n + 1) ≤ 1 := pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by linarith))
      have : 0 ≤ 1 - Real.exp (-(U' - U)) ^ (n + 1) := by
        have := pow_le_one₀ (n := n + 1) (Real.exp_pos (-(U' - U))).le
          (Real.exp_le_one_iff.2 (by linarith))
        linarith
      nlinarith
    rw [e, norm_div, norm_mul, hnorm1, one_mul, Complex.norm_real, norm_pow,
      show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast,
      Real.norm_of_nonneg (by linarith)]
    push_cast
    exact div_le_div_of_nonneg_right hdiff (by positivity)
  have hA := n75_m_A_hasSum (show 0 ≤ U' - U by linarith)
  have hsd : Summable fun n : ℕ ↦ ‖(z₁ ^ (n + 1) - z₂ ^ (n + 1)) / ((n : ℂ) + 1) ^ 2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hA.summable
  have := (norm_tsum_le_tsum_norm hsd).trans (hsd.tsum_le_tsum hterm hA.summable)
  rw [hA.tsum_eq, ← hd] at this
  have hre := Complex.re_le_norm (li2 z₁ - li2 z₂)
  rw [Complex.sub_re] at hre
  linarith

/-- `Re Li₂` at `e^{−U−iΘ}` depends on `|Θ|` only. -/
lemma n75_m_re_li2_abs (U Θ : ℝ) :
    (li2 (cexp (-(U : ℂ) - Θ * I))).re = (li2 (cexp (-(U : ℂ) - |Θ| * I))).re := by
  rcases le_total 0 Θ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have e : cexp (-(U : ℂ) - ((-Θ : ℝ) : ℂ) * I) = (starRingEnd ℂ) (cexp (-(U : ℂ) - Θ * I)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
    rw [e, li2_conj, Complex.conj_re]

/-! ### Real inequalities -/

/-- `A(ct)/(N²t) ≤ (c/N²)(1 + c/2) + (c/N²) log(1/t)` for `c ≥ 1`, `0 < t ≤ 1`. -/
lemma n75_m_A_small {c Nr t : ℝ} (hc : 1 ≤ c) (hN : 0 < Nr) (ht : 0 < t) (ht1 : t ≤ 1) :
    n57c_A (c * t) / (Nr ^ 2 * t) ≤ c / Nr ^ 2 * (1 + c / 2) + c / Nr ^ 2 * Real.log (1 / t) := by
  have h := n57c_A_le (show 0 ≤ c * t by positivity)
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hl : Real.log (c * t) = Real.log c - Real.log (1 / t) := by
    rw [Real.log_mul (by positivity) ht.ne', one_div, Real.log_inv]; ring
  rw [hl] at h
  rw [div_le_iff₀ (by positivity)]
  have hct : c * t * (c * t) ≤ c * t * c := by
    have := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ c * t * c by positivity)
    nlinarith
  have e : (c / Nr ^ 2 * (1 + c / 2) + c / Nr ^ 2 * Real.log (1 / t)) * (Nr ^ 2 * t) =
      c * t * (1 + c / 2) + c * t * Real.log (1 / t) := by field_simp
  rw [e]
  have : 0 ≤ c * t * Real.log c := by positivity
  nlinarith

/-- `e^{K₀ + K₁ log(1/t)} ≤ C/t^p` on `0 < t ≤ 1`. -/
lemma n75_m_pow {K₀ K₁ : ℝ} (hK₁ : 0 ≤ K₁) : ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → Real.exp (K₀ + K₁ * Real.log (1 / t)) ≤ C / t ^ p := by
  refine ⟨Real.exp K₀, ⌈K₁⌉₊, Real.exp_pos _, fun t ht ht1 ↦ ?_⟩
  have hl : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have h1 : K₁ * Real.log (1 / t) ≤ (⌈K₁⌉₊ : ℝ) * Real.log (1 / t) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) hl
  have hp : (t ^ ⌈K₁⌉₊)⁻¹ = (1 / t) ^ ⌈K₁⌉₊ := by rw [one_div, inv_pow]
  rw [Real.exp_add, div_eq_mul_inv (Real.exp K₀), hp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc Real.exp (K₁ * Real.log (1 / t)) ≤ Real.exp ((⌈K₁⌉₊ : ℝ) * Real.log (1 / t)) :=
        Real.exp_le_exp.2 h1
    _ = (1 / t) ^ ⌈K₁⌉₊ := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- `log(1/(1 − e^{−t})) ≤ log(2/t)` for `0 < t ≤ 1`. -/
lemma n75_m_log_le {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (_hs0 : 0 ≤ s)
    (hs : s ≤ Real.exp (-t)) : Real.log (1 / (1 - s)) ≤ Real.log (2 / t) := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : 0 < 1 - s := by linarith
  have h2 := one_div_one_sub_exp_neg_le ht
  have h3 : 1 / (1 - s) ≤ 1 / (1 - Real.exp (-t)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  refine Real.log_le_log (by positivity) ?_
  linarith [show 1 + 1 / t ≤ 2 / t by
    rw [show 2 / t = 1 / t + 1 / t by ring]; linarith [show 1 ≤ 1 / t by
      rw [le_div_iff₀ ht]; linarith]]

/-- `‖(a; q)_n‖ ≤ (1 + ‖a‖)^n` for `‖q‖ ≤ 1`. -/
lemma n75_m_norm_poch_le {a q : ℂ} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖qPochhammer a q n‖ ≤ (1 + ‖a‖) ^ n := by
  unfold qPochhammer
  refine (Finset.norm_prod_le _ _).trans ?_
  calc ∏ i ∈ range n, ‖1 - a * q ^ i‖ ≤ ∏ _i ∈ range n, (1 + ‖a‖) := by
        gcongr with i hi
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_pow]
        have : ‖q‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
        have := norm_nonneg a
        nlinarith
    _ = _ := by rw [prod_const, card_range]

end MockTheta.N75
