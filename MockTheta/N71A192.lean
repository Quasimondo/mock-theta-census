module

public import MockTheta.LemmaP192a
public import MockTheta.N71A191
import Mathlib.Tactic

/-!
# v217 Lemma P267 (b) at `q = −1` for `0 ≤ σ ≤ Λ`: `g_i` to every order in the sector `𝒮_Λ`

The proof of Lemma P192 (a) of v190 (`MockTheta/LemmaP192a.lean`, after Lemma P189 (a) of v189
in `MockTheta/LemmaP189a.lean`) with `Λ` in the place of `λ = √15`. The sector part is
`T_Λ = {τ : Re τ > 0, 0 ≤ Im τ ≤ Λ·Re τ, Re τ ≤ 1/20, M·Re τ ≤ 1/5}` (`n71_a_TA`),
`M = (1 + Λ²)^{1/2}` (`n71_a_M`), so that `|τ| ≤ M·Re τ ≤ 1/5` there. With `|τ| ≤ M·t` in the
place of `|τ| ≤ 4t`, the Gaussian constant of Lemma P190 is `κ = 3/(8M)` (`3/32` at
`Λ = √15`), the vertical sides are `O(e^{−(3/(32M))/|τ|})`, and the remainders of Lemmas
P185 (b) and P191 are those of `MockTheta/N71A185.lean` and `MockTheta/N71A191.lean`. Everything
that does not use the sector (the amplitude coefficients `aBI`, the coefficients `bP`, `Gx`, the
tail lemma, …) is reused.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MockTheta.N71

open MockTheta.V190

variable {Λ : ℝ}

/-! ### The sector part `T_Λ` -/

/-- `T_Λ = {τ : Re τ > 0, 0 ≤ Im τ ≤ Λ·Re τ, Re τ ≤ 1/20, M·Re τ ≤ 1/5}`. -/
def n71_a_TA (Λ : ℝ) : Set ℂ :=
  {τ | 0 < τ.re ∧ 0 ≤ τ.im ∧ τ.im ≤ Λ * τ.re ∧ τ.re ≤ 1 / 20 ∧ n71_a_M Λ * τ.re ≤ 1 / 5}

lemma n71_a_TA_sec {τ : ℂ} (h : τ ∈ n71_a_TA Λ) : τ ∈ n71_Sec Λ :=
  ⟨h.1, by rw [abs_of_nonneg h.2.1]; exact h.2.2.1⟩

lemma n71_a_TA_norm_le {τ : ℂ} (h : τ ∈ n71_a_TA Λ) : ‖τ‖ ≤ n71_a_M Λ * τ.re :=
  n71_a_norm_le_M_re (n71_a_TA_sec h)

lemma n71_a_TA_norm_le5 {τ : ℂ} (h : τ ∈ n71_a_TA Λ) : ‖τ‖ ≤ 1 / 5 :=
  (n71_a_TA_norm_le h).trans h.2.2.2.2

lemma n71_a_TA_ne {τ : ℂ} (h : τ ∈ n71_a_TA Λ) : τ ≠ 0 := fun h0 ↦ by
  have := h.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this

/-- `Re((Φ_i(−π/6 + v) − iV/2)/τ) ≤ −(3/(8M))v²/|τ|` on `T_Λ`. -/
lemma n71_a_re_shift_le {τ : ℂ} (hτ : τ ∈ n71_a_TA Λ) (v : ℝ) :
    ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I) / τ).re ≤
      -(3 / (8 * n71_a_M Λ)) * v ^ 2 / ‖τ‖ := by
  obtain ⟨h1, h2⟩ := V189.PhiI_shift_re v
  set z := V189.PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I
  have e1 : ((V210.Vcl : ℂ) / 2 * I).re = 0 := by simp
  have e2 : ((V210.Vcl : ℂ) / 2 * I).im = V210.Vcl / 2 := by simp
  have hzr : z.re ≤ -(3 / 8) * v ^ 2 := by simp only [z]; rw [sub_re, e1]; linarith
  have hzi : z.im ≤ 0 := by simp only [z]; rw [sub_im, e2]; linarith
  have hN : 0 < ‖τ‖ := norm_pos_iff.2 (n71_a_TA_ne hτ)
  have hre := n71_a_TA_norm_le hτ
  have hM : 0 < n71_a_M Λ := n71_a_M_pos
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div, div_le_div_iff₀ (by positivity) hN]
  have h3 : z.re * τ.re ≤ -(3 / 8) * v ^ 2 * (‖τ‖ / n71_a_M Λ) := by
    have : z.re * τ.re ≤ -(3 / 8) * v ^ 2 * τ.re := mul_le_mul_of_nonneg_right hzr hτ.1.le
    have h4 : ‖τ‖ / n71_a_M Λ ≤ τ.re := by rw [div_le_iff₀ hM]; linarith
    nlinarith [sq_nonneg v]
  have : z.im * τ.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hzi hτ.2.1
  have e3 : -(3 / (8 * n71_a_M Λ)) * v ^ 2 * ‖τ‖ ^ 2 =
      -(3 / 8) * v ^ 2 * (‖τ‖ / n71_a_M Λ) * ‖τ‖ := by field_simp
  rw [e3]
  nlinarith

lemma n71_a_re_PsiA {τ : ℂ} (hτ : τ ∈ n71_a_TA Λ) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    (V189.PsiA v / τ).re ≤ -(3 / (8 * n71_a_M Λ)) * v ^ 2 / ‖τ‖ := by
  rw [V189.PsiA_real hv]; exact n71_a_re_shift_le hτ v

/-- `|A(v, τ)| ≤ e^{3/2 + M²/3}·8M/|τ|²` on the whole line. -/
lemma n71_a_norm_AA_le {τ : ℂ} (hτ : τ ∈ n71_a_TA Λ) (v : ℝ) :
    ‖V189.AA v τ‖ ≤
      Real.exp (3 / 2 + n71_a_M Λ ^ 2 / 3) * (8 * n71_a_M Λ) / ‖τ‖ ^ 2 := by
  have hN : 0 < ‖τ‖ := norm_pos_iff.2 (n71_a_TA_ne hτ)
  have hN5 := n71_a_TA_norm_le5 hτ
  have hN4 := n71_a_TA_norm_le hτ
  have hSec := n71_a_TA_sec hτ
  have hM : 0 < n71_a_M Λ := n71_a_M_pos
  have hM1 : 1 ≤ n71_a_M Λ := n71_a_one_le_M
  set z := V189.zA v
  set w := cexp (-τ / 2) * z with hwdef
  have hz1 : ‖z‖ = 1 := V189.norm_zA v
  have hwn : ‖w‖ = Real.exp (-(τ.re / 2)) := V189.norm_w_le τ hz1
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith [hτ.1])
  have h1w : ‖τ‖ / (4 * n71_a_M Λ) ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, hwn] at this
    have := V189.one_sub_exp_neg_ge (L := τ.re / 2) (by linarith [hτ.1])
      (by linarith [hτ.2.2.2.1])
    have h5 : ‖τ‖ / (4 * n71_a_M Λ) ≤ τ.re / 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have e : V189.AA v τ = cexp ((V210.Li2 w - V210.Li2 z) / (2 * τ) -
      Complex.log (1 - w) / 2 + V189.Rrem w τ) := by
    rw [V189.AA, n71_a_logPoch_formula hSec hw1]; congr 1; ring
  rw [e, Complex.norm_exp]
  simp only [add_re, sub_re]
  have hA : ((V210.Li2 w - V210.Li2 z) / (2 * τ)).re ≤ 3 / 2 + Real.log (2 / ‖τ‖) := by
    have hL := V189.norm_Li2_sub_le' hτ.1 (by linarith) hz1
    have h2 : 1 / (‖τ‖ / 2) = 2 / ‖τ‖ := by field_simp
    rw [h2] at hL
    calc _ ≤ ‖(V210.Li2 w - V210.Li2 z) / (2 * τ)‖ := Complex.re_le_norm _
      _ = ‖V210.Li2 w - V210.Li2 z‖ / (2 * ‖τ‖) := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * (‖τ‖ / 2 * (3 + Real.log (2 / ‖τ‖))) / (2 * ‖τ‖) := by gcongr
      _ = (3 + Real.log (2 / ‖τ‖)) / 2 := by field_simp
      _ ≤ _ := by
          have : 0 ≤ Real.log (2 / ‖τ‖) := Real.log_nonneg (by rw [le_div_iff₀ hN]; linarith)
          linarith
  have hB : (Complex.log (1 - w) / 2).re ≥ -Real.log (4 * n71_a_M Λ / ‖τ‖) := by
    have : (Complex.log (1 - w) / 2).re = Real.log ‖1 - w‖ / 2 := by simp [Complex.log_re]
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (‖τ‖ / (4 * n71_a_M Λ)) = -Real.log (4 * n71_a_M Λ / ‖τ‖) := by
      rw [← Real.log_inv]; congr 1; field_simp
    have : 0 ≤ Real.log (4 * n71_a_M Λ / ‖τ‖) :=
      Real.log_nonneg (by rw [le_div_iff₀ hN]; linarith)
    linarith
  have hC : (V189.Rrem w τ).re ≤ n71_a_M Λ ^ 2 / 3 :=
    (Complex.re_le_norm _).trans (n71_a_norm_Rrem_le_const hSec (by rw [hwn]))
  calc Real.exp _ ≤ Real.exp (3 / 2 + n71_a_M Λ ^ 2 / 3 + Real.log (2 / ‖τ‖) +
        Real.log (4 * n71_a_M Λ / ‖τ‖)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (3 / 2 + n71_a_M Λ ^ 2 / 3) * (2 / ‖τ‖) * (4 * n71_a_M Λ / ‖τ‖) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
    _ = _ := by field_simp; ring

/-! ### The amplitude, the line and the sides -/

lemma n71_a_AI_eq {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (K : ℕ) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    AI v τ = a1I v * cexp (QK (K + 1) (V189.zA v) τ) *
      cexp (RK (K + 2) (V189.zA v) τ) := by
  have hD : V189.zA v ∈ V189.Dp := ⟨(V189.norm_zA v).le, zA_ne_one hv⟩
  rw [AI, n71_a_Fp_eq_Gp hτ hD, V189.Gp, ← Complex.exp_neg, neg_neg, ← Complex.exp_add, a1I,
    QK_eq]
  have hR : V189.Rrem (V189.zA v) τ = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (V189.zA v) +
        RK (K + 2) (V189.zA v) τ := by
    simp only [RK, show K + 2 - 1 = K + 1 by omega]; ring
  rw [hR]
  simp only [← Complex.exp_add]
  congr 1
  ring

lemma n71_a_amp_boundI (K : ℕ) : ∃ CK, ∀ τ ∈ n71_Sec Λ, ‖τ‖ ≤ 1 → ∀ v : ℝ, |v| ≤ 1 / 2 →
    ‖AI v τ - ∑ k ∈ Finset.range K, aBI k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
  set N := K + 1
  set B := Real.exp (SQI N)
  set Ba := Real.exp (Real.log 5 / 2)
  set CR := n71_a_CP191 Λ (K + 2) / (1 / 5 : ℝ) ^ (2 * (K + 2) - 1)
  have hCR : 0 ≤ CR := by unfold CR n71_a_CP191 n71_a_EN; positivity
  refine ⟨Ba * (B * (CR * Real.exp CR) + 2 * B), fun τ hτ hτ1 v hv ↦ ?_⟩
  set f : ℂ → ℂ := fun z ↦ cexp (QK N (V189.zA v) z)
  have hf : Differentiable ℂ f := by unfold f QK; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_QKI_le N hv hz))
  set R := RK (K + 2) (V189.zA v) τ
  have hR : ‖R‖ ≤ CR * ‖τ‖ ^ K := by
    have h := (n71_a_P191 (K := K + 2) (by omega) hτ).2.2.2 (1 / 5) (by norm_num) (V189.zA v)
      (V189.norm_zA v).le (V189.mem_Bd (V189.zA_mem_Bd hv)).2.2
    refine h.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) hτ1 (show K ≤ 2 * (K + 2) - 1 by omega)) hCR
  have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ (norm_nonneg _) hτ1))
  have hsum : ∑ k ∈ Finset.range K, aBI k v * τ ^ k =
      a1I v * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQK N _ (by omega), aBI]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have e : AI v τ - ∑ k ∈ Finset.range K, aBI k v * τ ^ k = a1I v * (f τ * (cexp R - 1) +
      (f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n)) := by
    rw [n71_a_AI_eq hτ K hv, hsum]; ring
  rw [e, norm_mul]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K hτ1
  have hE : ‖cexp R - 1‖ ≤ CR * Real.exp CR * ‖τ‖ ^ K := by
    refine (V189.norm_exp_sub_one_le' R).trans ?_
    calc ‖R‖ * Real.exp ‖R‖ ≤ CR * ‖τ‖ ^ K * Real.exp CR := by gcongr
      _ = _ := by ring
  have hfτ := hfB τ (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖a1I v‖ * ‖f τ * (cexp R - 1) + (f τ - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * τ ^ n)‖
      ≤ Ba * (B * (CR * Real.exp CR * ‖τ‖ ^ K) + 2 * B * ‖τ‖ ^ K) := by
        gcongr
        · exact norm_a1I_le hv
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

lemma n71_a_Fp_eq_exp {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) {z : ℂ} (hz : ‖z‖ < 1) :
    V189.Fp z τ = cexp (-V210.logPoch z τ) :=
  (n71_a_hasProd_Fp hτ hz.le).unique (V210.hasProd_q hz (V189.norm_Q_lt hτ.1))

lemma n71_a_Gx_line1 {t σ : ℝ} (ht : 0 < t) (hσ : t * (1 + σ * I) ∈ n71_Sec Λ) (s : ℝ) :
    Gx (t * (1 + σ * I)) ((s : ℂ) + ((t / 2 : ℝ) : ℂ) * I) =
      cexp (V210.Vcl / 2 * I / (t * (1 + σ * I))) *
        (V189.AA (s + π / 6 + t * σ / 2) (t * (1 + σ * I)) *
          cexp ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + ((s + π / 6 + t * σ / 2 : ℝ) : ℂ)) -
            V210.Vcl / 2 * I) / (t * (1 + σ * I)))) := by
  set τ : ℂ := t * (1 + σ * I) with hτdef
  set v : ℝ := s + π / 6 + t * σ / 2
  have hre : τ.re = t := by simp [τ]
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; linarith
  set w := cexp (-τ / 2) * V189.zA v with hwdef
  have hw : I * cexp (I * ((s : ℂ) + ((t / 2 : ℝ) : ℂ) * I)) = w := by
    rw [hwdef, V189.zA, ← mul_assoc, mul_comm (cexp _) I, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [v, τ]; push_cast; ring_nf; rw [I_sq]; ring
  have hwn : ‖w‖ < 1 := by
    rw [hwdef, V189.norm_w_le τ (V189.norm_zA v), hre]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hu : (s : ℂ) + ((t / 2 : ℝ) : ℂ) * I - I * τ / 2 = ((-(π / 6) : ℝ) : ℂ) + (v : ℂ) := by
    simp only [v, τ]; push_cast; ring_nf; rw [I_sq]; ring
  rw [Gx, hw, hu, n71_a_Fp_eq_exp hσ hwn, ← Complex.exp_neg, neg_neg, V189.AA, ← hwdef]
  simp only [V189.PhiI]
  change _ = _ * (_ * cexp ((-(((-(π / 6) : ℝ) : ℂ) + (v : ℂ)) ^ 2 / 2 +
    V210.Li2 (V189.zA v) / 2 - V210.Vcl / 2 * I) / τ))
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

lemma n71_a_Gx_line {t σ : ℝ} (ht : 0 < t) (hσ : t * (1 + σ * I) ∈ n71_Sec Λ) (y : ℝ) :
    Gx (t * (1 + σ * I)) (((y - π / 6 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) =
      cexp (V210.Vcl / 2 * I / (t * (1 + σ * I))) *
        (V189.AA (y + t * σ / 2) (t * (1 + σ * I)) *
          cexp ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + ((y + t * σ / 2 : ℝ) : ℂ)) -
            V210.Vcl / 2 * I) / (t * (1 + σ * I)))) := by
  rw [n71_a_Gx_line1 ht hσ]
  have e : y - π / 6 + π / 6 + t * σ / 2 = y + t * σ / 2 := by ring
  rw [e]

lemma n71_a_side_boundI : ∃ K2, ∀ τ ∈ n71_a_TA Λ, ∀ x0 : ℝ, (x0 + π / 6) ^ 2 = 1 / 4 → ∀ y : ℝ,
    0 ≤ y → y ≤ τ.re / 2 →
    ‖Gx τ ((x0 : ℂ) + y * I)‖ ≤
      ‖cexp (V210.Vcl / 2 * I / τ)‖ * Real.exp (K2 - (3 / (32 * n71_a_M Λ)) / ‖τ‖) := by
  obtain ⟨M0', hM0'⟩ := V189.isCompact_Bd.exists_bound_of_continuousOn
    V189.continuousOn_log_one_sub
  set M0 := max M0' 0
  have hM0 : ∀ ξ ∈ V189.Bd, ‖Complex.log (1 - ξ)‖ ≤ M0 :=
    fun ξ h ↦ (hM0' ξ h).trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := le_max_right _ _
  set Mφ := 2 + M0 / 2
  refine ⟨1 / 8 + M0 / 2 + n71_a_M Λ ^ 2 / 3 + Mφ / 2, fun τ hτ x0 hx0 y hy0 hy ↦ ?_⟩
  have hSec := n71_a_TA_sec hτ
  have hτ0 := n71_a_TA_ne hτ
  have hN : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hN5 := n71_a_TA_norm_le5 hτ
  have ht := hτ.1
  have ht20 := hτ.2.2.2
  have htN : τ.re ≤ ‖τ‖ := Complex.re_le_norm τ
  have hx : |x0 + π / 6| ≤ 1 / 2 := by
    rw [← Real.sqrt_sq_eq_abs, hx0]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hy40 : y ≤ 1 / 40 := by linarith
  set ξ : ℂ := (x0 : ℂ) + y * I
  set z := I * cexp (I * ξ)
  obtain ⟨hzB, hzn⟩ := w_rect hx hy0 hy40
  obtain ⟨hzU, -, hz1⟩ := V189.mem_Bd hzB
  have hzle : ‖z‖ ≤ 1 := by
    rw [hzn]; exact Real.exp_le_one_iff.2 (by linarith)
  have hzne : z ≠ 1 := fun h ↦ by
    have h' : (1 : ℝ) / 5 ≤ ‖1 - z‖ := hz1
    rw [h, sub_self, norm_zero] at h'; linarith
  -- the form of `G`
  have e : Gx τ ξ = cexp (V210.Vcl / 2 * I / τ) * cexp ((V189.PhiI ξ - V210.Vcl / 2 * I) / τ +
      I * ξ / 2 + τ / 8 - Complex.log (1 - z) / 2 + V189.Rrem z τ) := by
    rw [Gx, n71_a_Fp_eq_Gp hSec ⟨hzle, hzne⟩, V189.Gp, ← Complex.exp_neg, neg_neg,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [V189.PhiI, z]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e, norm_mul, Complex.norm_exp (_ + _)]
  gcongr
  -- the mean-value bound of `Φ_i` on the vertical segment
  have hseg : ‖V189.PhiI ξ - V189.PhiI x0‖ ≤ Mφ * y := by
    have hmem : ∀ s ∈ Icc (0 : ℝ) y, I * cexp (I * ((x0 : ℂ) + s * I)) ∈ V189.Bd :=
      fun s hs ↦ (w_rect hx hs.1 (by linarith [hs.2])).1
    have hPI : ∀ s ∈ Icc (0 : ℝ) y,
        V189.PhiI ((x0 : ℂ) + s * I) = V189.PhiIc ((x0 : ℂ) + s * I) := fun s hs ↦ by
      have h1 := (V189.mem_Bd (hmem s hs)).2.2
      refine (V189.PhiIc_eq (by simpa using hs.1) fun h ↦ ?_).symm
      rw [h, sub_self, norm_zero] at h1; linarith
    have hd : ∀ s ∈ Icc (0 : ℝ) y, HasDerivWithinAt (fun s : ℝ ↦ V189.PhiIc ((x0 : ℂ) + s * I))
        (V189.PhiI' ((x0 : ℂ) + s * I) * I) (Icc 0 y) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (x0 : ℂ) + s * I) I s := by
        have := ((hasDerivAt_id (s : ℂ)).comp_ofReal).mul_const I
        simpa using this.const_add (x0 : ℂ)
      exact ((V189.hasDerivAt_PhiIc (V189.mem_Bd (hmem s hs)).1).comp s h1).hasDerivWithinAt
    have hbd : ∀ s ∈ Ico (0 : ℝ) y, ‖V189.PhiI' ((x0 : ℂ) + s * I) * I‖ ≤ Mφ := fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) y := Ico_subset_Icc_self hs
      rw [norm_mul, Complex.norm_I, mul_one, V189.PhiI']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have hu : ‖(x0 : ℂ) + s * I‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs'.1]
        have := abs_le.1 hx
        have hp := Real.pi_lt_d2
        have hp0 := Real.pi_pos
        have : |x0| ≤ π / 6 + 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [hs'.2]
      have hl := hM0 _ (hmem s hs')
      simp only [Mφ]; linarith
    have := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd y (right_mem_Icc.2 hy0)
    rw [hPI y (right_mem_Icc.2 hy0), show V189.PhiI x0 = V189.PhiIc ((x0 : ℂ) + (0 : ℝ) * I) by
      rw [← hPI 0 (left_mem_Icc.2 hy0)]; simp]
    simpa using this
  have hre0 : ((V189.PhiI x0 - V210.Vcl / 2 * I) / τ).re ≤ -(3 / (32 * n71_a_M Λ)) / ‖τ‖ := by
    have h := n71_a_re_shift_le hτ (x0 + π / 6)
    have e1 : (((-(π / 6) : ℝ) : ℂ) + ((x0 + π / 6 : ℝ) : ℂ)) = (x0 : ℂ) := by push_cast; ring
    rw [e1, hx0] at h
    linarith [show -(3 / (8 * n71_a_M Λ)) * (1 / 4 : ℝ) / ‖τ‖ = -(3 / (32 * n71_a_M Λ)) / ‖τ‖ by
      ring]
  have hre1 : ((V189.PhiI ξ - V210.Vcl / 2 * I) / τ).re ≤
      -(3 / (32 * n71_a_M Λ)) / ‖τ‖ + Mφ / 2 := by
    have e2 : (V189.PhiI ξ - V210.Vcl / 2 * I) / τ = (V189.PhiI x0 - V210.Vcl / 2 * I) / τ +
        (V189.PhiI ξ - V189.PhiI x0) / τ := by field_simp; ring
    rw [e2, add_re]
    have h3 : ((V189.PhiI ξ - V189.PhiI x0) / τ).re ≤ Mφ / 2 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, div_le_iff₀ hN]
      have : 0 ≤ Mφ := by positivity
      nlinarith
    linarith
  have hre2 : (I * ξ / 2).re ≤ 0 := by simp [ξ]; linarith
  have hre3 : (τ / 8).re ≤ 1 / 8 := by rw [Complex.div_ofNat_re]; linarith
  have hre4 : (-(Complex.log (1 - z) / 2)).re ≤ M0 / 2 := by
    have := (Complex.re_le_norm _).trans (le_of_eq (norm_neg (Complex.log (1 - z) / 2)))
    rw [norm_div, Complex.norm_ofNat] at this
    linarith [hM0 z hzB]
  have hre5 : (V189.Rrem z τ).re ≤ n71_a_M Λ ^ 2 / 3 := by
    refine (Complex.re_le_norm _).trans ((n71_a_norm_Rrem_le hSec hzle hzne).trans ?_)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  simp only [add_re, sub_re] at hre4 ⊢
  rw [neg_re] at hre4
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hre1 hre2) hre3) hre4) hre5
  exact le_trans (le_of_eq (by ring)) (hsum.trans (le_of_eq (by ring)))

set_option maxHeartbeats 800000 in
-- the proof of `V190.lemmaP192_a` with the constants in `n71_a_M Λ` exceeds the default limit
/-- Lemma P192 (a) of v190 on `T_Λ`, in the variables `t`, `σ` (the proof of `lemmaP192_a`). -/
theorem n71_a_P192a (J : ℕ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → n71_a_M Λ * t ≤ 1 / 5 →
    0 ≤ σ → σ ≤ Λ → ∃ ε : ℂ, ‖ε‖ ≤ C * ‖(t : ℂ) * (1 + σ * I)‖ ^ J ∧
    V189.gc I (t * (1 + σ * I)) = cexp (I * V210.Vcl / (2 * (t * (1 + σ * I)))) *
      (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, bP j * (t * (1 + σ * I)) ^ j + ε)) := by
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := V189.PsiA) (𝔞 := aBI) (A := AI) (β := V189.βA)
    (δ := 1 / 2) (κ := 3 / (8 * n71_a_M Λ)) (T := n71_a_TA Λ) (by norm_num) (by positivity)
    V189.continuousOn_PsiA continuousOn_aBI V189.analyticAt_PsiA analyticAt_aBI
    V189.PsiA_zero V189.deriv_PsiA_zero V189.deriv2_PsiA_zero (fun _ h ↦ n71_a_TA_ne h)
    (fun _ h _ hv ↦ n71_a_re_PsiA h hv) (fun _ h ↦ continuousOn_AI h.1)
    (fun K ↦ by
      obtain ⟨CK, hCK⟩ := n71_a_amp_boundI (Λ := Λ) K
      exact ⟨CK, fun τ h v hv ↦
        hCK τ (n71_a_TA_sec h) (by linarith [n71_a_TA_norm_le5 h]) v hv⟩) J
  obtain ⟨K2, hK2⟩ := n71_a_side_boundI (Λ := Λ)
  set B0 := Real.exp (3 / 2 + n71_a_M Λ ^ 2 / 3) * (8 * n71_a_M Λ) * Real.exp 1 with hB0
  set Ct := B0 * ((J + 2).factorial * (8 / (3 / (16 * n71_a_M Λ))) ^ (J + 2)) *
    √(2 * π / (3 / (16 * n71_a_M Λ)))
  set Cs := 2 * Real.exp K2 * ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1)) with hCs
  set s3 : ℝ := √(2 / √3)
  have hs3 : 0 < s3 := Real.sqrt_pos.2 (by positivity)
  set K0 := (|C1| + Ct + Cs) / (√(2 * π) * s3)
  refine ⟨K0, fun t σ ht ht20 htM hσ0 hσ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hτT : τ ∈ n71_a_TA Λ := ⟨by rw [hre]; exact ht, by rw [him]; positivity,
    by rw [him, hre]; nlinarith, by rw [hre]; exact ht20, by rw [hre]; exact htM⟩
  have hSec := n71_a_TA_sec hτT
  have hτ0 := n71_a_TA_ne hτT
  set N := ‖τ‖ with hNdef
  have hN : 0 < N := norm_pos_iff.2 hτ0
  have hN4 : N ≤ n71_a_M Λ * t := hre ▸ n71_a_TA_norm_le hτT
  have hN1 : N ≤ 1 := by linarith [n71_a_TA_norm_le5 hτT]
  have htN : t ≤ N := hre ▸ Complex.re_le_norm τ
  have hM2 := n71_a_M_sq (Λ := Λ)
  have hMp : 0 < n71_a_M Λ := n71_a_M_pos
  have hσ2 : σ ^ 2 ≤ n71_a_M Λ ^ 2 := by nlinarith
  set E := cexp (V210.Vcl / 2 * I / τ) with hEdef
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
  set q : ℝ := t / 2 with hq
  have hNJ : 0 ≤ N ^ J * √N := by positivity
  -- the line `ℝ + it/2`
  set F : ℝ → ℂ := fun y ↦ Gx τ (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I) with hF
  set h : ℝ → ℂ := fun v ↦ V189.AA v τ *
    cexp ((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I) / τ) with hh
  have hFh : ∀ y, F y = E * h (y + t * σ / 2) := fun y ↦ n71_a_Gx_line ht hSec y
  have hg : V189.gc I τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * (E * ∫ v, h v) := by
    rw [(V189.lemmaP184 (c := I) (by simp) hτT.1).1]
    congr 1
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_add_left_eq_self _ (-(π / 6))]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    exact V189.integrand_eqA hτT.1 v
  have hFint : ∫ y, F y = E * ∫ v, h v := by
    rw [integral_congr_ae (ae_of_all _ hFh), integral_const_mul]
    congr 1
    exact integral_add_right_eq_self (fun v ↦ h v) (t * σ / 2)
  -- the tail
  have hzq : ∀ x : ℝ, ‖I * cexp (I * ((x : ℂ) + (q : ℂ) * I))‖ = Real.exp (-q) := fun x ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; congr 1; simp
  have hcontF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    have hz := hzq (y - π / 6)
    have hz1 : ‖I * cexp (I * (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I))‖ < 1 := by
      rw [hz]; exact Real.exp_lt_one_iff.2 (by simp only [q]; linarith)
    have hQ : ‖I * cexp (I * (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I)) * cexp (-2 * τ)‖ < 1 := by
      rw [norm_mul]
      calc _ < 1 * 1 := mul_lt_mul'' hz1 (V189.norm_Q_lt hτT.1) (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    have hne : I * cexp (I * (((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I)) ≠ 1 := fun h1 ↦ by
      rw [h1, norm_one] at hz1; exact lt_irrefl _ hz1
    exact (differentiableAt_Gx hτT.1 hQ hne).continuousAt.comp
      (f := fun y : ℝ ↦ ((y - π / 6 : ℝ) : ℂ) + (q : ℂ) * I) (x := y) (by fun_prop)
  have hbF : ∀ y, ‖F y‖ ≤
      ‖E‖ * B0 / N ^ 2 * Real.exp (-((3 / (16 * n71_a_M Λ)) * y ^ 2) / N) := fun y ↦ by
    set p := t * σ / 2
    have h1 := n71_a_norm_AA_le hτT (y + p)
    have h2 := n71_a_re_shift_le hτT (y + p)
    rw [← hNdef] at h1 h2
    have hkey : (3 / (16 * n71_a_M Λ)) * y ^ 2 - (3 / (8 * n71_a_M Λ)) * (y + p) ^ 2 ≤ N := by
      have : (3 / (8 * n71_a_M Λ)) * p ^ 2 ≤ t := by
        have e : (3 / (8 * n71_a_M Λ)) * p ^ 2 = 3 * t * (t * σ ^ 2) / (32 * n71_a_M Λ) := by
          simp only [p]; field_simp; ring
        rw [e, div_le_iff₀ (by positivity)]
        have h5 : t * σ ^ 2 ≤ n71_a_M Λ * t * n71_a_M Λ := by nlinarith
        have h6 : n71_a_M Λ * t * n71_a_M Λ ≤ n71_a_M Λ / 5 := by nlinarith
        nlinarith
      have hk : 0 ≤ 3 / (16 * n71_a_M Λ) * (y + 2 * p) ^ 2 := by positivity
      have e : 3 / (16 * n71_a_M Λ) * y ^ 2 - 3 / (8 * n71_a_M Λ) * (y + p) ^ 2 =
          -(3 / (16 * n71_a_M Λ) * (y + 2 * p) ^ 2) + 3 / (8 * n71_a_M Λ) * p ^ 2 := by ring
      rw [e]; linarith
    have h3 : -(3 / (8 * n71_a_M Λ)) * (y + p) ^ 2 / N ≤
        1 + -((3 / (16 * n71_a_M Λ)) * y ^ 2) / N := by
      have e : -(3 / (8 * n71_a_M Λ)) * (y + p) ^ 2 / N =
          ((3 / (16 * n71_a_M Λ)) * y ^ 2 - (3 / (8 * n71_a_M Λ)) * (y + p) ^ 2) / N +
            -((3 / (16 * n71_a_M Λ)) * y ^ 2) / N := by
        field_simp; ring
      rw [e]
      gcongr
      exact div_le_one_of_le₀ hkey hN.le
    rw [hFh, norm_mul, hh]
    simp only
    rw [norm_mul, Complex.norm_exp (((V189.PhiI (((-(π / 6) : ℝ) : ℂ) + ((y + p : ℝ) : ℂ)) -
      V210.Vcl / 2 * I) / τ))]
    calc ‖E‖ * (‖V189.AA (y + p) τ‖ * Real.exp (((V189.PhiI (((-(π / 6) : ℝ) : ℂ) +
          ((y + p : ℝ) : ℂ)) - V210.Vcl / 2 * I) / τ).re))
        ≤ ‖E‖ * (Real.exp (3 / 2 + n71_a_M Λ ^ 2 / 3) * (8 * n71_a_M Λ) / N ^ 2 *
            Real.exp (1 + -((3 / (16 * n71_a_M Λ)) * y ^ 2) / N)) := by
          gcongr
          exact h2.trans h3
      _ = _ := by rw [Real.exp_add 1 _, hB0]; ring
  have htail := tail_Jh (c := 3 / (16 * n71_a_M Λ)) (by positivity) hN J hcontF hbF
  have htail' : ‖(∫ y, F y) - ∫ y in (-(1 / 2) : ℝ)..(1 / 2), F y‖ ≤ ‖E‖ * Ct * (N ^ J * √N) :=
    htail.trans_eq (by simp only [Ct]; ring)
  -- the rectangle
  set a : ℝ := -(1 / 2) - π / 6 with ha
  set b : ℝ := 1 / 2 - π / 6 with hb
  have hd : ∀ u : ℂ, u.re ∈ uIcc a b → u.im ∈ uIcc 0 q → DifferentiableAt ℂ (Gx τ) u := by
    intro u hu1 hu2
    rw [uIcc_of_le (by simp only [a, b]; linarith)] at hu1
    rw [uIcc_of_le (by positivity)] at hu2
    have hx : |u.re + π / 6| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
    obtain ⟨hB, hn⟩ := w_rect hx hu2.1 (by simp only [q] at hu2; linarith [hu2.2])
    rw [Complex.re_add_im] at hB hn
    have hne : I * cexp (I * u) ≠ 1 := fun h1 ↦ by
      have := (V189.mem_Bd hB).2.2; rw [h1, sub_self, norm_zero] at this; linarith
    have hQ : ‖I * cexp (I * u) * cexp (-2 * τ)‖ < 1 := by
      rw [norm_mul, hn]
      calc _ < 1 * 1 := mul_lt_mul' (Real.exp_le_one_iff.2 (by linarith [hu2.1]))
            (V189.norm_Q_lt hτT.1) (norm_nonneg _) one_pos
        _ = 1 := one_mul 1
    exact differentiableAt_Gx hτT.1 hQ hne
  have e1 : ((a : ℂ)).re = a := Complex.ofReal_re a
  have e2 : ((a : ℂ)).im = 0 := Complex.ofReal_im a
  have e3 : ((b : ℂ) + (q : ℂ) * I).re = b := by simp
  have e4 : ((b : ℂ) + (q : ℂ) * I).im = q := by simp
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn (Gx τ) (a : ℂ)
    ((b : ℂ) + (q : ℂ) * I) (fun u hu ↦ by
      rw [mem_reProdIm, e1, e2, e3, e4] at hu
      exact (hd u hu.1 hu.2).differentiableWithinAt)
  rw [e1, e2, e3, e4] at hrect
  simp only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero] at hrect
  have hbot : ∫ x in a..b, Gx τ (x : ℂ) =
      E * ∫ v in (-(1 / 2) : ℝ)..(1 / 2), AI v τ * cexp (V189.PsiA v / τ) := by
    rw [ha, hb, ← intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ Gx τ (x : ℂ)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hv
    rw [← Gx_real hτT.1 (abs_le.2 hv)]
    congr 1; push_cast; ring
  have htop : ∫ x in a..b, Gx τ ((x : ℂ) + (q : ℂ) * I) =
      ∫ y in (-(1 / 2) : ℝ)..(1 / 2), F y := by
    rw [ha, hb, ← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ Gx τ ((x : ℂ) + (q : ℂ) * I))]
  rw [hbot, htop] at hrect
  -- the sides
  have hside : ∀ x0 : ℝ, (x0 + π / 6) ^ 2 = 1 / 4 →
      ‖∫ y in (0 : ℝ)..q, Gx τ ((x0 : ℂ) + y * I)‖ ≤ ‖E‖ * (Cs / 4) * (N ^ J * √N) := by
    intro x0 hx0
    have hb1 : ∀ y ∈ Set.uIoc (0 : ℝ) q, ‖Gx τ ((x0 : ℂ) + y * I)‖ ≤
        ‖E‖ * (Real.exp K2 *
          ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1) * N ^ (J + 1))) := by
      intro y hy
      rw [uIoc_of_le (by positivity)] at hy
      refine (hK2 τ hτT x0 hx0 y hy.1.le (by rw [hre]; exact hy.2)).trans ?_
      gcongr
      rw [sub_eq_add_neg, Real.exp_add]
      gcongr
      have := expNeg_le (c := 3 / (32 * n71_a_M Λ)) (T := N) (by positivity) hN (J + 1)
      rw [show N / (3 / (32 * n71_a_M Λ)) = (32 * n71_a_M Λ / 3) * N by field_simp,
        mul_pow] at this
      exact this.trans_eq (by ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb1).trans ?_
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < q)]
    have hq2 : q ≤ N / 2 := by simp only [q]; linarith
    have hpow : N ^ (J + 1) * (N / 2) ≤ N ^ J * √N / 2 := by
      have hs : N ≤ √N :=
        calc N = √(N ^ 2) := (Real.sqrt_sq hN.le).symm
          _ ≤ √N := Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_right hN.le hN1)
      have : N ^ (J + 1) * (N / 2) = N ^ J * N * N / 2 := by ring
      rw [this]
      have h1 : N ^ J * N * N ≤ N ^ J * √N * 1 := by gcongr
      linarith
    have hK : 0 ≤ ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1))) := by
      positivity
    calc ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1) *
          N ^ (J + 1))) * q
        ≤ ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1))) *
            (N ^ (J + 1) * (N / 2)) := by
          rw [show ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1) *
            N ^ (J + 1))) * q = ‖E‖ * (Real.exp K2 *
              ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1))) * (N ^ (J + 1) * q) by ring]
          gcongr
      _ ≤ ‖E‖ * (Real.exp K2 * ((J + 1).factorial * (32 * n71_a_M Λ / 3) ^ (J + 1))) *
            (N ^ J * √N / 2) := by gcongr
      _ = _ := by rw [hCs]; ring
  have hsb := hside b (by simp only [b]; ring)
  have hsa := hside a (by simp only [a]; ring)
  -- Laplace's method on the real interval
  obtain ⟨-, hL⟩ := hC1 τ hτT hN1
  rw [← hNdef] at hL
  set P := (2 * π * τ / V189.βA) ^ (1 / 2 : ℂ)
  set S := ∑ j ∈ Finset.range J, bP j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef V189.PsiA V189.βA aBI j * τ ^ j = a1I 0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bP]; field_simp [a1I_zero_ne]
  rw [hS] at hL
  set X := (∫ y, F y) - E * (P * (a1I 0 * S)) with hXdef
  set Lp := ∫ v in (-(1 / 2) : ℝ)..(1 / 2), AI v τ * cexp (V189.PsiA v / τ)
  have hX : X = ((∫ y, F y) - ∫ y in (-(1 / 2) : ℝ)..(1 / 2), F y) +
      E * (Lp - P * (a1I 0 * S)) + (I * ∫ y in (0 : ℝ)..q, Gx τ ((b : ℂ) + y * I)) -
      I * ∫ y in (0 : ℝ)..q, Gx τ ((a : ℂ) + y * I) := by
    rw [hXdef]; linear_combination (-1 : ℂ) * hrect
  have hXb : ‖X‖ ≤ ‖E‖ * (|C1| + Ct + Cs) * (N ^ J * √N) := by
    rw [hX]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    have hC : C1 * (N ^ J * √N) ≤ |C1| * (N ^ J * √N) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hNJ
    have h2 : ‖E‖ * ‖Lp - P * (a1I 0 * S)‖ ≤ ‖E‖ * (|C1| * (N ^ J * √N)) :=
      mul_le_mul_of_nonneg_left (hL.trans hC) (norm_nonneg _)
    have hCs0 : 0 ≤ ‖E‖ * Cs * (N ^ J * √N) := by rw [hCs]; positivity
    linarith
  -- the assembly
  have hx0 : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hxre : (2 * (π : ℂ) * τ).re = 2 * π * t := by simp [hre]
  have hxim : (2 * (π : ℂ) * τ).im = 2 * π * (t * σ) := by simp [him]
  have hm := V189.main_constA hx0 (by rw [hxre]; positivity) (by rw [hxim]; positivity)
  rw [← a1I_zero] at hm
  set R := (2 * π * τ) ^ (-(1 / 2 : ℂ))
  refine ⟨R * X / (E * s3), ?_, ?_⟩
  · have h3 : ‖R‖ = (√(2 * π) * √N)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hsN : 0 < √N := Real.sqrt_pos.2 hN
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    rw [norm_div, norm_mul, norm_mul, h3, Complex.norm_real, Real.norm_of_nonneg hs3.le]
    have hK0 : 0 ≤ K0 := by
      have : 0 ≤ Ct := by simp only [Ct, B0]; positivity
      have : 0 ≤ Cs := by simp only [Cs]; positivity
      simp only [K0]; positivity
    calc (√(2 * π) * √N)⁻¹ * ‖X‖ / (‖E‖ * s3)
        ≤ (√(2 * π) * √N)⁻¹ * (‖E‖ * (|C1| + Ct + Cs) * (N ^ J * √N)) / (‖E‖ * s3) := by
          gcongr
      _ = K0 * N ^ J := by simp only [K0]; field_simp
  · have eE : cexp (I * V210.Vcl / (2 * τ)) = E := by rw [hEdef]; congr 1; ring_nf
    rw [eE, hg, ← hFint, show ∫ y, F y = X + E * (P * (a1I 0 * S)) by rw [hXdef]; ring]
    have hs3c : ((s3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs3.ne'
    field_simp
    linear_combination E * S * hm

end MockTheta.N71
