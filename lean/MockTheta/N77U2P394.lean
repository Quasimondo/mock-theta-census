module

public import MockTheta.N77U2P394a
public import MockTheta.N77U1P392
public import QSeries.Modular.ThetaProduct
public import QSeries.Analytic.GaussHalfSum
import Mathlib.Tactic

/-!
# v282 Lemma P394: a uniform bound on `f(w; q)` for `|w| ≤ 1`

For `ε ∈ [10°, 90°]`, `x = |x|e^{iε}` and `|w| ≤ 1`:
`|f(w; e^{2πix})| ≤ e^{V(ε)}(1 + √5/(2√(|x| sin ε)))`, and the conjugate statement on
`[90°, 170°]` (`n77_u2_lemmaP394`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic QSeries.Modular

/-- `V(ε) = (1/sin ε)(1 + e^{−π tan ε}/(1 − e^{−(π/2)tan ε}))` (at `ε = 90°` Lean's `tan = 0`
gives `V = 1`, as in the text). -/
def n77_u2_V (ε : ℝ) : ℝ :=
  1 / Real.sin ε *
    (1 + Real.exp (-π * Real.tan ε) / (1 - Real.exp (-(π / 2) * Real.tan ε)))

/-- `qᵏ = e^{−2πr sin ε·k}·e^{i·2πr cos ε·k}` for `q = e^{2πi r e^{iε}}`. -/
lemma n77_u2_qpow (ε r : ℝ) (k : ℕ) :
    qOf ((r : ℂ) * cexp (ε * I)) ^ k =
      ((Real.exp (-(2 * π * r * Real.sin ε) * k) : ℝ) : ℂ) *
        cexp (((2 * π * r * Real.cos ε * k : ℝ) : ℂ) * I) := by
  rw [qOf, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `|1 + qʲ|·e^{φ(jh)} = 1` with `t = tan ε`, `h = 2πr cos ε`. -/
lemma n77_u2_norm_mul_exp {ε r : ℝ} (hc : 0 < Real.cos ε) (hs : 0 < Real.sin ε) (j : ℕ) :
    ‖1 + qOf ((r : ℂ) * cexp (ε * I)) ^ j‖ *
      Real.exp (n77_u2_phi (Real.tan ε) (j * (2 * π * r * Real.cos ε))) = 1 := by
  set t := Real.tan ε
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = j * (2 * π * r * Real.cos ε) := ⟨_, rfl⟩
  rw [← hθ]
  have htc : t * Real.cos ε = Real.sin ε := Real.tan_mul_cos hc.ne'
  have ht : 0 < t := by
    have : 0 < t * Real.cos ε := htc ▸ hs
    exact pos_of_mul_pos_left this hc.le
  have hρ : Real.exp (-(2 * π * r * Real.sin ε) * j) = Real.exp (-t * θ) := by
    congr 1; rw [hθ, ← htc]; ring
  have hq : 1 + qOf ((r : ℂ) * cexp (ε * I)) ^ j =
      1 + ((Real.exp (-t * θ) : ℝ) : ℂ) * cexp ((θ : ℂ) * I) := by
    rw [n77_u2_qpow, hρ, hθ]; push_cast; ring_nf
  have hD : ‖1 + qOf ((r : ℂ) * cexp (ε * I)) ^ j‖ ^ 2 = n77_u2_D t θ := by
    rw [hq, n77_u2_norm_sq]; rfl
  have hDp : 0 < n77_u2_D t θ := n77_u2_D_pos ht.ne' θ
  have he : Real.exp (n77_u2_phi t θ) ^ 2 = (n77_u2_D t θ)⁻¹ := by
    rw [← Real.exp_nat_mul, n77_u2_phi]
    rw [show ((2 : ℕ) : ℝ) * (-Real.log (n77_u2_D t θ) / 2) = -Real.log (n77_u2_D t θ) by
      push_cast; ring, Real.exp_neg, Real.exp_log hDp]
  have hsq : (‖1 + qOf ((r : ℂ) * cexp (ε * I)) ^ j‖ * Real.exp (n77_u2_phi t θ)) ^ 2 = 1 := by
    rw [mul_pow, hD, he, mul_inv_cancel₀ hDp.ne']
  have h0 : 0 ≤ ‖1 + qOf ((r : ℂ) * cexp (ε * I)) ^ j‖ * Real.exp (n77_u2_phi t θ) := by
    positivity
  nlinarith [sq_nonneg (‖1 + qOf ((r : ℂ) * cexp (ε * I)) ^ j‖ * Real.exp (n77_u2_phi t θ) - 1)]

/-- The total-variation constant equals `V(ε)`. -/
lemma n77_u2_TV_eq {ε : ℝ} (hc : 0 < Real.cos ε) :
    Real.sqrt (1 + Real.tan ε ^ 2) / Real.tan ε *
      (1 + Real.exp (-Real.tan ε * (π / 2)) ^ 2 / (1 - Real.exp (-Real.tan ε * (π / 2)))) =
      n77_u2_V ε := by
  have htc : Real.tan ε * Real.cos ε = Real.sin ε := Real.tan_mul_cos hc.ne'
  have h1 : 1 + Real.tan ε ^ 2 = (1 / Real.cos ε) ^ 2 := by
    have := Real.inv_one_add_tan_sq hc.ne'
    rw [div_pow, one_pow, ← this, one_div, inv_inv]
  have hsq : Real.sqrt (1 + Real.tan ε ^ 2) = 1 / Real.cos ε := by
    rw [h1, Real.sqrt_sq (by positivity)]
  have he : Real.exp (-Real.tan ε * (π / 2)) ^ 2 = Real.exp (-π * Real.tan ε) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, he, n77_u2_V, show -Real.tan ε * (π / 2) = -(π / 2) * Real.tan ε by ring]
  congr 1
  rw [← htc]; field_simp

/-- The `k`-th term for `10° ≤ ε < 90°`: `|wᵏq^{k²}/(−q; q)_k| ≤ e^{V(ε)}e^{−(π/5)r sin ε·k²}`. -/
lemma n77_u2_term_le {ε r : ℝ} (hε0 : π / 18 ≤ ε) (hε1 : ε < π / 2) (hr : 0 < r) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w ^ k * qOf ((r : ℂ) * cexp (ε * I)) ^ (k ^ 2) / (-qOf ((r : ℂ) * cexp (ε * I));
        qOf ((r : ℂ) * cexp (ε * I)))_k‖ ≤
      Real.exp (n77_u2_V ε) * Real.exp (-(π / 5 * r * Real.sin ε) * (k : ℝ) ^ 2) := by
  have hpi := Real.pi_pos
  set q := qOf ((r : ℂ) * cexp (ε * I)) with hq
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0' (by linarith)
  set t := Real.tan ε with htdef
  have htc : t * Real.cos ε = Real.sin ε := Real.tan_mul_cos hc.ne'
  have ht : π / 18 ≤ t := hε0.trans (Real.lt_tan hε0' hε1).le
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set h := 2 * π * r * Real.cos ε with hh
  have hh0 : 0 < h := by positivity
  -- `1/|(−q; q)_k| = e^{Σ φ}`
  have hprod : ‖(-q; q)_k‖ * Real.exp (∑ j ∈ range k, n77_u2_phi t ((j + 1) * h)) = 1 := by
    rw [n77_u1_negpoch, norm_prod, Real.exp_sum, ← prod_mul_distrib]
    refine prod_eq_one fun j _ ↦ ?_
    have := n77_u2_norm_mul_exp (r := r) hc hs (j + 1)
    push_cast at this
    exact this
  have hP : 0 < ‖(-q; q)_k‖ := by
    rcases eq_or_lt_of_le (norm_nonneg ((-q; q)_k)) with h0 | h0
    · rw [← h0, zero_mul] at hprod; exact absurd hprod zero_ne_one
    · exact h0
  -- the sum bound
  have hsum : ∑ j ∈ range k, n77_u2_phi t ((j + 1) * h) ≤
      9 / 10 * (2 * π * r * Real.sin ε) * (k : ℝ) ^ 2 + n77_u2_V ε := by
    have h1 := sum_le_integral_div_add_variation (n77_u2_phi_hasDerivAt ht0.ne')
      (n77_u2_phid_cont ht0.ne') hh0 k
    have h2 := n77_u2_Psi_le ht (T := k * h) (by positivity)
    have h3 := n77_u2_phid_int_le ht0 (K := k * h) (by positivity)
    rw [n77_u2_TV_eq hc] at h3
    have h4 : (∫ x in (0 : ℝ)..k * h, n77_u2_phi t x) / h ≤ 9 / 10 * t * (k * h) ^ 2 / h :=
      div_le_div_of_nonneg_right h2 hh0.le
    have h5 : 9 / 10 * t * (k * h) ^ 2 / h = 9 / 10 * (2 * π * r * Real.sin ε) * (k : ℝ) ^ 2 := by
      rw [← htc, hh]; field_simp
    linarith
  have hqn : ‖q‖ = Real.exp (-(2 * π * r * Real.sin ε)) := by
    rw [hq, norm_qOf]; congr 1
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]; ring
  rw [norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ hP]
  have hwk : ‖w‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have hqk : ‖q‖ ^ (k ^ 2) = Real.exp (-(2 * π * r * Real.sin ε) * (k : ℝ) ^ 2) := by
    rw [hqn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE : Real.exp (-(2 * π * r * Real.sin ε) * (k : ℝ) ^ 2) ≤
      Real.exp (n77_u2_V ε) * Real.exp (-(π / 5 * r * Real.sin ε) * (k : ℝ) ^ 2) *
        Real.exp (-∑ j ∈ range k, n77_u2_phi t ((j + 1) * h)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hinv : Real.exp (-∑ j ∈ range k, n77_u2_phi t ((j + 1) * h)) = ‖(-q; q)_k‖ := by
    rw [Real.exp_neg]
    exact inv_eq_of_mul_eq_one_left hprod
  rw [hinv] at hE
  rw [hqk]
  calc ‖w‖ ^ k * Real.exp (-(2 * π * r * Real.sin ε) * (k : ℝ) ^ 2)
      ≤ 1 * Real.exp (-(2 * π * r * Real.sin ε) * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hwk (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact hE

lemma n77_u2_V_half_pi : n77_u2_V (π / 2) = 1 := by
  simp [n77_u2_V, Real.tan_pi_div_two]

/-- The `k`-th term at `ε = 90°`. -/
lemma n77_u2_term_le_half_pi {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w ^ k * qOf ((r : ℂ) * cexp ((π / 2 : ℝ) * I)) ^ (k ^ 2) /
        (-qOf ((r : ℂ) * cexp ((π / 2 : ℝ) * I)); qOf ((r : ℂ) * cexp ((π / 2 : ℝ) * I)))_k‖ ≤
      Real.exp (n77_u2_V (π / 2)) * Real.exp (-(π / 5 * r * Real.sin (π / 2)) * (k : ℝ) ^ 2) := by
  have hpi := Real.pi_pos
  set q := qOf ((r : ℂ) * cexp ((π / 2 : ℝ) * I)) with hq
  have hqj : ∀ j : ℕ, q ^ j = ((Real.exp (-(2 * π * r) * j) : ℝ) : ℂ) := by
    intro j
    rw [hq, n77_u2_qpow]; simp
  have hP : 1 ≤ ‖(-q; q)_k‖ := by
    rw [n77_u1_negpoch, norm_prod]
    refine one_le_prod₀ fun j _ ↦ ?_
    rw [hqj, show (1 : ℂ) + ((Real.exp (-(2 * π * r) * ↑(j + 1)) : ℝ) : ℂ) =
      ((1 + Real.exp (-(2 * π * r) * ↑(j + 1)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [Real.exp_pos (-(2 * π * r) * ↑(j + 1))]
  rw [n77_u2_V_half_pi, Real.sin_pi_div_two, norm_div, norm_mul, hqj, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hwk : ‖w‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have hE : Real.exp (-(2 * π * r) * ((k ^ 2 : ℕ) : ℝ)) ≤
      Real.exp 1 * Real.exp (-(π / 5 * r * 1) * (k : ℝ) ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]; push_cast
    nlinarith [sq_nonneg (k : ℝ), mul_nonneg hpi.le hr.le, mul_nonneg (mul_nonneg hpi.le hr.le)
      (sq_nonneg (k : ℝ))]
  calc ‖w‖ ^ k * Real.exp (-(2 * π * r) * ((k ^ 2 : ℕ) : ℝ)) / ‖(-q; q)_k‖
      ≤ 1 * Real.exp (-(2 * π * r) * ((k ^ 2 : ℕ) : ℝ)) / 1 := by
        gcongr
    _ ≤ _ := by rw [one_mul, div_one]; exact hE

/-- The bound for `10° ≤ ε ≤ 90°`. -/
theorem n77_u2_bound {ε r : ℝ} (hε0 : π / 18 ≤ ε) (hε1 : ε ≤ π / 2) (hr : 0 < r) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    ‖n77_u1_f w (qOf ((r : ℂ) * cexp (ε * I)))‖ ≤
      Real.exp (n77_u2_V ε) * (1 + Real.sqrt 5 / (2 * Real.sqrt (r * Real.sin ε))) := by
  have hpi := Real.pi_pos
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0' (by linarith)
  set q := qOf ((r : ℂ) * cexp (ε * I)) with hq
  set a := π / 5 * r * Real.sin ε with ha
  have ha0 : 0 < a := by positivity
  have hterm : ∀ k : ℕ, ‖w ^ k * q ^ (k ^ 2) / (-q; q)_k‖ ≤
      Real.exp (n77_u2_V ε) * Real.exp (-a * (k : ℝ) ^ 2) := by
    intro k
    rcases lt_or_eq_of_le hε1 with h | h
    · exact n77_u2_term_le hε0 h hr hw k
    · subst h; exact n77_u2_term_le_half_pi hr hw k
  obtain ⟨hsum, hle⟩ := tsum_exp_neg_mul_sq_le_sharp ha0
  have hsum' : Summable fun k : ℕ ↦ Real.exp (n77_u2_V ε) * Real.exp (-a * (k : ℝ) ^ 2) :=
    hsum.mul_left _
  have hns : Summable fun k : ℕ ↦ ‖w ^ k * q ^ (k ^ 2) / (-q; q)_k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum'
  unfold n77_u1_f
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  refine (hns.tsum_le_tsum hterm hsum').trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine hle.trans (le_of_eq ?_)
  congr 1
  rw [ha, show π / (π / 5 * r * Real.sin ε) = 5 / (r * Real.sin ε) by field_simp,
    Real.sqrt_div' _ (by positivity)]
  ring

/-- `f(w̄; q̄) = conj f(w; q)`. -/
lemma n77_u2_f_conj (w q : ℂ) : n77_u1_f (conj w) (conj q) = conj (n77_u1_f w q) := by
  unfold n77_u1_f
  rw [Complex.conj_tsum]
  congr 1
  funext k
  rw [map_div₀, map_mul, map_pow, map_pow, n77_u1_negpoch, n77_u1_negpoch, map_prod]
  simp only [map_add, map_one, map_pow]

/-- `e^{2πi·re^{i(π−ε)}} = conj e^{2πi·re^{iε}}`. -/
lemma n77_u2_qOf_conj (ε r : ℝ) :
    qOf ((r : ℂ) * cexp (((π - ε : ℝ) : ℂ) * I)) = conj (qOf ((r : ℂ) * cexp (ε * I))) := by
  rw [qOf, qOf, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show (((π - ε : ℝ) : ℂ) * I) = π * I + (ε : ℂ) * -I by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

/-- **v282 Lemma P394.** For `10° ≤ ε ≤ 90°`, `r = |x| > 0`, `x = re^{iε}` and `|w| ≤ 1`:
`|f(w; e^{2πix})| ≤ e^{V(ε)}(1 + √5/(2√(r sin ε)))`; for `90° ≤ ε ≤ 170°` the same with
`V(180° − ε)`.

Scope: `f = n77_u1_f`, `V = n77_u2_V` (Lean's `tan(π/2) = 0` gives `V(90°) = 1`). The proof
follows the text (total variation of `φ`, Euler's log-sine integral, `Ti₂(r₀) ≥ r₀ − r₀³/9`);
for `u ≥ 3π/(2c)` it uses `φ ≤ −log(1 − r₀)` in place of the per-period sums.
[formalises: v282 Lemma P394] -/
theorem n77_u2_lemmaP394 :
    (∀ ε r : ℝ, π / 18 ≤ ε → ε ≤ π / 2 → 0 < r → ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖n77_u1_f w (qOf ((r : ℂ) * cexp (ε * I)))‖ ≤
        Real.exp (n77_u2_V ε) * (1 + Real.sqrt 5 / (2 * Real.sqrt (r * Real.sin ε)))) ∧
    (∀ ε r : ℝ, π / 2 ≤ ε → ε ≤ 17 * π / 18 → 0 < r → ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖n77_u1_f w (qOf ((r : ℂ) * cexp (ε * I)))‖ ≤
        Real.exp (n77_u2_V (π - ε)) * (1 + Real.sqrt 5 / (2 * Real.sqrt (r * Real.sin ε)))) := by
  refine ⟨fun ε r h0 h1 hr w hw ↦ n77_u2_bound h0 h1 hr hw, fun ε r h0 h1 hr w hw ↦ ?_⟩
  have h := n77_u2_bound (ε := π - ε) (by linarith) (by linarith) hr (w := conj w)
    (by rwa [Complex.norm_conj])
  rw [n77_u2_qOf_conj, n77_u2_f_conj, Complex.norm_conj, Real.sin_pi_sub] at h
  exact h

end MockTheta.N77
