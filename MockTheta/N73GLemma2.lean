module

public import MockTheta.N69ALemma2
public import MockTheta.N69ALemmaA
import Mathlib.Tactic

/-!
# v15 Lemma 2′, left form, for `|w| ≤ η/4` on the sector of Theorem 2

Notation of `MockTheta.N69ALemma2`: `x = b²`, `t = −2πix`, `t₁ = ±t` with `Re t₁ > 0`
(`N69.n69_a_t1`), `1/Φ_b = n34_e_iPhi x`, `C₀ = n62_s_C0 x`, the hypotheses of Lemma 1′ for the
path `w − t₁y` are `N69.n69_a_hyp`. Here `G(w) = −w²/2 + Li₂(−e^w) + π²/12` with the principal
`Li₂ = V189.Li2c` of `ℂ ∖ [1, ∞)` (`n73g_G`): this is the `G` of v15 §1.1 on `|Im w| < π`
(the left expression for `Re w ≤ 0`, the right one for `Re w ≥ 0` by the reflection formula).

* `n73g_core`: (2.1′) as an exact identity with an error `E`, for every `x` with `Im x ≠ 0` and
  every `w` whose path satisfies the hypotheses of Lemma 1′ (no restriction to the wedge);
* `n73g_lemma2_disc`: **Lemma 2′, left form, for `|w| ≤ η/4`**, `η = π·min(cos α, |cos θ|)`,
  uniformly on the sector `−210° ≤ θ ≤ 10°`, `|θ + 90°| ≥ ε` (`n73g_Sec ε`).
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N73

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N62 MockTheta.N66 MockTheta.N67 MockTheta.N69

/-- `G(w) = −w²/2 + Li₂(−e^w) + π²/12` with the principal dilogarithm of `ℂ ∖ [1, ∞)`. -/
def n73g_G (w : ℂ) : ℂ := -w ^ 2 / 2 + Li2c (-cexp w) + (π : ℂ) ^ 2 / 12

/-- The dual factor `D = (−p₁w′; p₁²)_∞^{±1}` of (2.1′): `+` for `Im x > 0` (`p₁ = e^{−πi/x}`),
`−` for `Im x < 0` (`p₁ = e^{πi/x}`); `w′ = e^{w/x}`. -/
def n73g_D (x w : ℂ) : ℂ :=
  if 0 < x.im then qPochhammerInf (-cexp (-(π * I / x)) * cexp (w / x)) (cexp (-(2 * π * I / x)))
  else (qPochhammerInf (-cexp (π * I / x) * cexp (w / x)) (cexp (2 * π * I / x)))⁻¹

/-- The sector of v15 Theorem 2: `0 < |x| ≤ 1/(200π)`, `−120° ≤ arg x ≤ 100°` and
`|arg x| ≥ ε` (`−210° ≤ arg t ≤ 10°`, `|arg t + 90°| ≥ ε`, `|t| ≤ 0.01`). -/
def n73g_Sec (ε : ℝ) : Set ℂ :=
  {x : ℂ | x ≠ 0 ∧ ‖x‖ ≤ 1 / (200 * π) ∧ -(2 * π / 3) ≤ arg x ∧ arg x ≤ 5 * π / 9 ∧
    ε ≤ |arg x|}

lemma n73g_t1_of_pos {x : ℂ} (hi : 0 < x.im) : n69_a_t1 (n62_s_t x) = n62_s_t x := by
  rw [n69_a_t1, if_pos (by rw [n66_t_re]; positivity)]

lemma n73g_t1_of_neg {x : ℂ} (hi : x.im < 0) : n69_a_t1 (n62_s_t x) = -n62_s_t x := by
  rw [n69_a_t1, if_neg (by rw [n66_t_re]; nlinarith [Real.pi_pos])]

/-- `cos(arg t₁) = |Im x|/|x|`. -/
lemma n73g_cos_t1 {x : ℂ} (hi : x.im ≠ 0) :
    Real.cos (arg (n69_a_t1 (n62_s_t x))) = |x.im| / ‖x‖ := by
  have hx0 : x ≠ 0 := fun h ↦ hi (by rw [h, zero_im])
  have ht := n62_s_t_ne hx0
  have hre : (n62_s_t x).re ≠ 0 := by rw [n66_t_re]; have := Real.pi_pos; positivity
  have h1 := n69_a_t1_re hre
  have h0 : n69_a_t1 (n62_s_t x) ≠ 0 := fun h ↦ by rw [h, zero_re] at h1; exact lt_irrefl _ h1
  rw [Complex.cos_arg h0]
  rcases lt_or_gt_of_ne hi with h | h
  · rw [n73g_t1_of_neg h, neg_re, norm_neg, n66_t_re, n62_s_norm_t, abs_of_neg h]
    have := Real.pi_pos; field_simp
  · rw [n73g_t1_of_pos h, n66_t_re, n62_s_norm_t, abs_of_pos h]
    have := Real.pi_pos; field_simp

lemma n73g_C0_comb (x v E : ℂ) (hx : x ≠ 0) (K : ℕ) :
    n62_s_C0 x * cexp (-(v ^ 2 / (2 * n62_s_t x))) *
      cexp (Li2c (-cexp v) / n62_s_t x - n69_a_S K (n62_s_t x) v + E) =
    cexp (n73g_G v / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
      n69_a_S K (n62_s_t x) v + E) := by
  have ht := n62_s_t_ne hx
  rw [n69_a_C0_eq, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [n73g_G]; push_cast; field_simp; ring

/-- **(2.1′) as an identity, off the wedge.** For `K ≥ 1` and `η > 0` there is `C` such that for
every `x` with `Im x ≠ 0` and every `w` whose path `w − t₁y` satisfies the hypotheses of
Lemma 1′ with `η` (and, for `Im x < 0`, the dual product does not vanish):
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/24 − S_K(t, w) + E}·D`,
`|E| ≤ C·(|t|^K·|x|/|Im x| + |t|^K)`, `bs = w/(2πb)`. -/
theorem n73g_core {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℂ, x.im ≠ 0 → ∀ v : ℂ, n69_a_hyp η (n69_a_t1 (n62_s_t x)) v →
      (x.im < 0 → qPochhammerInf (-cexp (π * I / x) * cexp (v / x)) (cexp (2 * π * I / x)) ≠ 0) →
      ∃ E : ℂ, ‖E‖ ≤ C * (‖n62_s_t x‖ ^ K / (|x.im| / ‖x‖) + ‖n62_s_t x‖ ^ K) ∧
        n62_s_C0 x * cexp (-(v ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (v / (2 * π * z9_b x)) =
          cexp (n73g_G v / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) v + E) * n73g_D x v := by
  obtain ⟨C, hC, hQ⟩ := n69_a_qprod hK hη
  refine ⟨C, hC, fun x hi v hyp hNd ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ hi (by rw [h, zero_im])
  have hcos := n73g_cos_t1 hi
  set y := v / (2 * π * z9_b x)
  have hb : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx0
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx0
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hyb : 2 * π * y / z9_b x = v / x := by
    simp only [y]
    calc 2 * π * (v / (2 * π * z9_b x)) / z9_b x = v / z9_b x ^ 2 := by field_simp
      _ = v / x := by rw [hb2]
  have hwb : 2 * π * z9_b x * y = v := by simp only [y]; field_simp
  have hre : (n62_s_t x).re ≠ 0 := by rw [n66_t_re]; have := Real.pi_pos; positivity
  have h1 := n69_a_t1_re hre
  obtain ⟨E, hE, hq⟩ := hQ _ v h1 hyp
  have hnt : ‖n69_a_t1 (n62_s_t x)‖ = ‖n62_s_t x‖ := by
    rw [n69_a_t1]; split_ifs <;> simp
  rw [hcos, hnt] at hE
  rcases lt_or_gt_of_ne hi with hi | hi
  · -- `Im x < 0`: `t₁ = −t`
    rw [n73g_t1_of_neg hi] at hq
    have hbi : z9_b x⁻¹ = (z9_b x)⁻¹ := n33_b_inv (Or.inr hi.ne)
    have hD : z9_D x⁻¹ y = qPochhammerInf (-cexp (v + n62_s_t x / 2)) (cexp (n62_s_t x)) := by
      unfold z9_D z9_aD z9_Qt
      congr 1
      · rw [hbi, neg_mul, ← Complex.exp_add]
        congr 2
        rw [n62_s_t]; simp only [y]; field_simp; ring
      · rw [n62_s_t, div_inv_eq_mul]; congr 1; ring
    have hN : z9_N x⁻¹ y = qPochhammerInf (-cexp (π * I / x) * cexp (v / x))
        (cexp (2 * π * I / x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [hbi, show 2 * π * (z9_b x)⁻¹ * y = 2 * π * y / z9_b x by ring, hyb]
        simp only [div_eq_mul_inv]
    have hNd0 : z9_N x⁻¹ y ≠ 0 := by rw [hN]; exact hNd hi
    have hpsi := n34_e_iPhi_lower hi (y := y) hNd0
    refine ⟨E, hE, ?_⟩
    have hq' : z9_D x⁻¹ y = cexp (Li2c (-cexp v) / n62_s_t x - n69_a_S K (n62_s_t x) v + E) := by
      simp only [neg_neg] at hq
      rw [hD, show v + n62_s_t x / 2 = v - -n62_s_t x / 2 by ring, hq, n69_a_S_neg, div_neg]
      congr 1; ring
    rw [hpsi, z9_Phi, inv_div, hq', ← n73g_C0_comb x v E hx0 K, n73g_D, if_neg (by linarith),
      ← hN]
    ring
  · -- `Im x > 0`: `t₁ = t`
    rw [n73g_t1_of_pos hi] at hq
    have hN : z9_N x y = qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [neg_mul, ← Complex.exp_add, hwb]
        congr 2; rw [n62_s_t]; ring
      · rw [n62_s_t]; congr 1; ring
    have hD : z9_D x y = qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x))
        (cexp (-(2 * π * I / x))) := by
      unfold z9_D z9_aD z9_Qt
      rw [hyb]
    have hN0 : z9_N x y ≠ 0 := by rw [hN, hq]; exact Complex.exp_ne_zero _
    have hpsi := n34_e_iPhi_upper hi hN0
    refine ⟨-E, by rw [norm_neg]; exact hE, ?_⟩
    have hinv : (z9_N x y)⁻¹ =
        cexp (Li2c (-cexp v) / n62_s_t x - n69_a_S K (n62_s_t x) v + -E) := by
      rw [hN, hq, ← Complex.exp_neg]; congr 1; ring
    rw [hpsi, z9_Phi, inv_div, div_eq_mul_inv (z9_D x y), hinv,
      ← n73g_C0_comb x v (-E) hx0 K, n73g_D, if_pos hi, ← hD]
    ring

/-! ### The dual factor near `w = 0` -/

/-- A common bound for the two dual parameters: if `σ|x| ≤ |Im x|` and `|w| ≤ πσ/4`, then
`|e^{∓πi/x}·e^{w/x}| ≤ e^{−πσ/(2|x|)}` and `|e^{∓2πi/x}| ≤ e^{−πσ/(2|x|)}`. -/
lemma n73g_dual_param {x w : ℂ} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 < σ) (him : σ * ‖x‖ ≤ |x.im|)
    (hw : ‖w‖ ≤ π * σ / 4) (c : ℝ) (hc : π ≤ c * |x.im| / x.im) :
    ‖-cexp (-(c * I / x)) * cexp (w / x)‖ ≤ Real.exp (-(π * σ / (2 * ‖x‖))) ∧
      ‖cexp (-(2 * c * I / x))‖ ≤ Real.exp (-(π * σ / (2 * ‖x‖))) := by
  have hn := norm_pos_iff.2 hx
  have hns : Complex.normSq x = ‖x‖ ^ 2 := Complex.normSq_eq_norm_sq x
  have hpi := Real.pi_pos
  have hi : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him; exact absurd him (not_le.2 (by positivity))
  have hai : 0 < |x.im| := abs_pos.2 hi
  -- `c·Im x ≥ π|Im x|`
  have hcx : π * |x.im| ≤ c * x.im := by
    have e : c * x.im = c * |x.im| / x.im * |x.im| := by
      rcases lt_or_gt_of_ne hi with h | h
      · rw [abs_of_neg h]; field_simp
      · rw [abs_of_pos h]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right hc hai.le
  have key : ∀ k : ℝ, 1 ≤ k → (-(k * c) * x.im / Complex.normSq x) ≤ -(π * σ / ‖x‖) := by
    intro k hk
    rw [hns, div_le_iff₀ (by positivity)]
    have : π * σ * ‖x‖ ≤ k * c * x.im := by
      have h1 : π * σ * ‖x‖ ≤ π * |x.im| := by nlinarith
      have h2 : π * |x.im| ≤ k * (c * x.im) := by
        have : 0 ≤ π * |x.im| := by positivity
        nlinarith
      linarith
    have : -(π * σ / ‖x‖) * ‖x‖ ^ 2 = -(π * σ * ‖x‖) := by field_simp
    nlinarith
  have hwx : (w / x).re ≤ π * σ / (4 * ‖x‖) := by
    refine (re_le_norm _).trans ?_
    rw [norm_div, div_le_div_iff₀ hn (by positivity)]
    nlinarith
  constructor
  · rw [norm_mul, norm_neg, show -(c * I / x) = ((-c : ℝ) : ℂ) * I / x by push_cast; ring,
      n66_norm_exp_I_div, Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := key 1 le_rfl
    have e1 : -c * x.im / Complex.normSq x = -(1 * c) * x.im / Complex.normSq x := by ring
    have e2 : π * σ / (4 * ‖x‖) = (π * σ / ‖x‖) / 4 := by field_simp
    have e3 : π * σ / (2 * ‖x‖) = (π * σ / ‖x‖) / 2 := by field_simp
    have : 0 ≤ π * σ / ‖x‖ := by positivity
    rw [e1]; linarith
  · rw [show -(2 * c * I / x) = ((-(2 * c)) : ℝ) * I / x by push_cast; ring,
      n66_norm_exp_I_div]
    refine Real.exp_le_exp.2 ?_
    have := key 2 (by norm_num)
    have e1 : -(2 * c) * x.im / Complex.normSq x = -(2 * c) * x.im / Complex.normSq x := rfl
    have e3 : π * σ / (2 * ‖x‖) = (π * σ / ‖x‖) / 2 := by field_simp
    have : 0 ≤ π * σ / ‖x‖ := by positivity
    linarith

/-- **The dual factor near `0`**: if `σ|x| ≤ |Im x|`, `|w| ≤ πσ/4` and `e^{−πσ/(2|x|)} ≤ 1/32`,
then `|D − 1| ≤ 4e²·e^{−πσ/(2|x|)}`; for `Im x < 0` the dual product does not vanish. -/
lemma n73g_dual_small {x w : ℂ} (hx : x ≠ 0) {σ : ℝ} (hσ : 0 < σ) (him : σ * ‖x‖ ≤ |x.im|)
    (hw : ‖w‖ ≤ π * σ / 4) (hsm : Real.exp (-(π * σ / (2 * ‖x‖))) ≤ 1 / 32) :
    ‖n73g_D x w - 1‖ ≤ 4 * Real.exp 2 * Real.exp (-(π * σ / (2 * ‖x‖))) ∧
      (x.im < 0 →
        qPochhammerInf (-cexp (π * I / x) * cexp (w / x)) (cexp (2 * π * I / x)) ≠ 0) := by
  set e := Real.exp (-(π * σ / (2 * ‖x‖)))
  have he : 0 < e := Real.exp_pos _
  have hpi := Real.pi_pos
  have hi : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him
    exact absurd him (not_le.2 (mul_pos hσ (norm_pos_iff.2 hx)))
  have h2 : (2 : ℝ) * Real.exp 2 * (1 / 32) ≤ 1 / 2 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  -- the generic estimate for a product `P = (a; q)_∞`
  have gen : ∀ a q : ℂ, ‖a‖ ≤ e → ‖q‖ ≤ e →
      ‖qPochhammerInf a q - 1‖ ≤ 2 * Real.exp 2 * e ∧ qPochhammerInf a q ≠ 0 ∧
        ‖(qPochhammerInf a q)⁻¹ - 1‖ ≤ 4 * Real.exp 2 * e := by
    intro a q ha hq
    have hq2 : ‖q‖ ≤ 1 / 2 := by linarith
    have h1 := norm_qPochhammerInf_sub_one_le_mul (ha.trans (by linarith)) hq2
    have hP : ‖qPochhammerInf a q - 1‖ ≤ 2 * Real.exp 2 * e :=
      h1.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have hP2 : ‖qPochhammerInf a q - 1‖ ≤ 1 / 2 :=
      hP.trans (le_trans (mul_le_mul_of_nonneg_left hsm (by positivity)) h2)
    have hPn : 1 / 2 ≤ ‖qPochhammerInf a q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - qPochhammerInf a q)
      rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith
    have hP0 : qPochhammerInf a q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hPn; linarith
    refine ⟨hP, hP0, ?_⟩
    rw [show (qPochhammerInf a q)⁻¹ - 1 = (1 - qPochhammerInf a q) / qPochhammerInf a q by
      field_simp, norm_div, norm_sub_rev, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (qPochhammerInf a q - 1)]
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨ha, hq⟩ := n73g_dual_param hx hσ him hw (-π) (by
      rw [abs_of_neg h, show -π * -x.im / x.im = π by field_simp])
    have e1 : -(((-π : ℝ) : ℂ) * I / x) = π * I / x := by push_cast; ring
    have e2 : -(2 * ((-π : ℝ) : ℂ) * I / x) = 2 * π * I / x := by push_cast; ring
    rw [e1] at ha; rw [e2] at hq
    obtain ⟨-, hP0, hPi⟩ := gen _ _ ha hq
    refine ⟨?_, fun _ ↦ hP0⟩
    rw [n73g_D, if_neg (by linarith)]; exact hPi
  · obtain ⟨ha, hq⟩ := n73g_dual_param hx hσ him hw π (by
      rw [abs_of_pos h, show π * x.im / x.im = π by field_simp])
    obtain ⟨hP, -, -⟩ := gen _ _ ha hq
    refine ⟨?_, fun h' ↦ absurd h' (by linarith)⟩
    rw [n73g_D, if_pos h]
    exact hP.trans (by nlinarith [Real.exp_pos 2])

/-! ### The sector -/

/-- `ε′ = min(ε, π/3)`. -/
def n73g_e1 (ε : ℝ) : ℝ := min ε (π / 3)

/-- The uniform lower bound `η_ε = π·min(3/10, sin ε′)` of `η = π·min(cos α, |cos θ|)` on
`n73g_Sec ε`. -/
def n73g_eta (ε : ℝ) : ℝ := π * min (3 / 10) (Real.sin (n73g_e1 ε))

lemma n73g_e1_pos {ε : ℝ} (hε : 0 < ε) : 0 < n73g_e1 ε := lt_min hε (by positivity)

lemma n73g_sin_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.sin (n73g_e1 ε) :=
  Real.sin_pos_of_pos_of_lt_pi (n73g_e1_pos hε) (by
    have := min_le_right ε (π / 3); simp only [n73g_e1]; linarith [Real.pi_pos])

lemma n73g_eta_pos {ε : ℝ} (hε : 0 < ε) : 0 < n73g_eta ε :=
  mul_pos Real.pi_pos (lt_min (by norm_num) (n73g_sin_pos hε))

/-- On the sector, `sin ε′·|x| ≤ |Im x|`. -/
lemma n73g_Sec_im {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ n73g_Sec ε) :
    Real.sin (n73g_e1 ε) * ‖x‖ ≤ |x.im| := by
  obtain ⟨hx0, -, h1, h2, h3⟩ := hx
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  have hsa : Real.sin (arg x) = x.im / ‖x‖ := Complex.sin_arg x
  have he1 : n73g_e1 ε ≤ |arg x| := (min_le_left _ _).trans h3
  have he2 : n73g_e1 ε ≤ π / 3 := min_le_right _ _
  have habs : |arg x| ≤ 2 * π / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have he0 := n73g_e1_pos hε
  have key : Real.sin (n73g_e1 ε) ≤ |Real.sin (arg x)| := by
    have hs : Real.sin (n73g_e1 ε) ≤ Real.sin |arg x| := by
      rcases le_total |arg x| (π / 2) with h | h
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h he1
      · rw [← Real.sin_pi_sub |arg x|]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rcases le_total 0 (arg x) with h | h
    · rw [abs_of_nonneg h] at hs; exact hs.trans (le_abs_self _)
    · rw [abs_of_nonpos h, Real.sin_neg] at hs; exact hs.trans (neg_le_abs _)
  rw [hsa, abs_div, abs_norm, le_div_iff₀ hn] at key
  exact key

lemma n73g_Sec_cos_alpha {ε : ℝ} {x : ℂ} (hx : x ∈ n73g_Sec ε) :
    3 / 10 ≤ Real.cos (arg x / 2 - π / 18) := by
  obtain ⟨-, -, h1, h2, -⟩ := hx
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hc := MockTheta.N43.n43_pi_cos70
  have h : |arg x / 2 - π / 18| ≤ 7 * π / 18 := by rw [abs_le]; constructor <;> linarith
  have : Real.cos (7 * π / 18) ≤ Real.cos (arg x / 2 - π / 18) := by
    rw [← Real.cos_abs (arg x / 2 - π / 18)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  nlinarith

/-- `η_ε ≤ η = π·min(cos α, |cos θ|)` on the sector. -/
lemma n73g_eta_le {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx : x ∈ n73g_Sec ε) :
    n73g_eta ε ≤ π * min (Real.cos (arg x / 2 - π / 18)) |Real.cos (arg (n62_s_t x))| := by
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have ht := n62_s_t_ne hx0
  have hct : |Real.cos (arg (n62_s_t x))| = |x.im| / ‖x‖ := by
    rw [Complex.cos_arg ht, n66_t_re, n62_s_norm_t, abs_div]
    have := Real.pi_pos
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * π * ‖x‖), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; field_simp
  refine mul_le_mul_of_nonneg_left (min_le_min (n73g_Sec_cos_alpha hx) ?_) Real.pi_pos.le
  rw [hct, le_div_iff₀ hn]; exact n73g_Sec_im hε hx

/-- **v15 Lemma 2′, left form (2.1′), for `w` near `0`, on the sector of Theorem 2.** For `ε > 0`
and `K ≥ 1` there is `C` such that for all `x ∈ n73g_Sec ε` and all `w` with `|w| ≤ η_ε/4`:
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/24 − S + E}·D`,
`S = Σ_{k=2}^{K} B_k(½)(−t)^{k−1}Li_{2−k}(−e^w)/k!`, `|E| ≤ C|t|^K`, `D = (−p₁w′; p₁²)_∞^{±1}`.

Scope: the sector is `n73g_Sec ε` (`|t| ≤ 0.01`, `−210° ≤ arg t ≤ 10°`, `|arg t + 90°| ≥ ε`,
`δ = 10°`); the disc is `|w| ≤ η_ε/4` with the uniform lower bound
`η_ε = π·min(3/10, sin min(ε, 60°))` of the text's `η` (the constant of Lemma 1′ is taken for
one `η`); `G` is `n73g_G` (principal `Li₂`); the sum is `n69_a_S K t w` (with the vanishing
term `k = 1`).
[formalises: v15 Lemma 2′ (left form near 0, on the sector of Theorem 2)] -/
theorem n73g_lemma2_disc {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n73g_Sec ε, ∀ w : ℂ, ‖w‖ ≤ n73g_eta ε / 4 →
      (x.im < 0 → qPochhammerInf (-cexp (π * I / x) * cexp (w / x)) (cexp (2 * π * I / x)) ≠ 0) →
      ∃ E : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
        n62_s_C0 x * cexp (-(w ^ 2 / (2 * n62_s_t x))) * n34_e_iPhi x (w / (2 * π * z9_b x)) =
          cexp (n73g_G w / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
            n69_a_S K (n62_s_t x) w + E) * n73g_D x w := by
  have hη := n73g_eta_pos hε
  obtain ⟨C, hC, hcore⟩ := n73g_core hK (η := 3 * n73g_eta ε / 4) (by positivity)
  have hs := n73g_sin_pos hε
  refine ⟨C * (1 / Real.sin (n73g_e1 ε) + 1), by positivity, fun x hx w hw hNd ↦ ?_⟩
  have hx0 := hx.1
  have hn := norm_pos_iff.2 hx0
  have him := n73g_Sec_im hε hx
  have hi : x.im ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at him; exact absurd him (not_le.2 (by positivity))
  have hre : (n62_s_t x).re ≠ 0 := by rw [n66_t_re]; have := Real.pi_pos; positivity
  have h1 := n69_a_t1_re hre
  have hle : n73g_eta ε ≤ π * ((n69_a_t1 (n62_s_t x)).re / ‖n69_a_t1 (n62_s_t x)‖) := by
    rw [← n69_a_cos_t1 hre]
    exact (n73g_eta_le hε hx).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le)
  have hyp := n69_a_path_small h1 hle hw
  obtain ⟨E, hE, heq⟩ := hcore x hi w hyp hNd
  refine ⟨E, hE.trans ?_, heq⟩
  have hdiv : ‖n62_s_t x‖ ^ K / (|x.im| / ‖x‖) ≤ ‖n62_s_t x‖ ^ K * (1 / Real.sin (n73g_e1 ε)) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_div, div_le_iff₀ (abs_pos.2 hi), one_div, inv_mul_eq_div, le_div_iff₀ hs]
    linarith
  calc C * (‖n62_s_t x‖ ^ K / (|x.im| / ‖x‖) + ‖n62_s_t x‖ ^ K)
      ≤ C * (‖n62_s_t x‖ ^ K * (1 / Real.sin (n73g_e1 ε)) + ‖n62_s_t x‖ ^ K) := by gcongr
    _ = _ := by ring

end MockTheta.N73
