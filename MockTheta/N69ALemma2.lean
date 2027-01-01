module

public import MockTheta.N69ALemma1
public import MockTheta.N67ABound
import Mathlib.Tactic

/-!
# v15 Lemma 2′ (left form) for general `K`, on the wedge

Notation of `MockTheta.N67ABound`: the wedge `n67_a_W` (`0 < |x| ≤ 1/(200π)`, `|x| ≤ 2|Im x|`,
`−120° ≤ arg x ≤ 100°`), `x = b²`, `t = −2πix`, `α = arg x/2 − 10°`, the left half
`w = −ρe^{iα}` (`ρ ≥ 0`), `1/Φ_b = n34_e_iPhi x` (product formulas), `C₀ = n62_s_C0 x`,
`G = n49_GL`. `S_K(t, w) = Σ_{k=1}^{K} B_k(½)(−t)^{k−1}Li_{2−k}(−e^w)/k!` (`n69_a_S`; the term
`k = 1` vanishes, `B₁(½) = 0`).

* `n69_a_qprod`: the `q`-product by Lemma 1′ with `a = ½`:
  `(−e^{ζ₀ − t₁/2}; e^{−t₁})_∞ = e^{−Li₂(−e^{ζ₀})/t₁ + S_K(t₁, ζ₀) + E}`, `|E| = O(|t₁|^K)`;
* `n69_a_lemma2`: **Lemma 2′, left form (2.1′)**, for general `K` on the left half:
  `C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/24 − S_K(t, w) + E}·D`, `|E| ≤ C|t|^K`, with
  `D = (−p₁w′; p₁²)_∞^{±1}`, `e^{−2} ≤ |D| ≤ e²`.
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N69

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N62 MockTheta.N66 MockTheta.N67

/-- The Euler–Maclaurin sum of (2.1′), `S_K(t, w) = Σ_{k=1}^{K} B_k(½)(−t)^{k−1}Li_{2−k}(−e^w)/k!`
(written with `k ↦ k + 1`, `Li_{2−(k+1)} = n69_a_Li k`). -/
def n69_a_S (K : ℕ) (t w : ℂ) : ℂ :=
  ∑ k ∈ range K, ((bernoulliFun (k + 1) (1 / 2) : ℝ) : ℂ) * (-t) ^ k * n69_a_Li k (-cexp w) /
    ((k + 1).factorial : ℂ)

/-- `S_K(−t, w) = −S_K(t, w)`: the terms with `k` odd have `B_k(½) = 0`. -/
lemma n69_a_S_neg (K : ℕ) (t w : ℂ) : n69_a_S K (-t) w = -n69_a_S K t w := by
  unfold n69_a_S
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h0 : bernoulliFun (k + 1) (1 / 2) = 0 := by
      rw [show k + 1 = 2 * m + 1 by omega, one_div]; exact bernoulliFun_eval_half_eq_zero m
    simp only [h0, ofReal_zero, zero_mul, zero_div, neg_zero]
  · rw [neg_neg, hm, pow_succ, pow_mul, pow_succ (-t), pow_mul]
    ring

/-- **The `q`-product by Lemma 1′** (`a = ½`, order `K + 1`): for `K ≥ 1`, `η > 0` there is `C`
with `(−e^{ζ₀ − t₁/2}; e^{−t₁})_∞ = e^{−Li₂(−e^{ζ₀})/t₁ + S_K(t₁, ζ₀) + E}` and
`|E| ≤ C(|t₁|^K/cos(arg t₁) + |t₁|^K)` under the hypotheses of Lemma 1′. -/
theorem n69_a_qprod {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ζ₀ : ℂ, 0 < t₁.re → n69_a_hyp η t₁ ζ₀ →
      ∃ E : ℂ, ‖E‖ ≤ C * (‖t₁‖ ^ K / Real.cos (arg t₁) + ‖t₁‖ ^ K) ∧
        qPochhammerInf (-cexp (ζ₀ - t₁ / 2)) (cexp (-t₁)) =
          cexp (-(Li2c (-cexp ζ₀) / t₁) + n69_a_S K t₁ ζ₀ + E) := by
  obtain ⟨C₁, hC₁, h1⟩ := n69_a_lemma1 (K := K + 1) (by omega) hη
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_norm_one_add_exp (d := η / 2) (B := η) (by positivity)
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  set C₂ : ℝ := |bernoulliFun (J + 1 + 1) (1 / 2)| / (J + 1 + 1).factorial *
    (J.factorial * (Real.exp η / c) / (η / 2) ^ J)
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun t₁ ζ₀ ht hyp ↦ ?_⟩
  obtain ⟨ρ, hρ, hT⟩ := h1 t₁ ζ₀ (1 / 2) ht ⟨by norm_num, by norm_num⟩ hyp
  have hζ₀ : ζ₀ ∈ n69_a_V := by
    have := n69_a_path_slit hη hyp le_rfl
    simpa [n69_a_V] using this
  set T : ℂ := ((bernoulliFun (J + 1 + 1) (1 / 2) : ℝ) : ℂ) * (-t₁) ^ (J + 1) *
    n69_a_Li (J + 1) (-cexp ζ₀) / ((J + 1 + 1).factorial : ℂ)
  have hTb : ‖T‖ ≤ C₂ * ‖t₁‖ ^ (J + 1) := by
    have hb := n69_a_iter_bound hη hc0 hc hyp J (y := 0) le_rfl
    simp only [ofReal_zero, mul_zero, sub_zero, neg_zero, Real.exp_zero, mul_one] at hb
    simp only [T, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    rw [n69_a_Li_eq J ζ₀ hζ₀, norm_neg]
    have hf : (0 : ℝ) < (J + 1 + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    calc |bernoulliFun (J + 1 + 1) (1 / 2)| * ‖t₁‖ ^ (J + 1) *
          ‖iteratedDeriv J expRatio ζ₀‖ / ((J + 1 + 1).factorial : ℝ)
        ≤ |bernoulliFun (J + 1 + 1) (1 / 2)| * ‖t₁‖ ^ (J + 1) *
          (J.factorial * (Real.exp η / c) / (η / 2) ^ J) / ((J + 1 + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hf.le
      _ = _ := by simp only [C₂]; ring
  refine ⟨T + ρ, ?_, ?_⟩
  · calc ‖T + ρ‖ ≤ ‖T‖ + ‖ρ‖ := norm_add_le _ _
      _ ≤ C₂ * ‖t₁‖ ^ (J + 1) + C₁ * ‖t₁‖ ^ (J + 1 + 1 - 1) / Real.cos (arg t₁) :=
          add_le_add hTb hρ
      _ ≤ _ := by
          rw [Nat.add_sub_cancel]
          have hc : 0 ≤ ‖t₁‖ ^ (J + 1) / Real.cos (arg t₁) := by
            have ht0 : t₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at ht; exact lt_irrefl _ ht
            rw [Complex.cos_arg ht0]
            exact div_nonneg (by positivity) (div_nonneg ht.le (norm_nonneg _))
          have := pow_nonneg (norm_nonneg t₁) (J + 1)
          rw [mul_div_assoc]
          nlinarith
  · have hq : ‖cexp (-t₁)‖ < 1 := by
      rw [Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hlim1 := tendsto_qPochhammer_qPochhammerInf (-cexp (ζ₀ - t₁ / 2)) hq
    have hlim2 := (Complex.continuous_exp.tendsto _).comp hT
    have hval : -(Li2c (-cexp ζ₀) / t₁) + ∑ k ∈ range (J + 1 + 1),
        ((bernoulliFun (k + 1) (1 / 2) : ℝ) : ℂ) * (-t₁) ^ k * n69_a_Li k (-cexp ζ₀) /
          ((k + 1).factorial : ℂ) + ρ =
        -(Li2c (-cexp ζ₀) / t₁) + n69_a_S (J + 1) t₁ ζ₀ + (T + ρ) := by
      rw [Finset.sum_range_succ, n69_a_S]; ring
    rw [hval] at hlim2
    refine tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ ?_)
    simp only [Function.comp_apply, Complex.exp_sum, qPochhammer]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hs := n69_a_path_slit hη hyp (y := (n : ℝ) + 1 / 2) (by positivity)
    rw [Complex.exp_log (slitPlane_ne_zero hs), ← Complex.exp_nat_mul, neg_mul, sub_neg_eq_add,
      ← Complex.exp_add]
    congr 2
    push_cast; ring

/-! ### The wedge -/

/-- On the wedge the left-half paths `−ρe^{iα} − t₁y` (`t₁ = ±t`) satisfy the hypotheses of
Lemma 1′ with `η = 3π/10`. -/
lemma n69_a_W_hyp {x : ℂ} (hx : x ∈ n67_a_W) {ρ : ℝ} (hρ : 0 ≤ ρ) {t₁ : ℂ} (ht : 0 < t₁.re)
    (ht2 : ‖t₁‖ ≤ 2 * t₁.re) : n69_a_hyp (3 * π / 10) t₁ (n49_wL ρ (arg x / 2 - π / 18)) := by
  have hc := n67_a_W_cos_alpha hx
  have hα : 0 < Real.cos (arg x / 2 - π / 18) := by linarith
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  have hpi := Real.pi_pos
  have hP := n69_a_path hρ hα ht
  have hm : 3 / 10 ≤ min (Real.cos (arg x / 2 - π / 18)) (t₁.re / ‖t₁‖) :=
    le_min hc (by rw [le_div_iff₀ ht0]; linarith)
  intro y hy
  obtain ⟨hd, -⟩ := hP y hy
  refine ⟨fun m ↦ le_trans ?_ (hd m), ?_⟩
  · rw [show 3 * π / 10 = π * (3 / 10) by ring]
    exact mul_le_mul_of_nonneg_left hm hpi.le
  · have hcone := n69_a_cone hρ hy hα ht
    have : 0 ≤ min (Real.cos (arg x / 2 - π / 18)) (t₁.re / ‖t₁‖) *
        ‖-(ρ : ℂ) * cexp ((arg x / 2 - π / 18 : ℝ) * I) - t₁ * y‖ := by
      have := le_trans (by norm_num : (0 : ℝ) ≤ 3 / 10) hm; positivity
    simp only [n49_wL]
    have : (3 * π / 10) / 2 ≥ 0 := by positivity
    linarith

/-- `C₀ = e^{π²/(12t) + t/24 − ½ ln 2}`. -/
lemma n69_a_C0_eq (x : ℂ) :
    n62_s_C0 x = cexp (π ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24 - ((Real.log 2 / 2 : ℝ) : ℂ)) := by
  have h2 : Real.exp (Real.log 2 / 2) = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add, add_halves,
      Real.exp_log (by norm_num)]
  rw [n62_s_C0, Complex.exp_sub, ← h2, ofReal_exp]

/-- **v15 Lemma 2′, left form (2.1′), for general `K`, on the wedge**: for every `K ≥ 1` there is
`C` such that for `x ∈ W` and `w = −ρe^{iα}` (`ρ ≥ 0`, the left half):
`C₀·e^{−w²/(2t)}/Φ_b(bs) = e^{G(w)/t − ½ ln 2 + t/24 − S + E}·D`,
`S = Σ_{k=2}^{K} B_k(½)(−t)^{k−1}Li_{2−k}(−e^w)/k!`,
with `|E| ≤ C|t|^K`, `D = (−p₁w′; p₁²)_∞^{±1}` (`+` for `Im x > 0`, `−` for `Im x < 0`;
`p₁ = e^{∓πi/x}`, `w′ = e^{w/x}`) and `e^{−2} ≤ |D| ≤ e²`.

Scope: the setting is the wedge `W = n67_a_W` (`|arg t + 90°| ≥ 60°`, `|t| ≤ 0.01`, `δ = 10°`),
`1/Φ_b(bs) = n34_e_iPhi x (w/(2πb))`, `bs = w/(2πb)`; the sum is `n69_a_S K t w`, which includes
the vanishing term `k = 1`; the error is `E` with `|E| ≤ C|t|^K` in place of `O(|t|^K)`. Not
formalised: the left form for `|w| ≤ η/4`, the right form, the rest of the text's sector.
[formalises: v15 Lemma 2′ (left form, general K, on the wedge)] -/
theorem n69_a_lemma2 {K : ℕ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ n67_a_W, ∀ ρ : ℝ, 0 ≤ ρ →
    ∃ E D : ℂ, ‖E‖ ≤ C * ‖n62_s_t x‖ ^ K ∧ Real.exp (-2) ≤ ‖D‖ ∧ ‖D‖ ≤ Real.exp 2 ∧
      (0 < x.im → D = qPochhammerInf (-cexp (-(π * I / x)) *
        cexp (n49_wL ρ (arg x / 2 - π / 18) / x)) (cexp (-(2 * π * I / x)))) ∧
      (x.im < 0 → D = (qPochhammerInf (-cexp (π * I / x) *
        cexp (n49_wL ρ (arg x / 2 - π / 18) / x)) (cexp (2 * π * I / x)))⁻¹) ∧
      n62_s_C0 x * cexp (-(n49_wL ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
          n34_e_iPhi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
        cexp (n49_GL (n49_wL ρ (arg x / 2 - π / 18)) / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) +
          n62_s_t x / 24 - n69_a_S K (n62_s_t x) (n49_wL ρ (arg x / 2 - π / 18)) + E) * D := by
  obtain ⟨C, hC, hQ⟩ := n69_a_qprod hK (η := 3 * π / 10) (by positivity)
  refine ⟨3 * C, by positivity, fun x hx ρ hρ ↦ ?_⟩
  set v := n49_wL ρ (arg x / 2 - π / 18)
  set y := v / (2 * π * z9_b x)
  have hv := n67_a_re_div_x hx hρ
  have hb := n67_a_W_b hx
  have hpi := Real.pi_pos
  have ht := n62_s_t_ne hx.1
  -- the bound `|E| ≤ 3C|t|^K` for `t₁ = ±t`
  have hEb : ∀ t₁ : ℂ, ‖t₁‖ = ‖n62_s_t x‖ → 0 < t₁.re → ‖t₁‖ ≤ 2 * t₁.re → ∀ E : ℂ,
      ‖E‖ ≤ C * (‖t₁‖ ^ K / Real.cos (arg t₁) + ‖t₁‖ ^ K) → ‖E‖ ≤ 3 * C * ‖n62_s_t x‖ ^ K := by
    intro t₁ hn ht1 ht2 E hE
    have ht0 : t₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at ht1; exact lt_irrefl _ ht1
    have htn : 0 < ‖t₁‖ := norm_pos_iff.2 ht0
    have hcos : 1 / 2 ≤ Real.cos (arg t₁) := by
      rw [Complex.cos_arg ht0, le_div_iff₀ htn]; linarith
    have hk : ‖t₁‖ ^ K / Real.cos (arg t₁) ≤ 2 * ‖t₁‖ ^ K := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (norm_nonneg t₁) K]
    rw [← hn]
    calc ‖E‖ ≤ C * (‖t₁‖ ^ K / Real.cos (arg t₁) + ‖t₁‖ ^ K) := hE
      _ ≤ C * (2 * ‖t₁‖ ^ K + ‖t₁‖ ^ K) := by gcongr
      _ = 3 * C * ‖t₁‖ ^ K := by ring
  have hL : Li2c (-cexp v) = V210.Li2 (-cexp v) := n66_Li2_eq (n67_a_wL_re_nonpos hx hρ)
  -- `C₀·e^{−w²/(2t)}·e^{Li₂/t − S + E} = e^{G/t − ½ ln 2 + t/24 − S + E}`
  have hcomb : ∀ E : ℂ, n62_s_C0 x * cexp (-(v ^ 2 / (2 * n62_s_t x))) *
      cexp (Li2c (-cexp v) / n62_s_t x - n69_a_S K (n62_s_t x) v + E) =
      cexp (n49_GL v / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) + n62_s_t x / 24 -
        n69_a_S K (n62_s_t x) v + E) := by
    intro E
    rw [n69_a_C0_eq, ← Complex.exp_add, ← Complex.exp_add, hL]
    congr 1
    simp only [n49_GL]; push_cast; field_simp; ring
  rcases lt_or_gt_of_ne (n67_a_W_im hx) with hi | hi
  · -- `Im x < 0`: `t₁ = −t`, `Ψ = (q-product)/(dual product)`
    have hre : 0 < (-n62_s_t x).re := by rw [neg_re, n66_t_re]; nlinarith
    have h2 : ‖-n62_s_t x‖ ≤ 2 * (-n62_s_t x).re := by
      rw [norm_neg, n62_s_norm_t, neg_re, n66_t_re]; have := hx.2.2.1
      rw [abs_of_neg hi] at this; nlinarith
    obtain ⟨E, hE, hq⟩ := hQ (-n62_s_t x) v hre (n69_a_W_hyp hx hρ hre h2)
    obtain ⟨hd1, hd2⟩ := n67_a_dual_lower hx hi hv
    have hbi : z9_b x⁻¹ = (z9_b x)⁻¹ := n33_b_inv (Or.inr (n67_a_W_im hx))
    have hD : z9_D x⁻¹ y = qPochhammerInf (-cexp (v + n62_s_t x / 2)) (cexp (n62_s_t x)) := by
      unfold z9_D z9_aD z9_Qt
      congr 1
      · rw [hbi, neg_mul, ← Complex.exp_add]
        congr 2
        have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
        rw [n62_s_t]; simp only [y]; field_simp; ring
      · rw [n62_s_t, div_inv_eq_mul]; congr 1; ring
    have hN : z9_N x⁻¹ y = qPochhammerInf (-cexp (π * I / x) * cexp (v / x))
        (cexp (2 * π * I / x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [hbi, show 2 * π * (z9_b x)⁻¹ * y = 2 * π * y / z9_b x by ring, n67_a_y_div_b hx]
        simp only [div_eq_mul_inv]
    set Nd := z9_N x⁻¹ y
    have hNd0 : Nd ≠ 0 := by
      intro h; rw [hN] at h; rw [h, norm_zero] at hd1; linarith [Real.exp_pos (-2)]
    have hpsi := n34_e_iPhi_lower hi (y := y) hNd0
    refine ⟨E, Nd⁻¹, hEb _ (norm_neg _) hre h2 E hE, ?_, ?_, fun h ↦ absurd h (by linarith),
      fun _ ↦ by rw [hN], ?_⟩
    · rw [norm_inv, hN]
      refine le_trans (Real.exp_le_exp.2 (by norm_num : (-2 : ℝ) ≤ -1)) ?_
      rw [show Real.exp (-1) = (Real.exp 1)⁻¹ by rw [Real.exp_neg]]
      exact inv_anti₀ (by linarith [Real.exp_pos (-2)]) hd2
    · rw [norm_inv, hN, show Real.exp 2 = (Real.exp (-2))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ (Real.exp_pos _) hd1
    · have hq' : z9_D x⁻¹ y = cexp (Li2c (-cexp v) / n62_s_t x - n69_a_S K (n62_s_t x) v + E) := by
        simp only [neg_neg] at hq
        rw [hD, show v + n62_s_t x / 2 = v - -n62_s_t x / 2 by ring, hq, n69_a_S_neg, div_neg]
        congr 1; ring
      rw [hpsi, z9_Phi, inv_div, hq', ← hcomb]; ring
  · -- `Im x > 0`: `t₁ = t`, `Ψ = (dual product)/(q-product)`
    have hre : 0 < (n62_s_t x).re := by rw [n66_t_re]; positivity
    have h2 : ‖n62_s_t x‖ ≤ 2 * (n62_s_t x).re := by
      rw [n62_s_norm_t, n66_t_re]; have := hx.2.2.1; rw [abs_of_pos hi] at this; nlinarith
    obtain ⟨E, hE, hq⟩ := hQ (n62_s_t x) v hre (n69_a_W_hyp hx hρ hre h2)
    obtain ⟨hd1, hd2⟩ := n67_a_dual_upper hx hi hv
    have hN : z9_N x y = qPochhammerInf (-cexp (v - n62_s_t x / 2)) (cexp (-n62_s_t x)) := by
      unfold z9_N z9_aN z9_Q
      congr 1
      · rw [neg_mul, ← Complex.exp_add, n67_a_w_div hx]
        congr 2; rw [n62_s_t]; ring
      · rw [n62_s_t]; congr 1; ring
    have hD : z9_D x y = qPochhammerInf (-cexp (-(π * I / x)) * cexp (v / x))
        (cexp (-(2 * π * I / x))) := by
      unfold z9_D z9_aD z9_Qt
      rw [n67_a_y_div_b hx]
    have hN0 : z9_N x y ≠ 0 := by rw [hN, hq]; exact Complex.exp_ne_zero _
    have hpsi := n34_e_iPhi_upper hi hN0
    refine ⟨-E, z9_D x y, by rw [norm_neg]; exact hEb _ rfl hre h2 E hE, ?_, ?_,
      fun _ ↦ hD, fun h ↦ absurd h (by linarith), ?_⟩
    · rw [hD]; exact hd1
    · rw [hD]; exact hd2.trans (Real.exp_le_exp.2 (by norm_num))
    · have hinv : (z9_N x y)⁻¹ =
          cexp (Li2c (-cexp v) / n62_s_t x - n69_a_S K (n62_s_t x) v + -E) := by
        rw [hN, hq, ← Complex.exp_neg]; congr 1; ring
      rw [hpsi, z9_Phi, inv_div, div_eq_mul_inv (z9_D x y), hinv, ← hcomb]; ring

end MockTheta.N69
