module

public import MockTheta.N77P9C1
public import MockTheta.N77P9C2
public import MockTheta.N77P9T314b
public import MockTheta.N77MCor
public import MockTheta.N45P358
public import MockTheta.N50P358
import Mathlib.Tactic

/-!
# v279 Corollary 147 (1), (2): the laws of `F(z; e^{2πix})` inside the disc

* `n77_p9_P358`: the strip form of Theorem Z with v264 Lemma P358 for `0 < a ≤ 1` (the text:
  "holds verbatim for all `a ∈ (0, 1]`");
* `n77_p9_cor147_1`: the three-term law on `[a₀, 0.16] × [ε₀, ε_max]`;
* `n77_p9_cor147_2`: the law up to `z = 1` on `[a₁, 1] × [ε₀, ε_max]`, `a₁ > a_c`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N49 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67
  MockTheta.N76 MockTheta.N50 QSeries.Analytic QSeries.Modular

/-- **Strip form of Theorem Z with v264 Lemma P358, for `0 < a ≤ 1`**:
`F(z; q) = iPe^{−πia}[J(a/b) − I((a−1)/b)(1 + δ₁) + pT·I(a/b)(1 + δ₂)]`,
`|δ_j| ≤ 2e^{−π sin ε/|x|}`, `|pT| = e^{−2π(1−a) sin ε/|x|}`. -/
theorem n77_p9_P358 {x : ℂ} {a δ : ℝ} (hx : 0 < x.im) (ha1 : a ≤ 1)
    (hsmall : ‖x‖ ≤ Real.sin (arg x)) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    ∃ δ₁ δ₂ : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) = I * n21_P x * cexp (-(π * I * a)) *
        (n21_J x δ (a / z9_b x) - n21_I x δ ((a - 1) / z9_b x) * (1 + δ₁) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) * n21_I x δ (a / z9_b x) * (1 + δ₂)) ∧
      ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
      ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
      ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
        Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set s := Real.sin (arg x) with hs
  have hsx : x.im = ‖x‖ * s := by rw [hs, Complex.sin_arg, mul_div_cancel₀ _ hn.ne']
  have hre : ∀ c : ℝ, (π * I * c / x).re = π * c * s / ‖x‖ := by
    intro c
    rw [div_eq_mul_inv, show (π : ℂ) * I * c * x⁻¹ = ((π * c : ℝ) : ℂ) * (I * x⁻¹) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.inv_im, hsx,
      Complex.normSq_eq_norm_sq]
    field_simp
  have hpn : ‖n21_p x‖ = Real.exp (-(π * s / ‖x‖)) := by
    rw [n21_p_eq, Complex.norm_exp, Complex.neg_re,
      show π * I / x = π * I * ((1 : ℝ) : ℂ) / x by push_cast; ring, hre, mul_one]
  have hTn : ‖cexp (π * I * (2 * a - 1) / x)‖ = Real.exp (π * (2 * a - 1) * s / ‖x‖) := by
    rw [Complex.norm_exp, show π * I * (2 * a - 1) / x = π * I * ((2 * a - 1 : ℝ) : ℂ) / x by
      push_cast; ring, hre]
  have hsx1 : 1 ≤ s / ‖x‖ := by rw [le_div_iff₀ hn]; linarith
  have hs0 : 0 ≤ π * s / ‖x‖ := by
    have : 0 < s := lt_of_lt_of_le hn hsmall
    positivity
  have hle : Real.exp (-(π * s / ‖x‖)) ≤ Real.exp (-π) := by
    apply Real.exp_le_exp.2
    rw [mul_div_assoc]; nlinarith [Real.pi_pos]
  set T := cexp (π * I * (2 * a - 1) / x)
  have hρ : ‖T‖ * ‖n21_p x‖ ^ 2 = Real.exp (-(π * (3 - 2 * a) * s / ‖x‖)) := by
    rw [hTn, hpn, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hρle : Real.exp (-(π * (3 - 2 * a) * s / ‖x‖)) ≤ Real.exp (-(π * s / ‖x‖)) := by
    apply Real.exp_le_exp.2
    rw [show π * (3 - 2 * a) * s / ‖x‖ = (3 - 2 * a) * (π * s / ‖x‖) by ring]
    nlinarith
  have h20 := n45_exp_neg_pi_le
  have hp20 : ‖n21_p x‖ ≤ 1 / 20 := by rw [hpn]; linarith
  have hρ20 : ‖T‖ * ‖n21_p x‖ ^ 2 ≤ 1 / 20 := by rw [hρ]; linarith
  have hW1 := n45_norm_W_sub_one_le hp20 hρ20
  have hp1 : ‖n21_p x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (n21_p x)]
  have h2 : ‖n21_p x ^ 2 * T‖ * ‖n21_p x‖ ^ 2 = ‖T‖ * ‖n21_p x‖ ^ 4 := by
    rw [norm_mul, norm_pow]; ring
  have h4 : ‖T‖ * ‖n21_p x‖ ^ 4 ≤ ‖T‖ * ‖n21_p x‖ ^ 2 := by
    rw [show ‖n21_p x‖ ^ 4 = ‖n21_p x‖ ^ 2 * ‖n21_p x‖ ^ 2 by ring, ← mul_assoc]
    calc _ ≤ ‖T‖ * ‖n21_p x‖ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have h3 : ‖n21_p x ^ 2 * T‖ * ‖n21_p x‖ ^ 2 ≤ 1 / 20 := by rw [h2]; linarith
  have hW2 := n45_norm_W_sub_one_le hp20 h3
  rw [h2] at hW2
  refine ⟨n21_W (n21_p x) T - 1, n21_W (n21_p x) (n21_p x ^ 2 * T) - 1, ?_, ?_, ?_, ?_⟩
  · have hZ := (n21_thmZ hx hδ hδ' (a : ℂ)).2.2.1
    rw [hZ, n50_P358_T a hx0]; ring
  · refine hW1.trans ?_; rw [hρ]; linarith
  · refine hW2.trans ?_; rw [hρ] at h4; linarith
  · have hp0 : 0 < ‖n21_p x‖ := by rw [hpn]; exact Real.exp_pos _
    rw [norm_mul]
    have e : ‖n21_p x‖ * ‖T‖ = (‖T‖ * ‖n21_p x‖ ^ 2) / ‖n21_p x‖ := by field_simp
    rw [e, hρ, hpn, ← Real.exp_sub]; congr 1; ring

/-- From `|X − T| ≤ c|T|` to `X = T(1 + η)`, `|η| ≤ c`. -/
lemma n77_p9_eta_of {X T : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ‖X - T‖ ≤ c * ‖T‖) :
    ∃ η : ℂ, X = T * (1 + η) ∧ ‖η‖ ≤ c := by
  rcases eq_or_ne T 0 with hT | hT
  · subst hT
    have : X = 0 := by simpa using h
    exact ⟨0, by simp [this], by simpa using hc⟩
  · refine ⟨(X - T) / T, by field_simp; ring, ?_⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hT)]; exact h

/-- `e^{−c/y} ≤ y/c`. -/
lemma n77_p9_exp_le {c y : ℝ} (hc : 0 < c) (hy : 0 < y) : Real.exp (-(c / y)) ≤ y / c := by
  have h := Real.add_one_le_exp (c / y)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith [show 0 < c / y by positivity]

/-- `e^{−c/y} ≤ K!·(|t|/(2πc))ᴷ`, `|t| = 2πy`. -/
lemma n77_p9_exp_gev0 {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (K : ℕ) :
    Real.exp (-(c / y)) ≤ K ! * (1 / (2 * π * c) * (2 * π * y)) ^ K := by
  have hpi := Real.pi_pos
  have hp := Real.pow_div_factorial_le_exp (c / y) (by positivity) K
  have hK : (0 : ℝ) < K ! := by positivity
  have hz : 0 < (c / y) ^ K := by positivity
  have e : 1 / (2 * π * c) * (2 * π * y) = 1 / (c / y) := by field_simp
  rw [e, one_div_pow, Real.exp_neg, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Real.exp_pos _) hz]
  rw [div_le_iff₀ hK] at hp
  linarith

/-- The kernel term: `K = T_ker(1 + κ)` from Theorem 313 (1). -/
lemma n77_p9_K_eq {a δ C : ℝ} {x : ℂ} (hC : 0 ≤ C)
    (h : ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
      C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖) :
    ∃ κ : ℂ, I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x) =
      n77_mm_Tker a x * (1 + κ) ∧ ‖κ‖ ≤ C * ‖x‖ := by
  apply n77_p9_eta_of (mul_nonneg hC (norm_nonneg _))
  unfold n77_mm_Tker
  rw [← mul_sub, norm_mul, norm_mul (I * n33_P x * cexp (-(π * I * a)))]
  calc _ ≤ ‖I * n33_P x * cexp (-(π * I * a))‖ * (C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖) := by
        gcongr
    _ = _ := by ring

/-- `n21_I = n29_FI` and `n21_P = n33_P` above the axis. -/
lemma n77_p9_up_eq {x : ℂ} (hx : 0 < x.im) (δ : ℝ) (u : ℂ) :
    n21_I x δ u = n29_FI δ x u ∧ n21_P x = n33_P x := by
  refine ⟨by simp only [n29_FI, hx, ↓reduceIte], n21_m_P hx⟩

/-- Common facts at a point `x` of the sector `ε₀ ≤ arg x ≤ ε_max < 90°`. -/
lemma n77_p9_pt_facts {ε0 εm : ℝ} (hε0 : 0 < ε0) (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (h0 : ε0 ≤ arg x) (h1 : arg x ≤ εm) :
    0 < x.im ∧ 0 < x.re ∧ 0 < ‖x‖ ∧ Real.sin ε0 ≤ Real.sin (arg x) ∧ 0 < Real.sin ε0 ∧
      arg (z9_b x) = arg x / 2 := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hs : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (arg x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, hn, Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0,
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith), n54_s_arg_b hx0⟩
  · rw [Complex.sin_arg] at hs; exact (div_pos_iff_of_pos_right hn).1 hs
  · rw [Complex.cos_arg hx0] at hc; exact (div_pos_iff_of_pos_right hn).1 hc

/-- The exponentially small factors: `|δ₁| ≤ (2/(π s₀))|x|`, `|pT| ≤ |x|/(π s₀)` for
`a ≤ ½`, from `sin ε ≥ s₀`. -/
lemma n77_p9_small_facts2 {x : ℂ} {s0 a : ℝ} (hn : 0 < ‖x‖) (hs0 : 0 < s0)
    (hs : s0 ≤ Real.sin (arg x)) (ha : a ≤ 1 / 2) :
    2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 2 / (π * s0) * ‖x‖ ∧
    Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ≤ 1 / (π * s0) * ‖x‖ := by
  have hpi := Real.pi_pos
  have hE : Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ Real.exp (-(π * s0 / ‖x‖)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) hn.le))
  have hE2 := n77_p9_exp_le (c := π * s0) (by positivity) hn
  have e1 : ‖x‖ / (π * s0) = 1 / (π * s0) * ‖x‖ := by ring
  rw [e1] at hE2
  have hE3 := hE.trans hE2
  refine ⟨?_, ?_⟩
  · calc 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 2 * (1 / (π * s0) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hE3 (by norm_num)
      _ = _ := by ring
  · refine le_trans (Real.exp_le_exp.2 ?_) hE3
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ hn.le
    have : 0 ≤ Real.sin (arg x) := hs0.le.trans hs
    have := mul_nonneg (mul_nonneg hpi.le this) (show 0 ≤ 1 - 2 * a by linarith)
    linarith

lemma n77_p9_eta_comb {η0 δ1 : ℂ} {C e y : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (h1 : ‖η0‖ ≤ C * y) (h2 : ‖δ1‖ ≤ e * y) :
    ‖η0 + δ1 + η0 * δ1‖ ≤ (C + e + C * e) * y := by
  have h3 : ‖η0‖ * ‖δ1‖ ≤ C * y * (e * y) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have h4 : C * y * (e * y) ≤ C * e * y := by
    have := mul_le_mul_of_nonneg_left hy1 (show 0 ≤ C * e * y by positivity)
    nlinarith
  calc ‖η0 + δ1 + η0 * δ1‖ ≤ ‖η0‖ + ‖δ1‖ + ‖η0‖ * ‖δ1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]; gcongr; exact norm_add_le _ _
    _ ≤ _ := by nlinarith

lemma n77_p9_del_comb {κ pT δ2 : ℂ} {C e y : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e) (hy0 : 0 ≤ y)
    (hκ : ‖κ‖ ≤ C * y) (hk1 : ‖κ‖ ≤ C) (hp : ‖pT‖ ≤ e * y) (hd : ‖δ2‖ ≤ 2) :
    ‖κ + (1 + κ) * (pT * (1 + δ2))‖ ≤ (C + 3 * (1 + C) * e) * y := by
  have h1 : ‖1 + κ‖ ≤ 1 + C := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : ‖1 + δ2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h3 : ‖pT * (1 + δ2)‖ ≤ e * y * 3 := by
    rw [norm_mul]; exact mul_le_mul hp h2 (norm_nonneg _) (by positivity)
  have h4 : ‖(1 + κ) * (pT * (1 + δ2))‖ ≤ (1 + C) * (e * y * 3) := by
    rw [norm_mul]; exact mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
  calc _ ≤ ‖κ‖ + ‖(1 + κ) * (pT * (1 + δ2))‖ := norm_add_le _ _
    _ ≤ C * y + (1 + C) * (e * y * 3) := add_le_add hκ h4
    _ = _ := by ring

lemma n77_p9_Tk_le {T κ X : ℂ} (hX : X = T * (1 + κ)) (hk : ‖κ‖ ≤ 1 / 2) :
    ‖T‖ ≤ 2 * ‖X‖ := by
  have : 1 - ‖κ‖ ≤ ‖1 + κ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-κ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have h : ‖T‖ * (1 - ‖κ‖) ≤ ‖X‖ := by
    rw [hX, norm_mul]; exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  nlinarith [norm_nonneg T]

lemma n77_p9_R_comb {X S pT K2 Tk δ2 : ℂ} {G1 G2 : ℝ} (h1 : ‖X - S‖ ≤ G1) (hp : ‖pT‖ ≤ 1)
    (hd : ‖δ2‖ ≤ 2) (hK : ‖K2‖ ≤ G2) (hT : ‖Tk‖ ≤ 2 * ‖K2‖) :
    ‖(X - S) + pT * K2 * (1 + δ2) - Tk‖ ≤ G1 + 5 * G2 := by
  have h2 : ‖1 + δ2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h3 : ‖pT * K2 * (1 + δ2)‖ ≤ 1 * ‖K2‖ * 3 := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) h2 (norm_nonneg _)
      (by positivity)
  have := norm_add_le (X - S) (pT * K2 * (1 + δ2))
  have := norm_sub_le ((X - S) + pT * K2 * (1 + δ2)) Tk
  linarith

lemma n77_p9_gev_sum {A3 A4 A6 B3 B4 B5 t : ℝ} (K : ℕ) (hA4 : 0 ≤ A4) (hA6 : 0 ≤ A6)
    (hB4 : 0 ≤ B4) (hB5 : 0 ≤ B5) (ht : 0 ≤ t) :
    A4 * K ! * (B4 * t) ^ K + 5 * (A6 * K ! * (B5 * t) ^ K) ≤
      max A3 (A4 + 5 * A6) * K ! * (max B3 (max B4 B5) * t) ^ K := by
  have hf : (0 : ℝ) ≤ K ! := by positivity
  have h4 : (B4 * t) ^ K ≤ (max B3 (max B4 B5) * t) ^ K := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ht) K
  have h5 : (B5 * t) ^ K ≤ (max B3 (max B4 B5) * t) ^ K := pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) ht) K
  have hM : (0 : ℝ) ≤ (max B3 (max B4 B5) * t) ^ K := (by positivity : (0 : ℝ) ≤ _).trans h4
  calc _ ≤ A4 * K ! * (max B3 (max B4 B5) * t) ^ K +
        5 * (A6 * K ! * (max B3 (max B4 B5) * t) ^ K) := by gcongr
    _ = (A4 + 5 * A6) * (K ! * (max B3 (max B4 B5) * t) ^ K) := by ring
    _ ≤ max A3 (A4 + 5 * A6) * (K ! * (max B3 (max B4 B5) * t) ^ K) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by ring

lemma n77_p9_half {C y : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) (h : y ≤ 1 / (2 * C + 1)) :
    C * y ≤ 1 / 2 := by
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- `‖x‖ ≤ min(...)` unpacking. -/
lemma n77_p9_min6 {y u1 u2 u3 u4 u5 u6 u7 : ℝ}
    (h : y ≤ min (min (min u1 u2) (min u3 u4)) (min (min u5 u6) u7)) :
    y ≤ u1 ∧ y ≤ u2 ∧ y ≤ u3 ∧ y ≤ u4 ∧ y ≤ u5 ∧ y ≤ u6 ∧ y ≤ u7 := by
  simp only [le_min_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

/-- **v279 Corollary 147 (1)** (three-term law on `[a₀, 0.16] × [ε₀, ε_max]`). -/
theorem n77_p9_cor147_1 {a0 ε0 εm : ℝ} (ha0 : 0 < a0) (hε0 : 0 < ε0) (hε0m : ε0 ≤ εm)
    (hεm : εm < π / 2) :
    ∃ C A B x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc a0 (16 / 100), ∀ x : ℂ, x ≠ 0 → ε0 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₀ → ∀ K : ℕ, ∃ η δ R : ℂ,
        n21_F (qOf x) (cexp (2 * π * I * a)) = n77_kk_Tgrow a (n46_W a) x * (1 + η) +
          n77_mm_Tker a x * (1 + δ) +
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨a0', ha0'd⟩ : ∃ a0', a0' = min a0 (16 / 100) := ⟨_, rfl⟩
  have ha0'0 : 0 < a0' := ha0'd ▸ lt_min ha0 (by norm_num)
  have ha0'1 : a0' ≤ 16 / 100 := ha0'd ▸ min_le_right _ _
  have ha0'2 : a0' ≤ a0 := ha0'd ▸ min_le_left _ _
  obtain ⟨εe, hεed⟩ : ∃ εe, εe = max εm (π / 3) := ⟨_, rfl⟩
  have hεe1 : π / 3 ≤ εe := hεed ▸ le_max_right _ _
  have hεe2 : εe < π / 2 := hεed ▸ max_lt hεm (by linarith)
  have hεme : εm ≤ εe := hεed ▸ le_max_left _ _
  obtain ⟨C1, y1, hy1, h314⟩ := n77_p9_thm314 ha0'0 hεe1 hεe2
  obtain ⟨C2, y2, hy2, h313⟩ := n77_p9_thm313_1u ha0'0 ha0'1
    (by norm_num : (16 / 100 : ℝ) < 1) (by linarith) hεe2
  obtain ⟨A3, B3, t3, hA3, hB3, ht3, hJI⟩ := n77_p9_gevJI hεe2
  obtain ⟨A4, B4, t4, hA4, hB4, ht4, hJ⟩ := n77_p9_gevJ hεe2
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = (π / 2 - εe / 2) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδd]; linarith
  have hδlt : δ < π / 2 - εe / 2 := by rw [hδd]; linarith
  obtain ⟨s0, hs0d⟩ : ∃ s0, s0 = Real.sin ε0 := ⟨_, rfl⟩
  have hs0 : 0 < s0 := hs0d ▸ Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  obtain ⟨C1', hC1'd⟩ : ∃ C, C = max C1 0 := ⟨_, rfl⟩
  obtain ⟨C2', hC2'd⟩ : ∃ C, C = max C2 0 := ⟨_, rfl⟩
  have hC1' : 0 ≤ C1' := hC1'd ▸ le_max_right _ _
  have hC2' : 0 ≤ C2' := hC2'd ▸ le_max_right _ _
  have hC11 : C1 ≤ C1' := hC1'd ▸ le_max_left _ _
  have hC22 : C2 ≤ C2' := hC2'd ▸ le_max_left _ _
  obtain ⟨c1, hc1d⟩ : ∃ c, c = -(s0 * n77_p9_Rk (11 / 100)) := ⟨_, rfl⟩
  have hc1 : 0 < c1 := by
    have := n77_p9_Rk011; rw [hc1d]; nlinarith
  obtain ⟨c', hc'd⟩ : ∃ c, c = c1 / (2 * π) := ⟨_, rfl⟩
  have hc' : 0 < c' := hc'd ▸ by positivity
  obtain ⟨A5, hA5d⟩ : ∃ A, A = Real.exp (π / 12) * (1 + C2') * 2 / Real.sqrt 2 := ⟨_, rfl⟩
  have hA5 : 0 ≤ A5 := hA5d ▸ by positivity
  obtain ⟨A6, hA6d⟩ : ∃ A, A = A5 * (1 + 2 / c') := ⟨_, rfl⟩
  have hA6 : 0 ≤ A6 := hA6d ▸ by positivity
  obtain ⟨B5, hB5d⟩ : ∃ B, B = 1 / (π * c') := ⟨_, rfl⟩
  have hB5 : 0 ≤ B5 := hB5d ▸ by positivity
  obtain ⟨e0, he0d⟩ : ∃ e, e = 2 / (π * s0) := ⟨_, rfl⟩
  have he0 : 0 ≤ e0 := he0d ▸ by positivity
  obtain ⟨e1, he1d⟩ : ∃ e, e = 1 / (π * s0) := ⟨_, rfl⟩
  have he1 : 0 ≤ e1 := he1d ▸ by positivity
  obtain ⟨x₀, hx₀d⟩ : ∃ x₀ : ℝ, x₀ = min (min (min y1 y2) (min (t3 / (2 * π)) (t4 / (2 * π))))
      (min (min (1 / 4) s0) (1 / (2 * C2' + 1))) := ⟨_, rfl⟩
  have hx₀ : 0 < x₀ := by
    rw [hx₀d]
    exact lt_min (lt_min (lt_min hy1 hy2) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by norm_num) hs0) (by positivity))
  refine ⟨max (C1' + e0 + C1' * e0) (C2' + 3 * (1 + C2') * e1), max A3 (A4 + 5 * A6),
    max B3 (max B4 B5), x₀, hx₀, ?_⟩
  intro a ha x hx0 hε0x hεx hxx K
  obtain ⟨hxi, hxr, hn, hs, -, hab⟩ := n77_p9_pt_facts hε0 hεm hx0 hε0x hεx
  rw [← hs0d] at hs
  obtain ⟨hxy1, hxy2, hxt3, hxt4, hx4, hxs0, hxC⟩ := n77_p9_min6 (hx₀d ▸ hxx)
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have ht3' : ‖n62_s_t x‖ ≤ t3 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxt3; linarith
  have ht4' : ‖n62_s_t x‖ ≤ t4 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxt4; linarith
  have h0a : 0 < a := lt_of_lt_of_le ha0 ha.1
  have h1a : a < 1 := by linarith [ha.2]
  have h0x : 0 ≤ arg x := by linarith
  have hεxe : arg x ≤ εe := hεx.trans hεme
  have hδx : δ < π / 2 - arg x / 2 := by linarith
  have hsmall : ‖x‖ ≤ Real.sin (arg x) := hxs0.trans hs
  obtain ⟨δ1, δ2, hF, hδ1, hδ2, hpT⟩ :=
    n77_p9_P358 hxi h1a.le hsmall hδ0 (by rw [hab]; exact hδx)
  obtain ⟨hE1, hE3⟩ := n77_p9_small_facts2 (a := a) hn hs0 hs (by linarith [ha.2])
  rw [← he0d] at hE1
  rw [← he1d] at hE3
  have hδ1' : ‖δ1‖ ≤ e0 * ‖x‖ := hδ1.trans hE1
  have hδ2' : ‖δ2‖ ≤ 2 := by
    have : Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ Real.sin (arg x) := hs0.le.trans hs
      have : 0 ≤ π * Real.sin (arg x) / ‖x‖ := by positivity
      linarith)
    linarith
  have hpT' : ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ ≤ e1 * ‖x‖ := by rw [hpT]; exact hE3
  -- `G = T_grow(1 + η₀)`
  have ha' : a ∈ Icc a0' 1 := ⟨ha0'2.trans ha.1, by linarith [ha.2]⟩
  obtain ⟨-, hG⟩ := h314 a ha' x hx0 h0x hεxe hxy1 δ hδ0 hδlt
  have hW : n77_p9_W0 a = n46_W a := by simp [n77_p9_W0, h1a]
  rw [hW] at hG
  obtain ⟨η0, hGe, hη0⟩ := n77_p9_eta_of (mul_nonneg hC1' hn.le)
    (hG.trans (by gcongr))
  -- `K = T_ker(1 + κ)`
  have ha'' : a ∈ Icc a0' (16 / 100) := ⟨ha0'2.trans ha.1, ha.2⟩
  have hI := h313 a ha'' x hx0 hxy2 h0x hεxe δ hδ0 hδlt
  have hI' : ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
      C2' * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ := hI.trans (by gcongr)
  obtain ⟨κ, hKe, hκ⟩ := n77_p9_K_eq hC2' hI'
  have hk1 : ‖κ‖ ≤ C2' := hκ.trans (mul_le_of_le_one_right hC2' hx1)
  -- rewrite `F` with `n29_FI`, `n33_P`
  have hup : ∀ u, n21_I x δ u = n29_FI δ x u := fun u ↦ (n77_p9_up_eq hxi δ u).1
  simp only [hup, (n77_p9_up_eq hxi δ 0).2] at hF
  have hη := n77_p9_eta_comb hC1' he0 hn.le hx1 hη0 hδ1'
  have hηm : (C1' + e0 + C1' * e0) * ‖x‖ ≤
      max (C1' + e0 + C1' * e0) (C2' + 3 * (1 + C2') * e1) * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le
  by_cases hreg : a ≤ 11 / 100 ∨ 23 * π / 180 ≤ arg x
  · -- the form with `J − I`
    have hR := hJI a x hxi ht3' hεxe
      (by rcases hreg with h | h
          · exact Or.inl ⟨h0a, h⟩
          · exact Or.inr ⟨h0a, ha.2, h⟩) δ hδ0 hδx K
    simp only [hup] at hR
    refine ⟨η0 + δ1 + η0 * δ1,
      κ + (1 + κ) * (n21_p x * cexp (π * I * (2 * a - 1) / x) * (1 + δ2)),
      I * n33_P x * cexp (-(π * I * a)) * (n21_J x δ (a / z9_b x) - n29_FI δ x (a / z9_b x)) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k, ?_,
      hη.trans hηm, ?_, ?_⟩
    · rw [hF]
      linear_combination (1 + δ1) * hGe +
        (1 + n21_p x * cexp (π * I * (2 * a - 1) / x) * (1 + δ2)) * hKe
    · exact (n77_p9_del_comb hC2' he1 hn.le hκ hk1 hpT' hδ2').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le)
    · exact n77_p9_gev_mono hB3.le (norm_nonneg _) (by positivity) (le_max_left _ _)
        (le_max_left _ _) hR
  · -- the form with `J`, `T_ker` exponentially small
    push Not at hreg
    obtain ⟨ha11, h23⟩ := hreg
    have hR := hJ a x hxi ht4' hεxe
      (Or.inl ⟨by linarith, ha.2, by linarith⟩) δ hδ0 hδx K
    refine ⟨η0 + δ1 + η0 * δ1, 0,
      (I * n33_P x * cexp (-(π * I * a)) * n21_J x δ (a / z9_b x) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k) +
        n21_p x * cexp (π * I * (2 * a - 1) / x) *
          (I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)) * (1 + δ2) -
        n77_mm_Tker a x, ?_, hη.trans hηm, by simp only [norm_zero]; positivity, ?_⟩
    · rw [hF]
      linear_combination (1 + δ1) * hGe
    · have hKle := n77_p9_K_le h0a h1a hx0 hxi hxr hx4 hC2' hI'
      rw [← hA5d] at hKle
      have hrk := n77_p9_rk_le (a1 := 11 / 100) (by norm_num) ha11.le h1a n77_p9_Rk011
        hε0.le hε0x (by linarith)
      rw [← hs0d, show s0 * n77_p9_Rk (11 / 100) = -c1 by rw [hc1d]; ring] at hrk
      have hexp : Real.exp (n77_p9_rk a (arg x) / (2 * π * ‖x‖)) ≤ Real.exp (-(c' / ‖x‖)) := by
        apply Real.exp_le_exp.2
        have : -(c' / ‖x‖) = (-c1) / (2 * π * ‖x‖) := by rw [hc'd]; field_simp
        rw [this]
        exact div_le_div_of_nonneg_right hrk (by positivity)
      have hKs : ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)‖ ≤
          A6 * K ! * (B5 * ‖n62_s_t x‖) ^ K := by
        refine hKle.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_)
        have := n77_p9_exp_gev hA5 hc' hn K
        rw [htn, hA6d, hB5d]; exact this
      have hk2 : ‖κ‖ ≤ 1 / 2 := hκ.trans (n77_p9_half hC2' hn.le hxC)
      have hTk := n77_p9_Tk_le hKe hk2
      have hpT1 : ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ ≤ 1 := by
        rw [hpT]; exact Real.exp_le_one_iff.2 (by
          have : 0 ≤ Real.sin (arg x) := hs0.le.trans hs
          have : 0 ≤ 1 - a := by linarith
          have : 0 ≤ 2 * π * (1 - a) * Real.sin (arg x) / ‖x‖ := by positivity
          linarith)
      exact (n77_p9_R_comb hR hpT1 hδ2' hKs hTk).trans
        (n77_p9_gev_sum K hA4.le hA6 hB4.le hB5 (norm_nonneg _))

lemma n77_p9_R_combA {X S Y δ2 : ℂ} {G1 G2 : ℝ} (h1 : ‖X - S‖ ≤ G1) (hd : ‖δ2‖ ≤ 2)
    (hY : ‖Y‖ ≤ G2) : ‖(X - S) + Y * (1 + δ2)‖ ≤ G1 + 3 * G2 := by
  have h2 : ‖1 + δ2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h3 : ‖Y * (1 + δ2)‖ ≤ G2 * 3 := by
    rw [norm_mul]; exact mul_le_mul hY h2 (norm_nonneg _) ((norm_nonneg _).trans hY)
  have := norm_add_le (X - S) (Y * (1 + δ2))
  linarith

lemma n77_p9_R_combB {X S K2 pT δ2 : ℂ} {G1 G2 : ℝ} (h1 : ‖X - S‖ ≤ G1) (hp : ‖pT‖ ≤ 1)
    (hd : ‖δ2‖ ≤ 2) (hK : ‖K2‖ ≤ G2) : ‖(X - S) + K2 * (1 + pT * (1 + δ2))‖ ≤ G1 + 4 * G2 := by
  have h2 : ‖1 + δ2‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h3 : ‖pT * (1 + δ2)‖ ≤ 1 * 3 := by
    rw [norm_mul]; exact mul_le_mul hp h2 (norm_nonneg _) (by norm_num)
  have h4 : ‖1 + pT * (1 + δ2)‖ ≤ 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h5 : ‖K2 * (1 + pT * (1 + δ2))‖ ≤ G2 * 4 := by
    rw [norm_mul]; exact mul_le_mul hK h4 (norm_nonneg _) ((norm_nonneg _).trans hK)
  have := norm_add_le (X - S) (K2 * (1 + pT * (1 + δ2)))
  linarith

/-- `|pT| ≤ 1` for `a ≤ 1`. -/
lemma n77_p9_pT_le_one {x : ℂ} {a : ℝ} (hn : 0 < ‖x‖) (hs : 0 ≤ Real.sin (arg x)) (ha : a ≤ 1)
    (hpT : ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
      Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖))) :
    ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ ≤ 1 := by
  have hpi := Real.pi_pos
  rw [hpT]
  apply Real.exp_le_one_iff.2
  have : 0 ≤ 1 - a := by linarith
  have : 0 ≤ 2 * π * (1 - a) * Real.sin (arg x) / ‖x‖ := by positivity
  linarith

lemma n77_p9_pTK_gev {Y : ℂ} {C C' c s0 y sn : ℝ} {K : ℕ} (hCC : C ≤ C') (hC' : 0 ≤ C')
    (hc : 0 < c) (hs0 : 0 < s0) (hy : 0 < y) (hs : s0 ≤ sn)
    (h : ‖Y‖ ≤ C * Real.exp (-(c * sn / y))) :
    ‖Y‖ ≤ C' * K ! * (1 / (2 * π * (c * s0)) * (2 * π * y)) ^ K := by
  have hexp : Real.exp (-(c * sn / y)) ≤ Real.exp (-(c * s0 / y)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hc.le) hy.le))
  have hg := n77_p9_exp_gev0 (mul_pos hc hs0) hy K
  have h1 : C * Real.exp (-(c * sn / y)) ≤ C' * Real.exp (-(c * sn / y)) :=
    mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le
  have h2 : C' * Real.exp (-(c * sn / y)) ≤ C' * Real.exp (-(c * s0 / y)) :=
    mul_le_mul_of_nonneg_left hexp hC'
  have h3 : C' * Real.exp (-(c * s0 / y)) ≤
      C' * (K ! * (1 / (2 * π * (c * s0)) * (2 * π * y)) ^ K) :=
    mul_le_mul_of_nonneg_left hg hC'
  rw [mul_assoc]
  linarith

lemma n77_p9_gev_sum2 {A A' Am B B' Bm t c : ℝ} (K : ℕ) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (hBm : B ≤ Bm) (hB'm : B' ≤ Bm) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hAm : A + c * A' ≤ Am) :
    A * K ! * (B * t) ^ K + c * (A' * K ! * (B' * t) ^ K) ≤ Am * K ! * (Bm * t) ^ K := by
  have hf : (0 : ℝ) ≤ K ! := by positivity
  have h1 : (B * t) ^ K ≤ (Bm * t) ^ K :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hBm ht) K
  have h2 : (B' * t) ^ K ≤ (Bm * t) ^ K :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hB'm ht) K
  have hM : (0 : ℝ) ≤ K ! * (Bm * t) ^ K := mul_nonneg hf ((by positivity : (0 : ℝ) ≤ _).trans h1)
  calc _ ≤ A * K ! * (Bm * t) ^ K + c * (A' * K ! * (Bm * t) ^ K) := by gcongr
    _ = (A + c * A') * (K ! * (Bm * t) ^ K) := by ring
    _ ≤ Am * (K ! * (Bm * t) ^ K) := mul_le_mul_of_nonneg_right hAm hM
    _ = _ := by ring

/-- **v279 Corollary 147 (2)** (the law up to `z = 1` on `[a₁, 1] × [ε₀, ε_max]`, `a₁ > a_c`;
`R_k(a₁) < 0` is `a₁ > a_c` by `n77_p9_thm313_3`). -/
theorem n77_p9_cor147_2 {a1 ε0 εm : ℝ} (ha1 : 0 < a1) (ha11 : a1 < 1) (hRk : n77_p9_Rk a1 < 0)
    (hε0 : 0 < ε0) (hε0m : ε0 ≤ εm) (hεm : εm < π / 2) :
    ∃ C A B x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc a1 1, ∀ x : ℂ, x ≠ 0 → ε0 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₀ → ∀ K : ℕ, ∃ η R : ℂ,
        n21_F (qOf x) (cexp (2 * π * I * a)) = n77_kk_Tgrow a (n77_p9_W0 a) x * (1 + η) +
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨a1', ha1'd⟩ : ∃ a, a = min a1 (16 / 100) := ⟨_, rfl⟩
  have ha1'0 : 0 < a1' := ha1'd ▸ lt_min ha1 (by norm_num)
  have ha1'1 : a1' ≤ 16 / 100 := ha1'd ▸ min_le_right _ _
  have ha1'2 : a1' ≤ a1 := ha1'd ▸ min_le_left _ _
  obtain ⟨εe, hεed⟩ : ∃ εe, εe = max εm (π / 3) := ⟨_, rfl⟩
  have hεe1 : π / 3 ≤ εe := hεed ▸ le_max_right _ _
  have hεe2 : εe < π / 2 := hεed ▸ max_lt hεm (by linarith)
  have hεme : εm ≤ εe := hεed ▸ le_max_left _ _
  obtain ⟨C1, y1, hy1, h314⟩ := n77_p9_thm314 ha1 hεe1 hεe2
  obtain ⟨C2, y2, hy2, h313⟩ := n77_p9_thm313_1u ha1'0 ha1'1
    (by norm_num : (16 / 100 : ℝ) < 1) (by linarith) hεe2
  obtain ⟨C3, c3, x3, hc3, hx3, h3iii⟩ := n77_p9_thm313_3iii ha1 ha11 hε0
    (hε0m.trans hεme) hεe2
  obtain ⟨A3, B3, t3, hA3, hB3, ht3, hJI⟩ := n77_p9_gevJI hεe2
  obtain ⟨A4, B4, t4, hA4, hB4, ht4, hJ⟩ := n77_p9_gevJ hεe2
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = (π / 2 - εe / 2) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδd]; linarith
  have hδlt : δ < π / 2 - εe / 2 := by rw [hδd]; linarith
  obtain ⟨s0, hs0d⟩ : ∃ s0, s0 = Real.sin ε0 := ⟨_, rfl⟩
  have hs0 : 0 < s0 := hs0d ▸ Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  obtain ⟨C1', hC1'd⟩ : ∃ C, C = max C1 0 := ⟨_, rfl⟩
  obtain ⟨C2', hC2'd⟩ : ∃ C, C = max C2 0 := ⟨_, rfl⟩
  obtain ⟨C3', hC3'd⟩ : ∃ C, C = max C3 0 := ⟨_, rfl⟩
  have hC1' : 0 ≤ C1' := hC1'd ▸ le_max_right _ _
  have hC2' : 0 ≤ C2' := hC2'd ▸ le_max_right _ _
  have hC3' : 0 ≤ C3' := hC3'd ▸ le_max_right _ _
  have hC22 : C2 ≤ C2' := hC2'd ▸ le_max_left _ _
  have hC33 : C3 ≤ C3' := hC3'd ▸ le_max_left _ _
  obtain ⟨c1, hc1d⟩ : ∃ c, c = -(s0 * n77_p9_Rk a1) := ⟨_, rfl⟩
  have hc1 : 0 < c1 := by rw [hc1d]; nlinarith [hRk]
  obtain ⟨c', hc'd⟩ : ∃ c, c = c1 / (2 * π) := ⟨_, rfl⟩
  have hc' : 0 < c' := hc'd ▸ by positivity
  obtain ⟨A5, hA5d⟩ : ∃ A, A = Real.exp (π / 12) * (1 + C2') * 2 / Real.sqrt 2 := ⟨_, rfl⟩
  have hA5 : 0 ≤ A5 := hA5d ▸ by positivity
  obtain ⟨A6, hA6d⟩ : ∃ A, A = A5 * (1 + 2 / c') := ⟨_, rfl⟩
  have hA6 : 0 ≤ A6 := hA6d ▸ by positivity
  obtain ⟨B5, hB5d⟩ : ∃ B, B = 1 / (π * c') := ⟨_, rfl⟩
  have hB5 : 0 ≤ B5 := hB5d ▸ by positivity
  obtain ⟨B6, hB6d⟩ : ∃ B, B = 1 / (2 * π * (c3 * s0)) := ⟨_, rfl⟩
  have hB6 : 0 ≤ B6 := hB6d ▸ by positivity
  obtain ⟨e0, he0d⟩ : ∃ e, e = 2 / (π * s0) := ⟨_, rfl⟩
  have he0 : 0 ≤ e0 := he0d ▸ by positivity
  obtain ⟨x₀, hx₀d⟩ : ∃ x₀ : ℝ, x₀ = min (min (min y1 y2) (min x3 (t3 / (2 * π))))
      (min (min (t4 / (2 * π)) (1 / 4)) s0) := ⟨_, rfl⟩
  have hx₀ : 0 < x₀ := by
    rw [hx₀d]
    exact lt_min (lt_min (lt_min hy1 hy2) (lt_min hx3 (by positivity)))
      (lt_min (lt_min (by positivity) (by norm_num)) hs0)
  obtain ⟨Bm, hBmd⟩ : ∃ B, B = max B3 (max B4 (max B5 B6)) := ⟨_, rfl⟩
  have hB3m : B3 ≤ Bm := hBmd ▸ le_max_left _ _
  have hB4m : B4 ≤ Bm := hBmd ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hB5m : B5 ≤ Bm := hBmd ▸ ((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  have hB6m : B6 ≤ Bm := hBmd ▸ ((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  refine ⟨C1' + e0 + C1' * e0, max (A4 + 3 * C3') (A3 + 4 * A6), Bm, x₀, hx₀, ?_⟩
  intro a ha x hx0 hε0x hεx hxx K
  obtain ⟨hxi, hxr, hn, hs, -, hab⟩ := n77_p9_pt_facts hε0 hεm hx0 hε0x hεx
  rw [← hs0d] at hs
  obtain ⟨hxy1, hxy2, hxx3, hxt3, hxt4, hx4, hxs0⟩ := n77_p9_min6 (hx₀d ▸ hxx)
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have ht3' : ‖n62_s_t x‖ ≤ t3 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxt3; linarith
  have ht4' : ‖n62_s_t x‖ ≤ t4 := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxt4; linarith
  have h0a : 0 < a := lt_of_lt_of_le ha1 ha.1
  have h0x : 0 ≤ arg x := by linarith
  have hεxe : arg x ≤ εe := hεx.trans hεme
  have hδx : δ < π / 2 - arg x / 2 := by linarith
  have hsmall : ‖x‖ ≤ Real.sin (arg x) := hxs0.trans hs
  have hsx0 : 0 ≤ Real.sin (arg x) := hs0.le.trans hs
  obtain ⟨δ1, δ2, hF, hδ1, hδ2, hpT⟩ :=
    n77_p9_P358 hxi ha.2 hsmall hδ0 (by rw [hab]; exact hδx)
  have hE1 := (n77_p9_small_facts2 (a := 0) hn hs0 hs (by norm_num)).1
  rw [← he0d] at hE1
  have hδ1' : ‖δ1‖ ≤ e0 * ‖x‖ := hδ1.trans hE1
  have hδ2' : ‖δ2‖ ≤ 2 := by
    have : Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ π * Real.sin (arg x) / ‖x‖ := by positivity
      linarith)
    linarith
  have hpT1 := n77_p9_pT_le_one hn hsx0 ha.2 hpT
  -- `G = T_grow(1 + η₀)`
  obtain ⟨-, hG⟩ := h314 a ha x hx0 h0x hεxe hxy1 δ hδ0 hδlt
  obtain ⟨η0, hGe, hη0⟩ := n77_p9_eta_of (mul_nonneg hC1' hn.le)
    (hG.trans (by gcongr; exact hC1'd ▸ le_max_left _ _))
  have hup : ∀ u, n21_I x δ u = n29_FI δ x u := fun u ↦ (n77_p9_up_eq hxi δ u).1
  simp only [hup, (n77_p9_up_eq hxi δ 0).2] at hF
  have hη := n77_p9_eta_comb hC1' he0 hn.le hx1 hη0 hδ1'
  by_cases hreg : 15 / 100 ≤ a ∨ (10 / 100 ≤ a ∧ arg x ≤ 70 * π / 180)
  · -- the form with `J`; `pTK` exponentially small (Theorem 313 (3)(iii))
    have hR := hJ a x hxi ht4' hεxe
      (by rcases hreg with h | h
          · exact Or.inr ⟨h, ha.2⟩
          · rcases le_or_gt a (16 / 100) with h' | h'
            · exact Or.inl ⟨h.1, h', h.2⟩
            · exact Or.inr ⟨by linarith, ha.2⟩) δ hδ0 hδx K
    refine ⟨η0 + δ1 + η0 * δ1,
      (I * n33_P x * cexp (-(π * I * a)) * n21_J x δ (a / z9_b x) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k) +
        n21_p x * cexp (π * I * (2 * a - 1) / x) *
          (I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)) * (1 + δ2),
      ?_, hη, ?_⟩
    · rw [hF]
      linear_combination (1 + δ1) * hGe
    · have hpTK := h3iii a ha x hx0 hε0x hεxe hxx3 δ hδ0 hδlt
      have hY := n77_p9_pTK_gev (K := K) hC33 hC3' hc3 hs0 hn hs hpTK
      rw [← htn, ← hB6d] at hY
      exact (n77_p9_R_combA hR hδ2' hY).trans (n77_p9_gev_sum2 K hA4.le hC3' hB4.le hB6 hB4m hB6m
        (norm_nonneg _) (by norm_num) (le_max_left _ _))
  · -- the form with `J − I`; `K` exponentially small since `a ≥ a₁ > a_c`
    push Not at hreg
    obtain ⟨ha15, hreg2⟩ := hreg
    have h1a : a < 1 := by linarith
    have hR := hJI a x hxi ht3' hεxe
      (by rcases lt_or_ge a (10 / 100) with h | h
          · exact Or.inl ⟨h0a, by linarith⟩
          · exact Or.inr ⟨h0a, by linarith, by linarith [hreg2 h]⟩) δ hδ0 hδx K
    simp only [hup] at hR
    refine ⟨η0 + δ1 + η0 * δ1,
      (I * n33_P x * cexp (-(π * I * a)) * (n21_J x δ (a / z9_b x) - n29_FI δ x (a / z9_b x)) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k) +
        (I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)) *
          (1 + n21_p x * cexp (π * I * (2 * a - 1) / x) * (1 + δ2)), ?_, hη, ?_⟩
    · rw [hF]
      linear_combination (1 + δ1) * hGe
    · have ha'' : a ∈ Icc a1' (16 / 100) := ⟨ha1'2.trans ha.1, by linarith⟩
      have hI := h313 a ha'' x hx0 hxy2 h0x hεxe δ hδ0 hδlt
      have hI' : ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
          C2' * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ := hI.trans (by gcongr)
      have hKle := n77_p9_K_le h0a h1a hx0 hxi hxr hx4 hC2' hI'
      rw [← hA5d] at hKle
      have hrk := n77_p9_rk_le ha1 ha.1 h1a hRk hε0.le hε0x (by linarith)
      rw [← hs0d, show s0 * n77_p9_Rk a1 = -c1 by rw [hc1d]; ring] at hrk
      have hexp : Real.exp (n77_p9_rk a (arg x) / (2 * π * ‖x‖)) ≤ Real.exp (-(c' / ‖x‖)) := by
        apply Real.exp_le_exp.2
        have : -(c' / ‖x‖) = (-c1) / (2 * π * ‖x‖) := by rw [hc'd]; field_simp
        rw [this]
        exact div_le_div_of_nonneg_right hrk (by positivity)
      have hKs : ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)‖ ≤
          A6 * K ! * (B5 * ‖n62_s_t x‖) ^ K := by
        refine hKle.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_)
        have := n77_p9_exp_gev hA5 hc' hn K
        rw [htn, hA6d, hB5d]; exact this
      exact (n77_p9_R_combB hR hpT1 hδ2' hKs).trans (n77_p9_gev_sum2 K hA3.le hA6 hB3.le hB5
        hB3m hB5m (norm_nonneg _) (by norm_num) (le_max_right _ _))

end MockTheta.N77
