module

public import MockTheta.N77AD6Xi
public import QSeries.Modular.RogersRamanujanWronskian
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): `𝒞₁`, `𝒞₂` are holomorphic and `ξ_{1/2}𝒞̂ⱼ = ±3g`

* `n77_ad6_differentiableOn_C1`, `n77_ad6_differentiableOn_C2`: `𝒞₁(q)`, `𝒞₂(q)` are
  holomorphic on the unit disc (the `n`-th term is `O(R^{n(n−1)/2})` on `|q| ≤ R < 1`);
* `n77_ad6_xi_C1hat`, `n77_ad6_xi_C2hat`: with `F_x`, `F_y` the derivatives of `𝒞̂ⱼ` along
  `τ + t`, `τ + it` at `t = 0`: `2i√y·conj(½(F_x + iF_y)) = 3g(τ)` for `𝒞̂₁ = (𝒞₁ − 1) + ½𝓡_D`
  and `= −3g(τ)` for `𝒞̂₂ = (𝒞₂ − 1) − ½𝓡_D`; that is `ξ_{1/2}𝒞̂₁ = 3g`, `ξ_{1/2}𝒞̂₂ = −3g`.
-/

@[expose] public section

open Filter Topology Complex Real Set Metric
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Modular QSeries.Analytic

lemma n77_ad6_choose_two (n : ℕ) : n ≤ n.choose 2 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega

lemma n77_ad6_pow_choose_le {R : ℝ} (hR0 : 0 < R) (hR : R < 1) (n : ℕ) :
    R ^ n.choose 2 ≤ R ^ n / R := by
  rw [le_div_iff₀ hR0, ← pow_succ]
  exact pow_le_pow_of_le_one hR0.le hR.le (n77_ad6_choose_two n)

lemma n77_ad6_poch_upper {q a b : ℂ} (hq : ‖q‖ < 1) {R : ℝ} (hqR : ‖q‖ ≤ R) (hR : R < 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ ‖q‖) (n : ℕ) :
    ‖(a; b)_n‖ ≤ rexp (1 / (1 - R)) := by
  have hb1 : ‖b‖ < 1 := hb.trans_lt hq
  refine (norm_qPochhammer_le a hb1 n).trans (Real.exp_le_exp.2 ?_)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [norm_nonneg a]

lemma n77_ad6_poch_lower {q a : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) (hqR : ‖q‖ ≤ R)
    (ha : ‖a‖ ≤ ‖q ^ 3‖) (n : ℕ) :
    qPochhammerInf (R ^ 3) (R ^ 3) ≤ ‖(a; q ^ 3)_n‖ := by
  have hR3 : R ^ 3 < 1 := pow_lt_one₀ hR0 hR (by norm_num)
  have hq3 : ‖q ^ 3‖ ≤ R ^ 3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg q) hqR 3
  exact (qPochhammerInf_le_qPochhammer_real (by positivity) hR3 n).trans
    ((qPochhammer_real_anti (norm_nonneg _) hq3 hR3.le n).trans
      (norm_qPochhammer_ge_of_norm_le (hq3.trans_lt hR3) ha n))

lemma n77_ad6_poch_ne {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q ^ 3‖) (n : ℕ) :
    (a; q ^ 3)_n ≠ 0 := by
  have h := n77_ad6_poch_lower (norm_nonneg q) hq le_rfl ha n
  have h3 := qPochhammerInf_real_pos (R := ‖q‖ ^ 3) (by positivity)
    (pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  intro h0; rw [h0, norm_zero] at h; linarith

/-- A series `Σ q^{n(n−1)/2}Aₙ(q)/Bₙ(q)` with `Aₙ`, `Bₙ` products of finite `q`-Pochhammer
symbols as in `𝒞₁`, `𝒞₂` is holomorphic on the unit disc. -/
lemma n77_ad6_diffOn_choose (f : ℕ → ℂ → ℂ)
    (hf : ∀ n : ℕ, ∀ w : ℂ, ‖w‖ < 1 → DifferentiableAt ℂ (f n) w)
    (hb : ∀ R : ℝ, 0 < R → R < 1 → ∃ K : ℝ, ∀ n : ℕ, ∀ w : ℂ, ‖w‖ < R →
      ‖f n w‖ ≤ K * R ^ n.choose 2) :
    DifferentiableOn ℂ (fun w ↦ ∑' n, f n w) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set R := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by positivity
  have hR : R < 1 := by simp only [R]; linarith
  have hzR : ‖z‖ < R := by simp only [R]; linarith
  obtain ⟨K, hK⟩ := hb R hR0 hR
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0 0 (by simpa using hR0))
    simpa using this
  have hd : DifferentiableOn ℂ (fun w ↦ ∑' n, f n w) (ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (((summable_geometric_of_lt_one hR0.le hR).div_const R).mul_left K)
      (fun n w hw ↦ (hf n w ((mem_ball_zero_iff.1 hw).trans hR)).differentiableWithinAt)
      isOpen_ball fun n w hw ↦ (hK n w (mem_ball_zero_iff.1 hw)).trans ?_
    exact mul_le_mul_of_nonneg_left (n77_ad6_pow_choose_le hR0 hR n) hK0
  exact (hd z (mem_ball_zero_iff.2 hzR)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR)))

theorem n77_ad6_differentiableOn_C1 : DifferentiableOn ℂ n77_ad1_C1 (ball 0 1) := by
  have := n77_ad6_diffOn_choose (fun n q ↦ q ^ n.choose 2 * (-q; q)_n ^ 2 / (-q ^ 3; q ^ 3)_n)
    (fun n w hw ↦ by
      refine DifferentiableAt.div ?_ ?_ (n77_ad6_poch_ne hw (by simp) n)
      · unfold qPochhammer; fun_prop
      · unfold qPochhammer; fun_prop)
    (fun R hR0 hR ↦ ⟨rexp (1 / (1 - R)) ^ 2 / qPochhammerInf (R ^ 3) (R ^ 3), fun n w hw ↦ by
      have hw1 : ‖w‖ < 1 := hw.trans hR
      have hP := qPochhammerInf_real_pos (R := R ^ 3) (by positivity)
        (pow_lt_one₀ hR0.le hR (by norm_num))
      have hlow := n77_ad6_poch_lower hR0.le hR hw.le (a := -w ^ 3) (by simp) n
      have hup := n77_ad6_poch_upper hw1 hw.le hR (a := -w) (b := w) (by simpa using hw1.le)
        le_rfl n
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      calc ‖w‖ ^ n.choose 2 * ‖(-w; w)_n‖ ^ 2 / ‖(-w ^ 3; w ^ 3)_n‖
          ≤ R ^ n.choose 2 * rexp (1 / (1 - R)) ^ 2 / qPochhammerInf (R ^ 3) (R ^ 3) := by
            gcongr
      _ = _ := by ring⟩)
  refine this.congr fun w _ ↦ ?_
  rfl

theorem n77_ad6_differentiableOn_C2 : DifferentiableOn ℂ n77_ad1_C2 (ball 0 1) := by
  have := n77_ad6_diffOn_choose (fun n q ↦ q ^ n.choose 2 * (q ^ 2; q ^ 2)_n / (q ^ 3; q ^ 3)_n)
    (fun n w hw ↦ by
      refine DifferentiableAt.div ?_ ?_ (n77_ad6_poch_ne hw le_rfl n)
      · unfold qPochhammer; fun_prop
      · unfold qPochhammer; fun_prop)
    (fun R hR0 hR ↦ ⟨rexp (1 / (1 - R)) / qPochhammerInf (R ^ 3) (R ^ 3), fun n w hw ↦ by
      have hw1 : ‖w‖ < 1 := hw.trans hR
      have hP := qPochhammerInf_real_pos (R := R ^ 3) (by positivity)
        (pow_lt_one₀ hR0.le hR (by norm_num))
      have hlow := n77_ad6_poch_lower hR0.le hR hw.le (a := w ^ 3) le_rfl n
      have hw2 : ‖w ^ 2‖ ≤ ‖w‖ := by
        rw [norm_pow, sq]; exact mul_le_of_le_one_left (norm_nonneg _) hw1.le
      have hup := n77_ad6_poch_upper hw1 hw.le hR (a := w ^ 2) (b := w ^ 2)
        (hw2.trans hw1.le) hw2 n
      rw [norm_div, norm_mul, norm_pow]
      calc ‖w‖ ^ n.choose 2 * ‖(w ^ 2; w ^ 2)_n‖ / ‖(w ^ 3; w ^ 3)_n‖
          ≤ R ^ n.choose 2 * rexp (1 / (1 - R)) / qPochhammerInf (R ^ 3) (R ^ 3) := by
            gcongr
      _ = _ := by ring⟩)
  refine this.congr fun w _ ↦ ?_
  rfl

/-- A complex derivative gives the derivative along `τ + tv`. -/
lemma n77_ad6_dir {F : ℂ → ℂ} {τ h : ℂ} (hF : HasDerivAt F h τ) (v : ℂ) :
    HasDerivAt (fun t : ℝ ↦ F (τ + t * v)) (h * v) 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ τ + (t : ℂ) * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add τ
  have hF' : HasDerivAt F h (τ + ((0 : ℝ) : ℂ) * v) := by simpa using hF
  exact hF'.comp (0 : ℝ) hg

/-- The directional derivatives of `τ ↦ f(e^{2πiτ})` for `f` holomorphic on the disc. -/
lemma n77_ad6_hol_dirs {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {τ : ℂ}
    (hτ : 0 < τ.im) : ∃ h : ℂ,
      HasDerivAt (fun t : ℝ ↦ f (cexp (2 * π * I * (τ + t)))) h 0 ∧
      HasDerivAt (fun t : ℝ ↦ f (cexp (2 * π * I * (τ + t * I)))) (I * h) 0 := by
  have hq : qOf τ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_qOf_lt_one hτ)
  have hF : HasDerivAt (fun w ↦ f (qOf w)) (deriv f (qOf τ) * (2 * π * I * qOf τ)) τ :=
    ((hf.differentiableAt (isOpen_ball.mem_nhds hq)).hasDerivAt).comp τ (hasDerivAt_qOf τ)
  refine ⟨deriv f (qOf τ) * (2 * π * I * qOf τ), ?_, ?_⟩
  · have := n77_ad6_dir hF 1
    simpa [qOf] using this
  · have := n77_ad6_dir hF I
    rw [mul_comm I]
    simpa [qOf] using this

/-- `ξ` for `(𝒞ⱼ − 1) + s·𝓡_D`, `s = ±½`: `2i√y·conj(½(F_x + iF_y)) = 6s·g`. -/
lemma n77_ad6_xi_gen {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (s : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) : ∃ Fx Fy : ℂ,
      HasDerivAt (fun t : ℝ ↦ f (cexp (2 * π * I * (τ + t))) - 1 + s * n77_ad2_RD (τ + t)) Fx 0 ∧
      HasDerivAt (fun t : ℝ ↦ f (cexp (2 * π * I * (τ + t * I))) - 1 +
        s * n77_ad2_RD (τ + t * I)) Fy 0 ∧
      2 * I * ((√τ.im : ℝ) : ℂ) * (starRingEnd ℂ) ((Fx + I * Fy) / 2) =
        6 * s * n77_ad2_g τ := by
  obtain ⟨h, hx, hy⟩ := n77_ad6_hol_dirs hf hτ
  obtain ⟨Rx, Ry, hRx, hRy, hR⟩ := n77_ad6_xi_RD hτ
  refine ⟨h + s * Rx, I * h + s * Ry, (hx.sub_const 1).add (hRx.const_mul _),
    (hy.sub_const 1).add (hRy.const_mul _), ?_⟩
  have e : (h + s * Rx + I * (I * h + s * Ry)) / 2 = (s : ℂ) * ((Rx + I * Ry) / 2) := by
    ring_nf; rw [I_sq]; ring
  rw [e, map_mul, Complex.conj_ofReal]
  linear_combination (s : ℂ) * hR

/-- **`ξ_{1/2}𝒞̂₁ = 3g`**: with `F_x`, `F_y` the derivatives of `𝒞̂₁` along `τ + t`, `τ + it`
at `t = 0`, `2i√y·conj(½(F_x + iF_y)) = 3g(τ)`. -/
theorem n77_ad6_xi_C1hat {τ : ℂ} (hτ : 0 < τ.im) : ∃ Fx Fy : ℂ,
    HasDerivAt (fun t : ℝ ↦ n77_ad3_C1hat (τ + t)) Fx 0 ∧
    HasDerivAt (fun t : ℝ ↦ n77_ad3_C1hat (τ + t * I)) Fy 0 ∧
    2 * I * ((√τ.im : ℝ) : ℂ) * (starRingEnd ℂ) ((Fx + I * Fy) / 2) = 3 * n77_ad2_g τ := by
  obtain ⟨Fx, Fy, h1, h2, h3⟩ := n77_ad6_xi_gen n77_ad6_differentiableOn_C1 (1 / 2) hτ
  refine ⟨Fx, Fy, ?_, ?_, ?_⟩
  · convert h1 using 2 with t; rw [n77_ad3_C1hat]; push_cast; ring
  · convert h2 using 2 with t; rw [n77_ad3_C1hat]; push_cast; ring
  · rw [h3]; push_cast; ring

/-- **`ξ_{1/2}𝒞̂₂ = −3g`**. -/
theorem n77_ad6_xi_C2hat {τ : ℂ} (hτ : 0 < τ.im) : ∃ Fx Fy : ℂ,
    HasDerivAt (fun t : ℝ ↦ n77_ad3_C2hat (τ + t)) Fx 0 ∧
    HasDerivAt (fun t : ℝ ↦ n77_ad3_C2hat (τ + t * I)) Fy 0 ∧
    2 * I * ((√τ.im : ℝ) : ℂ) * (starRingEnd ℂ) ((Fx + I * Fy) / 2) = -3 * n77_ad2_g τ := by
  obtain ⟨Fx, Fy, h1, h2, h3⟩ := n77_ad6_xi_gen n77_ad6_differentiableOn_C2 (-1 / 2) hτ
  refine ⟨Fx, Fy, ?_, ?_, ?_⟩
  · convert h1 using 2 with t; rw [n77_ad3_C2hat]; push_cast; ring
  · convert h2 using 2 with t; rw [n77_ad3_C2hat]; push_cast; ring
  · rw [h3]; push_cast; ring

end MockTheta.N77
