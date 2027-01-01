module

public import MockTheta.N63GCoef
import Mathlib.Tactic

/-!
# v248 Theorem 271, Step 1 at complex `x` and with the factor `e^{rw}`

Notation of `N63GLocal`: `Λ(w) = fadInt x w (1/2)`, `V₀ = N51.n51_dV 0` (`−w²/2 + Li₂(−e^w)`),
the amplitudes `a_m = n63_g_amp N m`, `t = −2πix`, now for complex `x` with `|arg x| ≤ 60°`
(the sector of v16 Lemma S, `n63_f_lemmaS`).

* `n68_amp r N m w₀ v = e^{r(v − w₀)}·a_m(v)`: the amplitude of the integrals `I(rb + a′/b)` of
  v248 §2 divided by `e^{rw₀}` (`r = 0`: the integrals `I(a′/b)`, `r = 1`: the `e^w`-integrals);
* `n68_cint r N w k`: Lemma P337's `c_k` (`QSeries.Analytic.lao_coeff`) at the Taylor data of
  `V₀` and of `n68_amp r N m w` at `w`, i.e. `c_k^{int}(W; r)` at `w = Log W`;
  `n68_cint_zero`, `n68_cint_one`: it is `n63_g_cint` for `r = 0` and `n63_g_cint1` for `r = 1`;
  `n68_cint_rotate`: the Taylor data along a direction `d ≠ 0` give the same coefficients;
* `n68_local`: **(L2_N) and the Taylor bounds near a saddle `w₀` with `|Im w₀| < π`**, along a
  unit direction `d`, uniformly for complex `x` with `0 < |x| ≤ x₁`, `|arg x| ≤ 60°`:
  `|e^{r(w − w₀)}e^{−Λ(w)} − e^{Li₂(−e^w)/t}Σ_{m<N} n68_amp r N m w₀ w·t^m|
  ≤ C|t|^N·|e^{Li₂(−e^w)/t}|` near `w₀` (from Lemma S with `K = N + 1`), with the Taylor
  polynomials of `V₀` (order `2N + 1`) and of the amplitudes (order `2N − 1`).
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.N49 MockTheta.N51 MockTheta.N63

/-- The amplitude `e^{r(v − w₀)}·a_m(v)`. -/
def n68_amp (r : ℂ) (N m : ℕ) (w₀ v : ℂ) : ℂ := cexp (r * (v - w₀)) * n63_g_amp N m v

/-- **The coefficient `c_k^{int}(W; r)`** at `w = Log W`: Lemma P337's `c_k` at
`A₂ = V₀″(w)`, `A_j = V₀^{(j)}(w)/j!`, `B_{m,l} = (e^{r(v − w)}a_m(v))^{(l)}(w)/l!`. -/
def n68_cint (r : ℂ) (N : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  lao_coeff N (iteratedDeriv 2 (n51_dV 0) w) (fun j ↦ iteratedDeriv j (n51_dV 0) w / (j ! : ℂ))
    (fun m l ↦ iteratedDeriv l (n68_amp r N m w) w / (l ! : ℂ)) k

lemma n68_cint_zero (N : ℕ) (w : ℂ) (k : ℕ) : n68_cint 0 N w k = n63_g_cint N w k := by
  have e : ∀ m, n68_amp 0 N m w = n63_g_amp N m := fun m ↦ by
    funext v; simp [n68_amp]
  simp only [n68_cint, n63_g_cint, e]

lemma n68_cint_one (N : ℕ) (w : ℂ) (k : ℕ) : n68_cint 1 N w k = n63_g_cint1 N w k := by
  have e : ∀ m, n68_amp 1 N m w = fun v ↦ cexp (v - w) * n63_g_amp N m v := fun m ↦ by
    funext v; simp [n68_amp]
  simp only [n68_cint, n63_g_cint1, e]

/-- **Rotation**: the Taylor data along `d ≠ 0` give `n68_cint r N w k`. -/
theorem n68_cint_rotate (r : ℂ) (N : ℕ) (w : ℂ) {d : ℂ} (hd : d ≠ 0) (k : ℕ) :
    lao_coeff N (iteratedDeriv 2 (n51_dV 0) w * d ^ 2)
      (fun j ↦ iteratedDeriv j (n51_dV 0) w * d ^ j / (j ! : ℂ))
      (fun m l ↦ iteratedDeriv l (n68_amp r N m w) w * d ^ l / (l ! : ℂ)) k =
      n68_cint r N w k := by
  have h := n63_g_lao_coeff_rotate N (iteratedDeriv 2 (n51_dV 0) w)
    (fun j ↦ iteratedDeriv j (n51_dV 0) w / (j ! : ℂ))
    (fun m l ↦ iteratedDeriv l (n68_amp r N m w) w / (l ! : ℂ)) hd k
  rw [n68_cint, ← h]
  congr 1
  · funext j; ring
  · funext m l; ring

lemma n68_amp_diff (r : ℂ) (N m : ℕ) (w₀ : ℂ) {w : ℂ} (hw : |w.im| < π) :
    DifferentiableAt ℂ (n68_amp r N m w₀) w :=
  ((differentiableAt_id.sub_const w₀).const_mul r).cexp.mul (n63_g_amp_diff N m hw)

/-- `‖t‖ = 2π‖x‖` for `t = −2πix`. -/
lemma n68_t_norm (x : ℂ) : ‖(-2 * π * I * x : ℂ)‖ = 2 * π * ‖x‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

/-! ### The local data -/

set_option maxHeartbeats 1600000 in
-- three applications of Cauchy's estimates and the expansion of the exponential
/-- **The local data at a saddle in the strip** at complex `x`, `|arg x| ≤ 60°`, with the
amplitude factor `e^{r(w − w₀)}` (v248 Theorem 271, Step 1). -/
theorem n68_local {w₀ : ℂ} (hw₀ : |w₀.im| < π) {N : ℕ} (hN : 1 ≤ N) {d : ℂ} (hd : ‖d‖ = 1)
    (r : ℂ) :
    ∃ ρ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ x₁ > 0, x₁ ≤ 1 / 4 ∧
      (∀ j < 2 * N + 2, ‖iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ)‖ ≤ C) ∧
      (∀ m < N, ∀ l < 2 * N,
        ‖iteratedDeriv l (n68_amp r N m w₀) w₀ * d ^ l / (l ! : ℂ)‖ ≤ C) ∧
      (∀ s : ℝ, |s| ≤ ρ → ‖n51_dV 0 (w₀ + s * d) - ∑ j ∈ Finset.range (2 * N + 2),
        iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ) * (s : ℂ) ^ j‖ ≤
          C * |s| ^ (2 * N + 2)) ∧
      (∀ m < N, ∀ s : ℝ, |s| ≤ ρ → ‖n68_amp r N m w₀ (w₀ + s * d) -
        ∑ l ∈ Finset.range (2 * N),
          iteratedDeriv l (n68_amp r N m w₀) w₀ * d ^ l / (l ! : ℂ) * (s : ℂ) ^ l‖ ≤
          C * |s| ^ (2 * N)) ∧
      (∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → |arg x| ≤ π / 3 → ∀ s : ℝ, |s| ≤ ρ →
        ‖cexp (r * (s * d)) * cexp (-fadInt x (w₀ + s * d) (1 / 2)) -
          cexp (Li2c (-cexp (w₀ + s * d)) / (-2 * π * I * x)) *
            ∑ m ∈ Finset.range N, n68_amp r N m w₀ (w₀ + s * d) * (-2 * π * I * x) ^ m‖ ≤
          C * ‖(-2 * π * I * x : ℂ)‖ ^ N *
            ‖cexp (Li2c (-cexp (w₀ + s * d)) / (-2 * π * I * x))‖) := by
  have hpi := Real.pi_pos
  set ε : ℝ := (π - |w₀.im|) / 2 with hε
  have hε0 : 0 < ε := by simp only [ε]; linarith
  set B := closedBall w₀ ε with hB
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBs : ∀ z ∈ B, |z.im| < π := fun z hz ↦ n63_g_ball_strip hw₀ hz
  -- holomorphy and bounds on the disc
  have hVd : DifferentiableOn ℂ (n51_dV 0) B := fun z hz ↦
    (n63_g_V0_diff (hBs z hz)).differentiableWithinAt
  have hAd : ∀ m, DifferentiableOn ℂ (n68_amp r N m w₀) B := fun m z hz ↦
    (n68_amp_diff r N m w₀ (hBs z hz)).differentiableWithinAt
  obtain ⟨MV, hMV⟩ := hBc.exists_bound_of_continuousOn hVd.continuousOn
  have hAm : ∀ m, ∃ M : ℝ, ∀ z ∈ B, ‖n68_amp r N m w₀ z‖ ≤ M := fun m ↦
    hBc.exists_bound_of_continuousOn (hAd m).continuousOn
  choose MA hMA using hAm
  have hcs : ContinuousOn (fun z ↦ ∑ j ∈ Finset.range N, ‖n63_g_c j z‖) B :=
    continuousOn_finsetSum _ fun j _ ↦ (continuousOn_of_forall_continuousAt fun z hz ↦
      (n63_g_c_diff j (hBs z hz)).continuousAt).norm
  obtain ⟨L, hL⟩ := hBc.exists_bound_of_continuousOn hcs
  have hcL : ∀ z ∈ B, ∀ j < N, ‖n63_g_c j z‖ ≤ L := fun z hz j hj ↦ by
    have h1 := hL z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    exact (Finset.single_le_sum (f := fun j ↦ ‖n63_g_c j z‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.2 hj)).trans h1
  have hL0 : 0 ≤ L := by
    have := hL w₀ (mem_closedBall_self hε0.le)
    exact (norm_nonneg _).trans this
  obtain ⟨CE, hCE0, hCE⟩ := n63_g_exp_ampc N hL0
  obtain ⟨CS, -, hCS⟩ := n63_f_lemmaS (K := N + 1) (by omega) hε0
  set CS' : ℝ := max CS 0
  -- the constants
  set CA : ℝ := ∑ m ∈ Finset.range N, (|MA m| + 1) with hCA
  have hCA1 : ∀ m < N, |MA m| ≤ CA := fun m hm ↦ by
    have := Finset.single_le_sum (f := fun m ↦ |MA m| + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 hm)
    linarith
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ by positivity
  set Rk : ℝ := (min ε 1) with hRk
  set ER : ℝ := Real.exp (‖r‖ * ε) with hER
  have hER1 : 1 ≤ ER := Real.one_le_exp (by positivity)
  set C : ℝ := (2 * |MV| + 2 * CA) / Rk ^ (2 * N + 2) + ER * CE * (1 + CS') with hC
  have hRk0 : 0 < Rk := lt_min hε0 one_pos
  have hRk1 : Rk ≤ 1 := min_le_right _ _
  have hRkε : Rk ≤ ε := min_le_left _ _
  have hC0 : 0 ≤ C := by positivity
  set x₁ : ℝ := min (1 / 4) (1 / (2 * π * (1 + CS'))) with hx₁
  have hx₁0 : 0 < x₁ := lt_min (by norm_num) (by positivity)
  -- Cauchy bounds `M/R^j ≤ M/Rk^(2N+2)` for `j ≤ 2N + 2`
  have hpowR : ∀ j ≤ 2 * N + 2, ∀ M : ℝ, 0 ≤ M → M / ε ^ j ≤ M / Rk ^ (2 * N + 2) := by
    intro j hj M hM
    have h1 : Rk ^ (2 * N + 2) ≤ ε ^ j := by
      calc Rk ^ (2 * N + 2) ≤ Rk ^ j := pow_le_pow_of_le_one hRk0.le hRk1 hj
        _ ≤ ε ^ j := pow_le_pow_left₀ hRk0.le hRkε j
    exact div_le_div_of_nonneg_left hM (by positivity) h1
  have hMV' : ∀ z ∈ B, ‖n51_dV 0 z‖ ≤ |MV| := fun z hz ↦ (hMV z hz).trans (le_abs_self _)
  have hMA' : ∀ m, ∀ z ∈ B, ‖n68_amp r N m w₀ z‖ ≤ |MA m| := fun m z hz ↦
    (hMA m z hz).trans (le_abs_self _)
  have hC1 : (2 * |MV| + 2 * CA) / Rk ^ (2 * N + 2) ≤ C := by
    simp only [C]; have : 0 ≤ ER * CE * (1 + CS') := by positivity
    linarith
  have hfrac : ∀ M : ℝ, 0 ≤ M → M ≤ 2 * |MV| + 2 * CA →
      M / Rk ^ (2 * N + 2) ≤ C := fun M hM hM2 ↦
    (div_le_div_of_nonneg_right hM2 (by positivity)).trans hC1
  refine ⟨ε / 2, by positivity, C, hC0, x₁, hx₁0, min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    refine (n63_g_coef_le hε0 hVd hMV' hd j).trans ?_
    refine (hpowR j hj.le _ (abs_nonneg _)).trans (hfrac _ (abs_nonneg _) ?_)
    linarith [abs_nonneg MV]
  · intro m hm l hl
    refine (n63_g_coef_le hε0 (hAd m) (hMA' m) hd l).trans ?_
    refine (hpowR l (by omega) _ (abs_nonneg _)).trans (hfrac _ (abs_nonneg _) ?_)
    have := hCA1 m hm; linarith [abs_nonneg MV]
  · intro s hs
    refine (n63_g_taylor_dir hε0 hVd hMV' hd (2 * N + 2) hs).trans ?_
    rw [div_pow, ← mul_div_assoc, mul_div_right_comm]
    gcongr
    refine (hpowR _ le_rfl _ (by positivity)).trans (hfrac _ (by positivity) ?_)
    linarith
  · intro m hm s hs
    refine (n63_g_taylor_dir hε0 (hAd m) (hMA' m) hd (2 * N) hs).trans ?_
    rw [div_pow, ← mul_div_assoc, mul_div_right_comm]
    gcongr
    refine (hpowR _ (by omega) _ (by positivity)).trans (hfrac _ (by positivity) ?_)
    have := hCA1 m hm; linarith [abs_nonneg MV]
  · intro x hx0 hxx harg s hs
    set w := w₀ + s * d with hw
    have hsd : ‖(s : ℂ) * d‖ = |s| := by
      rw [norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hwB : w ∈ B := by
      rw [hB, mem_closedBall, dist_eq_norm, hw, add_sub_cancel_left, hsd]
      linarith
    set t : ℂ := -2 * π * I * x with ht
    have htn : ‖t‖ = 2 * π * ‖x‖ := n68_t_norm x
    have ht0 : t ≠ 0 := by
      rw [← norm_pos_iff, htn]; have := norm_pos_iff.2 hx0; positivity
    have hx4 : ‖x‖ ≤ 1 / 4 := hxx.trans (min_le_left _ _)
    have hxS : ‖x‖ ≤ 1 / (2 * π * (1 + CS')) := hxx.trans (min_le_right _ _)
    have htS : ‖t‖ * (1 + CS') ≤ 1 := by
      rw [htn]; rw [le_div_iff₀ (by positivity)] at hxS; linarith
    have hCS'0 : 0 ≤ CS' := le_max_right _ _
    have ht1 : ‖t‖ ≤ 1 := by nlinarith [norm_nonneg t]
    -- Lemma S
    set ρ : ℂ := -fadInt x w (1 / 2) - n63_f_S (N + 1) t w with hρ
    have hρb : ‖ρ‖ ≤ CS' * ‖t‖ ^ (2 * (N + 1) - 1) :=
      (hCS x hx0 hx4 harg w (n63_g_ball_im hwB)).trans (by gcongr; exact le_max_left _ _)
    have hρt : ‖ρ‖ ≤ CS' * ‖t‖ ^ N := hρb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) ht1 (by omega)) hCS'0)
    have hρ1 : ‖ρ‖ ≤ 1 := by
      refine hρt.trans ?_
      have : ‖t‖ ^ N ≤ ‖t‖ := by
        calc ‖t‖ ^ N ≤ ‖t‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) ht1 hN
          _ = ‖t‖ := pow_one _
      nlinarith [norm_nonneg t]
    have hSexp : n63_f_S (N + 1) t w =
        Li2c (-cexp w) / t + n63_g_ser N (fun j ↦ n63_g_c j w) t := by
      rw [n63_f_S, Finset.sum_range_succ', n63_g_coef_zero, n63_f_Li_zero, n63_g_ser, add_comm]
      congr 1
      · simp [div_eq_inv_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [n63_g_c, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ]
        field_simp
    have hΛ : cexp (-fadInt x w (1 / 2)) =
        cexp (Li2c (-cexp w) / t) * cexp (n63_g_ser N (fun j ↦ n63_g_c j w) t + ρ) := by
      rw [← Complex.exp_add]; congr 1; rw [hρ, hSexp]; ring
    have hamp : ∀ m, n68_amp r N m w₀ w = cexp (r * (s * d)) * n63_g_amp N m w := fun m ↦ by
      simp only [n68_amp, hw, add_sub_cancel_left]
    simp only [hamp]
    rw [hΛ]
    have e : ∀ (E A B : ℂ) (S : ℕ → ℂ), E * (A * B) -
        A * ∑ m ∈ Finset.range N, E * S m * t ^ m =
        E * (A * (B - ∑ m ∈ Finset.range N, S m * t ^ m)) := fun E A B S ↦ by
      rw [show ∑ m ∈ Finset.range N, E * S m * t ^ m =
        E * ∑ m ∈ Finset.range N, S m * t ^ m by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring]
      ring
    rw [e, norm_mul, norm_mul]
    have hE := hCE (fun j ↦ n63_g_c j w) (fun j hj ↦ hcL w hwB j hj) t ρ ht1 hρ1
    have hN0 := norm_nonneg (cexp (Li2c (-cexp w) / t))
    have hrs : ‖cexp (r * (s * d))‖ ≤ ER := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
      rw [norm_mul, hsd]
      have : |s| ≤ ε := by linarith
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    calc ‖cexp (r * (s * d))‖ * (‖cexp (Li2c (-cexp w) / t)‖ *
          ‖cexp (n63_g_ser N (fun j ↦ n63_g_c j w) t + ρ) -
            ∑ m ∈ Finset.range N, n63_g_amp N m w * t ^ m‖)
        ≤ ER * (‖cexp (Li2c (-cexp w) / t)‖ * (CE * (‖t‖ ^ N + CS' * ‖t‖ ^ N))) := by
          gcongr
          exact hE.trans (by gcongr)
      _ = ER * CE * (1 + CS') * ‖t‖ ^ N * ‖cexp (Li2c (-cexp w) / t)‖ := by ring
      _ ≤ C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp w) / t)‖ := by
          gcongr
          simp only [C]; have : 0 ≤ (2 * |MV| + 2 * CA) / Rk ^ (2 * N + 2) := by positivity
          linarith

end MockTheta.N68
