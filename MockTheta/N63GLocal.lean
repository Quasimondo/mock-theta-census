module

public import MockTheta.N63FLemmaS
public import MockTheta.N51DecV
public import QSeries.Analytic.LaplaceAllOrdersData
import Mathlib.Tactic

/-!
# v248 Theorem 271, Step 1: the local data at a saddle in the strip, from v16 Lemma S

Notation of v248 §2 at real `0 < x`, `t = −2πix`: `Λ(w) = fadInt x w (1/2)` (Faddeev's integral,
`1/Φ_b(w/(2πb)) = e^{−Λ(w)}` on the strip `|Im w| < π`), `V₀(w) = −w²/2 + Li₂(−e^w)`
(`N51.n51_dV 0`; the state-integral exponents differ from `V₀` by a linear term),
`Li_{2−2j}(−e^w) = n63_f_Li j w`, `b_j = B_{2j}(½)/(2j)! = n63_b_coef j`.

* `n63_g_SHyp`: the statement of v16 Lemma S at real `x` (`n63_f_lemmaS` of `N63FLemmaS`):
  `|−Λ(w) − Σ_{j<K} b_j t^{2j−1}Li_{2−2j}(−e^w)| ≤ C|t|^{2K−1}` on `|Im w| ≤ π − ε`; it holds
  (`n63_g_SHyp_holds`, from `n63_f_lemmaS`);
* `n63_g_c j w = b_{j+1}·Li_{−2j}(−e^w)` and the amplitudes `n63_g_amp N m w`: the coefficient
  of `t^m` in `exp(Σ_{j<N} n63_g_c j w·t^{2j+1})` (`QSeries.Analytic.n63_g_ampc`), so that
  `Σ_m a_m(w)t^m = exp(Σ_{j≥1} b_j t^{2j−1}Li_{2−2j}(−e^w))` to order `N` (v248 Theorem 271 (1),
  amplitude with `r = 0`); `a₀ = 1`, `a₁ = b₁·Li₀(−e^w)` (`n63_g_amp_zero`, `n63_g_amp_one`);
* `n63_g_cint N w k`: the coefficient `c_k^{int}` of v248 Theorem 271, i.e. Lemma P337's `c_k`
  (`QSeries.Analytic.lao_coeff`) at the Taylor data `V₀^{(j)}(w)/j!` and `a_m^{(l)}(w)/l!`;
* `n63_g_local`: **(L2_N) and the Taylor bounds near a saddle `w₀` with `|Im w₀| < π`**, along a
  unit direction `d`: Taylor polynomials of `V₀` (order `2N + 1`) and `a_m` (order `2N − 1`)
  with Cauchy-bounded coefficients, and
  `|e^{−Λ(w)} − e^{Li₂(−e^w)/t}Σ_{m<N} a_m(w)t^m| ≤ C|t|^N·|e^{Li₂(−e^w)/t}|` near `w₀`, given
  Lemma S (`K = N + 1`).
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.N49 MockTheta.N51

/-- **v16 Lemma S at real `x`** (the statement of `n63_f_lemmaS`), as a hypothesis. -/
def n63_g_SHyp : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → ∀ w : ℂ,
    |w.im| ≤ π - ε → ‖-fadInt x w (1 / 2) - n63_f_S K (-2 * π * I * x) w‖ ≤
      C * ‖(-2 * π * I * x : ℂ)‖ ^ (2 * K - 1)

/-- Lemma S at real `x` holds (`n63_f_lemmaS` of `N63FLemmaS`). -/
theorem n63_g_SHyp_holds : n63_g_SHyp := by
  intro K hK ε hε
  obtain ⟨C, -, hC⟩ := n63_f_lemmaS hK hε
  refine ⟨C, fun x hx hx4 w hw ↦ hC x (by exact_mod_cast hx.ne') ?_ ?_ w hw⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx4
  · rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; positivity

/-- `c_j(w) = b_{j+1}·Li_{−2j}(−e^w)`, the coefficient of `t^{2j+1}` in `−Λ − Li₂/t`. -/
def n63_g_c (j : ℕ) (w : ℂ) : ℂ := n63_b_coef (j + 1) * n63_f_Li (j + 1) w

/-- The amplitude `a_m(w)`: the coefficient of `t^m` in `exp(Σ_{j<N} c_j(w)t^{2j+1})`. -/
def n63_g_amp (N m : ℕ) (w : ℂ) : ℂ := n63_g_ampc N (fun j ↦ n63_g_c j w) m

/-- **The coefficient `c_k^{int}`** (v248 Theorem 271 (1), `r = 0`) at the saddle `w`: Lemma P337's
`c_k` at `A₂ = V₀″(w)`, `A_j = V₀^{(j)}(w)/j!`, `B_{m,l} = a_m^{(l)}(w)/l!`. -/
def n63_g_cint (N : ℕ) (w : ℂ) (k : ℕ) : ℂ :=
  lao_coeff N (iteratedDeriv 2 (n51_dV 0) w) (fun j ↦ iteratedDeriv j (n51_dV 0) w / (j ! : ℂ))
    (fun m l ↦ iteratedDeriv l (n63_g_amp N m) w / (l ! : ℂ)) k

lemma n63_g_amp_zero {N : ℕ} (hN : 1 ≤ N) (w : ℂ) : n63_g_amp N 0 w = 1 :=
  n63_g_ampc_zero hN _

lemma n63_g_amp_one {N : ℕ} (hN : 2 ≤ N) (w : ℂ) :
    n63_g_amp N 1 w = n63_b_coef 1 * n63_f_L0 w := by
  rw [n63_g_amp, n63_g_ampc_one hN, n63_g_c, n63_f_Li_succ, iteratedDeriv_zero]

lemma n63_g_coef_zero : n63_b_coef 0 = 1 := by
  simp [n63_b_coef]

/-! ### Holomorphy on the strip -/

lemma n63_g_strip_open : IsOpen {w : ℂ | |w.im| < π} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma n63_g_L0_diff : DifferentiableOn ℂ n63_f_L0 {w : ℂ | |w.im| < π} := fun w hw ↦ by
  have h := n63_f_one_add_exp_ne (w := w) hw
  unfold n63_f_L0
  exact (((differentiableAt_exp).neg).div (differentiableAt_exp.const_add 1)
    h).differentiableWithinAt

lemma n63_g_c_diff (j : ℕ) {w : ℂ} (hw : |w.im| < π) : DifferentiableAt ℂ (n63_g_c j) w := by
  have e : n63_g_c j = fun v ↦ n63_b_coef (j + 1) * iteratedDeriv (2 * j) n63_f_L0 v := by
    funext v; rw [n63_g_c, n63_f_Li_succ]
  rw [e]
  exact ((analyticOnNhd_iteratedDeriv_of_open n63_g_strip_open n63_g_L0_diff (2 * j)) w
    hw).differentiableAt.const_mul _

lemma n63_g_amp_diff (N m : ℕ) {w : ℂ} (hw : |w.im| < π) : DifferentiableAt ℂ (n63_g_amp N m) w :=
  n63_g_ampc_differentiableAt N (c := n63_g_c) (fun j ↦ n63_g_c_diff j hw) m

lemma n63_g_V0_diff {w : ℂ} (hw : |w.im| < π) : DifferentiableAt ℂ (n51_dV 0) w :=
  (n51_dv_hasDeriv 0 hw).differentiableAt

/-- The disc `|w − w₀| ≤ ε`, `ε = (π − |Im w₀|)/2`, lies in `|Im w| ≤ π − ε`. -/
lemma n63_g_ball_im {w₀ z : ℂ} (hz : z ∈ closedBall w₀ ((π - |w₀.im|) / 2)) :
    |z.im| ≤ π - (π - |w₀.im|) / 2 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : |(z - w₀).im| ≤ ‖z - w₀‖ := abs_im_le_norm _
  rw [sub_im] at h1
  have h2 : |z.im| ≤ |z.im - w₀.im| + |w₀.im| := by
    have := abs_add_le (z.im - w₀.im) w₀.im; simpa using this
  linarith

lemma n63_g_ball_strip {w₀ z : ℂ} (hw₀ : |w₀.im| < π)
    (hz : z ∈ closedBall w₀ ((π - |w₀.im|) / 2)) : |z.im| < π := by
  have := n63_g_ball_im hz; linarith

/-! ### The local data -/

set_option maxHeartbeats 800000 in
-- three applications of Cauchy's estimates and the expansion of the exponential
/-- **The local data at a saddle in the strip** (v248 Theorem 271, Step 1), given Lemma S. -/
theorem n63_g_local (hS : n63_g_SHyp) {w₀ : ℂ} (hw₀ : |w₀.im| < π) {N : ℕ} (hN : 1 ≤ N)
    {d : ℂ} (hd : ‖d‖ = 1) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ x₁ > 0, x₁ ≤ 1 / 4 ∧
      (∀ j < 2 * N + 2, ‖iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ)‖ ≤ C) ∧
      (∀ m < N, ∀ l < 2 * N, ‖iteratedDeriv l (n63_g_amp N m) w₀ * d ^ l / (l ! : ℂ)‖ ≤ C) ∧
      (∀ s : ℝ, |s| ≤ r → ‖n51_dV 0 (w₀ + s * d) - ∑ j ∈ Finset.range (2 * N + 2),
        iteratedDeriv j (n51_dV 0) w₀ * d ^ j / (j ! : ℂ) * (s : ℂ) ^ j‖ ≤
          C * |s| ^ (2 * N + 2)) ∧
      (∀ m < N, ∀ s : ℝ, |s| ≤ r → ‖n63_g_amp N m (w₀ + s * d) - ∑ l ∈ Finset.range (2 * N),
        iteratedDeriv l (n63_g_amp N m) w₀ * d ^ l / (l ! : ℂ) * (s : ℂ) ^ l‖ ≤
          C * |s| ^ (2 * N)) ∧
      (∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ s : ℝ, |s| ≤ r →
        ‖cexp (-fadInt x (w₀ + s * d) (1 / 2)) -
          cexp (Li2c (-cexp (w₀ + s * d)) / (-2 * π * I * x)) *
            ∑ m ∈ Finset.range N, n63_g_amp N m (w₀ + s * d) * (-2 * π * I * x) ^ m‖ ≤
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
  have hAd : ∀ m, DifferentiableOn ℂ (n63_g_amp N m) B := fun m z hz ↦
    (n63_g_amp_diff N m (hBs z hz)).differentiableWithinAt
  obtain ⟨MV, hMV⟩ := hBc.exists_bound_of_continuousOn hVd.continuousOn
  have hAm : ∀ m, ∃ M : ℝ, ∀ z ∈ B, ‖n63_g_amp N m z‖ ≤ M := fun m ↦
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
  obtain ⟨CS, hCS⟩ := hS (N + 1) (by omega) ε hε0
  set CS' : ℝ := max CS 0
  -- the constants
  set CA : ℝ := ∑ m ∈ Finset.range N, (|MA m| + 1) with hCA
  have hCA1 : ∀ m < N, |MA m| ≤ CA := fun m hm ↦ by
    have := Finset.single_le_sum (f := fun m ↦ |MA m| + 1) (fun _ _ ↦ by positivity)
      (Finset.mem_range.2 hm)
    linarith
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ ↦ by positivity
  set Rk : ℝ := (min ε 1) with hRk
  set C : ℝ := (2 * |MV| + 2 * CA) / Rk ^ (2 * N + 2) + CE * (1 + CS') with hC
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
  have hMA' : ∀ m, ∀ z ∈ B, ‖n63_g_amp N m z‖ ≤ |MA m| := fun m z hz ↦
    (hMA m z hz).trans (le_abs_self _)
  have hC1 : (2 * |MV| + 2 * CA) / Rk ^ (2 * N + 2) ≤ C := by
    simp only [C]; have : 0 ≤ CE * (1 + CS') := by positivity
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
  · intro x hx hxx s hs
    set w := w₀ + s * d with hw
    have hwB : w ∈ B := by
      rw [hB, mem_closedBall, dist_eq_norm, hw, add_sub_cancel_left, norm_mul, hd, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      linarith
    set t : ℂ := -2 * π * I * x with ht
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have ht0 : t ≠ 0 := by
      simp only [t]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hpi.ne'))
        I_ne_zero) hxc
    have htn : ‖t‖ = 2 * π * x := by
      simp only [t]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg hx.le]
      norm_num
    have hx4 : x ≤ 1 / 4 := hxx.trans (min_le_left _ _)
    have hxS : x ≤ 1 / (2 * π * (1 + CS')) := hxx.trans (min_le_right _ _)
    have htS : ‖t‖ * (1 + CS') ≤ 1 := by
      rw [htn]; rw [le_div_iff₀ (by positivity)] at hxS; linarith
    have hCS'0 : 0 ≤ CS' := le_max_right _ _
    have ht1 : ‖t‖ ≤ 1 := by nlinarith [norm_nonneg t]
    -- Lemma S
    set ρ : ℂ := -fadInt x w (1 / 2) - n63_f_S (N + 1) t w with hρ
    have hρb : ‖ρ‖ ≤ CS' * ‖t‖ ^ (2 * (N + 1) - 1) :=
      (hCS x hx hx4 w (n63_g_ball_im hwB)).trans (by gcongr; exact le_max_left _ _)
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
    rw [hΛ, ← mul_sub, norm_mul]
    have hE := hCE (fun j ↦ n63_g_c j w) (fun j hj ↦ hcL w hwB j hj) t ρ ht1 hρ1
    have hN0 := norm_nonneg (cexp (Li2c (-cexp w) / t))
    calc ‖cexp (Li2c (-cexp w) / t)‖ * ‖cexp (n63_g_ser N (fun j ↦ n63_g_c j w) t + ρ) -
          ∑ m ∈ Finset.range N, n63_g_amp N m w * t ^ m‖
        ≤ ‖cexp (Li2c (-cexp w) / t)‖ * (CE * (‖t‖ ^ N + CS' * ‖t‖ ^ N)) := by
          gcongr
          exact hE.trans (by gcongr)
      _ = CE * (1 + CS') * ‖t‖ ^ N * ‖cexp (Li2c (-cexp w) / t)‖ := by ring
      _ ≤ C * ‖t‖ ^ N * ‖cexp (Li2c (-cexp w) / t)‖ := by
          gcongr
          simp only [C]; have : 0 ≤ (2 * |MV| + 2 * CA) / Rk ^ (2 * N + 2) := by positivity
          linarith

end MockTheta.N63
