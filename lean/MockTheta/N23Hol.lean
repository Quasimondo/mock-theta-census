module

public import MockTheta.N20T90d
public import QSeries.AppellLerch.EllipticPoles
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-!
# The parts of Theorem 90 (v89) are holomorphic off the spiral

Notation of `MockTheta.N20T90`: a base `B`, `0 < |B| < 1`, a direction `μ ∉ B^ℤ`,
`θ₁(x) = j(−x; B)` (`n20_theta`), `R_μ`, `K₁`, `λ`, `𝒰_μ`, `ρ` (`n20_R`, `n20_K1`, `n20_lam`,
`n20_U`, `n20_rho`). New:

* `n23_K1Num`: the numerator `N₁(z) = Σ_n a_n·B^{n(n+1)/2}(μz)^{−n}` of `K₁`, with
  `a_n = ∂_E φ̂_E(μB^{−n})|_{E=−1}`; it is holomorphic on `ℂ ∖ {0}`
  (`n23_differentiableOn_K1Num`) and `K₁ = N₁/(z·θ₁(μz))/J` for every `z ≠ 0`
  (`n23_K1_eq_div`);
* `n23_R_eq_div`: `R_μ = N(−1, z)/(z·θ₁(μz))/J` for every `z ≠ 0`.

Results: `λ` is analytic off `B^ℤ ∪ {0}` (`n23_analyticAt_lam`); `R_μ`, `∂_zR_μ`, `K₁`, `𝒰_μ`
are analytic at every `z ≠ 0` off the spiral of the direction, `θ₁(μz) ≠ 0`
(`n23_analyticAt_R`, `n23_analyticAt_deriv_R`, `n23_analyticAt_K1`, `n23_analyticAt_U`); `ρ` is
entire (`n23_analyticAt_rho`).
-/

@[expose] public section

namespace MockTheta.N23

open Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N20
  MockTheta.V89

variable {B μ : ℂ}

/-! ### Theta series with bounded coefficients -/

/-- `z ↦ Σ_n a_n·B^{n(n+1)/2}(μz)^{−n}` is holomorphic on `ℂ ∖ {0}` for a bounded sequence
`a`. -/
theorem n23_differentiableOn_triSum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) {a : ℤ → ℂ}
    {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) :
    DifferentiableOn ℂ (fun z ↦ ∑' n : ℤ, a n * (B ^ zTri n * (μ * z) ^ (-n))) {0}ᶜ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  intro z₀ hz₀
  have hz₀' : z₀ ≠ 0 := hz₀
  have hr : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀'
  set U : Set ℂ := {z | ‖z₀‖ / 2 < ‖z‖ ∧ ‖z‖ < 2 * ‖z₀‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hzU : z₀ ∈ U := ⟨by linarith, by linarith⟩
  have hU0 : ∀ z ∈ U, z ≠ 0 := fun z hz ↦ norm_pos_iff.mp ((by positivity : (0:ℝ) < ‖z₀‖ / 2).trans
    hz.1)
  have ha : μ * (z₀ / 2) ≠ 0 := mul_ne_zero hμ0 (div_ne_zero hz₀' two_ne_zero)
  have hb : μ * (2 * z₀) ≠ 0 := mul_ne_zero hμ0 (mul_ne_zero two_ne_zero hz₀')
  have hsum := ((n20_summable_tri hB0 hB ha).add (n20_summable_tri hB0 hB hb)).mul_left M
  have hd : DifferentiableOn ℂ (fun z ↦ ∑' n : ℤ, a n * (B ^ zTri n * (μ * z) ^ (-n))) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n ↦ ?_) hUo fun n z hz ↦ ?_
    · intro z hz
      have hμz : μ * z ≠ 0 := mul_ne_zero hμ0 (hU0 z hz)
      exact (((differentiableAt_id.const_mul μ).zpow (Or.inl hμz)).const_mul _).const_mul _
        |>.differentiableWithinAt
    · have hμn : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (hU0 z hz)
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_mul]
      refine mul_le_mul (hM _) ?_ (by positivity) hM0
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
      rcases le_or_gt 0 n with hn | hn
      · have h1 : (‖μ‖ * ‖z‖) ^ (-n) ≤ (‖μ‖ * (‖z₀‖ / 2)) ^ (-n) := by
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (by positivity)
            (zpow_le_zpow_left₀ hn (by positivity) (by nlinarith [hz.1]))
        have h2 : (0 : ℝ) ≤ (‖μ‖ * (2 * ‖z₀‖)) ^ (-n) := by positivity
        linarith
      · have h1 : (‖μ‖ * ‖z‖) ^ (-n) ≤ (‖μ‖ * (2 * ‖z₀‖)) ^ (-n) :=
          zpow_le_zpow_left₀ (by omega) (by positivity) (by nlinarith [hz.2])
        have h2 : (0 : ℝ) ≤ (‖μ‖ * (‖z₀‖ / 2)) ^ (-n) := by positivity
        linarith
  exact ((hd z₀ hzU).differentiableAt (hUo.mem_nhds hzU)).differentiableWithinAt

/-! ### The numerator of `K₁` -/

/-- The numerator `N₁(z) = Σ_n a_n·B^{n(n+1)/2}(μz)^{−n}` of `K₁`,
`a_n = ∂_E φ̂_E(μB^{−n})|_{E=−1}`: `K₁ = N₁/(z·θ₁(μz))/J`. -/
noncomputable def n23_K1Num (B μ z : ℂ) : ℂ :=
  ∑' n : ℤ, deriv (fun E ↦ n20_phiHat B E (μ * B ^ (-n))) (-1) * (B ^ zTri n * (μ * z) ^ (-n))

/-- The derivatives `∂_E φ̂_E(μBⁿ)` at `E = −1` are bounded (Cauchy's estimate). -/
theorem n23_exists_norm_deriv_phiHat_le (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) :
    ∃ M : ℝ, ∀ n : ℤ, ‖deriv (fun E ↦ n20_phiHat B E (μ * B ^ n)) (-1)‖ ≤ M := by
  obtain ⟨M, -, hM⟩ := n20c_exists_norm_phiHat_le hB0 hB hμ0 hμ 2
  refine ⟨M, fun n ↦ ?_⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := -1) (R := 1) (C := M)
    one_pos (n20c_differentiable_phiHat hB0 hB hμ n).diffContOnCl (fun E hE ↦ hM E ?_ n)
  · simpa using h
  · have h1 : ‖E - -1‖ = 1 := mem_sphere_iff_norm.mp hE
    calc ‖E‖ = ‖E - -1 + -1‖ := by ring_nf
      _ ≤ ‖E - -1‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
      _ = 2 := by rw [h1]; norm_num

/-- `N₁` is holomorphic on `ℂ ∖ {0}`. -/
theorem n23_differentiableOn_K1Num (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) : DifferentiableOn ℂ (n23_K1Num B μ) {0}ᶜ := by
  obtain ⟨M, hM⟩ := n23_exists_norm_deriv_phiHat_le hB0 hB hμ0 hμ
  exact n23_differentiableOn_triSum hB0 hB hμ0 fun n ↦ hM (-n)

/-- `∂_E N(E, z)|_{E=−1} = N₁(z)` (termwise differentiation). -/
theorem n23_deriv_KNum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) : deriv (fun E ↦ n20c_KNum B E μ z) (-1) = n23_K1Num B μ z := by
  obtain ⟨M, hM0, hM⟩ := n20c_exists_norm_phiHat_le hB0 hB hμ0 hμ 2
  have hy : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  have hU : IsOpen (Metric.ball (0 : ℂ) 2) := Metric.isOpen_ball
  have h1 : (-1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  have h := Complex.hasSum_deriv_of_summable_norm
    (F := fun (n : ℤ) (E : ℂ) ↦ n20_phiHat B E (μ * B ^ (-n)) * (B ^ zTri n * (μ * z) ^ (-n)))
    ((n20_summable_tri hB0 hB hy).mul_left M)
    (fun n ↦ ((n20c_differentiable_phiHat hB0 hB hμ (-n)).mul_const _).differentiableOn) hU
    (fun n E hE ↦ by
      rw [norm_mul, norm_mul, norm_zpow, norm_zpow]
      exact mul_le_mul_of_nonneg_right (hM E (mem_ball_zero_iff.mp hE).le _) (by positivity)) h1
  change deriv (fun E ↦ ∑' n : ℤ,
    n20_phiHat B E (μ * B ^ (-n)) * (B ^ zTri n * (μ * z) ^ (-n))) (-1) = _
  rw [← h.tsum_eq, n23_K1Num]
  exact tsum_congr fun n ↦ deriv_mul_const_field _

/-- `K₁ = N₁/(z·θ₁(μz))/J` for every `z ≠ 0`. -/
theorem n23_K1_eq_div (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) :
    n20_K1 B μ z = n23_K1Num B μ z / (z * n20_theta B (μ * z)) / qPochhammerInf B B := by
  have e : (fun E ↦ n20_K B E μ z) =
      fun E ↦ n20c_KNum B E μ z / (z * n20_theta B (μ * z)) :=
    funext fun E ↦ n20c_K_eq_div hB0 hB E hμ0 hz
  rw [n20_K1, e, deriv_div_const, n23_deriv_KNum hB0 hB hμ0 hμ hz]

/-- `R_μ = N(−1, z)/(z·θ₁(μz))/J` for every `z ≠ 0`. -/
theorem n23_R_eq_div (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    n20_R B μ z = n20c_KNum B (-1) μ z / (z * n20_theta B (μ * z)) / qPochhammerInf B B := by
  rw [n20_R, n20c_K_eq_div hB0 hB (-1) hμ0 hz]

/-! ### Analyticity -/

/-- `z ↦ θ₁(cz)` is analytic at every `z ≠ 0`, for `c ≠ 0`. -/
theorem n23_analyticAt_theta_mul (hB : ‖B‖ < 1) {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w ↦ n20_theta B (c * w)) z :=
  AnalyticAt.comp (g := jTheta B) (f := fun w : ℂ ↦ -(c * w))
    (analyticAt_jTheta hB (neg_ne_zero.mpr (mul_ne_zero hc hz)))
    (analyticAt_const.mul analyticAt_id).neg

/-- `N(E, ·)` is analytic at every `z ≠ 0`. -/
theorem n23_analyticAt_KNum (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (E : ℂ) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (n20c_KNum B E μ) z :=
  (n20c_differentiableOn_KNum hB0 hB E hμ0 hμ).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- `N₁` is analytic at every `z ≠ 0`. -/
theorem n23_analyticAt_K1Num (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (n23_K1Num B μ) z :=
  (n23_differentiableOn_K1Num hB0 hB hμ0 hμ).analyticAt (isOpen_compl_singleton.mem_nhds hz)

/-- `λ(t) = t·j′(t)/j(t)` is analytic at every `t ≠ 0` with `j(t) ≠ 0`. -/
theorem n23_analyticAt_lam (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0) (hj : jTheta B t ≠ 0) :
    AnalyticAt ℂ (n20_lam B) t :=
  (analyticAt_id.fun_mul (analyticAt_jTheta hB ht).deriv).fun_div (analyticAt_jTheta hB ht) hj

/-- `R_μ` is analytic at every `z ≠ 0` off the spiral of the direction. -/
theorem n23_analyticAt_R (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) : AnalyticAt ℂ (n20_R B μ) z := by
  have h : AnalyticAt ℂ (fun w ↦ n20c_KNum B (-1) μ w / (w * n20_theta B (μ * w)) /
      qPochhammerInf B B) z :=
    ((n23_analyticAt_KNum hB0 hB (-1) hμ0 hμ hz).fun_div
      (analyticAt_id.fun_mul (n23_analyticAt_theta_mul hB hμ0 hz)) (mul_ne_zero hz hθ)).fun_div
      analyticAt_const (qPochhammerInf_self_ne_zero hB)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact (n23_R_eq_div hB0 hB hμ0 hw).symm

/-- `∂_zR_μ` is analytic at every `z ≠ 0` off the spiral of the direction. -/
theorem n23_analyticAt_deriv_R (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    AnalyticAt ℂ (deriv (n20_R B μ)) z :=
  (n23_analyticAt_R hB0 hB hμ0 hμ hz hθ).deriv

/-- `K₁` is analytic at every `z ≠ 0` off the spiral of the direction. -/
theorem n23_analyticAt_K1 (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) : AnalyticAt ℂ (n20_K1 B μ) z := by
  have h : AnalyticAt ℂ (fun w ↦ n23_K1Num B μ w / (w * n20_theta B (μ * w)) /
      qPochhammerInf B B) z :=
    ((n23_analyticAt_K1Num hB0 hB hμ0 hμ hz).fun_div
      (analyticAt_id.fun_mul (n23_analyticAt_theta_mul hB hμ0 hz)) (mul_ne_zero hz hθ)).fun_div
      analyticAt_const (qPochhammerInf_self_ne_zero hB)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact (n23_K1_eq_div hB0 hB hμ0 hμ hw).symm

/-- `z ↦ λ(−cz)` is analytic at every `z ≠ 0` with `θ₁(cz) ≠ 0`, for `c ≠ 0`. -/
theorem n23_analyticAt_lam_neg_mul (hB : ‖B‖ < 1) {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (hθ : n20_theta B (c * z) ≠ 0) : AnalyticAt ℂ (fun w ↦ n20_lam B (-(c * w))) z :=
  AnalyticAt.comp (g := n20_lam B) (f := fun w : ℂ ↦ -(c * w))
    (n23_analyticAt_lam hB (neg_ne_zero.mpr (mul_ne_zero hc hz)) hθ)
    (analyticAt_const.mul analyticAt_id).neg

/-- `𝒰_μ` is analytic at every `z ≠ 0` off the spiral of the direction. -/
theorem n23_analyticAt_U (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) : AnalyticAt ℂ (n20_U B μ) z := by
  have hR := n23_analyticAt_R hB0 hB hμ0 hμ hz hθ
  exact (n23_analyticAt_K1 hB0 hB hμ0 hμ hz hθ).fun_sub
    ((analyticAt_id.fun_mul hR.deriv).fun_add
      ((((n23_analyticAt_lam_neg_mul hB hμ0 hz hθ).fun_sub analyticAt_const).fun_add
        analyticAt_const).fun_mul hR))

/-- `ρ` is entire. -/
theorem n23_analyticAt_rho (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (u : ℂ) : AnalyticAt ℂ (n20_rho B) u :=
  (n20c_differentiable_rho hB0 hB).analyticAt u

end MockTheta.N23
