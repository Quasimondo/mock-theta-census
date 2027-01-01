module

public import MockTheta.LemmaP252b
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-!
# v213 Lemma P252, part 3: Poisson summation with a smooth cutoff

`g(x) = χ(hx)·F(hx, h)` with a smooth bump `χ` equal to `1` near `μ*` and supported in
`[μ*/2, 3μ*/2]`. By Poisson's formula `Σ_n g(n) = Σ_k ĝ(k)`, and `N` partial integrations with
Cauchy's estimate on circles of radius `h^{−1/2}` give `|ĝ(k)| ≤ C·h^{N/2 − 1}e^{Ψ*/h}/k^N`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V213.P252

open MockTheta.V190 MockTheta.V213.P251

variable {w0 : ℝ}

/-! ### The cutoff -/

/-- The inner radius `μ*/4` of the bump. -/
def δ0 (w0 : ℝ) : ℝ := if 0 < μs w0 then μs w0 / 4 else 1

lemma δ0_pos (w0 : ℝ) : 0 < δ0 w0 := by
  unfold δ0; split_ifs with h
  · linarith
  · norm_num

lemma δ0_eq (hw : 0 < w0) (hw1 : w0 < 1) : δ0 w0 = μs w0 / 4 := by
  rw [δ0, ite_eq_left (μs_pos hw hw1)]

/-- The bump: `1` on `[μ* − δ₀, μ* + δ₀]`, support `(μ* − 2δ₀, μ* + 2δ₀)`. -/
def χb (w0 : ℝ) : ContDiffBump (μs w0 : ℝ) :=
  ⟨δ0 w0, 2 * δ0 w0, δ0_pos w0, by linarith [δ0_pos w0]⟩

/-- The smoothed summand `g(x) = χ(hx)·F(hx, h)`. -/
def gP (w0 h : ℝ) (x : ℝ) : ℂ := χb w0 (h * x) • Fh w0 h x

lemma χb_eq_zero {y : ℝ} (hy : y ∉ Metric.ball (μs w0) (2 * δ0 w0)) : χb w0 y = 0 := by
  have : y ∉ Function.support (χb w0) := by
    rw [ContDiffBump.support_eq]; exact hy
  simpa using this

lemma mem_ball_iff {y : ℝ} (hw : 0 < w0) (hw1 : w0 < 1) :
    y ∈ Metric.ball (μs w0) (2 * δ0 w0) ↔ μs w0 / 2 < y ∧ y < 3 * μs w0 / 2 := by
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff, δ0_eq hw hw1]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma gP_eq_zero (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) {x : ℝ}
    (hx : x ∉ Ioo (μs w0 / 2 / h) (3 * μs w0 / 2 / h)) : gP w0 h x = 0 := by
  rw [gP, χb_eq_zero, zero_smul]
  rw [mem_ball_iff hw hw1]
  intro ⟨h1, h2⟩
  apply hx
  constructor
  · rw [div_lt_iff₀ hh]; linarith
  · rw [lt_div_iff₀ hh]; linarith

lemma tsupport_gP (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) :
    tsupport (gP w0 h) ⊆ Icc (μs w0 / 2 / h) (3 * μs w0 / 2 / h) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
  by_contra hc
  exact hx (gP_eq_zero hw hw1 hh fun h' ↦ hc (Ioo_subset_Icc_self h'))

lemma hasCompactSupport_gP (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (gP w0 h) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_gP hw hw1 hh))

lemma contDiffAt_Fh_real {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ ↦ Fh w0 h t) x := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have h1 : ContDiffAt ℂ n (Fh w0 h) x :=
    ((differentiableOn_Fh hh).contDiffOn hU).contDiffAt (hU.mem_nhds (by simpa using hx))
  exact (h1.restrict_scalars ℝ).comp x ofRealCLM.contDiff.contDiffAt

lemma contDiff_gP (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ContDiff ℝ n (gP w0 h) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have h1 : ContDiffAt ℝ n (fun y : ℝ ↦ χb w0 (h * y)) x :=
      ((χb w0).contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt
    exact h1.smul (contDiffAt_Fh_real hh hx n)
  · have hμ := μs_pos hw hw1
    have hev : gP w0 h =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have : Iio (μs w0 / 2 / h) ∈ 𝓝 x := Iio_mem_nhds (by
        have : 0 < μs w0 / 2 / h := by positivity
        linarith)
      filter_upwards [this] with y hy
      exact gP_eq_zero hw hw1 hh fun h' ↦ (lt_irrefl _ (hy.trans h'.1))
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### The derivatives of `g` -/

lemma mem_tsupport_of_iteratedDeriv_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (n : ℕ) {x : ℝ} (hx : iteratedDeriv n f x ≠ 0) : x ∈ tsupport f :=
  support_iteratedFDeriv_subset (𝕜 := ℝ) n fun h ↦ hx (by rw [iteratedDeriv, h]; rfl)

lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : HasCompactSupport f) (n : ℕ) : HasCompactSupport (iteratedDeriv n f) :=
  hf.mono' fun _ hx ↦ mem_tsupport_of_iteratedDeriv_ne n hx

lemma iteratedDeriv_gP_eq_zero (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (n : ℕ) {x : ℝ}
    (hx : x ∉ Icc (μs w0 / 2 / h) (3 * μs w0 / 2 / h)) : iteratedDeriv n (gP w0 h) x = 0 := by
  by_contra hc
  exact hx (tsupport_gP hw hw1 hh (mem_tsupport_of_iteratedDeriv_ne n hc))

/-- `|∂^N g| ≤ C·h^{N/2}·e^{Ψ*/h}` (Leibniz, `|∂^iχ| ≤ M_i`, Cauchy's estimate). -/
lemma norm_iteratedDeriv_gP_le (hw : 0 < w0) (hw1 : w0 < 1) (N : ℕ) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 → 2 * √h ≤ μs w0 / 2 → ∀ x : ℝ,
      ‖iteratedDeriv N (gP w0 h) x‖ ≤ C * √h ^ N * Real.exp (Pst w0 / h) := by
  have hμ := μs_pos hw hw1
  have hM : ∀ i : ℕ, ∃ M, ∀ y, ‖iteratedDeriv i (χb w0) y‖ ≤ M := fun i ↦
    ((χb w0).contDiff (n := i)).continuous_iteratedDeriv i le_rfl
      |>.bounded_above_of_compact_support
      (hasCompactSupport_iteratedDeriv (χb w0).hasCompactSupport i)
  choose M hM using hM
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hM i 0)
  set a := μs w0 / 2
  refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M i * (N - i).factorial * KF a,
    fun h hh hh1 hsa x ↦ ?_⟩
  set s := √h
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1 |>.trans_eq' rfl
  have hss : s * s = h := Real.mul_self_sqrt hh.le
  have hE := Real.exp_pos (Pst w0 / h)
  have hC0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * M i * (N - i).factorial * KF a :=
    Finset.sum_nonneg fun i _ ↦ by have := hM0 i; have := KF_pos a; positivity
  by_cases hx : x ∈ Icc (μs w0 / 2 / h) (3 * μs w0 / 2 / h)
  swap
  · rw [iteratedDeriv_gP_eq_zero hw hw1 hh N hx, norm_zero]; positivity
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  set χh : ℝ → ℝ := fun y ↦ χb w0 (h * y)
  set φ : ℝ → ℂ := fun t ↦ Fh w0 h t
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hχh : ContDiffOn ℝ N χh (Ioi 0) :=
    ((χb w0).contDiff.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hφ : ContDiffOn ℝ N φ (Ioi 0) := fun y hy ↦
    (contDiffAt_Fh_real hh hy N).contDiffWithinAt
  have hL := norm_iteratedFDerivWithin_smul_le hχh hφ (uniqueDiffOn_Ioi 0) hx0 (n := N) le_rfl
  have hgP : gP w0 h = fun y ↦ χh y • φ y := rfl
  have hW : ∀ (k : ℕ) (f : ℝ → ℂ), ‖iteratedFDerivWithin ℝ k f (Ioi 0) x‖ =
      ‖iteratedDeriv k f x‖ := fun k f ↦ by
    rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioi hx0, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hW' : ∀ (k : ℕ) (f : ℝ → ℝ), ‖iteratedFDerivWithin ℝ k f (Ioi 0) x‖ =
      ‖iteratedDeriv k f x‖ := fun k f ↦ by
    rw [iteratedFDerivWithin_of_isOpen k isOpen_Ioi hx0, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rw [hgP, ← hW]
  refine hL.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [hW', hW]
  have hχi : iteratedDeriv i χh x = h ^ i * iteratedDeriv i (χb w0) (h * x) := by
    have := iteratedDeriv_comp_const_mul ((χb w0).contDiff (n := i)) h
    exact congrFun this x
  rw [hχi, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hh]
  have hφi : iteratedDeriv (N - i) φ x = iteratedDeriv (N - i) (Fh w0 h) x :=
    iteratedDeriv_ofReal hU (differentiableOn_Fh hh) (N - i) x (by simpa using hx0)
  rw [hφi]
  by_cases hχ0 : iteratedDeriv i (χb w0) (h * x) = 0
  · rw [hχ0, norm_zero, mul_zero, mul_zero, zero_mul]
    have := hM0 i; have := KF_pos a; positivity
  have hmem : h * x ∈ tsupport (χb w0) := mem_tsupport_of_iteratedDeriv_ne i hχ0
  rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
  have hax : a ≤ h * x := by
    have : (χb w0).rOut = 2 * δ0 w0 := rfl
    rw [this, δ0_eq hw hw1] at hmem
    simp only [a]; linarith [hmem.1]
  have hc := norm_iteratedDeriv_Fh_le hw hw1 hh hh1 (by positivity) hsa hax (N - i)
  have hpow : h ^ i * s ^ (N - i) ≤ s ^ N := by
    rw [← hss, mul_pow, ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hs0 hs1 (by omega)
  have hKF := KF_pos a
  have hMi := hM i (h * x)
  have hMi0 := hM0 i
  calc (N.choose i : ℝ) * (h ^ i * ‖iteratedDeriv i (χb w0) (h * x)‖) *
        ‖iteratedDeriv (N - i) (Fh w0 h) x‖
      ≤ (N.choose i : ℝ) * (h ^ i * M i) *
        ((N - i).factorial * (KF a * Real.exp (Pst w0 / h)) * s ^ (N - i)) := by
        gcongr
    _ = (N.choose i : ℝ) * M i * (N - i).factorial * KF a * Real.exp (Pst w0 / h) *
        (h ^ i * s ^ (N - i)) := by ring
    _ ≤ (N.choose i : ℝ) * M i * (N - i).factorial * KF a * Real.exp (Pst w0 / h) * s ^ N := by
        gcongr
    _ = _ := by ring

/-! ### The Fourier coefficients and Poisson's formula -/

open FourierTransform

lemma integrable_iteratedDeriv_gP (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Integrable (iteratedDeriv k (gP w0 h)) :=
  ((contDiff_gP hw hw1 hh k).continuous_iteratedDeriv k le_rfl).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv (hasCompactSupport_gP hw hw1 hh) k)

lemma integral_norm_iteratedDeriv_gP_le (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h)
    (N : ℕ) {K : ℝ} (hK : ∀ x, ‖iteratedDeriv N (gP w0 h) x‖ ≤ K) :
    ∫ x, ‖iteratedDeriv N (gP w0 h) x‖ ≤ K * (μs w0 / h) := by
  have hμ := μs_pos hw hw1
  set S := Icc (μs w0 / 2 / h) (3 * μs w0 / 2 / h)
  have e : ∫ x in S, ‖iteratedDeriv N (gP w0 h) x‖ = ∫ x, ‖iteratedDeriv N (gP w0 h) x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [iteratedDeriv_gP_eq_zero hw hw1 hh N hx, norm_zero]
  have hS : volume.real S = μs w0 / h := by
    rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]; field_simp; ring
  rw [← e, ← hS]
  refine (Real.le_norm_self _).trans ?_
  exact norm_setIntegral_le_of_norm_le_const (by simp [S]) fun x _ ↦ by
    rw [norm_norm]; exact hK x

lemma norm_fourier_gP_le (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (N : ℕ) {K : ℝ}
    (hK : ∀ x, ‖iteratedDeriv N (gP w0 h) x‖ ≤ K) (n : ℤ) :
    ‖𝓕 (gP w0 h) n‖ * (2 * π * |(n : ℝ)|) ^ N ≤ K * (μs w0 / h) := by
  have hF := Real.fourier_iteratedDeriv (f := gP w0 h) (N := (N : ℕ∞)) (n := N)
    (by exact_mod_cast contDiff_gP hw hw1 hh N)
    (fun k _ ↦ integrable_iteratedDeriv_gP hw hw1 hh k) le_rfl
  have h1 := congrFun hF n
  have h2 := Real.norm_fourier_le_integral_norm (iteratedDeriv N (gP w0 h)) n
  rw [h1, norm_smul, norm_pow] at h2
  have h3 : ‖2 * π * I * ((n : ℝ) : ℂ)‖ = 2 * π * |(n : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring
  rw [h3, mul_comm] at h2
  exact h2.trans (integral_norm_iteratedDeriv_gP_le hw hw1 hh N hK)

lemma fourier_gP_zero (h : ℝ) : 𝓕 (gP w0 h) 0 = ∫ x, gP w0 h x := by
  rw [Real.fourier_real_eq]; simp

/-- **Poisson's formula with the error**: `|Σ_n g(n) − ∫g| ≤ C·h^{N/2}·h^{−1}·e^{Ψ*/h}`. -/
theorem poisson_error (hw : 0 < w0) (hw1 : w0 < 1) (N : ℕ) (hN : 2 ≤ N) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 → 2 * √h ≤ μs w0 / 2 →
      ‖∑' n : ℤ, gP w0 h n - ∫ x, gP w0 h x‖ ≤ C * √h ^ N / h * Real.exp (Pst w0 / h) := by
  obtain ⟨C, hC⟩ := norm_iteratedDeriv_gP_le hw hw1 N
  have hZ : Summable fun n : ℤ ↦ 1 / (n : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  set Z := ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have hμ := μs_pos hw hw1
  refine ⟨C * μs w0 * Z, fun h hh hh1 hsa ↦ ?_⟩
  set K := C * √h ^ N * Real.exp (Pst w0 / h)
  have hK := hC h hh hh1 hsa
  set E := K * (μs w0 / h)
  have hE0 : 0 ≤ E := by
    have := (norm_nonneg _).trans (hK 0); unfold E; positivity
  have hb : ∀ n : ℤ, n ≠ 0 → ‖𝓕 (gP w0 h) n‖ ≤ E * (1 / (n : ℝ) ^ 2) := fun n hn ↦ by
    have h1 := norm_fourier_gP_le hw hw1 hh N hK n
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    have h2 : (n : ℝ) ^ 2 ≤ (2 * π * |(n : ℝ)|) ^ N := by
      rw [← sq_abs]
      calc |(n : ℝ)| ^ 2 ≤ |(n : ℝ)| ^ N := pow_le_pow_right₀ hn1 hN
        _ ≤ (2 * π * |(n : ℝ)|) ^ N := by
          gcongr
          nlinarith [Real.pi_gt_three]
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    rw [mul_one_div, le_div_iff₀ hn2]
    calc ‖𝓕 (gP w0 h) n‖ * (n : ℝ) ^ 2 ≤ ‖𝓕 (gP w0 h) n‖ * (2 * π * |(n : ℝ)|) ^ N := by gcongr
      _ ≤ E := h1
  set f : ℤ → ℂ := fun n ↦ 𝓕 (gP w0 h) n
  set f' : ℤ → ℂ := fun n ↦ if n = 0 then 0 else f n
  have hf' : ∀ n, ‖f' n‖ ≤ E * (1 / (n : ℝ) ^ 2) := fun n ↦ by
    simp only [f']; split_ifs with hn
    · rw [norm_zero]; positivity
    · exact hb n hn
  have hsf' : Summable fun n ↦ ‖f' n‖ := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf'
    (hZ.mul_left E)
  have hsf : Summable f := by
    have : Summable f' := hsf'.of_norm
    refine (this.add (hasSum_ite_eq (0 : ℤ) (f 0)).summable).congr fun n ↦ ?_
    simp only [f']; split_ifs with hn <;> simp [hn]
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (contDiff_gP hw hw1 hh 0).continuous one_lt_two (by
      have hc := hasCompactSupport_gP (w0 := w0) hw hw1 hh
      refine (Asymptotics.isBigO_zero (fun x : ℝ ↦ |x| ^ (-(2 : ℝ))) _).congr' ?_
        EventuallyEq.rfl
      filter_upwards [hc.isCompact.compl_mem_cocompact] with x hx
      exact (image_eq_zero_of_notMem_tsupport hx).symm) hsf 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hP
  rw [hP, ← fourier_gP_zero, hsf.tsum_eq_add_tsum_ite 0]
  have e0 : f 0 = 𝓕 (gP w0 h) 0 := by simp [f]
  rw [e0, add_sub_cancel_left]
  calc ‖∑' n, f' n‖ ≤ ∑' n, ‖f' n‖ := norm_tsum_le_tsum_norm hsf'
    _ ≤ ∑' n : ℤ, E * (1 / (n : ℝ) ^ 2) := hsf'.tsum_le_tsum hf' (hZ.mul_left E)
    _ = E * Z := tsum_mul_left
    _ = C * μs w0 * Z * √h ^ N / h * Real.exp (Pst w0 / h) := by
      simp only [E, K]; ring

end MockTheta.V213.P252
