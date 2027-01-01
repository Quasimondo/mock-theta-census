module

public import MockTheta.RecipeS
import Mathlib.Tactic

/-!
# v213 Lemma P251: the recipe (R) for real `s`

For `0 < w₀ < 1` put `L = −½·log(1 − w₀)`, `s = w₀·e^L` and `y₀ = w₀/(1 − w₀)`. Then, as
`t → 0+` (real), `g_s(t) = e^{(L² + Li₂(w₀))/(2t)}·(1 − w₀)^{1/4}(1 − w₀/2)^{−1/2}·
(Σ_{j<J} c_j(y₀)t^j + O(t^J))` with `c_j` the recipe (R) (`cR`). The proof is that of Lemma P192
(b) of v190 with `w₀` in the place of `1/φ`: Lemma P184 on the line `ℝ + iL`
(`gc_eq_integral_line'`), Lemma P191 for the amplitude, Lemma P190 (`laplace_bound_J`), and the
identification of the formal Gaussian integral with the recipe (`lapCoef_eq_cR`). For real `t` the
phase satisfies `Re Ψ(v) ≤ −v²/2` on the whole line (the coefficients of `Li₂` are positive).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory PowerSeries

noncomputable section

namespace MockTheta.V213.P251

open MockTheta.V190

variable {w0 : ℝ}

/-- `L = −½·log(1 − w₀)`. -/
def LL (w0 : ℝ) : ℝ := -Real.log (1 - w0) / 2

/-- `s = w₀·e^L = w₀/√(1 − w₀)`. -/
def sW (w0 : ℝ) : ℝ := w0 * Real.exp (LL w0)

/-- `w(x) = s·e^{i(x + iL)} = w₀e^{ix}`. -/
def zW (w0 : ℝ) (x : ℂ) : ℂ := (w0 : ℂ) * cexp (I * x)

/-- `Φ_s(iL) = (L² + Li₂(w₀))/2`. -/
def E0 (w0 : ℝ) : ℝ := (LL w0 ^ 2 + V189.Li2R w0) / 2

/-- `Ψ(x) = Φ_s(x + iL) − Φ_s(iL)`, `Φ_s(ũ) = −ũ²/2 + Li₂(s·e^{iũ})/2`. -/
def PsiS (w0 : ℝ) (x : ℂ) : ℂ := -(x + LL w0 * I) ^ 2 / 2 + V210.Li2 (zW w0 x) / 2 - E0 w0

/-- `a(x) = e^{iũ/2}(1 − w)^{−1/2}`, `ũ = x + iL`. -/
def aS0 (w0 : ℝ) (x : ℂ) : ℂ :=
  cexp (I * (x + LL w0 * I) / 2 - Complex.log (1 - zW w0 x) / 2)

/-- `𝔞_k(x) = a(x)·e_k(w(x))`. -/
def aBs (w0 : ℝ) (k : ℕ) (x : ℂ) : ℂ := aS0 w0 x * eRec (qf (zW w0 x)) k

/-- `e^{iũ/2}·e^{log 1/(w; Q)_∞ − Li₂(w)/(2τ)}` on the line. -/
def A1s (w0 v : ℝ) (τ : ℂ) : ℂ :=
  cexp (I * (v + LL w0 * I) / 2 + V210.logPoch (zW w0 v) τ - V210.Li2 (zW w0 v) / (2 * τ))

/-- The amplitude `𝒜(v, τ) = e^{τ/8}·A(v, τ)`. -/
def AbS (w0 v : ℝ) (τ : ℂ) : ℂ := cexp (τ / 8) * A1s w0 v τ

/-- The region `|w(x)| < 1`. -/
def Ud (w0 : ℝ) : Set ℂ := {x | 0 < (x + ((-Real.log w0 : ℝ) : ℂ) * I).im}

lemma LL_pos (hw : 0 < w0) (hw1 : w0 < 1) : 0 < LL w0 := by
  have : Real.log (1 - w0) < 0 := Real.log_neg (by linarith) (by linarith)
  unfold LL; linarith

lemma ell_pos (hw : 0 < w0) (hw1 : w0 < 1) : 0 < -Real.log w0 := by
  have := Real.log_neg hw hw1; linarith

lemma zW_eq (hw : 0 < w0) (x : ℂ) :
    zW w0 x = cexp (I * (x + ((-Real.log w0 : ℝ) : ℂ) * I)) := by
  rw [zW, mul_add, Complex.exp_add, mul_comm (w0 : ℂ)]
  congr 1
  rw [show I * (((-Real.log w0 : ℝ) : ℂ) * I) = ((Real.log w0 : ℝ) : ℂ) by
    push_cast; linear_combination (-(Real.log w0 : ℂ)) * I_sq, ← ofReal_exp, Real.exp_log hw]

lemma norm_zW (hw : 0 < w0) (x : ℂ) : ‖zW w0 x‖ = w0 * Real.exp (-x.im) := by
  rw [zW, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, V189.norm_exp_I_mul]

lemma norm_zW_real (hw : 0 < w0) (v : ℝ) : ‖zW w0 v‖ = w0 := by
  rw [norm_zW hw]; simp

lemma norm_zW_lt (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) : ‖zW w0 v‖ < 1 := by
  rw [norm_zW_real hw]; exact hw1

lemma one_sub_zW (hw : 0 < w0) (v : ℝ) : 1 - w0 ≤ ‖1 - zW w0 v‖ := by
  have := norm_sub_norm_le (1 : ℂ) (zW w0 v)
  rw [norm_one, norm_zW_real hw] at this; exact this

lemma isOpen_Ud : IsOpen (Ud w0) := isOpen_lt continuous_const (by fun_prop)

lemma real_mem_Ud (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) : (v : ℂ) ∈ Ud w0 := by
  have : ((v : ℂ) + ((-Real.log w0 : ℝ) : ℂ) * I).im = -Real.log w0 := by simp
  change 0 < _
  rw [this]; exact ell_pos hw hw1

lemma zero_mem_Ud (hw : 0 < w0) (hw1 : w0 < 1) : (0 : ℂ) ∈ Ud w0 := by
  simpa using real_mem_Ud hw hw1 0

lemma ev_Ud (hw : 0 < w0) (hw1 : w0 < 1) : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ Ud w0 :=
  isOpen_Ud.mem_nhds (zero_mem_Ud hw hw1)

lemma slit_zW (hw : 0 < w0) {x : ℂ} (hx : x ∈ Ud w0) : 1 - zW w0 x ∈ slitPlane := by
  rw [zW_eq hw]; exact V189.one_sub_mem_slitPlane hx

lemma slit_w0 (hw1 : w0 < 1) : 1 - (w0 : ℂ) ∈ slitPlane := by
  rw [← ofReal_one, ← ofReal_sub]; exact ofReal_mem_slitPlane.2 (by linarith)

lemma hasDerivAt_Li2_zW (hw : 0 < w0) {x : ℂ} (hx : x ∈ Ud w0) :
    HasDerivAt (fun x ↦ V210.Li2 (zW w0 x)) (-I * Complex.log (1 - zW w0 x)) x := by
  have h := (V189.hasDerivAt_Li2_exp hx).comp_add_const x (((-Real.log w0 : ℝ) : ℂ) * I)
  have e : (fun x ↦ V210.Li2 (zW w0 x)) =
      fun x ↦ V210.Li2 (cexp (I * (x + ((-Real.log w0 : ℝ) : ℂ) * I))) := by
    funext y; rw [zW_eq hw]
  rw [e, zW_eq hw]; exact h

lemma hasDerivAt_PsiS (hw : 0 < w0) {x : ℂ} (hx : x ∈ Ud w0) :
    HasDerivAt (PsiS w0) (-(LL w0 * I) - x - I / 2 * Complex.log (1 - zW w0 x)) x := by
  have h1 : HasDerivAt (fun x : ℂ ↦ -(x + LL w0 * I) ^ 2 / 2) (-(x + LL w0 * I)) x := by
    have := (((hasDerivAt_id' x).add_const ((LL w0 : ℂ) * I)).pow 2).neg.div_const 2
    exact this.congr_deriv (by simp; ring)
  exact ((h1.add ((hasDerivAt_Li2_zW hw hx).div_const 2)).sub_const (E0 w0 : ℂ)).congr_deriv
    (by ring)

lemma analyticAt_PsiS (hw : 0 < w0) (hw1 : w0 < 1) : AnalyticAt ℂ (PsiS w0) 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    ((ev_Ud hw hw1).mono fun _ hx ↦ (hasDerivAt_PsiS hw hx).differentiableAt)

lemma differentiableAt_aS0 (hw : 0 < w0) {x : ℂ} (hx : x ∈ Ud w0) :
    DifferentiableAt ℂ (aS0 w0) x := by
  have h1 : DifferentiableAt ℂ (fun x ↦ 1 - zW w0 x) x := by simp only [zW]; fun_prop
  have h2 := (h1.clog (slit_zW hw hx)).div_const 2
  have h3 : DifferentiableAt ℂ (fun x : ℂ ↦ I * (x + LL w0 * I) / 2) x := by fun_prop
  exact (h3.sub h2).cexp

lemma differentiableAt_Lneg_zW (hw : 0 < w0) (n : ℕ) {x : ℂ} (hx : x ∈ Ud w0) :
    DifferentiableAt ℂ (fun y ↦ Lneg n (zW w0 y)) x := by
  have h1 : 1 - zW w0 x ≠ 0 := slitPlane_ne_zero (slit_zW hw hx)
  simp only [Lneg, zW] at h1 ⊢
  fun_prop (disch := exact h1)

lemma differentiableAt_aBs (hw : 0 < w0) (k : ℕ) {x : ℂ} (hx : x ∈ Ud w0) :
    DifferentiableAt ℂ (aBs w0 k) x := by
  refine (differentiableAt_aS0 hw hx).mul (differentiableAt_eRec (fun m ↦ ?_) k)
  simp only [qf]
  split_ifs
  · exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (differentiableAt_Lneg_zW hw _ hx))
  · fun_prop
  · exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (differentiableAt_Lneg_zW hw _ hx))
  · fun_prop

lemma analyticAt_aBs (hw : 0 < w0) (hw1 : w0 < 1) (k : ℕ) : AnalyticAt ℂ (aBs w0 k) 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    ((ev_Ud hw hw1).mono fun _ hx ↦ differentiableAt_aBs hw k hx)

lemma continuous_PsiS_real (hw : 0 < w0) (hw1 : w0 < 1) : Continuous fun v : ℝ ↦ PsiS w0 v :=
  continuous_iff_continuousAt.2 fun v ↦
    (hasDerivAt_PsiS hw (real_mem_Ud hw hw1 v)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

lemma continuous_aBs_real (hw : 0 < w0) (hw1 : w0 < 1) (k : ℕ) :
    Continuous fun v : ℝ ↦ aBs w0 k v :=
  continuous_iff_continuousAt.2 fun v ↦
    (differentiableAt_aBs hw k (real_mem_Ud hw hw1 v)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

/-! ### The phase at the saddle -/

lemma zW_zero : zW w0 0 = w0 := by simp [zW]

lemma log_one_sub (hw1 : w0 < 1) : Complex.log (1 - (w0 : ℂ)) = ((-2 * LL w0 : ℝ) : ℂ) := by
  rw [show (1 : ℂ) - w0 = ((1 - w0 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by linarith)]
  congr 1; unfold LL; ring

lemma Li2_ofReal' (x : ℝ) : V210.Li2 (x : ℂ) = (V189.Li2R x : ℂ) := by
  simp only [V210.Li2, V189.Li2R, Complex.ofReal_tsum]
  push_cast
  rfl

lemma PsiS_zero : PsiS w0 0 = 0 := by
  rw [PsiS, zW_zero, Li2_ofReal', E0]
  push_cast
  linear_combination (-(LL w0 : ℂ) ^ 2 / 2) * I_sq

lemma deriv_PsiS_zero (hw : 0 < w0) (hw1 : w0 < 1) : deriv (PsiS w0) 0 = 0 := by
  rw [(hasDerivAt_PsiS hw (zero_mem_Ud hw hw1)).deriv, zW_zero, log_one_sub hw1]
  push_cast; ring

lemma deriv2_PsiS_zero (hw : 0 < w0) (hw1 : w0 < 1) :
    deriv (deriv (PsiS w0)) 0 = PhiPP ((w0 : ℂ) / (1 - w0)) := by
  have he : deriv (PsiS w0) =ᶠ[𝓝 0] fun x ↦
      -(LL w0 * I) - x - I / 2 * Complex.log (1 - (w0 : ℂ) * cexp (I * x)) :=
    (ev_Ud hw hw1).mono fun x hx ↦ (hasDerivAt_PsiS hw hx).deriv
  rw [he.deriv_eq]
  have hs : 1 - (w0 : ℂ) * cexp (I * 0) ∈ slitPlane := by simpa using slit_w0 hw1
  have h := ((hasDerivAt_id' (0 : ℂ)).const_sub (-(LL w0 * I))).sub
    ((hasDerivAt_logw hs).const_mul (I / 2))
  refine h.deriv.trans ?_
  have hL : Lw (w0 : ℂ) 0 0 = (w0 : ℂ) / (1 - w0) := by simp [Lw, Lneg_eq_pN, pN_zero]
  rw [hL, PhiPP]
  linear_combination ((w0 : ℂ) / (1 - w0) / 2) * I_sq

/-! ### `Re Ψ ≤ −v²/2` on the line -/

lemma norm_Li2_le (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) :
    ‖V210.Li2 (zW w0 v)‖ ≤ V189.Li2R w0 := by
  set z := zW w0 v
  have hz : ‖z‖ = w0 := norm_zW_real hw v
  have ht : ∀ m : ℕ, ‖z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ = w0 ^ (m + 1) / ((m : ℝ) + 1) ^ 2 :=
      fun m ↦ by
    rw [norm_div, norm_pow, hz, norm_pow, show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs : Summable fun m : ℕ ↦ w0 ^ (m + 1) / ((m : ℝ) + 1) ^ 2 :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity)
      (fun m ↦ div_le_self (by positivity)
        (one_le_pow₀ (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)))
      (((summable_geometric_of_lt_one hw.le hw1).mul_left w0).congr fun m ↦ by ring)
  calc ‖V210.Li2 z‖ ≤ ∑' m : ℕ, ‖z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ :=
        norm_tsum_le_tsum_norm (hs.congr fun m ↦ (ht m).symm)
    _ = V189.Li2R w0 := by simp_rw [ht]; rfl

lemma re_PsiS_le (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) : (PsiS w0 v).re ≤ -v ^ 2 / 2 := by
  have h1 : (PsiS w0 v).re =
      -(v ^ 2 - LL w0 ^ 2) / 2 + (V210.Li2 (zW w0 v)).re / 2 - E0 w0 := by
    simp [PsiS, sq]
  have h2 := (Complex.re_le_norm _).trans (norm_Li2_le hw hw1 v)
  rw [h1, E0]; linarith

/-! ### The amplitude on the line -/

lemma A1s_eq {τ : ℂ} (hτ : τ ∈ V189.Sec) (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) :
    A1s w0 v τ = aS0 w0 v * cexp (V189.Rrem (zW w0 v) τ) := by
  rw [A1s, V189.logPoch_formula hτ (norm_zW_lt hw hw1 v), aS0, ← Complex.exp_add]
  congr 1; ring

lemma AbS_eq {τ : ℂ} (hτ : τ ∈ V189.Sec) (hw : 0 < w0) (hw1 : w0 < 1) (K : ℕ) (v : ℝ) :
    AbS w0 v τ =
      aS0 w0 v * cexp (QK (K + 1) (zW w0 v) τ) * cexp (RK (K + 2) (zW w0 v) τ) := by
  rw [AbS, A1s_eq hτ hw hw1, QK_eq]
  have hR : V189.Rrem (zW w0 v) τ = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * τ) ^ (2 * j + 1) * Lneg (2 * j) (zW w0 v) + RK (K + 2) (zW w0 v) τ := by
    simp only [RK, show K + 2 - 1 = K + 1 by omega]; ring
  rw [hR]
  simp only [Complex.exp_add]
  ring

lemma norm_y_le (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) :
    ‖zW w0 v / (1 - zW w0 v)‖ ≤ w0 / (1 - w0) := by
  rw [norm_div, norm_zW_real hw]
  exact div_le_div_of_nonneg_left hw.le (by linarith) (one_sub_zW hw v)

/-- The bound of `Li_{−n}` on the line. -/
def LBs (w0 : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1),
  (w0 / (1 - w0)) ^ (i + 1) * ‖DN i (fun x ↦ x ^ n) 1‖

lemma norm_Lneg_le_s (hw : 0 < w0) (hw1 : w0 < 1) (n : ℕ) (v : ℝ) :
    ‖Lneg n (zW w0 v)‖ ≤ LBs w0 n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact norm_y_le hw hw1 v

lemma LBs_nonneg (hw : 0 < w0) (hw1 : w0 < 1) (n : ℕ) : 0 ≤ LBs w0 n :=
  Finset.sum_nonneg fun i _ ↦ by
    have : 0 ≤ w0 / (1 - w0) := div_nonneg hw.le (by linarith)
    positivity

/-- The bound of `q_m` on the line. -/
def QBs (w0 : ℝ) (m : ℕ) : ℝ := 1 / 8 + ‖bc ((m + 1) / 2)‖ * 2 ^ m * LBs w0 (m - 1)

lemma norm_qf_le_s (hw : 0 < w0) (hw1 : w0 < 1) (m : ℕ) (v : ℝ) :
    ‖qf (zW w0 v) m‖ ≤ QBs w0 m := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
      exact norm_Lneg_le_s hw hw1 _ v
    · rw [norm_zero]
      have := LBs_nonneg hw hw1 (m - 1)
      positivity

/-- The bound of `Σ_{m<2N} q_mz^m` for `‖z‖ ≤ 2`. -/
def SQs (w0 : ℝ) (N : ℕ) : ℝ := ∑ m ∈ Finset.range (2 * N), QBs w0 m * 2 ^ m

lemma norm_QK_le_s (hw : 0 < w0) (hw1 : w0 < 1) (N : ℕ) (v : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖QK N (zW w0 v) z‖ ≤ SQs w0 N := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (norm_qf_le_s hw hw1 m v)
  · exact norm_qf_le_s hw hw1 m v

lemma norm_aS0_le (hw : 0 < w0) (hw1 : w0 < 1) (v : ℝ) :
    ‖aS0 w0 v‖ ≤ Real.exp (-Real.log (1 - w0) / 2) := by
  rw [aS0, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (I * ((v : ℂ) + LL w0 * I) / 2).re = -LL w0 / 2 := by simp
  have h2 : (Complex.log (1 - zW w0 v) / 2).re = Real.log ‖1 - zW w0 v‖ / 2 := by
    simp [Complex.log_re]
  rw [Complex.sub_re, h1, h2]
  have h3 : Real.log (1 - w0) ≤ Real.log ‖1 - zW w0 v‖ :=
    Real.log_le_log (by linarith) (one_sub_zW hw v)
  linarith [LL_pos hw hw1]

/-- **The amplitude expansion**: `𝒜(v, τ) = Σ_{k<K} 𝔞_k(v)τ^k + O(|τ|^K)` on the line. -/
lemma amp_bound_s (hw : 0 < w0) (hw1 : w0 < 1) (K : ℕ) : ∃ CK, ∀ τ ∈ V189.Sec, ‖τ‖ ≤ 1 →
    ∀ v : ℝ, ‖AbS w0 v τ - ∑ k ∈ Finset.range K, aBs w0 k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
  set N := K + 1
  set B := Real.exp (SQs w0 N)
  set Ba := Real.exp (-Real.log (1 - w0) / 2)
  set CR := CP191 (K + 2) / (1 - w0) ^ (2 * (K + 2) - 1)
  have hCR : 0 ≤ CR := by
    unfold CR CP191 EN
    have : 0 < 1 - w0 := by linarith
    positivity
  refine ⟨Ba * (B * (CR * Real.exp CR) + 2 * B), fun τ hτ hτ1 v ↦ ?_⟩
  set f : ℂ → ℂ := fun z ↦ cexp (QK N (zW w0 v) z)
  have hf : Differentiable ℂ f := by unfold f QK; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_QK_le_s hw hw1 N v hz))
  set R := RK (K + 2) (zW w0 v) τ
  have hR : ‖R‖ ≤ CR * ‖τ‖ ^ K := by
    have h := (lemmaP191 (K := K + 2) (by omega) hτ).2.2.2 (1 - w0) (by linarith) (zW w0 v)
      (norm_zW_lt hw hw1 v).le (one_sub_zW hw v)
    refine h.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) hτ1 (show K ≤ 2 * (K + 2) - 1 by omega)) hCR
  have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ (norm_nonneg _) hτ1))
  have hsum : ∑ k ∈ Finset.range K, aBs w0 k v * τ ^ k =
      aS0 w0 v * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQK N _ (by omega), aBs]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have e : AbS w0 v τ - ∑ k ∈ Finset.range K, aBs w0 k v * τ ^ k =
      aS0 w0 v * (f τ * (cexp R - 1) +
        (f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n)) := by
    rw [AbS_eq hτ hw hw1 K v, hsum]; ring
  rw [e, norm_mul]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K hτ1
  have hE : ‖cexp R - 1‖ ≤ CR * Real.exp CR * ‖τ‖ ^ K := by
    refine (V189.norm_exp_sub_one_le' R).trans ?_
    calc ‖R‖ * Real.exp ‖R‖ ≤ CR * ‖τ‖ ^ K * Real.exp CR := by gcongr
      _ = _ := by ring
  have hfτ := hfB τ (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖aS0 w0 v‖ * ‖f τ * (cexp R - 1) + (f τ - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * τ ^ n)‖
      ≤ Ba * (B * (CR * Real.exp CR * ‖τ‖ ^ K) + 2 * B * ‖τ‖ ^ K) := by
        gcongr
        · exact norm_aS0_le hw hw1 v
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

lemma continuous_A1s (hw : 0 < w0) (hw1 : w0 < 1) {τ : ℂ} (hτ : 0 < τ.re) :
    Continuous fun v : ℝ ↦ A1s w0 v τ := by
  have hz : Continuous fun v : ℝ ↦ zW w0 v := by simp only [zW]; fun_prop
  have h1 : Continuous fun v : ℝ ↦ V210.logPoch (zW w0 v) τ :=
    (V189.continuousOn_logPoch hτ hw.le hw1).comp_continuous hz fun v ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_zW_real hw]
  have h2 : Continuous fun v : ℝ ↦ V210.Li2 (zW w0 v) :=
    continuous_iff_continuousAt.2 fun v ↦
      (hasDerivAt_Li2_zW hw (real_mem_Ud hw hw1 v)).continuousAt.comp (x := v)
        (f := fun v : ℝ ↦ (v : ℂ)) Complex.continuous_ofReal.continuousAt
  have h3 : Continuous fun v : ℝ ↦ I * ((v : ℂ) + LL w0 * I) / 2 := by fun_prop
  exact ((h3.add h1).sub (h2.div_const _)).cexp

lemma continuous_AbS (hw : 0 < w0) (hw1 : w0 < 1) {τ : ℂ} (hτ : 0 < τ.re) :
    Continuous fun v : ℝ ↦ AbS w0 v τ :=
  continuous_const.mul (continuous_A1s hw hw1 hτ)

/-! ### The integrand on the line `ℝ + iL` -/

lemma sW_mul (x : ℂ) : ((sW w0 : ℝ) : ℂ) * cexp (I * (x + LL w0 * I)) = zW w0 x := by
  have e : cexp (LL w0 : ℂ) * cexp (-(LL w0 : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  rw [sW, zW, mul_add, Complex.exp_add,
    show I * ((LL w0 : ℂ) * I) = -(LL w0 : ℂ) by linear_combination (LL w0 : ℂ) * I_sq]
  push_cast
  linear_combination ((w0 : ℂ) * cexp (I * x)) * e

lemma integrand_eq (hw : 0 < w0) (hw1 : w0 < 1) {τ : ℂ} (hτ : 0 < τ.re) (v : ℝ) :
    cexp (I * (v + LL w0 * I) / 2) * cexp (-(v + LL w0 * I) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - ((sW w0 : ℝ) : ℂ) * cexp (I * (v + LL w0 * I)) *
          cexp (-2 * τ) ^ k))⁻¹ =
      cexp (E0 w0 / τ) * (A1s w0 v τ * cexp (PsiS w0 v / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hp := V210.hasProd_q (norm_zW_lt hw hw1 v) (V189.norm_Q_lt hτ)
  simp only [sW_mul]
  rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]
  simp only [A1s, PsiS, ← Complex.exp_add]
  congr 1
  simp only [V210.logPoch]
  field_simp
  ring

/-! ### The constant -/

lemma aS0_zero (hw1 : w0 < 1) : aS0 w0 0 = ((Real.exp (LL w0 / 2) : ℝ) : ℂ) := by
  rw [aS0, zW_zero, log_one_sub hw1, ofReal_exp]
  congr 1
  push_cast
  linear_combination ((LL w0 : ℂ) / 2) * I_sq

lemma const_eq (hw : 0 < w0) (hw1 : w0 < 1) {t : ℝ} (ht : 0 < t) :
    (2 * π * (t : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (2 * π * (t : ℂ) / -PhiPP ((w0 : ℂ) / (1 - w0))) ^ (1 / 2 : ℂ) * aS0 w0 0 =
      (((1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  set b : ℝ := 1 + w0 / (1 - w0) / 2 with hbdef
  have h1w : 0 < 1 - w0 := by linarith
  have h1w2 : 0 < 1 - w0 / 2 := by linarith
  have hb : b = (1 - w0 / 2) / (1 - w0) := by rw [hbdef]; field_simp; ring
  have hb0 : 0 < b := by rw [hb]; positivity
  have h2 : 0 < 2 * π * t := by positivity
  have e1 : (2 * π * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) := by push_cast; ring
  have e2 : 2 * π * (t : ℂ) / -PhiPP ((w0 : ℂ) / (1 - w0)) = ((2 * π * t / b : ℝ) : ℂ) := by
    rw [PhiPP, hbdef]; push_cast; ring
  rw [e2, e1, show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow h2.le,
    ← ofReal_cpow (div_pos h2 hb0).le, aS0_zero hw1, ← ofReal_mul, ← ofReal_mul]
  congr 1
  rw [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos (div_pos h2 hb0), Real.rpow_def_of_pos h1w,
    Real.rpow_def_of_pos h1w2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div h2.ne' hb0.ne', hb, Real.log_div h1w2.ne' h1w.ne', LL]
  ring

/-! ### Lemma P251 -/

/-- **Lemma P251** (the recipe (R) for real `s`): for `0 < w₀ < 1`, `L = −½·log(1 − w₀)`,
`s = w₀e^L` and `y₀ = w₀/(1 − w₀)`, for every `J` there is `C` with
`g_s(t) = e^{(L² + Li₂(w₀))/(2t)}·(1 − w₀)^{1/4}(1 − w₀/2)^{−1/2}·(Σ_{j<J} c_j(y₀)t^j + ε)`,
`|ε| ≤ Ct^J`, for `0 < t ≤ 1`.

[formalises: v213 Lemma P251]

Scope: `g_s` is the series of Lemma P184 (`V189.gc`) at `c = s`; `c_j(y₀)` is the recipe (R)
(`cR`, `MockTheta/RecipeR.lean`). The addendum states the lemma for `0 < s ≤ 1` (`w₀ ∈ (0, 1/φ]`),
with `w₀` the root of `w₀² = s²(1 − w₀)`; here `w₀ ∈ (0, 1)` is the parameter, which covers every
`s > 0` (the integral on the line `ℝ + iL` needs only `|w| = w₀ < 1`). -/
theorem lemmaP251 (hw : 0 < w0) (hw1 : w0 < 1) (J : ℕ) : ∃ C, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
    V189.gc (sW w0) t = cexp (((LL w0 ^ 2 + V189.Li2R w0) / (2 * t) : ℝ)) *
      ((((1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
        (∑ j ∈ Finset.range J, cR ((w0 : ℂ) / (1 - w0)) j * t ^ j + ε)) := by
  set y0 : ℂ := (w0 : ℂ) / (1 - w0) with hy0
  set Kc : ℝ := (1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-(1 / 2) : ℝ)
  have hKc : 0 < Kc := mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by linarith) _)
  set T1 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ 1}
  have hreal : ∀ τ ∈ T1, τ = ((τ.re : ℝ) : ℂ) := fun τ h ↦ Complex.ext (by simp) (by simp [h.1])
  have hSec : ∀ τ ∈ T1, τ ∈ V189.Sec := fun τ h ↦
    ⟨h.2.1, by rw [h.1, abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) h.2.1.le⟩
  have hnorm : ∀ τ ∈ T1, ‖τ‖ = τ.re := fun τ h ↦ by
    conv_lhs => rw [hreal τ h]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2.1]
  have hne : ∀ τ ∈ T1, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.2.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hTall : ∀ τ ∈ T1, ∀ v : ℝ, (PsiS w0 v / τ).re ≤ -((1 / 2) * v ^ 2) / ‖τ‖ := by
    intro τ h v
    rw [hnorm τ h]
    conv_lhs => rw [hreal τ h]
    rw [Complex.div_ofReal_re]
    have := re_PsiS_le hw hw1 v
    exact div_le_div_of_nonneg_right (by linarith) h.2.1.le
  have hβ : deriv (deriv (PsiS w0)) 0 = -(-PhiPP y0) := by
    rw [neg_neg, deriv2_PsiS_zero hw hw1]
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := PsiS w0) (𝔞 := aBs w0) (A := AbS w0)
    (β := -PhiPP y0) (δ := 1) (κ := 1 / 2) (T := T1) one_pos (by norm_num)
    (continuous_PsiS_real hw hw1).continuousOn
    (fun k ↦ (continuous_aBs_real hw hw1 k).continuousOn)
    (analyticAt_PsiS hw hw1) (analyticAt_aBs hw hw1) PsiS_zero (deriv_PsiS_zero hw hw1) hβ hne
    (fun τ h v _ ↦ (hTall τ h v).trans_eq (by ring))
    (fun τ h ↦ (continuous_AbS hw hw1 h.2.1).continuousOn)
    (fun K ↦ by
      obtain ⟨CK, hCK⟩ := amp_bound_s hw hw1 K
      exact ⟨CK, fun τ h v _ ↦ hCK τ (hSec τ h) (by rw [hnorm τ h]; exact h.2.2) v⟩) J
  obtain ⟨C0, hC0⟩ := amp_bound_s hw hw1 0
  -- the coefficients are the recipe (R)
  have hχ := tay_chi_eq (w0 := (w0 : ℂ)) (a := -(LL w0 * I)) (slit_w0 hw1)
    (analyticAt_PsiS hw hw1) PsiS_zero (deriv_PsiS_zero hw hw1)
    (by filter_upwards [ev_Ud hw hw1] with x hx; exact hasDerivAt_PsiS hw hx)
  set g : ℂ → ℂ := fun x ↦ I * (x + LL w0 * I) / 2 - Complex.log (1 - (w0 : ℂ) * cexp (I * x)) / 2
  have hg : AnalyticAt ℂ g 0 := by
    have : AnalyticAt ℂ (fun x ↦ Complex.log (1 - (w0 : ℂ) * cexp (I * x))) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun x : ℂ ↦ 1 - (w0 : ℂ) * cexp (I * x)) 0).clog
        (by simpa using slit_w0 hw1)
    simp only [g]; fun_prop
  have hdg : ∀ᶠ x in 𝓝 0, HasDerivAt g (I / 2 * (1 + Lw (w0 : ℂ) 0 x)) x := by
    filter_upwards [eventually_slit (slit_w0 hw1)] with x hx
    have h1 : HasDerivAt (fun x : ℂ ↦ I * (x + LL w0 * I) / 2) (I / 2) x := by
      have := (((hasDerivAt_id' x).add_const ((LL w0 : ℂ) * I)).const_mul I).div_const 2
      rw [mul_one] at this; exact this
    convert h1.sub ((hasDerivAt_logw hx).div_const 2) using 1; ring
  have hw0 : (w0 : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have ha : ∀ k, tay (aBs w0 k) = C (aS0 w0 0) * rescale I (ampR y0 k) := fun k ↦
    tay_amp_eq hw0 hg hdg k
  have hc0 : ∀ j, lapCoef (PsiS w0) (-PhiPP y0) (aBs w0) j = aS0 w0 0 * cR y0 j :=
    lapCoef_eq_cR (analyticAt_chi (analyticAt_PsiS hw hw1)) (analyticAt_aBs hw hw1) hχ ha
  -- the main estimate
  set Ct := C0 * (J.factorial * (2 / (1 / 2)) ^ J) * √(2 * π / (1 / 2))
  set K0 := (|C1| + Ct) / (√(2 * π) * Kc)
  refine ⟨K0, fun t ht ht1 ↦ ?_⟩
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hE : (((LL w0 ^ 2 + V189.Li2R w0) / (2 * t) : ℝ) : ℂ) = (E0 w0 : ℂ) / t := by
    rw [E0]; push_cast; field_simp
  set τ : ℂ := (t : ℂ) with hτdef
  have hτT : τ ∈ T1 := ⟨by simp [τ], by simp [τ, ht], by simp [τ, ht1]⟩
  have hT : ‖τ‖ = t := by rw [hnorm τ hτT]; simp [τ]
  have hτre : 0 < τ.re := hτT.2.1
  obtain ⟨-, hL⟩ := hC1 τ hτT (by rw [hT]; exact ht1)
  rw [hT] at hL
  set h : ℝ → ℂ := fun v ↦ AbS w0 v τ * cexp (PsiS w0 v / τ) with hh
  have hcont : Continuous h :=
    (continuous_AbS hw hw1 hτre).mul ((continuous_PsiS_real hw hw1).div_const τ).cexp
  have hb : ∀ v, ‖h v‖ ≤ C0 * Real.exp (-((1 / 2) * v ^ 2) / t) := fun v ↦ by
    have h1 : ‖AbS w0 v τ‖ ≤ C0 := by
      simpa using hC0 τ (hSec τ hτT) (by rw [hT]; exact ht1) v
    have h3 : ‖cexp (PsiS w0 v / τ)‖ ≤ Real.exp (-((1 / 2) * v ^ 2) / t) := by
      rw [Complex.norm_exp, ← hT]
      exact Real.exp_le_exp.2 (hTall τ hτT v)
    simp only [hh, norm_mul]
    exact mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have htail := tail_J (by norm_num) ht J hcont hb
  have hc' : ‖((sW w0 : ℝ) : ℂ)‖ * Real.exp (-LL w0) < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < sW w0 from mul_pos hw (Real.exp_pos _)), sW,
      mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact hw1
  have hg' : V189.gc (sW w0) τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) *
      (cexp (E0 w0 / τ) * ∫ v, h v) := by
    have e : ∫ v, h v = cexp (τ / 8) * ∫ v, A1s w0 v τ * cexp (PsiS w0 v / τ) := by
      rw [← integral_const_mul]; congr 1; funext v; simp only [hh, AbS]; ring
    rw [V189.gc_eq_integral_line' (L := LL w0) hc' hτre,
      integral_congr_ae (ae_of_all _ fun v ↦ integrand_eq hw hw1 hτre v), integral_const_mul, e]
    ring
  set P := (2 * π * τ / -PhiPP y0) ^ (1 / 2 : ℂ)
  set S := ∑ j ∈ Finset.range J, cR y0 j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef (PsiS w0) (-PhiPP y0) (aBs w0) j * τ ^ j =
      aS0 w0 0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc0 j]; ring
  rw [hS] at hL
  set err := (∫ v, h v) - P * (aS0 w0 0 * S) with herrdef
  have herr : ‖err‖ ≤ (|C1| + Ct) * (t ^ J * √t) := by
    have e : err = ((∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v) +
        ((∫ v in (-1 : ℝ)..1, h v) - P * (aS0 w0 0 * S)) := by rw [herrdef]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : C1 * (t ^ J * √t) ≤ |C1| * (t ^ J * √t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hCt : C0 * (J.factorial * (2 / (1 / 2)) ^ J) * √(2 * π / (1 / 2)) * (t ^ J * √t) =
      Ct * (t ^ J * √t) := rfl
    rw [hCt] at htail
    linarith
  have hm := const_eq hw hw1 ht
  have hKcc : ((Kc : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hKc.ne'
  rw [hE]
  refine ⟨(2 * π * τ) ^ (-(1 / 2 : ℂ)) * err / (Kc : ℂ), ?_, ?_⟩
  · have h3 : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ = (√(2 * π) * √t)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, hT, ← Real.sqrt_mul (by positivity)]
    have hKn : ‖((Kc : ℝ) : ℂ)‖ = Kc := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKc]
    have hsT : 0 < √t := Real.sqrt_pos.2 ht
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    calc _ = (√(2 * π) * √t)⁻¹ * ‖err‖ / Kc := by rw [norm_div, norm_mul, h3, hKn]
      _ ≤ (√(2 * π) * √t)⁻¹ * ((|C1| + Ct) * (t ^ J * √t)) / Kc := by gcongr
      _ = K0 * t ^ J := by simp only [K0]; field_simp
  · have key : ((Kc : ℝ) : ℂ) * (S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * err / (Kc : ℂ)) =
        (Kc : ℂ) * S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * err := by field_simp
    rw [hg', show ∫ v, h v = err + P * (aS0 w0 0 * S) by rw [herrdef]; ring, key]
    linear_combination (cexp (E0 w0 / τ) * S) * hm

end MockTheta.V213.P251
