module

public import MockTheta.Z5P252d
import Mathlib.Tactic

/-!
# v213 Lemma P252 for general `A`, `B`, part 5: the amplitude near the saddle

As `MockTheta/LemmaP252e.lean`: for `μ = μ* + v`, `x = e^{−μ} = Xe^{−v}`,
`𝒢(μ, h) = e^{g(v)}·e^{Σ_m q_m(x)h^m}·e^{−R}/(Q̃; Q̃)_∞` with `g(v) = −B(μ* + v) − ½log(1 − x)`, so
`𝒢(μ* + v, h) = Σ_{k<K} 𝔞_k(v)h^k + O(h^K)` uniformly for `|v| ≤ μ*/4`; the Taylor coefficients
are those of the recipe (S) at `(A, B; y)`, `y = X/(1 − X)`, and Lemma P190 gives the expansion of
the central integral, with `κ = (A + Xe^{−μ*/4})/2` from `Ψ(μ* + v) ≤ Ψ* − Av²/2 − X·E(v)`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.Z5.P252

open MockTheta.V190 MockTheta.V213
open MockTheta.V213.P252 (Qt norm_inv_Qt_le QG QG_eq iteratedDeriv_expQG qg
  norm_inv_Qt_sub_one_le LE hasDerivAt_LE hasDerivAt_logE eventually_slitE lapCoef_eq_fgauss
  norm_cexp_neg_lt slit_one_sub qg_eq)

variable {P : Prm}

/-! ### The phase and the amplitude in `v = μ − μ*` -/

/-- `x₀ = X`. -/
def x0c (P : Prm) : ℂ := (P.X : ℂ)

/-- `g(v) = −B(μ* + v) − ½·log(1 − x₀e^{−v})`. -/
def gA (P : Prm) (v : ℂ) : ℂ := -P.B * (mu P + v) - Complex.log (1 - x0c P * cexp (-v)) / 2

/-- `𝔞_k(v) = e^{g(v)}·e_k(q(x₀e^{−v}))`. -/
def aq (P : Prm) (k : ℕ) (v : ℂ) : ℂ := cexp (gA P v) * eRec (qg (x0c P * cexp (-v))) k

lemma cexp_μs_add (v : ℂ) :
    cexp (-((mu P : ℂ) + v)) = x0c P * cexp (-v) := by
  rw [neg_add, Complex.exp_add, x0c, ← exp_neg_mu P, ofReal_exp, ofReal_neg]

lemma x_real (v : ℝ) : x0c P * cexp (-(v : ℂ)) = ((P.X * Real.exp (-v) : ℝ) : ℂ) := by
  rw [x0c, ofReal_mul, ofReal_exp, ofReal_neg]

/-- `𝒢(μ* + v, h) = e^{g(v)}·e^{Q(x, h)}·e^{−R}/(Q̃; Q̃)_∞`. -/
lemma Gq_eq {h : ℝ} (hh : 0 < h) (K : ℕ) {v : ℂ}
    (hx : ‖x0c P * cexp (-v)‖ < 1) :
    Gq P h (mu P + v) = cexp (gA P v) * cexp (QG (K + 1) (x0c P * cexp (-v)) h) *
      cexp (-RK (K + 2) (x0c P * cexp (-v)) ((h : ℂ) / 2)) * (Qt h)⁻¹ := by
  set x := x0c P * cexp (-v)
  have hτ : ((h : ℂ) / 2) ∈ V189.Sec := by
    have e1 : ((h : ℂ) / 2).re = h / 2 := by rw [Complex.div_ofNat_re, ofReal_re]
    have e2 : ((h : ℂ) / 2).im = 0 := by rw [Complex.div_ofNat_im, ofReal_im, zero_div]
    refine ⟨?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1, e2, abs_zero]; positivity
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hR : V189.Rrem x ((h : ℂ) / 2) = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * ((h : ℂ) / 2)) ^ (2 * j + 1) * Lneg (2 * j) x +
        RK (K + 2) x ((h : ℂ) / 2) := by
    simp only [RK, show K + 2 - 1 = K + 1 by omega]; ring
  rw [Gq, cexp_μs_add, V189.logPoch_formula hτ hx, hR, QG_eq, gA, div_eq_mul_inv,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [show 2 * ((h : ℂ) / 2) = h by ring]
  field_simp
  ring

/-! ### Bounds for `|v| ≤ μ*/4` -/

/-- `ρ = Xe^{μ*/4} = e^{−3μ*/4}`, the largest `x`. -/
def ρq (P : Prm) : ℝ := P.X * Real.exp (δ0 P)

lemma ρq_pos : 0 < ρq P := mul_pos P.hX0 (Real.exp_pos _)

lemma ρq_lt : ρq P < 1 := by
  rw [ρq, δ0_eq, ← exp_neg_mu P, ← Real.exp_add]
  exact Real.exp_lt_one_iff.2 (by linarith [mu_pos P])

lemma x_bounds {v : ℝ} (hv : |v| ≤ δ0 P) :
    0 < P.X * Real.exp (-v) ∧ P.X * Real.exp (-v) ≤ ρq P := by
  refine ⟨mul_pos P.hX0 (Real.exp_pos _), ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_abs_le v]))
    P.hX0.le

lemma norm_x_le {v : ℝ} (hv : |v| ≤ δ0 P) :
    ‖x0c P * cexp (-(v : ℂ))‖ ≤ ρq P := by
  obtain ⟨h0, h1⟩ := x_bounds hv
  rw [x_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1

lemma one_sub_x_ge {v : ℝ} (hv : |v| ≤ δ0 P) :
    1 - ρq P ≤ ‖1 - x0c P * cexp (-(v : ℂ))‖ := by
  have := norm_sub_norm_le (1 : ℂ) (x0c P * cexp (-(v : ℂ)))
  rw [norm_one] at this
  linarith [norm_x_le hv]

/-- The bound of `Li_{−n}` for `x ≤ ρ`. -/
def LBq (P : Prm) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1),
  (ρq P / (1 - ρq P)) ^ (i + 1) * ‖DN i (fun x ↦ x ^ n) 1‖

lemma norm_Lneg_le_q (n : ℕ) {v : ℝ} (hv : |v| ≤ δ0 P) :
    ‖Lneg n (x0c P * cexp (-(v : ℂ)))‖ ≤ LBq P n := by
  have hρ := ρq_lt (P := P)
  have hy : ‖x0c P * cexp (-(v : ℂ)) / (1 - x0c P * cexp (-(v : ℂ)))‖ ≤
      ρq P / (1 - ρq P) := by
    rw [norm_div]
    exact div_le_div₀ (ρq_pos).le (norm_x_le hv) (by linarith)
      (one_sub_x_ge hv)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr

lemma LBq_nonneg (n : ℕ) : 0 ≤ LBq P n :=
  Finset.sum_nonneg fun i _ ↦ by
    have : 0 ≤ ρq P / (1 - ρq P) := div_nonneg (ρq_pos).le (by linarith [ρq_lt (P := P)])
    positivity

/-- The bound of `q_m`. -/
def QBq (P : Prm) (m : ℕ) : ℝ := 1 / 24 + ‖bc ((m + 1) / 2)‖ * LBq P (m - 1)

lemma norm_qg_le (m : ℕ) {v : ℝ} (hv : |v| ≤ δ0 P) :
    ‖qg (x0c P * cexp (-(v : ℂ))) m‖ ≤ QBq P m := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · rw [norm_mul]
    split_ifs
    · rw [norm_neg]; gcongr; exact norm_Lneg_le_q _ hv
    · rw [norm_zero, zero_mul]
      have := LBq_nonneg (P := P) (m - 1)
      positivity

/-- The bound of `Σ_{m<2N} q_mz^m` for `‖z‖ ≤ 2`. -/
def SQq (P : Prm) (N : ℕ) : ℝ := ∑ m ∈ Finset.range (2 * N), QBq P m * 2 ^ m

lemma norm_QG_le (N : ℕ) {v : ℝ} (hv : |v| ≤ δ0 P) {z : ℂ}
    (hz : ‖z‖ ≤ 2) : ‖QG N (x0c P * cexp (-(v : ℂ))) z‖ ≤ SQq P N := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (norm_qg_le m hv)
  · exact norm_qg_le m hv

lemma norm_gA_le {v : ℝ} (hv : |v| ≤ δ0 P) :
    ‖cexp (gA P v)‖ ≤ Real.exp (|P.B| * (2 * mu P) - Real.log (1 - ρq P) / 2) := by
  rw [gA, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (-(P.B : ℂ) * ((mu P : ℂ) + v)).re = -P.B * (mu P + v) := by simp
  have h2 : (Complex.log (1 - x0c P * cexp (-(v : ℂ))) / 2).re =
      Real.log ‖1 - x0c P * cexp (-(v : ℂ))‖ / 2 := by simp [Complex.log_re]
  rw [Complex.sub_re, h1, h2]
  have h3 : Real.log (1 - ρq P) ≤ Real.log ‖1 - x0c P * cexp (-(v : ℂ))‖ :=
    Real.log_le_log (by linarith [ρq_lt (P := P)]) (one_sub_x_ge hv)
  have h4 : 0 ≤ mu P + v ∧ mu P + v ≤ 2 * mu P := by
    have := mu_pos P; rw [δ0_eq] at hv
    constructor <;> linarith [neg_abs_le v, le_abs_self v]
  have h5 : -P.B * (mu P + v) ≤ |P.B| * (2 * mu P) := by
    have : -P.B * (mu P + v) ≤ |P.B| * (mu P + v) := by
      have := neg_abs_le P.B
      nlinarith [h4.1]
    have : |P.B| * (mu P + v) ≤ |P.B| * (2 * mu P) := mul_le_mul_of_nonneg_left h4.2 (abs_nonneg _)
    linarith
  linarith

/-- **The amplitude expansion**: `𝒢(μ* + v, h) = Σ_{k<K} 𝔞_k(v)h^k + O(h^K)` for `|v| ≤ μ*/4`. -/
lemma amp_bound_q (K : ℕ) : ∃ CK, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ v : ℝ, |v| ≤ δ0 P →
      ‖Gq P h (mu P + v) - ∑ k ∈ Finset.range K, aq P k v * (h : ℂ) ^ k‖ ≤ CK * h ^ K := by
  set N := K + 1
  set B := Real.exp (SQq P N)
  set Ba := Real.exp (|P.B| * (2 * mu P) - Real.log (1 - ρq P) / 2)
  have hρ := ρq_lt (P := P)
  set CR := CP191 (K + 2) / (1 - ρq P) ^ (2 * (K + 2) - 1)
  have hCR : 0 ≤ CR := by
    unfold CR CP191 EN
    have : 0 < 1 - ρq P := by linarith
    positivity
  set CQ := 4 * Real.exp 2 * K.factorial
  refine ⟨Ba * (B * (CR * Real.exp CR * Real.exp 2 + CQ) + 2 * B), fun h hh hh1 v hv ↦ ?_⟩
  set x := x0c P * cexp (-(v : ℂ))
  have hx1 : ‖x‖ < 1 := (norm_x_le hv).trans_lt hρ
  set f : ℂ → ℂ := fun z ↦ cexp (QG N x z)
  have hf : Differentiable ℂ f := by unfold f QG; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_QG_le N hv hz))
  set R := RK (K + 2) x ((h : ℂ) / 2)
  have hτ : ((h : ℂ) / 2) ∈ V189.Sec := by
    have e1 : ((h : ℂ) / 2).re = h / 2 := by rw [Complex.div_ofNat_re, ofReal_re]
    have e2 : ((h : ℂ) / 2).im = 0 := by rw [Complex.div_ofNat_im, ofReal_im, zero_div]
    refine ⟨?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1, e2, abs_zero]; positivity
  have hτn : ‖(h : ℂ) / 2‖ ≤ h := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, Complex.norm_ofNat]
    linarith
  have hR : ‖R‖ ≤ CR * h ^ K := by
    have h1 := (lemmaP191 (K := K + 2) (by omega) hτ).2.2.2 (1 - ρq P) (by linarith) x
      hx1.le (one_sub_x_ge hv)
    refine h1.trans ?_
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ hCR
    calc ‖(h : ℂ) / 2‖ ^ (2 * (K + 2) - 1) ≤ h ^ (2 * (K + 2) - 1) := by gcongr
      _ ≤ h ^ K := pow_le_pow_of_le_one hh.le hh1 (by omega)
  have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ hh.le hh1))
  have hsum : ∑ k ∈ Finset.range K, aq P k v * (h : ℂ) ^ k =
      cexp (gA P v) * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * (h : ℂ) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQG N _ (by omega), aq]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    ring
  set Qi := (Qt h)⁻¹
  have e : Gq P h (mu P + v) - ∑ k ∈ Finset.range K, aq P k v * (h : ℂ) ^ k =
      cexp (gA P v) * (f h * (cexp (-R) * Qi - 1) +
        (f h - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * (h : ℂ) ^ n)) := by
    rw [Gq_eq hh K hx1, hsum]; ring
  rw [e, norm_mul]
  have hhn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K (τ := (h : ℂ)) (by rw [hhn]; exact hh1)
  rw [hhn] at hT
  have hE : ‖cexp (-R) - 1‖ ≤ CR * Real.exp CR * h ^ K := by
    refine (V189.norm_exp_sub_one_le' (-R)).trans ?_
    rw [norm_neg]
    calc ‖R‖ * Real.exp ‖R‖ ≤ CR * h ^ K * Real.exp CR := by gcongr
      _ = _ := by ring
  have hQi : ‖Qi‖ ≤ Real.exp 2 := norm_inv_Qt_le hh hh1
  have hQ1 : ‖Qi - 1‖ ≤ CQ * h ^ K := norm_inv_Qt_sub_one_le hh hh1 K
  have hEQ : ‖cexp (-R) * Qi - 1‖ ≤ (CR * Real.exp CR * Real.exp 2 + CQ) * h ^ K := by
    have e2 : cexp (-R) * Qi - 1 = (cexp (-R) - 1) * Qi + (Qi - 1) := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖cexp (-R) - 1‖ * ‖Qi‖ + ‖Qi - 1‖ ≤ CR * Real.exp CR * h ^ K * Real.exp 2 +
        CQ * h ^ K := by gcongr
      _ = _ := by ring
  have hfτ := hfB h (by rw [hhn]; linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖cexp (gA P v)‖ * ‖f h * (cexp (-R) * Qi - 1) + (f h - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * (h : ℂ) ^ n)‖
      ≤ Ba * (B * ((CR * Real.exp CR * Real.exp 2 + CQ) * h ^ K) + 2 * B * h ^ K) := by
        gcongr
        · exact norm_gA_le hv
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

/-! ### The phase `Ψ(μ* + v) − Ψ*` -/

/-- `Ψ_v(v) = Ψ(μ* + v) − Ψ*`. -/
def Psv (P : Prm) (v : ℂ) : ℂ := PsiQ P (mu P + v) - Pst P

/-- `y = x₀/(1 − x₀) = X/(1 − X)`. -/
def yS (P : Prm) : ℂ := x0c P / (1 - x0c P)

/-- `D = A + y = −Ψ″(μ*)`. -/
def Dq (P : Prm) : ℂ := P.A + yS P

lemma hasDerivAt_PsiQ {μ : ℂ} (hμ : 0 < μ.re) :
    HasDerivAt (PsiQ P) (ls P - P.A * μ - Complex.log (1 - cexp (-μ))) μ := by
  have hx := norm_cexp_neg_lt hμ
  have hx0 : cexp (-μ) ≠ 0 := Complex.exp_ne_zero _
  have h1 := (V189.hasDerivAt_Li2_series hx).comp μ ((hasDerivAt_neg μ).cexp)
  have h2 : HasDerivAt (fun μ : ℂ ↦ μ * ls P - P.A * μ ^ 2 / 2 + π ^ 2 / 6)
      (ls P - P.A * μ) μ := by
    have := (((hasDerivAt_id μ).mul_const (ls P : ℂ)).sub
      (((hasDerivAt_pow 2 μ).const_mul (P.A : ℂ)).div_const 2)).add_const ((π : ℂ) ^ 2 / 6)
    convert this using 1
    · rfl
    · simp; ring
  have h3 := h2.sub h1
  convert h3 using 1
  · rfl
  rw [V189.fL_eq hx0]
  field_simp

/-- The region `Re(μ* + v) > 0`. -/
def U1 (P : Prm) : Set ℂ := {v | 0 < ((mu P : ℂ) + v).re}

lemma isOpen_U1 : IsOpen (U1 P) := isOpen_lt continuous_const (by fun_prop)

lemma real_mem_U1 {v : ℝ} (hv : |v| ≤ δ0 P) : (v : ℂ) ∈ U1 P := by
  simp only [U1, Set.mem_ofPred_eq, add_re, ofReal_re]
  have := mu_pos P; rw [δ0_eq] at hv; linarith [neg_abs_le v]

lemma zero_mem_U1 : (0 : ℂ) ∈ U1 P := by
  simpa using real_mem_U1 (v := 0) (by simp [(δ0_pos P).le])

lemma hasDerivAt_Psv {v : ℂ} (hv : v ∈ U1 P) :
    HasDerivAt (Psv P)
      ((ls P - P.A * mu P) - P.A * v - Complex.log (1 - x0c P * cexp (-v))) v := by
  have h := ((hasDerivAt_PsiQ (P := P) hv).comp_const_add (mu P : ℂ) v).sub_const
    (Pst P : ℂ)
  rw [cexp_μs_add] at h
  convert h using 1
  · rfl
  ring

lemma differentiableOn_Psv : DifferentiableOn ℂ (Psv P) (U1 P) :=
  fun _ hv ↦ (hasDerivAt_Psv hv).differentiableAt.differentiableWithinAt

lemma analyticAt_Psv : AnalyticAt ℂ (Psv P) 0 :=
  (differentiableOn_Psv).analyticAt (isOpen_U1.mem_nhds (zero_mem_U1))

lemma Psv_ofReal (v : ℝ) : Psv P v = ((PsiR P (mu P + v) - Pst P : ℝ) : ℂ) := by
  rw [Psv, show ((mu P : ℂ) + v) = ((mu P + v : ℝ) : ℂ) by push_cast; ring, PsiQ_ofReal]
  push_cast; ring

lemma Psv_zero : Psv P 0 = 0 := by
  simpa [Pst] using Psv_ofReal (P := P) 0

lemma one_sub_x0c : 1 - x0c P = ((1 - P.X : ℝ) : ℂ) := by rw [x0c]; push_cast; ring

lemma deriv_Psv_zero : deriv (Psv P) 0 = 0 := by
  rw [(hasDerivAt_Psv (zero_mem_U1)).deriv, neg_zero, Complex.exp_zero, mul_one,
    one_sub_x0c, ← ofReal_log (by linarith [P.hX1]), ls]
  push_cast; ring

lemma slit_x0c : 1 - x0c P ∈ slitPlane := by
  rw [one_sub_x0c]; exact ofReal_mem_slitPlane.2 (by linarith [P.hX1])

lemma deriv2_Psv_zero : deriv (deriv (Psv P)) 0 = -Dq P := by
  have hev : deriv (Psv P) =ᶠ[𝓝 0]
      fun v ↦ (ls P - P.A * mu P) - P.A * v - Complex.log (1 - x0c P * cexp (-v)) :=
    Filter.eventually_of_mem (isOpen_U1.mem_nhds (zero_mem_U1))
      fun v hv ↦ (hasDerivAt_Psv hv).deriv
  have hs : 1 - x0c P * cexp (-0) ∈ slitPlane := by simpa using slit_x0c
  have hd := ((hasDerivAt_const (0 : ℂ) ((ls P : ℂ) - P.A * mu P)).sub
    ((hasDerivAt_id (0 : ℂ)).const_mul (P.A : ℂ))).sub (hasDerivAt_logE hs)
  rw [hev.deriv_eq]
  refine hd.deriv.trans ?_
  rw [Dq, yS, V213.P252.LE, Lneg_zero]
  simp
  ring

/-! ### The amplitude coefficients -/

/-- The region `|x₀e^{−v}| < 1`. -/
def Vq (P : Prm) : Set ℂ := {v | ‖x0c P * cexp (-v)‖ < 1}

lemma isOpen_Vq : IsOpen (Vq P) := isOpen_lt (by fun_prop) continuous_const

lemma real_mem_Vq {v : ℝ} (hv : |v| ≤ δ0 P) : (v : ℂ) ∈ Vq P :=
  (norm_x_le hv).trans_lt (ρq_lt (P := P))

lemma zero_mem_Vq : (0 : ℂ) ∈ Vq P := by
  simpa using real_mem_Vq (v := 0) (by simp [(δ0_pos P).le])

lemma differentiableAt_aq (k : ℕ) {v : ℂ} (hv : v ∈ Vq P) : DifferentiableAt ℂ (aq P k) v := by
  have hx : ‖x0c P * cexp (-v)‖ < 1 := hv
  have hne : x0c P * cexp (-v) ≠ 1 := fun h ↦ by rw [h, norm_one] at hx; exact lt_irrefl _ hx
  have h1 : DifferentiableAt ℂ (fun v ↦ Complex.log (1 - x0c P * cexp (-v))) v :=
    (by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ 1 - x0c P * cexp (-v)) v).clog
      (slit_one_sub hx)
  have hg : DifferentiableAt ℂ (gA P) v := by unfold gA; fun_prop
  refine hg.cexp.mul (differentiableAt_eRec (q := fun y m ↦ qg (x0c P * cexp (-y)) m)
    (fun m ↦ ?_) k)
  have := (hasDerivAt_LE (x0c P) (m - 1) hne).differentiableAt
  rw [qg_eq]
  fun_prop

lemma analyticAt_aq (k : ℕ) : AnalyticAt ℂ (aq P k) 0 :=
  DifferentiableOn.analyticAt (fun _ hv ↦ (differentiableAt_aq k hv).differentiableWithinAt)
    (isOpen_Vq.mem_nhds (zero_mem_Vq))

lemma lapCoef_q (j : ℕ) :
    lapCoef (Psv P) (Dq P) (aq P) j = cexp (gA P 0) * aS P.A P.B (yS P) j := by
  have hχ := tay_chiS_eq (x0 := x0c P) (c := ls P - P.A * mu P) (A := (P.A : ℂ)) (slit_x0c)
    (analyticAt_Psv) Psv_zero (deriv_Psv_zero)
    (Filter.eventually_of_mem (isOpen_U1.mem_nhds (zero_mem_U1))
      fun v hv ↦ hasDerivAt_Psv hv)
  have hX1 : x0c P ≠ 1 := fun h ↦ by
    have := slit_x0c (P := P); rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl
  have hg : AnalyticAt ℂ (gA P) 0 := by
    have : AnalyticAt ℂ (fun v ↦ Complex.log (1 - x0c P * cexp (-v))) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun v : ℂ ↦ 1 - x0c P * cexp (-v)) 0).clog
        (by simpa using slit_x0c)
    unfold gA; fun_prop
  have hdg : ∀ᶠ v in 𝓝 0, HasDerivAt (gA P) (-(P.B : ℂ) - LE (x0c P) 0 v / 2) v := by
    filter_upwards [eventually_slitE (slit_x0c (P := P))] with v hv
    have h1 : HasDerivAt (fun v : ℂ ↦ -(P.B : ℂ) * ((mu P : ℂ) + v)) (-(P.B : ℂ)) v := by
      have := ((hasDerivAt_id v).const_add (mu P : ℂ)).const_mul (-(P.B : ℂ))
      convert this using 1
      · rfl
      · ring
    convert h1.sub ((hasDerivAt_logE hv).div_const 2) using 1
    · rfl
  have ha : ∀ k, tay (aq P k) = PowerSeries.C (cexp (gA P 0)) *
      PowerSeries.rescale (-1 : ℂ) (ampS P.B (yS P) k) := fun k ↦
    tay_ampS_eq hX1 hg hdg k
  exact lapCoef_eq_fgauss (analyticAt_chi (analyticAt_Psv)) (analyticAt_aq) hχ ha j

/-! ### The Laplace method on `[μ* − δ₀, μ* + δ₀]` -/

/-- `e^{−t}t²/2 ≤ E(t)` for `t ≥ 0`. -/
lemma Ef_ge_pos {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) * t ^ 2 / 2 ≤ Ef t := by
  set f : ℝ → ℝ := fun t ↦ Ef t - Real.exp (-t) * t ^ 2 / 2
  have hd : ∀ t, HasDerivAt f (1 - Real.exp (-t) * (1 + t - t ^ 2 / 2)) t := fun t ↦ by
    have h1 := (hasDerivAt_neg t).exp
    have h2 := ((h1.sub_const 1).add (hasDerivAt_id t)).sub
      ((h1.mul (hasDerivAt_pow 2 t)).div_const 2)
    convert h2 using 1
    · funext t; simp [f, Ef]
    · simp; ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have h1 := Real.quadratic_le_exp_of_nonneg (le_of_lt ht)
    have h2 : 1 + t - t ^ 2 / 2 ≤ Real.exp t := by nlinarith
    have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-t)
    nlinarith
  have := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [f, Ef] at this
  simp only [Ef]
  simp at this
  linarith

/-- `e^{−δ}v²/2 ≤ E(v)` for `|v| ≤ δ`. -/
lemma Ef_quad {δ v : ℝ} (hδ : 0 ≤ δ) (hv : |v| ≤ δ) : Real.exp (-δ) * v ^ 2 / 2 ≤ Ef v := by
  have he : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rcases le_total 0 v with h0 | h0
  · have h1 := Ef_ge_pos h0
    have h2 : Real.exp (-δ) ≤ Real.exp (-v) :=
      Real.exp_le_exp.2 (by linarith [le_abs_self v])
    have : Real.exp (-δ) * v ^ 2 / 2 ≤ Real.exp (-v) * v ^ 2 / 2 := by
      have := sq_nonneg v; gcongr
    linarith
  · have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ -v by linarith)
    have : Real.exp (-δ) * v ^ 2 / 2 ≤ v ^ 2 / 2 := by
      have := sq_nonneg v; nlinarith
    unfold Ef
    nlinarith

/-- **Lemma P190 for the central part**: `∫_{−δ₀}^{δ₀} 𝒢(μ* + v, h)e^{Ψ_v(v)/h}dv =
(2πh/D)^{1/2}·e^{g(0)}·(Σ_{j<J} a_j(A, B; y)h^j) + O(h^{J + 1/2})`. -/
theorem laplace_q (J : ℕ) : ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ‖(∫ v in (-δ0 P)..(δ0 P), Gq P h (mu P + v) * cexp (Psv P v / h)) -
      (2 * π * (h : ℂ) / Dq P) ^ (1 / 2 : ℂ) *
        (cexp (gA P 0) * ∑ j ∈ Finset.range J, aS P.A P.B (yS P) j * (h : ℂ) ^ j)‖ ≤
      C * (h ^ J * √h) := by
  set κ := (P.A + P.X * Real.exp (-δ0 P)) / 2
  have hκ : 0 < κ := by
    have := P.hA; have := P.hX0; have := Real.exp_pos (-δ0 P); simp only [κ]; positivity
  set T1 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ 1}
  have hreal : ∀ τ ∈ T1, τ = ((τ.re : ℝ) : ℂ) := fun τ h ↦ Complex.ext (by simp) (by simp [h.1])
  have hnorm : ∀ τ ∈ T1, ‖τ‖ = τ.re := fun τ h ↦ by
    conv_lhs => rw [hreal τ h]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2.1]
  have hne : ∀ τ ∈ T1, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.2.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hTall : ∀ τ ∈ T1, ∀ v : ℝ, |v| ≤ δ0 P →
      (Psv P v / τ).re ≤ -κ * v ^ 2 / ‖τ‖ := by
    intro τ h v hv
    rw [hnorm τ h]
    conv_lhs => rw [hreal τ h]
    rw [Psv_ofReal, ← ofReal_div, ofReal_re]
    have hv' : -mu P ≤ v := by
      have := mu_pos P; rw [δ0_eq] at hv; linarith [neg_abs_le v]
    have h1 := PsiR_le P hv'
    have h2 := Ef_quad (δ0_pos P).le hv
    have h3 : P.X * (Real.exp (-δ0 P) * v ^ 2 / 2) ≤ P.X * Ef v :=
      mul_le_mul_of_nonneg_left h2 P.hX0.le
    refine div_le_div_of_nonneg_right ?_ h.2.1.le
    simp only [κ]; unfold Pst; nlinarith
  have hΨc : ContinuousOn (fun v : ℝ ↦ Psv P v) (Icc (-δ0 P) (δ0 P)) := fun v hv ↦
    ((differentiableOn_Psv).differentiableAt (isOpen_U1.mem_nhds
      (real_mem_U1 (abs_le.2 hv)))).continuousAt.comp continuous_ofReal.continuousAt
      |>.continuousWithinAt
  have h𝔞c : ∀ k, ContinuousOn (fun v : ℝ ↦ aq P k v) (Icc (-δ0 P) (δ0 P)) := fun k v hv ↦
    ((differentiableAt_aq k (real_mem_Vq (abs_le.2 hv))).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hAc : ∀ τ ∈ T1, ContinuousOn (fun v : ℝ ↦ Gq P τ.re (mu P + v))
      (Icc (-δ0 P) (δ0 P)) := fun τ hτ v hv ↦ by
    have hU := real_mem_U1 (abs_le.2 hv)
    have h1 : DifferentiableAt ℂ (Gq P τ.re) ((mu P : ℂ) + v) := differentiableAt_Gq P hτ.2.1 hU
    have h2 : ContinuousAt (fun v : ℝ ↦ (mu P : ℂ) + v) v := by fun_prop
    exact (h1.continuousAt.comp (f := fun v : ℝ ↦ (mu P : ℂ) + v) h2).continuousWithinAt
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := Psv P) (𝔞 := aq P)
    (A := fun v τ ↦ Gq P τ.re (mu P + v)) (β := Dq P) (δ := δ0 P) (κ := κ) (T := T1)
    (δ0_pos P) hκ hΨc h𝔞c (analyticAt_Psv) (analyticAt_aq) Psv_zero
    (deriv_Psv_zero) (deriv2_Psv_zero) hne hTall hAc (fun K ↦ by
      obtain ⟨CK, hCK⟩ := amp_bound_q K
      refine ⟨CK, fun τ hτ v hv ↦ ?_⟩
      have := hCK τ.re hτ.2.1 hτ.2.2 v hv
      rw [hnorm τ hτ]
      conv_lhs => rw [hreal τ hτ]
      simpa using this) J
  refine ⟨C1, fun h hh hh1 ↦ ?_⟩
  have hT : (h : ℂ) ∈ T1 := ⟨by simp, by simp [hh], by simp [hh1]⟩
  have hn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  obtain ⟨-, hL⟩ := hC1 h hT (by rw [hn]; exact hh1)
  rw [hn] at hL
  simp only [ofReal_re] at hL
  have hS : ∑ j ∈ Finset.range J, lapCoef (Psv P) (Dq P) (aq P) j * (h : ℂ) ^ j =
      cexp (gA P 0) * ∑ j ∈ Finset.range J, aS P.A P.B (yS P) j * (h : ℂ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lapCoef_q j]; ring
  rw [hS] at hL
  exact hL

end MockTheta.Z5.P252
