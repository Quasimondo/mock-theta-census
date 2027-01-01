module

public import MockTheta.N77AG3Rect
public import MockTheta.LemmaP192b
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1), step 4: the amplitude on the bottom side `ℝ − iL`

On `z = v − iL`, `w = −e^{iz} = w₀e^{iv}` with `w₀ = −φ`, `|w/(1 − w)| ≤ φ` for `|v| ≤ π/2`.
With `Ψ(v) = Φ_{−1}(v − iL) + π²/20` the amplitude
`𝒜(v, τ) = e^{π²/(20τ)}e^{τ/8}F(v − iL)e^{−Ψ(v)/τ}` is, by the Euler–Maclaurin lemma with offset
`1` (`N77AG3EM`), `a₁(v)·exp(QK_N(w, τ))·e^{−ρ}`, `a₁ = e^{iz/2}(1 − w)^{−1/2}`, `|ρ| ≤ C|τ|^{2N}`:
the amplitude of `V190.lemmaP192_b` with `w₀ = −φ` in place of `1/φ`. As there (`eRec` and Cauchy's
estimate on `|τ| = 2`), `𝒜 = Σ_{k<K} 𝔞_k(v)τ^k + O(|τ|^K)` uniformly on `|v| ≤ π/2`,
`𝔞_k = a₁·e_k(w)`.
-/

@[expose] public section

open Complex Set Filter Topology Finset

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69 MockTheta.V190

/-- `w₀ = −φ`. -/
def n77_ag3_w0 : ℂ := -(Real.goldenRatio : ℂ)

/-- The bottom side `z(x) = x − iL`. -/
def n77_ag3_zB (x : ℂ) : ℂ := x + ((-n77_ab2_L : ℝ) : ℂ) * I

/-- `a₁(x) = e^{iz/2 − log(1 − w₀e^{ix})/2}`. -/
def n77_ag3_a1 (x : ℂ) : ℂ :=
  cexp (I * n77_ag3_zB x / 2 - Complex.log (1 - n77_ag3_w0 * cexp (I * x)) / 2)

/-- `𝔞_k(x) = a₁(x)·e_k(w₀e^{ix})`. -/
def n77_ag3_aB (k : ℕ) (x : ℂ) : ℂ := n77_ag3_a1 x * eRec (qf (n77_ag3_w0 * cexp (I * x))) k

/-- The phase `Ψ(x) = Φ_{−1}(x − iL) + π²/20`. -/
def n77_ag3_Psi (x : ℂ) : ℂ := n77_ab2_Phic (n77_ag3_zB x) + π ^ 2 / 20

/-- The amplitude `𝒜(v, τ) = e^{π²/(20τ)}e^{τ/8}F(v − iL)e^{−Ψ(v)/τ}`. -/
def n77_ag3_A (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (π ^ 2 / (20 * τ)) * cexp (τ / 8) * n77_ag3_F τ (n77_ag3_zB v) *
    cexp (-(n77_ag3_Psi v / τ))

lemma n77_ag3_exp_zB (x : ℂ) : cexp (I * n77_ag3_zB x) = Real.goldenRatio * cexp (I * x) := by
  rw [n77_ag3_zB, mul_add, Complex.exp_add, mul_comm (cexp (I * x))]
  congr 1
  rw [show I * (((-n77_ab2_L : ℝ) : ℂ) * I) = (n77_ab2_L : ℂ) by
    push_cast; linear_combination (-(n77_ab2_L : ℂ)) * I_sq, n77_ab2_exp_L]

lemma n77_ag3_wB (x : ℂ) : -cexp (I * n77_ag3_zB x) = n77_ag3_w0 * cexp (I * x) := by
  rw [n77_ag3_exp_zB, n77_ag3_w0]; ring

lemma n77_ag3_zB_D {v : ℝ} (hv : |v| ≤ π / 2) : n77_ag3_zB v ∈ n77_ag3_D :=
  ⟨by simpa [n77_ag3_zB] using hv, by simp [n77_ag3_zB]⟩

lemma n77_ag3_main_eq (v : ℝ) {τ : ℂ} (hτ : τ ≠ 0) :
    cexp (π ^ 2 / (20 * τ)) * cexp (τ / 8) * n77_ag3_F τ (n77_ag3_zB v) =
      n77_ag3_A v τ * cexp (n77_ag3_Psi v / τ) := by
  rw [n77_ag3_A, mul_assoc _ (cexp (-(n77_ag3_Psi v / τ))),
    ← Complex.exp_add (-(n77_ag3_Psi v / τ)), neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### The amplitude identity -/

lemma n77_ag3_one_sub_w {v : ℝ} (hv : |v| ≤ π / 2) :
    1 - n77_ag3_w0 * cexp (I * v) ∈ slitPlane := by
  rw [← n77_ag3_wB, sub_neg_eq_add]; exact n77_ag3_slit (n77_ag3_zB_D hv)

/-- **The amplitude** `𝒜 = a₁·e^{QK_N(w, τ)}·e^{−ρ}` with `|ρ| ≤ C|τ|^{2N}`, `N ≥ 1`. -/
theorem n77_ag3_A_eq {N : ℕ} (hN : 1 ≤ N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 →
    ∀ v : ℝ, |v| ≤ π / 2 → ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖(t : ℂ) * (1 + σ * I)‖ ^ (2 * N) ∧
      n77_ag3_A v ((t : ℂ) * (1 + σ * I)) = n77_ag3_a1 v *
        cexp (QK N (n77_ag3_w0 * cexp (I * v)) ((t : ℂ) * (1 + σ * I))) * cexp (-ρ) := by
  obtain ⟨C, hC0, hC⟩ := n77_ag3_em (K := 2 * N + 1) (by omega)
  refine ⟨C, hC0, fun t σ ht hσ v hv ↦ ?_⟩
  have hz := n77_ag3_zB_D hv
  obtain ⟨ρ, hρ, hP⟩ := hC _ hz t σ ht hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  have hτ : τ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [τ] at this; linarith
  set z := n77_ag3_zB v
  rw [show 2 * N + 1 - 1 = 2 * N by omega] at hρ
  refine ⟨ρ, hρ, ?_⟩
  set w := n77_ag3_w0 * cexp (I * v)
  have hw : -cexp (I * z) = w := n77_ag3_wB v
  rw [hw, n77_ag3_sum_eq N (by rw [← hw]; exact n77_ag3_Uslit hz),
    if_neg (by omega)] at hP
  have h1w : 1 + cexp (I * z) = 1 - w := by rw [← hw]; ring
  rw [h1w] at hP
  have hs : 1 - w ∈ slitPlane := by rw [← h1w]; exact n77_ag3_slit hz
  have hne : 1 - w ≠ 0 := slitPlane_ne_zero hs
  have hinv : (1 - w)⁻¹ = cexp (-Complex.log (1 - w)) := by
    rw [Complex.exp_neg, Complex.exp_log hne]
  rw [n77_ag3_A, n77_ag3_F, hP, n77_ag3_a1, n77_ag3_Psi, n77_ab2_Phic, hw, mul_inv, hinv,
    ← Complex.exp_neg]
  simp only [← Complex.exp_add]
  congr 1
  field_simp
  ring

/-! ### Uniform bounds on the bottom side -/

lemma n77_ag3_norm_w (v : ℝ) : ‖n77_ag3_w0 * cexp (I * v)‖ = Real.goldenRatio := by
  rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one, n77_ag3_w0, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]

lemma n77_ag3_one_sub_w_ge {v : ℝ} (hv : |v| ≤ π / 2) :
    1 ≤ ‖1 - n77_ag3_w0 * cexp (I * v)‖ := by
  have hre : (1 - n77_ag3_w0 * cexp (I * v)).re = 1 + Real.goldenRatio * Real.cos v := by
    rw [mul_comm I, Complex.exp_mul_I]
    simp [n77_ag3_w0, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hv).1],
    (abs_le.1 hv).2⟩
  have := Complex.re_le_norm (1 - n77_ag3_w0 * cexp (I * v))
  rw [hre] at this
  nlinarith [Real.goldenRatio_pos]

lemma n77_ag3_norm_y {v : ℝ} (hv : |v| ≤ π / 2) :
    ‖n77_ag3_w0 * cexp (I * v) / (1 - n77_ag3_w0 * cexp (I * v))‖ ≤ Real.goldenRatio := by
  rw [norm_div, n77_ag3_norm_w]
  exact div_le_self Real.goldenRatio_pos.le (n77_ag3_one_sub_w_ge hv)

/-- The bound of `Li_{−n}` on the bottom side. -/
def n77_ag3_LB (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1),
  Real.goldenRatio ^ (i + 1) * ‖DN i (fun x ↦ x ^ n) 1‖

lemma n77_ag3_LB_nonneg (n : ℕ) : 0 ≤ n77_ag3_LB n :=
  Finset.sum_nonneg fun i _ ↦ by have := Real.goldenRatio_pos; positivity

lemma n77_ag3_norm_Lneg {v : ℝ} (hv : |v| ≤ π / 2) (n : ℕ) :
    ‖Lneg n (n77_ag3_w0 * cexp (I * v))‖ ≤ n77_ag3_LB n := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  exact n77_ag3_norm_y hv

/-- The bound of `q_m` on the bottom side. -/
def n77_ag3_QB (m : ℕ) : ℝ := 1 / 8 + ‖bc ((m + 1) / 2)‖ * 2 ^ m * n77_ag3_LB (m - 1)

lemma n77_ag3_norm_qf {v : ℝ} (hv : |v| ≤ π / 2) (m : ℕ) :
    ‖qf (n77_ag3_w0 * cexp (I * v)) m‖ ≤ n77_ag3_QB m := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
      exact n77_ag3_norm_Lneg hv _
    · rw [norm_zero]
      have := n77_ag3_LB_nonneg (m - 1)
      positivity

/-- The bound of `Σ_{m<2N} q_mz^m` for `‖z‖ ≤ 2`. -/
def n77_ag3_SQ (N : ℕ) : ℝ := ∑ m ∈ Finset.range (2 * N), n77_ag3_QB m * 2 ^ m

lemma n77_ag3_norm_QK (N : ℕ) {v : ℝ} (hv : |v| ≤ π / 2) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖QK N (n77_ag3_w0 * cexp (I * v)) z‖ ≤ n77_ag3_SQ N := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (n77_ag3_norm_qf hv m)
  · exact n77_ag3_norm_qf hv m

lemma n77_ag3_norm_a1 {v : ℝ} (hv : |v| ≤ π / 2) :
    ‖n77_ag3_a1 v‖ ≤ Real.exp (n77_ab2_L / 2) := by
  rw [n77_ag3_a1, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (I * n77_ag3_zB v / 2).re = n77_ab2_L / 2 := by simp [n77_ag3_zB]
  have h2 : (Complex.log (1 - n77_ag3_w0 * cexp (I * v)) / 2).re =
      Real.log ‖1 - n77_ag3_w0 * cexp (I * v)‖ / 2 := by simp [Complex.log_re]
  rw [sub_re, h1, h2]
  have := Real.log_nonneg (n77_ag3_one_sub_w_ge hv)
  linarith

/-- **The amplitude expansion** on the bottom side, for `τ = t(1 + iσ)`, `|σ| ≤ 1`, `|τ| ≤ 1`. -/
theorem n77_ag3_amp_bound (K : ℕ) : ∃ CK : ℝ, ∀ t σ : ℝ, 0 < t → |σ| ≤ 1 →
    ‖(t : ℂ) * (1 + σ * I)‖ ≤ 1 → ∀ v : ℝ, |v| ≤ π / 2 →
    ‖n77_ag3_A v ((t : ℂ) * (1 + σ * I)) - ∑ k ∈ Finset.range K,
      n77_ag3_aB k v * ((t : ℂ) * (1 + σ * I)) ^ k‖ ≤ CK * ‖(t : ℂ) * (1 + σ * I)‖ ^ K := by
  set N := K + 1
  obtain ⟨C, hC0, hC⟩ := n77_ag3_A_eq (N := N) (by omega)
  set B := Real.exp (n77_ag3_SQ N)
  set Ba := Real.exp (n77_ab2_L / 2)
  refine ⟨Ba * (B * (C * Real.exp C) + 2 * B), fun t σ ht hσ hτ1 v hv ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  obtain ⟨ρ, hρ, hA⟩ := hC t σ ht hσ v hv
  set f : ℂ → ℂ := fun z ↦ cexp (QK N (n77_ag3_w0 * cexp (I * v)) z)
  have hf : Differentiable ℂ f := by unfold f QK; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (n77_ag3_norm_QK N hv hz))
  have hR : ‖-ρ‖ ≤ C * ‖τ‖ ^ K := by
    rw [norm_neg]
    refine hρ.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact pow_le_pow_of_le_one (norm_nonneg _) hτ1 (by omega)
  have hR1 : ‖-ρ‖ ≤ C := hR.trans (mul_le_of_le_one_right hC0 (pow_le_one₀ (norm_nonneg _) hτ1))
  have hsum : ∑ k ∈ Finset.range K, n77_ag3_aB k v * τ ^ k =
      n77_ag3_a1 v * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQK N _ (by omega), n77_ag3_aB]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have e : n77_ag3_A v τ - ∑ k ∈ Finset.range K, n77_ag3_aB k v * τ ^ k =
      n77_ag3_a1 v * (f τ * (cexp (-ρ) - 1) +
        (f τ - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * τ ^ n)) := by
    rw [hA, hsum]; ring
  rw [e, norm_mul]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K hτ1
  have hE : ‖cexp (-ρ) - 1‖ ≤ C * Real.exp C * ‖τ‖ ^ K := by
    refine (V189.norm_exp_sub_one_le' (-ρ)).trans ?_
    calc ‖-ρ‖ * Real.exp ‖-ρ‖ ≤ C * ‖τ‖ ^ K * Real.exp C := by gcongr
      _ = _ := by ring
  have hfτ := hfB τ (by linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖n77_ag3_a1 v‖ * ‖f τ * (cexp (-ρ) - 1) + (f τ - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * τ ^ n)‖
      ≤ Ba * (B * (C * Real.exp C * ‖τ‖ ^ K) + 2 * B * ‖τ‖ ^ K) := by
        gcongr
        · exact n77_ag3_norm_a1 hv
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

/-! ### Analyticity and continuity of the coefficients -/

lemma n77_ag3_w0_ne : n77_ag3_w0 ≠ 1 := by
  rw [n77_ag3_w0]; intro h
  have := congrArg Complex.re h
  simp at this; linarith [Real.sqrt_nonneg 5]

lemma n77_ag3_slit0 : 1 - n77_ag3_w0 ∈ slitPlane := by
  rw [n77_ag3_w0, sub_neg_eq_add, ← ofReal_one, ← ofReal_add]
  exact ofReal_mem_slitPlane.2 (by linarith [Real.goldenRatio_pos])

lemma n77_ag3_diffAt_Lneg (n : ℕ) {x : ℂ} (hx : n77_ag3_w0 * cexp (I * x) ≠ 1) :
    DifferentiableAt ℂ (fun y ↦ Lneg n (n77_ag3_w0 * cexp (I * y))) x := by
  have h1 : 1 - n77_ag3_w0 * cexp (I * x) ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  simp only [Lneg] at h1 ⊢
  fun_prop (disch := exact h1)

lemma n77_ag3_diffAt_aB (k : ℕ) {x : ℂ} (hx : 1 - n77_ag3_w0 * cexp (I * x) ∈ slitPlane) :
    DifferentiableAt ℂ (n77_ag3_aB k) x := by
  have hx1 : n77_ag3_w0 * cexp (I * x) ≠ 1 := fun h ↦ by
    rw [h, sub_self] at hx; exact slitPlane_ne_zero hx rfl
  have ha : DifferentiableAt ℂ n77_ag3_a1 x := by
    unfold n77_ag3_a1 n77_ag3_zB
    have : DifferentiableAt ℂ (fun y ↦ Complex.log (1 - n77_ag3_w0 * cexp (I * y))) x :=
      (by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ 1 - n77_ag3_w0 * cexp (I * y)) x).clog hx
    fun_prop
  refine ha.mul (differentiableAt_eRec (fun m ↦ ?_) k)
  simp only [qf]
  split_ifs
  · exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (n77_ag3_diffAt_Lneg _ hx1))
  · fun_prop
  · exact (differentiableAt_const _).add
      ((differentiableAt_const _).mul (n77_ag3_diffAt_Lneg _ hx1))
  · fun_prop

lemma n77_ag3_analyticAt_aB (k : ℕ) : AnalyticAt ℂ (n77_ag3_aB k) 0 := by
  have hO : IsOpen {x : ℂ | 1 - n77_ag3_w0 * cexp (I * x) ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  exact DifferentiableOn.analyticAt (s := {x : ℂ | 1 - n77_ag3_w0 * cexp (I * x) ∈ slitPlane})
    (fun _ hx ↦ (n77_ag3_diffAt_aB k hx).differentiableWithinAt)
    (hO.mem_nhds (by simpa using n77_ag3_slit0))

lemma n77_ag3_cont_aB (k : ℕ) :
    ContinuousOn (fun v : ℝ ↦ n77_ag3_aB k v) (Icc (-(π / 2)) (π / 2)) := fun v hv ↦
  ((n77_ag3_diffAt_aB k (n77_ag3_one_sub_w (abs_le.2 hv))).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

end MockTheta.N77
