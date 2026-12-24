module

public import MockTheta.N50T290
public import MockTheta.N47T9
public import MockTheta.N46P344
public import MockTheta.N33EGlobal
import Mathlib.Tactic

/-!
# v259 Corollaries 121 and 122: real `x`, the coefficient `c_X` at `a = k/X`

At real `x > 0` the state integral is `I(u) = n29_FI δ x u` (Faddeev's `Φ_b` continued,
`0 < δ < π/2`; for `Im x > 0` it is `n21_I x δ u`). By Lemma R3 of v20 (`N47.n47_lemmaR3`,
continuity of `x ↦ I(u(x))` at real `x₀ > 0`) and the continuity of the functions in `n50_lat_Esp`
at `x ≠ 0`, the formulas of v259 Theorems 289 and 290 pass to real `x > 0`
(`n50_cor121_one`). At `x = 1/X`: Observation M104 (`n50_cor121_two`) and, for odd `X`, the
coefficient `c_X(a) = −I((a − 1)/b) + z^X·I(a/b)/Y₊` of v257 Corollary 119 (`n50_cX`) at
`a = 1/X` and `a = 0` (`n50_cor121_three`) and at all `a = k/X` (`n50_cor122`).
-/

@[expose] public section

open Complex Filter Topology MockTheta.Z9 QSeries.Modular MockTheta.N21 MockTheta.N29
  MockTheta.N33 MockTheta.N46 MockTheta.N47
open scoped Real

noncomputable section

namespace MockTheta.N50

/-! ### Passing to the real axis -/

/-- A function continuous at a real `x₀ > 0` which vanishes at the points `x` of the upper
half-plane with `π/18 < π/2 − arg b` vanishes at `x₀`. -/
lemma n50_c121_ext {x₀ : ℝ} (hx₀ : 0 < x₀) {F : ℂ → ℂ} (hF : ContinuousAt F x₀)
    (h : ∀ x : ℂ, 0 < x.im → π / 18 < π / 2 - arg (z9_b x) → F x = 0) : F x₀ = 0 := by
  have hpi := Real.pi_pos
  have hslit : (x₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hx₀)
  have hc := (n33_continuousAt_arg_b hslit).tendsto.comp (n47_xe_tendsto x₀)
  rw [n29_arg_b_real hx₀] at hc
  have hlt : (0 : ℝ) < π / 3 := by positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (n47_xe x₀ ε) = 0 := by
    filter_upwards [n47_ev_pos, hc (gt_mem_nhds hlt)] with ε hε ha
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at ha
    exact h _ (by rw [n47_xe_im]; exact hε) (by linarith)
  have h1 : Tendsto (fun ε ↦ F (n47_xe x₀ ε)) (𝓝[>] 0) (𝓝 (F x₀)) :=
    hF.tendsto.comp (n47_xe_tendsto x₀)
  have h2 : Tendsto (fun ε ↦ F (n47_xe x₀ ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ hε.symm)
  exact tendsto_nhds_unique h1 h2

lemma n50_c121_FI_pos {x : ℂ} (hx : 0 < x.im) (δ : ℝ) (u : ℂ) : n29_FI δ x u = n21_I x δ u := by
  simp [n29_FI, hx]

lemma n50_c121_indep {x₀ : ℝ} (hx₀ : 0 < x₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℂ) :
    n29_FI δ x₀ u = n29_FI (π / 18) x₀ u :=
  (n33_indep_real (by simpa using hx₀) (by simp) hδ0 hδ (by positivity)
    (by linarith [Real.pi_pos]) u).1

/-- `e^{−πi/4}e^{−πi(x + 1/x)/30}/(2 sin(π/5))` as a constant times `n50_latE`. -/
lemma n50_c121_I0_E (x : ℂ) :
    cexp (-(π * I / 4)) * cexp (-(π * I * (x + 1 / x) / 30)) / (2 * Real.sin (π / 5)) =
      cexp (-(π * I / 4)) / (2 * Real.sin (π / 5)) * n50_latE (-1 / 30) (-1 / 30) x := by
  rw [n50_latE, mul_div_right_comm]; congr 2; push_cast; ring

lemma n50_c121_lam10 (x : ℂ) : n50_lam x 1 0 = n50_lat_l10 x := by
  rw [n50_lam_row0, n50_lat_row, n50_lat_zseq_one]

lemma n50_c121_lam01 (x : ℂ) : n50_lam x 0 1 = n50_lat_l01 x := by
  rw [n50_lam_row1, n50_lat_row, n50_lat_zseq_zero]

lemma n50_c121_lam11 (x : ℂ) : n50_lam x 1 1 = n50_lat_l11 x := by
  rw [n50_lam_row1, n50_lat_row, n50_lat_zseq_one]

/-- **v259 Corollary 121 (1).** For real `x > 0`, Theorems 289 and 290 hold with `I` the state
integral at real `x`: the four base values, `I(m·b + n/b) = λ_{m,n}·I(0)`, and the two
recurrences of `λ_{m,n}`.

[formalises: v259 Corollary 121 (1)]

Scope: `I` is `n29_FI δ x` (any `0 < δ < π/2`; at real `x` this is the integral with Faddeev's
`Φ_b`, continued), `b = z9_b x = √x`, `λ_{m,n} = n50_lam x m n` as in `n50_theorem290`. Every
real `x > 0` (the text: `0 < x ≤ 1`, the range of Lemma R3′ of v25). The proof is the one of the
text, with Lemma R3 of v20 in the form `N47.n47_lemmaR3`. -/
theorem n50_cor121_one {x : ℝ} (hx : 0 < x) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    (n29_FI δ x 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (x + 1 / x) / 30)) /
        (2 * Real.sin (π / 5)) ∧
      n29_FI δ x (1 / z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x))) *
        n29_FI δ x 0 ∧
      n29_FI δ x (z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * x / 5)) *
        n29_FI δ x 0 ∧
      n29_FI δ x (z9_b x + 1 / z9_b x) = -(cexp (-(3 * π * I * (x + 1 / x) / 5)) *
        n29_FI δ x 0)) ∧
    (∀ m n : ℤ, n29_FI δ x (m * z9_b x + n / z9_b x) = n50_lam x m n * n29_FI δ x 0) ∧
    (∀ m n : ℤ, n50_lam x m n = qOf x ^ m * qOf (x / 2) *
      (n50_lam x (m + 1) n + qOf (x / 2) * n50_lam x (m + 2) n)) ∧
    (∀ m n : ℤ, n50_lam x m n = n21_p x ^ (-2 * n - 1) *
      (n50_lam x m (n + 1) + (n21_p x)⁻¹ * n50_lam x m (n + 2))) := by
  have hpi := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have R3 := (n47_lemmaR3 hx).1
  have hb := n47_b_cont hx
  have hbn := n47_b_ne hx
  have hδ18 : (0 : ℝ) < π / 18 := by positivity
  -- `I(0)`
  have hI0 : n29_FI δ x 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (x + 1 / x) / 30)) /
      (2 * Real.sin (π / 5)) := by
    rw [n50_c121_indep hx hδ0 hδ]
    have := n50_c121_ext hx (F := fun y ↦ n29_FI (π / 18) y 0 -
        cexp (-(π * I / 4)) * cexp (-(π * I * (y + 1 / y) / 30)) / (2 * Real.sin (π / 5)))
      (by
        simp only [n50_c121_I0_E]
        exact ((R3 (fun _ ↦ 0) continuousAt_const).1).sub
          (continuousAt_const.mul (n50_lat_Esp_continuousAt (n50_latE_mem _ _) hx0)))
      (fun y hy hy' ↦ by
        rw [n50_c121_FI_pos hy, (N45.n45_theorem289 hy hδ18 hy').1, sub_self])
    exact sub_eq_zero.1 this
  -- the lattice
  have hlat : ∀ m n : ℤ, n29_FI δ x (m * z9_b x + n / z9_b x) =
      n50_lam x m n * n29_FI δ x 0 := by
    intro m n
    rw [n50_c121_indep hx hδ0 hδ, n50_c121_indep hx hδ0 hδ]
    have hu : ContinuousAt (fun y : ℂ ↦ (m : ℂ) * z9_b y + n / z9_b y) (x : ℂ) :=
      (continuousAt_const.mul hb).add (continuousAt_const.div hb hbn)
    have := n50_c121_ext hx (F := fun y ↦ n29_FI (π / 18) y (m * z9_b y + n / z9_b y) -
        n50_lam y m n * n29_FI (π / 18) y 0)
      (((R3 _ hu).1).sub ((n50_lat_Esp_continuousAt (n50_lam_mem m n) hx0).mul
        ((R3 (fun _ ↦ 0) continuousAt_const).1)))
      (fun y hy hy' ↦ by
        rw [n50_c121_FI_pos hy, n50_c121_FI_pos hy, n50_I_lat hy hδ18 hy', sub_self])
    exact sub_eq_zero.1 this
  -- the row recurrence
  have hrow : ∀ m n : ℤ, n50_lam x m n = qOf x ^ m * qOf (x / 2) *
      (n50_lam x (m + 1) n + qOf (x / 2) * n50_lam x (m + 2) n) := by
    intro m n
    have hmem : (fun y ↦ n50_lam y m n - n50_lat_rowA y m *
        (n50_lam y (m + 1) n + n50_latE 1 0 y * n50_lam y (m + 2) n)) ∈ n50_lat_Esp := by
      refine n50_lat_Esp.sub_mem (n50_lam_mem m n) ?_
      simp only [n50_lat_rowA_E, mul_add]
      exact n50_lat_Esp.add_mem (n50_lat_Esp_mulE _ _ (n50_lam_mem _ _))
        (by simp only [← mul_assoc, n50_latE_mul]; exact n50_lat_Esp_mulE _ _ (n50_lam_mem _ _))
    have := n50_c121_ext hx (n50_lat_Esp_continuousAt hmem hx0) (fun y hy hy' ↦ by
      simp only [← n50_lat_qhalf_E, n50_lat_rowA]
      rw [((n50_theorem290 hy hδ18 hy').2.1 m n), sub_self])
    simp only [← n50_lat_qhalf_E, n50_lat_rowA] at this
    exact sub_eq_zero.1 this
  have h10 := hlat 1 0
  have h01 := hlat 0 1
  have h11 := hlat 1 1
  push_cast at h10 h01 h11
  simp only [one_mul, zero_mul, zero_div, add_zero, zero_add] at h10 h01 h11
  rw [n50_c121_lam10, n50_lat_l10] at h10
  rw [n50_c121_lam01, n50_lat_l01] at h01
  rw [n50_c121_lam11, n50_lat_l11] at h11
  exact ⟨⟨hI0, h01, h10, by rw [h11]; ring⟩, hlat, hrow, n50_lam_col_rec x⟩

/-! ### `x = 1/X` -/

lemma n50_c121_xX_pos {X : ℕ} (hX : 1 ≤ X) : 0 < n46_xX X := by
  unfold n46_xX; exact inv_pos.2 (Nat.cast_pos.2 (by omega))

lemma n50_c121_xX_inv {X : ℕ} (hX : 1 ≤ X) : 1 / ((n46_xX X : ℝ) : ℂ) = X := by
  have : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  simp [n46_xX]

/-- **v259 Corollary 121 (2)** (Observation M104 of v258). For every integer `X ≥ 1`, at
`x = 1/X`: `I(b + 1/b) = −φ·e^{−3πiX/5}·I(b)`, that is `φ·I(b) = ω_X·I(b + 1/b)` with
`ω_X = e^{3πi(X−5)/5}`; and `I(0) = e^{−πi/4}e^{−πi(X + 1/X)/30}/(2 sin(π/5)) ≠ 0`, so
`|I(0)| = 1/(2 sin(π/5))`.

[formalises: v259 Corollary 121 (2)]

Scope: `x = 1/X` is `N46.n46_xX X`, `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`. The
value `|I(0)|` is from v259 §0 (item 3). -/
theorem n50_cor121_two {X : ℕ} (hX : 1 ≤ X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) =
      -((Real.goldenRatio : ℂ) * cexp (-(3 * π * I * X / 5)) *
        n29_FI δ (n46_xX X) (z9_b (n46_xX X))) ∧
    (Real.goldenRatio : ℂ) * n29_FI δ (n46_xX X) (z9_b (n46_xX X)) =
      cexp (3 * π * I * (X - 5) / 5) *
        n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) ∧
    n29_FI δ (n46_xX X) 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (X + 1 / X) / 30)) /
      (2 * Real.sin (π / 5)) ∧
    n29_FI δ (n46_xX X) 0 ≠ 0 ∧
    ‖n29_FI δ (n46_xX X) 0‖ = 1 / (2 * Real.sin (π / 5)) := by
  obtain ⟨⟨t0, -, tb, tb1⟩, -⟩ := n50_cor121_one (n50_c121_xX_pos hX) hδ0 hδ
  have hinv := n50_c121_xX_inv hX
  have hxX : ((n46_xX X : ℝ) : ℂ) = 1 / X := by rw [← hinv, one_div_one_div]
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have hs : (2 : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast N45.n45_sin_pos.ne')
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have e3 : cexp (-(3 * π * I * ((n46_xX X : ℂ) + 1 / (n46_xX X : ℂ)) / 5)) =
      cexp (-(3 * π * I * (n46_xX X : ℂ) / 5)) * cexp (-(3 * π * I * X / 5)) := by
    rw [← Complex.exp_add, hinv]; congr 1; ring
  have A : n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) =
      -((Real.goldenRatio : ℂ) * cexp (-(3 * π * I * X / 5)) *
        n29_FI δ (n46_xX X) (z9_b (n46_xX X))) := by
    rw [tb1, tb, e3]; field_simp
  have h0 : n29_FI δ (n46_xX X) 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (X + 1 / X) / 30)) /
      (2 * Real.sin (π / 5)) := by
    rw [t0, hinv, hxX, add_comm (1 / (X : ℂ))]
  have hn : ‖cexp (-(π * I / 4)) * cexp (-(π * I * (X + 1 / X) / 30))‖ = 1 := by
    rw [norm_mul, show -(π * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      show -(π * I * (X + 1 / X) / 30) = ((-(π * (X + 1 / X) / 30) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨A, ?_, h0, ?_, ?_⟩
  · rw [A]
    have : cexp (3 * π * I * (X - 5) / 5) * cexp (-(3 * π * I * X / 5)) = -1 := by
      rw [← Complex.exp_add, show 3 * π * I * (X - 5) / 5 + -(3 * π * I * X / 5) =
        -(π * I) + (-1 : ℤ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    linear_combination ((Real.goldenRatio : ℂ) * n29_FI δ (n46_xX X) (z9_b (n46_xX X))) * this
  · rw [h0]; exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hs
  · rw [h0, norm_div, hn]
    congr 1
    rw [show (2 : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) = ((2 * Real.sin (π / 5) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := N45.n45_sin_pos; positivity)]

/-! ### The coefficient `c_X` -/

/-- `c_X(a) = −I((a − 1)/b) + z^X·I(a/b)/Y₊(θ)` at `x = 1/X` (v257 Corollary 119, in the form
of `N45.n45_lemmaP350`), with `z^X = e^{2πiaX}` and `θ = arg z^X ∈ (−π, π]`. -/
def n50_cX (δ : ℝ) (X : ℕ) (a : ℝ) : ℂ :=
  -n29_FI δ (n46_xX X) ((a - 1) / z9_b (n46_xX X)) +
    cexp (2 * π * a * X * I) * n29_FI δ (n46_xX X) (a / z9_b (n46_xX X)) /
      N45.n45_Yp (arg (cexp (2 * π * a * X * I)))

lemma n50_c121_Yp0 : N45.n45_Yp 0 = Real.goldenRatio := by
  have h5 : (4 + (1 : ℂ) ^ 2) ^ (2⁻¹ : ℂ) = ((√5 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
    push_cast; norm_num
  simp only [N45.n45_Yp, N45.n45_s, N45.n45_h, Complex.ofReal_zero, zero_div, zero_mul,
    Complex.exp_zero, one_mul]
  rw [h5, Real.goldenRatio]; push_cast; ring

lemma n50_c121_norm_z (a : ℝ) (X : ℕ) : ‖cexp (2 * π * a * X * I)‖ = 1 := by
  rw [show (2 * π * a * X * I : ℂ) = ((2 * π * a * X : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma n50_c121_exp_arg (a : ℝ) (X : ℕ) :
    cexp (arg (cexp (2 * π * a * X * I)) * I) = cexp (2 * π * a * X * I) := by
  have := Complex.norm_mul_exp_arg_mul_I (cexp (2 * π * a * X * I))
  rwa [n50_c121_norm_z, Complex.ofReal_one, one_mul] at this

/-- Lemma P350 (1) of v258 in the form `c_X(a) = Y₊·I(a/b) − z^X·I((a + 1)/b)`. -/
lemma n50_cX_eq {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) (a : ℝ) :
    n50_cX δ X a = N45.n45_Yp (arg (cexp (2 * π * a * X * I))) *
        n29_FI δ (n46_xX X) (a / z9_b (n46_xX X)) -
      cexp (2 * π * a * X * I) * n29_FI δ (n46_xX X) ((a + 1) / z9_b (n46_xX X)) := by
  have h := (n46_lemmaP350 hX hδ0 hδ a (arg (cexp (2 * π * a * X * I))) (abs_arg_le_pi _)
    (n50_c121_exp_arg a X) (fun n ↦ n29_FI δ (n46_xX X) ((a + n) / z9_b (n46_xX X)))
    (fun n ↦ rfl)).1
  rw [n50_c121_exp_arg] at h
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, add_zero] at h
  rw [n50_cX, ← h, sub_eq_add_neg]

lemma n50_c121_z_int (k : ℤ) (X : ℕ) (hX : 1 ≤ X) :
    cexp (2 * π * ((k / X : ℝ) : ℂ) * X * I) = 1 := by
  have : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  rw [show 2 * π * ((k / X : ℝ) : ℂ) * X * I = k * (2 * π * I) by push_cast; field_simp,
    Complex.exp_int_mul_two_pi_mul_I]

/-- `c_X(k/X) = φ·I(k·b) − I(k·b + 1/b)`. -/
lemma n50_cX_k {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) (k : ℤ) :
    n50_cX δ X (k / X) = Real.goldenRatio * n29_FI δ (n46_xX X) (k * z9_b (n46_xX X)) -
      n29_FI δ (n46_xX X) (k * z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) := by
  have hX1 : 1 ≤ X := hX.pos
  have hx := n50_c121_xX_pos hX1
  have hb : z9_b (n46_xX X : ℂ) ≠ 0 := n47_b_ne hx
  have hbb : z9_b (n46_xX X : ℂ) * z9_b (n46_xX X : ℂ) = 1 / X := by
    rw [n29_b_real hx, ← Complex.ofReal_mul, Real.mul_self_sqrt hx.le]; simp [n46_xX]
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have e1 : (((k / X : ℝ)) : ℂ) / z9_b (n46_xX X) = k * z9_b (n46_xX X) := by
    rw [div_eq_iff hb, mul_assoc, hbb]; push_cast; ring
  have e2 : (((k / X : ℝ)) + 1 : ℂ) / z9_b (n46_xX X) =
      k * z9_b (n46_xX X) + 1 / z9_b (n46_xX X) := by
    rw [add_div, e1]
  rw [n50_cX_eq hX hδ0 hδ, n50_c121_z_int k X hX1, arg_one, n50_c121_Yp0, one_mul, e1]
  push_cast at e2 ⊢
  rw [e2]

/-- `1 + e^{−3πiX/5} = 0` iff `5 ∣ X`, for odd `X`. -/
lemma n50_c121_zero_iff {X : ℕ} (hX : Odd X) : 1 + cexp (-(3 * π * I * X / 5)) = 0 ↔ 5 ∣ X := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  rw [add_comm, add_eq_zero_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  have key : ∀ n : ℤ, (-(3 * π * I * X / 5) = π * I + n * (2 * π * I) ↔
      -3 * (X : ℤ) = 5 + 10 * n) := by
    intro n
    constructor
    · intro h
      have : ((-3 * (X : ℤ) : ℤ) : ℂ) = ((5 + 10 * n : ℤ) : ℂ) := by
        push_cast; apply mul_left_cancel₀ hπ; linear_combination 5 * h
      exact_mod_cast this
    · intro h
      have : ((-3 * (X : ℤ) : ℤ) : ℂ) = ((5 + 10 * n : ℤ) : ℂ) := by rw [h]
      push_cast at this
      linear_combination (π * I / 5) * this
  simp only [key]
  obtain ⟨t, ht⟩ := hX
  constructor
  · rintro ⟨n, hn⟩; omega
  · intro h; exact ⟨-((3 * (X : ℤ) / 5 + 1) / 2), by omega⟩

lemma n50_c121_xX_C {X : ℕ} (hX : 1 ≤ X) : ((n46_xX X : ℝ) : ℂ) = 1 / X := by
  rw [← n50_c121_xX_inv hX, one_div_one_div]

/-- `1 + e^{−3πiX/5} = e^{−3πiX/10}·2cos(3πX/10)`. -/
lemma n50_c121_one_add (X : ℕ) :
    1 + cexp (-(3 * π * I * X / 5)) =
      cexp (-(3 * π * I * X / 10)) * (2 * ((Real.cos (3 * π * X / 10) : ℝ) : ℂ)) := by
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, mul_add, ← Complex.exp_add, ← Complex.exp_add]
  rw [show -(3 * π * I * X / 10) + 3 * π * X / 10 * I = 0 by ring, Complex.exp_zero]
  congr 2; ring

/-- **v259 Corollary 121 (3).** For odd `X`, with `c_X(a)` of v257 Corollary 119:
`c_X(1/X) = (1 + e^{−3πiX/5})·e^{−3πi/(5X)}·I(0)`, `c_X(0) = (φ − φ⁻¹e^{−3πiX/5})·I(0)`.
So `c_X(1/X) = 0` iff `5 ∣ X`; `|c_X(1/X)| = 2|cos(3πX/10)|·|I(0)|`; and
`|c_X(0)| ≥ (φ − φ⁻¹)·|I(0)| = |I(0)| > 0`.

[formalises: v259 Corollary 121 (3)]

Scope: `x = 1/X` is `N46.n46_xX X`, `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`, and
`c_X(a) = n50_cX δ X a = −I((a − 1)/b) + z^X·I(a/b)/Y₊(θ)` with `z^X = e^{2πiaX}`,
`θ = arg z^X`, `Y₊ = N45.n45_Yp` (the form of v257 Corollary 119 used in `N45.n45_lemmaP350`).
The modulus `|c_X(1/X)| = 2|cos(3πX/10)|·|I(0)|` is stated for every odd `X` (the text: for
`5 ∤ X`; for `5 ∣ X` both sides vanish). -/
theorem n50_cor121_three {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    n50_cX δ X (1 / X) = (1 + cexp (-(3 * π * I * X / 5))) * cexp (-(3 * π * I / (5 * X))) *
      n29_FI δ (n46_xX X) 0 ∧
    n50_cX δ X 0 = ((Real.goldenRatio : ℂ) -
      (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5))) * n29_FI δ (n46_xX X) 0 ∧
    (n50_cX δ X (1 / X) = 0 ↔ 5 ∣ X) ∧
    ‖n50_cX δ X (1 / X)‖ = 2 * |Real.cos (3 * π * X / 10)| * ‖n29_FI δ (n46_xX X) 0‖ ∧
    (Real.goldenRatio - Real.goldenRatio⁻¹) * ‖n29_FI δ (n46_xX X) 0‖ ≤ ‖n50_cX δ X 0‖ ∧
    (Real.goldenRatio - Real.goldenRatio⁻¹) * ‖n29_FI δ (n46_xX X) 0‖ =
      ‖n29_FI δ (n46_xX X) 0‖ ∧
    0 < ‖n29_FI δ (n46_xX X) 0‖ := by
  have hX1 : 1 ≤ X := hX.pos
  have hx := n50_c121_xX_pos hX1
  obtain ⟨⟨-, t1, tb, tb1⟩, -⟩ := n50_cor121_one hx hδ0 hδ
  obtain ⟨-, -, -, h0ne, -⟩ := n50_cor121_two hX1 hδ0 hδ
  have hxC := n50_c121_xX_C hX1
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  have e : cexp (-(3 * π * I * ((n46_xX X : ℂ) + 1 / (n46_xX X : ℂ)) / 5)) =
      cexp (-(3 * π * I * X / 5)) * cexp (-(3 * π * I / (5 * X))) := by
    rw [hxC, ← Complex.exp_add]; congr 1; field_simp; ring
  have e2 : cexp (-(3 * π * I * (n46_xX X : ℂ) / 5)) = cexp (-(3 * π * I / (5 * X))) := by
    rw [hxC]; congr 1; field_simp
  have e0 : cexp (-(3 * π * I / (5 * (n46_xX X : ℂ)))) = cexp (-(3 * π * I * X / 5)) := by
    rw [hxC]; congr 1; field_simp
  have c1 : n50_cX δ X (1 / X) = (1 + cexp (-(3 * π * I * X / 5))) *
      cexp (-(3 * π * I / (5 * X))) * n29_FI δ (n46_xX X) 0 := by
    have h := n50_cX_k hX hδ0 hδ 1
    simp only [Int.cast_one, one_mul] at h
    rw [h, tb, tb1, e, e2]; field_simp; ring
  have c0 : n50_cX δ X 0 = ((Real.goldenRatio : ℂ) -
      (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5))) * n29_FI δ (n46_xX X) 0 := by
    have h := n50_cX_k hX hδ0 hδ 0
    simp only [Int.cast_zero, zero_div, zero_mul, zero_add] at h
    rw [h, t1, e0]; ring
  have hgold : Real.goldenRatio - Real.goldenRatio⁻¹ = 1 := by
    rw [Real.inv_goldenRatio, sub_neg_eq_add, Real.goldenRatio_add_goldenConj]
  have hnE : ∀ r : ℝ, ‖cexp (r * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  refine ⟨c1, c0, ?_, ?_, ?_, by rw [hgold, one_mul], norm_pos_iff.2 h0ne⟩
  · rw [c1, mul_eq_zero, mul_eq_zero, or_iff_left h0ne, or_iff_left (Complex.exp_ne_zero _)]
    exact n50_c121_zero_iff hX
  · rw [c1, n50_c121_one_add, norm_mul, norm_mul, norm_mul,
      show -(3 * π * I * X / 10) = ((-(3 * π * X / 10)) : ℝ) * I by push_cast; ring,
      show -(3 * π * I / (5 * X)) = ((-(3 * π / (5 * X))) : ℝ) * I by push_cast; ring,
      hnE, hnE, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · rw [c0, norm_mul]
    gcongr
    have h1 : ‖(Real.goldenRatio : ℂ)‖ = Real.goldenRatio := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.goldenRatio_pos]
    have h2 : ‖(Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5))‖ = Real.goldenRatio⁻¹ := by
      rw [norm_mul, norm_inv, h1, show -(3 * π * I * X / 5) = ((-(3 * π * X / 5)) : ℝ) * I by
        push_cast; ring, hnE, mul_one]
    have := norm_sub_norm_le (Real.goldenRatio : ℂ)
      ((Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5)))
    rw [h1, h2] at this
    exact this

/-- **v259 Corollary 121** (all three parts): `n50_cor121_one` (real `x > 0`),
`n50_cor121_two` (Observation M104 at `x = 1/X`), `n50_cor121_three` (`c_X(1/X)`, `c_X(0)`).

[formalises: v259 Corollary 121]

Scope: as in the three parts: `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`,
`λ_{m,n} = n50_lam x m n`, `x = 1/X = N46.n46_xX X`, `c_X = n50_cX δ X`. Part (1) is proved
for every real `x > 0` (the text: `0 < x ≤ 1`); the modulus of `c_X(1/X)` in (3) for every odd
`X` (the text: `5 ∤ X`). -/
theorem n50_cor121 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    (∀ x : ℝ, 0 < x →
      (n29_FI δ x 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (x + 1 / x) / 30)) /
          (2 * Real.sin (π / 5)) ∧
        n29_FI δ x (1 / z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * x))) *
          n29_FI δ x 0 ∧
        n29_FI δ x (z9_b x) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * x / 5)) *
          n29_FI δ x 0 ∧
        n29_FI δ x (z9_b x + 1 / z9_b x) = -(cexp (-(3 * π * I * (x + 1 / x) / 5)) *
          n29_FI δ x 0)) ∧
      (∀ m n : ℤ, n29_FI δ x (m * z9_b x + n / z9_b x) = n50_lam x m n * n29_FI δ x 0) ∧
      (∀ m n : ℤ, n50_lam x m n = qOf x ^ m * qOf (x / 2) *
        (n50_lam x (m + 1) n + qOf (x / 2) * n50_lam x (m + 2) n)) ∧
      (∀ m n : ℤ, n50_lam x m n = n21_p x ^ (-2 * n - 1) *
        (n50_lam x m (n + 1) + (n21_p x)⁻¹ * n50_lam x m (n + 2)))) ∧
    (∀ X : ℕ, 1 ≤ X →
      n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) =
        -((Real.goldenRatio : ℂ) * cexp (-(3 * π * I * X / 5)) *
          n29_FI δ (n46_xX X) (z9_b (n46_xX X))) ∧
      (Real.goldenRatio : ℂ) * n29_FI δ (n46_xX X) (z9_b (n46_xX X)) =
        cexp (3 * π * I * (X - 5) / 5) *
          n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) ∧
      n29_FI δ (n46_xX X) 0 = cexp (-(π * I / 4)) * cexp (-(π * I * (X + 1 / X) / 30)) /
        (2 * Real.sin (π / 5)) ∧
      n29_FI δ (n46_xX X) 0 ≠ 0 ∧
      ‖n29_FI δ (n46_xX X) 0‖ = 1 / (2 * Real.sin (π / 5))) ∧
    (∀ X : ℕ, Odd X →
      n50_cX δ X (1 / X) = (1 + cexp (-(3 * π * I * X / 5))) * cexp (-(3 * π * I / (5 * X))) *
        n29_FI δ (n46_xX X) 0 ∧
      n50_cX δ X 0 = ((Real.goldenRatio : ℂ) -
        (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5))) * n29_FI δ (n46_xX X) 0 ∧
      (n50_cX δ X (1 / X) = 0 ↔ 5 ∣ X) ∧
      ‖n50_cX δ X (1 / X)‖ = 2 * |Real.cos (3 * π * X / 10)| * ‖n29_FI δ (n46_xX X) 0‖ ∧
      (Real.goldenRatio - Real.goldenRatio⁻¹) * ‖n29_FI δ (n46_xX X) 0‖ ≤ ‖n50_cX δ X 0‖ ∧
      (Real.goldenRatio - Real.goldenRatio⁻¹) * ‖n29_FI δ (n46_xX X) 0‖ =
        ‖n29_FI δ (n46_xX X) 0‖ ∧
      0 < ‖n29_FI δ (n46_xX X) 0‖) :=
  ⟨fun _ hx ↦ n50_cor121_one hx hδ0 hδ, fun _ hX ↦ n50_cor121_two hX hδ0 hδ,
    fun _ hX ↦ n50_cor121_three hX hδ0 hδ⟩

/-! ### Corollary 122 -/

/-- The recurrence `y_{m+2} = ζ^{−1/2}(ζ^{−m−1/2}y_m − y_{m+1})`, `ζ = e^{2πi/X}`,
`ζ^{1/2} = e^{πi/X}`. -/
def n50_c122_yseq (X : ℕ) (y₀ y₁ : ℂ) : ℕ → ℂ
  | 0 => y₀
  | 1 => y₁
  | m + 2 => cexp (-(π * I / X)) *
      (cexp (-(2 * π * I * (m + 1 / 2) / X)) * n50_c122_yseq X y₀ y₁ m -
        n50_c122_yseq X y₀ y₁ (m + 1))

/-- `j_k`: `j₀ = 1`, `j₁ = φ⁻¹e^{−3πi/(5X)}`. -/
def n50_c122_jseq (X : ℕ) : ℕ → ℂ :=
  n50_c122_yseq X 1 ((Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * X))))

/-- `ℓ_k`: `ℓ₀ = φ⁻¹e^{−3πiX/5}`, `ℓ₁ = −e^{−3πi(X + 1/X)/5}`. -/
def n50_c122_lseq (X : ℕ) : ℕ → ℂ :=
  n50_c122_yseq X ((Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5)))
    (-cexp (-(3 * π * I * (X + 1 / X) / 5)))

/-- A solution of the row recurrence at `x = 1/X` is the sequence `n50_c122_yseq` of its first two
values. -/
lemma n50_c122_yseq_eq {X : ℕ} (hX : 1 ≤ X) {f : ℤ → ℂ}
    (hf : ∀ m : ℤ, f m = qOf (n46_xX X) ^ m * qOf ((n46_xX X : ℂ) / 2) *
      (f (m + 1) + qOf ((n46_xX X : ℂ) / 2) * f (m + 2))) (k : ℕ) :
    n50_c122_yseq X (f 0) (f 1) k = f k := by
  have hxC := n50_c121_xX_C hX
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have key : ∀ k : ℕ, n50_c122_yseq X (f 0) (f 1) k = f k ∧
      n50_c122_yseq X (f 0) (f 1) (k + 1) = f (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, by simp [n50_c122_yseq]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by ring, n50_c122_yseq, ih.1, ih.2]
      have h := hf k
      have eA : qOf (n46_xX X) ^ (k : ℤ) * qOf ((n46_xX X : ℂ) / 2) =
          (cexp (-(2 * π * I * (k + 1 / 2) / X)))⁻¹ := by
        rw [← n50_lat_rowA, n50_lat_rowA_E, n50_latE, ← Complex.exp_neg, hxC]; congr 1; push_cast
        field_simp; ring
      have eB : qOf ((n46_xX X : ℂ) / 2) = (cexp (-(π * I / X)))⁻¹ := by
        rw [qOf, ← Complex.exp_neg, hxC]; congr 1; field_simp
      rw [eA, eB] at h
      push_cast
      have h1 := Complex.exp_ne_zero (-(2 * π * I * (k + 1 / 2) / X))
      have h2 := Complex.exp_ne_zero (-(π * I / X))
      rw [h]; field_simp; ring_nf
  exact (key k).1

/-- **v259 Corollary 122.** For odd `X`, `ζ = e^{2πi/X}`, the sequences `j_k`, `ℓ_k` defined by
`y_{m+2} = ζ^{−1/2}(ζ^{−m−1/2}y_m − y_{m+1})` with `j₀ = 1`, `j₁ = φ⁻¹e^{−3πi/(5X)}`,
`ℓ₀ = φ⁻¹e^{−3πiX/5}`, `ℓ₁ = −e^{−3πi(X + 1/X)/5}` give, for every integer `k ≥ 0`,
`I(k·b) = j_k·I(0)`, `I(k·b + 1/b) = ℓ_k·I(0)` and `c_X(k/X) = (φ·j_k − ℓ_k)·I(0)`; and
`c_X(a + 1) = −c_X(a)/Y₊` for every `a`.

Scope: `x = 1/X` is `N46.n46_xX X`, `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`,
`c_X = n50_cX δ X`, `Y₊ = N45.n45_Yp θ` with `θ = arg e^{2πiaX}`; `j`, `ℓ` are `n50_c122_jseq X`,
`n50_c122_lseq X`; `a` is real (the text: every `a`). Not formalised here: the computation for
odd `X ≤ 75` (vanishing only at `k = 1`, `5 ∣ X`, and the lower bound `0.43·(φ|j_k| + |ℓ_k|)`);
it is certified in `N68GC122.lean`, which has the whole corollary.
[formalises: v259 Corollary 122 (without the computed table)] -/
theorem n50_cor122 {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    (∀ k : ℕ, n29_FI δ (n46_xX X) (k * z9_b (n46_xX X)) =
        n50_c122_jseq X k * n29_FI δ (n46_xX X) 0 ∧
      n29_FI δ (n46_xX X) (k * z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) =
        n50_c122_lseq X k * n29_FI δ (n46_xX X) 0 ∧
      n50_cX δ X (k / X) = (Real.goldenRatio * n50_c122_jseq X k - n50_c122_lseq X k) *
        n29_FI δ (n46_xX X) 0) ∧
    ∀ a : ℝ, n50_cX δ X (a + 1) =
      -n50_cX δ X a / N45.n45_Yp (arg (cexp (2 * π * a * X * I))) := by
  have hX1 : 1 ≤ X := hX.pos
  have hx := n50_c121_xX_pos hX1
  have hxC := n50_c121_xX_C hX1
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  obtain ⟨-, hlat, -, -⟩ := n50_cor121_one hx hδ0 hδ
  set x := n46_xX X
  have v10 : n50_lat_l10 (x : ℂ) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I / (5 * X))) := by
    rw [n50_lat_l10, hxC]; congr 2; field_simp
  have v01 : n50_lat_l01 (x : ℂ) = (Real.goldenRatio : ℂ)⁻¹ * cexp (-(3 * π * I * X / 5)) := by
    rw [n50_lat_l01, hxC]; congr 2; field_simp
  have v11 : n50_lat_l11 (x : ℂ) = -cexp (-(3 * π * I * (X + 1 / X) / 5)) := by
    rw [n50_lat_l11, hxC]; congr 2; field_simp; ring
  have hj : ∀ k : ℕ, n50_c122_jseq X k = n50_lam x k 0 := by
    intro k
    have := n50_c122_yseq_eq hX1 (f := fun m ↦ n50_lam x m 0)
      (fun m ↦ by simp only [n50_lam_row0]; exact n50_lat_row_rec _ _ _ m) k
    rw [n50_c122_jseq, ← this, n50_lam_row0, n50_lam_row0, n50_lat_row, n50_lat_zseq_zero,
      n50_lat_zseq_one, v10]
  have hl : ∀ k : ℕ, n50_c122_lseq X k = n50_lam x k 1 := by
    intro k
    have := n50_c122_yseq_eq hX1 (f := fun m ↦ n50_lam x m 1)
      (fun m ↦ by simp only [n50_lam_row1]; exact n50_lat_row_rec _ _ _ m) k
    rw [n50_c122_lseq, ← this, n50_lam_row1, n50_lam_row1, n50_lat_row, n50_lat_zseq_zero,
      n50_lat_zseq_one, v01, v11]
  have hk0 : ∀ k : ℕ, n29_FI δ x (k * z9_b x) = n50_c122_jseq X k * n29_FI δ x 0 := by
    intro k
    have := hlat k 0
    simp only [Int.cast_natCast, Int.cast_zero, zero_div, add_zero] at this
    rw [this, hj]
  have hk1 : ∀ k : ℕ, n29_FI δ x (k * z9_b x + 1 / z9_b x) = n50_c122_lseq X k * n29_FI δ x 0 := by
    intro k
    have := hlat k 1
    simp only [Int.cast_natCast, Int.cast_one] at this
    rw [this, hl]
  refine ⟨fun k ↦ ⟨hk0 k, hk1 k, ?_⟩, fun a ↦ ?_⟩
  · have h := n50_cX_k hX hδ0 hδ k
    simp only [Int.cast_natCast] at h
    rw [h, hk0, hk1]; ring
  · have hY : N45.n45_Yp (arg (cexp (2 * π * a * X * I))) ≠ 0 := by
      intro h0
      have := N45.n45_one_le_norm_Yp _ (abs_arg_le_pi (cexp (2 * π * a * X * I)))
      rw [h0, norm_zero] at this; linarith
    have hz : cexp (2 * π * ((a + 1 : ℝ) : ℂ) * X * I) = cexp (2 * π * a * X * I) := by
      rw [show 2 * π * ((a + 1 : ℝ) : ℂ) * X * I = 2 * π * a * X * I + (X : ℤ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have e1 : ((a + 1 : ℝ) : ℂ) - 1 = a := by push_cast; ring
    have e2 : ((a + 1 : ℝ) : ℂ) = a + 1 := by push_cast; ring
    rw [n50_cX_eq hX hδ0 hδ a, n50_cX, hz, e1, e2, neg_div, sub_div, mul_div_cancel_left₀ _ hY]
    ring

end MockTheta.N50
