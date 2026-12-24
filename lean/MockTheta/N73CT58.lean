module

public import MockTheta.N73CP30
public import QSeries.Analytic.PolyGrowth
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# v69 Theorem 58 (b): a solution of (H) of the shape of `Φ̃` below the rate `π²/30` is `0`

`n73c_theorem58_b`: if `v` has the shape of `Φ̃`, satisfies (H), and
`|r^{1/120}v₁| + |r^{−71/120}v₂| ≤ C·e^{κ/ε}` (`r = e^{πiτ}`, `ε = π·Im τ`) with `κ ≤ π²/30`,
then `v = 0`. Proof as in the text: `v = E₁(Z)u + E₂(Z)Zũ` (Theorem 57); at the cusp `1`,
Lemma P30 bounds `E₁` and `E₂Z` by `C|Z|^{1/5}`, so `E₁` is constant and `E₂ = 0`; then the
lower bound for `|u|` at the cusp forces `E₁ = 0`.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology MockTheta.N65
open scoped Real

noncomputable section

namespace MockTheta.N73

lemma n73c_norm_cexp_mul (a : ℝ) (τ : ℂ) :
    ‖cexp (π * I * a * τ)‖ = Real.exp (-(π * a * τ.im)) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- The bound of Theorem 58 (b) at the cusp: `|v(1 − 1/w)| ≤ K·e^{πY/30}`. -/
lemma n73c_v_cusp_bound {v : ℂ → Fin 2 → ℂ} {C κ : ℝ} (hκ : κ ≤ π ^ 2 / 30)
    (hb : ∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1‖ ≤ C * Real.exp (κ / (π * τ.im))) :
    ∃ K : ℝ, ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖v (1 - 1 / w)‖ ≤ K * Real.exp (π * w.im / 30) := by
  set Cp := max C 0
  set kp := max κ 0
  refine ⟨Real.exp (π / 120) * Cp * Real.exp (π / 120), fun w hre hY ↦ ?_⟩
  have hw : 0 < w.im := by linarith
  set τ := 1 - 1 / w with hτdef
  have hτ : 0 < τ.im := n65a_im_cusp_pos hw
  obtain ⟨hn1, hn2⟩ := n65a_normSq_bounds hre
  have himτ : τ.im = w.im / ‖w‖ ^ 2 := n65a_im_cusp w
  have hwn : 0 < ‖w‖ ^ 2 := by nlinarith
  have ht1 : τ.im ≤ 1 := by
    rw [himτ, div_le_one hwn]; nlinarith
  have hkp : kp ≤ π ^ 2 / 30 := max_le hκ (by positivity)
  have hkp0 : 0 ≤ kp := le_max_right _ _
  have hexp : κ / (π * τ.im) ≤ π * w.im / 30 + π / 120 := by
    have h1 : κ / (π * τ.im) ≤ kp / (π * τ.im) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : kp / (π * τ.im) = kp * ‖w‖ ^ 2 / (π * w.im) := by
      rw [himτ]; field_simp
    have h3 : kp * ‖w‖ ^ 2 / (π * w.im) ≤ π ^ 2 / 30 * (w.im ^ 2 + 1 / 4) / (π * w.im) := by
      gcongr
    have h4 : π ^ 2 / 30 * (w.im ^ 2 + 1 / 4) / (π * w.im) ≤ π * w.im / 30 + π / 120 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    linarith
  have hB := hb τ hτ
  have hCB : C * Real.exp (κ / (π * τ.im)) ≤
      Cp * Real.exp (π * w.im / 30 + π / 120) := by
    calc C * Real.exp (κ / (π * τ.im)) ≤ Cp * Real.exp (κ / (π * τ.im)) := by
          gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  have hsplit : Real.exp (π * w.im / 30 + π / 120) =
      Real.exp (π * w.im / 30) * Real.exp (π / 120) := Real.exp_add _ _
  have hf0 : ‖cexp (π * I * (-1 / 120 : ℝ) * τ)‖ ≤ Real.exp (π / 120) := by
    rw [n73c_norm_cexp_mul]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hf1 : ‖cexp (π * I * (71 / 120 : ℝ) * τ)‖ ≤ Real.exp (π / 120) := by
    rw [n73c_norm_cexp_mul]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have e0 : v τ 0 =
      cexp (π * I * (-1 / 120 : ℝ) * τ) * (cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0) := by
    rw [← mul_assoc, ← Complex.exp_add, show π * I * ((-1 / 120 : ℝ) : ℂ) * τ +
      π * I * ((1 / 120 : ℝ) : ℂ) * τ = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  have e1 : v τ 1 =
      cexp (π * I * (71 / 120 : ℝ) * τ) * (cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1) := by
    rw [← mul_assoc, ← Complex.exp_add, show π * I * ((71 / 120 : ℝ) : ℂ) * τ +
      π * I * ((-71 / 120 : ℝ) : ℂ) * τ = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  have hA := norm_nonneg (cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0)
  have hA' := norm_nonneg (cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1)
  have hE := Real.exp_pos (π / 120)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  fin_cases i
  · change ‖v τ 0‖ ≤ _
    rw [e0, norm_mul]
    calc _ ≤ Real.exp (π / 120) * (Cp * Real.exp (π * w.im / 30 + π / 120)) := by
          gcongr; linarith
      _ = _ := by rw [hsplit]; ring
  · change ‖v τ 1‖ ≤ _
    rw [e1, norm_mul]
    calc _ ≤ Real.exp (π / 120) * (Cp * Real.exp (π * w.im / 30 + π / 120)) := by
          gcongr; linarith
      _ = _ := by rw [hsplit]; ring

/-- An entire `E` with `|E(Z(1 − 1/w))| ≤ K·e^{2πY/5}` (`|Re w| ≤ ½`, `Y = Im w ≥ Y₀`) is
constant. -/
lemma n73c_const_of_growth {E : ℂ → ℂ} (hE : Differentiable ℂ E) {K Y₀ : ℝ}
    (hb : ∀ w : ℂ, |w.re| ≤ 1 / 2 → Y₀ ≤ w.im → 1 ≤ w.im →
      ‖E (weberZ (1 - 1 / w))‖ ≤ K * Real.exp (2 * π * w.im / 5)) :
    ∀ z, E z = E 0 := by
  obtain ⟨MP, hMP0, hMP⟩ := n73c_upper n73c_differentiableOn_Pp.continuousOn
  obtain ⟨M, -, hcov⟩ := n65a_cover Y₀
  set A : ℝ := 2 ^ 12 * MP ^ 24
  have hg : ∀ c : ℂ, M ≤ ‖c‖ → ‖E c‖ ≤ (max K 0 * A ^ (1 / 5 : ℝ)) * ‖c‖ ^ (1 / 5 : ℝ) := by
    intro c hc
    obtain ⟨w, hw0, hw1, hre, rfl⟩ := hcov c hc
    have hw : 0 < w.im := by linarith
    have hZ := n65a_norm_weberZ_cusp hw
    have hP : n65a_P2 (qOf w) = n73c_Pp (cexp (π * I * w)) := by
      rw [n65a_P2, n73c_Pp, n65a_qOf_eq_sq]
    rw [hP] at hZ
    have hPle := hMP w hw1
    have hP0 := norm_nonneg (n73c_Pp (cexp (π * I * w)))
    have hexp : Real.exp (2 * π * w.im) ≤ A * ‖weberZ (1 - 1 / w)‖ := by
      rw [hZ]
      have h24 : ‖n73c_Pp (cexp (π * I * w))‖ ^ 24 ≤ MP ^ 24 := by gcongr
      have hpos : 0 < 2 ^ 12 * ‖n73c_Pp (cexp (π * I * w))‖ ^ 24 := by
        have : n73c_Pp (cexp (π * I * w)) ≠ 0 := n73c_Pp_ne_zero (n73c_s_mem_ball hw)
        positivity
      rw [mul_div_assoc', le_div_iff₀ hpos]
      have := Real.exp_pos (2 * π * w.im)
      calc Real.exp (2 * π * w.im) * (2 ^ 12 * ‖n73c_Pp (cexp (π * I * w))‖ ^ 24)
          ≤ Real.exp (2 * π * w.im) * A := by
            rw [show A = 2 ^ 12 * MP ^ 24 from rfl]; gcongr
        _ = _ := by ring
    have h5 : Real.exp (2 * π * w.im / 5) ≤
        A ^ (1 / 5 : ℝ) * ‖weberZ (1 - 1 / w)‖ ^ (1 / 5 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _),
        show 2 * π * w.im / 5 = 2 * π * w.im * (1 / 5 : ℝ) by ring, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hexp (by norm_num)
    calc ‖E (weberZ (1 - 1 / w))‖ ≤ K * Real.exp (2 * π * w.im / 5) := hb w hre hw0 hw1
      _ ≤ max K 0 * Real.exp (2 * π * w.im / 5) := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (A ^ (1 / 5 : ℝ) * ‖weberZ (1 - 1 / w)‖ ^ (1 / 5 : ℝ)) := by
          gcongr
      _ = _ := by ring
  obtain ⟨p, hp, hEp⟩ := QSeries.Analytic.exists_polynomial_of_growth hE hg
  have hpC : p = Polynomial.C (p.coeff 0) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
      exact hp _ (by rw [Nat.cast_succ]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  intro z
  rw [hEp, hEp, hpC, Polynomial.eval_C, Polynomial.eval_C]

lemma n73c_norm_mulVec_unitary_le {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : Fin 2 → ℂ) (i : Fin 2) :
    ‖Matrix.mulVec M x i‖ ≤ 2 * ‖x‖ := by
  have h0 := entry_norm_bound_of_unitary hM i 0
  have h1 := entry_norm_bound_of_unitary hM i 1
  have hx0 := norm_le_pi_norm x 0
  have hx1 := norm_le_pi_norm x 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc ‖M i 0 * x 0 + M i 1 * x 1‖ ≤ ‖M i 0‖ * ‖x 0‖ + ‖M i 1‖ * ‖x 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by gcongr
    _ = 2 * ‖x‖ := by ring

/-- `|u(1 − 1/w)| ≥ c·|w|^{1/2}e^{πY/30}` for large `Y`. -/
lemma n73c_u_lower : ∃ Y₀ c : ℝ, 0 < c ∧ ∀ w : ℂ, Y₀ ≤ w.im → 1 ≤ w.im →
    c * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30) ≤ ‖n73c_u (1 - 1 / w)‖ := by
  obtain ⟨hU, C, c', -, hP⟩ := n73c_lemmaP30
  refine ⟨Real.log (1 / (1 / (2 * (|C| + 1)))) / (2 * π), 3 * √2 / 4, by positivity,
    fun w hY hY1 ↦ ?_⟩
  obtain ⟨⟨ε₁, ε₂, -, hε₂, hu⟩, -⟩ := hP w hY1
  set X : Fin 2 → ℂ := ![-18 * cexp (π * I * (11 / 30 : ℝ) * w) * (1 + ε₁),
    -6 * cexp (π * I * (-1 / 30 : ℝ) * w) * (1 + ε₂)] with hX
  have hexp : Real.exp (-2 * π * w.im) ≤ 1 / (2 * (|C| + 1)) := n65a_exp_le (by positivity) hY
  have hε : ‖ε₂‖ ≤ 1 / 2 := by
    rw [norm_qOf] at hε₂
    calc ‖ε₂‖ ≤ |C| * Real.exp (-2 * π * w.im) := hε₂.trans (by
          gcongr; exact le_abs_self _)
      _ ≤ |C| * (1 / (2 * (|C| + 1))) := by gcongr
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [abs_nonneg C]
  have h1 : 1 / 2 ≤ ‖1 + ε₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ε₂)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have hX1 : 3 * Real.exp (π * w.im / 30) ≤ ‖X 1‖ := by
    simp only [hX, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mul, norm_mul, n73c_norm_eGc]
    have := Real.exp_pos (π * w.im / 30)
    have h6 : ‖(-6 : ℂ)‖ = 6 := by norm_num
    rw [h6]; nlinarith
  have hstar : Matrix.mulVec (star n73c_UMat) (Matrix.mulVec n73c_UMat X) = X := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').1 hU, Matrix.one_mulVec]
  have hXle : ‖X 1‖ ≤ 2 * ‖Matrix.mulVec n73c_UMat X‖ := by
    calc ‖X 1‖ = ‖Matrix.mulVec (star n73c_UMat) (Matrix.mulVec n73c_UMat X) 1‖ := by
          rw [hstar]
      _ ≤ _ := n73c_norm_mulVec_unitary_le (Unitary.star_mem hU) _ 1
  rw [hu, norm_smul, n73c_norm_kap]
  have hr := Real.rpow_nonneg (norm_nonneg w) (1 / 2 : ℝ)
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  calc 3 * √2 / 4 * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (π * w.im / 30)
      = √2 * ‖w‖ ^ (1 / 2 : ℝ) * (3 * Real.exp (π * w.im / 30) / 4) := by ring
    _ ≤ √2 * ‖w‖ ^ (1 / 2 : ℝ) * ‖Matrix.mulVec n73c_UMat X‖ := by
        have := Real.exp_pos (π * w.im / 30)
        gcongr; linarith

lemma n73c_det_u_ut (τ : ℂ) :
    n73c_det (n73c_u τ) (n73c_ut τ) = 90 * n73c_det (n73c_v0 τ) (n73c_v1 τ) := by
  simp only [n73c_det, n73c_u, n73c_ut, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma n73c_norm_det_le (x y : Fin 2 → ℂ) : ‖n73c_det x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  have hx0 := norm_le_pi_norm x 0
  have hx1 := norm_le_pi_norm x 1
  have hy0 := norm_le_pi_norm y 0
  have hy1 := norm_le_pi_norm y 1
  rw [n73c_det]
  calc ‖x 0 * y 1 - x 1 * y 0‖ ≤ ‖x 0‖ * ‖y 1‖ + ‖x 1‖ * ‖y 0‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := by gcongr
    _ = _ := by ring

lemma n73c_norm_comb_le {x y : Fin 2 → ℂ} (a b : ℂ) {L : ℝ} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖a • x + b • y‖ ≤ (‖a‖ + ‖b‖) * L := by
  calc ‖a • x + b • y‖ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]
    _ ≤ ‖a‖ * L + ‖b‖ * L := by gcongr
    _ = _ := by ring

/-- From `|E·D| ≤ N`, `|D| ≥ P > 0`: `|E| ≤ N/P`, in the form used at the cusp. -/
lemma n73c_coef_bound {E D N P B : ℝ} (hE : 0 ≤ E) (hP : 0 < P) (hD : P ≤ D)
    (hED : E * D ≤ N) (hNB : N ≤ B * P) : E ≤ B := by
  have h1 : E * P ≤ B * P := le_trans (mul_le_mul_of_nonneg_left hD hE) (hED.trans hNB)
  exact le_of_mul_le_mul_right h1 hP

/-- The core of Theorem 58 (b): a pair of the shape with law (H) bounded at the cusp `1` by
`K·e^{πY/30}` (`τ = 1 − 1/w`, `|Re w| ≤ ½`, `Y = Im w ≥ 1`) vanishes. -/
lemma n73c_zero_of_cusp_bound {v : ℂ → Fin 2 → ℂ} (hs : n73c_PhiShape v) (hv : n73c_HLaw v)
    {K₀' : ℝ} (hK₀' : ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖v (1 - 1 / w)‖ ≤ K₀' * Real.exp (π * w.im / 30)) :
    ∀ τ : ℂ, 0 < τ.im → v τ = 0 := by
  obtain ⟨E₁, E₂, hE₁, hE₂, hrep⟩ := n73c_theorem57_mp hs hv
  obtain ⟨-, Cp', c, hc, hP⟩ := n73c_lemmaP30
  set K₀ := max K₀' 0
  set Cp := max Cp' 0
  have hK₀0 : 0 ≤ K₀ := le_max_right _ _
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  set B : ℝ := 2 * (K₀ * (61 * Cp)) / (90 * c)
  -- the bounds at the cusp
  have hcusp : ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖E₁ (weberZ (1 - 1 / w))‖ ≤ B * Real.exp (2 * π * w.im / 5) ∧
      ‖E₂ (weberZ (1 - 1 / w)) * weberZ (1 - 1 / w)‖ ≤ B * Real.exp (2 * π * w.im / 5) := by
    intro w hre hY
    have hw : 0 < w.im := by linarith
    have hτ := n65a_im_cusp_pos hw
    obtain ⟨-, -, h0, h1, hdet⟩ := hP w hY
    set τ := 1 - 1 / w
    set e := Real.exp (π * w.im / 30)
    set r := ‖w‖ ^ (1 / 2 : ℝ)
    have he := Real.exp_pos (π * w.im / 30)
    have hr0 : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
    have hw1 : 1 ≤ ‖w‖ := hY.trans ((Complex.abs_im_le_norm w).trans' (le_abs_self _))
    have hrw : r ≤ ‖w‖ := by
      calc r ≤ ‖w‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
        _ = ‖w‖ := Real.rpow_one _
    have h0' : ‖n73c_v0 τ‖ ≤ Cp * r * e :=
      h0.trans (by gcongr; exact le_max_left _ _)
    have h1' : ‖n73c_v1 τ‖ ≤ Cp * r * e :=
      h1.trans (by gcongr; exact le_max_left _ _)
    have hu : ‖n73c_u τ‖ ≤ 61 * Cp * r * e := by
      have := n73c_norm_comb_le (1 : ℂ) (60 : ℂ) h0' h1'
      rw [one_smul] at this
      refine this.trans (le_of_eq ?_); norm_num; ring
    have hut : ‖n73c_ut τ‖ ≤ 61 * Cp * r * e := by
      have := n73c_norm_comb_le (-(1 / 2) : ℂ) (60 : ℂ) h0' h1'
      refine this.trans ?_
      have : ‖(-(1 / 2) : ℂ)‖ + ‖(60 : ℂ)‖ = 121 / 2 := by norm_num
      rw [this]
      have : 0 ≤ Cp * r * e := by positivity
      nlinarith
    have hvb : ‖v τ‖ ≤ K₀ * e := (hK₀' w hre hY).trans (by gcongr; exact le_max_left _ _)
    have hDu : 90 * c * ‖w‖ * Real.exp (-(π * w.im / 3)) ≤ ‖n73c_det (n73c_u τ) (n73c_ut τ)‖ := by
      rw [n73c_det_u_ut, norm_mul, show ‖(90 : ℂ)‖ = 90 by norm_num]; linarith
    have hPpos : 0 < 90 * c * ‖w‖ * Real.exp (-(π * w.im / 3)) := by positivity
    have hexp : B * Real.exp (2 * π * w.im / 5) * (90 * c * ‖w‖ * Real.exp (-(π * w.im / 3))) =
        2 * (K₀ * (61 * Cp)) * ‖w‖ * (e * e) := by
      have : Real.exp (2 * π * w.im / 5) * Real.exp (-(π * w.im / 3)) = e * e := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hB : B * (90 * c) = 2 * (K₀ * (61 * Cp)) := div_mul_cancel₀ _ (by positivity)
      calc B * Real.exp (2 * π * w.im / 5) * (90 * c * ‖w‖ * Real.exp (-(π * w.im / 3)))
          = B * (90 * c) * ‖w‖ * (Real.exp (2 * π * w.im / 5) * Real.exp (-(π * w.im / 3))) := by
            ring
        _ = _ := by rw [hB, this]
    have hrep' := hrep τ hτ
    set Z := weberZ τ
    have hdet1 : n73c_det (v τ) (n73c_ut τ) = E₁ Z * n73c_det (n73c_u τ) (n73c_ut τ) := by
      rw [hrep']; simp only [n73c_det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdet2 : n73c_det (n73c_u τ) (v τ) =
        (E₂ Z * Z) * n73c_det (n73c_u τ) (n73c_ut τ) := by
      rw [hrep']; simp only [n73c_det, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hN1 : ‖n73c_det (v τ) (n73c_ut τ)‖ ≤ 2 * (K₀ * (61 * Cp)) * ‖w‖ * (e * e) := by
      refine (n73c_norm_det_le _ _).trans ?_
      calc 2 * (‖v τ‖ * ‖n73c_ut τ‖) ≤ 2 * (K₀ * e * (61 * Cp * r * e)) := by gcongr
        _ ≤ 2 * (K₀ * e * (61 * Cp * ‖w‖ * e)) := by gcongr
        _ = _ := by ring
    have hN2 : ‖n73c_det (n73c_u τ) (v τ)‖ ≤ 2 * (K₀ * (61 * Cp)) * ‖w‖ * (e * e) := by
      refine (n73c_norm_det_le _ _).trans ?_
      calc 2 * (‖n73c_u τ‖ * ‖v τ‖) ≤ 2 * (61 * Cp * r * e * (K₀ * e)) := by gcongr
        _ ≤ 2 * (61 * Cp * ‖w‖ * e * (K₀ * e)) := by gcongr
        _ = _ := by ring
    constructor
    · refine n73c_coef_bound (norm_nonneg _) hPpos hDu ?_ (le_of_eq hexp.symm)
      rw [← norm_mul, ← hdet1]; exact hN1
    · refine n73c_coef_bound (norm_nonneg _) hPpos hDu ?_ (le_of_eq hexp.symm)
      rw [← norm_mul, ← hdet2]; exact hN2
  -- `E₁` is constant and `E₂·Z = 0`
  have hc1 := n73c_const_of_growth hE₁ (K := B) (Y₀ := 1)
    fun w hre _ hY ↦ (hcusp w hre hY).1
  have hF : Differentiable ℂ (fun z ↦ E₂ z * z) := hE₂.mul differentiable_id
  have hc2 := n73c_const_of_growth hF (K := B) (Y₀ := 1)
    fun w hre _ hY ↦ (hcusp w hre hY).2
  have hrep2 : ∀ τ : ℂ, 0 < τ.im → v τ = E₁ 0 • n73c_u τ := by
    intro τ hτ
    rw [hrep τ hτ, hc1, hc2]; simp
  -- `E₁(0) = 0`
  obtain ⟨Y₀, c', hc', hlow⟩ := n73c_u_lower
  have hE0 : E₁ 0 = 0 := by
    by_contra hne
    have hx : 0 < ‖E₁ 0‖ := norm_pos_iff.2 hne
    set a : ℝ := K₀ / (c' * ‖E₁ 0‖)
    set Y : ℝ := max (max Y₀ 1) (a ^ 2 + 1)
    have hY1 : 1 ≤ Y := (le_max_right _ _).trans (le_max_left _ _)
    have hYa : a ^ 2 < Y := by
      have := le_max_right (max Y₀ 1) (a ^ 2 + 1); linarith
    set w : ℂ := I * Y
    have hwim : w.im = Y := by simp [w]
    have hwre : w.re = 0 := by simp [w]
    have hwn : ‖w‖ = Y := by
      simp only [w, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    have hτ := n65a_im_cusp_pos (show 0 < w.im by rw [hwim]; linarith)
    have hl := hlow w (by rw [hwim]; exact (le_max_left _ _).trans (le_max_left _ _))
      (by rw [hwim]; exact hY1)
    have hvb := hK₀' w (by rw [hwre]; norm_num) (by rw [hwim]; exact hY1)
    rw [hrep2 _ hτ, norm_smul] at hvb
    rw [hwn, hwim] at hl
    rw [hwim] at hvb
    have he := Real.exp_pos (π * Y / 30)
    have hK : K₀' ≤ K₀ := le_max_left _ _
    have hsq : Y ^ (1 / 2 : ℝ) = √Y := (Real.sqrt_eq_rpow Y).symm
    rw [hsq] at hl
    have ha0 : 0 ≤ a := by positivity
    have hlt : a < √Y := Real.lt_sqrt ha0 |>.2 hYa
    have h1 : ‖E₁ 0‖ * (c' * √Y * Real.exp (π * Y / 30)) ≤ K₀ * Real.exp (π * Y / 30) := by
      calc _ ≤ ‖E₁ 0‖ * ‖n73c_u (1 - 1 / w)‖ := by gcongr
        _ ≤ K₀' * Real.exp (π * Y / 30) := hvb
        _ ≤ _ := by gcongr
    have h2 : ‖E₁ 0‖ * c' * √Y ≤ K₀ := by
      have := le_of_mul_le_mul_right (a := Real.exp (π * Y / 30))
        (by linarith [h1] : ‖E₁ 0‖ * c' * √Y * Real.exp (π * Y / 30) ≤
          K₀ * Real.exp (π * Y / 30)) he
      exact this
    have h3 : K₀ = a * (c' * ‖E₁ 0‖) := by simp only [a]; field_simp
    have : ‖E₁ 0‖ * c' * a < ‖E₁ 0‖ * c' * √Y := by gcongr
    nlinarith
  intro τ hτ
  rw [hrep2 τ hτ, hE0, zero_smul]

/-- **Theorem 58 (b)** of v69. Let `v` have the shape of `Φ̃`, satisfy (H), and
`|r^{1/120}v₁| + |r^{−71/120}v₂| ≤ C·e^{κ/ε}` with `κ ≤ π²/30` (`r = e^{πiτ}`, `ε = π·Im τ`).
Then `v = 0`.

Scope: the shape is `n73c_PhiShape`; the bound is assumed for all `τ` in the half-plane (the
text's "for all `|r| < 1`", with `|r| = e^{−ε}`). (RR), (W), (Γ) are proved in the library, not
assumed.
[formalises: v69 Theorem 58 (b)] -/
theorem n73c_theorem58_b {v : ℂ → Fin 2 → ℂ} (hs : n73c_PhiShape v) (hv : n73c_HLaw v)
    {C κ : ℝ} (hκ : κ ≤ π ^ 2 / 30)
    (hb : ∀ τ : ℂ, 0 < τ.im → ‖cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1‖ ≤ C * Real.exp (κ / (π * τ.im))) :
    ∀ τ : ℂ, 0 < τ.im → v τ = 0 := by
  obtain ⟨K₀', hK₀'⟩ := n73c_v_cusp_bound hκ hb
  exact n73c_zero_of_cusp_bound hs hv hK₀'

end MockTheta.N73
