module

public import QSeries.Analytic.MaassBessel
import Mathlib.Tactic

/-!
# Completed L-functions of vectors of Maass forms

For a finite family `D k` (`k ∈ ι`) of K-Bessel coefficient data (`MaassCoeffs`) and `ν ∈ ℂ`,
`maassPhi0 D ν k t = Σ_j c_{k,j} K_ν(2π|λ_{k,j}|t)` and
`maassPhi1 D ν k t = t Σ_j λ_{k,j} c_{k,j} K_ν(2π|λ_{k,j}|t)` (the restrictions of a Maass form
and of its `x`-derivative to the imaginary axis, up to elementary factors).

* `maassPhi0_funcEq`, `maassPhi1_funcEq`: functional equations on positive reals extend to
  `Re t > 0`;
* `mellin_props`: under `f_k(1/y) = ε y Σ_j W_{kj} f_j(y)`, the Mellin transforms are entire,
  satisfy `L_k(1 − ρ) = ε Σ_j W_{kj} L_j(ρ)` and are `O(e^{−|Im ρ|/4})` in vertical strips;
* `hasSum_mellin_besselSum`: Dirichlet series of the Mellin transforms for large `Re ρ`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

/-- The Mellin transform of `K_ν`: `2^{ρ−2} Γ((ρ+ν)/2) Γ((ρ−ν)/2)`. -/
def besselKMellin (ν ρ : ℂ) : ℂ := 2 ^ (ρ - 2) * Gamma ((ρ + ν) / 2) * Gamma ((ρ - ν) / 2)

namespace MaassCoeffs

variable {J : Type*} (D : MaassCoeffs J)

/-- **Dirichlet series of the Mellin transform of a Bessel sum**:
`∫₀^∞ t^{ρ−1} Σ_j w_j c_j K_ν(2π|λ_j|t) dt = Σ_j w_j c_j (2π|λ_j|)^{−ρ} M_ν(ρ)` for
`Re ρ > |Re ν|` and `Re ρ ≥ M + p`. -/
theorem hasSum_mellin_besselSum [Countable J] (w : J → ℂ) {p : ℕ}
    (hw : ∀ j, ‖w j‖ ≤ |D.lam j| ^ p) (ν ρ : ℂ) (h1 : |ν.re| < ρ.re) (h2 : D.M + p ≤ ρ.re) :
    HasSum (fun j ↦ w j * D.c j * ((2 * π * |D.lam j| : ℝ) : ℂ) ^ (-ρ) * besselKMellin ν ρ)
      (mellin (fun t : ℝ ↦ D.besselSum w ν t) ρ) := by
  set B := ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (ρ - 1) * besselK ν t‖
  set F : J → ℝ → ℂ := fun j t ↦
    (t : ℂ) ^ (ρ - 1) • (w j * D.c j * besselK ν (((2 * π * |D.lam j| : ℝ) : ℂ) * t))
  have hK := integrableOn_mellin_besselK h1
  have hterm : ∀ j, IntegrableOn (F j) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), F j t =
        w j * D.c j * ((2 * π * |D.lam j| : ℝ) : ℂ) ^ (-ρ) * besselKMellin ν ρ ∧
      ∫ t in Ioi (0 : ℝ), ‖F j t‖ = ‖w j * D.c j‖ * (2 * π * |D.lam j|) ^ (-ρ.re) * B := by
    intro j
    by_cases hc : D.c j = 0
    · simp [F, hc]
    have hl := D.hlam j hc
    have ha : 0 < 2 * π * |D.lam j| := by
      have := lt_of_lt_of_le D.hδ hl; positivity
    set a := 2 * π * |D.lam j|
    have hconv : MellinConvergent (fun t : ℝ ↦ besselK ν ((a * t : ℝ) : ℂ)) ρ :=
      (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ besselK ν (t : ℂ)) ha).2 hK
    have eF : F j = fun t : ℝ ↦ (w j * D.c j) • ((t : ℂ) ^ (ρ - 1) •
        besselK ν ((a * t : ℝ) : ℂ)) := by
      funext t; simp only [F, smul_eq_mul, a]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [eF]; exact hconv.const_mul _
    · rw [eF]; simp only [smul_eq_mul]; rw [integral_const_mul]
      have := mellin_comp_mul_left (fun t : ℝ ↦ besselK ν (t : ℂ)) ρ ha
      simp only [mellin, smul_eq_mul] at this
      have hm := mellin_besselK h1
      simp only [mellin, smul_eq_mul] at hm
      rw [this, hm, besselKMellin]; ring
    · have e1 : ∀ t ∈ Ioi (0 : ℝ), ‖F j t‖ = ‖w j * D.c j‖ * a ^ (1 - ρ.re) *
          ‖((a * t : ℝ) : ℂ) ^ (ρ - 1) * besselK ν ((a * t : ℝ) : ℂ)‖ := by
        intro t (ht : 0 < t)
        have hF : F j t = (w j * D.c j) * ((t : ℂ) ^ (ρ - 1) * besselK ν ((a * t : ℝ) : ℂ)) := by
          simp only [F, smul_eq_mul, a]; push_cast; ring
        simp only [hF, norm_mul, norm_cpow_eq_rpow_re_of_pos ht,
          norm_cpow_eq_rpow_re_of_pos (mul_pos ha ht), sub_re, one_re]
        rw [Real.mul_rpow ha.le ht.le, show (1 - ρ.re) = -(ρ.re - 1) by ring,
          Real.rpow_neg ha.le]
        have : a ^ (ρ.re - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
        field_simp
      rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul]
      have := integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ ‖(u : ℂ) ^ (ρ - 1) * besselK ν (u : ℂ)‖) 0 ha
      rw [mul_zero] at this
      rw [this, smul_eq_mul]
      have : a ^ (1 - ρ.re) * a⁻¹ = a ^ (-ρ.re) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ha]; ring_nf
      rw [← this]; ring
  have hsum : Summable fun j ↦ ∫ t in Ioi (0 : ℝ), ‖F j t‖ := by
    simp_rw [fun j ↦ (hterm j).2.2]
    have hS := D.summable_rpow (x := ρ.re - p) (by linarith)
    refine Summable.of_nonneg_of_le (fun j ↦ by
      have : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
      positivity) (fun j ↦ ?_) ((hS.mul_left ((2 * π) ^ (-ρ.re) * B)))
    by_cases hc : D.c j = 0
    · simp [hc]
    have hl := D.hlam j hc
    have hl0 : 0 < |D.lam j| := lt_of_lt_of_le D.hδ hl
    have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
    rw [norm_mul, Real.mul_rpow (by positivity) hl0.le]
    have : ‖w j‖ * |D.lam j| ^ (-ρ.re) ≤ |D.lam j| ^ (-(ρ.re - p)) := by
      calc ‖w j‖ * |D.lam j| ^ (-ρ.re) ≤ |D.lam j| ^ p * |D.lam j| ^ (-ρ.re) := by
            gcongr; exact hw j
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hl0]; ring_nf
    calc ‖w j‖ * ‖D.c j‖ * ((2 * π) ^ (-ρ.re) * |D.lam j| ^ (-ρ.re)) * B
        = (2 * π) ^ (-ρ.re) * B * ‖D.c j‖ * (‖w j‖ * |D.lam j| ^ (-ρ.re)) := by ring
      _ ≤ (2 * π) ^ (-ρ.re) * B * ‖D.c j‖ * |D.lam j| ^ (-(ρ.re - p)) := by gcongr
      _ = _ := by ring
  have h := hasSum_integral_of_summable_integral_norm (fun j ↦ (hterm j).1) hsum
  simp_rw [fun j ↦ (hterm j).2.1] at h
  convert h using 1
  rw [mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [F, besselSum, smul_eq_mul]
  rw [tsum_mul_left]

end MaassCoeffs

/-! ### The two functions attached to a family -/

variable {ι J : Type*} (D : ι → MaassCoeffs J) (ν : ℂ)

/-- `φ₀(t) = Σ_j c_j K_ν(2π|λ_j|t)`. -/
def maassPhi0 (k : ι) (t : ℂ) : ℂ := (D k).besselSum (fun _ ↦ 1) ν t

/-- `φ₁(t) = t Σ_j λ_j c_j K_ν(2π|λ_j|t)`. -/
def maassPhi1 (k : ι) (t : ℂ) : ℂ := t * (D k).besselSum (fun j ↦ ((D k).lam j : ℂ)) ν t

lemma weight_one_le {J : Type*} (D : MaassCoeffs J) (j : J) :
    ‖(fun _ ↦ (1 : ℂ)) j‖ ≤ |D.lam j| ^ 0 := by simp

lemma weight_lam_le {J : Type*} (D : MaassCoeffs J) (j : J) :
    ‖(fun j ↦ ((D.lam j : ℝ) : ℂ)) j‖ ≤ |D.lam j| ^ 1 := by simp

theorem differentiableOn_maassPhi0 (k : ι) :
    DifferentiableOn ℂ (maassPhi0 D ν k) {t | 0 < t.re} :=
  (D k).differentiableOn_besselSum _ (weight_one_le (D k)) ν

theorem differentiableOn_maassPhi1 (k : ι) :
    DifferentiableOn ℂ (maassPhi1 D ν k) {t | 0 < t.re} :=
  differentiableOn_id.mul ((D k).differentiableOn_besselSum _ (weight_lam_le (D k)) ν)

theorem decay_maassPhi0 (k : ι) : ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ,
    Real.cos (1 / 4) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖maassPhi0 D ν k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := by
  have hκ : 0 < Real.cos (1 / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  obtain ⟨A, hA, h⟩ := (D k).norm_besselSum_le _ (weight_one_le (D k)) ν hκ
  refine ⟨A, π * Real.cos (1 / 4) * (D k).δ, by have := (D k).hδ; positivity,
    fun t ht h1 ↦ (h t ht h1).trans ?_⟩
  have : A ≤ A * (1 + ‖t‖) := le_mul_of_one_le_right hA (by linarith [norm_nonneg t])
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

theorem decay_maassPhi1 (k : ι) : ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ,
    Real.cos (1 / 4) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖maassPhi1 D ν k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := by
  have hκ : 0 < Real.cos (1 / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  obtain ⟨A, hA, h⟩ := (D k).norm_besselSum_le _ (weight_lam_le (D k)) ν hκ
  refine ⟨A, π * Real.cos (1 / 4) * (D k).δ, by have := (D k).hδ; positivity,
    fun t ht h1 ↦ ?_⟩
  rw [maassPhi1, norm_mul]
  calc ‖t‖ * ‖(D k).besselSum _ ν t‖
      ≤ ‖t‖ * (A * Real.exp (-(π * Real.cos (1 / 4) * (D k).δ * ‖t‖))) := by
        gcongr; exact h t ht h1
    _ ≤ (1 + ‖t‖) * (A * Real.exp (-(π * Real.cos (1 / 4) * (D k).δ * ‖t‖))) := by
        gcongr; linarith
    _ = _ := by ring

/-- A finite family of bounds `A_k(1 + |t|)e^{−c_k|t|}` has a common bound. -/
lemma exists_common_decay [Finite ι] {f : ι → ℂ → ℂ} {P : ℂ → Prop}
    (h : ∀ k, ∃ A c : ℝ, 0 < c ∧ ∀ t, P t → ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖))) :
    ∃ A c : ℝ, 0 < c ∧ ∀ k t, P t → ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)) := by
  have := Fintype.ofFinite ι
  choose A c hc hb using h
  set c₀ : ℝ := 1 / (1 + ∑ k, (c k)⁻¹)
  have hS : 0 ≤ ∑ k, (c k)⁻¹ := Finset.sum_nonneg fun k _ ↦ (inv_pos.2 (hc k)).le
  refine ⟨∑ k, max (A k) 0, c₀, by positivity, fun k t ht ↦ (hb k t ht).trans ?_⟩
  have hck : c₀ ≤ c k := by
    have h1 : (c k)⁻¹ ≤ ∑ k, (c k)⁻¹ :=
      Finset.single_le_sum (f := fun k ↦ (c k)⁻¹) (fun i _ ↦ (inv_pos.2 (hc i)).le)
        (Finset.mem_univ k)
    simp only [c₀]
    rw [div_le_iff₀ (by positivity)]
    have := hc k
    have : 1 ≤ c k * (c k)⁻¹ := by rw [mul_inv_cancel₀ (hc k).ne']
    nlinarith
  have hA : A k ≤ ∑ k, max (A k) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun k ↦ max (A k) 0)
      (fun i _ ↦ le_max_right _ _) (Finset.mem_univ k))
  have hA0 : 0 ≤ ∑ k, max (A k) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  calc A k * (1 + ‖t‖) * Real.exp (-(c k * ‖t‖))
      ≤ (∑ k, max (A k) 0) * (1 + ‖t‖) * Real.exp (-(c k * ‖t‖)) := by
        gcongr
    _ ≤ _ := by
        gcongr

/-- **Mellin transforms under a functional equation.** -/
theorem mellin_props [Fintype ι] (f : ι → ℂ → ℂ) (W : Matrix ι ι ℂ) {ε : ℂ} (hε : ‖ε‖ = 1)
    (hd : ∀ k, DifferentiableOn ℂ (f k) {t | 0 < t.re})
    (hdec : ∀ k, ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ, Real.cos (1 / 4) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)))
    (hfe : ∀ k (y : ℝ), 0 < y → f k ((y : ℂ)⁻¹) = ε * y * ∑ j, W k j * f j y) :
    (∀ k, Differentiable ℂ (mellin fun t : ℝ ↦ f k t)) ∧
    (∀ k ρ, mellin (fun t : ℝ ↦ f k t) (1 - ρ) =
      ε * ∑ j, W k j * mellin (fun t : ℝ ↦ f j t) ρ) ∧
    (∀ X, ∃ K, ∀ k ρ, |ρ.re| ≤ X →
      ‖mellin (fun t : ℝ ↦ f k t) ρ‖ ≤ K * Real.exp (-(|ρ.im| / 4))) := by
  have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {t : ℂ | 0 < t.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  -- the functional equation on `Re t > 0`
  have hfe' : ∀ k t, 0 < t.re → f k t⁻¹ = ε * t * ∑ j, W k j * f j t := by
    intro k
    have hinv : DifferentiableOn ℂ (fun t ↦ f k t⁻¹) {t | 0 < t.re} := by
      refine (hd k).comp (differentiableOn_inv.mono fun t (ht : 0 < t.re) ↦ ?_) fun t ht ↦ ?_
      · exact fun h ↦ by simp [h] at ht
      · simp only [mem_setOf_eq, inv_re] at ht ⊢
        exact div_pos ht (normSq_pos.2 fun h ↦ by simp [h] at ht)
    have hrhs : DifferentiableOn ℂ (fun t ↦ ε * t * ∑ j, W k j * f j t) {t | 0 < t.re} :=
      ((differentiableOn_const ε).mul differentiableOn_id).mul
        (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (hd j))
    have := eqOn_of_seq hU hUc hinv hrhs (z₀ := 1) (v := 1) (by simp) one_ne_zero
      (fun n ↦ by
        have hy : (0 : ℝ) < 1 + 1 / (n + 1) := by positivity
        have := hfe k (1 + 1 / (n + 1)) hy
        push_cast at this
        simpa using this)
    exact fun t ht ↦ this ht
  obtain ⟨A, c, hc, hb⟩ := exists_common_decay
    (P := fun t ↦ Real.cos (1 / 4) * ‖t‖ ≤ t.re ∧ 1 ≤ ‖t‖) (fun k ↦ by
      obtain ⟨A, c, hc, h⟩ := hdec k; exact ⟨A, c, hc, fun t ht ↦ h t ht.1 ht.2⟩)
  have h2 := fun X ↦ two_sided_of_funcEq f W hε hfe' hc (fun k t h1 h2 ↦ hb k t ⟨h1, h2⟩) X
  have h2' : ∀ k X, ∃ C : ℝ, ∀ (u x : ℝ), |x| ≤ X →
      ‖f k (cexp u)‖ * Real.exp (x * u) ≤ C * Real.exp (-|u|) := by
    intro k X
    obtain ⟨C, hC⟩ := h2 X
    exact ⟨C, fun u x hx ↦ by simpa using hC k u 0 x (by simp) hx⟩
  have hconv : ∀ k ρ, MellinConvergent (fun t : ℝ ↦ f k t) ρ := fun k ρ ↦
    mellinConvergent_of_two_sided (hd k).continuousOn (h2' k) ρ
  refine ⟨fun k ↦ differentiable_mellin_of_two_sided (hd k) (h2' k),
    fun k ρ ↦ mellin_funcEq f W ε hfe hconv k ρ, fun X ↦ ?_⟩
  have hK : ∀ k, ∃ K : ℝ, ∀ ρ : ℂ, |ρ.re| ≤ X →
      ‖mellin (fun t : ℝ ↦ f k t) ρ‖ ≤ K * Real.exp (-(|ρ.im| / 4)) := fun k ↦
    mellin_bound_of_two_sided (hd k) (fun X ↦ by
      obtain ⟨C, hC⟩ := h2 X; exact ⟨C, fun u α x hα hx ↦ hC k u α x hα hx⟩) X
  choose K hK using hK
  refine ⟨∑ k, max (K k) 0, fun k ρ hρ ↦ (hK k ρ hρ).trans ?_⟩
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun k ↦ max (K k) 0)
    (fun i _ ↦ le_max_right _ _) (Finset.mem_univ k))

end QSeries.Analytic
