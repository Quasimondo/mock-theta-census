module

public import QSeries.Analytic.MaassGammaFactors
public import QSeries.Analytic.MaassLineIntegral
import Mathlib.Tactic

/-!
# Mellin transforms of the holomorphic parts of a vector of Maass forms

Data: a finite family `D k` of K-Bessel coefficient data, `s` with `Re s > 0`, a matrix `W` with
`W² = 1`, and the functional equations `φ₀(1/y) = y W φ₀(y)`, `φ₁(1/y) = −y W φ₁(y)`
(`MaassFE`). With `L_ε = 𝓜φ_ε`:

* `maassFhat D s k ρ = α(ρ) L₀(ρ − ν) + β(ρ) L₁(ρ − ν)` (`ν = s − 1/2`) is holomorphic on
  `Re ρ > 0` (`differentiableAt_maassFhat`), `O(e^{−|Im ρ|/5})` in vertical strips
  (`norm_maassFhat_le`), and equals `Γ(ρ) Σ_{λ>0} λ^ν c_λ (2πλ)^{−ρ}` for large `Re ρ`
  (`hasSum_maassFhat`);
* `maassG D s k ρ = c₀(ρ) L₀(ρ − ν) + c₁(ρ) L₁(ρ − ν)` is `O(e^{−(π/2+3/16)|Im ρ|})` in vertical
  strips of `0 < Re ρ < 2 Re s` (`norm_maassG_le`) and
  `e^{iπρ/2} F̂_k(ρ) − e^{−iπ(2s−ρ)/2} Σ_j W_{kj} F̂_j(2s − ρ) = G_k(ρ)` (`maassG_eq_upper`), with
  a lower half-plane analogue for the reflected data (`maassG_eq_lower`).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

variable {ι J : Type*} [Fintype ι]

/-- `L₀(ρ) = 𝓜φ₀(ρ)`. -/
def maassL0 (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (ρ : ℂ) : ℂ :=
  mellin (fun t : ℝ ↦ maassPhi0 D (s - 1 / 2) k t) ρ

/-- `L₁(ρ) = 𝓜φ₁(ρ)`. -/
def maassL1 (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (ρ : ℂ) : ℂ :=
  mellin (fun t : ℝ ↦ maassPhi1 D (s - 1 / 2) k t) ρ

/-- `F̂_k(ρ) = α(ρ) L₀(ρ − ν) + β(ρ) L₁(ρ − ν)`. -/
def maassFhat (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (ρ : ℂ) : ℂ :=
  maassAlpha s ρ * maassL0 D s k (ρ - (s - 1 / 2)) +
    maassBeta s ρ * maassL1 D s k (ρ - (s - 1 / 2))

/-- `G_k(ρ) = c₀(ρ) L₀(ρ − ν) + c₁(ρ) L₁(ρ − ν)`. -/
def maassG (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (ρ : ℂ) : ℂ :=
  maassC0 s ρ * maassL0 D s k (ρ - (s - 1 / 2)) + maassC1 s ρ * maassL1 D s k (ρ - (s - 1 / 2))

/-- The functional equations `φ₀(1/y) = y W φ₀(y)` and `φ₁(1/y) = −y W φ₁(y)` for `y > 0`. -/
def MaassFE (D : ι → MaassCoeffs J) (s : ℂ) (W : Matrix ι ι ℂ) : Prop :=
  (∀ k (y : ℝ), 0 < y → maassPhi0 D (s - 1 / 2) k ((y : ℂ)⁻¹) =
    1 * y * ∑ j, W k j * maassPhi0 D (s - 1 / 2) j y) ∧
  (∀ k (y : ℝ), 0 < y → maassPhi1 D (s - 1 / 2) k ((y : ℂ)⁻¹) =
    -1 * y * ∑ j, W k j * maassPhi1 D (s - 1 / 2) j y)

/-! ### Reflection `λ ↦ −λ` -/

lemma maassPhi0_reflect (D : ι → MaassCoeffs J) (ν : ℂ) :
    maassPhi0 (fun k ↦ (D k).reflect) ν = maassPhi0 D ν := by
  funext k t
  simp [maassPhi0, MaassCoeffs.besselSum, MaassCoeffs.reflect]

lemma maassPhi1_reflect (D : ι → MaassCoeffs J) (ν : ℂ) :
    maassPhi1 (fun k ↦ (D k).reflect) ν = -maassPhi1 D ν := by
  funext k t
  simp only [maassPhi1, MaassCoeffs.besselSum, MaassCoeffs.reflect, Pi.neg_apply, abs_neg,
    ofReal_neg, neg_mul, tsum_neg, mul_neg]

lemma maassL0_reflect (D : ι → MaassCoeffs J) (s : ℂ) :
    maassL0 (fun k ↦ (D k).reflect) s = maassL0 D s := by
  funext k ρ; simp only [maassL0, maassPhi0_reflect]

lemma maassL1_reflect (D : ι → MaassCoeffs J) (s : ℂ) :
    maassL1 (fun k ↦ (D k).reflect) s = -maassL1 D s := by
  funext k ρ
  simp only [maassL1, maassPhi1_reflect, Pi.neg_apply]
  have := mellin_const_smul (fun t : ℝ ↦ maassPhi1 D (s - 1 / 2) k t) ρ (-1 : ℂ)
  simp only [neg_smul, one_smul] at this
  exact this

lemma MaassFE.reflect {D : ι → MaassCoeffs J} {s : ℂ} {W : Matrix ι ι ℂ} (h : MaassFE D s W) :
    MaassFE (fun k ↦ (D k).reflect) s W := by
  refine ⟨fun k y hy ↦ ?_, fun k y hy ↦ ?_⟩
  · rw [maassPhi0_reflect]; exact h.1 k y hy
  · simp only [maassPhi1_reflect, Pi.neg_apply, h.2 k y hy, mul_neg, Finset.sum_neg_distrib]

/-! ### Properties of `L₀`, `L₁` -/

section L

variable [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J} {s : ℂ} {W : Matrix ι ι ℂ}

theorem maassL0_props (h : MaassFE D s W) :
    (∀ k, Differentiable ℂ (maassL0 D s k)) ∧
    (∀ k ρ, maassL0 D s k (1 - ρ) = 1 * ∑ j, W k j * maassL0 D s j ρ) ∧
    (∀ X, ∃ K, ∀ k ρ, |ρ.re| ≤ X → ‖maassL0 D s k ρ‖ ≤ K * Real.exp (-(|ρ.im| / 4))) :=
  mellin_props (maassPhi0 D (s - 1 / 2)) W (by simp)
    (differentiableOn_maassPhi0 D _) (decay_maassPhi0 D _) h.1

theorem maassL1_props (h : MaassFE D s W) :
    (∀ k, Differentiable ℂ (maassL1 D s k)) ∧
    (∀ k ρ, maassL1 D s k (1 - ρ) = -1 * ∑ j, W k j * maassL1 D s j ρ) ∧
    (∀ X, ∃ K, ∀ k ρ, |ρ.re| ≤ X → ‖maassL1 D s k ρ‖ ≤ K * Real.exp (-(|ρ.im| / 4))) :=
  mellin_props (maassPhi1 D (s - 1 / 2)) W (by simp)
    (differentiableOn_maassPhi1 D _) (decay_maassPhi1 D _) h.2

lemma sum_W_mul_sum (hW : W * W = 1) (f : ι → ℂ) (k : ι) :
    ∑ j, W k j * ∑ l, W j l * f l = f k := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have : ∀ l, ∑ j, W k j * W j l = (W * W) k l := fun l ↦ (Matrix.mul_apply).symm
  simp_rw [this, hW, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem sum_W_maassL0 (h : MaassFE D s W) (hW : W * W = 1) (k : ι) (w : ℂ) :
    ∑ j, W k j * maassL0 D s j (1 - w) = maassL0 D s k w := by
  simp_rw [(maassL0_props h).2.1, one_mul]
  exact sum_W_mul_sum hW _ k

theorem sum_W_maassL1 (h : MaassFE D s W) (hW : W * W = 1) (k : ι) (w : ℂ) :
    ∑ j, W k j * maassL1 D s j (1 - w) = -maassL1 D s k w := by
  simp_rw [(maassL1_props h).2.1, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
  rw [sum_W_mul_sum hW _ k]

end L

/-! ### `F̂` -/

section Fhat

variable [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J} {s : ℂ} {W : Matrix ι ι ℂ}

theorem differentiableAt_maassFhat (h : MaassFE D s W) (k : ι) {ρ : ℂ} (hρ : 0 < ρ.re) :
    DifferentiableAt ℂ (maassFhat D s k) ρ := by
  have h0 := ((maassL0_props h).1 k).differentiableAt (x := ρ - (s - 1 / 2))
  have h1 := ((maassL1_props h).1 k).differentiableAt (x := ρ - (s - 1 / 2))
  exact ((differentiableAt_maassAlpha s hρ).mul (h0.comp ρ (by fun_prop))).add
    ((differentiableAt_maassBeta s hρ).mul (h1.comp ρ (by fun_prop)))

/-- `(1 + x)^m e^{−x/4} ≤ C e^{−x/5}` for `x ≥ 0`. -/
lemma pow_mul_exp_le (m : ℕ) : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x →
    (1 + x) ^ m * Real.exp (-(x / 4)) ≤ C * Real.exp (-(x / 5)) := by
  refine ⟨20 ^ m * m.factorial * Real.exp (1 / 20), fun x hx ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := (1 + x) / 20) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  have he : Real.exp ((1 + x) / 20) * Real.exp (-(x / 4)) =
      Real.exp (1 / 20) * Real.exp (-(x / 5)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 + x) ^ m * Real.exp (-(x / 4))
      ≤ Real.exp ((1 + x) / 20) * (20 ^ m * m.factorial) * Real.exp (-(x / 4)) := by gcongr
    _ = 20 ^ m * m.factorial * Real.exp (1 / 20) * Real.exp (-(x / 5)) := by
        linear_combination (20 ^ m * (m.factorial : ℝ)) * he

lemma maassAlpha_eq_ratio (s ρ : ℂ) : maassAlpha s ρ =
    (π : ℂ) ^ (-s) * (Gamma (ρ / 2 + 1 / 2) * (Gamma (ρ / 2 + (1 / 2 - s)))⁻¹) := by
  rw [maassAlpha, show (ρ + 1) / 2 = ρ / 2 + 1 / 2 by ring,
    show ρ / 2 - s + 1 / 2 = ρ / 2 + (1 / 2 - s) by ring]; ring

lemma maassBeta_eq_ratio (s ρ : ℂ) : maassBeta s ρ =
    (π : ℂ) ^ (1 - s) * (Gamma (ρ / 2 + 0) * (Gamma (ρ / 2 + (1 - s)))⁻¹) := by
  rw [maassBeta, add_zero, show ρ / 2 + 1 - s = ρ / 2 + (1 - s) by ring]; ring

/-- **Vertical decay of `F̂`** in strips `0 < x₁ ≤ Re ρ ≤ x₂`. -/
theorem norm_maassFhat_le (h : MaassFE D s W) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ∃ K : ℝ, ∀ k ρ, x₁ ≤ ρ.re → ρ.re ≤ x₂ →
      ‖maassFhat D s k ρ‖ ≤ K * Real.exp (-(|ρ.im| / 5)) := by
  obtain ⟨Ka, ma, hKa⟩ := norm_gammaRatio_le (1 / 2) (1 / 2 - s) (by norm_num) (x₂ := x₂) hx₁
  obtain ⟨Kb, mb, hKb⟩ := norm_gammaRatio_le 0 (1 - s) (by norm_num) (x₂ := x₂) hx₁
  set X := |x₁| + |x₂| + |s.re| + 1
  obtain ⟨K0, hK0⟩ := (maassL0_props h).2.2 X
  obtain ⟨K1, hK1⟩ := (maassL1_props h).2.2 X
  obtain ⟨Ca, hCa⟩ := pow_mul_exp_le ma
  obtain ⟨Cb, hCb⟩ := pow_mul_exp_le mb
  set E := Real.exp (|s.im| / 4)
  set A := ‖(π : ℂ) ^ (-s)‖ * max Ka 0 * max K0 0 * E * max Ca 0 +
    ‖(π : ℂ) ^ (1 - s)‖ * max Kb 0 * max K1 0 * E * max Cb 0
  refine ⟨A, fun k ρ h1 h2 ↦ ?_⟩
  have hre : |(ρ - (s - 1 / 2)).re| ≤ X := by
    simp only [sub_re, div_re]; norm_num
    rw [abs_le]; constructor <;>
      linarith [le_abs_self x₁, le_abs_self x₂, neg_abs_le s.re, le_abs_self s.re,
        neg_abs_le x₁]
  have him : Real.exp (-(|(ρ - (s - 1 / 2)).im| / 4)) ≤ E * Real.exp (-(|ρ.im| / 4)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (ρ - (s - 1 / 2)).im = ρ.im - s.im := by simp
    rw [this]
    have := abs_sub_abs_le_abs_sub ρ.im s.im
    linarith
  have hx : 0 ≤ |ρ.im| := abs_nonneg _
  have bL0 : ‖maassL0 D s k (ρ - (s - 1 / 2))‖ ≤ max K0 0 * (E * Real.exp (-(|ρ.im| / 4))) :=
    (hK0 k _ hre).trans (mul_le_mul (le_max_left _ _) him (by positivity) (le_max_right _ _))
  have bL1 : ‖maassL1 D s k (ρ - (s - 1 / 2))‖ ≤ max K1 0 * (E * Real.exp (-(|ρ.im| / 4))) :=
    (hK1 k _ hre).trans (mul_le_mul (le_max_left _ _) him (by positivity) (le_max_right _ _))
  have bA : ‖maassAlpha s ρ‖ ≤ ‖(π : ℂ) ^ (-s)‖ * (max Ka 0 * (1 + |ρ.im|) ^ ma) := by
    rw [maassAlpha_eq_ratio, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hKa ρ h1 h2).trans (by gcongr; exact le_max_left _ _))
      (norm_nonneg _)
  have bB : ‖maassBeta s ρ‖ ≤ ‖(π : ℂ) ^ (1 - s)‖ * (max Kb 0 * (1 + |ρ.im|) ^ mb) := by
    rw [maassBeta_eq_ratio, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hKb ρ h1 h2).trans (by gcongr; exact le_max_left _ _))
      (norm_nonneg _)
  have ea := (hCa |ρ.im| hx).trans (mul_le_mul_of_nonneg_right (le_max_left Ca 0)
    (Real.exp_pos _).le)
  have eb := (hCb |ρ.im| hx).trans (mul_le_mul_of_nonneg_right (le_max_left Cb 0)
    (Real.exp_pos _).le)
  have hKa0 := le_max_right Ka 0
  have hKb0 := le_max_right Kb 0
  have hK00 := le_max_right K0 0
  have hK10 := le_max_right K1 0
  have hE : 0 ≤ E := (Real.exp_pos _).le
  rw [maassFhat]
  calc ‖maassAlpha s ρ * maassL0 D s k (ρ - (s - 1 / 2)) +
        maassBeta s ρ * maassL1 D s k (ρ - (s - 1 / 2))‖
      ≤ ‖maassAlpha s ρ‖ * ‖maassL0 D s k (ρ - (s - 1 / 2))‖ +
        ‖maassBeta s ρ‖ * ‖maassL1 D s k (ρ - (s - 1 / 2))‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ (‖(π : ℂ) ^ (-s)‖ * (max Ka 0 * (1 + |ρ.im|) ^ ma)) *
          (max K0 0 * (E * Real.exp (-(|ρ.im| / 4)))) +
        (‖(π : ℂ) ^ (1 - s)‖ * (max Kb 0 * (1 + |ρ.im|) ^ mb)) *
          (max K1 0 * (E * Real.exp (-(|ρ.im| / 4)))) := by gcongr
    _ = ‖(π : ℂ) ^ (-s)‖ * max Ka 0 * max K0 0 * E *
          ((1 + |ρ.im|) ^ ma * Real.exp (-(|ρ.im| / 4))) +
        ‖(π : ℂ) ^ (1 - s)‖ * max Kb 0 * max K1 0 * E *
          ((1 + |ρ.im|) ^ mb * Real.exp (-(|ρ.im| / 4))) := by ring
    _ ≤ ‖(π : ℂ) ^ (-s)‖ * max Ka 0 * max K0 0 * E * (max Ca 0 * Real.exp (-(|ρ.im| / 5))) +
        ‖(π : ℂ) ^ (1 - s)‖ * max Kb 0 * max K1 0 * E *
          (max Cb 0 * Real.exp (-(|ρ.im| / 5))) := by gcongr
    _ = A * Real.exp (-(|ρ.im| / 5)) := by ring

/-- The bound for `G` in vertical strips of `0 < Re ρ < 2 Re s`. -/
theorem norm_maassG_le (h : MaassFE D s W) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 2 * s.re) :
    ∃ K : ℝ, ∀ k ρ, x₁ ≤ ρ.re → ρ.re ≤ x₂ →
      ‖maassG D s k ρ‖ ≤ K * Real.exp (-((π / 2 + 3 / 16) * |ρ.im|)) := by
  obtain ⟨Ka, hKa⟩ := norm_maassC0_le s hx₁ hx₂
  obtain ⟨Kb, hKb⟩ := norm_maassC1_le s hx₁ hx₂
  set X := |x₁| + |x₂| + |s.re| + 1
  obtain ⟨K0, hK0⟩ := (maassL0_props h).2.2 X
  obtain ⟨K1, hK1⟩ := (maassL1_props h).2.2 X
  set E := Real.exp (|s.im| / 4)
  refine ⟨(max Ka 0 * max K0 0 + max Kb 0 * max K1 0) * E, fun k ρ h1 h2 ↦ ?_⟩
  have hre : |(ρ - (s - 1 / 2)).re| ≤ X := by
    simp only [sub_re, div_re]; norm_num
    rw [abs_le]; constructor <;>
      linarith [le_abs_self x₁, le_abs_self x₂, neg_abs_le s.re, le_abs_self s.re,
        neg_abs_le x₁]
  have him : Real.exp (-(|(ρ - (s - 1 / 2)).im| / 4)) ≤ E * Real.exp (-(|ρ.im| / 4)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (ρ - (s - 1 / 2)).im = ρ.im - s.im := by simp
    rw [this]
    have := abs_sub_abs_le_abs_sub ρ.im s.im
    linarith
  have bL0 : ‖maassL0 D s k (ρ - (s - 1 / 2))‖ ≤ max K0 0 * (E * Real.exp (-(|ρ.im| / 4))) :=
    (hK0 k _ hre).trans (mul_le_mul (le_max_left _ _) him (by positivity) (le_max_right _ _))
  have bL1 : ‖maassL1 D s k (ρ - (s - 1 / 2))‖ ≤ max K1 0 * (E * Real.exp (-(|ρ.im| / 4))) :=
    (hK1 k _ hre).trans (mul_le_mul (le_max_left _ _) him (by positivity) (le_max_right _ _))
  have bA := (hKa ρ h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left Ka 0)
    (Real.exp_pos _).le)
  have bB := (hKb ρ h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left Kb 0)
    (Real.exp_pos _).le)
  have hKa0 := le_max_right Ka 0
  have hKb0 := le_max_right Kb 0
  have hK00 := le_max_right K0 0
  have hK10 := le_max_right K1 0
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hexp : Real.exp (-((π / 2 - 1 / 16) * |ρ.im|)) * Real.exp (-(|ρ.im| / 4)) =
      Real.exp (-((π / 2 + 3 / 16) * |ρ.im|)) := by rw [← Real.exp_add]; congr 1; ring
  rw [maassG]
  calc ‖maassC0 s ρ * maassL0 D s k (ρ - (s - 1 / 2)) +
        maassC1 s ρ * maassL1 D s k (ρ - (s - 1 / 2))‖
      ≤ ‖maassC0 s ρ‖ * ‖maassL0 D s k (ρ - (s - 1 / 2))‖ +
        ‖maassC1 s ρ‖ * ‖maassL1 D s k (ρ - (s - 1 / 2))‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ (max Ka 0 * Real.exp (-((π / 2 - 1 / 16) * |ρ.im|))) *
          (max K0 0 * (E * Real.exp (-(|ρ.im| / 4)))) +
        (max Kb 0 * Real.exp (-((π / 2 - 1 / 16) * |ρ.im|))) *
          (max K1 0 * (E * Real.exp (-(|ρ.im| / 4)))) := by gcongr
    _ = _ := by rw [← hexp]; ring

/-! ### The Dirichlet series of `F̂` -/

/-- The terms `Γ(ρ) λ^ν c_λ (2πλ)^{−ρ}` (`λ > 0`). -/
def maassFhatTerm (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (ρ : ℂ) (j : J) : ℂ :=
  if 0 < (D k).lam j then
    (((D k).lam j : ℝ) : ℂ) ^ (s - 1 / 2) * (D k).c j *
      ((2 * π * (D k).lam j : ℝ) : ℂ) ^ (-ρ) * Gamma ρ
  else 0

/-- The abscissa beyond which the Dirichlet series of `F̂` converges absolutely. -/
def maassAbscissa (D : ι → MaassCoeffs J) (s : ℂ) : ℝ := 2 * |s.re| + ∑ k, (D k).M + 3

lemma le_maassAbscissa (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) :
    (D k).M ≤ ∑ k, (D k).M :=
  Finset.single_le_sum (f := fun k ↦ (D k).M) (fun i _ ↦ (D i).hM) (Finset.mem_univ k)

lemma maassPhi1_eq_cpow (D : ι → MaassCoeffs J) (ν : ℂ) (k : ι) :
    (fun t : ℝ ↦ maassPhi1 D ν k t) =
      fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) • (D k).besselSum (fun j ↦ ((D k).lam j : ℂ)) ν t := by
  funext t; simp [maassPhi1]

/-- The algebra behind `hasSum_maassFhat`, for one term. -/
lemma maassFhatTerm_eq (s ρ : ℂ) (c : ℂ) {l : ℝ} (hl : l ≠ 0) (h1 : 0 < ρ.re)
    (h2 : 0 < (ρ / 2 - s + 1 / 2).re) (h3 : 0 < (ρ / 2 + 1 - s).re) :
    maassAlpha s ρ * (1 * c * ((2 * π * |l| : ℝ) : ℂ) ^ (-(ρ - (s - 1 / 2))) *
        besselKMellin (s - 1 / 2) (ρ - (s - 1 / 2))) +
      maassBeta s ρ * ((l : ℂ) * c * ((2 * π * |l| : ℝ) : ℂ) ^ (-(ρ - (s - 1 / 2) + 1)) *
        besselKMellin (s - 1 / 2) (ρ - (s - 1 / 2) + 1)) =
      if 0 < l then ((l : ℝ) : ℂ) ^ (s - 1 / 2) * c * ((2 * π * l : ℝ) : ℂ) ^ (-ρ) * Gamma ρ
      else 0 := by
  have E1 := maassAlpha_mul_besselKMellin s h1 h2
  have E2 := maassBeta_mul_besselKMellin s h1 h3
  have ha : 0 < 2 * π * |l| := by have := abs_pos.2 hl; positivity
  set A : ℂ := ((2 * π * |l| : ℝ) : ℂ)
  have hA : A ≠ 0 := ofReal_ne_zero.2 ha.ne'
  set X := A ^ (-(ρ - (s - 1 / 2)))
  have hsplit : A ^ (-(ρ - (s - 1 / 2) + 1)) = X * A⁻¹ := by
    rw [show -(ρ - (s - 1 / 2) + 1) = -(ρ - (s - 1 / 2)) + (-1) by ring, cpow_add _ _ hA,
      cpow_neg_one]
  rw [hsplit]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hfac : ∀ R : ℂ, c * X * (1 / 2 * R) + (l : ℂ) * c * (X * A⁻¹) * (π * R) =
      c * X * R * (1 / 2 + (l : ℂ) * π / A) := fun R ↦ by field_simp
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · have hfrac : 1 / 2 + (l : ℂ) * π / A = 0 := by
      simp only [A, abs_of_neg hneg]; push_cast; field_simp
      have : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
      rw [div_self this]; ring
    rw [if_neg (not_lt.2 hneg.le)]
    linear_combination (c * X) * E1 + ((l : ℂ) * c * (X * A⁻¹)) * E2 +
      hfac (((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) * Gamma ρ) +
      c * X * (((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) * Gamma ρ) * hfrac
  · have hfrac : 1 / 2 + (l : ℂ) * π / A = 1 := by
      simp only [A, abs_of_pos hpos]; push_cast; field_simp
      have : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
      rw [div_self this]; ring
    rw [if_pos hpos]
    have hAl : A = ((2 * π * l : ℝ) : ℂ) := by simp only [A, abs_of_pos hpos]
    have hX : X * ((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) =
        ((l : ℝ) : ℂ) ^ (s - 1 / 2) * ((2 * π * l : ℝ) : ℂ) ^ (-ρ) := by
      simp only [X, hAl]
      rw [show -(ρ - (s - 1 / 2)) = -ρ + (s - 1 / 2) by ring,
        cpow_add _ _ (by rw [← hAl]; exact hA), ofReal_mul (2 * π) l,
        mul_cpow_ofReal_nonneg (by positivity) hpos.le (s - 1 / 2), cpow_neg _ (s - 1 / 2)]
      field_simp
    linear_combination (c * X) * E1 + ((l : ℂ) * c * (X * A⁻¹)) * E2 +
      hfac (((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) * Gamma ρ) +
      c * X * (((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) * Gamma ρ) * hfrac + c * Gamma ρ * hX

theorem hasSum_maassFhat (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) {ρ : ℂ}
    (hρ : maassAbscissa D s ≤ ρ.re) :
    HasSum (maassFhatTerm D s k ρ) (maassFhat D s k ρ) := by
  have hM := le_maassAbscissa D s k
  have hab : maassAbscissa D s = 2 * |s.re| + ∑ k, (D k).M + 3 := rfl
  have hsr := le_abs_self s.re
  have hsr' := neg_abs_le s.re
  have hMk := (D k).hM
  have hre0 : (ρ - (s - 1 / 2)).re = ρ.re - s.re + 1 / 2 := by simp; ring
  have hre1 : (ρ - (s - 1 / 2) + 1).re = ρ.re - s.re + 3 / 2 := by simp; ring
  have hνre : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  have h0 := (D k).hasSum_mellin_besselSum (fun _ ↦ 1) (weight_one_le (D k)) (s - 1 / 2)
    (ρ - (s - 1 / 2)) (by rw [hre0, hνre, abs_lt]; constructor <;> linarith)
    (by rw [hre0]; push_cast; linarith)
  have h1 := (D k).hasSum_mellin_besselSum (fun j ↦ ((D k).lam j : ℂ)) (weight_lam_le (D k))
    (s - 1 / 2) (ρ - (s - 1 / 2) + 1) (by rw [hre1, hνre, abs_lt]; constructor <;> linarith)
    (by rw [hre1]; push_cast; linarith)
  have eL1 : maassL1 D s k (ρ - (s - 1 / 2)) = mellin (fun t : ℝ ↦
      (D k).besselSum (fun j ↦ ((D k).lam j : ℂ)) (s - 1 / 2) t) (ρ - (s - 1 / 2) + 1) := by
    rw [maassL1, maassPhi1_eq_cpow, mellin_cpow_smul]
  have hsum := (h0.mul_left (maassAlpha s ρ)).add (h1.mul_left (maassBeta s ρ))
  rw [maassFhat, eL1, show maassL0 D s k (ρ - (s - 1 / 2)) = mellin (fun t : ℝ ↦
    (D k).besselSum (fun _ ↦ 1) (s - 1 / 2) t) (ρ - (s - 1 / 2)) from rfl]
  convert hsum using 1
  funext j
  by_cases hc : (D k).c j = 0
  · simp [maassFhatTerm, hc]
  have hl : (D k).lam j ≠ 0 := fun h0 ↦ by
    have := (D k).hlam j hc; rw [h0, abs_zero] at this; linarith [(D k).hδ]
  exact (maassFhatTerm_eq s ρ ((D k).c j) hl (by linarith)
    (by simp; linarith) (by simp; linarith)).symm

lemma sum_W_Fhat (h : MaassFE D s W) (hW : W * W = 1) (k : ι) (ρ : ℂ) :
    ∑ j, W k j * maassFhat D s j (2 * s - ρ) =
      maassAlpha s (2 * s - ρ) * maassL0 D s k (ρ - (s - 1 / 2)) -
        maassBeta s (2 * s - ρ) * maassL1 D s k (ρ - (s - 1 / 2)) := by
  have e : 2 * s - ρ - (s - 1 / 2) = 1 - (ρ - (s - 1 / 2)) := by ring
  have h0 := sum_W_maassL0 h hW k (ρ - (s - 1 / 2))
  have h1 := sum_W_maassL1 h hW k (ρ - (s - 1 / 2))
  simp only [maassFhat, e, mul_add, Finset.sum_add_distrib]
  have a0 : ∑ j, W k j * (maassAlpha s (2 * s - ρ) * maassL0 D s j (1 - (ρ - (s - 1 / 2)))) =
      maassAlpha s (2 * s - ρ) * ∑ j, W k j * maassL0 D s j (1 - (ρ - (s - 1 / 2))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have a1 : ∑ j, W k j * (maassBeta s (2 * s - ρ) * maassL1 D s j (1 - (ρ - (s - 1 / 2)))) =
      maassBeta s (2 * s - ρ) * ∑ j, W k j * maassL1 D s j (1 - (ρ - (s - 1 / 2))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [a0, a1, h0, h1]; ring

/-- **The kernel in the upper half-plane**:
`e^{iπρ/2} F̂_k(ρ) − e^{−iπ(2s−ρ)/2} Σ_j W_{kj} F̂_j(2s − ρ) = G_k(ρ)`. -/
theorem maassG_eq_upper (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : ρ.re < 2 * s.re) :
    cexp (π * ρ / 2 * I) * maassFhat D s k ρ -
      cexp (-(π * (2 * s - ρ) / 2) * I) * ∑ j, W k j * maassFhat D s j (2 * s - ρ) =
      maassG D s k ρ := by
  rw [sum_W_Fhat h hW, maassG, ← maassC0_eq_upper h1 h2, ← maassC1_eq_upper h1 h2, maassFhat]
  ring

/-- **The kernel in the lower half-plane** (reflected data `λ ↦ −λ`). -/
theorem maassG_eq_lower (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : ρ.re < 2 * s.re) :
    -(cexp (-(π * ρ / 2 * I)) * maassFhat (fun k ↦ (D k).reflect) s k ρ) +
      cexp (π * (2 * s - ρ) / 2 * I) *
        ∑ j, W k j * maassFhat (fun k ↦ (D k).reflect) s j (2 * s - ρ) =
      maassG D s k ρ := by
  rw [sum_W_Fhat h.reflect hW, maassG, ← maassC0_eq_lower h1 h2, ← maassC1_eq_lower h1 h2,
    maassFhat, maassL0_reflect, maassL1_reflect]
  simp only [Pi.neg_apply]
  ring

end Fhat

end QSeries.Analytic
