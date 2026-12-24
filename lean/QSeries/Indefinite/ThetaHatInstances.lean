module

public import QSeries.Indefinite.ThetaHatSL2
import Mathlib.Tactic

/-!
# The lattices `diag(10, −2)` (`ℚ(√5)`) and `diag(20, −8)` (`ℚ(√10)`)

* `rhoC_sub_sign_le`: `|ρ^c(r√v) − sgn B(c, r)| ≤ e^{−πvB(c,r)²/(−Q(c))}` for `c` in the
  negative cone (from `abs_erfE_sub_sign_le`): the completed function `ϑ̂` differs from the
  holomorphic sum `Σ (sgn B(c₁, r) − sgn B(c₂, r)) q^{Q(r)} e(B(r, b))` by terms that are
  exponentially small in `v·B(c, r)²`.
* For `A = diag(10, −2)`, `Q(r) = 5r₁² − r₂²`, the vectors `c₁ = (1/10, 1/2)`, `c₂ = (−1/10, 1/2)`
  (`c5₁`, `c5₂`) lie in the negative cone, `B(c₁, c₂) < 0`, and in the coordinates
  `r = (x/10, y/2)` one has `Q(r) = (x² − 5y²)/20`, `B(c₁, r) = (x − 5y)/10`,
  `B(c₂, r) = −(x + 5y)/10` (`dict5`): `B(c₁, r) > 0 > B(c₂, r)` is the norm cone `|5y| < x` of
  `ℚ(√5)` used in `MockTheta.N25Defs.n25_cone5`. The characteristics of the blueprint are
  `(1/5, 0)` (`x ≡ 2 mod 10`, `y` even) and `(7/10, 1/2)` (`x ≡ 7 mod 10`, `y` odd).
* For `A = diag(20, −8)`, `Q(r) = 10r₁² − 4r₂²`, `c₁ = (3/20, 1/4)`, `c₂ = (−3/20, 1/4)`
  (`c10₁`, `c10₂`); with `r = (x/20, y/4)`: `Q(r) = (x² − 10y²)/40`, `B(c₁, r) = (3x − 10y)/20`,
  `B(c₂, r) = −(3x + 10y)/20` (`dict10`): the cone `|10y| < 3x` of
  `MockTheta.N25C110.n25_cone10Set`.
* `thetaHat5_S`, `thetaHat5_T`, `thetaHat10_S`, `thetaHat10_T`, `thetaHat5_SL2`,
  `thetaHat10_SL2`: the modular laws for these instances.
-/

@[expose] public section

noncomputable section

open Complex Real
open scoped MatrixGroups

namespace QSeries.Indefinite

lemma sign_pos_mul {k : ℝ} (hk : 0 < k) (x : ℝ) : Real.sign (k * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hk h)]
  · simp [h]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hk h)]

/-- `|ρ^c(r√v) − sgn B(c, r)| ≤ e^{−πvB(c,r)²/(−Q(c))}`. -/
theorem rhoC_sub_sign_le (N1 N2 : ℝ) {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0) {v : ℝ} (hv : 0 < v)
    (r : ℝ × ℝ) :
    |rhoC N1 N2 c v r - Real.sign (Bf N1 N2 c r)| ≤
      rexp (-π * (v * Bf N1 N2 c r ^ 2 / (-Qf N1 N2 c))) := by
  have hq : 0 < -Qf N1 N2 c := neg_pos.2 hc
  have e : √v * Bf N1 N2 c r / √(-Qf N1 N2 c) = √v / √(-Qf N1 N2 c) * Bf N1 N2 c r := by ring
  have hk : 0 < √v / √(-Qf N1 N2 c) := div_pos (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 hq)
  have h := abs_erfE_sub_sign_le (√v * Bf N1 N2 c r / √(-Qf N1 N2 c))
  rw [e, sign_pos_mul hk] at h
  rw [rhoC, e]
  refine h.trans_eq ?_
  congr 1
  rw [mul_pow, div_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hq.le]
  ring

/-! ### `diag(10, −2)` -/

/-- `c₁ = (1/10, 1/2)` for `diag(10, −2)`. -/
def c5₁ : ℝ × ℝ := (1 / 10, 1 / 2)

/-- `c₂ = (−1/10, 1/2)` for `diag(10, −2)`. -/
def c5₂ : ℝ × ℝ := (-1 / 10, 1 / 2)

lemma negCone_c5₁ : NegCone 10 2 c5₁ := by
  constructor <;> simp only [Qf, c5₁] <;> norm_num

lemma negCone_c5₂ : NegCone 10 2 c5₂ := by
  constructor <;> simp only [Qf, c5₂] <;> norm_num

lemma Bf_c5 : Bf 10 2 c5₁ c5₂ < 0 := by simp only [Bf, c5₁, c5₂]; norm_num

/-- The dictionary `r = (x/10, y/2)` for `diag(10, −2)`. -/
lemma dict5 (x y : ℝ) :
    Qf 10 2 (x / 10, y / 2) = (x ^ 2 - 5 * y ^ 2) / 20 ∧
      Bf 10 2 c5₁ (x / 10, y / 2) = (x - 5 * y) / 10 ∧
      Bf 10 2 c5₂ (x / 10, y / 2) = -(x + 5 * y) / 10 := by
  simp only [Qf, Bf, c5₁, c5₂]
  refine ⟨by ring, by ring, by ring⟩

/-- In the coordinates of `dict5`, `B(c₁, r) > 0 > B(c₂, r)` is the cone `|5y| < x`. -/
lemma cone5_iff (x y : ℝ) :
    (0 < Bf 10 2 c5₁ (x / 10, y / 2) ∧ Bf 10 2 c5₂ (x / 10, y / 2) < 0) ↔ |5 * y| < x := by
  obtain ⟨-, h1, h2⟩ := dict5 x y
  rw [h1, h2, abs_lt]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

theorem thetaHat5_S (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat 10 2 c5₁ c5₂ a b (-1 / τ) =
      -τ * cexp (2 * π * I * Bf 10 2 a b) / (√20 : ℂ) *
        ∑ j : Fin 10, ∑ l : Fin 2,
          thetaHat 10 2 c5₁ c5₂ (-b + (((j : ℕ) : ℝ) / 10, ((l : ℕ) : ℝ) / 2)) a τ := by
  have := thetaHat_S 10 2 (by exact_mod_cast negCone_c5₁) (by exact_mod_cast negCone_c5₂)
    a b τ hτ
  norm_num at this ⊢
  exact this

theorem thetaHat5_T (a b : ℝ × ℝ) (τ : ℂ) :
    thetaHat 10 2 c5₁ c5₂ a b (τ + 1) =
      cexp (-(2 * π * I * (Qf 10 2 a + Bf 10 2 a (1 / 2, 1 / 2)))) *
        thetaHat 10 2 c5₁ c5₂ a (a + b + (1 / 2, 1 / 2)) τ := by
  have := thetaHat_T 10 2 c5₁ c5₂ a b τ
  norm_num at this ⊢
  exact this

theorem thetaHat5_SL2 (γ : SL(2, ℤ)) : HatLaw 10 2 c5₁ c5₂ γ :=
  thetaHat_SL2 (by exact_mod_cast negCone_c5₁) (by exact_mod_cast negCone_c5₂) γ

/-! ### `diag(20, −8)` -/

/-- `c₁ = (3/20, 1/4)` for `diag(20, −8)`. -/
def c10₁ : ℝ × ℝ := (3 / 20, 1 / 4)

/-- `c₂ = (−3/20, 1/4)` for `diag(20, −8)`. -/
def c10₂ : ℝ × ℝ := (-3 / 20, 1 / 4)

lemma negCone_c10₁ : NegCone 20 8 c10₁ := by
  constructor <;> simp only [Qf, c10₁] <;> norm_num

lemma negCone_c10₂ : NegCone 20 8 c10₂ := by
  constructor <;> simp only [Qf, c10₂] <;> norm_num

lemma Bf_c10 : Bf 20 8 c10₁ c10₂ < 0 := by simp only [Bf, c10₁, c10₂]; norm_num

/-- The dictionary `r = (x/20, y/4)` for `diag(20, −8)`. -/
lemma dict10 (x y : ℝ) :
    Qf 20 8 (x / 20, y / 4) = (x ^ 2 - 10 * y ^ 2) / 40 ∧
      Bf 20 8 c10₁ (x / 20, y / 4) = (3 * x - 10 * y) / 20 ∧
      Bf 20 8 c10₂ (x / 20, y / 4) = -(3 * x + 10 * y) / 20 := by
  simp only [Qf, Bf, c10₁, c10₂]
  refine ⟨by ring, by ring, by ring⟩

/-- In the coordinates of `dict10`, `B(c₁, r) > 0 > B(c₂, r)` is the cone `|10y| < 3x`. -/
lemma cone10_iff (x y : ℝ) :
    (0 < Bf 20 8 c10₁ (x / 20, y / 4) ∧ Bf 20 8 c10₂ (x / 20, y / 4) < 0) ↔
      |10 * y| < 3 * x := by
  obtain ⟨-, h1, h2⟩ := dict10 x y
  rw [h1, h2, abs_lt]
  constructor
  · rintro ⟨a, b⟩; constructor <;> linarith
  · rintro ⟨a, b⟩; constructor <;> linarith

theorem thetaHat10_S (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat 20 8 c10₁ c10₂ a b (-1 / τ) =
      -τ * cexp (2 * π * I * Bf 20 8 a b) / (√160 : ℂ) *
        ∑ j : Fin 20, ∑ l : Fin 8,
          thetaHat 20 8 c10₁ c10₂ (-b + (((j : ℕ) : ℝ) / 20, ((l : ℕ) : ℝ) / 8)) a τ := by
  have := thetaHat_S 20 8 (by exact_mod_cast negCone_c10₁) (by exact_mod_cast negCone_c10₂)
    a b τ hτ
  norm_num at this ⊢
  exact this

theorem thetaHat10_T (a b : ℝ × ℝ) (τ : ℂ) :
    thetaHat 20 8 c10₁ c10₂ a b (τ + 1) =
      cexp (-(2 * π * I * (Qf 20 8 a + Bf 20 8 a (1 / 2, 1 / 2)))) *
        thetaHat 20 8 c10₁ c10₂ a (a + b + (1 / 2, 1 / 2)) τ := by
  have := thetaHat_T 20 8 c10₁ c10₂ a b τ
  norm_num at this ⊢
  exact this

theorem thetaHat10_SL2 (γ : SL(2, ℤ)) : HatLaw 20 8 c10₁ c10₂ γ :=
  thetaHat_SL2 (by exact_mod_cast negCone_c10₁) (by exact_mod_cast negCone_c10₂) γ

end QSeries.Indefinite
