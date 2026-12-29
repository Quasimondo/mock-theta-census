module

public import MockTheta.N77AK8Core
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# The exponent `κ₃ = 0.0286958…` is transcendental, given Mares' Theorem 1

`κ₃ = (−3log²y + 2(π²/6 − Li₂(y)))/(4π²)` with `y³ + y = 1`, `0 < y < 1` (v173 §2 Remark 2,
v174, v176 Corollary 41: the exponent of the classes `(2, ±1, 2)` with two factors `1/(−q)` at
the roots of even order). The field `K = ℚ[X]/(X³ + X − 1)` (irreducible: no rational root),
the unit `g = y` with `1 − g³ = g`, so `[g³]` is a cycle. At the real embedding `g ↦ y`,
`g³ ↦ y³ = 1 − y ∈ (0, 1)` and `log(1 − y³) = (1/3)·log y³`; Euler's reflection
`π²/6 − Li₂(y) = Li₂(y³) + 3log²y` gives `κ₃ = 2R(y³)/(4π²) = −n·R(y³)/(4π²)` with `n = −2`.
At a complex embedding (a root `c` of `X³ + X − 1` within `10⁻⁶` of `−0.34116 + 1.16154i`),
`|c³| = 1.77` and `D(c³) = −0.79158 ≠ 0` (ball arithmetic with the inversion formula,
`|D| ≥ 1/2`). Given `MaresTheorem1`, `κ₃` is transcendental.
-/

@[expose] public section

open Complex Polynomial
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 QSeries.Bloch QSeries.Ball QSeries.Ball.CBall

/-- `X³ + X − 1` over `ℚ`. -/
abbrev n77_ak8_p3 : ℚ[X] := X ^ 3 + X - 1

/-- `X³ + X − 1` has no rational root: a root would be an integer dividing `−1`. -/
lemma n77_ak8_p3_noRoot (x : ℚ) : ¬ IsRoot n77_ak8_p3 x := by
  intro hx
  have hx' : aeval x (X ^ 3 + X - 1 : ℤ[X]) = 0 := by
    simpa [IsRoot] using hx
  obtain ⟨n, rfl, hn⟩ := exists_integer_of_is_root_of_monic (by monicity!) hx'
  have hc : (X ^ 3 + X - 1 : ℤ[X]).coeff 0 = -1 := by simp
  rw [hc] at hn
  have hu : IsUnit n := isUnit_of_dvd_one (by simpa using hn)
  rcases Int.isUnit_iff.1 hu with rfl | rfl <;> norm_num [IsRoot] at hx

instance n77_ak8_fact3 : Fact (Irreducible n77_ak8_p3) :=
  ⟨irreducible_of_degree_le_three_of_not_isRoot (by
    rw [show (X ^ 3 + X - 1 : ℚ[X]).natDegree = 3 by compute_degree!]; decide) n77_ak8_p3_noRoot⟩

/-- The cubic field `ℚ[X]/(X³ + X − 1)`. -/
abbrev n77_ak8_K3 : Type := AdjoinRoot n77_ak8_p3

instance n77_ak8_alg3 : Algebra.IsAlgebraic ℚ n77_ak8_K3 := by
  have hp : n77_ak8_p3 ≠ 0 := (Fact.out : Irreducible n77_ak8_p3).ne_zero
  have := (AdjoinRoot.powerBasis hp).finite
  infer_instance

lemma n77_ak8_root3 : AdjoinRoot.root n77_ak8_p3 ^ 3 + AdjoinRoot.root n77_ak8_p3 = 1 := by
  have h := AdjoinRoot.eval₂_root n77_ak8_p3
  simp only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma n77_ak8_root3_ne : AdjoinRoot.root n77_ak8_p3 ≠ 0 := by
  intro h
  have := n77_ak8_root3
  rw [h] at this
  norm_num at this

/-- The unit `g = y`. -/
def n77_ak8_g3 : n77_ak8_K3ˣ := Units.mk0 _ n77_ak8_root3_ne

lemma n77_ak8_g3_val : ((n77_ak8_g3 : n77_ak8_K3ˣ) : n77_ak8_K3) =
    AdjoinRoot.root n77_ak8_p3 := rfl

lemma n77_ak8_hab3 : 1 - ((n77_ak8_g3 ^ (3 : ℤ) : n77_ak8_K3ˣ) : n77_ak8_K3) =
    ((n77_ak8_g3 ^ (1 : ℤ) : n77_ak8_K3ˣ) : n77_ak8_K3) := by
  have hu := n77_ak8_root3
  simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g3_val]
  norm_num
  linear_combination -hu

/-- The ball of the complex root `c` of `X³ + X − 1` (radius `10⁻⁶`). -/
def n77_ak8_cB3 : CBall := ⟨-6293363185795884517, 21426656936767602945, 18446744073710⟩

/-- The ball of `p(c₀)` at the centre `c₀`. -/
def n77_ak8_pB3 : CBall :=
  let x : CBall := ⟨-6293363185795884517, 21426656936767602945, 0⟩
  add (add (mul (mul x x) x) x) (neg one)

lemma n77_ak8_pB3_chk : absLe n77_ak8_pB3 16 = true := by decide +kernel

/-- The check `D(c³) ≠ 0`. -/
def n77_ak8_chk3 : Bool :=
  n77_ak8_chkInv (mul (mul n77_ak8_cB3 n77_ak8_cB3) n77_ak8_cB3)
    (10576765907886414466, -13166357730669860194) (3525588635962138155, 34245984532854701761)
    (60 * S / 100) 60 (S / 2)

lemma n77_ak8_chk3_true : n77_ak8_chk3 = true := by decide +kernel

/-- A complex root `c` of `X³ + X − 1` with `D(c³) ≠ 0`. -/
theorem n77_ak8_croot3 : ∃ c : ℂ, c ^ 3 + c - 1 = 0 ∧ blochWigner (c ^ 3) ≠ 0 := by
  have hm : (X ^ 3 + X - 1 : ℂ[X]).Monic := by monicity!
  have hd : (X ^ 3 + X - 1 : ℂ[X]).natDegree = 3 := by compute_degree!
  have hP : Mem ((X ^ 3 + X - 1 : ℂ[X]).eval (n77_ak8_cB3).c) n77_ak8_pB3 := by
    have hx := mem_ptB (-6293363185795884517) 21426656936767602945
    have h := mem_add (mem_add (mem_mul (mem_mul hx hx) hx) hx) (mem_neg mem_one)
    convert h using 1
    · simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one]
      have e : (n77_ak8_cB3).c = (ptB (-6293363185795884517) 21426656936767602945).c := rfl
      rw [e]; ring
    · rfl
  obtain ⟨c, hc, hmem⟩ := n77_ak8_root_ball hm (by rw [hd]; norm_num) _ _ _ (by norm_num) hP
    n77_ak8_pB3_chk (by rw [hd]; norm_num [S])
  refine ⟨c, by simpa [IsRoot] using hc, ?_⟩
  have hw := mem_mul (mem_mul hmem hmem) hmem
  rw [show c * c * c = c ^ 3 by ring] at hw
  exact n77_ak8_bw_ne_zero_inv hw n77_ak8_chk3_true

/-- **`κ₃` is transcendental, given Mares' Theorem 1.** For `0 < y`, `y³ + y = 1`, the exponent
`(−3log²y + 2(π²/6 − Li₂(y)))/(4π²) = 0.0286958…` is transcendental. -/
theorem n77_ak8_kappa3_transc (hM : MaresTheorem1) {y : ℝ} (hy : 0 < y)
    (h : y ^ 3 + y = 1) :
    Transcendental ℚ ((-3 * (Real.log y) ^ 2 + 2 * (π ^ 2 / 6 - Li2R y)) / (4 * π ^ 2)) := by
  have hy1 : y < 1 := by nlinarith [pow_pos hy 3]
  obtain ⟨c, hc, hD⟩ := n77_ak8_croot3
  let s : n77_ak8_K3 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (y : ℂ) (by
    simp only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]
    linear_combination (by exact_mod_cast h : (y : ℂ) ^ 3 + y = 1))
  let σ : n77_ak8_K3 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) c (by
    simp only [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]
    exact hc)
  have hs : s ((n77_ak8_g3 ^ (3 : ℤ) : n77_ak8_K3ˣ) : n77_ak8_K3) = ((y ^ 3 : ℝ) : ℂ) := by
    simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g3_val, map_zpow₀, s, AdjoinRoot.lift_root]
    push_cast
    simp
  have hσ : σ ((n77_ak8_g3 ^ (3 : ℤ) : n77_ak8_K3ˣ) : n77_ak8_K3) = c ^ 3 := by
    simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g3_val, map_zpow₀, σ, AdjoinRoot.lift_root]
    norm_num
  have hy3 : 1 - y ^ 3 = y := by linarith
  have hr : Real.log (1 - y ^ 3) = ((1 / 3 : ℚ) : ℝ) * Real.log (y ^ 3) := by
    rw [hy3, Real.log_pow]; push_cast; ring
  have hT := n77_ak8_transc hM s σ n77_ak8_g3 3 1 n77_ak8_hab3 (pow_pos hy 3)
    (by nlinarith [pow_pos hy 3]) hs (1 / 3) (by norm_num) hr (by rw [hσ]; exact hD) (-2)
    (by norm_num)
  -- Euler's reflection: `π²/6 − Li₂(y) = Li₂(y³) + 3 log² y`
  have hR := Li2R_reflection hy hy1
  have e1 : 1 - y = y ^ 3 := by linarith
  rw [e1, Real.log_pow] at hR
  convert hT using 1
  rw [hy3, Real.log_pow]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  push_cast
  linear_combination (-24 : ℝ) * hR

end MockTheta.N77
