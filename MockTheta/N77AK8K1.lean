module

public import MockTheta.N77AK8Core
public import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.Tactic

/-!
# The exponent `κ₁ = 0.0024569…` is transcendental, given Mares' Theorem 1

`κ₁ = (−log²y + Li₂(−y) + π²/12)/(4π²)` with `y³ + y² = 1`, `0 < y < 1` (v173 §2 Remark 2,
v176 Corollary 41, the exponent of the functions with `c = 2`). With `u = 1/y`, `u³ = u + 1`:
the field `K = ℚ(u) = ℚ[X]/(X³ − X − 1)` (irreducible by Selmer's theorem), the unit `g = 1/u`
with `1 − g³ = g²`, so `[g³]` is a cycle of the Bloch group of `K`. At the real embedding
`u ↦ 1/y`, `g³ ↦ y³ ∈ (0, 1)` and `log(1 − y³) = (2/3)·log y³`; Landen's identity
`Li₂(−y) = −Li₂(y³) − 2log²y` gives `κ₁ = 1/48 − R(y³)/(4π²)` with the Rogers dilogarithm `R`.
At a complex embedding (a root `c` of `X³ − X − 1` within `10⁻⁶` of
`−0.66236 + 0.56228i`, from `|p(c₀)| ≤ 10⁻¹⁸`), `D(c⁻³) = −0.94271 ≠ 0` (ball arithmetic,
`|D| ≥ 1/2`). Given `MaresTheorem1`, `−R(y³)/(4π²)` is transcendental, hence so is `κ₁`.
-/

@[expose] public section

open Complex Polynomial
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 QSeries.Bloch QSeries.Ball QSeries.Ball.CBall

/-- `X³ − X − 1` over `ℚ`. -/
abbrev n77_ak8_p1 : ℚ[X] := X ^ 3 - X - 1

instance n77_ak8_fact1 : Fact (Irreducible n77_ak8_p1) :=
  ⟨X_pow_sub_X_sub_one_irreducible_rat (by norm_num)⟩

/-- The cubic field `ℚ[X]/(X³ − X − 1)`. -/
abbrev n77_ak8_K1 : Type := AdjoinRoot n77_ak8_p1

instance n77_ak8_alg1 : Algebra.IsAlgebraic ℚ n77_ak8_K1 := by
  have hp : n77_ak8_p1 ≠ 0 := (Fact.out : Irreducible n77_ak8_p1).ne_zero
  have := (AdjoinRoot.powerBasis hp).finite
  infer_instance

lemma n77_ak8_root1 : AdjoinRoot.root n77_ak8_p1 ^ 3 = AdjoinRoot.root n77_ak8_p1 + 1 := by
  have h := AdjoinRoot.eval₂_root n77_ak8_p1
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma n77_ak8_root1_ne : AdjoinRoot.root n77_ak8_p1 ≠ 0 := by
  intro h
  have := n77_ak8_root1
  rw [h] at this
  norm_num at this

/-- The unit `g = 1/u`. -/
def n77_ak8_g1 : n77_ak8_K1ˣ := (Units.mk0 _ n77_ak8_root1_ne)⁻¹

lemma n77_ak8_g1_val : ((n77_ak8_g1 : n77_ak8_K1ˣ) : n77_ak8_K1) =
    (AdjoinRoot.root n77_ak8_p1)⁻¹ := by
  simp [n77_ak8_g1]

lemma n77_ak8_hab1 : 1 - ((n77_ak8_g1 ^ (3 : ℤ) : n77_ak8_K1ˣ) : n77_ak8_K1) =
    ((n77_ak8_g1 ^ (2 : ℤ) : n77_ak8_K1ˣ) : n77_ak8_K1) := by
  have hu := n77_ak8_root1
  have h0 := n77_ak8_root1_ne
  simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g1_val]
  norm_num
  field_simp
  linear_combination hu

/-- The ball of the complex root `c` of `X³ − X − 1` (radius `10⁻⁶`). -/
def n77_ak8_cB1 : CBall := ⟨-12218366563570570966, 10372226256903553814, 18446744073710⟩

/-- The ball of `p(c₀)` at the centre `c₀`. -/
def n77_ak8_pB1 : CBall :=
  let x : CBall := ⟨-12218366563570570966, 10372226256903553814, 0⟩
  add (add (mul (mul x x) x) (neg x)) (neg one)

lemma n77_ak8_pB1_chk : absLe n77_ak8_pB1 8 = true := by decide +kernel

/-- The check `D(c⁻³) ≠ 0`. -/
def n77_ak8_chk1 : Bool :=
  match invB n77_ak8_cB1 with
  | some v => n77_ak8_chkInv (mul (mul v v) v) (7780824871757617563, -19000505917158819202)
      (5187216581171745042, 25967766498305442357) (70 * S / 100) 60 (S / 2)
  | none => false

lemma n77_ak8_chk1_true : n77_ak8_chk1 = true := by decide +kernel

/-- A complex root `c` of `X³ − X − 1` with `D(c⁻³) ≠ 0`. -/
theorem n77_ak8_croot1 : ∃ c : ℂ, c ^ 3 - c - 1 = 0 ∧ blochWigner (c⁻¹ ^ 3) ≠ 0 := by
  have hm : (X ^ 3 - X - 1 : ℂ[X]).Monic := by monicity!
  have hd : (X ^ 3 - X - 1 : ℂ[X]).natDegree = 3 := by compute_degree!
  have hP : Mem ((X ^ 3 - X - 1 : ℂ[X]).eval (n77_ak8_cB1).c) n77_ak8_pB1 := by
    have hx := mem_ptB (-12218366563570570966) 10372226256903553814
    have h := mem_add (mem_add (mem_mul (mem_mul hx hx) hx) (mem_neg hx)) (mem_neg mem_one)
    convert h using 1
    · simp only [eval_sub, eval_pow, eval_X, eval_one]
      have e : (n77_ak8_cB1).c = (ptB (-12218366563570570966) 10372226256903553814).c := rfl
      rw [e]; ring
    · rfl
  obtain ⟨c, hc, hmem⟩ := n77_ak8_root_ball hm (by rw [hd]; norm_num) _ _ _ (by norm_num) hP
    n77_ak8_pB1_chk (by rw [hd]; norm_num [S])
  refine ⟨c, by simpa [IsRoot] using hc, ?_⟩
  have hchk := n77_ak8_chk1_true
  unfold n77_ak8_chk1 at hchk
  cases hv : invB n77_ak8_cB1 with
  | none => rw [hv] at hchk; simp at hchk
  | some v =>
    rw [hv] at hchk
    have hi := (mem_invB hmem hv).1
    have hw := mem_mul (mem_mul hi hi) hi
    rw [show c⁻¹ * c⁻¹ * c⁻¹ = c⁻¹ ^ 3 by ring] at hw
    exact n77_ak8_bw_ne_zero_inv hw hchk

/-- **`κ₁` is transcendental, given Mares' Theorem 1.** For `0 < y`, `y³ + y² = 1`, the
exponent `(−log²y + Li₂(−y) + π²/12)/(4π²) = 0.0024569…` is transcendental. -/
theorem n77_ak8_kappa1_transc (hM : MaresTheorem1) {y : ℝ} (hy : 0 < y)
    (h : y ^ 3 + y ^ 2 = 1) :
    Transcendental ℚ ((-(Real.log y) ^ 2 + Li2R (-y) + π ^ 2 / 12) / (4 * π ^ 2)) := by
  have hy1 : y < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨c, hc, hD⟩ := n77_ak8_croot1
  have hy0 : y ≠ 0 := hy.ne'
  let s : n77_ak8_K1 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) ((y⁻¹ : ℝ) : ℂ) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    push_cast
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    field_simp
    linear_combination (-1 : ℂ) * (by exact_mod_cast h : (y : ℂ) ^ 3 + y ^ 2 = 1))
  let σ : n77_ak8_K1 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) c (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    exact hc)
  have hs : s ((n77_ak8_g1 ^ (3 : ℤ) : n77_ak8_K1ˣ) : n77_ak8_K1) = ((y ^ 3 : ℝ) : ℂ) := by
    simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g1_val, map_zpow₀, map_inv₀, s,
      AdjoinRoot.lift_root]
    push_cast
    simp
  have hσ : σ ((n77_ak8_g1 ^ (3 : ℤ) : n77_ak8_K1ˣ) : n77_ak8_K1) = c⁻¹ ^ 3 := by
    simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g1_val, map_zpow₀, map_inv₀, σ,
      AdjoinRoot.lift_root]
    norm_num
  have hy3 : 1 - y ^ 3 = y ^ 2 := by linarith
  have hr : Real.log (1 - y ^ 3) = ((2 / 3 : ℚ) : ℝ) * Real.log (y ^ 3) := by
    rw [hy3, Real.log_pow, Real.log_pow]; push_cast; ring
  have hT := n77_ak8_transc hM s σ n77_ak8_g1 3 2 n77_ak8_hab1 (pow_pos hy 3)
    (by nlinarith [pow_pos hy 2]) hs (2 / 3) (by norm_num) hr (by rw [hσ]; exact hD) 1
    one_ne_zero
  have hT2 := transcendental_add_rat hT (1 / 48)
  -- Landen: `Li₂(−y) = −Li₂(y³) − 2 log² y`
  have hL := Li2R_landen (y := -y) (by linarith) (by linarith)
  have e1 : -y / (-y - 1) = y ^ 3 := by
    rw [div_eq_iff (by linarith : -y - 1 ≠ 0)]
    linear_combination y * h
  have e2 : Real.log (1 - -y) = -2 * Real.log y := by
    have : 1 - -y = (y ^ 2)⁻¹ := by field_simp; linarith
    rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [e1, e2] at hL
  convert hT2 using 1
  rw [hy3, Real.log_pow, Real.log_pow, eq_ratCast]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  push_cast
  linear_combination (24 : ℝ) * hL

end MockTheta.N77
