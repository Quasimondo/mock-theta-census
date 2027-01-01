module

public import MockTheta.N77AK8Core
public import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.Tactic

/-!
# The exponent `κ₂ = 0.0017469…` is transcendental, given Mares' Theorem 1

`κ₂ = (−(3/2)log²y + Li₂(−y) + π²/12)/(4π²)` with `y⁴ + y³ = 1`, `0 < y < 1` (v173 §2
Remark 2, v176 Corollary 41, the exponent of the functions with `c = 3`). With `u = 1/y`,
`u⁴ = u + 1`: the field `K = ℚ[X]/(X⁴ − X − 1)` (irreducible by Selmer's theorem), the unit
`g = 1/u` with `1 − g⁴ = g³`, so `[g⁴]` is a cycle. At the real embedding `u ↦ 1/y`,
`g⁴ ↦ y⁴ ∈ (0, 1)` and `log(1 − y⁴) = (3/4)·log y⁴`; Landen's identity
`Li₂(−y) = −Li₂(y⁴) − (9/2)log²y` gives `κ₂ = 1/48 − R(y⁴)/(4π²)`. At a complex embedding (a
root `c` of `X⁴ − X − 1` within `5·10⁻⁵` of `−0.24813 + 1.03398i`), `|c⁻⁴| = 0.78 < 1` and
`D(c⁻⁴) = −0.98137 ≠ 0` (ball arithmetic, the series inside the disc, `|D| ≥ 1/2`). Given
`MaresTheorem1`, `κ₂` is transcendental.
-/

@[expose] public section

open Complex Polynomial
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 QSeries.Bloch QSeries.Ball QSeries.Ball.CBall

/-- `X⁴ − X − 1` over `ℚ`. -/
abbrev n77_ak8_p2 : ℚ[X] := X ^ 4 - X - 1

instance n77_ak8_fact2 : Fact (Irreducible n77_ak8_p2) :=
  ⟨X_pow_sub_X_sub_one_irreducible_rat (by norm_num)⟩

/-- The quartic field `ℚ[X]/(X⁴ − X − 1)`. -/
abbrev n77_ak8_K2 : Type := AdjoinRoot n77_ak8_p2

instance n77_ak8_alg2 : Algebra.IsAlgebraic ℚ n77_ak8_K2 := by
  have hp : n77_ak8_p2 ≠ 0 := (Fact.out : Irreducible n77_ak8_p2).ne_zero
  have := (AdjoinRoot.powerBasis hp).finite
  infer_instance

lemma n77_ak8_root2 : AdjoinRoot.root n77_ak8_p2 ^ 4 = AdjoinRoot.root n77_ak8_p2 + 1 := by
  have h := AdjoinRoot.eval₂_root n77_ak8_p2
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one] at h
  linear_combination h

lemma n77_ak8_root2_ne : AdjoinRoot.root n77_ak8_p2 ≠ 0 := by
  intro h
  have := n77_ak8_root2
  rw [h] at this
  norm_num at this

/-- The unit `g = 1/u`. -/
def n77_ak8_g2 : n77_ak8_K2ˣ := (Units.mk0 _ n77_ak8_root2_ne)⁻¹

lemma n77_ak8_g2_val : ((n77_ak8_g2 : n77_ak8_K2ˣ) : n77_ak8_K2) =
    (AdjoinRoot.root n77_ak8_p2)⁻¹ := by
  simp [n77_ak8_g2]

lemma n77_ak8_hab2 : 1 - ((n77_ak8_g2 ^ (4 : ℤ) : n77_ak8_K2ˣ) : n77_ak8_K2) =
    ((n77_ak8_g2 ^ (3 : ℤ) : n77_ak8_K2ˣ) : n77_ak8_K2) := by
  have hu := n77_ak8_root2
  have h0 := n77_ak8_root2_ne
  simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g2_val]
  norm_num
  field_simp
  linear_combination hu

/-- The ball of the complex root `c` of `X⁴ − X − 1` (radius `5·10⁻⁵`). -/
def n77_ak8_cB2 : CBall := ⟨-4577117978537150139, 19073602455630421453, 922337203685477⟩

/-- The ball of `p(c₀)` at the centre `c₀`. -/
def n77_ak8_pB2 : CBall :=
  let x : CBall := ⟨-4577117978537150139, 19073602455630421453, 0⟩
  add (add (mul (mul (mul x x) x) x) (neg x)) (neg one)

lemma n77_ak8_pB2_chk : absLe n77_ak8_pB2 24 = true := by decide +kernel

/-- The check `D(c⁻⁴) ≠ 0`. -/
def n77_ak8_chk2 : Bool :=
  match invB n77_ak8_cB2 with
  | some v => n77_ak8_chkDisc (mul (mul v v) (mul v v))
      (-4531407180137036345, -17378152477046783433)
      (-3398555385102777259, 15942463474523403794) (80 * S / 100) 80 (S / 2)
  | none => false

lemma n77_ak8_chk2_true : n77_ak8_chk2 = true := by decide +kernel

/-- A complex root `c` of `X⁴ − X − 1` with `D(c⁻⁴) ≠ 0`. -/
theorem n77_ak8_croot2 : ∃ c : ℂ, c ^ 4 - c - 1 = 0 ∧ blochWigner (c⁻¹ ^ 4) ≠ 0 := by
  have hm : (X ^ 4 - X - 1 : ℂ[X]).Monic := by monicity!
  have hd : (X ^ 4 - X - 1 : ℂ[X]).natDegree = 4 := by compute_degree!
  have hP : Mem ((X ^ 4 - X - 1 : ℂ[X]).eval (n77_ak8_cB2).c) n77_ak8_pB2 := by
    have hx := mem_ptB (-4577117978537150139) 19073602455630421453
    have h := mem_add (mem_add (mem_mul (mem_mul (mem_mul hx hx) hx) hx) (mem_neg hx))
      (mem_neg mem_one)
    convert h using 1
    · simp only [eval_sub, eval_pow, eval_X, eval_one]
      have e : (n77_ak8_cB2).c = (ptB (-4577117978537150139) 19073602455630421453).c := rfl
      rw [e]; ring
    · rfl
  obtain ⟨c, hc, hmem⟩ := n77_ak8_root_ball hm (by rw [hd]; norm_num) _ _ _ (by norm_num) hP
    n77_ak8_pB2_chk (by rw [hd]; norm_num [S])
  refine ⟨c, by simpa [IsRoot] using hc, ?_⟩
  have hchk := n77_ak8_chk2_true
  unfold n77_ak8_chk2 at hchk
  cases hv : invB n77_ak8_cB2 with
  | none => rw [hv] at hchk; simp at hchk
  | some v =>
    rw [hv] at hchk
    have hi := (mem_invB hmem hv).1
    have hw := mem_mul (mem_mul hi hi) (mem_mul hi hi)
    rw [show c⁻¹ * c⁻¹ * (c⁻¹ * c⁻¹) = c⁻¹ ^ 4 by ring] at hw
    exact n77_ak8_bw_ne_zero_disc hw hchk

/-- **`κ₂` is transcendental, given Mares' Theorem 1.** For `0 < y`, `y⁴ + y³ = 1`, the
exponent `(−(3/2)log²y + Li₂(−y) + π²/12)/(4π²) = 0.0017469…` is transcendental. -/
theorem n77_ak8_kappa2_transc (hM : MaresTheorem1) {y : ℝ} (hy : 0 < y)
    (h : y ^ 4 + y ^ 3 = 1) :
    Transcendental ℚ ((-(3 / 2) * (Real.log y) ^ 2 + Li2R (-y) + π ^ 2 / 12) / (4 * π ^ 2)) := by
  have hy1 : y < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [pow_le_pow_left₀ zero_le_one hc 3, pow_le_pow_left₀ zero_le_one hc 4]
  obtain ⟨c, hc, hD⟩ := n77_ak8_croot2
  have hy0 : y ≠ 0 := hy.ne'
  let s : n77_ak8_K2 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) ((y⁻¹ : ℝ) : ℂ) (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    push_cast
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0
    field_simp
    linear_combination (-1 : ℂ) * (by exact_mod_cast h : (y : ℂ) ^ 4 + y ^ 3 = 1))
  let σ : n77_ak8_K2 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) c (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    exact hc)
  have hs : s ((n77_ak8_g2 ^ (4 : ℤ) : n77_ak8_K2ˣ) : n77_ak8_K2) = ((y ^ 4 : ℝ) : ℂ) := by
    simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g2_val, map_zpow₀, map_inv₀, s,
      AdjoinRoot.lift_root]
    push_cast
    simp
  have hσ : σ ((n77_ak8_g2 ^ (4 : ℤ) : n77_ak8_K2ˣ) : n77_ak8_K2) = c⁻¹ ^ 4 := by
    simp only [Units.val_zpow_eq_zpow_val, n77_ak8_g2_val, map_zpow₀, map_inv₀, σ,
      AdjoinRoot.lift_root]
    norm_num
  have hy3 : 1 - y ^ 4 = y ^ 3 := by linarith
  have hr : Real.log (1 - y ^ 4) = ((3 / 4 : ℚ) : ℝ) * Real.log (y ^ 4) := by
    rw [hy3, Real.log_pow, Real.log_pow]; push_cast; ring
  have hT := n77_ak8_transc hM s σ n77_ak8_g2 4 3 n77_ak8_hab2 (pow_pos hy 4)
    (by nlinarith [pow_pos hy 3]) hs (3 / 4) (by norm_num) hr (by rw [hσ]; exact hD) 1
    one_ne_zero
  have hT2 := transcendental_add_rat hT (1 / 48)
  -- Landen: `Li₂(−y) = −Li₂(y⁴) − (9/2) log² y`
  have hL := Li2R_landen (y := -y) (by linarith) (by linarith)
  have e1 : -y / (-y - 1) = y ^ 4 := by
    rw [div_eq_iff (by linarith : -y - 1 ≠ 0)]
    linear_combination y * h
  have e2 : Real.log (1 - -y) = -3 * Real.log y := by
    have : 1 - -y = (y ^ 3)⁻¹ := by field_simp; linarith
    rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [e1, e2] at hL
  convert hT2 using 1
  rw [hy3, Real.log_pow, Real.log_pow, eq_ratCast]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  push_cast
  linear_combination (24 : ℝ) * hL

end MockTheta.N77
