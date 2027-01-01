module

public import QSeries.AppellLerch.HeckeResidueEven
public import QSeries.AppellLerch.HeckeThm03
public import QSeries.AppellLerch.HeckeAnalytic
public import QSeries.AppellLerch.NegDegree
import Mathlib.Tactic

/-!
# Hickerson–Mortenson's Theorem 0.3 for even `n`

For `n = 2h` (`h ≥ 1`), `p ≥ 1`, `b = n + p`, `D = p(2n + p)`, `0 < ‖q‖ < 1` (Hickerson–Mortenson,
*Hecke-type double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014),
Theorem 0.3, with `θ_{n,p}` as in `heckeEvTheta`):

`f_{n,n+p,n}(x, y, q) = g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}(x, y, q)/J̄_{0,np(2n+p)}`

for `x, y ≠ 0` off the poles: `y` generic (no `x` is a pole of both types) and `x` outside the
pole sets `heckeEvPoleI`, `heckeEvPoleII` (`heckeEvF_eq_heckeG_add_theta`, `heckeEvDiff_eq_zero`).
This is the even analogue of `HeckeThm03.lean`, with `E = 3ph + p²` in place of `e`.

Proof (H–M §5): the difference `W = f − g − θ/J̄` (`heckeEvDiff`) satisfies `W(q^D x) = K·W(x)`
(`heckeEvDiff_shift_x`, from H–M Prop. 5.5 and Lemma 5.9), is holomorphic off the countable
discrete pole set (`differentiableAt_heckeEvDiff`), and its singularities are removable: the
residues of `g` and of `θ/J̄` cancel (`tendsto_heckeEvDiff_pole_I`, `tendsto_heckeEvDiff_pole_II`,
from the identities `heckeEvRes_I`, `heckeEvRes_II`; H–M Prop. 5.7, Lemma 5.10, Prop. 5.11). Then
`W = 0` by `eq_zero_of_mul_pow_dilation_of_removable`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex Filter Topology

noncomputable section

variable {h p : ℤ} {x y q : ℂ}

/-- The poles of type I in `x`: `(−x)^b = (−y)ⁿ q^{−E−Dv}`, `v ∈ ℤ`. -/
def heckeEvPoleI (h p : ℤ) (y q : ℂ) : Set ℂ :=
  {x | ∃ v : ℤ, (-x) ^ (2 * h + p) =
    (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * v)}

/-- The poles of type II in `x`: `(−x)ⁿ = (−y)^b q^{E+Dv}`, `v ∈ ℤ`. -/
def heckeEvPoleII (h p : ℤ) (y q : ℂ) : Set ℂ :=
  {x | ∃ v : ℤ, (-x) ^ (2 * h) =
    (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * v)}

lemma heckeEvTh_b2 (h p : ℤ) : (2 * h + p) ^ 2 - (2 * h) * (2 * h) = heckeEvThD h p := by
  unfold heckeEvThD; ring

lemma heckeEvTh_alpha (h p : ℤ) :
    (2 * h) * zChoose2 (2 * h + p + 1) - (2 * h) * zChoose2 (2 * h + 1) =
      (h + 1) * heckeEvThD h p - heckeEvThE h p := by
  unfold heckeEvThD heckeEvThE
  have h1 := zChoose2_mul_two (2 * h + p + 1); have h2 := zChoose2_mul_two (2 * h + 1)
  have : ((2 * h) * zChoose2 (2 * h + p + 1) - (2 * h) * zChoose2 (2 * h + 1)) *
      2 = ((h + 1) * (p * (2 * (2 * h) + p)) - (3 * p * h + p ^ 2)) * 2 := by
    linear_combination (2 * h) * h1 - (2 * h) * h2
  omega

/-- A pole of `m(arg_t(x), Q, −1)` is a pole of type I. -/
theorem heckeEvGArg_pole_I (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hk : heckeGArg (2 * h) (2 * h + p) (2 * h) x y q t * (-1) =
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k) :
    x ∈ heckeEvPoleI h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  refine ⟨t + (2 * h) * k - (h + 1), ?_⟩
  unfold heckeGArg at hk
  rw [heckeEvTh_b2, heckeEvTh_alpha] at hk
  refine (heckeTh_transfer (C := (-x) ^ (2 * h + p)) (zpow_ne_zero _ (zpow_ne_zero _ hq0))
    hk).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

/-- A pole of `m(arg_t(y, x), Q, −1)` is a pole of type II. -/
theorem heckeEvGArg_pole_II (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hk : heckeGArg (2 * h) (2 * h + p) (2 * h) y x q t * (-1) =
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k) :
    x ∈ heckeEvPoleII h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  refine ⟨t + (2 * h) * k - (h + 1), ?_⟩
  have hB0 := mul_ne_zero (heckeGArg_ne_zero (a := 2 * h) (b := 2 * h + p)
    (c := 2 * h) (t := t) hq0 hy hx) (neg_ne_zero.mpr (one_ne_zero (α := ℂ)))
  unfold heckeGArg at hk hB0
  rw [heckeEvTh_b2, heckeEvTh_alpha] at hk hB0
  refine (heckeTh_transfer (C := (-x) ^ (2 * h)) hB0 hk.symm).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

lemma heckeEvTh_P (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) :
    q ^ (p * heckeEvThD h p) ≠ 0 ∧ ‖q ^ (p * heckeEvThD h p)‖ < 1 :=
  ⟨zpow_ne_zero _ hq0, heckeNorm_zpow_lt_one hq (by
    have h1 := hte_D_pos hh hp; nlinarith)⟩

/-- A zero of the second denominator of `T_{r,s}` is a pole of type I. -/
theorem heckeEvThJ4_pole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (s : ℤ)
    (h0 : jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h))) = 0) :
    x ∈ heckeEvPoleI h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
    (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)))).mp h0
  refine ⟨s - p * k, ?_⟩
  refine (heckeTh_transfer (C := (-x) ^ (2 * h + p)) (mul_ne_zero (zpow_ne_zero _ hq0)
    (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))) hk.symm).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

/-- A zero of the first denominator of `T_{r,s}` is a pole of type II. -/
theorem heckeEvThJ3_pole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (r : ℤ)
    (h0 : jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))) = 0) :
    x ∈ heckeEvPoleII h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
    (div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX)))).mp h0
  refine ⟨r - p * k, ?_⟩
  refine (heckeTh_transfer (C := (-x) ^ (2 * h)) (zpow_ne_zero _ hP0) hk).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

/-! ### Holomorphy off the poles -/

lemma heckeEvTh_Q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) :
    q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h))) ≠ 0 ∧
      ‖q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))‖ < 1 :=
  ⟨zpow_ne_zero _ hq0, heckeNorm_zpow_lt_one hq (by
    rw [heckeEvTh_b2]; have h1 := hte_D_pos hh hp; nlinarith)⟩

/-- `G_t(x)` is holomorphic where `m(arg_t(x), Q, −1)` has no pole. -/
theorem differentiableAt_heckeEvGT_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) {t : ℤ}
    (hA : ∀ k : ℤ, heckeGArg (2 * h) (2 * h + p) (2 * h) x y q t * (-1) ≠
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k) :
    DifferentiableAt ℂ (fun x ↦ heckeGT (2 * h) (2 * h + p) (2 * h) x y q (-1) t)
      x := by
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  have hqn : ‖q ^ (2 * h)‖ < 1 := heckeNorm_zpow_lt_one hq (by omega)
  unfold heckeGT appellLerch
  refine ((differentiableAt_const _).mul ?_).mul (DifferentiableAt.div_const ?_ _)
  · exact (differentiableAt_jTheta hqn (mul_ne_zero (zpow_ne_zero _ hq0) hx)).comp x
      ((differentiableAt_const _).mul differentiableAt_id)
  · refine differentiableAt_alSum_comp hQ0 hQ (by norm_num) ?_
      (heckeGArg_ne_zero hq0 hx hy t) hA
    unfold heckeGArg
    refine DifferentiableAt.div (differentiableAt_const _) ?_
      (zpow_ne_zero _ (neg_ne_zero.mpr hx))
    exact (differentiableAt_zpow.mpr (Or.inl (neg_ne_zero.mpr hx))).comp x differentiableAt_id.neg

/-- `G′_t(x) = G_t(y, x)` is holomorphic where `m(arg_t(y, x), Q, −1)` has no pole. -/
theorem differentiableAt_heckeEvGT_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) {t : ℤ}
    (hA : ∀ k : ℤ, heckeGArg (2 * h) (2 * h + p) (2 * h) y x q t * (-1) ≠
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k) :
    DifferentiableAt ℂ (fun x ↦ heckeGT (2 * h) (2 * h + p) (2 * h) y x q (-1) t)
      x := by
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  unfold heckeGT appellLerch
  refine (((differentiableAt_zpow.mpr (Or.inl (neg_ne_zero.mpr hx))).comp x
    differentiableAt_id.neg).mul (differentiableAt_const _)).mul (differentiableAt_const _) |>.mul
      (DifferentiableAt.div_const ?_ _)
  refine differentiableAt_alSum_comp hQ0 hQ (by norm_num) ?_
    (heckeGArg_ne_zero hq0 hy hx t) hA
  unfold heckeGArg
  refine DifferentiableAt.div_const ?_ _
  exact (differentiableAt_const _).mul
    ((differentiableAt_zpow.mpr (Or.inl (neg_ne_zero.mpr hx))).comp x differentiableAt_id.neg)

/-- `T_{r,s}(x)` is holomorphic where its two denominators do not vanish. -/
theorem differentiableAt_heckeEvThetaT (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) {r s : ℤ}
    (h3 : jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))) ≠ 0)
    (h4 : jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h))) ≠ 0) :
    DifferentiableAt ℂ (fun x ↦ heckeEvThetaT h p x y q r s) x := by
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hn1 : ‖q ^ ((2 * h) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have dX : ∀ m : ℤ, DifferentiableAt ℂ (fun x : ℂ ↦ (-x) ^ m) x := fun m ↦
    (differentiableAt_zpow.mpr (Or.inl hX)).comp x differentiableAt_id.neg
  have dJ : ∀ {Pq : ℂ} {f : ℂ → ℂ}, ‖Pq‖ < 1 → DifferentiableAt ℂ f x → f x ≠ 0 →
      DifferentiableAt ℂ (fun x ↦ jTheta Pq (f x)) x := fun hP hf hf0 ↦
    (differentiableAt_jTheta hP hf0).comp x hf
  unfold heckeEvThetaT
  refine DifferentiableAt.div ?_ ((dJ hP ?_ ?_).mul (dJ hP ?_ ?_)) (mul_ne_zero h3 h4)
  · refine ((((((differentiableAt_const _).mul (dX _)).mul (differentiableAt_const _)).mul
      (differentiableAt_const _)).mul (dJ hn1 ?_ ?_)).mul (dJ hP ?_ ?_))
    · exact (differentiableAt_const _).mul (((dX _).div_const _).neg)
    · exact mul_ne_zero (zpow_ne_zero _ hq0) (neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX)
        (zpow_ne_zero _ hY)))
    · exact (differentiableAt_const _).mul ((dX _).mul (differentiableAt_const _))
    · exact mul_ne_zero (zpow_ne_zero _ hq0) (mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  · exact (differentiableAt_const _).mul ((differentiableAt_const _).div (dX _) (zpow_ne_zero _ hX))
  · exact mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX))
  · exact (differentiableAt_const _).mul ((dX _).div_const _)
  · exact mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))

/-! ### Pole bookkeeping -/

/-- The index `v` of a pole of type I is unique. -/
lemma heckeEvPoleI_unique (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hy : y ≠ 0)
    {v w : ℤ} (hv : (-x) ^ (2 * h + p) =
      (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * v))
    (hw : (-x) ^ (2 * h + p) =
      (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * w)) : v = w := by
  have h1 : q ^ (-heckeEvThE h p - heckeEvThD h p * v) =
      q ^ (-heckeEvThE h p - heckeEvThD h p * w) :=
    mul_left_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr hy)) (hv.symm.trans hw)
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2 := congrArg norm h1
  rw [norm_zpow, norm_zpow] at h2
  have h3 := zpow_right_injective₀ hqn hq.ne h2
  have hD := hte_D_pos hh hp
  have : heckeEvThD h p * (v - w) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> omega

/-- The index `v` of a pole of type II is unique. -/
lemma heckeEvPoleII_unique (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hy : y ≠ 0)
    {v w : ℤ} (hv : (-x) ^ (2 * h) =
      (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * v))
    (hw : (-x) ^ (2 * h) =
      (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * w)) : v = w := by
  have h1 : q ^ (heckeEvThE h p + heckeEvThD h p * v) = q ^ (heckeEvThE h p + heckeEvThD h p * w) :=
    mul_left_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr hy)) (hv.symm.trans hw)
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2 := congrArg norm h1
  rw [norm_zpow, norm_zpow] at h2
  have h3 := zpow_right_injective₀ hqn hq.ne h2
  have hD := hte_D_pos hh hp
  have : heckeEvThD h p * (v - w) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> omega

/-- At a pole of type I with index `v = t + nk − (h + 1)`, `arg_t(x)·(−1) = Q^k`. -/
lemma heckeEvGArg_at_pole_I (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {v t k : ℤ}
    (hv : v = t + (2 * h) * k - (h + 1))
    (hc : (-x) ^ (2 * h + p) = (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * v)) :
    heckeGArg (2 * h) (2 * h + p) (2 * h) x y q t * (-1) =
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeEvTh_b2, heckeEvTh_alpha]
  subst hv
  rw [hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  hte_mono

/-- At a pole of type II with index `v = t + nk − (h + 1)`, `arg_t(y, x)·(−1) = Q^k`. -/
lemma heckeEvGArg_at_pole_II (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {v t k : ℤ}
    (hv : v = t + (2 * h) * k - (h + 1))
    (hc : (-x) ^ (2 * h) = (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * v)) :
    heckeGArg (2 * h) (2 * h + p) (2 * h) y x q t * (-1) =
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeEvTh_b2, heckeEvTh_alpha]
  subst hv
  rw [hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  hte_mono

/-- At a pole of type I with index `v = s − pℓ`, the argument of `J₄(s)` is `P^ℓ`. -/
lemma heckeEvJ4_at_pole (hq0 : q ≠ 0) (hy : y ≠ 0) {s ℓ : ℤ}
    (hc : (-x) ^ (2 * h + p) =
      (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * (s - p * ℓ))) :
    q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h)) =
      (q ^ (p * heckeEvThD h p)) ^ ℓ := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [hc, mul_div_cancel_left₀ _ (zpow_ne_zero _ hY), ← zpow_add₀ hq0,
    ← zpow_mul]
  ring_nf

/-- At a pole of type II with index `v = r − pℓ`, the argument of `J₃(r)` is `P^ℓ`. -/
lemma heckeEvJ3_at_pole (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {r ℓ : ℤ}
    (hc : (-x) ^ (2 * h) =
      (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * (r - p * ℓ))) :
    q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h)) =
      (q ^ (p * heckeEvThD h p)) ^ ℓ := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hq : q ^ (heckeEvThE h p + heckeEvThD h p * (r - p * ℓ)) ≠ 0 := zpow_ne_zero _ hq0
  rw [hc, div_mul_eq_div_div, div_self (zpow_ne_zero _ hY), one_div, ← zpow_neg, ← zpow_add₀ hq0,
    ← zpow_mul]
  ring_nf

/-- The argument of `J₂(r, s)` is the product of those of `J₃(r)` and `J₄(s)`. -/
lemma heckeEvJ2_eq (hx : x ≠ 0) (hy : y ≠ 0) (hq0 : q ≠ 0) (r s : ℤ) :
    q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((-x) ^ p * (-y) ^ p) =
      q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h)) *
      (q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))) := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

/-! ### Residues -/

/-- The residue of `G_t` at a pole of `m(arg_t(x), Q, −1)`. -/
theorem tendsto_heckeEvGT_pole_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hA : heckeGArg (2 * h) (2 * h + p) (2 * h) x₀ y q t * (-1) =
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k) :
    Tendsto (fun x ↦ (x - x₀) * heckeGT (2 * h) (2 * h + p) (2 * h) x y q (-1) t)
      (𝓝[≠] x₀) (𝓝 ((-y) ^ t * q ^ ((2 * h) * zChoose2 t) *
        jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t) * x₀) /
        jTheta (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) (-1) *
        ((q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^
          zChoose2 (1 - k) * (x₀ / (2 * h + p))))) := by
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  set Q := q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))
  have hqn : ‖q ^ (2 * h)‖ < 1 := heckeNorm_zpow_lt_one hq (by omega)
  set c : ℂ := q ^ ((2 * h) * zChoose2 (2 * h + p + 1) -
      (2 * h) * zChoose2 (2 * h + 1) - t * ((2 * h + p) ^ 2 -
      (2 * h) * (2 * h))) * (-y) ^ (2 * h)
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ (neg_ne_zero.mpr hy))
  have hfun : ∀ x, heckeGArg (2 * h) (2 * h + p) (2 * h) x y q t =
      c * ((-1) * x) ^ (-(2 * h + p)) / (-1) := fun x ↦ by
    unfold heckeGArg; rw [neg_one_mul, zpow_neg]; ring
  have hr : Q ^ (1 - k - 1) * (c * ((-1) * x₀) ^ (-(2 * h + p))) = 1 := by
    have : c * ((-1) * x₀) ^ (-(2 * h + p)) = Q ^ k := by
      rw [← hA, hfun]; field_simp
    rw [this, ← zpow_add₀ hQ0]; simp
  have hlim := tendsto_sub_mul_alSum_pow hQ0 hQ (neg_ne_zero.mpr one_ne_zero) hc0
    (neg_ne_zero.mpr one_ne_zero) hx₀ (N := -(2 * h + p)) (by omega) hr
  have hcont : ContinuousAt (fun x ↦ (-y) ^ t * q ^ ((2 * h) * zChoose2 t) *
      jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t) * x) / jTheta Q (-1)) x₀ :=
    (((differentiableAt_jTheta hqn (mul_ne_zero (zpow_ne_zero _ hq0) hx₀)).comp x₀
      ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).continuousAt.div_const _
  have := (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  refine (this.congr fun x ↦ ?_).trans (le_of_eq ?_)
  · simp only [heckeGT, appellLerch, hfun]; ring
  · congr 1
    have h1 : ((-1 : ℂ) ^ (1 - k)) * (-1) ^ (1 - k) = 1 := by
      rw [← mul_zpow]; norm_num
    push_cast
    simp only [div_neg, neg_neg]
    rw [show ((-1 : ℂ) ^ (1 - k) * Q ^ zChoose2 (1 - k) * (-1) ^ (1 - k) *
      (x₀ / (2 * h + p))) = ((-1 : ℂ) ^ (1 - k) * (-1) ^ (1 - k)) * (Q ^ zChoose2 (1 - k) *
      (x₀ / (2 * h + p))) by ring, h1, one_mul]

/-- The residue of `G′_t` at a pole of `m(arg_t(y, x), Q, −1)`. -/
theorem tendsto_heckeEvGT_pole_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hA : heckeGArg (2 * h) (2 * h + p) (2 * h) y x₀ q t * (-1) =
      (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ k) :
    Tendsto (fun x ↦ (x - x₀) * heckeGT (2 * h) (2 * h + p) (2 * h) y x q (-1) t)
      (𝓝[≠] x₀) (𝓝 ((-x₀) ^ t * q ^ ((2 * h) * zChoose2 t) *
        jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t) * y) /
        jTheta (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) (-1) *
        ((q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^
          zChoose2 (1 - k) * -(x₀ / (2 * h))))) := by
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  set Q := q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))
  set c : ℂ := q ^ ((2 * h) * zChoose2 (2 * h + p + 1) -
      (2 * h) * zChoose2 (2 * h + 1) - t * ((2 * h + p) ^ 2 -
      (2 * h) * (2 * h))) / (-y) ^ (2 * h + p)
  have hc0 : c ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ (neg_ne_zero.mpr hy))
  have hfun : ∀ x, heckeGArg (2 * h) (2 * h + p) (2 * h) y x q t =
      c * ((-1) * x) ^ (2 * h) / (-1) := fun x ↦ by
    unfold heckeGArg; rw [neg_one_mul]; ring
  have hr : Q ^ (1 - k - 1) * (c * ((-1) * x₀) ^ (2 * h)) = 1 := by
    have : c * ((-1) * x₀) ^ (2 * h) = Q ^ k := by
      rw [← hA, hfun]; field_simp
    rw [this, ← zpow_add₀ hQ0]; simp
  have hlim := tendsto_sub_mul_alSum_pow hQ0 hQ (neg_ne_zero.mpr one_ne_zero) hc0
    (neg_ne_zero.mpr one_ne_zero) hx₀ (N := 2 * h) (by omega) hr
  have hcont : ContinuousAt (fun x ↦ (-x) ^ t * q ^ ((2 * h) * zChoose2 t) *
      jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t) * y) / jTheta Q (-1)) x₀ :=
    ((((differentiableAt_zpow.mpr (Or.inl (neg_ne_zero.mpr hx₀))).comp x₀
      differentiableAt_id.neg).mul_const _).mul_const _).continuousAt.div_const _
  have := (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  refine (this.congr fun x ↦ ?_).trans (le_of_eq ?_)
  · simp only [heckeGT, appellLerch, hfun]; ring
  · congr 1
    have h1 : ((-1 : ℂ) ^ (1 - k)) * (-1) ^ (1 - k) = 1 := by
      rw [← mul_zpow]; norm_num
    push_cast
    rw [show ((-1 : ℂ) ^ (1 - k) * Q ^ zChoose2 (1 - k) * (-1) ^ (1 - k) *
      -(x₀ / (2 * h))) = ((-1 : ℂ) ^ (1 - k) * (-1) ^ (1 - k)) * (Q ^ zChoose2 (1 - k) *
      -(x₀ / (2 * h))) by ring, h1, one_mul]

/-- The residue of `T_{r,s}` at a zero of its denominator `J₄(s)`. -/
theorem tendsto_heckeEvThetaT_pole_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {r s ℓ : ℤ}
    (h4 : q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x₀) ^ (2 * h + p) / (-y) ^ (2 * h)) =
      (q ^ (p * heckeEvThD h p)) ^ ℓ)
    (h3 : jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * r + heckeEvThE h p) *
        ((-y) ^ (2 * h + p) / (-x₀) ^ (2 * h))) ≠ 0) :
    Tendsto (fun x ↦ (x - x₀) * heckeEvThetaT h p x y q r s) (𝓝[≠] x₀)
      (𝓝 ((q ^ (heckeEvThD h p * r + heckeEvThE h p) *
        ((-y) ^ (2 * h + p) / (-x₀) ^ (2 * h))) ^ (-ℓ) * heckeEvThM h p x₀ y q r s *
        heckeEvThJ1 h p x₀ y q r s * -(x₀ / (2 * h + p)))) := by
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  set P := q ^ (p * heckeEvThD h p)
  have hX : -x₀ ≠ 0 := neg_ne_zero.mpr hx₀
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  set u : ℂ → ℂ := fun x ↦
    q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))
  set c : ℂ := q ^ (heckeEvThD h p * s + heckeEvThE h p) / (-y) ^ (2 * h)
  have hc0 : c ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  have hfun : ∀ x : ℂ, q ^ (heckeEvThD h p * s + heckeEvThE h p) *
      ((-x) ^ (2 * h + p) / (-y) ^ (2 * h)) = c * ((-1) * x) ^ (2 * h + p) :=
    fun x ↦ by rw [neg_one_mul]; ring
  set A : ℂ → ℂ := fun x ↦ heckeEvThM h p x y q r s * qPochhammerInf P P ^ 3 *
    heckeEvThJ1 h p x y q r s * jTheta P
      (q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((-x) ^ p * (-y) ^ p)) / jTheta P (u x)
  have hT : ∀ x, (x - x₀) * heckeEvThetaT h p x y q r s =
      A x * ((x - x₀) / jTheta P (c * ((-1) * x) ^ (2 * h + p))) := fun x ↦ by
    simp only [A, u, heckeEvThetaT, heckeEvThM, heckeEvThJ1, ← hfun]
    rw [div_mul_div_comm, mul_comm (jTheta _ _) (jTheta _ _), mul_div_assoc, mul_div_assoc]
    ring
  have hℓ : c * ((-1) * x₀) ^ (2 * h + p) = P ^ ℓ := by rw [← hfun]; exact h4
  have hlim := tendsto_sub_div_jTheta_pow hP0 hP (neg_ne_zero.mpr one_ne_zero) hc0 hx₀
    (N := 2 * h + p) (by omega) hℓ
  have hn1 : ‖q ^ ((2 * h) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have hAc : ContinuousAt A x₀ := by
    have dX : ∀ m : ℤ, DifferentiableAt ℂ (fun x : ℂ ↦ (-x) ^ m) x₀ := fun m ↦
      (differentiableAt_zpow.mpr (Or.inl hX)).comp x₀ differentiableAt_id.neg
    have dJ : ∀ {Pq : ℂ} {f : ℂ → ℂ}, ‖Pq‖ < 1 → DifferentiableAt ℂ f x₀ → f x₀ ≠ 0 →
        DifferentiableAt ℂ (fun x ↦ jTheta Pq (f x)) x₀ := fun hP hf hf0 ↦
      (differentiableAt_jTheta hP hf0).comp x₀ hf
    refine DifferentiableAt.continuousAt (DifferentiableAt.div ?_ (dJ hP ?_ ?_) h3)
    · refine (((((differentiableAt_const _).mul (dX _)).mul (differentiableAt_const _)).mul
        (differentiableAt_const _)).mul (dJ hn1 ?_ ?_)).mul (dJ hP ?_ ?_)
      · exact (differentiableAt_const _).mul (((dX _).div_const _).neg)
      · exact mul_ne_zero (zpow_ne_zero _ hq0) (neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX)
          (zpow_ne_zero _ hY)))
      · exact (differentiableAt_const _).mul ((dX _).mul (differentiableAt_const _))
      · exact mul_ne_zero (zpow_ne_zero _ hq0) (mul_ne_zero (zpow_ne_zero _ hX)
          (zpow_ne_zero _ hY))
    · exact (differentiableAt_const _).mul ((differentiableAt_const _).div (dX _)
        (zpow_ne_zero _ hX))
    · exact mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX))
  have := (hAc.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  refine (this.congr fun x ↦ (hT x).symm).trans (le_of_eq ?_)
  congr 1
  have hu0 : u x₀ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX))
  have hJ2 : jTheta P
      (q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((-x₀) ^ p * (-y) ^ p)) =
      (-1) ^ ℓ * P ^ (-zChoose2 ℓ) * u x₀ ^ (-ℓ) * jTheta P (u x₀) := by
    rw [heckeEvJ2_eq hx₀ hy hq0, h4]
    exact jTheta_zpow_mul hP0 hP hu0 ℓ
  have hpoch := heckeTh_poch_ne_zero hP
  have e1 : ((-1 : ℂ) ^ ℓ) * (-1) ^ ℓ = 1 := by rw [← mul_zpow]; norm_num
  have e2 : P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ = 1 := by
    rw [← zpow_add₀ hP0]; simp
  have hN : (2 * h + p : ℂ) ≠ 0 := by exact_mod_cast (show 2 * h + p ≠ 0 by omega)
  have hj : jTheta P (u x₀) ≠ 0 := h3
  simp only [A, hJ2]
  push_cast
  simp only [u] at hj ⊢
  field_simp
  have hj' : jTheta P (q ^ (heckeEvThD h p * r + heckeEvThE h p) * (-y) ^ (2 * h + p) /
      (-x₀) ^ (2 * h)) ≠ 0 := by rwa [mul_div_assoc]
  rw [neg_inj, div_eq_iff hj']
  linear_combination heckeEvThM h p x₀ y q r s * heckeEvThJ1 h p x₀ y q r s *
    jTheta P (q ^ (heckeEvThD h p * r + heckeEvThE h p) * (-y) ^ (2 * h + p) /
      (-x₀) ^ (2 * h)) * (P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ * e1 + e2)

/-- The residue of `T_{r,s}` at a zero of its denominator `J₃(r)`. -/
theorem tendsto_heckeEvThetaT_pole_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {r s ℓ : ℤ}
    (h3 : q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x₀) ^ (2 * h)) =
      (q ^ (p * heckeEvThD h p)) ^ ℓ)
    (h4 : jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * s + heckeEvThE h p) *
        ((-x₀) ^ (2 * h + p) / (-y) ^ (2 * h))) ≠ 0) :
    Tendsto (fun x ↦ (x - x₀) * heckeEvThetaT h p x y q r s) (𝓝[≠] x₀)
      (𝓝 ((q ^ (heckeEvThD h p * s + heckeEvThE h p) *
        ((-x₀) ^ (2 * h + p) / (-y) ^ (2 * h))) ^ (-ℓ) * heckeEvThM h p x₀ y q r s *
        heckeEvThJ1 h p x₀ y q r s * (x₀ / (2 * h)))) := by
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  set P := q ^ (p * heckeEvThD h p)
  have hX : -x₀ ≠ 0 := neg_ne_zero.mpr hx₀
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  set w : ℂ → ℂ := fun x ↦
    q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h))
  set c : ℂ := q ^ (heckeEvThD h p * r + heckeEvThE h p) * (-y) ^ (2 * h + p)
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  have hfun : ∀ x : ℂ, q ^ (heckeEvThD h p * r + heckeEvThE h p) *
      ((-y) ^ (2 * h + p) / (-x) ^ (2 * h)) = c * ((-1) * x) ^ (-(2 * h)) :=
    fun x ↦ by rw [neg_one_mul, zpow_neg]; ring
  set A : ℂ → ℂ := fun x ↦ heckeEvThM h p x y q r s * qPochhammerInf P P ^ 3 *
    heckeEvThJ1 h p x y q r s * jTheta P
      (q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((-x) ^ p * (-y) ^ p)) / jTheta P (w x)
  have hT : ∀ x, (x - x₀) * heckeEvThetaT h p x y q r s =
      A x * ((x - x₀) / jTheta P (c * ((-1) * x) ^ (-(2 * h)))) := fun x ↦ by
    simp only [A, w, heckeEvThetaT, heckeEvThM, heckeEvThJ1, ← hfun]
    rw [div_mul_div_comm, mul_div_assoc, mul_div_assoc]
    ring
  have hℓ : c * ((-1) * x₀) ^ (-(2 * h)) = P ^ ℓ := by rw [← hfun]; exact h3
  have hlim := tendsto_sub_div_jTheta_pow hP0 hP (neg_ne_zero.mpr one_ne_zero) hc0 hx₀
    (N := -(2 * h)) (by omega) hℓ
  have hn1 : ‖q ^ ((2 * h) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have hAc : ContinuousAt A x₀ := by
    have dX : ∀ m : ℤ, DifferentiableAt ℂ (fun x : ℂ ↦ (-x) ^ m) x₀ := fun m ↦
      (differentiableAt_zpow.mpr (Or.inl hX)).comp x₀ differentiableAt_id.neg
    have dJ : ∀ {Pq : ℂ} {f : ℂ → ℂ}, ‖Pq‖ < 1 → DifferentiableAt ℂ f x₀ → f x₀ ≠ 0 →
        DifferentiableAt ℂ (fun x ↦ jTheta Pq (f x)) x₀ := fun hP hf hf0 ↦
      (differentiableAt_jTheta hP hf0).comp x₀ hf
    refine DifferentiableAt.continuousAt (DifferentiableAt.div ?_ (dJ hP ?_ ?_) h4)
    · refine (((((differentiableAt_const _).mul (dX _)).mul (differentiableAt_const _)).mul
        (differentiableAt_const _)).mul (dJ hn1 ?_ ?_)).mul (dJ hP ?_ ?_)
      · exact (differentiableAt_const _).mul (((dX _).div_const _).neg)
      · exact mul_ne_zero (zpow_ne_zero _ hq0) (neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX)
          (zpow_ne_zero _ hY)))
      · exact (differentiableAt_const _).mul ((dX _).mul (differentiableAt_const _))
      · exact mul_ne_zero (zpow_ne_zero _ hq0) (mul_ne_zero (zpow_ne_zero _ hX)
          (zpow_ne_zero _ hY))
    · exact (differentiableAt_const _).mul ((dX _).div_const _)
    · exact mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have := (hAc.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
  refine (this.congr fun x ↦ (hT x).symm).trans (le_of_eq ?_)
  congr 1
  have hw0 : w x₀ ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hJ2 : jTheta P
      (q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((-x₀) ^ p * (-y) ^ p)) =
      (-1) ^ ℓ * P ^ (-zChoose2 ℓ) * w x₀ ^ (-ℓ) * jTheta P (w x₀) := by
    rw [heckeEvJ2_eq hx₀ hy hq0, h3, mul_comm]
    exact jTheta_zpow_mul hP0 hP hw0 ℓ
  have e1 : ((-1 : ℂ) ^ ℓ) * (-1) ^ ℓ = 1 := by rw [← mul_zpow]; norm_num
  have e2 : P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ = 1 := by
    rw [← zpow_add₀ hP0]; simp
  have hpoch := heckeTh_poch_ne_zero hP
  have hN : (2 * h : ℂ) ≠ 0 := by exact_mod_cast (show 2 * h ≠ 0 by omega)
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  simp only [A, hJ2]
  push_cast
  simp only [w] at h4 ⊢
  field_simp
  have hj' : jTheta P (q ^ (heckeEvThD h p * s + heckeEvThE h p) * (-x₀) ^ (2 * h + p) /
      (-y) ^ (2 * h)) ≠ 0 := by rwa [mul_div_assoc]
  rw [div_eq_iff hj']
  linear_combination heckeEvThM h p x₀ y q r s * heckeEvThJ1 h p x₀ y q r s *
    jTheta P (q ^ (heckeEvThD h p * s + heckeEvThE h p) * (-x₀) ^ (2 * h + p) /
      (-y) ^ (2 * h)) * (P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ * e1 + e2)

/-! ### Pole indices -/

lemma heckeEvArgI_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h + p) = (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * v))
    (t : ℤ) : heckeGArg (2 * h) (2 * h + p) (2 * h) x y q t * (-1) =
      q ^ (heckeEvThD h p * (v + h + 1 - t)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeEvTh_b2, heckeEvTh_alpha, hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  hte_mono

lemma heckeEvArgII_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h) = (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * v))
    (t : ℤ) : heckeGArg (2 * h) (2 * h + p) (2 * h) y x q t * (-1) =
      q ^ (heckeEvThD h p * (v + h + 1 - t)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeEvTh_b2, heckeEvTh_alpha, hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  hte_mono

lemma heckeEvJ4_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h + p) = (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * v))
    (s : ℤ) : q ^ (heckeEvThD h p * s + heckeEvThE h p) *
      ((-x) ^ (2 * h + p) / (-y) ^ (2 * h)) =
      q ^ (heckeEvThD h p * (s - v)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [hc, mul_div_cancel_left₀ _ (zpow_ne_zero _ hY), ← zpow_add₀ hq0]
  ring_nf

lemma heckeEvJ3_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h) = (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * v))
    (r : ℤ) : q ^ (heckeEvThD h p * r + heckeEvThE h p) *
      ((-y) ^ (2 * h + p) / (-x) ^ (2 * h)) =
      q ^ (heckeEvThD h p * (r - v)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [hc, div_mul_eq_div_div, div_self (zpow_ne_zero _ hY), one_div, ← zpow_neg, ← zpow_add₀ hq0]
  ring_nf

lemma heckeEvTh_zpow_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) {m c k : ℤ}
    (he : q ^ (heckeEvThD h p * m) = (q ^ (c * heckeEvThD h p)) ^ k) : m = c * k := by
  rw [← zpow_mul] at he
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2 := congrArg norm he
  rw [norm_zpow, norm_zpow] at h2
  have h3 := zpow_right_injective₀ hqn hq.ne h2
  have hD := hte_D_pos hh hp
  have : heckeEvThD h p * (m - c * k) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> omega

/-! ### The difference `W = f − g − θ/J̄` -/

/-- `J̄_{0,nD} = j(−1; q^{n(b² − n²)})`. -/
def heckeEvJbar (h p : ℤ) (q : ℂ) : ℂ :=
  jTheta (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) (-1)

/-- `W = f_{n,n+p,n}(x, y, q) − g_{n,n+p,n}(x, y, q, −1, −1) − θ_{n,p}(x, y, q)/J̄_{0,nD}`. -/
def heckeEvDiff (h p : ℤ) (x y q : ℂ) : ℂ :=
  heckeF (2 * h) (2 * h + p) (2 * h) x y q -
    heckeG (2 * h) (2 * h + p) (2 * h) x y q (-1) (-1) -
    heckeEvTheta h p x y q / heckeEvJbar h p q

lemma heckeEvDiff_mul (x₀ : ℂ) (x : ℂ) : (x - x₀) * heckeEvDiff h p x y q =
    (x - x₀) * heckeF (2 * h) (2 * h + p) (2 * h) x y q -
    (∑ t ∈ range (2 * h).toNat,
        (x - x₀) * heckeGT (2 * h) (2 * h + p) (2 * h) x y q (-1) t +
      ∑ t ∈ range (2 * h).toNat,
        (x - x₀) * heckeGT (2 * h) (2 * h + p) (2 * h) y x q (-1) t) -
    (∑ r ∈ range p.toNat, ∑ s ∈ range p.toNat, (x - x₀) * heckeEvThetaT h p x y q r s) /
      heckeEvJbar h p q := by
  simp only [heckeEvDiff, heckeG, heckeEvTheta, mul_sub, mul_add]
  rw [← mul_div_assoc]
  simp only [mul_sum]

/-- `(x − x₀)W(x) → 0` at a pole `x₀` of type I that is not of type II. -/
theorem tendsto_heckeEvDiff_pole_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hI : x₀ ∈ heckeEvPoleI h p y q)
    (hII : x₀ ∉ heckeEvPoleII h p y q) :
    Tendsto (fun x ↦ (x - x₀) * heckeEvDiff h p x y q) (𝓝[≠] x₀) (𝓝 0) := by
  obtain ⟨v, hc⟩ := hI
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  have hn : (0 : ℤ) < 2 * h := by omega
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = (v + h + 1) % (2 * h) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (v + h + 1) / (2 * h) := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = v % p := ⟨_, rfl⟩
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, ℓ₀ = -(v / p) := ⟨_, rfl⟩
  have ht₀0 : 0 ≤ t₀ := ht₀ ▸ Int.emod_nonneg _ hn.ne'
  have ht₀n : t₀ < 2 * h := ht₀ ▸ Int.emod_lt_of_pos _ hn
  have hs₀0 : 0 ≤ s₀ := hs₀ ▸ Int.emod_nonneg _ (by omega)
  have hs₀p : s₀ < p := hs₀ ▸ Int.emod_lt_of_pos _ (by omega)
  have htk : v + h + 1 - t₀ = (2 * h) * k₀ := by
    have := Int.emod_add_mul_ediv (v + h + 1) (2 * h); rw [← ht₀, ← hk₀] at this; linarith
  have hsl : s₀ - p * ℓ₀ = v := by
    have := Int.emod_add_mul_ediv v p; rw [← hs₀] at this; rw [hℓ₀]; linarith
  have hQD : q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h))) =
      q ^ ((2 * h) * heckeEvThD h p) := by rw [heckeEvTh_b2]
  -- the limit of `(x − x₀) f`
  have hF := tendsto_sub_mul_of_continuousAt (differentiableAt_heckeF_x (a := 2 * h)
    (b := 2 * h + p)
    (c := 2 * h) (by omega) (by omega) (by omega) hq0 hq hy hx₀).continuousAt
  -- the terms `G_t`
  set RG : ℂ := (-y) ^ t₀ * q ^ ((2 * h) * zChoose2 t₀) *
    jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t₀) * x₀) /
    jTheta (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) (-1) *
    ((q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ zChoose2 (1 - k₀) *
      (x₀ / (2 * h + p : ℂ))) with hRG
  have hG1 : ∀ t ∈ range (2 * h).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h) (2 * h + p) (2 * h) x y q (-1) t)
      (𝓝[≠] x₀) (𝓝 (if t = t₀.toNat then RG else 0)) := fun t ht ↦ by
    have htn : (t : ℤ) < 2 * h := by have := mem_range.mp ht; omega
    split_ifs with h1
    · have ht' : (t : ℤ) = t₀ := by omega
      rw [ht']
      refine tendsto_heckeEvGT_pole_I hq0 hq hh hp hx₀ hy ?_
      rw [heckeEvArgI_eq hq0 hy hc, hQD, ← zpow_mul, htk]; ring_nf
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeEvGT_I hq0 hq hh hp hx₀ hy fun k hk ↦ h1 ?_).continuousAt
      rw [heckeEvArgI_eq hq0 hy hc, hQD] at hk
      have := heckeTh_emod (Int.natCast_nonneg t) htn
        (heckeEvTh_zpow_eq hq0 hq hh hp hk)
      omega
  have hG2 : ∀ t ∈ range (2 * h).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h) (2 * h + p) (2 * h) y x q (-1) t)
      (𝓝[≠] x₀) (𝓝 0) := fun t _ ↦
    tendsto_sub_mul_of_continuousAt (differentiableAt_heckeEvGT_II hq0 hq hh hp hx₀ hy
      fun k hk ↦ hII (heckeEvGArg_pole_II hq0 hx₀ hy hk)).continuousAt
  -- the terms `T_{r,s}`
  set RT : ℤ → ℂ := fun r ↦ (q ^ (heckeEvThD h p * r + heckeEvThE h p) *
    ((-y) ^ (2 * h + p) / (-x₀) ^ (2 * h))) ^ (-ℓ₀) * heckeEvThM h p x₀ y q r s₀ *
    heckeEvThJ1 h p x₀ y q r s₀ *
    -(x₀ / (2 * h + p : ℂ)) with hRT
  have hT : ∀ r ∈ range p.toNat, ∀ s ∈ range p.toNat,
      Tendsto (fun x ↦ (x - x₀) * heckeEvThetaT h p x y q r s) (𝓝[≠] x₀)
        (𝓝 (if s = s₀.toNat then RT r else 0)) := fun r _ s hs ↦ by
    have hsp : (s : ℤ) < p := by have := mem_range.mp hs; omega
    have h3 : jTheta (q ^ (p * heckeEvThD h p)) (q ^ (heckeEvThD h p * r + heckeEvThE h p) *
        ((-y) ^ (2 * h + p) / (-x₀) ^ (2 * h))) ≠ 0 := fun h0 ↦
      hII (heckeEvThJ3_pole hq0 hq hh hp hx₀ hy r h0)
    split_ifs with h1
    · have hs' : (s : ℤ) = s₀ := by omega
      rw [hs']
      refine tendsto_heckeEvThetaT_pole_I hq0 hq hh hp hx₀ hy ?_ h3
      exact heckeEvJ4_at_pole hq0 hy (by rw [hsl]; exact hc)
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeEvThetaT hq0 hq hh hp hx₀ hy h3 fun h0 ↦ h1 ?_).continuousAt
      obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
        (div_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr hx₀))
          (zpow_ne_zero _ (neg_ne_zero.mpr hy))))).mp h0
      rw [heckeEvJ4_eq hq0 hy hc] at hk
      have h2 := heckeEvTh_zpow_eq hq0 hq hh hp hk
      have := heckeTh_emod (m := v) (c := p) (k := -k) (Int.natCast_nonneg s) hsp (by linarith)
      omega
  have hlim := (hF.sub ((tendsto_finsetSum _ hG1).add (tendsto_finsetSum _ hG2))).sub
    ((tendsto_finsetSum _ fun r hr ↦ tendsto_finsetSum _ (hT r hr)).div_const
      (heckeEvJbar h p q))
  refine (hlim.congr fun x ↦ (heckeEvDiff_mul x₀ x).symm).trans (le_of_eq ?_)
  have ht₀m : t₀.toNat ∈ range (2 * h).toNat := mem_range.mpr (by omega)
  have hs₀m : s₀.toNat ∈ range p.toNat := mem_range.mpr (by omega)
  simp only [sum_ite_eq', ht₀m, hs₀m, ite_true, sum_const_zero]
  have hres := heckeEvRes_I hq0 hq hh hp hx₀ hy (s₀ := s₀) (ℓ₀ := ℓ₀) (t₀ := t₀) (k₀ := k₀)
    (by linarith) (by rw [hsl]; exact hc)
  congr 1
  simp only [hRT]
  rw [← sum_mul, hres, hRG, heckeEvJbar, hQD]
  ring

/-- `(x − x₀)W(x) → 0` at a pole `x₀` of type II that is not of type I. -/
theorem tendsto_heckeEvDiff_pole_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hI : x₀ ∉ heckeEvPoleI h p y q)
    (hII : x₀ ∈ heckeEvPoleII h p y q) :
    Tendsto (fun x ↦ (x - x₀) * heckeEvDiff h p x y q) (𝓝[≠] x₀) (𝓝 0) := by
  obtain ⟨v, hc⟩ := hII
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  have hn : (0 : ℤ) < 2 * h := by omega
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = (v + h + 1) % (2 * h) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (v + h + 1) / (2 * h) := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = v % p := ⟨_, rfl⟩
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, ℓ₀ = -(v / p) := ⟨_, rfl⟩
  have ht₀0 : 0 ≤ t₀ := ht₀ ▸ Int.emod_nonneg _ hn.ne'
  have ht₀n : t₀ < 2 * h := ht₀ ▸ Int.emod_lt_of_pos _ hn
  have hr₀0 : 0 ≤ r₀ := hr₀ ▸ Int.emod_nonneg _ (by omega)
  have hr₀p : r₀ < p := hr₀ ▸ Int.emod_lt_of_pos _ (by omega)
  have htk : v + h + 1 - t₀ = (2 * h) * k₀ := by
    have := Int.emod_add_mul_ediv (v + h + 1) (2 * h); rw [← ht₀, ← hk₀] at this; linarith
  have hrl : r₀ - p * ℓ₀ = v := by
    have := Int.emod_add_mul_ediv v p; rw [← hr₀] at this; rw [hℓ₀]; linarith
  have hQD : q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h))) =
      q ^ ((2 * h) * heckeEvThD h p) := by rw [heckeEvTh_b2]
  have hF := tendsto_sub_mul_of_continuousAt (differentiableAt_heckeF_x (a := 2 * h)
    (b := 2 * h + p) (c := 2 * h) (by omega) (by omega) (by omega) hq0 hq hy
      hx₀).continuousAt
  have hG1 : ∀ t ∈ range (2 * h).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h) (2 * h + p) (2 * h) x y q (-1) t) (𝓝[≠] x₀) (𝓝 0) :=
    fun t _ ↦ tendsto_sub_mul_of_continuousAt (differentiableAt_heckeEvGT_I hq0 hq hh hp hx₀ hy
      fun k hk ↦ hI (heckeEvGArg_pole_I hq0 hx₀ hy hk)).continuousAt
  set RG : ℂ := (-x₀) ^ t₀ * q ^ ((2 * h) * zChoose2 t₀) *
    jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t₀) * y) /
    jTheta (q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) (-1) *
    ((q ^ ((2 * h) * ((2 * h + p) ^ 2 - (2 * h) * (2 * h)))) ^ zChoose2 (1 - k₀) *
      -(x₀ / (2 * h : ℂ))) with hRG
  have hG2 : ∀ t ∈ range (2 * h).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h) (2 * h + p) (2 * h) y x q (-1) t)
      (𝓝[≠] x₀) (𝓝 (if t = t₀.toNat then RG else 0)) := fun t ht ↦ by
    have htn : (t : ℤ) < 2 * h := by have := mem_range.mp ht; omega
    split_ifs with h1
    · have ht' : (t : ℤ) = t₀ := by omega
      rw [ht']
      refine tendsto_heckeEvGT_pole_II hq0 hq hh hp hx₀ hy ?_
      rw [heckeEvArgII_eq hq0 hy hc, hQD, ← zpow_mul, htk]; ring_nf
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeEvGT_II hq0 hq hh hp hx₀ hy fun k hk ↦ h1 ?_).continuousAt
      rw [heckeEvArgII_eq hq0 hy hc, hQD] at hk
      have := heckeTh_emod (Int.natCast_nonneg t) htn
        (heckeEvTh_zpow_eq hq0 hq hh hp hk)
      omega
  set RT : ℤ → ℂ := fun s ↦ (q ^ (heckeEvThD h p * s + heckeEvThE h p) *
    ((-x₀) ^ (2 * h + p) / (-y) ^ (2 * h))) ^ (-ℓ₀) * heckeEvThM h p x₀ y q r₀ s *
    heckeEvThJ1 h p x₀ y q r₀ s * (x₀ / (2 * h : ℂ)) with hRT
  have hT : ∀ r ∈ range p.toNat, ∀ s ∈ range p.toNat,
      Tendsto (fun x ↦ (x - x₀) * heckeEvThetaT h p x y q r s) (𝓝[≠] x₀)
        (𝓝 (if r = r₀.toNat then RT s else 0)) := fun r hr s _ ↦ by
    have hrp : (r : ℤ) < p := by have := mem_range.mp hr; omega
    have h4 : jTheta (q ^ (p * heckeEvThD h p)) (q ^ (heckeEvThD h p * s + heckeEvThE h p) *
        ((-x₀) ^ (2 * h + p) / (-y) ^ (2 * h))) ≠ 0 := fun h0 ↦
      hI (heckeEvThJ4_pole hq0 hq hh hp hx₀ hy s h0)
    split_ifs with h1
    · have hr' : (r : ℤ) = r₀ := by omega
      rw [hr']
      refine tendsto_heckeEvThetaT_pole_II hq0 hq hh hp hx₀ hy ?_ h4
      exact heckeEvJ3_at_pole hq0 hx₀ hy (by rw [hrl]; exact hc)
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeEvThetaT hq0 hq hh hp hx₀ hy (fun h0 ↦ h1 ?_) h4).continuousAt
      obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
        (div_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr hy))
          (zpow_ne_zero _ (neg_ne_zero.mpr hx₀))))).mp h0
      rw [heckeEvJ3_eq hq0 hy hc] at hk
      have h2 := heckeEvTh_zpow_eq hq0 hq hh hp hk
      have := heckeTh_emod (m := v) (c := p) (k := -k) (Int.natCast_nonneg r) hrp (by linarith)
      omega
  have hlim := (hF.sub ((tendsto_finsetSum _ hG1).add (tendsto_finsetSum _ hG2))).sub
    ((tendsto_finsetSum _ fun r hr ↦ tendsto_finsetSum _ (hT r hr)).div_const
      (heckeEvJbar h p q))
  refine (hlim.congr fun x ↦ (heckeEvDiff_mul x₀ x).symm).trans (le_of_eq ?_)
  have ht₀m : t₀.toNat ∈ range (2 * h).toNat := mem_range.mpr (by omega)
  have hr₀m : r₀.toNat ∈ range p.toNat := mem_range.mpr (by omega)
  rw [sum_comm]
  simp only [sum_ite_eq', ht₀m, hr₀m, ite_true, sum_const_zero]
  have hres := heckeEvRes_II hq0 hq hh hp hx₀ hy (r₀ := r₀) (ℓ₀ := ℓ₀) (t₀ := t₀) (k₀ := k₀)
    (by linarith) (by rw [hrl]; exact hc)
  congr 1
  simp only [hRT]
  rw [← sum_mul, hres, hRG, heckeEvJbar, hQD]
  ring

/-- `W` is holomorphic off the poles. -/
theorem differentiableAt_heckeEvDiff (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hI : x₀ ∉ heckeEvPoleI h p y q)
    (hII : x₀ ∉ heckeEvPoleII h p y q) :
    DifferentiableAt ℂ (fun x ↦ heckeEvDiff h p x y q) x₀ := by
  unfold heckeEvDiff heckeG heckeEvTheta
  refine ((differentiableAt_heckeF_x (a := 2 * h) (b := 2 * h + p) (c := 2 * h)
    (by omega) (by omega) (by omega) hq0 hq hy hx₀).fun_sub
    ((DifferentiableAt.fun_sum fun t _ ↦ ?_).fun_add
      (DifferentiableAt.fun_sum fun t _ ↦ ?_))).fun_sub
    ((DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_).div_const _)
  · exact differentiableAt_heckeEvGT_I hq0 hq hh hp hx₀ hy fun k hk ↦
      hI (heckeEvGArg_pole_I hq0 hx₀ hy hk)
  · exact differentiableAt_heckeEvGT_II hq0 hq hh hp hx₀ hy fun k hk ↦
      hII (heckeEvGArg_pole_II hq0 hx₀ hy hk)
  · exact differentiableAt_heckeEvThetaT hq0 hq hh hp hx₀ hy
      (fun h0 ↦ hII (heckeEvThJ3_pole hq0 hq hh hp hx₀ hy r h0))
      (fun h0 ↦ hI (heckeEvThJ4_pole hq0 hq hh hp hx₀ hy s h0))

/-- The functional equation `W(q^D x) = K·W(x)` off the poles. -/
theorem heckeEvDiff_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hI : x ∉ heckeEvPoleI h p y q) (hII : x ∉ heckeEvPoleII h p y q) :
    heckeEvDiff h p (q ^ heckeEvThD h p * x) y q =
      heckeK (2 * h) (2 * h + p) (2 * h) x y q * heckeEvDiff h p x y q := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  have hD := hte_D_pos hh hp
  have hF := heckeF_fe_x_K (a := 2 * h) (b := 2 * h + p) (c := 2 * h) (by omega)
    (by omega) (by omega) hq0 hq hx hy
  have hG := heckeG_fe_x (a := 2 * h) (b := 2 * h + p) (c := 2 * h) (by omega)
    (by omega) (by omega) (by rw [heckeEvTh_b2]; exact hD) hq0 hq hx hy
    (neg_ne_zero.mpr one_ne_zero) (fun k ↦ neg_one_ne_zpow h2 hQ k)
    (neg_ne_zero.mpr one_ne_zero) (fun k ↦ neg_one_ne_zpow h2 hQ k)
    (fun t k hk ↦ hI (heckeEvGArg_pole_I hq0 hx hy hk))
    (fun t k hk ↦ hII (heckeEvGArg_pole_II hq0 hx hy hk))
  rw [heckeEvTh_b2] at hF hG
  have hT := heckeEvTheta_shift_x hq0 hq hh hp hx hy
  rw [← heckeEvK_eq_thetaK hq0 hx hy] at hT
  unfold heckeEvDiff
  rw [hF, hG, hT]
  ring

lemma heckeEvPoleI_subset (hq0 : q ≠ 0) (hy : y ≠ 0) :
    heckeEvPoleI h p y q ⊆ {x : ℂ | ∃ k : ℤ, q ^ heckeEvThE h p / (-y) ^ (2 * h) *
      ((-1) * x) ^ (2 * h + p) = (q ^ heckeEvThD h p) ^ k} := fun x ⟨v, hv⟩ ↦ by
  refine ⟨-v, ?_⟩
  rw [neg_one_mul, hv]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp (neg_ne_zero.mpr hy)
  rw [hη]
  hte_mono

lemma heckeEvPoleII_subset (hq0 : q ≠ 0) (hy : y ≠ 0) :
    heckeEvPoleII h p y q ⊆ {x : ℂ | ∃ k : ℤ, q ^ (-heckeEvThE h p) / (-y) ^ (2 * h + p) *
      ((-1) * x) ^ (2 * h) = (q ^ heckeEvThD h p) ^ k} := fun x ⟨v, hv⟩ ↦ by
  refine ⟨v, ?_⟩
  rw [neg_one_mul, hv]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp (neg_ne_zero.mpr hy)
  rw [hη]
  hte_mono

lemma heckeEvK_eq_pow (h p : ℤ) (hh : 1 ≤ h) (x y q : ℂ) :
    heckeK (2 * h) (2 * h + p) (2 * h) x y q =
      q ^ ((2 * h) * zChoose2 (2 * h + p + 1) - (2 * h) * zChoose2 (2 * h + 1)) *
        (-1) ^ (2 * h).toNat / (-y) ^ (2 * h + p) * x ^ (2 * h).toNat := by
  unfold heckeK
  rw [show (2 * h : ℤ) = ((2 * h).toNat : ℤ) by omega, zpow_natCast, neg_pow]
  simp only [Int.toNat_natCast]
  ring

/-- **Hickerson–Mortenson, Theorem 0.3** for even `n = 2h`, generic `y`: if no `x` is a
pole of both types, then `f_{n,n+p,n}(x, y, q) = g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}/J̄_{0,nD}`
off the poles. -/
theorem heckeEvDiff_eq_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hy : y ≠ 0)
    (hdisj : ∀ x, x ∈ heckeEvPoleI h p y q → x ∉ heckeEvPoleII h p y q) (hx : x ≠ 0)
    (hI : x ∉ heckeEvPoleI h p y q) (hII : x ∉ heckeEvPoleII h p y q) :
    heckeEvDiff h p x y q = 0 := by
  have hD := hte_D_pos hh hp
  have hQD : ‖q ^ heckeEvThD h p‖ < 1 := heckeNorm_zpow_lt_one hq hD
  have hQD0 : q ^ heckeEvThD h p ≠ 0 := zpow_ne_zero _ hq0
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hc1 : q ^ heckeEvThE h p / (-y) ^ (2 * h) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  have hc2 : q ^ (-heckeEvThE h p) / (-y) ^ (2 * h + p) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  refine eq_zero_of_mul_pow_dilation_of_removable (Q := q ^ heckeEvThD h p)
    (κ := q ^ ((2 * h) * zChoose2 (2 * h + p + 1) -
      (2 * h) * zChoose2 (2 * h + 1)) *
      (-1) ^ (2 * h).toNat / (-y) ^ (2 * h + p)) hQD0 hQD
    (n := (2 * h).toNat) (by omega) (W := fun x ↦ heckeEvDiff h p x y q)
    (S := heckeEvPoleI h p y q ∪ heckeEvPoleII h p y q) ?_ ?_ ?_ ?_ ?_ hx
    (by simp only [Set.mem_union, not_or]; exact ⟨hI, hII⟩)
  · exact ((countable_setOf_pow_eq_zpow _ hm1 hc1 (by omega)).mono
      (heckeEvPoleI_subset hq0 hy)).union
      ((countable_setOf_pow_eq_zpow _ hm1 hc2 (by omega)).mono (heckeEvPoleII_subset hq0 hy))
  · intro x₁ hx₁
    filter_upwards [eventually_notMem_setOf_pow_eq_zpow hQD0 hQD hm1 hc1 (N := 2 * h + p)
      (by omega) hx₁, eventually_notMem_setOf_pow_eq_zpow hQD0 hQD hm1 hc2 (N := 2 * h)
      (by omega) hx₁] with z h1 h2
    simp only [Set.mem_union, not_or]
    exact ⟨fun h ↦ h1 (heckeEvPoleI_subset hq0 hy h), fun h ↦ h2 (heckeEvPoleII_subset hq0 hy h)⟩
  · intro x₀ hx₀ hS
    simp only [Set.mem_union, not_or] at hS
    exact differentiableAt_heckeEvDiff hq0 hq hh hp hy hx₀ hS.1 hS.2
  · intro x₀ hS hx₀
    rcases hS with hS | hS
    · exact tendsto_heckeEvDiff_pole_I hq0 hq hh hp hy hx₀ hS (hdisj x₀ hS)
    · exact tendsto_heckeEvDiff_pole_II hq0 hq hh hp hy hx₀ (fun h ↦ hdisj x₀ h hS) hS
  · intro x₀ hx₀ hS _
    simp only [Set.mem_union, not_or] at hS
    rw [heckeEvDiff_shift_x hq0 hq hh hp hx₀ hy hS.1 hS.2, heckeEvK_eq_pow h p hh]

/-- **Hickerson–Mortenson, Theorem 0.3** (even `n`), as an identity. -/
theorem heckeEvF_eq_heckeG_add_theta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) (hdisj : ∀ x, x ∈ heckeEvPoleI h p y q → x ∉ heckeEvPoleII h p y q) (hx : x ≠ 0)
    (hI : x ∉ heckeEvPoleI h p y q) (hII : x ∉ heckeEvPoleII h p y q) :
    heckeF (2 * h) (2 * h + p) (2 * h) x y q =
      heckeG (2 * h) (2 * h + p) (2 * h) x y q (-1) (-1) +
        heckeEvTheta h p x y q / jTheta (q ^ ((2 * h) * heckeEvThD h p)) (-1) := by
  have := heckeEvDiff_eq_zero hq0 hq hh hp hy hdisj hx hI hII
  unfold heckeEvDiff heckeEvJbar at this
  rw [heckeEvTh_b2] at this
  linear_combination this

end

end QSeries.AppellLerch
