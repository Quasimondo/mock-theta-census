module

public import QSeries.AppellLerch.HeckeResidue
public import QSeries.AppellLerch.HeckeAnalytic
public import QSeries.AppellLerch.NegDegree
import Mathlib.Tactic

/-!
# Hickerson–Mortenson's Theorem 0.3 for odd `n`

For `n = 2h + 1`, `p ≥ 1`, `b = n + p`, `D = p(2n + p)`, `0 < ‖q‖ < 1` (Hickerson–Mortenson,
*Hecke-type double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014),
Theorem 0.3):

`f_{n,n+p,n}(x, y, q) = g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}(x, y, q)/J̄_{0,np(2n+p)}`

for `x, y ≠ 0` off the poles: `y` generic (no `x` is a pole of both types) and `x` outside the
pole sets `heckePoleI`, `heckePoleII` (`heckeF_eq_heckeG_add_theta`, `heckeDiff_eq_zero`).

Proof (H–M §5): the difference `W = f − g − θ/J̄` (`heckeDiff`) satisfies `W(q^D x) = K·W(x)`
(`heckeDiff_shift_x`, from H–M Prop. 5.5 and Lemma 5.9), is holomorphic off the countable
discrete pole set (`differentiableAt_heckeDiff`), and its singularities are removable: the
residues of `g` and of `θ/J̄` cancel (`tendsto_heckeDiff_pole_I`, `tendsto_heckeDiff_pole_II`,
from the identities `heckeRes_I`, `heckeRes_II`; H–M Prop. 5.7, Lemma 5.10, Prop. 5.11). Then
`W = 0` by
`eq_zero_of_mul_pow_dilation_of_removable`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex Filter Topology

noncomputable section

variable {h p : ℤ} {x y q : ℂ}

/-- The poles of type I in `x`: `(−x)^b = (−y)ⁿ q^{−e−Dv}`, `v ∈ ℤ`. -/
def heckePoleI (h p : ℤ) (y q : ℂ) : Set ℂ :=
  {x | ∃ v : ℤ, (-x) ^ (2 * h + 1 + p) =
    (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * v)}

/-- The poles of type II in `x`: `(−x)ⁿ = (−y)^b q^{e+Dv}`, `v ∈ ℤ`. -/
def heckePoleII (h p : ℤ) (y q : ℂ) : Set ℂ :=
  {x | ∃ v : ℤ, (-x) ^ (2 * h + 1) =
    (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * v)}

lemma heckeTh_b2 (h p : ℤ) : (2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1) = heckeThD h p := by
  unfold heckeThD; ring

lemma heckeTh_alpha (h p : ℤ) :
    (2 * h + 1) * zChoose2 (2 * h + 1 + p + 1) - (2 * h + 1) * zChoose2 (2 * h + 1 + 1) =
      (h + 1) * heckeThD h p - heckeThE h p := by
  unfold heckeThD heckeThE
  have h1 := zChoose2_mul_two (2 * h + 1 + p + 1); have h2 := zChoose2_mul_two (2 * h + 1 + 1)
  have h3 := zChoose2_mul_two (p + 1)
  have : ((2 * h + 1) * zChoose2 (2 * h + 1 + p + 1) - (2 * h + 1) * zChoose2 (2 * h + 1 + 1)) *
      2 = ((h + 1) * (p * (2 * (2 * h + 1) + p)) - (p * h + zChoose2 (p + 1))) * 2 := by
    linear_combination (2 * h + 1) * h1 - (2 * h + 1) * h2 + h3
  omega

/-- Transfer of a monomial relation: if `A = B` then `C = C·A/B`. -/
lemma heckeTh_transfer {A B C : ℂ} (hB : B ≠ 0) (hAB : A = B) : C = C * (A / B) := by
  rw [hAB, div_self hB, mul_one]

/-- A pole of `m(arg_t(x), Q, −1)` is a pole of type I. -/
theorem heckeGArg_pole_I (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hk : heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q t * (-1) =
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k) :
    x ∈ heckePoleI h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  refine ⟨t + (2 * h + 1) * k - (h + 1), ?_⟩
  unfold heckeGArg at hk
  rw [heckeTh_b2, heckeTh_alpha] at hk
  refine (heckeTh_transfer (C := (-x) ^ (2 * h + 1 + p)) (zpow_ne_zero _ (zpow_ne_zero _ hq0))
    hk).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

/-- A pole of `m(arg_t(y, x), Q, −1)` is a pole of type II. -/
theorem heckeGArg_pole_II (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hk : heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q t * (-1) =
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k) :
    x ∈ heckePoleII h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  refine ⟨t + (2 * h + 1) * k - (h + 1), ?_⟩
  have hB0 := mul_ne_zero (heckeGArg_ne_zero (a := 2 * h + 1) (b := 2 * h + 1 + p)
    (c := 2 * h + 1) (t := t) hq0 hy hx) (neg_ne_zero.mpr (one_ne_zero (α := ℂ)))
  unfold heckeGArg at hk hB0
  rw [heckeTh_b2, heckeTh_alpha] at hk hB0
  refine (heckeTh_transfer (C := (-x) ^ (2 * h + 1)) hB0 hk.symm).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

lemma heckeTh_P (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) :
    q ^ (p * heckeThD h p) ≠ 0 ∧ ‖q ^ (p * heckeThD h p)‖ < 1 :=
  ⟨zpow_ne_zero _ hq0, heckeNorm_zpow_lt_one hq (by
    have h1 := ht_D_pos hh hp; nlinarith)⟩

/-- A zero of the second denominator of `T_{r,s}` is a pole of type I. -/
theorem heckeThJ4_pole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (s : ℤ)
    (h0 : jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * s + heckeThE h p) * ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))) = 0) :
    x ∈ heckePoleI h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
    (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)))).mp h0
  refine ⟨s - p * k, ?_⟩
  refine (heckeTh_transfer (C := (-x) ^ (2 * h + 1 + p)) (mul_ne_zero (zpow_ne_zero _ hq0)
    (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))) hk.symm).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

/-- A zero of the first denominator of `T_{r,s}` is a pole of type II. -/
theorem heckeThJ3_pole (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (r : ℤ)
    (h0 : jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1))) = 0) :
    x ∈ heckePoleII h p y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
    (div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX)))).mp h0
  refine ⟨r - p * k, ?_⟩
  refine (heckeTh_transfer (C := (-x) ^ (2 * h + 1)) (zpow_ne_zero _ hP0) hk).trans ?_
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

/-! ### Holomorphy off the poles -/

/-- `x ↦ Σ_r (−1)ʳQ^{r(r−1)/2}zʳ/(1 − Q^{r−1}A(x)z)` is holomorphic where `A(x)z ∉ Q^ℤ`. -/
theorem differentiableAt_alSum_comp {Q z : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hz : z ≠ 0)
    {A : ℂ → ℂ} {x₀ : ℂ} (hA : DifferentiableAt ℂ A x₀) (hA0 : A x₀ ≠ 0)
    (hAz : ∀ k : ℤ, A x₀ * z ≠ Q ^ k) : DifferentiableAt ℂ (fun x ↦ alSum (A x) Q z) x₀ := by
  have hu0 : A x₀ * z ≠ 0 := mul_ne_zero hA0 hz
  have hj : jTheta Q (A x₀ * z) ≠ 0 := jTheta_ne_zero hQ0 hQ hu0 hAz
  have hAz' : DifferentiableAt ℂ (fun x ↦ A x * z) x₀ := hA.mul_const z
  have hjd : DifferentiableAt ℂ (fun x ↦ jTheta Q (A x * z)) x₀ :=
    (differentiableAt_jTheta hQ hu0).comp (f := fun x ↦ A x * z) x₀ hAz'
  have hhd : DifferentiableAt ℂ (fun x ↦ alHat Q z (A x * z)) x₀ :=
    ((differentiableOn_alHat hQ0 hQ hz).differentiableAt
      (isOpen_compl_singleton.mem_nhds hu0)).comp (f := fun x ↦ A x * z) x₀ hAz'
  refine (hhd.div hjd hj).congr_of_eventuallyEq ?_
  filter_upwards [hA.continuousAt.eventually_ne hA0, hjd.continuousAt.eventually_ne hj] with
    x hx hjx
  have hxz : ∀ k : ℤ, A x * z ≠ Q ^ k := fun k hk ↦ hjx (by rw [hk, jTheta_zpow hQ0 hQ])
  simp only [Pi.div_apply]
  rw [alHat_eq hQ0 hQ hx hz hxz, mul_div_assoc, div_self hjx, mul_one]

lemma heckeTh_Q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) :
    q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1))) ≠ 0 ∧
      ‖q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))‖ < 1 :=
  ⟨zpow_ne_zero _ hq0, heckeNorm_zpow_lt_one hq (by
    rw [heckeTh_b2]; have h1 := ht_D_pos hh hp; nlinarith)⟩

/-- `G_t(x)` is holomorphic where `m(arg_t(x), Q, −1)` has no pole. -/
theorem differentiableAt_heckeGT_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) {t : ℤ}
    (hA : ∀ k : ℤ, heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q t * (-1) ≠
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k) :
    DifferentiableAt ℂ (fun x ↦ heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) t)
      x := by
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
  have hqn : ‖q ^ (2 * h + 1)‖ < 1 := heckeNorm_zpow_lt_one hq (by omega)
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
theorem differentiableAt_heckeGT_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) {t : ℤ}
    (hA : ∀ k : ℤ, heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q t * (-1) ≠
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k) :
    DifferentiableAt ℂ (fun x ↦ heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q (-1) t)
      x := by
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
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
theorem differentiableAt_heckeThetaT (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) {r s : ℤ}
    (h3 : jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1))) ≠ 0)
    (h4 : jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * s + heckeThE h p) * ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))) ≠ 0) :
    DifferentiableAt ℂ (fun x ↦ heckeThetaT h p x y q r s) x := by
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hn1 : ‖q ^ ((2 * h + 1) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have dX : ∀ m : ℤ, DifferentiableAt ℂ (fun x : ℂ ↦ (-x) ^ m) x := fun m ↦
    (differentiableAt_zpow.mpr (Or.inl hX)).comp x differentiableAt_id.neg
  have dJ : ∀ {Pq : ℂ} {f : ℂ → ℂ}, ‖Pq‖ < 1 → DifferentiableAt ℂ f x → f x ≠ 0 →
      DifferentiableAt ℂ (fun x ↦ jTheta Pq (f x)) x := fun hP hf hf0 ↦
    (differentiableAt_jTheta hP hf0).comp x hf
  unfold heckeThetaT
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
lemma heckePoleI_unique (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) (hy : y ≠ 0)
    {v w : ℤ} (hv : (-x) ^ (2 * h + 1 + p) =
      (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * v))
    (hw : (-x) ^ (2 * h + 1 + p) =
      (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * w)) : v = w := by
  have h1 : q ^ (-heckeThE h p - heckeThD h p * v) = q ^ (-heckeThE h p - heckeThD h p * w) :=
    mul_left_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr hy)) (hv.symm.trans hw)
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2 := congrArg norm h1
  rw [norm_zpow, norm_zpow] at h2
  have h3 := zpow_right_injective₀ hqn hq.ne h2
  have hD := ht_D_pos hh hp
  have : heckeThD h p * (v - w) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> omega

/-- The index `v` of a pole of type II is unique. -/
lemma heckePoleII_unique (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) (hy : y ≠ 0)
    {v w : ℤ} (hv : (-x) ^ (2 * h + 1) =
      (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * v))
    (hw : (-x) ^ (2 * h + 1) =
      (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * w)) : v = w := by
  have h1 : q ^ (heckeThE h p + heckeThD h p * v) = q ^ (heckeThE h p + heckeThD h p * w) :=
    mul_left_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr hy)) (hv.symm.trans hw)
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2 := congrArg norm h1
  rw [norm_zpow, norm_zpow] at h2
  have h3 := zpow_right_injective₀ hqn hq.ne h2
  have hD := ht_D_pos hh hp
  have : heckeThD h p * (v - w) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> omega

/-- At a pole of type I with index `v = t + nk − (h + 1)`, `arg_t(x)·(−1) = Q^k`. -/
lemma heckeGArg_at_pole_I (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {v t k : ℤ}
    (hv : v = t + (2 * h + 1) * k - (h + 1))
    (hc : (-x) ^ (2 * h + 1 + p) = (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * v)) :
    heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q t * (-1) =
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeTh_b2, heckeTh_alpha]
  subst hv
  rw [hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  ht_mono

/-- At a pole of type II with index `v = t + nk − (h + 1)`, `arg_t(y, x)·(−1) = Q^k`. -/
lemma heckeGArg_at_pole_II (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {v t k : ℤ}
    (hv : v = t + (2 * h + 1) * k - (h + 1))
    (hc : (-x) ^ (2 * h + 1) = (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * v)) :
    heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q t * (-1) =
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeTh_b2, heckeTh_alpha]
  subst hv
  rw [hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  ht_mono

/-- At a pole of type I with index `v = s − pℓ`, the argument of `J₄(s)` is `P^ℓ`. -/
lemma heckeJ4_at_pole (hq0 : q ≠ 0) (hy : y ≠ 0) {s ℓ : ℤ}
    (hc : (-x) ^ (2 * h + 1 + p) =
      (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * (s - p * ℓ))) :
    q ^ (heckeThD h p * s + heckeThE h p) * ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1)) =
      (q ^ (p * heckeThD h p)) ^ ℓ := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [hc, mul_div_cancel_left₀ _ (zpow_ne_zero _ hY), ← zpow_add₀ hq0,
    ← zpow_mul]
  ring_nf

/-- At a pole of type II with index `v = r − pℓ`, the argument of `J₃(r)` is `P^ℓ`. -/
lemma heckeJ3_at_pole (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {r ℓ : ℤ}
    (hc : (-x) ^ (2 * h + 1) =
      (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * (r - p * ℓ))) :
    q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1)) =
      (q ^ (p * heckeThD h p)) ^ ℓ := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hq : q ^ (heckeThE h p + heckeThD h p * (r - p * ℓ)) ≠ 0 := zpow_ne_zero _ hq0
  rw [hc, div_mul_eq_div_div, div_self (zpow_ne_zero _ hY), one_div, ← zpow_neg, ← zpow_add₀ hq0,
    ← zpow_mul]
  ring_nf

/-- The argument of `J₂(r, s)` is the product of those of `J₃(r)` and `J₄(s)`. -/
lemma heckeJ2_eq (hx : x ≠ 0) (hy : y ≠ 0) (hq0 : q ≠ 0) (r s : ℤ) :
    q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((-x) ^ p * (-y) ^ p) =
      q ^ (heckeThD h p * s + heckeThE h p) * ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1)) *
      (q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1))) := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  ht_mono

/-! ### Residues -/

lemma heckeTh_poch_ne_zero {P : ℂ} (hP : ‖P‖ < 1) : qPochhammerInf P P ≠ 0 :=
  QSeries.Analytic.qPochhammerInf_ne_zero P hP fun i hi ↦ by
    rw [← pow_succ'] at hi
    have := congrArg norm hi
    rw [norm_pow, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) hP (by omega)).ne this

/-- The residue of `G_t` at a pole of `m(arg_t(x), Q, −1)`. -/
theorem tendsto_heckeGT_pole_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hA : heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x₀ y q t * (-1) =
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k) :
    Tendsto (fun x ↦ (x - x₀) * heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) t)
      (𝓝[≠] x₀) (𝓝 ((-y) ^ t * q ^ ((2 * h + 1) * zChoose2 t) *
        jTheta (q ^ (2 * h + 1)) (q ^ ((2 * h + 1 + p) * t) * x₀) /
        jTheta (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) (-1) *
        ((q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^
          zChoose2 (1 - k) * (x₀ / (2 * h + 1 + p))))) := by
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
  set Q := q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))
  have hqn : ‖q ^ (2 * h + 1)‖ < 1 := heckeNorm_zpow_lt_one hq (by omega)
  set c : ℂ := q ^ ((2 * h + 1) * zChoose2 (2 * h + 1 + p + 1) -
      (2 * h + 1) * zChoose2 (2 * h + 1 + 1) - t * ((2 * h + 1 + p) ^ 2 -
      (2 * h + 1) * (2 * h + 1))) * (-y) ^ (2 * h + 1)
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ (neg_ne_zero.mpr hy))
  have hfun : ∀ x, heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q t =
      c * ((-1) * x) ^ (-(2 * h + 1 + p)) / (-1) := fun x ↦ by
    unfold heckeGArg; rw [neg_one_mul, zpow_neg]; ring
  have hr : Q ^ (1 - k - 1) * (c * ((-1) * x₀) ^ (-(2 * h + 1 + p))) = 1 := by
    have : c * ((-1) * x₀) ^ (-(2 * h + 1 + p)) = Q ^ k := by
      rw [← hA, hfun]; field_simp
    rw [this, ← zpow_add₀ hQ0]; simp
  have hlim := tendsto_sub_mul_alSum_pow hQ0 hQ (neg_ne_zero.mpr one_ne_zero) hc0
    (neg_ne_zero.mpr one_ne_zero) hx₀ (N := -(2 * h + 1 + p)) (by omega) hr
  have hcont : ContinuousAt (fun x ↦ (-y) ^ t * q ^ ((2 * h + 1) * zChoose2 t) *
      jTheta (q ^ (2 * h + 1)) (q ^ ((2 * h + 1 + p) * t) * x) / jTheta Q (-1)) x₀ :=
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
      (x₀ / (2 * h + 1 + p))) = ((-1 : ℂ) ^ (1 - k) * (-1) ^ (1 - k)) * (Q ^ zChoose2 (1 - k) *
      (x₀ / (2 * h + 1 + p))) by ring, h1, one_mul]

/-- The residue of `G′_t` at a pole of `m(arg_t(y, x), Q, −1)`. -/
theorem tendsto_heckeGT_pole_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {t k : ℤ}
    (hA : heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x₀ q t * (-1) =
      (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ k) :
    Tendsto (fun x ↦ (x - x₀) * heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q (-1) t)
      (𝓝[≠] x₀) (𝓝 ((-x₀) ^ t * q ^ ((2 * h + 1) * zChoose2 t) *
        jTheta (q ^ (2 * h + 1)) (q ^ ((2 * h + 1 + p) * t) * y) /
        jTheta (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) (-1) *
        ((q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^
          zChoose2 (1 - k) * -(x₀ / (2 * h + 1))))) := by
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
  set Q := q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))
  set c : ℂ := q ^ ((2 * h + 1) * zChoose2 (2 * h + 1 + p + 1) -
      (2 * h + 1) * zChoose2 (2 * h + 1 + 1) - t * ((2 * h + 1 + p) ^ 2 -
      (2 * h + 1) * (2 * h + 1))) / (-y) ^ (2 * h + 1 + p)
  have hc0 : c ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ (neg_ne_zero.mpr hy))
  have hfun : ∀ x, heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q t =
      c * ((-1) * x) ^ (2 * h + 1) / (-1) := fun x ↦ by
    unfold heckeGArg; rw [neg_one_mul]; ring
  have hr : Q ^ (1 - k - 1) * (c * ((-1) * x₀) ^ (2 * h + 1)) = 1 := by
    have : c * ((-1) * x₀) ^ (2 * h + 1) = Q ^ k := by
      rw [← hA, hfun]; field_simp
    rw [this, ← zpow_add₀ hQ0]; simp
  have hlim := tendsto_sub_mul_alSum_pow hQ0 hQ (neg_ne_zero.mpr one_ne_zero) hc0
    (neg_ne_zero.mpr one_ne_zero) hx₀ (N := 2 * h + 1) (by omega) hr
  have hcont : ContinuousAt (fun x ↦ (-x) ^ t * q ^ ((2 * h + 1) * zChoose2 t) *
      jTheta (q ^ (2 * h + 1)) (q ^ ((2 * h + 1 + p) * t) * y) / jTheta Q (-1)) x₀ :=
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
      -(x₀ / (2 * h + 1))) = ((-1 : ℂ) ^ (1 - k) * (-1) ^ (1 - k)) * (Q ^ zChoose2 (1 - k) *
      -(x₀ / (2 * h + 1))) by ring, h1, one_mul]

/-- The residue of `T_{r,s}` at a zero of its denominator `J₄(s)`. -/
theorem tendsto_heckeThetaT_pole_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {r s ℓ : ℤ}
    (h4 : q ^ (heckeThD h p * s + heckeThE h p) * ((-x₀) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1)) =
      (q ^ (p * heckeThD h p)) ^ ℓ)
    (h3 : jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * r + heckeThE h p) *
        ((-y) ^ (2 * h + 1 + p) / (-x₀) ^ (2 * h + 1))) ≠ 0) :
    Tendsto (fun x ↦ (x - x₀) * heckeThetaT h p x y q r s) (𝓝[≠] x₀)
      (𝓝 ((q ^ (heckeThD h p * r + heckeThE h p) *
        ((-y) ^ (2 * h + 1 + p) / (-x₀) ^ (2 * h + 1))) ^ (-ℓ) * heckeThM h p x₀ y q r s *
        heckeThJ1 h p x₀ y q r s * -(x₀ / (2 * h + 1 + p)))) := by
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  set P := q ^ (p * heckeThD h p)
  have hX : -x₀ ≠ 0 := neg_ne_zero.mpr hx₀
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  set u : ℂ → ℂ := fun x ↦
    q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1))
  set c : ℂ := q ^ (heckeThD h p * s + heckeThE h p) / (-y) ^ (2 * h + 1)
  have hc0 : c ≠ 0 := div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  have hfun : ∀ x : ℂ, q ^ (heckeThD h p * s + heckeThE h p) *
      ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1)) = c * ((-1) * x) ^ (2 * h + 1 + p) :=
    fun x ↦ by rw [neg_one_mul]; ring
  set A : ℂ → ℂ := fun x ↦ heckeThM h p x y q r s * qPochhammerInf P P ^ 3 *
    heckeThJ1 h p x y q r s * jTheta P
      (q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((-x) ^ p * (-y) ^ p)) / jTheta P (u x)
  have hT : ∀ x, (x - x₀) * heckeThetaT h p x y q r s =
      A x * ((x - x₀) / jTheta P (c * ((-1) * x) ^ (2 * h + 1 + p))) := fun x ↦ by
    simp only [A, u, heckeThetaT, heckeThM, heckeThJ1, ← hfun]
    rw [div_mul_div_comm, mul_comm (jTheta _ _) (jTheta _ _), mul_div_assoc, mul_div_assoc]
    ring
  have hℓ : c * ((-1) * x₀) ^ (2 * h + 1 + p) = P ^ ℓ := by rw [← hfun]; exact h4
  have hlim := tendsto_sub_div_jTheta_pow hP0 hP (neg_ne_zero.mpr one_ne_zero) hc0 hx₀
    (N := 2 * h + 1 + p) (by omega) hℓ
  have hn1 : ‖q ^ ((2 * h + 1) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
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
  have hJ2 : jTheta P (q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((-x₀) ^ p * (-y) ^ p)) =
      (-1) ^ ℓ * P ^ (-zChoose2 ℓ) * u x₀ ^ (-ℓ) * jTheta P (u x₀) := by
    rw [heckeJ2_eq hx₀ hy hq0, h4]
    exact jTheta_zpow_mul hP0 hP hu0 ℓ
  have hpoch := heckeTh_poch_ne_zero hP
  have e1 : ((-1 : ℂ) ^ ℓ) * (-1) ^ ℓ = 1 := by rw [← mul_zpow]; norm_num
  have e2 : P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ = 1 := by
    rw [← zpow_add₀ hP0]; simp
  have hN : (2 * h + 1 + p : ℂ) ≠ 0 := by exact_mod_cast (show 2 * h + 1 + p ≠ 0 by omega)
  have hj : jTheta P (u x₀) ≠ 0 := h3
  simp only [A, hJ2]
  push_cast
  simp only [u] at hj ⊢
  field_simp
  have hj' : jTheta P (q ^ (heckeThD h p * r + heckeThE h p) * (-y) ^ (2 * h + 1 + p) /
      (-x₀) ^ (2 * h + 1)) ≠ 0 := by rwa [mul_div_assoc]
  rw [neg_inj, div_eq_iff hj']
  linear_combination heckeThM h p x₀ y q r s * heckeThJ1 h p x₀ y q r s *
    jTheta P (q ^ (heckeThD h p * r + heckeThE h p) * (-y) ^ (2 * h + 1 + p) /
      (-x₀) ^ (2 * h + 1)) * (P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ * e1 + e2)

/-- The residue of `T_{r,s}` at a zero of its denominator `J₃(r)`. -/
theorem tendsto_heckeThetaT_pole_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hy : y ≠ 0) {r s ℓ : ℤ}
    (h3 : q ^ (heckeThD h p * r + heckeThE h p) * ((-y) ^ (2 * h + 1 + p) / (-x₀) ^ (2 * h + 1)) =
      (q ^ (p * heckeThD h p)) ^ ℓ)
    (h4 : jTheta (q ^ (p * heckeThD h p))
      (q ^ (heckeThD h p * s + heckeThE h p) *
        ((-x₀) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))) ≠ 0) :
    Tendsto (fun x ↦ (x - x₀) * heckeThetaT h p x y q r s) (𝓝[≠] x₀)
      (𝓝 ((q ^ (heckeThD h p * s + heckeThE h p) *
        ((-x₀) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))) ^ (-ℓ) * heckeThM h p x₀ y q r s *
        heckeThJ1 h p x₀ y q r s * (x₀ / (2 * h + 1)))) := by
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  set P := q ^ (p * heckeThD h p)
  have hX : -x₀ ≠ 0 := neg_ne_zero.mpr hx₀
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  set w : ℂ → ℂ := fun x ↦
    q ^ (heckeThD h p * s + heckeThE h p) * ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))
  set c : ℂ := q ^ (heckeThD h p * r + heckeThE h p) * (-y) ^ (2 * h + 1 + p)
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  have hfun : ∀ x : ℂ, q ^ (heckeThD h p * r + heckeThE h p) *
      ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1)) = c * ((-1) * x) ^ (-(2 * h + 1)) :=
    fun x ↦ by rw [neg_one_mul, zpow_neg]; ring
  set A : ℂ → ℂ := fun x ↦ heckeThM h p x y q r s * qPochhammerInf P P ^ 3 *
    heckeThJ1 h p x y q r s * jTheta P
      (q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((-x) ^ p * (-y) ^ p)) / jTheta P (w x)
  have hT : ∀ x, (x - x₀) * heckeThetaT h p x y q r s =
      A x * ((x - x₀) / jTheta P (c * ((-1) * x) ^ (-(2 * h + 1)))) := fun x ↦ by
    simp only [A, w, heckeThetaT, heckeThM, heckeThJ1, ← hfun]
    rw [div_mul_div_comm, mul_div_assoc, mul_div_assoc]
    ring
  have hℓ : c * ((-1) * x₀) ^ (-(2 * h + 1)) = P ^ ℓ := by rw [← hfun]; exact h3
  have hlim := tendsto_sub_div_jTheta_pow hP0 hP (neg_ne_zero.mpr one_ne_zero) hc0 hx₀
    (N := -(2 * h + 1)) (by omega) hℓ
  have hn1 : ‖q ^ ((2 * h + 1) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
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
  have hJ2 : jTheta P (q ^ (heckeThD h p * (r + s) + 2 * heckeThE h p) * ((-x₀) ^ p * (-y) ^ p)) =
      (-1) ^ ℓ * P ^ (-zChoose2 ℓ) * w x₀ ^ (-ℓ) * jTheta P (w x₀) := by
    rw [heckeJ2_eq hx₀ hy hq0, h3, mul_comm]
    exact jTheta_zpow_mul hP0 hP hw0 ℓ
  have e1 : ((-1 : ℂ) ^ ℓ) * (-1) ^ ℓ = 1 := by rw [← mul_zpow]; norm_num
  have e2 : P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ = 1 := by
    rw [← zpow_add₀ hP0]; simp
  have hpoch := heckeTh_poch_ne_zero hP
  have hN : (2 * h + 1 : ℂ) ≠ 0 := by exact_mod_cast (show 2 * h + 1 ≠ 0 by omega)
  simp only [A, hJ2]
  push_cast
  simp only [w] at h4 ⊢
  field_simp
  have hj' : jTheta P (q ^ (heckeThD h p * s + heckeThE h p) * (-x₀) ^ (2 * h + 1 + p) /
      (-y) ^ (2 * h + 1)) ≠ 0 := by rwa [mul_div_assoc]
  rw [div_eq_iff hj']
  linear_combination heckeThM h p x₀ y q r s * heckeThJ1 h p x₀ y q r s *
    jTheta P (q ^ (heckeThD h p * s + heckeThE h p) * (-x₀) ^ (2 * h + 1 + p) /
      (-y) ^ (2 * h + 1)) * (P ^ (-zChoose2 ℓ) * P ^ zChoose2 ℓ * e1 + e2)

/-! ### The pole sets are countable and discrete -/

/-- The fibres of `x ↦ (ax)^N`, `N ≠ 0`, are finite. -/
lemma finite_setOf_mul_zpow_eq {a u : ℂ} (ha : a ≠ 0) {N : ℤ} (hN : N ≠ 0) :
    {x : ℂ | (a * x) ^ N = u}.Finite := by
  have hm : 0 < N.natAbs := Int.natAbs_pos.mpr hN
  have key : ∀ w : ℂ, {x : ℂ | (a * x) ^ N.natAbs = w}.Finite := fun w ↦ by
    refine (((Polynomial.nthRoots N.natAbs w).toFinset.finite_toSet).image (fun z ↦ z / a)).subset
      fun x hx ↦ ⟨a * x, by simpa [Polynomial.mem_nthRoots hm] using hx, by field_simp⟩
  rcases Int.natAbs_eq N with h | h
  · refine (key u).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [h, zpow_natCast] at hx; exact hx
  · refine (key u⁻¹).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [h, zpow_neg, zpow_natCast] at hx; rw [← hx, inv_inv]

/-- `{x | c(ax)^N ∈ Q^ℤ}` is countable. -/
theorem countable_setOf_pow_eq_zpow (Q : ℂ) {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) {N : ℤ}
    (hN : N ≠ 0) : {x : ℂ | ∃ k : ℤ, c * (a * x) ^ N = Q ^ k}.Countable := by
  refine (Set.countable_iUnion fun k : ℤ ↦ (finite_setOf_mul_zpow_eq (u := Q ^ k / c) ha
    hN).countable).mono fun x ⟨k, hk⟩ ↦ Set.mem_iUnion.mpr ⟨k, ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [← hk, mul_div_cancel_left₀ _ hc]

/-- Points near `x₁ ≠ 0` (other than `x₁`) are not in `{x | c(ax)^N ∈ Q^ℤ}`. -/
theorem eventually_notMem_setOf_pow_eq_zpow {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {a c : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) {N : ℤ} (hN : N ≠ 0) {x₁ : ℂ} (hx₁ : x₁ ≠ 0) :
    ∀ᶠ x in 𝓝[≠] x₁, x ∉ {x : ℂ | ∃ k : ℤ, c * (a * x) ^ N = Q ^ k} := by
  have hax : a * x₁ ≠ 0 := mul_ne_zero ha hx₁
  have hd : HasDerivAt (fun x ↦ c * (a * x) ^ N) (c * ((N : ℂ) * (a * x₁) ^ (N - 1) * a)) x₁ := by
    have h1 : HasDerivAt (fun x ↦ a * x) a x₁ := by simpa using (hasDerivAt_id x₁).const_mul a
    exact ((hasDerivAt_zpow N (a * x₁) (Or.inl hax)).comp x₁ h1).const_mul c
  have hd0 : c * ((N : ℂ) * (a * x₁) ^ (N - 1) * a) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (mul_ne_zero (by exact_mod_cast hN) (zpow_ne_zero _ hax)) ha)
  have hφ0 : c * (a * x₁) ^ N ≠ 0 := mul_ne_zero hc (zpow_ne_zero _ hax)
  filter_upwards [(hd.tendsto_nhdsNE hd0).eventually (eventually_ne_zpow hQ0 hQ hφ0)] with x hx
  exact fun ⟨k, hk⟩ ↦ hx.2 k hk

/-! ### Pole indices -/

lemma heckeArgI_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h + 1 + p) = (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * v))
    (t : ℤ) : heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q t * (-1) =
      q ^ (heckeThD h p * (v + h + 1 - t)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeTh_b2, heckeTh_alpha, hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  ht_mono

lemma heckeArgII_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h + 1) = (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * v))
    (t : ℤ) : heckeGArg (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q t * (-1) =
      q ^ (heckeThD h p * (v + h + 1 - t)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeGArg
  rw [heckeTh_b2, heckeTh_alpha, hc]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hη]
  ht_mono

lemma heckeJ4_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h + 1 + p) = (-y) ^ (2 * h + 1) * q ^ (-heckeThE h p - heckeThD h p * v))
    (s : ℤ) : q ^ (heckeThD h p * s + heckeThE h p) *
      ((-x) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1)) =
      q ^ (heckeThD h p * (s - v)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [hc, mul_div_cancel_left₀ _ (zpow_ne_zero _ hY), ← zpow_add₀ hq0]
  ring_nf

lemma heckeJ3_eq (hq0 : q ≠ 0) (hy : y ≠ 0) {v : ℤ}
    (hc : (-x) ^ (2 * h + 1) = (-y) ^ (2 * h + 1 + p) * q ^ (heckeThE h p + heckeThD h p * v))
    (r : ℤ) : q ^ (heckeThD h p * r + heckeThE h p) *
      ((-y) ^ (2 * h + 1 + p) / (-x) ^ (2 * h + 1)) =
      q ^ (heckeThD h p * (r - v)) := by
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [hc, div_mul_eq_div_div, div_self (zpow_ne_zero _ hY), one_div, ← zpow_neg, ← zpow_add₀ hq0]
  ring_nf

lemma heckeTh_zpow_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) {m c k : ℤ}
    (he : q ^ (heckeThD h p * m) = (q ^ (c * heckeThD h p)) ^ k) : m = c * k := by
  rw [← zpow_mul] at he
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have h2 := congrArg norm he
  rw [norm_zpow, norm_zpow] at h2
  have h3 := zpow_right_injective₀ hqn hq.ne h2
  have hD := ht_D_pos hh hp
  have : heckeThD h p * (m - c * k) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h <;> omega

lemma heckeTh_emod {m c t k : ℤ} (ht0 : 0 ≤ t) (htc : t < c) (h : m - t = c * k) : t = m % c := by
  rw [show m = t + c * k by linarith, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ht0 htc]

lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} {x₀ : ℂ} (hf : ContinuousAt f x₀) :
    Tendsto (fun x ↦ (x - x₀) * f x) (𝓝[≠] x₀) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℂ ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    have := ((continuous_sub_right x₀).tendsto x₀)
    simpa using this
  simpa using (h1.mono_left nhdsWithin_le_nhds).mul (hf.tendsto.mono_left nhdsWithin_le_nhds)

/-! ### The difference `W = f − g − θ/J̄` -/

/-- `J̄_{0,nD} = j(−1; q^{n(b² − n²)})`. -/
def heckeJbar (h p : ℤ) (q : ℂ) : ℂ :=
  jTheta (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) (-1)

/-- `W = f_{n,n+p,n}(x, y, q) − g_{n,n+p,n}(x, y, q, −1, −1) − θ_{n,p}(x, y, q)/J̄_{0,nD}`. -/
def heckeDiff (h p : ℤ) (x y q : ℂ) : ℂ :=
  heckeF (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q -
    heckeG (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) (-1) -
    heckeTheta h p x y q / heckeJbar h p q

lemma heckeDiff_mul (x₀ : ℂ) (x : ℂ) : (x - x₀) * heckeDiff h p x y q =
    (x - x₀) * heckeF (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q -
    (∑ t ∈ range (2 * h + 1).toNat,
        (x - x₀) * heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) t +
      ∑ t ∈ range (2 * h + 1).toNat,
        (x - x₀) * heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q (-1) t) -
    (∑ r ∈ range p.toNat, ∑ s ∈ range p.toNat, (x - x₀) * heckeThetaT h p x y q r s) /
      heckeJbar h p q := by
  simp only [heckeDiff, heckeG, heckeTheta, mul_sub, mul_add]
  rw [← mul_div_assoc]
  simp only [mul_sum]

/-- `(x − x₀)W(x) → 0` at a pole `x₀` of type I that is not of type II. -/
theorem tendsto_heckeDiff_pole_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hI : x₀ ∈ heckePoleI h p y q)
    (hII : x₀ ∉ heckePoleII h p y q) :
    Tendsto (fun x ↦ (x - x₀) * heckeDiff h p x y q) (𝓝[≠] x₀) (𝓝 0) := by
  obtain ⟨v, hc⟩ := hI
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  have hn : (0 : ℤ) < 2 * h + 1 := by omega
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = (v + h + 1) % (2 * h + 1) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (v + h + 1) / (2 * h + 1) := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = v % p := ⟨_, rfl⟩
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, ℓ₀ = -(v / p) := ⟨_, rfl⟩
  have ht₀0 : 0 ≤ t₀ := ht₀ ▸ Int.emod_nonneg _ hn.ne'
  have ht₀n : t₀ < 2 * h + 1 := ht₀ ▸ Int.emod_lt_of_pos _ hn
  have hs₀0 : 0 ≤ s₀ := hs₀ ▸ Int.emod_nonneg _ (by omega)
  have hs₀p : s₀ < p := hs₀ ▸ Int.emod_lt_of_pos _ (by omega)
  have htk : v + h + 1 - t₀ = (2 * h + 1) * k₀ := by
    have := Int.emod_add_mul_ediv (v + h + 1) (2 * h + 1); rw [← ht₀, ← hk₀] at this; linarith
  have hsl : s₀ - p * ℓ₀ = v := by
    have := Int.emod_add_mul_ediv v p; rw [← hs₀] at this; rw [hℓ₀]; linarith
  have hQD : q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1))) =
      q ^ ((2 * h + 1) * heckeThD h p) := by rw [heckeTh_b2]
  -- the limit of `(x − x₀) f`
  have hF := tendsto_sub_mul_of_continuousAt (differentiableAt_heckeF_x (a := 2 * h + 1)
    (b := 2 * h + 1 + p)
    (c := 2 * h + 1) (by omega) (by omega) (by omega) hq0 hq hy hx₀).continuousAt
  -- the terms `G_t`
  set RG : ℂ := (-y) ^ t₀ * q ^ ((2 * h + 1) * zChoose2 t₀) *
    jTheta (q ^ (2 * h + 1)) (q ^ ((2 * h + 1 + p) * t₀) * x₀) /
    jTheta (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) (-1) *
    ((q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ zChoose2 (1 - k₀) *
      (x₀ / (2 * h + 1 + p : ℂ))) with hRG
  have hG1 : ∀ t ∈ range (2 * h + 1).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) t)
      (𝓝[≠] x₀) (𝓝 (if t = t₀.toNat then RG else 0)) := fun t ht ↦ by
    have htn : (t : ℤ) < 2 * h + 1 := by have := mem_range.mp ht; omega
    split_ifs with h1
    · have ht' : (t : ℤ) = t₀ := by omega
      rw [ht']
      refine tendsto_heckeGT_pole_I hq0 hq hh hp hx₀ hy ?_
      rw [heckeArgI_eq hq0 hy hc, hQD, ← zpow_mul, htk]; ring_nf
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeGT_I hq0 hq hh hp hx₀ hy fun k hk ↦ h1 ?_).continuousAt
      rw [heckeArgI_eq hq0 hy hc, hQD] at hk
      have := heckeTh_emod (Int.natCast_nonneg t) htn
        (heckeTh_zpow_eq hq0 hq hh hp hk)
      omega
  have hG2 : ∀ t ∈ range (2 * h + 1).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q (-1) t)
      (𝓝[≠] x₀) (𝓝 0) := fun t _ ↦
    tendsto_sub_mul_of_continuousAt (differentiableAt_heckeGT_II hq0 hq hh hp hx₀ hy
      fun k hk ↦ hII (heckeGArg_pole_II hq0 hx₀ hy hk)).continuousAt
  -- the terms `T_{r,s}`
  set RT : ℤ → ℂ := fun r ↦ (q ^ (heckeThD h p * r + heckeThE h p) *
    ((-y) ^ (2 * h + 1 + p) / (-x₀) ^ (2 * h + 1))) ^ (-ℓ₀) * heckeThM h p x₀ y q r s₀ *
    heckeThJ1 h p x₀ y q r s₀ *
    -(x₀ / (2 * h + 1 + p : ℂ)) with hRT
  have hT : ∀ r ∈ range p.toNat, ∀ s ∈ range p.toNat,
      Tendsto (fun x ↦ (x - x₀) * heckeThetaT h p x y q r s) (𝓝[≠] x₀)
        (𝓝 (if s = s₀.toNat then RT r else 0)) := fun r _ s hs ↦ by
    have hsp : (s : ℤ) < p := by have := mem_range.mp hs; omega
    have h3 : jTheta (q ^ (p * heckeThD h p)) (q ^ (heckeThD h p * r + heckeThE h p) *
        ((-y) ^ (2 * h + 1 + p) / (-x₀) ^ (2 * h + 1))) ≠ 0 := fun h0 ↦
      hII (heckeThJ3_pole hq0 hq hh hp hx₀ hy r h0)
    split_ifs with h1
    · have hs' : (s : ℤ) = s₀ := by omega
      rw [hs']
      refine tendsto_heckeThetaT_pole_I hq0 hq hh hp hx₀ hy ?_ h3
      exact heckeJ4_at_pole hq0 hy (by rw [hsl]; exact hc)
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeThetaT hq0 hq hh hp hx₀ hy h3 fun h0 ↦ h1 ?_).continuousAt
      obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
        (div_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr hx₀))
          (zpow_ne_zero _ (neg_ne_zero.mpr hy))))).mp h0
      rw [heckeJ4_eq hq0 hy hc] at hk
      have h2 := heckeTh_zpow_eq hq0 hq hh hp hk
      have := heckeTh_emod (m := v) (c := p) (k := -k) (Int.natCast_nonneg s) hsp (by linarith)
      omega
  have hlim := (hF.sub ((tendsto_finsetSum _ hG1).add (tendsto_finsetSum _ hG2))).sub
    ((tendsto_finsetSum _ fun r hr ↦ tendsto_finsetSum _ (hT r hr)).div_const
      (heckeJbar h p q))
  refine (hlim.congr fun x ↦ (heckeDiff_mul x₀ x).symm).trans (le_of_eq ?_)
  have ht₀m : t₀.toNat ∈ range (2 * h + 1).toNat := mem_range.mpr (by omega)
  have hs₀m : s₀.toNat ∈ range p.toNat := mem_range.mpr (by omega)
  simp only [sum_ite_eq', ht₀m, hs₀m, ite_true, sum_const_zero]
  have hres := heckeRes_I hq0 hq hh hp hx₀ hy (s₀ := s₀) (ℓ₀ := ℓ₀) (t₀ := t₀) (k₀ := k₀)
    (by linarith) (by rw [hsl]; exact hc)
  congr 1
  simp only [hRT]
  rw [← sum_mul, hres, hRG, heckeJbar, hQD]
  ring

/-- `(x − x₀)W(x) → 0` at a pole `x₀` of type II that is not of type I. -/
theorem tendsto_heckeDiff_pole_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hI : x₀ ∉ heckePoleI h p y q)
    (hII : x₀ ∈ heckePoleII h p y q) :
    Tendsto (fun x ↦ (x - x₀) * heckeDiff h p x y q) (𝓝[≠] x₀) (𝓝 0) := by
  obtain ⟨v, hc⟩ := hII
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
  obtain ⟨hP0, hP⟩ := heckeTh_P hq0 hq hh hp
  have hn : (0 : ℤ) < 2 * h + 1 := by omega
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = (v + h + 1) % (2 * h + 1) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (v + h + 1) / (2 * h + 1) := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = v % p := ⟨_, rfl⟩
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀, ℓ₀ = -(v / p) := ⟨_, rfl⟩
  have ht₀0 : 0 ≤ t₀ := ht₀ ▸ Int.emod_nonneg _ hn.ne'
  have ht₀n : t₀ < 2 * h + 1 := ht₀ ▸ Int.emod_lt_of_pos _ hn
  have hr₀0 : 0 ≤ r₀ := hr₀ ▸ Int.emod_nonneg _ (by omega)
  have hr₀p : r₀ < p := hr₀ ▸ Int.emod_lt_of_pos _ (by omega)
  have htk : v + h + 1 - t₀ = (2 * h + 1) * k₀ := by
    have := Int.emod_add_mul_ediv (v + h + 1) (2 * h + 1); rw [← ht₀, ← hk₀] at this; linarith
  have hrl : r₀ - p * ℓ₀ = v := by
    have := Int.emod_add_mul_ediv v p; rw [← hr₀] at this; rw [hℓ₀]; linarith
  have hQD : q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1))) =
      q ^ ((2 * h + 1) * heckeThD h p) := by rw [heckeTh_b2]
  have hF := tendsto_sub_mul_of_continuousAt (differentiableAt_heckeF_x (a := 2 * h + 1)
    (b := 2 * h + 1 + p) (c := 2 * h + 1) (by omega) (by omega) (by omega) hq0 hq hy
      hx₀).continuousAt
  have hG1 : ∀ t ∈ range (2 * h + 1).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) t) (𝓝[≠] x₀) (𝓝 0) :=
    fun t _ ↦ tendsto_sub_mul_of_continuousAt (differentiableAt_heckeGT_I hq0 hq hh hp hx₀ hy
      fun k hk ↦ hI (heckeGArg_pole_I hq0 hx₀ hy hk)).continuousAt
  set RG : ℂ := (-x₀) ^ t₀ * q ^ ((2 * h + 1) * zChoose2 t₀) *
    jTheta (q ^ (2 * h + 1)) (q ^ ((2 * h + 1 + p) * t₀) * y) /
    jTheta (q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) (-1) *
    ((q ^ ((2 * h + 1) * ((2 * h + 1 + p) ^ 2 - (2 * h + 1) * (2 * h + 1)))) ^ zChoose2 (1 - k₀) *
      -(x₀ / (2 * h + 1 : ℂ))) with hRG
  have hG2 : ∀ t ∈ range (2 * h + 1).toNat, Tendsto (fun x ↦ (x - x₀) *
      heckeGT (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) y x q (-1) t)
      (𝓝[≠] x₀) (𝓝 (if t = t₀.toNat then RG else 0)) := fun t ht ↦ by
    have htn : (t : ℤ) < 2 * h + 1 := by have := mem_range.mp ht; omega
    split_ifs with h1
    · have ht' : (t : ℤ) = t₀ := by omega
      rw [ht']
      refine tendsto_heckeGT_pole_II hq0 hq hh hp hx₀ hy ?_
      rw [heckeArgII_eq hq0 hy hc, hQD, ← zpow_mul, htk]; ring_nf
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeGT_II hq0 hq hh hp hx₀ hy fun k hk ↦ h1 ?_).continuousAt
      rw [heckeArgII_eq hq0 hy hc, hQD] at hk
      have := heckeTh_emod (Int.natCast_nonneg t) htn
        (heckeTh_zpow_eq hq0 hq hh hp hk)
      omega
  set RT : ℤ → ℂ := fun s ↦ (q ^ (heckeThD h p * s + heckeThE h p) *
    ((-x₀) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))) ^ (-ℓ₀) * heckeThM h p x₀ y q r₀ s *
    heckeThJ1 h p x₀ y q r₀ s * (x₀ / (2 * h + 1 : ℂ)) with hRT
  have hT : ∀ r ∈ range p.toNat, ∀ s ∈ range p.toNat,
      Tendsto (fun x ↦ (x - x₀) * heckeThetaT h p x y q r s) (𝓝[≠] x₀)
        (𝓝 (if r = r₀.toNat then RT s else 0)) := fun r hr s _ ↦ by
    have hrp : (r : ℤ) < p := by have := mem_range.mp hr; omega
    have h4 : jTheta (q ^ (p * heckeThD h p)) (q ^ (heckeThD h p * s + heckeThE h p) *
        ((-x₀) ^ (2 * h + 1 + p) / (-y) ^ (2 * h + 1))) ≠ 0 := fun h0 ↦
      hI (heckeThJ4_pole hq0 hq hh hp hx₀ hy s h0)
    split_ifs with h1
    · have hr' : (r : ℤ) = r₀ := by omega
      rw [hr']
      refine tendsto_heckeThetaT_pole_II hq0 hq hh hp hx₀ hy ?_ h4
      exact heckeJ3_at_pole hq0 hx₀ hy (by rw [hrl]; exact hc)
    · refine tendsto_sub_mul_of_continuousAt
        (differentiableAt_heckeThetaT hq0 hq hh hp hx₀ hy (fun h0 ↦ h1 ?_) h4).continuousAt
      obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hP0 hP (mul_ne_zero (zpow_ne_zero _ hq0)
        (div_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr hy))
          (zpow_ne_zero _ (neg_ne_zero.mpr hx₀))))).mp h0
      rw [heckeJ3_eq hq0 hy hc] at hk
      have h2 := heckeTh_zpow_eq hq0 hq hh hp hk
      have := heckeTh_emod (m := v) (c := p) (k := -k) (Int.natCast_nonneg r) hrp (by linarith)
      omega
  have hlim := (hF.sub ((tendsto_finsetSum _ hG1).add (tendsto_finsetSum _ hG2))).sub
    ((tendsto_finsetSum _ fun r hr ↦ tendsto_finsetSum _ (hT r hr)).div_const
      (heckeJbar h p q))
  refine (hlim.congr fun x ↦ (heckeDiff_mul x₀ x).symm).trans (le_of_eq ?_)
  have ht₀m : t₀.toNat ∈ range (2 * h + 1).toNat := mem_range.mpr (by omega)
  have hr₀m : r₀.toNat ∈ range p.toNat := mem_range.mpr (by omega)
  rw [sum_comm]
  simp only [sum_ite_eq', ht₀m, hr₀m, ite_true, sum_const_zero]
  have hres := heckeRes_II hq0 hq hh hp hx₀ hy (r₀ := r₀) (ℓ₀ := ℓ₀) (t₀ := t₀) (k₀ := k₀)
    (by linarith) (by rw [hrl]; exact hc)
  congr 1
  simp only [hRT]
  rw [← sum_mul, hres, hRG, heckeJbar, hQD]
  ring

/-- `W` is holomorphic off the poles. -/
theorem differentiableAt_heckeDiff (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) (hI : x₀ ∉ heckePoleI h p y q)
    (hII : x₀ ∉ heckePoleII h p y q) :
    DifferentiableAt ℂ (fun x ↦ heckeDiff h p x y q) x₀ := by
  unfold heckeDiff heckeG heckeTheta
  refine ((differentiableAt_heckeF_x (a := 2 * h + 1) (b := 2 * h + 1 + p) (c := 2 * h + 1)
    (by omega) (by omega) (by omega) hq0 hq hy hx₀).fun_sub
    ((DifferentiableAt.fun_sum fun t _ ↦ ?_).fun_add
      (DifferentiableAt.fun_sum fun t _ ↦ ?_))).fun_sub
    ((DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_).div_const _)
  · exact differentiableAt_heckeGT_I hq0 hq hh hp hx₀ hy fun k hk ↦
      hI (heckeGArg_pole_I hq0 hx₀ hy hk)
  · exact differentiableAt_heckeGT_II hq0 hq hh hp hx₀ hy fun k hk ↦
      hII (heckeGArg_pole_II hq0 hx₀ hy hk)
  · exact differentiableAt_heckeThetaT hq0 hq hh hp hx₀ hy
      (fun h0 ↦ hII (heckeThJ3_pole hq0 hq hh hp hx₀ hy r h0))
      (fun h0 ↦ hI (heckeThJ4_pole hq0 hq hh hp hx₀ hy s h0))

/-- The functional equation `W(q^D x) = K·W(x)` off the poles. -/
theorem heckeDiff_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hI : x ∉ heckePoleI h p y q) (hII : x ∉ heckePoleII h p y q) :
    heckeDiff h p (q ^ heckeThD h p * x) y q =
      heckeK (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q * heckeDiff h p x y q := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  obtain ⟨hQ0, hQ⟩ := heckeTh_Q hq0 hq hh hp
  have hD := ht_D_pos hh hp
  have hF := heckeF_fe_x_K (a := 2 * h + 1) (b := 2 * h + 1 + p) (c := 2 * h + 1) (by omega)
    (by omega) (by omega) hq0 hq hx hy
  have hG := heckeG_fe_x (a := 2 * h + 1) (b := 2 * h + 1 + p) (c := 2 * h + 1) (by omega)
    (by omega) (by omega) (by rw [heckeTh_b2]; exact hD) hq0 hq hx hy
    (neg_ne_zero.mpr one_ne_zero) (fun k ↦ neg_one_ne_zpow h2 hQ k)
    (neg_ne_zero.mpr one_ne_zero) (fun k ↦ neg_one_ne_zpow h2 hQ k)
    (fun t k hk ↦ hI (heckeGArg_pole_I hq0 hx hy hk))
    (fun t k hk ↦ hII (heckeGArg_pole_II hq0 hx hy hk))
  rw [heckeTh_b2] at hF hG
  have hT := heckeTheta_shift_x hq0 hq hh hp hx hy
  rw [← heckeK_eq_thetaK hq0 hx hy] at hT
  unfold heckeDiff
  rw [hF, hG, hT]
  ring

lemma heckePoleI_subset (hq0 : q ≠ 0) (hy : y ≠ 0) :
    heckePoleI h p y q ⊆ {x : ℂ | ∃ k : ℤ, q ^ heckeThE h p / (-y) ^ (2 * h + 1) *
      ((-1) * x) ^ (2 * h + 1 + p) = (q ^ heckeThD h p) ^ k} := fun x ⟨v, hv⟩ ↦ by
  refine ⟨-v, ?_⟩
  rw [neg_one_mul, hv]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp (neg_ne_zero.mpr hy)
  rw [hη]
  ht_mono

lemma heckePoleII_subset (hq0 : q ≠ 0) (hy : y ≠ 0) :
    heckePoleII h p y q ⊆ {x : ℂ | ∃ k : ℤ, q ^ (-heckeThE h p) / (-y) ^ (2 * h + 1 + p) *
      ((-1) * x) ^ (2 * h + 1) = (q ^ heckeThD h p) ^ k} := fun x ⟨v, hv⟩ ↦ by
  refine ⟨v, ?_⟩
  rw [neg_one_mul, hv]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨η, hη⟩ := ht_exists_exp (neg_ne_zero.mpr hy)
  rw [hη]
  ht_mono

lemma heckeK_eq_pow (h p : ℤ) (hh : 0 ≤ h) (x y q : ℂ) :
    heckeK (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q =
      q ^ ((2 * h + 1) * zChoose2 (2 * h + 1 + p + 1) - (2 * h + 1) * zChoose2 (2 * h + 1 + 1)) *
        (-1) ^ (2 * h + 1).toNat / (-y) ^ (2 * h + 1 + p) * x ^ (2 * h + 1).toNat := by
  unfold heckeK
  rw [show (2 * h + 1 : ℤ) = ((2 * h + 1).toNat : ℤ) by omega, zpow_natCast, neg_pow]
  simp only [Int.toNat_natCast]
  ring

/-- **Hickerson–Mortenson, Theorem 0.3** for odd `n = 2h + 1`, generic `y`: if no `x` is a
pole of both types, then `f_{n,n+p,n}(x, y, q) = g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}/J̄_{0,nD}`
off the poles. -/
theorem heckeDiff_eq_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p) (hy : y ≠ 0)
    (hdisj : ∀ x, x ∈ heckePoleI h p y q → x ∉ heckePoleII h p y q) (hx : x ≠ 0)
    (hI : x ∉ heckePoleI h p y q) (hII : x ∉ heckePoleII h p y q) : heckeDiff h p x y q = 0 := by
  have hD := ht_D_pos hh hp
  have hQD : ‖q ^ heckeThD h p‖ < 1 := heckeNorm_zpow_lt_one hq hD
  have hQD0 : q ^ heckeThD h p ≠ 0 := zpow_ne_zero _ hq0
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hc1 : q ^ heckeThE h p / (-y) ^ (2 * h + 1) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  have hc2 : q ^ (-heckeThE h p) / (-y) ^ (2 * h + 1 + p) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hY)
  refine eq_zero_of_mul_pow_dilation_of_removable (Q := q ^ heckeThD h p)
    (κ := q ^ ((2 * h + 1) * zChoose2 (2 * h + 1 + p + 1) -
      (2 * h + 1) * zChoose2 (2 * h + 1 + 1)) *
      (-1) ^ (2 * h + 1).toNat / (-y) ^ (2 * h + 1 + p)) hQD0 hQD
    (n := (2 * h + 1).toNat) (by omega) (W := fun x ↦ heckeDiff h p x y q)
    (S := heckePoleI h p y q ∪ heckePoleII h p y q) ?_ ?_ ?_ ?_ ?_ hx
    (by simp only [Set.mem_union, not_or]; exact ⟨hI, hII⟩)
  · exact ((countable_setOf_pow_eq_zpow _ hm1 hc1 (by omega)).mono
      (heckePoleI_subset hq0 hy)).union
      ((countable_setOf_pow_eq_zpow _ hm1 hc2 (by omega)).mono (heckePoleII_subset hq0 hy))
  · intro x₁ hx₁
    filter_upwards [eventually_notMem_setOf_pow_eq_zpow hQD0 hQD hm1 hc1 (N := 2 * h + 1 + p)
      (by omega) hx₁, eventually_notMem_setOf_pow_eq_zpow hQD0 hQD hm1 hc2 (N := 2 * h + 1)
      (by omega) hx₁] with z h1 h2
    simp only [Set.mem_union, not_or]
    exact ⟨fun h ↦ h1 (heckePoleI_subset hq0 hy h), fun h ↦ h2 (heckePoleII_subset hq0 hy h)⟩
  · intro x₀ hx₀ hS
    simp only [Set.mem_union, not_or] at hS
    exact differentiableAt_heckeDiff hq0 hq hh hp hy hx₀ hS.1 hS.2
  · intro x₀ hS hx₀
    rcases hS with hS | hS
    · exact tendsto_heckeDiff_pole_I hq0 hq hh hp hy hx₀ hS (hdisj x₀ hS)
    · exact tendsto_heckeDiff_pole_II hq0 hq hh hp hy hx₀ (fun h ↦ hdisj x₀ h hS) hS
  · intro x₀ hx₀ hS _
    simp only [Set.mem_union, not_or] at hS
    rw [heckeDiff_shift_x hq0 hq hh hp hx₀ hy hS.1 hS.2, heckeK_eq_pow h p hh]

/-- **Hickerson–Mortenson, Theorem 0.3** (odd `n`), as an identity. -/
theorem heckeF_eq_heckeG_add_theta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hy : y ≠ 0) (hdisj : ∀ x, x ∈ heckePoleI h p y q → x ∉ heckePoleII h p y q) (hx : x ≠ 0)
    (hI : x ∉ heckePoleI h p y q) (hII : x ∉ heckePoleII h p y q) :
    heckeF (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q =
      heckeG (2 * h + 1) (2 * h + 1 + p) (2 * h + 1) x y q (-1) (-1) +
        heckeTheta h p x y q / jTheta (q ^ ((2 * h + 1) * heckeThD h p)) (-1) := by
  have := heckeDiff_eq_zero hq0 hq hh hp hy hdisj hx hI hII
  unfold heckeDiff heckeJbar at this
  rw [heckeTh_b2] at this
  linear_combination this

end

end QSeries.AppellLerch
