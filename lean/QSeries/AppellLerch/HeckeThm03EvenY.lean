module

public import QSeries.AppellLerch.HeckeThm03Even
public import QSeries.AppellLerch.HeckeThm03Y
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Hickerson–Mortenson's Theorem 0.3 for even `n` without genericity in `y`

`heckeEvF_eq_heckeG_add_theta` (`HeckeThm03Even.lean`) needs a `y` for which no `x` is a pole of
both types. As in `HeckeThm03Y.lean` (odd `n`) that hypothesis is removed: for fixed `x`, all
three terms are continuous in `y` at every `y₀` with `x` off the poles, and the excluded `y` form
a countable set. So for `n = 2h` (`h ≥ 1`), `p ≥ 1`, `0 < ‖q‖ < 1`, `x, y ≠ 0` and `x` not a pole
of either type (`heckeEvF_eq_heckeG_add_theta_of_notMem`):

`f_{n,n+p,n}(x, y, q) = g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}(x, y, q)/J̄_{0,np(2n+p)}`,

with `θ_{n,p}` the even-`n` theta part `heckeEvTheta` (half-integral `r*, s*`, `HeckeThetaEven`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex Filter Topology

noncomputable section

variable {h p : ℤ} {x y q : ℂ}

/-! ### Continuity in `y` -/

theorem differentiableAt_heckeEvGT_I_y (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxS : x ∉ heckeEvPoleI h p y q) (t : ℤ) :
    DifferentiableAt ℂ (fun y ↦ heckeGT (2 * h) (2 * h + p) (2 * h) x y q (-1) t)
      y := by
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  have dY : ∀ m : ℤ, DifferentiableAt ℂ (fun y : ℂ ↦ (-y) ^ m) y := fun m ↦
    (differentiableAt_zpow.mpr (Or.inl (neg_ne_zero.mpr hy))).comp y differentiableAt_id.neg
  unfold heckeGT appellLerch
  refine ((((dY _).mul_const _).mul_const _)).mul (DifferentiableAt.div_const ?_ _)
  refine differentiableAt_alSum_comp hQ0 hQ (by norm_num) ?_
    (heckeGArg_ne_zero hq0 hx hy t) fun k hk ↦ hxS (heckeEvGArg_pole_I hq0 hx hy hk)
  unfold heckeGArg
  exact ((differentiableAt_const _).mul (dY _)).div_const _

theorem differentiableAt_heckeEvGT_II_y (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxS : x ∉ heckeEvPoleII h p y q) (t : ℤ) :
    DifferentiableAt ℂ (fun y ↦ heckeGT (2 * h) (2 * h + p) (2 * h) y x q (-1) t)
      y := by
  obtain ⟨hQ0, hQ⟩ := heckeEvTh_Q hq0 hq hh hp
  have hqn : ‖q ^ (2 * h)‖ < 1 := heckeNorm_zpow_lt_one hq (by omega)
  have dY : ∀ m : ℤ, DifferentiableAt ℂ (fun y : ℂ ↦ (-y) ^ m) y := fun m ↦
    (differentiableAt_zpow.mpr (Or.inl (neg_ne_zero.mpr hy))).comp y differentiableAt_id.neg
  unfold heckeGT appellLerch
  refine ((differentiableAt_const _).mul ?_).mul (DifferentiableAt.div_const ?_ _)
  · exact (differentiableAt_jTheta hqn (mul_ne_zero (zpow_ne_zero _ hq0) hy)).comp y
      ((differentiableAt_const _).mul differentiableAt_id)
  · refine differentiableAt_alSum_comp hQ0 hQ (by norm_num) ?_
      (heckeGArg_ne_zero hq0 hy hx t) fun k hk ↦ hxS (heckeEvGArg_pole_II hq0 hx hy hk)
    unfold heckeGArg
    exact (differentiableAt_const _).div (dY _) (zpow_ne_zero _ (neg_ne_zero.mpr hy))

theorem differentiableAt_heckeEvThetaT_y (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hI : x ∉ heckeEvPoleI h p y q) (hII : x ∉ heckeEvPoleII h p y q)
    (r s : ℤ) : DifferentiableAt ℂ (fun y ↦ heckeEvThetaT h p x y q r s) y := by
  obtain ⟨hP0, hP⟩ := heckeEvTh_P hq0 hq hh hp
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hn1 : ‖q ^ ((2 * h) * p ^ 2)‖ < 1 := heckeNorm_zpow_lt_one hq (by nlinarith)
  have dY : ∀ m : ℤ, DifferentiableAt ℂ (fun y : ℂ ↦ (-y) ^ m) y := fun m ↦
    (differentiableAt_zpow.mpr (Or.inl hY)).comp y differentiableAt_id.neg
  have dJ : ∀ {Pq : ℂ} {f : ℂ → ℂ}, ‖Pq‖ < 1 → DifferentiableAt ℂ f y → f y ≠ 0 →
      DifferentiableAt ℂ (fun y ↦ jTheta Pq (f y)) y := fun hP hf hf0 ↦
    (differentiableAt_jTheta hP hf0).comp y hf
  have h3 := fun h0 ↦ hII (heckeEvThJ3_pole hq0 hq hh hp hx hy r h0)
  have h4 := fun h0 ↦ hI (heckeEvThJ4_pole hq0 hq hh hp hx hy s h0)
  unfold heckeEvThetaT
  refine DifferentiableAt.div ?_ ((dJ hP ?_ ?_).mul (dJ hP ?_ ?_)) (mul_ne_zero h3 h4)
  · refine (((((differentiableAt_const _).mul (dY _)).mul (differentiableAt_const _)).mul
      (dJ hn1 ?_ ?_)).mul (dJ hP ?_ ?_))
    · exact (differentiableAt_const _).mul (((differentiableAt_const _).div (dY _)
        (zpow_ne_zero _ hY)).neg)
    · exact mul_ne_zero (zpow_ne_zero _ hq0) (neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX)
        (zpow_ne_zero _ hY)))
    · exact (differentiableAt_const _).mul ((differentiableAt_const _).mul (dY _))
    · exact mul_ne_zero (zpow_ne_zero _ hq0) (mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  · exact (differentiableAt_const _).mul ((dY _).div_const _)
  · exact mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX))
  · exact (differentiableAt_const _).mul ((differentiableAt_const _).div (dY _) (zpow_ne_zero _ hY))
  · exact mul_ne_zero (zpow_ne_zero _ hq0) (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))

/-- `W = f − g − θ/J̄` is holomorphic in `y` where `x` is off the poles. -/
theorem differentiableAt_heckeEvDiff_y (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) {y₀ : ℂ} (hy₀ : y₀ ≠ 0) (hI : x ∉ heckeEvPoleI h p y₀ q)
    (hII : x ∉ heckeEvPoleII h p y₀ q) :
    DifferentiableAt ℂ (fun y ↦ heckeEvDiff h p x y q) y₀ := by
  unfold heckeEvDiff heckeG heckeEvTheta
  refine ((differentiableAt_heckeF_y (a := 2 * h) (b := 2 * h + p) (c := 2 * h)
    (by omega) (by omega) (by omega) hq0 hq hx hy₀).fun_sub
    ((DifferentiableAt.fun_sum fun t _ ↦ ?_).fun_add
      (DifferentiableAt.fun_sum fun t _ ↦ ?_))).fun_sub
    ((DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_).div_const _)
  · exact differentiableAt_heckeEvGT_I_y hq0 hq hh hp hx hy₀ hI t
  · exact differentiableAt_heckeEvGT_II_y hq0 hq hh hp hx hy₀ hII t
  · exact differentiableAt_heckeEvThetaT_y hq0 hq hh hp hx hy₀ hI hII r s

/-! ### The excluded `y` -/

/-- If some `x` is a pole of both types, then `(−y)^D ∈ q^ℤ`. -/
lemma heckeEvPole_both (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hI : x ∈ heckeEvPoleI h p y q)
    (hII : x ∈ heckeEvPoleII h p y q) : ∃ k : ℤ, 1 * ((-1) * y) ^ heckeEvThD h p = q ^ k := by
  obtain ⟨v, hv⟩ := hI
  obtain ⟨w, hw⟩ := hII
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have e1 : (-x) ^ ((2 * h + p) * (2 * h)) =
      (-y) ^ ((2 * h) * (2 * h)) *
        q ^ ((-heckeEvThE h p - heckeEvThD h p * v) * (2 * h)) := by
    rw [zpow_mul, hv, mul_zpow, ← zpow_mul, ← zpow_mul]
  have e2 : (-x) ^ ((2 * h + p) * (2 * h)) =
      (-y) ^ ((2 * h + p) * (2 * h + p)) *
        q ^ ((heckeEvThE h p + heckeEvThD h p * w) * (2 * h + p)) := by
    rw [mul_comm, zpow_mul, hw, mul_zpow, ← zpow_mul, ← zpow_mul]
  refine ⟨(-heckeEvThE h p - heckeEvThD h p * v) * (2 * h) -
    (heckeEvThE h p + heckeEvThD h p * w) * (2 * h + p), ?_⟩
  have hDe : ((-1) * y) ^ heckeEvThD h p =
      (-y) ^ ((2 * h + p) * (2 * h + p)) / (-y) ^ ((2 * h) * (2 * h)) := by
    rw [neg_one_mul, ← zpow_sub₀ hY]; congr 1; unfold heckeEvThD; ring
  rw [one_mul, hDe, zpow_sub₀ hq0]
  have := e1.symm.trans e2
  rw [div_eq_div_iff (zpow_ne_zero _ hY) (zpow_ne_zero _ hq0)]
  linear_combination -this

lemma heckeEvPoleI_mem_y (hq0 : q ≠ 0) (hx : x ≠ 0) (hI : x ∈ heckeEvPoleI h p y q) :
    ∃ k : ℤ, q ^ (-heckeEvThE h p) / (-x) ^ (2 * h + p) * ((-1) * y) ^ (2 * h) =
      (q ^ heckeEvThD h p) ^ k := by
  obtain ⟨v, hv⟩ := hI
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  refine ⟨v, ?_⟩
  rw [neg_one_mul]
  have hq' : q ^ (-heckeEvThE h p - heckeEvThD h p * v) ≠ 0 := zpow_ne_zero _ hq0
  have : (-y) ^ (2 * h) = (-x) ^ (2 * h + p) / q ^ (-heckeEvThE h p - heckeEvThD h p * v) := by
    rw [hv, mul_div_cancel_right₀ _ hq']
  rw [this]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  rw [hξ]
  hte_mono

lemma heckeEvPoleII_mem_y (hq0 : q ≠ 0) (hx : x ≠ 0) (hII : x ∈ heckeEvPoleII h p y q) :
    ∃ k : ℤ, q ^ heckeEvThE h p / (-x) ^ (2 * h) * ((-1) * y) ^ (2 * h + p) =
      (q ^ heckeEvThD h p) ^ k := by
  obtain ⟨v, hv⟩ := hII
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  refine ⟨-v, ?_⟩
  rw [neg_one_mul]
  have hq' : q ^ (heckeEvThE h p + heckeEvThD h p * v) ≠ 0 := zpow_ne_zero _ hq0
  have : (-y) ^ (2 * h + p) = (-x) ^ (2 * h) / q ^ (heckeEvThE h p + heckeEvThD h p * v) := by
    rw [hv, mul_div_cancel_right₀ _ hq']
  rw [this]
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  rw [hξ]
  hte_mono

/-- **Hickerson–Mortenson, Theorem 0.3** for even `n = 2h`: `W(x, y) = 0` for `x, y ≠ 0`
with `x` not a pole of type I or II. -/
theorem heckeEvDiff_eq_zero_of_notMem (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (hI : x ∉ heckeEvPoleI h p y q) (hII : x ∉ heckeEvPoleII h p y q) :
    heckeEvDiff h p x y q = 0 := by
  have hD := hte_D_pos hh hp
  have hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  set S : Set ℂ := {0} ∪ {y | ∃ k : ℤ, 1 * ((-1) * y) ^ heckeEvThD h p = q ^ k} ∪
    {y | ∃ k : ℤ, q ^ (-heckeEvThE h p) / (-x) ^ (2 * h + p) * ((-1) * y) ^ (2 * h) =
      (q ^ heckeEvThD h p) ^ k} ∪
    {y | ∃ k : ℤ, q ^ heckeEvThE h p / (-x) ^ (2 * h) * ((-1) * y) ^ (2 * h + p) =
      (q ^ heckeEvThD h p) ^ k} with hS
  have hSc : S.Countable :=
    ((Set.countable_singleton 0).union (countable_setOf_pow_eq_zpow q hm1 one_ne_zero
      (by omega))).union (countable_setOf_pow_eq_zpow _ hm1 (div_ne_zero (zpow_ne_zero _ hq0)
        (zpow_ne_zero _ hX)) (by omega)) |>.union (countable_setOf_pow_eq_zpow _ hm1
        (div_ne_zero (zpow_ne_zero _ hq0) (zpow_ne_zero _ hX)) (by omega))
  refine eq_of_continuousAt_of_eq_off_countable (f := fun y ↦ heckeEvDiff h p x y q)
    (g := fun _ ↦ 0) hSc (differentiableAt_heckeEvDiff_y hq0 hq hh hp hx hy hI hII).continuousAt
    continuousAt_const fun y' hy' ↦ ?_
  simp only [hS, Set.mem_union, Set.mem_singleton_iff, not_or] at hy'
  obtain ⟨⟨⟨hy0, hboth⟩, hI'⟩, hII'⟩ := hy'
  refine heckeEvDiff_eq_zero hq0 hq hh hp hy0 (fun x' h1 h2 ↦ ?_) hx
    (fun h1 ↦ hI' (heckeEvPoleI_mem_y hq0 hx h1)) (fun h1 ↦ hII' (heckeEvPoleII_mem_y hq0 hx h1))
  have hx' : x' ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := h1
    simp only [neg_zero, zero_zpow _ (show (2 * h + p : ℤ) ≠ 0 by omega)] at hv
    exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr hy0)) (zpow_ne_zero _ hq0) hv.symm
  exact hboth (heckeEvPole_both hq0 hx' hy0 h1 h2)

/-- **Hickerson–Mortenson, Theorem 0.3** for even `n = 2h`, `p ≥ 1`:
`f_{n,n+p,n}(x, y, q) = g_{n,n+p,n}(x, y, q, −1, −1) + θ_{n,p}(x, y, q)/J̄_{0,np(2n+p)}` for
`x, y ≠ 0` with `x` not a pole of type I or II. -/
theorem heckeEvF_eq_heckeG_add_theta_of_notMem (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h)
    (hp : 1 ≤ p) (hx : x ≠ 0) (hy : y ≠ 0) (hI : x ∉ heckeEvPoleI h p y q)
    (hII : x ∉ heckeEvPoleII h p y q) :
    heckeF (2 * h) (2 * h + p) (2 * h) x y q =
      heckeG (2 * h) (2 * h + p) (2 * h) x y q (-1) (-1) +
        heckeEvTheta h p x y q / jTheta (q ^ ((2 * h) * heckeEvThD h p)) (-1) := by
  have := heckeEvDiff_eq_zero_of_notMem hq0 hq hh hp hx hy hI hII
  unfold heckeEvDiff heckeEvJbar at this
  rw [heckeEvTh_b2] at this
  linear_combination this

/-- **Hickerson–Mortenson, Theorem 0.3** for `n = 2`, `p ≥ 1` (the case `h = 1` of
`heckeEvF_eq_heckeG_add_theta_of_notMem`): `f_{2,2+p,2}(x, y, q) = g_{2,2+p,2}(x, y, q, −1, −1) +
θ_{2,p}(x, y, q)/J̄_{0,2p(4+p)}` for `x, y ≠ 0` with `x` not a pole of type I or II. -/
theorem heckeF_two_eq_heckeG_add_theta (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (hI : x ∉ heckeEvPoleI 1 p y q) (hII : x ∉ heckeEvPoleII 1 p y q) :
    heckeF 2 (2 + p) 2 x y q = heckeG 2 (2 + p) 2 x y q (-1) (-1) +
      heckeEvTheta 1 p x y q / jTheta (q ^ (2 * (p * (4 + p)))) (-1) := by
  have := heckeEvF_eq_heckeG_add_theta_of_notMem hq0 hq le_rfl hp hx hy hI hII
  simp only [heckeEvThD, mul_one] at this
  rw [show (2 : ℤ) * 2 = 4 by norm_num] at this
  exact this

end

end QSeries.AppellLerch
