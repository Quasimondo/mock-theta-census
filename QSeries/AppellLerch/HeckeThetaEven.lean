module

public import QSeries.AppellLerch.HeckeTheta
import Mathlib.Tactic

/-!
# The theta part `θ_{n,p}(x, y, q)` of Hickerson–Mortenson's Theorem 0.3 for even `n`

For `n = 2h` even (`h ≥ 1`), `p ≥ 1`, `b = n + p`, `D = p(2n + p)`, Hickerson and Mortenson
(*Hecke-type double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014),
Theorem 0.3) define `θ_{n,p}(x, y, q) = Σ_{r*,s*} T_{r*,s*}` with `r*, s*` running over
`{1/2, …, p − 1/2}` when `n` is even. Writing `r* = r + 1/2`, `s* = s + 1/2` with
`r, s ∈ {0, …, p − 1}` all exponents become integers:

`T_{r,s} = q^{n·C(R) + b·RS + n·C(S)} (−x)^R (−y)^S J³_{pD} j(−q^{np(s−r)}xⁿ/yⁿ; q^{np²})
  j(q^{D(r+s)+2E}x^p y^p; q^{pD})
  / (j(q^{Dr+E}(−y)^b/(−x)ⁿ; q^{pD}) j(q^{Ds+E}(−x)^b/(−y)ⁿ; q^{pD}))`,

`R = r* − (n−1)/2 = r − h + 1`, `S = s* + (n+1)/2 = s + h + 1`, `C(k) = k(k−1)/2`,
`E = D/2 + p(n + p)/2 = 3ph + p²` (`heckeEvThetaT`, defined for all `r, s ∈ ℤ`, written with
`(−x)`, `(−y)`; `heckeEvTheta`). This is the even analogue of `heckeTheta` (`HeckeTheta.lean`).
For `0 < ‖q‖ < 1`, `x, y ≠ 0`:

* `heckeEvThetaT_add_left`, `heckeEvThetaT_add_right`: `T_{r+p,s} = T_{r,s} = T_{r,s+p}`;
* `heckeEvThetaT_shift_x`: `T_{r,s}(q^D x) = κ·T_{r−n,s+n}(x)`,
  `κ = q^{n(np + p(p+1)/2)}(−x)ⁿ(−y)^{−b}`;
* `heckeEvTheta_shift_x`: **H–M Lemma 5.9** for even `n`, `θ_{n,p}(q^D x, y, q) = κ·θ_{n,p}`,
  the multiplier of `f_{n,b,n}` (`heckeK`, `heckeEvK_eq_thetaK`).

Monomial identities are checked by writing `q = e^τ`, `−x = e^ξ`, `−y = e^η` (`hte_mono`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex

noncomputable section

/-- `D = p(2n + p)` for `n = 2h`. -/
def heckeEvThD (h p : ℤ) : ℤ := p * (2 * (2 * h) + p)

/-- `E = D/2 + p(n + p)/2 = 3ph + p²` for `n = 2h`. -/
def heckeEvThE (h p : ℤ) : ℤ := 3 * p * h + p ^ 2

/-- The term `T_{r,s}` of `θ_{n,p}`, `n = 2h`. -/
def heckeEvThetaT (h p : ℤ) (x y q : ℂ) (r s : ℤ) : ℂ :=
  q ^ ((2 * h) * zChoose2 (r - h + 1) + (2 * h + p) * ((r - h + 1) * (s + h + 1)) +
      (2 * h) * zChoose2 (s + h + 1)) * (-x) ^ (r - h + 1) * (-y) ^ (s + h + 1) *
    qPochhammerInf (q ^ (p * heckeEvThD h p)) (q ^ (p * heckeEvThD h p)) ^ 3 *
    jTheta (q ^ ((2 * h) * p ^ 2))
      (q ^ ((2 * h) * p * (s - r)) * (-((-x) ^ (2 * h) / (-y) ^ (2 * h)))) *
    jTheta (q ^ (p * heckeEvThD h p))
      (q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((-x) ^ p * (-y) ^ p)) /
    (jTheta (q ^ (p * heckeEvThD h p))
        (q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))) *
      jTheta (q ^ (p * heckeEvThD h p))
        (q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h))))

/-- Hickerson–Mortenson's `θ_{n,p}(x, y, q) = Σ_{r,s=0}^{p−1} T_{r,s}`, `n = 2h`. -/
def heckeEvTheta (h p : ℤ) (x y q : ℂ) : ℂ :=
  ∑ r ∈ range p.toNat, ∑ s ∈ range p.toNat, heckeEvThetaT h p x y q r s

/-- The multiplier `κ = q^{n(np + p(p+1)/2)}(−x)ⁿ(−y)^{−(n+p)}` of `θ_{n,p}`. -/
def heckeEvThetaK (h p : ℤ) (x y q : ℂ) : ℂ :=
  q ^ ((2 * h) * ((2 * h) * p + zChoose2 (p + 1))) * (-x) ^ (2 * h) *
    (-y) ^ (-(2 * h + p))

/-- Normalises an identity between signed monomials `±∏ exp(·)^(·)` and compares exponents. -/
macro "hte_mono" : tactic => `(tactic| (
  simp only [div_eq_mul_inv, mul_inv, inv_neg, mul_zpow, inv_zpow', neg_mul, mul_neg, neg_neg,
    ← exp_neg, ← exp_int_mul, inv_one, one_mul, mul_one, mul_assoc, ht_exp_mul_exp_mul,
    ← exp_add, heckeEvThD, heckeEvThE]
  try rw [neg_inj]
  congr 1
  push_cast [ht_zc2_cast]
  ring))

/-- The normalisation step of `hte_mono`. -/
macro "hte_simp" : tactic => `(tactic| (
  simp only [div_eq_mul_inv, mul_inv, inv_neg, mul_zpow, inv_zpow', neg_mul, mul_neg, neg_neg,
    ← exp_neg, ← exp_int_mul, inv_one, one_mul, mul_one, mul_assoc, ht_exp_mul_exp_mul,
    ← exp_add, heckeEvThD, heckeEvThE]))

/-- `hte_mono` up to an integer multiple `c` of a period `Δ` with `hΔ : exp Δ = 1`. -/
macro "hte_mono_with " hΔ:term:max c:term:max : tactic => `(tactic| (
  hte_simp
  try rw [neg_inj]
  refine ht_exp_eq_of $hΔ $c ?_
  push_cast [ht_zc2_cast]
  ring))

/-- The finishing step with a sign `hπ : −1 = exp π'` and two periods. -/
macro "hte_fin " hπ:term:max hΔ₁:term:max hΔ₂:term:max c₁:term:max c₂:term:max : tactic =>
  `(tactic| (
  hte_simp
  try rw [neg_inj]
  try rw [neg_eq_neg_one_mul (cexp _), $hπ:term, ← exp_add]
  try rw [neg_eq_neg_one_mul (cexp _), $hπ:term, ← exp_add]
  refine ht_exp_eq_of₂ $hΔ₁ $hΔ₂ $c₁ $c₂ ?_
  push_cast [ht_zc2_cast, heckeEvThD, heckeEvThE]
  ring))


/-! ### Periodicity and the shift -/

variable {h p : ℤ} {x y q : ℂ}

lemma hte_D_pos (hh : 1 ≤ h) (hp : 1 ≤ p) : 1 ≤ heckeEvThD h p := by
  unfold heckeEvThD; nlinarith

/-- `T_{r+p,s} = T_{r,s}`. -/
theorem heckeEvThetaT_add_left (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) (r s : ℤ) : heckeEvThetaT h p x y q (r + p) s = heckeEvThetaT h p x y q r s := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hD := hte_D_pos hh hp
  have hm1 : 1 ≤ (2 * h) * p ^ 2 := by nlinarith
  have hm2 : 1 ≤ p * heckeEvThD h p := by nlinarith
  have hW1 : -((-x) ^ (2 * h) / (-y) ^ (2 * h)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hW2 : (-x) ^ p * (-y) ^ p ≠ 0 := mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  have hW3 : (-y) ^ (2 * h + p) / (-x) ^ (2 * h) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hY) (zpow_ne_zero _ hX)
  have hW4 : (-x) ^ (2 * h + p) / (-y) ^ (2 * h) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  unfold heckeEvThetaT
  rw [show (2 * h) * p * (s - (r + p)) = -((2 * h) * p ^ 2) + (2 * h) * p * (s - r) by
      ring,
    show heckeEvThD h p * (r + p + s) + 2 * heckeEvThE h p =
      p * heckeEvThD h p + (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) by ring,
    show heckeEvThD h p * (r + p) + heckeEvThE h p =
      p * heckeEvThD h p + (heckeEvThD h p * r + heckeEvThE h p) by ring]
  refine (ht_aux (K := 1) (jTheta_shift_neg_one hq0 hq hm1 _ hW1)
    (jTheta_shift_one hq0 hq hm2 _ hW2) (jTheta_shift_one hq0 hq hm2 _ hW3) (one_mul _).symm
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hW3))) one_ne_zero
    ?_).trans (one_mul _)
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

/-- `T_{r,s+p} = T_{r,s}`. -/
theorem heckeEvThetaT_add_right (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (r s : ℤ) :
    heckeEvThetaT h p x y q r (s + p) = heckeEvThetaT h p x y q r s := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hD := hte_D_pos hh hp
  have hm1 : 1 ≤ (2 * h) * p ^ 2 := by nlinarith
  have hm2 : 1 ≤ p * heckeEvThD h p := by nlinarith
  have hW1 : -((-x) ^ (2 * h) / (-y) ^ (2 * h)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hW2 : (-x) ^ p * (-y) ^ p ≠ 0 := mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  have hW4 : (-x) ^ (2 * h + p) / (-y) ^ (2 * h) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  unfold heckeEvThetaT
  rw [show (2 * h) * p * (s + p - r) = (2 * h) * p ^ 2 + (2 * h) * p * (s - r) by
      ring,
    show heckeEvThD h p * (r + (s + p)) + 2 * heckeEvThE h p =
      p * heckeEvThD h p + (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) by ring,
    show heckeEvThD h p * (s + p) + heckeEvThE h p =
      p * heckeEvThD h p + (heckeEvThD h p * s + heckeEvThE h p) by ring]
  refine (ht_aux (K := 1) (jTheta_shift_one hq0 hq hm1 _ hW1) (jTheta_shift_one hq0 hq hm2 _ hW2)
    (one_mul _).symm (jTheta_shift_one hq0 hq hm2 _ hW4) one_ne_zero
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hW4))) ?_).trans (one_mul _)
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

section shift

variable {X Y : ℂ}

lemma hte_e1 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (r s : ℤ) :
    q ^ ((2 * h) * p * (s - r)) *
        -((q ^ heckeEvThD h p * X) ^ (2 * h) / Y ^ (2 * h)) =
      q ^ ((2 * h) * p ^ 2 + (2 * h) * p * (s + (2 * h) - (r - (2 * h)))) *
        -(X ^ (2 * h) / Y ^ (2 * h)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  hte_mono

lemma hte_e2 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (r s : ℤ) :
    q ^ (heckeEvThD h p * (r + s) + 2 * heckeEvThE h p) * ((q ^ heckeEvThD h p * X) ^ p * Y ^ p) =
      q ^ (p * heckeEvThD h p + (heckeEvThD h p * (r - (2 * h) + (s + (2 * h))) +
        2 * heckeEvThE h p)) * (X ^ p * Y ^ p) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  hte_mono

lemma hte_e3 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (r : ℤ) :
    q ^ (heckeEvThD h p * r + heckeEvThE h p) *
        (Y ^ (2 * h + p) / (q ^ heckeEvThD h p * X) ^ (2 * h)) =
      q ^ (heckeEvThD h p * (r - (2 * h)) + heckeEvThE h p) *
        (Y ^ (2 * h + p) / X ^ (2 * h)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  hte_mono

lemma hte_e4 (hq0 : q ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (s : ℤ) :
    q ^ (heckeEvThD h p * s + heckeEvThE h p) *
        ((q ^ heckeEvThD h p * X) ^ (2 * h + p) / Y ^ (2 * h)) =
      q ^ (p * heckeEvThD h p + (heckeEvThD h p * (s + (2 * h)) + heckeEvThE h p)) *
        (X ^ (2 * h + p) / Y ^ (2 * h)) := by
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hX
  obtain ⟨η, rfl⟩ := ht_exists_exp hY
  hte_mono

end shift

/-- **The shift in `x`**: `T_{r,s}(q^D x) = κ·T_{r−n,s+n}(x)`. -/
theorem heckeEvThetaT_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) (r s : ℤ) :
    heckeEvThetaT h p (q ^ heckeEvThD h p * x) y q r s =
      heckeEvThetaK h p x y q * heckeEvThetaT h p x y q (r - (2 * h)) (s + (2 * h)) := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hD := hte_D_pos hh hp
  have hm1 : 1 ≤ (2 * h) * p ^ 2 := by nlinarith
  have hm2 : 1 ≤ p * heckeEvThD h p := by nlinarith
  have hW1 : -((-x) ^ (2 * h) / (-y) ^ (2 * h)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY))
  have hW2 : (-x) ^ p * (-y) ^ p ≠ 0 := mul_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  have hW4 : (-x) ^ (2 * h + p) / (-y) ^ (2 * h) ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hX) (zpow_ne_zero _ hY)
  unfold heckeEvThetaT
  rw [show -(q ^ heckeEvThD h p * x) = q ^ heckeEvThD h p * -x by ring, hte_e1 hq0 hX hY,
    hte_e2 hq0 hX hY, hte_e3 hq0 hX hY, hte_e4 hq0 hX hY]
  refine ht_aux (jTheta_shift_one hq0 hq hm1 _ hW1) (jTheta_shift_one hq0 hq hm2 _ hW2)
    (one_mul _).symm (jTheta_shift_one hq0 hq hm2 _ hW4) one_ne_zero
    (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hW4))) ?_
  unfold heckeEvThetaK
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

/-- **H–M Lemma 5.9**: `θ_{n,p}(q^D x, y, q) = κ·θ_{n,p}(x, y, q)`. -/
theorem heckeEvTheta_shift_x (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeEvTheta h p (q ^ heckeEvThD h p * x) y q =
      heckeEvThetaK h p x y q * heckeEvTheta h p x y q := by
  unfold heckeEvTheta
  simp only [heckeEvThetaT_shift_x hq0 hq hh hp hx hy, ← mul_sum]
  congr 1
  have h1 : ∀ r : ℤ, ∑ s ∈ range p.toNat, heckeEvThetaT h p x y q r ((s : ℤ) + (2 * h)) =
      ∑ s ∈ range p.toNat, heckeEvThetaT h p x y q r s := fun r ↦
    ht_sum_periodic (f := fun s ↦ heckeEvThetaT h p x y q r s) (by omega)
      (heckeEvThetaT_add_right hq0 hq hh hp hx hy r) _
  simp only [h1, sub_eq_add_neg]
  exact ht_sum_periodic (f := fun r ↦ ∑ s ∈ range p.toNat, heckeEvThetaT h p x y q r s)
    (by omega) (fun r ↦ by simp only [heckeEvThetaT_add_left hq0 hq hh hp hx hy]) _

/-- The multiplier of `f_{n,n+p,n}` is that of `θ_{n,p}`. -/
theorem heckeEvK_eq_thetaK (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeK (2 * h) (2 * h + p) (2 * h) x y q = heckeEvThetaK h p x y q := by
  have hX : -x ≠ 0 := neg_ne_zero.mpr hx
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  unfold heckeK heckeEvThetaK
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, hξ⟩ := ht_exists_exp hX
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  rw [hξ, hη]
  hte_mono

end

end QSeries.AppellLerch
