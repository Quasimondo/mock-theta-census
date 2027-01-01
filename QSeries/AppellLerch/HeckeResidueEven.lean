module

public import QSeries.AppellLerch.HeckeThetaEven
public import QSeries.AppellLerch.HeckePoles
import Mathlib.Tactic

/-!
# The residue identities behind Hickerson–Mortenson's Proposition 5.11 for even `n`

For `n = 2h` (`h ≥ 1`), `p ≥ 1`, `b = n + p`, `D = p(2n + p)`, `e = 3ph + p²`, `Q = q^{nD}`,
`0 < ‖q‖ < 1`, `x, y ≠ 0`, the residues of `θ_{n,p}(x, y, q)` (`heckeEvTheta`) at its poles in `x`,
summed over the free index, equal those of `g_{n,b,n}(x, y, q, −1, −1)` (Hickerson–Mortenson,
*Hecke-type double sums, Appell–Lerch sums, and mock theta functions, I*, Proc. LMS 109 (2014),
Lemma 5.10, Proposition 5.7, proof of Proposition 5.11). With `M_{r,s}` the monomial of `T_{r,s}`
(`heckeEvThM`) and `J_{r,s} = j(−q^{np(s−r)}xⁿ/yⁿ; q^{np²})` (`heckeEvThJ1`), for integers with
`s₀ − pℓ₀ = t₀ + nk₀ − (h + 1)`:

* `heckeEvRes_I` (poles of type I, `(−x)^b = (−y)ⁿq^{−e−D(s₀−pℓ₀)}`):
  `Σ_{r<p} (q^{Dr+e}(−y)^b/(−x)ⁿ)^{−ℓ₀} M_{r,s₀} J_{r,s₀} = (−y)^{t₀}q^{n·C(t₀)}Q^{C(1−k₀)}
  j(q^{bt₀}x; qⁿ)`;
* `heckeEvRes_II` (poles of type II, `(−x)ⁿ = (−y)^b q^{e+D(r₀−pℓ₀)}`, `r₀ − pℓ₀` in place of
  `s₀ − pℓ₀`): `Σ_{s<p} (q^{Ds+e}(−x)^b/(−y)ⁿ)^{−ℓ₀} M_{r₀,s} J_{r₀,s} =
  (−x)^{t₀}q^{n·C(t₀)}Q^{C(1−k₀)} j(q^{bt₀}y; qⁿ)`.

Both follow termwise from the `p`-dissection (1.2f) of `j(·; qⁿ)` (`jTheta_dissect_shift`); this
is the even analogue of `HeckeResidue.lean`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset Complex

noncomputable section

/-- The monomial `q^{n·C(R) + b·RS + n·C(S)}(−x)^R(−y)^S` of `T_{r,s}`, `R = r − h + 1`,
`S = s + h + 1`. -/
def heckeEvThM (h p : ℤ) (x y q : ℂ) (r s : ℤ) : ℂ :=
  q ^ ((2 * h) * zChoose2 (r - h + 1) + (2 * h + p) * ((r - h + 1) * (s + h + 1)) +
      (2 * h) * zChoose2 (s + h + 1)) * (-x) ^ (r - h + 1) * (-y) ^ (s + h + 1)

/-- The theta factor `j(−q^{np(s−r)}xⁿ/yⁿ; q^{np²})` of `T_{r,s}`. -/
def heckeEvThJ1 (h p : ℤ) (x y q : ℂ) (r s : ℤ) : ℂ :=
  jTheta (q ^ ((2 * h) * p ^ 2))
    (q ^ ((2 * h) * p * (s - r)) * (-((-x) ^ (2 * h) / (-y) ^ (2 * h))))

variable {h p : ℤ} {x y q : ℂ}

lemma heckeEvRes_norm (hq : ‖q‖ < 1) (hh : 1 ≤ h) : ‖q ^ (2 * h)‖ < 1 :=
  heckeNorm_zpow_lt_one hq (by omega)

/-- The termwise identity for poles of type I. -/
theorem heckeEvRes_I_term (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) {s₀ ℓ₀ t₀ k₀ : ℤ} (hv : s₀ - p * ℓ₀ = t₀ + (2 * h) * k₀ - (h + 1))
    (hc : (-x) ^ (2 * h + p) =
      (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * (s₀ - p * ℓ₀))) (r : ℤ) :
    (q ^ (heckeEvThD h p * r + heckeEvThE h p) * ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))) ^
        (-ℓ₀) * heckeEvThM h p x y q r s₀ * heckeEvThJ1 h p x y q r s₀ =
      (-y) ^ t₀ * q ^ ((2 * h) * zChoose2 t₀) *
        (q ^ ((2 * h) * heckeEvThD h p)) ^ zChoose2 (1 - k₀) *
        jDissectTerm (q ^ (2 * h)) (q ^ ((2 * h + p) * t₀) * x) p
          (r + -(t₀ + s₀ - 2 * (s₀ - p * ℓ₀) - 2 - p * k₀)) := by
  obtain rfl : s₀ = t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ := by linarith
  have hY : -y ≠ 0 := neg_ne_zero.mpr hy
  have hm : 1 ≤ (2 * h) * p ^ 2 := by nlinarith
  set B := (-1) ^ (p + 1) * (q ^ (2 * h)) ^ (zChoose2 p +
    (r + -(t₀ + (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀) -
      2 * (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ - p * ℓ₀) - 2 - p * k₀)) * p) *
    (q ^ ((2 * h + p) * t₀) * x) ^ p with hB
  have hB0 : B ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
    (zpow_ne_zero _ (zpow_ne_zero _ hq0))) (zpow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hq0) hx))
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  have hA : q ^ ((2 * h) * p * (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ - r)) *
      (-((-x) ^ (2 * h) / (-y) ^ (2 * h))) = q ^ ((2 * h) * p ^ 2) / B := by
    obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
    obtain ⟨ξ, rfl⟩ := ht_exists_exp hx
    obtain ⟨η, hη⟩ := ht_exists_exp hY
    have hxe : -exp ξ = exp (π' + ξ) := by rw [exp_add, ← hπ]; ring
    rw [hxe, hη] at hc
    have hΔ : exp (((2 * h + p : ℤ) : ℂ) * (π' + ξ) - (((2 * h : ℤ) : ℂ) * η +
        ((-heckeEvThE h p - heckeEvThD h p * (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ - p * ℓ₀) : ℤ) :
          ℂ) * τ)) = 1 := by
      rw [exp_sub, exp_add, exp_int_mul, exp_int_mul, exp_int_mul, hc, div_self]
      exact mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) (zpow_ne_zero _ (exp_ne_zero _))
    rw [hB, hxe, hη, hπ]
    hte_fin hπ hΔ h2 1 1
  unfold heckeEvThJ1 jDissectTerm
  rw [hA, ← zpow_mul q (2 * h) (p ^ 2),
    jTheta_q_div (heckeNorm_zpow_lt_one hq hm) (zpow_ne_zero _ hq0) hB0, ← hB, ← mul_assoc]
  congr 1
  unfold heckeEvThM
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hx
  obtain ⟨η, hη⟩ := ht_exists_exp hY
  have hxe : -exp ξ = exp (π' + ξ) := by rw [exp_add, ← hπ]; ring
  rw [hxe, hη] at hc
  have hΔ : exp (((2 * h + p : ℤ) : ℂ) * (π' + ξ) - (((2 * h : ℤ) : ℂ) * η +
      ((-heckeEvThE h p - heckeEvThD h p * (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ - p * ℓ₀) : ℤ) :
        ℂ) * τ)) = 1 := by
    rw [exp_sub, exp_add, exp_int_mul, exp_int_mul, exp_int_mul, hc, div_self]
    exact mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) (zpow_ne_zero _ (exp_ne_zero _))
  rw [hxe, hη, hπ]
  hte_fin hπ hΔ h2 (ℓ₀ - k₀) 0
/-- **Residues of type I**: `Σ_{r<p} (q^{Dr+e}(−y)^b/(−x)ⁿ)^{−ℓ₀} M_{r,s₀} J_{r,s₀} =
(−y)^{t₀}q^{n·C(t₀)}Q^{C(1−k₀)} j(q^{bt₀}x; qⁿ)`. -/
theorem heckeEvRes_I (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) {s₀ ℓ₀ t₀ k₀ : ℤ} (hv : s₀ - p * ℓ₀ = t₀ + (2 * h) * k₀ - (h + 1))
    (hc : (-x) ^ (2 * h + p) =
      (-y) ^ (2 * h) * q ^ (-heckeEvThE h p - heckeEvThD h p * (s₀ - p * ℓ₀))) :
    ∑ r ∈ range p.toNat, (q ^ (heckeEvThD h p * r + heckeEvThE h p) *
        ((-y) ^ (2 * h + p) / (-x) ^ (2 * h))) ^ (-ℓ₀) * heckeEvThM h p x y q r s₀ *
        heckeEvThJ1 h p x y q r s₀ =
      (-y) ^ t₀ * q ^ ((2 * h) * zChoose2 t₀) *
        (q ^ ((2 * h) * heckeEvThD h p)) ^ zChoose2 (1 - k₀) *
        jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t₀) * x) := by
  rw [jTheta_dissect_shift (zpow_ne_zero _ hq0) (heckeEvRes_norm hq hh)
    (mul_ne_zero (zpow_ne_zero _ hq0) hx) hp (-(t₀ + s₀ - 2 * (s₀ - p * ℓ₀) - 2 - p * k₀)),
    mul_sum]
  exact sum_congr rfl fun r _ ↦ heckeEvRes_I_term hq0 hq hh hp hx hy hv hc r

/-- The termwise identity for poles of type II. -/
theorem heckeEvRes_II_term (hq0 : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) {r₀ ℓ₀ t₀ k₀ : ℤ}
    (hv : r₀ - p * ℓ₀ = t₀ + (2 * h) * k₀ - (h + 1))
    (hc : (-x) ^ (2 * h) =
      (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * (r₀ - p * ℓ₀))) (s : ℤ) :
    (q ^ (heckeEvThD h p * s + heckeEvThE h p) * ((-x) ^ (2 * h + p) / (-y) ^ (2 * h))) ^
        (-ℓ₀) * heckeEvThM h p x y q r₀ s * heckeEvThJ1 h p x y q r₀ s =
      (-x) ^ t₀ * q ^ ((2 * h) * zChoose2 t₀) *
        (q ^ ((2 * h) * heckeEvThD h p)) ^ zChoose2 (1 - k₀) *
        jDissectTerm (q ^ (2 * h)) (q ^ ((2 * h + p) * t₀) * y) p
          (s + -(h + p - 1 - (2 * h) * k₀ - p * k₀ + p * ℓ₀)) := by
  obtain rfl : r₀ = t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ := by linarith
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  have hA : q ^ ((2 * h) * p * (s - (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀))) *
      (-((-x) ^ (2 * h) / (-y) ^ (2 * h))) =
      (-1) ^ (p + 1) * (q ^ (2 * h)) ^ (zChoose2 p +
        (s + -(h + p - 1 - (2 * h) * k₀ - p * k₀ + p * ℓ₀)) * p) *
      (q ^ ((2 * h + p) * t₀) * y) ^ p := by
    obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
    obtain ⟨ξ, rfl⟩ := ht_exists_exp hx
    obtain ⟨η, rfl⟩ := ht_exists_exp hy
    have hxe : -exp ξ = exp (π' + ξ) := by rw [exp_add, ← hπ]; ring
    have hη : -exp η = exp (π' + η) := by rw [exp_add, ← hπ]; ring
    rw [hxe, hη] at hc
    have hΔ : exp (((2 * h : ℤ) : ℂ) * (π' + ξ) - (((2 * h + p : ℤ) : ℂ) * (π' + η) +
        ((heckeEvThE h p + heckeEvThD h p * (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ - p * ℓ₀) : ℤ) :
          ℂ) * τ)) = 1 := by
      rw [exp_sub, exp_add, exp_int_mul, exp_int_mul, exp_int_mul, hc, div_self]
      exact mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) (zpow_ne_zero _ (exp_ne_zero _))
    rw [hxe, hη, hπ]
    hte_fin hπ hΔ h2 1 0
  unfold heckeEvThJ1 jDissectTerm
  rw [hA, ← zpow_mul q (2 * h) (p ^ 2), ← mul_assoc]
  congr 1
  unfold heckeEvThM
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨ξ, rfl⟩ := ht_exists_exp hx
  obtain ⟨η, rfl⟩ := ht_exists_exp hy
  have hxe : -exp ξ = exp (π' + ξ) := by rw [exp_add, ← hπ]; ring
  have hη : -exp η = exp (π' + η) := by rw [exp_add, ← hπ]; ring
  rw [hxe, hη] at hc
  have hΔ : exp (((2 * h : ℤ) : ℂ) * (π' + ξ) - (((2 * h + p : ℤ) : ℂ) * (π' + η) +
      ((heckeEvThE h p + heckeEvThD h p * (t₀ + (2 * h) * k₀ - (h + 1) + p * ℓ₀ - p * ℓ₀) : ℤ) :
        ℂ) * τ)) = 1 := by
    rw [exp_sub, exp_add, exp_int_mul, exp_int_mul, exp_int_mul, hc, div_self]
    exact mul_ne_zero (zpow_ne_zero _ (exp_ne_zero _)) (zpow_ne_zero _ (exp_ne_zero _))
  rw [hxe, hη, hπ]
  hte_fin hπ hΔ h2 (k₀ - ℓ₀ - 1) 0

/-- **Residues of type II**: `Σ_{s<p} (q^{Ds+e}(−x)^b/(−y)ⁿ)^{−ℓ₀} M_{r₀,s} J_{r₀,s} =
(−x)^{t₀}q^{n·C(t₀)}Q^{C(1−k₀)} j(q^{bt₀}y; qⁿ)`. -/
theorem heckeEvRes_II (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hh : 1 ≤ h) (hp : 1 ≤ p) (hx : x ≠ 0)
    (hy : y ≠ 0) {r₀ ℓ₀ t₀ k₀ : ℤ} (hv : r₀ - p * ℓ₀ = t₀ + (2 * h) * k₀ - (h + 1))
    (hc : (-x) ^ (2 * h) =
      (-y) ^ (2 * h + p) * q ^ (heckeEvThE h p + heckeEvThD h p * (r₀ - p * ℓ₀))) :
    ∑ s ∈ range p.toNat, (q ^ (heckeEvThD h p * s + heckeEvThE h p) *
        ((-x) ^ (2 * h + p) / (-y) ^ (2 * h))) ^ (-ℓ₀) * heckeEvThM h p x y q r₀ s *
        heckeEvThJ1 h p x y q r₀ s =
      (-x) ^ t₀ * q ^ ((2 * h) * zChoose2 t₀) *
        (q ^ ((2 * h) * heckeEvThD h p)) ^ zChoose2 (1 - k₀) *
        jTheta (q ^ (2 * h)) (q ^ ((2 * h + p) * t₀) * y) := by
  rw [jTheta_dissect_shift (zpow_ne_zero _ hq0) (heckeEvRes_norm hq hh)
    (mul_ne_zero (zpow_ne_zero _ hq0) hy) hp (-(h + p - 1 - (2 * h) * k₀ - p * k₀ + p * ℓ₀)),
    mul_sum]
  exact sum_congr rfl fun s _ ↦ heckeEvRes_II_term hq0 hx hy hv hc s

end

end QSeries.AppellLerch
