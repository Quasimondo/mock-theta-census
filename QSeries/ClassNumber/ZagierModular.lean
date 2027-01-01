module

public import QSeries.ClassNumber.ZagierProduct
public import QSeries.Modular.GaussSquare
import Mathlib.Tactic

/-!
# Zagier's theorem: `Ĥ` transforms like `θ³` under `Γ₀(4)`

With `θ(τ) = Σ_n q^{n²}` (`th3`) and Zagier's completed class number series `Ĥ` (`zagierHat`):

* `th3_moebius_G4`: for `(a b; c d) ∈ Γ₀(4)` with `c = 4k > 0`,
  `θ(γτ) = (−i(cτ + d)/(2k))^{1/2} g(a, 2k) θ(τ)` (`g` = `gaussQ`, from
  `QSeries.Modular.jacobiTheta_moebius`);
* `th3_pow_four_G4`: `θ⁴` has weight 2 and trivial character on `Γ₀(4)`:
  `θ(γτ)⁴ = (cτ + d)²θ(τ)⁴` (`g(a, 2k)² = 2ik·χ₋₄(a)`, `gaussQ_sq`);
* `zagierHat_G4`: **Zagier's theorem**, under the odd Kronecker–Hurwitz relation `KHOdd`: for
  all `(a b; c d) ∈ SL₂(ℤ)` with `4 ∣ c` and `τ ∈ ℍ`, `Ĥ(γτ)θ(τ)³ = θ(γτ)³Ĥ(τ)`;
  equivalently `Ĥ/θ³` is `Γ₀(4)`-invariant (`zagierHat_div_th3_G4`), and for `c = 4k > 0`,
  `Ĥ(γτ) = ((−i(cτ + d)/(2k))^{1/2} g(a, 2k))³ Ĥ(τ)` (`zagierHat_moebius_G4`).

The proof: `θĤ = Ê − Λ̂` (`zagierHat_mul_th3`) has weight 2 on `Γ₀(4)`
(`isWtTwoG4_eHat_sub_lamHat`), as has `θ⁴`, and `θ ≠ 0` on `ℍ`.
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Indefinite QSeries.Modular
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace QSeries.ClassNumber

/-- `Im((aτ + b)/(cτ + d)) > 0` for `ad − bc = 1` and `Im τ > 0`. -/
lemma im_moebius_pos {a b c d : ℤ} (hdet : a * d - b * c = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((a * τ + b) / (c * τ + d)).im := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have h : 0 < ((γ • (⟨τ, hτ⟩ : ℍ) : ℍ) : ℂ).im := (γ • (⟨τ, hτ⟩ : ℍ)).im_pos
  rw [coe_specialLinearGroup_apply] at h
  simpa [γ] using h

lemma th3_add_int (τ : ℂ) (n : ℤ) : th3 (τ + n) = th3 τ := by
  rw [th3, th3]
  refine tsum_congr fun k ↦ ?_
  rw [th3Term, th3Term, show 2 * π * I * (τ + n) * (k : ℂ) ^ 2 =
    2 * π * I * τ * (k : ℂ) ^ 2 + ((n * k ^ 2 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The theta law on `Γ₀(4)`** (`c = 4k > 0`):
`θ(γτ) = (−i(cτ + d)/(2k))^{1/2} g(a, 2k) θ(τ)`. -/
theorem th3_moebius_G4 {a b d : ℤ} {k : ℕ} (hk : 0 < k) (hdet : a * d - b * (4 * k) = 1)
    {τ : ℂ} (hτ : 0 < τ.im) :
    th3 ((a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d)) =
      (-I * ((((4 * k : ℤ) : ℂ) * τ + d) / ((2 * k : ℕ) : ℂ))) ^ (1 / 2 : ℂ) *
        gaussQ a (2 * k) * th3 τ := by
  have hdet' : a * d - (2 * b) * ((2 * k : ℕ) : ℤ) = 1 := by push_cast; linear_combination hdet
  have h2τ : 0 < (2 * τ).im := by simp; linarith
  have h := jacobiTheta_moebius hdet' (by omega) (by push_cast; exact ⟨k, by ring⟩)
    ⟨b, by ring⟩ h2τ
  rw [th3_eq_jacobiTheta, th3_eq_jacobiTheta]
  have e1 : (((2 * k : ℕ) : ℂ) * (2 * τ) + d) = ((4 * k : ℤ) : ℂ) * τ + d := by push_cast; ring
  have e2 : 2 * ((a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d)) =
      (a * (2 * τ) + ((2 * b : ℤ) : ℂ)) / (((2 * k : ℕ) : ℂ) * (2 * τ) + d) := by
    rw [e1]; push_cast; ring
  rw [e2, h, e1]

lemma cpow_half_pow_four (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 4 = z ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, one_div,
    show ((2 : ℂ))⁻¹ = ((2 : ℕ) : ℂ)⁻¹ by norm_num, cpow_nat_inv_pow z two_ne_zero]

/-- **`θ⁴` has weight 2 on `Γ₀(4)`**: `θ(γτ)⁴ = (cτ + d)²θ(τ)⁴` for `ad − bc = 1`, `4 ∣ c`. -/
theorem th3_pow_four_G4 {a b c d : ℤ} (hdet : a * d - b * c = 1) (h4 : 4 ∣ c) {τ : ℂ}
    (hτ : 0 < τ.im) :
    th3 ((a * τ + b) / (c * τ + d)) ^ 4 = (c * τ + d) ^ 2 * th3 τ ^ 4 := by
  -- the case `c > 0`
  have pos : ∀ a b d : ℤ, ∀ k : ℕ, 0 < k → a * d - b * (4 * k) = 1 →
      th3 ((a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d)) ^ 4 =
        (((4 * k : ℤ) : ℂ) * τ + d) ^ 2 * th3 τ ^ 4 := by
    intro a b d k hk hdet
    rw [th3_moebius_G4 hk hdet hτ, mul_pow, mul_pow, cpow_half_pow_four]
    have hcop : IsCoprime a ((2 * k : ℕ) : ℤ) :=
      ⟨d, -(2 * b), by push_cast; linear_combination hdet⟩
    have hg := gaussQ_sq (A := 2 * k) ⟨k, by ring⟩ (by omega) hcop
    have hg4 : gaussQ a (2 * k) ^ 4 = -(((2 * k : ℕ) : ℂ)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hg]
      split_ifs <;> ring_nf <;> rw [I_sq] <;> ring
    rw [hg4]
    have hk0 : ((2 * k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
    field_simp
    ring_nf
    rw [I_sq]
    ring
  obtain ⟨k, rfl⟩ := h4
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · -- `c < 0`: replace `γ` by `−γ`
    obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    have hm0 : 0 < m := by omega
    have h := pos (-a) (-b) (-d) m hm0 (by rw [hm] at hdet; linear_combination hdet)
    have e1 : (((4 * m : ℕ) : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ) = -(((4 * k : ℤ) : ℂ) * τ + d) := by
      rw [hm]; push_cast; ring
    have e2 : (((-a : ℤ) : ℂ) * τ + ((-b : ℤ) : ℂ)) / ((((4 * m : ℕ) : ℤ) : ℂ) * τ + ((-d : ℤ) : ℂ))
        = (a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d) := by
      rw [e1, div_neg, ← neg_div]; push_cast; ring_nf
    push_cast at h e1 e2
    rw [e2, e1, neg_sq] at h
    push_cast
    exact h
  · -- `c = 0`: `γ = ±(1 b; 0 1)`
    have had : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : ((1 : ℤ) * τ + b) / (((4 * 0 : ℤ) : ℂ) * τ + (1 : ℤ)) = τ + b := by push_cast; ring
      rw [this, th3_add_int]; push_cast; ring
    · have : ((-1 : ℤ) * τ + b) / (((4 * 0 : ℤ) : ℂ) * τ + (-1 : ℤ)) = τ + ((-b : ℤ) : ℂ) := by
        push_cast; ring
      rw [this, th3_add_int]; push_cast; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have hm : 0 < m := by exact_mod_cast hk
    have := pos a b d m hm (by linear_combination hdet)
    push_cast at this ⊢
    exact this

/-- **Zagier's theorem** (under the odd Kronecker–Hurwitz relation): `Ĥ` transforms like `θ³`
under `Γ₀(4)`: for `ad − bc = 1`, `4 ∣ c` and `Im τ > 0`, `Ĥ(γτ)θ(τ)³ = θ(γτ)³Ĥ(τ)`. -/
theorem zagierHat_G4 (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1) (h4 : 4 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat ((a * τ + b) / (c * τ + d)) * th3 τ ^ 3 =
      th3 ((a * τ + b) / (c * τ + d)) ^ 3 * zagierHat τ := by
  set w := (a * τ + b) / (c * τ + d) with hw
  have hwim : 0 < w.im := im_moebius_pos hdet hτ
  have hF : zagierHat w * th3 w = (c * τ + d) ^ 2 * (zagierHat τ * th3 τ) := by
    rw [zagierHat_mul_th3 hKH hwim, zagierHat_mul_th3 hKH hτ]
    exact isWtTwoG4_eHat_sub_lamHat a b c d hdet h4 τ hτ
  have hθ := th3_pow_four_G4 hdet h4 hτ
  rw [← hw] at hθ
  have h0 : th3 w * th3 τ ≠ 0 := mul_ne_zero (th3_ne_zero hwim) (th3_ne_zero hτ)
  refine mul_right_cancel₀ h0 ?_
  linear_combination th3 τ ^ 4 * hF - th3 τ * zagierHat τ * hθ

/-- **`Ĥ/θ³` is invariant under `Γ₀(4)`** (under `KHOdd`). -/
theorem zagierHat_div_th3_G4 (hKH : KHOdd) {a b c d : ℤ} (hdet : a * d - b * c = 1)
    (h4 : 4 ∣ c) {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat ((a * τ + b) / (c * τ + d)) / th3 ((a * τ + b) / (c * τ + d)) ^ 3 =
      zagierHat τ / th3 τ ^ 3 := by
  have h := zagierHat_G4 hKH hdet h4 hτ
  have h1 := th3_ne_zero (im_moebius_pos hdet hτ)
  have h2 := th3_ne_zero hτ
  rw [div_eq_div_iff (pow_ne_zero 3 h1) (pow_ne_zero 3 h2)]
  linear_combination h

/-- **Zagier's theorem with the explicit multiplier** (under `KHOdd`): for `c = 4k > 0`,
`Ĥ(γτ) = ((−i(cτ + d)/(2k))^{1/2} g(a, 2k))³ Ĥ(τ)`. -/
theorem zagierHat_moebius_G4 (hKH : KHOdd) {a b d : ℤ} {k : ℕ} (hk : 0 < k)
    (hdet : a * d - b * (4 * k) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat ((a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d)) =
      ((-I * ((((4 * k : ℤ) : ℂ) * τ + d) / ((2 * k : ℕ) : ℂ))) ^ (1 / 2 : ℂ) *
        gaussQ a (2 * k)) ^ 3 * zagierHat τ := by
  have h := zagierHat_G4 hKH hdet ⟨k, rfl⟩ hτ
  rw [th3_moebius_G4 hk hdet hτ] at h
  have h2 := pow_ne_zero 3 (th3_ne_zero hτ)
  refine mul_right_cancel₀ h2 ?_
  linear_combination h

end QSeries.ClassNumber
