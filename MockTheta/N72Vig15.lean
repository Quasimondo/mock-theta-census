module

public import MockTheta.N72Step3
public import QSeries.ClassNumber.ZagierHat
public import QSeries.IndefTwo.Isometry
import Mathlib.Tactic

/-!
# The Vignéras route to v244 Lemma P330: cancelling the non-holomorphic part of `θ₄(15τ)Ĥ`

Scope: the `ℚ(√15)` instance of the weight-2 completed indefinite theta series of
`QSeries.IndefTwo` which cancels the non-holomorphic part of `θ₄(15τ)·Ĥ(τ)` exactly (replacing the
holomorphic projection of the text), the `q`-expansion of the resulting holomorphic function, and
the identification of its indefinite-theta coefficients with the Pell sum of P330. The modularity
of the difference and the valence step (which would give P330) are not formalised.

The lattice is `r = (y, x) ∈ ℤ²` with `Q(r) = 15y² − x²` (`N₁ = 30`, `N₂ = 2`), the character
`(−1)^y` is the characteristic `a = 0`, `b = (1/60, 0)`, the cone is `c₁ = (0, 1)`
(`B(c₁, r) = −2x`), `c₂ = εc₁ = (1, 4)` (`B(c₂, r) = 30y − 8x`, `ε = 4 + √15` acting as
`f(r) = (4r₁ + r₂, 15r₁ + 4r₂)`), and the linear factor is `B(r, w) = 120y − 30x` for
`w = (4, 15)`; `N̂ = Θ̂^{c₁,c₂}_{w;a,b}` (`n72_vN`). With `g = f⁻¹`, `g(w) = (1, 0)`, so the
correction series of `c₂` vanishes (`n72_vCorr2`), while that of `c₁` is
`15·θ₄(15τ)·U₂(0, 0; τ)` (`n72_vCorr1`); Zagier's `Ĥ` has the non-holomorphic part
`U₂(0, 0; τ)/8` (`QSeries.ClassNumber.zagierNonHol_eq_unaryU2`). Hence:

* `n72_vig_cancel`: `θ₄(15τ)Ĥ(τ) − N̂(τ)/120 = θ₄(15τ)·Σ H(n)qⁿ − (holomorphic part of N̂)/120`;
* `n72_vig_hasSum`: `θ₄(15τ)Ĥ(τ) − N̂(τ)/120 = Σ_{D≥0} (A(D) − C(D)/120) q^D` with
  `A(D) = Σ_{15y² ≤ D} (−1)^y H(D − 15y²)` (`n72_vA`) and
  `C(D) = Σ_{15y² − x² = D} (sgn(−2x) − sgn(30y − 8x))(120y − 30x)(−1)^y` (`n72_vC`, a finite sum);
* `n72_vC_eq`: for `D ≡ 3 (mod 4)`, `5 ∤ D`, `C(D) = 120·Σ_{𝓕(D)} (−1)^{y−1}(3y − x)`, so the
  `D`-th coefficient is `A(D) − Σ_{𝓕(D)} (−1)^{y−1}(3y − x)` (`n72_vig_coeff`), whose vanishing is
  exactly P330.

The cone sum: the points with `y > 0`, `0 < x < 15y/4` are those of `𝓕(D)` (`x < 3y`) and the
images `ε(−x, y) = (15y − 4x, 4y − x)` of the points of `𝓕(D)`, where `(−1)^y` flips.
-/

@[expose] public section

noncomputable section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber MockTheta.N25

namespace MockTheta.N72

/-! ## The instance -/

/-- `(−1)^y` as an integer. -/
def n72_vchi (y : ℤ) : ℤ := if y % 2 = 0 then 1 else -1

/-- The linear factor `w = (4, 15)`: `B(r, w) = 120y − 30x`. -/
def n72_vw : ℝ × ℝ := (4, 15)

/-- `c₁ = (0, 1)`. -/
def n72_vc1 : ℝ × ℝ := (0, 1)

/-- `c₂ = εc₁ = (1, 4)`. -/
def n72_vc2 : ℝ × ℝ := (1, 4)

/-- The characteristic `b = (1/60, 0)` of the character `(−1)^y`. -/
def n72_vb : ℝ × ℝ := (1 / 60, 0)

/-- `N̂(τ) = Θ̂^{c₁,c₂}_{w; 0, b}(τ)` for `Q = 15y² − x²`. -/
def n72_vN (τ : ℂ) : ℂ := thetaHatLin 30 2 n72_vw n72_vc1 n72_vc2 0 n72_vb τ

/-- The holomorphic part `Σ (sgn B(c₁, r) − sgn B(c₂, r))B(r, w)q^{Q(r)}(−1)^y` of `N̂`. -/
def n72_vHol (τ : ℂ) : ℂ := thetaHolLin 30 2 n72_vw n72_vc1 n72_vc2 0 n72_vb τ

/-- `θ₄(15τ) = Σ_y (−1)^y q^{15y²}`. -/
def n72_vth4 (τ : ℂ) : ℂ := unaryT0 30 0 (1 / 60) τ

lemma n72_vc1_negCone : NegCone 30 2 n72_vc1 := by
  constructor <;> norm_num [n72_vc1, Qf]

lemma n72_vc2_negCone : NegCone 30 2 n72_vc2 := by
  constructor <;> norm_num [n72_vc2, Qf]

/-- The isometry `ε`. -/
def n72_vf (r : ℝ × ℝ) : ℝ × ℝ := (4 * r.1 + r.2, 15 * r.1 + 4 * r.2)

/-- Its adjoint `g = ε⁻¹`. -/
def n72_vg (s : ℝ × ℝ) : ℝ × ℝ := (4 * s.1 - s.2, -15 * s.1 + 4 * s.2)

/-- `ε` on `ℤ²`. -/
def n72_vfZ : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (4 * n.1 + n.2, 15 * n.1 + 4 * n.2)
  invFun m := (4 * m.1 - m.2, -15 * m.1 + 4 * m.2)
  left_inv n := by ext <;> simp <;> ring
  right_inv m := by ext <;> simp <;> ring

/-- **The correction series of `c₁`**: `Σ_{c₁} = 15·θ₄(15τ)·U₂(0, 0; τ)`. -/
theorem n72_vCorr1 (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 30 2 n72_vw n72_vc1 0 n72_vb τ = 15 * (n72_vth4 τ * unaryU2 2 0 0 τ) := by
  have h := thetaCorrLin_factor_even (N1 := 30) (N2 := 2) (by norm_num) (by norm_num)
    (κ := 1) one_pos n72_vw 0 n72_vb τ hτ ⟨0, by simp⟩ ⟨1, by norm_num [n72_vb]⟩
    ⟨0, by simp⟩
  rw [n72_vc1, h, n72_vth4]
  norm_num [n72_vw, n72_vb]

/-- **The correction series of `c₂ = εc₁` vanishes**: `Σ_{εc₁; w} = Σ_{c₁; g(w)}` with
`g(w) = (1, 0)`, whose `U₂`-coefficient `g(w)₂` is `0`. -/
theorem n72_vCorr2 (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 30 2 n72_vw n72_vc2 0 n72_vb τ = 0 := by
  have hiso : ∀ r s, Bf 30 2 (n72_vf r) (n72_vf s) = Bf 30 2 r s := fun r s ↦ by
    simp only [Bf, n72_vf]; ring
  have hadj : ∀ r s, Bf 30 2 (n72_vf r) s = Bf 30 2 r (n72_vg s) := fun r s ↦ by
    simp only [Bf, n72_vf, n72_vg]; ring
  have hl : ∀ n, n72_vf (lpt 0 n) = lpt 0 (n72_vfZ n) := fun n ↦ by
    simp only [n72_vf, lpt, n72_vfZ, Equiv.coe_fn_mk, zero_add]
    push_cast; ext <;> ring
  have hc : n72_vc2 = n72_vf n72_vc1 := by
    simp only [n72_vc2, n72_vf, n72_vc1]; ext <;> norm_num
  rw [hc, thetaCorrLin_isometry hiso hadj n72_vfZ hl, n72_vc1,
    thetaCorrLin_factor_even (by norm_num) (by norm_num) one_pos _ _ _ τ hτ ⟨0, by simp⟩
      ⟨4, by norm_num [n72_vg, n72_vb]⟩ ⟨0, by simp⟩]
  norm_num [n72_vg, n72_vw]

/-- `N̂ = (holomorphic part) + 15·θ₄(15τ)·U₂(0, 0; τ)`. -/
theorem n72_vN_eq (τ : ℂ) (hτ : 0 < τ.im) :
    n72_vN τ = n72_vHol τ + 15 * (n72_vth4 τ * unaryU2 2 0 0 τ) := by
  rw [n72_vN, thetaHatLin_eq_hol_add (by norm_num) (by norm_num) n72_vc1_negCone n72_vc2_negCone
    _ _ _ τ hτ, n72_vCorr1 τ hτ, n72_vCorr2 τ hτ, n72_vHol]
  ring

/-- **Exact cancellation of the non-holomorphic parts**:
`θ₄(15τ)Ĥ(τ) − N̂(τ)/120 = θ₄(15τ)·Σ_{n≥0} H(n)qⁿ − (holomorphic part of N̂)/120`. -/
theorem n72_vig_cancel (τ : ℂ) (hτ : 0 < τ.im) :
    n72_vth4 τ * zagierHat τ - n72_vN τ / 120 = n72_vth4 τ * zagierHol τ - n72_vHol τ / 120 := by
  rw [zagierHat_eq hτ, n72_vN_eq τ hτ]
  ring

/-! ## The `q`-expansion -/

/-- The `y` with `15y² ≤ D`. -/
def n72_vYs (D : ℕ) : Finset ℤ := (Icc (-(D : ℤ)) D).filter fun y ↦ 15 * y.natAbs ^ 2 ≤ D

/-- `A(D) = Σ_{15y² ≤ D} (−1)^y H(D − 15y²)`, the `D`-th coefficient of `θ₄(15τ)·Σ H(n)qⁿ`. -/
def n72_vA (D : ℕ) : ℚ := ∑ y ∈ n72_vYs D, (n72_vchi y : ℚ) * hurwitzH (D - 15 * y.natAbs ^ 2)

/-- The weight `(sgn(−2x) − sgn(30y − 8x))(120y − 30x)(−1)^y` of `r = (y, x)` in `N̂`. -/
def n72_vW (n : ℤ × ℤ) : ℤ :=
  (Int.sign (-2 * n.2) - Int.sign (30 * n.1 - 8 * n.2)) * (120 * n.1 - 30 * n.2) * n72_vchi n.1

/-- The points `(y, x)` of `15y² − x² = D` in the box `|y| ≤ 2D`, `|x| ≤ 8D` (which contains all
points of nonzero weight, `n72_vW_ne`). -/
def n72_vT (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(2 * D : ℤ)) (2 * D)) ×ˢ (Icc (-(8 * D : ℤ)) (8 * D))).filter fun n ↦
    15 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ)

/-- `C(D) = Σ_{15y² − x² = D} (sgn(−2x) − sgn(30y − 8x))(120y − 30x)(−1)^y`, the `D`-th
coefficient of the holomorphic part of `N̂`. -/
def n72_vC (D : ℕ) : ℤ := ∑ n ∈ n72_vT D, n72_vW n

lemma n72_cexp_pi_int (k : ℤ) : cexp (π * I * k) = (n72_vchi k : ℂ) := by
  rw [show (π * I * k : ℂ) = k * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  unfold n72_vchi
  split_ifs with h
  · rw [Even.neg_one_zpow (Int.even_iff.2 h)]; simp
  · rw [Odd.neg_one_zpow (Int.odd_iff.2 (by omega))]; simp

lemma n72_natAbs_sq_cast (y : ℤ) : ((y.natAbs ^ 2 : ℕ) : ℂ) = (y : ℂ) ^ 2 := by
  rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]

lemma n72_qeU (τ : ℂ) (y : ℤ) :
    qeU 30 0 (1 / 60) τ y =
      (n72_vchi y : ℂ) * cexp (2 * π * I * τ * ((15 * y.natAbs ^ 2 : ℕ) : ℂ)) := by
  rw [qeU, ← n72_cexp_pi_int, mul_comm]
  congr 2
  · push_cast; ring
  · rw [Nat.cast_mul, n72_natAbs_sq_cast]; push_cast; ring

/-- **The `q`-expansion of `θ₄(15τ)·Σ H(n)qⁿ`**: `Σ_D A(D) q^D`. -/
theorem n72_th4_hol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_vA D : ℂ) * cexp (2 * π * I * τ * D))
      (n72_vth4 τ * zagierHol τ) := by
  have s1 := summable_norm_qeU (N := 30) (by norm_num) 0 (1 / 60) τ hτ
  have s2 := summable_norm_zagierHol hτ
  have hp := summable_mul_of_summable_norm s1 s2
  rw [n72_vth4, unaryT0, zagierHol, tsum_mul_tsum_of_summable_norm s1 s2]
  let g : ℤ × ℕ → ℕ := fun z ↦ 15 * z.1.natAbs ^ 2 + z.2
  let T : ℕ → Finset (ℤ × ℕ) := fun D ↦ (n72_vYs D).image fun y ↦ (y, D - 15 * y.natAbs ^ 2)
  have hT : ∀ z, z ∈ T (g z) := fun z ↦ by
    simp only [T, g, mem_image, n72_vYs, mem_filter, mem_Icc]
    refine ⟨z.1, ⟨?_, by omega⟩, by ext <;> simp⟩
    have hk : z.1.natAbs ≤ 15 * z.1.natAbs ^ 2 + z.2 := by
      nlinarith [Nat.le_self_pow two_ne_zero z.1.natAbs]
    have hk' : (z.1.natAbs : ℤ) ≤ ((15 * z.1.natAbs ^ 2 + z.2 : ℕ) : ℤ) := by exact_mod_cast hk
    rw [Int.natCast_natAbs] at hk'
    exact abs_le.1 hk'
  have hg : ∀ D, ∀ z ∈ T D, g z = D := fun D z hz ↦ by
    simp only [T, mem_image, n72_vYs, mem_filter] at hz
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hz
    simp only [g]; omega
  convert hasSum_fiber_finset hp.hasSum g T (fun z _ ↦ hT z) hg using 1
  funext D
  rw [sum_image (fun y _ y' _ h ↦ (Prod.ext_iff.1 h).1), n72_vA]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun y hy ↦ ?_
  simp only [n72_vYs, mem_filter] at hy
  rw [n72_qeU]
  have hD : ((D : ℕ) : ℂ) =
      ((15 * y.natAbs ^ 2 : ℕ) : ℂ) + ((D - 15 * y.natAbs ^ 2 : ℕ) : ℂ) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hD, mul_add, Complex.exp_add]
  ring

lemma n72_holTerm (τ : ℂ) (n : ℤ × ℤ) :
    holLinTerm 30 2 n72_vw n72_vc1 n72_vc2 n72_vb τ (lpt 0 n) =
      (n72_vW n : ℂ) * cexp (2 * π * I * τ * ((15 * n.1 ^ 2 - n.2 ^ 2 : ℤ) : ℂ)) := by
  have hr : lpt 0 n = ((n.1 : ℝ), (n.2 : ℝ)) := by simp [lpt]
  have h1 : Bf 30 2 n72_vc1 (lpt 0 n) = ((-2 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_vc1]; push_cast; ring
  have h2 : Bf 30 2 n72_vc2 (lpt 0 n) = ((30 * n.1 - 8 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_vc2]; push_cast; ring
  have h3 : Bf 30 2 (lpt 0 n) n72_vw = ((120 * n.1 - 30 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_vw]; push_cast; ring
  have h4 : Qf 30 2 (lpt 0 n) = ((15 * n.1 ^ 2 - n.2 ^ 2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Qf]; push_cast; ring
  have h5 : cexp (2 * π * I * Bf 30 2 (lpt 0 n) n72_vb) = (n72_vchi n.1 : ℂ) := by
    rw [← n72_cexp_pi_int, hr]; congr 1; simp only [Bf, n72_vb]; push_cast; ring
  rw [holLinTerm, h1, h2, h3, h4, h5, Real.sign_intCast, Real.sign_intCast, n72_vW]
  push_cast
  ring

lemma n72_sign_tri (a : ℤ) :
    (a.sign = 1 ∧ 0 < a) ∨ (a.sign = 0 ∧ a = 0) ∨ (a.sign = -1 ∧ a < 0) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inr ⟨Int.sign_eq_neg_one_of_neg h, h⟩)
  · exact Or.inr (Or.inl ⟨by simp [h], h⟩)
  · exact Or.inl ⟨Int.sign_eq_one_of_pos h, h⟩

lemma n72_sign_cases {x y : ℤ} (h : Int.sign (-2 * x) - Int.sign (30 * y - 8 * x) ≠ 0) :
    (0 < y ∧ 0 ≤ x ∧ 4 * x ≤ 15 * y) ∨ (y < 0 ∧ x ≤ 0 ∧ 15 * y ≤ 4 * x) := by
  rcases n72_sign_tri (-2 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (30 * y - 8 * x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] at h <;> omega

/-- A point of nonzero weight lies in the positive cone `4|x| ≤ 15|y|`, `y ≠ 0`, hence
`Q(r) ≥ 1`, `|y| ≤ 2Q(r)`, `|x| ≤ 8Q(r)`. -/
lemma n72_vW_ne {n : ℤ × ℤ} (h : n72_vW n ≠ 0) :
    1 ≤ 15 * n.1 ^ 2 - n.2 ^ 2 ∧ -(2 * (15 * n.1 ^ 2 - n.2 ^ 2)) ≤ n.1 ∧
      n.1 ≤ 2 * (15 * n.1 ^ 2 - n.2 ^ 2) ∧ -(8 * (15 * n.1 ^ 2 - n.2 ^ 2)) ≤ n.2 ∧
      n.2 ≤ 8 * (15 * n.1 ^ 2 - n.2 ^ 2) := by
  have h0 : Int.sign (-2 * n.2) - Int.sign (30 * n.1 - 8 * n.2) ≠ 0 := by
    intro h0; apply h; rw [n72_vW, h0]; ring
  obtain ⟨y, x⟩ := n
  dsimp only at h0 ⊢
  rcases n72_sign_cases h0 with ⟨hy, hx, hxy⟩ | ⟨hy, hx, hxy⟩
  · have hs : (4 * x) ^ 2 ≤ (15 * y) ^ 2 := pow_le_pow_left₀ (by omega) hxy 2
    have ht : y ≤ y ^ 2 := by nlinarith
    have hQ : 15 ≤ 16 * (15 * y ^ 2 - x ^ 2) := by nlinarith
    refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have hs : (4 * x) ^ 2 ≤ (15 * y) ^ 2 := by nlinarith
    have ht : -y ≤ y ^ 2 := by nlinarith
    have hQ : 15 ≤ 16 * (15 * y ^ 2 - x ^ 2) := by nlinarith
    refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The `q`-expansion of the holomorphic part of `N̂`**: `Σ_D C(D) q^D`. -/
theorem n72_vHol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_vC D : ℂ) * cexp (2 * π * I * τ * D)) (n72_vHol τ) := by
  rw [n72_vHol, thetaHolLin]
  have hs := (summable_norm_holLinTerm (N1 := 30) (N2 := 2) (by norm_num) (by norm_num)
    n72_vc1_negCone n72_vc2_negCone n72_vw 0 n72_vb τ hτ).of_norm
  let g : ℤ × ℤ → ℕ := fun n ↦ (15 * n.1 ^ 2 - n.2 ^ 2).toNat
  have hT : ∀ n, holLinTerm 30 2 n72_vw n72_vc1 n72_vc2 n72_vb τ (lpt 0 n) ≠ 0 →
      n ∈ n72_vT (g n) := fun n hn ↦ by
    have hW : n72_vW n ≠ 0 := fun h0 ↦ hn (by rw [n72_holTerm, h0]; simp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := n72_vW_ne hW
    have hg : ((g n : ℕ) : ℤ) = 15 * n.1 ^ 2 - n.2 ^ 2 := by simp only [g]; omega
    simp only [n72_vT, mem_filter, mem_product, mem_Icc]
    rw [hg]
    omega
  have hg : ∀ D, ∀ n ∈ n72_vT D, g n = D := fun D n hn ↦ by
    simp only [n72_vT, mem_filter] at hn
    simp only [g, hn.2]; simp
  convert hasSum_fiber_finset hs.hasSum g n72_vT hT hg using 1
  funext D
  rw [n72_vC]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun n hn ↦ ?_
  simp only [n72_vT, mem_filter] at hn
  rw [n72_holTerm, hn.2]
  push_cast; ring

/-- **The holomorphic function `θ₄(15τ)Ĥ(τ) − N̂(τ)/120` as a `q`-series**:
`θ₄(15τ)Ĥ(τ) − N̂(τ)/120 = Σ_{D≥0} (A(D) − C(D)/120) q^D` with
`A(D) = Σ_{15y² ≤ D} (−1)^y H(D − 15y²)` and
`C(D) = Σ_{15y² − x² = D} (sgn(−2x) − sgn(30y − 8x))(120y − 30x)(−1)^y`. -/
theorem n72_vig_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ ((n72_vA D - n72_vC D / 120 : ℚ) : ℂ) * cexp (2 * π * I * τ * D))
      (n72_vth4 τ * zagierHat τ - n72_vN τ / 120) := by
  rw [n72_vig_cancel τ hτ]
  convert (n72_th4_hol_hasSum hτ).sub ((n72_vHol_hasSum hτ).div_const 120) using 1
  funext D
  push_cast
  ring

/-! ## The cone sum and the Pell sum of P330 -/

lemma n72_vchi_neg (y : ℤ) : n72_vchi (-y) = n72_vchi y := by
  unfold n72_vchi; split_ifs <;> omega

lemma n72_vW_neg (n : ℤ × ℤ) : n72_vW (-n) = n72_vW n := by
  simp only [n72_vW, Prod.fst_neg, Prod.snd_neg, n72_vchi_neg]
  rw [show -2 * -n.2 = -(-2 * n.2) by ring, show 30 * -n.1 - 8 * -n.2 = -(30 * n.1 - 8 * n.2) by
    ring, Int.sign_neg, Int.sign_neg]
  ring

/-- On `y > 0` the weight is `−60(4y − x)(−1)^y` inside the cone `0 < x < 15y/4` and `0` outside
(the boundary rays `x = 0`, `4x = 15y` carry no point for `5 ∤ D`). -/
lemma n72_vW_pos {D : ℕ} (h5 : D % 5 ≠ 0) {n : ℤ × ℤ} (hQ : 15 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ))
    (hn : 0 < n.1) : n72_vW n =
      if 0 < n.2 ∧ 4 * n.2 < 15 * n.1 then -60 * (4 * n.1 - n.2) * n72_vchi n.1 else 0 := by
  have hb1 : n.2 ≠ 0 := by
    intro h; rw [h] at hQ; norm_num at hQ; omega
  have hb2 : 4 * n.2 ≠ 15 * n.1 := by
    intro h
    have hsq : 16 * n.2 ^ 2 = 225 * n.1 ^ 2 := by
      have := congrArg (fun t : ℤ ↦ t ^ 2) h; linear_combination this
    omega
  rcases n72_sign_tri (-2 * n.2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (30 * n.1 - 8 * n.2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [n72_vW, h1, h2] <;> split_ifs with hc <;> first | ring1 | (exfalso; omega)

lemma n72_neg_one_pow_natAbs_int (k : ℤ) : (-1 : ℤ) ^ k.natAbs = n72_vchi k := by
  unfold n72_vchi
  split_ifs with h
  · exact Even.neg_one_pow (Int.natAbs_even.2 (Int.even_iff.2 h))
  · exact Odd.neg_one_pow (Int.natAbs_odd.2 (Int.odd_iff.2 (by omega)))

lemma n72_vchi_flip {x y : ℤ} (h : (x + y) % 2 = 1) (a : ℤ) :
    n72_vchi (4 * a - x) = -n72_vchi y := by
  unfold n72_vchi; split_ifs <;> omega

lemma n72_mem_vT {D : ℕ} (n : ℤ × ℤ) : n ∈ n72_vT D ↔
    ((-(2 * D : ℤ) ≤ n.1 ∧ n.1 ≤ 2 * D) ∧ -(8 * D : ℤ) ≤ n.2 ∧ n.2 ≤ 8 * D) ∧
      15 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ) := by
  simp only [n72_vT, mem_filter, mem_product, mem_Icc]

/-- Bounds for the points of `𝓕(D)`: `6y ≤ 6y² < D`. -/
lemma n72_FD_bound {D : ℕ} {x y : ℤ} (h : 15 * y ^ 2 - x ^ 2 = (D : ℤ)) (hy : 0 < y)
    (hx : 0 < x) (hxy : x < 3 * y) : 6 * y < D := by
  have hx2 : x ^ 2 < (3 * y) ^ 2 := pow_lt_pow_left₀ hxy hx.le two_ne_zero
  have : y ≤ y ^ 2 := by nlinarith
  nlinarith

/-- **The cone sum of `N̂` is the Pell sum of P330**: for `D ≡ 3 (mod 4)`, `5 ∤ D`,
`C(D) = 120·Σ_{(x,y) ∈ 𝓕(D)} (−1)^{y−1}(3y − x)`, `𝓕(D) = {15y² − x² = D, y > 0, 0 < x < 3y}`. -/
theorem n72_vC_eq {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 ≠ 0) :
    n72_vC D = 120 * ∑ p ∈ n25_dFD D, n25_dσ2 p := by
  have hD : (0 : ℤ) < D := by omega
  rw [n72_vC, ← sum_filter_add_sum_filter_not (n72_vT D) (fun n ↦ 0 < n.1)]
  -- the half `y < 0` is the image of the half `y > 0` under `r ↦ −r`
  have hneg : ∑ n ∈ (n72_vT D).filter (fun n ↦ ¬ 0 < n.1), n72_vW n =
      ∑ n ∈ (n72_vT D).filter (fun n ↦ 0 < n.1), n72_vW n := by
    refine sum_nbij' (fun n ↦ -n) (fun n ↦ -n) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) (fun n _ ↦ (n72_vW_neg n).symm)
    · simp only [mem_filter, n72_mem_vT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hy⟩ := hn
      have hy0 : n.1 ≠ 0 := by
        intro h0; rw [h0] at hQ; nlinarith [sq_nonneg n.2]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩ <;> omega
    · simp only [mem_filter, n72_mem_vT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hy⟩ := hn
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩ <;> omega
  rw [hneg]
  -- on `y > 0` only the open cone `0 < x < 15y/4` contributes
  set P := ((n72_vT D).filter fun n ↦ 0 < n.1).filter fun n ↦ 0 < n.2 ∧ 4 * n.2 < 15 * n.1
  have hpos : ∑ n ∈ (n72_vT D).filter (fun n ↦ 0 < n.1), n72_vW n =
      ∑ n ∈ P, -60 * (4 * n.1 - n.2) * n72_vchi n.1 := by
    have e : ∑ n ∈ P, -60 * (4 * n.1 - n.2) * n72_vchi n.1 =
        ∑ n ∈ (n72_vT D).filter (fun n ↦ 0 < n.1), if 0 < n.2 ∧ 4 * n.2 < 15 * n.1 then
          -60 * (4 * n.1 - n.2) * n72_vchi n.1 else 0 := sum_filter _ _
    rw [e]
    refine sum_congr rfl fun n hn ↦ ?_
    simp only [mem_filter, n72_mem_vT] at hn
    exact n72_vW_pos h5 hn.1.2 hn.2
  rw [hpos, ← sum_filter_add_sum_filter_not P (fun n ↦ n.2 < 3 * n.1)]
  -- `x < 3y`: the points of `𝓕(D)`
  have hF1 : ∑ n ∈ P.filter (fun n ↦ n.2 < 3 * n.1), -60 * (4 * n.1 - n.2) * n72_vchi n.1 =
      ∑ p ∈ n25_dFD D, -60 * (4 * p.2 - p.1) * n72_vchi p.2 := by
    refine sum_nbij' (fun n ↦ (n.2, n.1)) (fun p ↦ (p.2, p.1)) (fun n hn ↦ ?_) (fun p hp ↦ ?_)
      (fun n _ ↦ rfl) (fun p _ ↦ rfl) (fun n _ ↦ rfl)
    · simp only [P, mem_filter, n72_mem_vT] at hn
      rw [n25_d_mem_FD]
      omega
    · obtain ⟨x, y⟩ := p
      rw [n25_d_mem_FD] at hp
      obtain ⟨hQ, hy, hx, hxy⟩ := hp
      have := n72_FD_bound hQ hy hx hxy
      simp only [P, mem_filter, n72_mem_vT]
      omega
  -- `x > 3y`: the images `ε(−x, y) = (15y − 4x, 4y − x)` of the points of `𝓕(D)`
  have hF2 : ∑ n ∈ P.filter (fun n ↦ ¬ n.2 < 3 * n.1), -60 * (4 * n.1 - n.2) * n72_vchi n.1 =
      ∑ p ∈ n25_dFD D, 60 * p.2 * n72_vchi p.2 := by
    refine sum_nbij' (fun n ↦ (15 * n.1 - 4 * n.2, 4 * n.1 - n.2))
      (fun p ↦ (4 * p.2 - p.1, 15 * p.2 - 4 * p.1)) (fun n hn ↦ ?_) (fun p hp ↦ ?_)
      (fun n _ ↦ by ext <;> simp <;> ring) (fun p _ ↦ by ext <;> simp <;> ring) (fun n hn ↦ ?_)
    · simp only [P, mem_filter, n72_mem_vT] at hn
      obtain ⟨⟨⟨⟨_, hQ⟩, h1⟩, h2, h3⟩, h4⟩ := hn
      have h6 : n.2 ≠ 3 * n.1 := by
        intro h; rw [h] at hQ
        have : (D : ℤ) = 2 * (3 * n.1 ^ 2) := by linear_combination -hQ
        omega
      rw [n25_d_mem_FD]
      refine ⟨by linear_combination hQ, by omega, by omega, by omega⟩
    · obtain ⟨x, y⟩ := p
      rw [n25_d_mem_FD] at hp
      obtain ⟨hQ, hy, hx, hxy⟩ := hp
      have := n72_FD_bound hQ hy hx hxy
      simp only [P, mem_filter, n72_mem_vT]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
      all_goals first | linear_combination hQ | omega
    · simp only [P, mem_filter, n72_mem_vT] at hn
      have hpar := n72_parity_sum (x := n.2) (y := n.1) (by omega) hn.1.1.1.2 (by norm_num)
      simp only
      rw [n72_vchi_flip hpar n.1]
      ring
  rw [hF1, hF2, ← sum_add_distrib, mul_sum, ← two_mul, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [n25_dσ2, n72_neg_one_pow_natAbs_int]
  have : n72_vchi (p.2 - 1) = -n72_vchi p.2 := by unfold n72_vchi; split_ifs <;> omega
  rw [this]
  ring

/-- **The `D`-th coefficient on the class of P330**: for `D ≡ 3 (mod 4)`, `5 ∤ D`, the `D`-th
coefficient `A(D) − C(D)/120` of `θ₄(15τ)Ĥ(τ) − N̂(τ)/120` (`n72_vig_hasSum`) is
`Σ_y (−1)^y H(D − 15y²) − Σ_{𝓕(D)} (−1)^{y−1}(3y − x)`; P330 is its vanishing. -/
theorem n72_vig_coeff {D : ℕ} (h4 : D % 4 = 3) (h5 : D % 5 ≠ 0) :
    n72_vA D - n72_vC D / 120 = n72_vA D - ∑ p ∈ n25_dFD D, (n25_dσ2 p : ℚ) := by
  rw [n72_vC_eq h4 h5]
  push_cast
  ring

end MockTheta.N72
