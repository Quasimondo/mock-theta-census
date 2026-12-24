module

public import MockTheta.N72Vig10
import Mathlib.Tactic

/-!
# A second `ℚ(√10)` Vignéras instance: the holomorphic completion of `θ(10τ)Ĥ(τ)`

Scope: the instance of the weight-2 completed indefinite theta series of `QSeries.IndefTwo` for
`Q(r) = 10y² − x²` (`N₁ = 20`, `N₂ = 2`, no character) which cancels the non-holomorphic part of
`θ(10τ)·Ĥ(τ)`, and the `q`-expansion of the resulting holomorphic function. It serves as the
comparison function in the proof of v247 Theorem 270 (1) (`MockTheta.N72T270`): its coefficient
at `D ≡ 3 (mod 8)` is `Σ_y H(D − 10y²) ≡ H(D) (mod 2)`-visibly, because `10y² − x²` never takes
the value `3 (mod 8)`, so the indefinite theta series contributes nothing there.

The cone is `c₁ = (0, 1)` (`B(c₁, r) = −2x`), `c₂ = εc₁ = (6, 19)` (`B(c₂, r) = 120y − 38x`,
`ε = 19 + 6√10` acting as `f(r) = (19r₁ + 6r₂, 60r₁ + 19r₂)`), the linear factor
`B(r, w) = 380y − 120x` for `w = (19, 60)` with `g(w) = (1, 0)`; the correction series of `c₁` is
`60·θ(10τ)·U₂(0, 0; τ)` and that of `c₂` vanishes. Hence

* `n72_tb_cancel`: `θ(10τ)Ĥ(τ) − N̂(τ)/480 = θ(10τ)·Σ H(n)qⁿ − (holomorphic part of N̂)/480`;
* `n72_tb_hasSum`: this is `Σ_D (A(D) − C(D)/480) q^D` with
  `A(D) = Σ_{10y² ≤ D} H(D − 10y²)` (`n72_tbA`) and
  `C(D) = Σ_{10y² − x² = D} (sgn(−2x) − sgn(120y − 38x))(380y − 120x)` (`n72_tbC`);
* `n72_tbC_eq_zero`: `C(D) = 0` for `D ≡ 3 (mod 8)`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber MockTheta.N25

namespace MockTheta.N72

/-- The linear factor `w = (19, 60)`: `B(r, w) = 380y − 120x`. -/
def n72_tbw : ℝ × ℝ := (19, 60)

/-- `c₂ = εc₁ = (6, 19)`. -/
def n72_tbc2 : ℝ × ℝ := (6, 19)

/-- `N̂(τ) = Θ̂^{c₁,c₂}_{w; 0, 0}(τ)` for `Q = 10y² − x²`. -/
def n72_tbN (τ : ℂ) : ℂ := thetaHatLin 20 2 n72_tbw n72_vc1 n72_tbc2 0 (twistV 20 2 0 0) τ

/-- Its holomorphic part. -/
def n72_tbHol (τ : ℂ) : ℂ := thetaHolLin 20 2 n72_tbw n72_vc1 n72_tbc2 0 (twistV 20 2 0 0) τ

lemma n72_tbc1_negCone : NegCone 20 2 n72_vc1 := by
  constructor <;> norm_num [n72_vc1, Qf]

lemma n72_tbc2_negCone : NegCone 20 2 n72_tbc2 := by
  constructor <;> norm_num [n72_tbc2, Qf]

/-- The isometry `ε`. -/
def n72_tbf (r : ℝ × ℝ) : ℝ × ℝ := (19 * r.1 + 6 * r.2, 60 * r.1 + 19 * r.2)

/-- Its adjoint `g = ε⁻¹`. -/
def n72_tbg (s : ℝ × ℝ) : ℝ × ℝ := (19 * s.1 - 6 * s.2, -60 * s.1 + 19 * s.2)

/-- `ε` on `ℤ²`. -/
def n72_tbfZ : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (19 * n.1 + 6 * n.2, 60 * n.1 + 19 * n.2)
  invFun m := (19 * m.1 - 6 * m.2, -60 * m.1 + 19 * m.2)
  left_inv n := by ext <;> simp <;> ring
  right_inv m := by ext <;> simp <;> ring

lemma n72_twistV20_zero : twistV 20 2 0 0 = 0 := by
  simp only [twistV]; ext <;> norm_num

/-- `T₀(0, 0) = θ(10τ)` for `N = 20`. -/
lemma n72_tbT0 (τ : ℂ) : unaryT0 20 0 0 τ = th3 (10 * τ) := by
  rw [unaryT0, th3]
  refine tsum_congr fun m ↦ ?_
  rw [qeU, th3Term]
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, zero_add]
  congr 1; push_cast; ring

/-- **The correction series of `c₁`**: `Σ_{c₁} = 60·θ(10τ)·U₂(0, 0; τ)`. -/
theorem n72_tbCorr1 (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 20 2 n72_tbw n72_vc1 0 (twistV 20 2 0 0) τ =
      60 * (th3 (10 * τ) * unaryU2 2 0 0 τ) := by
  have h := thetaCorrLin_factor_even (N1 := 20) (N2 := 2) (by norm_num) (by norm_num)
    (κ := 1) one_pos n72_tbw 0 (twistV 20 2 0 0) τ hτ ⟨0, by simp⟩
    ⟨0, by rw [n72_twistV20_zero]; simp⟩ ⟨0, by simp⟩
  rw [n72_vc1, h, n72_twistV20_zero]
  simp only [n72_tbw, Prod.fst_zero, Prod.snd_zero, n72_tbT0]
  norm_num

/-- **The correction series of `c₂ = εc₁` vanishes**. -/
theorem n72_tbCorr2 (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 20 2 n72_tbw n72_tbc2 0 (twistV 20 2 0 0) τ = 0 := by
  have hiso : ∀ r s, Bf 20 2 (n72_tbf r) (n72_tbf s) = Bf 20 2 r s := fun r s ↦ by
    simp only [Bf, n72_tbf]; ring
  have hadj : ∀ r s, Bf 20 2 (n72_tbf r) s = Bf 20 2 r (n72_tbg s) := fun r s ↦ by
    simp only [Bf, n72_tbf, n72_tbg]; ring
  have hl : ∀ n, n72_tbf (lpt 0 n) = lpt 0 (n72_tbfZ n) := fun n ↦ by
    simp only [n72_tbf, lpt, n72_tbfZ, Equiv.coe_fn_mk, zero_add]
    push_cast; ext <;> ring
  have hc : n72_tbc2 = n72_tbf n72_vc1 := by
    simp only [n72_tbc2, n72_tbf, n72_vc1]; ext <;> norm_num
  rw [hc, thetaCorrLin_isometry hiso hadj n72_tbfZ hl, n72_vc1,
    thetaCorrLin_factor_even (by norm_num) (by norm_num) one_pos _ _ _ τ hτ ⟨0, by simp⟩
      ⟨0, by simp only [n72_tbg, twistV]; push_cast; ring⟩ ⟨0, by simp⟩]
  norm_num [n72_tbg, n72_tbw]

/-- `N̂ = (holomorphic part) + 60·θ(10τ)·U₂(0, 0; τ)`. -/
theorem n72_tbN_eq (τ : ℂ) (hτ : 0 < τ.im) :
    n72_tbN τ = n72_tbHol τ + 60 * (th3 (10 * τ) * unaryU2 2 0 0 τ) := by
  rw [n72_tbN, thetaHatLin_eq_hol_add (by norm_num) (by norm_num) n72_tbc1_negCone
    n72_tbc2_negCone _ _ _ τ hτ, n72_tbCorr1 τ hτ, n72_tbCorr2 τ hτ, n72_tbHol]
  ring

/-- **Exact cancellation of the non-holomorphic parts**:
`θ(10τ)Ĥ(τ) − N̂(τ)/480 = θ(10τ)·Σ_{n≥0} H(n)qⁿ − (holomorphic part of N̂)/480`. -/
theorem n72_tb_cancel (τ : ℂ) (hτ : 0 < τ.im) :
    th3 (10 * τ) * zagierHat τ - n72_tbN τ / 480 =
      th3 (10 * τ) * zagierHol τ - n72_tbHol τ / 480 := by
  rw [zagierHat_eq hτ, n72_tbN_eq τ hτ]
  ring

/-! ## The `q`-expansion -/

/-- The `y` with `10y² ≤ D`. -/
def n72_tbYs (D : ℕ) : Finset ℤ := (Icc (-(D : ℤ)) D).filter fun y ↦ 10 * y.natAbs ^ 2 ≤ D

/-- `A(D) = Σ_{10y² ≤ D} H(D − 10y²)`, the `D`-th coefficient of `θ(10τ)·Σ H(n)qⁿ`. -/
def n72_tbA (D : ℕ) : ℚ := ∑ y ∈ n72_tbYs D, hurwitzH (D - 10 * y.natAbs ^ 2)

/-- **The `q`-expansion of `θ(10τ)·Σ H(n)qⁿ`**: `Σ_D A(D) q^D`. -/
theorem n72_tb_hol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_tbA D : ℂ) * cexp (2 * π * I * τ * D))
      (th3 (10 * τ) * zagierHol τ) := by
  have h10 : 0 < (10 * τ).im := by simp; linarith
  have s1 := summable_norm_th3Term _ h10
  have s2 := summable_norm_zagierHol hτ
  have hp := summable_mul_of_summable_norm s1 s2
  rw [th3, zagierHol, tsum_mul_tsum_of_summable_norm s1 s2]
  let g : ℤ × ℕ → ℕ := fun z ↦ 10 * z.1.natAbs ^ 2 + z.2
  let T : ℕ → Finset (ℤ × ℕ) := fun D ↦ (n72_tbYs D).image fun y ↦ (y, D - 10 * y.natAbs ^ 2)
  have hT : ∀ z, z ∈ T (g z) := fun z ↦ by
    simp only [T, g, mem_image, n72_tbYs, mem_filter, mem_Icc]
    refine ⟨z.1, ⟨?_, by omega⟩, by ext <;> simp⟩
    have hk : z.1.natAbs ≤ 10 * z.1.natAbs ^ 2 + z.2 := by
      nlinarith [Nat.le_self_pow two_ne_zero z.1.natAbs]
    have hk' : (z.1.natAbs : ℤ) ≤ ((10 * z.1.natAbs ^ 2 + z.2 : ℕ) : ℤ) := by exact_mod_cast hk
    rw [Int.natCast_natAbs] at hk'
    exact abs_le.1 hk'
  have hg : ∀ D, ∀ z ∈ T D, g z = D := fun D z hz ↦ by
    simp only [T, mem_image, n72_tbYs, mem_filter] at hz
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hz
    simp only [g]; omega
  convert hasSum_fiber_finset hp.hasSum g T (fun z _ ↦ hT z) hg using 1
  funext D
  rw [sum_image (fun y _ y' _ h ↦ (Prod.ext_iff.1 h).1), n72_tbA]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun y hy ↦ ?_
  simp only [n72_tbYs, mem_filter] at hy
  rw [n72_th3Term_natAbs]
  have hD : ((D : ℕ) : ℂ) =
      10 * ((y.natAbs ^ 2 : ℕ) : ℂ) + ((D - 10 * y.natAbs ^ 2 : ℕ) : ℂ) := by
    have : D = 10 * y.natAbs ^ 2 + (D - 10 * y.natAbs ^ 2) := by omega
    conv_lhs => rw [this]
    push_cast; ring
  rw [hD, show 2 * π * I * τ * (10 * ((y.natAbs ^ 2 : ℕ) : ℂ) +
      ((D - 10 * y.natAbs ^ 2 : ℕ) : ℂ)) =
      2 * π * I * (10 * τ) * ((y.natAbs ^ 2 : ℕ) : ℂ) +
      2 * π * I * τ * ((D - 10 * y.natAbs ^ 2 : ℕ) : ℂ) by ring, Complex.exp_add]
  ring

/-- The weight `(sgn(−2x) − sgn(120y − 38x))(380y − 120x)` of `r = (y, x)` in `N̂`. -/
def n72_tbW (n : ℤ × ℤ) : ℤ :=
  (Int.sign (-2 * n.2) - Int.sign (120 * n.1 - 38 * n.2)) * (380 * n.1 - 120 * n.2)

/-- The points `(y, x)` of `10y² − x² = D` in the box `|y| ≤ 40D`, `|x| ≤ 160D`. -/
def n72_tbT (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(40 * D : ℤ)) (40 * D)) ×ˢ (Icc (-(160 * D : ℤ)) (160 * D))).filter fun n ↦
    10 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ)

/-- `C(D) = Σ_{10y² − x² = D} (sgn(−2x) − sgn(120y − 38x))(380y − 120x)`. -/
def n72_tbC (D : ℕ) : ℤ := ∑ n ∈ n72_tbT D, n72_tbW n

lemma n72_tb_holTerm (τ : ℂ) (n : ℤ × ℤ) :
    holLinTerm 20 2 n72_tbw n72_vc1 n72_tbc2 (twistV 20 2 0 0) τ (lpt 0 n) =
      (n72_tbW n : ℂ) * cexp (2 * π * I * τ * ((10 * n.1 ^ 2 - n.2 ^ 2 : ℤ) : ℂ)) := by
  have hr : lpt 0 n = ((n.1 : ℝ), (n.2 : ℝ)) := by simp [lpt]
  have h1 : Bf 20 2 n72_vc1 (lpt 0 n) = ((-2 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_vc1]; push_cast; ring
  have h2 : Bf 20 2 n72_tbc2 (lpt 0 n) = ((120 * n.1 - 38 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_tbc2]; push_cast; ring
  have h3 : Bf 20 2 (lpt 0 n) n72_tbw = ((380 * n.1 - 120 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_tbw]; push_cast; ring
  have h4 : Qf 20 2 (lpt 0 n) = ((10 * n.1 ^ 2 - n.2 ^ 2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Qf]; push_cast; ring
  have h5 : cexp (2 * π * I * Bf 20 2 (lpt 0 n) (twistV 20 2 0 0)) = 1 := by
    rw [n72_twistV20_zero]; simp [Bf]
  rw [holLinTerm, h1, h2, h3, h4, h5, Real.sign_intCast, Real.sign_intCast, n72_tbW]
  push_cast
  ring

lemma n72_tb_sign_cases {x y : ℤ} (h : Int.sign (-2 * x) - Int.sign (120 * y - 38 * x) ≠ 0) :
    (0 < y ∧ 0 ≤ x ∧ 19 * x ≤ 60 * y) ∨ (y < 0 ∧ x ≤ 0 ∧ 60 * y ≤ 19 * x) := by
  rcases n72_sign_tri (-2 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (120 * y - 38 * x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] at h <;> omega

/-- A point of nonzero weight lies in the cone `19|x| ≤ 60|y|`, `y ≠ 0`, hence `Q(r) ≥ 1`,
`|y| ≤ 40Q(r)`, `|x| ≤ 160Q(r)`. -/
lemma n72_tbW_ne {n : ℤ × ℤ} (h : n72_tbW n ≠ 0) :
    1 ≤ 10 * n.1 ^ 2 - n.2 ^ 2 ∧ -(40 * (10 * n.1 ^ 2 - n.2 ^ 2)) ≤ n.1 ∧
      n.1 ≤ 40 * (10 * n.1 ^ 2 - n.2 ^ 2) ∧ -(160 * (10 * n.1 ^ 2 - n.2 ^ 2)) ≤ n.2 ∧
      n.2 ≤ 160 * (10 * n.1 ^ 2 - n.2 ^ 2) := by
  have h0 : Int.sign (-2 * n.2) - Int.sign (120 * n.1 - 38 * n.2) ≠ 0 := by
    intro h0; apply h; rw [n72_tbW, h0]; ring
  obtain ⟨y, x⟩ := n
  dsimp only at h0 ⊢
  rcases n72_tb_sign_cases h0 with ⟨hy, hx, hxy⟩ | ⟨hy, hx, hxy⟩
  · have hs : (19 * x) ^ 2 ≤ (60 * y) ^ 2 := pow_le_pow_left₀ (by omega) hxy 2
    have ht : y ≤ y ^ 2 := by nlinarith
    have hQ : 10 * y ^ 2 ≤ 361 * (10 * y ^ 2 - x ^ 2) := by nlinarith
    have hQ1 : 1 ≤ 10 * y ^ 2 - x ^ 2 := by nlinarith
    refine ⟨hQ1, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have hs : (19 * x) ^ 2 ≤ (60 * y) ^ 2 := by nlinarith
    have ht : -y ≤ y ^ 2 := by nlinarith
    have hQ : 10 * y ^ 2 ≤ 361 * (10 * y ^ 2 - x ^ 2) := by nlinarith
    have hQ1 : 1 ≤ 10 * y ^ 2 - x ^ 2 := by nlinarith
    refine ⟨hQ1, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **The `q`-expansion of the holomorphic part of `N̂`**: `Σ_D C(D) q^D`. -/
theorem n72_tbHol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_tbC D : ℂ) * cexp (2 * π * I * τ * D)) (n72_tbHol τ) := by
  rw [n72_tbHol, thetaHolLin]
  have hs := (summable_norm_holLinTerm (N1 := 20) (N2 := 2) (by norm_num) (by norm_num)
    n72_tbc1_negCone n72_tbc2_negCone n72_tbw 0 (twistV 20 2 0 0) τ hτ).of_norm
  let g : ℤ × ℤ → ℕ := fun n ↦ (10 * n.1 ^ 2 - n.2 ^ 2).toNat
  have hT : ∀ n, holLinTerm 20 2 n72_tbw n72_vc1 n72_tbc2 (twistV 20 2 0 0) τ (lpt 0 n) ≠ 0 →
      n ∈ n72_tbT (g n) := fun n hn ↦ by
    have hW : n72_tbW n ≠ 0 := fun h0 ↦ hn (by rw [n72_tb_holTerm, h0]; simp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := n72_tbW_ne hW
    have hg : ((g n : ℕ) : ℤ) = 10 * n.1 ^ 2 - n.2 ^ 2 := by simp only [g]; omega
    simp only [n72_tbT, mem_filter, mem_product, mem_Icc]
    rw [hg]
    omega
  have hg : ∀ D, ∀ n ∈ n72_tbT D, g n = D := fun D n hn ↦ by
    simp only [n72_tbT, mem_filter] at hn
    simp only [g, hn.2]; simp
  convert hasSum_fiber_finset hs.hasSum g n72_tbT hT hg using 1
  funext D
  rw [n72_tbC]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun n hn ↦ ?_
  simp only [n72_tbT, mem_filter] at hn
  rw [n72_tb_holTerm, hn.2]
  push_cast; ring

/-- **The holomorphic function `θ(10τ)Ĥ(τ) − N̂(τ)/480` as a `q`-series**:
`Σ_{D≥0} (A(D) − C(D)/480) q^D`. -/
theorem n72_tb_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ ((n72_tbA D - n72_tbC D / 480 : ℚ) : ℂ) * cexp (2 * π * I * τ * D))
      (th3 (10 * τ) * zagierHat τ - n72_tbN τ / 480) := by
  rw [n72_tb_cancel τ hτ]
  convert (n72_tb_hol_hasSum hτ).sub ((n72_tbHol_hasSum hτ).div_const 480) using 1
  funext D
  push_cast
  ring

/-! ## No points on `D ≡ 3 (mod 8)` -/

lemma n72_sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rw [sq, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- **`10y² − x²` does not take values `≡ 3 (mod 8)`**, so `C(D) = 0` for `D ≡ 3 (mod 8)`. -/
theorem n72_tbC_eq_zero {D : ℕ} (h8 : D % 8 = 3) : n72_tbC D = 0 := by
  rw [n72_tbC]
  refine sum_eq_zero fun n hn ↦ ?_
  simp only [n72_tbT, mem_filter] at hn
  exfalso
  rcases n72_sq_mod8 n.1 with h1 | h1 | h1 <;> rcases n72_sq_mod8 n.2 with h2 | h2 | h2 <;>
    omega

end MockTheta.N72
