module

public import MockTheta.N72Vig15
import Mathlib.Tactic

/-!
# The Vignéras route to v245 Lemma P333: cancelling the non-holomorphic part of `θ₄(5τ)Ĥ`

Scope: the `ℚ(√5)` instance of the weight-2 completed indefinite theta series of
`QSeries.IndefTwo` which cancels the non-holomorphic part of `θ₄(5τ)·Ĥ(τ)` exactly (replacing the
holomorphic projection of the text), the `q`-expansion of the resulting holomorphic function, and
the identification of its indefinite-theta coefficients with `nh₅` (the copy for `m = 5` of
`MockTheta.N72Vig15`).

The lattice is `r = (y, x) ∈ ℤ²` with `Q(r) = 5y² − x²` (`N₁ = 10`, `N₂ = 2`), the character
`(−1)^y` is the characteristic `a = 0`, `b = (1/20, 0)`, the cone is `c₁ = (0, 1)`
(`B(c₁, r) = −2x`), `c₂ = εc₁ = (4, 9)` (`B(c₂, r) = 40y − 18x`, `ε = 9 + 4√5` acting as
`f(r) = (9r₁ + 4r₂, 20r₁ + 9r₂)`), and the linear factor is `B(r, w) = 90y − 40x` for
`w = (9, 20)`; `N̂ = Θ̂^{c₁,c₂}_{w;a,b}` (`n72_gN`). With `g = f⁻¹`, `g(w) = (1, 0)`, so the
correction series of `c₂` vanishes (`n72_gCorr2`), while that of `c₁` is
`20·θ₄(5τ)·U₂(0, 0; τ)` (`n72_gCorr1`). Hence:

* `n72_g_cancel`: `θ₄(5τ)Ĥ(τ) − N̂(τ)/160 = θ₄(5τ)·Σ H(n)qⁿ − (holomorphic part of N̂)/160`;
* `n72_g_hasSum`: `θ₄(5τ)Ĥ(τ) − N̂(τ)/160 = Σ_{D≥0} (A(D) − C(D)/160) q^D` with
  `A(D) = Σ_{5y² ≤ D} (−1)^y H(D − 5y²)` (`n72_gA`) and
  `C(D) = Σ_{5y² − x² = D} (sgn(−2x) − sgn(40y − 18x))(90y − 40x)(−1)^y` (`n72_gC`, finite);
* `n72_gC_eq`: for `D ≡ 3 (mod 4)`, `C(D) = −160·nh₅(D)`, so the `D`-th coefficient is
  `A(D) + nh₅(D)` (`n72_g_coeff`), the left side of P333.

The cone sum: for `D ≡ 3 (mod 4)` every point has `y` even. The points with `y > 0`,
`0 < x < 20y/9` are those with `x < 2y` and their images under the involution
`(y, x) ↦ ε(y, −x) = (9y − 4x, 20y − 9x)`, which maps the weight `9y − 4x` to `y`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber MockTheta.N25

namespace MockTheta.N72

/-! ## The instance -/

/-- The linear factor `w = (9, 20)`: `B(r, w) = 90y − 40x`. -/
def n72_gw : ℝ × ℝ := (9, 20)

/-- `c₂ = εc₁ = (4, 9)`. -/
def n72_gc2 : ℝ × ℝ := (4, 9)

/-- The characteristic `b = (1/20, 0)` of the character `(−1)^y`. -/
def n72_gb : ℝ × ℝ := (1 / 20, 0)

/-- `N̂(τ) = Θ̂^{c₁,c₂}_{w; 0, b}(τ)` for `Q = 5y² − x²`. -/
def n72_gN (τ : ℂ) : ℂ := thetaHatLin 10 2 n72_gw n72_vc1 n72_gc2 0 n72_gb τ

/-- The holomorphic part `Σ (sgn B(c₁, r) − sgn B(c₂, r))B(r, w)q^{Q(r)}(−1)^y` of `N̂`. -/
def n72_gHol (τ : ℂ) : ℂ := thetaHolLin 10 2 n72_gw n72_vc1 n72_gc2 0 n72_gb τ

/-- `θ₄(5τ) = Σ_y (−1)^y q^{5y²}`. -/
def n72_gth4 (τ : ℂ) : ℂ := unaryT0 10 0 (1 / 20) τ

lemma n72_gc1_negCone : NegCone 10 2 n72_vc1 := by
  constructor <;> norm_num [n72_vc1, Qf]

lemma n72_gc2_negCone : NegCone 10 2 n72_gc2 := by
  constructor <;> norm_num [n72_gc2, Qf]

/-- The isometry `ε`. -/
def n72_gf (r : ℝ × ℝ) : ℝ × ℝ := (9 * r.1 + 4 * r.2, 20 * r.1 + 9 * r.2)

/-- Its adjoint `g = ε⁻¹`. -/
def n72_gg (s : ℝ × ℝ) : ℝ × ℝ := (9 * s.1 - 4 * s.2, -20 * s.1 + 9 * s.2)

/-- `ε` on `ℤ²`. -/
def n72_gfZ : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (9 * n.1 + 4 * n.2, 20 * n.1 + 9 * n.2)
  invFun m := (9 * m.1 - 4 * m.2, -20 * m.1 + 9 * m.2)
  left_inv n := by ext <;> simp <;> ring
  right_inv m := by ext <;> simp <;> ring

/-- **The correction series of `c₁`**: `Σ_{c₁} = 20·θ₄(5τ)·U₂(0, 0; τ)`. -/
theorem n72_gCorr1 (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 10 2 n72_gw n72_vc1 0 n72_gb τ = 20 * (n72_gth4 τ * unaryU2 2 0 0 τ) := by
  have h := thetaCorrLin_factor_even (N1 := 10) (N2 := 2) (by norm_num) (by norm_num)
    (κ := 1) one_pos n72_gw 0 n72_gb τ hτ ⟨0, by simp⟩ ⟨1, by norm_num [n72_gb]⟩
    ⟨0, by simp⟩
  rw [n72_vc1, h, n72_gth4]
  norm_num [n72_gw, n72_gb]

/-- **The correction series of `c₂ = εc₁` vanishes**: `Σ_{εc₁; w} = Σ_{c₁; g(w)}` with
`g(w) = (1, 0)`. -/
theorem n72_gCorr2 (τ : ℂ) (hτ : 0 < τ.im) :
    thetaCorrLin 10 2 n72_gw n72_gc2 0 n72_gb τ = 0 := by
  have hiso : ∀ r s, Bf 10 2 (n72_gf r) (n72_gf s) = Bf 10 2 r s := fun r s ↦ by
    simp only [Bf, n72_gf]; ring
  have hadj : ∀ r s, Bf 10 2 (n72_gf r) s = Bf 10 2 r (n72_gg s) := fun r s ↦ by
    simp only [Bf, n72_gf, n72_gg]; ring
  have hl : ∀ n, n72_gf (lpt 0 n) = lpt 0 (n72_gfZ n) := fun n ↦ by
    simp only [n72_gf, lpt, n72_gfZ, Equiv.coe_fn_mk, zero_add]
    push_cast; ext <;> ring
  have hc : n72_gc2 = n72_gf n72_vc1 := by
    simp only [n72_gc2, n72_gf, n72_vc1]; ext <;> norm_num
  rw [hc, thetaCorrLin_isometry hiso hadj n72_gfZ hl, n72_vc1,
    thetaCorrLin_factor_even (by norm_num) (by norm_num) one_pos _ _ _ τ hτ ⟨0, by simp⟩
      ⟨9, by norm_num [n72_gg, n72_gb]⟩ ⟨0, by simp⟩]
  norm_num [n72_gg, n72_gw]

/-- `N̂ = (holomorphic part) + 20·θ₄(5τ)·U₂(0, 0; τ)`. -/
theorem n72_gN_eq (τ : ℂ) (hτ : 0 < τ.im) :
    n72_gN τ = n72_gHol τ + 20 * (n72_gth4 τ * unaryU2 2 0 0 τ) := by
  rw [n72_gN, thetaHatLin_eq_hol_add (by norm_num) (by norm_num) n72_gc1_negCone n72_gc2_negCone
    _ _ _ τ hτ, n72_gCorr1 τ hτ, n72_gCorr2 τ hτ, n72_gHol]
  ring

/-- **Exact cancellation of the non-holomorphic parts**:
`θ₄(5τ)Ĥ(τ) − N̂(τ)/160 = θ₄(5τ)·Σ_{n≥0} H(n)qⁿ − (holomorphic part of N̂)/160`. -/
theorem n72_g_cancel (τ : ℂ) (hτ : 0 < τ.im) :
    n72_gth4 τ * zagierHat τ - n72_gN τ / 160 = n72_gth4 τ * zagierHol τ - n72_gHol τ / 160 := by
  rw [zagierHat_eq hτ, n72_gN_eq τ hτ]
  ring

/-! ## The `q`-expansion -/

/-- The `y` with `5y² ≤ D`. -/
def n72_gYs (D : ℕ) : Finset ℤ := (Icc (-(D : ℤ)) D).filter fun y ↦ 5 * y.natAbs ^ 2 ≤ D

/-- `A(D) = Σ_{5y² ≤ D} (−1)^y H(D − 5y²)`, the `D`-th coefficient of `θ₄(5τ)·Σ H(n)qⁿ`. -/
def n72_gA (D : ℕ) : ℚ := ∑ y ∈ n72_gYs D, (n72_vchi y : ℚ) * hurwitzH (D - 5 * y.natAbs ^ 2)

/-- The weight `(sgn(−2x) − sgn(40y − 18x))(90y − 40x)(−1)^y` of `r = (y, x)` in `N̂`. -/
def n72_gW (n : ℤ × ℤ) : ℤ :=
  (Int.sign (-2 * n.2) - Int.sign (40 * n.1 - 18 * n.2)) * (90 * n.1 - 40 * n.2) * n72_vchi n.1

/-- The points `(y, x)` of `5y² − x² = D` in the box `|y| ≤ 17D`, `|x| ≤ 38D` (which contains all
points of nonzero weight, `n72_gW_ne`). -/
def n72_gT (D : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(17 * D : ℤ)) (17 * D)) ×ˢ (Icc (-(38 * D : ℤ)) (38 * D))).filter fun n ↦
    5 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ)

/-- `C(D) = Σ_{5y² − x² = D} (sgn(−2x) − sgn(40y − 18x))(90y − 40x)(−1)^y`, the `D`-th
coefficient of the holomorphic part of `N̂`. -/
def n72_gC (D : ℕ) : ℤ := ∑ n ∈ n72_gT D, n72_gW n

lemma n72_g_qeU (τ : ℂ) (y : ℤ) :
    qeU 10 0 (1 / 20) τ y =
      (n72_vchi y : ℂ) * cexp (2 * π * I * τ * ((5 * y.natAbs ^ 2 : ℕ) : ℂ)) := by
  rw [qeU, ← n72_cexp_pi_int, mul_comm]
  congr 2
  · push_cast; ring
  · rw [Nat.cast_mul, n72_natAbs_sq_cast]; push_cast; ring

/-- **The `q`-expansion of `θ₄(5τ)·Σ H(n)qⁿ`**: `Σ_D A(D) q^D`. -/
theorem n72_g_th4_hol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_gA D : ℂ) * cexp (2 * π * I * τ * D))
      (n72_gth4 τ * zagierHol τ) := by
  have s1 := summable_norm_qeU (N := 10) (by norm_num) 0 (1 / 20) τ hτ
  have s2 := summable_norm_zagierHol hτ
  have hp := summable_mul_of_summable_norm s1 s2
  rw [n72_gth4, unaryT0, zagierHol, tsum_mul_tsum_of_summable_norm s1 s2]
  let g : ℤ × ℕ → ℕ := fun z ↦ 5 * z.1.natAbs ^ 2 + z.2
  let T : ℕ → Finset (ℤ × ℕ) := fun D ↦ (n72_gYs D).image fun y ↦ (y, D - 5 * y.natAbs ^ 2)
  have hT : ∀ z, z ∈ T (g z) := fun z ↦ by
    simp only [T, g, mem_image, n72_gYs, mem_filter, mem_Icc]
    refine ⟨z.1, ⟨?_, by omega⟩, by ext <;> simp⟩
    have hk : z.1.natAbs ≤ 5 * z.1.natAbs ^ 2 + z.2 := by
      nlinarith [Nat.le_self_pow two_ne_zero z.1.natAbs]
    have hk' : (z.1.natAbs : ℤ) ≤ ((5 * z.1.natAbs ^ 2 + z.2 : ℕ) : ℤ) := by exact_mod_cast hk
    rw [Int.natCast_natAbs] at hk'
    exact abs_le.1 hk'
  have hg : ∀ D, ∀ z ∈ T D, g z = D := fun D z hz ↦ by
    simp only [T, mem_image, n72_gYs, mem_filter] at hz
    obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hz
    simp only [g]; omega
  convert hasSum_fiber_finset hp.hasSum g T (fun z _ ↦ hT z) hg using 1
  funext D
  rw [sum_image (fun y _ y' _ h ↦ (Prod.ext_iff.1 h).1), n72_gA]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun y hy ↦ ?_
  simp only [n72_gYs, mem_filter] at hy
  rw [n72_g_qeU]
  have hD : ((D : ℕ) : ℂ) =
      ((5 * y.natAbs ^ 2 : ℕ) : ℂ) + ((D - 5 * y.natAbs ^ 2 : ℕ) : ℂ) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hD, mul_add, Complex.exp_add]
  ring

lemma n72_g_holTerm (τ : ℂ) (n : ℤ × ℤ) :
    holLinTerm 10 2 n72_gw n72_vc1 n72_gc2 n72_gb τ (lpt 0 n) =
      (n72_gW n : ℂ) * cexp (2 * π * I * τ * ((5 * n.1 ^ 2 - n.2 ^ 2 : ℤ) : ℂ)) := by
  have hr : lpt 0 n = ((n.1 : ℝ), (n.2 : ℝ)) := by simp [lpt]
  have h1 : Bf 10 2 n72_vc1 (lpt 0 n) = ((-2 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_vc1]; push_cast; ring
  have h2 : Bf 10 2 n72_gc2 (lpt 0 n) = ((40 * n.1 - 18 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_gc2]; push_cast; ring
  have h3 : Bf 10 2 (lpt 0 n) n72_gw = ((90 * n.1 - 40 * n.2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Bf, n72_gw]; push_cast; ring
  have h4 : Qf 10 2 (lpt 0 n) = ((5 * n.1 ^ 2 - n.2 ^ 2 : ℤ) : ℝ) := by
    rw [hr]; simp only [Qf]; push_cast; ring
  have h5 : cexp (2 * π * I * Bf 10 2 (lpt 0 n) n72_gb) = (n72_vchi n.1 : ℂ) := by
    rw [← n72_cexp_pi_int, hr]; congr 1; simp only [Bf, n72_gb]; push_cast; ring
  rw [holLinTerm, h1, h2, h3, h4, h5, Real.sign_intCast, Real.sign_intCast, n72_gW]
  push_cast
  ring

lemma n72_g_sign_cases {x y : ℤ} (h : Int.sign (-2 * x) - Int.sign (40 * y - 18 * x) ≠ 0) :
    (0 < y ∧ 0 ≤ x ∧ 9 * x ≤ 20 * y) ∨ (y < 0 ∧ x ≤ 0 ∧ 20 * y ≤ 9 * x) := by
  rcases n72_sign_tri (-2 * x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (40 * y - 18 * x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [h1, h2] at h <;> omega

/-- Bounds in the cone `0 ≤ x ≤ 20y/9`: `5y² ≤ 81Q`, so `Q ≥ 1`, `y ≤ 17Q`, `x ≤ 38Q`. -/
lemma n72_g_cone_bd {x y : ℤ} (hy : 0 < y) (hx : 0 ≤ x) (hxy : 9 * x ≤ 20 * y) :
    1 ≤ 5 * y ^ 2 - x ^ 2 ∧ y ≤ 17 * (5 * y ^ 2 - x ^ 2) ∧ x ≤ 38 * (5 * y ^ 2 - x ^ 2) := by
  have hs : (9 * x) ^ 2 ≤ (20 * y) ^ 2 := pow_le_pow_left₀ (by omega) hxy 2
  have ht : y ≤ y ^ 2 := by nlinarith
  have hQ : 5 * y ^ 2 ≤ 81 * (5 * y ^ 2 - x ^ 2) := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- A point of nonzero weight lies in the positive cone `9|x| ≤ 20|y|`, `y ≠ 0`, hence
`Q(r) ≥ 1`, `|y| ≤ 17Q(r)`, `|x| ≤ 38Q(r)`. -/
lemma n72_gW_ne {n : ℤ × ℤ} (h : n72_gW n ≠ 0) :
    1 ≤ 5 * n.1 ^ 2 - n.2 ^ 2 ∧ -(17 * (5 * n.1 ^ 2 - n.2 ^ 2)) ≤ n.1 ∧
      n.1 ≤ 17 * (5 * n.1 ^ 2 - n.2 ^ 2) ∧ -(38 * (5 * n.1 ^ 2 - n.2 ^ 2)) ≤ n.2 ∧
      n.2 ≤ 38 * (5 * n.1 ^ 2 - n.2 ^ 2) := by
  have h0 : Int.sign (-2 * n.2) - Int.sign (40 * n.1 - 18 * n.2) ≠ 0 := by
    intro h0; apply h; rw [n72_gW, h0]; ring
  obtain ⟨y, x⟩ := n
  dsimp only at h0 ⊢
  rcases n72_g_sign_cases h0 with ⟨hy, hx, hxy⟩ | ⟨hy, hx, hxy⟩
  · obtain ⟨h1, h2, h3⟩ := n72_g_cone_bd hy hx hxy
    refine ⟨h1, by omega, h2, by omega, h3⟩
  · obtain ⟨h1, h2, h3⟩ := n72_g_cone_bd (x := -x) (y := -y) (by omega) (by omega) (by omega)
    rw [neg_sq, neg_sq] at h1 h2 h3
    refine ⟨h1, by omega, by omega, by omega, by omega⟩

/-- **The `q`-expansion of the holomorphic part of `N̂`**: `Σ_D C(D) q^D`. -/
theorem n72_gHol_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (n72_gC D : ℂ) * cexp (2 * π * I * τ * D)) (n72_gHol τ) := by
  rw [n72_gHol, thetaHolLin]
  have hs := (summable_norm_holLinTerm (N1 := 10) (N2 := 2) (by norm_num) (by norm_num)
    n72_gc1_negCone n72_gc2_negCone n72_gw 0 n72_gb τ hτ).of_norm
  let g : ℤ × ℤ → ℕ := fun n ↦ (5 * n.1 ^ 2 - n.2 ^ 2).toNat
  have hT : ∀ n, holLinTerm 10 2 n72_gw n72_vc1 n72_gc2 n72_gb τ (lpt 0 n) ≠ 0 →
      n ∈ n72_gT (g n) := fun n hn ↦ by
    have hW : n72_gW n ≠ 0 := fun h0 ↦ hn (by rw [n72_g_holTerm, h0]; simp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := n72_gW_ne hW
    have hg : ((g n : ℕ) : ℤ) = 5 * n.1 ^ 2 - n.2 ^ 2 := by simp only [g]; omega
    simp only [n72_gT, mem_filter, mem_product, mem_Icc]
    rw [hg]
    omega
  have hg : ∀ D, ∀ n ∈ n72_gT D, g n = D := fun D n hn ↦ by
    simp only [n72_gT, mem_filter] at hn
    simp only [g, hn.2]; simp
  convert hasSum_fiber_finset hs.hasSum g n72_gT hT hg using 1
  funext D
  rw [n72_gC]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun n hn ↦ ?_
  simp only [n72_gT, mem_filter] at hn
  rw [n72_g_holTerm, hn.2]
  push_cast; ring

/-- **The holomorphic function `θ₄(5τ)Ĥ(τ) − N̂(τ)/160` as a `q`-series**:
`θ₄(5τ)Ĥ(τ) − N̂(τ)/160 = Σ_{D≥0} (A(D) − C(D)/160) q^D`. -/
theorem n72_g_hasSum {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ ((n72_gA D - n72_gC D / 160 : ℚ) : ℂ) * cexp (2 * π * I * τ * D))
      (n72_gth4 τ * zagierHat τ - n72_gN τ / 160) := by
  rw [n72_g_cancel τ hτ]
  convert (n72_g_th4_hol_hasSum hτ).sub ((n72_gHol_hasSum hτ).div_const 160) using 1
  funext D
  push_cast
  ring

/-! ## The cone sum and `nh₅` -/

lemma n72_gW_neg (n : ℤ × ℤ) : n72_gW (-n) = n72_gW n := by
  simp only [n72_gW, Prod.fst_neg, Prod.snd_neg, n72_vchi_neg]
  rw [show -2 * -n.2 = -(-2 * n.2) by ring, show 40 * -n.1 - 18 * -n.2 = -(40 * n.1 - 18 * n.2)
    by ring, Int.sign_neg, Int.sign_neg]
  ring

/-- For `D ≡ 3 (mod 4)`, every point of `5y² − x² = D` has `y` even and `x` odd. -/
lemma n72_g_parity {D : ℕ} (h4 : D % 4 = 3) {x y : ℤ} (hQ : 5 * y ^ 2 - x ^ 2 = (D : ℤ)) :
    y % 2 = 0 ∧ x % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a := ⟨y / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, x = 2 * b := ⟨x / 2, by omega⟩
    have : (D : ℤ) = 4 * (5 * a ^ 2 - b ^ 2) := by linear_combination -hQ
    omega
  · exact ⟨hy, hx⟩
  · obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a + 1 := ⟨y / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, x = 2 * b := ⟨x / 2, by omega⟩
    have : (D : ℤ) = 4 * (5 * a ^ 2 + 5 * a - b ^ 2) + 5 := by linear_combination -hQ
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a + 1 := ⟨y / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, x = 2 * b + 1 := ⟨x / 2, by omega⟩
    have : (D : ℤ) = 4 * (5 * a ^ 2 + 5 * a - b ^ 2 - b) + 4 := by linear_combination -hQ
    omega

/-- On `y > 0` the weight is `−20(9y − 4x)` inside the cone `0 < x < 20y/9` and `0` outside (for
`D ≡ 3 (mod 4)`: `y` is even and the boundary rays carry no point). -/
lemma n72_gW_pos {D : ℕ} (h4 : D % 4 = 3) {n : ℤ × ℤ} (hQ : 5 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ))
    (hn : 0 < n.1) : n72_gW n =
      if 0 < n.2 ∧ 9 * n.2 < 20 * n.1 then -20 * (9 * n.1 - 4 * n.2) else 0 := by
  obtain ⟨hy2, -⟩ := n72_g_parity h4 hQ
  have hb1 : n.2 ≠ 0 := by
    intro h; rw [h] at hQ
    obtain ⟨a, ha⟩ : ∃ a, n.1 = 2 * a := ⟨n.1 / 2, by omega⟩
    rw [ha] at hQ
    have : (D : ℤ) = 4 * (5 * a ^ 2) := by linear_combination -hQ
    omega
  have hb2 : 9 * n.2 ≠ 20 * n.1 := by
    intro h
    obtain ⟨a, ha⟩ : ∃ a, n.1 = 2 * a := ⟨n.1 / 2, by omega⟩
    have hsq : 81 * n.2 ^ 2 = 400 * n.1 ^ 2 := by
      have := congrArg (fun t : ℤ ↦ t ^ 2) h; linear_combination this
    have h81 : 81 * (D : ℤ) = 5 * n.1 ^ 2 := by linear_combination -81 * hQ - hsq
    rw [ha] at h81
    have : 81 * (D : ℤ) = 4 * (5 * a ^ 2) := by linear_combination h81
    omega
  have hχ : n72_vchi n.1 = 1 := by unfold n72_vchi; simp [hy2]
  rcases n72_sign_tri (-2 * n.2) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases n72_sign_tri (40 * n.1 - 18 * n.2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [n72_gW, h1, h2, hχ] <;> split_ifs with hc <;> first | ring1 | (exfalso; omega)

lemma n72_mem_gT {D : ℕ} (n : ℤ × ℤ) : n ∈ n72_gT D ↔
    ((-(17 * D : ℤ) ≤ n.1 ∧ n.1 ≤ 17 * D) ∧ -(38 * D : ℤ) ≤ n.2 ∧ n.2 ≤ 38 * D) ∧
      5 * n.1 ^ 2 - n.2 ^ 2 = (D : ℤ) := by
  simp only [n72_gT, mem_filter, mem_product, mem_Icc]

/-- The summation set of `nh₅`. -/
lemma n72_mem_nh5 {D : ℕ} (p : ℤ × ℤ) :
    p ∈ ((Icc (1 : ℤ) D) ×ˢ (Icc (1 : ℤ) (4 * D))).filter
      (fun p : ℤ × ℤ ↦ 20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧ p.2 < 4 * p.1) ↔
      ((1 ≤ p.1 ∧ p.1 ≤ D) ∧ 1 ≤ p.2 ∧ p.2 ≤ 4 * D) ∧
        20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧ p.2 < 4 * p.1 := by
  simp only [mem_filter, mem_product, mem_Icc]

/-- **The cone sum of `N̂` is `−160·nh₅`**: for `D ≡ 3 (mod 4)`, `C(D) = −160·nh₅(D)`,
`nh₅(D) = Σ_{20k² − x² = D, k > 0, 0 < x < 4k} (5k − x)`. -/
theorem n72_gC_eq {D : ℕ} (h4 : D % 4 = 3) : n72_gC D = -160 * n25_nh5 D := by
  have hD : (0 : ℤ) < D := by omega
  rw [n72_gC, ← sum_filter_add_sum_filter_not (n72_gT D) (fun n ↦ 0 < n.1)]
  -- the half `y < 0` is the image of the half `y > 0` under `r ↦ −r`
  have hneg : ∑ n ∈ (n72_gT D).filter (fun n ↦ ¬ 0 < n.1), n72_gW n =
      ∑ n ∈ (n72_gT D).filter (fun n ↦ 0 < n.1), n72_gW n := by
    refine sum_nbij' (fun n ↦ -n) (fun n ↦ -n) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) (fun n _ ↦ (n72_gW_neg n).symm)
    · simp only [mem_filter, n72_mem_gT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hy⟩ := hn
      have hy0 : n.1 ≠ 0 := by
        intro h0; rw [h0] at hQ; nlinarith [sq_nonneg n.2]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩ <;> omega
    · simp only [mem_filter, n72_mem_gT, Prod.fst_neg, Prod.snd_neg, neg_sq] at hn ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, hQ⟩, hy⟩ := hn
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ⟩, ?_⟩ <;> omega
  rw [hneg]
  -- on `y > 0` only the open cone `0 < x < 20y/9` contributes
  set P := ((n72_gT D).filter fun n ↦ 0 < n.1).filter fun n ↦ 0 < n.2 ∧ 9 * n.2 < 20 * n.1
  have hpos : ∑ n ∈ (n72_gT D).filter (fun n ↦ 0 < n.1), n72_gW n =
      ∑ n ∈ P, -20 * (9 * n.1 - 4 * n.2) := by
    have e : ∑ n ∈ P, -20 * (9 * n.1 - 4 * n.2) =
        ∑ n ∈ (n72_gT D).filter (fun n ↦ 0 < n.1), if 0 < n.2 ∧ 9 * n.2 < 20 * n.1 then
          -20 * (9 * n.1 - 4 * n.2) else 0 := sum_filter _ _
    rw [e]
    refine sum_congr rfl fun n hn ↦ ?_
    simp only [mem_filter, n72_mem_gT] at hn
    exact n72_gW_pos h4 hn.1.2 hn.2
  rw [hpos, ← sum_filter_add_sum_filter_not P (fun n ↦ n.2 < 2 * n.1)]
  -- `x > 2y`: the images `(9y − 4x, 20y − 9x)` of the points with `x < 2y`
  have hF2 : ∑ n ∈ P.filter (fun n ↦ ¬ n.2 < 2 * n.1), -20 * (9 * n.1 - 4 * n.2) =
      ∑ n ∈ P.filter (fun n ↦ n.2 < 2 * n.1), -20 * n.1 := by
    refine sum_nbij' (fun n ↦ (9 * n.1 - 4 * n.2, 20 * n.1 - 9 * n.2))
      (fun n ↦ (9 * n.1 - 4 * n.2, 20 * n.1 - 9 * n.2)) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      (fun n _ ↦ by ext <;> simp <;> ring) (fun n _ ↦ by ext <;> simp <;> ring) (fun n hn ↦ ?_)
    · simp only [P, mem_filter, n72_mem_gT] at hn ⊢
      obtain ⟨⟨⟨⟨_, hQ⟩, h1⟩, h2, h3⟩, h5⟩ := hn
      have h6 : n.2 ≠ 2 * n.1 := by
        intro h; rw [h] at hQ
        have : (D : ℤ) = n.1 ^ 2 := by linear_combination -hQ
        obtain ⟨hy2, -⟩ := n72_g_parity h4 hQ
        obtain ⟨a, ha⟩ : ∃ a, n.1 = 2 * a := ⟨n.1 / 2, by omega⟩
        rw [ha] at this
        have : (D : ℤ) = 4 * a ^ 2 := by linear_combination this
        omega
      have hQ' : 5 * (9 * n.1 - 4 * n.2) ^ 2 - (20 * n.1 - 9 * n.2) ^ 2 = (D : ℤ) := by
        linear_combination hQ
      obtain ⟨b1, b2, b3⟩ := n72_g_cone_bd (x := 20 * n.1 - 9 * n.2) (y := 9 * n.1 - 4 * n.2)
        (by omega) (by omega) (by omega)
      rw [hQ'] at b1 b2 b3
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ'⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega
    · simp only [P, mem_filter, n72_mem_gT] at hn ⊢
      obtain ⟨⟨⟨⟨_, hQ⟩, h1⟩, h2, h3⟩, h5⟩ := hn
      have hQ' : 5 * (9 * n.1 - 4 * n.2) ^ 2 - (20 * n.1 - 9 * n.2) ^ 2 = (D : ℤ) := by
        linear_combination hQ
      obtain ⟨b1, b2, b3⟩ := n72_g_cone_bd (x := 20 * n.1 - 9 * n.2) (y := 9 * n.1 - 4 * n.2)
        (by omega) (by omega) (by omega)
      rw [hQ'] at b1 b2 b3
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ'⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega
    · simp only
  rw [hF2, ← sum_add_distrib]
  -- `x < 2y`: the points of `nh₅` with `y = 2k`
  have hF1 : ∑ n ∈ P.filter (fun n ↦ n.2 < 2 * n.1),
      (-20 * (9 * n.1 - 4 * n.2) + -20 * n.1) = ∑ p ∈ ((Icc (1 : ℤ) D) ×ˢ
        (Icc (1 : ℤ) (4 * D))).filter (fun p : ℤ × ℤ ↦ 20 * p.1 ^ 2 - p.2 ^ 2 = (D : ℤ) ∧
        p.2 < 4 * p.1), -80 * (5 * p.1 - p.2) := by
    refine sum_nbij' (fun n ↦ (n.1 / 2, n.2)) (fun p ↦ (2 * p.1, p.2)) (fun n hn ↦ ?_)
      (fun p hp ↦ ?_) (fun n hn ↦ ?_) (fun p _ ↦ ?_) (fun n hn ↦ ?_)
    · simp only [P, mem_filter, n72_mem_gT] at hn
      obtain ⟨⟨⟨⟨_, hQ⟩, h1⟩, h2, h3⟩, h5⟩ := hn
      obtain ⟨hy2, -⟩ := n72_g_parity h4 hQ
      obtain ⟨a, ha⟩ : ∃ a, n.1 = 2 * a := ⟨n.1 / 2, by omega⟩
      have hd : n.1 / 2 = a := by omega
      rw [n72_mem_nh5, hd]
      rw [ha] at hQ h1 h5
      have hQ' : 20 * a ^ 2 - n.2 ^ 2 = (D : ℤ) := by linear_combination hQ
      have ha2 : a ≤ a ^ 2 := by nlinarith
      have hx2 : n.2 ^ 2 < (4 * a) ^ 2 := by
        rw [show 4 * a = 2 * (2 * a) by ring]; exact pow_lt_pow_left₀ h5 h2.le two_ne_zero
      refine ⟨⟨⟨by omega, by nlinarith⟩, by omega, by nlinarith⟩, hQ', by omega⟩
    · rw [n72_mem_nh5] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3, h4'⟩, hQ, h5⟩ := hp
      simp only [P, mem_filter, n72_mem_gT]
      have hQ' : 5 * (2 * p.1) ^ 2 - p.2 ^ 2 = (D : ℤ) := by linear_combination hQ
      obtain ⟨b1, b2, b3⟩ := n72_g_cone_bd (x := p.2) (y := 2 * p.1) (by omega) (by omega)
        (by omega)
      rw [hQ'] at b1 b2 b3
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hQ'⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega
    · simp only [P, mem_filter, n72_mem_gT] at hn
      obtain ⟨hy2, -⟩ := n72_g_parity h4 hn.1.1.1.2
      ext <;> simp; omega
    · ext <;> simp
    · simp only [P, mem_filter, n72_mem_gT] at hn
      obtain ⟨hy2, -⟩ := n72_g_parity h4 hn.1.1.1.2
      obtain ⟨a, ha⟩ : ∃ a, n.1 = 2 * a := ⟨n.1 / 2, by omega⟩
      have hd : n.1 / 2 = a := by omega
      rw [hd, ha]
      ring
  rw [hF1, n25_nh5, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  ring

/-- **The `D`-th coefficient on `D ≡ 3 (mod 4)`**: the coefficient `A(D) − C(D)/160` of
`θ₄(5τ)Ĥ(τ) − N̂(τ)/160` (`n72_g_hasSum`) is `A(D) + nh₅(D)`, the left side of P333. -/
theorem n72_g_coeff {D : ℕ} (h4 : D % 4 = 3) :
    n72_gA D - n72_gC D / 160 = n72_gA D + (n25_nh5 D : ℚ) := by
  rw [n72_gC_eq h4]
  push_cast
  ring

end MockTheta.N72
