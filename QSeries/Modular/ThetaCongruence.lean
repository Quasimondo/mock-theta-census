module

public import QSeries.Modular.ThetaGauss
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# Weight-zero theta quotients are invariant on a congruence subgroup

For `L ≥ 2` and scalings `M₁, M₂, M₃, M₄`, `exists_scaledLaw_cancel`: on
`Γ(128 L² M₁M₂M₃M₄)` the roots of unity `ζᵢ` in the laws
`Θ_{(r/L, s/L)}(Mᵢ·γτ) = ζᵢ (cτ + d)^{1/2} Θ_{(r/L, s/L)}(Mᵢτ)` (`ScaledLaw`,
`exists_thetaChar_scaled_Gamma`) satisfy `ζ₁ζ₂ = ζ₃ζ₄`. So every quotient
`Θ₁(M₁τ)Θ₂(M₂τ)/(Θ₃(M₃τ)Θ₄(M₄τ))` with characteristics in `(1/L)ℤ²` is invariant under
`Γ(128 L² M₁M₂M₃M₄)` (not only under a subgroup of finite index).

The proof does not evaluate the multiplier. Let `x(γ)` be the multiplier of the quotient `Φ` at
`(1/L, 1/L)`; it is a homomorphism on `Γ(N₁)`, `N₁ = 8L²M₁M₂M₃M₄`, with `x⁸ = 1`
(`multP_phiQ_Gamma`):

* for `c > 0`, `thetaChar_scaled_gauss` (Poisson summation) writes `x(γ)` through the Gauss sums
  `g(a, c/Mᵢ)` (`multP_gauss`);
* left multiplication by `(1 0; Nk 1)`, `N = 8N₁` (on which `x = 1`), and Dirichlet's theorem
  on primes in progressions (`Nat.forall_exists_prime_gt_and_eq_mod`) make `c = Np` with a prime
  `p > N`;
* then `g(a, (N/Mᵢ)p) = (a/p) g(1, (N/Mᵢ)p)` (`gaussQ_twist`: Chinese remainder theorem and the
  quadratic character), and the four Legendre symbols cancel; comparing with `(1 0; Np 1)`, where
  `x = 1`, gives `x(γ) = 1`; `c < 0` by inversion, `c = 0` since `γ = T^b`.

Also `eta_eq_thetaChar`: `η(τ) = −i Θ_{(−2/3, 0)}(3τ)` (Jacobi's triple product with
`(q; q)_∞ = (q³; q³)_∞ (q; q³)_∞ (q²; q³)_∞`).
-/

@[expose] public section

open Complex
open scoped Real MatrixGroups
open UpperHalfPlane hiding I

noncomputable section

namespace QSeries.Modular

/-! ## Lower unipotent matrices and translations -/

/-- `(1 0; n 1)`. -/
def lowerSL (n : ℤ) : SL(2, ℤ) := ⟨!![1, 0; n, 1], by simp [Matrix.det_fin_two]⟩

lemma lowerSL_apply (n : ℤ) :
    lowerSL n 0 0 = 1 ∧ lowerSL n 0 1 = 0 ∧ lowerSL n 1 0 = n ∧ lowerSL n 1 1 = 1 := by
  simp [lowerSL]

lemma lowerSL_add (m n : ℤ) : lowerSL m * lowerSL n = lowerSL (m + n) := by
  apply Subtype.ext
  change !![(1 : ℤ), 0; m, 1] * !![(1 : ℤ), 0; n, 1] = !![1, 0; m + n, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

lemma lowerSL_zero : lowerSL 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerSL]

lemma lowerSL_inv (n : ℤ) : (lowerSL n)⁻¹ = lowerSL (-n) :=
  inv_eq_of_mul_eq_one_right (by rw [lowerSL_add, add_neg_cancel, lowerSL_zero])

lemma lowerSL_zpow (n k : ℤ) : lowerSL n ^ k = lowerSL (k * n) := by
  induction k using Int.induction_on with
  | zero => simp [lowerSL_zero]
  | succ k ih => rw [zpow_add_one, ih, lowerSL_add]; congr 1; ring
  | pred k ih => rw [zpow_sub_one, ih, lowerSL_inv, lowerSL_add]; congr 1; ring

lemma lowerSL_mem {N : ℕ} {n : ℤ} (h : (N : ℤ) ∣ n) : lowerSL n ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem]
  obtain ⟨-, -, h10, -⟩ := lowerSL_apply n
  simp only [lowerSL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero,
    true_and, and_true]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h

lemma T_zpow_mem {N : ℕ} {n : ℤ} (h : (N : ℤ) ∣ n) :
    ModularGroup.T ^ n ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T_zpow]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, true_and, and_true]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h

/-! ## Multipliers of a function on `ℍ` -/

/-- `Φ(γτ) = x Φ(τ)` for all `τ`. -/
def MultP (Φ : ℍ → ℂ) (γ : SL(2, ℤ)) (x : ℂ) : Prop := ∀ τ : ℍ, Φ (γ • τ) = x * Φ τ

lemma MultP.mul {Φ : ℍ → ℂ} {g h : SL(2, ℤ)} {x y : ℂ} (hg : MultP Φ g x) (hh : MultP Φ h y) :
    MultP Φ (g * h) (x * y) := fun τ ↦ by rw [mul_smul, hg, hh, mul_assoc]

lemma MultP.inv {Φ : ℍ → ℂ} {g : SL(2, ℤ)} {x : ℂ} (hx : x ≠ 0) (hg : MultP Φ g x) :
    MultP Φ g⁻¹ x⁻¹ := fun τ ↦ by
  have := hg (g⁻¹ • τ)
  rw [smul_inv_smul] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

lemma MultP.zpow {Φ : ℍ → ℂ} {g : SL(2, ℤ)} {x : ℂ} (hx : x ≠ 0) (hg : MultP Φ g x) (k : ℤ) :
    MultP Φ (g ^ k) (x ^ k) := by
  induction k using Int.induction_on with
  | zero => intro τ; simp
  | succ k ih => rw [zpow_add_one, zpow_add_one₀ hx]; exact ih.mul hg
  | pred k ih => rw [zpow_sub_one, zpow_sub_one₀ hx]; exact ih.mul (hg.inv hx)

lemma MultP.unique {Φ : ℍ → ℂ} {g : SL(2, ℤ)} {x y : ℂ} {τ₀ : ℍ} (h0 : Φ τ₀ ≠ 0)
    (hx : MultP Φ g x) (hy : MultP Φ g y) : x = y := by
  have := (hx τ₀).symm.trans (hy τ₀)
  exact mul_right_cancel₀ h0 this

lemma lowerSL_mul_apply (n : ℤ) (g : SL(2, ℤ)) :
    (lowerSL n * g) 0 0 = g 0 0 ∧ (lowerSL n * g) 0 1 = g 0 1 ∧
      (lowerSL n * g) 1 0 = n * g 0 0 + g 1 0 ∧ (lowerSL n * g) 1 1 = n * g 0 1 + g 1 1 := by
  have h : ∀ i j, (lowerSL n * g) i j =
      ∑ k, (!![1, 0; n, 1] : Matrix (Fin 2) (Fin 2) ℤ) i k * g k j := fun i j ↦ rfl
  simp [h, Fin.sum_univ_two]

/-! ## The twisted Gauss sums at `c = Ap` -/

/-- For `A` even, `p > A` prime and `a ≡ 1 mod 2A` prime to `p`:
`g(a, Ap) = (a/p) g(1, Ap)`. -/
lemma gaussQ_twist {A p : ℕ} [Fact p.Prime] (hA : Even A) (hA0 : 0 < A) (hAp : A < p) {a : ℤ}
    (ha : ∃ t, a = 1 + 2 * A * t) (hpa : (a : ZMod p) ≠ 0) :
    gaussQ a (A * p) = (quadraticChar (ZMod p) a : ℂ) * gaussQ 1 (A * p) := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime A p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun h ↦ by have := Nat.le_of_dvd hA0 h; omega)
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨A', hA'⟩ := hA
  have hA'0 : ((A' : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hp2 : p ≠ 2 := by omega
  rw [gaussQ_mul ⟨A', hA'⟩ hA0 hp.pos hcop, gaussQ_mul ⟨A', hA'⟩ hA0 hp.pos hcop,
    show (1 + 2 * (A : ℤ) * t) * p = 1 * p + 2 * A * (t * p) by ring, gaussQ_add,
    show (1 + 2 * (A : ℤ) * t) * A = 2 * ((1 + 2 * A * t) * A') by rw [hA']; push_cast; ring,
    show (1 : ℤ) * A = 2 * A' by rw [hA']; push_cast; ring,
    show ((1 + 2 * (A : ℤ) * t) * A') = (1 + 2 * (A : ℤ) * t) * (A' : ℤ) from rfl,
    gaussQ_mul_prime hp2 hpa hA'0]
  ring

/-! ## The quotient `Φ = Θ(M₁τ)Θ(M₂τ)/(Θ(M₃τ)Θ(M₄τ))` -/

lemma thetaChar_one_div_ne_zero {L : ℕ} (hL : 2 ≤ L) {σ : ℂ} (hσ : 0 < σ.im) :
    thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) σ ≠ 0 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) / L < 1 := by rw [div_lt_one hL0]; exact_mod_cast (by omega : 1 < L)
  have h := thetaChar_sub_one_ne_zero (1 + 1 / L) (1 / L) hσ fun n m h ↦ by
    obtain ⟨-, h2⟩ := h
    have h3 : (0 : ℝ) < m := by rw [← h2]; positivity
    have h4 : (m : ℝ) < 1 := by rw [← h2]; exact hL1
    have : (0 : ℤ) < m := by exact_mod_cast h3
    have : m < (1 : ℤ) := by exact_mod_cast h4
    omega
  convert h using 2 <;> push_cast <;> ring

/-- `Φ(τ) = Θ(M₁τ)Θ(M₂τ)/(Θ(M₃τ)Θ(M₄τ))`, `Θ = Θ_{(1/L, 1/L)}`. -/
def phiQ (L M₁ M₂ M₃ M₄ : ℕ) (τ : ℍ) : ℂ :=
  thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₁ * (τ : ℂ)) *
      thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₂ * (τ : ℂ)) /
    (thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₃ * (τ : ℂ)) *
      thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₄ * (τ : ℂ)))

lemma im_natCast_mul_pos {M : ℕ} (hM : 0 < M) (τ : ℍ) : 0 < ((M : ℂ) * τ).im := by
  simpa using mul_pos (by exact_mod_cast hM : (0 : ℝ) < M) τ.im_pos

lemma phiQ_ne_zero {L M₁ M₂ M₃ M₄ : ℕ} (hL : 2 ≤ L) (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃)
    (h₄ : 0 < M₄) (τ : ℍ) : phiQ L M₁ M₂ M₃ M₄ τ ≠ 0 := by
  unfold phiQ
  have := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₁ τ)
  have := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₂ τ)
  have := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₃ τ)
  have := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₄ τ)
  positivity

/-- The law of `Θ_{(r/L, s/L)}(M·)` under `γ` with the root `ζ`. -/
def ScaledLaw (L M : ℕ) (γ : SL(2, ℤ)) (ζ : ℂ) : Prop :=
  ∀ (r s : ℤ) (τ : ℍ), thetaChar (r / L) (s / L) (M * ((γ • τ : ℍ) : ℂ)) =
    ζ * dnm γ τ ^ (1 / 2 : ℂ) * thetaChar (r / L) (s / L) (M * (τ : ℂ))

lemma multP_of_scaledLaw {L M₁ M₂ M₃ M₄ : ℕ} {γ : SL(2, ℤ)} {ζ₁ ζ₂ ζ₃ ζ₄ : ℂ}
    (h₃0 : ζ₃ ≠ 0) (h₄0 : ζ₄ ≠ 0) (h₁ : ScaledLaw L M₁ γ ζ₁) (h₂ : ScaledLaw L M₂ γ ζ₂)
    (h₃ : ScaledLaw L M₃ γ ζ₃) (h₄ : ScaledLaw L M₄ γ ζ₄) :
    MultP (phiQ L M₁ M₂ M₃ M₄) γ (ζ₁ * ζ₂ / (ζ₃ * ζ₄)) := fun τ ↦ by
  unfold phiQ
  rw [h₁, h₂, h₃, h₄]
  have hs := sqrt_dnm_sq γ τ
  have hd := dnm_ne_zero γ τ
  set S := dnm γ τ ^ (1 / 2 : ℂ)
  have hS : S ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hs; exact hd hs.symm
  rw [mul_div_assoc]
  field_simp

lemma exists_scaledLaw {L M : ℕ} (hL : 0 < L) (hM : 0 < M) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (M * (2 * L ^ 2))) :
    ∃ ζ : ℂ, ζ ^ 8 = 1 ∧ ScaledLaw L M γ ζ :=
  exists_thetaChar_scaled_Gamma hM hL hγ

/-- `(−iM(cτ + d)/c)^{1/2} g(a, c/M)`: the multiplier of `Θ(M·)` at `τ`
(`thetaChar_scaled_gauss`). -/
def gfac (M : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (-I * (M * dnm γ τ / (γ 1 0 : ℂ))) ^ (1 / 2 : ℂ) * gaussQ (γ 0 0) (γ 1 0 / M).toNat

lemma Gamma_of_dvd_prod {L M₁ M₂ M₃ M₄ M : ℕ} {γ : SL(2, ℤ)} (k : ℕ)
    (hγ : γ ∈ CongruenceSubgroup.Gamma (k * L ^ 2 * (M₁ * M₂ * M₃ * M₄)))
    (hM : M ∣ M₁ * M₂ * M₃ * M₄) : γ ∈ CongruenceSubgroup.Gamma (M * (k * L ^ 2)) := by
  obtain ⟨j, hj⟩ := hM
  exact Gamma_le_of_dvd ⟨j, by rw [hj]; ring⟩ hγ

/-- On `Γ(8L²M₁M₂M₃M₄)`, for `c > 0`, the multiplier `x` of `Φ` satisfies
`x · gfac₃ gfac₄ = gfac₁ gfac₂` at every `τ`, with `gfac₃ gfac₄ ≠ 0`. -/
lemma multP_gauss {L M₁ M₂ M₃ M₄ : ℕ} (hL : 2 ≤ L) (h₁ : 0 < M₁) (h₂ : 0 < M₂) (h₃ : 0 < M₃)
    (h₄ : 0 < M₄) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (8 * L ^ 2 * (M₁ * M₂ * M₃ * M₄))) (hc : 0 < γ 1 0)
    {x : ℂ} (hx : MultP (phiQ L M₁ M₂ M₃ M₄) γ x) (τ : ℍ) :
    x * (gfac M₃ γ τ * gfac M₄ γ τ) = gfac M₁ γ τ * gfac M₂ γ τ ∧
      gfac M₃ γ τ * gfac M₄ γ τ ≠ 0 := by
  have hL0 : 0 < L := by omega
  have e₁ := thetaChar_scaled_gauss h₁ hL0 (Gamma_of_dvd_prod 8 hγ ⟨M₂ * M₃ * M₄, by ring⟩) hc
    1 1 τ
  have e₂ := thetaChar_scaled_gauss h₂ hL0 (Gamma_of_dvd_prod 8 hγ ⟨M₁ * M₃ * M₄, by ring⟩) hc
    1 1 τ
  have e₃ := thetaChar_scaled_gauss h₃ hL0 (Gamma_of_dvd_prod 8 hγ ⟨M₁ * M₂ * M₄, by ring⟩) hc
    1 1 τ
  have e₄ := thetaChar_scaled_gauss h₄ hL0 (Gamma_of_dvd_prod 8 hγ ⟨M₁ * M₂ * M₃, by ring⟩) hc
    1 1 τ
  have z₃ := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₃ (γ • τ))
  have z₄ := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₄ (γ • τ))
  have y₁ := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₁ τ)
  have y₂ := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₂ τ)
  have y₃ := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₃ τ)
  have y₄ := thetaChar_one_div_ne_zero hL (im_natCast_mul_pos h₄ τ)
  rw [e₃] at z₃
  rw [e₄] at z₄
  have g₃ : gfac M₃ γ τ ≠ 0 := left_ne_zero_of_mul z₃
  have g₄ : gfac M₄ γ τ ≠ 0 := left_ne_zero_of_mul z₄
  refine ⟨?_, mul_ne_zero g₃ g₄⟩
  have key := hx τ
  unfold phiQ at key
  rw [e₁, e₂, e₃, e₄] at key
  change gfac M₁ γ τ * _ * (gfac M₂ γ τ * _) / (gfac M₃ γ τ * _ * (gfac M₄ γ τ * _)) = _ at key
  generalize gfac M₁ γ τ = G₁, gfac M₂ γ τ = G₂, gfac M₃ γ τ = G₃, gfac M₄ γ τ = G₄ at *
  generalize thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₁ * (τ : ℂ)) = T₁ at *
  generalize thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₂ * (τ : ℂ)) = T₂ at *
  generalize thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₃ * (τ : ℂ)) = T₃ at *
  generalize thetaChar ((1 : ℤ) / L) ((1 : ℤ) / L) (M₄ * (τ : ℂ)) = T₄ at *
  rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (mul_ne_zero g₃ y₃) (mul_ne_zero g₄ y₄))
    (mul_ne_zero y₃ y₄)] at key
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero y₁ y₂) (mul_ne_zero y₃ y₄)) ?_
  linear_combination -key

/-- **Weight-zero quotients of four scaled theta functions are invariant on a congruence
subgroup**: `Φ(γτ) = Φ(τ)` for `γ ∈ Γ(128 L² M₁M₂M₃M₄)`. -/
theorem multP_phiQ_Gamma {L M₁ M₂ M₃ M₄ : ℕ} (hL : 2 ≤ L) (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (h₃ : 0 < M₃) (h₄ : 0 < M₄) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (16 * (8 * L ^ 2 * (M₁ * M₂ * M₃ * M₄)))) :
    MultP (phiQ L M₁ M₂ M₃ M₄) γ 1 := by
  set N₁ := 8 * L ^ 2 * (M₁ * M₂ * M₃ * M₄) with hN₁
  set Φ := phiQ L M₁ M₂ M₃ M₄ with hΦ
  have hL0 : 0 < L := by omega
  have hN₁0 : 0 < N₁ := by positivity
  have nz8 : ∀ x : ℂ, x ^ 8 = 1 → x ≠ 0 := fun x h h0 ↦ by rw [h0] at h; norm_num at h
  have base : ∀ g ∈ CongruenceSubgroup.Gamma N₁, ∃ x : ℂ, x ^ 8 = 1 ∧ MultP Φ g x := by
    intro g hg
    have hg2 : g ∈ CongruenceSubgroup.Gamma (2 * L ^ 2 * (M₁ * M₂ * M₃ * M₄)) :=
      Gamma_le_of_dvd ⟨4, by rw [hN₁]; ring⟩ hg
    obtain ⟨ζ₁, hζ₁, l₁⟩ :=
      exists_scaledLaw hL0 h₁ (Gamma_of_dvd_prod 2 hg2 ⟨M₂ * M₃ * M₄, by ring⟩)
    obtain ⟨ζ₂, hζ₂, l₂⟩ :=
      exists_scaledLaw hL0 h₂ (Gamma_of_dvd_prod 2 hg2 ⟨M₁ * M₃ * M₄, by ring⟩)
    obtain ⟨ζ₃, hζ₃, l₃⟩ :=
      exists_scaledLaw hL0 h₃ (Gamma_of_dvd_prod 2 hg2 ⟨M₁ * M₂ * M₄, by ring⟩)
    obtain ⟨ζ₄, hζ₄, l₄⟩ :=
      exists_scaledLaw hL0 h₄ (Gamma_of_dvd_prod 2 hg2 ⟨M₁ * M₂ * M₃, by ring⟩)
    refine ⟨ζ₁ * ζ₂ / (ζ₃ * ζ₄), ?_, multP_of_scaledLaw (nz8 _ hζ₃) (nz8 _ hζ₄) l₁ l₂ l₃ l₄⟩
    rw [div_pow, mul_pow, mul_pow, hζ₁, hζ₂, hζ₃, hζ₄]
    norm_num
  have pow8 : ∀ {g : SL(2, ℤ)} {x : ℂ}, x ^ 8 = 1 → MultP Φ g x → ∀ k : ℤ,
      MultP Φ (g ^ (8 * k)) 1 := by
    intro g x hx8 hx k
    have := hx.zpow (nz8 x hx8) (8 * k)
    rwa [zpow_mul x 8 k, show x ^ (8 : ℤ) = 1 by exact_mod_cast hx8, one_zpow] at this
  have hlow : ∀ k : ℤ, MultP Φ (lowerSL (8 * N₁ * k)) 1 := by
    intro k
    obtain ⟨x, hx8, hx⟩ := base _ (lowerSL_mem (n := N₁) (dvd_refl _))
    have := pow8 hx8 hx k
    rwa [lowerSL_zpow, show 8 * k * (N₁ : ℤ) = 8 * N₁ * k by ring] at this
  have hT : ∀ k : ℤ, MultP Φ (ModularGroup.T ^ (8 * N₁ * k)) 1 := by
    intro k
    obtain ⟨x, hx8, hx⟩ := base _ (T_zpow_mem (n := N₁) (dvd_refl _))
    have := pow8 hx8 hx k
    rwa [← zpow_mul, show (N₁ : ℤ) * (8 * k) = 8 * N₁ * k by ring] at this
  have h16 : CongruenceSubgroup.Gamma (16 * N₁) ≤ CongruenceSubgroup.Gamma N₁ :=
    Gamma_le_of_dvd (dvd_mul_left _ _)
  have hpos : ∀ g ∈ CongruenceSubgroup.Gamma (16 * N₁), 0 < g 1 0 → MultP Φ g 1 := by
    intro g hg hc
    obtain ⟨x0, y0, z0, w0, hA, hB, hC, hD⟩ := exists_Gamma_entries hg
    set N : ℕ := 8 * N₁ with hN
    have hN0 : 0 < N := by positivity
    have he : g 1 0 = N * (2 * z0) := by rw [hC, hN]; push_cast; ring
    have he0 : 0 < 2 * z0 := by
      rw [he] at hc
      exact pos_of_mul_pos_right hc (by positivity)
    have ha1 : g 0 0 = 1 + 2 * N * x0 := by rw [hA, hN]; push_cast; ring
    have hcop : IsCoprime (g 0 0) (2 * z0) := by
      have hdet := det_entries g
      rw [he] at hdet
      exact ⟨g 1 1, -(g 0 1 * N), by linear_combination hdet⟩
    have ha0 : g 0 0 ≠ 0 := by
      intro h0
      rw [h0] at ha1
      have : (2 : ℤ) * (N * x0) = -1 := by linarith
      omega
    set q := (g 0 0).natAbs with hq_def
    have hq : 0 < q := Int.natAbs_pos.2 ha0
    have : NeZero q := ⟨hq.ne'⟩
    have hunit : IsUnit (((2 * z0).natAbs : ℕ) : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]
      have := Int.isCoprime_iff_gcd_eq_one.1 hcop.symm
      exact this
    obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit N
    have := Fact.mk hp
    have hdvd : g 0 0 ∣ (p : ℤ) - 2 * z0 := by
      have h1 : ((2 * z0 : ℤ) : ZMod q) = ((p : ℤ) : ZMod q) := by
        rw [Int.cast_natCast, hpmod, ← Int.cast_natCast, Int.natAbs_of_nonneg he0.le]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
      exact Int.natAbs_dvd.1 h1
    obtain ⟨k, hk⟩ := hdvd
    set g' := lowerSL (N * k) * g with hg'_def
    obtain ⟨g00, -, g10, -⟩ := lowerSL_mul_apply (N * k) g
    have hc' : g' 1 0 = N * p := by
      rw [g10, he]; linear_combination -(N : ℤ) * hk
    have hg' : g' ∈ CongruenceSubgroup.Gamma N₁ :=
      mul_mem (lowerSL_mem ⟨8 * k, by rw [hN]; push_cast; ring⟩) (h16 hg)
    obtain ⟨x, -, hx⟩ := base g' hg'
    have hg_eq : g = lowerSL (-(N * k)) * g' := by
      rw [hg'_def, ← mul_assoc, lowerSL_add, neg_add_cancel, lowerSL_zero, one_mul]
    have hlowk : MultP Φ (lowerSL (-(N * k))) 1 := by
      have := hlow (-k)
      rwa [show 8 * (N₁ : ℤ) * -k = -(N * k) by rw [hN]; push_cast; ring] at this
    suffices hx1 : x = 1 by
      rw [hg_eq, ← one_mul (1 : ℂ)]
      exact hlowk.mul (hx1 ▸ hx)
    -- comparison with `(1 0; Np 1)`
    set L' := lowerSL (N * p) with hL'_def
    have hL' : L' ∈ CongruenceSubgroup.Gamma N₁ := lowerSL_mem ⟨8 * p, by rw [hN]; push_cast; ring⟩
    have hL'1 : MultP Φ L' 1 := by
      have := hlow p
      rwa [show 8 * (N₁ : ℤ) * p = N * p by rw [hN]; push_cast; ring] at this
    obtain ⟨L00, -, L10, L11⟩ := lowerSL_apply (N * p)
    have hNp : (0 : ℤ) < N * p := by have := hp.pos; positivity
    set τ₂ : ℍ := UpperHalfPlane.I
    set τ₁ : ℍ := (((1 - g' 1 1 : ℤ) : ℝ) / ((N * p : ℤ) : ℝ)) +ᵥ τ₂
    have hdn : dnm g' τ₁ = dnm L' τ₂ := by
      have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
      have hp0' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      rw [dnm, dnm, hc', L10, L11, UpperHalfPlane.coe_vadd]
      push_cast
      field_simp
      ring
    obtain ⟨k1, -⟩ := multP_gauss hL h₁ h₂ h₃ h₄ hg' (hc' ▸ hNp) hx τ₁
    obtain ⟨k2, k2nz⟩ := multP_gauss hL h₁ h₂ h₃ h₄ hL' (L10 ▸ hNp) hL'1 τ₂
    have hpa : ((g 0 0 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hdet' := det_entries g'
      rw [g00, hc'] at hdet'
      have : (p : ℤ) ∣ 1 := by
        rw [← hdet']
        exact dvd_sub (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      have := Int.eq_one_of_dvd_one (by positivity) this
      have := hp.one_lt
      omega
    have hχ : ((quadraticChar (ZMod p) (g 0 0) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one hpa
    set χ : ℂ := ((quadraticChar (ZMod p) (g 0 0) : ℤ) : ℂ) with hχ_def
    have tw : ∀ M, 0 < M → M ∣ M₁ * M₂ * M₃ * M₄ → gfac M g' τ₁ = χ * gfac M L' τ₂ := by
      intro M hM hMd
      obtain ⟨j, hj⟩ := hMd
      have hA0 : 0 < 64 * L ^ 2 * j := by
        have : 0 < M₁ * M₂ * M₃ * M₄ := by positivity
        rw [hj] at this
        have := pos_of_mul_pos_right this hM.le
        positivity
      have hNM : N = M * (64 * L ^ 2 * j) := by rw [hN, hN₁, hj]; ring
      have hcM : ((N * p : ℤ) / M).toNat = 64 * L ^ 2 * j * p := by
        rw [hNM]
        push_cast
        rw [show (M : ℤ) * (64 * L ^ 2 * j) * p = M * (64 * L ^ 2 * j * p) by ring,
          Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')]
        exact_mod_cast rfl
      have hAp : 64 * L ^ 2 * j < p := by
        have : 64 * L ^ 2 * j ≤ N := by rw [hNM]; exact Nat.le_mul_of_pos_left _ hM
        omega
      unfold gfac
      rw [hdn, hc', L10, g00, L00, hcM,
        gaussQ_twist ⟨32 * L ^ 2 * j, by ring⟩ hA0 hAp ⟨M * x0, by rw [ha1, hNM]; push_cast; ring⟩
          hpa]
      ring
    have d₁ : M₁ ∣ M₁ * M₂ * M₃ * M₄ := ⟨M₂ * M₃ * M₄, by ring⟩
    have d₂ : M₂ ∣ M₁ * M₂ * M₃ * M₄ := ⟨M₁ * M₃ * M₄, by ring⟩
    have d₃ : M₃ ∣ M₁ * M₂ * M₃ * M₄ := ⟨M₁ * M₂ * M₄, by ring⟩
    have d₄ : M₄ ∣ M₁ * M₂ * M₃ * M₄ := ⟨M₁ * M₂ * M₃, by ring⟩
    rw [tw M₁ h₁ d₁, tw M₂ h₂ d₂, tw M₃ h₃ d₃, tw M₄ h₄ d₄] at k1
    have : (x - 1) * (gfac M₃ L' τ₂ * gfac M₄ L' τ₂) = 0 := by
      linear_combination k1 - χ ^ 2 * k2 - (x - 1) * (gfac M₃ L' τ₂ * gfac M₄ L' τ₂) * hχ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right k2nz)
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hinv : γ⁻¹ ∈ CongruenceSubgroup.Gamma (16 * N₁) := inv_mem hγ
    have hc' : 0 < γ⁻¹ 1 0 := by rw [(inv_entries γ).2.2.1]; omega
    have h1 := (hpos _ hinv hc').inv one_ne_zero
    rwa [inv_inv, inv_one] at h1
  · obtain ⟨x, y, z, w, hA, hB, hC, hD⟩ := exists_Gamma_entries hγ
    have hdet := det_entries γ
    rw [hc, mul_zero, sub_zero] at hdet
    have ha : γ 0 0 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
      · exact h
      · exfalso
        rw [hA] at h
        have h' : ((16 * N₁ : ℕ) : ℤ) * x = -2 := by linarith
        have := congrArg (· % 16) h'
        push_cast at this
        simp [Int.mul_assoc, Int.mul_emod_right] at this
    have hd : γ 1 1 = 1 := by rw [ha, one_mul] at hdet; exact hdet
    have hγT : γ = ModularGroup.T ^ (16 * N₁ * y) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, ha, hd, hc, hB]
    rw [hγT, show 16 * (N₁ : ℤ) * y = 8 * N₁ * (2 * y) by ring]
    exact hT _
  · exact hpos γ hγ hc

/-- **Four scaled theta functions on a congruence subgroup**: for `γ ∈ Γ(128L²M₁M₂M₃M₄)`,
`L ≥ 2`, the roots `ζᵢ` of the laws of `Θ_{(r/L, s/L)}(Mᵢ·)` (`ScaledLaw`) can be chosen with
`ζ₁ζ₂ = ζ₃ζ₄`; so every quotient `Θ₁(M₁τ)Θ₂(M₂τ)/(Θ₃(M₃τ)Θ₄(M₄τ))` of theta functions with
characteristics in `(1/L)ℤ²` is invariant under `Γ(128L²M₁M₂M₃M₄)`. -/
theorem exists_scaledLaw_cancel {L M₁ M₂ M₃ M₄ : ℕ} (hL : 2 ≤ L) (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (h₃ : 0 < M₃) (h₄ : 0 < M₄) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma (128 * L ^ 2 * (M₁ * M₂ * M₃ * M₄))) :
    ∃ ζ₁ ζ₂ ζ₃ ζ₄ : ℂ, ζ₁ * ζ₂ = ζ₃ * ζ₄ ∧ ScaledLaw L M₁ γ ζ₁ ∧ ScaledLaw L M₂ γ ζ₂ ∧
      ScaledLaw L M₃ γ ζ₃ ∧ ScaledLaw L M₄ γ ζ₄ := by
  have hL0 : 0 < L := by omega
  have hγ' : γ ∈ CongruenceSubgroup.Gamma (16 * (8 * L ^ 2 * (M₁ * M₂ * M₃ * M₄))) := by
    rwa [show 16 * (8 * L ^ 2 * (M₁ * M₂ * M₃ * M₄)) = 128 * L ^ 2 * (M₁ * M₂ * M₃ * M₄) by ring]
  have hg2 : γ ∈ CongruenceSubgroup.Gamma (2 * L ^ 2 * (M₁ * M₂ * M₃ * M₄)) :=
    Gamma_le_of_dvd ⟨64, by ring⟩ hγ
  obtain ⟨ζ₁, -, l₁⟩ := exists_scaledLaw hL0 h₁ (Gamma_of_dvd_prod 2 hg2 ⟨M₂ * M₃ * M₄, by ring⟩)
  obtain ⟨ζ₂, -, l₂⟩ := exists_scaledLaw hL0 h₂ (Gamma_of_dvd_prod 2 hg2 ⟨M₁ * M₃ * M₄, by ring⟩)
  obtain ⟨ζ₃, hζ₃, l₃⟩ :=
    exists_scaledLaw hL0 h₃ (Gamma_of_dvd_prod 2 hg2 ⟨M₁ * M₂ * M₄, by ring⟩)
  obtain ⟨ζ₄, hζ₄, l₄⟩ :=
    exists_scaledLaw hL0 h₄ (Gamma_of_dvd_prod 2 hg2 ⟨M₁ * M₂ * M₃, by ring⟩)
  have nz8 : ∀ x : ℂ, x ^ 8 = 1 → x ≠ 0 := fun x h h0 ↦ by rw [h0] at h; norm_num at h
  have hm := multP_of_scaledLaw (nz8 _ hζ₃) (nz8 _ hζ₄) l₁ l₂ l₃ l₄
  have h1 := (MultP.unique (phiQ_ne_zero hL h₁ h₂ h₃ h₄ UpperHalfPlane.I) hm
    (multP_phiQ_Gamma hL h₁ h₂ h₃ h₄ hγ'))
  refine ⟨ζ₁, ζ₂, ζ₃, ζ₄, ?_, l₁, l₂, l₃, l₄⟩
  rwa [div_eq_one_iff_eq (mul_ne_zero (nz8 _ hζ₃) (nz8 _ hζ₄))] at h1

/-! ## `η` as a theta function at `3τ` -/

/-- `(q; q)_{3n} = (q³; q³)_n (q; q³)_n (q²; q³)_n`. -/
lemma qPochhammer_three_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer q q (3 * n) =
      qPochhammer (q ^ 3) (q ^ 3) n * qPochhammer q (q ^ 3) n * qPochhammer (q ^ 2) (q ^ 3) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [qPochhammer, Finset.prod_range_succ] at ih ⊢
    rw [ih]
    ring

/-- `(q; q)_∞ = j(q, q³) = (q³; q³)_∞ (q; q³)_∞ (q²; q³)_∞`. -/
lemma qPochhammerInf_eq_jtp_cube {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q = jtp q (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h3 : Filter.Tendsto (fun n : ℕ ↦ 3 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hl := (QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf q hq).comp h3
  have hr := ((QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf (q ^ 3) hq3).mul
    (QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf q hq3)).mul
    (QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf (q ^ 2) hq3)
  have heq : (fun n ↦ qPochhammer q q n) ∘ (fun n : ℕ ↦ 3 * n) = fun n ↦
      qPochhammer (q ^ 3) (q ^ 3) n * qPochhammer q (q ^ 3) n * qPochhammer (q ^ 2) (q ^ 3) n :=
    funext fun n ↦ qPochhammer_three_mul q n
  rw [heq] at hl
  rw [tendsto_nhds_unique hl hr, jtp, show q ^ 3 / q = q ^ 2 by field_simp]

/-- **`η` as a theta function**: `η(τ) = −i Θ_{(−2/3, 0)}(3τ)` on `ℍ`. -/
theorem eta_eq_thetaChar {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ = -I * thetaChar (-2 / 3) 0 (3 * τ) := by
  have h3 : 0 < (3 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ
  rw [eta_eq_qPochhammerInf hτ, qPochhammerInf_eq_jtp_cube (qOf_ne_zero τ) (norm_qOf_lt_one hτ),
    show qOf τ ^ 3 = qOf (3 * τ) by rw [qOf_pow]; push_cast; ring_nf,
    show qOf τ = qOf ((1 / 3 : ℂ) * (3 * τ) + 0) by congr 1; ring,
    jtp_eq_thetaChar _ _ h3, show (1 / 3 : ℂ) - 1 = -2 / 3 by norm_num, ← mul_assoc,
    ← Complex.exp_add, neg_I_eq]
  congr 2
  ring

end QSeries.Modular
