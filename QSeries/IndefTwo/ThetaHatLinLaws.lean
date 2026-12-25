module

public import QSeries.IndefTwo.ThetaHatLin
import Mathlib.Tactic

/-!
# The modular laws of the weight-2 completed indefinite theta function

For positive integers `N₁, N₂`, `c₁, c₂` in the negative cone and any direction `w ∈ ℝ²`, the
completed weight-2 theta function `Θ̂_w(a, b; τ)` of `QSeries.IndefTwo.ThetaHatLin` satisfies

* `thetaHatLin_T`: `Θ̂_w(a, b; τ + 1) = e(−Q(a) − B(a, h))·Θ̂_w(a, a + b + h; τ)`, `h = (1/2, 1/2)`;
* `thetaHatLin_S`: `Θ̂_w(a, b; −1/τ) = τ²·e(B(a, b))/√(N₁N₂)·Σ_{p∈A⁻¹ℤ²/ℤ²} Θ̂_w(−b + p, a; τ)`;
* `thetaHatLin_SL2`: for every `γ = (∗ ∗; c d) ∈ SL₂(ℤ)`,
  `Θ̂_w(a, b; γτ) = (cτ + d)²·Σᵢ κᵢ Θ̂_w(aᵢ, bᵢ; τ)` for a finite family (`LinLaw`).

The S-law is obtained by differentiating Zwegers' S-law `thetaHat_S` of `ϑ̂_{a,b}` in the
characteristics `a` and `b` along `w` (`hasDerivAt_thetaHat_shift`, `hasDerivAt_thetaHat_char`):
with `L`, `G` as in `ThetaHatLin`, the two derivatives give
`L(−1/τ) = τe(B(a,b))/√(N₁N₂)·Σ(τL + G/(2πi))` and `G(−1/τ) = e(B(a,b))/√(N₁N₂)·ΣG`, and
`Θ̂_w = L − G/(4πv)` combines them into the weight-2 law because
`τ/(2πi) − |τ|²/(4πv) = −τ²/(4πv)` (`lin_S_alg`).
-/

@[expose] public section

noncomputable section

open Complex Real ModularGroup Matrix.SpecialLinearGroup QSeries.Modular
open QSeries.Indefinite
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace QSeries.IndefTwo

variable {N1 N2 : ℝ}

lemma gaussC_neg (w c : ℝ × ℝ) (v : ℝ) (r : ℝ × ℝ) :
    gaussC N1 N2 (-w) c v r = -gaussC N1 N2 w c v r := by
  simp only [gaussC, Bf, Prod.fst_neg, Prod.snd_neg]; ring

lemma thetaL_neg (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) :
    thetaL N1 N2 (-w) c1 c2 a b τ = -thetaL N1 N2 w c1 c2 a b τ := by
  rw [thetaL, thetaL, ← tsum_neg]
  congr 1; funext n
  simp only [linL, Bf, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

lemma thetaG_neg (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) :
    thetaG N1 N2 (-w) c1 c2 a b τ = -thetaG N1 N2 w c1 c2 a b τ := by
  rw [thetaG, thetaG, ← tsum_neg]
  congr 1; funext n
  simp only [gaussT, gaussC_neg]; push_cast; ring

/-- **The T-law**: `Θ̂_w(a, b; τ + 1) = e(−Q(a) − B(a, h))·Θ̂_w(a, a + b + h; τ)`,
`h = (1/2, 1/2)`. -/
theorem thetaHatLin_T (N1 N2 : ℕ) (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) :
    thetaHatLin N1 N2 w c1 c2 a b (τ + 1) =
      cexp (-(2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2)))) *
        thetaHatLin N1 N2 w c1 c2 a (a + b + (1 / 2, 1 / 2)) τ := by
  rw [thetaHatLin, thetaHatLin, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [linTerm, Complex.add_im, Complex.one_im, add_zero]
  obtain ⟨k1, hk1⟩ := Int.even_mul_succ_self (n.1 - 1)
  obtain ⟨k2, hk2⟩ := Int.even_mul_succ_self (n.2 - 1)
  have hk : cexp (2 * π * I * ((N2 * k2 - N1 * k1 : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨_, by ring⟩
  have hk1' : ((n.1 : ℂ) * (n.1 - 1)) = 2 * k1 := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hk1; push_cast at this; linear_combination this
  have hk2' : ((n.2 : ℂ) * (n.2 - 1)) = 2 * k2 := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hk2; push_cast at this; linear_combination this
  have e : cexp (2 * π * I * (τ + 1) * Qf N1 N2 (lpt a n)) *
      cexp (2 * π * I * Bf N1 N2 (lpt a n) b) =
      cexp (-(2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2)))) *
        (cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) *
          cexp (2 * π * I * Bf N1 N2 (lpt a n) (a + b + (1 / 2, 1 / 2)))) := by
    have hr : ∀ X Y : ℂ,
        cexp X * Y = cexp X * cexp (2 * π * I * ((N2 * k2 - N1 * k1 : ℤ) : ℂ)) * Y :=
      fun X Y ↦ by rw [hk, mul_one]
    rw [hr]
    simp only [← Complex.exp_add]
    congr 1
    simp only [Qf, Bf, lpt, Prod.fst_add, Prod.snd_add]
    push_cast
    linear_combination (π * I * N1 : ℂ) * hk1' - (π * I * N2 : ℂ) * hk2'
  rw [mul_assoc, e]
  ring

/-- The algebra of the S-law: from the S-law of `ϑ̂` (`eqF`) and its derivatives in `a` (`eqA`)
and `b` (`eqB`), `Θ̂ = L − G/(4πv)` transforms with `τ²`. -/
lemma lin_S_alg (t x y p E0 R L' G' F' SL SG SF Bwb Bwa : ℂ) (htxy : t = x + y * I)
    (hp : p ≠ 0) (hy : y ≠ 0) (hR : R ≠ 0) (ht : t ≠ 0)
    (eqF : F' = -t * E0 / R * SF)
    (eqA : 2 * p * I * (-1 / t) * L' + 2 * p * I * Bwb * F' + G' =
      -t * (E0 * (2 * p * I * Bwb)) / R * SF + -t * E0 / R * (2 * p * I * SL))
    (eqB : 2 * p * I * L' = -t * (E0 * (2 * p * I * Bwa)) / R * SF +
      -t * E0 / R * (-(2 * p * I * t * SL + 2 * p * I * Bwa * SF + SG))) :
    L' - G' / (4 * p * (y / (x ^ 2 + y ^ 2))) = t ^ 2 * E0 / R * (SL - SG / (4 * p * y)) := by
  subst htxy
  have hI : (2 * p * I) ≠ 0 := by simp [hp, I_ne_zero]
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hL : L' = (x + y * I) * E0 / R * ((x + y * I) * SL + SG / (2 * p * I)) := by
    apply mul_left_cancel₀ hI
    rw [eqB]
    field_simp
    ring
  have hG : G' = -(x + y * I) * (E0 * (2 * p * I * Bwb)) / R * SF +
      -(x + y * I) * E0 / R * (2 * p * I * SL) -
      2 * p * I * (-1 / (x + y * I)) * L' - 2 * p * I * Bwb * F' := by
    linear_combination eqA
  rw [hG, hL, eqF]
  field_simp
  ring_nf
  simp only [h3, I_sq]
  ring

lemma hasDerivAt_cexp_Bf (a b w : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (2 * π * I * Bf N1 N2 (a + s • w) b))
      (cexp (2 * π * I * Bf N1 N2 a b) * (2 * π * I * Bf N1 N2 w b)) 0 := by
  have e : (fun s : ℝ ↦ cexp (2 * π * I * Bf N1 N2 (a + s • w) b)) = fun s : ℝ ↦
      cexp (2 * π * I * Bf N1 N2 a b + (2 * π * I * Bf N1 N2 w b) * s + 0 * s ^ 2) := by
    funext s
    simp only [Bf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1; push_cast; ring
  rw [e]
  convert hasDerivAt_cexp_quad (2 * π * I * Bf N1 N2 a b) (2 * π * I * Bf N1 N2 w b) 0 0 using 1
  simp

/-- **The S-law of the weight-2 completed theta function**:
`Θ̂_w(a, b; −1/τ) = τ²·e(B(a, b))/√(N₁N₂)·Σ_{p∈A⁻¹ℤ²/ℤ²} Θ̂_w(−b + p, a; τ)`. -/
theorem thetaHatLin_S (N1 N2 : ℕ) [NeZero N1] [NeZero N2] {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 a b (-1 / τ) =
      τ ^ 2 * cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ) *
        ∑ j : Fin N1, ∑ l : Fin N2,
          thetaHatLin N1 N2 w c1 c2 (-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) a τ := by
  have hN1 : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2 : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; have := hτ; positivity
  set P : Fin N1 → Fin N2 → ℝ × ℝ := fun j l ↦ -b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)
    with hP
  set R : ℂ := (√((N1 : ℝ) * N2) : ℂ) with hR
  set E0 := cexp (2 * π * I * Bf N1 N2 a b) with hE0
  set SF := ∑ j : Fin N1, ∑ l : Fin N2, thetaHat N1 N2 c1 c2 (P j l) a τ with hSF
  set SL := ∑ j : Fin N1, ∑ l : Fin N2, thetaL N1 N2 w c1 c2 (P j l) a τ with hSL
  set SG := ∑ j : Fin N1, ∑ l : Fin N2, thetaG N1 N2 w c1 c2 (P j l) a τ with hSG
  have eqF : thetaHat N1 N2 c1 c2 a b (-1 / τ) = -τ * E0 / R * SF :=
    thetaHat_S N1 N2 h1 h2 a b τ hτ
  -- the derivative in `a`
  have hA1 := hasDerivAt_thetaHat_shift hN1 hN2 h1 h2 w a b (-1 / τ) hτ'
  have hsA : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N1, ∑ l : Fin N2,
      thetaHat N1 N2 c1 c2 (P j l) (a + s • w) τ)
      (∑ j : Fin N1, ∑ l : Fin N2, 2 * π * I * thetaL N1 N2 w c1 c2 (P j l) a τ) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun l _ ↦
      hasDerivAt_thetaHat_char hN1 hN2 h1 h2 w (P j l) a τ hτ
  have hA2 := (((hasDerivAt_cexp_Bf (N1 := N1) (N2 := N2) a b w).const_mul (-τ)).div_const
    R).mul hsA
  have keyA : (fun s : ℝ ↦ thetaHat N1 N2 c1 c2 (a + s • w) b (-1 / τ)) = fun s : ℝ ↦
      -τ * cexp (2 * π * I * Bf N1 N2 (a + s • w) b) / R *
        ∑ j : Fin N1, ∑ l : Fin N2, thetaHat N1 N2 c1 c2 (P j l) (a + s • w) τ :=
    funext fun s ↦ thetaHat_S N1 N2 h1 h2 (a + s • w) b τ hτ
  have eqA := hA1.unique (by rw [keyA]; exact hA2)
  simp only [zero_smul, add_zero, ← Finset.mul_sum] at eqA
  -- the derivative in `b`
  have hB1 := hasDerivAt_thetaHat_char hN1 hN2 h1 h2 w a b (-1 / τ) hτ'
  have hsB : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin N1, ∑ l : Fin N2,
      thetaHat N1 N2 c1 c2 (P j l + s • (-w)) a τ)
      (∑ j : Fin N1, ∑ l : Fin N2, (2 * π * I * τ * thetaL N1 N2 (-w) c1 c2 (P j l) a τ +
        2 * π * I * Bf N1 N2 (-w) a * thetaHat N1 N2 c1 c2 (P j l) a τ +
          thetaG N1 N2 (-w) c1 c2 (P j l) a τ)) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun l _ ↦
      hasDerivAt_thetaHat_shift hN1 hN2 h1 h2 (-w) (P j l) a τ hτ
  have hcB : HasDerivAt (fun s : ℝ ↦ cexp (2 * π * I * Bf N1 N2 a (b + s • w)))
      (E0 * (2 * π * I * Bf N1 N2 w a)) 0 := by
    have := hasDerivAt_cexp_Bf (N1 := N1) (N2 := N2) b a w
    simp only [Bf_comm N1 N2 _ a] at this
    rw [Bf_comm N1 N2 w a]; exact this
  have hB2 := ((hcB.const_mul (-τ)).div_const R).mul hsB
  have keyB : (fun s : ℝ ↦ thetaHat N1 N2 c1 c2 a (b + s • w) (-1 / τ)) = fun s : ℝ ↦
      -τ * cexp (2 * π * I * Bf N1 N2 a (b + s • w)) / R *
        ∑ j : Fin N1, ∑ l : Fin N2, thetaHat N1 N2 c1 c2 (P j l + s • (-w)) a τ := by
    funext s
    rw [thetaHat_S N1 N2 h1 h2 a (b + s • w) τ hτ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    simp only [hP]
    ext <;> simp <;> ring
  have eqB := hB1.unique (by rw [keyB]; exact hB2)
  simp only [zero_smul, add_zero, thetaL_neg, thetaG_neg] at eqB
  have hBn : Bf N1 N2 (-w) a = -Bf N1 N2 w a := by
    simp only [Bf, Prod.fst_neg, Prod.snd_neg]; ring
  simp only [hBn] at eqB
  have hsum : ∑ j : Fin N1, ∑ l : Fin N2,
      (2 * π * I * τ * -thetaL N1 N2 w c1 c2 (P j l) a τ +
        2 * π * I * ((-Bf N1 N2 w a : ℝ) : ℂ) * thetaHat N1 N2 c1 c2 (P j l) a τ +
          -thetaG N1 N2 w c1 c2 (P j l) a τ) =
      -(2 * π * I * τ * SL + 2 * π * I * Bf N1 N2 w a * SF + SG) := by
    simp only [hSL, hSF, hSG, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  rw [hsum] at eqB
  -- assemble
  have hlin : ∑ j : Fin N1, ∑ l : Fin N2, thetaHatLin N1 N2 w c1 c2 (P j l) a τ =
      SL - SG / (4 * π * τ.im) := by
    simp only [hSL, hSG, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦
      thetaHatLin_eq hN1 hN2 h1 h2 w (P j l) a τ hτ
  rw [hlin, thetaHatLin_eq hN1 hN2 h1 h2 w a b (-1 / τ) hτ', im_neg_inv]
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h, Complex.zero_im] at hτ; exact lt_irrefl _ hτ
  have hR0 : R ≠ 0 := by
    rw [hR, Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (mul_pos hN1 hN2)).ne'
  rw [← hE0, ← hSF, ← hSL] at eqA
  rw [← hE0, ← hSF] at eqB
  push_cast
  exact lin_S_alg τ (τ.re : ℂ) (τ.im : ℂ) (π : ℂ) E0 R _ _ _ SL SG SF _ _
    (Complex.re_add_im τ).symm (ofReal_ne_zero.2 pi_ne_zero) (ofReal_ne_zero.2 hτ.ne') hR0 hτ0
    eqF eqA eqB

/-! ### The `SL₂(ℤ)` law -/

/-- `Θ̂_w` satisfies a weight-2 law under `γ`, with finite linear combinations of `Θ̂_w`'s. -/
def LinLaw (N1 N2 : ℕ) (w c1 c2 : ℝ × ℝ) (γ : SL(2, ℤ)) : Prop :=
  ∀ a b : ℝ × ℝ, ∃ (ι : Type) (_ : Fintype ι) (κ : ι → ℂ) (a' b' : ι → ℝ × ℝ), ∀ τ : ℍ,
    thetaHatLin N1 N2 w c1 c2 a b ((γ • τ : ℍ) : ℂ) =
      dnm γ τ ^ 2 * ∑ i, κ i * thetaHatLin N1 N2 w c1 c2 (a' i) (b' i) τ

section SL2

variable {N1 N2 : ℕ} {w c1 c2 : ℝ × ℝ}

lemma linLaw_one : LinLaw N1 N2 w c1 c2 1 := by
  intro a b
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ a, fun _ ↦ b, fun τ ↦ ?_⟩
  simp [dnm]

lemma linLaw_mul {g h : SL(2, ℤ)} (hg : LinLaw N1 N2 w c1 c2 g) (hh : LinLaw N1 N2 w c1 c2 h) :
    LinLaw N1 N2 w c1 c2 (g * h) := by
  intro a b
  obtain ⟨ι, _, κ, a', b', hι⟩ := hg a b
  choose ι' inst κ' a'' b'' hι' using hh
  refine ⟨Σ i, ι' (a' i) (b' i), inferInstance, fun x ↦ κ x.1 * κ' _ _ x.2,
    fun x ↦ a'' _ _ x.2, fun x ↦ b'' _ _ x.2, fun τ ↦ ?_⟩
  rw [mul_smul, hι, dnm_mul, Fintype.sum_sigma]
  simp_rw [hι', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma linLaw_S [NeZero N1] [NeZero N2] (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) :
    LinLaw N1 N2 w c1 c2 S := by
  intro a b
  refine ⟨Fin N1 × Fin N2, inferInstance,
    fun _ ↦ cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ),
    fun x ↦ -b + (((x.1 : ℕ) : ℝ) / N1, ((x.2 : ℕ) : ℝ) / N2), fun _ ↦ a, fun τ ↦ ?_⟩
  have e1 : dnm S τ = τ := by simp [dnm]
  have e2 : ((S • τ : ℍ) : ℂ) = -1 / τ := by rw [coe_smul_eq, e1]; simp
  rw [e1, e2, thetaHatLin_S N1 N2 h1 h2 w a b τ τ.im_pos, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

lemma linLaw_S_inv [NeZero N1] [NeZero N2] (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) :
    LinLaw N1 N2 w c1 c2 S⁻¹ := by
  intro a b
  refine ⟨Fin N1 × Fin N2, inferInstance,
    fun _ ↦ cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ),
    fun x ↦ -b + (((x.1 : ℕ) : ℝ) / N1, ((x.2 : ℕ) : ℝ) / N2), fun _ ↦ a, fun τ ↦ ?_⟩
  obtain ⟨i00, i01, i10, i11⟩ := inv_entries S
  have e1 : dnm S⁻¹ τ = -τ := by simp [dnm, i10, i11]
  have e2 : ((S⁻¹ • τ : ℍ) : ℂ) = -1 / τ := by
    rw [coe_smul_eq, e1, i00, i01]; simp [neg_div]
  rw [e1, e2, thetaHatLin_S N1 N2 h1 h2 w a b τ τ.im_pos, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

lemma linLaw_T : LinLaw N1 N2 w c1 c2 T := by
  intro a b
  refine ⟨Unit, inferInstance,
    fun _ ↦ cexp (-(2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2)))),
    fun _ ↦ a, fun _ ↦ a + b + (1 / 2, 1 / 2), fun τ ↦ ?_⟩
  have e1 : dnm T τ = 1 := by simp [dnm]
  have e2 : ((T • τ : ℍ) : ℂ) = τ + 1 := by rw [coe_smul_eq, e1]; simp
  rw [e1, e2, thetaHatLin_T]
  simp

lemma linLaw_T_inv : LinLaw N1 N2 w c1 c2 T⁻¹ := by
  intro a b
  refine ⟨Unit, inferInstance,
    fun _ ↦ cexp (2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2))),
    fun _ ↦ a, fun _ ↦ b - a - (1 / 2, 1 / 2), fun τ ↦ ?_⟩
  obtain ⟨i00, i01, i10, i11⟩ := inv_entries T
  have e1 : dnm T⁻¹ τ = 1 := by simp [dnm, i10, i11]
  have e2 : ((T⁻¹ • τ : ℍ) : ℂ) = (τ : ℂ) - 1 := by
    rw [coe_smul_eq, e1, i00, i01]; simp; ring
  have hT := thetaHatLin_T N1 N2 w c1 c2 a (b - a - (1 / 2, 1 / 2)) ((τ : ℂ) - 1)
  rw [sub_add_cancel, show a + (b - a - (1 / 2, 1 / 2)) + (1 / 2, 1 / 2) = b by abel] at hT
  rw [e1, e2, Fintype.sum_unique, hT]
  simp only [one_pow, one_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- **The `SL₂(ℤ)` law of `Θ̂_w`**: for every `γ = (∗ ∗; c d) ∈ SL₂(ℤ)` and all characteristics
`a, b`, `Θ̂_w(a, b; γτ) = (cτ + d)²·Σᵢ κᵢ Θ̂_w(aᵢ, bᵢ; τ)` for a finite family `(κᵢ, aᵢ, bᵢ)`. -/
theorem thetaHatLin_SL2 [NeZero N1] [NeZero N2] (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (γ : SL(2, ℤ)) : LinLaw N1 N2 w c1 c2 γ := by
  have hγ : γ ∈ (Subgroup.closure ({S, T} : Set SL(2, ℤ))).toSubmonoid := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  rw [Subgroup.closure_toSubmonoid] at hγ
  induction hγ using Submonoid.closure_induction with
  | one => exact linLaw_one
  | mul g h _ _ hg hh => exact linLaw_mul hg hh
  | mem g hg =>
    rcases hg with hg | hg
    · rcases hg with rfl | rfl
      · exact linLaw_S h1 h2
      · exact linLaw_T
    · rw [Set.mem_inv] at hg
      rcases hg with hg | hg
      · rw [← inv_inv g, hg]; exact linLaw_S_inv h1 h2
      · rw [← inv_inv g, hg]; exact linLaw_T_inv

end SL2

end QSeries.IndefTwo
