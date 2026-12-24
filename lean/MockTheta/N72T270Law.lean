module

public import MockTheta.N72Vig10G
public import QSeries.ClassNumber.OddThetaProduct
import Mathlib.Tactic

/-!
# The Möbius law on `Γ₀(160)` of the function `Ψ` of v247 Theorem 270 (1)

`Ψ = (3/2)(θ₂(20τ)Ĥ(2τ) − N̂_F/480) − 3(θ(10τ)Ĥ(τ) − N̂_G/480) − 2(5P₂ − P₁)` (`n72_ttPsi`),
with the two `ℚ(√10)` Vignéras completions `N̂_F` (`MockTheta.N72Vig10`) and `N̂_G`
(`MockTheta.N72Vig10G`) and the products of odd theta series `P₁ = ψ(2τ)³ψ(5τ)`,
`P₂ = ψ(2τ)ψ(5τ)ψ(10τ)²`, `ψ(aτ) = Σ_{n ≥ 1 odd} q^{an²}` (`n72_ttP1`, `n72_ttP2`), satisfies
for every `γ = (a b; c d) ∈ SL₂(ℤ)` with `160 ∣ c`

  `Ψ(γτ) = (10 / d)·(cτ + d)²·Ψ(τ)`   (`n72_ttPsi_moebius`),

`(10 / d)` the Jacobi symbol of `d mod 40` (`moebChi 10 1 d`).

Every piece has this law: `N̂_F`, `N̂_G` by `QSeries.IndefTwo.thetaHatLin_moebius_chi` (multiplier
`(40 / ±d) = (10 / d)`); the theta pieces through `θ(Mγτ)θ(τ) = (M / d)θ(γτ)θ(Mτ)`
(`QSeries.ClassNumber.th3_scale_moebius`), the same for `Ĥ(Mτ)` with `θ³` and for `ψ(Mτ)`, and
`θ(γτ)⁴ = (cτ + d)²θ(τ)⁴`: the characters are `(5/d)(2/d)`, `(10/d)`, `(2/d)³(5/d)` and
`(2/d)(5/d)(10/d)²`, all equal to `(10 / d)` for `d` prime to `10`.
-/

@[expose] public section

noncomputable section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular MockTheta.N25

namespace MockTheta.N72

/-! ## Characters -/

lemma n72_tt_d_odd {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c) : Odd d :=
  odd_d_of_four_dvd hdet (dvd_trans ⟨40, by norm_num⟩ hc)

lemma n72_tt_d_five {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c) : d % 5 ≠ 0 := by
  obtain ⟨k, rfl⟩ := hc
  intro h
  obtain ⟨e, rfl⟩ : (5 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero h
  have : (5 : ℤ) ∣ 1 := ⟨a * e - 32 * b * k, by linear_combination -hdet⟩
  omega

lemma n72_tt_chi_neg (M : ℕ) (hM : 0 < M) (hneg : moebChi M 1 (-1) = 1) {d : ℤ} (hd : Odd d) :
    moebChi M 1 (-d) = moebChi M 1 d := by
  have h := moebChi_mul M 1 hM one_pos (x := -1) (y := d) ⟨-1, by norm_num⟩ hd
  rw [neg_one_mul] at h
  rw [h, hneg, one_mul]

lemma n72_tt_neg2 : moebChi 2 1 (-1) = 1 := by rw [moebChi]; norm_num
lemma n72_tt_neg5 : moebChi 5 1 (-1) = 1 := by rw [moebChi]; norm_num
lemma n72_tt_neg10 : moebChi 10 1 (-1) = 1 := by rw [moebChi]; norm_num
lemma n72_tt_one10 : moebChi 10 1 1 = 1 := by rw [moebChi]; norm_num

/-- `(2 / d)(5 / d) = (10 / d)`. -/
lemma n72_tt_chi_2_5 {d : ℤ} (hd : Odd d) :
    moebChi 2 1 d * moebChi 5 1 d = moebChi 10 1 d := by
  rw [moebChi_eq_jacobi_of_dvd (L := 10) ⟨5, rfl⟩ (by norm_num) hd,
    moebChi_eq_jacobi_of_dvd (L := 10) ⟨2, rfl⟩ (by norm_num) hd,
    moebChi_eq_jacobi_of_dvd (L := 10) (dvd_refl _) (by norm_num) hd, ← jacobiSym.mul_left]
  norm_num

/-- `(10 / d)² = 1` for `d` prime to `10`. -/
lemma n72_tt_chi10_sq {d : ℤ} (hd : Odd d) (h5 : d % 5 ≠ 0) : moebChi 10 1 d ^ 2 = 1 := by
  rw [moebChi_eq_jacobi_of_dvd (L := 10) (dvd_refl _) (by norm_num) hd]
  refine jacobiSym.sq_one ?_
  set n := (d % ((4 * 10 : ℕ) : ℤ)).toNat with hn
  have hn' : (n : ℤ) = d % 40 := by
    rw [hn, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]; norm_num
  rw [← Int.isCoprime_iff_gcd_eq_one]
  have h2 : IsCoprime (2 : ℤ) n := ⟨-((n : ℤ) / 2), 1, by obtain ⟨t, rfl⟩ := hd; omega⟩
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  have h5' : IsCoprime (5 : ℤ) n :=
    (Prime.coprime_iff_not_dvd hp).2 (by rintro ⟨t, ht⟩; omega)
  have := h2.mul_left h5'
  norm_num at this ⊢
  exact this

/-- `(40 / d) = (10 / d)` for odd `d`. -/
lemma n72_tt_chi40 {d : ℤ} (hd : Odd d) : moebChi 40 1 d = moebChi 10 1 d := by
  have h := moebChi_four_mul (M := 10) (by norm_num) hd
  norm_num at h
  exact h

/-- The multiplier `moebChiD` of `thetaHatLin_moebius_chi` for `N₁N₂ = 40` is `(10 / d)`. -/
lemma n72_tt_chiD (N1 N2 : ℕ) (hN : ∀ x, moebChi N1 N2 x = moebChi 40 1 x) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (hc : 160 ∣ c) : moebChiD N1 N2 c d = moebChi 10 1 d := by
  have hd := n72_tt_d_odd hdet hc
  unfold moebChiD
  by_cases hc0 : c = 0
  · subst hc0
    have had : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [n72_tt_one10]
    · simp [n72_tt_neg10]
  · simp only [hc0, ↓reduceIte]
    split_ifs
    · rw [hN, n72_tt_chi40 hd]
    · rw [hN, n72_tt_chi40 hd.neg, n72_tt_chi_neg 10 (by norm_num) n72_tt_neg10 hd]

/-! ## The laws of the pieces -/

/-- **The law of `N̂_e`** (`e = 0, 1`) on `Γ₀(160)`. -/
theorem n72_taNe_moebius (e : ℤ) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taNe e ((a * τ + b) / (c * τ + d)) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * n72_taNe e τ := by
  have h := thetaHatLin_moebius_chi 10 4 (by decide) (by decide) n72_tac1_negCone
    n72_tac2_negCone n72_taw e 0 hdet (dvd_trans (by norm_num) hc) (dvd_trans (by norm_num) hc)
    (dvd_trans (by norm_num) hc) (dvd_mul_of_dvd_right (dvd_trans (by norm_num) hc) _)
    (by simp) τ hτ
  rw [n72_tt_chiD 10 4 (fun x ↦ by unfold moebChi; norm_num) hdet hc] at h
  exact h

/-- **The law of `N̂_F = (N̂₀ − N̂₁)/2`** on `Γ₀(160)`. -/
theorem n72_taN_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taN ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_taN τ := by
  rw [n72_taN, n72_taN, n72_taNe_moebius 0 hdet hc τ hτ, n72_taNe_moebius 1 hdet hc τ hτ]
  ring

/-- **The law of `N̂_G`** on `Γ₀(160)`. -/
theorem n72_tbN_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    n72_tbN ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_tbN τ := by
  have h := thetaHatLin_moebius_chi 20 2 (by decide) (by decide) n72_tbc1_negCone
    n72_tbc2_negCone n72_tbw 0 0 hdet (dvd_trans (by norm_num) hc) (dvd_trans (by norm_num) hc)
    (dvd_trans (by norm_num) hc) (by simp) (by simp) τ hτ
  rw [n72_tt_chiD 20 2 (fun x ↦ by unfold moebChi; norm_num) hdet hc] at h
  exact h

/-- **The law of `θ₂(20τ)Ĥ(2τ)`** on `Γ₀(160)`. -/
theorem n72_taThZ_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_taTh ((a * τ + b) / (c * τ + d)) * zagierHat (2 * ((a * τ + b) / (c * τ + d))) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * (n72_taTh τ * zagierHat (2 * τ)) := by
  have hd := n72_tt_d_odd hdet hc
  have h5 := th3_scale_moebius (M := 5) (by norm_num) n72_tt_neg5 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h20 := th3_scale_moebius (M := 20) (by norm_num) (by rw [moebChi]; norm_num) hdet
    (dvd_trans (by norm_num) hc) hτ
  have hZ := zagierHat_scale_moebius (M := 2) (by norm_num) n72_tt_neg2 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h4 := th3_pow_four_G4 hdet (dvd_trans (by norm_num) hc) hτ
  have h205 : moebChi 20 1 d = moebChi 5 1 d := by
    have h := moebChi_four_mul (M := 5) (by norm_num) hd
    norm_num at h; exact h
  have hχ : (moebChi 2 1 d : ℂ) * moebChi 5 1 d = moebChi 10 1 d := by
    exact_mod_cast n72_tt_chi_2_5 hd
  rw [h205] at h20
  push_cast at h5 h20 hZ
  rw [n72_taTh, n72_taTh]
  have hθ := th3_ne_zero hτ
  refine mul_right_cancel₀ (pow_ne_zero 4 hθ) ?_
  set Y := th3 ((a * τ + b) / (c * τ + d))
  set Hg := zagierHat (2 * ((a * τ + b) / (c * τ + d)))
  linear_combination (Hg * th3 τ ^ 3) * h5 - (Hg * th3 τ ^ 3) * h20 +
    ((moebChi 5 1 d : ℂ) * Y * (th3 (5 * τ) - th3 (20 * τ))) * hZ +
    (Y ^ 4 * (th3 (5 * τ) - th3 (20 * τ)) * zagierHat (2 * τ)) * hχ +
    ((moebChi 10 1 d : ℂ) * (th3 (5 * τ) - th3 (20 * τ)) * zagierHat (2 * τ)) * h4

/-- **The law of `θ(10τ)Ĥ(τ)`** on `Γ₀(160)`. -/
theorem n72_tbThZ_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    th3 (10 * ((a * τ + b) / (c * τ + d))) * zagierHat ((a * τ + b) / (c * τ + d)) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * (th3 (10 * τ) * zagierHat τ) := by
  have h10 := th3_scale_moebius (M := 10) (by norm_num) n72_tt_neg10 hdet
    (dvd_trans (by norm_num) hc) hτ
  have hZ := zagierHat_Gamma0_four hdet (dvd_trans (by norm_num) hc) hτ
  have h4 := th3_pow_four_G4 hdet (dvd_trans (by norm_num) hc) hτ
  push_cast at h10
  have hθ := th3_ne_zero hτ
  refine mul_right_cancel₀ (pow_ne_zero 4 hθ) ?_
  set Y := th3 ((a * τ + b) / (c * τ + d))
  set Hg := zagierHat ((a * τ + b) / (c * τ + d))
  linear_combination (Hg * th3 τ ^ 3) * h10 + ((moebChi 10 1 d : ℂ) * Y * th3 (10 * τ)) * hZ +
    ((moebChi 10 1 d : ℂ) * th3 (10 * τ) * zagierHat τ) * h4

/-- `P₁ = ψ(2τ)³ψ(5τ)`. -/
def n72_ttP1 (τ : ℂ) : ℂ := oddTh (2 * τ) * oddTh (2 * τ) * (oddTh (2 * τ) * oddTh (5 * τ))

/-- `P₂ = ψ(2τ)ψ(5τ)ψ(10τ)²`. -/
def n72_ttP2 (τ : ℂ) : ℂ := oddTh (2 * τ) * oddTh (5 * τ) * (oddTh (10 * τ) * oddTh (10 * τ))

/-- **The law of `P₁`** on `Γ₀(160)`. -/
theorem n72_ttP1_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_ttP1 ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_ttP1 τ := by
  have hd := n72_tt_d_odd hdet hc
  have h2 := oddTh_scale_moebius (M := 2) (by norm_num) n72_tt_neg2 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h5 := oddTh_scale_moebius (M := 5) (by norm_num) n72_tt_neg5 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h4 := th3_pow_four_G4 hdet (dvd_trans (by norm_num) hc) hτ
  have hχ : (moebChi 2 1 d : ℂ) * moebChi 5 1 d = moebChi 10 1 d := by
    exact_mod_cast n72_tt_chi_2_5 hd
  have hcube := moebChi_cube 2 1 d
  push_cast at h2 h5
  have hθ := th3_ne_zero hτ
  rw [n72_ttP1, n72_ttP1]
  refine mul_right_cancel₀ (pow_ne_zero 4 hθ) ?_
  set Y := th3 ((a * τ + b) / (c * τ + d))
  set x := (a * τ + b) / (c * τ + d)
  set u := oddTh (2 * x) * th3 τ
  set u' := (moebChi 2 1 d : ℂ) * (Y * oddTh (2 * τ))
  set v' := (moebChi 5 1 d : ℂ) * (Y * oddTh (5 * τ))
  set P := oddTh (2 * τ) * oddTh (2 * τ) * (oddTh (2 * τ) * oddTh (5 * τ))
  linear_combination ((u ^ 2 + u * u' + u' ^ 2) * (oddTh (5 * x) * th3 τ)) * h2 + u' ^ 3 * h5 +
    ((moebChi 5 1 d : ℂ) * Y ^ 4 * P) * hcube + (Y ^ 4 * P) * hχ +
    ((moebChi 10 1 d : ℂ) * P) * h4

/-- **The law of `P₂`** on `Γ₀(160)`. -/
theorem n72_ttP2_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_ttP2 ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_ttP2 τ := by
  have hd := n72_tt_d_odd hdet hc
  have h2 := oddTh_scale_moebius (M := 2) (by norm_num) n72_tt_neg2 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h5 := oddTh_scale_moebius (M := 5) (by norm_num) n72_tt_neg5 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h10 := oddTh_scale_moebius (M := 10) (by norm_num) n72_tt_neg10 hdet
    (dvd_trans (by norm_num) hc) hτ
  have h4 := th3_pow_four_G4 hdet (dvd_trans (by norm_num) hc) hτ
  have hχ : (moebChi 2 1 d : ℂ) * moebChi 5 1 d = moebChi 10 1 d := by
    exact_mod_cast n72_tt_chi_2_5 hd
  have hsq : (moebChi 10 1 d : ℂ) ^ 2 = 1 := by
    exact_mod_cast n72_tt_chi10_sq hd (n72_tt_d_five hdet hc)
  push_cast at h2 h5 h10
  have hθ := th3_ne_zero hτ
  rw [n72_ttP2, n72_ttP2]
  refine mul_right_cancel₀ (pow_ne_zero 4 hθ) ?_
  set Y := th3 ((a * τ + b) / (c * τ + d))
  set x := (a * τ + b) / (c * τ + d)
  set u' := (moebChi 2 1 d : ℂ) * (Y * oddTh (2 * τ))
  set v := oddTh (5 * x) * th3 τ
  set v' := (moebChi 5 1 d : ℂ) * (Y * oddTh (5 * τ))
  set z := oddTh (10 * x) * th3 τ
  set z' := (moebChi 10 1 d : ℂ) * (Y * oddTh (10 * τ))
  set P := oddTh (2 * τ) * oddTh (5 * τ) * (oddTh (10 * τ) * oddTh (10 * τ))
  linear_combination (v * z ^ 2) * h2 + (u' * z ^ 2) * h5 + (u' * v' * (z + z')) * h10 +
    ((moebChi 2 1 d : ℂ) * moebChi 5 1 d * Y ^ 4 * P) * hsq + (Y ^ 4 * P) * hχ +
    ((moebChi 10 1 d : ℂ) * P) * h4

/-! ## The function `Ψ` -/

/-- `Ψ = (3/2)(θ₂(20τ)Ĥ(2τ) − N̂_F/480) − 3(θ(10τ)Ĥ(τ) − N̂_G/480) − 2(5P₂ − P₁)`. -/
def n72_ttPsi (τ : ℂ) : ℂ :=
  3 / 2 * (n72_taTh τ * zagierHat (2 * τ) - n72_taN τ / 480) -
    3 * (th3 (10 * τ) * zagierHat τ - n72_tbN τ / 480) - 2 * (5 * n72_ttP2 τ - n72_ttP1 τ)

/-- **The Möbius law of `Ψ` on `Γ₀(160)`**: for `ad − bc = 1` with `160 ∣ c`,
`Ψ(γτ) = (10 / d)(cτ + d)²Ψ(τ)`, `(10 / d)` the Jacobi symbol of `d mod 40`. -/
theorem n72_ttPsi_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 160 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n72_ttPsi ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_ttPsi τ := by
  rw [n72_ttPsi, n72_ttPsi, n72_taThZ_moebius hdet hc hτ, n72_taN_moebius hdet hc τ hτ,
    n72_tbThZ_moebius hdet hc hτ, n72_tbN_moebius hdet hc τ hτ, n72_ttP1_moebius hdet hc hτ,
    n72_ttP2_moebius hdet hc hτ]
  ring

end MockTheta.N72
