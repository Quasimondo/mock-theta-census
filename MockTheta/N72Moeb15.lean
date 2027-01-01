module

public import MockTheta.N72Vig15
public import QSeries.IndefTwo.MoebiusGauss
import Mathlib.Tactic

/-!
# The Möbius law of `N̂` on `Γ₀(240)`

For the `ℚ(√15)` instance `N̂ = Θ̂^{c₁,c₂}_{w; 0, b}` of `MockTheta.N72Vig15` (`n72_vN`,
`Q = 15y² − x²`, `N₁ = 30`, `N₂ = 2`, the character `(−1)^y` is the twist `b = (1/60, 0)`),
the generic law `QSeries.IndefTwo.thetaHatLin_moebius_chi` gives (`n72_vN_moebius`): for every
`γ = (a b; c d) ∈ SL₂(ℤ)` with `240 ∣ c`,

  `N̂(γτ) = χ(d)·(cτ + d)²·N̂(τ)`,   `χ(d) = (60 / d)` (`moebChi 30 2 d`),

the Jacobi symbol of the residue of `d` mod `240`; so the multiplier depends only on
`d mod 240` (`moebChi_congr`), and is `1` for `d ≡ 1 mod 240` (`n72_vN_moebius_one`). The
level `240 = 8N₁ = 4N₁N₂` makes the twist phase `e^{−πiac/120}` trivial; `χ(−d) = χ(d)`
(`n72_chi_neg`) because `(60 / 239) = 1`.
-/

@[expose] public section

noncomputable section

open Complex QSeries.IndefTwo QSeries.Indefinite

namespace MockTheta.N72

lemma n72_vb_eq : n72_vb = twistV 30 2 1 0 := by
  simp only [n72_vb, twistV]; ext <;> norm_num

/-- `χ(−1) = (60 / 239) = 1`. -/
lemma n72_chi_neg_one : moebChi 30 2 (-1) = 1 := by
  rw [moebChi]; norm_num

lemma n72_chi_one : moebChi 30 2 1 = 1 := by
  rw [moebChi]; norm_num

/-- `χ(−d) = χ(d)` for odd `d`. -/
lemma n72_chi_neg {d : ℤ} (hd : Odd d) : moebChi 30 2 (-d) = moebChi 30 2 d := by
  have h := moebChi_mul 30 2 (by norm_num) (by norm_num) (x := -1) (y := d) ⟨-1, by norm_num⟩ hd
  rw [neg_one_mul] at h
  rw [h, n72_chi_neg_one, one_mul]

/-- **The Möbius law of `N̂` on `Γ₀(240)`**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `240 ∣ c`,
`N̂(γτ) = χ(d)·(cτ + d)²·N̂(τ)` with `χ(d) = (60 / d)` the Jacobi symbol of `d mod 240`. -/
theorem n72_vN_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 240 ∣ c) (τ : ℂ)
    (hτ : 0 < τ.im) :
    n72_vN ((a * τ + b) / (c * τ + d)) = moebChi 30 2 d * (c * τ + d) ^ 2 * n72_vN τ := by
  have h := thetaHatLin_moebius_chi 30 2 (by decide) (by decide) n72_vc1_negCone
    n72_vc2_negCone n72_vw 1 0 hdet (dvd_trans (by norm_num) hc) (dvd_trans (by norm_num) hc)
    (dvd_trans (by norm_num) hc) (by simpa using hc) (by simp) τ hτ
  simp only [Nat.cast_ofNat] at h
  rw [← n72_vb_eq] at h
  simp only [n72_vN]
  rw [h]
  congr 2
  have hd : Odd d := by
    obtain ⟨k, hk⟩ := hc
    rcases Int.even_or_odd d with ⟨j, hj⟩ | h
    · exfalso
      have : (2 : ℤ) ∣ 1 := ⟨a * j - b * 120 * k, by rw [← hdet, hj, hk]; ring⟩
      omega
    · exact h
  unfold moebChiD
  by_cases hc0 : c = 0
  · subst hc0
    have had : a * d = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [n72_chi_one]
    · simp [n72_chi_neg_one]
  · simp only [hc0, ↓reduceIte]
    split_ifs
    · rfl
    · exact_mod_cast n72_chi_neg hd

/-- On `Γ₁(240)` the multiplier is `1`: for `γ = (a b; c d)` with `240 ∣ c` and
`d ≡ 1 mod 240`, `N̂(γτ) = (cτ + d)²·N̂(τ)`. -/
theorem n72_vN_moebius_one {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 240 ∣ c)
    (hd : d % 240 = 1) (τ : ℂ) (hτ : 0 < τ.im) :
    n72_vN ((a * τ + b) / (c * τ + d)) = (c * τ + d) ^ 2 * n72_vN τ := by
  rw [n72_vN_moebius hdet hc τ hτ, moebChi_congr 30 2 (y := 1) (by norm_num [hd]), n72_chi_one]
  push_cast
  ring

end MockTheta.N72
