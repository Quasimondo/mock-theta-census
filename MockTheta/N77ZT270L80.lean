module

public import MockTheta.N77RT270V
public import MockTheta.N77RT270L
import Mathlib.Tactic

/-!
# v247 Theorem 270, step (ii): the law of `N̂` and of `F₁₀` on `Γ₀(80)`

For `γ = (a b; c d) ∈ SL₂(ℤ)` with `80 ∣ c` (not only `160 ∣ c`):

  `N̂_e(γτ) = (10 / d)·(cτ + d)²·N̂_e(τ)`, `e = 0, 1`   (`n77_zz_taNe_moebius80`),

hence the same for `N̂ = (N̂₀ − N̂₁)/2` (`n77_zz_taN_moebius80`) and, with the law of
`G₁₀ = ½θ₂(20τ)Ĥ(2τ)` on `Γ₀(80)` (`n77_rr_G10_moebius`), for the Sturm series
`F = Σ_{D≥1} c_D(π_hol G₁₀)qᴰ = (θ₂(20τ)Ĥ(2τ) − N̂/480)/2` (`n77_zz_Fproj_moebius80`).

The proof: the direct Möbius law `QSeries.IndefTwo.thetaHatLin_moebius` needs only
`2N₁, 2N₂ ∣ c` (`N₁ = 10`, `N₂ = 4`), with the constant `K = T₁·conj(T₂)/(c√40)` of two twisted
Gauss sums; `QSeries.IndefTwo.moebKpos_eq` evaluates it as
`e^{−πia·ε²c/40}·(40 / a)` (`ε = e`), which is `(40 / a)` for `80 ∣ c`. The Weil
representation enters only through these Gauss sums: the extra coset `(1 0; 80 1)` of
`Γ₀(160)` in `Γ₀(80)` acts on both twists `e = 0, 1` by the same constant. Finally
`(40 / a) = (10 / a) = (10 / d)` since `ad ≡ 1 (mod 80)`.
-/

@[expose] public section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular

noncomputable section

namespace MockTheta.N77

open MockTheta.N72

/-- `a` is odd and prime to `5` if `ad − bc = 1` with `10 ∣ c`. -/
lemma n77_zz_a_odd5 {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 10 ∣ c) :
    Odd a ∧ a % 5 ≠ 0 := by
  obtain ⟨k, rfl⟩ := hc
  refine ⟨?_, ?_⟩
  · rcases Int.even_or_odd a with ⟨t, rfl⟩ | h
    · exfalso; have : (2 : ℤ) ∣ 1 := ⟨t * d - 5 * b * k, by linear_combination -hdet⟩
      omega
    · exact h
  · intro h
    obtain ⟨t, rfl⟩ : (5 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero h
    have : (5 : ℤ) ∣ 1 := ⟨t * d - 2 * b * k, by linear_combination -hdet⟩
    omega

/-- `(40 / a) = (10 / d)` if `ad − bc = 1` with `80 ∣ c`. -/
lemma n77_zz_chi_ad {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c) :
    moebChi 10 4 a = moebChi 10 1 d := by
  obtain ⟨ha, ha5⟩ := n77_zz_a_odd5 hdet (dvd_trans (by norm_num) hc)
  have hdet' : d * a - (-b) * (-c) = 1 := by linarith
  have hd := (n77_zz_a_odd5 hdet' ((dvd_neg).2 (dvd_trans (by norm_num) hc))).1
  have h1 : moebChi 10 4 a = moebChi 40 1 a := by unfold moebChi; norm_num
  rw [h1, n72_tt_chi40 ha]
  have hmul := moebChi_mul 10 1 (by norm_num) one_pos ha hd
  have hcong : moebChi 10 1 (a * d) = moebChi 10 1 1 := by
    refine moebChi_congr 10 1 ?_
    obtain ⟨k, rfl⟩ := hc
    have : a * d = 1 + 40 * (2 * b * k) := by linear_combination hdet
    rw [this]; norm_num
  rw [hcong, n72_tt_one10] at hmul
  have hsq := n72_tt_chi10_sq ha ha5
  have e : moebChi 10 1 d = moebChi 10 1 a * (moebChi 10 1 a * moebChi 10 1 d) := by
    rw [← mul_assoc, ← sq, hsq, one_mul]
  rw [e, ← hmul, mul_one]

/-- The constant `moebKpos` at `80 ∣ C`: `(40 / a)`. -/
lemma n77_zz_moebKpos80 (e : ℤ) {a b d : ℤ} {C : ℕ} (hC : 0 < C) (hdet : a * d - b * C = 1)
    (h80 : (80 : ℤ) ∣ C) : moebKpos 10 4 e 0 a C = moebChi 10 4 a := by
  rw [moebKpos_eq 10 4 (by norm_num) (by norm_num) e 0 C hC hdet (dvd_trans (by norm_num) h80)
    (dvd_trans (by norm_num) h80)]
  obtain ⟨k, hk⟩ := h80
  have hCk : (C : ℂ) = 80 * k := by exact_mod_cast hk
  have hexp : cexp (-(π * I * a * (e ^ 2 * C / (10 : ℕ) - (0 : ℤ) ^ 2 * C / (4 : ℕ))) / 4) =
      1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨-(a * e ^ 2 * k), ?_⟩
    rw [hCk]; push_cast; ring
  push_cast at hexp ⊢
  rw [hexp, one_mul]

/-- **The law of `N̂_e`** (`e = 0, 1`) on `Γ₀(80)`. -/
theorem n77_zz_taNe_moebius80 (e : ℤ) {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taNe e ((a * τ + b) / (c * τ + d)) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * n72_taNe e τ := by
  have h := thetaHatLin_moebius 10 4 (by decide) (by decide) n72_tac1_negCone
    n72_tac2_negCone n72_taw e 0 hdet (dvd_trans (by norm_num) hc) (dvd_trans (by norm_num) hc)
    τ hτ
  have h' : n72_taNe e ((a * τ + b) / (c * τ + d)) =
      (c * τ + d) ^ 2 * moebK 10 4 e 0 a c * n72_taNe e τ := h
  rw [h']
  have hK : moebK 10 4 e 0 a c = moebChi 10 1 d := by
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · simp only [moebK, show ¬ (0 < c) by omega, hc0, ↓reduceIte]
      obtain ⟨C, hC⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -c by omega)
      rw [hC, Int.toNat_natCast]
      have hdet' : (-a) * (-d) - (-b) * C = 1 := by rw [← hC]; linarith
      have h80 : (80 : ℤ) ∣ C := by rw [← hC]; exact (dvd_neg).2 hc
      rw [n77_zz_moebKpos80 e (by omega) hdet' h80]
      have hdet'' : (-a) * (-d) - (-b) * (-c) = 1 := by linarith
      rw [n77_zz_chi_ad hdet'' ((dvd_neg).2 hc)]
      have hd := (n77_zz_a_odd5 (show d * a - b * c = 1 by linarith)
        ((dvd_trans (by norm_num) hc))).1
      exact_mod_cast n72_tt_chi_neg 10 (by norm_num) n72_tt_neg10 hd
    · have had : a * d = 1 := by linarith
      simp only [moebK, lt_irrefl, ↓reduceIte]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp [n72_tt_one10]
      · simp [n72_tt_neg10]
    · simp only [moebK, hc0, ↓reduceIte]
      obtain ⟨C, rfl⟩ := Int.eq_ofNat_of_zero_le hc0.le
      rw [Int.toNat_natCast, n77_zz_moebKpos80 e (by omega) hdet hc, n77_zz_chi_ad hdet hc]
  rw [hK]; ring

/-- **The law of `N̂ = (N̂₀ − N̂₁)/2`** on `Γ₀(80)`. -/
theorem n77_zz_taN_moebius80 {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    n72_taN ((a * τ + b) / (c * τ + d)) = moebChi 10 1 d * (c * τ + d) ^ 2 * n72_taN τ := by
  rw [n72_taN, n72_taN, n77_zz_taNe_moebius80 0 hdet hc τ hτ,
    n77_zz_taNe_moebius80 1 hdet hc τ hτ]
  ring

/-- `θ₂(20τ)Ĥ(2τ) = 2G₁₀(τ)`. -/
lemma n77_zz_taThZ_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n72_taTh τ * zagierHat (2 * τ) = 2 * n77_rr_G10 τ := by
  rw [n77_rr_G10, n77_rr_th_eq hτ, n72_taTh]; ring

/-- **The law of the Sturm series on `Γ₀(80)`**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `80 ∣ c`,
`F(γτ) = (10 / d)·(cτ + d)²·F(τ)`, `F = Σ_{D≥1} c_D(π_hol G₁₀)qᴰ`. -/
theorem n77_zz_Fproj_moebius80 {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n77_rr_Fproj ((a * τ + b) / (c * τ + d)) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * n77_rr_Fproj τ := by
  have hw := im_moebius_pos hdet hτ
  rw [n77_rr_Fproj, n77_rr_Fproj, (n77_rr_hasSum_proj hw).tsum_eq,
    (n77_rr_hasSum_proj hτ).tsum_eq, n77_zz_taThZ_eq hw, n77_zz_taThZ_eq hτ,
    n77_rr_G10_moebius hdet hc hτ, n77_zz_taN_moebius80 hdet hc τ hτ]
  ring

end MockTheta.N77
