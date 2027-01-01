module

public import MockTheta.N77RT270
public import MockTheta.N72T270Law
import Mathlib.Tactic

/-!
# v247 Theorem 270: the weight-2 law of `G₁₀ = ½θ₂(20τ)Ĥ(2τ)` on `Γ₀(80)` with character `χ₄₀`

For every `γ = (a b; c d) ∈ SL₂(ℤ)` with `80 ∣ c` and `τ ∈ ℍ`,

  `G₁₀(γτ) = (10 / d)·(cτ + d)²·G₁₀(τ)`   (`n77_rr_G10_moebius`),

`(10 / d)` the Jacobi symbol of `d mod 40` (`moebChi 10 1 d`, the character `χ₄₀` of the text).
So `G₁₀` is a non-holomorphic modular form of weight `2` on `Γ₀(80)` with character `χ₄₀`, the
input of the holomorphic projection in v247 Theorem 270. The proof is that of
`N72.n72_taThZ_moebius` (stated there for `160 ∣ c`): Shimura's law for `θ(5τ)`, `θ(20τ)`
(`QSeries.ClassNumber.th3_scale_moebius`, `4·20 ∣ c`), Zagier's law for `Ĥ(2τ)`
(`zagierHat_scale_moebius`) and `θ(γτ)⁴ = (cτ + d)²θ(τ)⁴`; `½θ₂(20τ) = (θ(5τ) − θ(20τ))/2`
(`n77_rr_th_eq`).
-/

@[expose] public section

open Complex Real Finset
open QSeries.IndefTwo QSeries.Indefinite QSeries.ClassNumber QSeries.Modular

noncomputable section

namespace MockTheta.N77

open MockTheta.N72

/-- `½θ₂(20τ) = Σ_{j ≥ 1 odd} q^{5j²} = (θ(5τ) − θ(20τ))/2`. -/
theorem n77_rr_th_eq {τ : ℂ} (hτ : 0 < τ.im) :
    n77_rr_th τ = (th3 (5 * τ) - th3 (20 * τ)) / 2 := by
  have h5 : 0 < (5 * τ).im := by simp; linarith
  have h := hasSum_oddTh h5
  rw [show 4 * (5 * τ) = 20 * τ by ring] at h
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun x y hxy ↦ by
    simp only at hxy; omega
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
      (if n % 2 = 1 then cexp (2 * π * I * (5 * τ) * (n : ℂ) ^ 2) else 0) = 0 := by
    intro n hn
    exact ite_eq_right_iff.2 fun h1 ↦ (hn ⟨n / 2, by simp only; omega⟩).elim
  have h2 := (hinj.hasSum_iff hsupp).2 h
  rw [n77_rr_th]
  refine (HasSum.tsum_eq ?_)
  convert h2 using 1
  funext k
  have hk : (2 * k + 1) % 2 = 1 := by omega
  simp only [Function.comp_apply, n77_rr_thTerm, hk, ite_true]
  congr 1
  push_cast; ring

/-- **The law of `G₁₀` on `Γ₀(80)`**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `80 ∣ c`,
`G₁₀(γτ) = (10 / d)·(cτ + d)²·G₁₀(τ)`.

Scope: `G₁₀ = n77_rr_G10 = ½θ₂(20τ)·Ĥ(2τ)` with `Ĥ = zagierHat`; `χ₄₀(d) = (10 / d)` is
`moebChi 10 1 d`. This is the transformation law of the input of `π_hol`; the projection theorem
(that `π_hol` of such a form of moderate growth lies in `M₂(Γ₀(80), χ₄₀)`) is not formalised. -/
theorem n77_rr_G10_moebius {a b c d : ℤ} (hdet : a * d - b * c = 1) (hc : 80 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    n77_rr_G10 ((a * τ + b) / (c * τ + d)) =
      moebChi 10 1 d * (c * τ + d) ^ 2 * n77_rr_G10 τ := by
  have hd := odd_d_of_four_dvd hdet (dvd_trans (by norm_num) hc)
  have hw := im_moebius_pos hdet hτ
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
  rw [n77_rr_G10, n77_rr_G10, n77_rr_th_eq hw, n77_rr_th_eq hτ]
  have hθ := th3_ne_zero hτ
  refine mul_right_cancel₀ (pow_ne_zero 4 hθ) ?_
  set Y := th3 ((a * τ + b) / (c * τ + d))
  set Hg := zagierHat (2 * ((a * τ + b) / (c * τ + d)))
  linear_combination (Hg * th3 τ ^ 3 / 2) * h5 - (Hg * th3 τ ^ 3 / 2) * h20 +
    ((moebChi 5 1 d : ℂ) * Y * (th3 (5 * τ) - th3 (20 * τ)) / 2) * hZ +
    (Y ^ 4 * (th3 (5 * τ) - th3 (20 * τ)) * zagierHat (2 * τ) / 2) * hχ +
    ((moebChi 10 1 d : ℂ) * (th3 (5 * τ) - th3 (20 * τ)) * zagierHat (2 * τ) / 2) * h4

end MockTheta.N77
