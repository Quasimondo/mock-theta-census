module

public import QSeries.ClassNumber.ZagierModular
public import QSeries.ClassNumber.KroneckerHurwitzOdd
import Mathlib.Tactic

/-!
# Zagier's theorem without hypotheses

The odd Kronecker–Hurwitz relation (`classSum_odd`) discharges the hypothesis `KHOdd` of
`QSeries.ClassNumber.ZagierModular`: `Ĥ(τ) = Σ H(n)qⁿ + (1/(16π√v))Σ_x β(4πx²v)q^{−x²}` satisfies
`Ĥ(γτ)θ(τ)³ = θ(γτ)³Ĥ(τ)` for every `γ ∈ Γ₀(4)` (`zagierHat_Gamma0_four`), with the explicit
multiplier `((−i(cτ + d)/(2k))^{1/2} g(a, 2k))³` for `c = 4k > 0` (`zagierHat_moebius_four`).
-/

@[expose] public section

open Complex QSeries.Indefinite QSeries.Modular
open scoped ArithmeticFunction.sigma

namespace QSeries.ClassNumber

/-- The odd Kronecker–Hurwitz relation in the form `KHOdd`. -/
theorem khOdd : KHOdd := by
  intro M hM
  have h0 : 0 < M := hM.pos
  have h1 : M % 2 = 1 := Nat.odd_iff.1 hM
  exact classSum_odd h0 h1

/-- **Zagier's theorem**: for `γ = (a b; c d) ∈ SL₂(ℤ)` with `4 ∣ c` and `Im τ > 0`,
`Ĥ(γτ)θ(τ)³ = θ(γτ)³Ĥ(τ)`. -/
theorem zagierHat_Gamma0_four {a b c d : ℤ} (hdet : a * d - b * c = 1) (h4 : 4 ∣ c)
    {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat ((a * τ + b) / (c * τ + d)) * th3 τ ^ 3 =
      th3 ((a * τ + b) / (c * τ + d)) ^ 3 * zagierHat τ :=
  zagierHat_G4 khOdd hdet h4 hτ

/-- **Zagier's theorem with the multiplier**: for `c = 4k > 0`,
`Ĥ(γτ) = ((−i(cτ + d)/(2k))^{1/2} g(a, 2k))³ Ĥ(τ)`. -/
theorem zagierHat_moebius_four {a b d : ℤ} {k : ℕ} (hk : 0 < k)
    (hdet : a * d - b * (4 * k) = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat ((a * τ + b) / (((4 * k : ℤ) : ℂ) * τ + d)) =
      ((-I * ((((4 * k : ℤ) : ℂ) * τ + d) / ((2 * k : ℕ) : ℂ))) ^ (1 / 2 : ℂ) *
        QSeries.Modular.gaussQ a (2 * k)) ^ 3 * zagierHat τ :=
  zagierHat_moebius_G4 khOdd hk hdet hτ

end QSeries.ClassNumber
