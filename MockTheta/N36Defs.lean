module

public import MockTheta.N25T265
public import QSeries.Indefinite.ShadowCancel
public import QSeries.Modular.ThetaResidue
import Mathlib.Tactic

/-!
# The functions of the valence step of v245 Theorem 265

`docs/addendum-v245.md` §3. With `θ₃`, `θ₄` (`QSeries.Indefinite.th3`, `th4`, nome `e(τ)`) and
Zwegers's completion `Θ̂_u` (`QSeries.Indefinite.Th5hat`, `u = 2` for `φ₁₀`, `u = 4` for `ψ₁₀`):

* `n36_W u σ = θ₃(σ)θ₃(2σ)²θ₃(4σ)⁴·Θ̂_u(σ)`; its holomorphic part is `θ₄(8σ)⁸·e(±σ/5)φ₁₀(σ)`
  (resp. `ψ₁₀`) by `θ₃(τ)θ₄(τ) = θ₄(2τ)²`;
* `n36_avg α F τ = (1/8)·Σ_{j<8} e(−jα)·F((τ + j)/8)`, and `n36_V u ε s = n36_avg α_s (n36_W u)`
  with `α_s = (5s + ε)/40`: the `8`-dissection component, `e(α_sτ)θ₄⁸Φ_s` up to a shadow;
* `n36_th2 τ = θ₃(τ/4) − θ₃(τ) = 2q^{1/4}ψ(q²)`, the five theta products `n36_P i`
  (`θ₃²`, `θ₂θ₃`, `θ₂²`, `θ₂(τ/2)θ₃(2τ)`, `θ₂(τ/2)θ₂(2τ)`), `n36_R1 = q^{1/40}R₁`,
  `n36_R2 = q^{9/40}R₂` (theta series of residue classes mod `20`), and the right-hand sides
  `n36_RHS R i = θ₄⁶·P_i·R`;
* `n36_G a b d C`: the matrices `(a b; C d)` with `C > 0`, `40 ∣ C`, `160 ∣ b`, `d ≡ 1 (10)`;
  `n36_s C d τ = (−i(Cτ + d)/C)^{1/2}`.
-/

@[expose] public section

noncomputable section

open Complex QSeries.Indefinite QSeries.Modular
open scoped Real

namespace MockTheta.N36

/-- `W_u(σ) = θ₃(σ)θ₃(2σ)²θ₃(4σ)⁴·Θ̂_u(σ)`. -/
def n36_W (u : ℤ) (σ : ℂ) : ℂ := th3 σ * th3 (2 * σ) ^ 2 * th3 (4 * σ) ^ 4 * Th5hat u σ

/-- `(1/8)·Σ_{j<8} e(−jα)·F((τ + j)/8)`. -/
def n36_avg (α : ℂ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (1 / 8) * ∑ j ∈ Finset.range 8, cexp (-(2 * π * I * j * α)) * F ((τ + j) / 8)

/-- `α_s = (5s + ε)/40`. -/
def n36_α (ε s : ℤ) : ℂ := (5 * s + ε) / 40

/-- The dissection component `V_s = (1/8)·Σ_j e(−jα_s)·W_u((τ + j)/8)`. -/
def n36_V (u ε s : ℤ) (τ : ℂ) : ℂ := n36_avg (n36_α ε s) (n36_W u) τ

/-- `θ₂ = θ₃(τ/4) − θ₃(τ) = 2q^{1/4}ψ(q²)`. -/
def n36_th2 (τ : ℂ) : ℂ := th3 (τ / 4) - th3 τ

/-- The five theta products: `θ₃²`, `θ₂θ₃`, `θ₂²`, `θ₂(τ/2)θ₃(2τ)`, `θ₂(τ/2)θ₂(2τ)`. -/
def n36_P (i : ℕ) (τ : ℂ) : ℂ :=
  match i with
  | 0 => th3 τ ^ 2
  | 1 => n36_th2 τ * th3 τ
  | 2 => n36_th2 τ ^ 2
  | 3 => n36_th2 (τ / 2) * th3 (2 * τ)
  | _ => n36_th2 (τ / 2) * n36_th2 (2 * τ)

/-- `q^{1/40}R₁ = θ_{20,−1} − θ_{20,9}`. -/
def n36_R1 (τ : ℂ) : ℂ := thetaRes 20 (-1) τ - thetaRes 20 9 τ

/-- `q^{9/40}R₂ = θ_{20,−3} − θ_{20,7}`. -/
def n36_R2 (τ : ℂ) : ℂ := thetaRes 20 (-3) τ - thetaRes 20 7 τ

/-- The right-hand side `θ₄⁶·P_i·R`. -/
def n36_RHS (R : ℂ → ℂ) (i : ℕ) (τ : ℂ) : ℂ := th4 τ ^ 6 * n36_P i τ * R τ

/-- The matrices `(a b; C d) ∈ SL₂(ℤ)` with `C > 0`, `40 ∣ C`, `160 ∣ b`, `d ≡ 1 (mod 10)`. -/
def n36_G (a b d : ℤ) (C : ℕ) : Prop :=
  0 < C ∧ a * d - b * C = 1 ∧ (40 : ℤ) ∣ C ∧ (160 : ℤ) ∣ b ∧ (10 : ℤ) ∣ d - 1

/-- `(−i(Cτ + d)/C)^{1/2}`. -/
def n36_s (C : ℕ) (d : ℤ) (τ : ℂ) : ℂ := (-I * ((C * τ + d) / C)) ^ (1 / 2 : ℂ)

/-- `χ₋₄(a)` for odd `a`. -/
def n36_chi (a : ℤ) : ℂ := if a % 4 = 1 then 1 else -1

end MockTheta.N36
