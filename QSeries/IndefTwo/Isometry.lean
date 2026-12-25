module

public import QSeries.IndefTwo.ThetaHatLin
import Mathlib.Tactic

/-!
# Lattice isometries and the weight-2 completed theta function

Let `f` be an isometry of `(ℝ², B)` (`B(fr, fs) = B(r, s)`) with adjoint `g`
(`B(fr, s) = B(r, gs)`, so `g = f⁻¹`), which maps the coset `a′ + ℤ²` bijectively onto `a + ℤ²`
(`f(a′ + n) = a + e(n)` for a bijection `e` of `ℤ²`; e.g. `f` an integral unimodular automorphism of
the lattice and `a′ = f⁻¹a`). Then the terms transform by
`corrLinTerm_w^{fc}(b; fr) = corrLinTerm_{gw}^{c}(gb; r)`, and

* `thetaCorrLin_isometry`: `Σ^{fc}_{w; a, b} = Σ^{c}_{gw; a′, gb}`;
* `thetaHatLin_isometry`: `Θ̂^{fc₁, fc₂}_{w; a, b} = Θ̂^{c₁, c₂}_{gw; a′, gb}`.

Typical use (Zwegers' trick for `c₂ = εc₁` with a unit `ε` acting as a lattice automorphism `f`):
the correction series of `c₂` is the correction series of `c₁` with transformed `w`, `a`, `b`,
which factorises by `QSeries.IndefTwo.Factor` when `c₁ = (0, κ)`. For `Q = 15y² − x²` in the
coordinates `r = (y, x)`, `N₁ = 30`, `N₂ = 2`, `ε = 4 + √15` is `f(r) = (4r₁ + r₂, 15r₁ + 4r₂)`,
`g(s) = (4s₁ − s₂, −15s₁ + 4s₂)`, and `f(0, 1) = (1, 4)`.
-/

@[expose] public section

noncomputable section

open Complex Real
open QSeries.Indefinite

namespace QSeries.IndefTwo

variable {N1 N2 : ℝ} {f g : ℝ × ℝ → ℝ × ℝ}

lemma Qf_eq_Bf (r : ℝ × ℝ) : Qf N1 N2 r = Bf N1 N2 r r / 2 := by
  simp only [Qf, Bf]; ring

lemma Qf_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s) (r : ℝ × ℝ) :
    Qf N1 N2 (f r) = Qf N1 N2 r := by
  rw [Qf_eq_Bf, Qf_eq_Bf, hiso]

lemma rhoC_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s) (c : ℝ × ℝ) (v : ℝ)
    (r : ℝ × ℝ) : rhoC N1 N2 (f c) v (f r) = rhoC N1 N2 c v r := by
  rw [rhoC, rhoC, hiso, Qf_isometry hiso]

lemma gaussC_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s)
    (hadj : ∀ r s, Bf N1 N2 (f r) s = Bf N1 N2 r (g s)) (w c : ℝ × ℝ) (v : ℝ) (r : ℝ × ℝ) :
    gaussC N1 N2 w (f c) v (f r) = gaussC N1 N2 (g w) c v r := by
  rw [gaussC, gaussC, hiso, Qf_isometry hiso, hadj]

/-- The weight-2 correction term under an isometry. -/
lemma corrLinTerm_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s)
    (hadj : ∀ r s, Bf N1 N2 (f r) s = Bf N1 N2 r (g s)) (w c b : ℝ × ℝ) (τ : ℂ)
    (r : ℝ × ℝ) :
    corrLinTerm N1 N2 w (f c) b τ (f r) = corrLinTerm N1 N2 (g w) c (g b) τ r := by
  rw [corrLinTerm, corrLinTerm, rhoC_isometry hiso, gaussC_isometry hiso hadj, hiso,
    Qf_isometry hiso, hadj, hadj]

/-- The term of `Θ̂_w` under an isometry. -/
lemma linTerm_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s)
    (hadj : ∀ r s, Bf N1 N2 (f r) s = Bf N1 N2 r (g s)) (w c1 c2 b : ℝ × ℝ) (τ : ℂ)
    (r : ℝ × ℝ) :
    linTerm N1 N2 w (f c1) (f c2) b τ (f r) = linTerm N1 N2 (g w) c1 c2 (g b) τ r := by
  rw [linTerm, linTerm, rhoC_isometry hiso, rhoC_isometry hiso, gaussC_isometry hiso hadj,
    gaussC_isometry hiso hadj, Qf_isometry hiso, hadj, hadj]

/-- **The weight-2 correction series under a lattice isometry**:
`Σ^{fc}_{w; a, b} = Σ^{c}_{gw; a′, gb}` if `f(a′ + n) = a + e(n)` for a bijection `e` of `ℤ²`. -/
theorem thetaCorrLin_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s)
    (hadj : ∀ r s, Bf N1 N2 (f r) s = Bf N1 N2 r (g s)) (e : ℤ × ℤ ≃ ℤ × ℤ)
    {a a' : ℝ × ℝ} (hl : ∀ n, f (lpt a' n) = lpt a (e n)) (w c b : ℝ × ℝ) (τ : ℂ) :
    thetaCorrLin N1 N2 w (f c) a b τ = thetaCorrLin N1 N2 (g w) c a' (g b) τ := by
  rw [thetaCorrLin, thetaCorrLin, ← e.tsum_eq]
  exact tsum_congr fun n ↦ by rw [← hl, corrLinTerm_isometry hiso hadj]

/-- **`Θ̂_w` under a lattice isometry**: `Θ̂^{fc₁, fc₂}_{w; a, b} = Θ̂^{c₁, c₂}_{gw; a′, gb}`. -/
theorem thetaHatLin_isometry (hiso : ∀ r s, Bf N1 N2 (f r) (f s) = Bf N1 N2 r s)
    (hadj : ∀ r s, Bf N1 N2 (f r) s = Bf N1 N2 r (g s)) (e : ℤ × ℤ ≃ ℤ × ℤ)
    {a a' : ℝ × ℝ} (hl : ∀ n, f (lpt a' n) = lpt a (e n)) (w c1 c2 b : ℝ × ℝ) (τ : ℂ) :
    thetaHatLin N1 N2 w (f c1) (f c2) a b τ = thetaHatLin N1 N2 (g w) c1 c2 a' (g b) τ := by
  rw [thetaHatLin, thetaHatLin, ← e.tsum_eq]
  exact tsum_congr fun n ↦ by rw [← hl, linTerm_isometry hiso hadj]

end QSeries.IndefTwo
