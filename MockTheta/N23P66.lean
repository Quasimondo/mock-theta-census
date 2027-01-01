module

public import MockTheta.V89P62
public import QSeries.Analytic.QDifferenceVanish
import Mathlib.Tactic

/-!
# Lemma P66 (v90): the lemma in two variables

Let `0 < |r| < 1`, `Q = r²`, and let `D(d, z)` be holomorphic on the set `U` of all `(d, z)` with
`d, z ≠ 0` and `d²rz ∉ −Q^ℤ`, with `D(rd, z) = D(d, z)` and `L₋₁D = 0` in `z`
(`L₋₁u = u − (z/Q)·σu + (z/Q²)·σ²u`, `MockTheta.V89.ve_L`). Then `D = 0` on `U`.

Results:

* `n23_P66_core`: a function `F` holomorphic on `ℂ ∖ {0}` with
  `d²·F(d) = α·F(rd) + β·F(r²d)`, `0 < |r| < 1`, `β ≠ 0`, is `0`;
* `n23_P66_removable`: the same for a function that has only removable singularities on
  `ℂ ∖ {0}` and satisfies the equation generically: it is `0` wherever it is continuous;
* `n23_P66_dom`: the domain `U`;
* `n23_lemmaP66`: Lemma P66.

The proof of the core is not the comparison of Laurent coefficients of the text
(`c_k = (w/(rQ))·r^{k+2}(rᵏ − 1)·c_{k+2}`; Mathlib has no Laurent expansion on `ℂ ∖ {0}`). It is
the growth argument of `QSeries.Analytic.QDifferenceVanish` for the same equation: `F` decays
faster than every power at infinity, `d^N·F(d)` is bounded near `0` for a suitable `N`, and
Liouville's theorem gives `d^N·F(d) = 0`.
-/

@[expose] public section

namespace MockTheta.N23

open Filter Topology Set MockTheta.V89 QSeries.Analytic

/-! ### The core: an equation in one variable -/

/-- **The core of Lemma P66** (v90 §2): a function `F` holomorphic on `ℂ ∖ {0}` with
`d²·F(d) = α·F(rd) + β·F(r²d)` for all `d ≠ 0`, where `0 < |r| < 1` and `β ≠ 0`, vanishes on
`ℂ ∖ {0}`. In the text `α = −w/(rQ)`, `β = w/(rQ²)`, and the proof compares Laurent
coefficients; here it is `QSeries.Analytic.eq_zero_of_sq_mul_eq_qDilations`: `d^N·F(d)` is
bounded near `0` and tends to `0` at infinity, so it is `0` by the removable singularity
theorem and Liouville's theorem. -/
theorem n23_P66_core {r α β : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (hβ : β ≠ 0) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → d ^ 2 * F d = α * F (r * d) + β * F (r ^ 2 * d)) :
    ∀ d : ℂ, d ≠ 0 → F d = 0 :=
  eq_zero_of_sq_mul_eq_qDilations hr0 hr hβ hF hfe

/-- **The core of Lemma P66 for removable singularities**: let `F` agree near every `d₀ ≠ 0`,
off `d₀`, with a function analytic at `d₀`, and let `d²·F(d) = α·F(rd) + β·F(r²d)` hold near
every `d₀ ≠ 0`, off `d₀` (`0 < |r| < 1`, `β ≠ 0`). Then `F(d₀) = 0` at every `d₀ ≠ 0` where `F`
is continuous (`QSeries.Analytic.eq_zero_of_sq_mul_eq_qDilations_of_removable`). -/
theorem n23_P66_removable {r α β : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (hβ : β ≠ 0)
    {F : ℂ → ℂ}
    (hF : ∀ d₀ : ℂ, d₀ ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g d₀ ∧ F =ᶠ[𝓝[≠] d₀] g)
    (hfe : ∀ d₀ : ℂ, d₀ ≠ 0 →
      ∀ᶠ d in 𝓝[≠] d₀, d ^ 2 * F d = α * F (r * d) + β * F (r ^ 2 * d)) :
    ∀ d₀ : ℂ, d₀ ≠ 0 → ContinuousAt F d₀ → F d₀ = 0 :=
  eq_zero_of_sq_mul_eq_qDilations_of_removable hr0 hr hβ hF hfe

/-! ### Lemma P66 -/

/-- The domain of Lemma P66 (v90): all `(d, z)` with `d, z ≠ 0` and `d²rz ∉ −Q^ℤ`, `Q = r²`. -/
def n23_P66_dom (r : ℂ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∀ k : ℤ, p.1 ^ 2 * r * p.2 ≠ -(r ^ 2) ^ k}

/-- **Lemma P66** (v90): let `D(d, z)` be holomorphic on the set of all `(d, z)` with
`d, z ≠ 0` and `d²rz ∉ −Q^ℤ`, with `D(rd, z) = D(d, z)` and `L₋₁D = 0` in `z`. Then `D = 0`.

Scope: `r` is any complex number with `0 < |r| < 1` and `Q = r²` (in the text `r = Q^{1/2}`).
The domain is `n23_P66_dom r`, the set of all `p = (d, z)` with `d ≠ 0`, `z ≠ 0` and
`d²·r·z ≠ −(r²)ᵏ` for all `k ∈ ℤ`. "Holomorphic" is `DifferentiableOn ℂ` for the function of the
pair `(d, z)` on this open set; the period and the equation `L₋₁D(d, ·)(z) = 0`
(`MockTheta.V89.ve_L` at the base `r²`: `D(d, z) − (z/Q)·D(d, z/Q) + (z/Q²)·D(d, z/Q²) = 0`) are
assumed at all points of the domain, and the conclusion is `D(d, z) = 0` at all points of the
domain. The reduction to one variable is that of the text (`D̃(d′) = D(d′, −w/(rd′²))` with
`w = −d²rz`, `d′²·D̃(d′) = −(w/(rQ))·D̃(rd′) + (w/(rQ²))·D̃(r²d′)`); the last step is
`n23_P66_core`, a growth argument with Liouville's theorem in place of the comparison of
Laurent coefficients of the text.

[formalises: v90 Lemma P66] -/
theorem n23_lemmaP66 {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) {D : ℂ → ℂ → ℂ}
    (hD : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ D p.1 p.2) (n23_P66_dom r))
    (hper : ∀ p ∈ n23_P66_dom r, D (r * p.1) p.2 = D p.1 p.2)
    (hL : ∀ p ∈ n23_P66_dom r, ve_L (r ^ 2) (D p.1) p.2 = 0) :
    ∀ p ∈ n23_P66_dom r, D p.1 p.2 = 0 := by
  rintro ⟨d, z⟩ ⟨hd, hz, hk⟩
  simp only at hd hz hk ⊢
  have hQ : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  set w : ℂ := -(d ^ 2 * r * z) with hw
  have hw0 : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd) hr0) hz)
  have hwk : ∀ k : ℤ, w ≠ (r ^ 2) ^ k := fun k h ↦ hk k (by rw [← h, hw]; ring)
  -- the points of the curves `d′²rz′ = −wQᵐ` are in the domain
  have hmem : ∀ (d' z' : ℂ) (m : ℤ), d' ≠ 0 → d' ^ 2 * r * z' = -w * (r ^ 2) ^ m →
      (d', z') ∈ n23_P66_dom r := by
    intro d' z' m hd' h
    refine ⟨hd', ?_, fun k hk' ↦ hwk (k - m) ?_⟩
    · rintro rfl
      rw [mul_zero] at h
      exact mul_ne_zero (neg_ne_zero.mpr hw0) (zpow_ne_zero m hQ) h.symm
    · rw [zpow_sub₀ hQ, eq_div_iff (zpow_ne_zero m hQ)]
      linear_combination h - hk'
  have q1 : ((r ^ 2) ^ (-1 : ℤ) : ℂ) = (r ^ 2)⁻¹ := zpow_neg_one _
  have q2 : ((r ^ 2) ^ (-2 : ℤ) : ℂ) = ((r ^ 2) ^ 2)⁻¹ := by
    rw [zpow_neg]; norm_cast
  set Dt : ℂ → ℂ := fun d' ↦ D d' (-w / (r * d' ^ 2)) with hDt
  have hcurve : ∀ d' : ℂ, d' ≠ 0 → d' ^ 2 * r * (-w / (r * d' ^ 2)) = -w := fun d' hd' ↦ by
    field_simp
  have hdiff : DifferentiableOn ℂ Dt {0}ᶜ := by
    intro d' hd'
    have hg : DifferentiableAt ℂ (fun x : ℂ ↦ (x, -w / (r * x ^ 2))) d' :=
      differentiableAt_id.prodMk ((differentiableAt_const _).div (by fun_prop)
        (mul_ne_zero hr0 (pow_ne_zero 2 hd')))
    have hmaps : MapsTo (fun x : ℂ ↦ (x, -w / (r * x ^ 2))) {0}ᶜ (n23_P66_dom r) :=
      fun x hx ↦ hmem x _ 0 hx (by rw [zpow_zero, mul_one]; exact hcurve x hx)
    exact DifferentiableWithinAt.comp (g := fun p : ℂ × ℂ ↦ D p.1 p.2) d' (hD _ (hmaps hd'))
      hg.differentiableWithinAt hmaps
  have hfe : ∀ d' : ℂ, d' ≠ 0 → d' ^ 2 * Dt d' =
      -(w / (r * r ^ 2)) * Dt (r * d') + w / (r * (r ^ 2) ^ 2) * Dt (r ^ 2 * d') := by
    intro d' hd'
    have hz' := hcurve d' hd'
    have e1 : -w / (r * (r * d') ^ 2) = -w / (r * d' ^ 2) / r ^ 2 := by field_simp
    have e2 : -w / (r * (r ^ 2 * d') ^ 2) = -w / (r * d' ^ 2) / (r ^ 2) ^ 2 := by field_simp
    have e3 : r ^ 2 * d' = r * (r * d') := by ring
    simp only [hDt]
    rw [e1, e2]
    set z' : ℂ := -w / (r * d' ^ 2) with hzdef
    have m0 := hmem d' z' 0 hd' (by rw [zpow_zero, mul_one]; exact hz')
    have m1 := hmem d' (z' / r ^ 2) (-1) hd' (by rw [q1]; linear_combination (r ^ 2)⁻¹ * hz')
    have m2 := hmem d' (z' / (r ^ 2) ^ 2) (-2) hd' (by
      rw [q2]; linear_combination ((r ^ 2) ^ 2)⁻¹ * hz')
    have m3 := hmem (r * d') (z' / (r ^ 2) ^ 2) (-1) (mul_ne_zero hr0 hd') (by
      rw [q1]
      have : (r * d') ^ 2 * r * (z' / (r ^ 2) ^ 2) = (r ^ 2)⁻¹ * (d' ^ 2 * r * z') := by
        field_simp
      rw [this, hz']; ring)
    have p1 : D (r * d') (z' / r ^ 2) = D d' (z' / r ^ 2) := hper _ m1
    have p2 : D (r * d') (z' / (r ^ 2) ^ 2) = D d' (z' / (r ^ 2) ^ 2) := hper _ m2
    have p3 : D (r * (r * d')) (z' / (r ^ 2) ^ 2) = D (r * d') (z' / (r ^ 2) ^ 2) := hper _ m3
    have hl : D d' z' - z' / r ^ 2 * D d' (z' / r ^ 2) +
        z' / (r ^ 2) ^ 2 * D d' (z' / (r ^ 2) ^ 2) = 0 := hL _ m0
    have hz2 : d' ^ 2 * z' = -w / r := by
      rw [eq_div_iff hr0]; linear_combination hz'
    rw [e3, p3, p2, p1]
    linear_combination d' ^ 2 * hl +
      (D d' (z' / r ^ 2) / r ^ 2 - D d' (z' / (r ^ 2) ^ 2) / (r ^ 2) ^ 2) * hz2
  have hβ : w / (r * (r ^ 2) ^ 2) ≠ 0 :=
    div_ne_zero hw0 (mul_ne_zero hr0 (pow_ne_zero 2 hQ))
  have h := n23_P66_core hr0 hr hβ hdiff hfe d hd
  have e : -w / (r * d ^ 2) = z := by
    rw [hw]; field_simp
  rw [hDt] at h
  simp only at h
  rwa [e] at h

end MockTheta.N23
