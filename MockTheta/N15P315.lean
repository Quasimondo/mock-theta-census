module

public import MockTheta.N11P315
public import MockTheta.N15P307
import Mathlib.Tactic

/-!
# v236 Lemma P315 (b) with the representation `ϱ`, and the whole lemma

`MockTheta/N11P315.lean` proves the `Γ₀(2)` descent of the bilateral vector with a unitary
matrix `M` that is a word in `𝒮`, `diag(e(−11/60), e(1/60))` along a word in `S`, `T` for
`±γ`. With the Rogers–Ramanujan representation `ϱ = QSeries.Modular.rrRho` of Lemma P307 of
v233 (`MockTheta/N15P307.lean`) such an `M` is `u·ϱ(γ)`, `|u| = 1`
(`QSeries.Modular.rrRho_of_mem_closure`), so:

* `n15_p315_b`: Lemma P315 (b) in the form of the text: `B(x + l) = e(l/6)ϱ(T^{−l})B(x)`,
  `D(y + 2k) = e(−k/24)ϱ(T^{−2k})D(y)`, `B(x) = λ·ϱ(γ)·D(2πi/(m²t) − c/m)`,
  `|λ| = (π/(mt))^{1/2}`, `γ = (−h −d; m −c)`;
* `n15_p315`: the whole lemma.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix ModularGroup
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N15

open N6 N11 QSeries.Analytic QSeries.Modular

lemma n15_B_period (x : ℂ) (l : ℤ) : n11_B (x + l) = cexp (2 * π * I * l / 6) •
    ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_B x) := by
  rw [n11_B_add_int, rrRho_T_zpow]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_one,
      cons_val_fin_one, zero_mul, add_zero]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_fin_one,
      zero_mul, zero_add]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring

lemma n15_D_period (y : ℂ) (k : ℤ) : n11_D (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
    ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D y) := by
  rw [n11_D_add_int, rrRho_T_zpow]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_one,
      cons_val_fin_one, zero_mul, add_zero]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_fin_one,
      zero_mul, zero_add]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    have h1 := Complex.exp_int_mul_two_pi_mul_I k
    rw [show 2 * π * I * (71 * (k : ℂ) / 120) = -(2 * π * I * k / 24) +
      2 * π * I * 11 * ((-(2 * k) : ℤ) : ℂ) / 60 + k * (2 * π * I) by push_cast; ring,
      Complex.exp_add, h1, mul_one]

/-- The `Γ₀(2)` descent of the bilateral vector with the matrix `ϱ(γ)`. -/
theorem n15_descent {m h : ℕ} {c d : ℤ} (hm : Odd m) (hdet : (m : ℤ) * d + h * c = 1)
    (hc : Even c) {γ : SL(2, ℤ)}
    (hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c]) {t : ℝ} (ht : 0 < t) :
    ∃ lam : ℂ, ‖lam‖ = Real.sqrt (π / (m * t)) ∧
      n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) = lam •
        ((rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          n11_D (2 * π * I / (m ^ 2 * t) - c / m)) := by
  obtain ⟨M, g, hg, hcl, hall⟩ := n11_p315_b.2.2 m h c d hm hdet hc
  obtain ⟨u, hu, hM⟩ := rrRho_of_mem_closure hcl
  have hgγ : rrRho g = rrRho γ := by
    rcases hg with hg | hg
    · rw [show g = γ from Subtype.ext (hg.trans hγ.symm)]
    · have : g = -γ := by
        refine Subtype.ext ?_
        rw [hg, SpecialLinearGroup.coe_neg, hγ]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [this, rrRho_neg]
  obtain ⟨lam, hlam, hB⟩ := hall t ht
  refine ⟨lam * u, by rw [norm_mul, hu, mul_one, hlam], ?_⟩
  rw [hB, hM, hgγ, Matrix.smul_mulVec, smul_smul]

/-- **Lemma P315 (b)** (v236): the periods of `B`, `D` and the `Γ₀(2)` descent.
`B(x + l) = e(l/6)·ϱ(T^{−l})·B(x)` and `D(y + 2k) = e(−k/24)·ϱ(T^{−2k})·D(y)` for `l, k ∈ ℤ`;
and for odd `m ≥ 1`, integers `c` (even), `d` with `md + hc = 1`, `γ = (−h −d; m −c)` and
`x = h/m + it/(2π)`, `t > 0`: `B(x) = λ·ϱ(γ)·D(y_n)`, `y_n = 2πi/(m²t) − c/m`, with
`|λ| = (π/(mt))^{1/2}`.

Scope: `ϱ` is the representation of Lemma P307 of v233, `QSeries.Modular.rrRho`
(`n15_p307`). The scalar `μ_n(x)^{−1}(π/t_n)^{1/2}` of the text, whose phase the text does
not write out, is a complex number `λ` of the stated absolute value. `gcd(h, m) = 1` follows
from `md + hc = 1`. `B`, `D` are `N11.n11_B`, `N11.n11_D`.

[formalises: v236 Lemma P315 (b)] -/
theorem n15_p315_b :
    (∀ (x : ℂ) (l : ℤ), n11_B (x + l) = cexp (2 * π * I * l / 6) •
      ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_B x)) ∧
    (∀ (y : ℂ) (k : ℤ), n11_D (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
      ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D y)) ∧
    ∀ (m h : ℕ) (c d : ℤ), Odd m → (m : ℤ) * d + h * c = 1 → Even c →
      ∀ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c] →
        ∀ t : ℝ, 0 < t → ∃ lam : ℂ, ‖lam‖ = Real.sqrt (π / (m * t)) ∧
          n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) = lam •
            ((rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
              n11_D (2 * π * I / (m ^ 2 * t) - c / m)) :=
  ⟨n15_B_period, n15_D_period, fun _ _ _ _ hm hdet hc _ hγ _ ht ↦
    n15_descent hm hdet hc hγ ht⟩

/-- **Lemma P315** (v236), (a)–(c): the exact `S`-law `B(x) = (−2ix)^{−1/2}·𝒮·D(−1/x)` of the
bilateral vector, its periods `B(x + l) = e(l/6)ϱ(T^{−l})B(x)`,
`D(y + 2k) = e(−k/24)ϱ(T^{−2k})D(y)` and `Γ₀(2)` descent `B(x) = λ·ϱ(γ)·D(2πi/(m²t) − c/m)`,
`|λ| = (π/(mt))^{1/2}`, `γ = (−h −d; m −c)`, and the four decay laws at `5 ∣ m`: the statements
of `N11.n11_p315_a`, `n15_p315_b`, `N11.n11_p315_c`.

Scope: as in `N11.n11_p315_a`, `n15_p315_b`, `N11.n11_p315_c`: `(π/t)^{1/2}` is
`1/(−2ix)^{1/2}`; `ϱ` is `QSeries.Modular.rrRho` (Lemma P307 of v233, `n15_p307`); the scalar
of (b) is a complex `λ` of the stated absolute value; `X = P(1 + O(t))` is `|X − P| ≤ C·t·P`
for `0 < t ≤ t₀`. The proof of (a) is by Watson's relations and two Lost Notebook relations,
not by Theorem 16 of v24.

[formalises: v236 Lemma P315] -/
theorem n15_p315 :
    (∀ x : ℂ, 0 < x.im → n11_B x = (1 / (-I * (2 * x)) ^ (1 / 2 : ℂ)) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D (-1 / x))) ∧
    ((∀ (x : ℂ) (l : ℤ), n11_B (x + l) = cexp (2 * π * I * l / 6) •
      ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_B x)) ∧
    (∀ (y : ℂ) (k : ℤ), n11_D (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
      ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n11_D y)) ∧
    ∀ (m h : ℕ) (c d : ℤ), Odd m → (m : ℤ) * d + h * c = 1 → Even c →
      ∀ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![-(h : ℤ), -d; m, -c] →
        ∀ t : ℝ, 0 < t → ∃ lam : ℂ, ‖lam‖ = Real.sqrt (π / (m * t)) ∧
          n11_B ((h : ℂ) / m + ((t / (2 * π) : ℝ) : ℂ) * I) = lam •
            ((rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
              n11_D (2 * π * I / (m ^ 2 * t) - c / m))) ∧
    ∀ (m h : ℕ), Odd m → 5 ∣ m → h.Coprime m → ∀ ζ : ℂ, ζ = cexp (2 * π * I * (h / m)) →
      (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖2 * n6_c101_psi1 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f1 (ζ * (Real.exp (-t) : ℂ))‖ -
          2 * 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))) ∧
      (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖2 * n6_c101_psi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_f0 (ζ * (Real.exp (-t) : ℂ))‖ -
          2 * 2 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 60 * π ^ 2 / (m ^ 2 * t))))) ∧
      (h % 5 = 1 ∨ h % 5 = 4 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖n6_c101_phi0 (ζ * (Real.exp (-t) : ℂ)) + n6_c101_F0 (-(ζ * (Real.exp (-t) : ℂ))) - 1‖ -
          2 * 1 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))) ∧
      (h % 5 = 2 ∨ h % 5 = 3 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        |‖n6_c101_phi1 (ζ * (Real.exp (-t) : ℂ)) +
            ζ * (Real.exp (-t) : ℂ) * n6_c101_F1 (-(ζ * (Real.exp (-t) : ℂ)))‖ -
          2 * 1 * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))| ≤
        C * t * (Real.sqrt (π / (m * t)) * Real.exp (-(71 / 120 * π ^ 2 / (m ^ 2 * t))))) :=
  ⟨fun _ hx ↦ n11_p315_a hx, n15_p315_b, fun _ _ hm h5 hh _ hζ ↦ n11_p315_c hm h5 hh hζ⟩

end MockTheta.N15
