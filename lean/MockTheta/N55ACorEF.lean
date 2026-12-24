module

public import MockTheta.N27T38
import Mathlib.Tactic

/-!
# v56 Corollaries E and F: Mordell integrals through state integrals below the axis

For `Im x < 0`, with Theorem 37 of v55 (`N27.n27_theorem37`) and Theorem 38 of v56
(`N27.n27_theorem38`):

* Corollary E: `μ(a − ½) = [I(a/b)/b − C″(a)·𝒬₁(a)]/(N_Q(1/z)·C″(a)) − E″(a)/C″(a)`,
  `z = e^{2πia}`, where the denominators do not vanish; inserted into Theorem 38 at `a₁` and at
  `a + ½` (for `μ(a)`), this writes `J(a₁/b; w̃)` through `I(a₁/b)` and `I((a + ½)/b)`.
* Corollary F: `C″(a)·I((a−1)/b) + C″(a−1)·I(a/b) =
  b·N_Q(1/z)·[C″(a)·C″(a−1)·γ(a − 3/2) + C″(a)·E″(a−1) + C″(a−1)·E″(a)]`.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N55

open MockTheta.N27

lemma n55_b_ne_zero {x : ℂ} (hx : x.im < 0) : n27_b x ≠ 0 :=
  inv_ne_zero (MockTheta.Z7.z7_sqrt_ne (inv_ne_zero (n27_x_ne_zero hx)))

/-- `𝒬₁(a − 1) = −𝒬₁(a)`. -/
lemma n55_Q1_sub_one (x a : ℂ) : n27_Q1 x (a - 1) = -n27_Q1 x a := by
  have h1 : cexp (-(π * I * (a - 1))) = -cexp (-(π * I * a)) := by
    rw [show -(π * I * (a - 1)) = -(π * I * a) + π * I by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have h2 : ∀ m : ℕ, cexp (-(2 * π * I * (a - 1) * m)) = cexp (-(2 * π * I * a * m)) := by
    intro m
    rw [show -(2 * π * I * (a - 1) * m) = -(2 * π * I * a * m) + m * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp only [n27_Q1, h1, h2]
  ring

/-- `N_Q(1/z)` at `a − 1` is `N_Q(1/z)` at `a`. -/
lemma n55_cexp_sub_one (a : ℂ) : cexp (-(2 * π * I * (a - 1))) = cexp (-(2 * π * I * a)) := by
  rw [show -(2 * π * I * (a - 1)) = -(2 * π * I * a) + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- The first formula of Corollary E: `μ(a − ½)` through `I(a/b)`. -/
theorem n55_corollaryE_mu {x : ℂ} (hx : x.im < 0) (a : ℂ)
    (hN : n27_NQ x (cexp (-(2 * π * I * a))) ≠ 0) (hC : n27_Cof x (n27_rho2 x) a ≠ 0) :
    n27_mu x (a - 1 / 2) =
      (n27_I x 0 (a / n27_b x) / n27_b x - n27_Cof x (n27_rho2 x) a * n27_Q1 x a) /
          (n27_NQ x (cexp (-(2 * π * I * a))) * n27_Cof x (n27_rho2 x) a) -
        n27_Eof x (n27_rho2 x) a / n27_Cof x (n27_rho2 x) a := by
  have hb := n55_b_ne_zero hx
  rw [(n27_theorem37 hx a).2]
  generalize n27_NQ x (cexp (-(2 * π * I * a))) = N at *
  generalize n27_Cof x (n27_rho2 x) a = C at *
  field_simp
  ring

/-- **Corollary E** of v56.

[formalises: v56 Corollary E]

Scope: `Im x < 0`; the integrals are those of Theorems 37, 38 (`n27_I x 0`, `n27_J` along
`b·(L* + iη)`, with the conditions on `η`, `c₀` of `N27.n27_theorem38`), `a = a₁ + c₀`,
`z₁ = e^{2πia₁}`, `z = e^{2πia}`, `w̃ = e^{2πic₀/x}`, `C_{w̃} = C[ρ(w̃)]`, `E_{w̃} = E[ρ(w̃)]`,
`C″ = C[ρ″]`, `E″ = E[ρ″]`, `N_Q(−1/z) = N_Q(e^{−2πi(a+½)})`. "Where the denominators do not
vanish" is the hypothesis that `N_Q(1/z₁)`, `C″(a₁)`, `N_Q(−1/z)`, `C″(a + ½)` are not `0`. The
first part is the formula for `μ(c − ½)` at every `c` (so also `μ(a)` at `c = a + ½`). -/
theorem n55_corollaryE {x : ℂ} (hx : x.im < 0) :
    (∀ c : ℂ, n27_NQ x (cexp (-(2 * π * I * c))) ≠ 0 → n27_Cof x (n27_rho2 x) c ≠ 0 →
      n27_mu x (c - 1 / 2) =
        (n27_I x 0 (c / n27_b x) / n27_b x - n27_Cof x (n27_rho2 x) c * n27_Q1 x c) /
            (n27_NQ x (cexp (-(2 * π * I * c))) * n27_Cof x (n27_rho2 x) c) -
          n27_Eof x (n27_rho2 x) c / n27_Cof x (n27_rho2 x) c) ∧
    ∀ (a₁ c₀ : ℂ) (η : ℝ), -(1 / 2) < η → η < 1 / 2 → -(1 / 2) < η - c₀.im / x.im →
      η - c₀.im / x.im < 1 / 2 → (∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) →
      n27_NQ x (cexp (-(2 * π * I * a₁))) ≠ 0 → n27_Cof x (n27_rho2 x) a₁ ≠ 0 →
      n27_NQ x (cexp (-(2 * π * I * (a₁ + c₀ + 1 / 2)))) ≠ 0 →
      n27_Cof x (n27_rho2 x) (a₁ + c₀ + 1 / 2) ≠ 0 →
      n27_J x (cexp (2 * π * I * c₀ / x)) η (a₁ / n27_b x) =
        n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ / n27_Cof x (n27_rho2 x) a₁ *
            n27_I x 0 (a₁ / n27_b x) +
          n27_rhat x c₀ a₁ * n27_NQ x (cexp (-(2 * π * I * a₁))) /
              (n27_NQ x (cexp (-(2 * π * I * (a₁ + c₀ + 1 / 2)))) *
                n27_Cof x (n27_rho2 x) (a₁ + c₀ + 1 / 2)) *
            n27_I x 0 ((a₁ + c₀ + 1 / 2) / n27_b x) +
          n27_b x * (n27_NQ x (cexp (-(2 * π * I * a₁))) *
              (n27_Eof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ -
                n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ *
                  n27_Eof x (n27_rho2 x) a₁ / n27_Cof x (n27_rho2 x) a₁ -
                n27_rhat x c₀ a₁ * n27_Eof x (n27_rho2 x) (a₁ + c₀ + 1 / 2) /
                  n27_Cof x (n27_rho2 x) (a₁ + c₀ + 1 / 2)) +
            n27_rhat x c₀ a₁ * (n27_Q0 x c₀ (a₁ + c₀) -
              n27_NQ x (cexp (-(2 * π * I * a₁))) * n27_Q1 x (a₁ + c₀ + 1 / 2) /
                n27_NQ x (cexp (-(2 * π * I * (a₁ + c₀ + 1 / 2)))))) := by
  refine ⟨fun c hN hC ↦ n55_corollaryE_mu hx c hN hC, ?_⟩
  intro a₁ c₀ η hη hη2 hc hc2 hω hN1 hC1 hN2 hC2
  have hb := n55_b_ne_zero hx
  rw [n27_theorem38 hx a₁ c₀ hη hη2 hc hc2 hω, n27_T38]
  have e1 := n55_corollaryE_mu hx a₁ hN1 hC1
  have e2 := n55_corollaryE_mu hx (a₁ + c₀ + 1 / 2) hN2 hC2
  rw [show a₁ + c₀ + 1 / 2 - 1 / 2 = a₁ + c₀ by ring] at e2
  rw [e1, e2]
  generalize n27_NQ x (cexp (-(2 * π * I * a₁))) = N1 at *
  generalize n27_Cof x (n27_rho2 x) a₁ = C1 at *
  generalize n27_NQ x (cexp (-(2 * π * I * (a₁ + c₀ + 1 / 2)))) = N2 at *
  generalize n27_Cof x (n27_rho2 x) (a₁ + c₀ + 1 / 2) = C2 at *
  field_simp
  ring

/-- **Corollary F** of v56.

[formalises: v56 Corollary F]

Scope: `Im x < 0`, every `a ∈ ℂ`; `I = n27_I x 0` (the line `b·L*` of Theorem 37), `C″ = C[ρ″]`,
`E″ = E[ρ″]`, `γ(c) = (ix)^{−1/2}e^{−πic²/x}` (`n27_gam`), `N_Q(1/z) = N_Q(e^{−2πia})`. -/
theorem n55_corollaryF {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    n27_Cof x (n27_rho2 x) a * n27_I x 0 ((a - 1) / n27_b x) +
        n27_Cof x (n27_rho2 x) (a - 1) * n27_I x 0 (a / n27_b x) =
      n27_b x * n27_NQ x (cexp (-(2 * π * I * a))) *
        (n27_Cof x (n27_rho2 x) a * n27_Cof x (n27_rho2 x) (a - 1) * n27_gam x (a - 3 / 2) +
          n27_Cof x (n27_rho2 x) a * n27_Eof x (n27_rho2 x) (a - 1) +
          n27_Cof x (n27_rho2 x) (a - 1) * n27_Eof x (n27_rho2 x) a) := by
  rw [(n27_theorem37 hx a).2, (n27_theorem37 hx (a - 1)).2, n55_Q1_sub_one, n55_cexp_sub_one]
  have hμ := n27_mu_add_one hx (a - 3 / 2)
  rw [show a - 3 / 2 + 1 = a - 1 / 2 by ring] at hμ
  rw [show a - 1 - 1 / 2 = a - 3 / 2 by ring, ← hμ]
  ring

end MockTheta.N55
