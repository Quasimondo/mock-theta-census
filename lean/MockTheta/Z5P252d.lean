module

public import MockTheta.Z5P252c
import Mathlib.Tactic

/-!
# v213 Lemma P252 for general `A`, `B`, part 4: the Laplace coefficients are the recipe (S)

As `MockTheta/LemmaP252d.lean` with `½`, `¼` replaced by `A`, `B`: if `Ψ′(v) = c − Av −
log(1 − x₀e^{−v})` and `g′(v) = −B − ½Li₀(x₀e^{−v})`, the Taylor series of `Ψ + (A + y)v²/2` and of
`e^{g}·e_k(q(x₀e^{−v}))` are those of the recipe (S) at `(A, B; y)`, `y = x₀/(1 − x₀)`, in the
variable `−v`.
-/

@[expose] public section

open Complex Real Filter Topology PowerSeries

noncomputable section

namespace MockTheta.Z5.P252

open MockTheta.V190 MockTheta.V213
open MockTheta.V213.P252 (LE coeff_tay_logE tay_LE analyticAt_LE qg analyticAt_qg tay_qg)

/-- The phase: if `Ψ(0) = Ψ′(0) = 0` and `Ψ′(v) = c − Av − log(1 − x₀e^{−v})` near `0`, then
`χ = Ψ + Dv²/2`, `D = A + y`, has the Taylor series `χ_S(−v)`. -/
lemma tay_chiS_eq {Ψ : ℂ → ℂ} {x0 c A : ℂ} (hX : 1 - x0 ∈ slitPlane) (hΨ : AnalyticAt ℂ Ψ 0)
    (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0)
    (hd : ∀ᶠ v in 𝓝 0, HasDerivAt Ψ (c - A * v - Complex.log (1 - x0 * cexp (-v))) v) :
    tay (chi Ψ (A + x0 / (1 - x0))) = rescale (-1 : ℂ) (chiS (x0 / (1 - x0))) := by
  set y := x0 / (1 - x0)
  set G : ℂ → ℂ := fun v ↦ Complex.log (1 - x0 * cexp (-v))
  have hG : AnalyticAt ℂ G 0 := by
    have : AnalyticAt ℂ (fun v : ℂ ↦ 1 - x0 * cexp (-v)) 0 := by fun_prop
    exact this.clog (by simpa using hX)
  have hdΨ : deriv Ψ =ᶠ[𝓝 0] fun v ↦ c + (-A) * v + (-1) * G v := by
    filter_upwards [hd] with v hv using by rw [hv.deriv]; ring
  have hT' : tay (deriv Ψ) = C c + C (-A) * X + C (-1) * tay G := by
    rw [tay_congr hdΨ, tay_add (by fun_prop) (by fun_prop), tay_add (by fun_prop) (by fun_prop),
      tay_const, tay_const_mul, tay_id, tay_const_mul]
  have hchi : chi Ψ (A + y) = fun v ↦ Ψ v + ((A + y) / 2) * v ^ 2 := by
    funext v; simp only [chi]; ring
  have hTc : tay (chi Ψ (A + y)) = tay Ψ + C ((A + y) / 2) * X ^ 2 := by
    rw [hchi, tay_add hΨ (by fun_prop), tay_const_mul, tay_pow (f := fun x ↦ x) (by fun_prop),
      tay_id]
  have hL0 : Lneg 0 x0 = y := Lneg_zero x0
  ext p
  rw [hTc, map_add, coeff_C_mul, coeff_X_pow, coeff_rescale, chiS, coeff_mk]
  rcases p with _ | _ | _ | p
  · simp [coeff_tay, h0]
  · rw [coeff_tay_succ, coeff_tay]; simp [h1]
  · rw [coeff_tay_succ, hT', map_add, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_tay_logE hX 0, hL0]
    simp
    ring
  · rw [coeff_tay_succ, hT', map_add, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_tay_logE hX (p + 1), Lneg_eq_pN]
    have e3 : ¬ (p + 3 < 3) := by omega
    simp only [show p + 1 + 1 + 1 = p + 3 by ring, e3, ite_false, show p + 3 - 2 = p + 1 by omega,
      show p + 2 ≠ 0 by omega, show p + 2 ≠ 1 by omega, show p + 3 ≠ 2 by omega, mul_zero,
      add_zero, zero_add]
    have hfact : ((p + 3).factorial : ℂ) = ((p : ℂ) + 3) * ((p : ℂ) + 2) * (p + 1).factorial := by
      rw [show p + 3 = p + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf : ((p + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hp2 : (p : ℂ) + 2 ≠ 0 := by norm_cast
    have hp3 : (p : ℂ) + 3 ≠ 0 := by norm_cast
    rw [hfact, show x0 / (1 - x0) = y from rfl, show p + 3 = (p + 1) + 2 by ring, pow_add]
    push_cast
    have h6 : (6 + (p : ℂ) * 5 + (p : ℂ) ^ 2) ≠ 0 := by
      rw [show (6 + (p : ℂ) * 5 + (p : ℂ) ^ 2) = ((p : ℂ) + 2) * ((p : ℂ) + 3) by ring]
      exact mul_ne_zero hp2 hp3
    field_simp
    ring_nf
    field_simp
    ring

/-- The amplitude: if `g′(v) = −B − ½Li₀(x₀e^{−v})` near `0`, then `exp(g)·e_k(x₀e^{−v})` has
the Taylor series `e^{g(0)}·ampS_k(B, y; −v)`. -/
lemma tay_ampS_eq {g : ℂ → ℂ} {x0 B : ℂ} (hX : x0 ≠ 1) (hg : AnalyticAt ℂ g 0)
    (hd : ∀ᶠ v in 𝓝 0, HasDerivAt g (-B - LE x0 0 v / 2) v) (k : ℕ) :
    tay (fun v ↦ cexp (g v) * eRec (qg (x0 * cexp (-v))) k) =
      C (cexp (g 0)) * rescale (-1 : ℂ) (ampS B (x0 / (1 - x0)) k) := by
  set y := x0 / (1 - x0)
  have hQ : ∀ m, AnalyticAt ℂ (fun v ↦ qg (x0 * cexp (-v)) m) 0 := analyticAt_qg hX
  rw [tay_mul (by fun_prop) (analyticAt_eRec hQ k), tay_exp hg,
    tay_eRec (Q := fun m v ↦ qg (x0 * cexp (-v)) m) hQ k]
  simp only [tay_qg hX]
  rw [← rescale_eRecA, ampS, map_mul, ← expS_rescale, mul_assoc]
  congr 2
  refine expS_congr fun m hm ↦ ?_
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hdg : deriv g =ᶠ[𝓝 0] fun v ↦ -B + (-1 / 2) * LE x0 0 v := by
    filter_upwards [hd] with x hx using by rw [hx.deriv]; ring
  rw [coeff_tay_succ, tay_congr hdg, tay_add (by fun_prop) (by
      have := analyticAt_LE hX 0; fun_prop), tay_const, tay_const_mul, tay_LE hX, LS_eq,
    coeff_rescale, a0S, coeff_mk, map_add, coeff_C, coeff_C_mul, coeff_rescale, PS, coeff_mk,
    zero_add]
  have hf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases q with _ | q
  · simp [pN_zero]
    ring
  · simp only [Nat.succ_ne_zero, ite_false, show q + 1 + 1 ≠ 1 by omega, zero_add,
      show q + 1 + 1 - 1 = q + 1 by omega]
    rw [Nat.factorial_succ (q + 1)]
    push_cast
    field_simp
    rw [pow_succ]
    ring

end MockTheta.Z5.P252
