module

public import MockTheta.N50P342
public import MockTheta.N51T14
import Mathlib.Tactic

/-!
# v252 Lemma P342 (2): the even-`X` formula for `F` with `I((a + 1)/b)`

`X = 2M` even, `x₀ = 1/X`, `q₀ = e^{2πi/X}`, `b = x₀^{1/2}`, `z = e^{2πia}`, `δ = 10°`:

* `n53_p342_F`: `F(z; q₀) = i·P·e^{−πia}·[J(a/b) − z^X·I((a + 1)/b)]`, from v22 Theorem 14
  (`N51.n51_thm14`) and the shift identity `N50.n50_lemmaP342_two`;
* `n53_p342_two` (tagged): the shift identity and the formula for `F`.
-/

@[expose] public section

open Complex Finset
open scoped QTheory Real

noncomputable section

namespace MockTheta.N53

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N47
  MockTheta.N50 MockTheta.N51

lemma n53_p342_x0 (M : ℕ) : n47_x0 M = ((n46_xX (2 * M) : ℝ) : ℂ) := by
  simp [n47_x0, n46_xX]

lemma n53_p342_zX (M : ℕ) (a : ℝ) :
    cexp (2 * π * I * a) ^ (2 * M) = cexp (2 * π * a * ((2 * M : ℕ) : ℂ) * I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `F(z; q₀) = i·P·e^{−πia}·[J(a/b) − z^X·I((a + 1)/b)]` for even `X = 2M ≥ 2`. -/
theorem n53_p342_F {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : a ≤ 1) :
    ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      I * n33_P (n47_x0 M) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) -
          cexp (2 * π * I * a) ^ (2 * M) *
            n29_FI (π / 18) (n47_x0 M) ((a + 1) / z9_b (n47_x0 M))) := by
  have hpi := Real.pi_pos
  rw [n51_thm14 hM ha]
  have hS := n50_lemmaP342_two (X := 2 * M) (even_two_mul M) (by omega)
    (δ := π / 18) (by positivity) (by linarith) a
  rw [← n53_p342_zX, ← n53_p342_x0] at hS
  have e : n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) -
      n29_FI (π / 18) (n47_x0 M) ((a - 1) / z9_b (n47_x0 M)) +
      cexp (2 * π * I * a) ^ (2 * M) * n29_FI (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) =
      n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) -
        cexp (2 * π * I * a) ^ (2 * M) *
          n29_FI (π / 18) (n47_x0 M) ((a + 1) / z9_b (n47_x0 M)) := by
    rw [← hS]; ring
  rw [e]

/-- **v252 Lemma P342 (2)**: for even `X = 2M ≥ 2` and `0 < a < 1`,
`I((a − 1)/b) − z^X·I(a/b) = z^X·I((a + 1)/b)` and
`F(z; e^{2πi/X}) = i·P·e^{−πia}·[J(a/b) − z^X·I((a + 1)/b)]`.

[formalises: v252 Lemma P342 (2)]

Scope: `x₀ = 1/X = n47_x0 M`, `b = z9_b x₀`, `P = n33_P x₀`, `I = n29_FI (π/18)`,
`J = n29_FJ (π/18)` (`δ = 10°`); the shift identity holds for every `0 < δ < π/2`
(`N50.n50_lemmaP342_two`); `F` is the finite sum of v22 Theorem 14 (its radial limit); every
real `a ≤ 1` (the text: `0 < a < 1`); `X = 2` included (the text cites v25 Theorem 18 (c)). -/
theorem n53_p342_two {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : a ≤ 1) :
    n29_FI (π / 18) (n47_x0 M) ((a - 1) / z9_b (n47_x0 M)) -
        cexp (2 * π * I * a) ^ (2 * M) * n29_FI (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) =
      cexp (2 * π * I * a) ^ (2 * M) *
        n29_FI (π / 18) (n47_x0 M) ((a + 1) / z9_b (n47_x0 M)) ∧
    ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      I * n33_P (n47_x0 M) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) -
          cexp (2 * π * I * a) ^ (2 * M) *
            n29_FI (π / 18) (n47_x0 M) ((a + 1) / z9_b (n47_x0 M))) := by
  have hpi := Real.pi_pos
  refine ⟨?_, n53_p342_F hM ha⟩
  have hS := n50_lemmaP342_two (X := 2 * M) (even_two_mul M) (by omega)
    (δ := π / 18) (by positivity) (by linarith) a
  rwa [← n53_p342_zX, ← n53_p342_x0] at hS

end MockTheta.N53
