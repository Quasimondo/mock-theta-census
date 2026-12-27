module

public import MockTheta.N77AC2C156
public import MockTheta.N73AThm35
public import QSeries.Modular.EichlerCont
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Tactic

/-!
# v287 Theorem 333 (2) and Theorem 333: the continuation of `V^{(7)}`, `V^{(11)}`, `V^{(5)}`

Notation of `MockTheta.N77AC2T333`: for a prime `p ≥ 5`, `ρ_p = −M^{(p)}` (`n77_ac2_rhoP`),
`k_p = e^{−πi/4}/√(12p)` (`n77_ac2_kP`), the theta vector `h^{(p)}` (`n77_ac2_hP`),
`c(τ) = e^{πi/4}τ^{−1/2}` (`eichlerC`), and `N^{(p)}(τ) = k_p∫₀^{i∞}h^{(p)}(w)(w + τ)^{−1/2}dw` on
the cut plane (`eichlerP`: the imaginary axis above the real axis, the ray through `−τ` below
it; holomorphic on the cut plane by `differentiableOn_eichlerP`).

* `n77_ai1_V7`: `V^{(7)} = (−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}·q𝓕₂(q))`;
* `n77_ai1_M11`, `n77_ai1_V11`: Zagier's `M_{11,j}` and `V^{(11)} = (M_{11,5}, M_{11,1},
  M_{11,4}, M_{11,2}, M_{11,3})`;
* `n77_ai1_two_gen`: for any `V` with the upper-half-plane law, `V − k_p∫_{−τ̄}^{i∞}` satisfies the
  homogeneous law above the axis, the function equal to `V` above and to `Ψ^{(p)}` below satisfies
  the law on `ℂ ∖ ℝ`, and below the axis `Ψ^{(p)}` is the only solution;
* `n77_ai1_order5`: `Ψ^{(5)} = (Q^{1/120}A(Q), Q^{49/120}B(Q))`, `ρ₅ = P·𝒮J₀·P` (`P` the swap) and
  `Ψ^{(5)} = −(2/3)·P·Ξ°` with the solution `Ξ°` of v53 Theorem 35 (i);
* `n77_ai1_theorem333_two`, `n77_ai1_theorem333`: Theorem 333 (2) and the whole Theorem 333.
-/

@[expose] public section

open Complex QSeries.Modular Finset ComplexConjugate Matrix
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### The vectors -/

/-- `V^{(7)}(τ) = (−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}·q𝓕₂(q))`,
`q = e^{2πiτ}`, `q^{x} = e^{2πiτx}`. -/
def n77_ai1_V7 (τ : ℂ) : Fin ((7 - 1) / 2) → ℂ :=
  ![-(cexp (2 * π * I * τ * (-1 / 168)) * n77_ac2_F70 (cexp (2 * π * I * τ))),
    -(cexp (2 * π * I * τ * (-25 / 168)) * n77_ac2_F71 (cexp (2 * π * I * τ))),
    -(cexp (2 * π * I * τ * (-121 / 168)) *
      (cexp (2 * π * I * τ) * n77_ac2_F72 (cexp (2 * π * I * τ))))]

/-- The Kronecker symbol `(−4/m)`. -/
def n77_ai1_km4 (m : ℤ) : ℤ := if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

/-- The terms of Zagier's double sum:
`[m > 2|n|/11, n ≡ j (11)]·(−4/m)(12/n)(m·sgn n − n/6)·q^{m²/8 − n²/264}`. -/
def n77_ai1_zTerm (j : ℤ) (τ : ℂ) (x : ℤ × ℤ) : ℂ :=
  if 2 * |x.2| < 11 * x.1 ∧ x.2 ≡ j [ZMOD 11] then
    ((n77_ai1_km4 x.1 * n77_ac2_k12 x.2 : ℤ) : ℂ) * ((x.1 * x.2.sign : ℤ) - (x.2 : ℂ) / 6) *
      cexp (2 * π * I * τ * ((x.1 : ℂ) ^ 2 / 8 - (x.2 : ℂ) ^ 2 / 264))
  else 0

/-- Zagier's `M_{11,j}(τ) = η(τ)^{−3}·Σ_{m > 2|n|/11, n ≡ j (11)} (−4/m)(12/n)(m·sgn n − n/6)
q^{m²/8 − n²/264}`. -/
def n77_ai1_M11 (j : ℤ) (τ : ℂ) : ℂ :=
  (∑' x : ℤ × ℤ, n77_ai1_zTerm j τ x) / ModularForm.eta τ ^ 3

/-- `V^{(11)}(τ) = (M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3})(τ)`. -/
def n77_ai1_V11 (τ : ℂ) : Fin ((11 - 1) / 2) → ℂ :=
  ![n77_ai1_M11 5 τ, n77_ai1_M11 1 τ, n77_ai1_M11 4 τ, n77_ai1_M11 2 τ, n77_ai1_M11 3 τ]

/-- The function equal to `V` above the real axis and to `Ψ^{(p)}` below it. -/
def n77_ai1_W (p : ℕ) (V : ℂ → Fin ((p - 1) / 2) → ℂ) (τ : ℂ) : Fin ((p - 1) / 2) → ℂ :=
  if 0 < τ.im then V τ else n77_ac2_PsiP p τ

/-! ### The general statement -/

lemma n77_ai1_im_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, neg_im, div_im]; simp
  rw [this]
  exact div_pos hτ (Complex.normSq_pos.2 h0)

section prime

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
include hp hp5

/-- The general form of Theorem 333 (2) for one prime `p ≥ 5` and a vector `V` with the
upper-half-plane law. -/
theorem n77_ai1_two_gen (V : ℂ → Fin ((p - 1) / 2) → ℂ)
    (hV : ∀ τ : ℂ, 0 < τ.im → V τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (V (-1 / τ)) +
      eichlerP (n77_ac2_hP p) (n77_ac2_kP p) τ) :
    (∀ τ : ℂ, 0 < τ.im →
      V τ - eichlerQ (n77_ac2_hP p) (n77_ac2_kP p) (-conj τ) τ =
        eichlerC τ • (n77_ac2_rhoP p).mulVec (V (-1 / τ) -
          eichlerQ (n77_ac2_hP p) (n77_ac2_kP p) (-conj (-1 / τ)) (-1 / τ))) ∧
    (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W p V τ =
      eichlerC τ • (n77_ac2_rhoP p).mulVec (n77_ai1_W p V (-1 / τ)) +
        eichlerP (n77_ac2_hP p) (n77_ac2_kP p) τ) ∧
    (∀ H : ℂ → Fin ((p - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (H (-1 / τ)) +
        eichlerP (n77_ac2_hP p) (n77_ac2_kP p) τ) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP p τ) := by
  have T := n77_ac2_theorem333_one hp hp5
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun H hH τ hτ ↦ ?_⟩
  · refine eichler_above_sub (n77_ac2_hyp hp hp5) _ hτ ?_
    rw [hV τ hτ, eichlerP_of_im_nonneg _ hτ.le]
  · rcases lt_or_gt_of_ne hτ with h | h
    · have h' := im_neg_one_div_neg h
      simp only [n77_ai1_W, not_lt.2 h.le, not_lt.2 h'.le, ↓reduceIte]
      rw [eichlerP_of_im_neg _ h]
      exact T.1 τ h
    · have h' := n77_ai1_im_inv_pos h
      simp only [n77_ai1_W, h, h', ↓reduceIte]
      exact hV τ h
  · refine T.2.2.1 H (fun v hv ↦ ?_) τ hτ
    rw [hH v hv, eichlerP_of_im_neg _ hv]

/-- Below the axis, with `N^{(p)}` continued (`eichlerP`): `Ψ^{(p)}` solves the law, and it is
the only solution. -/
theorem n77_ai1_below :
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP p τ =
      eichlerC τ • (n77_ac2_rhoP p).mulVec (n77_ac2_PsiP p (-1 / τ)) +
        eichlerP (n77_ac2_hP p) (n77_ac2_kP p) τ) ∧
    (∀ H : ℂ → Fin ((p - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (H (-1 / τ)) +
        eichlerP (n77_ac2_hP p) (n77_ac2_kP p) τ) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP p τ) := by
  have T := n77_ac2_theorem333_one hp hp5
  refine ⟨fun τ hτ ↦ ?_, fun H hH τ hτ ↦ ?_⟩
  · rw [eichlerP_of_im_neg _ hτ]; exact T.1 τ hτ
  · refine T.2.2.1 H (fun v hv ↦ ?_) τ hτ
    rw [hH v hv, eichlerP_of_im_neg _ hv]

end prime

/-! ### Order 5 -/

open MockTheta.N73 MockTheta.N26 in
lemma n77_ai1_chiP5_fin :
    (∀ r : Fin 60, n77_ac2_chiP 5 1 r = n26_p4_chiA r) ∧
    (∀ r : Fin 60, n77_ac2_chiP 5 2 r = n26_p4_chiB r) := by
  decide +kernel

open MockTheta.N73 MockTheta.N26 in
lemma n77_ai1_chiP5 (n : ℤ) :
    n77_ac2_chiP 5 1 n = n26_p4_chiA n ∧ n77_ac2_chiP 5 2 n = n26_p4_chiB n := by
  have h0 : 0 ≤ n % 60 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 60 < 60 := Int.emod_lt_of_pos n (by norm_num)
  have hr : ((⟨(n % 60).toNat, by omega⟩ : Fin 60) : ℤ) = n % 60 := by
    simp [Int.toNat_of_nonneg h0]
  obtain ⟨a, b⟩ := n77_ai1_chiP5_fin
  have e : n % (12 * ((5 : ℕ) : ℤ)) = n % 60 := by norm_num
  have eA : n26_p4_chiA n = n26_p4_chiA (n % 60) := by
    simp only [n26_p4_chiA, Int.emod_emod_of_dvd n (dvd_refl _)]
  have eB : n26_p4_chiB n = n26_p4_chiB (n % 60) := by
    simp only [n26_p4_chiB, Int.emod_emod_of_dvd n (dvd_refl _)]
  refine ⟨?_, ?_⟩
  · rw [n77_ac2_chiP_mod, e, eA, ← hr, a]
  · rw [n77_ac2_chiP_mod, e, eB, ← hr, b]

open MockTheta.N73 MockTheta.N26 in
/-- `Ψ^{(5)}(τ) = (Θ_A(2τ), Θ_B(2τ))` with `Θ^{AB} = (Θ_A, −Θ_B)` of v53. -/
lemma n77_ai1_Psi5 (τ : ℂ) :
    n77_ac2_PsiP 5 τ = ![n73a_ThetaAB (2 * τ) 0, -n73a_ThetaAB (2 * τ) 1] := by
  have ex : ∀ n : ℕ, cexp (-(π * I * (n : ℂ) ^ 2 * τ / ((12 * 5 : ℕ) : ℂ))) =
      cexp (-(π * I * (n : ℂ) ^ 2 * (2 * τ) / 120)) := by
    intro n; congr 1; push_cast; ring
  ext i
  fin_cases i
  · simp only [n77_ac2_PsiP, n73a_ThetaAB, n26_p4_chiAB, n77_ac2_chiC]
    refine tsum_congr fun n ↦ ?_
    rw [ex, (n77_ai1_chiP5 n).1]
    simp
  · simp only [n77_ac2_PsiP, n73a_ThetaAB, n26_p4_chiAB, n77_ac2_chiC]
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [ex, (n77_ai1_chiP5 n).2]
    simp

lemma n77_ai1_sin6 : Real.sin (6 * π / 5) = -Real.sin (π / 5) := by
  rw [show 6 * π / 5 = π / 5 + π by ring, Real.sin_add_pi]

lemma n77_ai1_sin12 : Real.sin (12 * π / 5) = Real.sin (2 * π / 5) := by
  rw [show 12 * π / 5 = 2 * π / 5 + 2 * π by ring, Real.sin_add_two_pi]

lemma n77_ai1_sin24 : Real.sin (24 * π / 5) = Real.sin (π / 5) := by
  rw [show 24 * π / 5 = (π - π / 5) + 2 * π + 2 * π by ring, Real.sin_add_two_pi,
    Real.sin_add_two_pi, Real.sin_pi_sub]

open MockTheta.N26 in
/-- `ρ₅ = P·𝒮J₀·P` with the swap `P`. -/
lemma n77_ai1_rho5 :
    n77_ac2_rhoP 5 = !![0, 1; 1, 0] * (n26_p4_S * n26_p4_J0) * !![0, 1; 1, 0] := by
  have k5 : n77_ac2_k12 5 = -1 := by decide
  have c6 : Complex.sin (6 * π / 5) = -Complex.sin (π / 5) := by
    have := congrArg ofReal n77_ai1_sin6; push_cast at this; exact this
  have c12 : Complex.sin (6 * π * 2 / 5) = Complex.sin (2 * π / 5) := by
    have := congrArg ofReal n77_ai1_sin12; push_cast at this
    rw [show (6 * π * 2 / 5 : ℂ) = 12 * π / 5 by ring]; exact this
  have c24 : Complex.sin (6 * π * 2 * 2 / 5) = Complex.sin (π / 5) := by
    have := congrArg ofReal n77_ai1_sin24; push_cast at this
    rw [show (6 * π * 2 * 2 / 5 : ℂ) = 24 * π / 5 by ring]; exact this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n77_ac2_rhoP, n77_ac2_MpMat, n77_ac2_Mp, n26_p4_S, n26_p4_J0, Matrix.mul_apply,
      Fin.sum_univ_two, k5]
  · rw [c6]; ring
  · rw [c12]; ring
  · rw [c12]; ring
  · rw [c24]; ring

open MockTheta.N73 MockTheta.N26 in
/-- Order 5: `Ψ^{(5)}(τ) = (Q^{1/120}A(Q), Q^{49/120}B(Q))`, `Q = e^{−2πiτ}`, with the series
`A`, `B` of v38 (`n73a_falseA`, `n73a_falseB`); `ρ₅ = P·𝒮J₀·P` with the swap `P`; and
`Ψ^{(5)} = −(2/3)·P·Ξ°` with the solution `Ξ° = −(3/2)·J₀·Θ^{AB}(2τ)` of v53 Theorem 35 (i). -/
theorem n77_ai1_order5 :
    (∀ τ : ℂ, n77_ac2_PsiP 5 τ =
      ![qOf (-τ / 120) * n73a_falseA (qOf (-τ)), qOf (-49 * τ / 120) * n73a_falseB (qOf (-τ))]) ∧
    n77_ac2_rhoP 5 = !![0, 1; 1, 0] * (n26_p4_S * n26_p4_J0) * !![0, 1; 1, 0] ∧
    (∀ τ : ℂ, n77_ac2_PsiP 5 τ = (-(2 / 3) : ℂ) • (!![0, 1; 1, 0] *ᵥ n73a_Xio τ)) := by
  refine ⟨fun τ ↦ ?_, n77_ai1_rho5, fun τ ↦ ?_⟩
  · rw [n77_ai1_Psi5, n73a_ThetaAB_AB]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero]
      ring_nf
    · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_fin_one, neg_neg]
      ring_nf
  · rw [n77_ai1_Psi5, n73a_Xio]
    ext i
    fin_cases i <;> simp [n26_p4_J0, dotProduct, Fin.sum_univ_two] <;> ring

/-- **v287 Theorem 333 (2)**. Order 7: given the law
`V^{(7)}(τ) = c(τ)ρ₇V^{(7)}(−1/τ) + N^{(7)}(τ)` on `Im τ > 0` for
`V^{(7)} = (−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}q𝓕₂(q))`, the difference
`V^{(7)} − k₇∫_{−τ̄}^{i∞}h^{(7)}(w)(w + τ)^{−1/2}dw` satisfies the homogeneous law above the axis
and the function equal to `V^{(7)}` above and to `G^{(7)} = Ψ^{(7)}` below satisfies the law on
`ℂ ∖ ℝ`; below the axis `G^{(7)}` is the unique solution, and
`G^{(7)} = (Q^{1/168}Φ₁^{(7)}(Q), Q^{25/168}Φ₂^{(7)}(Q), Q^{121/168}Φ₃^{(7)}(Q))`, `Q = e^{−2πiτ}`
(`𝓕₀ ↦ −Φ₁^{(7)}(Q)`, `𝓕₁ ↦ −Φ₂^{(7)}(Q)`, `𝓕₂ ↦ −QΦ₃^{(7)}(Q)`). Order 11: the same for
`V^{(11)} = (M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3})` (Zagier) and
`G^{(11)} = (Q^{Δ(11,j)}Φ_j^{(11)}(Q))_j`, `Δ = 25/264, 1/264, 49/264, 169/264, 361/264`.
Order 5: `G^{(5)} = (Q^{1/120}A(Q), Q^{49/120}B(Q))`, `ρ₅ = P·𝒮J₀·P` and `G^{(5)} = −(2/3)·P·Ξ°`
with `Ξ°` the solution of v53 Theorem 35 (i) (`P` the swap), i.e. v53 Theorem 35 (i) is recovered.
Scope: the upper-half-plane laws of `V^{(7)}`, `V^{(11)}` are hypotheses, as in the text ("Given
the upper-half-plane S-law"; classical, not formalised here); `N^{(p)}` is continued to the cut
plane by `eichlerP`; `q^{x} = e^{2πiτx}`, `Q^{x} = e^{−2πiτx}`; `η` is Mathlib's
`ModularForm.eta`; `Φ^{(7)}` as in Theorem 334, `Φ^{(11)}` is `n77_ac2_PhiP 11`; for order 5 the
kernels `N^{(5)}` and `N_χ` of v53 are not compared.
[formalises: v287 Theorem 333 (2)] -/
theorem n77_ai1_theorem333_two :
    ((∀ τ : ℂ, 0 < τ.im → n77_ai1_V7 τ =
      eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) →
      (∀ τ : ℂ, 0 < τ.im →
        n77_ai1_V7 τ - eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj τ) τ =
          eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ) -
            eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj (-1 / τ)) (-1 / τ))) ∧
      (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 7 n77_ai1_V7 τ =
        eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_W 7 n77_ai1_V7 (-1 / τ)) +
          eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ)) ∧
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 7 τ =
      eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ac2_PsiP 7 (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
    (∀ H : ℂ → Fin ((7 - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 7).mulVec (H (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 7 τ) ∧
    (∀ τ : ℂ,
      n77_ac2_PsiP 7 τ ⟨0, by norm_num⟩ =
        cexp (-2 * π * I * τ * 1 / 168) * n77_ac2_Phi71 (cexp (-2 * π * I * τ)) ∧
      n77_ac2_PsiP 7 τ ⟨1, by norm_num⟩ =
        cexp (-2 * π * I * τ * 25 / 168) * n77_ac2_Phi72 (cexp (-2 * π * I * τ)) ∧
      n77_ac2_PsiP 7 τ ⟨2, by norm_num⟩ =
        cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ))) ∧
    ((∀ τ : ℂ, 0 < τ.im → n77_ai1_V11 τ =
      eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
      (∀ τ : ℂ, 0 < τ.im →
        n77_ai1_V11 τ - eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj τ) τ =
          eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ) -
            eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj (-1 / τ)) (-1 / τ))) ∧
      (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 11 n77_ai1_V11 τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_W 11 n77_ai1_V11 (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ)) ∧
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 11 τ =
      eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ac2_PsiP 11 (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
    (∀ H : ℂ → Fin ((11 - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (H (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 11 τ) ∧
    (∀ τ : ℂ, ∀ i : Fin ((11 - 1) / 2), n77_ac2_PsiP 11 τ i =
      cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - 11 : ℤ) : ℂ) ^ 2 / 264) *
        n77_ac2_PhiP 11 ((i : ℕ) + 1) (cexp (-2 * π * I * τ))) ∧
    ((∀ τ : ℂ, n77_ac2_PsiP 5 τ = ![qOf (-τ / 120) * N73.n73a_falseA (qOf (-τ)),
      qOf (-49 * τ / 120) * N73.n73a_falseB (qOf (-τ))]) ∧
    n77_ac2_rhoP 5 = !![0, 1; 1, 0] * (N26.n26_p4_S * N26.n26_p4_J0) * !![0, 1; 1, 0] ∧
    (∀ τ : ℂ, n77_ac2_PsiP 5 τ = (-(2 / 3) : ℂ) • (!![0, 1; 1, 0] *ᵥ N73.n73a_Xio τ))) := by
  have g7 := n77_ai1_two_gen n77_ac2_prime7 (by norm_num) n77_ai1_V7
  have g11 := n77_ai1_two_gen n77_ac2_prime11 (by norm_num) n77_ai1_V11
  have b7 := n77_ai1_below n77_ac2_prime7 (by norm_num)
  have b11 := n77_ai1_below n77_ac2_prime11 (by norm_num)
  have t2 := n77_ac2_theorem333_two
  exact ⟨fun h ↦ ⟨(g7 h).1, (g7 h).2.1⟩, b7.1, b7.2, t2.2.2.1, fun h ↦ ⟨(g11 h).1, (g11 h).2.1⟩,
    b11.1, b11.2, t2.2.2.2.2, n77_ai1_order5⟩

/-- **v287 Theorem 333**: (1) for every prime `p ≥ 5` (`n77_ac2_theorem333_one`) and (2)
(`n77_ai1_theorem333_two`).
Scope: as in `n77_ac2_theorem333_one` and `n77_ai1_theorem333_two` (the upper-half-plane laws of
`V^{(7)}`, `V^{(11)}` are hypotheses of (2), as in the text).
[formalises: v287 Theorem 333] -/
theorem n77_ai1_theorem333 :
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      (∀ τ : ℂ, τ.im < 0 →
        n77_ac2_PsiP p τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (n77_ac2_PsiP p (-1 / τ)) +
          eichlerN (n77_ac2_hP p) (n77_ac2_kP p) τ (-τ)) ∧
      (∀ τ : ℂ, τ.im < 0 →
        n77_ac2_PsiP p τ = eichlerQ (n77_ac2_hP p) (n77_ac2_kP p) (-τ) τ) ∧
      (∀ H : ℂ → Fin ((p - 1) / 2) → ℂ,
        (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (H (-1 / τ)) +
          eichlerN (n77_ac2_hP p) (n77_ac2_kP p) τ (-τ)) →
        ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP p τ) ∧
      (∀ τ : ℂ, ∀ i : Fin ((p - 1) / 2), n77_ac2_PsiP p τ i =
        cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - p : ℤ) : ℂ) ^ 2 / (24 * p)) *
          n77_ac2_PhiP p ((i : ℕ) + 1) (cexp (-2 * π * I * τ)))) ∧
    (((∀ τ : ℂ, 0 < τ.im → n77_ai1_V7 τ =
        eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ)) +
          eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) →
        (∀ τ : ℂ, 0 < τ.im →
          n77_ai1_V7 τ - eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj τ) τ =
            eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ) -
              eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj (-1 / τ)) (-1 / τ))) ∧
        (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 7 n77_ai1_V7 τ =
          eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_W 7 n77_ai1_V7 (-1 / τ)) +
            eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ)) ∧
      (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 7 τ =
        eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ac2_PsiP 7 (-1 / τ)) +
          eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
      (∀ H : ℂ → Fin ((7 - 1) / 2) → ℂ,
        (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 7).mulVec (H (-1 / τ)) +
          eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) →
        ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 7 τ) ∧
      (∀ τ : ℂ,
        n77_ac2_PsiP 7 τ ⟨0, by norm_num⟩ =
          cexp (-2 * π * I * τ * 1 / 168) * n77_ac2_Phi71 (cexp (-2 * π * I * τ)) ∧
        n77_ac2_PsiP 7 τ ⟨1, by norm_num⟩ =
          cexp (-2 * π * I * τ * 25 / 168) * n77_ac2_Phi72 (cexp (-2 * π * I * τ)) ∧
        n77_ac2_PsiP 7 τ ⟨2, by norm_num⟩ =
          cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ))) ∧
      ((∀ τ : ℂ, 0 < τ.im → n77_ai1_V11 τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
        (∀ τ : ℂ, 0 < τ.im →
          n77_ai1_V11 τ - eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj τ) τ =
            eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ) -
              eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj (-1 / τ)) (-1 / τ))) ∧
        (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 11 n77_ai1_V11 τ =
          eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_W 11 n77_ai1_V11 (-1 / τ)) +
            eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ)) ∧
      (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 11 τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ac2_PsiP 11 (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
      (∀ H : ℂ → Fin ((11 - 1) / 2) → ℂ,
        (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (H (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
        ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 11 τ) ∧
      (∀ τ : ℂ, ∀ i : Fin ((11 - 1) / 2), n77_ac2_PsiP 11 τ i =
        cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - 11 : ℤ) : ℂ) ^ 2 / 264) *
          n77_ac2_PhiP 11 ((i : ℕ) + 1) (cexp (-2 * π * I * τ))) ∧
      ((∀ τ : ℂ, n77_ac2_PsiP 5 τ = ![qOf (-τ / 120) * N73.n73a_falseA (qOf (-τ)),
        qOf (-49 * τ / 120) * N73.n73a_falseB (qOf (-τ))]) ∧
      n77_ac2_rhoP 5 = !![0, 1; 1, 0] * (N26.n26_p4_S * N26.n26_p4_J0) * !![0, 1; 1, 0] ∧
      (∀ τ : ℂ, n77_ac2_PsiP 5 τ = (-(2 / 3) : ℂ) • (!![0, 1; 1, 0] *ᵥ N73.n73a_Xio τ)))) := by
  exact ⟨fun p hp hp5 ↦ n77_ac2_theorem333_one hp hp5, n77_ai1_theorem333_two⟩

end MockTheta.N77
