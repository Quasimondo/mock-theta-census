module

public import MockTheta.N77AI3Law7
public import MockTheta.N77AI1T333
import Mathlib.Tactic

/-!
# v287 Theorem 333 without hypotheses

The upper-half-plane S-laws of `V^{(7)}` (`n77_ai3_V7_law`) and `V^{(11)}` (`n77_ai2_V11_law`)
remove the hypotheses of `n77_ai1_theorem333_two` and `n77_ai1_theorem333`:

* `n77_ai3_theorem333_two`: v287 Theorem 333 (2) (orders 7, 11 and 5) without hypotheses;
  supersedes `n77_ai1_theorem333_two`;
* `n77_ai3_theorem333`: v287 Theorem 333 ((1) and (2)) without hypotheses; supersedes
  `n77_ai1_theorem333`.
-/

@[expose] public section

open Complex QSeries.Modular Finset ComplexConjugate Matrix
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N73 MockTheta.N26 in
/-- **v287 Theorem 333 (2)**, without hypotheses. Order 7: the law
`V^{(7)}(τ) = c(τ)ρ₇V^{(7)}(−1/τ) + N^{(7)}(τ)` holds on `Im τ > 0` for
`V^{(7)} = (−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}q𝓕₂(q))`; the difference
`V^{(7)} − k₇∫_{−τ̄}^{i∞}h^{(7)}(w)(w + τ)^{−1/2}dw` satisfies the homogeneous law above the axis
and the function equal to `V^{(7)}` above and to `G^{(7)} = Ψ^{(7)}` below satisfies the law on
`ℂ ∖ ℝ`; below the axis `G^{(7)}` is the unique solution, and
`G^{(7)} = (Q^{1/168}Φ₁^{(7)}(Q), Q^{25/168}Φ₂^{(7)}(Q), Q^{121/168}Φ₃^{(7)}(Q))`, `Q = e^{−2πiτ}`.
Order 11: the same for `V^{(11)} = (M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3})` (Zagier)
and `G^{(11)} = (Q^{Δ(11,j)}Φ_j^{(11)}(Q))_j`. Order 5: `G^{(5)} = (Q^{1/120}A(Q), Q^{49/120}B(Q))`,
`ρ₅ = P·𝒮J₀·P` and `G^{(5)} = −(2/3)·P·Ξ°` (v53 Theorem 35 (i)).
Supersedes `n77_ai1_theorem333_two` (whose hypotheses, the upper-half-plane laws of `V^{(7)}`
and `V^{(11)}`, are now proved: `n77_ai3_V7_law`, `n77_ai2_V11_law`).
Scope: `N^{(p)}` is continued to the cut plane by `eichlerP`; `q^{x} = e^{2πiτx}`,
`Q^{x} = e^{−2πiτx}`; `η` is Mathlib's `ModularForm.eta`; for order 5 the kernels `N^{(5)}` and
`N_χ` of v53 are not compared.
[formalises: v287 Theorem 333 (2)] -/
theorem n77_ai3_theorem333_two :
    ((∀ τ : ℂ, 0 < τ.im → n77_ai1_V7 τ =
       eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ)) +
         eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
     (∀ τ : ℂ, 0 < τ.im →
       n77_ai1_V7 τ - eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj τ) τ =
         eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ) -
           eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj (-1 / τ)) (-1 / τ))) ∧
     (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 7 n77_ai1_V7 τ =
       eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_W 7 n77_ai1_V7 (-1 / τ)) +
         eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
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
         cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ)))) ∧
    ((∀ τ : ℂ, 0 < τ.im → n77_ai1_V11 τ =
       eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ)) +
         eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
     (∀ τ : ℂ, 0 < τ.im →
       n77_ai1_V11 τ - eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj τ) τ =
         eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ) -
           eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj (-1 / τ)) (-1 / τ))) ∧
     (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 11 n77_ai1_V11 τ =
       eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_W 11 n77_ai1_V11 (-1 / τ)) +
         eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
     (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 11 τ =
       eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ac2_PsiP 11 (-1 / τ)) +
         eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
     (∀ H : ℂ → Fin ((11 - 1) / 2) → ℂ,
       (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (H (-1 / τ)) +
         eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
       ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 11 τ) ∧
     (∀ τ : ℂ, ∀ i : Fin ((11 - 1) / 2), n77_ac2_PsiP 11 τ i =
       cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - 11 : ℤ) : ℂ) ^ 2 / 264) *
         n77_ac2_PhiP 11 ((i : ℕ) + 1) (cexp (-2 * π * I * τ)))) ∧
    ((∀ τ : ℂ, n77_ac2_PsiP 5 τ =
       ![qOf (-τ / 120) * n73a_falseA (qOf (-τ)), qOf (-49 * τ / 120) * n73a_falseB (qOf (-τ))]) ∧
     n77_ac2_rhoP 5 = !![0, 1; 1, 0] * (n26_p4_S * n26_p4_J0) * !![0, 1; 1, 0] ∧
     (∀ τ : ℂ, n77_ac2_PsiP 5 τ = (-(2 / 3) : ℂ) • (!![0, 1; 1, 0] *ᵥ n73a_Xio τ))) := by
  exact ⟨n77_ai3_theorem333_two_seven, n77_ai2_theorem333_two_eleven, n77_ai1_order5⟩

open MockTheta.N73 MockTheta.N26 in
/-- **v287 Theorem 333**, without hypotheses: (1) for every prime `p ≥ 5`
(`n77_ac2_theorem333_one`) and (2) (`n77_ai3_theorem333_two`).
Supersedes `n77_ai1_theorem333` (whose part (2) assumed the upper-half-plane laws of `V^{(7)}`,
`V^{(11)}`).
Scope: as in `n77_ac2_theorem333_one` and `n77_ai3_theorem333_two`.
[formalises: v287 Theorem 333] -/
theorem n77_ai3_theorem333 :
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
          eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
      (∀ τ : ℂ, 0 < τ.im →
        n77_ai1_V7 τ - eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj τ) τ =
          eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ) -
            eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj (-1 / τ)) (-1 / τ))) ∧
      (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 7 n77_ai1_V7 τ =
        eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_W 7 n77_ai1_V7 (-1 / τ)) +
          eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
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
          cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ)))) ∧
     ((∀ τ : ℂ, 0 < τ.im → n77_ai1_V11 τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
      (∀ τ : ℂ, 0 < τ.im →
        n77_ai1_V11 τ - eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj τ) τ =
          eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ) -
            eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj (-1 / τ)) (-1 / τ))) ∧
      (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 11 n77_ai1_V11 τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_W 11 n77_ai1_V11 (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
      (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 11 τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ac2_PsiP 11 (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
      (∀ H : ℂ → Fin ((11 - 1) / 2) → ℂ,
        (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (H (-1 / τ)) +
          eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
        ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 11 τ) ∧
      (∀ τ : ℂ, ∀ i : Fin ((11 - 1) / 2), n77_ac2_PsiP 11 τ i =
        cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - 11 : ℤ) : ℂ) ^ 2 / 264) *
          n77_ac2_PhiP 11 ((i : ℕ) + 1) (cexp (-2 * π * I * τ)))) ∧
     ((∀ τ : ℂ, n77_ac2_PsiP 5 τ =
        ![qOf (-τ / 120) * n73a_falseA (qOf (-τ)), qOf (-49 * τ / 120) * n73a_falseB (qOf (-τ))]) ∧
      n77_ac2_rhoP 5 = !![0, 1; 1, 0] * (n26_p4_S * n26_p4_J0) * !![0, 1; 1, 0] ∧
      (∀ τ : ℂ, n77_ac2_PsiP 5 τ = (-(2 / 3) : ℂ) • (!![0, 1; 1, 0] *ᵥ n73a_Xio τ)))) := by
  exact ⟨fun p hp hp5 ↦ n77_ac2_theorem333_one hp hp5, n77_ai3_theorem333_two⟩

end MockTheta.N77
