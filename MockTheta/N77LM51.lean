module

public import MockTheta.N75UM51d
public import MockTheta.N75OT174
import Mathlib.Tactic

/-!
# v175 Observation M51 (a) and (c)

(c) says that Theorem 173 (ii), (iii) hold numerically at the primitive roots of even order
`N ≤ 16`, and that the limits of Theorem 174 are approached. Both are now theorems (`N75OT173b`,
`N75OT174`), so (c) is their restriction to `N ≤ 16`; with (a) (`n75_u_obsM51a`) this gives the
part tag `(a and c)`.
-/

@[expose] public section

open Finset Complex Filter Topology

noncomputable section

namespace MockTheta.N77

open MockTheta.N75 MockTheta.N74 MockTheta.RK MockTheta.K159

/-- **v175 Observation M51** (a) and (c). (a) as in `n75_u_obsM51a`: for every even `N = 2M ≤ 120`
the zeros of `T_s(k; ζ̄)` (`0 ≤ s < N`) are exactly those of Theorem 173 (iv), with the
consequences for `Ξ` and the census members. (c) At every primitive root `ζ` of even order
`N = 2M ≤ 16`: Theorem 173 (ii) `Ξ_{i,j} = (−x)^s T_s(−i; ζ̄)Ξ_{0,0}` for `N ∣ s + i + j`, and (iii)
the closed form of `Ξ_{0,0}`; and the limits of Theorem 174 at `q = −e^{−t}`.

Scope: (c) is exact (Theorems 173 and 174 hold at every even order), where the text checks it in
floating point at `N ≤ 16`; the values of the table of §4 at single `t`, and the moduli
`|Ξ_{0,0}(e(1/N))|` of §5 (c), are not formalised. Not formalised: (b) (the count of members left
free by the relations (R1), (R2); the text says it is not a proof of independence).
[formalises: v175 Observation M51 (a and c)] -/
theorem n77_ll_obsM51ac :
    ((∀ M : ℕ, 0 < M → M ≤ 60 → ∀ p : ℂ, IsPrimitiveRoot p (2 * M) → ∀ s : ℕ, s < 2 * M →
      ∀ k : ℤ, rk_Ts p s k = 0 ↔ n75_u_famP (2 * M) s k) ∧
    (∀ M : ℕ, 0 < M → M ≤ 60 → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ∀ i j : ℤ,
      n75_o_Xi M ζ i j = 0 ↔ n75_u_famP (2 * M) (n75_u_sIdx (2 * M) i j) (-i)) ∧
    (∀ M : ℕ, 0 < M → M ≤ 60 → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ∀ i j : ℕ, i < 3 → j < 3 →
      (n75_o_Xi M ζ i j = 0 ↔ (M = 1 ∧ i = 1 ∧ j = 1)) ∧
      (n74_b_Xif M ζ (-1) 1 2 (-1) 2 i j = 0 ↔
        (M = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1))) ∨
          (M = 2 ∧ ((i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2))) ∨ (M = 3 ∧ i = 2 ∧ j = 1)))) ∧
    (∀ M : ℕ, 0 < M → M ≤ 8 → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) →
      (∀ (i j : ℤ) (s : ℕ), ((2 * M : ℕ) : ℤ) ∣ s + i + j →
        n75_o_Xi M ζ i j = (-(n74_b_xo (2 * M) : ℂ)) ^ s * rk_Ts ζ⁻¹ s (-i) * n75_o_Xi M ζ 0 0) ∧
      n75_o_Xi M ζ 0 0 = ((2 * M : ℕ) : ℂ) ^ 2 /
        ((∑ l ∈ range M, (-1 : ℂ) ^ l * ζ⁻¹ ^ (l ^ 2)) *
          ∑ s ∈ range (2 * M), (-(n74_b_xo (2 * M) : ℂ)) ^ s *
            ∑ a ∈ range (s + 1), qChoose ζ⁻¹ s a)) ∧
    (Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_E2 1 (-1) t)) (𝓝[>] 0)
      (𝓝 (((-(1 + √2) : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 1 / (t * n75_o_F (-1) t 0 0)) (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    Tendsto (fun t ↦ t * Real.log ‖n75_o_F (-1) t 1 1‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 24)) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 2 3 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
      (𝓝 ((((√2)⁻¹ ^ 2 * (√2)⁻¹ ^ 3 * (1 + (1 + √2) ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun t ↦ n75_o_F (-1) t 1 2 / n75_o_E2 1 (-1) t) (𝓝[>] 0)
      (𝓝 ((((√2)⁻¹ * (√2)⁻¹ ^ 2 * (1 + (1 + √2) ^ 2) : ℝ) : ℂ)))) :=
  ⟨n75_u_obsM51a, fun _ hM _ _ hζ ↦
    ⟨(n75_o_theorem173 hζ hM).2.1, (n75_o_theorem173 hζ hM).2.2.1.1⟩, n75_o_theorem174⟩

end MockTheta.N77
