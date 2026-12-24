module

public import MockTheta.N71A192
public import MockTheta.N71A2P267
import Mathlib.Tactic

/-!
# v217 Lemma P267: the wider sector `𝒮_Λ` at `q = ±1` (assembly)

Part (a) for Lemmas P185 (b) and P191: `MockTheta/N71A185.lean`, `MockTheta/N71A191.lean`.
Part (b): the expansion of `g_i` for `0 ≤ σ ≤ Λ` (`n71_a_P267b1`, from `MockTheta/N71A192.lean`)
and the bound for `−Λ ≤ σ ≤ 0` (`n71_a2_P267b2`, `MockTheta/N71A2P267.lean`). Part (c):
`n71_a2_P267c` (`MockTheta/N71A2P267.lean`). Here the statements in the variables of the users
(`τ = n71_tau t σ`), the conjunctions, and the instances at `Λ = √224` (`M = 15`).
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

/-- **Lemma P267 (a)** of v217 for Lemmas P185 (b) and P191: the conjunction of `n71_a_P185b`
and `n71_a_P191`.

Scope: `τ ∈ 𝒮_Λ = n71_Sec Λ`, any real `Λ`, every `K ≥ 1`; see the two lemmas. Not formalised:
the consequence for Lemma P257 of v215 and Lemma P260 of v216 (stated for `𝒮_{√15}` in the
library).
[formalises: v217 Lemma P267 (a, for Lemma P185 part b and Lemma P191)] -/
theorem n71_a_P267a (Λ : ℝ) :
    (∀ τ : ℂ, ∀ (hτ : τ ∈ n71_Sec Λ), type_of% (n71_a_P185b hτ)) ∧
    (∀ K : ℕ, ∀ (hK : 1 ≤ K) (τ : ℂ) (hτ : τ ∈ n71_Sec Λ), type_of% (n71_a_P191 hK hτ)) :=
  ⟨fun _ hτ ↦ n71_a_P185b hτ, fun _ hK _ hτ ↦ n71_a_P191 hK hτ⟩

/-- **Lemma P267 (b)**, first case (`q = −1`, `0 ≤ σ ≤ Λ`): `g_i` to every order.

Scope: for every real `Λ` and `J`, with `t₀` explicit (`t ≤ 1/20` and `(1 + Λ²)^{1/2}·t ≤ 1/5`):
for `τ = n71_tau t σ`, `0 ≤ σ ≤ Λ`,
`g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} b_jτ^j + ε)`, `|ε| ≤ C|τ|^J`, with `g_i = gc i`, the
coefficients `b_j = V190.bP j` of Lemma P192 (a) of v190 (`b₀ = 1`). The proof is that of
Lemma P192 (a) of v190 with Λ in the place of `√15`, Lemma P267 (a) for P185 (b) and P191, and
Lemma P190 with `κ = 3/(8(1 + Λ²)^{1/2})`.
[formalises: v217 Lemma P267 (b, for 0 ≤ σ ≤ Λ)] -/
theorem n71_a_P267b1 (Λ : ℝ) (J : ℕ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 →
    √(1 + Λ ^ 2) * t ≤ 1 / 5 → 0 ≤ σ → σ ≤ Λ →
    ∃ ε : ℂ, ‖ε‖ ≤ C * ‖n71_tau t σ‖ ^ J ∧
    V189.gc I (n71_tau t σ) = cexp (I * V210.Vcl / (2 * n71_tau t σ)) *
      (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j + ε)) := by
  obtain ⟨C, hC⟩ := n71_a_P192a (Λ := Λ) J
  exact ⟨C, fun t σ ht h20 hM h0 hσ ↦ hC t σ ht h20 hM h0 hσ⟩

/-- **Lemma P267 (b)** of v217, both cases.

Scope: for every real `Λ` and `J`: the conjunction of `n71_a_P267b1` (`0 ≤ σ ≤ Λ`, `t ≤ 1/20`,
`(1 + Λ²)^{1/2}·t ≤ 1/5`) and `n71_a2_P267b2` (`−Λ ≤ σ ≤ 0`, `t ≤ 1/2`, power `t^{−2}`).
[formalises: v217 Lemma P267 (b)] -/
theorem n71_a_P267b (Λ : ℝ) (J : ℕ) :
    type_of% (n71_a_P267b1 Λ J) ∧ type_of% (n71_a2_P267b2 Λ) :=
  ⟨n71_a_P267b1 Λ J, n71_a2_P267b2 Λ⟩

/-- Lemma P267 (b), first case, at `Λ = √224` (`(1 + Λ²)^{1/2} = 15`, `t₀ = 1/75`). -/
theorem n71_a_P267b1_224 (J : ℕ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 75 → 0 ≤ σ → σ ≤ √224 →
    ∃ ε : ℂ, ‖ε‖ ≤ C * ‖n71_tau t σ‖ ^ J ∧
    V189.gc I (n71_tau t σ) = cexp (I * V210.Vcl / (2 * n71_tau t σ)) *
      (((√(2 / √3) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j + ε)) := by
  obtain ⟨C, hC⟩ := n71_a_P267b1 √224 J
  have h15 : √(1 + √224 ^ 2) = 15 := by
    rw [Real.sq_sqrt (by norm_num), show (1 : ℝ) + 224 = 15 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨C, fun t σ ht h75 h0 hσ ↦ hC t σ ht (by linarith) (by rw [h15]; linarith) h0 hσ⟩

/-- Lemma P185 (b) of v189 in `𝒮_Λ` for `σ` up to `8` (`Λ = 8`, `(1 + Λ²)/3 = 65/3`). -/
theorem n71_a_P185b_8 {τ : ℂ} (hτ : τ ∈ n71_Sec 8) :
    (∀ z : ℂ, ‖z‖ ≤ Real.exp (-(τ.re / 2)) → ‖V189.Rrem z τ‖ ≤ 65 / 3) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖V189.Rrem z τ‖ ≤ 65 / 3 * ‖τ‖ / ‖1 - z‖) := by
  obtain ⟨-, -, h3, h4⟩ := n71_a_P185b hτ
  exact ⟨fun z hz ↦ (h3 z hz).trans_eq (by norm_num),
    fun z hz hz1 ↦ (h4 z hz hz1).trans_eq (by norm_num)⟩

end MockTheta.N71
