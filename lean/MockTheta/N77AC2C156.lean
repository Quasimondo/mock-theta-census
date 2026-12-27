module

public import MockTheta.N77AC2T333
public import MockTheta.N77AC2T334
import Mathlib.Tactic

/-!
# v287 Theorem 333 (2) and Corollary 156: orders 7 and 11

For `p = 7` the characters `χ_j^{(7)}` of Lemma P406 are the tables `n77_ac2_chi71`,
`n77_ac2_chi72`, `n77_ac2_chi73` of Theorem 334 (a finite check mod 84), so the unique solution
`G^{(7)} = Ψ^{(7)}` of Theorem 333 (1) below the axis is
`(Q^{1/168}Φ₁^{(7)}(Q), Q^{25/168}Φ₂^{(7)}(Q), Q^{121/168}Φ₃^{(7)}(Q))`, `Q = e^{−2πiτ}`, with
the `Φ_j^{(7)}` of Theorem 334; for `p = 11`, `G^{(11)} = (Q^{Δ(11,j)}Φ_j^{(11)}(Q))_j` with
`Δ = 25/264, 1/264, 49/264, 169/264, 361/264`. With Theorem 334 at `Q`, Ramanujan's series give
`(−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}q𝓕₂(q)) = G^{(7)}(τ)` for `Im τ < 0`,
`q = e^{2πiτ}` (Corollary 156). Fractional powers are `q^{x} = e^{2πiτx}`, `Q^{x} = e^{−2πiτx}`.
-/

@[expose] public section

open Complex QSeries.Modular Finset
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

lemma n77_ac2_prime7 : Nat.Prime 7 := by norm_num

lemma n77_ac2_prime11 : Nat.Prime 11 := by norm_num

lemma n77_ac2_chiP7_fin :
    (∀ r : Fin 84, n77_ac2_chiP 7 1 r = n77_ac2_chi71 r) ∧
    (∀ r : Fin 84, n77_ac2_chiP 7 2 r = n77_ac2_chi72 r) ∧
    (∀ r : Fin 84, n77_ac2_chiP 7 3 r = n77_ac2_chi73 r) := by
  decide +kernel

lemma n77_ac2_chiP_mod (p j : ℕ) (n : ℤ) :
    n77_ac2_chiP p j n = n77_ac2_chiP p j (n % (12 * p)) := by
  have h : ∀ a : ℤ, n77_ac2_ind (12 * p) a n = n77_ac2_ind (12 * p) a (n % (12 * p)) := by
    intro a
    simp only [n77_ac2_ind, Int.ModEq, Int.emod_emod_of_dvd n (dvd_refl _)]
    rfl
  simp only [n77_ac2_chiP, n77_ac2_psiM, h]

lemma n77_ac2_chi7_mod (χ : ℤ → ℤ) (hχ : ∀ n, χ (n + 84) = χ n) (n : ℤ) : χ n = χ (n % 84) := by
  have : ∀ k : ℕ, ∀ m : ℤ, χ (m + 84 * k) = χ m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro m; rw [show m + 84 * ((k + 1 : ℕ) : ℤ) = (m + 84 * k) + 84 by
        push_cast; ring, hχ, ih]
  have e := Int.emod_add_mul_ediv n 84
  rcases le_or_gt 0 (n / 84) with h | h
  · rw [← this (n / 84).toNat (n % 84), Int.toNat_of_nonneg h, e]
  · have := this (-(n / 84)).toNat n
    rw [Int.toNat_of_nonneg (by omega)] at this
    rw [← this]
    congr 1
    linarith

lemma n77_ac2_chiP7 (n : ℤ) :
    n77_ac2_chiP 7 1 n = n77_ac2_chi71 n ∧ n77_ac2_chiP 7 2 n = n77_ac2_chi72 n ∧
      n77_ac2_chiP 7 3 n = n77_ac2_chi73 n := by
  have h0 : 0 ≤ n % 84 := Int.emod_nonneg n (by norm_num)
  have h1 : n % 84 < 84 := Int.emod_lt_of_pos n (by norm_num)
  have hr : ((⟨(n % 84).toNat, by omega⟩ : Fin 84) : ℤ) = n % 84 := by
    simp [Int.toNat_of_nonneg h0]
  obtain ⟨a, b, c⟩ := n77_ac2_chiP7_fin
  have e : n % (12 * ((7 : ℕ) : ℤ)) = n % 84 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [n77_ac2_chiP_mod, e, n77_ac2_chi7_mod _ n77_ac2_chi71_per n, ← hr, a]
  · rw [n77_ac2_chiP_mod, e, n77_ac2_chi7_mod _ n77_ac2_chi72_per n, ← hr, b]
  · rw [n77_ac2_chiP_mod, e, n77_ac2_chi7_mod _ n77_ac2_chi73_per n, ← hr, c]

/-- The termwise identity `χ(n)e^{−πin²τ/84} = e^{−2πiτa²/168}·χ(n)Q^{(n²−a²)/168}`. -/
lemma n77_ac2_term7 (τ : ℂ) {j a : ℕ} (ha : (6 * j - 7 : ℤ) ^ 2 = a ^ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 11) (χ : ℤ → ℤ) (hχ : ∀ n, n77_ac2_chiP 7 j n = χ n) (n : ℕ) :
    n77_ac2_chiC 7 j n * cexp (-(π * I * (n : ℂ) ^ 2 * τ / ((12 * 7 : ℕ) : ℂ))) =
      cexp (-2 * π * I * τ * a ^ 2 / 168) * n77_ac2_t7 χ a (cexp (-2 * π * I * τ)) n := by
  unfold n77_ac2_t7 n77_ac2_chiC
  rw [hχ]
  by_cases h : χ n = 0
  · simp [h]
  have hd := n77_ac2_dvd_sq n77_ac2_prime7 (by norm_num) (j := j) (n := n) (by rw [hχ]; exact h)
  simp only [Nat.cast_ofNat] at hd
  rw [ha] at hd
  obtain ⟨t, ht⟩ := hd
  have hna : a ≤ n := by
    by_contra hlt
    push_neg at hlt
    have h1 : (n : ℤ) ^ 2 < (a : ℤ) ^ 2 := by
      have : (n : ℤ) < a := by exact_mod_cast hlt
      nlinarith
    have h2 : (a : ℤ) ^ 2 ≤ 121 := by
      have : (a : ℤ) ≤ 11 := by exact_mod_cast ha2
      nlinarith
    push_cast at ht
    have h3 : (n : ℤ) ^ 2 - (a : ℤ) ^ 2 = 168 * t := by linarith
    have h4 : -1 < t := by nlinarith
    have h5 : t < 0 := by nlinarith
    omega
  have hsq : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hna 2
  have hk : (n ^ 2 - a ^ 2) / 168 = t.toNat := by
    have hc : ((n ^ 2 - a ^ 2 : ℕ) : ℤ) = 168 * t := by
      push_cast [Nat.cast_sub hsq]; linarith
    omega
  rw [hk, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  have ht0 : 0 ≤ t := by
    have : ((n ^ 2 - a ^ 2 : ℕ) : ℤ) ≥ 0 := by positivity
    push_cast [Nat.cast_sub hsq] at this
    push_cast at ht
    linarith
  have htC : (n : ℂ) ^ 2 = a ^ 2 + 168 * (t.toNat : ℂ) := by
    have : ((t.toNat : ℤ) : ℂ) = (t : ℂ) := by rw [Int.toNat_of_nonneg ht0]
    push_cast at ht this ⊢
    rw [this]
    have ht' : ((n : ℤ) : ℂ) ^ 2 - (a : ℂ) ^ 2 = 24 * 7 * (t : ℂ) := by exact_mod_cast ht
    push_cast at ht'
    linear_combination ht'
  rw [htC]
  push_cast
  ring

lemma n77_ac2_jsq1 : (6 * ((1 : ℕ) : ℤ) - ((7 : ℕ) : ℤ)) ^ 2 = ((1 : ℕ) : ℤ) ^ 2 := by norm_num
lemma n77_ac2_jsq2 : (6 * ((2 : ℕ) : ℤ) - ((7 : ℕ) : ℤ)) ^ 2 = ((5 : ℕ) : ℤ) ^ 2 := by norm_num
lemma n77_ac2_jsq3 : (6 * ((3 : ℕ) : ℤ) - ((7 : ℕ) : ℤ)) ^ 2 = ((11 : ℕ) : ℤ) ^ 2 := by norm_num

/-- The three components of `Ψ^{(7)}`. -/
lemma n77_ac2_Psi7 (τ : ℂ) :
    n77_ac2_PsiP 7 τ ⟨0, by norm_num⟩ =
      cexp (-2 * π * I * τ * 1 / 168) * n77_ac2_Phi71 (cexp (-2 * π * I * τ)) ∧
    n77_ac2_PsiP 7 τ ⟨1, by norm_num⟩ =
      cexp (-2 * π * I * τ * 25 / 168) * n77_ac2_Phi72 (cexp (-2 * π * I * τ)) ∧
    n77_ac2_PsiP 7 τ ⟨2, by norm_num⟩ =
      cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [n77_ac2_Phi71, ← tsum_mul_left]
    unfold n77_ac2_PsiP
    congr 1; funext n
    have := n77_ac2_term7 τ n77_ac2_jsq1 le_rfl (by norm_num) _ (fun n ↦ (n77_ac2_chiP7 n).1) n
    push_cast at this ⊢
    rw [this]
    norm_num
  · rw [n77_ac2_Phi72, ← tsum_mul_left]
    unfold n77_ac2_PsiP
    congr 1; funext n
    have := n77_ac2_term7 τ n77_ac2_jsq2 (by norm_num) (by norm_num) _
      (fun n ↦ (n77_ac2_chiP7 n).2.1) n
    push_cast at this ⊢
    rw [this]
    norm_num
  · rw [n77_ac2_Phi73, ← tsum_mul_left]
    unfold n77_ac2_PsiP
    congr 1; funext n
    have := n77_ac2_term7 τ n77_ac2_jsq3 (by norm_num) le_rfl _
      (fun n ↦ (n77_ac2_chiP7 n).2.2) n
    push_cast at this ⊢
    rw [this]
    norm_num

/-- **v287 Theorem 333 (2)**, below the axis: for `Im τ < 0`, `Q = e^{−2πiτ}`, the unique
solution `G^{(7)}` of the continued law (Theorem 333 (1)) is
`(Q^{1/168}Φ₁^{(7)}(Q), Q^{25/168}Φ₂^{(7)}(Q), Q^{121/168}Φ₃^{(7)}(Q))`, and `G^{(11)}` is
`(Q^{25/264}Φ₁^{(11)}(Q), Q^{1/264}Φ₂^{(11)}(Q), Q^{49/264}Φ₃^{(11)}(Q), Q^{169/264}Φ₄^{(11)}(Q),
Q^{361/264}Φ₅^{(11)}(Q))`.
Scope: only the lower half-plane: the given upper-half-plane laws of `V^{(7)}`, `V^{(11)}`
(classical, Zagier's `X^{(11)}`) are not formalised and not used; `Q^{x} = e^{−2πiτx}`;
`Φ^{(7)}` as in Theorem 334, `Φ^{(11)}` is `n77_ac2_PhiP 11`; order 5 is not restated.
[formalises: v287 Theorem 333 (2, below the axis)] -/
theorem n77_ac2_theorem333_two :
    (∀ H : ℂ → Fin ((7 - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 7).mulVec (H (-1 / τ)) +
        eichlerN (n77_ac2_hP 7) (n77_ac2_kP 7) τ (-τ)) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 7 τ) ∧
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 7 τ = eichlerC τ • (n77_ac2_rhoP 7).mulVec
      (n77_ac2_PsiP 7 (-1 / τ)) + eichlerN (n77_ac2_hP 7) (n77_ac2_kP 7) τ (-τ)) ∧
    (∀ τ : ℂ,
      n77_ac2_PsiP 7 τ ⟨0, by norm_num⟩ =
        cexp (-2 * π * I * τ * 1 / 168) * n77_ac2_Phi71 (cexp (-2 * π * I * τ)) ∧
      n77_ac2_PsiP 7 τ ⟨1, by norm_num⟩ =
        cexp (-2 * π * I * τ * 25 / 168) * n77_ac2_Phi72 (cexp (-2 * π * I * τ)) ∧
      n77_ac2_PsiP 7 τ ⟨2, by norm_num⟩ =
        cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ))) ∧
    (∀ H : ℂ → Fin ((11 - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (H (-1 / τ)) +
        eichlerN (n77_ac2_hP 11) (n77_ac2_kP 11) τ (-τ)) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 11 τ) ∧
    (∀ τ : ℂ, ∀ i : Fin ((11 - 1) / 2), n77_ac2_PsiP 11 τ i =
      cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - 11 : ℤ) : ℂ) ^ 2 / 264) *
        n77_ac2_PhiP 11 ((i : ℕ) + 1) (cexp (-2 * π * I * τ))) := by
  have t7 := n77_ac2_theorem333_one n77_ac2_prime7 (by norm_num)
  have t11 := n77_ac2_theorem333_one n77_ac2_prime11 (by norm_num)
  refine ⟨t7.2.2.1, t7.1, n77_ac2_Psi7, t11.2.2.1, fun τ i ↦ ?_⟩
  rw [t11.2.2.2 τ i]
  norm_num

/-- **v287 Corollary 156**: for `Im τ < 0`, `q = e^{2πiτ}` (`|q| > 1`) and `Q = 1/q`,
Ramanujan's defining series of `𝓕₀(q), 𝓕₁(q), 𝓕₂(q)` converge, and
`(−q^{−1/168}𝓕₀(q), −q^{−25/168}𝓕₁(q), −q^{−121/168}·q𝓕₂(q)) = G^{(7)}(τ)`, the unique solution
below the axis of the continued law of Theorem 333.
Scope: convergence as `HasSum` (absolute convergence is not formalised); `q^{x} = e^{2πiτx}`;
`G^{(7)} = n77_ac2_PsiP 7`, characterised by Theorem 333 (1) (`n77_ac2_theorem333_two`).
[formalises: v287 Corollary 156] -/
theorem n77_ac2_corollary156 {τ : ℂ} (hτ : τ.im < 0) :
    HasSum (fun n : ℕ ↦ cexp (2 * π * I * τ) ^ (n ^ 2) /
      (cexp (2 * π * I * τ) ^ (n + 1); cexp (2 * π * I * τ))_n)
      (n77_ac2_F70 (cexp (2 * π * I * τ))) ∧
    HasSum (fun n : ℕ ↦ cexp (2 * π * I * τ) ^ ((n + 1) ^ 2) /
      (cexp (2 * π * I * τ) ^ (n + 1); cexp (2 * π * I * τ))_(n + 1))
      (n77_ac2_F71 (cexp (2 * π * I * τ))) ∧
    HasSum (fun n : ℕ ↦ cexp (2 * π * I * τ) ^ (n ^ 2 + n) /
      (cexp (2 * π * I * τ) ^ (n + 1); cexp (2 * π * I * τ))_(n + 1))
      (n77_ac2_F72 (cexp (2 * π * I * τ))) ∧
    -cexp (-(2 * π * I * τ) * 1 / 168) * n77_ac2_F70 (cexp (2 * π * I * τ)) =
      n77_ac2_PsiP 7 τ ⟨0, by norm_num⟩ ∧
    -cexp (-(2 * π * I * τ) * 25 / 168) * n77_ac2_F71 (cexp (2 * π * I * τ)) =
      n77_ac2_PsiP 7 τ ⟨1, by norm_num⟩ ∧
    -cexp (-(2 * π * I * τ) * 121 / 168) * cexp (2 * π * I * τ) *
      n77_ac2_F72 (cexp (2 * π * I * τ)) = n77_ac2_PsiP 7 τ ⟨2, by norm_num⟩ := by
  set Q := cexp (-2 * π * I * τ) with hQ
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hQ1 : ‖Q‖ < 1 := by
    rw [hQ, Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have : (-2 * π * I * τ).re = 2 * π * τ.im := by simp
    rw [this]
    nlinarith [Real.pi_pos]
  have hq : cexp (2 * π * I * τ) = Q⁻¹ := by
    rw [hQ, ← Complex.exp_neg]; congr 1; ring
  obtain ⟨s0, s1, s2, e0, e1, e2⟩ := n77_ac2_theorem334 hQ0 hQ1
  obtain ⟨p0, p1, p2⟩ := n77_ac2_Psi7 τ
  rw [hq]
  refine ⟨by rw [e0]; exact s0, by rw [e1]; exact s1, by rw [e2]; exact s2, ?_, ?_, ?_⟩
  · rw [e0, p0, ← hQ]; ring_nf
  · rw [e1, p1, ← hQ]; ring_nf
  · rw [e2, p2, ← hQ]
    field_simp

end MockTheta.N77
