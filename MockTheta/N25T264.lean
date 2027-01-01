module

public import MockTheta.N25T264B
import Mathlib.Tactic

/-!
# v245 Theorem 264: the mod-4 classification of `φ₁₀`, `ψ₁₀`

`docs/addendum-v245.md` §2. For a coefficient sequence `c : ℕ → ℤ` and `M(n) = 5n + 1` or
`M(n) = 5n − 1` with `(θ₄ · Σ c(n)qⁿ)[n] = n25_cone5 (M n)` (the identity of v245 Lemma P332 for
`c = c(φ₁₀; ·)`, resp. `c = c(ψ₁₀; ·)`), and with the classical number of representations by
`s² + 5k²` as the hypothesis `n25_HypNeg5`:

* `n25_t264_law`: `c(n) ≡ [M = s²](−1)^{⌊2s/5⌋} + 2·#{d ∣ M_odd : d ≡ 3 (mod 4)} (mod 4)` for
  `M = M(n) > 0` (`n25_Mod4Law c M`);
* `n25_t264`: v245 Theorem 264 in the form of the text.

The proof: `θ₄² ≡ 1 (mod 4)` gives `c(n) ≡ cone5(M) + 2N₋(M)` (`n25_b_conv_mod4`,
`n25_b_conv_e`), `cone5(M) ≡ [M = s²](−1)^{⌊2s/5⌋} + 2N₊(M)` with `2N₊(M) + [M = □] = #coneSet M
= Σ_{d∣M} χ₅(d)` and `2N₋(M) + [M = □] = Σ_{d∣M} χ₋₄(d)χ₅(d)` (`MockTheta.N25T264B`), and the
pairing of the divisors (`n25_b_chi_sum` in `MockTheta.N25T264A`) replaces the case distinction
of the text over the primes modulo 20.
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

open QSeries.Arithmetic.GoldenInt

/-! ## `θ₄² ≡ 1 (mod 4)` -/

/-- `θ₄ = 1 + 2Σ_{k≥1} (−1)^k q^{k²}`: the coefficients of `(θ₄ − 1)/2`. -/
def n25_b_e (n : ℕ) : ℤ := if n = 0 then 0 else if IsSquare n then (-1) ^ n.sqrt else 0

lemma n25_b_θ4c (n : ℕ) : n25_θ4c n = (if n = 0 then 1 else 0) + 2 * n25_b_e n := by
  unfold n25_θ4c n25_b_e
  split_ifs <;> ring

lemma n25_b_coeff_mul (a b : ℕ → ℤ) (n : ℕ) :
    coeff n (PowerSeries.mk a * PowerSeries.mk b) = n25_conv a b n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, n25_conv]
  simp only [coeff_mk, Nat.succ_eq_add_one]

/-- If `θ₄ · C = G`, then `C ≡ G + 2·((θ₄ − 1)/2)·G (mod 4)` (as `θ₄² ≡ 1 (mod 4)`). -/
lemma n25_b_conv_mod4 (c g : ℕ → ℤ) (hconv : ∀ n, n25_conv n25_θ4c c n = g n) (n : ℕ) :
    c n ≡ g n + 2 * n25_conv n25_b_e g n [ZMOD 4] := by
  set Θ : ℤ⟦X⟧ := PowerSeries.mk n25_θ4c with hΘ
  set E : ℤ⟦X⟧ := PowerSeries.mk n25_b_e with hE
  set F : ℤ⟦X⟧ := PowerSeries.mk c with hF
  set G : ℤ⟦X⟧ := PowerSeries.mk g with hG
  have h1 : Θ = 1 + C 2 * E := by
    ext k
    simp only [hΘ, hE, coeff_mk, map_add, coeff_one, coeff_C_mul]
    exact n25_b_θ4c k
  have h2 : Θ * F = G := by
    ext k
    rw [hΘ, hF, n25_b_coeff_mul, hconv, hG, coeff_mk]
  have h4 : (C 2 : ℤ⟦X⟧) = 2 := map_ofNat C 2
  have h5 : (C 4 : ℤ⟦X⟧) = 4 := map_ofNat C 4
  have key : F = G + C 2 * (E * G) - C 4 * ((E + E * E) * F) := by
    rw [← h2, h1, h4, h5]
    ring
  have h3 := congrArg (coeff n) key
  rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, hE, hG, n25_b_coeff_mul, ← hG, ← hE] at h3
  simp only [hF, hG, coeff_mk] at h3
  rw [Int.modEq_iff_dvd]
  exact ⟨coeff n ((E + E * E) * F), by rw [h3]; ring⟩

/-- `((θ₄ − 1)/2 · G)[n] ≡ #{k ≥ 1 : k² ≤ n, G[n − k²] odd} (mod 2)`. -/
lemma n25_b_conv_e (g : ℕ → ℤ) (Q : ℕ → Prop) [DecidablePred Q]
    (hg : ∀ j, (2 : ℤ) ∣ g j - if Q j then 1 else 0) (n : ℕ) :
    (2 : ℤ) ∣ n25_conv n25_b_e g n -
      (((range (n + 1)).filter fun i ↦ i ≠ 0 ∧ IsSquare i ∧ Q (n - i)).card : ℤ) := by
  rw [card_filter, Nat.cast_sum, n25_conv, ← sum_sub_distrib]
  refine dvd_sum fun i _ ↦ ?_
  obtain ⟨t, ht⟩ := hg (n - i)
  unfold n25_b_e
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : IsSquare i
  · rw [ite_eq_right h0, ite_eq_left h1]
    by_cases h2 : Q (n - i)
    · rw [ite_eq_left h2] at ht
      rw [ite_eq_left ⟨h0, h1, h2⟩]
      rcases neg_one_pow_eq_or ℤ i.sqrt with h | h <;> rw [h] <;> push_cast <;> omega
    · rw [ite_eq_right h2] at ht
      rw [ite_eq_right fun h ↦ h2 h.2.2]
      rcases neg_one_pow_eq_or ℤ i.sqrt with h | h <;> rw [h] <;> push_cast <;> omega
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right fun h ↦ h1 h.2.1]
    simp

/-! ## The law -/

/-- The `k² ≥ 1` with `M(n − k²)` a positive square are those with `M(n) − 5k²` a positive
square. -/
lemma n25_b_Nm_eq (M : ℕ → ℕ) (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1)) (n : ℕ) :
    ((range (n + 1)).filter fun i ↦ i ≠ 0 ∧ IsSquare i ∧ IsSquare (M (n - i)) ∧ 0 < M (n - i)) =
      n25_b_Nm (M n) := by
  ext i
  simp only [n25_b_Nm, mem_filter, mem_range]
  rcases hM with h | h
  · rw [h n, h (n - i)]
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      rw [show 5 * (n - i) + 1 = 5 * n + 1 - 5 * i by omega] at h4
      exact ⟨by omega, h2, h3, h4, by omega⟩
    · rintro ⟨-, h2, h3, h4, h5⟩
      rw [show 5 * n + 1 - 5 * i = 5 * (n - i) + 1 by omega] at h4
      exact ⟨by omega, h2, h3, h4, by omega⟩
  · rw [h n, h (n - i)]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rw [show 5 * (n - i) - 1 = 5 * n - 1 - 5 * i by omega] at h4
      exact ⟨by omega, h2, h3, h4, by omega⟩
    · rintro ⟨-, h2, h3, h4, h5⟩
      rw [show 5 * n - 1 - 5 * i = 5 * (n - i) - 1 by omega] at h4
      exact ⟨by omega, h2, h3, h4, by omega⟩

lemma n25_b_M_mod (M : ℕ → ℕ) (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1)) (n : ℕ)
    (hn : 0 < M n) : M n % 5 = 1 ∨ M n % 5 = 4 := by
  rcases hM with h | h <;> rw [h] at hn ⊢ <;> omega

/-- **The mod-4 law of v245 Theorem 264**: if `(θ₄ · Σ c(n)qⁿ)[n] = n25_cone5 (M n)` with
`M(n) = 5n + 1` or `M(n) = 5n − 1`, then for `M = M(n) > 0`
`c(n) ≡ [M = s²](−1)^{⌊2s/5⌋} + 2·#{d ∣ M_odd : d ≡ 3 (mod 4)} (mod 4)`.

Scope: the first half of the proof of v245 Theorem 264 (up to the evaluation of
`N₊(M) + N₋(M)` modulo 2, here in the closed form `#{d ∣ M_odd : d ≡ 3 (mod 4)}` in place of
the case distinction of the text), for an abstract sequence `c` that satisfies the convolution
identity of v245 Lemma P332 (to be instantiated with `(n25_cφ, 5n + 1)` and `(n25_cψ, 5n − 1)`;
`5n − 1` is the truncated subtraction, `M(0) = 0` is excluded by `0 < M n` in `n25_Mod4Law`).
The count `r₊(M) = Σ_{d∣M} χ₅(d)` of the ideals of `ℤ[φ]` is proved (`n25_b_card_cone`); the
count `r₋(M)` of the representations by `s² + 5k²` is the hypothesis `n25_HypNeg5`. (No tag:
the statement of the text is `n25_t264` below.) -/
theorem n25_t264_law (hneg : n25_HypNeg5) (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) : n25_Mod4Law c M := by
  intro n hn
  have h5 := n25_b_M_mod M hM n hn
  have s1 := n25_b_conv_mod4 c (fun n ↦ n25_cone5 (M n)) hconv n
  have s2 := n25_b_conv_e (fun n ↦ n25_cone5 (M n)) (fun j ↦ IsSquare (M j) ∧ 0 < M j)
    (fun j ↦ n25_b_cone5_mod2 (M j)) n
  rw [n25_b_Nm_eq M hM n] at s2
  have s3 := n25_b_cone5_mod4 (M n) hn
  rw [n25_b_card_cone (M n) h5] at s3
  have s4 := n25_b_card_rep (M n) (by omega)
  rw [hneg (M n) h5] at s4
  have s5 := n25_b_chi_sum (M n) h5
  rw [Int.modEq_iff_dvd] at s1 s3 s5 ⊢
  omega

/-! ## Theorem 264 in the form of the text -/

lemma n25_b_sqTerm_val (M : ℕ) : (IsSquare M → n25_sqTerm M = 1 ∨ n25_sqTerm M = -1) ∧
    (¬ IsSquare M → n25_sqTerm M = 0) := by
  unfold n25_sqTerm
  refine ⟨fun h ↦ ?_, fun h ↦ ite_eq_right h⟩
  rw [ite_eq_left h]
  exact neg_one_pow_eq_or ℤ _

/-- For `M ≡ ±1 (mod 5)`, not a square, the odd part of `M` is not a square. -/
lemma n25_b_nonsq (M : ℕ) (h5 : M % 5 = 1 ∨ M % 5 = 4) (hsq : ¬ IsSquare M) :
    ¬ IsSquare (n25_oddPart M) := by
  rintro ⟨t, ht⟩
  have hiff := n25_b_sq_iff M
  have hodd : ¬ Even (M.factorization 2) := fun h ↦ hsq (hiff.2 ⟨h, ⟨t, ht⟩⟩)
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hodd
  have h2 := (n25_b_two_pow_mod5 j).2
  rw [← hj] at h2
  have hMm := (n25_b_oddPart_spec M (by omega)).1
  have hmod := Nat.mul_mod (2 ^ M.factorization 2) (n25_oddPart M) 5
  rw [hMm, ht, Nat.mul_mod t t 5] at hmod
  have ht5 := Nat.mod_lt t (by norm_num : 5 > 0)
  generalize t % 5 = y at *
  rcases h2 with h2 | h2 <;> rw [h2] at hmod <;> interval_cases y <;> omega

/-- **v245 Theorem 264** for a coefficient sequence `c` with
`(θ₄ · Σ c(n)qⁿ)[n] = n25_cone5 (M n)`, `M(n) = 5n + 1` or `M(n) = 5n − 1`; let
`M = M(n) > 0`, `M_odd` its odd part.

1. `c(n)` is odd iff `M` is a square, and if `M = s²`, `s > 0`, then
   `c(n) ≡ (−1)^{⌊2s/5⌋}χ₋₄(s_odd) (mod 4)`;
2. if `M` is not a square, then `c(n)` is even, `c(n) ≡ 2 (mod 4)` iff
   `M_odd = p^{4e+1}k²` with a prime `p ≡ 3 (mod 4)`, `e ≥ 0`, `p ∤ k`, and `c(n) ≡ 0 (mod 4)`
   otherwise.

Scope: stated once for an abstract sequence `c : ℕ → ℤ` and `M : ℕ → ℕ` that satisfy the
convolution identity of v245 Lemma P332 (hypothesis `hconv`; the text's two cases are
`c = n25_cφ`, `M n = 5n + 1`, `n ≥ 0`, and `c = n25_cψ`, `M n = 5n − 1`, `n ≥ 1`: the truncated
subtraction gives `M 0 = 0`, excluded by `0 < M n`). `M_odd = n25_oddPart (M n)`,
`s_odd = n25_oddPart s`, `χ₋₄ = n25_χ4`. The count `r₊(M) = Σ_{d∣M} χ₅(d)` of the ideals of
`ℤ[φ]` is proved; the count of the representations of `M ≡ ±1 (mod 5)` by `s² + 5k²`
(`r₋(M)` of the text) is the hypothesis `n25_HypNeg5`. The proof evaluates `N₊ + N₋` modulo 2
by pairing the divisors (`n25_t264_law`) instead of the text's case distinction.

The tagged instance for `φ₁₀`, `ψ₁₀` without hypotheses is `n25_theorem264` (`N25Main`). -/
theorem n25_t264 (hneg : n25_HypNeg5) (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (n : ℕ) (hn : 0 < M n) :
    ((Odd (c n) ↔ IsSquare (M n)) ∧
      ∀ s : ℕ, 0 < s → M n = s ^ 2 →
        c n ≡ (-1) ^ (2 * s / 5) * n25_χ4 (n25_oddPart s) [ZMOD 4]) ∧
    (¬ IsSquare (M n) → Even (c n) ∧
      (c n ≡ 2 [ZMOD 4] ↔ ∃ p e k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ k ∧
        n25_oddPart (M n) = p ^ (4 * e + 1) * k ^ 2) ∧
      ((¬ ∃ p e k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ k ∧
        n25_oddPart (M n) = p ^ (4 * e + 1) * k ^ 2) → c n ≡ 0 [ZMOD 4])) := by
  have hL := n25_t264_law hneg c M hM hconv n hn
  have h5 := n25_b_M_mod M hM n hn
  have hval := n25_b_sqTerm_val (M n)
  rw [Int.modEq_iff_dvd] at hL
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Int.odd_iff]
    constructor
    · intro h
      by_contra hsq
      have := hval.2 hsq
      omega
    · intro hsq
      rcases hval.1 hsq with h | h <;> omega
  · intro s hs hMs
    have hodd := (n25_b_oddPart_spec s hs).2
    have hd3 := n25_b_d3_sq (n25_oddPart s) hodd
    rw [Nat.odd_iff] at hd3
    have hsq : n25_sqTerm (M n) = (-1) ^ (2 * s / 5) := by
      rw [n25_sqTerm, hMs, ite_eq_left ⟨s, sq s⟩, Nat.sqrt_eq']
    have hop : n25_oddPart (M n) = n25_oddPart s * n25_oddPart s := by
      rw [hMs, sq, n25_b_oddPart_mul]
    rw [hsq, hop] at hL
    rw [Int.modEq_iff_dvd]
    rcases n25_b_χ4_odd hodd with ⟨hχ, h4⟩ | ⟨hχ, h4⟩ <;> rw [hχ] <;>
      rcases neg_one_pow_eq_or ℤ (2 * s / 5) with h | h <;> rw [h] at hL ⊢ <;> omega
  · intro hsq
    have h0 := hval.2 hsq
    have hodd := (n25_b_oddPart_spec (M n) hn).2
    have hform := n25_b_d3_form (n25_oddPart (M n)) hodd (n25_b_nonsq (M n) h5 hsq)
    rw [Nat.odd_iff] at hform
    rw [← hform, Int.even_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    refine ⟨by omega, ⟨fun h ↦ by omega, fun h ↦ by omega⟩, fun h ↦ by omega⟩

end MockTheta.N25
