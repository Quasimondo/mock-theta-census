module

public import MockTheta.N41Par
public import MockTheta.N40T266
public import QSeries.Arithmetic.SqrtNegTen
import Mathlib.Tactic

/-!
# v247 Theorem 270 (2) and Corollary 111 without the congruence of Theorem 270 (1)

The elementary form `n40_ParT270` of v247 Theorem 270 (2) (`N40Par`): for `D ≡ 3 (mod 8)`,
`(D/5) = 1`, `Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) ≡ #small(D) (mod 2)`, is proved here
(`n41_parT270`) by representation numbers of binary forms instead of holomorphic projection:

1. for `N = (D − 5j²)/2` (`N ≡ 3 (mod 4)`, `N ≡ ±2 (mod 5)`), `#small(N)` has the parity of the
   number of positive solutions of `u² + 5y² = 2N` (`n41_pos5_mod`, ideals of `ℤ[√−5]`);
2. so the left side is `≡ #{u, y, j ≥ 1 : u² + 5y² + 5j² = D}`, and by the involution `y ↔ j`
   this is `≡ #{u, y ≥ 1 : u² + 10y² = D} (mod 2)` (`n41_sum_pos5_mod`);
3. the number of all integer solutions of `u² + 10y² = D` is `2Σ_{d∣D} χ₋₄₀(d)`
   (`card_sq_add_ten_sq`, ideals of `ℤ[√−10]`: class number `2`, and ideals of norm `≡ ±1
   (mod 5)` are principal), four times the positive ones, and `Σ_{d∣D} χ₋₄₀(d) ≡ 2#small(D)
   (mod 4)` as `χ₋₄₀(D) = 1` (`n41_pos10_mod`).

Consequences: v247 Theorem 270 (2) without hypothesis (`n41_theorem270_two`) and v247
Corollary 111 given only `n40_ParP333` (`n41_corollary111`).
-/

@[expose] public section

open Finset

namespace MockTheta.N41

open MockTheta.Z4 MockTheta.N25 MockTheta.N40 QSeries.Arithmetic

open SqrtNegTen GoldenInt in
/-- **Step 3.** For `D ≡ 3 (mod 8)`, `D ≡ ±1 (mod 5)`:
`#{u, y ≥ 1 : u² + 10y² = D} ≡ #small(D) (mod 2)`. -/
theorem n41_pos10_mod {D : ℕ} (h8 : D % 8 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    ((n41_pos 10 D).card : ℤ) ≡ (z4_small D).card [ZMOD 2] := by
  have hD : D ≠ 0 := by omega
  have hq := DivisorPairing.card_quadrants (c := 10) (by norm_num) D (by
    intro s k h
    have hs := n41_sq_mod4 s
    constructor
    · rintro rfl; omega
    · rintro rfl; omega)
  have hc := card_sq_add_ten_sq (M := D) h5
  have hm := DivisorPairing.sum_divisors_modEq_four (f := fun d ↦ chi8n d * chi5 d)
    (fun a b ↦ by simp only [chi8n_mul, chi5_mul]; ring) hD (n41_nat_nsq (by omega)) (by
      intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      have h2 : d % 2 = 1 := by
        rcases Nat.even_or_odd d with he | ho
        · exact absurd (he.two_dvd.trans hdvd) (by omega)
        · exact Nat.odd_iff.1 ho
      have h5' : d % 5 ≠ 0 := fun h0 ↦ by
        have := (Nat.dvd_of_mod_eq_zero h0).trans hdvd
        omega
      simp only [chi8n, chi5]
      split_ifs <;> omega) (by
      simp only [chi8n, chi5]
      split_ifs <;> omega)
  change _ = 4 * (n41_pos 10 D).card at hq
  rw [hq] at hc
  have h4c : ((4 * (n41_pos 10 D).card : ℕ) : ℤ) = 4 * ((n41_pos 10 D).card : ℤ) := by
    push_cast; ring
  rw [h4c] at hc
  have hm' : ∑ d ∈ D.divisors, chi8n d * chi5 d ≡ 2 * ((z4_small D).card : ℤ) [ZMOD 4] := hm
  unfold Int.ModEq at hm' ⊢
  omega

/-- **The elementary form of v247 Theorem 270 (2)**: for `D ≡ 3 (mod 8)`, `D ≡ ±1 (mod 5)`,
`Σ_{j ≥ 1 odd, 5j² < D} #small((D − 5j²)/2) ≡ #small(D) (mod 2)`. -/
theorem n41_parT270 : n40_ParT270 := by
  intro D h8 h5
  refine (Int.ModEq.sum fun j hj ↦ ?_).trans ((n41_sum_pos5_mod h8).trans (n41_pos10_mod h8 h5))
  rw [mem_filter] at hj
  obtain ⟨-, hodd, hlt⟩ := hj
  have hsq := n41_nat_sq_mod8 hodd
  have e : D - 5 * j ^ 2 = 2 * ((D - 5 * j ^ 2) / 2) := by omega
  rw [e, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  exact (n41_pos5_mod (N := (D - 5 * j ^ 2) / 2) (by omega) (by omega)).symm

/-- **v247 Theorem 270 (2).** For every `D ≡ 3 (mod 8)` with `(D/5) = +1`: `5j² − 2m² = D` has no
solution, so the second sum of `3c_D(F₁₀)` vanishes; `nh₅(D)` is even; and
`Σ_{j≥1 odd, 5j² < D} 3H((D − 5j²)/2) ≡ H(D) + nh₅(D) (mod 2)` (both sides integers).

Scope: the statement of `n25_theorem270_two` without its hypothesis `n25_HypT270` (the
congruence of part (1)); `(D/5) = +1` is `D % 5 = 1 ∨ D % 5 = 4`. Proved through the elementary
form `n41_parT270` (representation numbers of `u² + 5y²` and `u² + 10y²`), not by holomorphic
projection; the first sum is `n25_e_F10hol D`, the second `n25_e_F10non D`, `H(D)` is `n25_H`.
[formalises: v247 Theorem 270 (2)] -/
theorem n41_theorem270_two (D : ℕ) (h8 : D % 8 = 3) (h5 : D % 5 = 1 ∨ D % 5 = 4) :
    (∀ j m : ℤ, 5 * j ^ 2 - 2 * m ^ 2 ≠ (D : ℤ)) ∧ n25_e_F10non D = 0 ∧
      (2 : ℤ) ∣ n25_nh5 D ∧
      ∃ a h : ℤ, n25_e_F10hol D = a ∧ n25_H (D : ℤ) = h ∧ a ≡ h + n25_nh5 D [ZMOD 2] :=
  ⟨n25_e_no_pell h5, by rw [n25_e_F10non, n25_e_pell_empty h5, sum_empty], n25_e_nh5_even h8,
    n40_F10hol_mod n41_parT270 h8 h5⟩

/-- **v247 Corollary 111 given Lemma P333.** For `n = 8k + 2`, `D = 40k + 11`, `f = φ₁₀`, and for
`n = 8k + 4`, `D = 40k + 19`, `f = ψ₁₀` (`k ≥ 0`):
`c(f; n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8)`.

Scope: the statement of `n25_corollary111`; the hypothesis is `n40_ParP333`, the consequence of
v245 Lemma P333 used (P333 times `4` modulo `16`; implied by `n25_HypP333`,
`n40_parP333_of_hyp`). The congruence of v247 Theorem 270 (1) is no longer assumed: its part (2)
is `n41_parT270`.
[formalises: v247 Corollary 111 (given Lemma P333)] -/
theorem n41_corollary111 (hP : n40_ParP333) :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 11 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 11) = 2 * s ∧
      n25_cφ (8 * k + 2) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 11) +
        n25_conv n25_θ4c n25_cφ (8 * k + 2) [ZMOD 8]) ∧
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 19 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 19) = 2 * s ∧
      n25_cψ (8 * k + 4) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 19) +
        n25_conv n25_θ4c n25_cψ (8 * k + 4) [ZMOD 8]) :=
  n40_corollary111 hP n41_parT270

end MockTheta.N41
