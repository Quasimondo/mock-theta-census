module

public import MockTheta.N25T266
public import MockTheta.N25T270
import Mathlib.Tactic

/-!
# v247 Corollary 111: the mod-8 Hurwitz congruence on `D ≡ 3 (mod 8)`

The congruence of v245 Theorem 266,
`c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄c)[n] (mod 8)`, for every `n` with
`D = M(n) ≡ 3 (mod 8)`, given v245 Lemma P333 and the congruence of v247 Theorem 270 (1)
(`n25_e_corollary111`), for a sequence `c` with the convolution identity of v245 Lemma P332 and the
mod-4 law of v245 Theorem 264.

Proof (v247): by `n25_e_core`, `c(n) ≡ (θ₄c)[n] + 4S + 2Σ_{r odd} c(n − r²) (mod 8)` and
`½σ₁^{χ₅}(D) = 2H(D) + 4S + 2nh₅(D)`; for `r = j` odd, `M(n − j²) = D − 5j² ≡ 6 (mod 8)` and
`c(n − j²) ≡ 2·3H((D − 5j²)/2) (mod 4)` (`n25_e_law_six`), and the sum of the `3H((D − 5j²)/2)`
is `≡ H(D) + nh₅(D) (mod 2)` by Theorem 270 (2).
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open MockTheta.Z4

/-- The index set of the holomorphic part of `3c_D(F₁₀)` for `D = M(n) ≡ 3 (mod 8)`: the odd
`j` with `j² ≤ n`. -/
lemma n25_e_F10_index {M : ℕ → ℕ} (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    {n : ℕ} (h8 : M n % 8 = 3) :
    (range (M n + 1)).filter (fun j ↦ j % 2 = 1 ∧ 5 * j ^ 2 < M n) =
      (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1) := by
  ext j
  rw [mem_filter, mem_filter, mem_range, mem_Icc, Nat.le_sqrt, ← sq]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨⟨by omega, ?_⟩, h1⟩
    rcases hM with h' | h' <;> have := h' n <;> omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨w, hw⟩ := n25_e_odd_sq h3
    have hj : j ≤ j ^ 2 := Nat.le_self_pow (by norm_num) j
    refine ⟨?_, h3, ?_⟩ <;> rcases hM with h' | h' <;> have := h' n <;> omega

/-- **v247 Corollary 111.** The mod-8 Hurwitz congruence of v245 Theorem 266 for every `n` with
`D = M(n) ≡ 3 (mod 8)`: `H(D) = h ∈ ℤ`, `σ₁^{χ₅}(D) = 2s`, and
`c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄c)[n] (mod 8)`.

Scope: as in `n25_e_theorem266`: an arbitrary sequence `c : ℕ → ℤ` and `M(n) = 5n + 1` or
`M(n) = 5n − 1` (`ℕ`-subtraction) with the hypotheses `hconv` (v245 Lemma P332,
`(θ₄c)[n] = n25_cone5 (M n)`) and `hlaw` (the mod-4 law of v245 Theorem 264); the corollary of the
text is the instance `(c, M) = (n25_cφ, 5n + 1)`, `(n25_cψ, 5n − 1)`, where `M n % 8 = 3` means
`n = 8k + 2`, resp. `n = 8k + 4`. v245 Lemma P333 is the hypothesis `n25_HypP333`, the congruence
`3c_D(F₁₀) ≡ 3H(D) (mod 2)` of v247 Theorem 270 (1) the hypothesis `n25_HypT270` (neither is
formalised; the text says "unconditionally" for "given these two"). `(θ₄f)[n]` appears as
`n25_cone5 (M n)`, `H(D)` is `n25_H`, `½σ₁^{χ₅}(D)` is the integer `s` with `n25_σχ5 D = 2s`.
The tagged instance for `φ₁₀`, `ψ₁₀` is `n25_corollary111` (`N25Main`). -/
theorem n25_e_corollary111 (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (hlaw : n25_Mod4Law c M)
    (hP : n25_HypP333) (hT : n25_HypT270) (n : ℕ) (h8 : M n % 8 = 3) :
    ∃ h s : ℤ, n25_H (M n : ℤ) = h ∧ n25_σχ5 (M n) = 2 * s ∧
      c n ≡ 2 * h + s + 2 * n25_nh5 (M n) + n25_cone5 (M n) [ZMOD 8] := by
  have h4 : M n % 4 = 3 := by omega
  have h5 := n25_e_M_mod5 hM (n := n) (by omega)
  obtain ⟨h, S, hh, -, hσ, hc⟩ := n25_e_core hM hconv hlaw hP h4
  obtain ⟨-, -, -, a, h', ha, hh', hah⟩ := n25_theorem270_two hT (M n) h8 h5
  obtain rfl : h = h' := by
    rw [hh] at hh'
    exact_mod_cast hh'
  have hodd : ∀ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1),
      ∃ m : ℤ, z4_H3 ((M n - 5 * r ^ 2) / 2) = m ∧ (4 : ℤ) ∣ c (n - r ^ 2) - 2 * m := by
    intro r hr
    rw [mem_filter, mem_Icc, Nat.le_sqrt, ← sq] at hr
    obtain ⟨⟨-, hr2⟩, hr3⟩ := hr
    obtain ⟨w, hw⟩ := n25_e_odd_sq hr3
    rw [hw] at hr2 ⊢
    rcases n25_e_M_sub hM hr2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨m, hm, hm'⟩ := n25_e_law_six hlaw (n := n - (8 * w + 1)) (by omega)
      rw [h1] at hm
      exact ⟨m, hm, hm'⟩
    · refine ⟨0, ?_, ?_⟩
      · rw [h3]
        simp [z4_H3, n25_e_red_zero]
      · rw [h1, Nat.sub_self, n25_e_c_zero hconv h2]
        simp
  choose! g hg using hodd
  have hA : n25_e_F10hol (M n) =
      ((∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), g r : ℤ) : ℚ) := by
    rw [n25_e_F10hol, n25_e_F10_index hM h8, Int.cast_sum]
    exact sum_congr rfl fun r hr ↦ (hg r hr).1
  have haA : a = ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), g r := by
    rw [ha] at hA
    exact_mod_cast hA
  have hO : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2) -
      2 * a := by
    rw [haA, mul_sum, ← sum_sub_distrib]
    exact dvd_sum fun r hr ↦ (hg r hr).2
  refine ⟨h, 2 * (h + 2 * S + n25_nh5 (M n)), hh, by rw [hσ]; ring, ?_⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := hO
  obtain ⟨u, hu⟩ := hah.dvd
  obtain ⟨v, hv⟩ := hc
  exact ⟨u - t - v, by linarith⟩

end MockTheta.N25
