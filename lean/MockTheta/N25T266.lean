module

public import MockTheta.N25EBase
public import MockTheta.N25ECount
import Mathlib.Tactic

/-!
# v245 Theorem 266: the mod-8 Hurwitz congruence on `D ≡ 7 (mod 8)`

For a coefficient sequence `c` with `(θ₄c)[n] = n25_cone5 (M n)` (v245 Lemma P332) and the mod-4
law of v245 Theorem 264, `M(n) = 5n + 1` or `5n − 1`, and every `n` with `D = M(n) ≡ 7 (mod 8)`:
`c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄c)[n] (mod 8)`, given v245 Lemma P333
(`n25_e_theorem266`).

Proof (v245, with the parity criteria for `H` replaced by `H(D) ≡ τ(D)/2 (mod 2)`,
`MockTheta.Z4.z4_H3_mod`): by `n25_e_core`,
`c(n) ≡ (θ₄c)[n] + 4S + 2Σ_{r odd} c(n − r²) (mod 8)` and `½σ₁^{χ₅}(D) = 2H(D) + 4S + 2nh₅(D)`
with `S = Σ_{m≥1} H(D − 20m²)`; for `r` odd, `M(n − r²) = D − 5r² ≡ 2 (mod 8)` and
`c(n − r²) ≡ 0 (mod 4)` (`n25_e_law_two`); and `H(D) + nh₅(D)` is even: every term of `nh₅(D)` is
odd, and the number of terms is `r(D)/2 ≡ τ(D)/2 ≡ H(D) (mod 2)` (`n25_e_card_nhSet_mod`).
-/

@[expose] public section

open Finset

namespace MockTheta.N25

open MockTheta.Z4

/-- **v245 Theorem 266.** For every `n` with `D = M(n) ≡ 7 (mod 8)`: `H(D) = h ∈ ℤ`,
`σ₁^{χ₅}(D) = 2s` is even, and `c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄c)[n] (mod 8)`.

Scope: stated for an arbitrary sequence `c : ℕ → ℤ` and `M(n) = 5n + 1` (for all `n`) or
`M(n) = 5n − 1` (for all `n`, `ℕ`-subtraction) with the two results of v245 that the text uses as
hypotheses: `hconv`, the identity `(θ₄c)[n] = n25_cone5 (M n)` of Lemma P332, and `hlaw`, the
mod-4 law of Theorem 264 (`n25_Mod4Law`); the theorem of the text is the instance
`(c, M) = (n25_cφ, 5n + 1)`, `(n25_cψ, 5n − 1)`, where `M n % 8 = 7` means `n = 8k + 6`, resp.
`n = 8k`, `k ≥ 1`. Lemma P333 is the hypothesis `n25_HypP333` (holomorphic projection and the
valence formula, not formalised). `(θ₄f)[n]` appears as `n25_cone5 (M n)` (equal by `hconv`),
`H(D)` is `n25_H` (reduced forms, `MockTheta.Z4.z4_H3 D / 3`), `½σ₁^{χ₅}(D)` is the integer `s`
with `n25_σχ5 D = 2s`. The integrality of `H(D)` is part of the statement.
The tagged instance for `φ₁₀`, `ψ₁₀` is `n25_theorem266` (`N25Main`). -/
theorem n25_e_theorem266 (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hM : (∀ n, M n = 5 * n + 1) ∨ (∀ n, M n = 5 * n - 1))
    (hconv : ∀ n, n25_conv n25_θ4c c n = n25_cone5 (M n)) (hlaw : n25_Mod4Law c M)
    (hP : n25_HypP333) (n : ℕ) (h8 : M n % 8 = 7) :
    ∃ h s : ℤ, n25_H (M n : ℤ) = h ∧ n25_σχ5 (M n) = 2 * s ∧
      c n ≡ 2 * h + s + 2 * n25_nh5 (M n) + n25_cone5 (M n) [ZMOD 8] := by
  have h4 : M n % 4 = 3 := by omega
  have h5 := n25_e_M_mod5 hM (n := n) (by omega)
  obtain ⟨h, S, hh, hmod, hσ, hc⟩ := n25_e_core hM hconv hlaw hP h4
  have hodd : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 n.sqrt).filter (fun r ↦ r % 2 = 1), c (n - r ^ 2) := by
    refine dvd_sum fun r hr ↦ ?_
    rw [mem_filter, mem_Icc, Nat.le_sqrt, ← sq] at hr
    obtain ⟨⟨-, hr2⟩, hr3⟩ := hr
    obtain ⟨w, hw⟩ := n25_e_odd_sq hr3
    rw [hw] at hr2 ⊢
    rcases n25_e_M_sub hM hr2 with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · exact n25_e_law_two hlaw (by omega) (n25_e_M_mod5 hM h2)
    · rw [h1, Nat.sub_self, n25_e_c_zero hconv h2]
      exact dvd_zero _
  have hpar : (2 : ℤ) ∣ h + n25_nh5 (M n) := by
    have a1 := n25_e_nh5_mod_seven h8
    have a2 := n25_e_card_nhSet_mod h4 h5
    have a3 := hmod.dvd
    omega
  refine ⟨h, 2 * (h + 2 * S + n25_nh5 (M n)), hh, by rw [hσ]; ring, ?_⟩
  rw [Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨u, hu⟩ := hpar
  obtain ⟨v, hv⟩ := hc
  exact ⟨u - t - v, by linarith⟩

end MockTheta.N25
