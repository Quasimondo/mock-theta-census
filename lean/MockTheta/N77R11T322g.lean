module

public import MockTheta.N77R10K1
public import MockTheta.N77R11Cne
import Mathlib.Tactic

/-!
# v281 Theorem 322 given Lemma P391, with the certified clause of (2)

Theorem 322 (2) holds whenever `A_ε(h, k) ≠ 0`; the text certifies `A_ε ≠ 0` at all 423 odd cusps
`k ≤ 45`. With the kernel-checked ball certificate `n77_r11_C_ne` this clause is now proved, so
Theorem 322 depends only on Lemma P391.
-/

@[expose] public section

namespace MockTheta.N77

/-- **v281 Theorem 322 (2) given Lemma P391**: the log law whenever `C_{h,k,ε} ≠ 0`
(`n77_r10_T322_two`), and `C_{h,k,ε} ≠ 0` at all odd cusps `1 ≤ k ≤ 45`, `gcd(h, k) = 1`,
`ε = ±1` (`n77_r11_C_ne`, by ball arithmetic; the text's Arb certificate).

Scope: `A_ε ≠ 0` is stated as `C_{h,k,ε} = A₀A_ε ≠ 0` (`A₀ ≠ 0` is proved as well).
[formalises: v281 Theorem 322 (2, given Lemma P391)] -/
theorem n77_r11_T322_two :
    type_of% @n77_r10_T322_two ∧ type_of% @n77_r11_C_ne :=
  ⟨@n77_r10_T322_two, @n77_r11_C_ne⟩

/-- **v281 Theorem 322 given Lemma P391.** As `n77_r10_T322_sec` ((1); (2) whenever
`C_{h,k,ε} ≠ 0`; `C_{h,1,ε} ≠ 0`; (3) for `G(±1)` on the sector), together with
`C_{h,k,ε} ≠ 0` at all 423 odd cusps `k ≤ 45` (`n77_r11_C_ne`). Supersedes the tag
`(given Lemma P391 and C ≠ 0)` of `n77_r10_T322_sec`.

Scope: Lemma P391 is the hypothesis `n77_r10_P391 h k` (part (1) with an absolute error, see
`n77_r10_P391`); `A₀(h, k)` uses principal powers.
[formalises: v281 Theorem 322 (given Lemma P391)] -/
theorem n77_r11_T322 :
    type_of% @n77_r10_T322_sec ∧ type_of% @n77_r11_C_ne :=
  ⟨@n77_r10_T322_sec, @n77_r11_C_ne⟩

end MockTheta.N77
