module

public import Mathlib.Init

/-!
# v261 Observation M106: combining base-`2^w` digits in a balanced way

`n77_uu_bc fuel w L` is the number with the base-`2^w` digits `L` (lowest first), combined by
rounds of pairs, so that the kernel never builds the long chain of partial sums that
`N17.n17_comb` builds for many digits. Only used to write large numbers of the certificates.
-/

@[expose] public section

namespace MockTheta.N77

/-- One round: adjacent digits `a, b` (lowest first) become `a + b·2^w`. -/
def n77_uu_pr (w : Nat) : List Nat → List Nat
  | a :: b :: L => Nat.add a (Nat.shiftLeft b w) :: n77_uu_pr w L
  | L => L

/-- The number with the base-`2^w` digits `L` (lowest first; the last one may be larger). -/
def n77_uu_bc : Nat → Nat → List Nat → Nat
  | 0, _, L => L.headD 0
  | _ + 1, _, [] => 0
  | _ + 1, _, [a] => a
  | fuel + 1, w, L => n77_uu_bc fuel (2 * w) (n77_uu_pr w L)

end MockTheta.N77

end
