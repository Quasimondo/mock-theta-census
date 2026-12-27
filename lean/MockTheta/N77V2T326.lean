module

public import MockTheta.N77V3T326
public import MockTheta.N77V2P396
import Mathlib.Tactic

/-!
# v283 Theorem 326 on `−180° < arg t < 90°`

`n77_v2_t326`: `M₀(t) = B̃₀(t)` and `M₁(t) = B̃₁(t)` for `Re x > 0` or `Im x > 0` (`t = −2πix`),
with the continued Mordell integrals `B̃_j = n77_v2_Bc j` of Lemma P396 (1)
(`n77_v2_Bc_diffOn`, `n77_v2_Bc_eq_B`) in `n77_v3_t326_of`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N16

/-- **v283 Theorem 326 on `−180° < arg t < 90°`**: `M₀(t) = B₀(t)` and `M₁(t) = B₁(t)` for all `x`
with `Re x > 0` or `Im x > 0` (`t = −2πix`), where `B_j` is the continuation to the `t`-cut plane
of the Mordell integral `B₀(t) = (60t/π)^{1/2}L(1/5, 10t)`, `B₁(t) = (60t/π)^{1/2}L(2/5, 10t)`
given by Lemma P396 (1).

Scope: `M_j = n77_v3_M0`, `n77_v3_M1` (holomorphic on the `x`-cut plane), `B_j = n77_v2_Bc j`
(holomorphic on the `t`-cut plane). Corrected statement: the text claims `M_j = B_j` on all of
`ℂ ∖ (−∞, 0]`, but `M_j` lives on the `x`-cut plane and `B_j` on the `t`-cut plane; they agree on
`−180° < arg t < 90°`, the component of the common domain containing `Re t > 0` (this includes the
ray `t = −i|t|`), and on `90° < arg t < 180°` the two continuations come from opposite sides. The
proof is the identity theorem from `Re t > 0` (`N21.n21_thm17`), not the maximum modulus route.
[formalises: v283 Theorem 326 (on −180° < arg t < 90°)] -/
theorem n77_v2_t326 {x : ℂ} (hx : 0 < x.re ∨ 0 < x.im) :
    n77_v3_M0 x = n77_v2_Bc 0 (n16_t x) ∧ n77_v3_M1 x = n77_v2_Bc 1 (n16_t x) :=
  n77_v3_t326_of (n77_v2_Bc_diffOn 0) (n77_v2_Bc_diffOn 1)
    (fun t ht ↦ by rw [n77_v2_Bc_eq_B 0 ht]; simp [n77_v2_B, n77_v2_r])
    (fun t ht ↦ by rw [n77_v2_Bc_eq_B 1 ht]; simp [n77_v2_B, n77_v2_r]) hx

end MockTheta.N77
