module

public import MockTheta.N77CSpec
import Mathlib.Tactic

/-!
# Certified contours with pieces given by balls

The checks of `MockTheta.N77CWalk` move the whole contour rigidly with the saddle. Here every
piece of a contour is a segment `[A(a), B(a)]` whose two ends are given, for all `a` of a box at
once, by balls `A ∋ A(a)`, `B ∋ B(a)`: an end may be fixed (`A(a) = A`), move with the saddle
(`A(a) = w₀(a) + c`) or anything else enclosed by a ball. This is the form of the contours of the
texts (v267–v270), whose pieces join the moving line through `w₀(a)` to fixed points.

For a box `|a − a_c| ≤ r_a` with a ball `B0 ∋ w₀(a)` (centre `z*`), a ball `V0 ∋ V(z*; a_c)` and
`E0 ≥ |V(w₀(a); a_c) − V(z*; a_c)|`, the value of `D(w; a) = V(w; a) − V(w₀(a); a)` at a point
`w` of a ball `W` lies in `V(W; a_c) − V0` grown by `E0 + 2π·r_a·|w − w₀|` (`n77_ss_val`).
Between two points of a segment the bound `|V″| ≤ M` gives the interpolation of
`MockTheta.N77CAna` (`n77_ss_chunk`, `n77_ss_walk`, `n77_ss_seg`). The core near `w₀` is checked
by convexity (`n77_ss_cchunk`, `n77_ss_cwalk`), the first points of the infinite rays by
`n77_ss_ptOK`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The context of a box of `a`: `a_c = ac/S`, radius `ra/S`, the ball `B0` of `w₀(a)`, the ball
`V0` of `V(z*; a_c)` (`z*` the centre of `B0`), and `E0/S ≥ |V(w₀(a); a_c) − V(z*; a_c)|`. -/
structure n77_ss_Ctx where
  ac : ℤ
  ra : ℤ
  B0 : CBall
  V0 : CBall
  E0 : ℤ

/-- The point `((N − k)·A + k·B)/N` of the segment `[A, B]` as a ball. -/
def n77_ss_ptB (A B : CBall) (N k : ℤ) : CBall :=
  add (mul (n77_c_qB N (N - k) 0) A) (mul (n77_c_qB N k 0) B)

/-- Lower bounds for `S·Im(u_k·D(w; a))` at the points `w` of the ball `W`. -/
def n77_ss_val (P : n77_c_Par) (cx : n77_ss_Ctx) (W : CBall) : Option (ℤ × ℤ) :=
  (n77_c_vB P.N ⟨cx.ac, 0, 0⟩ W).map fun Vw ↦
    let Dw := n77_c_grow (add Vw (neg cx.V0))
      (cx.E0 + 2 * n77_c_piHi * cx.ra * n77_c_nUp (add W (neg cx.B0)) / (S * S) + 2)
    ((mul P.u1 Dw).im - (mul P.u1 Dw).rad, (mul P.u2 Dw).im - (mul P.u2 Dw).rad)

/-- The check of the chunk `[k, k']` of the segment `[A, B]` (`N` parts); the state is the pair
of lower bounds at the point `k`, the result the pair at the point `k'`. -/
def n77_ss_chunk (P : n77_c_Par) (cx : n77_ss_Ctx) (A B : CBall) (N k k' : ℤ)
    (st : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if 0 ≤ k ∧ k < k' ∧ k' ≤ N then
    let Pb := n77_ss_ptB A B N k
    let Qb := n77_ss_ptB A B N k'
    let Mb := n77_ss_ptB A B (2 * N) (k + k')
    let ℓ := n77_c_nUp (mul (n77_c_qB N (k' - k) 0) (add B (neg A)))
    (n77_c_v2B (n77_c_grow Mb (ℓ / 2 + 1))).bind fun V2 ↦
      let K0 := (ℓ * ℓ / S + 1) * n77_c_nUp V2 / S + 1
      let K1 := K0 * n77_c_nUp P.u1 / (8 * S) + 1
      let K2 := K0 * n77_c_nUp P.u2 / (8 * S) + 1
      (n77_ss_val P cx Qb).bind fun L ↦
        let T := n77_c_tgt (n77_c_nUp (add Pb (neg cx.B0))) (n77_c_nUp (add Qb (neg cx.B0)))
        if P.n1 * T ≤ P.d1 * (min st.1 L.1 - K1) ∧ P.n2 * T ≤ P.d2 * (min st.2 L.2 - K2) then
          some L
        else none
  else none

/-- The walk along the segment `[A, B]`. -/
def n77_ss_walk (P : n77_c_Par) (cx : n77_ss_Ctx) (A B : CBall) (N : ℤ) :
    List ℕ → ℤ × ℤ → Option (ℤ × ℤ)
  | k :: k' :: rest, st =>
    (n77_ss_chunk P cx A B N k k' st).bind (n77_ss_walk P cx A B N (k' :: rest))
  | _, st => some st

/-- **The check of a segment** `[A, B]` with the chunk list `ks` (from `0` to `N`). -/
def n77_ss_seg (P : n77_c_Par) (cx : n77_ss_Ctx) (A B : CBall) (N : ℕ) (ks : List ℕ) : Bool :=
  n77_c_listOK N ks &&
    match n77_ss_val P cx A with
    | some L => (n77_ss_walk P cx A B N ks L).isSome
    | none => false

/-- The check of the chunk `[k, k']` of the core `w₀ + t·c`, `0 ≤ t ≤ 1` (`cB ∋ c`, `C2 ∋ c²`,
`R1 ≥ S·|c|`): `Im(u_k·c²·V″) ≥ 2·(n_k/d_k)·|c|²` there. -/
def n77_ss_cchunk (P : n77_c_Par) (cx : n77_ss_Ctx) (cB C2 : CBall) (R1 N k k' : ℤ) : Bool :=
  decide (0 ≤ k ∧ k < k' ∧ k' ≤ N) &&
    let Mb := n77_ss_ptB cx.B0 (add cx.B0 cB) (2 * N) (k + k')
    let ℓ := n77_c_nUp (mul (n77_c_qB N (k' - k) 0) cB)
    match n77_c_v2B (n77_c_grow Mb (ℓ / 2 + 1)) with
    | some V2 =>
      decide (2 * P.n1 * (R1 * R1 / S + 1) ≤ P.d1 * ((mul P.u1 (mul C2 V2)).im -
          (mul P.u1 (mul C2 V2)).rad) ∧
        2 * P.n2 * (R1 * R1 / S + 1) ≤ P.d2 * ((mul P.u2 (mul C2 V2)).im -
          (mul P.u2 (mul C2 V2)).rad))
    | none => false

/-- The walk along the core. -/
def n77_ss_cwalk (P : n77_c_Par) (cx : n77_ss_Ctx) (cB C2 : CBall) (R1 N : ℤ) : List ℕ → Bool
  | k :: k' :: rest =>
    n77_ss_cchunk P cx cB C2 R1 N k k' && n77_ss_cwalk P cx cB C2 R1 N (k' :: rest)
  | _ => true

/-- **The check of the core** `w₀ + t·c`, `−1 ≤ t ≤ 1`, with the chunk lists `ku`, `kd`. -/
def n77_ss_core (P : n77_c_Par) (cx : n77_ss_Ctx) (cB : CBall) (N : ℕ) (ku kd : List ℕ) : Bool :=
  n77_c_listOK N ku && n77_c_listOK N kd &&
    n77_ss_cwalk P cx cB (mul cB cB) (n77_c_nUp cB) N ku &&
    n77_ss_cwalk P cx (neg cB) (mul cB cB) (n77_c_nUp cB) N kd

/-- The check at the first point of an infinite ray: `Im(u_k·D) ≥ (n_k/d_k)·|w − w₀|` on `W`. -/
def n77_ss_ptOK (P : n77_c_Par) (cx : n77_ss_Ctx) (W : CBall) : Bool :=
  match n77_ss_val P cx W with
  | some L => decide (P.n1 * n77_c_nUp (add W (neg cx.B0)) ≤ P.d1 * L.1 ∧
      P.n2 * n77_c_nUp (add W (neg cx.B0)) ≤ P.d2 * L.2)
  | none => false

/-- The context of the box `x₀ ≤ a·S ≤ x₁` from a ball `B0` of `w₀`: `V0 = V(z*; a_c)` and
`E0 = δ·(2·M0·δ + 2π·r_a) + 1` with `M0 ≥ |V″|` on `B0` (`none` if not enclosed). -/
def n77_ss_cx (N : ℕ) (x0 x1 : ℤ) (B0 : CBall) : Option n77_ss_Ctx :=
  (n77_c_vB N ⟨(x0 + x1) / 2, 0, 0⟩ ⟨B0.re, B0.im, 0⟩).bind fun V0 ↦
    (n77_c_v2B B0).map fun M ↦
      let ra := (x1 - x0) / 2 + 1
      ⟨(x0 + x1) / 2, ra, B0, V0,
        B0.rad * (2 * n77_c_nUp M * B0.rad / S + 2 * n77_c_piHi * ra / S + 2) / S + 1⟩

end MockTheta.N77
