module

public import MockTheta.N77CBall
import Mathlib.Tactic

/-!
# The check of one box of `a` for a contour moving rigidly with the saddle

For a box `x₀ ≤ a·S ≤ x₁` the contour is `C_a = w₀(a) + Γ` with a fixed polyline `Γ` of offsets
(over the denominator `Q`): the core `[c₁, −c₁]` through `0` (`c₁ = m·(d_r + i·d_i)/Q`, so `C_a` is
the line `w₀ + s·d`, `d = (d_r + i·d_i)/d_n`, there), the upper chain `c₁ → c₂ → c₃ → c₄` and the
left ray `w₀ + c₄ − r`, the lower chain `−c₁ → l₂` and the right ray `w₀ + l₂ + r`.

With `z*` the centre and `δ` the radius of a ball of `w₀(a)` over the box, and `a_c` a point of
the box, every quantity is reduced to `a = a_c` and `w₀ = z*`:

* the core: `Im(u·c₁²·V″) ≥ 2c·|c₁|²` on discs covering `z* + [0, ±c₁]` (convexity);
* the chains are cut into chunks `[p, q]`; at each end point, `D(w₀ + q; a)` lies within
  `δ·G + 2π|a − a_c|·|q|` of `V(z* + q; a_c) − V(z*; a_c)` (`n77_c_bp`), where `G` bounds
  `|V′(z + q) − V′(z)|` on `|z − z*| ≤ δ`, accumulated along the chain from bounds for `V″` on the
  chunk discs (`n77_c_Gstep`); between the end points `n77_c_interp`;
* two channels `(u_k, c_k)`: the inequalities `Im(u_k·D) ≥ c_k·min(|w − w₀|², |w − w₀|)`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-! ### Parameters, points -/

/-- The fixed data of a family of boxes: the channels `(u_k, c_k)`, `c_k = n_k/d_k`, a ball of
`e^{−iε_m}`, the number of terms of `Li₂`. -/
structure n77_c_Par where
  u1 : CBall
  u2 : CBall
  n1 : ℤ
  d1 : ℤ
  n2 : ℤ
  d2 : ℤ
  eB : CBall
  N : ℕ

/-- One box: `x₀ ≤ a·S ≤ x₁`; offsets over `Q`; the direction `d = (dr + i·di)/dn`; the core end
`c₁ = m·(dr + i·di)/Q`; the vertices `c₂, c₃, c₄`, `l₂`; the chunk lists. -/
structure n77_c_Cfg where
  x0 : ℤ
  x1 : ℤ
  Q : ℤ
  dr : ℤ
  di : ℤ
  dn : ℤ
  m : ℤ
  c2 : ℤ × ℤ
  c3 : ℤ × ℤ
  c4 : ℤ × ℤ
  l2 : ℤ × ℤ
  Nc : ℕ
  kc : List ℕ
  kd : List ℕ
  N2 : ℕ
  k2 : List ℕ
  N3 : ℕ
  k3 : List ℕ
  N4 : ℕ
  k4 : List ℕ
  Nl : ℕ
  kl : List ℕ

/-- The point `A + (k/N)(B − A)` (offsets over `Q`) as a rational point over `Q·N`. -/
def n77_c_ptN (A B : ℤ × ℤ) (N k : ℤ) : ℤ × ℤ := (A.1 * (N - k) + B.1 * k, A.2 * (N - k) + B.2 * k)

/-- Its ball. -/
def n77_c_ptB (Q : ℤ) (A B : ℤ × ℤ) (N k : ℤ) : CBall :=
  n77_c_qB (Q * N) (n77_c_ptN A B N k).1 (n77_c_ptN A B N k).2

/-- The ball of the midpoint of the points `k`, `k'`. -/
def n77_c_midB (Q : ℤ) (A B : ℤ × ℤ) (N k k' : ℤ) : CBall :=
  n77_c_qB (Q * (2 * N)) (n77_c_ptN A B (2 * N) (k + k')).1 (n77_c_ptN A B (2 * N) (k + k')).2

/-- The offset `(re + im·i)/Q`. -/
def n77_c_ov (Q : ℤ) (A : ℤ × ℤ) : ℂ := n77_c_qv Q A.1 A.2

lemma n77_c_ptN_eq {Q N : ℤ} (hQ : 0 < Q) (hN : 0 < N) (A B : ℤ × ℤ) (k : ℤ) :
    n77_c_qv (Q * N) (n77_c_ptN A B N k).1 (n77_c_ptN A B N k).2 =
      n77_c_ov Q A + ((k : ℝ) / N : ℝ) * (n77_c_ov Q B - n77_c_ov Q A) := by
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [n77_c_qv, n77_c_ov, n77_c_ptN]
  push_cast
  field_simp
  ring

/-! ### The checks -/

/-- The geometry of part (ii) on a ball `E`: `Re w ≤ 0` and `Re(e^{−iε_m}(w − iπ)) ≤ 0`. -/
def n77_c_endOK (eB E : CBall) : Bool :=
  decide (E.re + E.rad ≤ 0 ∧
    (mul eB (add E (neg (mulI piB)))).re + (mul eB (add E (neg (mulI piB)))).rad ≤ 0)

/-- The geometry on a chunk: `X` covers it, `Pe`, `Qe` cover its end points. -/
def n77_c_geoOK (eB X Pe Qe : CBall) : Bool :=
  decide (-n77_c_piLo < X.im - X.rad ∧ X.im + X.rad < 3 * n77_c_piLo) &&
    (decide (X.im + X.rad < n77_c_piLo) || (n77_c_endOK eB Pe && n77_c_endOK eB Qe))

/-- The context of a box. -/
structure n77_c_Ctx where
  Q : ℤ
  ac : ℤ
  ra : ℤ
  zs : CBall
  dl : ℤ
  V0 : CBall

/-- The ball `X` of a chunk `[p, q]` (`M` the ball of its midpoint, `ℓ ≥ S·|q − p|`). -/
def n77_c_chunkX (cx : n77_c_Ctx) (M : CBall) (ℓ : ℤ) : CBall :=
  n77_c_grow (add cx.zs M) (ℓ / 2 + cx.dl + 1)

/-- The lower bounds of `S·Im(u_k·D)` at the offset with ball `Qb`, given `G`. -/
def n77_c_bpB (P : n77_c_Par) (cx : n77_c_Ctx) (Qb : CBall) (G : ℤ) : Option (ℤ × ℤ) :=
  (n77_c_vB P.N ⟨cx.ac, 0, 0⟩ (add cx.zs Qb)).map fun Vq ↦
    let Dq := n77_c_grow (add Vq (neg cx.V0))
      (cx.dl * G / S + 2 * n77_c_piHi * cx.ra * n77_c_nUp Qb / (S * S) + 2)
    ((mul P.u1 Dq).im - (mul P.u1 Dq).rad, (mul P.u2 Dq).im - (mul P.u2 Dq).rad)

/-- The target `S·min(R², R)` (rounded up) for `R = max(R_p, R_q)`. -/
def n77_c_tgt (Rp Rq : ℤ) : ℤ := min (max Rp Rq * max Rp Rq / S + 1) (max Rp Rq)

/-- The check of one chunk `[k, k']` of the segment `A → B` (`N` parts); the state is
`(G, L₁, L₂)` at the point `k`. -/
def n77_c_chunk (P : n77_c_Par) (cx : n77_c_Ctx) (A B : ℤ × ℤ) (N k k' : ℤ)
    (st : ℤ × ℤ × ℤ) : Option (ℤ × ℤ × ℤ) :=
  let Pb := n77_c_ptB cx.Q A B N k
  let Qb := n77_c_ptB cx.Q A B N k'
  let M := n77_c_midB cx.Q A B N k k'
  let ℓ := n77_c_nUp (add Qb (neg Pb))
  let X := n77_c_chunkX cx M ℓ
  if k < k' ∧ k' ≤ N ∧ 0 ≤ k then
    (n77_c_v2B X).bind fun V2 ↦
      let G' := st.1 + ℓ * n77_c_nUp V2 / S + 1
      let K0 := (ℓ * ℓ / S + 1) * n77_c_nUp V2 / S + 1
      let K1 := K0 * n77_c_nUp P.u1 / (8 * S) + 1
      let K2 := K0 * n77_c_nUp P.u2 / (8 * S) + 1
      (n77_c_bpB P cx Qb G').bind fun L ↦
        let T := n77_c_tgt (n77_c_nUp Pb) (n77_c_nUp Qb)
        if n77_c_geoOK P.eB X (n77_c_grow (add cx.zs Pb) cx.dl)
              (n77_c_grow (add cx.zs Qb) cx.dl) = true ∧
            absGe (n77_c_grow M (ℓ / 2 + 1)) (S / 50 + 1) = true ∧
            P.n1 * T ≤ P.d1 * (min st.2.1 L.1 - K1) ∧
              P.n2 * T ≤ P.d2 * (min st.2.2 L.2 - K2) then
          some (G', L.1, L.2)
        else none
  else none

/-- The walk along a segment. -/
def n77_c_walk (P : n77_c_Par) (cx : n77_c_Ctx) (A B : ℤ × ℤ) (N : ℤ) :
    List ℕ → ℤ × ℤ × ℤ → Option (ℤ × ℤ × ℤ)
  | k :: k' :: rest, st =>
    (n77_c_chunk P cx A B N k k' st).bind (n77_c_walk P cx A B N (k' :: rest))
  | _, st => some st

/-- The check of one chunk of the core `[0, c]` (`c = A·`, offsets over `Q`): `C2` a ball of
`c²`, `R1 ≥ S·|c|`; the state is `G`. -/
def n77_c_cchunk (P : n77_c_Par) (cx : n77_c_Ctx) (A : ℤ × ℤ) (C2 : CBall) (R1 : ℤ) (N k k' : ℤ)
    (G : ℤ) : Option ℤ :=
  let Pb := n77_c_ptB cx.Q (0, 0) A N k
  let Qb := n77_c_ptB cx.Q (0, 0) A N k'
  let M := n77_c_midB cx.Q (0, 0) A N k k'
  let ℓ := n77_c_nUp (add Qb (neg Pb))
  let X := n77_c_chunkX cx M ℓ
  if k < k' ∧ k' ≤ N ∧ 0 ≤ k then
    (n77_c_v2B X).bind fun V2 ↦
      let q1 := mul P.u1 (mul C2 V2)
      let q2 := mul P.u2 (mul C2 V2)
      if n77_c_geoOK P.eB X (n77_c_grow (add cx.zs Pb) cx.dl)
            (n77_c_grow (add cx.zs Qb) cx.dl) = true ∧
          2 * P.n1 * (R1 * R1 / S + 1) ≤ P.d1 * (q1.im - q1.rad) ∧
          2 * P.n2 * (R1 * R1 / S + 1) ≤ P.d2 * (q2.im - q2.rad) then
        some (G + ℓ * n77_c_nUp V2 / S + 1)
      else none
  else none

/-- The walk along the core. -/
def n77_c_cwalk (P : n77_c_Par) (cx : n77_c_Ctx) (A : ℤ × ℤ) (C2 : CBall) (R1 : ℤ) (N : ℤ) :
    List ℕ → ℤ → Option ℤ
  | k :: k' :: rest, G => (n77_c_cchunk P cx A C2 R1 N k k' G).bind
      (n77_c_cwalk P cx A C2 R1 N (k' :: rest))
  | _, G => some G

/-- The chunk list runs from `0` to `N`. -/
def n77_c_listOK (N : ℕ) (ks : List ℕ) : Bool :=
  decide (ks.head? = some 0 ∧ ks.getLast? = some N ∧ 0 < N)

/-- The shape checks on the offsets and on the ball `B0` of `w₀`. -/
def n77_c_shapeOK (cf : n77_c_Cfg) (B0 : CBall) : Bool :=
  decide (0 < cf.Q ∧ 0 < cf.dn ∧ cf.dr ^ 2 + cf.di ^ 2 = cf.dn ^ 2 ∧ cf.dr ≤ 0 ∧ 0 ≤ cf.di ∧
    0 < cf.m ∧ cf.Q ≤ 50 * cf.m * cf.dn ∧
    nab (cf.m * cf.dr) + nab (cf.m * cf.di) ≤ 10 * cf.Q ∧
    nab cf.c2.1 + nab cf.c2.2 ≤ 10 * cf.Q ∧ nab cf.c3.1 + nab cf.c3.2 ≤ 10 * cf.Q ∧
    nab cf.c4.1 + nab cf.c4.2 ≤ 10 * cf.Q ∧ nab cf.l2.1 + nab cf.l2.2 ≤ 10 * cf.Q ∧
    n77_c_nUp B0 ≤ 10 * S ∧ 25 * (nab B0.im + B0.rad) ≤ 25 * n77_c_piLo - 2 * S ∧
    0 < cf.x0 ∧ cf.x0 < cf.x1 ∧ cf.x1 < S)

/-- The checks for the two rays (rate `1/5`) and for the channels there. -/
def n77_c_rayOK (P : n77_c_Par) (cf : n77_c_Cfg) (B0 : CBall) : Bool :=
  let C4 := n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.c4.1 cf.c4.2)) B0.rad
  let L2 := n77_c_grow (add ⟨B0.re, B0.im, 0⟩ (n77_c_qB cf.Q cf.l2.1 cf.l2.2)) B0.rad
  decide (C4.re + C4.rad ≤ -S ∧
    100 * (C4.im - C4.rad) - 200 * n77_c_piHi * (S - cf.x0) / S - 56 * S ≥ 25 * S ∧
    -n77_c_piLo < C4.im - C4.rad ∧ C4.im + C4.rad < 3 * n77_c_piLo ∧
    S ≤ 50 * (C4.im - C4.rad) ∧ cf.Q ≤ 50 * nab cf.c4.2 ∧
    0 ≤ L2.re - L2.rad ∧ -3 * S ≤ 2 * (L2.im - L2.rad) ∧ L2.im + L2.rad ≤ 0 ∧
    cf.Q ≤ 50 * nab cf.l2.2 ∧
    S * S ≤ 8 * n77_c_piLo * (S - cf.x1) ∧
    0 ≤ P.n1 ∧ 0 < P.d1 ∧ 0 ≤ P.n2 ∧ 0 < P.d2 ∧ 0 ≤ P.eB.re - P.eB.rad ∧
    5 * P.n1 * S ≤ P.d1 * (P.u1.re - P.u1.rad) ∧ P.u1.im + P.u1.rad ≤ 0 ∧
    5 * P.n2 * S ≤ P.d2 * (P.u2.re - P.u2.rad) ∧ P.u2.im + P.u2.rad ≤ 0) &&
  (decide (C4.im + C4.rad < n77_c_piLo) || n77_c_endOK P.eB C4)

/-- The context of a box. -/
def n77_c_cx (cf : n77_c_Cfg) (B0 V0 : CBall) : n77_c_Ctx :=
  ⟨cf.Q, (cf.x0 + cf.x1) / 2, (cf.x1 - cf.x0) / 2 + 1, ⟨B0.re, B0.im, 0⟩, B0.rad, V0⟩

/-- The core end `c₁`. -/
def n77_c_c1 (cf : n77_c_Cfg) : ℤ × ℤ := (cf.m * cf.dr, cf.m * cf.di)

/-- The core end `−c₁`. -/
def n77_c_mc1 (cf : n77_c_Cfg) : ℤ × ℤ := (-(cf.m * cf.dr), -(cf.m * cf.di))

/-- The ball of `c₁`. -/
def n77_c_C1b (cf : n77_c_Cfg) : CBall := n77_c_qB cf.Q (cf.m * cf.dr) (cf.m * cf.di)

/-- The ball of `c₁²`. -/
def n77_c_C2 (cf : n77_c_Cfg) : CBall := mul (n77_c_C1b cf) (n77_c_C1b cf)

/-- An upper bound for `S·|c₁|`. -/
def n77_c_R1 (cf : n77_c_Cfg) : ℤ := n77_c_nUp (n77_c_C1b cf)

/-- The last step: the corners. -/
def n77_c_tail3 (P : n77_c_Par) (cf : n77_c_Cfg) (su sd : ℤ × ℤ × ℤ) : Bool :=
  decide (P.n1 * n77_c_nUp (n77_c_ptB cf.Q cf.c3 cf.c4 cf.N4 cf.N4) ≤ P.d1 * su.2.1 ∧
    P.n2 * n77_c_nUp (n77_c_ptB cf.Q cf.c3 cf.c4 cf.N4 cf.N4) ≤ P.d2 * su.2.2 ∧
    P.n1 * n77_c_nUp (n77_c_ptB cf.Q (n77_c_mc1 cf) cf.l2 cf.Nl cf.Nl) ≤ P.d1 * sd.2.1 ∧
    P.n2 * n77_c_nUp (n77_c_ptB cf.Q (n77_c_mc1 cf) cf.l2 cf.Nl cf.Nl) ≤ P.d2 * sd.2.2)

/-- The upper chain `c₁ → c₂ → c₃ → c₄`. -/
def n77_c_upper (P : n77_c_Par) (cf : n77_c_Cfg) (cx : n77_c_Ctx) (st : ℤ × ℤ × ℤ) :
    Option (ℤ × ℤ × ℤ) :=
  (n77_c_walk P cx (n77_c_c1 cf) cf.c2 cf.N2 cf.k2 st).bind fun st ↦
    (n77_c_walk P cx cf.c2 cf.c3 cf.N3 cf.k3 st).bind (n77_c_walk P cx cf.c3 cf.c4 cf.N4 cf.k4)

/-- The chains. -/
def n77_c_tail2 (P : n77_c_Par) (cf : n77_c_Cfg) (cx : n77_c_Ctx) (Gu Gd : ℤ) (Lu Ld : ℤ × ℤ) :
    Bool :=
  match n77_c_upper P cf cx (Gu, Lu), n77_c_walk P cx (n77_c_mc1 cf) cf.l2 cf.Nl cf.kl (Gd, Ld) with
  | some su, some sd => n77_c_tail3 P cf su sd
  | _, _ => false

/-- The values at `±c₁`. -/
def n77_c_tail1 (P : n77_c_Par) (cf : n77_c_Cfg) (cx : n77_c_Ctx) (Gu Gd : ℤ) : Bool :=
  match n77_c_bpB P cx (n77_c_ptB cf.Q (0, 0) (n77_c_c1 cf) cf.Nc cf.Nc) Gu,
    n77_c_bpB P cx (n77_c_ptB cf.Q (0, 0) (n77_c_mc1 cf) cf.Nc cf.Nc) Gd with
  | some Lu, some Ld => n77_c_tail2 P cf cx Gu Gd Lu Ld
  | _, _ => false

/-- The core walks. -/
def n77_c_tail (P : n77_c_Par) (cf : n77_c_Cfg) (cx : n77_c_Ctx) : Bool :=
  match n77_c_cwalk P cx (n77_c_c1 cf) (n77_c_C2 cf) (n77_c_R1 cf)
      cf.Nc cf.kc 0,
    n77_c_cwalk P cx (n77_c_mc1 cf) (n77_c_C2 cf) (n77_c_R1 cf)
      cf.Nc cf.kd 0 with
  | some Gu, some Gd => n77_c_tail1 P cf cx Gu Gd
  | _, _ => false

/-- The checks given the balls `B0` of `w₀` and `V0` of `V(z*; a_c)`. -/
def n77_c_boxT (P : n77_c_Par) (cf : n77_c_Cfg) (B0 V0 : CBall) : Bool :=
  n77_c_shapeOK cf B0 && n77_c_rayOK P cf B0 && (n77_c_v2B B0).isSome &&
    n77_c_listOK cf.Nc cf.kc && n77_c_listOK cf.Nc cf.kd && n77_c_listOK cf.N2 cf.k2 &&
    n77_c_listOK cf.N3 cf.k3 && n77_c_listOK cf.N4 cf.k4 && n77_c_listOK cf.Nl cf.kl &&
    n77_c_tail P cf (n77_c_cx cf B0 V0)

/-- The check of one box as an option (`none` if `w₀` or `V(z*)` cannot be enclosed). -/
def n77_c_boxO (P : n77_c_Par) (cf : n77_c_Cfg) : Option Bool :=
  (n77_c_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_c_vB P.N ⟨(cf.x0 + cf.x1) / 2, 0, 0⟩ ⟨B0.re, B0.im, 0⟩).map fun V0 ↦
      n77_c_boxT P cf B0 V0

/-- **The check of one box.** -/
def n77_c_box (P : n77_c_Par) (cf : n77_c_Cfg) : Bool := (n77_c_boxO P cf).getD false

end MockTheta.N77
