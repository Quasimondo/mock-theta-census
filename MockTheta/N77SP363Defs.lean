module

public import MockTheta.N77SSeg3
public import MockTheta.N77SBox362
import Mathlib.Tactic

/-!
# The contours of v268 Lemma P363 (`certify_contour2.py`)

For a box `[j/100, (j + 1)/100]` of `a` (`0.05 ≤ a ≤ 0.30`) the text fixes the wedge angle
`ε = ε_m` of its step (in degrees), the direction `d` of the core (from `w₀(a_mid)` to `X`), the
numbers `s₂`, `R` and the height `η_L`; `s₁ = 1/4`. With `e = i·e^{iε}` (the ray of zeros from
`iπ`), `X = iπ + 0.04·e^{i·190°}`, `Y = iπ + 0.15·e`, `U = iπ + u_L·e` the point of the ray at
the height `η_L`, `M(a) = w₀ + s₂d` and `K(a) = w₀ − s₁d`, the contour `C_a` is, from the left
(`n77_ss_onC3`): the left ray `r + i·η_L`, `r ≤ Re U`; the ray from `U` down to `Y`; the segment
`Y → X`; the segment `X → M(a)`; the core `w₀ + s·d`, `−s₁ ≤ s ≤ s₂`; the segment `K(a) → R`; the
real axis from `R`.

`n77_ss_P363` is the content of the lemma for one box and one `a`. `X` and `d` are the
double-precision numbers of `certify_contour2.py` (`X = (X_r + i·X_i)/2⁶⁰`,
`d = (d_r + i·d_i)/2⁶⁰`); `s₂`, `R`, `η_L` are the decimals of `contours2.json`.

`n77_ss_box363` is the check of one box of `a` (a sub-box `x₀ ≤ a·S ≤ x₁`); its soundness is
`n77_ss_box363_spec` (`MockTheta.N77SP363Spec`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- One box of `contours2.json`: `a ∈ [j/100, (j + 1)/100]`, the wedge angle `ep` (degrees), the
direction `d = (dr + i·di)/2⁶⁰`, `s₂ = s2/10⁶`, `R = R/10⁶`, `η_L = eta/10⁶`. -/
structure n77_ss_Box3 where
  j : ℕ
  ep : ℕ
  dr : ℤ
  di : ℤ
  s2 : ℤ
  R : ℤ
  eta : ℤ

/-- `Re X·2⁶⁰`. -/
def n77_ss_Xr : ℤ := -45416241454052920

/-- `Im X·2⁶⁰`. -/
def n77_ss_Xi : ℤ := 3614001620307841536

/-- The point `X` (the double of `iπ + 0.04·e^{i·190°}`). -/
def n77_ss_X : ℂ := ((n77_ss_Xr : ℂ) + I * n77_ss_Xi) / 2 ^ 60

/-- The wedge angle `ε` in radians. -/
def n77_ss_eps (b : n77_ss_Box3) : ℝ := b.ep * π / 180

/-- The direction `e = i·e^{iε}` of the ray of zeros. -/
def n77_ss_e3 (b : n77_ss_Box3) : ℂ := I * cexp ((n77_ss_eps b : ℂ) * I)

/-- `Re(e^{−iε}(w − iπ))`. -/
def n77_ss_lam3 (b : n77_ss_Box3) (w : ℂ) : ℝ :=
  (cexp (-((n77_ss_eps b : ℂ) * I)) * (w - π * I)).re

/-- The direction `d` of the core. -/
def n77_ss_dir3 (b : n77_ss_Box3) : ℂ := ((b.dr : ℂ) + I * b.di) / 2 ^ 60

/-- The height `η_L`. -/
def n77_ss_eta3 (b : n77_ss_Box3) : ℝ := b.eta / 10 ^ 6

/-- `s₂`. -/
def n77_ss_s2 (b : n77_ss_Box3) : ℝ := b.s2 / 10 ^ 6

/-- The point `R` of the real axis. -/
def n77_ss_R3 (b : n77_ss_Box3) : ℝ := b.R / 10 ^ 6

/-- The parameter of `U` on the ray of zeros. -/
def n77_ss_uL (b : n77_ss_Box3) : ℝ := (n77_ss_eta3 b - π) / (n77_ss_e3 b).im

/-- `U`, the point of the ray of zeros at the height `η_L`. -/
def n77_ss_U (b : n77_ss_Box3) : ℂ := π * I + (n77_ss_uL b : ℂ) * n77_ss_e3 b

/-- `Y = iπ + 0.15·e`. -/
def n77_ss_Y (b : n77_ss_Box3) : ℂ := π * I + (3 / 20 : ℂ) * n77_ss_e3 b

/-- `M(a) = w₀ + s₂d`. -/
def n77_ss_M3 (b : n77_ss_Box3) (a : ℝ) : ℂ := n77_ss_w0 a + (n77_ss_s2 b : ℂ) * n77_ss_dir3 b

/-- `K(a) = w₀ − s₁d`, `s₁ = 1/4`. -/
def n77_ss_K3 (b : n77_ss_Box3) (a : ℝ) : ℂ := n77_ss_w0 a - (1 / 4 : ℂ) * n77_ss_dir3 b

/-- **The contour `C_a` of the text** for the box `b`. -/
def n77_ss_onC3 (b : n77_ss_Box3) (a : ℝ) (w : ℂ) : Prop :=
  (∃ r : ℝ, 0 ≤ r ∧ w = n77_ss_U b - r) ∨
  (∃ u : ℝ, 3 / 20 ≤ u ∧ u ≤ n77_ss_uL b ∧ w = π * I + u * n77_ss_e3 b) ∨
  (∃ t ∈ Icc (0 : ℝ) 1, w = n77_ss_Y b + t * (n77_ss_X - n77_ss_Y b)) ∨
  (∃ t ∈ Icc (0 : ℝ) 1, w = n77_ss_X + t * (n77_ss_M3 b a - n77_ss_X)) ∨
  (∃ s : ℝ, -(1 / 4) ≤ s ∧ s ≤ n77_ss_s2 b ∧ w = n77_ss_w0 a + s * n77_ss_dir3 b) ∨
  (∃ t ∈ Icc (0 : ℝ) 1, w = n77_ss_K3 b a + t * (n77_ss_R3 b - n77_ss_K3 b a)) ∨
  (∃ r : ℝ, n77_ss_R3 b ≤ r ∧ w = r)

/-- **Lemma P363** of v268 for the box `b` and one `a`: (i) `Im D ≥ 0.02·min(|w − w₀|², |w − w₀|)`
and `Re D ≤ 0` on `C_a`; (ii) `0 ≤ Im w ≤ η_L` on `C_a`, every point with `Im w ≥ π` has
`Re(e^{−iε}(w − iπ)) ≤ 0` and `Re w < 0`, `η_L < 3π − 0.1`, `π − Im w₀ > 0.08`; (iii) `w₀` is an
interior point of the core (`−s₁ < 0 < s₂`). -/
def n77_ss_P363 (b : n77_ss_Box3) (a : ℝ) : Prop :=
  (∀ w : ℂ, n77_ss_onC3 b a w →
    1 / 50 * min (‖w - n77_ss_w0 a‖ ^ 2) ‖w - n77_ss_w0 a‖ ≤
      (n51_gV a w - n51_gV a (n77_ss_w0 a)).im ∧
    (n51_gV a w - n51_gV a (n77_ss_w0 a)).re ≤ 0) ∧
  (∀ w : ℂ, n77_ss_onC3 b a w → 0 ≤ w.im ∧ w.im ≤ n77_ss_eta3 b ∧
    (π ≤ w.im → n77_ss_lam3 b w ≤ 0 ∧ w.re < 0)) ∧
  n77_ss_eta3 b < 3 * π - 0.1 ∧ 0.08 < π - (n77_ss_w0 a).im ∧ 0 < n77_ss_s2 b

/-! ### The check of a box -/

/-- The channels: `Im D ≥ (1/50)·min(δ², δ)` and `Re D ≤ 0`. -/
def n77_ss_P3 : n77_c_Par := ⟨one, neg (mulI one), 1, 50, 0, 1, one, 40⟩

/-- One sub-box: `x₀ ≤ a·S ≤ x₁`; the core `[−sc, sc]` (`sc/10⁴`) and the chunk lists of the
core, of the line up to `s₂` and down to `−1/4`, and of `U → Y`, `Y → X`, `X → M`, `K → R`. -/
structure n77_ss_Cfg3 where
  x0 : ℤ
  x1 : ℤ
  sc : ℤ
  Nc : ℕ
  ku : List ℕ
  kd : List ℕ
  Nu : ℕ
  kU : List ℕ
  Nd : ℕ
  kD : List ℕ
  N1 : ℕ
  k1 : List ℕ
  N2 : ℕ
  k2 : List ℕ
  N3 : ℕ
  k3 : List ℕ
  N6 : ℕ
  k6 : List ℕ

/-- The ball of `ε` (radians). -/
def n77_ss_epsB (b : n77_ss_Box3) : CBall := divInt (mul (n77_c_qB 1 b.ep 0) piB) 180

/-- The ball of the real number `Re z` from a ball of `z`. -/
def n77_ss_reB (x : CBall) : CBall := divInt (add x (conjB x)) 2

/-- The ball of `X`. -/
def n77_ss_XB : CBall := n77_c_qB (2 ^ 60) n77_ss_Xr n77_ss_Xi

/-- The ball of `s·d` for `s = m/10⁶`. -/
def n77_ss_lineB (b : n77_ss_Box3) (m : ℤ) : CBall :=
  n77_c_qB (10 ^ 6 * 2 ^ 60) (m * b.dr) (m * b.di)

/-- The geometry from the balls `B0 ∋ w₀`, `eB ∋ e`, `emB ∋ e^{−iε}`, `uB ∋ u_L`,
`UB ∋ U`, `YB ∋ Y`, `MB ∋ M(a)`, `KB ∋ K(a)` (rational arithmetic). -/
def n77_ss_geo363 (b : n77_ss_Box3) (cf : n77_ss_Cfg3) (B0 eB emB uB UB YB MB KB : CBall) :
    Bool :=
  decide (0 < (cf.x0 : ℚ) / (S : ℚ) ∧ cf.x0 < cf.x1 ∧ (cf.x1 : ℚ) / (S : ℚ) < 1 ∧
    0 < n77_ss_iL B0 ∧ n77_ss_iH B0 < n77_ss_pL - 8 / 100 ∧ 0 < b.s2 ∧ 0 < cf.sc ∧
    100 * cf.sc < b.s2 ∧ cf.sc < 2500 ∧ (b.eta : ℚ) / 10 ^ 6 < 3 * n77_ss_pL - 1 / 10 ∧
    n77_ss_rH eB < 0 ∧ 0 < n77_ss_iL eB ∧ 0 < n77_ss_rL emB ∧ 3 / 20 < n77_ss_rL uB ∧
    n77_ss_rH UB ≤ -9 / 10 ∧
    1 / 50 ≤ (b.eta : ℚ) / 10 ^ 6 - 2 * n77_ss_pH * (1 - (cf.x0 : ℚ) / (S : ℚ)) - 63 / 100 ∧
    1 / 50 ≤ 2 * n77_ss_pL * (1 - (cf.x1 : ℚ) / (S : ℚ)) ∧ -200000 ≤ b.R ∧
    n77_ss_iH n77_ss_XB < n77_ss_pL ∧ 0 < n77_ss_iL n77_ss_XB ∧ n77_ss_rH n77_ss_XB < 0 ∧
    n77_ss_rH (mul emB (add n77_ss_XB (neg (mulI piB)))) < 0 ∧
    n77_ss_rH YB < 0 ∧ n77_ss_iH YB ≤ (b.eta : ℚ) / 10 ^ 6 ∧
    0 ≤ n77_ss_iL MB ∧ n77_ss_iH MB < n77_ss_pL ∧ 0 ≤ n77_ss_iL KB ∧ n77_ss_iH KB < n77_ss_pL)

/-- The checks given the balls of `w₀`, `e`, `e^{−iε}`, `u_L` and the context `cx`. -/
def n77_ss_boxT3 (b : n77_ss_Box3) (cf : n77_ss_Cfg3) (B0 eB emB uB : CBall) (cx : n77_ss_Ctx) :
    Bool :=
  let UB := add (mulI piB) (mul uB eB)
  let YB := add (mulI piB) (mul (n77_c_qB 20 3 0) eB)
  let MB := add B0 (n77_ss_lineB b b.s2)
  let KB := add B0 (n77_ss_lineB b (-250000))
  let RB := n77_c_qB (10 ^ 6) b.R 0
  n77_ss_geo363 b cf B0 eB emB uB UB YB MB KB &&
  n77_ss_core n77_ss_P3 cx (n77_ss_lineB b (100 * cf.sc)) cf.Nc cf.ku cf.kd &&
  n77_ss_seg3 n77_ss_P3 cx (add B0 (n77_ss_lineB b (100 * cf.sc))) MB cf.Nu cf.kU &&
  n77_ss_seg3 n77_ss_P3 cx (add B0 (n77_ss_lineB b (-(100 * cf.sc)))) KB cf.Nd cf.kD &&
  n77_ss_seg3 n77_ss_P3 cx UB YB cf.N1 cf.k1 &&
  n77_ss_seg3 n77_ss_P3 cx YB n77_ss_XB cf.N2 cf.k2 &&
  n77_ss_seg3 n77_ss_P3 cx n77_ss_XB MB cf.N3 cf.k3 &&
  n77_ss_seg3 n77_ss_P3 cx KB RB cf.N6 cf.k6 &&
  n77_ss_ptOK3 n77_ss_P3 cx UB && n77_ss_ptOK3 n77_ss_P3 cx RB

/-- The check of one box as an option. -/
def n77_ss_boxO3 (b : n77_ss_Box3) (cf : n77_ss_Cfg3) : Option Bool :=
  (n77_c_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_ss_cx 40 cf.x0 cf.x1 B0).bind fun cx ↦
      (expC (mulI (n77_ss_epsB b))).bind fun E ↦
        (expC (neg (mulI (n77_ss_epsB b)))).bind fun Em ↦
          (invB (n77_ss_reB E)).map fun iv ↦
            n77_ss_boxT3 b cf B0 (mulI E) Em
              (mul (add (n77_c_qB (10 ^ 6) b.eta 0) (neg piB)) iv) cx

/-- **The check of one box.** -/
def n77_ss_box363 (b : n77_ss_Box3) (cf : n77_ss_Cfg3) : Bool := (n77_ss_boxO3 b cf).getD false

end MockTheta.N77
