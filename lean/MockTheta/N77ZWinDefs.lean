module

public import MockTheta.N77SP363Boxes
import Mathlib.Tactic

/-!
# The window contours of v269 Lemma P364 (b) (`certify_window.py`)

For a box `[j/100, (j + 1)/100]` of `a` (`0.05 ≤ a ≤ 0.30`) and a window `[ε′, ε″]` (`[15°, 30°]`
or `[30°, 60°]`) the text takes the contour `C_a` of v268 §1 (`n77_ss_onC3`) with the ray of
zeros of `ε″` (`e = i·e^{iε″}`), i.e. the box `n77_ss_Box3` of v268 with the angle `ep = ε″`.

`n77_zz_P364b e1 b a` is the content of Lemma P364 (b) for one box and one `a`:
`Im(e^{−iε′}D) ≥ 0.05·min(d², d)` and `Im(e^{−iε″}D) ≥ 0.05·min(d², d)` on `C_a`, and the
geometric facts of Lemma P363 (ii), (iii) with `ε_m = ε″`.

`n77_zz_boxW` is the check of one sub-box of `a`; its soundness is `n77_zz_boxW_spec`
(`MockTheta.N77ZWinSpec`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N51 MockTheta.N76 QSeries.Ball QSeries.Ball.CBall

/-- The angle `ε′` (given in degrees) in radians. -/
def n77_zz_eps1 (e1 : ℕ) : ℝ := e1 * π / 180

/-- **Lemma P364 (b)** of v269 for the window `[ε′, ε″]` (`ε′ = e1°`, `ε″` the angle of `b`),
the box `b` and one `a`: (i) `Im(e^{−iε′}D) ≥ 0.05·min(|w − w₀|², |w − w₀|)` and
`Im(e^{−iε″}D) ≥ 0.05·min(|w − w₀|², |w − w₀|)` on `C_a`; (ii) the geometric facts of Lemma
P363 (ii) with `ε_m = ε″`: `0 ≤ Im w ≤ η_L` on `C_a`, every point with `Im w ≥ π` has
`Re(e^{−iε″}(w − iπ)) ≤ 0` and `Re w < 0`, `η_L < 3π − 0.1`, `π − Im w₀ > 0.08`; and `w₀` is an
interior point of the core (`0 < s₂`). -/
def n77_zz_P364b (e1 : ℕ) (b : n77_ss_Box3) (a : ℝ) : Prop :=
  (∀ w : ℂ, n77_ss_onC3 b a w →
    1 / 20 * min (‖w - n77_ss_w0 a‖ ^ 2) ‖w - n77_ss_w0 a‖ ≤
      (cexp (-((n77_zz_eps1 e1 : ℂ) * I)) * (n51_gV a w - n51_gV a (n77_ss_w0 a))).im ∧
    1 / 20 * min (‖w - n77_ss_w0 a‖ ^ 2) ‖w - n77_ss_w0 a‖ ≤
      (cexp (-((n77_ss_eps b : ℂ) * I)) * (n51_gV a w - n51_gV a (n77_ss_w0 a))).im) ∧
  (∀ w : ℂ, n77_ss_onC3 b a w → 0 ≤ w.im ∧ w.im ≤ n77_ss_eta3 b ∧
    (π ≤ w.im → n77_ss_lam3 b w ≤ 0 ∧ w.re < 0)) ∧
  n77_ss_eta3 b < 3 * π - 0.1 ∧ 0.08 < π - (n77_ss_w0 a).im ∧ 0 < n77_ss_s2 b

/-! ### The check of a box -/

/-- The channels `Im(e^{−iε′}D) ≥ m/20` and `Im(e^{−iε″}D) ≥ m/20`, from balls `E1 ∋ e^{−iε′}`,
`Em ∋ e^{−iε″}`. -/
def n77_zz_PW (E1 Em : CBall) : n77_c_Par := ⟨E1, Em, 1, 20, 1, 20, one, 40⟩

/-- The ball of `ε′` (radians). -/
def n77_zz_eps1B (e1 : ℕ) : CBall := divInt (mul (n77_c_qB 1 e1 0) piB) 180

/-- The additional facts for the windows, from balls `emB ∋ e^{−iε″}`, `em1B ∋ e^{−iε′}`: both
have a positive real part and a nonpositive imaginary part, and the rates of the two infinite
rays times `cos ε` are at least `1/20`. -/
def n77_zz_geoW (b : n77_ss_Box3) (cf : n77_ss_Cfg3) (emB em1B : CBall) : Bool :=
  decide (0 ≤ n77_ss_rL emB ∧ 0 ≤ n77_ss_rL em1B ∧ n77_ss_iH emB ≤ 0 ∧ n77_ss_iH em1B ≤ 0 ∧
    1 / 20 ≤ n77_ss_rL emB *
      ((b.eta : ℚ) / 10 ^ 6 - 2 * n77_ss_pH * (1 - (cf.x0 : ℚ) / (S : ℚ)) - 63 / 100) ∧
    1 / 20 ≤ n77_ss_rL em1B *
      ((b.eta : ℚ) / 10 ^ 6 - 2 * n77_ss_pH * (1 - (cf.x0 : ℚ) / (S : ℚ)) - 63 / 100) ∧
    1 / 20 ≤ n77_ss_rL emB * (2 * n77_ss_pL * (1 - (cf.x1 : ℚ) / (S : ℚ))) ∧
    1 / 20 ≤ n77_ss_rL em1B * (2 * n77_ss_pL * (1 - (cf.x1 : ℚ) / (S : ℚ))))

/-- The checks given the balls of `w₀`, `e`, `e^{−iε″}`, `e^{−iε′}`, `u_L` and the context. -/
def n77_zz_boxTW (b : n77_ss_Box3) (cf : n77_ss_Cfg3) (B0 eB emB em1B uB : CBall)
    (cx : n77_ss_Ctx) : Bool :=
  let P := n77_zz_PW em1B emB
  let UB := add (mulI piB) (mul uB eB)
  let YB := add (mulI piB) (mul (n77_c_qB 20 3 0) eB)
  let MB := add B0 (n77_ss_lineB b b.s2)
  let KB := add B0 (n77_ss_lineB b (-250000))
  let RB := n77_c_qB (10 ^ 6) b.R 0
  n77_ss_geo363 b cf B0 eB emB uB UB YB MB KB &&
  n77_zz_geoW b cf emB em1B &&
  n77_ss_core P cx (n77_ss_lineB b (100 * cf.sc)) cf.Nc cf.ku cf.kd &&
  n77_ss_seg3 P cx (add B0 (n77_ss_lineB b (100 * cf.sc))) MB cf.Nu cf.kU &&
  n77_ss_seg3 P cx (add B0 (n77_ss_lineB b (-(100 * cf.sc)))) KB cf.Nd cf.kD &&
  n77_ss_seg3 P cx UB YB cf.N1 cf.k1 &&
  n77_ss_seg3 P cx YB n77_ss_XB cf.N2 cf.k2 &&
  n77_ss_seg3 P cx n77_ss_XB MB cf.N3 cf.k3 &&
  n77_ss_seg3 P cx KB RB cf.N6 cf.k6 &&
  n77_ss_ptOK3 P cx UB && n77_ss_ptOK3 P cx RB

/-- The check of one box as an option. -/
def n77_zz_boxOW (e1 : ℕ) (b : n77_ss_Box3) (cf : n77_ss_Cfg3) : Option Bool :=
  (n77_c_w0B cf.x0 cf.x1).bind fun B0 ↦
    (n77_ss_cx 40 cf.x0 cf.x1 B0).bind fun cx ↦
      (expC (mulI (n77_ss_epsB b))).bind fun E ↦
        (expC (neg (mulI (n77_ss_epsB b)))).bind fun Em ↦
          (expC (neg (mulI (n77_zz_eps1B e1)))).bind fun E1 ↦
            (invB (n77_ss_reB E)).map fun iv ↦
              n77_zz_boxTW b cf B0 (mulI E) Em E1
                (mul (add (n77_c_qB (10 ^ 6) b.eta 0) (neg piB)) iv) cx

/-- **The check of one box** for the window with `ε′ = e1°`. -/
def n77_zz_boxW (e1 : ℕ) (b : n77_ss_Box3) (cf : n77_ss_Cfg3) : Bool :=
  (n77_zz_boxOW e1 b cf).getD false

end MockTheta.N77
