module

public import MockTheta.N77AF6Dir
import Mathlib.Tactic

/-!
# v290 Lemma P414: the two phases, one endpoint direction, one table row

* `n77_af6_endp`, `n77_af6_endm`: for `h₊` (`m = 0`, `x₀ = π/3`, `F₀(π/3) = iV/2`) and `h₋`
  (`m = π`, `x₀ = 5π/3`, `F_π(5π/3) = −iV/2`) with `θ = πp/q`, `φ = πp′/q′` (degrees), the
  certificates of `n77_af6_dir` give `κ·min(λ², |λ|) ≤ h_{±,θ,φ}(λ)` for all `λ`; the balls of
  `e^{iθ}`, `e^{−iφ}` are checked against `expA`.
* `n77_af6_rowp`, `n77_af6_rowm`: the two endpoints of a row give the row
  (`n77_af5_hrow`, angles in degrees), by `n77_af6_reduce`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N69 MockTheta.N76 MockTheta.N52 MockTheta.N71 QSeries.Ball
open QSeries.Ball.CBall

/-- The ball of the angle `πp/q`. -/
def n77_af6_angB (p q : ℤ) : CBall := divInt (mul piB (ofRat p 1)) q

lemma n77_af6_mem_ang (p : ℤ) {q : ℤ} (hq : 0 < q) :
    Mem (((π * p / q : ℝ)) : ℂ) (n77_af6_angB p q) := by
  have := mem_divInt (mem_mul mem_pi (mem_ofRat p (q := 1) (by norm_num))) hq
  unfold n77_af6_angB
  convert this using 1
  push_cast; ring

lemma n77_af6_mem_e {p q : ℤ} (hq : 0 < q) {θ : ℝ} (hθ : θ = π * p / q) {e : CBall}
    (h : n76_gp_isB (expA (mulI (n77_af6_angB p q))) e = true) : Mem (cexp (θ * I)) e := by
  have := mem_expA (mem_mulI (n77_af6_mem_ang p hq)) (n76_gp_isB_spec h)
  rw [hθ]
  convert this using 2
  ring

lemma n77_af6_mem_em {p q : ℤ} (hq : 0 < q) {φ : ℝ} (hφ : φ = π * p / q) {e : CBall}
    (h : n76_gp_isB (expA (neg (mulI (n77_af6_angB p q)))) e = true) :
    Mem (cexp (-(φ * I))) e := by
  have := mem_expA (mem_neg (mem_mulI (n77_af6_mem_ang p hq))) (n76_gp_isB_spec h)
  rw [hφ]
  convert this using 2
  ring

/-- `x₀ = π/3`. -/
def n77_af6_x0p : CBall := divInt piB 3

/-- `x₀ = 5π/3`. -/
def n77_af6_x0m : CBall := add (add piB piB) (neg (divInt piB 3))

lemma n77_af6_F_p : n77_af6_F 0 (π / 3 : ℝ) = V211.A1 := by
  rw [← n76_gp_Phi_us, n77_af6_F, n76_gp_Phi]
  push_cast
  ring_nf

lemma n77_af6_F_m : n77_af6_F π (5 * π / 3 : ℝ) = -V211.A1 := by
  have h := n76_gt_Psi_us
  rw [n69_f_Psi] at h
  rw [n77_af6_F, V211.A1]
  push_cast
  have e : (7 * π / 6 : ℂ) + π / 2 = 5 * π / 3 := by ring
  rw [e] at h
  linear_combination h

lemma n77_af6_okp {θ φ : ℝ} {e em : CBall} (he : Mem (cexp (θ * I)) e)
    (hem : Mem (cexp (-(φ * I))) em) :
    n77_af6_ParOK 0 (π / 3) θ φ ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩ := by
  refine ⟨by simpa using QSeries.Ball.mem_zero, ?_, ?_, he, hem⟩
  · exact n77_af6_mem_pidiv 3 (by norm_num)
  · rw [n77_af6_F_p]; exact n71_c_mem_A1

lemma n77_af6_okm {θ φ : ℝ} {e em : CBall} (he : Mem (cexp (θ * I)) e)
    (hem : Mem (cexp (-(φ * I))) em) :
    n77_af6_ParOK π (5 * π / 3) θ φ ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩ := by
  refine ⟨mem_pi, ?_, ?_, he, hem⟩
  · have := mem_add (mem_add mem_pi mem_pi) (mem_neg (n77_af6_mem_pidiv 3 (by norm_num)))
    unfold n77_af6_x0m
    convert this using 1
    push_cast; ring
  · rw [n77_af6_F_m]; exact QSeries.Ball.mem_neg n71_c_mem_A1

lemma n77_af6_sin_deg {d : ℝ} (h0 : 0 < d) (h1 : d < 180) : 0 < Real.sin (n77_af3_deg d) := by
  unfold n77_af3_deg
  have hpi := Real.pi_pos
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have := mul_lt_mul_of_pos_right h1 hpi
  linarith

/-- One endpoint direction for `h₊`. -/
theorem n77_af6_endp {θd φd κ : ℝ} {pt qt pp qp : ℤ} (hqt : 0 < qt) (hqp : 0 < qp)
    (hθ : n77_af3_deg θd = π * pt / qt) (hφ : n77_af3_deg φd = π * pp / qp)
    (h0 : 0 < θd) (h1 : θd < 180) {e em : CBall}
    (he : n76_gp_isB (expA (mulI (n77_af6_angB pt qt))) e = true)
    (hem : n76_gp_isB (expA (neg (mulI (n77_af6_angB pp qp)))) em = true)
    {D kn kd : ℤ} (hD : 0 < D) (hkd : 0 < kd) (hkn : 0 ≤ kn) (hκ : (kn : ℝ) / kd = κ)
    {z0 T T' ρ0 ρ1 : ℤ} {N0 N1 : ℕ} {Z : List ℤ} {R Lt : List (ℤ × ℤ × ℕ)} (hz0 : 0 < z0)
    (hz : n77_af6_chain2 ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩ D kn kd (-z0) Z = true)
    (hzl : n77_af6_last2 (-z0) Z = z0)
    (hr : n77_af6_startC ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩ D kn kd z0 ρ0 N0 R = true)
    (hrl : n77_af6_lastC z0 R = T)
    (hl : n77_af6_startC ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩ D kn kd (-T') ρ1 N1 Lt = true)
    (hll : n77_af6_lastC (-T') Lt = -z0)
    (htr : n77_af6_tailOK (n77_af6_c2RB ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩)
      (n77_af6_c1RB ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩)
      (n77_af6_c0RB ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩) T D kn kd = true)
    (htl : n77_af6_tailOK (n77_af6_c2LB ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩)
      (neg (n77_af6_c1LB ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩))
      (n77_af6_c0LB ⟨zero, n77_af6_x0p, n71_c_A1B, e, em⟩) T' D kn kd = true) (l : ℝ) :
    κ * min (l ^ 2) |l| ≤ n77_af5_hp (n77_af3_deg θd) (n77_af3_deg φd) l := by
  have hP := n77_af6_okp (n77_af6_mem_e hqt hθ he) (n77_af6_mem_em hqp hφ hem)
  have hx : |π / 3 - π| < π := by
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  rw [n77_af6_hp_eq, ← hκ]
  exact n77_af6_dir hx (n77_af6_sin_deg h0 h1) hP n77_af6_dF_p hD hkd hkn hz0 hz hzl hr hrl
    hl hll htr htl l

/-- One endpoint direction for `h₋`. -/
theorem n77_af6_endm {θd φd κ : ℝ} {pt qt pp qp : ℤ} (hqt : 0 < qt) (hqp : 0 < qp)
    (hθ : n77_af3_deg θd = π * pt / qt) (hφ : n77_af3_deg φd = π * pp / qp)
    (h0 : 0 < θd) (h1 : θd < 180) {e em : CBall}
    (he : n76_gp_isB (expA (mulI (n77_af6_angB pt qt))) e = true)
    (hem : n76_gp_isB (expA (neg (mulI (n77_af6_angB pp qp)))) em = true)
    {D kn kd : ℤ} (hD : 0 < D) (hkd : 0 < kd) (hkn : 0 ≤ kn) (hκ : (kn : ℝ) / kd = κ)
    {z0 T T' ρ0 ρ1 : ℤ} {N0 N1 : ℕ} {Z : List ℤ} {R Lt : List (ℤ × ℤ × ℕ)} (hz0 : 0 < z0)
    (hz : n77_af6_chain2 ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩ D kn kd (-z0) Z = true)
    (hzl : n77_af6_last2 (-z0) Z = z0)
    (hr : n77_af6_startC ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩ D kn kd z0 ρ0 N0 R = true)
    (hrl : n77_af6_lastC z0 R = T)
    (hl : n77_af6_startC ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩ D kn kd (-T') ρ1 N1 Lt =
      true)
    (hll : n77_af6_lastC (-T') Lt = -z0)
    (htr : n77_af6_tailOK (n77_af6_c2RB ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩)
      (n77_af6_c1RB ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩)
      (n77_af6_c0RB ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩) T D kn kd = true)
    (htl : n77_af6_tailOK (n77_af6_c2LB ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩)
      (neg (n77_af6_c1LB ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩))
      (n77_af6_c0LB ⟨piB, n77_af6_x0m, neg n71_c_A1B, e, em⟩) T' D kn kd = true) (l : ℝ) :
    κ * min (l ^ 2) |l| ≤ n77_af5_hm (n77_af3_deg θd) (n77_af3_deg φd) l := by
  have hP := n77_af6_okm (n77_af6_mem_e hqt hθ he) (n77_af6_mem_em hqp hφ hem)
  have hx : |5 * π / 3 - π| < π := by
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  rw [n77_af6_hm_eq, ← hκ]
  exact n77_af6_dir hx (n77_af6_sin_deg h0 h1) hP n77_af6_dF_m hD hkd hkn hz0 hz hzl hr hrl
    hl hll htr htl l

lemma n77_af6_deg_lt {a b : ℝ} (h : a < b) : n77_af3_deg a < n77_af3_deg b := by
  unfold n77_af3_deg
  have := mul_lt_mul_of_pos_right h Real.pi_pos
  linarith

lemma n77_af6_deg_sub {a b : ℝ} (h : b - a < 180) : n77_af3_deg b - n77_af3_deg a < π := by
  unfold n77_af3_deg
  have := mul_lt_mul_of_pos_right h Real.pi_pos
  linarith

/-- A row of Table 2 from its two endpoints. -/
theorem n77_af6_rowp {θd a b κ : ℝ} (hab : a < b) (hba : b - a < 180) (hκ : 0 ≤ κ)
    (ha : ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ n77_af5_hp (n77_af3_deg θd) (n77_af3_deg a) l)
    (hb : ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ n77_af5_hp (n77_af3_deg θd) (n77_af3_deg b) l) :
    n77_af5_hrow n77_af5_hp θd a b κ := by
  intro φ hφ l
  rw [n77_af6_hp_eq]
  refine n77_af6_reduce (n77_af6_deg_lt hab) (n77_af6_deg_sub hba) hκ (fun l ↦ ?_) (fun l ↦ ?_)
    hφ l
  · rw [← n77_af6_hp_eq]; exact ha l
  · rw [← n77_af6_hp_eq]; exact hb l

/-- A row of Table 1 from its two endpoints. -/
theorem n77_af6_rowm {θd a b κ : ℝ} (hab : a < b) (hba : b - a < 180) (hκ : 0 ≤ κ)
    (ha : ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ n77_af5_hm (n77_af3_deg θd) (n77_af3_deg a) l)
    (hb : ∀ l : ℝ, κ * min (l ^ 2) |l| ≤ n77_af5_hm (n77_af3_deg θd) (n77_af3_deg b) l) :
    n77_af5_hrow n77_af5_hm θd a b κ := by
  intro φ hφ l
  rw [n77_af6_hm_eq]
  refine n77_af6_reduce (n77_af6_deg_lt hab) (n77_af6_deg_sub hba) hκ (fun l ↦ ?_) (fun l ↦ ?_)
    hφ l
  · rw [← n77_af6_hm_eq]; exact ha l
  · rw [← n77_af6_hm_eq]; exact hb l

end MockTheta.N77
