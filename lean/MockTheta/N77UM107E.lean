module

public import MockTheta.N77UM107D
import Mathlib.Tactic

/-!
# v261 Observation M107 (b), (c): the properties checked for each `h`

`n77_uu_propA h` (for `Q = e^{2πi/h}`, odd `5 ≤ h ≤ 111`): the bounds `c_lo ≤ h·min|x·x̄′ − 1|`
over all pairs of zeros and `h·|x·x̄′ − 1| ≤ c_hi` for one pair (`c_lo, c_hi = 0.12, 3.34` for
`h ≥ 35` and `0.15, 4.01` for `h ≤ 33`); the minimum is attained at one zero (`x = x′`) with a
gap to all pairs of different zeros, except at `h = 47, 81, 91`, where it is attained by two
different zeros, `|x| ∈ [0.41, 0.48]`, `|x′| ∈ [2.1, 2.3]`, below every `||z|² − 1|`; and at
`h = 39, 49, 53, 59, 63, 69` the zero near `−Q^{(h+1)/2} = e^{πi/h}` with `|x| − 1` in the
rounding interval of the value of (b). `n77_uu_propB1`, `n77_uu_propB2` for the best `Q`.
-/

@[expose] public section

open Polynomial Complex QSeries.Ball QSeries.Ball.CBall

noncomputable section

namespace MockTheta.N77

/-- The thresholds `(t₁, t₂)·10⁻⁶` between the smallest `h·||z|² − 1|` and the smallest
`h·|x·ȳ − 1|` over different zeros, `h = 5, 7, …, 111`. -/
def n77_uu_thrl : List (ℤ × ℤ) :=
  [(5842591, 10630127), (6013374, 8267606), (3866848, 6808712), (5119890, 7703464),
    (5457202, 8244327), (4360205, 7702688), (5363770, 6724900), (1936979, 3373369),
    (2694256, 2749917), (2815702, 3664324), (3421291, 5603666), (6027486, 8676941),
    (3409761, 6665276), (4633278, 6458250), (3254951, 4984096), (3085380, 4707543),
    (4376702, 5882400), (3232361, 6341708), (5076604, 7176792), (2783486, 4362275),
    (2063554, 2469115), (2398594, 2457397), (1969171, 3594819), (4945758, 6767860),
    (2893361, 4824505), (2426682, 3035385), (2496455, 2736587), (2241579, 3967480),
    (5216046, 7187582), (3519505, 6259175), (3793984, 5644520), (4004189, 5942190),
    (3073151, 5501027), (4552019, 5766217), (2967151, 5286936), (4528267, 7020535),
    (4120207, 6307975), (2260783, 3785037), (3141670, 3175009), (1736313, 2914207),
    (3744471, 5391402), (3772189, 5697341), (1857914, 2923105), (1788028, 2457907),
    (1593957, 2679359), (3884909, 5639755), (3932710, 6060768), (2491983, 4167330),
    (3903392, 4712699), (2825790, 5157233), (4395420, 6655174), (4066257, 6331135),
    (3751363, 6691883), (5507308, 7911586)]

/-- The thresholds for `h`. -/
def n77_uu_thr (h : ℕ) : ℤ × ℤ := n77_uu_thrl.getD ((h - 5) / 2) (0, 0)

/-- The exceptional `h` of (c): the minimum at two different zeros. -/
def n77_uu_exc (h : ℕ) : Bool := h == 47 || h == 81 || h == 91

/-- The interval of `|x|` (in units of `10⁻⁴`) for the zero near `e^{πi/h}` in (b), and `0` for
the other `h`. -/
def n77_uu_nearI (h : ℕ) : ℤ × ℤ :=
  if h = 39 then (9975, 9985) else if h = 49 then (9955, 9965) else
  if h = 59 then (9955, 9965) else if h = 69 then (9945, 9955) else
  if h = 53 then (10085, 10095) else if h = 63 then (10055, 10065) else (0, 0)

/-- The lower and upper constants of (c), in units of `0.01`. -/
def n77_uu_cLo (h : ℕ) : ℤ := if 35 ≤ h then 12 else 15

def n77_uu_cHi (h : ℕ) : ℤ := if 35 ≤ h then 334 else 401

/-- The property checked for `Q = e^{2πi/h}`. -/
def n77_uu_propA (h : ℕ) (Qb : CBall) (D : List (ℤ × ℤ × ℤ)) : Bool :=
  decide ((n77_uu_thr h).1 < (n77_uu_thr h).2) &&
  n77_uu_allLo h (n77_uu_cLo h) 100 D && n77_uu_anyUp h (n77_uu_cHi h) 100 D &&
    (if n77_uu_exc h then
      n77_uu_pairMin h (n77_uu_thr h).1 1000000 (n77_uu_thr h).2 1000000 (41, 100) (48, 100)
        (21, 10) (23, 10) D
    else n77_uu_selfMin h (n77_uu_thr h).1 1000000 (n77_uu_thr h).2 1000000 D) &&
    (n77_uu_nearI h == (0, 0) ||
      n77_uu_near (neg (n77_f_q_pw Qb ((h + 1) / 2))) h 22 10 ((n77_uu_nearI h).1, 10000)
        ((n77_uu_nearI h).2, 10000) D)

/-- The best `Q`, `h ≤ 33`: all pairs at mirror distance `≥ 0.07`. -/
def n77_uu_propB2 (_ : CBall) (D : List (ℤ × ℤ × ℤ)) : Bool := n77_uu_allLo 1 7 100 D

/-- Every `Q`, `h ≤ 33`: a pair at mirror distance `≤ 0.54`. -/
def n77_uu_propB1 (_ : CBall) (D : List (ℤ × ℤ × ℤ)) : Bool := n77_uu_anyUp 1 54 100 D

/-- `−Q^{(h+1)/2} = e^{πi/h}` for `Q = e^{2πi/h}`, `h` odd. -/
lemma n77_uu_sqrtQ {h : ℕ} (hodd : Odd h) :
    -cexp (2 * Real.pi * I * (1 : ℕ) / h) ^ ((h + 1) / 2) = cexp (Real.pi * I / h) := by
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast hodd.pos.ne'
  obtain ⟨k, rfl⟩ := hodd
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, ← Complex.exp_nat_mul]
  have e : ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * I * (1 : ℕ) / ((2 * k + 1 : ℕ) : ℂ)) =
      Real.pi * I / ((2 * k + 1 : ℕ) : ℂ) + Real.pi * I := by
    field_simp
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The conclusions of `n77_uu_propA`. -/
theorem n77_uu_A_sound {h : ℕ} {cs : List (ℤ × ℤ)} (hodd : Odd h)
    (hc : n77_uu_chk h 1 cs (n77_uu_propA h) = true) :
    ((∀ x ∈ (n77_uu_P h 1).roots, ∀ y ∈ (n77_uu_P h 1).roots,
        (n77_uu_cLo h : ℝ) / 100 ≤ h * ‖x * (starRingEnd ℂ) y - 1‖) ∧
      ∃ x ∈ (n77_uu_P h 1).roots, ∃ y ∈ (n77_uu_P h 1).roots,
        h * ‖x * (starRingEnd ℂ) y - 1‖ ≤ (n77_uu_cHi h : ℝ) / 100) ∧
    (n77_uu_exc h = false → ∃ z ∈ (n77_uu_P h 1).roots,
      ∀ x ∈ (n77_uu_P h 1).roots, ∀ y ∈ (n77_uu_P h 1).roots, x ≠ y →
        ‖z * (starRingEnd ℂ) z - 1‖ < ‖x * (starRingEnd ℂ) y - 1‖) ∧
    (n77_uu_exc h = true → ∃ x ∈ (n77_uu_P h 1).roots, ∃ y ∈ (n77_uu_P h 1).roots,
      (41 : ℝ) / 100 ≤ ‖x‖ ∧ ‖x‖ ≤ 48 / 100 ∧ (21 : ℝ) / 10 ≤ ‖y‖ ∧ ‖y‖ ≤ 23 / 10 ∧
      ∀ z ∈ (n77_uu_P h 1).roots, ‖x * (starRingEnd ℂ) y - 1‖ < ‖z * (starRingEnd ℂ) z - 1‖) ∧
    (n77_uu_nearI h ≠ (0, 0) → ∃ z ∈ (n77_uu_P h 1).roots,
      ((n77_uu_nearI h).1 : ℝ) / 10000 ≤ ‖z‖ ∧ ‖z‖ ≤ ((n77_uu_nearI h).2 : ℝ) / 10000 ∧
      h * ‖z - cexp (Real.pi * I / h)‖ ≤ (22 : ℝ) / 10 ∧
      ∀ w ∈ (n77_uu_P h 1).roots, w ≠ z → (104 : ℝ) / 100 ≤ ‖w‖ ∨ ‖w‖ ≤ (96 : ℝ) / 100) := by
  obtain ⟨Qb, D, hQ, hprop, hnn, -, hroot, hcov⟩ := n77_uu_of_chk hodd (Nat.coprime_one_left h) hc
  have hh : (0 : ℤ) < h := by exact_mod_cast hodd.pos
  have hhr : (0 : ℝ) < h := by exact_mod_cast hodd.pos
  simp only [n77_uu_propA, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hprop
  obtain ⟨⟨⟨⟨hthr, hlo⟩, hup⟩, hex⟩, hnear⟩ := hprop
  have hthr' : ((n77_uu_thr h).1 : ℝ) / 1000000 < ((n77_uu_thr h).2 : ℝ) / 1000000 := by
    have : ((n77_uu_thr h).1 : ℝ) < (n77_uu_thr h).2 := by exact_mod_cast hthr
    linarith
  refine ⟨⟨fun x hx y hy ↦ ?_, ?_⟩, fun he ↦ ?_, fun he ↦ ?_, fun hn ↦ ?_⟩
  · have := n77_uu_allLo_sound (by norm_num) hh hnn hcov hlo x hx y hy
    push_cast at this
    exact this
  · obtain ⟨x, hx, y, hy, hxy⟩ := n77_uu_anyUp_sound (by norm_num) hh hnn hroot hup
    exact ⟨x, hx, y, hy, by push_cast at hxy; exact hxy⟩
  · rw [he] at hex
    simp only [Bool.false_eq_true, ite_false] at hex
    obtain ⟨z, hz, hz1, hz2⟩ := n77_uu_selfMin_sound (by norm_num) (by norm_num) hh hnn hroot hcov
      hex
    refine ⟨z, hz, fun x hx y hy hxy ↦ ?_⟩
    have h3 := hz2 x hx y hy hxy
    push_cast at hz1 h3
    have : (h : ℝ) * ‖z * (starRingEnd ℂ) z - 1‖ < h * ‖x * (starRingEnd ℂ) y - 1‖ := by
      linarith
    exact lt_of_mul_lt_mul_left this hhr.le
  · rw [he] at hex
    simp only [ite_true] at hex
    obtain ⟨x, hx, y, hy, h1, h2, h3, h4, h5, h6⟩ := n77_uu_pairMin_sound (by norm_num)
      (by norm_num) hh (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnn hroot hcov hex
    simp only [Int.cast_ofNat] at h2 h3 h4 h5
    refine ⟨x, hx, y, hy, h2, h3, h4, h5, fun z hz ↦ ?_⟩
    have h7 := h6 z hz
    push_cast at h1 h7
    have : (h : ℝ) * ‖x * (starRingEnd ℂ) y - 1‖ < h * ‖z * (starRingEnd ℂ) z - 1‖ := by
      linarith
    exact lt_of_mul_lt_mul_left this hhr.le
  · rcases hnear with e | hnear
    · exact absurd e hn
    have hy : MemS S128 (cexp (Real.pi * I / h)) (neg (n77_f_q_pw Qb ((h + 1) / 2))) := by
      rw [← n77_uu_sqrtQ hodd]
      exact mem_negS (n77_f_q_mem_pw hQ _)
    obtain ⟨z, hz, h1, h2, h3, h4⟩ := n77_uu_near_sound (by norm_num) hh (by norm_num)
      (by norm_num) hy hroot hcov hnear
    refine ⟨z, hz, by exact_mod_cast h1, by exact_mod_cast h2, ?_, h4⟩
    push_cast at h3
    exact h3

end MockTheta.N77
