module

public import MockTheta.LemmaP240Final
public import MockTheta.LemmaP241
import Mathlib.Tactic

/-!
# v210, Lemma P241 (b): the checks

For the function `u` of Lemma P240 (`uL`), `u₁ = u(𝗌₁)` is enclosed in a disc of radius
`2²⁵/2⁶⁴` around a computed point `c`: `u₁` is within `0.008` of `c` by the construction, and on
that disc `|f(u) − f(c) − f′(c)(u − c)| ≤ 0.0216|u − c|` with `f(u₁) = ¼`. Then
`H(u₁ + x) ≤ 0.2445` is checked in ball arithmetic on cells for `Re(u₁ + x) ≤ 3`, and follows from
`|Li₂(z)| ≤ q + q²/(4(1 − q))`, `q = |z|`, beyond; so does the bound for `Re(u₁ + x) ≥ 8`.
-/

@[expose] public section

open Complex Metric Real

namespace MockTheta.Ball

open B

/-! ### The point `u₁` -/

/-- `𝗌₁ = 2^{−1/2}` as a ball. -/
def s1B : B := ⟨13043817825332782212, 0, 1⟩

lemma mem_s1 : Mem ((V210.s1 : ℝ) : ℂ) s1B := by
  have hS := S_pos
  have hs : V210.s1 = √(1 / 2) := by norm_num [V210.s1, V210.sig1]
  unfold Mem
  have e : ((V210.s1 : ℝ) : ℂ) - s1B.c = ((√(1 / 2) - 13043817825332782212 / S : ℝ) : ℂ) := by
    rw [hs]; apply Complex.ext <;> simp [s1B, c]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : (13043817825332782212 / S : ℝ) ≤ √(1 / 2) := by
    rw [Real.le_sqrt (by positivity) (by norm_num)]; norm_num [S]
  have h2 : √(1 / 2) ≤ 13043817825332782213 / S := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num [S]
  simp only [s1B, Int.cast_one]
  have : (13043817825332782213 / S : ℝ) = 13043817825332782212 / S + 1 / S := by
    rw [← add_div]; norm_num
  have : 0 < 1 / (S : ℝ) := by positivity
  constructor <;> linarith

/-- The computed point `c ≈ u₁`. -/
def cB : B := ⟨9960496919329168203, 7970543417752819398, 0⟩

/-- `r₁·S`, the radius of the enclosure of `u₁`. -/
def r1I : ℤ := 2 ^ 25

def quarterB : B := ⟨S / 4, 0, 0⟩

lemma mem_quarter : Mem (1 / 4) quarterB := by
  unfold Mem
  have : quarterB.c = 1 / 4 := by apply Complex.ext <;> norm_num [quarterB, c, S]
  rw [this, sub_self, norm_zero]
  simp [quarterB]

/-- The checks for the enclosure of `u₁`. -/
def u1Check : Bool :=
  decide (up (add (add u0B (mul s1B (polyB Vc s1B))) (neg cB)) ≤ 16971004547812787) &&
    decide (7895206463547688092 ≤ cB.im) &&
    ((fBall cB (S * 65 / 100) 100).elim false fun F ↦ (fDBall cB (S * 65 / 100) 100).elim false
      fun D ↦ absGe D 16048667344127309905 &&
        decide (up (add F (neg quarterB)) * S ≤ r1I * (16048667344127309905 - 398449671992126315)))

lemma u1Check_ok : u1Check = true := by decide +kernel

end MockTheta.Ball

namespace MockTheta.V210

open Ball Ball.P240 B

local notation "conj" => starRingEnd ℂ

/-- The function `u` of Lemma P240. -/
noncomputable def uL : ℂ → ℂ := uP Vf Uf

lemma hyp240_uL : Hyp240 uL := hyp240_of p240Data

lemma s1_val : s1 = √(1 / 2) := by norm_num [s1, sig1]

lemma s1_sq' : s1 ^ 2 = 1 / 2 := by rw [s1_sq]; norm_num [sig1]

lemma s1_le : s1 ≤ 0.708 := by
  rw [s1_val, Real.sqrt_le_left (by norm_num)]; norm_num

lemma s1_mem_ball : ((s1 : ℝ) : ℂ) ∈ ball (0 : ℂ) RG := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s1_pos, RG, s1_val]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma fF_u1 : fF (uL s1) = 1 / 4 := by
  have h := hyp240_uL.phi _ s1_mem_ball
  rw [fF, h]
  have : ((s1 : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [← Complex.ofReal_pow, s1_sq']; norm_num
  rw [this]; ring

/-- `u₁` is within `0.008` of `c`. -/
lemma u1_near : ‖uL s1 - cB.c‖ ≤ 1 / 125 := by
  have hc := u1Check_ok
  simp only [u1Check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, -⟩, -⟩ := hc
  have hS := S_pos
  have hf := p240Data.fp
  have hsR : ((s1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) Rr := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s1_pos]
    exact (s1_le).trans (by norm_num [Rr])
  have hv := hf.vL_mem hsR
  rw [mem_closedBall, dist_eq_norm] at hv
  have hW := mem_add mem_u0 (mem_mul mem_s1 (mem_polyB mem_s1 Vc rad_Vc))
  have hup := norm_le_up (mem_add hW (mem_neg (x := cB) (z := cB.c) (by simp [Mem, cB])))
  have hup' : ((up (add (add u0B (mul s1B (polyB Vc s1B))) (neg cB)) : ℤ) : ℝ) ≤
      16971004547812787 := by exact_mod_cast h1
  have e : uL s1 - cB.c = ((s1 : ℝ) : ℂ) * (FPHyp.vL Vf Uf (s1 : ℂ) - Vf s1) +
      (u0 + (s1 : ℂ) * polyC (Vc.map B.c) (s1 : ℂ) + -cB.c) := by
    simp only [uL, uP, Vf]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s1_pos]
  have h2 : s1 * ‖FPHyp.vL Vf Uf (s1 : ℂ) - Vf s1‖ ≤ 0.708 * (ηR / (1 - κR)) :=
    mul_le_mul s1_le hv (norm_nonneg _) (by norm_num)
  have h3 : ((up (add (add u0B (mul s1B (polyB Vc s1B))) (neg cB)) : ℤ) : ℝ) / S ≤
      16971004547812787 / S := div_le_div_of_nonneg_right hup' hS.le
  have h4 : (16971004547812787 : ℝ) / S + 0.708 * (ηR / (1 - κR)) ≤ 1 / 125 := by
    norm_num [S, ηR, κR]
  linarith

/-- `|u₁ − c| ≤ r₁`. -/
lemma u1_enc : ‖uL s1 - cB.c‖ ≤ (r1I : ℝ) / S := by
  have hc := u1Check_ok
  simp only [u1Check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hcim⟩, hc⟩ := hc
  have hS := S_pos
  have hcim' : (42 / 100 + 1 / 125 : ℝ) * S ≤ cB.im := by
    have : (7895206463547688092 : ℝ) ≤ cB.im := by exact_mod_cast hcim
    refine le_trans ?_ this; norm_num [S]
  cases hF : fBall cB (S * 65 / 100) 100 with
  | none => rw [hF] at hc; cases hc
  | some F =>
  cases hD : fDBall cB (S * 65 / 100) 100 with
  | none => rw [hF, hD] at hc; cases hc
  | some D =>
  rw [hF, hD] at hc
  simp only [Option.elim, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hq, hg⟩ := hc
  have hc0 : Mem cB.c cB := by simp [Mem, cB]
  have hFm := mem_fBall hc0 hF
  have hDm := mem_fDBall hc0 hD
  have hd : (16048667344127309905 : ℝ) / S ≤ ‖Ball.fD cB.c‖ := by
    exact_mod_cast absGe_spec hDm hq
  have hG := norm_le_up (mem_add hFm (mem_neg mem_quarter))
  have hg' : ((up (add F (neg quarterB)) : ℤ) : ℝ) * S ≤
      (r1I : ℝ) * (16048667344127309905 - 398449671992126315) := by exact_mod_cast hg
  -- the mean value theorem on the disc `|w − c| ≤ 1/125`
  set m : ℝ := 42 / 100
  have him : ∀ w ∈ closedBall cB.c (1 / 125), m ≤ w.im := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h0 := (abs_im_le_norm (w - cB.c)).trans hw
    rw [sub_im] at h0
    have hci : (cB.im : ℝ) / S = cB.c.im := by simp [cB, c]
    have : (42 / 100 + 1 / 125 : ℝ) ≤ cB.c.im := by
      rw [← hci, le_div_iff₀ hS]; exact hcim'
    change (42 / 100 : ℝ) ≤ w.im
    linarith [(abs_le.1 h0).1]
  have hL : 1 + 1 / (2 * (1 - Real.exp (-m))) ≤ 27 / 10 := by
    have := M2c_le (x := m) (by norm_num [m])
    unfold M2c at this
    refine this.trans ?_
    norm_num [m]
  have hmv : ‖(fF (uL s1) - Ball.fD cB.c * uL s1) - (fF cB.c - Ball.fD cB.c * cB.c)‖ ≤
      (27 / 10 * (1 / 125)) * ‖uL s1 - cB.c‖ := by
    refine (convex_closedBall cB.c (1 / 125)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w ↦ fF w - Ball.fD cB.c * w) (f' := fun w ↦ Ball.fD w - Ball.fD cB.c)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_) (by simp) ?_
    · have h0 : 0 < w.im := lt_of_lt_of_le (by norm_num [m]) (him w hw)
      have hl : HasDerivAt (fun y ↦ Ball.fD cB.c * y) (Ball.fD cB.c) w := by
        simpa using (hasDerivAt_id w).const_mul (Ball.fD cB.c)
      exact ((hasDerivAt_fF h0).sub hl).hasDerivWithinAt
    · have h1 := norm_fD_sub_le (m := m) (by norm_num [m]) (him w hw)
        (him _ (mem_closedBall_self (by norm_num)))
      rw [mem_closedBall, dist_eq_norm] at hw
      calc _ ≤ (1 + 1 / (2 * (1 - Real.exp (-m)))) * ‖w - cB.c‖ := h1
        _ ≤ 27 / 10 * (1 / 125) := mul_le_mul hL hw (norm_nonneg _) (by norm_num)
    · rw [mem_closedBall, dist_eq_norm]; exact u1_near
  rw [fF_u1] at hmv
  set e := ‖uL s1 - cB.c‖
  have key : ‖Ball.fD cB.c‖ * e ≤ ‖fF cB.c - 1 / 4‖ + 27 / 10 * (1 / 125) * e := by
    have : Ball.fD cB.c * (uL s1 - cB.c) = (1 / 4 - fF cB.c) -
        ((1 / 4 - Ball.fD cB.c * uL s1) - (fF cB.c - Ball.fD cB.c * cB.c)) := by ring
    rw [← norm_mul, this]
    have := norm_sub_rev (1 / 4 : ℂ) (fF cB.c)
    exact (norm_sub_le _ _).trans (by linarith)
  have hF' : fF cB.c = (A0 : ℂ) - Phi cB.c := rfl
  have hG' : ‖fF cB.c - 1 / 4‖ ≤ ((up (add F (neg quarterB)) : ℤ) : ℝ) / S := by
    rw [hF']; convert hG using 2
  have he0 : 0 ≤ e := norm_nonneg _
  have hpos : (0 : ℝ) < 16048667344127309905 / S - 27 / 10 * (1 / 125) := by norm_num [S]
  have h5 : e * (16048667344127309905 / S - 27 / 10 * (1 / 125)) ≤
      ((up (add F (neg quarterB)) : ℤ) : ℝ) / S := by nlinarith
  have e2 : (16048667344127309905 : ℝ) / S - 27 / 10 * (1 / 125) ≥
      (16048667344127309905 - 398449671992126315) / S := by
    rw [sub_div]; norm_num [S]
  rw [le_div_iff₀ hS]
  have h6 : e * ((16048667344127309905 - 398449671992126315) / S) ≤
      ((up (add F (neg quarterB)) : ℤ) : ℝ) / S := le_trans (by nlinarith) h5
  have h7 : e * (16048667344127309905 - 398449671992126315) ≤ (up (add F (neg quarterB)) : ℝ) :=
    by rw [mul_div_assoc', div_le_div_iff_of_pos_right hS] at h6; exact h6
  nlinarith

/-! ### The bounds for `Re u ≥ 3` -/

lemma norm_Li2_le {z : ℂ} (hz : ‖z‖ < 1) : ‖Li2 z‖ ≤ ‖z‖ + ‖z‖ ^ 2 / 4 * (1 - ‖z‖)⁻¹ := by
  set q := ‖z‖
  have hq0 : 0 ≤ q := norm_nonneg _
  rw [Li2, (summable_Li2 hz).tsum_eq_zero_add]
  refine (norm_add_le _ _).trans (add_le_add (by simp [q]) ?_)
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hz).mul_left (q ^ 2 / 4))
    fun m ↦ ?_
  rw [norm_div, norm_pow, norm_pow]
  have h1 : ‖(((m + 1 : ℕ) : ℂ) + 1)‖ = (m : ℝ) + 2 := by
    rw [show (((m + 1 : ℕ) : ℂ) + 1) = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h1, div_le_iff₀ (by positivity), pow_succ, pow_succ]
  have : (4 : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
  nlinarith [mul_nonneg (mul_nonneg hqm (mul_nonneg hq0 hq0)) (sub_nonneg.2 this)]

/-- The bounds for `Φ(u)` used beyond the checked cells. -/
lemma Phi_bounds {u : ℂ} (hb : 0.432 ≤ u.im) :
    (Phi u).re ≤ -(u.re ^ 2 - u.im ^ 2) / 2 + 0.484 ∧
      |(Phi u).im + u.re * u.im| ≤ 0.484 := by
  set L := Li2 (cexp (I * u))
  have hz : ‖cexp (I * u)‖ = Real.exp (-u.im) := by
    rw [Complex.norm_exp]; simp
  have hq : Real.exp (-u.im) ≤ 0.6557 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 0.432) (by norm_num)
    have h2 : Real.exp (-u.im) ≤ Real.exp (-0.432) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-0.432) ≤ 0.6557 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      refine le_trans ?_ h1; norm_num
    linarith
  have hq1 : ‖cexp (I * u)‖ < 1 := by rw [hz]; linarith
  have hL := norm_Li2_le hq1
  rw [hz] at hL
  set q := Real.exp (-u.im)
  have hq0 : 0 < q := Real.exp_pos _
  have hL' : ‖L‖ ≤ 0.968 := by
    refine hL.trans ?_
    have hA : q ^ 2 ≤ 0.6557 ^ 2 := pow_le_pow_left₀ hq0.le hq 2
    have hB : (1 - q)⁻¹ ≤ (1 - 0.6557)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have : q ^ 2 / 4 * (1 - q)⁻¹ ≤ 0.6557 ^ 2 / 4 * (1 - 0.6557)⁻¹ :=
      mul_le_mul (by linarith) hB (inv_nonneg.2 (by linarith)) (by positivity)
    linarith [show (0.6557 : ℝ) + 0.6557 ^ 2 / 4 * (1 - 0.6557)⁻¹ ≤ 0.968 by norm_num]
  have hre := (abs_re_le_norm L).trans hL'
  have him := (abs_im_le_norm L).trans hL'
  have e : Phi u = -u ^ 2 / 2 + L / 2 := rfl
  have ere : (Phi u).re = -(u.re ^ 2 - u.im ^ 2) / 2 + L.re / 2 := by
    rw [e]; simp [sq]
  have eim : (Phi u).im + u.re * u.im = L.im / 2 := by
    rw [e]; simp [sq]; ring
  refine ⟨?_, ?_⟩
  · rw [ere]; linarith [(abs_le.1 hre).2]
  · rw [eim, abs_div, abs_two]; linarith

/-- `H(u) ≤ 0.2445` for `Re u ≥ 3`, `0.432 ≤ Im u ≤ 0.4321`. -/
lemma Hf_far {u : ℂ} (ha : 3 ≤ u.re) (hb : 0.432 ≤ u.im) (hb' : u.im ≤ 0.4321) :
    Hf u ≤ 0.2445 := by
  obtain ⟨h1, h2⟩ := Phi_bounds hb
  set X := (Phi u).re
  set Y := (Phi u).im
  set a := u.re
  set b := u.im
  have hX : X ≤ -3.9 := by nlinarith
  have hY : Y ^ 2 ≤ (a * b + 0.484) ^ 2 := by
    have := abs_le.1 h2
    have hab : 0 ≤ a * b := by nlinarith
    nlinarith
  have hb2 : b ^ 2 ≤ 0.18672 := by nlinarith
  have ha0 : 0 ≤ a := by linarith
  have hab2 : a ^ 2 * b ^ 2 ≤ a ^ 2 * 0.18672 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)
  have hab : a * b ≤ a * 0.4321 := mul_le_mul_of_nonneg_left hb' ha0
  have hpa : 0 ≤ 0.30228 * a ^ 2 - 0.41828 * a - 0.8 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha) ha0]
  have hq : (a * b + 0.484) ^ 2 ≤ 0.978 * ((a ^ 2 - b ^ 2) / 2 - 0.484) := by nlinarith
  have key : Y ^ 2 ≤ 0.978 * (-X) := by nlinarith
  have hn : ‖Phi u‖ ≤ -X + Y ^ 2 / (-2 * X) := by
    have hp : 0 ≤ -X + Y ^ 2 / (-2 * X) := by
      have : 0 ≤ Y ^ 2 / (-2 * X) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    rw [← abs_of_nonneg hp, ← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply]
    apply Real.sqrt_le_sqrt
    have hW : Y ^ 2 / (-2 * X) * (-2 * X) = Y ^ 2 := div_mul_cancel₀ _ (by linarith)
    have e : (-X + Y ^ 2 / (-2 * X)) ^ 2 = X ^ 2 + Y ^ 2 + (Y ^ 2 / (-2 * X)) ^ 2 := by
      linear_combination hW
    rw [e]; nlinarith [sq_nonneg (Y ^ 2 / (-2 * X))]
  have hq : Y ^ 2 / (-2 * X) ≤ 0.489 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  unfold Hf
  linarith

/-- The bound of Lemma P241 (b) for `Re u ≥ 8`. -/
lemma far_bound {u : ℂ} (ha : 8 ≤ u.re) (hb : 0.432 ≤ u.im) (hb' : u.im ≤ 0.4321) {t σ : ℝ}
    (ht : 0 < t) (hσ : |σ| ≤ lamB) :
    (Phi u / ((t : ℂ) * (1 + σ * I))).re ≤ -u.re ^ 2 / (64 * t) := by
  obtain ⟨h1, h2⟩ := Phi_bounds hb
  have e := re_div_tau (Phi u) (σ := σ) ht
  set X := (Phi u).re
  set Y := (Phi u).im
  set a := u.re
  set b := u.im
  have hl : lamB ≤ 3.873 := by
    rw [lamB, Real.sqrt_le_left (by norm_num)]; norm_num
  have hσ' : |σ| ≤ 3.873 := hσ.trans hl
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := sq_abs σ ▸ (sq_le_sq' (by linarith [abs_nonneg σ]) hσ)
    rw [lamB, Real.sq_sqrt (by norm_num)] at this; exact this
  have hY : |σ * Y| ≤ 3.873 * (a * b + 0.484) := by
    rw [abs_mul]
    have hab : 0 ≤ a * b := by nlinarith
    have : |Y| ≤ a * b + 0.484 := by
      have := abs_le.1 h2; rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hσ' this (abs_nonneg _) (by norm_num)
  have hN : X + σ * Y ≤ -a ^ 2 / 4 := by
    have := (abs_le.1 hY).2
    nlinarith
  have hN0 : X + σ * Y < 0 := by nlinarith
  have h16 : (X + σ * Y) / (1 + σ ^ 2) ≤ -a ^ 2 / 64 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have : (Phi u / ((t : ℂ) * (1 + σ * I))).re = (X + σ * Y) / (1 + σ ^ 2) / t :=
    eq_div_of_mul_eq ht.ne' (by rw [mul_comm]; exact e)
  rw [this, show -a ^ 2 / (64 * t) = -a ^ 2 / 64 / t by rw [div_div]]
  exact div_le_div_of_nonneg_right h16 ht.le

/-! ### The cells for `Re u ≤ 3` -/

/-- A cell `[x₀, x₁]` (scaled by `S`) of the ray `u₁ + x`, with the parameters of the series. -/
structure XCell where
  x0 : ℤ
  x1 : ℤ
  ρ : ℤ
  N : ℕ

/-- The ball around `c + [x₀, x₁]`. -/
def xBall (w : XCell) : B :=
  ⟨cB.re + (w.x0 + w.x1) / 2, cB.im,
    r1I + max ((w.x0 + w.x1) / 2 - w.x0) (w.x1 - (w.x0 + w.x1) / 2)⟩

/-- `2·0.2445·S`, rounded down. -/
def h2I : ℤ := 9020457852043970740

/-- `H ≤ 0.2445` on the cell: `|Φ| ≤ T` and `Re Φ ≤ 2·0.2445 − T`. -/
def hCheck (w : XCell) : Bool :=
  decide (w.x0 ≤ w.x1) &&
  (fBall (xBall w) w.ρ w.N).elim false fun F ↦
    decide (0 ≤ h2I - (add A0B (neg F)).re - 2 * (add A0B (neg F)).rad ∧
      (add A0B (neg F)).re ^ 2 + (add A0B (neg F)).im ^ 2 ≤
        (h2I - (add A0B (neg F)).re - 2 * (add A0B (neg F)).rad) ^ 2)

lemma Hf_le_of_mem {z : ℂ} {P : B} (hz : Mem z P) (h0 : 0 ≤ h2I - P.re - 2 * P.rad)
    (h1 : P.re ^ 2 + P.im ^ 2 ≤ (h2I - P.re - 2 * P.rad) ^ 2) : (‖z‖ + z.re) / 2 ≤ 0.2445 := by
  have hS := S_pos
  set T := h2I - P.re - 2 * P.rad
  have hT : (0 : ℝ) ≤ T := by exact_mod_cast h0
  have hc : ‖P.c‖ ≤ (T : ℝ) / S := by
    have e : ‖P.c‖ ^ 2 = ((P.re : ℝ) ^ 2 + (P.im : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [c]; ring
    have h1' : ((P.re : ℝ) ^ 2 + (P.im : ℝ) ^ 2) ≤ (T : ℝ) ^ 2 := by exact_mod_cast h1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero)).1 ?_
    rw [e, div_pow]; gcongr
  have hn : ‖z‖ ≤ (T : ℝ) / S + (P.rad : ℝ) / S := by
    have := norm_add_le (z - P.c) P.c
    rw [sub_add_cancel] at this
    unfold Mem at hz; linarith
  have hre : z.re ≤ (P.re : ℝ) / S + (P.rad : ℝ) / S := by
    have := (abs_re_le_norm (z - P.c)).trans hz
    have hpr : P.c.re = (P.re : ℝ) / S := by simp [c]
    rw [sub_re, hpr] at this; linarith [(abs_le.1 this).2]
  have hsum : (T : ℝ) / S + (P.rad : ℝ) / S + ((P.re : ℝ) / S + (P.rad : ℝ) / S) =
      (h2I : ℝ) / S := by simp only [T]; push_cast; field_simp; ring
  have : (h2I : ℝ) / S ≤ 0.489 := by norm_num [h2I, S]
  linarith

lemma mem_xBall {w : XCell} {x : ℝ} (hx0 : (w.x0 : ℝ) ≤ x * S) (hx1 : x * S ≤ w.x1) :
    Mem (V210.uL V210.s1 + x) (xBall w) := by
  have hS := S_pos
  have hu := V210.u1_enc
  set mid := (w.x0 + w.x1) / 2
  unfold Mem
  have e : V210.uL V210.s1 + x - (xBall w).c = (V210.uL V210.s1 - cB.c) +
      ((x - mid / S : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [xBall, cB, B.c, mid]; ring
    · simp [xBall, cB, B.c, mid]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hm := abs_sub_le_max (c := (mid : ℝ)) hx0 hx1
  have hx : |x - mid / S| ≤ (max ((mid : ℝ) - w.x0) (w.x1 - mid)) / S := by
    rw [show x - mid / S = (x * S - mid) / S by field_simp, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hm hS.le
  rw [Complex.norm_real, Real.norm_eq_abs]
  have : ((xBall w).rad : ℝ) / S = (r1I : ℝ) / S + (max ((mid : ℝ) - w.x0) (w.x1 - mid)) / S := by
    simp only [xBall, mid]; push_cast; rw [add_div]
  rw [this]; exact add_le_add hu hx

lemma hCheck_spec {w : XCell} (h : hCheck w = true) {x : ℝ} (hx0 : (w.x0 : ℝ) ≤ x * S)
    (hx1 : x * S ≤ w.x1) : Hf (V210.uL V210.s1 + x) ≤ 0.2445 := by
  simp only [hCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  cases hF : fBall (xBall w) w.ρ w.N with
  | none => rw [hF] at h; cases h
  | some F =>
    rw [hF] at h
    simp only [Option.elim, decide_eq_true_eq] at h
    have hm := mem_fBall (mem_xBall hx0 hx1) hF
    have hP := mem_add mem_A0 (mem_neg hm)
    have hP' : Mem (V210.Phi (V210.uL V210.s1 + x)) (add A0B (neg F)) := by
      convert hP using 1; ring
    exact Hf_le_of_mem hP' h.1 h.2

/-- `Re(c) − r₁ + X ≥ 3` (scaled). -/
def XI1 : ℤ := 45379735301833041078

def scanAll (L : List XCell) : Bool :=
  covers 0 (L.map fun c ↦ (c.x0, c.x1)) XI1 && L.all hCheck

lemma scanAll_spec {L : List XCell} (h : scanAll L = true) {x : ℝ} (hx : 0 ≤ x) :
    Hf (V210.uL V210.s1 + x) ≤ 0.2445 := by
  simp only [scanAll, Bool.and_eq_true, List.all_eq_true] at h
  have hS := S_pos
  have hu := V210.u1_enc
  by_cases hX : x * S ≤ XI1
  · obtain ⟨p, hp, hp1, hp2⟩ := covers_spec h.1 (x := x * S) (by push_cast; positivity) hX
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    exact hCheck_spec (h.2 w hw) hp1 hp2
  · push Not at hX
    have hre := (abs_re_le_norm _).trans hu
    have him := (abs_im_le_norm _).trans hu
    have hcre : cB.c.re = (9960496919329168203 : ℝ) / S := by simp [cB, c]
    have hcim : cB.c.im = (7970543417752819398 : ℝ) / S := by simp [cB, c]
    rw [sub_re, hcre] at hre
    rw [sub_im, hcim] at him
    have hx' : (XI1 : ℝ) / S < x := by rw [div_lt_iff₀ hS]; exact hX
    apply Hf_far
    · simp only [add_re, ofReal_re]
      have : (9960496919329168203 : ℝ) / S - (r1I : ℝ) / S + (XI1 : ℝ) / S ≥ 3 := by
        norm_num [XI1, S, r1I]
      linarith [(abs_le.1 hre).1]
    · simp only [add_im, ofReal_im, add_zero]
      have : (7970543417752819398 : ℝ) / S - (r1I : ℝ) / S ≥ 0.432 := by norm_num [S, r1I]
      linarith [(abs_le.1 him).1]
    · simp only [add_im, ofReal_im, add_zero]
      have : (7970543417752819398 : ℝ) / S + (r1I : ℝ) / S ≤ 0.4321 := by norm_num [S, r1I]
      linarith [(abs_le.1 him).2]

end MockTheta.V210
