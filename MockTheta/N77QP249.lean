module

public import MockTheta.N77QP296
public import MockTheta.N71HP249
public import MockTheta.N51Vol
public import MockTheta.N53VLi2
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic

/-!
# v212 Lemma P249 whole: `x^±`, `α^±`, `δ`, `κ₀` to the text's digits

`N71HP249` proves Lemma P249 with coarse enclosures in (a). Here the two real points with
`|f_i| = σ₁ = 0.2` are bracketed in intervals of the length `2²¹/2⁶⁴ < 1.2·10⁻¹³`:
`f_i(x) = A₁ + x²/2 − Li₂(e^{i(x + π/2)})/2` is evaluated in ball arithmetic at the four end
points, with `Li₂(e^{iθ})` (on the unit circle, where the series converges slowly) computed

* by Euler's reflection `Li₂(z) + Li₂(1 − z) + log z·log(1 − z) = π²/6` (`n77_qq_reflect`, the
  constant of `N51.n51_vol_im_E` evaluated at `1/2`) for `θ ≈ 0.40`, where `|1 − z| ≈ 0.40`;
* by Landen's `Li₂(z) + Li₂(z/(z − 1)) + ½log²(1 − z) = 0` on `ℂ ∖ [1, ∞)` (`n77_qq_landen`) for
  `θ ≈ 1.74`, where `|z/(z − 1)| ≈ 0.65`.

`|f_i|` is strictly monotone on each side of `x₀ = −π/6` (Lemma P245 (b), `N48`), which places
`x^±` between the end points. Then `δ = x₀ − x⁻`, `κ₀ = (3/8)δ²`, `cos 2α⁻ = 5κ₀` and
`cos 2α⁺ = (15/8)(x⁺ − x₀)²` give the other digits (cosines of rationals in ball arithmetic).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N71 MockTheta.N76 MockTheta.N51
  QSeries.Ball QSeries.Ball.CBall

/-! ### Euler's reflection and Landen's identity for `Li2c` -/

/-- **Euler's reflection** `Li₂(z) + Li₂(1 − z) + log z·log(1 − z) = π²/6` on
`ℂ ∖ ((−∞, 0] ∪ [1, ∞))`. -/
theorem n77_qq_reflect {z : ℂ} (hz : z ∈ n51_volS) :
    Li2c z + Li2c (1 - z) + Complex.log z * Complex.log (1 - z) = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  have hc := n51_vol_isOpen_S.is_const_of_deriv_eq_zero
    (n51_vol_starConvex_S.isPathConnected n51_vol_half_mem).isConnected.isPreconnected
    (fun x hx ↦ (n51_vol_hasDerivAt_E hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (n51_vol_hasDerivAt_E hx).deriv) hz n51_vol_half_mem
  change n51_volE z = _
  rw [hc, n51_volE, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  have hl : Complex.log (1 / 2) = ((Real.log (1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; push_cast; rfl
  have h2 : Li2c (1 / 2) = ((Li2R (1 / 2) : ℝ) : ℂ) := by
    rw [← N53.n53_vl_ofReal (by norm_num [abs_of_pos])]; push_cast; rfl
  have hr := Li2R_reflection (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hr
  rw [hl, h2, ← ofReal_mul, ← ofReal_add, ← ofReal_add]
  congr 1
  linarith

lemma n77_qq_star : StarConvex ℝ (0 : ℂ) Uslit := by
  intro z hz s t hs ht hst
  have := smul_mem_Ud hz ht (by linarith)
  simpa [Complex.real_smul] using this

lemma n77_qq_inv_slit {u : ℂ} (hu : u ∈ slitPlane) : u⁻¹ ∈ slitPlane := by
  have h0 : u ≠ 0 := slitPlane_ne_zero hu
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 h0
  rw [mem_slitPlane_iff] at hu ⊢
  rw [Complex.inv_re, Complex.inv_im]
  rcases hu with h | h
  · left; positivity
  · right; exact div_ne_zero (neg_ne_zero.2 h) hn.ne'

lemma n77_qq_landen_mem {z : ℂ} (hz : z ∈ Uslit) : z / (z - 1) ∈ Uslit := by
  have hs : (1 : ℂ) - z ∈ slitPlane := hz
  have hu : (1 : ℂ) - z ≠ 0 := slitPlane_ne_zero hs
  have hz1 : z - 1 ≠ 0 := fun h ↦ hu (by linear_combination -h)
  change 1 - z / (z - 1) ∈ slitPlane
  have e : 1 - z / (z - 1) = (1 - z)⁻¹ := by
    field_simp
    ring
  rw [e]
  exact n77_qq_inv_slit hs

/-- `Li₂(z) + Li₂(z/(z − 1)) + ½log²(1 − z)`. -/
def n77_qq_landE (z : ℂ) : ℂ := Li2c z + Li2c (z / (z - 1)) + Complex.log (1 - z) ^ 2 / 2

lemma n77_qq_landE_deriv {z : ℂ} (hz : z ∈ Uslit) : HasDerivAt n77_qq_landE 0 z := by
  have hs : (1 : ℂ) - z ∈ slitPlane := hz
  have hu : (1 : ℂ) - z ≠ 0 := slitPlane_ne_zero hs
  have hz1 : z - 1 ≠ 0 := fun h ↦ hu (by linear_combination -h)
  have hA := hasDerivAt_Li2c hz
  have hw : HasDerivAt (fun x : ℂ ↦ x / (x - 1)) ((1 * (z - 1) - z * 1) / (z - 1) ^ 2) z :=
    (hasDerivAt_id' z).div ((hasDerivAt_id' z).sub_const 1) hz1
  have hB := (hasDerivAt_Li2c (n77_qq_landen_mem hz)).comp z hw
  have hL := (Complex.hasDerivAt_log hs).comp z ((hasDerivAt_id' z).const_sub 1)
  have hC := (hL.pow 2).div_const 2
  have := (hA.add hB).add hC
  convert this using 1
  · funext x; rfl
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hw0 : z / (z - 1) ≠ 0 := div_ne_zero hz0 hz1
  have e : 1 - z / (z - 1) = (1 - z)⁻¹ := by
    field_simp
    ring
  have harg : (1 - z).arg ≠ π := (mem_slitPlane_iff_arg.1 hs).1
  rw [fL_eq hz0, fL_eq hw0, e, Complex.log_inv _ harg]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **Landen's identity** `Li₂(z) + Li₂(z/(z − 1)) + ½log²(1 − z) = 0` on `ℂ ∖ [1, ∞)`. -/
theorem n77_qq_landen {z : ℂ} (hz : z ∈ Uslit) :
    Li2c z + Li2c (z / (z - 1)) + Complex.log (1 - z) ^ 2 / 2 = 0 := by
  have hc := isOpen_Ud.is_const_of_deriv_eq_zero
    (n77_qq_star.isPathConnected zero_mem_Ud).isConnected.isPreconnected
    (fun x hx ↦ (n77_qq_landE_deriv hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (n77_qq_landE_deriv hx).deriv) hz zero_mem_Ud
  change n77_qq_landE z = 0
  rw [hc]
  simp [n77_qq_landE, Li2c_zero]

/-! ### `Li₂(e^{iθ})` on balls of real `θ` -/

/-- `Li₂(e^{iθ}) = π²/6 − Li₂(1 − e^{iθ}) − iθ·log(1 − e^{iθ})` on a ball of `θ`. -/
def n77_qq_reflB (wB : CBall) (l : ℤ × ℤ) (N : ℕ) : Option CBall :=
  (expA (mulI wB)).bind fun z ↦
    if normHi (add one (neg z)) + (add one (neg z)).rad ≤ S then
      (logB (add one (neg z)) (logNewton (add one (neg z)) 2 l)).bind fun L ↦
        (li2Bauto (add one (neg z)) N).map fun Li ↦
          add pi26B (neg (add Li (mul (mulI wB) L)))
    else none

/-- `Li₂(e^{iθ}) = −Li₂(e^{iθ}/(e^{iθ} − 1)) − ½log²(1 − e^{iθ})` on a ball of `θ`. -/
def n77_qq_landB (wB : CBall) (l : ℤ × ℤ) (N : ℕ) : Option CBall :=
  (expA (mulI wB)).bind fun z ↦
    (invB (add one (neg z))).bind fun iu ↦
      if normHi (neg (mul z iu)) + (neg (mul z iu)).rad ≤ S then
        (logB (add one (neg z)) (logNewton (add one (neg z)) 2 l)).bind fun L ↦
          (li2Bauto (neg (mul z iu)) N).map fun Li ↦
            neg (add Li (divInt (mul L L) 2))
      else none

lemma n77_qq_norm_le_one {v : ℂ} {x : CBall} (hv : Mem v x) (h : normHi x + x.rad ≤ S) :
    ‖v‖ ≤ 1 := by
  refine (n76_q_norm_le hv).trans ?_
  rw [div_le_one S_pos]
  exact_mod_cast h

lemma n77_qq_mem_reflB {θ : ℝ} {wB y : CBall} (hw : Mem (θ : ℂ) wB) (h0 : 0 < θ)
    (h1 : θ < π / 2) {l : ℤ × ℤ} {N : ℕ} (h : n77_qq_reflB wB l N = some y) :
    Mem (Li2c (cexp (I * θ))) y := by
  unfold n77_qq_reflB at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  set e := cexp (I * θ) with he
  have hzm : Mem e z := mem_expA (mem_mulI hw) hz
  have hum : Mem (1 - e) (add one (neg z)) := by
    have := mem_add mem_one (mem_neg hzm)
    rwa [← sub_eq_add_neg] at this
  split_ifs at h with hg
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Li, hLi, rfl⟩ := Option.map_eq_some_iff.1 h
  have hLm := (mem_logB hum hL).1
  have hn := n77_qq_norm_le_one hum hg
  have hre : e.re = Real.cos θ := by rw [he, Complex.exp_re]; simp
  have him : e.im = Real.sin θ := by rw [he, Complex.exp_im]; simp
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hne : 1 - e ≠ 1 := by
    intro hc
    have : e.im = 0 := by
      have := congrArg Complex.im hc; simp at this; linarith
    linarith
  have hLi2 : Mem (Li2c (1 - e)) Li := by
    rw [Li2c_eq_Li2 hn hne, n76_gd_Li2_eq]
    exact mem_li2B hum hn hLi
  have hS : e ∈ n51_volS := by
    refine ⟨?_, ?_⟩ <;> rw [mem_slitPlane_iff]
    · left; rw [hre]; exact hcos
    · right; simp only [sub_im, one_im, him]; linarith
  have hlog : Complex.log e = I * θ := by
    rw [he, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  have hr := n77_qq_reflect hS
  rw [hlog] at hr
  have := mem_add mem_pi26 (mem_neg (mem_add hLi2 (mem_mul (mem_mulI hw) hLm)))
  convert this using 1
  push_cast at hr
  linear_combination hr

lemma n77_qq_mem_landB {θ : ℝ} {wB y : CBall} (hw : Mem (θ : ℂ) wB) (h0 : 0 < θ)
    (h1 : θ < 2 * π) {l : ℤ × ℤ} {N : ℕ} (h : n77_qq_landB wB l N = some y) :
    Mem (Li2c (cexp (I * θ))) y := by
  unfold n77_qq_landB at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  set e := cexp (I * θ) with he
  have hzm : Mem e z := mem_expA (mem_mulI hw) hz
  have hum : Mem (1 - e) (add one (neg z)) := by
    have := mem_add mem_one (mem_neg hzm)
    rwa [← sub_eq_add_neg] at this
  obtain ⟨iu, hiu, h⟩ := Option.bind_eq_some_iff.1 h
  have hium := (mem_invB hum hiu).1
  have hWm : Mem (-(e * (1 - e)⁻¹)) (neg (mul z iu)) := mem_neg (mem_mul hzm hium)
  split_ifs at h with hg
  obtain ⟨L, hL, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨Li, hLi, rfl⟩ := Option.map_eq_some_iff.1 h
  have hLm := (mem_logB hum hL).1
  have hn := n77_qq_norm_le_one hWm hg
  have he1 : e ≠ 1 := by
    rw [he, mul_comm]; exact exp_ne_one h0 h1
  have hu0 : 1 - e ≠ 0 := sub_ne_zero.2 (Ne.symm he1)
  have hne : -(e * (1 - e)⁻¹) ≠ 1 := by
    intro hc
    have h2 : -(e * (1 - e)⁻¹) * (1 - e) = -e := by field_simp
    rw [hc, one_mul] at h2
    exact one_ne_zero (by linear_combination h2 : (1 : ℂ) = 0)
  have hLi2 : Mem (Li2c (-(e * (1 - e)⁻¹))) Li := by
    rw [Li2c_eq_Li2 hn hne, n76_gd_Li2_eq]
    exact mem_li2B hWm hn hLi
  have hU : e ∈ Uslit :=
    mem_Ud_of_norm_le (by rw [he, mul_comm, Complex.norm_exp_ofReal_mul_I]) he1
  have hr := n77_qq_landen hU
  have hw : e / (e - 1) = -(e * (1 - e)⁻¹) := by
    have : e - 1 ≠ 0 := sub_ne_zero.2 he1
    field_simp
    ring
  rw [hw] at hr
  have := mem_neg (mem_add hLi2 (mem_divInt (mem_mul hLm hLm) (d := 2) (by norm_num)))
  convert this using 1
  linear_combination hr

/-! ### `f_i` at real points -/

lemma n77_qq_mem_pt (p : ℤ) : Mem (((p : ℝ) / S : ℝ) : ℂ) ⟨p, 0, 0⟩ := by
  unfold Mem
  have : CBall.c ⟨p, 0, 0⟩ = (((p : ℝ) / S : ℝ) : ℂ) := Complex.ext (by simp [c]) (by simp [c])
  rw [this]
  simp

lemma n77_qq_mem_th (p : ℤ) :
    Mem ((((p : ℝ) / S + π / 2 : ℝ)) : ℂ) (add ⟨p, 0, 0⟩ n76_kk_hpB) := by
  have := mem_add (n77_qq_mem_pt p) n76_kk_mem_hp
  convert this using 1
  push_cast; ring

/-- `f_i(p/S) = A₁ + (p/S)²/2 − L/2` with a ball `L` of `Li₂(e^{i(p/S + π/2)})`. -/
def n77_qq_FB (p : ℤ) (L : CBall) : CBall :=
  add (add n77_qq_A1B (divInt (mulH ⟨p, 0, 0⟩ ⟨p, 0, 0⟩) 2)) (neg (divInt L 2))

lemma n77_qq_mem_FB {p : ℤ} {L : CBall}
    (hL : Mem (Li2c (cexp (I * (((p : ℝ) / S + π / 2 : ℝ) : ℂ)))) L) :
    Mem (n71_fi (((p : ℝ) / S : ℝ) : ℂ)) (n77_qq_FB p L) := by
  have hp := n77_qq_mem_pt p
  have := mem_add (mem_add n77_qq_mem_A1 (mem_divInt (mem_mulH hp hp) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hL (d := 2) (by norm_num)))
  unfold n77_qq_FB
  convert this using 1
  have hI : cexp (I * (((p : ℝ) / S + π / 2 : ℝ) : ℂ)) =
      I * cexp (I * (((p : ℝ) / S : ℝ) : ℂ)) := by
    have h2 : cexp (I * ((π / 2 : ℝ) : ℂ)) = I := by
      rw [mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    rw [ofReal_add, mul_add, Complex.exp_add, h2, mul_comm]
  rw [n71_fi, PhiIc, hI]
  ring

/-- `‖v‖ > 1/5` for every `v` of the ball (a test on the centre and radius). -/
def n77_qq_gt (o : Option CBall) : Bool :=
  match o with
  | some F => decide (0 ≤ F.rad ∧ (S + 5 * F.rad) ^ 2 < 25 * (F.re ^ 2 + F.im ^ 2))
  | none => false

/-- `‖v‖ < 1/5` for every `v` of the ball. -/
def n77_qq_lt (o : Option CBall) : Bool :=
  match o with
  | some F => decide (0 ≤ F.rad ∧ 5 * F.rad < S ∧ 25 * (F.re ^ 2 + F.im ^ 2) < (S - 5 * F.rad) ^ 2)
  | none => false

lemma n77_qq_normc (F : CBall) :
    ‖F.c‖ ^ 2 = (((F.re : ℝ) ^ 2 + (F.im : ℝ) ^ 2)) / (S : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [c]
  field_simp

lemma n77_qq_gt_sound {v : ℂ} {F : CBall} (hv : Mem v F) (h : n77_qq_gt (some F) = true) :
    0.2 < ‖v‖ := by
  simp only [n77_qq_gt, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hS := S_pos
  have h0' : (0 : ℝ) ≤ F.rad := by exact_mod_cast h0
  have h1' : ((S : ℝ) + 5 * F.rad) ^ 2 < 25 * ((F.re : ℝ) ^ 2 + (F.im : ℝ) ^ 2) := by
    exact_mod_cast h1
  have hc := n77_qq_normc F
  have hX : (0.2 + (F.rad : ℝ) / S) ^ 2 < ‖F.c‖ ^ 2 := by
    rw [hc, show (0.2 + (F.rad : ℝ) / S) = (S + 5 * F.rad) / (5 * S) by field_simp; ring,
      div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h1' (pow_pos hS 2)]
  have hX' : 0.2 + (F.rad : ℝ) / S < ‖F.c‖ :=
    (pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hX
  have h2 := norm_sub_norm_le F.c v
  have h3 : ‖F.c - v‖ ≤ (F.rad : ℝ) / S := by rw [norm_sub_rev]; exact hv
  linarith

lemma n77_qq_lt_sound {v : ℂ} {F : CBall} (hv : Mem v F) (h : n77_qq_lt (some F) = true) :
    ‖v‖ < 0.2 := by
  simp only [n77_qq_lt, decide_eq_true_eq] at h
  obtain ⟨h0, h5, h1⟩ := h
  have hS := S_pos
  have h5' : 5 * (F.rad : ℝ) < S := by exact_mod_cast h5
  have h1' : 25 * ((F.re : ℝ) ^ 2 + (F.im : ℝ) ^ 2) < ((S : ℝ) - 5 * F.rad) ^ 2 := by
    exact_mod_cast h1
  have hc := n77_qq_normc F
  have hX : ‖F.c‖ ^ 2 < (0.2 - (F.rad : ℝ) / S) ^ 2 := by
    rw [hc, show (0.2 - (F.rad : ℝ) / S) = (S - 5 * F.rad) / (5 * S) by field_simp; ring,
      div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right h1' (pow_pos hS 2)]
  have hpos : 0 ≤ 0.2 - (F.rad : ℝ) / S := by
    rw [sub_nonneg, div_le_iff₀ hS]; linarith
  have hX' : ‖F.c‖ < 0.2 - (F.rad : ℝ) / S :=
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).1 hX
  have h2 := norm_le_insert' v F.c
  have h3 : ‖v - F.c‖ ≤ (F.rad : ℝ) / S := hv
  linarith

/-! ### The four end points -/

/-- Left end of the bracket of `x⁻`. -/
def n77_qq_pL1 : ℤ := -21598016243388668599
/-- Right end of the bracket of `x⁻`. -/
def n77_qq_pL2 : ℤ := -21598016243386571447
/-- Left end of the bracket of `x⁺`. -/
def n77_qq_pR1 : ℤ := 3191145334525443345
/-- Right end of the bracket of `x⁺`. -/
def n77_qq_pR2 : ℤ := 3191145334527540497

/-- `log(1 − e^{iθ})` near the bracket of `x⁻` (a Newton candidate). -/
def n77_qq_lL : ℤ × ℤ := (-17027292223328286628, -25287047037848579984)
/-- `log(1 − e^{iθ})` near the bracket of `x⁺`. -/
def n77_qq_lR : ℤ × ℤ := (7858040504985635360, -12892466248891524012)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_okL1 : n77_qq_gt ((n77_qq_reflB (add ⟨n77_qq_pL1, 0, 0⟩ n76_kk_hpB) n77_qq_lL 60).map
    (n77_qq_FB n77_qq_pL1)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_okL2 : n77_qq_lt ((n77_qq_reflB (add ⟨n77_qq_pL2, 0, 0⟩ n76_kk_hpB) n77_qq_lL 60).map
    (n77_qq_FB n77_qq_pL2)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_okR1 : n77_qq_lt ((n77_qq_landB (add ⟨n77_qq_pR1, 0, 0⟩ n76_kk_hpB) n77_qq_lR 110).map
    (n77_qq_FB n77_qq_pR1)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_okR2 : n77_qq_gt ((n77_qq_landB (add ⟨n77_qq_pR2, 0, 0⟩ n76_kk_hpB) n77_qq_lR 110).map
    (n77_qq_FB n77_qq_pR2)) = true := by
  decide +kernel

lemma n77_qq_gt_of {o : Option CBall} {v : ℂ} (h : n77_qq_gt o = true)
    (hm : ∀ F, o = some F → Mem v F) : 0.2 < ‖v‖ := by
  cases o with
  | none => simp [n77_qq_gt] at h
  | some F => exact n77_qq_gt_sound (hm F rfl) h

lemma n77_qq_lt_of {o : Option CBall} {v : ℂ} (h : n77_qq_lt o = true)
    (hm : ∀ F, o = some F → Mem v F) : ‖v‖ < 0.2 := by
  cases o with
  | none => simp [n77_qq_lt] at h
  | some F => exact n77_qq_lt_sound (hm F rfl) h

lemma n77_qq_vL1 : -1.1708308066230 < (n77_qq_pL1 : ℝ) / S ∧
    (n77_qq_pL1 : ℝ) / S < -1.1708308066229 := by
  norm_num [n77_qq_pL1, S]

lemma n77_qq_vL2 : -1.1708308066229 < (n77_qq_pL2 : ℝ) / S ∧
    (n77_qq_pL2 : ℝ) / S < -1.1708308066228 := by
  norm_num [n77_qq_pL2, S]

lemma n77_qq_vR1 : 0.1729923352204 < (n77_qq_pR1 : ℝ) / S ∧
    (n77_qq_pR1 : ℝ) / S < 0.1729923352205 := by
  norm_num [n77_qq_pR1, S]

lemma n77_qq_vR2 : 0.1729923352205 < (n77_qq_pR2 : ℝ) / S ∧
    (n77_qq_pR2 : ℝ) / S < 0.1729923352206 := by
  norm_num [n77_qq_pR2, S]

lemma n77_qq_fL1 : 0.2 < ‖n71_fi (((n77_qq_pL1 : ℝ) / S : ℝ) : ℂ)‖ := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨v1, v2⟩ := n77_qq_vL1
  refine n77_qq_gt_of n77_qq_okL1 fun F hF ↦ ?_
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hF
  exact n77_qq_mem_FB (n77_qq_mem_reflB (n77_qq_mem_th _) (by linarith) (by linarith) hL)

lemma n77_qq_fL2 : ‖n71_fi (((n77_qq_pL2 : ℝ) / S : ℝ) : ℂ)‖ < 0.2 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨v1, v2⟩ := n77_qq_vL2
  refine n77_qq_lt_of n77_qq_okL2 fun F hF ↦ ?_
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hF
  exact n77_qq_mem_FB (n77_qq_mem_reflB (n77_qq_mem_th _) (by linarith) (by linarith) hL)

lemma n77_qq_fR1 : ‖n71_fi (((n77_qq_pR1 : ℝ) / S : ℝ) : ℂ)‖ < 0.2 := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨v1, v2⟩ := n77_qq_vR1
  refine n77_qq_lt_of n77_qq_okR1 fun F hF ↦ ?_
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hF
  exact n77_qq_mem_FB (n77_qq_mem_landB (n77_qq_mem_th _) (by linarith) (by linarith) hL)

lemma n77_qq_fR2 : 0.2 < ‖n71_fi (((n77_qq_pR2 : ℝ) / S : ℝ) : ℂ)‖ := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨v1, v2⟩ := n77_qq_vR2
  refine n77_qq_gt_of n77_qq_okR2 fun F hF ↦ ?_
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hF
  exact n77_qq_mem_FB (n77_qq_mem_landB (n77_qq_mem_th _) (by linarith) (by linarith) hL)

/-! ### The brackets -/

/-- `x⁻` lies strictly between `pL1/2⁶⁴` and `pL2/2⁶⁴`. -/
theorem n77_qq_xL_br : (n77_qq_pL1 : ℝ) / S < n71_h_xL ∧ n71_h_xL < (n77_qq_pL2 : ℝ) / S := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨⟨a1, a2⟩, ha⟩ := n71_h_xL_spec
  obtain ⟨u1, u2⟩ := n77_qq_vL1
  obtain ⟨w1, w2⟩ := n77_qq_vL2
  have hmem : ∀ x : ℝ, -1.18 ≤ x → x ≤ -1.16 → x ∈ Ioc (-(π / 2)) (-(π / 6)) :=
    fun x h1 h2 ↦ ⟨by linarith, by linarith⟩
  constructor
  · by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h | h
    · have := n77_qq_fL1
      rw [← h, ha] at this
      linarith
    · have := N48.n48_fN_anti (hmem _ (by linarith) (by linarith))
        (hmem _ (by linarith) (by linarith)) h
      change ‖n71_fi _‖ < ‖n71_fi _‖ at this
      rw [ha] at this
      linarith [n77_qq_fL1]
  · by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h | h
    · have := n77_qq_fL2
      rw [h, ha] at this
      linarith
    · have := N48.n48_fN_anti (hmem _ (by linarith) (by linarith))
        (hmem _ (by linarith) (by linarith)) h
      change ‖n71_fi _‖ < ‖n71_fi _‖ at this
      rw [ha] at this
      linarith [n77_qq_fL2]

/-- `x⁺` lies strictly between `pR1/2⁶⁴` and `pR2/2⁶⁴`. -/
theorem n77_qq_xR_br : (n77_qq_pR1 : ℝ) / S < n71_h_xR ∧ n71_h_xR < (n77_qq_pR2 : ℝ) / S := by
  have hp := Real.pi_gt_d6
  have hp' := Real.pi_lt_d6
  obtain ⟨⟨a1, a2⟩, ha⟩ := n71_h_xR_spec
  obtain ⟨u1, u2⟩ := n77_qq_vR1
  obtain ⟨w1, w2⟩ := n77_qq_vR2
  have hmem : ∀ x : ℝ, -0.52 ≤ x → x ≤ 0.3 → x ∈ Ico (-(π / 6)) (7 * π / 6) :=
    fun x h1 h2 ↦ ⟨by linarith, by linarith⟩
  constructor
  · by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h | h
    · have := n77_qq_fR1
      rw [← h, ha] at this
      linarith
    · have := N48.n48_fN_mono (hmem _ (by linarith) (by linarith))
        (hmem _ (by linarith) (by linarith)) h
      change ‖n71_fi _‖ < ‖n71_fi _‖ at this
      rw [ha] at this
      linarith [n77_qq_fR1]
  · by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with h | h
    · have := n77_qq_fR2
      rw [h, ha] at this
      linarith
    · have := N48.n48_fN_mono (hmem _ (by linarith) (by linarith))
        (hmem _ (by linarith) (by linarith)) h
      change ‖n71_fi _‖ < ‖n71_fi _‖ at this
      rw [ha] at this
      linarith [n77_qq_fR2]

/-! ### Cosines of rationals -/

/-- `a/k ≤ Re v ≤ b/k` for every `v` of the ball (used with a ball of `e^{ip/q}`). -/
def n77_qq_cosOK (o : Option CBall) (a b k : ℤ) : Bool :=
  match o with
  | some y => decide (0 ≤ y.rad ∧ a * S ≤ k * (y.re - y.rad) ∧ k * (y.re + y.rad) ≤ b * S)
  | none => false

lemma n77_qq_cos_ex {o : Option CBall} {a b k : ℤ} (h : n77_qq_cosOK o a b k = true) :
    ∃ y, o = some y ∧ a * S ≤ k * (y.re - y.rad) ∧ k * (y.re + y.rad) ≤ b * S := by
  cases o with
  | none => exact absurd h Bool.false_ne_true
  | some y =>
    have h' := of_decide_eq_true h
    exact ⟨y, rfl, h'.2.1, h'.2.2⟩

lemma n77_qq_cos_re (p q : ℤ) :
    (cexp (I * ((p : ℂ) / q))).re = Real.cos ((p : ℝ) / q) := by
  rw [show (p : ℂ) / q = (((p : ℝ) / q : ℝ) : ℂ) by push_cast; rfl, Complex.exp_re]
  simp

lemma n77_qq_c_re (y : CBall) : y.c.re = (y.re : ℝ) / S := by simp only [c]

lemma n77_qq_cos_ball {p q : ℤ} {y : CBall} (hm : Mem (cexp (I * ((p : ℂ) / q))) y) :
    |Real.cos ((p : ℝ) / q) - (y.re : ℝ) / S| ≤ (y.rad : ℝ) / S := by
  have hb := (Complex.abs_re_le_norm (cexp (I * ((p : ℂ) / q)) - y.c)).trans hm
  rwa [sub_re, n77_qq_cos_re, n77_qq_c_re] at hb

lemma n77_qq_cast_le {a k : ℤ} {u : ℤ} (h : a * S ≤ k * u) : (a : ℝ) * S ≤ k * (u : ℝ) := by
  exact_mod_cast h

lemma n77_qq_cast_ge {b k : ℤ} {u : ℤ} (h : k * u ≤ b * S) : (k : ℝ) * (u : ℝ) ≤ b * S := by
  exact_mod_cast h

lemma n77_qq_cos_of {p q a b k : ℤ} (hq : 0 < q) (hk : 0 < k)
    (h : n77_qq_cosOK (expA (mulI (ofRat p q))) a b k = true) :
    (a : ℝ) / k ≤ Real.cos ((p : ℝ) / q) ∧ Real.cos ((p : ℝ) / q) ≤ (b : ℝ) / k := by
  obtain ⟨y, hy, h1, h2⟩ := n77_qq_cos_ex h
  have hb := n77_qq_cos_ball (mem_expA (mem_mulI (mem_ofRat p hq)) hy)
  rw [abs_le] at hb
  have hS := S_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1' := n77_qq_cast_le h1
  have h2' := n77_qq_cast_ge h2
  push_cast at h1' h2'
  set C := Real.cos ((p : ℝ) / q)
  have e1 : ((y.re : ℝ) - y.rad) / S ≤ C := by rw [sub_div]; linarith
  have e2 : C ≤ ((y.re : ℝ) + y.rad) / S := by rw [add_div]; linarith
  constructor
  · rw [div_le_iff₀ hk']
    have : (a : ℝ) ≤ k * (((y.re : ℝ) - y.rad) / S) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; linarith
    calc (a : ℝ) ≤ k * (((y.re : ℝ) - y.rad) / S) := this
      _ ≤ k * C := mul_le_mul_of_nonneg_left e1 hk'.le
      _ = C * k := mul_comm _ _
  · rw [le_div_iff₀ hk']
    have : (k : ℝ) * (((y.re : ℝ) + y.rad) / S) ≤ b := by
      rw [mul_div_assoc', div_le_iff₀ hS]; linarith
    calc C * k = k * C := mul_comm _ _
      _ ≤ k * (((y.re : ℝ) + y.rad) / S) := mul_le_mul_of_nonneg_left e2 hk'.le
      _ ≤ b := this

set_option maxRecDepth 100000 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_cos1 : n77_qq_cosOK (expA (mulI (ofRat 6673654 10000000))) 7854549933 7854549934
    10000000000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_cos2 : n77_qq_cosOK (expA (mulI (ofRat 6673655 10000000))) 7854549314 7854549315
    10000000000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_cos3 : n77_qq_cosOK (expA (mulI (ofRat 4279378 10000000))) 9098234872 9098234873
    10000000000 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_cos4 : n77_qq_cosOK (expA (mulI (ofRat 4279379 10000000))) 9098234457 9098234458
    10000000000 = true := by
  decide +kernel

/-! ### The digits of (a) -/

/-- The enclosures of Lemma P249 (a) of v212 to the text's digits (rounded):
`x⁻ = −1.170830807`, `x⁺ = 0.172992335`, `2α⁻ = 0.66737`, `2α⁺ = 0.42794`, `δ = 0.64723`,
`κ₀ = 0.15709`. -/
theorem n77_qq_P249_digits :
    (-1.1708308067 ≤ n71_h_xL ∧ n71_h_xL ≤ -1.1708308066) ∧
    (0.1729923352 ≤ n71_h_xR ∧ n71_h_xR ≤ 0.1729923353) ∧
    (0.6673654 ≤ 2 * n71_h_aL ∧ 2 * n71_h_aL ≤ 0.6673655) ∧
    (0.4279378 ≤ 2 * n71_h_aR ∧ 2 * n71_h_aR ≤ 0.4279379) ∧
    (0.6472320310 ≤ n71_h_δ ∧ n71_h_δ ≤ 0.6472320311) ∧
    (0.1570909882 ≤ n71_h_κ0 ∧ n71_h_κ0 ≤ 0.1570909883) := by
  have hp := Real.pi_gt_d20
  have hp' := Real.pi_lt_d20
  obtain ⟨l1, l2⟩ := n77_qq_xL_br
  obtain ⟨r1, r2⟩ := n77_qq_xR_br
  obtain ⟨u1, u2⟩ := n77_qq_vL1
  obtain ⟨w1, w2⟩ := n77_qq_vL2
  obtain ⟨u3, u4⟩ := n77_qq_vR1
  obtain ⟨w3, w4⟩ := n77_qq_vR2
  have hd1 : 0.6472320310 ≤ n71_h_δ := by unfold n71_h_δ; linarith
  have hd2 : n71_h_δ ≤ 0.6472320311 := by unfold n71_h_δ; linarith
  have hk1 : 0.1570909882 ≤ n71_h_κ0 := by unfold n71_h_κ0; nlinarith
  have hk2 : n71_h_κ0 ≤ 0.1570909883 := by unfold n71_h_κ0; nlinarith
  obtain ⟨-, -, -, -, -, -, -, ⟨g1, g2, g3, g4⟩, -⟩ := n71_h_P249_a
  have hκ := n71_h_κ0_eq
  have hcR : 0.2 * Real.cos (2 * n71_h_aR) = 3 / 8 * (n71_h_xR + π / 6) ^ 2 := by
    obtain ⟨⟨b1, b2⟩, hb⟩ := n71_h_xR_spec
    have hp6 := Real.pi_gt_d6
    obtain ⟨hre, -⟩ := n71_h_fi_real (x := n71_h_xR) (by linarith) (by linarith)
    have h := Complex.norm_mul_cos_arg (n71_fi n71_h_xR)
    rw [hb, hre] at h
    unfold n71_h_aR
    rw [show 2 * (arg (n71_fi n71_h_xR) / 2) = arg (n71_fi n71_h_xR) by ring, h]
  have hs1 : 0.6965911106 ≤ n71_h_xR + π / 6 := by linarith
  have hs2 : n71_h_xR + π / 6 ≤ 0.6965911109 := by linarith
  have c1 := n77_qq_cos_of (by norm_num) (by norm_num) n77_qq_cos1
  have c2 := n77_qq_cos_of (by norm_num) (by norm_num) n77_qq_cos2
  have c3 := n77_qq_cos_of (by norm_num) (by norm_num) n77_qq_cos3
  have c4 := n77_qq_cos_of (by norm_num) (by norm_num) n77_qq_cos4
  have hq1 : (0.6965911106 : ℝ) ^ 2 ≤ (n71_h_xR + π / 6) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hs1 2
  have hq2 : (n71_h_xR + π / 6) ^ 2 ≤ (0.6965911109 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hs2 2
  norm_num at c1 c2 c3 c4 hq1 hq2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨hd1, hd2⟩, ⟨hk1, hk2⟩⟩
  · by_contra hc
    push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * n71_h_aL) (y := 0.6673654)
      (by linarith) (by linarith) hc.le
    linarith
  · by_contra hc
    push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 0.6673655) (y := 2 * n71_h_aL)
      (by norm_num) (by linarith) hc.le
    linarith
  · by_contra hc
    push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * n71_h_aR) (y := 0.4279378)
      (by linarith) (by linarith) hc.le
    linarith
  · by_contra hc
    push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 0.4279379) (y := 2 * n71_h_aR)
      (by norm_num) (by linarith) hc.le
    linarith

/-- **Lemma P249** of v212 (σ₁ = 0.2): `N71.n71_h_P249` (parts (a), (b), (c), with all `σ ≥ 0`
and `t > 0`) together with the digits of (a) (`n77_qq_P249_digits`): `x⁻ = −1.170830807`,
`x⁺ = 0.172992335`, `2α⁻ = 0.66737`, `2α⁺ = 0.42794`, `δ = 0.64723`, `κ₀ = 0.15709` (each to
the stated digits, rounded). As in the text, "given Lemma P245 (b) of v211" is the proved
`N48.n48_fP245_b`.

[formalises: v212 Lemma P249] -/
theorem n77_qq_P249 :
    (((∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 →
      (‖n71_fi x‖ = 0.2 ↔ x = n71_h_xL ∨ x = n71_h_xR)) ∧
    n71_h_xL < -(π / 6) ∧ -(π / 6) < n71_h_xR ∧
    (n71_h_xL : ℂ) ∈ n71_Gi ∧ (n71_h_xR : ℂ) ∈ n71_Gi ∧
    (-1.1709 ≤ n71_h_xL ∧ n71_h_xL ≤ -1.1707) ∧ (0.1236 ≤ n71_h_xR ∧ n71_h_xR ≤ 0.2075) ∧
    (π / 6 ≤ 2 * n71_h_aL ∧ 2 * n71_h_aL < π / 4 ∧ 0 < 2 * n71_h_aR ∧
      2 * n71_h_aR ≤ π / 6) ∧
    n71_b_sg n71_h_xR = ((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aR : ℝ) * I) ∧
    n71_b_sg n71_h_xL = -(((√0.4 : ℝ) : ℂ) * cexp ((n71_h_aL : ℝ) * I)) ∧
    n71_h_δ < n71_h_xR - -(π / 6) ∧ (0.6472 ≤ n71_h_δ ∧ n71_h_δ ≤ 0.6473) ∧
    n71_h_κ0 = 0.2 * Real.cos (2 * n71_h_aL) ∧ (0.157075 ≤ n71_h_κ0 ∧ n71_h_κ0 ≤ 0.157126)) ∧
    ((∀ α t σ : ℝ, 0 ≤ α → α ≤ n71_h_aR → 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n71_b_M.u (((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I))) - V211.A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
    (∀ α t σ : ℝ, 0 ≤ α → α ≤ n71_h_aL → 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n71_b_M.u (-(((√0.4 : ℝ) : ℂ) * cexp ((α : ℝ) * I)))) - V211.A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -(n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re))) ∧
    (∀ x : ℝ, (x ≤ n71_h_xL ∨ n71_h_xR ≤ x) → ∀ t σ : ℝ, 0 < t → 0 ≤ σ →
      (V189.PhiI x / ((t : ℂ) * (1 + σ * I))).re ≤
        (V211.A1 / ((t : ℂ) * (1 + σ * I))).re -
          n71_h_κ0 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
    ((-1.1708308067 ≤ n71_h_xL ∧ n71_h_xL ≤ -1.1708308066) ∧
    (0.1729923352 ≤ n71_h_xR ∧ n71_h_xR ≤ 0.1729923353) ∧
    (0.6673654 ≤ 2 * n71_h_aL ∧ 2 * n71_h_aL ≤ 0.6673655) ∧
    (0.4279378 ≤ 2 * n71_h_aR ∧ 2 * n71_h_aR ≤ 0.4279379) ∧
    (0.6472320310 ≤ n71_h_δ ∧ n71_h_δ ≤ 0.6472320311) ∧
    (0.1570909882 ≤ n71_h_κ0 ∧ n71_h_κ0 ≤ 0.1570909883)) :=
  ⟨n71_h_P249, n77_qq_P249_digits⟩

end MockTheta.N77
