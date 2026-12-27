module

public import MockTheta.N77S12Def2
public import MockTheta.N77S11E
public import MockTheta.N53L6
public import MockTheta.N62GHeight
public import MockTheta.N53VVol
public import MockTheta.N74FT1
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3): tools for the uniform `c ≤ 0` bounds

Notation of `MockTheta.N77S12Def2`: `t = −2πix`, `ε = arg x`, `|t| = 2π|x|`,
`E_ε(Z) = sin ε·Re Z − cos ε·Im Z` (`n77_s11_E`), `E₀(v) = Φ_b(v)e^{−v²/(4t)}e^{cv}`
(`n77_s12_E0`), `V(v) = −v²/4 − Li₂(−e^v)` (`n74_f_V`), `w₊ = 2πi/3` (`n74_f_ws`).

* `n77_s13_norm_exp`: `|e^{Z/t}| = e^{E_ε(Z)/|t|}`;
* `n77_s13_P_strip`: `|Φ_b(v)| ≤ e^{(10κ+1)π}|exp(−Li₂(−e^v)/t)|` on `Re v ≤ 0`, `|Im v| ≤ π`
  (v279 Lemma P382 (2));
* `n77_s13_E0_le`, `n77_s13_E0_le_p`: `|E₀(v)| ≤ K·e^{E_ε(V(v))/|t| + c Re v}` from a bound
  `|Φ_b(v)| ≤ K|exp(−Li₂(−e^v)/t)|` (resp. with `V₊`);
* `n77_s13_int_Ioi`, `n77_s13_int_Iic`, `n77_s13_int_gauss`: integrals of majorants
  `B·e^{(H − κ max(0, y − L))/|t|}` and `B·e^{(H − k(y − m)²)/|t|}`;
* `n77_s13_ImV_ge`: `Im V(w₊ − y) ≥ πy/3` for `y ≥ 0` (so `C_g = Cl₂(π/3)` in the text's
  `∫₀ˣ g ≥ (π/3)x − C_g`), `n77_s13_I2_le`: `I₂(y) ≤ y²/4`, `n77_s13_I1_le`: `I₁(u) ≤ u ln 2`;
* `n77_s13_norm_expA`: `|e^{−A}| ≤ e^{1/48}e^{−(π²/12)sin ε/|t|}` for `c ≤ 0`, `|t| ≤ 1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

/-- `|e^{Z/t}| = e^{E_ε(Z)/|t|}` with `ε = arg x`, `|t| = 2π|x|`. -/
lemma n77_s13_norm_exp (hx0 : x ≠ 0) (Z : ℂ) :
    ‖cexp (Z / (-2 * π * I * x))‖ = Real.exp (n77_s11_E (arg x) Z / (2 * π * ‖x‖)) := by
  rw [Complex.norm_exp, n74_f_re_div_t hx0]
  congr 1
  have hn := norm_pos_iff.2 hx0
  have hc := Complex.norm_mul_cos_arg x
  have hs := Complex.norm_mul_sin_arg x
  rw [Complex.normSq_eq_norm_sq, ← hc, ← hs, n77_s11_E]
  field_simp

lemma n77_s13_norm_t (x : ℂ) : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by
  simp [abs_of_pos Real.pi_pos]

/-- `−e^v ≠ 1` when `Re v < 0` or `|Im v| < π`. -/
lemma n77_s13_ne_one {v : ℂ} (h : v.re < 0 ∨ |v.im| < π) : -cexp v ≠ 1 := by
  intro h1
  have h2 : cexp (v + π * I) = 1 := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; linear_combination h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_mul, add_zero, intCast_re, intCast_im, re_ofNat, im_ofNat,
    zero_add] at hre him
  have hpi := Real.pi_pos
  rcases h with h | h
  · linarith
  · have hv : v.im = (2 * n - 1) * π := by linarith
    rw [hv, abs_mul, abs_of_pos hpi] at h
    rcases le_or_gt n 0 with hn0 | hn0
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      rw [abs_of_neg (by linarith)] at h; nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      rw [abs_of_pos (by linarith)] at h; nlinarith

/-- **`Φ_b` on the strip** `Re v ≤ 0`, `|Im v| ≤ π` (v279 Lemma P382 (2)):
`|Φ_b(v)| ≤ e^{(10κ+1)π}|exp(−Li₂(−e^v)/t)|` (`−e^v ≠ 1`). -/
lemma n77_s13_P_strip {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {v : ℂ} (hre : v.re ≤ 0)
    (him : |v.im| ≤ π) (hv1 : -cexp v ≠ 1) :
    ‖n74_f_P x v‖ ≤ Real.exp ((10 * n77_p9_kap εm + 1) * π) *
      ‖cexp (-Li2c (-cexp v) / (-2 * π * I * x))‖ := by
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
  have hD : fadD x v ≠ 0 := n77_s11_fadD_ne hxi hxr hre (le_of_abs_le him)
  have hP0 := n77_s11_P_eq_exp hxi hxr (n77_s11_half_lt_inv_re hx0 hx2) him hD
  have hF := (n77_p9_lemmaP382 hεm).2.1 x hx0 harg hx v hre him
  have hz : ‖-cexp v‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [Li2c_eq_Li2 hz hv1]
  set L := -V210.Li2 (-cexp v) / (-2 * π * I * x)
  have hΛ : fadInt x v (1 / 2) = L + (fadInt x v (1 / 2) + V210.Li2 (-cexp v) /
      (-2 * π * I * x)) := by simp only [L]; ring
  have hE : Real.exp (v.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hκ : 0 ≤ (10 * n77_p9_kap εm + 1) * π := by
    have := n77_p9_kap_ge εm; positivity
  rw [hP0, hΛ, Complex.exp_add, norm_mul, mul_comm]
  gcongr
  calc ‖cexp _‖ ≤ Real.exp ‖fadInt x v (1 / 2) + V210.Li2 (-cexp v) /
        (-2 * π * I * x)‖ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (Complex.re_le_norm _)
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- `|E₀(v)| ≤ K·e^{E_ε(V(v))/|t| + c Re v}` from `|Φ_b(v)| ≤ K|exp(−Li₂(−e^v)/t)|`. -/
lemma n77_s13_E0_le (hx0 : x ≠ 0) (c : ℝ) (v : ℂ) {K : ℝ}
    (hP : ‖n74_f_P x v‖ ≤ K * ‖cexp (-Li2c (-cexp v) / (-2 * π * I * x))‖) :
    ‖n77_s12_E0 x c v‖ ≤
      K * Real.exp (n77_s11_E (arg x) (n74_f_V v) / (2 * π * ‖x‖) + c * v.re) := by
  have ht : (-2 * π * I * x) ≠ 0 := n77_s12_t_ne hx0
  rw [n77_s12_E0, norm_mul, norm_mul]
  have e1 : ‖cexp (c * v)‖ = Real.exp (c * v.re) := by
    rw [Complex.norm_exp, re_ofReal_mul]
  have e2 : ‖cexp (-Li2c (-cexp v) / (-2 * π * I * x))‖ *
      ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ =
        Real.exp (n77_s11_E (arg x) (n74_f_V v) / (2 * π * ‖x‖)) := by
    rw [← norm_mul, ← Complex.exp_add, ← n77_s13_norm_exp hx0]
    congr 2
    rw [n74_f_V]; field_simp; ring
  rw [e1, Real.exp_add]
  calc ‖n74_f_P x v‖ * ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (c * v.re)
      ≤ K * ‖cexp (-Li2c (-cexp v) / (-2 * π * I * x))‖ *
          ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (c * v.re) := by gcongr
    _ = _ := by rw [mul_assoc K, e2, mul_assoc]

/-- `|E₀(v)| ≤ K·e^{E_ε(V₊(v))/|t| + c Re v}` from
`|Φ_b(v)| ≤ K|exp((v²/2 + π²/6 + Li₂(−e^{−v}))/t)|`. -/
lemma n77_s13_E0_le_p (hx0 : x ≠ 0) (c : ℝ) (v : ℂ) {K : ℝ}
    (hP : ‖n74_f_P x v‖ ≤
      K * ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖) :
    ‖n77_s12_E0 x c v‖ ≤
      K * Real.exp (n77_s11_E (arg x) (n74_f_Vp v) / (2 * π * ‖x‖) + c * v.re) := by
  have ht : (-2 * π * I * x) ≠ 0 := n77_s12_t_ne hx0
  rw [n77_s12_E0, norm_mul, norm_mul]
  have e1 : ‖cexp (c * v)‖ = Real.exp (c * v.re) := by
    rw [Complex.norm_exp, re_ofReal_mul]
  have e2 : ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖ *
      ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ =
        Real.exp (n77_s11_E (arg x) (n74_f_Vp v) / (2 * π * ‖x‖)) := by
    rw [← norm_mul, ← Complex.exp_add, ← n77_s13_norm_exp hx0]
    congr 2
    rw [n74_f_Vp]; field_simp; ring
  rw [e1, Real.exp_add]
  calc ‖n74_f_P x v‖ * ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (c * v.re)
      ≤ K * ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖ *
          ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (c * v.re) := by gcongr
    _ = _ := by rw [mul_assoc K, e2, mul_assoc]

/-! ### Integrals of majorants -/

/-- `‖∫₀^∞ f‖ ≤ B·e^{H/ρ}(L + ρ/κ)` when `‖f(y)‖ ≤ B·e^{(H − κ max(0, y − L))/ρ}`. -/
lemma n77_s13_int_Ioi {f : ℝ → ℂ} {B H κ L ρ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hf : ∀ y : ℝ, 0 < y → ‖f y‖ ≤ B * Real.exp ((H - κ * max 0 (y - L)) / ρ)) :
    ‖∫ y in Ioi (0 : ℝ), f y‖ ≤ B * Real.exp (H / ρ) * (L + ρ / κ) := by
  obtain ⟨hi, hv⟩ := n77_s10_integral_maxexp (κ := κ / ρ) (by positivity) hL
  have heq : ∀ y : ℝ, B * Real.exp ((H - κ * max 0 (y - L)) / ρ) =
      B * Real.exp (H / ρ) * Real.exp (-(κ / ρ) * max 0 (y - L)) := fun y ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
  calc ‖∫ y in Ioi (0 : ℝ), f y‖ ≤ ∫ y in Ioi (0 : ℝ),
        B * Real.exp (H / ρ) * Real.exp (-(κ / ρ) * max 0 (y - L)) := by
        refine norm_integral_le_of_norm_le (hi.const_mul _)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_))
        rw [← heq]; exact hf y hy
    _ = _ := by rw [integral_const_mul, hv, one_div_div]

/-- The same on `(−∞, 0]` with `y = −s`. -/
lemma n77_s13_int_Iic {f : ℝ → ℂ} {B H κ L ρ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (hf : ∀ y : ℝ, 0 < y → ‖f (-y)‖ ≤ B * Real.exp ((H - κ * max 0 (y - L)) / ρ)) :
    ‖∫ s in Iic (0 : ℝ), f s‖ ≤ B * Real.exp (H / ρ) * (L + ρ / κ) := by
  have e := integral_comp_neg_Ioi (0 : ℝ) f
  rw [neg_zero] at e
  rw [← e]
  exact n77_s13_int_Ioi hρ hκ hL hf

/-- `‖∫_a^b f‖ ≤ B·e^{H/ρ}·√(πρ/k)` when `‖f(y)‖ ≤ B·e^{(H − k(y − m)²)/ρ}` a.e. on `(a, b]`. -/
lemma n77_s13_int_gauss {f : ℝ → ℂ} {a b B H k ρ m : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hk : 0 < k) (hB : 0 ≤ B)
    (hf : ∀ᵐ y, y ∈ Ioc a b → ‖f y‖ ≤ B * Real.exp ((H - k * (y - m) ^ 2) / ρ)) :
    ‖∫ y in a..b, f y‖ ≤ B * Real.exp (H / ρ) * √(π * ρ / k) := by
  set g : ℝ → ℝ := fun y ↦ B * Real.exp ((H - k * (y - m) ^ 2) / ρ)
  have heq : ∀ y, g y = B * Real.exp (H / ρ) * Real.exp (-(k / ρ) * (y - m) ^ 2) := fun y ↦ by
    simp only [g]; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
  have hkρ : 0 < k / ρ := by positivity
  have hgi : Integrable g := by
    have := ((integrable_exp_neg_mul_sq hkρ).comp_sub_right m).const_mul (B * Real.exp (H / ρ))
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [heq]
  have hgc : Continuous g := by simp only [g]; fun_prop
  calc ‖∫ y in a..b, f y‖ ≤ ∫ y in a..b, g y :=
        intervalIntegral.norm_integral_le_of_norm_le hab hf (hgc.intervalIntegrable _ _)
    _ ≤ ∫ y, g y := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral hgi (Eventually.of_forall fun y ↦ by positivity)
    _ = B * Real.exp (H / ρ) * √(π * ρ / k) := by
        simp_rw [heq]
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun y ↦ Real.exp (-(k / ρ) * y ^ 2)) m,
          integral_gaussian]
        congr 2; field_simp

/-! ### Elementary bounds -/

/-- `Im V(w₊ − y) ≥ πy/3` for `y ≥ 0`: `Im Li₂(−e^{w₊ − y}) ≤ 0`. -/
lemma n77_s13_ImV_ge {y : ℝ} (hy : 0 ≤ y) :
    π * y / 3 ≤ (n74_f_V (-(y : ℂ) + n74_f_ws)).im := by
  have hexp : cexp (-(y : ℂ) + n74_f_ws) =
      ((Real.exp (-y) * (-(1 / 2)) : ℝ) : ℂ) + ((Real.exp (-y) * (√3 / 2) : ℝ) : ℂ) * I := by
    rw [Complex.exp_add, show n74_f_ws = n77_s10_wp from rfl, n77_s10_exp_wp,
      show -(y : ℂ) = ((-y : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    push_cast; ring
  set z := -cexp (-(y : ℂ) + n74_f_ws) with hz
  have hzim : z.im = -(Real.exp (-y) * (√3 / 2)) := by
    rw [hz, hexp]
    simp only [neg_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]; ring
  have hs3 : 0 < √3 := by positivity
  have hzim0 : z.im < 0 := by rw [hzim]; have := Real.exp_pos (-y); nlinarith
  have hzn : ‖z‖ ≤ 1 := by
    rw [hz, norm_neg, Complex.norm_exp]
    simp only [add_re, neg_re, ofReal_re]
    have h0 : n74_f_ws.re = 0 := by simp [n74_f_ws]
    rw [h0, add_zero]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hc1 : ‖conj z‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have hc2 : 0 ≤ (conj z).im := by rw [conj_im]; linarith
  have h1 := MockTheta.N62.n62_g_Li2c_im_nonneg hc1 hc2
  rw [MockTheta.N53.n53_l_Li2c_conj hzim0.ne, conj_im] at h1
  have hw : ((-(y : ℂ) + n74_f_ws) ^ 2).im = -(4 * π * y / 3) := by
    simp [n74_f_ws, pow_two]; ring
  rw [n74_f_V, sub_im, neg_im, div_ofNat_im, hw, ← hz]
  linarith

/-- `I₂(y) ≤ y²/4` for `y ≥ 0` (`2 cosh u − 1 ≤ e^u`). -/
lemma n77_s13_I2_le {y : ℝ} (hy : 0 ≤ y) : n77_s10_I2 y ≤ y ^ 2 / 4 := by
  set h : ℝ → ℝ := fun u ↦ u ^ 2 / 4 - n77_s10_I2 u
  have hd : ∀ u, HasDerivAt h (u / 2 - n77_s10_al u / 2) u := fun u ↦ by
    have := ((hasDerivAt_pow 2 u).div_const 4).sub (n77_s10_I2_deriv u)
    refine this.congr_deriv ?_
    push_cast; ring
  have hm : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [(hd u).deriv]
    have hu0 : 0 < u := hu
    have hal : n77_s10_al u ≤ u := by
      rw [n77_s10_al]
      calc Real.log (Real.exp u - 1 + Real.exp (-u)) ≤ Real.log (Real.exp u) :=
            Real.log_le_log (n77_s10_E_pos u)
              (by have := Real.exp_le_one_iff.2 (show -u ≤ 0 by linarith); linarith)
        _ = u := Real.log_exp u
    linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only [h, n77_s10_I2_zero] at this
  linarith

/-- `I₁(u) ≤ u·ln 2` for `u ≥ 0`. -/
lemma n77_s13_I1_le {u : ℝ} (hu : 0 ≤ u) : n77_s10_I1 u ≤ u * Real.log 2 := by
  set h : ℝ → ℝ := fun a ↦ a * Real.log 2 - n77_s10_I1 a
  have hm : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuousOn_id.mul continuousOn_const).sub n77_s10_I1_cont) (fun a ha ↦ ?_)
      fun a ha ↦ ?_ <;> rw [interior_Ici] at ha
    · exact (((hasDerivAt_id a).mul_const (Real.log 2)).sub
        (n77_s10_hasDerivAt_I1 ha)).differentiableAt.differentiableWithinAt
    · have hd : HasDerivAt h (1 * Real.log 2 - Real.log (1 + Real.exp (-a))) a :=
        ((hasDerivAt_id a).mul_const (Real.log 2)).sub (n77_s10_hasDerivAt_I1 ha)
      rw [hd.deriv]
      have ha0 : 0 < a := ha
      have : Real.log (1 + Real.exp (-a)) ≤ Real.log 2 :=
        Real.log_le_log (by positivity)
          (by have := Real.exp_le_one_iff.2 (show -a ≤ 0 by linarith); linarith)
      linarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp only [h, n77_s10_I1_zero] at this
  linarith

/-- The envelope with tail: `uy/2 − I₂(y) ≤ g(u) − max(0, y − (u + 2))/2`. -/
lemma n77_s13_env {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) :
    u * y / 2 - n77_s10_I2 y ≤ n77_s10_g u - max 0 (y - (u + 2)) / 2 := by
  rcases le_total y (u + 2) with h | h
  · rw [max_eq_left (by linarith)]
    have := n77_s10_le_g hu hy
    linarith
  · rw [max_eq_right (by linarith)]
    have h1 := n77_s10_tail hu h
    have h2 := n77_s10_le_g hu (show 0 ≤ u + 2 by linarith)
    linarith

/-- `g(u) ≤ 3u²/8 + (ln 2/2)u` for `u ≥ 0`. -/
lemma n77_s13_g_le {u : ℝ} (hu : 0 ≤ u) :
    n77_s10_g u ≤ 3 / 8 * u ^ 2 + Real.log 2 / 2 * u := by
  have h1 := n77_s10_g_le hu
  have h2 := n77_s13_I1_le hu
  unfold n77_s10_K at h1
  linarith

/-- `|e^{−A}| ≤ e^{1/48}e^{−(π²/12)sin ε/|t|}` for `c ≤ 0`, `|t| ≤ 1`,
`A = π²/(12t) + iπc − t(1/48 + c/2)`. -/
lemma n77_s13_norm_expA (hx0 : x ≠ 0) (hxi : 0 ≤ x.im) {c : ℝ} (hc : c ≤ 0)
    (hρ : 2 * π * ‖x‖ ≤ 1) :
    ‖cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)))‖ ≤
      Real.exp (1 / 48) * Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / (2 * π * ‖x‖)) := by
  have e : -(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) =
      ((-(π ^ 2 / 12) : ℝ) : ℂ) / (-2 * π * I * x) + ((-(π * c) : ℝ) : ℂ) * I +
        z7_t x * ((1 / 48 + c / 2 : ℝ) : ℂ) := by
    simp only [z7_t]; push_cast; ring
  have hre : (z7_t x * ((1 / 48 + c / 2 : ℝ) : ℂ)).re = 2 * π * x.im * (1 / 48 + c / 2) := by
    simp [z7_t]
  rw [e, Complex.exp_add, Complex.exp_add, norm_mul, norm_mul, n77_s13_norm_exp hx0,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, hre, mul_comm (Real.exp (1 / 48))]
  gcongr
  · apply le_of_eq; simp [n77_s11_E, pow_two]; ring
  · have hxn : x.im ≤ ‖x‖ := Complex.im_le_norm x
    have : 0 ≤ 2 * π * x.im := by positivity
    nlinarith [Real.pi_pos]

end MockTheta.N77
