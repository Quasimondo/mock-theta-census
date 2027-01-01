module

public import MockTheta.N77B9Asm
public import MockTheta.N77RM96
public import QSeries.Ball.Dilog
public import MockTheta.Z10P302b
import Mathlib.Tactic

/-!
# v231 Observation M96 (b) at `α ≠ 0`

At `m = 1`, `z = e^{2πiα}`, `|α| < ½` with `Φ* = Re V_α(X*) > 0` (the range of growth,
`|α| < a₀ = 0.1073…`), `𝔏 = (2π/(tβ))^{1/2}e^{V_α(X*)/t}𝔤(y)A` (the leading term of Theorem 241
(a) at `m = 1`, where `𝔤(y)A = 𝔞(X*)`):

`F/𝔏 − 1 = c₁(α)t + O(t²)`, `c₁ = (1 + w)(20w² + 9w + 2)/(12(1 + 2w)³)` (`n77_b9_m96_ratio`).

At `α = 0` (`w = φ⁻¹`) this is `11/60`. For `α ≠ 0` the coefficient is complex; the values
`0.1835, 0.1838, 0.1839` printed in the text at `α = 0.05, 0.09, 0.1` are `|c₁|` (certified here
by ball arithmetic: `n77_b9_c1_005`, `n77_b9_c1_009`, `n77_b9_c1_010`), and the `0.1834`
printed at `α = 0` is `11/60 = 0.18333…` rounded up (`|c₁(0)| = 0.1833`).

The ball certificates locate `w`: for a rational `w₀` with `|w₀² + w₀ − e^{−2πiα}| ≤ η` and
`|1 + w₀| ≥ 1 + μ`, the root with `|w| < 1` has `|w − w₀| ≤ η/μ`
(`(w − w₀)(w + 1 + w₀) = e^{−2πiα} − w₀² − w₀` and `|w + 1 + w₀| > μ`).
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.V190 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10
  QSeries.Analytic QSeries.Ball QSeries.Ball.CBall

/-- At `m = 1`, `𝔤(y)A(0; z) = 𝔞(X*)`. -/
lemma n77_b9_gA {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) (z : ℂ) :
    zf_g 1 1 (cexp (-z10_Xs w / (1 : ℕ))) * zf_Wc 1 1 z (cexp (-z10_Xs w / (1 : ℕ))) 0 =
      z8_a 1 1 0 (z10_Xs w) := by
  obtain ⟨hs0, -, hy3, -, -, -⟩ := z10_Xs_facts hα hw hw1
  rw [← z10_sum_a odd_one IsPrimitiveRoot.one z hs0 (by linarith [Real.pi_pos])]
  simp

/-- **v231 Observation M96 (b)** at `m = 1`: `F/𝔏 − 1 − c₁(w)t = O(t²)` when `Φ* > 0`. -/
theorem n77_b9_m96_ratio {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    (hΦ : 0 < (z10_V α (z10_Xs w)).re) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * α)) (cexp (-(t : ℂ))) /
          ((2 * π / ((t : ℂ) * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
            cexp (z10_V α (z10_Xs w) / t) * z8_a 1 1 0 (z10_Xs w)) -
        1 - n77_b9_c1f w * t‖ ≤ C * t ^ 2 := by
  obtain ⟨C, t₀, ht₀, hA⟩ := n77_b9_asm hα hw hw1
  obtain ⟨-, -, -, h1w, hre2, -⟩ := z10_w_facts hw hw1
  set β := (1 + 2 * w) / (1 + w) with hβd
  have hβ0 : β ≠ 0 := by
    have h1 : 1 + 2 * w ≠ 0 := fun h ↦ by rw [h] at hre2; simp at hre2
    have h2 : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1w; linarith
    exact div_ne_zero h1 h2
  have hπβ : 2 * π / β ≠ 0 := div_ne_zero (by simp [Real.pi_ne_zero]) hβ0
  set G := ‖(2 * π / β) ^ (1 / 2 : ℂ)‖ with hGd
  have hG : 0 < G := by
    rw [hGd, norm_pos_iff, Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hπβ h.1
  set c₀ := z8_a 1 1 0 (z10_Xs w) with hc₀
  have hc0 : 0 < ‖c₀‖ := by rw [hc₀, z8_a]; simp [Complex.exp_ne_zero]
  set Φ := (z10_V α (z10_Xs w)).re with hΦd
  set K := G * ‖c₀‖ with hK
  have hK0 : 0 < K := mul_pos hG hc0
  refine ⟨|C| / K * (1 + 24 / Φ ^ 4), min t₀ 1, lt_min ht₀ one_pos, fun t ht ht0 ↦ ?_⟩
  have ht1 : t ≤ 1 := ht0.trans (min_le_right _ _)
  have h := hA t ht (ht0.trans (min_le_left _ _))
  set F := Fz (cexp (2 * π * I * α)) (cexp (-(t : ℂ)))
  set E := Real.exp (Φ / t) with hEd
  have hE0 : 0 < E := Real.exp_pos _
  have hsq0 : 0 < √t := Real.sqrt_pos.2 ht
  have hsq2 : (2 * π / ((t : ℂ) * β)) ^ (1 / 2 : ℂ) = (√(t⁻¹) : ℂ) *
      (2 * π / β) ^ (1 / 2 : ℂ) := by
    have e2 : 2 * π / ((t : ℂ) * β) = ((t⁻¹ : ℝ) : ℂ) * (2 * π / β) := by
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast; field_simp
    rw [e2, z10_cpow_half_mul (inv_pos.2 ht) hπβ]
  set L := (2 * π / ((t : ℂ) * β)) ^ (1 / 2 : ℂ) * cexp (z10_V α (z10_Xs w) / t) * c₀ with hLd
  have hLn : ‖L‖ = √(t⁻¹) * K * E := by
    rw [hLd, hsq2, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← hGd, Complex.norm_exp, div_ofReal_re, ← hΦd,
      ← hEd, hK]
    ring
  have hL0 : L ≠ 0 := by
    rw [← norm_pos_iff, hLn]
    exact mul_pos (mul_pos (Real.sqrt_pos.2 (inv_pos.2 ht)) hK0) hE0
  have e : F / L - 1 - n77_b9_c1f w * t = (F - L * (1 + n77_b9_c1f w * t)) / L := by
    field_simp; ring
  have hL' : (2 * π / ((t : ℂ) * β)) ^ (1 / 2 : ℂ) * cexp (z10_V α (z10_Xs w) / t) *
      (c₀ * (1 + n77_b9_c1f w * t)) = L * (1 + n77_b9_c1f w * t) := by rw [hLd]; ring
  rw [hL'] at h
  rw [e, norm_div, hLn, div_le_iff₀ (by positivity)]
  have hst : √(t⁻¹) * √t = 1 := by
    rw [← Real.sqrt_mul (inv_pos.2 ht).le, inv_mul_cancel₀ ht.ne', Real.sqrt_one]
  have hexp : 1 / E ≤ 24 / Φ ^ 4 * t ^ 4 := by
    rw [hEd, one_div, ← Real.exp_neg, ← neg_div]
    have := n77_b9_exp_neg_le_four (show 0 < Φ / t by positivity)
    calc Real.exp (-Φ / t) = Real.exp (-(Φ / t)) := by rw [neg_div]
      _ ≤ 24 / (Φ / t) ^ 4 := this
      _ = 24 / Φ ^ 4 * t ^ 4 := by field_simp
  have hts : t ≤ √t := by
    have := Real.sq_sqrt ht.le
    nlinarith [Real.sqrt_nonneg t, Real.sqrt_le_one.mpr ht1]
  have ht4 : t ^ 4 ≤ t * √t := by
    have h3 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
    nlinarith
  have htt : t * √t = t ^ 2 * √(t⁻¹) := by
    have hs2 : √t * √t = t := Real.mul_self_sqrt ht.le
    calc t * √t = t * √t * (√(t⁻¹) * √t) := by rw [hst, mul_one]
      _ = (√t * √t) * t * √(t⁻¹) := by ring
      _ = _ := by rw [hs2]; ring
  have h1E : 1 ≤ 24 / Φ ^ 4 * t ^ 4 * E := by
    have := mul_le_mul_of_nonneg_right hexp hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hC := le_abs_self C
  have hΦ4 : 0 ≤ 24 / Φ ^ 4 := by positivity
  calc ‖F - L * (1 + n77_b9_c1f w * t)‖ ≤ C * (t * √t * E + 1) := h
    _ ≤ |C| * (t * √t * E + 24 / Φ ^ 4 * t ^ 4 * E) := by
        have h0 : 0 ≤ t * √t * E + 1 := by positivity
        calc C * (t * √t * E + 1) ≤ |C| * (t * √t * E + 1) := by gcongr
          _ ≤ _ := by gcongr
    _ ≤ |C| * (t * √t * E + 24 / Φ ^ 4 * (t * √t) * E) := by gcongr
    _ = |C| / K * (1 + 24 / Φ ^ 4) * t ^ 2 * (√(t⁻¹) * K * E) := by
        rw [htt]; field_simp

/-! ### Ball certificates of `c₁` at `α = 0.05, 0.09, 0.1` -/

/-- Location of the root: `|w − w₀| ≤ η/μ`. -/
lemma n77_b9_loc {c w w0 : ℂ} (hw : w ^ 2 + w = c) (hw1 : ‖w‖ < 1) {η μ : ℝ} (hμ : 0 < μ)
    (hr : ‖c - w0 ^ 2 - w0‖ ≤ η) (h1 : 1 + μ ≤ ‖1 + w0‖) : ‖w - w0‖ ≤ η / μ := by
  have e : (w - w0) * (w + 1 + w0) = c - w0 ^ 2 - w0 := by rw [← hw]; ring
  have hv : μ ≤ ‖w + 1 + w0‖ := by
    have := norm_sub_norm_le (1 + w0) (-w)
    rw [norm_neg, sub_neg_eq_add] at this
    have e2 : 1 + w0 + w = w + 1 + w0 := by ring
    rw [e2] at this; linarith
  rw [le_div_iff₀ hμ]
  calc ‖w - w0‖ * μ ≤ ‖w - w0‖ * ‖w + 1 + w0‖ := by gcongr
    _ = ‖c - w0 ^ 2 - w0‖ := by rw [← norm_mul, e]
    _ ≤ η := hr

/-- The ball of `e^{−2πia/b}`. -/
def n77_b9_eB (a b : ℤ) : Option CBall := expB8 (mulI (neg (mul (ofRat (2 * a) b) piB)))

/-- `c₁(w)` on a ball. -/
def n77_b9_c1B (wB : CBall) : Option CBall :=
  let num := mul (add one wB) (add (add (mul (ofRat 20 1) (mul wB wB)) (mul (ofRat 9 1) wB))
    (ofRat 2 1))
  let d := add one (mul (ofRat 2 1) wB)
  (invB (mul (ofRat 12 1) (mul d (mul d d)))).map fun v ↦ mul num v

/-- Both options are `some` and `f` holds. -/
def n77_b9_both (o₁ o₂ : Option CBall) (f : CBall → CBall → Bool) : Bool :=
  match o₁, o₂ with
  | some e, some y => f e y
  | _, _ => false

lemma n77_b9_both_spec {o₁ o₂ : Option CBall} {f : CBall → CBall → Bool}
    (h : n77_b9_both o₁ o₂ f = true) : ∃ e y, o₁ = some e ∧ o₂ = some y ∧ f e y = true := by
  cases o₁ <;> cases o₂ <;> simp_all [n77_b9_both]

/-- The body of the check. -/
def n77_b9_chkb (w0r w0i η qq R p q : ℤ) (e y : CBall) : Bool :=
  absLe (add e (neg (add (mul ⟨w0r, w0i, 0⟩ ⟨w0r, w0i, 0⟩) ⟨w0r, w0i, 0⟩))) η &&
  absGe ⟨S + w0r, w0i, 0⟩ qq &&
  decide (0 < qq - S ∧ η * S ≤ R * (qq - S)) &&
  absLe (add y (neg (add (ofRat p 10000000) (mulI (ofRat q 10000000))))) (S / 10000000 - 4)

/-- The check: the root lies in `⟨w₀, R⟩`, and on that ball `|c₁ − (p + iq)/10⁷| ≤ 10⁻⁷`. -/
def n77_b9_chkc (a b w0r w0i η qq R p q : ℤ) : Bool :=
  n77_b9_both (n77_b9_eB a b) (n77_b9_c1B ⟨w0r, w0i, R⟩) (n77_b9_chkb w0r w0i η qq R p q)

lemma n77_b9_mem_pt (re im : ℤ) : Mem ((re : ℂ) / S + (im : ℂ) / S * I) ⟨re, im, 0⟩ := by
  unfold Mem
  have : (re : ℂ) / S + (im : ℂ) / S * I = (⟨re, im, 0⟩ : CBall).c := by
    apply Complex.ext <;> simp [c]
  rw [this, sub_self, norm_zero]; simp

set_option maxHeartbeats 400000 in
-- unpacking the check
/-- What a successful check gives. -/
theorem n77_b9_chkc_spec {a b w0r w0i η qq R p q : ℤ} (hb : 0 < b)
    (h : n77_b9_chkc a b w0r w0i η qq R p q = true) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * ((a : ℝ) / b : ℝ)))) (hw1 : ‖w‖ < 1) :
    ‖n77_b9_c1f w - ((p : ℂ) / 10000000 + I * ((q : ℂ) / 10000000))‖ ≤ 1 / 10000000 := by
  obtain ⟨e, y, he, hy, h⟩ := n77_b9_both_spec h
  unfold n77_b9_chkb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩ := h
  have hS := S_pos
  set w0 : ℂ := (w0r : ℂ) / S + (w0i : ℂ) / S * I with hw0
  -- the ball of `e^{−2πia/b}`
  have hzm : Mem (I * -((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π))
      (mulI (neg (mul (ofRat (2 * a) b) piB))) :=
    mem_mulI (mem_neg (mem_mul (mem_ofRat _ hb) mem_pi))
  unfold n77_b9_eB at he
  have hem := mem_expB8 hzm he
  have ee : cexp (I * -((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π)) =
      cexp (-(2 * π * I * ((a : ℝ) / b : ℝ))) := by
    have : I * -((((2 * a : ℤ) : ℂ) / (b : ℤ)) * π) = -(2 * π * I * ((a : ℝ) / b : ℝ)) := by
      push_cast; ring
    rw [this]
  rw [ee, ← hw] at hem
  have hr := absLe_spec (mem_add hem (mem_neg (mem_add (mem_mul (n77_b9_mem_pt w0r w0i)
    (n77_b9_mem_pt w0r w0i)) (n77_b9_mem_pt w0r w0i)))) h1
  have hr' : ‖w ^ 2 + w - w0 ^ 2 - w0‖ ≤ (η : ℝ) / S := by
    rw [← hw0] at hr
    convert hr using 2; ring
  have hg := absGe_spec (n77_b9_mem_pt (S + w0r) w0i) h2
  have eg : (((S + w0r : ℤ) : ℂ) / S + (w0i : ℂ) / S * I) = 1 + w0 := by
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [hw0]; push_cast; rw [add_div, div_self hSc]; ring
  rw [eg] at hg
  have hqS : (0 : ℝ) < (qq : ℝ) - S := by exact_mod_cast h3.1
  have hμ : 0 < (qq : ℝ) / S - 1 := by
    rw [div_sub_one hS.ne']; exact div_pos hqS hS
  have hloc := n77_b9_loc rfl hw1 hμ hr' (by linarith)
  have hR : (η : ℝ) / S / ((qq : ℝ) / S - 1) ≤ (R : ℝ) / S := by
    rw [div_sub_one hS.ne', div_div_div_cancel_right₀ hS.ne', div_le_div_iff₀ hqS hS]
    have : ((η * S : ℤ) : ℝ) ≤ ((R * (qq - S) : ℤ) : ℝ) := by exact_mod_cast h3.2
    push_cast at this; linarith
  have hwm : Mem w ⟨w0r, w0i, R⟩ := by
    unfold Mem
    have : (⟨w0r, w0i, R⟩ : CBall).c = w0 := by
      rw [hw0]; apply Complex.ext <;> simp [c]
    rw [this]; exact hloc.trans hR
  -- the ball of `c₁`
  unfold n77_b9_c1B at hy
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hy
  have q20 := mem_ofRat 20 (show (0 : ℤ) < 1 by norm_num)
  have q9 := mem_ofRat 9 (show (0 : ℤ) < 1 by norm_num)
  have q2 := mem_ofRat 2 (show (0 : ℤ) < 1 by norm_num)
  have q12 := mem_ofRat 12 (show (0 : ℤ) < 1 by norm_num)
  have hd := mem_add mem_one (mem_mul q2 hwm)
  have hvm := (mem_invB (mem_mul q12 (mem_mul hd (mem_mul hd hd))) hv).1
  have hnum := mem_mul (mem_add mem_one hwm) (mem_add (mem_add (mem_mul q20 (mem_mul hwm hwm))
    (mem_mul q9 hwm)) q2)
  have hc := mem_mul hnum hvm
  have ec : n77_b9_c1f w = (1 + w) * (((20 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * (w * w) +
      ((9 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * w + ((2 : ℤ) : ℂ) / ((1 : ℤ) : ℂ)) *
      (((12 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * ((1 + ((2 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * w) *
        ((1 + ((2 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * w) *
          (1 + ((2 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * w))))⁻¹ := by
    unfold n77_b9_c1f; push_cast; rw [div_eq_mul_inv]; ring
  rw [← ec] at hc
  have hcen := mem_add (mem_ofRat p (show (0 : ℤ) < 10000000 by norm_num))
    (mem_mulI (mem_ofRat q (show (0 : ℤ) < 10000000 by norm_num)))
  have hfin := absLe_spec (mem_add hc (mem_neg hcen)) h5
  have e1 : ((S / 10000000 - 4 : ℤ) : ℝ) / S ≤ 1 / 10000000 := by
    norm_num [S]
  refine le_trans (le_of_eq ?_) (hfin.trans e1)
  congr 1


lemma n77_b9_chk005 : n77_b9_chkc 1 20 11156854245410268476 (-2579780832860674227) 1048576
    29715792141306393801 2000000 1834135 (-39761) = true := by decide +kernel

lemma n77_b9_chk009 : n77_b9_chkc 9 100 10613508126715121096 (-4595793505623022749) 1048576
    29421413560509836317 2000000 1836155 (-72985) = true := by decide +kernel

lemma n77_b9_chk010 : n77_b9_chkc 1 10 10430065852263246699 (-5088497951853237032) 1048576
    29321714869814729610 2000000 1836915 (-81635) = true := by decide +kernel

/-- `lo < |c| < hi` from `|c − (p_r + ip_i)| ≤ 10⁻⁷`. -/
lemma n77_b9_mod {c : ℂ} {pr pi lo hi : ℝ} (h : ‖c - (pr + I * pi)‖ ≤ 1 / 10000000)
    (hlo : 0 ≤ lo + 1 / 10000000) (h1 : (lo + 1 / 10000000) ^ 2 < pr ^ 2 + pi ^ 2)
    (h2 : pr ^ 2 + pi ^ 2 < (hi - 1 / 10000000) ^ 2) (hhi : 0 ≤ hi - 1 / 10000000) :
    lo < ‖c‖ ∧ ‖c‖ < hi := by
  have hn : ‖(pr : ℂ) + I * pi‖ = √(pr ^ 2 + pi ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
  have ha : lo + 1 / 10000000 < ‖(pr : ℂ) + I * pi‖ := by
    rw [hn]; exact Real.lt_sqrt hlo |>.2 h1
  have hb : ‖(pr : ℂ) + I * pi‖ < hi - 1 / 10000000 := by
    rw [hn]
    rcases hhi.lt_or_eq with hh | hh
    · exact (Real.sqrt_lt' hh).2 h2
    · rw [← hh] at h2; nlinarith [sq_nonneg pr, sq_nonneg pi]
  have t1 := norm_sub_norm_le (pr + I * pi : ℂ) c
  have t2 := norm_sub_norm_le c (pr + I * pi : ℂ)
  rw [norm_sub_rev] at t1
  constructor <;> linarith

/-- **`c₁` at `α = 0.05`**: `c₁ = 0.1834135 − 0.0039761i` (to `10⁻⁷`), `|c₁| = 0.18345…`. -/
theorem n77_b9_c1_005 {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * (0.05 : ℝ))))
    (hw1 : ‖w‖ < 1) :
    ‖n77_b9_c1f w - (0.1834135 - 0.0039761 * I)‖ ≤ 1 / 10000000 ∧
      0.18345 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18346 := by
  have e : (((1 : ℤ) : ℝ) / ((20 : ℤ) : ℝ) : ℝ) = (0.05 : ℝ) := by norm_num
  have h := n77_b9_chkc_spec (by norm_num) n77_b9_chk005 (by rw [e]; exact hw) hw1
  have e2 : ((1834135 : ℤ) : ℂ) / 10000000 + I * (((-39761 : ℤ) : ℂ) / 10000000) =
      0.1834135 - 0.0039761 * I := by push_cast; ring
  rw [e2] at h
  refine ⟨h, n77_b9_mod (pr := 0.1834135) (pi := -0.0039761) ?_ ?_ ?_ ?_ ?_⟩
  · convert h using 3; push_cast; ring
  all_goals norm_num

/-- **`c₁` at `α = 0.09`**: `c₁ = 0.1836155 − 0.0072985i` (to `10⁻⁷`), `|c₁| = 0.18376…`. -/
theorem n77_b9_c1_009 {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * (0.09 : ℝ))))
    (hw1 : ‖w‖ < 1) :
    ‖n77_b9_c1f w - (0.1836155 - 0.0072985 * I)‖ ≤ 1 / 10000000 ∧
      0.18376 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18377 := by
  have e : (((9 : ℤ) : ℝ) / ((100 : ℤ) : ℝ) : ℝ) = (0.09 : ℝ) := by norm_num
  have h := n77_b9_chkc_spec (by norm_num) n77_b9_chk009 (by rw [e]; exact hw) hw1
  have e2 : ((1836155 : ℤ) : ℂ) / 10000000 + I * (((-72985 : ℤ) : ℂ) / 10000000) =
      0.1836155 - 0.0072985 * I := by push_cast; ring
  rw [e2] at h
  refine ⟨h, n77_b9_mod (pr := 0.1836155) (pi := -0.0072985) ?_ ?_ ?_ ?_ ?_⟩
  · convert h using 3; push_cast; ring
  all_goals norm_num

/-- **`c₁` at `α = 0.1`**: `c₁ = 0.1836915 − 0.0081635i` (to `10⁻⁷`), `|c₁| = 0.18387…`. -/
theorem n77_b9_c1_010 {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * (0.1 : ℝ))))
    (hw1 : ‖w‖ < 1) :
    ‖n77_b9_c1f w - (0.1836915 - 0.0081635 * I)‖ ≤ 1 / 10000000 ∧
      0.18387 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18388 := by
  have e : (((1 : ℤ) : ℝ) / ((10 : ℤ) : ℝ) : ℝ) = (0.1 : ℝ) := by norm_num
  have h := n77_b9_chkc_spec (by norm_num) n77_b9_chk010 (by rw [e]; exact hw) hw1
  have e2 : ((1836915 : ℤ) : ℂ) / 10000000 + I * (((-81635 : ℤ) : ℂ) / 10000000) =
      0.1836915 - 0.0081635 * I := by push_cast; ring
  rw [e2] at h
  refine ⟨h, n77_b9_mod (pr := 0.1836915) (pi := -0.0081635) ?_ ?_ ?_ ?_ ?_⟩
  · convert h using 3; push_cast; ring
  all_goals norm_num

/-- At `α = 0` (`w² + w = 1`): `c₁ = 11/60`. -/
lemma n77_b9_c1_zero {w : ℂ} (hw : w ^ 2 + w = 1) : n77_b9_c1f w = 11 / 60 := by
  have h2 : 1 + 2 * w ≠ 0 := by
    intro h
    have : w = -1 / 2 := by linear_combination h / 2
    rw [this] at hw; norm_num at hw
  have hsq : (1 + 2 * w) ^ 2 = 5 := by linear_combination 4 * hw
  unfold n77_b9_c1f
  rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 3 h2))]
  have e : (1 + 2 * w) ^ 3 = 5 * (1 + 2 * w) := by
    rw [pow_succ, hsq]
  rw [e]
  linear_combination (20 * w + 9) * hw

/-- **v231 Observation M96 (b)**: at `m = 1`, `F/𝔏 − 1 = c₁(α)t + O(t²)` with
`c₁ = (1 + w)(20w² + 9w + 2)/(12(1 + 2w)³)`, `𝔏 = (2π/(tβ))^{1/2}e^{V_α(X*)/t}𝔤(y)A` the leading
term of Theorem 241 (a), for every `|α| < a₀` (where `Φ* > 0`); at `α = 0` this is
`n77_rr_m96_b` (`F = ψ₁`, `c₁ = 11/60`, and `c₁(w) = 11/60` at `w² + w = 1`); and
`c₁ = 0.1834135 − 0.0039761i`, `0.1836155 − 0.0072985i`, `0.1836915 − 0.0081635i` (to `10⁻⁷`)
at `α = 0.05, 0.09, 0.1`, with `|c₁| = 0.18345…, 0.18376…, 0.18387…`.

Scope: `F(z; e^{−t}) = Fz z (e^{−t})` with `z = e^{2πiα}`; `w` the root of `w² + w = e^{−2πiα}`
with `|w| < 1`, `X* = z10_Xs w`, `β = (1 + 2w)/(1 + w)`, `a₀ = z10_a0` (only `0 < a₀ < 9/20` is
formalised, so `0.1 < a₀` and hence the expansion at `α = 0.1` rests on the text's
`a₀ = 0.10737`; the values of `c₁` are certified for the formula). Text errors: `c₁` is complex for
`α ≠ 0`, and the printed `0.1835, 0.1838, 0.1839` are `|c₁|` (`Re c₁ = 0.1834, 0.1836, 0.1837`);
the printed `0.1834` at `α = 0` is `11/60 = 0.18333`.
[formalises: v231 Observation M96 (b, with c₁ read as |c₁|, and 0.1834 as 11/60)] -/
theorem n77_b9_obsM96b :
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖N6.n6_c101_psi1 (Real.exp (-t) : ℂ) / (n77_rr_L t : ℂ) - Real.exp (11 * t / 60)‖ ≤
        C * (√t * Real.exp (-(π ^ 2 / (60 * t)))) ∧
      ‖N6.n6_c101_psi1 (Real.exp (-t) : ℂ) / (n77_rr_L t : ℂ) - 1 - 11 / 60 * t‖ ≤
        C * t ^ 2) ∧
    (∀ α : ℝ, |α| < z10_a0 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * α)) (cexp (-(t : ℂ))) /
            ((2 * π / ((1 : ℕ) ^ 2 * (t : ℂ) * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
              cexp (z10_V α (z10_Xs w) / ((1 : ℕ) ^ 2 * t)) *
              (zf_g 1 1 (cexp (-z10_Xs w / (1 : ℕ))) *
                zf_Wc 1 1 (cexp (2 * π * I * α)) (cexp (-z10_Xs w / (1 : ℕ))) 0)) -
          1 - n77_b9_c1f w * t‖ ≤ C * t ^ 2) ∧
    (∀ w : ℂ, w ^ 2 + w = 1 → n77_b9_c1f w = 11 / 60) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (0.05 : ℝ))) → ‖w‖ < 1 →
      ‖n77_b9_c1f w - (0.1834135 - 0.0039761 * I)‖ ≤ 1 / 10000000 ∧
        0.18345 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18346) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (0.09 : ℝ))) → ‖w‖ < 1 →
      ‖n77_b9_c1f w - (0.1836155 - 0.0072985 * I)‖ ≤ 1 / 10000000 ∧
        0.18376 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18377) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (0.1 : ℝ))) → ‖w‖ < 1 →
      ‖n77_b9_c1f w - (0.1836915 - 0.0081635 * I)‖ ≤ 1 / 10000000 ∧
        0.18387 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18388) := by
  refine ⟨n77_rr_m96_b, fun α hα w hw hw1 ↦ ?_, fun w hw ↦ n77_b9_c1_zero hw,
    fun w hw hw1 ↦ n77_b9_c1_005 hw hw1, fun w hw hw1 ↦ n77_b9_c1_009 hw hw1,
    fun w hw hw1 ↦ n77_b9_c1_010 hw hw1⟩
  obtain ⟨h0, h1, -⟩ := z10_a0_spec
  have hα2 : |α| < 1 / 2 := by linarith
  have hΦ : 0 < (z10_V α (z10_Xs w)).re := by
    rw [z10_Phi_eq hα2 hw hw1]; exact (z10_Phi_sign hα2).1.2 hα
  rw [n77_b9_gA hα2 hw hw1]
  simpa using n77_b9_m96_ratio hα2 hw hw1 hΦ

end MockTheta.N77
