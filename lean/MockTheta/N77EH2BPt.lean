module

public import MockTheta.N77EHReal
public import MockTheta.N71EP270s2
public import MockTheta.N71A2P267
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 2: the pointwise bounds (★★)

* `n77_e_hgp2b_PtR`: on the real line, `|𝔦(x + it/2)| ≤ C·t^{−2}·|e^{A₁/τ}|·e^{−g(x)/|τ|}·e^{|x|/2}`
  (the pointwise form of the bound (★) of v189, `n71_a2_integrand_le`, with
  `Re(Φ_i(x)/τ) = Re(A₁/τ) − g(x)/|τ|`);
* `n77_e_hgp2b_PtU`: at points `u` with `Im u ≥ 0` and `|1 − i·e^{i(u + is)}| ≥ 1/4` for
  `0 ≤ s ≤ t/2`, `|𝔦(u + it/2)| ≤ C·t^{−1}·|e^{A₁/τ}|·e^{−g(u)/|τ|}·e^{|u|/2}` (from
  `n71_e_FI_le` and `|Φ_i(u + it/2) − Φ_i(u)| ≤ (t/2)·sup|Φ_i′|`,
  `|Φ_i′(z)| ≤ |z| + (log 4 + π)/2` on the segment).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

open MockTheta.V189

/-- The bound (★★) of step 2 on the real part of `ℭ`: for real `x`,
`|𝔦(x + it/2)| ≤ C·t^{−2}·|e^{A₁/τ}|·e^{−g(x)/|τ|}·e^{|x|/2}` (`0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20`). -/
def n77_e_hPtR : Prop :=
  ∃ C : ℝ, ∀ t σ x : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
    ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖ ≤
      C / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖)) * Real.exp (|x| / 2)

/-- The bound (★★) of step 2 at points `u` with `Im u ≥ 0` where `|1 − i·e^{i(u + is)}| ≥ 1/4`
for `0 ≤ s ≤ t/2` (on `Λ_R ∪ Γ_R`):
`|𝔦(u + it/2)| ≤ C·t^{−1}·|e^{A₁/τ}|·e^{−g(u)/|τ|}·e^{|u|/2}`. -/
def n77_e_hPtU : Prop :=
  ∃ C : ℝ, ∀ t σ : ℝ, ∀ u : ℂ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 → 0 ≤ u.im →
    (∀ s ∈ Icc (0 : ℝ) (t / 2), 1 / 4 ≤ ‖1 - I * cexp (I * (u + (s : ℂ) * I))‖) →
    ‖V211.FI (n71_tau t σ) (u + (t / 2 : ℝ) * I)‖ ≤
      C / t * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ u / ‖n71_tau t σ‖)) * Real.exp (‖u‖ / 2)

/-- `τ = t(1 + iσ)` lies in `𝒮_8` for `t > 0`, `0.35 ≤ σ ≤ 20`. -/
lemma n77_e_hgp2b_tau_sec {t σ : ℝ} (ht : 0 < t) (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    n71_tau t σ ∈ n71_Sec 20 := by
  refine ⟨by simp [n71_tau, ht], ?_⟩
  have h1 : (n71_tau t σ).im = t * σ := by simp [n71_tau]
  have h2 : (n71_tau t σ).re = t := by simp [n71_tau]
  rw [h1, h2, abs_of_nonneg (by nlinarith)]; nlinarith

lemma n77_e_hgp2b_tau_re (t σ : ℝ) : (n71_tau t σ).re = t := by simp [n71_tau]

/-- The pointwise form of `n71_a2_integrand_le` (`c = i`): for real `v`,
`|𝔦(v + it/2)| ≤ (4/t)·e^{1/16 + 3/4 + M²/3}·e^{|v|/2}·e^{Re(Φ_i(v)/τ)}`. -/
lemma n77_e_hgp2b_line_le {Λ t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ Λ) (v : ℝ) :
    ‖V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I)‖ ≤
      4 / t * Real.exp (1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3) * Real.exp (|v| / 2) *
        Real.exp ((PhiI v / n71_tau t σ).re) := by
  set τ : ℂ := n71_tau t σ with hτdef
  set L : ℝ := t / 2 with hLdef
  have hL : 0 < L := by positivity
  have hre : τ.re = t := n77_e_hgp2b_tau_re t σ
  have him : τ.im = t * σ := by simp [τ, n71_tau]
  have hSec : τ ∈ n71_Sec Λ := ⟨by rw [hre]; exact ht, by
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith⟩
  have hnτ : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  set u : ℂ := I * cexp (I * v)
  have hu : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  set w : ℂ := I * cexp (I * (v + (L : ℂ) * I))
  have hwu : w = (Real.exp (-L) : ℂ) * u := by
    simp only [w, u]
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ‖w‖ = Real.exp (-L) := by
    rw [hwu, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hw1 (norm_Q_lt (hre ▸ ht : 0 < τ.re))
  have hprod : (∏' k : ℕ, (1 - w * cexp (-2 * τ) ^ k))⁻¹ = cexp (V210.logPoch w τ) := by
    rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]; rfl
  rw [V211.FI, hprod, n71_a_logPoch_formula hSec hw1, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp]
  set Φv : ℂ := -(v : ℂ) ^ 2 / 2 + V210.Li2 u / 2
  have hΦv : Φv = PhiI v := rfl
  set D : ℂ := (-((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2) / 2 + (V210.Li2 w - V210.Li2 u) / 2
  have hsplit : I * (v + (L : ℂ) * I) / 2 + -(v + (L : ℂ) * I) ^ 2 / (2 * τ) +
      (V210.Li2 w / (2 * τ) - Complex.log (1 - w) / 2 + Rrem w τ) =
      I * (v + (L : ℂ) * I) / 2 + Φv / τ + D / τ - Complex.log (1 - w) / 2 + Rrem w τ := by
    simp only [Φv, D]; field_simp; ring
  rw [hsplit]
  simp only [add_re, sub_re]
  have e1 : (I * (v + (L : ℂ) * I) / 2).re = -L / 2 := by simp
  have e3 : (D / τ).re ≤ |v| / 2 + t / 8 + (3 + Real.log (2 / t)) / 4 := by
    have hD : ‖D‖ ≤ |v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2 := by
      have hq : -((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2 = -(2 * v * L * I) + (L : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      have hq' : ‖-(2 * (v : ℂ) * L * I) + (L : ℂ) ^ 2‖ ≤ 2 * |v| * L + L ^ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_of_pos hL]
      have hli := norm_Li2_sub_le hL (by linarith) hu
      rw [← hwu] at hli
      simp only [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_ofNat, hq]
      linarith
    have hLt : L * (3 + Real.log (1 / L)) / 2 / t = (3 + Real.log (2 / t)) / 4 := by
      simp only [hLdef]; rw [show 1 / (t / 2) = 2 / t by field_simp]; field_simp; ring
    calc (D / τ).re ≤ ‖D / τ‖ := Complex.re_le_norm _
      _ = ‖D‖ / ‖τ‖ := norm_div _ _
      _ ≤ ‖D‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hnτ
      _ ≤ (|v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2) / t := by gcongr
      _ = |v| / 2 + t / 8 + L * (3 + Real.log (1 / L)) / 2 / t := by
          simp only [hLdef]; field_simp; ring
      _ = _ := by rw [hLt]
  have e4 : (-(Complex.log (1 - w) / 2)).re ≤ Real.log (4 / t) / 2 := by
    have h1w : L / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, hwn] at this
      linarith [one_sub_exp_neg_ge hL.le (by linarith : L ≤ 1)]
    have : (-(Complex.log (1 - w) / 2)).re = -Real.log ‖1 - w‖ / 2 := by
      simp [Complex.log_re]; ring
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (L / 2) = -Real.log (4 / t) := by
      rw [← Real.log_inv]; congr 1; simp only [hLdef]; field_simp; norm_num
    linarith
  have e5 : (Rrem w τ).re ≤ n71_a_M Λ ^ 2 / 3 :=
    (Complex.re_le_norm _).trans (n71_a_norm_Rrem_le_const hSec (by rw [hwn, hre]))
  have hlog : Real.log (2 / t) ≤ Real.log (4 / t) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog0 : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have htot : -L / 2 + (Φv / τ).re + (D / τ).re + (-(Complex.log (1 - w) / 2)).re +
      (Rrem w τ).re ≤ Real.log (4 / t) + ((1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3) +
        (|v| / 2 + (Φv / τ).re)) := by
    linarith
  rw [show (-(Complex.log (1 - w) / 2)).re = -(Complex.log (1 - w) / 2).re by simp] at htot
  rw [e1, ← hΦv]
  calc Real.exp _ ≤ Real.exp (Real.log (4 / t) + ((1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3) +
        (|v| / 2 + (Φv / τ).re))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; simp only [Real.exp_add]; ring

/-- `e^{Re(Φ_i(x)/τ)} = |e^{A₁/τ}|·e^{−g(x)/|τ|}` on the real line. -/
lemma n77_e_hgp2b_exp_re_PhiI {t : ℝ} (ht : 0 < t) (σ x : ℝ) :
    Real.exp ((PhiI x / n71_tau t σ).re) =
      ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖)) := by
  rw [← n71_gp_norm_exp_Phi ht σ, Complex.norm_exp, n71_c2_PhiIc_real]

/-- Scope: `τ = t(1 + iσ)`, `𝔦 = V211.FI`, `g = n71_gp_g`, the power `t^{−2}`: the bound (★★) of
step 2 of the proof of Lemma P286 on the real line,
`|𝔦(x + it/2)| ≤ C·t^{−2}·|e^{A₁/τ}|·e^{−g(x)/|τ|}·e^{|x|/2}` for `0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20`. -/
theorem n77_e_hgp2b_PtR : n77_e_hPtR := by
  set E := Real.exp (1 / 16 + 3 / 4 + n71_a_M 20 ^ 2 / 3)
  refine ⟨4 * E, fun t σ x ht ht2 hσ0 hσ1 ↦ ?_⟩
  have hσ : |σ| ≤ 20 := abs_le.2 ⟨by linarith, hσ1⟩
  have h := n77_e_hgp2b_line_le ht ht2 hσ x
  rw [n77_e_hgp2b_exp_re_PhiI ht] at h
  refine h.trans ?_
  have hE : 0 < E := Real.exp_pos _
  have ht1 : 4 * E / t ≤ 4 * E / t ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hA := norm_nonneg (cexp (V211.A1 / n71_tau t σ))
  have hB := Real.exp_pos (-(n71_gp_g σ x / ‖n71_tau t σ‖))
  have hC := Real.exp_pos (|x| / 2)
  calc 4 / t * E * Real.exp (|x| / 2) * (‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖)))
      = 4 * E / t * (‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖)) * Real.exp (|x| / 2)) := by ring
    _ ≤ 4 * E / t ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖)) * Real.exp (|x| / 2)) := by gcongr
    _ = _ := by ring

/-! ### The bound (★★) off the real line -/

/-- `|log w| ≤ log 4 + π` for `1/4 ≤ |w| ≤ 2`. -/
lemma n77_e_hgp2b_norm_log_le {w : ℂ} (h1 : 1 / 4 ≤ ‖w‖) (h2 : ‖w‖ ≤ 2) :
    ‖Complex.log w‖ ≤ Real.log 4 + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have ha := Complex.abs_arg_le_pi w
  have hw0 : 0 < ‖w‖ := by linarith
  have hl1 : Real.log (1 / 4) ≤ Real.log ‖w‖ := Real.log_le_log (by norm_num) h1
  have hl2 : Real.log ‖w‖ ≤ Real.log 4 := Real.log_le_log hw0 (by linarith)
  have hl3 : Real.log (1 / 4) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  have : |Real.log ‖w‖| ≤ Real.log 4 := abs_le.2 ⟨by linarith, hl2⟩
  linarith

/-- On `Im z ≥ 0` with `|1 − i·e^{iz}| ≥ 1/4`: `1 − i·e^{iz}` lies in the slit plane and
`|Φ_i′(z)| ≤ |z| + (log 4 + π)/2`. -/
lemma n77_e_hgp2b_PhiI_deriv_le {z : ℂ} (hz : 0 ≤ z.im) (h4 : 1 / 4 ≤ ‖1 - I * cexp (I * z)‖) :
    I * cexp (I * z) ∈ Uslit ∧ ‖PhiI' z‖ ≤ ‖z‖ + (Real.log 4 + π) / 2 := by
  have hn : ‖I * cexp (I * z)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    rw [Real.exp_le_one_iff]; linarith
  have h2 : ‖1 - I * cexp (I * z)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  refine ⟨?_, ?_⟩
  · change 1 - I * cexp (I * z) ∈ slitPlane
    rw [Complex.mem_slitPlane_iff]
    have hre : 0 ≤ (1 - I * cexp (I * z)).re := by
      have := Complex.re_le_norm (I * cexp (I * z))
      rw [sub_re, one_re]; linarith
    rcases hre.lt_or_eq with h | h
    · exact Or.inl h
    · right; intro hi
      have h0 : 1 - I * cexp (I * z) = 0 := Complex.ext (by rw [← h]; simp) (by simp [hi])
      rw [h0, norm_zero] at h4; norm_num at h4
  · rw [PhiI']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have := n77_e_hgp2b_norm_log_le h4 h2
    linarith

/-- `|Φ_i(u + is) − Φ_i(u)| ≤ s·(|u| + s + (log 4 + π)/2)` along a vertical segment
`[u, u + is]` in `Im ≥ 0` on which `|1 − i·e^{iz}| ≥ 1/4`. -/
lemma n77_e_hgp2b_PhiIc_vert {u : ℂ} {s : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u.im)
    (h4 : ∀ r ∈ Icc (0 : ℝ) s, 1 / 4 ≤ ‖1 - I * cexp (I * (u + (r : ℂ) * I))‖) :
    ‖PhiIc (u + (s : ℂ) * I) - PhiIc u‖ ≤ (‖u‖ + s + (Real.log 4 + π) / 2) * s := by
  set h : ℝ → ℂ := fun r ↦ PhiIc (u + (r : ℂ) * I)
  have him : ∀ r ∈ Icc (0 : ℝ) s, 0 ≤ (u + (r : ℂ) * I).im := fun r hr ↦ by
    simp; linarith [hr.1]
  have hd : ∀ r ∈ Icc (0 : ℝ) s,
      HasDerivWithinAt h (PhiI' (u + (r : ℂ) * I) * I) (Icc 0 s) r := by
    intro r hr
    have hU := (n77_e_hgp2b_PhiI_deriv_le (him r hr) (h4 r hr)).1
    have hin : HasDerivAt (fun x : ℝ ↦ u + (x : ℂ) * I) I r := by
      have := (((hasDerivAt_id r).ofReal_comp).mul_const I).const_add u
      simpa using this
    exact ((hasDerivAt_PhiIc hU).comp r hin).hasDerivWithinAt
  have hb : ∀ r ∈ Ico (0 : ℝ) s,
      ‖PhiI' (u + (r : ℂ) * I) * I‖ ≤ ‖u‖ + s + (Real.log 4 + π) / 2 := by
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) s := Ico_subset_Icc_self hr
    have h1 := (n77_e_hgp2b_PhiI_deriv_le (him r hr') (h4 r hr')).2
    rw [norm_mul, Complex.norm_I, mul_one]
    have h2 : ‖u + (r : ℂ) * I‖ ≤ ‖u‖ + s := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1]
      linarith [hr.2]
    linarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb s ⟨hs, le_rfl⟩
  simpa [h] using this

/-- Scope: `τ = t(1 + iσ)`, `𝔦 = V211.FI`, `g = n71_gp_g`: the bound (★★) of step 2 of the
proof of Lemma P286 at points `u` with `Im u ≥ 0` and `|1 − i·e^{i(u + is)}| ≥ 1/4` for
`0 ≤ s ≤ t/2`: `|𝔦(u + it/2)| ≤ C·t^{−1}·|e^{A₁/τ}|·e^{−g(u)/|τ|}·e^{|u|/2}`. -/
theorem n77_e_hgp2b_PtU : n77_e_hPtU := by
  set K : ℝ := 1 / 4 + (Real.log 4 + π) / 2
  refine ⟨2 * Real.exp ((1 + 20 ^ 2) / 3) * Real.exp (K / 2),
    fun t σ u ht ht2 hσ0 hσ1 hu h4 ↦ ?_⟩
  set τ := n71_tau t σ with hτdef
  have hsec := n77_e_hgp2b_tau_sec ht hσ0 hσ1
  have hre : τ.re = t := n77_e_hgp2b_tau_re t σ
  set u1 : ℂ := u + (t / 2 : ℝ) * I
  have hu1 : u1.im = u.im + t / 2 := by simp [u1]
  have hF := n71_e_FI_le hsec (by rw [hre]; linarith) (u := u1) (by rw [hre, hu1]; linarith)
  rw [hre] at hF
  have hΔ := n77_e_hgp2b_PhiIc_vert (s := t / 2) (by linarith) hu h4
  have hnτ : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  have hτ0 : 0 < ‖τ‖ := by linarith
  -- the shift of `Φ_i`
  have hshift : ‖cexp (PhiIc u1 / τ)‖ ≤ ‖cexp (PhiIc u / τ)‖ * Real.exp (‖u‖ / 2 + K / 2) := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e : PhiIc u1 / τ = PhiIc u / τ + (PhiIc u1 - PhiIc u) / τ := by ring
    rw [e, add_re]
    have h1 : ((PhiIc u1 - PhiIc u) / τ).re ≤ ‖PhiIc u1 - PhiIc u‖ / t := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) ht hnτ
    have h2 : ‖PhiIc u1 - PhiIc u‖ / t ≤ ‖u‖ / 2 + K / 2 := by
      rw [div_le_iff₀ ht]
      have : ‖PhiIc u1 - PhiIc u‖ ≤ (‖u‖ + t / 2 + (Real.log 4 + π) / 2) * (t / 2) := hΔ
      simp only [K]; nlinarith
    linarith
  rw [n71_gp_norm_exp_Phi ht σ u] at hshift
  have hsq : (√t)⁻¹ ≤ 1 / t := by
    rw [inv_eq_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) ht
    calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
      _ ≤ √t * 1 := by
          gcongr; rw [Real.sqrt_le_one]; linarith
      _ = √t := mul_one _
  have hexp : Real.exp (-(u1.im / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hu1]; linarith)
  refine hF.trans ?_
  have hA := norm_nonneg (cexp (V211.A1 / τ))
  have hE1 := Real.exp_pos ((1 + 20 ^ 2) / 3)
  have hE2 := Real.exp_pos (-(u1.im / 2))
  have hN := norm_nonneg (cexp (PhiIc u1 / τ))
  have hs0 : 0 ≤ (√t)⁻¹ := by positivity
  calc 2 * Real.exp ((1 + 20 ^ 2) / 3) * (√t)⁻¹ * Real.exp (-(u1.im / 2)) *
        ‖cexp (PhiIc u1 / τ)‖
      ≤ 2 * Real.exp ((1 + 20 ^ 2) / 3) * (1 / t) * 1 *
        (‖cexp (V211.A1 / τ)‖ * Real.exp (-(n71_gp_g σ u / ‖τ‖)) *
          Real.exp (‖u‖ / 2 + K / 2)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

end MockTheta.N77
