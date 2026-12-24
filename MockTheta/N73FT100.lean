module

public import MockTheta.N54YThmY
public import QSeries.Analytic.QPochhammerJoint
import Mathlib.Tactic

/-!
# v96 Theorem 100: the law of the member `y = q` above the axis

Notation of v34, v35 (`MockTheta.N54YThmY`): `Im x > 0`, `b = √x`, `q = e(x)`, `p = e^{−πi/x}`,
`w̃ = e^{2πic₀/x}`, `T = e^{πi(2a−1)/x}`, `𝔉(z, y; q) = n37_F z y q`, `𝒢(z; q) = 𝔉(z, q; q)`.
Theorem Y′ of v35 at `k = 0` and the pole `c₀ = ½` of `ν` (where `y = q`), as a limit
(`n54_y_thmYp_onP`), gives the value `𝒢(z; q)` as `ν₀·ℬ₀′(½) + …`:

* `n73f_F_step`: `𝔉(Z, Y; r) = 1 + (1 − Y)·Zr·𝔉(Zr, Yr; r)`;
* `n73f_nu_lim`: `(c − ½)·ν(c) → ν₀` as `c → ½` (the simple pole of `ν`);
* `n73f_half_notSigma`: `κ = (x + 1)/2 ∉ Σ(x)`, so admissible lines at `c₀ = ½` exist;
* `n73f_theorem100`: **Theorem 100** of v96.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N21 MockTheta.N33 MockTheta.N34 MockTheta.N37 MockTheta.N54
  QSeries.Analytic QSeries.Modular

variable {x : ℂ}

/-- `𝔉(Z, Y; r) = 1 + (1 − Y)·Zr·𝔉(Zr, Yr; r)`. -/
lemma n73f_F_step {r : ℂ} (hr : ‖r‖ < 1) (Z Y : ℂ) :
    n37_F Z Y r = 1 + (1 - Y) * (Z * r) * n37_F (Z * r) (Y * r) r := by
  have hs : Summable fun n : ℕ ↦ Z ^ n * r ^ (n * (n + 1) / 2) * (Y; r)_n :=
    (n37_F_summable hr Z Y).of_norm
  unfold n37_F
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, Nat.zero_mul, Nat.zero_div, qPochhammer, Finset.range_zero,
    Finset.prod_empty, mul_one]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have e : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ two_pos]
  have hp : ∏ i ∈ Finset.range n, (1 - Y * r ^ (i + 1)) =
      ∏ i ∈ Finset.range n, (1 - Y * r * r ^ i) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [e, Finset.prod_range_succ', hp]
  generalize n * (n + 1) / 2 = A
  ring

/-- `Y(c) = w̃(c)·p`, the second argument of `𝔉` in Theorem Y′. -/
def n73f_Yc (x c : ℂ) : ℂ := n37_wt x c * n21_p x

lemma n73f_Yc_eq (x c : ℂ) : n73f_Yc x c = cexp (2 * π * I * (c - 1 / 2) / x) := by
  unfold n73f_Yc n37_wt n21_p qOf
  rw [← Complex.exp_add]; congr 1; ring

lemma n73f_Yc_half (x : ℂ) : n73f_Yc x (1 / 2) = 1 := by
  rw [n73f_Yc_eq]; simp

lemma n73f_Yc_hasDeriv (x c : ℂ) :
    HasDerivAt (n73f_Yc x) (n73f_Yc x c * (2 * π * I / x)) c := by
  have e : n73f_Yc x = fun c ↦ cexp (2 * π * I * (c - 1 / 2) / x) := funext (n73f_Yc_eq x)
  have h : HasDerivAt (fun c : ℂ ↦ 2 * π * I * (c - 1 / 2) / x) (2 * π * I / x) c := by
    have := (((hasDerivAt_id c).sub_const (1 / 2 : ℂ)).const_mul (2 * π * I)).div_const x
    convert this using 1 <;> first | rfl | ring
  rw [e]
  exact h.cexp

lemma n73f_p_sq (x : ℂ) : n21_p x ^ 2 = z9_Qt x := by
  unfold n21_p qOf z9_Qt
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73f_aD (hx : 0 < x.im) (c : ℂ) : z9_aD x (n34_l_s x c 0) = n73f_Yc x c := by
  have hb := z9_b_ne_zero hx
  have hm : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  unfold z9_aD n34_l_s
  rw [n73f_Yc_eq, show -cexp (-(π * I / x)) = cexp (-(π * I)) * cexp (-(π * I / x)) by
    rw [hm]; ring, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma n73f_aN (hx : 0 < x.im) (c : ℂ) : z9_aN x (n34_l_s x c 0) = n34_l_yv x c := by
  have hx0 := z9_ne_zero hx
  have hb2 : z9_b x * z9_b x = x := by rw [← sq]; exact z9_b_sq hx
  have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  unfold z9_aN n34_l_s n34_l_yv z9_Q
  rw [neg_mul, neg_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (2 * π * (I * (0 + 1 / 2) + I * c / x)) * hb2 + (2 * π * I * c) * hxi

/-- `ν₀ = −(b/2π)·(q;q)∞·e^{−πia + πi/(4x) − πia/x}/(q^{1/8}·(p²;p²)∞)`. -/
def n73f_nu0 (x a : ℂ) : ℂ :=
  -(z9_b x / (2 * π)) * qPochhammerInf (z9_Q x) (z9_Q x) *
    cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x) /
    (cexp (2 * π * I * x / 8) * qPochhammerInf (n21_p x ^ 2) (n21_p x ^ 2))

lemma n73f_poch_self_ne {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInf q q ≠ 0 := by
  refine qPochhammerInf_ne_zero q hq fun i h ↦ ?_
  have : ‖q * q ^ i‖ < 1 := by
    rw [← pow_succ']; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n73f_nu0_ne (hx : 0 < x.im) (a : ℂ) : n73f_nu0 x a ≠ 0 := by
  have hb := z9_b_ne_zero hx
  have h1 := n73f_poch_self_ne (z9_norm_Q_lt_one hx)
  have h2 := n73f_poch_self_ne (q := n21_p x ^ 2) (by rw [n73f_p_sq]; exact z9_norm_Qt_lt_one hx)
  unfold n73f_nu0
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [div_ne_zero_iff, mul_ne_zero_iff, neg_ne_zero, Complex.exp_ne_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, this, hb, h1, h2, and_self]

/-- **The simple pole of `ν` at `c₀ = ½`**: `(c − ½)·ν(c) → ν₀`. -/
lemma n73f_nu_lim (hx : 0 < x.im) (a : ℂ) :
    Tendsto (fun c ↦ n34_l_nu x a c * (c - 1 / 2)) (𝓝[≠] (1 / 2)) (𝓝 (n73f_nu0 x a)) := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set Qt := z9_Qt x
  -- the factor `(Y·Q̃; Q̃)∞`
  set R : ℂ → ℂ := fun c ↦ qPochhammerInf (n73f_Yc x c * Qt) Qt
  have hYcont : Continuous (n73f_Yc x) := by
    rw [show n73f_Yc x = _ from funext (n73f_Yc_eq x)]; fun_prop
  have hRc : ContinuousAt R (1 / 2) :=
    continuousAt_qPochhammerInf_comp (hYcont.continuousAt.mul continuousAt_const)
      continuousAt_const hQt
  have hR0 : R (1 / 2) = qPochhammerInf Qt Qt := by simp only [R, n73f_Yc_half, one_mul]
  have hRne : R (1 / 2) ≠ 0 := hR0 ▸ n73f_poch_self_ne hQt
  have hRev : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), R c ≠ 0 := hRc.eventually_ne hRne
  -- `1 − Y(c) ≠ 0` for `0 < |c − ½| < |x|`
  have hYev : ∀ᶠ c in 𝓝[≠] (1 / 2 : ℂ), 1 - n73f_Yc x c ≠ 0 := by
    have hball : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), ‖c - 1 / 2‖ < ‖x‖ := by
      have := Metric.ball_mem_nhds (1 / 2 : ℂ) (norm_pos_iff.2 hx0)
      filter_upwards [this] with c hc using by rwa [Metric.mem_ball, dist_eq_norm] at hc
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with c hc hne h
    rw [sub_eq_zero, n73f_Yc_eq, eq_comm, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hc : c - 1 / 2 = n * x := by
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      field_simp at hn
      linear_combination hn / 2
    rcases eq_or_ne n 0 with rfl | hn0
    · apply hne; rw [Set.mem_singleton_iff]; simpa [sub_eq_zero] using hc
    · have : ‖x‖ ≤ ‖c - 1 / 2‖ := by
        rw [hc, norm_mul]
        have : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
          rw [norm_intCast]; exact_mod_cast Int.one_le_abs hn0
        nlinarith [norm_nonneg x]
      linarith
  -- the slope of `1 − Y`
  have hg : HasDerivAt (fun c ↦ 1 - n73f_Yc x c) (-(n73f_Yc x (1 / 2) * (2 * π * I / x)))
      (1 / 2) := (n73f_Yc_hasDeriv x (1 / 2)).const_sub 1
  rw [n73f_Yc_half, one_mul] at hg
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hg).inv₀
    (neg_ne_zero.2 (div_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero]) hx0))
  -- the numerator
  have hN : ContinuousAt (fun c ↦ qPochhammerInf (n34_l_yv x c) (z9_Q x)) (1 / 2) :=
    continuousAt_qPochhammerInf_comp (by unfold n34_l_yv; fun_prop) continuousAt_const hQ
  have hyv : n34_l_yv x (1 / 2) = z9_Q x := by
    unfold n34_l_yv
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]; ring
  set E : ℂ → ℂ := fun c ↦ I * cexp (-(π * I * a)) *
    cexp (π * I * c ^ 2 / x - 2 * π * I * a * c / x) / (z9_b x * cexp (2 * π * I * x / 8))
  have hE : Continuous E := by simp only [E]; fun_prop
  have hlim := (((hN.tendsto.mono_left nhdsWithin_le_nhds).mul
    (hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).div
      (hRc.tendsto.mono_left nhdsWithin_le_nhds) hRne).mul hsl
  rw [hyv, hR0] at hlim
  have hval : qPochhammerInf (z9_Q x) (z9_Q x) * E (1 / 2) / qPochhammerInf Qt Qt *
      (-(2 * π * I / x))⁻¹ = n73f_nu0 x a := by
    have hb2 : z9_b x * z9_b x = x := by rw [← sq]; exact z9_b_sq hx
    have hexp : cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x)
        = cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [E, n73f_nu0, n73f_p_sq]
    rw [show I * cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x)
      = I * (cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x))
      by ring, hexp, show (2 * π * I / x) = 2 * π * I / (z9_b x * z9_b x) by rw [hb2]]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have := n73f_poch_self_ne hQt
    rw [show z9_Qt x = Qt from rfl]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hYev, nhdsWithin_le_nhds hRev, self_mem_nhdsWithin] with c h1 h2 hne
  have hD : z9_D x (n34_l_s x c 0) = (1 - n73f_Yc x c) * R c := by
    unfold z9_D; rw [n73f_aD hx, qPochhammerInf_eq_one_sub_mul _ hQt]
  have hN' : z9_N x (n34_l_s x c 0) = qPochhammerInf (n34_l_yv x c) (z9_Q x) := by
    unfold z9_N; rw [n73f_aN hx]
  have hc : c - 1 / 2 ≠ 0 := sub_ne_zero.2 hne
  have hDne : z9_D x (n34_l_s x c 0) ≠ 0 := hD ▸ mul_ne_zero h1 h2
  rw [slope_def_field]
  simp only [n73f_Yc_half, sub_self, sub_zero]
  simp only [Pi.div_apply, n34_l_nu, n34_l_Phi_eq hx hDne, z9_Phi, hD, hN', E]
  field_simp

lemma n73f_yv_half (x : ℂ) : n34_l_yv x (1 / 2) = z9_Q x := by
  unfold n34_l_yv
  rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]; ring

/-- `κ = (x + 1)/2 ∉ Σ(x)`: admissible lines for the strip `0` at `c₀ = ½` exist. -/
lemma n73f_half_adm (hx : 0 < x.im) : ∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ := by
  refine (n34_l_lemmaL_i hx (1 / 2) 0).2 ?_
  rintro ⟨α, β, γ, hα, hβ, hγ, h⟩
  obtain ⟨hu, hv⟩ := z9_b_re_im_pos hx
  have hb2 := z9_b_sq hx
  set b := z9_b x
  rw [← hb2] at h
  push_cast at h
  have h' : (1 + β : ℂ) + (1 + γ) * b ^ 2 = α * (I * b) := by linear_combination h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [sq, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re,
    one_im] at hre him
  set u := b.re
  set v := b.im
  have hα' : α = 2 * v * (1 + γ) := by
    have : u * (α - 2 * v * (1 + γ)) = 0 := by linear_combination -him
    have := (mul_eq_zero.1 this).resolve_left hu.ne'
    linarith
  subst hα'
  nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg hγ (sq_nonneg u), mul_nonneg hγ (sq_nonneg v)]

/-- `ℬ₀(c₀) = J₀((a − c₀)/b) − w̃·I((a − c₀ − 1)/b) + w̃pT·I((a − c₀)/b)` (Theorem 100 of v96). -/
def n73f_B0 (x : ℂ) (δ h₀ : ℝ) (a c : ℂ) : ℂ :=
  n33_m_Jup x c δ h₀ ((a - c) / z9_b x) - n37_wt x c * n21_I x δ ((a - c - 1) / z9_b x) +
    n37_wt x c * n21_p x * n37_T x a * n21_I x δ ((a - c) / z9_b x)

/-- The remainder: `B(c₀) = ℬ₀(c₀) + (1 − w̃p)·H(c₀)`. -/
def n73f_H (x : ℂ) (δ : ℝ) (a c : ℂ) : ℂ :=
  -(n37_wt x c * n21_I x δ ((a - c - 1) / z9_b x)) * (-n37_T x a * n21_p x ^ 2) *
      n37_F (-(n21_p x ^ 2 * n37_T x a)) (n73f_Yc x c * n21_p x ^ 2) (n21_p x ^ 2) +
    n37_wt x c * n21_p x * n37_T x a * n21_I x δ ((a - c) / z9_b x) *
      (-(n21_p x ^ 2 * n37_T x a) * n21_p x ^ 2) *
      n37_F (-(n21_p x ^ 4 * n37_T x a)) (n73f_Yc x c * n21_p x ^ 2) (n21_p x ^ 2)

lemma n73f_p2_lt (hx : 0 < x.im) : ‖n21_p x ^ 2‖ < 1 := by
  rw [n73f_p_sq]; exact z9_norm_Qt_lt_one hx

lemma n73f_Ybr_eq (hx : 0 < x.im) (δ h₀ : ℝ) (a c : ℂ) :
    n54_y_Ybr x δ h₀ a c = n73f_B0 x δ h₀ a c + (1 - n73f_Yc x c) * n73f_H x δ a c := by
  have hp2 := n73f_p2_lt hx
  unfold n54_y_Ybr n73f_B0 n73f_H
  rw [n73f_F_step hp2 (-(n37_T x a)), n73f_F_step hp2 (-(n21_p x ^ 2 * n37_T x a)),
    show -n37_T x a * n21_p x ^ 2 = -(n21_p x ^ 2 * n37_T x a) by ring,
    show -(n21_p x ^ 2 * n37_T x a) * n21_p x ^ 2 = -(n21_p x ^ 4 * n37_T x a) by ring]
  simp only [n73f_Yc]
  ring

/-- **v96 Theorem 100** (the law of the member `y = q` above the axis). Let `Im x > 0`, `a ∈ ℂ`,
`z = e^{2πia}`, `T = e^{πi(2a−1)/x}`, and
`ℬ₀(c₀) = J₀((a − c₀)/b; w̃) − w̃·I((a − c₀ − 1)/b) + w̃·p·T·I((a − c₀)/b)`,
`ν₀ = −(b/2π)·(q;q)∞·e^{−πia + πi/(4x) − πia/x}/(q^{1/8}·(p²;p²)∞)`. Then `ℬ₀` is holomorphic near
`c₀ = ½`, `ℬ₀(½) = 0`, and with `a₁ = a − ½`
`𝒢(z; q) = ν₀·{ℬ₀′(½) + (2πi/x)·[−pT·I((a₁−1)/b)·𝒢(−p²T; p²) + p⁴T²·I(a₁/b)·𝒢(−p⁴T; p²)]}`.

Scope: `J₀` is the kernel integral `n33_m_Jup x c₀ δ h₀` on any line `(δ, h₀)` admissible for the
strip `0` at `c₀ = ½` (such lines exist, first clause; `J₀` near `½` on the same line), `I` is
`n21_I x δ`, `𝒢(Z; r) = 𝔉(Z, r; r)` (`n37_F Z r r`), `p = e^{−πi/x}`, `q^{1/8} = e^{2πix/8}`;
holomorphy as differentiability at every point of a neighbourhood of `½`.
[formalises: v96 Theorem 100] -/
theorem n73f_theorem100 (hx : 0 < x.im) (a : ℂ) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      (∀ᶠ c in 𝓝 (1 / 2 : ℂ), DifferentiableAt ℂ (n73f_B0 x δ h₀ a) c) ∧
      n73f_B0 x δ h₀ a (1 / 2) = 0 ∧
      n37_F (cexp (2 * π * I * a)) (z9_Q x) (z9_Q x) = n73f_nu0 x a *
        (deriv (n73f_B0 x δ h₀ a) (1 / 2) + 2 * π * I / x *
          (-(n21_p x * n37_T x a * n21_I x δ ((a - 1 / 2 - 1) / z9_b x) *
              n37_F (-(n21_p x ^ 2 * n37_T x a)) (n21_p x ^ 2) (n21_p x ^ 2)) +
            n21_p x ^ 4 * n37_T x a ^ 2 * n21_I x δ ((a - 1 / 2) / z9_b x) *
              n37_F (-(n21_p x ^ 4 * n37_T x a)) (n21_p x ^ 2) (n21_p x ^ 2))) := by
  refine ⟨n73f_half_adm hx, fun δ h₀ hadm ↦ ?_⟩
  have hx0 := z9_ne_zero hx
  have hI := n37_I_diff hx hadm.1 (n54_y_delta_lt hx hadm)
  have hp2 := n73f_p2_lt hx
  have hwt : Differentiable ℂ fun c ↦ n37_wt x c := by unfold n37_wt; fun_prop
  have hI0 : ∀ c, DifferentiableAt ℂ (fun c ↦ n21_I x δ ((a - c) / z9_b x)) c :=
    fun c ↦ (hI _).comp c (by fun_prop)
  have hI1 : ∀ c, DifferentiableAt ℂ (fun c ↦ n21_I x δ ((a - c - 1) / z9_b x)) c :=
    fun c ↦ (hI _).comp c (by fun_prop)
  have hB0 : ∀ c, n34_l_adm x c 0 δ h₀ → DifferentiableAt ℂ (n73f_B0 x δ h₀ a) c := by
    intro c hc
    have hJ : DifferentiableAt ℂ (fun c ↦ n33_m_Jup x c δ h₀ ((a - c) / z9_b x)) c :=
      (n34_mc_JA_diff hx (p := (a, c)) hc).comp c (f := fun c ↦ (a, c)) (by fun_prop)
    exact (hJ.sub ((hwt c).mul (hI1 c))).add ((((hwt c).mul_const _).mul_const _).mul (hI0 c))
  have hadmEv : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), n34_l_adm x c 0 δ h₀ :=
    (n34_l_g_adm_isOpen x 0 δ h₀).mem_nhds hadm
  have hY : Differentiable ℂ (n73f_Yc x) := fun c ↦ (n73f_Yc_hasDeriv x c).differentiableAt
  have hF : ∀ Z, Differentiable ℂ fun c ↦ n37_F Z (n73f_Yc x c * n21_p x ^ 2) (n21_p x ^ 2) :=
    fun Z ↦ (n37_F_diff hp2 Z).comp (hY.mul_const _)
  have hH : DifferentiableAt ℂ (n73f_H x δ a) (1 / 2) :=
    ((((hwt _).mul (hI1 _)).neg.mul_const _).mul (hF _ _)).add
      (((((((hwt _).mul_const _).mul_const _).mul (hI0 _))).mul_const _).mul (hF _ _))
  have hdec : n54_y_Ybr x δ h₀ a =
      n73f_B0 x δ h₀ a + (fun c ↦ 1 - n73f_Yc x c) * n73f_H x δ a :=
    funext fun c ↦ by simp only [Pi.add_apply, Pi.mul_apply]; exact n73f_Ybr_eq hx δ h₀ a c
  have hg : HasDerivAt (fun c ↦ 1 - n73f_Yc x c) (-(n73f_Yc x (1 / 2) * (2 * π * I / x)))
      (1 / 2) := (n73f_Yc_hasDeriv x (1 / 2)).const_sub 1
  rw [n73f_Yc_half, one_mul] at hg
  have hD := (hB0 _ hadm).hasDerivAt.add (hg.mul hH.hasDerivAt)
  rw [← hdec, n73f_Yc_half, sub_self, zero_mul, add_zero] at hD
  set Yd := deriv (n73f_B0 x δ h₀ a) (1 / 2) + -(2 * π * I / x) * n73f_H x δ a (1 / 2)
  set F0 := n37_F (cexp (2 * π * I * a)) (z9_Q x) (z9_Q x)
  have hlimF : Tendsto (fun c ↦ n34_l_nu x a c * n54_y_Ybr x δ h₀ a c) (𝓝[≠] (1 / 2))
      (𝓝 F0) := by
    have h := n54_y_thmYp_onP hx (a := a) hadm ⟨0, 0, by push_cast; ring⟩
      (fun m h1 h2 ↦ absurd h2 (not_lt.2 h1))
    rwa [(n54_y_tail hx a (1 / 2) 0).2, n34_mc_tsum_zero, sub_zero, n73f_yv_half] at h
  have hν := n73f_nu_lim hx a
  have hz : Tendsto (fun c : ℂ ↦ c - 1 / 2) (𝓝[≠] (1 / 2)) (𝓝 0) := by
    have h : Tendsto (fun c : ℂ ↦ c - 1 / 2) (𝓝 (1 / 2)) (𝓝 ((1 / 2 : ℂ) - 1 / 2)) :=
      (continuous_sub_right _).tendsto _
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h0 : n54_y_Ybr x δ h₀ a (1 / 2) = 0 := by
    have t1 := hν.mul (hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have t2 := hlimF.mul hz
    have := tendsto_nhds_unique t1 (t2.congr fun c ↦ by ring)
    rw [mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (n73f_nu0_ne hx a)
  have hsl := hasDerivAt_iff_tendsto_slope.1 hD
  have heq : F0 = n73f_nu0 x a * Yd := by
    refine tendsto_nhds_unique hlimF ((hν.mul hsl).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with c hne
    have hc : c * 2 - 1 ≠ 0 := fun h ↦ hne (by
      rw [Set.mem_singleton_iff]; linear_combination h / 2)
    rw [slope_def_field, h0, sub_zero]
    field_simp
  have hB00 : n73f_B0 x δ h₀ a (1 / 2) = 0 := by
    rw [← h0, n73f_Ybr_eq hx, n73f_Yc_half, sub_self, zero_mul, add_zero]
  refine ⟨hadmEv.mono hB0, hB00, ?_⟩
  rw [heq]
  congr 1
  have hwp : n37_wt x (1 / 2) * n21_p x = 1 := n73f_Yc_half x
  simp only [Yd, n73f_H, n73f_Yc_half, one_mul]
  linear_combination (-(2 * π * I / x)) * (n37_T x a * n21_p x *
    n21_I x δ ((a - 1 / 2 - 1) / z9_b x) *
      n37_F (-(n21_p x ^ 2 * n37_T x a)) (n21_p x ^ 2) (n21_p x ^ 2) -
    n21_p x ^ 4 * n37_T x a ^ 2 * n21_I x δ ((a - 1 / 2) / z9_b x) *
      n37_F (-(n21_p x ^ 4 * n37_T x a)) (n21_p x ^ 2) (n21_p x ^ 2)) * hwp

end MockTheta.N73
