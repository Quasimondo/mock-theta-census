module

public import MockTheta.N73DP50
public import MockTheta.N73EP63
public import MockTheta.N20T90
import Mathlib.Tactic

/-!
# v89 Theorem 91 (a): the residues `R_μ` follow the law below the axis

Notation of v88, v89 (`MockTheta.N73EP57`, `MockTheta.N73DT89`, `MockTheta.N20T90`): `Im x < 0`,
`Q = e^{−2πix}`, `P = e^{πi/x}`, `T = e^{πi(2a−1)/x}`, `w̃ = e^{2πic₀/x}`, `E = e^{2πic₀}`,
`R_μ = n20_R`. At `c₀ = ½` the member is `y = q` (`E = −1`) and the factor `ν_y` of Theorem 89
has a simple pole. New:

* `n73e_Ksh`: `𝒦^♯_{c₀}[u](a) = w̃P⁻²T·I((a−c₀−1)/b)·u(−T/P²) − w̃P⁻⁵T²·I((a−c₀)/b)·u(−T/P⁴)`,
  at `c₀ = ½` the `𝒦^♯` of v89;
* `n73e_N91`: `N(a) = −(1/(2πb))·(P²;P²)∞·e^{−πia + πi/(4x) − πia/x}/(e^{πix/4}·(Q;Q)∞)`;
* `n73e_Lh`: `L_h[g] = −(2πi/x)·N·𝒦^♯[g]`;
* `n73e_nu_lim`: `(c₀ − ½)·ν_y → N` as `c₀ → ½` (Φ_b(s₀) through the inversion formula);
* `n73e_g_G`: the dual sums through Lemma P61, `g(w) = 1 + (w/P²)·G(w/P²)`, with
  `G = (1 + s/P²)·g^{s/P²}` holomorphic in `c₀` and `G = R^P_ν` at `c₀ = ½`;
* `n73e_theorem91_a`: **Theorem 91 (a)** of v89, the order `δ⁻¹` of Theorem 89 at `c₀ = ½ + δ`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N27 MockTheta.N28 MockTheta.N29 MockTheta.N33
  MockTheta.N34 MockTheta.N39 QSeries.AppellLerch QSeries.Analytic

variable {x : ℂ}

/-! ### Definitions -/

/-- `𝒦^♯_{c₀}[u](a) = w̃P⁻²T·I((a−c₀−1)/b)·u(−T/P²) − w̃P⁻⁵T²·I((a−c₀)/b)·u(−T/P⁴)`. -/
def n73e_Ksh (x c₀ : ℂ) (u : ℂ → ℂ) (a : ℂ) : ℂ :=
  n73e_wt x c₀ * (n73e_P x ^ 2)⁻¹ * n73e_T x a * n33_FI x ((a - c₀ - 1) / z9_b x) *
      u (-n73e_T x a / n73e_P x ^ 2) -
    n73e_wt x c₀ * (n73e_P x ^ 5)⁻¹ * n73e_T x a ^ 2 * n33_FI x ((a - c₀) / z9_b x) *
      u (-n73e_T x a / n73e_P x ^ 4)

/-- `N(a) = −(1/(2πb))·(P²;P²)∞·e^{−πia + πi/(4x) − πia/x}/(e^{πix/4}·(Q;Q)∞)` (v89). -/
def n73e_N91 (x a : ℂ) : ℂ :=
  -(1 / (2 * π * z9_b x)) * qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) *
    cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x) /
    (cexp (π * I * x / 4) * qPochhammerInf (n73e_Q x) (n73e_Q x))

/-- `L_h[g](a) = −(2πi/x)·N(a)·𝒦^♯[g](a)` (v89, with `𝒦^♯` at `c₀ = ½`). -/
def n73e_Lh (x : ℂ) (g : ℂ → ℂ) (a : ℂ) : ℂ :=
  -(2 * π * I / x) * n73e_N91 x a * n73e_Ksh x (1 / 2) g a

/-- `G(w) = K(w; ν, s/P²)/(−s; P²)∞` with `s = −w̃P`: `(1 + s/P²)·g^{s/P²}_ν(w)`, holomorphic
in `c₀`. -/
def n73e_G91 (x c₀ ν w : ℂ) : ℂ :=
  n20_K (n73e_P x ^ 2) (-(n73e_wt x c₀ * n73e_P x) / n73e_P x ^ 2) ν w /
    qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2)

/-! ### Near `c₀ = ½` -/

/-- `c₀ − ½ = m + nx` with `|c₀ − ½| < min(1, |Im x|)` forces `m = n = 0`. -/
lemma n73e_half_lat (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) {m n : ℤ}
    (h : c - 1 / 2 = m + n * x) : m = 0 ∧ n = 0 := by
  have h1 : ‖c - 1 / 2‖ < 1 := lt_of_lt_of_le hc (min_le_left _ _)
  have h2 : ‖c - 1 / 2‖ < |x.im| := lt_of_lt_of_le hc (min_le_right _ _)
  have him : (c - 1 / 2).im = n * x.im := by rw [h]; simp
  have hn : n = 0 := by
    by_contra hn
    have h3 : |x.im| ≤ |(c - 1 / 2).im| := by
      rw [him, abs_mul]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith [abs_nonneg x.im]
    have := abs_im_le_norm (c - 1 / 2)
    linarith
  subst hn
  refine ⟨?_, rfl⟩
  by_contra hm
  have : (1 : ℝ) ≤ ‖c - 1 / 2‖ := by
    rw [h]; push_cast; rw [zero_mul, add_zero, norm_intCast]
    exact_mod_cast Int.one_le_abs hm
  linarith

lemma n73e_half_ball (hx : x.im < 0) : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), ‖c - 1 / 2‖ < min 1 |x.im| := by
  have hr : (0 : ℝ) < min 1 |x.im| := lt_min one_pos (abs_pos.2 hx.ne)
  filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℂ) hr] with c hc
  rwa [Metric.mem_ball, dist_eq_norm] at hc

/-- Near `½`, `c₀ ≠ ½`: `κ̂ > −½`. -/
lemma n73e_half_kh (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) :
    -(1 / 2) < n28_kh x c := by
  have h2 : ‖c - 1 / 2‖ < |x.im| := lt_of_lt_of_le hc (min_le_right _ _)
  have h3 : |c.im| < -x.im := by
    have := abs_im_le_norm (c - 1 / 2)
    have e : (c - 1 / 2).im = c.im := by simp
    rw [e] at this
    rw [abs_of_neg hx] at h2
    linarith
  unfold n28_kh
  have : -1 < c.im / x.im := by
    rw [lt_div_iff_of_neg hx]
    linarith [neg_abs_le c.im, le_abs_self c.im]
  linarith

/-- Near `½`, `c₀ ≠ ½`: `y ∉ q^ℕ`. -/
lemma n73e_half_hy (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) (hne : c ≠ 1 / 2)
    (k : ℕ) : -n73e_E c ≠ cexp (2 * π * I * x) ^ k := by
  intro h
  rw [← Complex.exp_nat_mul, show (k : ℂ) * (2 * π * I * x) = 2 * π * I * (k * x) by ring] at h
  obtain ⟨n, hn⟩ := n73d_c0_of h
  have := n73e_half_lat hx hc (m := n) (n := k) (by rw [hn]; push_cast; ring)
  apply hne
  rw [hn, this.1]; push_cast
  rw [show (k : ℂ) = ((k : ℤ) : ℂ) by push_cast; rfl, this.2]; push_cast; ring

/-- Near `½`, `c₀ ≠ ½`: `1 + E ≠ 0`. -/
lemma n73e_half_E (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) (hne : c ≠ 1 / 2) :
    1 + n73e_E c ≠ 0 := by
  intro h
  have h' : -n73e_E c = cexp (2 * π * I * 0) := by
    rw [mul_zero, Complex.exp_zero]; linear_combination -h
  obtain ⟨n, hn⟩ := n73d_c0_of h'
  have := n73e_half_lat hx hc (m := n) (n := 0) (by rw [hn]; push_cast; ring)
  apply hne
  rw [hn, this.1]; push_cast; ring

/-- Near `½`, `c₀ ≠ ½`: `1 + s/P² ≠ 0` for `s = −w̃P`. -/
lemma n73e_half_s1 (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) (hne : c ≠ 1 / 2) :
    1 + -(n73e_wt x c * n73e_P x) / n73e_P x ^ 2 ≠ 0 := by
  have hx0 := n27_x_ne_zero hx
  intro h
  have h1 : cexp (2 * π * I * (c - 1 / 2) / x) = 1 := by
    have e : n73e_wt x c * n73e_P x / n73e_P x ^ 2 = cexp (2 * π * I * (c - 1 / 2) / x) := by
      rw [n73d_P2_eq, n73e_wt, n73e_P, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; field_simp; ring
    rw [← e]; linear_combination -h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have hc' : c - 1 / 2 = ((0 : ℤ) : ℂ) + n * x := by
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [div_eq_iff hx0] at hn
    apply mul_left_cancel₀ hpi
    push_cast
    linear_combination hn
  have := n73e_half_lat hx hc hc'
  apply hne
  rw [this.2] at hc'
  push_cast at hc'
  linear_combination hc'

/-! ### The pole of `ν_y` at `c₀ = ½` -/

/-- `s₀(c) = b·(i/2 + ic/x)` is good, and so is `−s₀`, near `½`, `c ≠ ½`. -/
lemma n73e_half_good (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) (hne : c ≠ 1 / 2) :
    n29_good x (n34_l_s x c 0) ∧ n29_good x (-n34_l_s x c 0) := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hb := n33_b_ne hs
  have hb2 := n33_b_sq hs
  constructor
  · intro m n h
    have hc' : c - 1 / 2 = ((-(m : ℤ) - 1 : ℤ) : ℂ) + ((-(n : ℤ) - 1 : ℤ) : ℂ) * x := by
      unfold n34_l_s at h
      push_cast at h ⊢
      generalize z9_b x = b at hb hb2 h
      subst hb2
      field_simp at h
      linear_combination h / 2
    have := n73e_half_lat hx hc hc'
    omega
  · intro m n h
    have hc' : c - 1 / 2 = ((m : ℤ) : ℂ) + ((n : ℤ) : ℂ) * x := by
      unfold n34_l_s at h
      push_cast at h ⊢
      generalize z9_b x = b at hb hb2 h
      subst hb2
      field_simp at h
      linear_combination -h / 2
    have := n73e_half_lat hx hc hc'
    apply hne
    rw [this.1, this.2] at hc'
    push_cast at hc'
    linear_combination hc'

/-- `D(s₀)` at the modulus `1/x`: `(−E; Q)∞`. -/
lemma n73e_D_s0 (hx : x.im < 0) (c : ℂ) :
    z9_D x⁻¹ (n34_l_s x c 0) = qPochhammerInf (-n73e_E c) (n73e_Q x) := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hb := n33_b_ne hs
  have hb2 := n33_b_sq hs
  have hx0 := slitPlane_ne_zero hs
  unfold z9_D z9_aD z9_Qt n34_l_s
  rw [n33_b_inv hs]
  congr 1
  · rw [neg_mul, ← Complex.exp_add, n73e_E]
    congr 2
    push_cast
    generalize z9_b x = b at hb hb2 ⊢
    subst hb2
    field_simp
    ring
  · unfold n73e_Q; congr 1; field_simp

/-- `N(s₀)` at the modulus `1/x`: `(e^{πi(1+2c)/x}; P²)∞`. -/
lemma n73e_N_s0 (hx : x.im < 0) (c : ℂ) :
    z9_N x⁻¹ (n34_l_s x c 0) =
      qPochhammerInf (cexp (π * I * (1 + 2 * c) / x)) (n73e_P x ^ 2) := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hb := n33_b_ne hs
  have hb2 := n33_b_sq hs
  have hx0 := slitPlane_ne_zero hs
  unfold z9_N z9_aN z9_Q n34_l_s
  rw [n33_b_inv hs, n73d_P2_eq]
  congr 1
  · have e : 2 * π * (z9_b x)⁻¹ * (z9_b x * (I * (((0 : ℤ) : ℂ) + 1 / 2) + I * c / x)) =
        π * I + 2 * π * I * c / x := by
      push_cast; field_simp; ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I,
      show π * I * (1 + 2 * c) / x = π * I * x⁻¹ + 2 * π * I * c / x by ring,
      Complex.exp_add]
    ring

lemma n73e_E_one_half : n73e_E (1 / 2) = -1 := by
  rw [n73e_E, show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]

/-- `ν_y = Φ_b(s₀)·ν°` with `Φ_b(s₀) = N(s₀)/D(s₀)` at the modulus `1/x`, when `s₀`, `−s₀` are
good and `N(s₀) ≠ 0`. -/
lemma n73e_nu_eq (hx : x.im < 0) {c : ℂ} (hg : n29_good x (n34_l_s x c 0))
    (hg' : n29_good x (-n34_l_s x c 0)) (hN : z9_N x⁻¹ (n34_l_s x c 0) ≠ 0) (a : ℂ) :
    n39_nu x a c = z9_N x⁻¹ (n34_l_s x c 0) / z9_D x⁻¹ (n34_l_s x c 0) * n39_nuE x a c := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hinv := n39_inversion hs hg hg'
  have hi : n34_e_iPhi x (n34_l_s x c 0) =
      z9_D x⁻¹ (n34_l_s x c 0) / z9_N x⁻¹ (n34_l_s x c 0) := by
    rw [n34_e_iPhi, if_neg (not_lt.2 hx.le), if_pos hx, n34_e_R, if_neg hN]
  have hPhi : n39_Phi x (n34_l_s x c 0) * n34_e_iPhi x (n34_l_s x c 0) = 1 := by
    rw [n39_Phi]; linear_combination hinv
  have hD : z9_D x⁻¹ (n34_l_s x c 0) ≠ 0 := by
    intro h0; rw [hi, h0, zero_div, mul_zero] at hPhi; exact zero_ne_one hPhi
  have hPhi' : n39_Phi x (n34_l_s x c 0) =
      z9_N x⁻¹ (n34_l_s x c 0) / z9_D x⁻¹ (n34_l_s x c 0) := by
    rw [eq_div_iff hD]
    rw [hi, mul_div_assoc'] at hPhi
    rwa [div_eq_one_iff_eq hN] at hPhi
  unfold n39_nu n39_nuE
  rw [hPhi']
  ring

/-- **The simple pole of `ν_y` at `c₀ = ½` below the axis**: `(c₀ − ½)·ν_y(a) → N(a)`. -/
lemma n73e_nu_lim (hx : x.im < 0) (a : ℂ) :
    Tendsto (fun c ↦ n39_nu x a c * (c - 1 / 2)) (𝓝[≠] (1 / 2)) (𝓝 (n73e_N91 x a)) := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hx0 := slitPlane_ne_zero hs
  have hb := n33_b_ne hs
  have hQ := n73d_norm_Q hx
  have hP2 := n73d_norm_P2 hx
  -- the numerator `N(s₀)`
  set Nf : ℂ → ℂ := fun c ↦ qPochhammerInf (cexp (π * I * (1 + 2 * c) / x)) (n73e_P x ^ 2)
  have hNc : ContinuousAt Nf (1 / 2) :=
    continuousAt_qPochhammerInf_comp (by fun_prop) continuousAt_const hP2
  have hN0 : Nf (1 / 2) = qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) := by
    simp only [Nf]; rw [n73d_P2_eq]; congr 2; field_simp; ring
  have hN0ne : Nf (1 / 2) ≠ 0 := hN0 ▸ QSeries.AppellLerch.qPochhammerInf_self_ne_zero hP2
  -- the rest of `D(s₀)`
  set Df : ℂ → ℂ := fun c ↦ qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x)
  have hDc : ContinuousAt Df (1 / 2) :=
    continuousAt_qPochhammerInf_comp (by unfold n73e_E; fun_prop) continuousAt_const hQ
  have hD0 : Df (1 / 2) = qPochhammerInf (n73e_Q x) (n73e_Q x) := by
    simp only [Df]; rw [n73e_E_one_half, neg_neg, one_mul]
  have hD0ne : Df (1 / 2) ≠ 0 := hD0 ▸ QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
  -- `ν°`
  set Ef : ℂ → ℂ := fun c ↦ n39_nuE x a c
  have hEc : Continuous Ef := by simp only [Ef]; unfold n39_nuE; fun_prop
  -- the slope of `1 + E`
  have hg : HasDerivAt (fun c ↦ 1 + n73e_E c) (n73e_E (1 / 2) * (2 * π * I)) (1 / 2) := by
    have h := ((hasDerivAt_id (1 / 2 : ℂ)).const_mul (2 * π * I)).cexp.const_add 1
    unfold n73e_E
    convert h using 1 <;> simp
  rw [n73e_E_one_half] at hg
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hg).inv₀
    (by simp [Real.pi_ne_zero, I_ne_zero] : -1 * (2 * π * I) ≠ 0)
  have hlim := (((hNc.tendsto.mono_left nhdsWithin_le_nhds).mul
    (hEc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).div
      (hDc.tendsto.mono_left nhdsWithin_le_nhds) hD0ne).mul hsl
  have hval : Nf (1 / 2) * Ef (1 / 2) / Df (1 / 2) * (-1 * (2 * π * I))⁻¹ = n73e_N91 x a := by
    rw [hN0, hD0]
    simp only [Ef, n39_nuE, n73e_N91]
    have hexp : cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x)
        = cexp (-(π * I * a) + π * I / (4 * x) - π * I * a / x) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hq : cexp (2 * π * I * x / 8) = cexp (π * I * x / 4) := by congr 1; ring
    rw [show I * cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x)
      = I * (cexp (-(π * I * a)) * cexp (π * I * (1 / 2) ^ 2 / x - 2 * π * I * a * (1 / 2) / x))
      by ring, hexp, hq]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have := QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hNev : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), Nf c ≠ 0 := hNc.eventually_ne hN0ne
  have hDev : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), Df c ≠ 0 := hDc.eventually_ne hD0ne
  filter_upwards [nhdsWithin_le_nhds (n73e_half_ball hx), nhdsWithin_le_nhds hNev,
    nhdsWithin_le_nhds hDev, self_mem_nhdsWithin] with c hc hNc' hDc' hne
  have hE := n73e_half_E hx hc hne
  obtain ⟨hg1, hg2⟩ := n73e_half_good hx hc hne
  have hNs : z9_N x⁻¹ (n34_l_s x c 0) = Nf c := n73e_N_s0 hx c
  have hDs : z9_D x⁻¹ (n34_l_s x c 0) = (1 + n73e_E c) * Df c := by
    rw [n73e_D_s0 hx, qPochhammerInf_eq_one_sub_mul (-n73e_E c) hQ, sub_neg_eq_add]
  rw [n73e_nu_eq hx hg1 hg2 (hNs ▸ hNc') a, hNs, hDs, slope_def_field]
  have hc : c - 1 / 2 ≠ 0 := sub_ne_zero.2 hne
  simp only [Pi.div_apply, Ef]
  rw [n73e_E_one_half]
  generalize n73e_E c = e at hE ⊢
  field_simp
  linear_combination (n39_nuE x a c * (2 * c - 1)) * inv_mul_cancel₀ hE

/-! ### The dual sums through Lemma P61 -/

/-- Near `½`, `c₀ ≠ ½`, at a point `w ≠ 0` with `θ₁(νw) ≠ 0` at the base `P²`:
`g_ν(w) = 1 + (w/P²)·G(w/P²)`. -/
lemma n73e_g_G (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|) (hne : c ≠ 1 / 2)
    {α : ℂ} (hα : α ∉ n73d_L x 0) {w : ℂ} (hw : w ≠ 0)
    (hθ : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * w) ≠ 0) :
    n73d_g x c (cexp (2 * π * I * α / x)) w =
      1 + w / n73e_P x ^ 2 * n73e_G91 x c (cexp (2 * π * I * α / x)) (w / n73e_P x ^ 2) := by
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hs := n73d_hs_of hx (n73e_half_kh hx hc) (n73e_half_hy hx hc hne)
  have hs1 := n73e_half_s1 hx hc hne
  have h61 := n20_lemmaP61 hP0 hP2 hs hs1 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα) hw hθ
  unfold n73d_g
  rw [h61, n20c_g_eq, qPochhammerInf_eq_one_sub_mul _ hP2]
  unfold n73e_G91
  have e : -(-(n73e_wt x c * n73e_P x) / n73e_P x ^ 2) * n73e_P x ^ 2 =
      n73e_wt x c * n73e_P x := by field_simp
  rw [e]
  have hW := n73d_PW_ne hx hs
  have e2 : (1 - -(-(n73e_wt x c * n73e_P x) / n73e_P x ^ 2)) =
      1 + -(n73e_wt x c * n73e_P x) / n73e_P x ^ 2 := by ring
  rw [e2]
  have hs1' : 1 + -(n73e_wt x c / n73e_P x) ≠ 0 := by
    convert hs1 using 2; field_simp
  field_simp

/-- `G = R^P_ν` at `c₀ = ½`. -/
lemma n73e_G91_half (x ν w : ℂ) : n73e_G91 x (1 / 2) ν w = n20_R (n73e_P x ^ 2) ν w := by
  unfold n73e_G91 n20_R
  rw [n73e_wt_one_half]
  have hP := n73e_P_ne (x := x)
  rw [show -(n73e_P x * n73e_P x) / n73e_P x ^ 2 = -1 by field_simp,
    show n73e_P x * n73e_P x = n73e_P x ^ 2 by ring]

/-- `c₀ ↦ G_{c₀}(w)` is continuous at `½` for `w ≠ 0`. -/
lemma n73e_G91_cont (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (fun c ↦ n73e_G91 x c (cexp (2 * π * I * α / x)) w) (1 / 2) := by
  have hP2 := n73d_norm_P2 hx
  have hP0 := n73d_P2_ne x
  have hK := n20c_differentiable_K hP0 hP2 (Complex.exp_ne_zero _) (n73d_nu_ne hx hα) hw
  have hwt : Continuous fun c ↦ n73e_wt x c := by unfold n73e_wt; fun_prop
  have h1 : ContinuousAt (fun c ↦ n20_K (n73e_P x ^ 2)
      (-(n73e_wt x c * n73e_P x) / n73e_P x ^ 2) (cexp (2 * π * I * α / x)) w) (1 / 2) :=
    hK.continuous.continuousAt.comp (f := fun c ↦ -(n73e_wt x c * n73e_P x) / n73e_P x ^ 2)
      (by fun_prop)
  have h2 : ContinuousAt (fun c ↦ qPochhammerInf (n73e_wt x c * n73e_P x) (n73e_P x ^ 2))
      (1 / 2) := continuousAt_qPochhammerInf_comp (by fun_prop) continuousAt_const hP2
  have h2ne : qPochhammerInf (n73e_wt x (1 / 2) * n73e_P x) (n73e_P x ^ 2) ≠ 0 := by
    rw [n73e_wt_one_half, show n73e_P x * n73e_P x = n73e_P x ^ 2 by ring]
    exact QSeries.AppellLerch.qPochhammerInf_self_ne_zero hP2
  exact h1.div h2 h2ne

/-! ### Theorem 89 near `c₀ = ½` -/

/-- Theorem 89 at `c₀` near `½`, `c₀ ≠ ½`, in the form `f_μ(z) = ν_y·[ℬ₀(c₀) + 𝒦^♯_{c₀}[G]]`. -/
theorem n73e_T89_near (hx : x.im < 0) {c : ℂ} (hc : ‖c - 1 / 2‖ < min 1 |x.im|)
    (hne : c ≠ 1 / 2) {δ h₀ : ℝ} (ha : n34_l_adm x c 0 δ h₀) {α : ℂ} (hα : α ∉ n73d_L x 0)
    {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n73d_f x c (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n39_nu x a c * (n73e_B0 x c δ h₀ a +
        n73e_Ksh x c (n73e_G91 x c (cexp (2 * π * I * α / x))) a) := by
  have h89 := n73d_theorem89_full hx (n73e_half_kh hx hc) (n73e_half_hy hx hc hne) ha hα a haα
  rw [h89]
  have hT := n73e_T_ne (x := x) a
  have hP := n73e_P_ne (x := x)
  have hνT : cexp (2 * π * I * α / x) * n73e_T x a = cexp (2 * π * I * (α + a - 1 / 2) / x) := by
    unfold n73e_T; rw [← Complex.exp_add]; congr 1; ring
  have hθ1 : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * -n73e_T x a) ≠ 0 := by
    have h := n73d_jP_ne hx (β := α) 0 haα
    rw [zpow_zero, mul_one, ← hνT] at h
    unfold n20_theta
    rwa [mul_neg, neg_neg]
  have hθ2 : n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * (-n73e_T x a / n73e_P x ^ 2))
      ≠ 0 := by
    unfold n20_theta
    have := n73d_jP_ne hx (β := α) (-1) haα
    rw [zpow_neg_one, ← hνT] at this
    convert this using 2
    field_simp
  unfold n73e_Phi
  rw [n73e_g_G hx hc hne hα (neg_ne_zero.2 hT) hθ1,
    n73e_g_G hx hc hne hα (div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 2 hP)) hθ2]
  unfold n73e_j0 n73e_i0 n73e_i1 n73e_B0 n73e_Ksh
  rw [show -n73e_T x a / n73e_P x ^ 2 / n73e_P x ^ 2 = -n73e_T x a / n73e_P x ^ 4 by
    field_simp]
  field_simp
  ring

/-! ### Theorem 91 (a) -/

/-- **Theorem 91 (a)** (v89). Let `Im x < 0`, `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}`.
Then for `z = e^{2πia}`: `R^Q_μ(z) = x·L_h[R^P_ν](a)`, where `R^Q`, `R^P` are the residues
`R_μ` of v89 at the bases `Q = e^{−2πix}` and `P² = e^{2πi/x}`.

Scope: `R_μ = n20_R`; `L_h[g] = −(2πi/x)·N·𝒦^♯[g]` (`n73e_Lh`, `n73e_N91`, `n73e_Ksh` at
`c₀ = ½`) with `I = n33_FI`; the points `a ∈ ½ − α + ℤ + xℤ`, where both sides have poles, are
left out. The proof is that of the text: the order `δ⁻¹` of Theorem 89 (`n73d_theorem89_full`)
at `c₀ = ½ + δ`, with Lemma P61, Lemma P63 (`ℬ₀(½) = 0`) and the pole of `ν_y` (`n73e_nu_lim`).
[formalises: v89 Theorem 91 (a)] -/
theorem n73e_theorem91_a (hx : x.im < 0) {α : ℂ} (hα : α ∉ n73d_L x 0) {a : ℂ}
    (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n20_R (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      x * n73e_Lh x (n20_R (n73e_P x ^ 2) (cexp (2 * π * I * α / x))) a := by
  have hs : x ∈ slitPlane := Or.inr hx.ne
  have hx0 := slitPlane_ne_zero hs
  have hb := n33_b_ne hs
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  obtain ⟨⟨δ, h₀, hadm⟩, hP63⟩ := n73e_lemmaP63 hx
  set μ := cexp (2 * π * I * α)
  set ν := cexp (2 * π * I * α / x)
  set z := cexp (2 * π * I * a)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hadmEv : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), n34_l_adm x c 0 δ h₀ :=
    (n34_l_g_adm_isOpen x 0 δ h₀).mem_nhds hadm
  -- the left side: `(c − ½)·f_μ(z) → −R^Q_μ(z)/(2πi)`
  set Kf : ℂ → ℂ := fun c ↦ n20_K (n73e_Q x) (n73e_E c) μ z /
    qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x)
  have hKc : ContinuousAt Kf (1 / 2) := by
    have hK := n20c_differentiable_K hQ0 hQ (Complex.exp_ne_zero _) (n73d_mu_ne hx hα) hz
    have h1 : ContinuousAt (fun c ↦ n20_K (n73e_Q x) (n73e_E c) μ z) (1 / 2) :=
      hK.continuous.continuousAt.comp (f := n73e_E) (by unfold n73e_E; fun_prop)
    have h2 : ContinuousAt (fun c ↦ qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x)) (1 / 2) :=
      continuousAt_qPochhammerInf_comp (by unfold n73e_E; fun_prop) continuousAt_const hQ
    refine h1.div h2 ?_
    rw [n73e_E_one_half, neg_neg, one_mul]
    exact QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
  have hK0 : Kf (1 / 2) = n20_R (n73e_Q x) μ z := by
    simp only [Kf]; rw [n73e_E_one_half, neg_neg, one_mul, n20_R]
  have hg : HasDerivAt (fun c ↦ 1 + n73e_E c) (n73e_E (1 / 2) * (2 * π * I)) (1 / 2) := by
    have h := ((hasDerivAt_id (1 / 2 : ℂ)).const_mul (2 * π * I)).cexp.const_add 1
    unfold n73e_E
    convert h using 1 <;> simp
  rw [n73e_E_one_half] at hg
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hg).inv₀
    (by simp [Real.pi_ne_zero, I_ne_zero] : -1 * (2 * π * I) ≠ 0)
  have hL : Tendsto (fun c ↦ n73d_f x c μ z * (c - 1 / 2)) (𝓝[≠] (1 / 2))
      (𝓝 (n20_R (n73e_Q x) μ z * (-1 * (2 * π * I))⁻¹)) := by
    rw [← hK0]
    refine ((hKc.tendsto.mono_left nhdsWithin_le_nhds).mul hsl).congr' ?_
    have hDq : ∀ᶠ c in 𝓝 (1 / 2 : ℂ), qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x) ≠ 0 := by
      refine (continuousAt_qPochhammerInf_comp (by unfold n73e_E; fun_prop) continuousAt_const
        hQ).eventually_ne ?_
      rw [n73e_E_one_half, neg_neg, one_mul]
      exact QSeries.AppellLerch.qPochhammerInf_self_ne_zero hQ
    filter_upwards [nhdsWithin_le_nhds (n73e_half_ball hx), nhdsWithin_le_nhds hDq,
      self_mem_nhdsWithin] with c hc hDc hne
    have hE := n73e_half_E hx hc hne
    have hc' : c - 1 / 2 ≠ 0 := sub_ne_zero.2 hne
    simp only [Kf, n73d_f]
    rw [n20c_g_eq, qPochhammerInf_eq_one_sub_mul (-n73e_E c) hQ, sub_neg_eq_add, slope_def_field,
      n73e_E_one_half]
    generalize n20_K (n73e_Q x) (n73e_E c) μ z = A
    generalize qPochhammerInf (-n73e_E c * n73e_Q x) (n73e_Q x) = D at hDc ⊢
    generalize n73e_E c = e at hE ⊢
    field_simp
    linear_combination (A * (2 * c - 1)) * inv_mul_cancel₀ hE
  -- the right side
  have hB : ContinuousAt (fun c ↦ n73e_B0 x c δ h₀ a) (1 / 2) := by
    have hJ : ContinuousAt (fun c ↦ n39_J δ h₀ x c ((a - c) / z9_b x)) (1 / 2) := by
      have h0 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n39_J δ h₀ q.1.1 q.1.2 q.2)
          ((x, 1 / 2), (a - 1 / 2) / z9_b x) :=
        (n39_J_diff 0 δ h₀).differentiableAt
          (((n39_dom_open 0 δ h₀).prod isOpen_univ).mem_nhds ⟨⟨hs, hadm⟩, trivial⟩)
      have h1 : DifferentiableAt ℂ (fun c : ℂ ↦ ((x, c), (a - c) / z9_b x)) (1 / 2) := by
        fun_prop
      exact (h0.comp (1 / 2 : ℂ) h1).continuousAt
    have hI1 := (n73d_FI_diff hs (f := fun c ↦ (a - c - 1) / z9_b x) (by fun_prop)).continuous
    have hI0 := (n73d_FI_diff hs (f := fun c ↦ (a - c) / z9_b x) (by fun_prop)).continuous
    have hwt : Continuous fun c ↦ n73e_wt x c := by unfold n73e_wt; fun_prop
    unfold n73e_B0
    exact (hJ.sub (hwt.mul hI1).continuousAt).add
      ((((hwt.mul continuous_const).mul continuous_const).mul hI0).continuousAt)
  have hT := n73e_T_ne (x := x) a
  have hP := n73e_P_ne (x := x)
  have hKs : ContinuousAt (fun c ↦ n73e_Ksh x c (n73e_G91 x c ν) a) (1 / 2) := by
    have hI1 := (n73d_FI_diff hs (f := fun c ↦ (a - c - 1) / z9_b x) (by fun_prop)).continuous
    have hI0 := (n73d_FI_diff hs (f := fun c ↦ (a - c) / z9_b x) (by fun_prop)).continuous
    have hwt : Continuous fun c ↦ n73e_wt x c := by unfold n73e_wt; fun_prop
    have hG1 := n73e_G91_cont hx hα (w := -n73e_T x a / n73e_P x ^ 2)
      (div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 2 hP))
    have hG2 := n73e_G91_cont hx hα (w := -n73e_T x a / n73e_P x ^ 4)
      (div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 4 hP))
    unfold n73e_Ksh
    exact ((((hwt.mul continuous_const).mul continuous_const).mul hI1).continuousAt.mul hG1).sub
      ((((hwt.mul continuous_const).mul continuous_const).mul hI0).continuousAt.mul hG2)
  have hR : Tendsto (fun c ↦ n39_nu x a c * (c - 1 / 2) *
      (n73e_B0 x c δ h₀ a + n73e_Ksh x c (n73e_G91 x c ν) a)) (𝓝[≠] (1 / 2))
      (𝓝 (n73e_N91 x a * (n73e_B0 x (1 / 2) δ h₀ a +
        n73e_Ksh x (1 / 2) (n73e_G91 x (1 / 2) ν) a))) :=
    (n73e_nu_lim hx a).mul ((hB.add hKs).tendsto.mono_left nhdsWithin_le_nhds)
  rw [hP63 δ h₀ hadm a, zero_add] at hR
  have heq : n20_R (n73e_Q x) μ z * (-1 * (2 * π * I))⁻¹ =
      n73e_N91 x a * n73e_Ksh x (1 / 2) (n73e_G91 x (1 / 2) ν) a := by
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (n73e_half_ball hx), nhdsWithin_le_nhds hadmEv,
      self_mem_nhdsWithin] with c hc hac hne
    rw [n73e_T89_near hx hc hne hac hα haα]
    ring
  have hG : n73e_G91 x (1 / 2) ν = n20_R (n73e_P x ^ 2) ν := funext (n73e_G91_half x ν)
  rw [hG] at heq
  unfold n73e_Lh
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp at heq ⊢
  linear_combination -heq

end MockTheta.N73
