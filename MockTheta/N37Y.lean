module

public import MockTheta.N37YSum
public import MockTheta.N37AThm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# v34 Theorem Y: the exact formula for `𝔉(z, y; q)` with general `y`

Notation of `MockTheta.N37Defs`. `n37_Yrhs Jf x δ a c₀` is the right side of Theorem Y,
`Jf(a) − w̃·𝒾₁(a)·𝔉(−T, w̃p; p²) + w̃pT·𝒾₀(a)·𝔉(−p²T, w̃p; p²)`, with `Jf` in the place of
`𝒥 = ν·J`.

* `n37_Y_theta`: for `c₀ = θx`, `−½ < θ < ½` (then `w̃ = e^{2πiθ}`, the line through `0` is
  admissible, and the kernel poles are `ib(θ + k + ½)`), Theorem Y with `J` on `e^{−iδ}ℝ`. This is
  the upper route of v34 (`n37_thmA_up_W`), the residues (`n34_l_nu_res`) and the sum `G`
  (`n37_dual_sum`).
* `n37_Y_all`: for every `c₀` off the poles of `ν` (`n34_mc_good`) Theorem Y holds with `𝒥` the
  continuation `n34_mc_cJ` of Proposition M (i) of v35: both sides are holomorphic in `c₀` on
  the complement of a countable set, and agree on the segment `c₀ = θx` (identity theorem).
* `n37_thmY`: **Theorem Y** of v34.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real QTheory

noncomputable section

namespace MockTheta.N37

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N33 MockTheta.N34
  QSeries.Analytic QSeries.Modular

variable {x : ℂ} {δ : ℝ}

/-- The right side of Theorem Y with `Jf` in the place of `𝒥`. -/
def n37_Yrhs (Jf : ℂ → ℂ) (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : ℂ :=
  Jf a - n37_wt x c₀ * n37_i1 x δ a c₀ *
      n37_F (-n37_T x a) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2) +
    n37_wt x c₀ * n21_p x * n37_T x a * n37_i0 x δ a c₀ *
      n37_F (-(n21_p x ^ 2 * n37_T x a)) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2)

/-! ### The segment `c₀ = θx` -/

lemma n37_s_theta (hx : 0 < x.im) (θ : ℝ) (k : ℤ) :
    n34_l_s x (θ * x) k = z9_pt x (θ + (k + 1 / 2)) 0 := by
  have hx0 := z9_ne_zero hx
  unfold n34_l_s z9_pt
  push_cast
  rw [show I * ((θ : ℂ) * x) / x = I * θ by field_simp]
  ring

lemma n37_D_s0_ne (hx : 0 < x.im) (θ : ℝ) : z9_D x (n34_l_s x (θ * x) 0) ≠ 0 := by
  intro h
  rw [n37_s_theta hx] at h
  obtain ⟨n, k, hn, -⟩ := z9_D_eq_zero hx h
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma n37_N_s_ne (hx : 0 < x.im) {θ : ℝ} (hθ : -(1 / 2) < θ) (k : ℕ) :
    z9_N x (n34_l_s x (θ * x) k) ≠ 0 := by
  rw [n37_s_theta hx]
  refine n21_a_N_ne_zero hx ?_
  rw [z9_cM_pt hx]
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  linarith

/-- `ν(a) ≠ 0` where `N(s₀) ≠ 0` and `D(s₀) ≠ 0`. -/
lemma n37_nu_ne (hx : 0 < x.im) {a c₀ : ℂ} (hD : z9_D x (n34_l_s x c₀ 0) ≠ 0)
    (hN : z9_N x (n34_l_s x c₀ 0) ≠ 0) : n34_l_nu x a c₀ ≠ 0 := by
  have hb := z9_b_ne_zero hx
  unfold n34_l_nu
  rw [n34_l_Phi_eq hx hD, z9_Phi]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero (div_ne_zero hN hD))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)) (mul_ne_zero hb (Complex.exp_ne_zero _))

lemma n37_two_pi_R (hx : 0 < x.im) {c₀ v : ℂ} {n : ℤ} (hN : z9_N x (n34_l_s x c₀ n) ≠ 0) :
    2 * π * I * n34_l_R x c₀ v n = -(I * z9_b x) * n21_g x v (n34_l_s x c₀ n) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold n34_l_R n21_g
  rw [n34_l_Psi_eq_inv hN, div_eq_mul_inv]
  field_simp

lemma n37_Jup_eq_JW (hx : 0 < x.im) (θ δ : ℝ) (v : ℂ) :
    n33_m_Jup x (θ * x) δ 0 v = n37_JW x θ δ v := by
  have hx0 := z9_ne_zero hx
  unfold n33_m_Jup n37_JW n21_w
  have e : 2 * π * I * ((θ : ℂ) * x) / x = 2 * π * I * θ := by field_simp
  rw [e]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only
  rw [show cexp (-(δ * I)) * (r + ((0 : ℝ) : ℂ) * I) = r * cexp (-(δ * I)) by push_cast; ring]

/-- **Theorem Y on the segment `c₀ = θx`**, `−½ < θ < ½`, with `J` on `e^{−iδ}ℝ`. -/
theorem n37_Y_theta (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) {θ : ℝ}
    (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) (a : ℂ) :
    n37_F (cexp (2 * π * I * a)) (n34_l_yv x (θ * x)) (z9_Q x) =
      n37_Yrhs (fun a ↦ n37_cJ34 x δ a (θ * x)) x δ a (θ * x) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  set c₀ : ℂ := θ * x with hc₀
  set v := (a - c₀) / z9_b x with hv
  have hD := n37_D_s0_ne hx θ
  have hN := n37_N_s_ne hx hθ1
  have hν : n34_l_nu x a c₀ ≠ 0 := n37_nu_ne hx hD (by exact_mod_cast hN 0)
  have hres : ∀ k : ℕ, n34_l_nu x a c₀ *
      (-(I * z9_b x) * n21_g x v (z9_pt x (θ + (k + 1 / 2)) 0)) = n34_l_t x a c₀ k := by
    intro k
    have h := n34_l_nu_res hx a c₀ k hD (hN k)
    rw [n37_two_pi_R hx (hN k), n37_s_theta hx] at h
    simpa using h
  have hsumt : Summable fun k : ℕ ↦ n34_l_t x a c₀ k := by
    have := (n37_F_summable (z9_norm_Q_lt_one hx) (cexp (2 * π * I * a))
      (n34_l_yv x c₀)).of_norm
    exact this.congr fun n ↦ n37_F_eq_t a c₀ n
  have hsum : Summable fun k : ℕ ↦ n21_g x v (z9_pt x (θ + (k + 1 / 2)) 0) := by
    have hc : n34_l_nu x a c₀ * -(I * z9_b x) ≠ 0 :=
      mul_ne_zero hν (neg_ne_zero.2 (mul_ne_zero I_ne_zero hb))
    refine (hsumt.div_const (n34_l_nu x a c₀ * -(I * z9_b x))).congr fun k ↦ ?_
    rw [← hres k]
    field_simp
  obtain ⟨-, hJ⟩ := n37_thmA_up_W hx hδ hδ' hθ1 hθ2 v hsum
  have hW : ‖cexp (2 * π * I * θ)‖ ≤ 1 := by
    rw [show 2 * π * I * (θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hdual := n37_dual_sum hx hδ hδ' hW v
  have hwt : n37_wt x c₀ = cexp (2 * π * I * θ) := by
    unfold n37_wt; congr 1; rw [hc₀]; field_simp
  have hWT : cexp (2 * π * I * θ) * (n21_p x * cexp (2 * π * I * v / z9_b x)) = n37_T x a := by
    rw [n21_p_eq, ← Complex.exp_add, ← Complex.exp_add, n37_T]
    have hvb : 2 * π * I * v / z9_b x = 2 * π * I * (a - θ * x) / x := by
      rw [hv, hc₀, mul_div_assoc, div_div, ← sq, z9_b_sq hx, mul_div_assoc]
    rw [hvb]
    congr 1
    field_simp
    ring
  have h2 : -(n37_T x a * n21_p x ^ 2) = -(n21_p x ^ 2 * n37_T x a) := by ring
  rw [hWT, h2] at hdual
  have hF : n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) =
      ∑' k : ℕ, n34_l_t x a c₀ k := tsum_congr fun n ↦ n37_F_eq_t a c₀ n
  have hT : ∑' k : ℕ, n34_l_t x a c₀ k = n34_l_nu x a c₀ *
      (-(I * z9_b x) * ∑' k : ℕ, n21_g x v (z9_pt x (θ + (k + 1 / 2)) 0)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [← hres k]
  have hv1 : v - 1 / z9_b x = (a - c₀ - 1) / z9_b x := by rw [hv]; ring
  rw [hv1] at hdual
  have hWT' : cexp (2 * π * I * θ) ^ 2 * n21_p x * (n21_p x * cexp (2 * π * I * v / z9_b x)) =
      cexp (2 * π * I * θ) * n21_p x * n37_T x a := by rw [← hWT]; ring
  have hJW : n33_m_Jup x c₀ δ 0 = n37_JW x θ δ := funext (n37_Jup_eq_JW hx θ δ)
  unfold n37_Yrhs n37_cJ34 n37_i0 n37_i1
  beta_reduce
  rw [hF, hT, hJW, ← hv, hJ, hdual, hwt]
  linear_combination (n34_l_nu x a c₀ * n21_I x δ v *
    n37_F (-(n21_p x ^ 2 * n37_T x a)) (cexp (2 * π * I * θ) * n21_p x) (n21_p x ^ 2)) * hWT'

/-! ### All `c₀`: the identity theorem -/

lemma n37_adm_theta (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) {θ : ℝ}
    (hθ1 : -(1 / 2) < θ) (hθ2 : θ < 1 / 2) : n28_adm x (θ * x) δ 0 := by
  have hδ'' : δ < π / 2 - |arg (z9_b x)| := by rwa [abs_of_pos (z9_arg_b hx).1]
  obtain ⟨hA, hB⟩ := n34_l_AB_pos hx hδ hδ''
  rw [← n34_l_g_adm_zero_iff hx]
  refine ⟨hδ, hδ'', ?_, ?_, ?_⟩
  · rw [n37_s_theta hx, n34_l_ht_coord hx, z9_cM_pt hx, z9_cN_pt hx]
    push_cast; nlinarith
  · rw [n34_l_cb_pt, n34_l_ht_coord hx, z9_cM_pt hx, z9_cN_pt hx]; nlinarith
  · rw [n37_s_theta hx, n34_l_ht_coord hx, z9_cM_pt hx, z9_cN_pt hx]
    push_cast; nlinarith

lemma n37_notP_theta (hx : 0 < x.im) (θ : ℝ) : (θ : ℂ) * x + x / 2 ∉ n34_mc_P x := by
  rintro ⟨m, n, h⟩
  have him := congrArg im h
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_ofNat_im,
    natCast_re, natCast_im, one_div, inv_re, inv_im] at him
  norm_num at him
  have hθ : θ = m := by
    have : (θ - m) * x.im = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hx.ne'
    linarith
  subst hθ
  have hre := congrArg re h
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, div_ofNat_re,
    natCast_re, natCast_im] at hre
  norm_num at hre
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma n37_good_open (hx : 0 < x.im) : IsOpen {c : ℂ | n34_mc_good x c} := by
  have h1 : Continuous fun c ↦ z9_N x (-n34_l_s x c 0) :=
    ((z9_differentiable_N hx).comp (by unfold n34_l_s; fun_prop)).continuous
  have h2 : Continuous fun c ↦ z9_D x (n34_l_s x c 0) := (n34_mc_D0_diff hx).continuous
  exact (isOpen_ne_fun h1 continuous_const).union (isOpen_ne_fun h2 continuous_const)

lemma n37_good_compl_countable (hx : 0 < x.im) : Set.Countable {c : ℂ | n34_mc_good x c}ᶜ := by
  refine (Set.countable_range fun mn : ℕ × ℕ ↦
    ((mn.1 : ℂ) + 1 / 2) * x + mn.2 + 1 / 2 - x / 2).mono fun c hc ↦ ?_
  have : c + x / 2 ∈ n34_mc_P x := by
    by_contra h; exact hc (n34_mc_good_of hx h)
  obtain ⟨m, n, h⟩ := this
  exact ⟨(m, n), by simp only; rw [← h]; ring⟩

lemma n37_good_preconn (hx : 0 < x.im) : IsPreconnected {c : ℂ | n34_mc_good x c} := by
  have h := Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [rank_real_complex]; exact Nat.one_lt_ofNat) (n37_good_compl_countable hx)
  rw [compl_compl] at h
  exact h.isPreconnected

lemma n37_slice {f : ℂ × ℂ → ℂ} {a c : ℂ} (h : DifferentiableAt ℂ f (a, c)) :
    DifferentiableAt ℂ (fun c' ↦ f (a, c')) c :=
  h.comp c ((differentiableAt_const a).prodMk differentiableAt_id)

lemma n37_Yrhs_diff (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ)
    {c : ℂ} (hg : n34_mc_good x c) :
    DifferentiableAt ℂ (fun c ↦ n37_Yrhs (fun a ↦ n34_mc_cJ x a c) x δ a c) c := by
  have hp2 : ‖n21_p x ^ 2‖ < 1 := by
    rw [norm_pow]; have := n21_p_norm_lt hx; nlinarith [norm_nonneg (n21_p x)]
  have hJ := n37_slice (n34_mc_cJ_diffAt hx (p := (a, c)) hg)
  have hν := n37_slice (n34_mc_nu_diff hx (a, c) hg)
  have hI := n37_I_diff hx hδ hδ'
  have hwt : Differentiable ℂ fun c ↦ n37_wt x c := by unfold n37_wt; fun_prop
  have hF : ∀ Z : ℂ, Differentiable ℂ fun c ↦ n37_F Z (n37_wt x c * n21_p x) (n21_p x ^ 2) :=
    fun Z ↦ (n37_F_diff hp2 Z).comp (hwt.mul_const _)
  have hI0 : DifferentiableAt ℂ (fun c ↦ n21_I x δ ((a - c) / z9_b x)) c :=
    (hI _).comp c (by fun_prop)
  have hI1 : DifferentiableAt ℂ (fun c ↦ n21_I x δ ((a - c - 1) / z9_b x)) c :=
    (hI _).comp c (by fun_prop)
  unfold n37_Yrhs n37_i0 n37_i1
  exact (hJ.sub ((((hwt c).mul (hν.mul hI1)).mul (hF _ c)))).add
    (((((hwt c).mul_const _).mul_const _).mul (hν.mul hI0)).mul (hF _ c))

/-- **Theorem Y for all `c₀` off the poles of `ν`**, with `𝒥 = n34_mc_cJ` (Proposition M (i) of
v35). -/
theorem n37_Y_all (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℂ)
    {c₀ : ℂ} (hg : n34_mc_good x c₀) :
    n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) =
      n37_Yrhs (fun a ↦ n34_mc_cJ x a c₀) x δ a c₀ := by
  set U := {c : ℂ | n34_mc_good x c}
  have hU := n37_good_open hx
  have hf : AnalyticOnNhd ℂ (fun c ↦ n37_F (cexp (2 * π * I * a)) (n34_l_yv x c) (z9_Q x)) U :=
    (((n37_F_diff (z9_norm_Q_lt_one hx) _).comp n34_mc_yv_diff).differentiableOn).analyticOnNhd
      hU
  have hgd : AnalyticOnNhd ℂ (fun c ↦ n37_Yrhs (fun a ↦ n34_mc_cJ x a c) x δ a c) U :=
    DifferentiableOn.analyticOnNhd
      (fun c hc ↦ (n37_Yrhs_diff hx hδ hδ' a hc).differentiableWithinAt) hU
  have h0 : (0 : ℂ) ∈ U := Or.inr (n34_mc_D0_zero hx)
  have heq : ∀ θ : ℝ, -(1 / 2) < θ → θ < 1 / 2 →
      n37_F (cexp (2 * π * I * a)) (n34_l_yv x (θ * x)) (z9_Q x) =
        n37_Yrhs (fun a ↦ n34_mc_cJ x a (θ * x)) x δ a (θ * x) := by
    intro θ h1 h2
    rw [n37_Y_theta hx hδ hδ' h1 h2 a]
    have hc := (n34_mc_propM_i hx).2.1 a (θ * x) δ 0 (n37_adm_theta hx hδ hδ' h1 h2)
      (n37_notP_theta hx θ)
    unfold n37_Yrhs n37_cJ34
    simp only [hc]
  have hfr : ∃ᶠ c in 𝓝[≠] (0 : ℂ),
      n37_F (cexp (2 * π * I * a)) (n34_l_yv x c) (z9_Q x) =
        n37_Yrhs (fun a ↦ n34_mc_cJ x a c) x δ a c := by
    rw [frequently_iff]
    intro S hS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hS
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 (z9_ne_zero hx)
    set θ : ℝ := min (1 / 4) (ε / (2 * ‖x‖))
    have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ1 : θ ≤ 1 / 4 := min_le_left _ _
    have hθ2 : θ ≤ ε / (2 * ‖x‖) := min_le_right _ _
    refine ⟨θ * x, hball ⟨?_, ?_⟩, heq θ (by linarith) (by linarith)⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hθ0.le]
      calc θ * ‖x‖ ≤ ε / (2 * ‖x‖) * ‖x‖ := by gcongr
        _ < ε := by field_simp; linarith
    · exact mul_ne_zero (by exact_mod_cast hθ0.ne') (z9_ne_zero hx)
  exact hf.eqOn_of_preconnected_of_frequently_eq hgd (n37_good_preconn hx) h0 hfr hg

/-! ### Theorem Y -/

/-- The bracket of Theorem Y:
`J(a₁/b; w̃) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃·p·T·I(a₁/b)·𝔉(−p²T, w̃p; p²)`. -/
def n37_Ybr (x : ℂ) (δ : ℝ) (a c₀ : ℂ) : ℂ :=
  n33_m_Jup x c₀ δ 0 ((a - c₀) / z9_b x) -
    n37_wt x c₀ * n21_I x δ ((a - c₀ - 1) / z9_b x) *
      n37_F (-n37_T x a) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2) +
    n37_wt x c₀ * n21_p x * n37_T x a * n21_I x δ ((a - c₀) / z9_b x) *
      n37_F (-(n21_p x ^ 2 * n37_T x a)) (n37_wt x c₀ * n21_p x) (n21_p x ^ 2)

/-- Theorem Y for admissible `c₀` with `κ = c₀ + x/2` off the poles `P` of `ν`. -/
theorem n37_thmY_offP (hx : 0 < x.im) {c₀ : ℂ} (hadm : n28_adm x c₀ δ 0)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (a : ℂ) :
    n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) =
      n34_l_nu x a c₀ * n37_Ybr x δ a c₀ := by
  have hδ' : δ < π / 2 - arg (z9_b x) := by
    have := hadm.2.1
    rwa [n34_l_g_n27_b hx, abs_of_pos (z9_arg_b hx).1] at this
  rw [n37_Y_all hx hadm.1 hδ' a (n34_mc_good_of hx hP)]
  unfold n37_Yrhs n37_i0 n37_i1 n37_Ybr
  simp only [(n34_mc_propM_i hx).2.1 a c₀ δ 0 hadm hP]
  ring

/-- Two points of `P` closer than `min(Im x, 1)` coincide. -/
lemma n37_P_sep (hx : 0 < x.im) {u v : ℂ} (hu : u ∈ n34_mc_P x) (hv : v ∈ n34_mc_P x)
    (h : ‖u - v‖ < min x.im 1) : u = v := by
  obtain ⟨m, n, rfl⟩ := hu
  obtain ⟨m', n', rfl⟩ := hv
  have him : |(m - m' : ℝ)| * x.im < x.im := by
    have := (abs_im_le_norm _).trans_lt (h.trans_le (min_le_left _ _))
    simp only [sub_im, add_im, mul_im, natCast_re, natCast_im, add_re, one_div, inv_re,
      inv_im] at this
    norm_num at this
    rw [show ((m : ℝ) + 1 / 2) * x.im - (m' + 1 / 2) * x.im = (m - m') * x.im by ring, abs_mul,
      abs_of_pos hx] at this
    exact this
  have hm : m = m' := by
    have h1 : |(m - m' : ℝ)| < 1 := by nlinarith
    have h2 : |((m : ℤ) - m' : ℤ)| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  subst hm
  have hre : |(n - n' : ℝ)| < 1 := by
    have := (abs_re_le_norm _).trans_lt (h.trans_le (min_le_right _ _))
    simp only [sub_re, add_re, mul_re, natCast_re] at this
    norm_num at this
    exact this
  have : n = n' := by
    have h2 : |((n : ℤ) - n' : ℤ)| < 1 := by exact_mod_cast hre
    rw [abs_lt] at h2
    omega
  rw [this]

/-- Theorem Y at an admissible `c₀` with `κ ∈ P` (a pole of `ν`), as a limit. -/
theorem n37_thmY_onP (hx : 0 < x.im) {c₀ : ℂ} (hadm : n28_adm x c₀ δ 0)
    (hP : c₀ + x / 2 ∈ n34_mc_P x) (a : ℂ) :
    Tendsto (fun c ↦ n34_l_nu x a c * n37_Ybr x δ a c) (𝓝[≠] c₀)
      (𝓝 (n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x))) := by
  have hcont : Continuous fun c ↦ n37_F (cexp (2 * π * I * a)) (n34_l_yv x c) (z9_Q x) :=
    ((n37_F_diff (z9_norm_Q_lt_one hx) _).comp n34_mc_yv_diff).continuous
  refine (hcont.tendsto c₀).mono_left nhdsWithin_le_nhds |>.congr' ?_
  have hopen : ∀ᶠ c in 𝓝 c₀, n28_adm x c δ 0 := by
    have h := (n34_l_g_adm_isOpen x 0 δ 0).mem_nhds ((n34_l_g_adm_zero_iff hx).2 hadm)
    filter_upwards [h] with c hc using (n34_l_g_adm_zero_iff hx).1 hc
  have hball : ∀ᶠ c in 𝓝 c₀, ‖c - c₀‖ < min x.im 1 := by
    have := Metric.ball_mem_nhds c₀ (lt_min hx one_pos)
    filter_upwards [this] with c hc using by rwa [Metric.mem_ball, dist_eq_norm] at hc
  filter_upwards [nhdsWithin_le_nhds hopen, nhdsWithin_le_nhds hball,
    self_mem_nhdsWithin] with c hc hd hne
  have hcP : c + x / 2 ∉ n34_mc_P x := by
    intro hc'
    apply hne
    rw [Set.mem_singleton_iff]
    have := n37_P_sep hx hc' hP (by rwa [show c + x / 2 - (c₀ + x / 2) = c - c₀ by ring])
    linear_combination this
  exact n37_thmY_offP hx hc hcP a

/-- **Theorem Y** of v34. Let `Im x > 0`, `a ∈ ℂ`, and let `c₀` be admissible: the line
`e^{−iδ}ℝ` through `0` passes between the kernel poles `s₋₁` and `s₀` (`n28_adm x c₀ δ 0`). Then
`𝔉(z, y; q) = ν(a)·[J(a₁/b; w̃) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃·p·T·I(a₁/b)·𝔉(−p²T, w̃p; p²)]`
with `z = e^{2πia}`, `y = −q·e^{2πic₀}`, `a₁ = a − c₀`, `w̃ = e^{2πic₀/x}`, `T = e^{πi(2a−1)/x}`,
`ν(a) = i·Φ_b(iκ/b)·e^{−πia}·e^{πic₀²/x − 2πiac₀/x}/(b·q^{1/8})`, `κ = c₀ + x/2`; at the poles
`κ ∈ P` of `ν` the formula holds as a limit `c → c₀`.

Scope: `𝔉` is `n37_F`, the bracket `n37_Ybr` with `J(·; w̃)` = `n33_m_Jup x c₀ δ 0` (`Φ_b` by its
product) and `I` = `n21_I x δ` on the same line, `ν` is `n34_l_nu` (`Φ_b(iκ/b)` continued off its
poles, `n34_l_Phi`), `P` is `n34_mc_P x` = `{(m + ½)x + n + ½ : m, n ≥ 0}`. The limit is taken
over all `c ≠ c₀` near `c₀` (these are admissible and off `P`). The proof differs from the
text's: the upper route is carried out for `c₀ = θx`, `|θ| < ½` (`n37_Y_theta`), and the identity
theorem in `c₀` is applied on the complement of a countable set with `𝒥` of Proposition M (i)
of v35 (`n37_Y_all`).
[formalises: v34 Theorem Y] -/
theorem n37_thmY (hx : 0 < x.im) {c₀ : ℂ} (hadm : n28_adm x c₀ δ 0) (a : ℂ) :
    (c₀ + x / 2 ∉ n34_mc_P x →
      n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) =
        n34_l_nu x a c₀ * n37_Ybr x δ a c₀) ∧
    (c₀ + x / 2 ∈ n34_mc_P x →
      Tendsto (fun c ↦ n34_l_nu x a c * n37_Ybr x δ a c) (𝓝[≠] c₀)
        (𝓝 (n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x)))) :=
  ⟨fun hP ↦ n37_thmY_offP hx hadm hP a, fun hP ↦ n37_thmY_onP hx hadm hP a⟩

end MockTheta.N37
