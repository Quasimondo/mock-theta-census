module

public import MockTheta.N76MContour
public import MockTheta.N76MBorel
public import MockTheta.N76FLemP298
import Mathlib.Tactic

/-!
# Phase and amplitude at the conjugate saddle `û^σ = π − i·log φ`

In the variable `v = w − û^σ`: the phase `Ψ(v) = −f̃(û^σ + v)` and the amplitudes
`𝔞_k(v) = A(û^σ + v)·e_k(q(e^{i(û^σ+v)}))` (`n76_ma`) are those of the recipe (R) at
`w₀ = e^{iû^σ} = −φ`, `y₀ = w₀/(1 − w₀) = −1/φ`, so the coefficients `c_j` of Lemma P190 are
`A(û^σ)·c_j(−1/φ)` (`n76_m_lapCoef`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric PowerSeries
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.V190

/-- `w₀ = e^{iû^σ} = −φ`. -/
def n76_mw0 : ℂ := -(goldenRatio : ℂ)

/-- `log A(û^σ + x) = i(û^σ + x)/2 − log(1 − w₀e^{ix})/2`. -/
def n76_mg (x : ℂ) : ℂ := I * (n76_kk_u + x) / 2 - Complex.log (1 - n76_mw0 * cexp (I * x)) / 2

/-- `𝔞_k(x) = A(û^σ + x)·e_k(q(w₀e^{ix}))`. -/
def n76_ma (k : ℕ) (x : ℂ) : ℂ := cexp (n76_mg x) * eRec (qf (n76_mw0 * cexp (I * x))) k

/-- `Ψ(v) = −f̃(û^σ + v)`. -/
def n76_mPsi (v : ℂ) : ℂ := -n76_kk_F (n76_kk_u + v)

/-- `{x : û^σ + x ∈ strip}`. -/
def n76_mWd : Set ℂ := {x | n76_kk_u + x ∈ n76_kk_strip}

lemma n76_m_isOpen_Wd : IsOpen n76_mWd :=
  n76_kk_isOpen_strip.preimage (by fun_prop)

lemma n76_m_Wd_nhds : n76_mWd ∈ 𝓝 (0 : ℂ) :=
  n76_m_isOpen_Wd.mem_nhds (by simp [n76_mWd, n76_kk_u_strip])

lemma n76_m_w0_exp (x : ℂ) : n76_mw0 * cexp (I * x) = cexp (I * (n76_kk_u + x)) := by
  rw [mul_add, Complex.exp_add, n76_kk_exp_u, n76_mw0]

lemma n76_m_y0 : n76_mw0 / (1 - n76_mw0) = -1 / goldenRatio := by
  rw [n76_mw0, sub_neg_eq_add, ← n76_conj_phi]

lemma n76_m_slit_w0 : 1 - n76_mw0 ∈ slitPlane := by
  rw [n76_mw0, sub_neg_eq_add, show (1 : ℂ) + goldenRatio = ((1 + goldenRatio : ℝ) : ℂ) by
    push_cast; ring]
  exact ofReal_mem_slitPlane.2 (by linarith [goldenRatio_pos])

lemma n76_m_w0_ne : n76_mw0 ≠ 1 := fun h ↦ by
  have := n76_m_slit_w0; rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl

lemma n76_m_slit {x : ℂ} (hx : x ∈ n76_mWd) : 1 - n76_mw0 * cexp (I * x) ∈ slitPlane := by
  rw [n76_m_w0_exp]; exact n76_kk_slit hx

lemma n76_m_notS2pi {x : ℂ} (hx : x ∈ n76_mWd) : n76_kk_u + x ∉ S2pi := by
  rintro ⟨k, hk⟩
  have h := hx
  simp only [n76_mWd, n76_kk_strip, mem_ofPred_eq] at h
  rw [← hk] at h
  simp only [mul_re, ofReal_re, intCast_re, ofReal_im, intCast_im, mul_zero, sub_zero, re_ofNat,
    im_ofNat] at h
  have hp := Real.pi_pos
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith [h.1]
  · simp at h
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [h.2]

lemma n76_m_Aamp_eq {x : ℂ} (hx : x ∈ n76_mWd) : Aamp (n76_kk_u + x) = cexp (n76_mg x) := by
  have hne : 1 - cexp (I * (n76_kk_u + x)) ≠ 0 := slitPlane_ne_zero (n76_kk_slit hx)
  rw [Aamp, cpow_def_of_ne_zero hne, ← Complex.exp_add, n76_mg, n76_m_w0_exp]
  congr 1; ring

lemma n76_m_ma_eq {x : ℂ} (hx : x ∈ n76_mWd) (k : ℕ) :
    n76_ma k x = Aamp (n76_kk_u + x) * n76_mConv (n76_kk_u + x) k := by
  rw [n76_ma, n76_m_Aamp_eq hx, n76_m_borel (n76_m_notS2pi hx), n76_m_w0_exp]

lemma n76_m_g_diff : DifferentiableOn ℂ n76_mg n76_mWd := fun x hx ↦ by
  have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.log (1 - n76_mw0 * cexp (I * x))) x :=
    (by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦ 1 - n76_mw0 * cexp (I * x)) x).clog
      (n76_m_slit hx)
  exact ((by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦ I * (n76_kk_u + x) / 2) x).sub
    (h1.div_const 2)).differentiableWithinAt

lemma n76_m_ma_diff (k : ℕ) : DifferentiableOn ℂ (n76_ma k) n76_mWd := by
  have h2 : DifferentiableOn ℂ (fun x ↦ eRec (qf (n76_mw0 * cexp (I * x))) k) n76_mWd := by
    have e : (fun x ↦ eRec (qf (n76_mw0 * cexp (I * x))) k) =
        (fun v ↦ eRec (qf (cexp (I * v))) k) ∘ fun x ↦ n76_kk_u + x := by
      funext x; simp only [Function.comp, n76_m_w0_exp]
    rw [e]
    exact (n76_m_diff_eRec k).comp (by fun_prop) fun x hx ↦ n76_m_notS2pi hx
  exact (n76_m_g_diff.cexp).mul h2

lemma n76_m_hasDerivAt_Psi {v : ℂ} (hv : v ∈ n76_mWd) :
    HasDerivAt n76_mPsi (-n76_kk_FD (n76_kk_u + v)) v := by
  have h := (n76_kk_hasDerivAt_F hv).comp v ((hasDerivAt_id v).const_add n76_kk_u)
  rw [mul_one] at h
  exact h.neg

lemma n76_m_Psi_diff : DifferentiableOn ℂ n76_mPsi n76_mWd := fun _ hv ↦
  (n76_m_hasDerivAt_Psi hv).differentiableAt.differentiableWithinAt

lemma n76_m_Psi_an : AnalyticAt ℂ n76_mPsi 0 :=
  n76_m_Psi_diff.analyticAt n76_m_Wd_nhds

lemma n76_m_ma_an (k : ℕ) : AnalyticAt ℂ (n76_ma k) 0 :=
  (n76_m_ma_diff k).analyticAt n76_m_Wd_nhds

lemma n76_m_Psi0 : n76_mPsi 0 = 0 := by simp [n76_mPsi, n76_kk_F_u]

lemma n76_m_Psi1 : deriv n76_mPsi 0 = 0 := by
  rw [(n76_m_hasDerivAt_Psi (mem_of_mem_nhds n76_m_Wd_nhds)).deriv, add_zero, n76_kk_FD_u,
    neg_zero]

/-- `β = −Φ″(y₀) = 1 − 1/(2φ)`. -/
lemma n76_m_beta : -PhiPP (n76_mw0 / (1 - n76_mw0)) = 1 - 1 / (2 * (goldenRatio : ℂ)) := by
  rw [n76_m_y0, PhiPP]; ring

lemma n76_m_Psi2 : deriv (deriv n76_mPsi) 0 = -(-PhiPP (n76_mw0 / (1 - n76_mw0))) := by
  have hd : deriv n76_mPsi =ᶠ[𝓝 0] fun v ↦ -n76_kk_FD (n76_kk_u + v) := by
    filter_upwards [n76_m_Wd_nhds] with v hv using (n76_m_hasDerivAt_Psi hv).deriv
  rw [hd.deriv_eq]
  have h0 : n76_kk_u + 0 ∈ n76_kk_strip := by simpa using n76_kk_u_strip
  have h := (n76_kk_hasDerivAt_FD h0).comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add n76_kk_u)
  rw [mul_one, add_zero] at h
  have h' : HasDerivAt (fun v ↦ -n76_kk_FD (n76_kk_u + v)) (-n76_kk_F2 n76_kk_u) 0 := h.neg
  rw [h'.deriv, n76_kk_F2_u, n76_m_beta]

/-- **The recipe at the conjugate saddle**: `c_j = A(û^σ)·c_j(−1/φ)`. -/
theorem n76_m_lapCoef (j : ℕ) :
    lapCoef n76_mPsi (-PhiPP (n76_mw0 / (1 - n76_mw0))) n76_ma j =
      Aamp n76_kk_u * cR (-1 / goldenRatio) j := by
  have hd : ∀ᶠ x in 𝓝 0, HasDerivAt n76_mPsi ((π - n76_kk_u) - x -
      I / 2 * Complex.log (1 - n76_mw0 * cexp (I * x))) x := by
    filter_upwards [n76_m_Wd_nhds] with x hx
    convert n76_m_hasDerivAt_Psi hx using 1
    rw [n76_kk_FD, n76_m_w0_exp]; ring
  have hχ := tay_chi_eq n76_m_slit_w0 n76_m_Psi_an n76_m_Psi0 n76_m_Psi1 hd
  have hg : AnalyticAt ℂ n76_mg 0 := n76_m_g_diff.analyticAt n76_m_Wd_nhds
  have hdg : ∀ᶠ x in 𝓝 0, HasDerivAt n76_mg (I / 2 * (1 + Lw n76_mw0 0 x)) x := by
    filter_upwards [eventually_slit n76_m_slit_w0] with x hx
    have h1 : HasDerivAt (fun x ↦ I * (n76_kk_u + x) / 2) (I / 2) x := by
      have := (((hasDerivAt_id' x).const_add n76_kk_u).const_mul I).div_const 2
      rw [mul_one] at this; exact this
    have h2 : HasDerivAt n76_mg (I / 2 - -I * Lw n76_mw0 0 x / 2) x :=
      h1.sub ((hasDerivAt_logw hx).div_const 2)
    convert h2 using 1; ring
  have ha : ∀ k, tay (n76_ma k) = C (Aamp n76_kk_u) *
      rescale I (ampR (n76_mw0 / (1 - n76_mw0)) k) := fun k ↦ by
    have e : n76_ma k = fun x ↦ cexp (n76_mg x) * eRec (qf (n76_mw0 * cexp (I * x))) k := rfl
    rw [e, tay_amp_eq n76_m_w0_ne hg hdg, ← n76_m_Aamp_eq (mem_of_mem_nhds n76_m_Wd_nhds),
      add_zero]
  have hca : AnalyticAt ℂ (chi n76_mPsi (-PhiPP (n76_mw0 / (1 - n76_mw0)))) 0 :=
    analyticAt_chi n76_m_Psi_an
  rw [lapCoef_eq_cR hca n76_m_ma_an hχ ha j, n76_m_y0]

end MockTheta.N76
