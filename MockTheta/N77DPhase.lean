module

public import MockTheta.N77DMorse
public import MockTheta.N76MBorel
import Mathlib.Tactic

/-!
# The recipe (R) at an arbitrary saddle

Setting of v230 §1: near `û₀` (with `z₀ = e^{iû₀} ≠ 1`, `y₀ = z₀/(1 − z₀)`) a phase `𝚽` with
`𝚽′(û₀) = 0` and `𝚽″ = −1 − y/2` (`y = e^{iû}/(1 − e^{iû})`), and an amplitude `𝐀` with
`𝐀′ = (i/2)(1 + y)𝐀`, `𝐀(û₀) ≠ 0`. Every branch of `−û²/2 + Li₂(e^{iû})/2 + ℓ(û)` (`ℓ` of degree
`≤ 1`) and of `c·e^{iû/2}(1 − e^{iû})^{−1/2}` is of this kind. In the variable `v = û − û₀` the
coefficients of Lemma P190 of v190 with the amplitudes `𝐀(û₀ + v)·Σ_{i≤k}ε_i(1/8)^{k−i}/(k−i)!`
are `𝐀(û₀)·c_k(y₀)` (`n77_lapCoef_saddle`).
-/

@[expose] public section

open Complex Filter Topology PowerSeries Set

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76

/-- `y = e^{iw}/(1 − e^{iw})`. -/
def n77_y (w : ℂ) : ℂ := cexp (I * w) / (1 - cexp (I * w))

/-- The phase: if `Ψ(0) = Ψ′(0) = 0` and `Ψ″(x) = −1 − Li₀(w₀e^{ix})/2` near `0`, then
`χ = Ψ + βv²/2` (`β = −Φ″(y₀)`) has the Taylor series `χ_R(iv)`. -/
lemma n77_tay_chi {Ψ : ℂ → ℂ} {w0 : ℂ} (hw : w0 ≠ 1) (hΨ : AnalyticAt ℂ Ψ 0)
    (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0)
    (hd : deriv (deriv Ψ) =ᶠ[𝓝 0] fun x ↦ -1 + (-1 / 2) * Lw w0 0 x) :
    tay (chi Ψ (-PhiPP (w0 / (1 - w0)))) = rescale I (chiR (w0 / (1 - w0))) := by
  set y0 := w0 / (1 - w0)
  have hL := analyticAt_Lw hw 0
  have hT2 : tay (deriv (deriv Ψ)) = C (-1) + C (-1 / 2) * rescale I (PS y0 0) := by
    rw [tay_congr hd, tay_add analyticAt_const (by fun_prop), tay_const, tay_const_mul,
      tay_Lw hw, LS_eq]
  have hchi : chi Ψ (-PhiPP y0) = fun v ↦ Ψ v + (-PhiPP y0 / 2) * v ^ 2 := by
    funext v; simp only [chi]; ring
  have hTc : tay (chi Ψ (-PhiPP y0)) = tay Ψ + C (-PhiPP y0 / 2) * X ^ 2 := by
    rw [hchi, tay_add hΨ (by fun_prop), tay_const_mul, tay_pow (f := fun x ↦ x) (by fun_prop),
      tay_id]
  have hL0 : pN 0 y0 = y0 := by simp [pN, dN_zero_right]
  ext p
  rw [hTc, map_add, coeff_C_mul, coeff_X_pow, coeff_rescale, chiR, coeff_mk]
  rcases p with _ | _ | _ | p
  · simp [coeff_tay, h0]
  · rw [coeff_tay_succ, coeff_tay]; simp [h1]
  · rw [coeff_tay_succ, coeff_tay_succ, hT2, map_add, coeff_C, coeff_C_mul, coeff_rescale, PS,
      coeff_mk]
    simp [PhiPP, hL0]
    ring
  · rw [coeff_tay_succ, coeff_tay_succ, hT2, map_add, coeff_C, coeff_C_mul, coeff_rescale, PS,
      coeff_mk]
    have e3 : ¬ (p + 3 < 3) := by omega
    simp only [show p + 1 + 1 + 1 = p + 3 by ring, e3, ite_false, show p + 3 - 2 = p + 1 by omega,
      show p + 1 ≠ 0 by omega, show p + 3 ≠ 2 by omega, mul_zero, add_zero, zero_add]
    have hfact : ((p + 3).factorial : ℂ) = ((p : ℂ) + 3) * ((p : ℂ) + 2) * (p + 1).factorial := by
      rw [show p + 3 = p + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf : ((p + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hp2 : (p : ℂ) + 2 ≠ 0 := by norm_cast
    have hp3 : (p : ℂ) + 3 ≠ 0 := by norm_cast
    rw [hfact, show p + 3 = (p + 1) + 2 by ring, pow_add I (p + 1) 2, I_sq]
    have e1 : ((p + 1 : ℕ) : ℂ) + 1 = p + 2 := by push_cast; ring
    have e2 : ((p + 2 : ℕ) : ℂ) + 1 = p + 3 := by push_cast; ring
    rw [e1, e2]
    field_simp

/-! ### The setting -/

/-- The hypotheses on the phase `𝚽` (with `𝚽₁ = 𝚽′`) and the amplitude `𝐀` near `û₀`. -/
structure n77_Sad (Φ Φ1 A : ℂ → ℂ) (u0 : ℂ) (V : Set ℂ) : Prop where
  isOpen : IsOpen V
  mem : u0 ∈ V
  ne_one : ∀ w ∈ V, cexp (I * w) ≠ 1
  hasDerivPhi : ∀ w ∈ V, HasDerivAt Φ (Φ1 w) w
  hasDerivPhi1 : ∀ w ∈ V, HasDerivAt Φ1 (-1 - n77_y w / 2) w
  crit : Φ1 u0 = 0
  hasDerivA : ∀ w ∈ V, HasDerivAt A (I / 2 * (1 + n77_y w) * A w) w
  A_ne : A u0 ≠ 0

section Sad

variable {Φ Φ1 A : ℂ → ℂ} {u0 : ℂ} {V : Set ℂ} (h : n77_Sad Φ Φ1 A u0 V)
include h

lemma n77_sad_nhds : ∀ᶠ x in 𝓝 (0 : ℂ), u0 + x ∈ V := by
  have hc : Continuous fun x : ℂ ↦ u0 + x := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds (by simpa using h.mem))

omit h in
lemma n77_sad_w0 (x : ℂ) : cexp (I * u0) * cexp (I * x) = cexp (I * (u0 + x)) := by
  rw [← Complex.exp_add]; ring_nf

omit h in
lemma n77_sad_Lw (x : ℂ) : Lw (cexp (I * u0)) 0 x = n77_y (u0 + x) := by
  rw [Lw, Lneg_zero, n77_sad_w0, n77_y]

lemma n77_sad_w0_ne : cexp (I * u0) ≠ 1 := h.ne_one u0 h.mem

lemma n77_sad_Phi_an : AnalyticAt ℂ Φ u0 := by
  have hd : DifferentiableOn ℂ Φ V := fun w hw ↦
    (h.hasDerivPhi w hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (h.isOpen.mem_nhds h.mem)

lemma n77_sad_A_an : AnalyticAt ℂ A u0 := by
  have hd : DifferentiableOn ℂ A V := fun w hw ↦
    (h.hasDerivA w hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (h.isOpen.mem_nhds h.mem)

/-- `Ψ(v) = 𝚽(û₀ + v) − 𝚽(û₀)`. -/
def n77_Psi (Φ : ℂ → ℂ) (u0 : ℂ) (v : ℂ) : ℂ := Φ (u0 + v) - Φ u0

omit h in
lemma n77_Psi_zero : n77_Psi Φ u0 0 = 0 := by simp [n77_Psi]

lemma n77_Psi_an : AnalyticAt ℂ (n77_Psi Φ u0) 0 := by
  have hΦ : AnalyticAt ℂ Φ (u0 + 0) := by rw [add_zero]; exact n77_sad_Phi_an h
  have : AnalyticAt ℂ (fun v ↦ Φ (u0 + v)) 0 := hΦ.comp (by fun_prop)
  exact this.sub analyticAt_const

lemma n77_Psi_deriv : deriv (n77_Psi Φ u0) =ᶠ[𝓝 0] fun x ↦ Φ1 (u0 + x) := by
  filter_upwards [n77_sad_nhds h] with x hx
  have h1 := (h.hasDerivPhi _ hx).comp x ((hasDerivAt_id x).const_add u0)
  rw [mul_one] at h1
  exact (h1.sub_const (Φ u0)).deriv

lemma n77_Psi_deriv2 : deriv (deriv (n77_Psi Φ u0)) =ᶠ[𝓝 0] fun x ↦ -1 - n77_y (u0 + x) / 2 := by
  have hd := n77_Psi_deriv h
  have hev : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ᶠ z in 𝓝 x, u0 + z ∈ V := (n77_sad_nhds h).eventually_nhds
  filter_upwards [n77_sad_nhds h, hev, hd.eventually_nhds] with x hx hx' hdx
  have hdx' : deriv (n77_Psi Φ u0) =ᶠ[𝓝 x] fun z ↦ Φ1 (u0 + z) := hdx
  rw [hdx'.deriv_eq]
  have h1 := (h.hasDerivPhi1 _ hx).comp x ((hasDerivAt_id x).const_add u0)
  rw [mul_one] at h1
  exact h1.deriv

lemma n77_Psi_deriv0 : deriv (n77_Psi Φ u0) 0 = 0 := by
  rw [(n77_Psi_deriv h).eq_of_nhds, add_zero, h.crit]

lemma n77_Psi_deriv20 : deriv (deriv (n77_Psi Φ u0)) 0 = -(1 + n77_y u0 / 2) := by
  rw [(n77_Psi_deriv2 h).eq_of_nhds, add_zero]; ring

/-- The amplitude `𝔞_k(v) = 𝐀(û₀ + v)·Σ_{i≤k}ε_i(û₀ + v)(1/8)^{k−i}/(k−i)!`. -/
def n77_amp (A : ℂ → ℂ) (u0 : ℂ) (k : ℕ) (v : ℂ) : ℂ := A (u0 + v) * n76_mConv (u0 + v) k

lemma n77_notS2pi {w : ℂ} (hw : w ∈ V) : w ∉ S2pi := fun hm ↦
  h.ne_one w hw ((n76_m_mem_S2pi_iff w).1 hm)

lemma n77_amp_an (k : ℕ) : AnalyticAt ℂ (n77_amp A u0 k) 0 := by
  have hA : AnalyticAt ℂ A (u0 + 0) := by rw [add_zero]; exact n77_sad_A_an h
  have h1 : AnalyticAt ℂ (fun v ↦ A (u0 + v)) 0 := hA.comp (by fun_prop)
  have hm : u0 + 0 ∈ S2piᶜ := by rw [add_zero]; exact n77_notS2pi h h.mem
  have h2 : AnalyticAt ℂ (fun v ↦ n76_mConv v k) (u0 + 0) :=
    (n76_m_diff_conv k).analyticAt (n76_m_isOpen_compl.mem_nhds hm)
  exact h1.mul (h2.comp (by fun_prop))

/-- **The recipe (R) at the saddle**: `c_k = 𝐀(û₀)·c_k(y₀)`. -/
theorem n77_lapCoef_saddle (j : ℕ) :
    lapCoef (n77_Psi Φ u0) (1 + n77_y u0 / 2) (n77_amp A u0) j = A u0 * cR (n77_y u0) j := by
  set w0 := cexp (I * u0)
  have hw := n77_sad_w0_ne h
  have hy : w0 / (1 - w0) = n77_y u0 := rfl
  have hβ : 1 + n77_y u0 / 2 = -PhiPP (w0 / (1 - w0)) := by rw [hy, PhiPP]; ring
  have hΨ := n77_Psi_an h
  -- the phase
  have hχ : tay (chi (n77_Psi Φ u0) (-PhiPP (w0 / (1 - w0)))) = rescale I (chiR (w0 / (1 - w0)))
    := by
    refine n77_tay_chi hw hΨ n77_Psi_zero (n77_Psi_deriv0 h) ?_
    filter_upwards [n77_Psi_deriv2 h] with x hx
    rw [hx, n77_sad_Lw]; ring
  -- the amplitude: `𝐀(û₀ + v) = 𝐀(û₀)e^{g(v)}` with `g = log(𝐀(û₀ + v)/𝐀(û₀))`
  have hA0 := h.A_ne
  have hAan : AnalyticAt ℂ (fun v ↦ A (u0 + v) / A u0) 0 := by
    have hA : AnalyticAt ℂ A (u0 + 0) := by rw [add_zero]; exact n77_sad_A_an h
    have h1 : AnalyticAt ℂ (fun v ↦ A (u0 + v)) 0 := hA.comp (by fun_prop)
    exact h1.div analyticAt_const hA0
  have hr1 : (fun v ↦ A (u0 + v) / A u0) 0 ∈ slitPlane := by
    simp only [add_zero, div_self hA0]; exact one_mem_slitPlane
  set g : ℂ → ℂ := fun v ↦ Complex.log (A (u0 + v) / A u0)
  have hg : AnalyticAt ℂ g 0 := hAan.clog hr1
  have hslit : ∀ᶠ v in 𝓝 (0 : ℂ), A (u0 + v) / A u0 ∈ slitPlane :=
    hAan.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hr1)
  have hexp : ∀ᶠ v in 𝓝 (0 : ℂ), A (u0 + v) = A u0 * cexp (g v) := by
    filter_upwards [hslit] with v hv
    simp only [g]
    rw [Complex.exp_log (slitPlane_ne_zero hv)]; field_simp
  have hdg : ∀ᶠ x in 𝓝 0, HasDerivAt g (I / 2 * (1 + Lw w0 0 x)) x := by
    filter_upwards [hslit, n77_sad_nhds h] with x hx hxV
    have hAd := (h.hasDerivA _ hxV).comp x ((hasDerivAt_id x).const_add u0)
    rw [mul_one] at hAd
    have hAd' : HasDerivAt (fun t ↦ A (u0 + t)) (I / 2 * (1 + n77_y (u0 + x)) * A (u0 + x)) x :=
      hAd
    have hl := (hAd'.div_const (A u0)).clog hx
    convert hl using 1
    have hne : A (u0 + x) ≠ 0 := fun h0 ↦ by simp [h0] at hx
    rw [n77_sad_Lw]
    field_simp
  have hamp : ∀ k, tay (n77_amp A u0 k) = C (A u0) * rescale I (ampR (w0 / (1 - w0)) k) := by
    intro k
    have he : n77_amp A u0 k =ᶠ[𝓝 0] fun x ↦ A u0 * (cexp (g x) * eRec (qf (w0 * cexp (I * x))) k)
        := by
      filter_upwards [hexp, n77_sad_nhds h] with x hx hxV
      simp only [n77_amp]
      rw [hx, n76_m_borel (n77_notS2pi h hxV), n77_sad_w0]; ring
    rw [tay_congr he, tay_const_mul, tay_amp_eq hw hg hdg]
    simp only [g, add_zero, div_self hA0, Complex.log_one, Complex.exp_zero, map_one, one_mul]
    rfl
  rw [hβ, lapCoef_eq_cR (analyticAt_chi hΨ) (n77_amp_an h) hχ hamp, hy]

end Sad

end MockTheta.N77
