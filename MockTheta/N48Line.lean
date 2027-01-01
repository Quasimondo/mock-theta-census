module

public import MockTheta.N48Base
public import MockTheta.N44C80
import Mathlib.Tactic

/-!
# The saddle point of `G^ξ_c` on the line `ℝ + iL/3` (v216 Lemma P264 (a))

For `ξ` a primitive cube root of unity, `c³ = 1`, `|c| = 1`, `u₀ = iL/3` (`L = log φ`) and
`τ = t(1 + iσ)`, `|σ| ≤ 1`: on the line `ℝ + iL/3` the point `w = c·e^{iũ}` has `|w| = φ^{−1/3}`,
so `|1 − wξ^r| ≥ 1 − φ^{−1/3}` and the amplitude expansion (`n48_AmpHyp`, a hypothesis here) holds
uniformly on the whole line. The phase is `Φ^{(3)}_1(u₀ + v) = π²/180 + Ψ(v)`,
`Ψ(v) = Ψ₁(3v)/9` (`n48_dPhi_eq`), so `Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −(1 + φ/2)` and the bounds of
Lemma P187 (c) scale. Laplace's method (`laplace_bound_J`) on `|v| ≤ 1` and the Gaussian bound on
the rest of the line give `G^ξ_c(τ) = e^{π²/(180τ)}·𝔠·(Σ_{j<J} b_jτ^j + O(|τ|^J))`
(`n48_line_saddle`), `𝔠 = (1 + φ/2)^{−1/2}·e^{iu₀/2}·e^{q₀(c·φ^{−1/3})}` (`n48_dK_eq`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N48

open MockTheta.V189 MockTheta.V190

/-! ### Definitions -/

/-- `u₀ = iL/3`, `L = log φ`. -/
def n48_du0 : ℂ := (Real.log goldenRatio / 3 : ℝ) * I

/-- `w(x) = c·e^{i(u₀ + x)}`. -/
def n48_dw (c x : ℂ) : ℂ := c * cexp (I * (n48_du0 + x))

/-- The amplitude coefficients `𝔞_k(x) = e^{i(u₀ + x)/2}·e^{q₀(w)}·e_k(w)`, `w = c·e^{i(u₀ + x)}`.
-/
def n48_da (ξ c : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  cexp (I * (n48_du0 + x) / 2) * cexp (n48_qc 3 ξ (n48_dw c x) 0) *
    eRec (n48_qe 3 ξ (n48_dw c x)) k

/-- The phase `Ψ(x) = Ψ₁(3x)/9 = Φ^{(3)}_1(u₀ + x) − π²/180`. -/
def n48_dPsi (x : ℂ) : ℂ := V189.Psi1 (3 * x) / 9

/-- The coefficients `b_j = c_j/c₀` (`c_j` those of Lemma P190). -/
def n48_db (ξ c : ℂ) (j : ℕ) : ℂ :=
  lapCoef n48_dPsi (1 + goldenRatio / 2) (n48_da ξ c) j / n48_da ξ c 0 0

/-- The constant `𝔠 = (1 + φ/2)^{−1/2}·𝔞₀(0)`. -/
def n48_dK (ξ c : ℂ) : ℂ := ((√(1 / (1 + goldenRatio / 2)) : ℝ) : ℂ) * n48_da ξ c 0 0

/-- The amplitude `e^{iũ/2}·e^{τ/8 + LA(w, 1, τ)}` on the line, `ũ = u₀ + v`. -/
def n48_dA (ξ c : ℂ) (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (I * (n48_du0 + v) / 2) * cexp (τ / 8 + n48_LA 3 ξ (n48_dw c v) 1 τ)

/-- `φ^{−1/3} = e^{−L/3}`. -/
def n48_dr : ℝ := Real.exp (-(Real.log goldenRatio / 3))

/-! ### Elementary facts -/

lemma n48_dr_pos : 0 < n48_dr := Real.exp_pos _

lemma n48_dr_lt_one : n48_dr < 1 := Real.exp_lt_one_iff.2 (by linarith [L_pos])

lemma n48_dr_eq : n48_dr = goldenRatio ^ (-(1 / 3 : ℝ)) := by
  rw [n48_dr, Real.rpow_def_of_pos goldenRatio_pos]; congr 1; ring

lemma n48_dexp_du0 : cexp (I * n48_du0) = ((n48_dr : ℝ) : ℂ) := by
  rw [n48_dr, Complex.ofReal_exp]; congr 1; simp only [n48_du0]; push_cast; ring_nf
  rw [I_sq]; ring

lemma n48_dnorm_dw (c x : ℂ) :
    ‖n48_dw c x‖ = ‖c‖ * Real.exp (-(Real.log goldenRatio / 3 + x.im)) := by
  rw [n48_dw, norm_mul, Complex.norm_exp]; congr 2; simp [n48_du0]

lemma n48_dnorm_dw_real {c : ℂ} (hc : ‖c‖ = 1) (v : ℝ) : ‖n48_dw c v‖ = n48_dr := by
  rw [n48_dnorm_dw, hc, one_mul, n48_dr]; simp

lemma n48_dslit {ξ w : ℂ} (hξ : ‖ξ‖ = 1) (hw : ‖w‖ < 1) (r : ℕ) : 1 - w * ξ ^ r ∈ slitPlane := by
  rw [sub_eq_add_neg]
  refine mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul, norm_pow, hξ, one_pow, mul_one]; exact hw

lemma n48_ddifferentiableAt_da {ξ c : ℂ} (hξ : ‖ξ‖ = 1) (k : ℕ) {x : ℂ} (hx : ‖n48_dw c x‖ < 1) :
    DifferentiableAt ℂ (n48_da ξ c k) x := by
  have hs : ∀ r < 3, 1 - n48_dw c x * ξ ^ r ∈ slitPlane := fun r _ ↦ n48_dslit hξ hx r
  have hw : DifferentiableAt ℂ (n48_dw c) x := by unfold n48_dw; fun_prop
  have h1 : DifferentiableAt ℂ (fun y ↦ n48_qc 3 ξ (n48_dw c y) 0) x :=
    DifferentiableAt.comp (g := fun w ↦ n48_qc 3 ξ w 0) x (n48_differentiableAt_qc 3 hs 0) hw
  have h2 : DifferentiableAt ℂ (fun y ↦ eRec (n48_qe 3 ξ (n48_dw c y)) k) x :=
    DifferentiableAt.comp (g := fun w ↦ eRec (n48_qe 3 ξ w) k) x
      (n48_differentiableAt_eRec 3 hs k) hw
  have h3 : DifferentiableAt ℂ (fun y ↦ cexp (I * (n48_du0 + y) / 2)) x := by fun_prop
  exact (h3.mul h1.cexp).mul h2

lemma n48_disOpen_dw (c : ℂ) : IsOpen {x : ℂ | ‖n48_dw c x‖ < 1} :=
  isOpen_lt (by unfold n48_dw; fun_prop) continuous_const

lemma n48_danalyticAt_da {ξ c : ℂ} (hξ : ‖ξ‖ = 1) (hc : ‖c‖ = 1) (k : ℕ) :
    AnalyticAt ℂ (n48_da ξ c k) 0 :=
  DifferentiableOn.analyticAt (s := {x : ℂ | ‖n48_dw c x‖ < 1})
    (fun _ hx ↦ (n48_ddifferentiableAt_da hξ k hx).differentiableWithinAt)
    ((n48_disOpen_dw c).mem_nhds (by
      have := n48_dnorm_dw_real hc 0
      simp only [Complex.ofReal_zero] at this
      simp only [Set.mem_ofPred_eq, this]; exact n48_dr_lt_one))

lemma n48_dcontinuous_da {ξ c : ℂ} (hξ : ‖ξ‖ = 1) (hc : ‖c‖ = 1) (k : ℕ) :
    Continuous fun v : ℝ ↦ n48_da ξ c k v :=
  continuous_iff_continuousAt.2 fun v ↦
    (n48_ddifferentiableAt_da hξ k (by rw [n48_dnorm_dw_real hc]; exact n48_dr_lt_one)
      ).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma n48_da_zero_zero (ξ c : ℂ) : n48_da ξ c 0 0 =
    cexp (I * n48_du0 / 2) * cexp (n48_qc 3 ξ (c * cexp (I * n48_du0)) 0) := by
  simp [n48_da, n48_dw, eRec_zero]

lemma n48_da_zero_ne (ξ c : ℂ) : n48_da ξ c 0 0 ≠ 0 := by
  rw [n48_da_zero_zero]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The constant: `𝔠 = (1 + φ/2)^{−1/2}·e^{iu₀/2}·e^{q₀(w₀)}`, `w₀ = c·φ^{−1/3}`. -/
lemma n48_dK_eq (ξ c : ℂ) : n48_dK ξ c = ((√(1 / (1 + goldenRatio / 2)) : ℝ) : ℂ) *
    cexp (I * n48_du0 / 2) *
      cexp (n48_qc 3 ξ (c * ((goldenRatio ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) 0) := by
  rw [n48_dK, n48_da_zero_zero, n48_dexp_du0, n48_dr_eq]; ring

lemma n48_dlapCoef_zero (ξ c : ℂ) :
    lapCoef n48_dPsi (1 + goldenRatio / 2) (n48_da ξ c) 0 = n48_da ξ c 0 0 := by
  simp [lapCoef, lapIdx, lapTerm, qc, tcoef, Finset.filter_singleton]

lemma n48_db_zero (ξ c : ℂ) : n48_db ξ c 0 = 1 := by
  rw [n48_db, n48_dlapCoef_zero, div_self (n48_da_zero_ne ξ c)]

lemma n48_dK_ne (ξ c : ℂ) : n48_dK ξ c ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (n48_da_zero_ne ξ c)

/-! ### The phase -/

lemma n48_dPhi_eq (x : ℂ) : n48_Phi 3 1 (n48_du0 + x) = n48_dPsi x + π ^ 2 / 180 := by
  have e : I * ((3 : ℕ) : ℂ) * (n48_du0 + x) = I * V189.uL (3 * x) := by
    simp only [n48_du0, V189.uL]; push_cast; ring
  simp only [n48_Phi, n48_dPsi, V189.Psi1, V210.Phi, one_mul, e]
  simp only [n48_du0, V189.uL]; push_cast; ring

lemma n48_dPsi_zero : n48_dPsi 0 = 0 := by simp [n48_dPsi, Psi1_zero]

lemma n48_danalyticAt_dPsi : AnalyticAt ℂ n48_dPsi 0 := by
  have h : AnalyticAt ℂ (fun x : ℂ ↦ 3 * x) 0 := by fun_prop
  have h2 : AnalyticAt ℂ V189.Psi1 ((fun x : ℂ ↦ 3 * x) 0) := by simpa using analyticAt_Psi1
  exact (h2.comp h).div_const

lemma n48_dderiv_dPsi : deriv n48_dPsi = fun x ↦ 3 * deriv V189.Psi1 (3 * x) / 9 := by
  funext x
  rw [show n48_dPsi = fun x ↦ V189.Psi1 (3 * x) / 9 from rfl, deriv_div_const]
  rw [show (fun x ↦ V189.Psi1 (3 * x)) = (V189.Psi1 <| (3 : ℂ) * ·) from rfl,
    deriv_comp_mul_left, smul_eq_mul]

lemma n48_dderiv_dPsi_zero : deriv n48_dPsi 0 = 0 := by
  rw [n48_dderiv_dPsi]; simp [deriv_Psi1_zero]

lemma n48_dderiv2_dPsi_zero : deriv (deriv n48_dPsi) 0 = -(1 + goldenRatio / 2) := by
  rw [n48_dderiv_dPsi]
  have e : (fun x ↦ 3 * deriv V189.Psi1 (3 * x) / 9) =
      fun x ↦ (deriv V189.Psi1 <| (3 : ℂ) * ·) x / 3 := by
    funext x; simp only; ring
  rw [e, deriv_div_const, deriv_comp_mul_left, smul_eq_mul, mul_zero, deriv2_Psi1_zero]
  ring

lemma n48_dcontinuous_dPsi : Continuous fun v : ℝ ↦ n48_dPsi v := by
  have h := (continuous_Psi1_real.comp (continuous_const_mul (3 : ℝ))).div_const (9 : ℂ)
  convert h using 2 with v
  simp [n48_dPsi]

lemma n48_dre_dPsi {τ : ℂ} (ht : 0 < τ.re) (him : |τ.im| ≤ τ.re) (v : ℝ) :
    (n48_dPsi v / τ).re ≤ -(1 / 75) * v ^ 2 / ‖τ‖ := by
  have h := re_Psi1_all ht him (3 * v)
  have e : n48_dPsi v / τ = (V189.Psi1 ((3 * v : ℝ) : ℂ) / τ) / 9 := by
    simp only [n48_dPsi]; push_cast; ring
  rw [e, Complex.div_ofNat_re]
  have e2 : -(1 / 75) * (3 * v) ^ 2 / ‖τ‖ = 9 * (-(1 / 75) * v ^ 2 / ‖τ‖) := by ring
  rw [e2] at h
  linarith

/-! ### The integrand on the line -/

lemma n48_dline_eq {ξ c τ : ℂ} (hξ : ξ ^ 3 = 1) (hP : n48_Prim 3 ξ) (hc : ‖c‖ = 1)
    (hc3 : c ^ 3 = 1) (hτ : τ ∈ Sec) (s : ℝ) :
    n48_GN ξ c τ (s + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I) =
      cexp (π ^ 2 / (180 * τ)) * (n48_dA ξ c s τ * cexp (n48_dPsi s / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; rw [h, Complex.zero_re] at this; linarith
  have hu : (s : ℂ) + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I = n48_du0 + s := by
    rw [n48_du0]; ring
  have hn : ‖c * cexp (I * (n48_du0 + s))‖ < 1 := by
    have := n48_dnorm_dw_real hc s; rw [n48_dw] at this; rw [this]; exact n48_dr_lt_one
  have hw1 : c * cexp (I * (n48_du0 + s)) ≠ 1 := fun h ↦ by
    rw [h, norm_one] at hn; exact lt_irrefl _ hn
  rw [hu, n48_GN_eq (by norm_num) hP hξ hτ hn.le hw1, hc3, n48_dPhi_eq, n48_dA, n48_dw]
  simp only [← Complex.exp_add]
  congr 1
  field_simp
  ring

/-- The amplitude expansion on the whole line, from `n48_AmpHyp`. -/
lemma n48_damp {ξ c : ℂ} (hξ : ξ ^ 3 = 1) (hc : ‖c‖ = 1)
    (hA : ∀ δ > 0, n48_AmpHyp 3 ξ δ) (K : ℕ) : ∃ ρ > 0, ∃ CK : ℝ, ∀ τ ∈ Sec, ‖τ‖ ≤ ρ →
      ∀ v : ℝ, ‖n48_dA ξ c v τ - ∑ k ∈ Finset.range K, n48_da ξ c k v * τ ^ k‖ ≤
        CK * ‖τ‖ ^ K := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi (by norm_num) hξ
  obtain ⟨ρ, hρ, CK, hCK⟩ := hA (1 - n48_dr) (by linarith [n48_dr_lt_one]) K
  refine ⟨ρ, hρ, CK, fun τ hτ hτρ v ↦ ?_⟩
  have hwn := n48_dnorm_dw_real hc v
  have h := hCK τ hτ hτρ (n48_dw c v) (by rw [hwn]; exact n48_dr_lt_one.le) fun r _ ↦ by
    have := norm_sub_norm_le (1 : ℂ) (n48_dw c v * ξ ^ r)
    rw [norm_one, norm_mul, norm_pow, hξn, one_pow, mul_one, hwn] at this
    linarith
  have e : n48_dA ξ c v τ - ∑ k ∈ Finset.range K, n48_da ξ c k v * τ ^ k =
      cexp (I * (n48_du0 + v) / 2) * (cexp (τ / 8 + n48_LA 3 ξ (n48_dw c v) 1 τ) -
        cexp (n48_qc 3 ξ (n48_dw c v) 0) *
          ∑ k ∈ Finset.range K, eRec (n48_qe 3 ξ (n48_dw c v)) k * τ ^ k) := by
    rw [n48_dA, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [n48_da]; ring
  have he : ‖cexp (I * (n48_du0 + v) / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.2 (by simp [n48_du0]; linarith [L_pos])
  rw [e, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans h

/-- `(2πτ)^{−1/2}·(2πτ/β)^{1/2} = β^{−1/2}` for `β = 1 + φ/2`. -/
lemma n48_dconst {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2 : ℂ)) * (z / (1 + (goldenRatio : ℂ) / 2)) ^ (1 / 2 : ℂ) =
      ((√(1 / (1 + goldenRatio / 2)) : ℝ) : ℂ) := by
  set b : ℝ := 1 + goldenRatio / 2 with hb
  have hb0 : 0 < b := by positivity
  have hzb : z / (1 + (goldenRatio : ℂ) / 2) = ((b⁻¹ : ℝ) : ℂ) * z := by
    rw [hb]; push_cast; field_simp
  have hzb0 : ((b⁻¹ : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast (inv_pos.2 hb0).ne') hz
  rw [hzb, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hzb0,
    Complex.log_ofReal_mul (inv_pos.2 hb0) hz, ← Complex.exp_add, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by positivity), Complex.ofReal_exp]
  congr 1
  rw [one_div]; push_cast; ring_nf

lemma n48_dw_line (c : ℂ) (v : ℝ) :
    c * cexp (I * ((v : ℂ) + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I)) = n48_dw c v := by
  rw [n48_dw, n48_du0]; ring_nf

/-! ### Lemma P264 (a) -/

/-- **The saddle point on the line `ℝ + iL/3`** (v216 Lemma P264 (a)): for `ξ` a primitive cube
root of unity, `|c| = 1`, `c³ = 1`, given the amplitude expansion `n48_AmpHyp`, for every `J`
and `τ = t(1 + iσ)`, `0 < t ≤ t₀`, `|σ| ≤ 1`:
`G^ξ_c(τ) = e^{π²/(180τ)}·𝔠·(Σ_{j<J} b_jτ^j + ε)`, `|ε| ≤ C|τ|^J`. -/
theorem n48_line_saddle {ξ c : ℂ} (hξ : ξ ^ 3 = 1) (hP : n48_Prim 3 ξ) (hc : ‖c‖ = 1)
    (hc3 : c ^ 3 = 1) (hA : ∀ δ > 0, n48_AmpHyp 3 ξ δ) (J : ℕ) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ 1 →
    ∃ ε : ℂ, V215.Gx ξ c (N44.n44_tau t σ) =
      cexp (π ^ 2 / (180 * N44.n44_tau t σ)) * n48_dK ξ c *
        (∑ j ∈ Finset.range J, n48_db ξ c j * N44.n44_tau t σ ^ j + ε) ∧
      ‖ε‖ ≤ C * ‖N44.n44_tau t σ‖ ^ J := by
  have hξn : ‖ξ‖ = 1 := n48_norm_xi (by norm_num) hξ
  obtain ⟨ρ0, hρ0, C0, hC0⟩ := n48_damp hξ hc hA 0
  set C0' := max C0 0
  set ρs := min ρ0 1 with hρs
  have hρs0 : 0 < ρs := lt_min hρ0 one_pos
  set T1 : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ τ.re ∧ ‖τ‖ ≤ ρs}
  have hSec : ∀ τ ∈ T1, τ ∈ Sec := fun τ h ↦ ⟨h.1, h.2.1.trans
    (le_mul_of_one_le_left h.1.le (Real.one_le_sqrt.2 (by norm_num)))⟩
  have hne : ∀ τ ∈ T1, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hn1 : ∀ τ ∈ T1, ‖τ‖ ≤ 1 := fun τ h ↦ h.2.2.trans (min_le_right _ _)
  have hBA : ∀ τ ∈ T1, ∀ v : ℝ, ‖n48_dA ξ c v τ‖ ≤ C0' := fun τ h v ↦ by
    have := hC0 τ (hSec τ h) (h.2.2.trans (min_le_left _ _)) v
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hL3 : (0 : ℝ) < Real.log goldenRatio / 3 := by linarith [L_pos]
  have hcontA : ∀ τ ∈ T1, Continuous fun v : ℝ ↦ n48_dA ξ c v τ := fun τ h ↦ by
    have e : (fun v : ℝ ↦ n48_dA ξ c v τ) = fun v : ℝ ↦
        n48_GN ξ c τ (v + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I) *
          cexp (-(π ^ 2 / (180 * τ))) * cexp (-(n48_dPsi v / τ)) := by
      funext v
      rw [n48_dline_eq hξ hP hc hc3 (hSec τ h) v]
      have e2 : ∀ a b x : ℂ, x = cexp a * (x * cexp b) * cexp (-a) * cexp (-b) := fun a b x ↦ by
        calc x = x * (cexp a * cexp (-a)) * (cexp b * cexp (-b)) := by
              rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, add_neg_cancel,
                Complex.exp_zero, mul_one, mul_one]
          _ = _ := by ring
      exact e2 _ _ _
    rw [e]
    have hG : Continuous fun v : ℝ ↦
        n48_GN ξ c τ (v + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I) := by
      refine continuous_iff_continuousAt.2 fun v ↦ ?_
      have hw := n48_dw_line c v
      have hn := n48_dnorm_dw_real hc v
      have h1 : ‖c * cexp (I * ((v : ℂ) + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I)) *
          n48_q ξ τ‖ < 1 := by
        rw [hw, norm_mul, hn]
        calc n48_dr * ‖n48_q ξ τ‖ ≤ 1 * ‖n48_q ξ τ‖ := by gcongr; exact n48_dr_lt_one.le
          _ < 1 := by rw [one_mul]; exact n48_norm_q_lt hξn.le h.1
      have h2 : c * cexp (I * ((v : ℂ) + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I)) ≠ 1 :=
        fun h0 ↦ by
          rw [hw] at h0; rw [h0, norm_one] at hn; linarith [n48_dr_lt_one]
      have hf : Continuous fun v : ℝ ↦ (v : ℂ) + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I := by
        fun_prop
      exact ContinuousAt.comp (x := v)
        (f := fun v : ℝ ↦ (v : ℂ) + ((Real.log goldenRatio / 3 : ℝ) : ℂ) * I)
        (n48_differentiableAt_GN hξn.le h.1 h1 h2).continuousAt hf.continuousAt
    exact (hG.mul continuous_const).mul (n48_dcontinuous_dPsi.div_const τ).neg.cexp
  have hAK : ∀ K, ∃ CK, ∀ τ ∈ T1, ∀ v : ℝ, |v| ≤ 1 →
      ‖n48_dA ξ c v τ - ∑ k ∈ Finset.range K, n48_da ξ c k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
    intro K
    obtain ⟨ρK, hρK, CK, hCK⟩ := n48_damp hξ hc hA K
    obtain ⟨-, -, M, hM⟩ := finset_uniform (Finset.range K)
      (P := fun k _ B ↦ ∀ v ∈ Icc (-1 : ℝ) 1, ‖n48_da ξ c k v‖ ≤ B)
      (fun _ _ _ _ _ _ hM h v hv ↦ (h v hv).trans hM) (fun k _ ↦ by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (n48_dcontinuous_da hξn hc k).continuousOn
        exact ⟨1, one_pos, B, hB⟩)
    set ρ' := min ρK 1
    set M' := max M 0
    have hρ'0 : 0 < ρ' := lt_min hρK one_pos
    set X := C0' + K * M'
    have hX : 0 ≤ X := by positivity
    have hXr : 0 ≤ X / ρ' ^ K := by positivity
    refine ⟨max CK 0 + X / ρ' ^ K, fun τ h v hv ↦ ?_⟩
    rcases le_or_gt ‖τ‖ ρK with hτK | hτK
    · refine (hCK τ (hSec τ h) hτK v).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_add_of_nonneg_right hXr))
        (by positivity)
    · have hρ'τ : ρ' ≤ ‖τ‖ := (min_le_left _ _).trans hτK.le
      have hτ1 := hn1 τ h
      have hs : ‖∑ k ∈ Finset.range K, n48_da ξ c k v * τ ^ k‖ ≤ K * M' := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ Finset.range K, ‖n48_da ξ c k v * τ ^ k‖
            ≤ ∑ k ∈ Finset.range K, M' := Finset.sum_le_sum fun k hk ↦ by
              rw [norm_mul, norm_pow]
              have h1 : ‖τ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ1
              have h2 : ‖n48_da ξ c k v‖ ≤ M' := (hM k hk v (abs_le.1 hv)).trans (le_max_left _ _)
              calc ‖n48_da ξ c k v‖ * ‖τ‖ ^ k ≤ M' * 1 := by gcongr
                _ = M' := mul_one _
          _ = K * M' := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hpow : ρ' ^ K ≤ ‖τ‖ ^ K := pow_le_pow_left₀ hρ'0.le hρ'τ K
      have hρK0 : 0 < ρ' ^ K := pow_pos hρ'0 K
      calc _ ≤ ‖n48_dA ξ c v τ‖ + ‖∑ k ∈ Finset.range K, n48_da ξ c k v * τ ^ k‖ :=
            norm_sub_le _ _
        _ ≤ X := add_le_add (hBA τ h v) hs
        _ = X / ρ' ^ K * ρ' ^ K := by field_simp
        _ ≤ X / ρ' ^ K * ‖τ‖ ^ K := by gcongr
        _ ≤ (max CK 0 + X / ρ' ^ K) * ‖τ‖ ^ K := by
            gcongr; exact le_add_of_nonneg_left (le_max_right _ _)
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := n48_dPsi) (𝔞 := n48_da ξ c) (A := n48_dA ξ c)
    (β := 1 + (goldenRatio : ℂ) / 2) (δ := 1) (κ := 1 / 75) (T := T1) one_pos (by norm_num)
    n48_dcontinuous_dPsi.continuousOn (fun k ↦ (n48_dcontinuous_da hξn hc k).continuousOn)
    n48_danalyticAt_dPsi (n48_danalyticAt_da hξn hc) n48_dPsi_zero n48_dderiv_dPsi_zero
    n48_dderiv2_dPsi_zero hne (fun τ h v _ ↦ n48_dre_dPsi h.1 h.2.1 v)
    (fun τ h ↦ (hcontA τ h).continuousOn) hAK J
  set Ct := C0' * (J.factorial * (2 / (1 / 75)) ^ J) * √(2 * π / (1 / 75))
  have hKn : 0 < ‖n48_dK ξ c‖ := norm_pos_iff.2 (n48_dK_ne ξ c)
  set K0 := (|C1| + Ct) / (√(2 * π) * ‖n48_dK ξ c‖)
  refine ⟨ρs / 2, K0, by positivity, fun t σ ht htt hσ ↦ ?_⟩
  set τ : ℂ := N44.n44_tau t σ with hτdef
  have hre : τ.re = t := N44.n44_tau_re t σ
  have him : τ.im = t * σ := N44.n44_tau_im t σ
  have hT2 : ‖τ‖ ≤ 2 * t := by
    have := Complex.norm_le_abs_re_add_abs_im τ
    rw [hre, him, abs_mul, abs_of_pos ht] at this; nlinarith [abs_nonneg σ]
  have hτT : τ ∈ T1 := by
    refine ⟨by rw [hre]; exact ht, ?_, hT2.trans (by linarith)⟩
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg σ]
  have hτ0 := hne τ hτT
  set T := ‖τ‖ with hTdef
  have hTpos : 0 < T := norm_pos_iff.2 hτ0
  obtain ⟨-, hL⟩ := hC1 τ hτT (hn1 τ hτT)
  rw [← hTdef] at hL
  set h : ℝ → ℂ := fun v ↦ n48_dA ξ c v τ * cexp (n48_dPsi v / τ) with hh
  have hcont : Continuous h := (hcontA τ hτT).mul (n48_dcontinuous_dPsi.div_const τ).cexp
  have hb : ∀ v, ‖h v‖ ≤ C0' * Real.exp (-((1 / 75) * v ^ 2) / T) := fun v ↦ by
    have h3 : ‖cexp (n48_dPsi v / τ)‖ ≤ Real.exp (-((1 / 75) * v ^ 2) / T) := by
      rw [Complex.norm_exp, show -((1 / 75) * v ^ 2) / T = -(1 / 75) * v ^ 2 / T by ring]
      exact Real.exp_le_exp.2 (n48_dre_dPsi hτT.1 hτT.2.1 v)
    rw [hh, norm_mul]
    exact mul_le_mul (hBA τ hτT v) h3 (norm_nonneg _) (le_max_right _ _)
  have htail := tail_J (by norm_num) hTpos J hcont hb
  have hg : V215.Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) *
      (cexp (π ^ 2 / (180 * τ)) * ∫ v, h v) := by
    rw [n48_Gx_line hξn.le hc.le hτT.1 hL3]
    congr 1
    rw [← integral_const_mul]
    congr 1
    funext s
    exact n48_dline_eq hξ hP hc hc3 (hSec τ hτT) s
  set P := (2 * π * τ / (1 + (goldenRatio : ℂ) / 2)) ^ (1 / 2 : ℂ)
  set S := ∑ j ∈ Finset.range J, n48_db ξ c j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef n48_dPsi (1 + (goldenRatio : ℂ) / 2) (n48_da ξ c) j *
      τ ^ j = n48_da ξ c 0 0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n48_db]; field_simp [n48_da_zero_ne ξ c]
  rw [hS] at hL
  set err := (∫ v, h v) - P * (n48_da ξ c 0 0 * S) with herrdef
  have herr : ‖err‖ ≤ (|C1| + Ct) * (T ^ J * √T) := by
    have e : err = ((∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v) +
        ((∫ v in (-1 : ℝ)..1, h v) - P * (n48_da ξ c 0 0 * S)) := by rw [herrdef]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : C1 * (T ^ J * √T) ≤ |C1| * (T ^ J * √T) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hCt : C0' * (J.factorial * (2 / (1 / 75)) ^ J) * √(2 * π / (1 / 75)) * (T ^ J * √T) =
      Ct * (T ^ J * √T) := rfl
    rw [hCt] at htail
    linarith
  have hz : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hm := n48_dconst hz
  have hK0 := n48_dK_ne ξ c
  refine ⟨(2 * π * τ) ^ (-(1 / 2 : ℂ)) * err / n48_dK ξ c, ?_, ?_⟩
  · have key : n48_dK ξ c * (S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * err / n48_dK ξ c) =
        n48_dK ξ c * S + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * err := by field_simp
    rw [hg, show ∫ v, h v = err + P * (n48_da ξ c 0 0 * S) by rw [herrdef]; ring,
      mul_assoc (cexp (π ^ 2 / (180 * τ))) (n48_dK ξ c), key, n48_dK]
    linear_combination (cexp (π ^ 2 / (180 * τ)) * n48_da ξ c 0 0 * S) * hm
  · have h3 : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ = (√(2 * π) * √T)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hsT : 0 < √T := Real.sqrt_pos.2 hTpos
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    calc _ = (√(2 * π) * √T)⁻¹ * ‖err‖ / ‖n48_dK ξ c‖ := by rw [norm_div, norm_mul, h3]
      _ ≤ (√(2 * π) * √T)⁻¹ * ((|C1| + Ct) * (T ^ J * √T)) / ‖n48_dK ξ c‖ := by gcongr
      _ = K0 * T ^ J := by simp only [K0]; field_simp

end MockTheta.N48
