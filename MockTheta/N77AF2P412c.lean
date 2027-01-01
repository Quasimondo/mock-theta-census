module

public import MockTheta.N77AF2Rot
public import MockTheta.N77AF2Khol
public import MockTheta.N77AF1P412d
public import MockTheta.N76LT238a
public import MockTheta.N76IP289a
public import MockTheta.N76GT237
import Mathlib.Tactic

/-!
# v290 Lemma P412 (3): `I₊`, `I₋` on the cut plane `ℂ ∖ iℝ_{≤0}`, and the whole Lemma P412

Cut plane `n77_af2_CP = {τ : −iτ ∈ slitPlane}` (`= ℂ ∖ iℝ_{≤0}`), `φ = arg(−iτ) + π/2 ∈
(−π/2, 3π/2)` (`n77_af2_phi`), `τ = |τ|e^{iφ}`; `Θ(φ) = (max(0, φ − π/2), min(π, (φ + π/2)/2))`
(`n77_af2_Th`), its midpoint `n77_af2_th τ`; `τ^{1/2} = e^{(log(−iτ) + iπ/2)/2}` (`n77_af2_rt`),
`c₀ = (2π)^{−1/2}τ^{−1/2}e^{τ/8}` (`n77_af2_c0`);
`I₊ = c₀∫_{𝔏_θ}…` (`n77_af2_Ip`), `I₋ = −ic₀∫_{ℒ′_θ}…` (`n77_af2_Im`) with `θ = n77_af2_th τ`.
For `τ` in the cut plane, `θ ∈ Θ(φ)` iff `τ ∈ U_θ` (`n77_af2_U_iff`), so `θ ↦ ∫` is constant on
`Θ(φ)` (`n77_af2_LI_rot`) and `I±` are holomorphic (locally `θ` is fixed, `n77_af2_LI_diff`).
On `{ρe^{iφ} : 0 < ρ ≤ 1/2, π/12 ≤ φ < π/2}`, `I₊ = K₊ + iK₋` is Theorem 238 (a) (`θ = π/12`) and
`I₋ = K₋` is Theorem 237 (a) (`θ = φ`); the identity theorem on `Re τ > 0` (`n77_af2_K_diff`)
gives them on the whole right half plane.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N76

/-! ### Angles -/

/-- `Θ(φ) = (max(0, φ − π/2), min(π, (φ + π/2)/2))`. -/
def n77_af2_Th (φ : ℝ) : Set ℝ := Ioo (max 0 (φ - π / 2)) (min π ((φ + π / 2) / 2))

lemma n77_af2_Th_iff {φ θ : ℝ} (hφ : -(π / 2) < φ) : θ ∈ n77_af2_Th φ ↔ n77_af2_Adm φ θ := by
  simp only [n77_af2_Th, n77_af2_Adm, mem_Ioo, max_lt_iff, lt_min_iff, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h3, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩

lemma n77_af2_Th_ne {φ : ℝ} (hφ0 : -(π / 2) < φ) (hφ1 : φ < 3 * π / 2) :
    max 0 (φ - π / 2) < min π ((φ + π / 2) / 2) := by
  have hpi := Real.pi_pos
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  exact ⟨⟨hpi, by linarith⟩, by linarith, by linarith⟩

/-- The cos-form of `Θ(φ)`. -/
lemma n77_af2_cos_iff {φ θ : ℝ} (hφ0 : -(π / 2) < φ) (hφ1 : φ < 3 * π / 2) (hθ0 : 0 < θ)
    (hθ1 : θ < π) :
    (0 < Real.cos (φ - θ) ∧ 0 < Real.cos (2 * θ - φ)) ↔ n77_af2_Adm φ θ := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : |φ - θ| < π / 2 := by
      by_contra hc
      push Not at hc
      rcases le_or_gt 0 (φ - θ) with hp | hn
      · rw [abs_of_nonneg hp] at hc
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
        linarith
      · rw [abs_of_neg hn] at hc
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
        rw [Real.cos_neg] at this
        linarith
    have a2 : |2 * θ - φ| < π / 2 := by
      by_contra hc
      push Not at hc
      have b1 := abs_lt.1 a1
      rcases le_or_gt 0 (2 * θ - φ) with hp | hn
      · rw [abs_of_nonneg hp] at hc
        rcases le_or_gt (2 * θ - φ) (π + π / 2) with h3 | h3
        · have := Real.cos_nonpos_of_pi_div_two_le_of_le hc h3
          linarith
        · linarith
      · rw [abs_of_neg hn] at hc
        have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
        rw [Real.cos_neg] at this
        linarith
    exact ⟨hθ0, hθ1, a1, a2⟩
  · rintro ⟨-, -, a1, a2⟩
    exact ⟨n77_af2_cos_pos a1, n77_af2_cos_pos a2⟩

/-- For `τ = ρe^{iφ}` (`φ ∈ (−π/2, 3π/2)`) and `θ ∈ (0, π)`: `τ ∈ U_θ` iff `θ` is admissible. -/
lemma n77_af2_U_iff_Adm {ρ φ θ : ℝ} (hρ : 0 < ρ) (hφ0 : -(π / 2) < φ) (hφ1 : φ < 3 * π / 2)
    (hθ0 : 0 < θ) (hθ1 : θ < π) : (ρ * cexp (φ * I) : ℂ) ∈ n77_af2_U θ ↔ n77_af2_Adm φ θ := by
  refine ⟨fun h ↦ (n77_af2_cos_iff hφ0 hφ1 hθ0 hθ1).1 ⟨?_, ?_⟩, n77_af2_U_of_Adm hρ⟩
  · have h1 : 0 < (cexp (θ * I) / (ρ * cexp (φ * I))).re := h.1
    rw [n76_re_exp_div hρ] at h1
    exact (div_pos_iff_of_pos_right hρ).1 h1
  · have h2 : 0 < (cexp (((2 * θ : ℝ) : ℂ) * I) / (ρ * cexp (φ * I))).re := h.2
    rw [n76_re_exp_div hρ, show φ - 2 * θ = -(2 * θ - φ) by ring, Real.cos_neg] at h2
    exact (div_pos_iff_of_pos_right hρ).1 h2

/-! ### The cut plane -/

/-- The cut plane `ℂ ∖ iℝ_{≤0} = {τ : −iτ ∈ slitPlane}`. -/
def n77_af2_CP : Set ℂ := {τ | -I * τ ∈ slitPlane}

/-- `φ = arg(−iτ) + π/2`. -/
def n77_af2_phi (τ : ℂ) : ℝ := arg (-I * τ) + π / 2

/-- The midpoint of `Θ(φ)`. -/
def n77_af2_th (τ : ℂ) : ℝ :=
  (max 0 (n77_af2_phi τ - π / 2) + min π ((n77_af2_phi τ + π / 2) / 2)) / 2

lemma n77_af2_isOpen_CP : IsOpen n77_af2_CP :=
  isOpen_slitPlane.preimage (by fun_prop : Continuous fun τ : ℂ ↦ -I * τ)

lemma n77_af2_CP_facts {τ : ℂ} (h : τ ∈ n77_af2_CP) :
    -(π / 2) < n77_af2_phi τ ∧ n77_af2_phi τ < 3 * π / 2 ∧ 0 < ‖τ‖ ∧
    τ = (‖τ‖ : ℂ) * cexp (n77_af2_phi τ * I) := by
  have hpi := Real.pi_pos
  have h' : -I * τ ∈ slitPlane := h
  have ha := mem_slitPlane_iff_arg.1 h'
  have hlt : arg (-I * τ) < π := lt_of_le_of_ne (arg_le_pi _) ha.1
  have hgt := neg_pi_lt_arg (-I * τ)
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at ha
  refine ⟨by simp only [n77_af2_phi]; linarith, by simp only [n77_af2_phi]; linarith,
    norm_pos_iff.2 hτ0, ?_⟩
  have e := norm_mul_exp_arg_mul_I (-I * τ)
  have hn : ‖-I * τ‖ = ‖τ‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  rw [hn] at e
  have eI : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
  calc τ = I * (-I * τ) := by ring_nf; rw [I_sq]; ring
    _ = I * ((‖τ‖ : ℂ) * cexp (arg (-I * τ) * I)) := by rw [e]
    _ = _ := by
      rw [n77_af2_phi, ofReal_add, add_mul, Complex.exp_add, eI]; ring

lemma n77_af2_th_mem {τ : ℂ} (h : τ ∈ n77_af2_CP) : n77_af2_th τ ∈ n77_af2_Th (n77_af2_phi τ) := by
  obtain ⟨h0, h1, -, -⟩ := n77_af2_CP_facts h
  have := n77_af2_Th_ne h0 h1
  simp only [n77_af2_th, n77_af2_Th, mem_Ioo]
  constructor <;> linarith

/-- For `τ` in the cut plane and `θ ∈ (0, π)`: `θ ∈ Θ(φ)` iff `τ ∈ U_θ`. -/
lemma n77_af2_U_iff {τ : ℂ} (h : τ ∈ n77_af2_CP) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    θ ∈ n77_af2_Th (n77_af2_phi τ) ↔ τ ∈ n77_af2_U θ := by
  obtain ⟨h0, h1, hρ, he⟩ := n77_af2_CP_facts h
  rw [n77_af2_Th_iff h0]
  conv_rhs => rw [he]
  exact (n77_af2_U_iff_Adm hρ h0 h1 hθ0 hθ1).symm

lemma n77_af2_Th_sub {φ θ : ℝ} (h : θ ∈ n77_af2_Th φ) : 0 < θ ∧ θ < π :=
  ⟨(le_max_left _ _).trans_lt h.1, h.2.trans_le (min_le_left _ _)⟩

/-- The line integral does not depend on `θ ∈ Θ(φ)`. -/
lemma n77_af2_LI_th {E : ℂ → ℂ} (hE : n77_af2_Good E) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * π)
    {τ : ℂ} (h : τ ∈ n77_af2_CP) {θ : ℝ} (hθ : θ ∈ n77_af2_Th (n77_af2_phi τ)) :
    n77_af2_LI E x θ τ = n77_af2_LI E x (n77_af2_th τ) τ := by
  obtain ⟨h0, h1, hρ, he⟩ := n77_af2_CP_facts h
  have hA := (n77_af2_Th_iff h0).1 hθ
  have hB := (n77_af2_Th_iff h0).1 (n77_af2_th_mem h)
  rcases le_total θ (n77_af2_th τ) with hl | hl
  · have := n77_af2_LI_rot hE hρ hl hA hB hx0 hx1
    rwa [← he] at this
  · have := n77_af2_LI_rot hE hρ hl hB hA hx0 hx1
    rw [← he] at this
    exact this.symm

/-! ### `c₀` with the cut-plane root -/

/-- `τ^{1/2} = e^{(log(−iτ) + iπ/2)/2}`, the root of the cut plane. -/
def n77_af2_rt (τ : ℂ) : ℂ := cexp ((Complex.log (-I * τ) + π / 2 * I) / 2)

/-- `c₀(τ) = (2π)^{−1/2}τ^{−1/2}e^{τ/8}`. -/
def n77_af2_c0 (τ : ℂ) : ℂ :=
  ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * (n77_af2_rt τ)⁻¹ * cexp (τ / 8)

lemma n77_af2_rt_sq {τ : ℂ} (h : τ ≠ 0) : n77_af2_rt τ ^ 2 = τ := by
  rw [n77_af2_rt, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * ((Complex.log (-I * τ) + π / 2 * I) / 2) =
    Complex.log (-I * τ) + π / 2 * I by push_cast; ring, Complex.exp_add,
    exp_log (mul_ne_zero (neg_ne_zero.2 I_ne_zero) h), exp_pi_div_two_mul_I]
  ring_nf; rw [I_sq]; ring

lemma n77_af2_c0_diff : DifferentiableOn ℂ n77_af2_c0 n77_af2_CP := by
  intro τ h
  have hl : DifferentiableAt ℂ (fun τ ↦ Complex.log (-I * τ)) τ :=
    (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ ↦ -I * τ) τ).clog h
  have hr : DifferentiableAt ℂ n77_af2_rt τ := ((hl.add_const _).div_const _).cexp
  exact (((differentiableAt_const _).mul (hr.inv (Complex.exp_ne_zero _))).mul
    (by fun_prop)).differentiableWithinAt

/-- On `Re τ > 0`, `c₀` is `n76_cz0 = (2πτ)^{−1/2}e^{τ/8}` (principal power). -/
lemma n77_af2_c0_eq {τ : ℂ} (hτ : 0 < τ.re) : n77_af2_c0 τ = n76_cz0 τ := by
  have hpi := Real.pi_pos
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have harg : |arg τ| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hτ)
  have hlog : Complex.log (-I * τ) = Complex.log τ - π / 2 * I := by
    rw [(log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero) hτ0).2, log_neg_I]
    · ring
    · rw [arg_neg_I]
      have := abs_lt.1 harg
      exact ⟨by linarith, by linarith⟩
  have hrt : (n77_af2_rt τ)⁻¹ = cexp (-(Complex.log τ / 2)) := by
    rw [n77_af2_rt, hlog, ← Complex.exp_neg]; congr 1; ring
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h2t : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hpi.ne')) hτ0
  have hl : Complex.log (2 * π * τ) = (Real.log (2 * π) : ℂ) + Complex.log τ := by
    rw [show (2 * π * τ : ℂ) = ((2 * π : ℝ) : ℂ) * τ by push_cast; ring,
      log_ofReal_mul (by positivity) hτ0]
  rw [n77_af2_c0, n76_cz0, hrt, cpow_def_of_ne_zero h2pi, cpow_def_of_ne_zero h2t, hl,
    ← ofReal_log (by positivity : (0 : ℝ) ≤ 2 * π), ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1; ring

/-! ### `I₊`, `I₋` -/

/-- `I₊(τ) = c₀∫_{𝔏_θ} e^{iu/2}(1 − e^{iû})^{−1/2}𝔅_θ(û; τ)e^{Φ(u)/τ} du`, `θ` the midpoint of
`Θ(φ)`. -/
def n77_af2_Ip (τ : ℂ) : ℂ := n77_af2_c0 τ * n77_af2_LI n77_af2_Ep (π / 3) (n77_af2_th τ) τ

/-- `I₋(τ) = −ic₀∫_{ℒ′_θ} e^{iu/2}(1 − e^{iû})^{−1/2}𝔅_θ(û; τ)e^{(Ψ(u) − π²)/τ} du`. -/
def n77_af2_Im (τ : ℂ) : ℂ :=
  -I * n77_af2_c0 τ * n77_af2_LI n77_af2_Em (5 * π / 3) (n77_af2_th τ) τ

lemma n77_af2_x1 : 0 < π / 3 ∧ π / 3 < 2 * π := by
  have := Real.pi_pos; constructor <;> linarith

lemma n77_af2_x2 : 0 < 5 * π / 3 ∧ 5 * π / 3 < 2 * π := by
  have := Real.pi_pos; constructor <;> linarith

/-- Holomorphy of `τ ↦ c₀(τ)·∫_{x+e^{iθ(τ)}ℝ}` on the cut plane. -/
lemma n77_af2_glob_diff {E : ℂ → ℂ} (hE : n77_af2_Good E) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 2 * π) :
    DifferentiableOn ℂ (fun τ ↦ n77_af2_c0 τ * n77_af2_LI E x (n77_af2_th τ) τ) n77_af2_CP := by
  intro τ₀ h₀
  set θ₀ := n77_af2_th τ₀
  obtain ⟨hθ0, hθ1⟩ := n77_af2_Th_sub (n77_af2_th_mem h₀)
  have hU₀ : τ₀ ∈ n77_af2_U θ₀ := (n77_af2_U_iff h₀ hθ0 hθ1).1 (n77_af2_th_mem h₀)
  have hO : IsOpen (n77_af2_CP ∩ n77_af2_U θ₀) := n77_af2_isOpen_CP.inter (n77_af2_isOpen_U θ₀)
  have hmem : τ₀ ∈ n77_af2_CP ∩ n77_af2_U θ₀ := ⟨h₀, hU₀⟩
  have hd : DifferentiableAt ℂ (fun τ ↦ n77_af2_c0 τ * n77_af2_LI E x θ₀ τ) τ₀ :=
    (n77_af2_c0_diff.differentiableAt (n77_af2_isOpen_CP.mem_nhds h₀)).mul
      ((n77_af2_LI_diff hE hθ0 hθ1 hx0 hx1).2.differentiableAt
        ((n77_af2_isOpen_U θ₀).mem_nhds hU₀))
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hO.mem_nhds hmem] with τ hτ
  rw [n77_af2_LI_th hE hx0 hx1 hτ.1 ((n77_af2_U_iff hτ.1 hθ0 hθ1).2 hτ.2)]

lemma n77_af2_Ip_diff : DifferentiableOn ℂ n77_af2_Ip n77_af2_CP :=
  n77_af2_glob_diff n77_af2_Ep_good n77_af2_x1.1 n77_af2_x1.2

lemma n77_af2_Im_diff : DifferentiableOn ℂ n77_af2_Im n77_af2_CP := by
  have h := (n77_af2_glob_diff n77_af2_Em_good n77_af2_x2.1 n77_af2_x2.2).const_mul (-I)
  refine h.congr fun τ _ ↦ ?_
  simp only [n77_af2_Im]; ring

/-! ### Identification on `Re τ > 0` -/

lemma n77_af2_CP_of_re {τ : ℂ} (h : 0 < τ.re) : τ ∈ n77_af2_CP := by
  change -I * τ ∈ slitPlane
  rw [mem_slitPlane_iff]
  right; simp; linarith

lemma n77_af2_Ip_eq_K {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    n77_af2_Ip (ρ * cexp (φ * I)) =
      n76_Kp (ρ * cexp (φ * I)) + I * n76_Km (ρ * cexp (φ * I)) := by
  have hpi := Real.pi_pos
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hre : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  have hCP := n77_af2_CP_of_re hre
  have hA : n77_af2_Adm φ (π / 12) := ⟨by positivity, by linarith,
    abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hU : τ ∈ n77_af2_U (π / 12) := n77_af2_U_of_Adm hρ hA
  have hθ := (n77_af2_U_iff hCP (by positivity) (by linarith)).2 hU
  rw [n77_af2_Ip, ← n77_af2_LI_th n77_af2_Ep_good n77_af2_x1.1 n77_af2_x1.2 hCP hθ,
    (n76_T238a.1 ρ φ hρ hρ2 hφ1 hφ2).2, n77_af2_c0_eq hre, n77_af2_LI, mul_assoc, mul_assoc,
    ← integral_const_mul (μ := volume) (n76_gp_eth) (n76_lu_F τ),
    ← integral_const_mul (μ := volume) (cexp (I * Vcl / (2 * τ)))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun l ↦ ?_)
  have e1 : ((π / 3 : ℝ) : ℂ) + l * cexp (((π / 12 : ℝ) : ℂ) * I) =
      -(π / 6) + l * n76_gp_eth + π / 2 := by rw [n76_gp_eth]; push_cast; ring
  have e2 : n77_af2_Ep (-(π / 6) + l * n76_gp_eth + π / 2) / τ =
      I * Vcl / (2 * τ) + -n76_gp_f l / τ := by
    rw [n77_af2_Ep, n76_gp_f, n76_gp_Phi_us, V211.A1,
      show -(π / 6 : ℂ) + l * n76_gp_eth + π / 2 - π / 2 = -(π / 6) + l * n76_gp_eth by ring]
    field_simp; ring
  simp only [n77_af2_F, n76_lu_F]
  rw [e1, e2, Complex.exp_add, ← n76_gp_eth,
    show -(π / 6 : ℂ) + l * n76_gp_eth + π / 2 - π / 2 = -(π / 6) + l * n76_gp_eth by ring]
  ring

lemma n77_af2_Im_eq_K {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    n77_af2_Im (ρ * cexp (φ * I)) = n76_Km (ρ * cexp (φ * I)) := by
  have hpi := Real.pi_pos
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hre : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  have hCP := n77_af2_CP_of_re hre
  have hA : n77_af2_Adm φ φ := ⟨by linarith, by linarith,
    by rw [sub_self, abs_zero]; positivity, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hU : τ ∈ n77_af2_U φ := n77_af2_U_of_Adm hρ hA
  have hθ := (n77_af2_U_iff hCP (by linarith) (by linarith)).2 hU
  have hτ0 : τ ≠ 0 := by rintro h0; rw [h0, zero_re] at hre; exact lt_irrefl _ hre
  have hI : n77_af2_LI n77_af2_Em (5 * π / 3) φ τ =
      cexp (-(I * Vcl) / (2 * τ)) * (cexp (φ * I) *
      ∫ l : ℝ, cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
        n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        n48_fB τ φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ)) := by
    rw [n77_af2_LI, ← integral_const_mul (μ := volume) (cexp (φ * I)),
      ← integral_const_mul (μ := volume) (cexp (-(I * Vcl) / (2 * τ)))]
    refine integral_congr_ae (Eventually.of_forall fun l ↦ ?_)
    have e1 : ((5 * π / 3 : ℝ) : ℂ) + l * cexp (φ * I) =
        7 * π / 6 + l * cexp (φ * I) + π / 2 := by
      push_cast; ring
    have e3 : (7 * π / 6 + l * cexp (φ * I) + π / 2 : ℂ) - π / 2 =
        7 * π / 6 + l * cexp (φ * I) := by ring
    have e2 : n77_af2_Em (7 * π / 6 + l * cexp (φ * I) + π / 2) / τ =
        -(I * Vcl) / (2 * τ) +
          -(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) / τ := by
      rw [n77_af2_Em, e3, n76_gt_Psi_us]
      field_simp; ring
    simp only [n77_af2_F]
    rw [e1, e2, Complex.exp_add, e3]
    ring
  rw [n77_af2_Im, ← n77_af2_LI_th n77_af2_Em_good n77_af2_x2.1 n77_af2_x2.2 hCP hθ,
    (n76_T237a_full hρ hρ2 hφ1 hφ2).2, n77_af2_c0_eq hre, hI]
  ring

/-- **Lemma P412 (3)** of v290: for `φ ∈ (−π/2, 3π/2)` the set
`Θ(φ) = {θ ∈ (0, π) : cos(φ − θ) > 0, cos(2θ − φ) > 0}` is the nonempty open interval
`(max(0, φ − π/2), min(π, (φ + π/2)/2))`; for `τ = |τ|e^{iφ}` in the cut plane `ℂ ∖ iℝ_{≤0}` and
every `θ ∈ Θ(φ)` the integrals over `𝔏_θ = π/3 + e^{iθ}ℝ` and `ℒ′_θ = 5π/3 + e^{iθ}ℝ` converge
absolutely and give `I₊(τ)`, `I₋(τ)` independently of `θ`; `I₊`, `I₋` are holomorphic on the cut
plane, and on `Re τ > 0`: `I₊ = K₊ + iK₋`, `I₋ = K₋`, `I₊ − iI₋ = K₊`.

Scope: cut plane `n77_af2_CP = {τ : −iτ ∈ slitPlane}`, `φ = n77_af2_phi τ` (with
`τ = |τ|e^{iφ}`, `n77_af2_CP_facts`), `Θ(φ) = n77_af2_Th φ`; the integrals are in the variable
`û = u + π/2` (`n77_af2_LI`, integrand `n77_af2_F`: `e^{iu/2}·n76_sq(û)·𝔅_θ(û; τ)·e^{E(û)/τ}`,
`E = n77_af2_Ep` (`Φ(u)`) resp. `n77_af2_Em` (`Ψ(u) − π²`)); `c₀ = n77_af2_c0` with the cut-plane
root `n77_af2_rt` (`= n76_cz0` on `Re τ > 0`); `I± = n77_af2_Ip, n77_af2_Im` (defined with the
midpoint of `Θ(φ)`); `K± = n76_Kp, n76_Km`.

[formalises: v290 Lemma P412 (3)] -/
theorem n77_af2_P412_three :
    (∀ φ : ℝ, -(π / 2) < φ → φ < 3 * π / 2 → (n77_af2_Th φ).Nonempty ∧
      ∀ θ : ℝ, 0 < θ → θ < π →
        ((0 < Real.cos (φ - θ) ∧ 0 < Real.cos (2 * θ - φ)) ↔ θ ∈ n77_af2_Th φ)) ∧
    (∀ τ ∈ n77_af2_CP, ∀ θ ∈ n77_af2_Th (n77_af2_phi τ),
      Integrable (fun l : ℝ ↦ n77_af2_F n77_af2_Ep θ τ (((π / 3 : ℝ) : ℂ) + l * cexp (θ * I)) *
        cexp (θ * I)) ∧
      Integrable (fun l : ℝ ↦ n77_af2_F n77_af2_Em θ τ (((5 * π / 3 : ℝ) : ℂ) +
        l * cexp (θ * I)) * cexp (θ * I)) ∧
      n77_af2_Ip τ = n77_af2_c0 τ * n77_af2_LI n77_af2_Ep (π / 3) θ τ ∧
      n77_af2_Im τ = -I * n77_af2_c0 τ * n77_af2_LI n77_af2_Em (5 * π / 3) θ τ) ∧
    DifferentiableOn ℂ n77_af2_Ip n77_af2_CP ∧ DifferentiableOn ℂ n77_af2_Im n77_af2_CP ∧
    ∀ τ : ℂ, 0 < τ.re → n77_af2_Ip τ = n76_Kp τ + I * n76_Km τ ∧ n77_af2_Im τ = n76_Km τ ∧
      n77_af2_Ip τ - I * n77_af2_Im τ = n76_Kp τ := by
  have hpi := Real.pi_pos
  refine ⟨fun φ h0 h1 ↦ ⟨?_, fun θ hθ0 hθ1 ↦ ?_⟩, fun τ hτ θ hθ ↦ ?_, n77_af2_Ip_diff,
    n77_af2_Im_diff, ?_⟩
  · have := n77_af2_Th_ne h0 h1
    exact ⟨(max 0 (φ - π / 2) + min π ((φ + π / 2) / 2)) / 2, by constructor <;> linarith⟩
  · rw [n77_af2_cos_iff h0 h1 hθ0 hθ1, n77_af2_Th_iff h0]
  · obtain ⟨hθ0, hθ1⟩ := n77_af2_Th_sub hθ
    have hU := (n77_af2_U_iff hτ hθ0 hθ1).1 hθ
    refine ⟨(n77_af2_LI_diff n77_af2_Ep_good hθ0 hθ1 n77_af2_x1.1 n77_af2_x1.2).1 τ hU,
      (n77_af2_LI_diff n77_af2_Em_good hθ0 hθ1 n77_af2_x2.1 n77_af2_x2.2).1 τ hU, ?_, ?_⟩
    · rw [n77_af2_Ip, n77_af2_LI_th n77_af2_Ep_good n77_af2_x1.1 n77_af2_x1.2 hτ hθ]
    · rw [n77_af2_Im, n77_af2_LI_th n77_af2_Em_good n77_af2_x2.1 n77_af2_x2.2 hτ hθ]
  · set Ω : Set ℂ := {τ : ℂ | 0 < τ.re}
    have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_re
    have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt 0).isPreconnected
    have hsub : Ω ⊆ n77_af2_CP := fun τ h ↦ n77_af2_CP_of_re h
    obtain ⟨hKp, hKm⟩ := n77_af2_K_diff
    set e : ℂ := cexp (((π / 4 : ℝ) : ℂ) * I)
    have hpt : ∀ n : ℕ, (1 / 4 : ℂ) * e + 1 / 8 * e / ((n : ℂ) + 1) =
        (((1 / 4 + 1 / (8 * ((n : ℝ) + 1))) : ℝ) : ℂ) * e := fun n ↦ by
      push_cast; field_simp
    have hρn : ∀ n : ℕ, 0 < 1 / 4 + 1 / (8 * ((n : ℝ) + 1)) ∧
        1 / 4 + 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 2 := fun n ↦ by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine ⟨by positivity, ?_⟩
      have : 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hz₀ : (1 / 4 : ℂ) * e ∈ Ω := by
      change 0 < ((1 / 4 : ℂ) * e).re
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul,
        exp_ofReal_mul_I_re]
      exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hv : (1 / 8 : ℂ) * e ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have hφ : π / 12 ≤ π / 4 ∧ π / 4 < π / 2 := ⟨by linarith, by linarith⟩
    have h1 : EqOn n77_af2_Ip (fun τ ↦ n76_Kp τ + I * n76_Km τ) Ω :=
      QSeries.Analytic.eqOn_of_seq hΩ hΩc (n77_af2_Ip_diff.mono hsub)
        (hKp.add (hKm.const_mul I)) hz₀ hv fun n ↦ by
          rw [hpt n]
          exact n77_af2_Ip_eq_K (hρn n).1 (hρn n).2 hφ.1 hφ.2
    have h2 : EqOn n77_af2_Im n76_Km Ω :=
      QSeries.Analytic.eqOn_of_seq hΩ hΩc (n77_af2_Im_diff.mono hsub) hKm hz₀ hv fun n ↦ by
        rw [hpt n]
        exact n77_af2_Im_eq_K (hρn n).1 (hρn n).2 hφ.1 hφ.2
    intro τ hτ
    refine ⟨h1 hτ, h2 hτ, ?_⟩
    rw [h1 hτ, h2 hτ]; ring

/-- **Lemma P412** of v290 (all four parts): (1) `n77_af1_P412_one`, (2) `n77_af1_P412_two`,
(3) `n77_af2_P412_three`, (4) `n77_af1_P412_four`, each with its full statement.

Scope: as in the four parts.

[formalises: v290 Lemma P412] -/
theorem n77_af2_P412 :
    (∀ θ : ℝ, 0 < θ → θ < π →
      (∀ w ∈ n76_Sphi θ, 0 < n77_af1_ell θ w ∧ n48_fLine (n77_af1_ell θ w) θ w) ∧
      (∀ τ ∈ n77_af1_H θ, ∀ w ∈ n76_Sphi θ,
        IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
          Econv (w, r * cexp (θ * I)) * cexp (θ * I)) (Ioi 0) ∧
        n48_fB τ θ w = cexp (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
          rhoHat (cexp (I * w)) (r * cexp (θ * I)) * cexp (θ * I)) ∧
        ‖n48_fB τ θ w - 1‖ ≤ 2 * n48_fcl (n77_af1_ell θ w) / (cexp (θ * I) / τ).re *
          Real.exp (2 * n48_fcl (n77_af1_ell θ w) / (cexp (θ * I) / τ).re)) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n48_fB p.1 θ p.2) (n77_af1_H θ ×ˢ n76_Sphi θ)) ∧
    (∀ θ₁ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ → θ₂ < π → ∀ τ : ℂ, τ ∈ n77_af1_H θ₁ →
      τ ∈ n77_af1_H θ₂ → EqOn (n48_fB τ θ₁) (n48_fB τ θ₂) (n76_Sphi θ₁ ∩ n76_Sphi θ₂)) ∧
    ((∀ φ : ℝ, -(π / 2) < φ → φ < 3 * π / 2 → (n77_af2_Th φ).Nonempty ∧
      ∀ θ : ℝ, 0 < θ → θ < π →
        ((0 < Real.cos (φ - θ) ∧ 0 < Real.cos (2 * θ - φ)) ↔ θ ∈ n77_af2_Th φ)) ∧
    (∀ τ ∈ n77_af2_CP, ∀ θ ∈ n77_af2_Th (n77_af2_phi τ),
      Integrable (fun l : ℝ ↦ n77_af2_F n77_af2_Ep θ τ (((π / 3 : ℝ) : ℂ) + l * cexp (θ * I)) *
        cexp (θ * I)) ∧
      Integrable (fun l : ℝ ↦ n77_af2_F n77_af2_Em θ τ (((5 * π / 3 : ℝ) : ℂ) +
        l * cexp (θ * I)) * cexp (θ * I)) ∧
      n77_af2_Ip τ = n77_af2_c0 τ * n77_af2_LI n77_af2_Ep (π / 3) θ τ ∧
      n77_af2_Im τ = -I * n77_af2_c0 τ * n77_af2_LI n77_af2_Em (5 * π / 3) θ τ) ∧
    DifferentiableOn ℂ n77_af2_Ip n77_af2_CP ∧ DifferentiableOn ℂ n77_af2_Im n77_af2_CP ∧
    ∀ τ : ℂ, 0 < τ.re → n77_af2_Ip τ = n76_Kp τ + I * n76_Km τ ∧ n77_af2_Im τ = n76_Km τ ∧
      n77_af2_Ip τ - I * n77_af2_Im τ = n76_Kp τ) ∧
    ∀ τ : ℂ, 0 < τ.re →
      n77_af1_J1 τ = starRingEnd ℂ (n76_Km (starRingEnd ℂ τ)) ∧
      n77_af1_Jm1 τ = starRingEnd ℂ (n76_Kp (starRingEnd ℂ τ)) ∧
      n76_Kp τ = (n76_e2 τ ^ 2 + n76_o2 τ ^ 2) * n77_af1_J1 τ +
        (n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ) * n77_af1_Jm1 τ ∧
      n76_Km τ = (n76_o1 τ * n76_e2 τ + n76_e1 τ * n76_o2 τ) * n77_af1_J1 τ +
        (n76_o1 τ ^ 2 + n76_e1 τ ^ 2) * n77_af1_Jm1 τ :=
  ⟨fun _ h0 h1 ↦ n77_af1_P412_one h0 h1,
    fun _ _ h1 h12 h2 _ hτ1 hτ2 ↦ n77_af1_P412_two h1 h12 h2 hτ1 hτ2, n77_af2_P412_three,
    fun _ hτ ↦ n77_af1_P412_four hτ⟩

end MockTheta.N77
