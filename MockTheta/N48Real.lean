module

public import MockTheta.N48Base
public import MockTheta.N44C80
import Mathlib.Tactic

/-!
# The saddle point on the real line for `G^ξ_c` with `c^N = i` (v215 P259 (a), v216 P263 (a))

For `ξ` a primitive `N`-th root of unity and `c^N = i`, `|c| = 1`, the integrand of
Lemma P261 (c) is `e^{Φ(ũ)/τ}` times an amplitude, `Φ(ũ) = −ũ²/2 + Li₂(i·e^{iNũ})/(2N²)`; at
`ũ = u₀ + v`, `u₀ = −π/(6N)`, `w^N = z(Nv)` (`w = c·e^{iũ}`, `z = V189.zA`) and
`Φ(ũ) − iV/(2N²) = Ψ(Nv)/N²` with `Ψ = V189.PsiA`. The proof of Lemma P192 (a) of v190 is
repeated in the variable `v`: the line `ℝ + it/2` is moved over `|v| ≤ 1/(2N)` to the real
interval, where the amplitude has the expansion `n48_AmpHyp` (with `|1 − wξ^r| ≥ 1/(5N)`); the
sides are bounded by a mean-value bound of `Φ`, the rest of the line by `n48_AAHyp` and the
Gaussian bound of `V189.re_shift_le`; Lemma P190 on `[−1/(2N), 1/(2N)]` with `κ = 3/32`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189 MockTheta.V190

/-! ### Definitions -/

/-- The saddle `u₀ = −π/(6N)`. -/
def n48_cu0 (N : ℕ) : ℝ := -(π / (6 * N))

/-- `w(x) = c·e^{i(u₀ + x)}`. -/
def n48_cw (N : ℕ) (c x : ℂ) : ℂ := c * cexp (I * ((n48_cu0 N : ℂ) + x))

/-- The amplitude coefficients `𝔞_k(x) = e^{i(u₀ + x)/2}·e^{q₀(w)}·e_k(w)`, `w = c·e^{i(u₀+x)}`. -/
def n48_ca (N : ℕ) (ξ c : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  cexp (I * ((n48_cu0 N : ℂ) + x) / 2) * cexp (n48_qc N ξ (n48_cw N c x) 0) *
    eRec (n48_qe N ξ (n48_cw N c x)) k

/-- The phase `Ψ_N(x) = Ψ(Nx)/N²`. -/
def n48_cPsi (N : ℕ) (x : ℂ) : ℂ := PsiA (N * x) / N ^ 2

/-- The coefficients `b_j = c_j/c₀` of Lemma P190 for `Ψ_N`, `β`, `𝔞_k`. -/
def n48_cb (N : ℕ) (ξ c : ℂ) (j : ℕ) : ℂ :=
  lapCoef (n48_cPsi N) βA (n48_ca N ξ c) j / n48_ca N ξ c 0 0

/-- The constant `(2/√3)^{1/2}·e^{−iπ/12}·𝔞₀(0)`. -/
def n48_cK (N : ℕ) (ξ c : ℂ) : ℂ :=
  ((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) * n48_ca N ξ c 0 0

/-- The amplitude on the real line: `e^{τ/8 + iũ/2 + LA(w, 1, τ)}`, `ũ = u₀ + v`. -/
def n48_cA (N : ℕ) (ξ c : ℂ) (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (τ / 8 + I * ((n48_cu0 N : ℂ) + v) / 2 + n48_LA N ξ (n48_cw N c v) 1 τ)

/-! ### The constant -/

lemma n48_ca_zero_zero (N : ℕ) (ξ c : ℂ) : n48_ca N ξ c 0 0 =
    cexp (I * (n48_cu0 N : ℂ) / 2) * cexp (n48_qc N ξ (c * cexp (I * (n48_cu0 N : ℂ))) 0) := by
  simp [n48_ca, n48_cw, eRec_zero]

lemma n48_ca_zero_ne (N : ℕ) (ξ c : ℂ) : n48_ca N ξ c 0 0 ≠ 0 := by
  rw [n48_ca_zero_zero]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The explicit constant: `(2/√3)^{1/2}·e^{−iπ/12}·e^{iu₀/2}·exp(q₀(w₀))`, `w₀ = c·e^{iu₀}`. -/
lemma n48_cK_eq (N : ℕ) (ξ c : ℂ) : n48_cK N ξ c = ((√(2 / √3) : ℝ) : ℂ) * cexp (-(π * I / 12)) *
    cexp (I * (n48_cu0 N : ℂ) / 2) * cexp (n48_qc N ξ (c * cexp (I * (n48_cu0 N : ℂ))) 0) := by
  rw [n48_cK, n48_ca_zero_zero]; ring

lemma n48_cK_ne (N : ℕ) (ξ c : ℂ) : n48_cK N ξ c ≠ 0 := by
  rw [n48_cK]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (n48_ca_zero_ne N ξ c)
  exact ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

lemma n48_clapCoef_zero (N : ℕ) (ξ c : ℂ) :
    lapCoef (n48_cPsi N) βA (n48_ca N ξ c) 0 = n48_ca N ξ c 0 0 := by
  simp [lapCoef, lapIdx, lapTerm, qc, tcoef, Finset.filter_singleton]

lemma n48_cb_zero (N : ℕ) (ξ c : ℂ) : n48_cb N ξ c 0 = 1 := by
  rw [n48_cb, n48_clapCoef_zero, div_self (n48_ca_zero_ne N ξ c)]

/-! ### The point `w` -/

lemma n48_cu0_mul {N : ℕ} (hN : 0 < N) : (N : ℝ) * n48_cu0 N = -(π / 6) := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n48_cu0]; field_simp

lemma n48_cu0_mulC {N : ℕ} (hN : 0 < N) : (N : ℂ) * (n48_cu0 N : ℂ) = ((-(π / 6) : ℝ) : ℂ) := by
  rw [← n48_cu0_mul hN]; push_cast; ring

/-- `(c·e^{iu})^N = i·e^{iNu}`. -/
lemma n48_cpow_w {N : ℕ} {c : ℂ} (hcN : c ^ N = I) (u : ℂ) :
    (c * cexp (I * u)) ^ N = I * cexp (I * (N * u)) := by
  rw [mul_pow, hcN, ← Complex.exp_nat_mul]; congr 2; ring

lemma n48_cw_pow {N : ℕ} (hN : 0 < N) {c : ℂ} (hcN : c ^ N = I) (x : ℂ) :
    n48_cw N c x ^ N = zA (N * x) := by
  rw [n48_cw, n48_cpow_w hcN, zA, mul_add, n48_cu0_mulC hN]

/-- On the rectangle `|Re u − u₀| ≤ 1/(2N)`, `0 ≤ Im u ≤ 1/(40N)`: `w^N ∈ Bd`, `|w| = e^{−Im u}`. -/
lemma n48_cw_rect {N : ℕ} (hN : 0 < N) {c : ℂ} (hc : ‖c‖ = 1) (hcN : c ^ N = I) {u : ℂ}
    (hx : |u.re - n48_cu0 N| ≤ 1 / (2 * N)) (hy0 : 0 ≤ u.im) (hy : u.im ≤ 1 / (40 * N)) :
    (c * cexp (I * u)) ^ N ∈ Bd ∧ ‖c * cexp (I * u)‖ = Real.exp (-u.im) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (N : ℂ) * u = ((N * u.re : ℝ) : ℂ) + ((N * u.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im u]
    push_cast; ring
  have hx' : |N * u.re + π / 6| ≤ 1 / 2 := by
    have : N * u.re + π / 6 = N * (u.re - n48_cu0 N) := by
      rw [mul_sub, n48_cu0_mul hN]; ring
    rw [this, abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |u.re - n48_cu0 N| ≤ N * (1 / (2 * N)) := by gcongr
      _ = 1 / 2 := by field_simp
  have hy' : N * u.im ≤ 1 / 40 := by
    calc (N : ℝ) * u.im ≤ N * (1 / (40 * N)) := by gcongr
      _ = 1 / 40 := by field_simp
  refine ⟨?_, ?_⟩
  · rw [n48_cpow_w hcN, e]
    exact (V190.w_rect hx' (by positivity) hy').1
  · rw [norm_mul, hc, one_mul, Complex.norm_exp]
    congr 1; simp

/-- Consequences on the rectangle: `|w| ≤ 1`, `w ≠ 1` and `|1 − wξ^r| ≥ 1/(5N)`. -/
lemma n48_cw_rect2 {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1) (hc : ‖c‖ = 1)
    (hcN : c ^ N = I) {u : ℂ} (hx : |u.re - n48_cu0 N| ≤ 1 / (2 * N)) (hy0 : 0 ≤ u.im)
    (hy : u.im ≤ 1 / (40 * N)) :
    ‖c * cexp (I * u)‖ ≤ 1 ∧ c * cexp (I * u) ≠ 1 ∧
      ∀ r < N, 1 / (5 * N) ≤ ‖1 - c * cexp (I * u) * ξ ^ r‖ := by
  obtain ⟨hB, hn⟩ := n48_cw_rect hN hc hcN hx hy0 hy
  have h5 := (mem_Bd hB).2.2
  have hle : ‖c * cexp (I * u)‖ ≤ 1 := by rw [hn]; exact Real.exp_le_one_iff.2 (by linarith)
  have hξn := n48_norm_xi hN hξ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨hle, fun h ↦ ?_, fun r _ ↦ ?_⟩
  · rw [h, one_pow, sub_self, norm_zero] at h5; linarith
  · set w := c * cexp (I * u)
    have hp : (w * ξ ^ r) ^ N = w ^ N := by
      rw [mul_pow, ← pow_mul, mul_comm r N, pow_mul, hξ, one_pow, mul_one]
    have hwn : ‖w * ξ ^ r‖ ≤ 1 := by rw [norm_mul, norm_pow, hξn, one_pow, mul_one]; exact hle
    have := n48_norm_one_sub_pow_le hwn N
    rw [hp] at this
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The phase -/

lemma n48_cPhi_eq {N : ℕ} (hN : 0 < N) (u : ℂ) : n48_Phi N I u = PhiI (N * u) / N ^ 2 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n48_Phi, PhiI, mul_assoc I]
  field_simp

lemma n48_cshift_eq {N : ℕ} (hN : 0 < N) (v : ℝ) :
    ((-(π / 6) : ℝ) : ℂ) + ((N * v : ℝ) : ℂ) = (N : ℂ) * ((n48_cu0 N : ℂ) + v) := by
  rw [mul_add, n48_cu0_mulC hN]; push_cast; ring

/-- `Ψ_N(v) = Φ(u₀ + v) − iV/(2N²)` on the real interval. -/
lemma n48_cPsi_real {N : ℕ} (hN : 0 < N) {v : ℝ} (hv : |v| ≤ 1 / (2 * N)) :
    n48_cPsi N v = n48_Phi N I ((n48_cu0 N : ℂ) + v) - V210.Vcl / 2 * I / N ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hv' : |N * v| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |v| ≤ N * (1 / (2 * N)) := by gcongr
      _ = 1 / 2 := by field_simp
  rw [n48_cPsi, show (N : ℂ) * (v : ℂ) = ((N * v : ℝ) : ℂ) by push_cast; ring, PsiA_real hv',
    n48_cshift_eq hN, n48_cPhi_eq hN]
  ring

lemma n48_cre_div_N {N : ℕ} (z τ : ℂ) :
    (z / (N : ℂ) ^ 2 / τ).re = (z / τ).re / (N : ℝ) ^ 2 := by
  rw [div_div, mul_comm, ← div_div, show (N : ℂ) ^ 2 = (((N : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re]

/-- The Gaussian bound on the real line: `Re((Φ(x) − iV/(2N²))/τ) ≤ −(3/32)(x − u₀)²/|τ|`. -/
lemma n48_cre_line {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : τ ∈ TA) (x : ℝ) :
    ((n48_Phi N I x - V210.Vcl / 2 * I / N ^ 2) / τ).re ≤
      -(3 / 32) * (x - n48_cu0 N) ^ 2 / ‖τ‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := re_shift_le hτ (N * (x - n48_cu0 N))
  have e : ((-(π / 6) : ℝ) : ℂ) + ((N * (x - n48_cu0 N) : ℝ) : ℂ) = (N : ℂ) * (x : ℂ) := by
    rw [← n48_cu0_mulC hN]; push_cast; ring
  rw [e] at h
  have e2 : n48_Phi N I x - V210.Vcl / 2 * I / N ^ 2 =
      (PhiI (N * x) - V210.Vcl / 2 * I) / (N : ℂ) ^ 2 := by rw [n48_cPhi_eq hN]; ring
  rw [e2, n48_cre_div_N]
  have e3 : -(3 / 32) * (x - n48_cu0 N) ^ 2 / ‖τ‖ =
      (-(3 / 32) * (N * (x - n48_cu0 N)) ^ 2 / ‖τ‖) / (N : ℝ) ^ 2 := by
    field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right h (by positivity)

/-! ### The phase `Ψ_N` at the saddle -/

lemma n48_cPsi_zero (N : ℕ) : n48_cPsi N 0 = 0 := by simp [n48_cPsi, PsiA_zero]

lemma n48_cderiv_cPsi (N : ℕ) :
    deriv (n48_cPsi N) = fun x ↦ N * deriv PsiA (N * x) / N ^ 2 := by
  funext x
  have : n48_cPsi N = fun x ↦ (fun y ↦ PsiA (N * y)) x / N ^ 2 := rfl
  rw [this, deriv_div_const, deriv_comp_mul_left, smul_eq_mul]

lemma n48_cderiv_cPsi_zero (N : ℕ) : deriv (n48_cPsi N) 0 = 0 := by
  rw [n48_cderiv_cPsi]; simp [deriv_PsiA_zero]

lemma n48_cderiv2_cPsi_zero {N : ℕ} (hN : 0 < N) : deriv (deriv (n48_cPsi N)) 0 = -βA := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [n48_cderiv_cPsi]
  have : (fun x ↦ (N : ℂ) * deriv PsiA (N * x) / N ^ 2) =
      fun x ↦ (fun y ↦ (N : ℂ) * deriv PsiA y / N ^ 2) (N * x) := rfl
  have h := deriv_comp_mul_left (N : ℂ) (fun y ↦ (N : ℂ) * deriv PsiA y / N ^ 2) 0
  rw [this, h, smul_eq_mul, deriv_div_const, deriv_const_mul_field', mul_zero]
  simp only [deriv2_PsiA_zero]
  field_simp

lemma n48_canalyticAt_cPsi (N : ℕ) : AnalyticAt ℂ (n48_cPsi N) 0 := by
  have h : AnalyticAt ℂ PsiA ((N : ℂ) * 0) := by rw [mul_zero]; exact analyticAt_PsiA
  exact (h.comp (analyticAt_const.mul analyticAt_id)).div_const

lemma n48_continuousOn_cPsi {N : ℕ} (hN : 0 < N) :
    ContinuousOn (fun v : ℝ ↦ n48_cPsi N v) (Icc (-(1 / (2 * N))) (1 / (2 * N))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (fun v : ℝ ↦ n48_cPsi N v) =
      (fun x ↦ x / (N : ℂ) ^ 2) ∘ (fun v : ℝ ↦ PsiA v) ∘ (fun v : ℝ ↦ N * v) := by
    funext v; simp [n48_cPsi]
  rw [e]
  refine (continuous_id.div_const _).continuousOn.comp (continuousOn_PsiA.comp
    (continuous_const.mul continuous_id).continuousOn fun v hv ↦ ?_) (mapsTo_univ _ _)
  have h := abs_le.2 hv
  have : |(N : ℝ) * v| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |v| ≤ N * (1 / (2 * N)) := by gcongr
      _ = 1 / 2 := by field_simp
  exact abs_le.1 this

lemma n48_cre_cPsi {N : ℕ} (hN : 0 < N) {τ : ℂ} (hτ : τ ∈ TA) {v : ℝ}
    (hv : |v| ≤ 1 / (2 * N)) : (n48_cPsi N v / τ).re ≤ -(3 / 32) * v ^ 2 / ‖τ‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hv' : |N * v| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hN0]
    calc (N : ℝ) * |v| ≤ N * (1 / (2 * N)) := by gcongr
      _ = 1 / 2 := by field_simp
  have h := re_PsiA hτ hv'
  rw [n48_cPsi, show (N : ℂ) * (v : ℂ) = ((N * v : ℝ) : ℂ) by push_cast; ring, n48_cre_div_N]
  have e3 : -(3 / 32) * v ^ 2 / ‖τ‖ = (-(3 / 32) * (N * v) ^ 2 / ‖τ‖) / (N : ℝ) ^ 2 := by
    field_simp
  rw [e3]
  exact div_le_div_of_nonneg_right h (by positivity)

/-! ### The amplitude coefficients -/

lemma n48_creal_rect {N : ℕ} {v : ℝ} (hv : |v| ≤ 1 / (2 * N)) :
    |((n48_cu0 N : ℂ) + v).re - n48_cu0 N| ≤ 1 / (2 * N) ∧ 0 ≤ ((n48_cu0 N : ℂ) + v).im ∧
      ((n48_cu0 N : ℂ) + v).im ≤ 1 / (40 * N) := by
  refine ⟨by simpa using hv, by simp, by simp⟩

lemma n48_creal_slit {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1) (hc : ‖c‖ = 1)
    (hcN : c ^ N = I) {v : ℝ} (hv : |v| ≤ 1 / (2 * N)) :
    ∀ r < N, 1 - n48_cw N c v * ξ ^ r ∈ slitPlane := by
  obtain ⟨h1, h2, h3⟩ := n48_creal_rect (N := N) hv
  obtain ⟨hle, -, hδ⟩ := n48_cw_rect2 hN hξ hc hcN h1 h2 h3
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro r hr
  have hξn := n48_norm_xi hN hξ
  refine mem_Ud_of_norm_le (by rw [norm_mul, norm_pow, hξn, one_pow, mul_one, n48_cw]; exact hle)
    fun h ↦ ?_
  have := hδ r hr
  rw [← n48_cw, h, sub_self, norm_zero] at this
  have : (0 : ℝ) < 1 / (5 * N) := by positivity
  linarith

lemma n48_cdifferentiableAt_ca (N : ℕ) {ξ c x : ℂ}
    (hx : ∀ r < N, 1 - n48_cw N c x * ξ ^ r ∈ slitPlane) (k : ℕ) :
    DifferentiableAt ℂ (n48_ca N ξ c k) x := by
  have hcw : DifferentiableAt ℂ (n48_cw N c) x := by unfold n48_cw; fun_prop
  have hq := (n48_differentiableAt_qc N hx 0).comp x hcw
  have he := (n48_differentiableAt_eRec N hx k).comp x hcw
  have h1 : DifferentiableAt ℂ (fun x ↦ cexp (I * ((n48_cu0 N : ℂ) + x) / 2)) x := by fun_prop
  exact (h1.mul hq.cexp).mul he

/-- The open set where all `1 − wξ^r` lie in the slit plane. -/
def n48_cU (N : ℕ) (ξ c : ℂ) : Set ℂ :=
  ⋂ r ∈ Finset.range N, {x | 1 - n48_cw N c x * ξ ^ r ∈ slitPlane}

lemma n48_cisOpen_cU (N : ℕ) (ξ c : ℂ) : IsOpen (n48_cU N ξ c) :=
  isOpen_biInter_finset fun r _ ↦ isOpen_slitPlane.preimage (by unfold n48_cw; fun_prop)

lemma n48_cmem_cU {N : ℕ} {ξ c x : ℂ} :
    x ∈ n48_cU N ξ c ↔ ∀ r < N, 1 - n48_cw N c x * ξ ^ r ∈ slitPlane := by
  simp [n48_cU]

lemma n48_canalyticAt_ca {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1) (hc : ‖c‖ = 1)
    (hcN : c ^ N = I) (k : ℕ) : AnalyticAt ℂ (n48_ca N ξ c k) 0 := by
  have h0 : (0 : ℂ) ∈ n48_cU N ξ c := by
    rw [n48_cmem_cU]
    have := n48_creal_slit hN hξ hc hcN (v := 0) (by simp)
    simpa using this
  exact DifferentiableOn.analyticAt (s := n48_cU N ξ c)
    (fun x hx ↦ (n48_cdifferentiableAt_ca N (n48_cmem_cU.1 hx) k).differentiableWithinAt)
    ((n48_cisOpen_cU N ξ c).mem_nhds h0)

lemma n48_continuousOn_ca {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1) (hc : ‖c‖ = 1)
    (hcN : c ^ N = I) (k : ℕ) :
    ContinuousOn (fun v : ℝ ↦ n48_ca N ξ c k v) (Icc (-(1 / (2 * N))) (1 / (2 * N))) :=
  fun _ hv ↦ ((n48_cdifferentiableAt_ca N (n48_creal_slit hN hξ hc hcN (abs_le.2 hv))
    k).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-! ### The integrand -/

/-- On the real interval: `G(u₀ + v) = e^{iV/(2N²τ)}·A(v, τ)·e^{Ψ_N(v)/τ}`. -/
lemma n48_cGN_real {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) {τ : ℂ} (hτ : τ ∈ Sec) {v : ℝ} (hv : |v| ≤ 1 / (2 * N)) :
    n48_GN ξ c τ ((n48_cu0 N : ℂ) + v) = cexp (I * V210.Vcl / (2 * N ^ 2 * τ)) *
      (n48_cA N ξ c v τ * cexp (n48_cPsi N v / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hτ.1; rw [h, Complex.zero_re] at this; linarith
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨h1, h2, h3⟩ := n48_creal_rect (N := N) hv
  obtain ⟨hle, hne, -⟩ := n48_cw_rect2 hN hξ hc hcN h1 h2 h3
  rw [n48_GN_eq hN hP hξ hτ hle hne, hcN, n48_cPsi_real hN hv, n48_cA, n48_cw,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp
  ring

lemma n48_cA_eq {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) {τ : ℂ} (hτ : τ ∈ Sec) {v : ℝ} (hv : |v| ≤ 1 / (2 * N)) :
    n48_cA N ξ c v τ = n48_GN ξ c τ ((n48_cu0 N : ℂ) + v) *
      cexp (-(n48_Phi N I ((n48_cu0 N : ℂ) + v) / τ)) := by
  obtain ⟨h1, h2, h3⟩ := n48_creal_rect (N := N) hv
  obtain ⟨hle, hne, -⟩ := n48_cw_rect2 hN hξ hc hcN h1 h2 h3
  rw [n48_GN_eq hN hP hξ hτ hle hne, hcN, mul_comm (cexp _), mul_assoc, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, mul_one, n48_cA, n48_cw]

lemma n48_cdifferentiableAt_GN_rect {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ}
    (hx : |u.re - n48_cu0 N| ≤ 1 / (2 * N)) (hy0 : 0 ≤ u.im) (hy : u.im ≤ 1 / (40 * N)) :
    DifferentiableAt ℂ (n48_GN ξ c τ) u := by
  obtain ⟨hle, hne, -⟩ := n48_cw_rect2 hN hξ hc hcN hx hy0 hy
  have hξn := n48_norm_xi hN hξ
  refine n48_differentiableAt_GN hξn.le hτ ?_ hne
  rw [norm_mul]
  calc _ ≤ 1 * ‖n48_q ξ τ‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact n48_norm_q_lt hξn.le hτ

lemma n48_cdifferentiableAt_GN_up {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (n48_GN ξ c τ) u := by
  have hξn := n48_norm_xi hN hξ
  have hn : ‖c * cexp (I * u)‖ < 1 := by
    rw [norm_mul, hc, one_mul, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 (by simp; linarith)
  refine n48_differentiableAt_GN hξn.le hτ ?_ fun h ↦ by rw [h, norm_one] at hn; linarith
  rw [norm_mul]
  calc _ < 1 * 1 := mul_lt_mul'' hn (n48_norm_q_lt hξn.le hτ) (norm_nonneg _) (norm_nonneg _)
    _ = 1 := one_mul 1

lemma n48_continuous_Phi (N : ℕ) :
    Continuous fun v : ℝ ↦ n48_Phi N I ((n48_cu0 N : ℂ) + v) := by
  have h2 : Continuous fun v : ℝ ↦ V210.Li2 (I * cexp (I * N * ((n48_cu0 N : ℂ) + v))) :=
    continuousOn_Li2.comp_continuous (by fun_prop) fun v ↦ by
      simp only [mem_closedBall, dist_zero_right]
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
      simp
  unfold n48_Phi
  fun_prop

lemma n48_continuousOn_cA {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) {τ : ℂ} (hτ : τ ∈ Sec) :
    ContinuousOn (fun v : ℝ ↦ n48_cA N ξ c v τ) (Icc (-(1 / (2 * N))) (1 / (2 * N))) := by
  have hG : ContinuousOn (fun v : ℝ ↦ n48_GN ξ c τ ((n48_cu0 N : ℂ) + v))
      (Icc (-(1 / (2 * N))) (1 / (2 * N))) := fun v hv ↦ by
    obtain ⟨h1, h2, h3⟩ := n48_creal_rect (N := N) (abs_le.2 hv)
    exact ((n48_cdifferentiableAt_GN_rect hN hξ hc hcN hτ.1 h1 h2 h3).continuousAt.comp
      (f := fun v : ℝ ↦ (n48_cu0 N : ℂ) + v) (by fun_prop)).continuousWithinAt
  have hE : Continuous fun v : ℝ ↦ cexp (-(n48_Phi N I ((n48_cu0 N : ℂ) + v) / τ)) :=
    ((n48_continuous_Phi N).div_const τ).neg.cexp
  exact (hG.mul hE.continuousOn).congr fun v hv ↦
    n48_cA_eq hN hP hξ hc hcN hτ (abs_le.2 hv)

/-! ### The amplitude expansion on the real interval -/

/-- The case `K = 0` of `n48_AmpHyp`: the amplitude is bounded. -/
lemma n48_camp0 {N : ℕ} {ξ : ℂ} {δ : ℝ} (hA : n48_AmpHyp N ξ δ) :
    ∃ ρ0 > 0, ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ τ ∈ Sec, ‖τ‖ ≤ ρ0 → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, δ ≤ ‖1 - w * ξ ^ r‖) → ‖cexp (τ / 8 + n48_LA N ξ w 1 τ)‖ ≤ C0 := by
  obtain ⟨ρ, hρ, CK, hCK⟩ := hA 0
  refine ⟨ρ, hρ, max CK 0, le_max_right _ _, fun τ hτ hτρ w hw hδ ↦ ?_⟩
  have := hCK τ hτ hτρ w hw hδ
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero, mul_one] at this
  exact this.trans (le_max_left _ _)

lemma n48_cnorm_exp_half {N : ℕ} (v : ℝ) : ‖cexp (I * ((n48_cu0 N : ℂ) + v) / 2)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- **The amplitude expansion** on `|v| ≤ 1/(2N)`, uniformly for `τ ∈ TA`, `|τ| ≤ ρ₀`. -/
lemma n48_camp_bound {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1) (hc : ‖c‖ = 1)
    (hcN : c ^ N = I) (hA : n48_AmpHyp N ξ (1 / (5 * N))) {ρ0 C0 : ℝ}
    (hC0 : 0 ≤ C0) (h0 : ∀ τ ∈ Sec, ‖τ‖ ≤ ρ0 → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, 1 / (5 * N) ≤ ‖1 - w * ξ ^ r‖) → ‖cexp (τ / 8 + n48_LA N ξ w 1 τ)‖ ≤ C0)
    (K : ℕ) : ∃ CK, ∀ τ ∈ {τ : ℂ | τ ∈ TA ∧ ‖τ‖ ≤ ρ0}, ∀ v : ℝ, |v| ≤ 1 / (2 * N) →
      ‖n48_cA N ξ c v τ - ∑ k ∈ Finset.range K, n48_ca N ξ c k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
  obtain ⟨ρK, hρK, CK, hCK⟩ := hA K
  have hb : ∀ k, ∃ B, ∀ v ∈ Icc (-(1 / (2 * N) : ℝ)) (1 / (2 * N)), ‖n48_ca N ξ c k v‖ ≤ B :=
    fun k ↦ isCompact_Icc.exists_bound_of_continuousOn (n48_continuousOn_ca hN hξ hc hcN k)
  choose B hB using hb
  have hB0 : ∀ k, 0 ≤ B k := fun k ↦ (norm_nonneg _).trans (hB k 0 (by
    simp only [mem_Icc]; constructor <;> [rw [neg_nonpos]; skip] <;> positivity))
  set M := C0 + ∑ k ∈ Finset.range K, B k
  have hM0 : 0 ≤ M := add_nonneg hC0 (Finset.sum_nonneg fun k _ ↦ hB0 k)
  refine ⟨max CK (M / ρK ^ K), fun τ hτ v hv ↦ ?_⟩
  obtain ⟨hTA, hτρ⟩ := hτ
  have hSec := TA_sec hTA
  have hτ1 : ‖τ‖ ≤ 1 := by linarith [TA_norm_le' hTA]
  obtain ⟨h1, h2, h3⟩ := n48_creal_rect (N := N) hv
  obtain ⟨hle, -, hδ⟩ := n48_cw_rect2 hN hξ hc hcN h1 h2 h3
  set w := n48_cw N c v
  have e : n48_cA N ξ c v τ - ∑ k ∈ Finset.range K, n48_ca N ξ c k v * τ ^ k =
      cexp (I * ((n48_cu0 N : ℂ) + v) / 2) * (cexp (τ / 8 + n48_LA N ξ w 1 τ) -
        cexp (n48_qc N ξ w 0) * ∑ k ∈ Finset.range K, eRec (n48_qe N ξ w) k * τ ^ k) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, n48_cA,
      show τ / 8 + I * ((n48_cu0 N : ℂ) + v) / 2 + n48_LA N ξ w 1 τ =
        I * ((n48_cu0 N : ℂ) + v) / 2 + (τ / 8 + n48_LA N ξ w 1 τ) by ring,
      Complex.exp_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [n48_ca, w]; ring
  have hTK : 0 ≤ ‖τ‖ ^ K := by positivity
  by_cases hρ : ‖τ‖ ≤ ρK
  · rw [e, norm_mul, n48_cnorm_exp_half, one_mul]
    exact (hCK τ hSec hρ w hle hδ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hTK)
  · replace hρ := not_le.1 hρ
    have hA0 : ‖n48_cA N ξ c v τ‖ ≤ C0 := by
      rw [n48_cA, show τ / 8 + I * ((n48_cu0 N : ℂ) + v) / 2 + n48_LA N ξ w 1 τ =
        I * ((n48_cu0 N : ℂ) + v) / 2 + (τ / 8 + n48_LA N ξ w 1 τ) by ring, Complex.exp_add,
        norm_mul, n48_cnorm_exp_half, one_mul]
      exact h0 τ hSec hτρ w hle hδ
    have hS : ‖∑ k ∈ Finset.range K, n48_ca N ξ c k v * τ ^ k‖ ≤ ∑ k ∈ Finset.range K, B k := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_pow]
      calc ‖n48_ca N ξ c k v‖ * ‖τ‖ ^ k ≤ B k * 1 :=
            mul_le_mul (hB k v (abs_le.1 hv)) (pow_le_one₀ (norm_nonneg _) hτ1) (by positivity)
              (hB0 k)
        _ = B k := mul_one _
    have hMx : M ≤ M / ρK ^ K * ‖τ‖ ^ K := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρK.le hρ.le K) hM0
    calc _ ≤ ‖n48_cA N ξ c v τ‖ + ‖∑ k ∈ Finset.range K, n48_ca N ξ c k v * τ ^ k‖ :=
          norm_sub_le _ _
      _ ≤ M := add_le_add hA0 hS
      _ ≤ M / ρK ^ K * ‖τ‖ ^ K := hMx
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hTK

/-! ### The tail and the sides -/

/-- The part of the integral outside `[−δ, δ]`, to the order `T^J√T`. -/
lemma n48_ctail {h : ℝ → ℂ} {B c T δ : ℝ} (hc : 0 < c) (hT : 0 < T) (hδ : 0 < δ) (J p : ℕ)
    (hcont : Continuous h) (hb : ∀ v, ‖h v‖ ≤ B / T ^ p * Real.exp (-(c * v ^ 2) / T)) :
    ‖(∫ v, h v) - ∫ v in (-δ)..δ, h v‖ ≤
      B * ((J + p).factorial * (2 / (c * δ ^ 2)) ^ (J + p)) * √(2 * π / c) * (T ^ J * √T) := by
  have h0 : 0 ≤ B / T ^ p :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)
  set B' := B / T ^ p
  have hgi : Integrable fun v : ℝ ↦ B' * Real.exp (-(c / T) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul B'
  have hi : Integrable h := hgi.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v ↦ (hb v).trans_eq (by congr 2; ring))
  set e0 := Real.exp (-(c * δ ^ 2 / 2 / T))
  have hg2 : Integrable fun v : ℝ ↦ B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hsplit : (∫ v, h v) - ∫ v in (-δ)..δ, h v = ∫ v in (Icc (-δ) δ)ᶜ, h v := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl measurableSet_Icc hi]
    ring
  rw [hsplit]
  have hpt : ∀ v ∈ (Icc (-δ) δ)ᶜ, ‖h v‖ ≤ B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) := by
    intro v hv
    have hv1 : δ ^ 2 ≤ v ^ 2 := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h <;> nlinarith
    refine (hb v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [div_le_iff₀ hT]
    have : -(c * δ ^ 2 / 2 / T) * T = -(c * δ ^ 2 / 2) := by field_simp
    have : -(c / (2 * T)) * v ^ 2 * T = -(c / 2) * v ^ 2 := by field_simp
    nlinarith
  have he0 : e0 ≤ (J + p).factorial * (2 / (c * δ ^ 2)) ^ (J + p) * T ^ (J + p) := by
    have := V190.expNeg_le (c := c * δ ^ 2 / 2) (T := T) (by positivity) hT (J + p)
    refine this.trans_eq ?_
    rw [show T / (c * δ ^ 2 / 2) = 2 / (c * δ ^ 2) * T by field_simp, mul_pow, mul_assoc]
  calc ‖∫ v in (Icc (-δ) δ)ᶜ, h v‖
      ≤ ∫ v in (Icc (-δ) δ)ᶜ, B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        norm_integral_le_of_norm_le hg2.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpt)
    _ ≤ ∫ v, B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        setIntegral_le_integral hg2 (ae_of_all _ fun _ ↦ by positivity)
    _ = B' * e0 * √(2 * π / c * T) := by
        rw [integral_const_mul, integral_gaussian]; congr 2; field_simp
    _ ≤ B / T ^ p * ((J + p).factorial * (2 / (c * δ ^ 2)) ^ (J + p) * T ^ (J + p)) *
          (√(2 * π / c) * √T) := by
        rw [Real.sqrt_mul (by positivity)]; gcongr
    _ = _ := by field_simp; ring

/-- The mean-value bound of `Φ_i` on a vertical segment over `|x₀ + π/6| ≤ 1/2`. -/
lemma n48_cseg : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ x0 y : ℝ, |x0 + π / 6| ≤ 1 / 2 → 0 ≤ y → y ≤ 1 / 40 →
    ‖PhiI ((x0 : ℂ) + y * I) - PhiI x0‖ ≤ Mφ * y := by
  obtain ⟨M0', hM0'⟩ := isCompact_Bd.exists_bound_of_continuousOn continuousOn_log_one_sub
  set M0 := max M0' 0
  have hM0 : ∀ ξ ∈ Bd, ‖Complex.log (1 - ξ)‖ ≤ M0 :=
    fun ξ h ↦ (hM0' ξ h).trans (le_max_left _ _)
  have hM00 : 0 ≤ M0 := le_max_right _ _
  set Mφ := 2 + M0 / 2
  refine ⟨Mφ, by positivity, fun x0 y hx hy0 hy40 ↦ ?_⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) y, I * cexp (I * ((x0 : ℂ) + s * I)) ∈ Bd :=
    fun s hs ↦ (V190.w_rect hx hs.1 (by linarith [hs.2])).1
  have hPI : ∀ s ∈ Icc (0 : ℝ) y,
      PhiI ((x0 : ℂ) + s * I) = PhiIc ((x0 : ℂ) + s * I) := fun s hs ↦ by
    have h1 := (mem_Bd (hmem s hs)).2.2
    refine (PhiIc_eq (by simpa using hs.1) fun h ↦ ?_).symm
    rw [h, sub_self, norm_zero] at h1; linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) y, HasDerivWithinAt (fun s : ℝ ↦ PhiIc ((x0 : ℂ) + s * I))
      (PhiI' ((x0 : ℂ) + s * I) * I) (Icc 0 y) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (x0 : ℂ) + s * I) I s := by
      have := ((hasDerivAt_id (s : ℂ)).comp_ofReal).mul_const I
      simpa using this.const_add (x0 : ℂ)
    exact ((hasDerivAt_PhiIc (mem_Bd (hmem s hs)).1).comp s h1).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) y, ‖PhiI' ((x0 : ℂ) + s * I) * I‖ ≤ Mφ := fun s hs ↦ by
    have hs' : s ∈ Icc (0 : ℝ) y := Ico_subset_Icc_self hs
    rw [norm_mul, Complex.norm_I, mul_one, PhiI']
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hu : ‖(x0 : ℂ) + s * I‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      have := abs_le.1 hx
      have hp := Real.pi_lt_d2
      have hp0 := Real.pi_pos
      have : |x0| ≤ π / 6 + 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [hs'.2]
    have hl := hM0 _ (hmem s hs')
    simp only [Mφ]; linarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd y (right_mem_Icc.2 hy0)
  rw [hPI y (right_mem_Icc.2 hy0), show PhiI x0 = PhiIc ((x0 : ℂ) + (0 : ℝ) * I) by
    rw [← hPI 0 (left_mem_Icc.2 hy0)]; simp]
  simpa using this

/-- The two vertical sides: `|G(x₀ + iy)| ≤ |e^{iV/(2N²τ)}|·K₂·e^{−(3/(128N²))/|τ|}` for
`|x₀ − u₀| = 1/(2N)`, `0 ≤ y ≤ t/2`. -/
lemma n48_cside {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) {ρ0 C0 : ℝ} (hC0 : 0 ≤ C0)
    (h0 : ∀ τ ∈ Sec, ‖τ‖ ≤ ρ0 → ∀ w : ℂ, ‖w‖ ≤ 1 →
      (∀ r < N, 1 / (5 * N) ≤ ‖1 - w * ξ ^ r‖) → ‖cexp (τ / 8 + n48_LA N ξ w 1 τ)‖ ≤ C0) :
    ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ τ ∈ TA, ‖τ‖ ≤ ρ0 → τ.re ≤ 1 / (20 * N) → ∀ x0 : ℝ,
      |x0 - n48_cu0 N| = 1 / (2 * N) → ∀ y : ℝ, 0 ≤ y → y ≤ τ.re / 2 →
      ‖n48_GN ξ c τ ((x0 : ℂ) + y * I)‖ ≤ ‖cexp (I * V210.Vcl / (2 * N ^ 2 * τ))‖ *
        (K2 * Real.exp (-(3 / (128 * N ^ 2)) / ‖τ‖)) := by
  obtain ⟨Mφ, hMφ, hseg⟩ := n48_cseg
  refine ⟨C0 * Real.exp (Mφ / 2), by positivity, fun τ hτ hρ ht x0 hx0 y hy0 hy ↦ ?_⟩
  have hSec := TA_sec hτ
  have hτ0 := TA_ne hτ
  have hNτ : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have htN : τ.re ≤ ‖τ‖ := Complex.re_le_norm τ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set u : ℂ := (x0 : ℂ) + y * I with hudef
  have hure : u.re = x0 := by simp [u]
  have huim : u.im = y := by simp [u]
  have hy40 : y ≤ 1 / (40 * N) := by
    have : 1 / (20 * (N : ℝ)) / 2 = 1 / (40 * N) := by field_simp; ring
    linarith
  obtain ⟨hle, hne, hδ⟩ := n48_cw_rect2 hN hξ hc hcN (u := u) (by rw [hure, hx0])
    (by rw [huim]; exact hy0) (by rw [huim]; exact hy40)
  set E := cexp (I * V210.Vcl / (2 * N ^ 2 * τ))
  set c' : ℂ := V210.Vcl / 2 * I / N ^ 2
  rw [n48_GN_eq hN hP hξ hSec hle hne, hcN]
  have e1 : cexp (τ / 8 + I * u / 2 + n48_LA N ξ (c * cexp (I * u)) 1 τ) =
      cexp (I * u / 2) * cexp (τ / 8 + n48_LA N ξ (c * cexp (I * u)) 1 τ) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (n48_Phi N I u / τ) = E * cexp ((n48_Phi N I u - c') / τ) := by
    rw [← Complex.exp_add]; congr 1; simp only [c']; field_simp; ring
  rw [e1, e2, norm_mul, norm_mul, norm_mul, Complex.norm_exp ((n48_Phi N I u - c') / τ)]
  have hIu : ‖cexp (I * u / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]; simp [u]; linarith
  have hLA := h0 τ hSec hρ _ hle hδ
  -- the real part of the phase
  have hre0 := n48_cre_line hN hτ x0
  have hsq : (x0 - n48_cu0 N) ^ 2 = 1 / (4 * N ^ 2) := by
    rw [← sq_abs, hx0]; field_simp; ring
  rw [hsq] at hre0
  have hNu : (N : ℂ) * u = ((N * x0 : ℝ) : ℂ) + ((N * y : ℝ) : ℂ) * I := by
    simp only [u]; push_cast; ring
  have hx1 : |N * x0 + π / 6| ≤ 1 / 2 := by
    have : N * x0 + π / 6 = N * (x0 - n48_cu0 N) := by rw [mul_sub, n48_cu0_mul hN]; ring
    rw [this, abs_mul, abs_of_pos hN0, hx0]; field_simp; rfl
  have hy1 : N * y ≤ 1 / 40 := by
    calc (N : ℝ) * y ≤ N * (1 / (40 * N)) := by gcongr
      _ = 1 / 40 := by field_simp
  have hs := hseg (N * x0) (N * y) hx1 (by positivity) hy1
  rw [← hNu, show ((N * x0 : ℝ) : ℂ) = (N : ℂ) * x0 by push_cast; ring] at hs
  have hdiff : ‖n48_Phi N I u - n48_Phi N I x0‖ ≤ Mφ * y := by
    rw [n48_cPhi_eq hN, n48_cPhi_eq hN, ← sub_div, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc _ ≤ Mφ * (N * y) := hs
      _ ≤ Mφ * y * (N : ℝ) ^ 2 := by
        rw [show Mφ * y * (N : ℝ) ^ 2 = Mφ * (N * y) * N by ring]
        exact le_mul_of_one_le_right (by positivity) hN1
  have hre1 : ((n48_Phi N I u - c') / τ).re ≤ -(3 / (128 * N ^ 2)) / ‖τ‖ + Mφ / 2 := by
    have e3 : (n48_Phi N I u - c') / τ = (n48_Phi N I x0 - c') / τ +
        (n48_Phi N I u - n48_Phi N I x0) / τ := by field_simp; ring
    rw [e3, add_re]
    have h3 : ((n48_Phi N I u - n48_Phi N I x0) / τ).re ≤ Mφ / 2 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_div, div_le_iff₀ hNτ]
      nlinarith
    have h4 : -(3 / 32) * (1 / (4 * (N : ℝ) ^ 2)) / ‖τ‖ = -(3 / (128 * N ^ 2)) / ‖τ‖ := by
      field_simp; ring
    linarith
  calc ‖E‖ * Real.exp ((n48_Phi N I u - c') / τ).re *
        (‖cexp (I * u / 2)‖ * ‖cexp (τ / 8 + n48_LA N ξ (c * cexp (I * u)) 1 τ)‖)
      ≤ ‖E‖ * Real.exp (-(3 / (128 * N ^ 2)) / ‖τ‖ + Mφ / 2) * (1 * C0) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- On the line `ℝ + it/2`: `G(u₀ + y + it/2) = e^{Φ(x)/τ}·e^{LA}`, `x = u₀ + y + tσ/2`. -/
lemma n48_cGN_top {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hP : n48_Prim N ξ) (hξ : ξ ^ N = 1)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) {t σ : ℝ} (hτ : N44.n44_tau t σ ∈ Sec) (y : ℝ) :
    n48_GN ξ c (N44.n44_tau t σ) (((y + n48_cu0 N : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) =
      cexp (n48_Phi N I ((y + n48_cu0 N + t * σ / 2 : ℝ) : ℂ) / N44.n44_tau t σ) *
      cexp (n48_LA N ξ (c * cexp (I * ((y + n48_cu0 N + t * σ / 2 : ℝ) : ℂ)))
        (cexp (-N44.n44_tau t σ / 2)) (N44.n44_tau t σ)) := by
  have h := n48_GN_line hN hP hξ hτ hc (y + n48_cu0 N + t * σ / 2)
  rw [hcN] at h
  rw [← h]
  congr 1
  simp only [N44.n44_tau]; push_cast; ring_nf; rw [I_sq]; ring

/-! ### The theorem -/

/-- **The saddle point on the real line** for `G^ξ_c`, `c^N = i` (v215 Lemma P259 (a) for
`N = 2`, `ξ = −1`; v216 Lemma P263 (a) for `N = 3`, `ξ = ω, ω²`): for `τ = t(1 + iσ)`,
`0 < t ≤ t₀`, `0 ≤ σ ≤ √15` and every `J`,
`G^ξ_c(τ) = e^{iV/(2N²τ)}·K·(Σ_{j<J} b_jτ^j + ε)`, `|ε| ≤ C|τ|^J`, given the amplitude
expansion `n48_AmpHyp` and the amplitude bound `n48_AAHyp`. -/
theorem n48_real_saddle {N : ℕ} (hN : 0 < N) {ξ c : ℂ} (hξ : ξ ^ N = 1) (hP : n48_Prim N ξ)
    (hc : ‖c‖ = 1) (hcN : c ^ N = I) (hA : ∀ δ > 0, n48_AmpHyp N ξ δ) (hAA : n48_AAHyp N ξ)
    (J : ℕ) : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
    ∃ ε : ℂ, V215.Gx ξ c (N44.n44_tau t σ) =
      cexp (I * V210.Vcl / (2 * N ^ 2 * N44.n44_tau t σ)) *
      n48_cK N ξ c * (∑ j ∈ Finset.range J, n48_cb N ξ c j * N44.n44_tau t σ ^ j + ε) ∧
      ‖ε‖ ≤ C * ‖N44.n44_tau t σ‖ ^ J := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hξn := n48_norm_xi hN hξ
  set δ : ℝ := 1 / (2 * N) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hA5 := hA (1 / (5 * N)) (by positivity)
  obtain ⟨ρ0, hρ0, C0, hC0, h0⟩ := n48_camp0 hA5
  obtain ⟨ρ1, hρ1, B1, p, hB1⟩ := hAA
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := n48_cPsi N) (𝔞 := n48_ca N ξ c)
    (A := n48_cA N ξ c) (β := βA) (δ := δ) (κ := 3 / 32) (T := {τ : ℂ | τ ∈ TA ∧ ‖τ‖ ≤ ρ0})
    hδ0 (by norm_num) (n48_continuousOn_cPsi hN) (n48_continuousOn_ca hN hξ hc hcN)
    (n48_canalyticAt_cPsi N) (n48_canalyticAt_ca hN hξ hc hcN) (n48_cPsi_zero N)
    (n48_cderiv_cPsi_zero N) (n48_cderiv2_cPsi_zero hN) (fun _ h ↦ TA_ne h.1)
    (fun _ h _ hv ↦ n48_cre_cPsi hN h.1 hv)
    (fun _ h ↦ n48_continuousOn_cA hN hP hξ hc hcN (TA_sec h.1))
    (n48_camp_bound hN hξ hc hcN hA5 hC0 h0) J
  obtain ⟨K2, hK2, hside0⟩ := n48_cside hN hP hξ hc hcN hC0 h0
  set cs : ℝ := 3 / (128 * N ^ 2) with hcs
  have hcs0 : 0 < cs := by positivity
  set B0 := B1 * Real.exp 1 with hB0
  set Ct := B0 * ((J + p).factorial * (2 / (3 / 64 * δ ^ 2)) ^ (J + p)) * √(2 * π / (3 / 64))
  set Cs := 2 * K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1)) with hCs
  set s3 : ℝ := √(2 / √3)
  have hs3 : 0 < s3 := Real.sqrt_pos.2 (by positivity)
  set Kc := n48_cK N ξ c
  have hKc : 0 < ‖Kc‖ := norm_pos_iff.2 (n48_cK_ne N ξ c)
  set K0 := (|C1| + Ct + Cs) / (√(2 * π) * ‖Kc‖)
  refine ⟨min (1 / (20 * N)) (min (ρ0 / 4) (ρ1 / 4)), K0,
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun t σ ht htt hσ0 hσ ↦ ?_⟩
  have ht20N : t ≤ 1 / (20 * N) := htt.trans (min_le_left _ _)
  have htρ0 : t ≤ ρ0 / 4 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htρ1 : t ≤ ρ1 / 4 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht20 : t ≤ 1 / 20 := ht20N.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  set τ : ℂ := N44.n44_tau t σ with hτdef
  have hre : τ.re = t := N44.n44_tau_re t σ
  have him : τ.im = t * σ := N44.n44_tau_im t σ
  have hτT : τ ∈ TA := ⟨by rw [hre]; exact ht, by rw [him]; positivity,
    by rw [him, hre]; nlinarith, by rw [hre]; exact ht20⟩
  have hSec := TA_sec hτT
  have hτ0 := TA_ne hτT
  set nt := ‖τ‖ with hntdef
  have hnt : 0 < nt := norm_pos_iff.2 hτ0
  have hnt4 : nt ≤ 4 * t := hre ▸ TA_norm_le hτT
  have hnt1 : nt ≤ 1 := by linarith [TA_norm_le' hτT]
  have htnt : t ≤ nt := hre ▸ Complex.re_le_norm τ
  have hτρ0 : nt ≤ ρ0 := by linarith
  have hτρ1 : nt ≤ ρ1 := by linarith
  have hσ2 : σ ^ 2 ≤ 15 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)]
  set E := cexp (I * V210.Vcl / (2 * N ^ 2 * τ)) with hEdef
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEn : 0 < ‖E‖ := norm_pos_iff.2 hE0
  set q : ℝ := t / 2 with hq
  have hq0 : 0 < q := by positivity
  have hq40 : q ≤ 1 / (40 * N) := by
    have : 1 / (20 * (N : ℝ)) / 2 = 1 / (40 * N) := by field_simp; ring
    simp only [q]; linarith
  have hNJ : 0 ≤ nt ^ J * √nt := by positivity
  set c' : ℂ := V210.Vcl / 2 * I / N ^ 2
  have hEc : ∀ z : ℂ, cexp (z / τ) = E * cexp ((z - c') / τ) := fun z ↦ by
    rw [← Complex.exp_add]; congr 1; simp only [c']; field_simp; ring
  -- the line `ℝ + it/2`
  set G := n48_GN ξ c τ
  set F : ℝ → ℂ := fun y ↦ G (((y + n48_cu0 N : ℝ) : ℂ) + (q : ℂ) * I) with hF
  have hg : V215.Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ y, F y := by
    rw [n48_Gx_line hξn.le hc.le hSec.1 hq0]
    congr 1
    exact (integral_add_right_eq_self (fun s : ℝ ↦ G ((s : ℂ) + (q : ℂ) * I)) (n48_cu0 N)).symm
  -- the tail
  have hcontF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    exact (n48_cdifferentiableAt_GN_up hN hξ hc hSec.1 (u := ((y + n48_cu0 N : ℝ) : ℂ) +
      (q : ℂ) * I) (by simp [hq0])).continuousAt.comp
      (f := fun y : ℝ ↦ ((y + n48_cu0 N : ℝ) : ℂ) + (q : ℂ) * I) (x := y) (by fun_prop)
  have hbF : ∀ y, ‖F y‖ ≤ ‖E‖ * B0 / nt ^ p * Real.exp (-((3 / 64) * y ^ 2) / nt) := fun y ↦ by
    set pp := t * σ / 2
    set x : ℝ := y + n48_cu0 N + pp
    have hFy : F y = cexp (n48_Phi N I x / τ) *
        cexp (n48_LA N ξ (c * cexp (I * x)) (cexp (-τ / 2)) τ) :=
      n48_cGN_top hN hP hξ hc hcN hSec y
    have h1 := hB1 τ hSec hτρ1 c hc x
    have h2 := n48_cre_line hN hτT x
    rw [← hntdef] at h1 h2
    have hx : x - n48_cu0 N = y + pp := by simp only [x]; ring
    rw [hx] at h2
    have hkey : (3 / 64) * y ^ 2 - (3 / 32) * (y + pp) ^ 2 ≤ nt := by
      have : (3 / 32) * pp ^ 2 ≤ t := by
        have h4 : t * t * σ ^ 2 ≤ t * t * 15 := mul_le_mul_of_nonneg_left hσ2 (by positivity)
        have h5 : t * t ≤ t * (1 / 20) := mul_le_mul_of_nonneg_left ht20 ht.le
        have e : (3 / 32) * pp ^ 2 = 3 / 128 * (t * t * σ ^ 2) := by simp only [pp]; ring
        rw [e]; linarith
      have e : (3 / 64) * y ^ 2 - (3 / 32) * (y + pp) ^ 2 =
          (3 / 32) * pp ^ 2 - (3 / 64) * (y + 2 * pp) ^ 2 := by ring
      have := sq_nonneg (y + 2 * pp)
      linarith
    have h3 : -(3 / 32) * (y + pp) ^ 2 / nt ≤ 1 + -((3 / 64) * y ^ 2) / nt := by
      have e : -(3 / 32) * (y + pp) ^ 2 / nt =
          ((3 / 64) * y ^ 2 - (3 / 32) * (y + pp) ^ 2) / nt + -((3 / 64) * y ^ 2) / nt := by
        field_simp; ring
      rw [e]
      gcongr
      exact div_le_one_of_le₀ hkey hnt.le
    have hB1p : 0 ≤ B1 / nt ^ p := (norm_nonneg _).trans h1
    rw [hFy, hEc, norm_mul, norm_mul, Complex.norm_exp ((n48_Phi N I x - c') / τ)]
    calc ‖E‖ * Real.exp ((n48_Phi N I x - c') / τ).re *
          ‖cexp (n48_LA N ξ (c * cexp (I * x)) (cexp (-τ / 2)) τ)‖
        ≤ ‖E‖ * Real.exp (1 + -((3 / 64) * y ^ 2) / nt) * (B1 / nt ^ p) := by
          gcongr
          exact h2.trans h3
      _ = _ := by rw [Real.exp_add, hB0]; ring
  have htail := n48_ctail (c := 3 / 64) (δ := δ) (by norm_num) hnt hδ0 J p hcontF hbF
  have htail' : ‖(∫ y, F y) - ∫ y in (-δ)..δ, F y‖ ≤ ‖E‖ * Ct * (nt ^ J * √nt) :=
    htail.trans_eq (by simp only [Ct]; ring)
  -- the rectangle
  set a : ℝ := -δ + n48_cu0 N with ha
  set b : ℝ := δ + n48_cu0 N with hb
  have hd : ∀ u : ℂ, u.re ∈ uIcc a b → u.im ∈ uIcc 0 q → DifferentiableAt ℂ G u := by
    intro u hu1 hu2
    rw [uIcc_of_le (by simp only [a, b]; linarith)] at hu1
    rw [uIcc_of_le hq0.le] at hu2
    exact n48_cdifferentiableAt_GN_rect hN hξ hc hcN hSec.1
      (abs_le.2 ⟨by linarith [hu1.1], by linarith [hu1.2]⟩) hu2.1 (hu2.2.trans hq40)
  have e1 : ((a : ℂ)).re = a := Complex.ofReal_re a
  have e2 : ((a : ℂ)).im = 0 := Complex.ofReal_im a
  have e3 : ((b : ℂ) + (q : ℂ) * I).re = b := by simp
  have e4 : ((b : ℂ) + (q : ℂ) * I).im = q := by simp
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn G (a : ℂ)
    ((b : ℂ) + (q : ℂ) * I) (fun u hu ↦ by
      rw [mem_reProdIm, e1, e2, e3, e4] at hu
      exact (hd u hu.1 hu.2).differentiableWithinAt)
  rw [e1, e2, e3, e4] at hrect
  simp only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero] at hrect
  have hbot : ∫ x in a..b, G (x : ℂ) =
      E * ∫ v in (-δ)..δ, n48_cA N ξ c v τ * cexp (n48_cPsi N v / τ) := by
    rw [ha, hb, ← intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ G (x : ℂ)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le (by linarith)] at hv
    rw [← n48_cGN_real hN hP hξ hc hcN hSec (abs_le.2 hv)]
    congr 1; push_cast; ring
  have htop : ∫ x in a..b, G ((x : ℂ) + (q : ℂ) * I) = ∫ y in (-δ)..δ, F y := by
    rw [ha, hb, ← intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ G ((x : ℂ) + (q : ℂ) * I))]
  rw [hbot, htop] at hrect
  -- the sides
  have hside : ∀ x0 : ℝ, |x0 - n48_cu0 N| = δ →
      ‖∫ y in (0 : ℝ)..q, G ((x0 : ℂ) + y * I)‖ ≤ ‖E‖ * (Cs / 4) * (nt ^ J * √nt) := by
    intro x0 hx0
    have hb1 : ∀ y ∈ Set.uIoc (0 : ℝ) q, ‖G ((x0 : ℂ) + y * I)‖ ≤
        ‖E‖ * (K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1) * nt ^ (J + 1))) := by
      intro y hy
      rw [uIoc_of_le hq0.le] at hy
      refine (hside0 τ hτT hτρ0 (by rw [hre]; exact ht20N) x0 hx0 y hy.1.le
        (by rw [hre]; exact hy.2)).trans ?_
      gcongr
      have := V190.expNeg_le (c := cs) (T := nt) hcs0 hnt (J + 1)
      rw [show nt / cs = 1 / cs * nt by field_simp, mul_pow] at this
      rw [neg_div]
      exact this.trans_eq (by ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb1).trans ?_
    rw [sub_zero, abs_of_pos hq0]
    have hq2 : q ≤ nt / 2 := by simp only [q]; linarith
    have hpow : nt ^ (J + 1) * (nt / 2) ≤ nt ^ J * √nt / 2 := by
      have hs : nt ≤ √nt :=
        calc nt = √(nt ^ 2) := (Real.sqrt_sq hnt.le).symm
          _ ≤ √nt := Real.sqrt_le_sqrt (pow_le_of_le_one hnt.le hnt1 (by norm_num))
      have : nt ^ (J + 1) * (nt / 2) = nt ^ J * nt * nt / 2 := by ring
      rw [this]
      have h1 : nt ^ J * nt * nt ≤ nt ^ J * √nt * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hnt1 hnt.le (by positivity)
      linarith
    have hK : 0 ≤ ‖E‖ * (K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1))) := by positivity
    calc ‖E‖ * (K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1) * nt ^ (J + 1))) * q
        = ‖E‖ * (K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1))) * (nt ^ (J + 1) * q) := by ring
      _ ≤ ‖E‖ * (K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1))) *
            (nt ^ (J + 1) * (nt / 2)) := by gcongr
      _ ≤ ‖E‖ * (K2 * ((J + 1).factorial * (1 / cs) ^ (J + 1))) *
            (nt ^ J * √nt / 2) := by gcongr
      _ = _ := by rw [hCs]; ring
  have hsb := hside b (by simp only [b]; rw [add_sub_cancel_right, abs_of_pos hδ0])
  have hsa := hside a (by simp only [a]; rw [add_sub_cancel_right, abs_neg, abs_of_pos hδ0])
  -- Laplace's method on the real interval
  obtain ⟨-, hL⟩ := hC1 τ ⟨hτT, hτρ0⟩ hnt1
  rw [← hntdef] at hL
  set P := (2 * π * τ / βA) ^ (1 / 2 : ℂ)
  set a0 := n48_ca N ξ c 0 0
  have ha0 : a0 ≠ 0 := n48_ca_zero_ne N ξ c
  set S := ∑ j ∈ Finset.range J, n48_cb N ξ c j * τ ^ j
  have hS : ∑ j ∈ Finset.range J, lapCoef (n48_cPsi N) βA (n48_ca N ξ c) j * τ ^ j = a0 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := n48_ca_zero_ne N ξ c
    rw [n48_cb]; field_simp; rfl
  rw [hS] at hL
  set X := (∫ y, F y) - E * (P * (a0 * S)) with hXdef
  set Lp := ∫ v in (-δ)..δ, n48_cA N ξ c v τ * cexp (n48_cPsi N v / τ)
  have hX : X = ((∫ y, F y) - ∫ y in (-δ)..δ, F y) +
      E * (Lp - P * (a0 * S)) + (I * ∫ y in (0 : ℝ)..q, G ((b : ℂ) + y * I)) -
      I * ∫ y in (0 : ℝ)..q, G ((a : ℂ) + y * I) := by
    rw [hXdef]; linear_combination (-1 : ℂ) * hrect
  have hXb : ‖X‖ ≤ ‖E‖ * (|C1| + Ct + Cs) * (nt ^ J * √nt) := by
    rw [hX]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    have hC : C1 * (nt ^ J * √nt) ≤ |C1| * (nt ^ J * √nt) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hNJ
    have h2 : ‖E‖ * ‖Lp - P * (a0 * S)‖ ≤ ‖E‖ * (|C1| * (nt ^ J * √nt)) :=
      mul_le_mul_of_nonneg_left (hL.trans hC) (norm_nonneg _)
    have hCs0 : 0 ≤ ‖E‖ * Cs * (nt ^ J * √nt) := by rw [hCs]; positivity
    linarith
  -- the assembly
  have hx0 : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hxre : (2 * (π : ℂ) * τ).re = 2 * π * t := by simp [hre]
  have hxim : (2 * (π : ℂ) * τ).im = 2 * π * (t * σ) := by simp [him]
  have hm := main_constA hx0 (by rw [hxre]; positivity) (by rw [hxim]; positivity)
  set R := (2 * π * τ) ^ (-(1 / 2 : ℂ))
  have hae : aA 0 * cexp (-(π * I / 12)) = 1 := by
    rw [aA_zero, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have hRP : R * P = s3 * cexp (-(π * I / 12)) := by
    linear_combination (-(R * P)) * hae + cexp (-(π * I / 12)) * hm
  have hEK : E * Kc ≠ 0 := mul_ne_zero hE0 (n48_cK_ne N ξ c)
  refine ⟨R * X / (E * Kc), ?_, ?_⟩
  · rw [hg, show ∫ y, F y = X + E * (P * (a0 * S)) by rw [hXdef]; ring, mul_add,
      mul_add (E * Kc), mul_div_cancel₀ _ hEK]
    simp only [Kc, n48_cK]
    linear_combination E * a0 * S * hRP
  · have h3 : ‖R‖ = (√(2 * π) * √nt)⁻¹ := by
      rw [V189.norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hsN : 0 < √nt := Real.sqrt_pos.2 hnt
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    rw [norm_div, norm_mul, norm_mul, h3]
    calc (√(2 * π) * √nt)⁻¹ * ‖X‖ / (‖E‖ * ‖Kc‖)
        ≤ (√(2 * π) * √nt)⁻¹ * (‖E‖ * (|C1| + Ct + Cs) * (nt ^ J * √nt)) / (‖E‖ * ‖Kc‖) := by
          gcongr
      _ = K0 * nt ^ J := by simp only [K0]; field_simp

end MockTheta.N48
