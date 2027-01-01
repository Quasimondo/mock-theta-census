module

public import MockTheta.N76GT237
public import QSeries.Analytic.RemovableQuot
public import QSeries.Analytic.QPochhammerZeros
import Mathlib.Tactic

/-!
# v227 Lemma P289 (a): `𝔐`, `𝔑` are meromorphic with simple poles at `û = 2πk − 2jτi`, `k ≥ 1`

Notation of `MockTheta.N76EP288`: `𝔑 = n76_N τ = g/h` with the entire functions
`g(u) = e^{−u²/(2τ)}e^{iu/2}(z̃₀; p²)_∞/z̃₀` (`n76_ia_g`) and `h(u) = (z; Q)_∞`, `z = ie^{iu}`
(`n76_ia_h`); `𝔐 = z̃₀·𝔑`.

* `n76_ia_h_eq_zero`: `h(u) = 0` iff `û = 2πk − 2jτi` with `k ∈ ℤ`, `j ≥ 0`; all these zeros are
  simple (`n76_ia_deriv_h_ne`, from `QSeries.Analytic.deriv_qPochhammerInf_ne_zero`).
* `n76_ia_g_eq_zero`: `g = 0` at those with `k ≤ 0` (zeros of `(z̃₀; p²)_∞`), `g ≠ 0` at those
  with `k ≥ 1` (`n76_ia_g_ne_zero`).
* `n76_Nt τ = removableQuot g h`: `𝔑` with the removable singularities filled in
  (`QSeries.Analytic.analyticAt_removableQuot`); `n76_Mt τ = z̃₀·n76_Nt τ`.
* `n76_P289a`: the statement of Lemma P289 (a); `n76_ia_A_ge`: the poles satisfy `A(û) ≥ 2π`
  (on `L₁` or to its right), so `n76_Nt τ` is holomorphic on `{A(û) < 2π}` (`n76_ia_Nt_diffOn`).
* `n76_P291_full`, `n76_T237a_full`, `n76_T237b_full`: Lemma P291 and Theorem 237 (a), (b)
  without the hypothesis on `F` (take `F = n76_Nt τ`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-- The numerator `g(u) = e^{−u²/(2τ)}e^{iu/2}(z̃₀; p²)_∞/z̃₀` of `𝔑`. -/
def n76_ia_g (τ u : ℂ) : ℂ :=
  cexp (-u ^ 2 / (2 * τ)) * cexp (I * u / 2) * qPochhammerInf (n76_zt τ u) (n76_p2 τ) /
    n76_zt τ u

/-- The denominator `h(u) = (z; Q)_∞`, `z = ie^{iu}`, `Q = e^{−2τ}`. -/
def n76_ia_h (τ u : ℂ) : ℂ := qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))

/-- `𝔑` with its removable singularities filled in. -/
def n76_Nt (τ : ℂ) : ℂ → ℂ := removableQuot (n76_ia_g τ) (n76_ia_h τ)

/-- `𝔐` with its removable singularities filled in. -/
def n76_Mt (τ u : ℂ) : ℂ := n76_zt τ u * n76_Nt τ u

lemma n76_ia_N_eq (τ : ℂ) : n76_N τ = fun u ↦ n76_ia_g τ u / n76_ia_h τ u := by
  funext u
  simp only [n76_N, n76_M, n76_ic, n76_ia_g, n76_ia_h]
  ring

lemma n76_ia_zt_ne (τ u : ℂ) : n76_zt τ u ≠ 0 := Complex.exp_ne_zero _

lemma n76_ia_M_eq (τ : ℂ) : n76_M τ = (n76_zt τ) * n76_N τ := by
  funext u
  simp only [Pi.mul_apply, n76_N]
  field_simp [n76_ia_zt_ne τ u]

lemma n76_ia_zt_diff (τ : ℂ) : Differentiable ℂ (n76_zt τ) := by
  unfold n76_zt; fun_prop

lemma n76_ia_g_diff {τ : ℂ} (hτ : 0 < τ.re) : Differentiable ℂ (n76_ia_g τ) := by
  have hq := differentiable_qPochhammerInf (n76_norm_p2_lt hτ)
  have h1 : Differentiable ℂ fun u ↦ qPochhammerInf (n76_zt τ u) (n76_p2 τ) :=
    hq.comp (n76_ia_zt_diff τ)
  unfold n76_ia_g
  refine Differentiable.div ?_ (n76_ia_zt_diff τ) (n76_ia_zt_ne τ)
  exact ((by fun_prop : Differentiable ℂ fun u : ℂ ↦
    cexp (-u ^ 2 / (2 * τ)) * cexp (I * u / 2))).mul h1

lemma n76_ia_h_diff {τ : ℂ} (hτ : 0 < τ.re) : Differentiable ℂ (n76_ia_h τ) :=
  (differentiable_qPochhammerInf (n76_norm_Q hτ)).comp
    (by fun_prop : Differentiable ℂ fun u : ℂ ↦ I * cexp (I * u))

lemma n76_ia_eI (u : ℂ) (j : ℕ) (τ : ℂ) :
    I * cexp (I * u) * cexp (-2 * τ) ^ j = cexp (I * (u + π / 2) - 2 * j * τ) := by
  have hI : cexp (π / 2 * I) = I := n76_exp_half_pi_I
  rw [← Complex.exp_nat_mul, show cexp (I * (u + π / 2) - 2 * j * τ) =
    cexp (π / 2 * I) * cexp (I * u) * cexp (j * (-2 * τ)) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring, hI]

/-- The zeros of `(z; Q)_∞`: `û = 2πk − 2jτi`. -/
lemma n76_ia_h_eq_zero {τ : ℂ} (hτ : 0 < τ.re) (u : ℂ) :
    n76_ia_h τ u = 0 ↔ ∃ k : ℤ, ∃ j : ℕ, u + π / 2 = 2 * π * k - 2 * j * τ * I := by
  rw [n76_ia_h, qPochhammerInf_eq_zero_iff _ (n76_norm_Q hτ)]
  constructor
  · rintro ⟨j, hj⟩
    rw [n76_ia_eI, Complex.exp_eq_one_iff] at hj
    obtain ⟨n, hn⟩ := hj
    exact ⟨n, j, by linear_combination (-I) * hn + (u + π / 2 - 2 * π * n) * I_sq⟩
  · rintro ⟨k, j, hk⟩
    refine ⟨j, ?_⟩
    rw [n76_ia_eI, Complex.exp_eq_one_iff]
    exact ⟨k, by linear_combination I * hk + (-2 * j * τ) * I_sq⟩

/-- The zeros of `(z; Q)_∞` are simple. -/
lemma n76_ia_deriv_h_ne {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ} (h0 : n76_ia_h τ u = 0) :
    deriv (n76_ia_h τ) u ≠ 0 := by
  have hQ := n76_norm_Q hτ
  have hQ0 : cexp (-2 * τ) ≠ 0 := Complex.exp_ne_zero _
  rw [n76_ia_h, qPochhammerInf_eq_zero_iff _ hQ] at h0
  obtain ⟨j, hj⟩ := h0
  have ha : I * cexp (I * u) = (cexp (-2 * τ) ^ j)⁻¹ := eq_inv_of_mul_eq_one_left hj
  have hda : HasDerivAt (fun u : ℂ ↦ I * cexp (I * u)) (I * (cexp (I * u) * I)) u := by
    have := ((hasDerivAt_id u).const_mul I).cexp.const_mul I
    simpa using this
  have hf := (differentiable_qPochhammerInf hQ) (I * cexp (I * u))
  have hc : deriv (n76_ia_h τ) u =
      deriv (fun a ↦ qPochhammerInf a (cexp (-2 * τ))) (I * cexp (I * u)) *
        (I * (cexp (I * u) * I)) := by
    rw [show n76_ia_h τ = (fun a ↦ qPochhammerInf a (cexp (-2 * τ))) ∘
      (fun u ↦ I * cexp (I * u)) from rfl]
    exact (hf.hasDerivAt.comp u hda).deriv
  rw [hc]
  refine mul_ne_zero ?_ (mul_ne_zero I_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero))
  rw [ha]
  exact deriv_qPochhammerInf_ne_zero hQ0 hQ j

lemma n76_ia_ztp (τ u : ℂ) (m : ℕ) :
    n76_zt τ u * n76_p2 τ ^ m = cexp (-(π * (u + π / 2 + 2 * π * m)) / τ) := by
  rw [n76_zt, n76_p2, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; ring

/-- `g = 0` at the zeros of `(z; Q)_∞` with `k ≤ 0`. -/
lemma n76_ia_g_eq_zero {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ} {k : ℤ} {j : ℕ} (hk : k ≤ 0)
    (hu : u + π / 2 = 2 * π * k - 2 * j * τ * I) : n76_ia_g τ u = 0 := by
  have hτ0 := n76_tau_ne hτ
  have hq : qPochhammerInf (n76_zt τ u) (n76_p2 τ) = 0 := by
    rw [qPochhammerInf_eq_zero_iff _ (n76_norm_p2_lt hτ)]
    refine ⟨(-k).toNat, ?_⟩
    have hm : (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      exact_mod_cast this
    rw [n76_ia_ztp, hm, Complex.exp_eq_one_iff]
    refine ⟨j, ?_⟩
    rw [show u = 2 * π * k - 2 * j * τ * I - π / 2 by linear_combination hu]
    field_simp
    push_cast
    ring
  simp [n76_ia_g, hq]

/-- `g ≠ 0` at the zeros of `(z; Q)_∞` with `k ≥ 1`. -/
lemma n76_ia_g_ne_zero {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ} {k : ℤ} {j : ℕ} (hk : 1 ≤ k)
    (hu : u + π / 2 = 2 * π * k - 2 * j * τ * I) : n76_ia_g τ u ≠ 0 := by
  have hτ0 := n76_tau_ne hτ
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hq : qPochhammerInf (n76_zt τ u) (n76_p2 τ) ≠ 0 := by
    intro h0
    rw [qPochhammerInf_eq_zero_iff _ (n76_norm_p2_lt hτ)] at h0
    obtain ⟨m, hm⟩ := h0
    rw [n76_ia_ztp, Complex.exp_eq_one_iff] at hm
    obtain ⟨n, hn⟩ := hm
    -- `û + 2πm = −2nτi`
    have e : u + π / 2 + 2 * π * m = -(2 * n * τ * I) := by
      field_simp at hn
      linear_combination (-1 / 2) * hn
    rw [hu] at e
    have him := congrArg Complex.im e
    have hre := congrArg Complex.re e
    simp at him hre
    have hj : (j : ℝ) = n := him.resolve_right hτ.ne'
    rw [hj] at hre
    have : (k : ℝ) + m = 0 := by
      have h2 : 2 * π * ((k : ℝ) + m) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (by positivity)
      · exact h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  simp only [n76_ia_g]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    hq) (n76_ia_zt_ne τ u)

/-- The poles: `û = 2πk − 2jτi` with `k ≥ 1`, `j ≥ 0`. -/
def n76_ia_pole (τ u : ℂ) : Prop := ∃ k : ℤ, ∃ j : ℕ, 1 ≤ k ∧ u + π / 2 = 2 * π * k - 2 * j * τ * I

lemma n76_ia_Nt_analytic {τ : ℂ} (hτ : 0 < τ.re) {u : ℂ} (hu : ¬ n76_ia_pole τ u) :
    AnalyticAt ℂ (n76_Nt τ) u := by
  refine analyticAt_removableQuot ((n76_ia_g_diff hτ).analyticAt u)
    ((n76_ia_h_diff hτ).analyticAt u) ?_
  by_cases h0 : n76_ia_h τ u = 0
  · right
    obtain ⟨k, j, hk⟩ := (n76_ia_h_eq_zero hτ u).1 h0
    have hk0 : k ≤ 0 := by
      by_contra hc
      exact hu ⟨k, j, by omega, hk⟩
    exact ⟨n76_ia_g_eq_zero hτ hk0 hk, n76_ia_deriv_h_ne hτ h0⟩
  · exact Or.inl h0

lemma n76_ia_h_or {τ : ℂ} (hτ : 0 < τ.re) (u : ℂ) :
    n76_ia_h τ u ≠ 0 ∨ deriv (n76_ia_h τ) u ≠ 0 := by
  by_cases h0 : n76_ia_h τ u = 0
  · exact Or.inr (n76_ia_deriv_h_ne hτ h0)
  · exact Or.inl h0

/-- **Lemma P289 (a)** of v227: for `Re τ > 0`, `𝔐` and `𝔑` are meromorphic in the plane, with
simple poles (order `−1`) exactly at `û = 2πk − 2jτi`, `k ≥ 1`, `j ≥ 0`; at every other point
the filled-in functions `n76_Nt τ`, `n76_Mt τ` (equal to `𝔑`, `𝔐` wherever `(z; Q)_∞ ≠ 0`) are
analytic, so all other singularities are removable.

Scope: `𝔑 = n76_N τ`, `𝔐 = n76_M τ` (quotients, `0` in Lean at the zeros of `(z; Q)_∞`, so their
values there are irrelevant for `meromorphicOrderAt`); the text's `0 < φ < π/2` is `Re τ > 0`
here; "simple pole" is `meromorphicOrderAt = −1`, "no pole" is `meromorphicOrderAt ≥ 0`. The
location of the poles relative to `L₁` is `n76_ia_A_ge`.

[formalises: v227 Lemma P289 (a)] -/
theorem n76_P289a {τ : ℂ} (hτ : 0 < τ.re) :
    (∀ u : ℂ, MeromorphicAt (n76_N τ) u ∧ MeromorphicAt (n76_M τ) u) ∧
    (∀ u : ℂ, n76_ia_pole τ u →
      meromorphicOrderAt (n76_N τ) u = -1 ∧ meromorphicOrderAt (n76_M τ) u = -1) ∧
    (∀ u : ℂ, ¬ n76_ia_pole τ u →
      AnalyticAt ℂ (n76_Nt τ) u ∧ AnalyticAt ℂ (n76_Mt τ) u ∧
      0 ≤ meromorphicOrderAt (n76_N τ) u ∧ 0 ≤ meromorphicOrderAt (n76_M τ) u) ∧
    (∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 →
      n76_Nt τ u = n76_N τ u ∧ n76_Mt τ u = n76_M τ u) := by
  have hg := n76_ia_g_diff hτ
  have hh := n76_ia_h_diff hτ
  have hzt := n76_ia_zt_diff τ
  have hN := n76_ia_N_eq τ
  have hM := n76_ia_M_eq τ
  have hMo : ∀ u, meromorphicOrderAt (n76_M τ) u = meromorphicOrderAt (n76_N τ) u := fun u ↦ by
    rw [hM]; exact meromorphicOrderAt_mul_of_ne_zero (hzt.analyticAt u) (n76_ia_zt_ne τ u)
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have h1 : MeromorphicAt (n76_N τ) u := by
      rw [hN]; exact (hg.analyticAt u).meromorphicAt.div (hh.analyticAt u).meromorphicAt
    refine ⟨h1, ?_⟩
    rw [hM]; exact (hzt.analyticAt u).meromorphicAt.mul h1
  · obtain ⟨k, j, hk, hku⟩ := hu
    have h0 : n76_ia_h τ u = 0 := (n76_ia_h_eq_zero hτ u).2 ⟨k, j, hku⟩
    have e : meromorphicOrderAt (n76_N τ) u = -1 := by
      rw [hN]
      exact meromorphicOrderAt_div_eq_neg_one (hg.analyticAt u) (hh.analyticAt u) h0
        (n76_ia_deriv_h_ne hτ h0) (n76_ia_g_ne_zero hτ hk hku)
    exact ⟨e, by rw [hMo, e]⟩
  · have ha := n76_ia_Nt_analytic hτ hu
    have e : 0 ≤ meromorphicOrderAt (n76_N τ) u := by
      rw [hN]; exact meromorphicOrderAt_div_nonneg (hh.analyticAt u) (n76_ia_h_or hτ u) ha
    exact ⟨ha, (hzt.analyticAt u).mul ha, e, by rw [hMo]; exact e⟩
  · have e : n76_Nt τ u = n76_N τ u := by
      simp only [n76_Nt, removableQuot]
      rw [if_neg (show n76_ia_h τ u ≠ 0 from hu), hN]
    refine ⟨e, ?_⟩
    rw [n76_Mt, e, hM]; rfl

/-- The poles lie on `L₁` or to its right: `A(û) ≥ 2π` for `τ = ρe^{iφ}`, `0 < φ < π/2`. -/
lemma n76_ia_A_ge {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ2 : φ < π / 2) {u : ℂ}
    (hu : n76_ia_pole (ρ * cexp (φ * I)) u) : 2 * π ≤ n52_rot_A φ (u + π / 2) := by
  obtain ⟨k, j, hk, hku⟩ := hu
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  rw [hku, n52_rot_A]
  have hre : (2 * π * (k : ℂ) - 2 * (j : ℂ) * (ρ * cexp (φ * I)) * I).re =
      2 * π * k + 2 * j * ρ * Real.sin φ := by
    rw [n76_gc_eexp]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
      re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im]
    ring
  have him : (2 * π * (k : ℂ) - 2 * (j : ℂ) * (ρ * cexp (φ * I)) * I).im =
      -(2 * j * ρ * Real.cos φ) := by
    rw [n76_gc_eexp]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
      re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im]
    ring
  rw [hre, him]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ 2 * (j : ℝ) * ρ * Real.sin φ := by positivity
  have h2 : 0 ≤ 2 * (j : ℝ) * ρ * Real.cos φ * Real.cos φ / Real.sin φ := by positivity
  have hpi := Real.pi_pos
  have e : -(2 * (j : ℝ) * ρ * Real.cos φ) * Real.cos φ / Real.sin φ =
    -(2 * (j : ℝ) * ρ * Real.cos φ * Real.cos φ / Real.sin φ) := by ring
  rw [e]
  nlinarith

/-- `n76_Nt τ` is holomorphic on `{A(û) < 2π}`. -/
lemma n76_ia_Nt_diffOn {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ2 : φ < π / 2) :
    DifferentiableOn ℂ (n76_Nt (ρ * cexp (φ * I))) {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π} := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  intro u hu
  refine (n76_ia_Nt_analytic hτr fun hp ↦ ?_).differentiableAt.differentiableWithinAt
  have := n76_ia_A_ge hρ hφ0 hφ2 hp
  simp only [mem_ofPred_eq] at hu
  linarith

lemma n76_ia_hyp {ρ φ : ℝ} (hρ : 0 < ρ) (hφ2 : φ < π / 2) (hφ1 : π / 12 ≤ φ) :
    DifferentiableOn ℂ (n76_Nt (ρ * cexp (φ * I))) {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π} ∧
    ∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      n76_Nt (ρ * cexp (φ * I)) u = n76_N (ρ * cexp (φ * I)) u := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ2⟩
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  exact ⟨n76_ia_Nt_diffOn hρ (by linarith [Real.pi_pos]) hφ2,
    fun u hu ↦ ((n76_P289a hτr).2.2.2 u hu).1⟩

/-- **Lemma P291** of v227: for `τ ∈ 𝒰`, `𝔑` is integrable on `ℒ′` and
`∫_H 𝔑 du = ∫_{ℒ′} 𝔑 du`.

Scope: `τ = ρe^{iφ}` with `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`; `𝔑 = n76_N τ`,
`H = {x + i·Re τ/2}` (`n76_intH`), `ℒ′ = {7π/6 + λe^{iφ}}` in the variable `u`; the hypothesis of
`n76_P291` is discharged by Lemma P289 (a) (`n76_P289a`, `n76_ia_Nt_diffOn`).

[formalises: v227 Lemma P291] -/
theorem n76_P291_full {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    Integrable (fun l : ℝ ↦ n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) *
      cexp (φ * I)) ∧
    n76_intH (ρ * cexp (φ * I)) (n76_N (ρ * cexp (φ * I))) =
      ∫ l : ℝ, n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) :=
  n76_P291 hρ hρ2 hφ1 hφ2 (n76_ia_hyp hρ hφ2 hφ1).1 (n76_ia_hyp hρ hφ2 hφ1).2

/-- **Theorem 237 (a)** of v227: `K₋ = −i·p·c₀·∫_{ℒ′}𝔑 du`, and
`K₋ = −i·c₀·e^{−iV/(2τ)}·e^{iφ}·∫_ℝ 𝔞(λ)𝔅_φ(û(λ))e^{−𝔣(λ)/τ} dλ` with
`𝔞 = e^{iu/2}(1 − z)^{−1/2}`, `𝔣 = Ψ(u_s) − Ψ(u)`.

Scope: as in `n76_T237a`, whose hypothesis (Lemma P289 (a)) is discharged by `n76_P289a`.

[formalises: v227 Theorem 237 (a)] -/
theorem n76_T237a_full {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    n76_Km (ρ * cexp (φ * I)) = -I * n76_p (ρ * cexp (φ * I)) * n76_cz0 (ρ * cexp (φ * I)) *
      ∫ l : ℝ, n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) ∧
    n76_Km (ρ * cexp (φ * I)) = -I * n76_cz0 (ρ * cexp (φ * I)) *
      cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * cexp (φ * I) *
      ∫ l : ℝ, cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
        n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        n48_fB (ρ * cexp (φ * I)) φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
        cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) /
          (ρ * cexp (φ * I))) :=
  n76_T237a hρ hρ2 hφ1 hφ2 (n76_ia_hyp hρ hφ2 hφ1).1 (n76_ia_hyp hρ hφ2 hφ1).2

/-- **Theorem 237 (b)** of v227: `|K₋(τ)| ≤ C·e^{−V sin φ/(2|τ|)}` on `𝒰` with an absolute
constant `C`.

Scope: as in `n76_T237b`, whose hypothesis (Lemma P289 (a)) is discharged by `n76_P289a`.

[formalises: v227 Theorem 237 (b)] -/
theorem n76_T237b_full : ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
    ‖n76_Km (ρ * cexp (φ * I))‖ ≤ C * Real.exp (-(Vcl * Real.sin φ / (2 * ρ))) := by
  obtain ⟨C, hC⟩ := n76_T237b
  exact ⟨C, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ hC ρ φ hρ hρ2 hφ1 hφ2 _ (n76_ia_hyp hρ hφ2 hφ1).1
    (n76_ia_hyp hρ hφ2 hφ1).2⟩

end MockTheta.N76
