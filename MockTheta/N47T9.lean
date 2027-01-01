module

public import MockTheta.N47R
public import MockTheta.N21Z
public import MockTheta.N33PropE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# v20 Lemma R3 and Theorem 9: ψ₁\*, ψ₀\* at even roots of unity as three integrals

Notation of v20: `X = 2M` even, `x₀ = 1/X`, `q₀ = e^{2πi/X}`, `b = x^{1/2}` (`z9_b`),
`P = 2^{−1/2}e^{π²/(12t) + t/6}/b = n33_P x` (`t = −2πix`; for `Im x > 0` this is `n21_P x`,
`n21_m_P`), and `I(u)`, `J(u)` the integrals of v12 over `L = e^{−iδ}ℝ`, `δ = 10° = π/18`: for
`Im x > 0` the integrals `n21_I x δ u`, `n21_J x δ u` with the product formula for `Φ_b`, and
at real `x > 0` their continuations `n29_FI δ x u`, `n29_FJ δ x u`, the integrals with
`1/Φ_b = Ψ` given by Faddeev's integral (`n29_Psi`, Proposition E of v30).

* `n47_lemmaR3` (Lemma R3): for real `x₀ > 0`, `x ↦ I(u(x))`, `J(u(x))` are continuous at `x₀` for
  every `u` continuous at `x₀`, in particular for `u = ±1/(2b)`, `b ± 1/(2b)`;
* `n47_thm9` (Theorem 9): for every even `X ≥ 2`,
  `Σ_{n<X/2} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n = P·[J(1/(2b)) + I(1/(2b)) − I(−1/(2b))]` and
  `Σ_{n<X/2} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n =
  e^{πi/X}·P·[J(b + 1/(2b)) + I(b + 1/(2b)) − I(b − 1/(2b))]`, all at `x = 1/X`.

The proof is that of v20: Theorem Z of v18 (strip form) at `a = ½` and `a = ½ + x` along
`x = 1/X + iε`, `ε → 0⁺`, where the dual parameter `T` is `1`; Lemma R1 for the left side,
Lemma R2 for `W(p)`, `p·W₃(p)` (`p` runs into `1` inside the Stolz region), Lemma R3 for the
integrals.
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N47

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 QSeries.Modular

/-! ### Lemma R3 -/

lemma n47_b_cont {x₀ : ℝ} (hx₀ : 0 < x₀) : ContinuousAt z9_b (x₀ : ℂ) :=
  (n33_differentiableAt_b (Or.inl (by simpa using hx₀))).continuousAt

lemma n47_b_ne {x₀ : ℝ} (hx₀ : 0 < x₀) : z9_b (x₀ : ℂ) ≠ 0 := by
  rw [n29_b_real hx₀]; exact_mod_cast (Real.sqrt_pos.2 hx₀).ne'

/-- **Lemma R3** of v20: for real `x₀ > 0` the integrals `I(u)`, `J(u)` of v12 over
`L = e^{−10°·i}ℝ`, with Faddeev's `Φ_b` at real `x`, are continuous in `x` at `x₀` for every `u`
continuous at `x₀`, in particular for `u ∈ {±1/(2b), b ± 1/(2b)}`.

Scope: every real `x₀ > 0` (the text: `0 < x₀ ≤ ¼`; v25: `x₀ ≤ 1`), and continuity in a full
neighbourhood of `x₀` (the text: on `Im x ≥ 0`). `I`, `J` are `n29_FI (π/18)`, `n29_FJ (π/18)`,
which are `n21_I x (π/18)`, `n21_J x (π/18)` for `Im x > 0` and the integrals with Faddeev's
`Φ_b` for real `x > 0`. The proof is Proposition E of v30 (`n29_propE`: holomorphy in `(x, u)`),
not the dominated convergence of the text.
[formalises: v20 Lemma R3] -/
theorem n47_lemmaR3 {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (∀ u : ℂ → ℂ, ContinuousAt u x₀ →
      ContinuousAt (fun x ↦ n29_FI (π / 18) x (u x)) x₀ ∧
      ContinuousAt (fun x ↦ n29_FJ (π / 18) x (u x)) x₀) ∧
    ContinuousAt (fun x ↦ 1 / (2 * z9_b x)) x₀ ∧
    ContinuousAt (fun x ↦ -(1 / (2 * z9_b x))) x₀ ∧
    ContinuousAt (fun x ↦ z9_b x + 1 / (2 * z9_b x)) x₀ ∧
    ContinuousAt (fun x ↦ z9_b x - 1 / (2 * z9_b x)) x₀ := by
  have hpi := Real.pi_pos
  obtain ⟨U, hU, hmem, hI, hJ, -⟩ := n29_propE (δ := π / 18) (by positivity) (by linarith)
  have hb := n47_b_cont hx₀
  have hinv : ContinuousAt (fun x ↦ 1 / (2 * z9_b x)) (x₀ : ℂ) :=
    continuousAt_const.div (continuousAt_const.mul hb)
      (mul_ne_zero two_ne_zero (n47_b_ne hx₀))
  refine ⟨fun u hu ↦ ?_, hinv, hinv.neg, hb.add hinv, hb.sub hinv⟩
  have hn : ∀ v : ℂ, U ×ˢ (univ : Set ℂ) ∈ 𝓝 ((x₀ : ℂ), v) := fun v ↦
    (hU.prod isOpen_univ).mem_nhds ⟨hmem x₀ hx₀, mem_univ _⟩
  have hpair : ContinuousAt (fun x : ℂ ↦ (x, u x)) (x₀ : ℂ) := continuousAt_id.prodMk hu
  have h1 := (hI.differentiableAt (hn (u x₀))).continuousAt
  have h2 := (hJ.differentiableAt (hn (u x₀))).continuousAt
  exact ⟨h1.comp (f := fun x : ℂ ↦ (x, u x)) hpair, h2.comp (f := fun x : ℂ ↦ (x, u x)) hpair⟩

/-! ### The path `x = 1/X + iε` -/

/-- The path `x = x₀ + iε`. -/
def n47_xe (x₀ ε : ℝ) : ℂ := (x₀ : ℂ) + ε * I

lemma n47_xe_im (x₀ ε : ℝ) : (n47_xe x₀ ε).im = ε := by simp [n47_xe]

lemma n47_xe_re (x₀ ε : ℝ) : (n47_xe x₀ ε).re = x₀ := by simp [n47_xe]

lemma n47_xe_tendsto (x₀ : ℝ) : Tendsto (n47_xe x₀) (𝓝[>] 0) (𝓝 (x₀ : ℂ)) := by
  have : Continuous (n47_xe x₀) := by unfold n47_xe; fun_prop
  have h := this.tendsto 0
  simp only [n47_xe, ofReal_zero, zero_mul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma n47_ev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin

lemma n47_ev_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c :=
  nhdsWithin_le_nhds (gt_mem_nhds hc)

/-- `q = e^{2πix}` on the path is `e^{−2πε}·q₀`. -/
lemma n47_qOf_xe (M : ℕ) (ε : ℝ) :
    qOf (n47_xe (1 / (2 * M)) ε) = (Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 (2 * M) := by
  simp only [qOf, n47_xe, n47_q0, ofReal_exp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]; ring

lemma n47_rho_tendsto :
    Tendsto (fun ε : ℝ ↦ Real.exp (-(2 * π * ε))) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous (fun ε : ℝ ↦ Real.exp (-(2 * π * ε))) := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [n47_ev_pos] with ε hε
    exact Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith)

/-- `p = e^{−πi/x}` on the path, `X = 2M`: `p = e^{−λ + iφ}` with
`λ = πεX²/(1 + ε²X²)`, `φ = πε²X³/(1 + ε²X²)`. -/
lemma n47_p_xe {M : ℕ} (hM : 0 < M) (ε : ℝ) :
    n21_p (n47_xe (1 / (2 * M)) ε) =
      cexp (((-(π * ε * (2 * M) ^ 2 / (1 + ε ^ 2 * (2 * M) ^ 2)) : ℝ) : ℂ) +
        ((π * ε ^ 2 * (2 * M) ^ 3 / (1 + ε ^ 2 * (2 * M) ^ 2) : ℝ) : ℂ) * I) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set Xr : ℝ := 2 * M with hXr
  have hX0 : 0 < Xr := by positivity
  set D : ℝ := 1 + ε ^ 2 * Xr ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set x := n47_xe (1 / Xr) ε
  have hx0 : x ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [x, n47_xe_re, zero_re] at this
    have : 0 < 1 / Xr := by positivity
    linarith
  have key : 2 * π * I * (-1 / x / 2) =
      ((-(π * ε * Xr ^ 2 / D) : ℝ) : ℂ) + ((π * ε ^ 2 * Xr ^ 3 / D : ℝ) : ℂ) * I +
        ((-(M : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
    have e1 : 2 * π * I * (-1 / x / 2) = -(π * I) / x := by field_simp
    rw [e1, div_eq_iff hx0]
    push_cast
    apply Complex.ext
    · simp [x, n47_xe, pow_succ]
      field_simp
      rw [hD, hXr]; ring
    · simp [x, n47_xe, pow_succ]
      field_simp
      rw [hD, hXr]; ring
  simp only [n21_p, qOf]
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n47_one_sub_exp_neg_ge {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : l / 2 ≤ 1 - Real.exp (-l) := by
  have h := Real.add_one_le_exp l
  have hpos := Real.exp_pos l
  rw [Real.exp_neg]
  have : (Real.exp l)⁻¹ ≤ 1 / (1 + l) := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : 1 / (1 + l) ≤ 1 - l / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- On the path, `p` lies in the Stolz region of Lemma R2 for small `ε > 0`. -/
lemma n47_p_stolz {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε * (2 * M) ≤ 1 / 4)
    (hε2 : π * ε * (2 * M) ^ 2 ≤ 1) :
    n21_p (n47_xe (1 / (2 * M)) ε) ∈ {p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)} := by
  have hpi := Real.pi_pos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [n47_p_xe hM]
  set Xr : ℝ := 2 * M
  have hX0 : 0 < Xr := by positivity
  set D : ℝ := 1 + ε ^ 2 * Xr ^ 2
  have hD1 : 1 ≤ D := by have := sq_nonneg (ε * Xr); nlinarith
  set l := π * ε * Xr ^ 2 / D
  set φ := π * ε ^ 2 * Xr ^ 3 / D
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by
    calc l ≤ π * ε * Xr ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hD1
      _ ≤ 1 := by rw [div_one]; exact hε2
  have hφ : φ = l * (ε * Xr) := by simp only [φ, l]; ring
  have hφ0 : 0 ≤ φ := by positivity
  have hnorm : ‖cexp (((-l : ℝ) : ℂ) + (φ : ℂ) * I)‖ = Real.exp (-l) := by
    rw [Complex.norm_exp]; simp
  refine ⟨by rw [hnorm]; exact Real.exp_lt_one_iff.2 (by linarith), ?_⟩
  rw [hnorm]
  have e : (1 : ℂ) - cexp (((-l : ℝ) : ℂ) + (φ : ℂ) * I) =
      (1 - (Real.exp (-l) : ℂ)) + (Real.exp (-l) : ℂ) * (1 - cexp (I * φ)) := by
    rw [Complex.exp_add, ofReal_exp]; ring_nf
  rw [e]
  have h1 : ‖(1 : ℂ) - (Real.exp (-l) : ℂ)‖ = 1 - Real.exp (-l) := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
    have := Real.exp_le_one_iff.2 (by linarith : -l ≤ 0); linarith
  have h2 : ‖(1 : ℂ) - cexp (I * φ)‖ ≤ φ := by
    rw [norm_sub_rev]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := φ)
    rwa [Real.norm_of_nonneg hφ0] at this
  have hE1 : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := n47_one_sub_exp_neg_ge hl0.le hl1
  have h4 : φ ≤ l / 4 := by rw [hφ]; nlinarith
  calc ‖(1 - (Real.exp (-l) : ℂ)) + (Real.exp (-l) : ℂ) * (1 - cexp (I * φ))‖ ≤
        (1 - Real.exp (-l)) + Real.exp (-l) * φ := by
        refine (norm_add_le _ _).trans ?_
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
    _ ≤ 3 / 2 * (1 - Real.exp (-l)) := by nlinarith [Real.exp_pos (-l)]

/-- `p → 1` inside the Stolz region along the path. -/
lemma n47_p_tendsto {M : ℕ} (hM : 0 < M) :
    Tendsto (fun ε ↦ n21_p (n47_xe (1 / (2 * M)) ε)) (𝓝[>] 0)
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) := by
  have hpi := Real.pi_pos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hx0 : ((1 / (2 * M) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 / (2 * M) := by positivity
      exact_mod_cast this.ne'
    have hc : ContinuousAt n21_p ((1 / (2 * M) : ℝ) : ℂ) := by
      change ContinuousAt (fun x : ℂ ↦ cexp (2 * π * I * (-1 / x / 2))) _
      exact (continuousAt_const.mul
        ((continuousAt_const.div continuousAt_id hx0).div_const (2 : ℂ))).cexp
    have hv : n21_p ((1 / (2 * M) : ℝ) : ℂ) = 1 := by
      simp only [n21_p, qOf]
      have : 2 * π * I * (-1 / ((1 / (2 * M) : ℝ) : ℂ) / 2) =
          ((-(M : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have := hc.tendsto.comp (n47_xe_tendsto (1 / (2 * M)))
    rwa [hv] at this
  · have c1 : (0 : ℝ) < 1 / (4 * (2 * M)) := by positivity
    have c2 : (0 : ℝ) < 1 / (π * (2 * M) ^ 2) := by positivity
    filter_upwards [n47_ev_pos, n47_ev_lt c1, n47_ev_lt c2] with ε hε h1 h2
    refine n47_p_stolz hM hε ?_ ?_
    · rw [lt_div_iff₀ (by positivity)] at h1; linarith
    · rw [lt_div_iff₀ (by positivity)] at h2; linarith

/-! ### Theorem 9 -/

/-- The real point `x₀ = 1/X`, `X = 2M`. -/
def n47_x0 (M : ℕ) : ℂ := ((1 / (2 * M) : ℝ) : ℂ)

lemma n47_x0_pos {M : ℕ} (hM : 0 < M) : (0 : ℝ) < 1 / (2 * M) := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  positivity

lemma n47_x0_slit {M : ℕ} (hM : 0 < M) : n47_x0 M ∈ slitPlane :=
  Or.inl (by simpa [n47_x0] using n47_x0_pos hM)

/-- Theorem Z (strip form) of v18 when the dual parameter `T = p·e^{2πia/x}` is `1`. -/
lemma n47_strip_T1 {x : ℂ} {δ : ℝ} (hx : 0 < x.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) {a : ℂ} (hT : n21_p x * cexp (2 * π * I * a / x) = 1) :
    n21_F (qOf x) (cexp (2 * π * I * a)) = I * n21_P x * cexp (-(π * I * a)) *
      (n21_J x δ (a / z9_b x) - n21_I x δ ((a - 1) / z9_b x) * n21_W (n21_p x) 1 +
        n21_I x δ (a / z9_b x) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))) := by
  rw [(n21_thmZ hx hδ hδ' a).2.2.1, hT]
  simp only [mul_one]
  ring

lemma n47_T_half {x : ℂ} (hx : x ≠ 0) : n21_p x * cexp (2 * π * I * (1 / 2) / x) = 1 := by
  rw [n21_p, qOf, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  field_simp
  ring

lemma n47_T_half_add {x : ℂ} (hx : x ≠ 0) :
    n21_p x * cexp (2 * π * I * (1 / 2 + x) / x) = 1 := by
  rw [n21_p, qOf, ← Complex.exp_add]
  have : 2 * π * I * (-1 / x / 2) + 2 * π * I * (1 / 2 + x) / x = 2 * π * I := by
    field_simp
    ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma n47_exp_neg_half : cexp (-(π * I * (1 / 2))) = -I := by
  have e : -(π * I * (1 / 2)) = ((-(π / 2) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Eventually on the path, `Im x > 0` and `δ = π/18 < π/2 − arg b`. -/
lemma n47_ev_path {M : ℕ} (hM : 0 < M) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    0 < (n47_xe (1 / (2 * M)) ε).im ∧
      π / 18 < π / 2 - arg (z9_b (n47_xe (1 / (2 * M)) ε)) := by
  have hpi := Real.pi_pos
  have hc := (n33_continuousAt_arg_b (n47_x0_slit hM)).tendsto.comp
    (n47_xe_tendsto (1 / (2 * M)))
  have h0 : arg (z9_b (n47_x0 M)) = 0 := n29_arg_b_real (n47_x0_pos hM)
  rw [h0] at hc
  have hlt : (0 : ℝ) < π / 3 := by positivity
  filter_upwards [n47_ev_pos, hc (gt_mem_nhds hlt)] with ε hε ha
  refine ⟨by rw [n47_xe_im]; exact hε, ?_⟩
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_setOf_eq] at ha
  linarith

/-- The bracket `J(u) − I(v)·W(p) + I(u)·p·W₃(p)` along the path tends to `J(u) − I(v) + I(u)` at
`x₀`, for `u`, `v` continuous at `x₀`. -/
lemma n47_bracket_tendsto {M : ℕ} (hM : 0 < M) {u v : ℂ → ℂ} (hu : ContinuousAt u (n47_x0 M))
    (hv : ContinuousAt v (n47_x0 M)) :
    Tendsto (fun ε ↦ n29_FJ (π / 18) (n47_xe (1 / (2 * M)) ε) (u (n47_xe (1 / (2 * M)) ε)) -
        n29_FI (π / 18) (n47_xe (1 / (2 * M)) ε) (v (n47_xe (1 / (2 * M)) ε)) *
          n21_W (n21_p (n47_xe (1 / (2 * M)) ε)) 1 +
        n29_FI (π / 18) (n47_xe (1 / (2 * M)) ε) (u (n47_xe (1 / (2 * M)) ε)) *
          (n21_p (n47_xe (1 / (2 * M)) ε) *
            n21_W (n21_p (n47_xe (1 / (2 * M)) ε)) (n21_p (n47_xe (1 / (2 * M)) ε) ^ 2)))
      (𝓝[>] 0) (𝓝 (n29_FJ (π / 18) (n47_x0 M) (u (n47_x0 M)) -
        n29_FI (π / 18) (n47_x0 M) (v (n47_x0 M)) +
          n29_FI (π / 18) (n47_x0 M) (u (n47_x0 M)))) := by
  have R3 := (n47_lemmaR3 (n47_x0_pos hM)).1
  have hx := n47_xe_tendsto (1 / (2 * M))
  have hJu := ((R3 u hu).2.tendsto).comp hx
  have hIu := ((R3 u hu).1.tendsto).comp hx
  have hIv := ((R3 v hv).1.tendsto).comp hx
  have hW := (n47_lemmaR2.1).comp (n47_p_tendsto hM)
  have hW3 := (n47_lemmaR2.2.2).comp (n47_p_tendsto hM)
  have := (hJu.sub (hIv.mul hW)).add (hIu.mul hW3)
  simp only [mul_one] at this
  exact this

/-- **Theorem 9** of v20 (ψ₁\*, ψ₀\* at even roots of unity as three integrals). For every even
`X = 2M ≥ 2`, with `x₀ = 1/X`, `q₀ = e^{2πi/X}`, `b = x₀^{1/2}`, `δ = 10°`:
`Σ_{n<X/2} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n = P·[J(1/(2b)) + I(1/(2b)) − I(−1/(2b))]` and
`Σ_{n<X/2} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n =
e^{πi/X}·P·[J(b + 1/(2b)) + I(b + 1/(2b)) − I(b − 1/(2b))]`.

Scope: `P = n33_P x₀` (`2^{−1/2}e^{π²/(12t) + t/6}/b`); `I`, `J` at real `x₀` are `n29_FI (π/18)`,
`n29_FJ (π/18)`, the integrals over `e^{−iδ}ℝ` with Faddeev's `Φ_b` (Lemma R3); the left
sides are the finite sums of Lemma R1, which are the radial limits of `ψ₁*`, `ψ₀*`.
[formalises: v20 Theorem 9] -/
theorem n47_thm9 {M : ℕ} (hM : 0 < M) :
    ∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      n33_P (n47_x0 M) * (n29_FJ (π / 18) (n47_x0 M) (1 / (2 * z9_b (n47_x0 M))) +
        n29_FI (π / 18) (n47_x0 M) (1 / (2 * z9_b (n47_x0 M))) -
        n29_FI (π / 18) (n47_x0 M) (-(1 / (2 * z9_b (n47_x0 M))))) ∧
    ∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
      cexp (π * I / (2 * M)) * n33_P (n47_x0 M) *
        (n29_FJ (π / 18) (n47_x0 M) (z9_b (n47_x0 M) + 1 / (2 * z9_b (n47_x0 M))) +
        n29_FI (π / 18) (n47_x0 M) (z9_b (n47_x0 M) + 1 / (2 * z9_b (n47_x0 M))) -
        n29_FI (π / 18) (n47_x0 M) (z9_b (n47_x0 M) - 1 / (2 * z9_b (n47_x0 M)))) := by
  have hpi := Real.pi_pos
  have R3 := n47_lemmaR3 (n47_x0_pos hM)
  have hx := n47_xe_tendsto (1 / (2 * M))
  have hP := ((n33_differentiableAt_P (n47_x0_slit hM)).continuousAt.tendsto).comp hx
  have hq : ∀ ε, qOf (n47_xe (1 / (2 * M)) ε) =
      (Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 (2 * M) := n47_qOf_xe M
  -- the pointwise identity on the path
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      n21_F (qOf (n47_xe (1 / (2 * M)) ε)) (-1) =
        n33_P (n47_xe (1 / (2 * M)) ε) *
          (n29_FJ (π / 18) (n47_xe (1 / (2 * M)) ε) (1 / (2 * z9_b (n47_xe (1 / (2 * M)) ε))) -
            n29_FI (π / 18) (n47_xe (1 / (2 * M)) ε)
              (-(1 / (2 * z9_b (n47_xe (1 / (2 * M)) ε)))) *
              n21_W (n21_p (n47_xe (1 / (2 * M)) ε)) 1 +
            n29_FI (π / 18) (n47_xe (1 / (2 * M)) ε) (1 / (2 * z9_b (n47_xe (1 / (2 * M)) ε))) *
              (n21_p (n47_xe (1 / (2 * M)) ε) * n21_W (n21_p (n47_xe (1 / (2 * M)) ε))
                (n21_p (n47_xe (1 / (2 * M)) ε) ^ 2))) ∧
      qOf (n47_xe (1 / (2 * M)) ε) *
          n21_F (qOf (n47_xe (1 / (2 * M)) ε)) (-qOf (n47_xe (1 / (2 * M)) ε)) =
        cexp (π * I * n47_xe (1 / (2 * M)) ε) * n33_P (n47_xe (1 / (2 * M)) ε) *
          (n29_FJ (π / 18) (n47_xe (1 / (2 * M)) ε)
              (z9_b (n47_xe (1 / (2 * M)) ε) + 1 / (2 * z9_b (n47_xe (1 / (2 * M)) ε))) -
            n29_FI (π / 18) (n47_xe (1 / (2 * M)) ε)
              (z9_b (n47_xe (1 / (2 * M)) ε) - 1 / (2 * z9_b (n47_xe (1 / (2 * M)) ε))) *
              n21_W (n21_p (n47_xe (1 / (2 * M)) ε)) 1 +
            n29_FI (π / 18) (n47_xe (1 / (2 * M)) ε)
              (z9_b (n47_xe (1 / (2 * M)) ε) + 1 / (2 * z9_b (n47_xe (1 / (2 * M)) ε))) *
              (n21_p (n47_xe (1 / (2 * M)) ε) * n21_W (n21_p (n47_xe (1 / (2 * M)) ε))
                (n21_p (n47_xe (1 / (2 * M)) ε) ^ 2))) := by
    filter_upwards [n47_ev_path hM] with ε ⟨him, hδ'⟩
    set x := n47_xe (1 / (2 * M)) ε with hxdef
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at him; exact lt_irrefl _ him
    have hδ : (0 : ℝ) < π / 18 := by positivity
    have hb0 : z9_b x ≠ 0 := z9_b_ne_zero him
    have hsq : z9_b x ^ 2 = x := z9_b_sq him
    have hPP : n21_P x = n33_P x := n21_m_P him
    simp only [n29_FI, n29_FJ, if_pos him]
    set b := z9_b x with hbdef
    constructor
    · have h := n47_strip_T1 him hδ hδ' (n47_T_half hx0)
      rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I,
        n47_exp_neg_half, hPP, show (1 / 2 : ℂ) / b = 1 / (2 * b) by ring,
        show ((1 / 2 : ℂ) - 1) / b = -(1 / (2 * b)) by ring] at h
      rw [h]
      linear_combination (-(n33_P x * (n21_J x (π / 18) (1 / (2 * b)) -
        n21_I x (π / 18) (-(1 / (2 * b))) * n21_W (n21_p x) 1 +
        n21_I x (π / 18) (1 / (2 * b)) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))))) * I_sq
    · have h := n47_strip_T1 him hδ hδ' (n47_T_half_add hx0)
      have e1 : (1 / 2 + x) / b = b + 1 / (2 * b) := by
        calc (1 / 2 + x) / b = (1 / 2 + b ^ 2) / b := by rw [hsq]
          _ = b + 1 / (2 * b) := by field_simp; ring
      have e2 : (1 / 2 + x - 1) / b = b - 1 / (2 * b) := by
        calc (1 / 2 + x - 1) / b = (1 / 2 + b ^ 2 - 1) / b := by rw [hsq]
          _ = b - 1 / (2 * b) := by field_simp; ring
      have e3 : cexp (2 * π * I * (1 / 2 + x)) = -qOf x := by
        rw [qOf, show 2 * π * I * (1 / 2 + x) = π * I + 2 * π * I * x by ring, Complex.exp_add,
          Complex.exp_pi_mul_I]
        ring
      have h1 : cexp (-(π * I * (1 / 2 + x))) = -I * cexp (-(π * I * x)) := by
        rw [← n47_exp_neg_half, ← Complex.exp_add]; ring_nf
      have h2 : qOf x = cexp (π * I * x) * cexp (π * I * x) := by
        rw [qOf, ← Complex.exp_add]; ring_nf
      have h3 : cexp (π * I * x) * cexp (-(π * I * x)) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [e1, e2, e3, h1, hPP] at h
      rw [h, h2]
      set B := n21_J x (π / 18) (b + 1 / (2 * b)) -
        n21_I x (π / 18) (b - 1 / (2 * b)) * n21_W (n21_p x) 1 +
        n21_I x (π / 18) (b + 1 / (2 * b)) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))
      linear_combination (cexp (π * I * x) * n33_P x * B) * h3 -
        (cexp (π * I * x) ^ 2 * cexp (-(π * I * x)) * n33_P x * B) * I_sq
  have hL1 := ((n47_lemmaR1 hM).1.comp n47_rho_tendsto)
  have hL0 := ((n47_lemmaR1 hM).2.comp n47_rho_tendsto)
  have hb : ContinuousAt (fun x ↦ 1 / (2 * z9_b x)) (n47_x0 M) := R3.2.1
  constructor
  · have hR := hP.mul (n47_bracket_tendsto hM (u := fun x ↦ 1 / (2 * z9_b x))
      (v := fun x ↦ -(1 / (2 * z9_b x))) hb R3.2.2.1)
    have hL := Tendsto.congr (f₂ := fun ε ↦ n21_F (qOf (n47_xe (1 / (2 * M)) ε)) (-1))
      (fun ε ↦ by simp only [Function.comp_apply, hq, n47_psi1s_eq]) hL1
    have := tendsto_nhds_unique hL (hR.congr' (key.mono fun ε h ↦ h.1.symm))
    rw [this]
    ring
  · have hc : Tendsto (fun ε ↦ cexp (π * I * n47_xe (1 / (2 * M)) ε)) (𝓝[>] 0)
        (𝓝 (cexp (π * I * n47_x0 M))) :=
      ((Continuous.tendsto (f := fun z : ℂ ↦ cexp (π * I * z)) (by fun_prop) _).comp hx)
    have hR := (hc.mul hP).mul (n47_bracket_tendsto hM (u := fun x ↦ z9_b x + 1 / (2 * z9_b x))
      (v := fun x ↦ z9_b x - 1 / (2 * z9_b x)) R3.2.2.2.1 R3.2.2.2.2)
    have hL := Tendsto.congr (f₂ := fun ε ↦ qOf (n47_xe (1 / (2 * M)) ε) *
        n21_F (qOf (n47_xe (1 / (2 * M)) ε)) (-qOf (n47_xe (1 / (2 * M)) ε)))
      (fun ε ↦ by simp only [Function.comp_apply, n47_psi0s_eq, hq]) hL0
    have := tendsto_nhds_unique hL (hR.congr' (key.mono fun ε h ↦ h.2.symm))
    rw [this]
    have e : π * I * n47_x0 M = π * I / (2 * M) := by
      simp only [n47_x0]; push_cast; ring
    rw [e]
    ring

end MockTheta.N47
