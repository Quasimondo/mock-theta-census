module

public import MockTheta.N77O9P380
public import QSeries.Analytic.IdentityPreconnected
import Mathlib.Tactic

/-!
# v278 Theorem 310: the exact period-sum identity at odd `k`

`h ≥ 1`, `k ≥ 1` odd, `gcd(h, k) = 1`, `x₀ = h/k` (`N50.n50_t291_x0 h k`), `b = x₀^{1/2}`,
`z = e^{2πia}` (`a ∈ ℂ`), `p₀ = e^{−πik/h}`, `T₀ = e^{πi(2a−1)k/h}`:

  `S_{h,k}(z) = iPe^{−πia}[(1 − 2z^k)J(a/b) − I((a−1)/b)𝒲̃_{[h]}(T₀; p₀)
      + p₀T₀I(a/b)𝒲̃_{[h]}(p₀²T₀; p₀)]`

with `P`, `I`, `J` at the real point `x₀`. Proof of the text: Theorem Z (strip form) along
`x = x₀ + iε`, Lemma P380 (2) for `Im a > h log 2/(2πk)`, Lemma R3 (`n47_lemmaR3`) for the
integrals, then the identity theorem in `a ∈ ℂ`.
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N9 MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33
  MockTheta.N47 MockTheta.N50 QSeries.Modular

/-- The right side of Theorem 310 (without the factor `iPe^{−πia}`). -/
def n77_o9_bracket (h k : ℕ) (a : ℂ) : ℂ :=
  (1 - 2 * cexp (2 * π * I * a) ^ k) *
      n29_FJ (π / 18) (n50_t291_x0 h k) (a / z9_b (n50_t291_x0 h k)) -
    n29_FI (π / 18) (n50_t291_x0 h k) ((a - 1) / z9_b (n50_t291_x0 h k)) *
      n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a) +
    n50_t291_p0 h k * n77_o9_T0 h k a *
      n29_FI (π / 18) (n50_t291_x0 h k) (a / z9_b (n50_t291_x0 h k)) *
      n77_o9_W h (n50_t291_p0 h k) (n50_t291_p0 h k ^ 2 * n77_o9_T0 h k a)

/-- Holomorphy in `a` of the state integrals at a real point `x₀ > 0` (Proposition E). -/
lemma n77_o9_int_diff {x₀ : ℝ} (hx₀ : 0 < x₀) {v : ℂ → ℂ} (hv : Differentiable ℂ v) (a : ℂ) :
    DifferentiableAt ℂ (fun a ↦ n29_FI (π / 18) (x₀ : ℂ) (v a)) a ∧
      DifferentiableAt ℂ (fun a ↦ n29_FJ (π / 18) (x₀ : ℂ) (v a)) a := by
  have hpi := Real.pi_pos
  obtain ⟨U, hU, hmem, hI, hJ, -⟩ := n29_propE (δ := π / 18) (by positivity) (by linarith)
  have hn : U ×ˢ (univ : Set ℂ) ∈ 𝓝 ((x₀ : ℂ), v a) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hmem _ hx₀, mem_univ _⟩
  have hpair : DifferentiableAt ℂ (fun a ↦ ((x₀ : ℂ), v a)) a :=
    (differentiableAt_const _).prodMk (hv a)
  exact ⟨DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ n29_FI (π / 18) p.1 p.2) a
    (hI.differentiableAt hn) hpair,
    DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ n29_FJ (π / 18) p.1 p.2) a
    (hJ.differentiableAt hn) hpair⟩

/-- Theorem 310 for `Im a > h log 2/(2πk)` (the limit `ε → 0⁺`). -/
theorem n77_o9_t310_disc {h k : ℕ} (hh : 0 < h) (hk : Odd k) (hhk : h.Coprime k) {a : ℂ}
    (ha : h * Real.log 2 / (2 * π * k) < a.im) :
    n77_o9_S h k (cexp (2 * π * I * a)) =
      I * n33_P (n50_t291_x0 h k) * cexp (-(π * I * a)) * n77_o9_bracket h k a := by
  have hpi := Real.pi_pos
  have hk0 := hk.pos
  obtain ⟨-, -, -, -, hlim⟩ := n77_o9_p380 hh hk hhk a
  obtain ⟨-, hz, hL, hW1, hW2⟩ := hlim ha
  set x₀ : ℝ := h / k with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  have hX : n50_t291_x0 h k = (x₀ : ℂ) := rfl
  set z := cexp (2 * π * I * a)
  set D := 1 - 2 * z ^ k
  have hD : D ≠ 0 := n50_t282_ne_of_norm hz
  have hxt := n47_xe_tendsto x₀
  obtain ⟨hpt, hTt⟩ := n77_o9_pT_tendsto hh hk0 a
  set δ : ℝ := π / 18
  set Tf : ℂ → ℂ := fun y ↦ n21_p y * cexp (2 * π * I * a / y) with hTf
  set RHS : ℂ → ℂ := fun y ↦ I * n33_P y * cexp (-(π * I * a)) *
      (n29_FJ δ y (a / z9_b y) - n29_FI δ y ((a - 1) / z9_b y) * n21_W (n21_p y) (Tf y) +
        n21_p y * Tf y * n29_FI δ y (a / z9_b y) * n21_W (n21_p y) (n21_p y ^ 2 * Tf y))
    with hRHS
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      n21_F (qOf (n47_xe x₀ ε)) z = RHS (n47_xe x₀ ε) := by
    filter_upwards [n50_t291_ev_path hx₀] with ε ⟨him, hδ'⟩
    have hδ0 : (0 : ℝ) < δ := by positivity
    have hZ := (n21_thmZ him hδ0 hδ' a).2.2.1
    have hPP : n21_P (n47_xe x₀ ε) = n33_P (n47_xe x₀ ε) := n21_m_P him
    rw [hZ, hPP]
    have hFI : ∀ u, n29_FI δ (n47_xe x₀ ε) u = n21_I (n47_xe x₀ ε) δ u := fun u ↦ by
      simp [n29_FI, him]
    have hFJ : ∀ u, n29_FJ δ (n47_xe x₀ ε) u = n21_J (n47_xe x₀ ε) δ u := fun u ↦ by
      simp [n29_FJ, him]
    simp only [hRHS, hTf, hFI, hFJ]
  have R3 := (n47_lemmaR3 hx₀).1
  have hb := n47_b_cont hx₀
  have hb0 := n47_b_ne hx₀
  have hu : ∀ c : ℂ, ContinuousAt (fun y ↦ c / z9_b y) (x₀ : ℂ) :=
    fun c ↦ continuousAt_const.div hb hb0
  have hJ := ((R3 _ (hu a)).2.tendsto).comp hxt
  have hI1 := ((R3 _ (hu (a - 1))).1.tendsto).comp hxt
  have hI2 := ((R3 _ (hu a)).1.tendsto).comp hxt
  have hslit : (x₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hx₀)
  have hP := ((n33_differentiableAt_P hslit).continuousAt.tendsto).comp hxt
  have hR := ((tendsto_const_nhds (x := I)).mul hP).mul (tendsto_const_nhds
    (x := cexp (-(π * I * a)))) |>.mul
      ((hJ.sub (hI1.mul hW1)).add (((hpt.mul hTt).mul hI2).mul hW2))
  have hlim' := tendsto_nhds_unique hL (hR.congr' (key.mono fun ε h ↦ h.symm))
  rw [n77_o9_bracket, hX]
  have e := congrArg (· * D) hlim'
  simp only [div_mul_cancel₀ _ hD] at e
  rw [e]
  change _ = _ * (D * _ - _ + _)
  field_simp

/-- **v278 Theorem 310** (the exact period-sum identity). Let `h ≥ 1`, `k ≥ 1` odd,
`gcd(h, k) = 1`, `x₀ = h/k`, `b = x₀^{1/2}`, `p₀ = e^{−πik/h}`, `T₀ = e^{πi(2a−1)k/h}`. For every
`a ∈ ℂ`, `z = e^{2πia}`: `S_{h,k}(z) = iPe^{−πia}[(1 − 2z^k)J(a/b) − I((a−1)/b)𝒲̃_{[h]}(T₀; p₀) +
p₀T₀I(a/b)𝒲̃_{[h]}(p₀²T₀; p₀)]`, the state integrals at the real point `x₀`.

Scope: `S_{h,k}` is `n77_o9_S h k` (`= n9_Fm k z q₀`), `𝒲̃_{[h]}` is `n77_o9_W h`;
`P = n33_P x₀`; `I`, `J` at real `x₀` are `n29_FI (π/18)`, `n29_FJ (π/18)` (lines `e^{−iδ}ℝ`,
`δ = 10°`, Faddeev's `Φ_b`), as in `N50T291.lean`; the bracket is `n77_o9_bracket`. The text
assumes `k ≥ h` (`x₀ ≤ 1`, for Lemma R3′ of v25); the continuity in `x` used here is
`n47_lemmaR3` (Proposition E of v30), valid at every `x₀ > 0`, so `k ≥ h` is dropped.

[formalises: v278 Theorem 310] -/
theorem n77_o9_t310 {h k : ℕ} (hh : 0 < h) (hk : Odd k) (hhk : h.Coprime k) (a : ℂ) :
    n77_o9_S h k (cexp (2 * π * I * a)) =
      I * n33_P (n50_t291_x0 h k) * cexp (-(π * I * a)) * n77_o9_bracket h k a := by
  have hpi := Real.pi_pos
  have hk0 := hk.pos
  set x₀ : ℝ := h / k with hx₀def
  have hx₀ : 0 < x₀ := by positivity
  have hX : n50_t291_x0 h k = (x₀ : ℂ) := rfl
  have hb : Differentiable ℂ fun a : ℂ ↦ a / z9_b (x₀ : ℂ) := by fun_prop
  have hb1 : Differentiable ℂ fun a : ℂ ↦ (a - 1) / z9_b (x₀ : ℂ) := by fun_prop
  have hS : Differentiable ℂ fun a : ℂ ↦ n77_o9_S h k (cexp (2 * π * I * a)) := by
    unfold n77_o9_S n9_Fm; fun_prop
  have hT : Differentiable ℂ fun a : ℂ ↦ n77_o9_T0 h k a := by unfold n77_o9_T0; fun_prop
  have hW : ∀ c : ℂ, Differentiable ℂ fun a : ℂ ↦
      n77_o9_W h (n50_t291_p0 h k) (c * n77_o9_T0 h k a) := fun c ↦ by
    unfold n77_o9_W; fun_prop
  have hg : Differentiable ℂ fun a ↦
      I * n33_P (n50_t291_x0 h k) * cexp (-(π * I * a)) * n77_o9_bracket h k a := by
    intro a
    have h0 := n77_o9_int_diff hx₀ hb a
    have h1 := n77_o9_int_diff hx₀ hb1 a
    have hW1 : DifferentiableAt ℂ (fun a ↦ n77_o9_W h (n50_t291_p0 h k) (n77_o9_T0 h k a)) a := by
      have := hW 1 a; simpa using this
    unfold n77_o9_bracket
    rw [hX]
    refine ((differentiableAt_const _).mul (by fun_prop)).mul ?_
    refine ((((by fun_prop : DifferentiableAt ℂ
      (fun a : ℂ ↦ 1 - 2 * cexp (2 * π * I * a) ^ k) a).mul h0.2).sub (h1.1.mul hW1))).add ?_
    exact (((differentiableAt_const _).mul (hT a)).mul h0.1).mul (hW _ a)
  set V : Set ℂ := {a | h * Real.log 2 / (2 * π * k) < a.im}
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hh1 : (0 : ℝ) < h := by exact_mod_cast hh
  have ha0 : I * h ∈ V := by
    simp only [V, Set.mem_ofPred_eq, mul_im, I_re, I_im, natCast_re, natCast_im, zero_mul,
      one_mul, zero_add]
    rw [div_lt_iff₀ (by positivity)]
    have h2 := Real.log_two_lt_d9
    have h3 := Real.pi_gt_three
    have h4 : Real.log 2 < 2 * π * k := by nlinarith
    exact mul_lt_mul_of_pos_left h4 hh1
  have hfg := Filter.eventually_of_mem (hV.mem_nhds ha0) fun a' ha' ↦
    n77_o9_t310_disc hh hk hhk ha'
  exact (QSeries.Analytic.eventuallyEq_of_isPreconnected isOpen_univ subset_rfl
    isPreconnected_univ hS.differentiableOn hg.differentiableOn (mem_univ _) (mem_univ a)
    hfg).eq_of_nhds

end MockTheta.N77
