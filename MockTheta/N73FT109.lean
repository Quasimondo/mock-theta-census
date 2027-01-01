module

public import MockTheta.N73FT104W
import Mathlib.Tactic

/-!
# v99 Theorem 109 and Corollary 6

For every `k` the vector `U_k` of Theorem 108 is a vector as in Lemma P71 with `s = ½`
(`n73f_setting_U`), its halves decay (`n73f_hdec_U`), so Theorems 104 (a) and 106 (a) for such
vectors (`n73f_theorem104_a`, `n73f_theorem106_a`) give Theorem 109. Corollary 6 identifies the
limits, given the literature statements (P) (the positive halves are `q`-series) and (R) (their
radial limits at the roots of unity are finite sums), as explicit hypotheses.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N60
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {k : ℕ}

/-- **v99 Theorem 109.** For every `k` and every `(α, β) ∈ 𝒜_k` (index `x = (i, t)`,
`α = 2i + 1`, `β = 2t + 1`), let `F_a` be the half of `u_a` (`n65fF` for `U_k`, `s = ½`):
`F_a(z) = Σ_{Q(r)>0} w(r)(−1)^{n+ν}e(Q(r)z)` above and `−Σ_{Q(r)<0} w(r)(−1)^{n+ν}e(Q(r)z)` below
the axis. At every rational `x₀` the function `F_a` has complete asymptotic expansions in powers of
`z − x₀` inside every double cone `|Re z − x₀| ≤ K|Im z|`, from above and from below, and they
coincide (`NTE`); in particular the two limits exist and are equal.

Scope: every `k ≥ 0`; `F_a` is defined through the Fourier expansion of `u_a`
(`n73f_setting_U`: the `K₀`-series regrouped by frequency, `κ_a = Q(a)`, `W = W_k`), and the first
two conjuncts identify it with the cone sums; "non-tangentially" means inside the double cones.
[formalises: v99 Theorem 109] -/
theorem n73f_theorem109 :
    (∀ x (z : ℂ), 0 < z.im →
      n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x z = ∑' n, n73f_gp k (n73f_cls k x) z n) ∧
    (∀ x (z : ℂ), z.im < 0 →
      n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x z = -∑' n, n73f_gm k (n73f_cls k x) z n) ∧
    (∀ x₀ : ℚ, NTE (n65fF (n73f_kap k) (n73f_AU k) (1 / 2)) x₀) ∧
    (∀ x₀ : ℚ, ∃ ℓ : Fin (k + 1) × Fin k → ℂ, ∀ x (K : ℝ),
      Tendsto (n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x) (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ))
        (𝓝 (ℓ x))) := by
  obtain ⟨Φ, hd, he, -⟩ := n73f_P71 (n73f_setting_U (k := k))
  exact ⟨fun x z hz ↦ n73f_FU_pos x hz, fun x z hz ↦ n73f_FU_neg x hz,
    (n73f_theorem106_a n73f_setting_U hd he n73f_hdec_U).1,
    (n73f_theorem104_a n73f_setting_U hd he n73f_hdec_U).1⟩

/-- Radial limits of `e(κz)·f(e(z))` at `z → x₀` from a radial limit of `f` at `e(x₀)`. -/
lemma n73f_radial_gen (x₀ : ℚ) (f : ℂ → ℂ) {c : ℂ}
    (hR : Tendsto (fun ρ : ℝ ↦ f ((ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ)))) (𝓝[<] 1) (𝓝 c))
    (κ : ℂ) :
    Tendsto (fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * κ) *
      f (cexp (2 * π * I * ((x₀ : ℂ) + s * I)))) (𝓝[>] 0)
      (𝓝 (cexp (2 * π * I * (x₀ : ℂ) * κ) * c)) := by
  set ξ := cexp (2 * π * I * (x₀ : ℂ))
  have hq : ∀ s : ℝ, cexp (2 * π * I * ((x₀ : ℂ) + s * I)) = ((Real.exp (-(2 * π * s)) : ℝ) : ℂ) * ξ
      := fun s ↦ by
    rw [mul_add, Complex.exp_add, mul_comm, ofReal_exp]; congr 2
    push_cast; ring_nf; rw [I_sq]; ring
  have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * π * s))) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
    · have h : Continuous fun s : ℝ ↦ Real.exp (-(2 * π * s)) := by fun_prop
      have := h.tendsto 0
      simp only [mul_zero, neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_Ioi] at hs
      rw [Set.mem_Iio, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hpre : Tendsto (fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * κ)) (𝓝[>] 0)
      (𝓝 (cexp (2 * π * I * (x₀ : ℂ) * κ))) := by
    have h : Continuous fun s : ℝ ↦ cexp (2 * π * I * ((x₀ : ℂ) + s * I) * κ) := by fun_prop
    have := h.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hpre.mul ((hR.comp hρ).congr fun s ↦ ?_)
  simp only [Function.comp_apply]
  rw [hq]

/-- `N_a^−(Q) = Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|}` with `Q = e(w)`, `Q^s = e(sw)`. -/
def n73f_Nminus (k : ℕ) (a : ℝ × ℝ) (w : ℂ) : ℂ := ∑' n, n73f_gm k a (-w) n

/-- **v99 Corollary 6**, given (P) and (R). Let `x ∈ 𝒜_k` (class `a`, `κ = Q(a)`), `s = ±1`,
and `f`, `c` functions with (P) `N_a^+(q) = s·q^{Q(a)}f(q)` (`Im z > 0`, `q = e(z)`; the text:
`f = F₁(k, ℓ; ·)`, `s = 1`, or `f = F₃(k, ℓ; ·)`, `s = −1`) and (R) `f(ρξ) → c(ξ)` as `ρ → 1⁻` for
every root of unity `ξ` (the finite sums). Then for every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −s·c(ζ⁻¹)`, i.e. `−F₁(k, ℓ; ζ⁻¹)` resp. `+F₃(k, ℓ; ζ⁻¹)`.

Scope: every `k` and every class of `𝒜_k`; (P) and (R) (literature) are hypotheses, with `f`, `c`
abstract; `N_a^±` are the cone sums of the `K₀`-series; "non-tangentially inside the disc" is
taken in the variable `w`.
[formalises: v99 Corollary 6 (given P and R)] -/
theorem n73f_corollary6 (x : Fin (k + 1) × Fin k) (s : ℂ) (f c : ℂ → ℂ)
    (hP : ∀ z : ℂ, 0 < z.im → ∑' n, n73f_gp k (n73f_cls k x) z n =
      s * (cexp (2 * π * I * z * n73f_kap k x) * f (cexp (2 * π * I * z))))
    (hR : ∀ x₀ : ℚ, Tendsto (fun ρ : ℝ ↦ f ((ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ)))) (𝓝[<] 1)
      (𝓝 (c (cexp (2 * π * I * (x₀ : ℂ)))))) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k x) * n73f_Nminus k (n73f_cls k x) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-(s * c (cexp (2 * π * I * (w₀ : ℂ)))⁻¹))) := by
  set x₀ : ℚ := -w₀
  obtain ⟨ℓ, hℓ⟩ := (n73f_theorem109 (k := k)).2.2.2 x₀
  have hp : Tendsto (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0)
      (𝓝[ntCone 0 x₀] ((x₀ : ℝ) : ℂ)) := by
    have := (n73f_path x₀).mono_right (nhdsWithin_mono _ Set.inter_subset_left)
    simpa using this
  have hrad := (n73f_radial_gen x₀ f (hR x₀) (n73f_kap k x)).const_mul s
  have hup : (fun s' : ℝ ↦ s * (cexp (2 * π * I * ((x₀ : ℂ) + s' * I) * n73f_kap k x) *
      f (cexp (2 * π * I * ((x₀ : ℂ) + s' * I))))) =ᶠ[𝓝[>] 0]
      fun s' ↦ n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x ((x₀ : ℂ) + s' * I) := by
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    have hz : 0 < ((x₀ : ℂ) + s' * I).im := by simpa using hs'
    rw [n73f_theorem109.1 x _ hz, hP _ hz]
  have e := tendsto_nhds_unique ((hℓ x 0).comp hp) (hrad.congr' hup)
  have hlim := e ▸ hℓ x K
  have hn := n73f_neg_cone w₀ K
  have hξ : cexp (2 * π * I * ((x₀ : ℚ) : ℂ)) = (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; simp only [x₀]; push_cast; ring
  rw [hξ] at hlim
  have hc : Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k x))
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (cexp (2 * π * I * (w₀ : ℂ) * n73f_kap k x))) := by
    have h : Continuous fun w : ℂ ↦ cexp (2 * π * I * w * n73f_kap k x) := by fun_prop
    have := h.tendsto ((w₀ : ℝ) : ℂ)
    rw [ofReal_ratCast] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hup2 : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      -(cexp (2 * π * I * w * n73f_kap k x) * n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x (-w)) =
        cexp (2 * π * I * w * n73f_kap k x) * n73f_Nminus k (n73f_cls k x) w := by
    filter_upwards [eventually_nhdsWithin_of_forall fun w (hw : w ∈ ntCone K w₀ ∩ _) ↦ hw.2]
      with w hw
    have hz : (-w).im < 0 := by simpa using hw
    rw [n73f_theorem109.2.1 x _ hz, n73f_Nminus]; ring
  refine ((hc.mul (hlim.comp hn)).neg.congr' hup2).trans ?_
  have hE : cexp (2 * π * I * (w₀ : ℂ) * n73f_kap k x) *
      cexp (2 * π * I * ((x₀ : ℚ) : ℂ) * n73f_kap k x) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; simp only [x₀]; push_cast; ring
  refine le_of_eq (congrArg _ ?_)
  linear_combination (-(s * c (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) * hE

end MockTheta.N73
