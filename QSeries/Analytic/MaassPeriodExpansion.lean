module

public import QSeries.Analytic.MaassPeriod
public import QSeries.Analytic.MaassLDecay
public import QSeries.Analytic.LineStripExp
import Mathlib.Tactic

/-!
# The period function of Maass forms with `s = 1/2` at `0`

For K-Bessel data `D` with the functional equations `MaassFE D (1/2) W`, `W² = 1`, the period
function `Ψ` of `maass_period_function` (here `maassPsi`) is, on every sector `|arg z| < θ < π`,
the line integral `(1/2π)∫ G(1/2 + iτ) z^{−(1/2+iτ)} dτ` with
`G(ρ) = c₀(ρ)L₀(ρ) + c₁(ρ)L₁(ρ)`. `G` decays like `e^{−θ|Im ρ|}` (every `θ < π`) on vertical lines
(`maassL_decay_angle` and Stirling-type bounds of `Γ`), and in `Re ρ < 1` its only poles are the
simple poles of `Γ(ρ/2)` at `ρ = −2m` and of `Γ((ρ+1)/2)` at `ρ = −2m − 1`. Moving the line to
the left past them (`integral_line_sub_strip_exp`) gives:

* `maass_period_expansion`: `Ψ(z) = Σ_{j<K} R_j z^j + O(|z|^K)` for `z → 0`, `|arg z| ≤ π − δ`,
  with `R_{2m} = (2(−1)^m Γ(m + 1/2)/(√π m!))·L₁(−2m)`,
  `R_{2m+1} = (2i(−1)^m Γ(m + 3/2)/(π^{3/2} m!))·L₀(−2m − 1)` (`maassRes`), and
  `Ψ(z) = O(|z|^{−C})` on `|arg z| ≤ π − δ` for every `0 < C < 1`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

/-! ### Gamma: residues and bounds away from the poles -/

/-- `(w + m)Γ(w) → (−1)^m/m!` as `w → −m`. -/
theorem tendsto_Gamma_residue (m : ℕ) :
    Tendsto (fun w : ℂ ↦ (w + m) * Gamma w) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-1) ^ m / (m.factorial : ℂ))) := by
  induction m with
  | zero => simpa using tendsto_self_mul_Gamma_nhds_zero
  | succ m ih =>
    have hp : (-((m + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [neg_ne_zero]; exact_mod_cast Nat.succ_ne_zero m
    have h1 : Tendsto (fun w : ℂ ↦ w + 1) (𝓝[≠] (-((m + 1 : ℕ) : ℂ))) (𝓝[≠] (-(m : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun w : ℂ ↦ w + 1) (𝓝 (-((m + 1 : ℕ) : ℂ))) (𝓝 (-(m : ℂ))) := by
          refine (continuous_id.add continuous_const).tendsto' _ _ ?_
          simp only [Pi.add_apply, id]; push_cast; ring
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        rw [Set.mem_singleton_iff] at h
        apply hw
        rw [Set.mem_singleton_iff]
        push_cast; linear_combination h
    have h2 : Tendsto (fun w : ℂ ↦ w⁻¹) (𝓝[≠] (-((m + 1 : ℕ) : ℂ)))
        (𝓝 (-((m + 1 : ℕ) : ℂ))⁻¹) :=
      ((continuousAt_inv₀ hp).tendsto).mono_left nhdsWithin_le_nhds
    have h3 := (ih.comp h1).mul h2
    have e : (-1) ^ m / (m.factorial : ℂ) * (-((m + 1 : ℕ) : ℂ))⁻¹ =
        (-1) ^ (m + 1) / ((m + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast
      have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp; ring
    rw [← e]
    refine h3.congr' ?_
    have hne : ∀ᶠ w in 𝓝[≠] (-((m + 1 : ℕ) : ℂ)), w ≠ 0 :=
      (eventually_ne_nhds hp).filter_mono nhdsWithin_le_nhds
    filter_upwards [hne] with w hw
    simp only [Function.comp]
    rw [Gamma_add_one w hw]
    push_cast
    field_simp
    ring

/-- `Γ` decays like `e^{−θ|Im z|}` in vertical strips away from the real axis
(`|Im z| ≥ 1/2`), for any real parts. -/
theorem norm_Gamma_le_exp_far (x₁ x₂ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 2) :
    ∃ K : ℝ, ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → 1 / 2 ≤ |z.im| →
      ‖Gamma z‖ ≤ K * Real.exp (-(θ * |z.im|)) := by
  set n : ℕ := ⌈|x₁|⌉₊ + 1
  have hn : |x₁| < n := by
    have := Nat.le_ceil |x₁|; simp only [n]; push_cast; linarith
  obtain ⟨K₀, hK₀⟩ := norm_Gamma_le_exp (x₁ := x₁ + n) (x₂ := x₂ + n)
    (by linarith [neg_abs_le x₁]) hθ0 hθ
  refine ⟨2 ^ n * K₀, fun z h1 h2 h3 ↦ ?_⟩
  have hzn : 0 < (z + n).re := by simp; linarith [neg_abs_le x₁]
  have hne : ∀ j ∈ Finset.range n, z + j ≠ 0 := fun j _ h ↦ by
    have := congrArg Complex.im h; simp at this; rw [this] at h3; norm_num at h3
  have hP : (∏ j ∈ Finset.range n, (z + j)) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hG := inv_Gamma_eq_prod z n hzn
  have hGn : Gamma (z + n) ≠ 0 := Gamma_ne_zero_of_re_pos hzn
  have hz : Gamma z = Gamma (z + n) / ∏ j ∈ Finset.range n, (z + j) := by
    have h0 : Gamma z ≠ 0 := by
      intro h0; rw [h0, inv_zero] at hG
      exact (mul_ne_zero hP (inv_ne_zero hGn)) hG.symm
    rw [eq_div_iff hP]
    have := congrArg (fun x ↦ x⁻¹) hG
    simp only [inv_inv, mul_inv, inv_inv] at this
    rw [this]; field_simp
  have hbd := hK₀ (z + n) (by simp; linarith) (by simp; linarith)
  simp only [add_im, natCast_im, add_zero] at hbd
  have hK0 : 0 ≤ K₀ := nonneg_of_mul_nonneg_left (hbd.trans' (norm_nonneg _)) (Real.exp_pos _)
  have hprod : (1 / 2 : ℝ) ^ n ≤ ‖∏ j ∈ Finset.range n, (z + j)‖ := by
    rw [norm_prod]
    calc (1 / 2 : ℝ) ^ n = ∏ _j ∈ Finset.range n, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range n, ‖z + j‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
          calc (1 / 2 : ℝ) ≤ |z.im| := h3
            _ = |(z + j).im| := by simp
            _ ≤ ‖z + j‖ := abs_im_le_norm _
  rw [hz, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hprod)]
  calc ‖Gamma (z + n)‖ ≤ K₀ * Real.exp (-(θ * |z.im|)) := hbd
    _ = 2 ^ n * K₀ * Real.exp (-(θ * |z.im|)) * (1 / 2) ^ n := by
        rw [div_pow, one_pow]; field_simp
    _ ≤ _ := by gcongr

/-! ### The kernel `G` at `s = 1/2` -/

section G

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {W : Matrix ι ι ℂ}

/-- `c₀ = i π^{−3/2} Γ((ρ+1)/2) Γ(1 − ρ/2)` at `s = 1/2`. -/
lemma maassC0_half (ρ : ℂ) :
    maassC0 (1 / 2) ρ = I * (π : ℂ) ^ (-(1 / 2 : ℂ)) / π * Gamma ((ρ + 1) / 2) *
      Gamma (1 - ρ / 2) := by
  rw [maassC0, show (π : ℂ) * (1 / 2) = π / 2 by ring, Complex.sin_pi_div_two,
    show (2 * (1 / 2 : ℂ) - ρ + 1) / 2 = 1 - ρ / 2 by ring]
  ring

/-- `c₁ = π^{−1/2} Γ(ρ/2) Γ((1 − ρ)/2)` at `s = 1/2`. -/
lemma maassC1_half (ρ : ℂ) :
    maassC1 (1 / 2) ρ = (π : ℂ) ^ (1 - (1 / 2 : ℂ)) / π * Gamma (ρ / 2) *
      Gamma ((1 - ρ) / 2) := by
  rw [maassC1, show (π : ℂ) * (1 / 2) = π / 2 by ring, Complex.sin_pi_div_two,
    show (2 * (1 / 2 : ℂ) - ρ) / 2 = (1 - ρ) / 2 by ring]
  ring

omit [Fintype ι] [Countable J] [DecidableEq ι] in
lemma maassG_half (k : ι) (ρ : ℂ) :
    maassG D (1 / 2) k ρ = maassC0 (1 / 2) ρ * maassL0 D (1 / 2) k ρ +
      maassC1 (1 / 2) ρ * maassL1 D (1 / 2) k ρ := by
  simp only [maassG, sub_self, sub_zero]

/-- `c₀`, `c₁` decay like `e^{−θ|Im ρ|}` for `|Im ρ| ≥ 1`, in any vertical strip. -/
theorem norm_maassC_half_le (x₁ x₂ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 2) :
    ∃ K : ℝ, ∀ ρ : ℂ, x₁ ≤ ρ.re → ρ.re ≤ x₂ → 1 ≤ |ρ.im| →
      ‖maassC0 (1 / 2) ρ‖ ≤ K * Real.exp (-(θ * |ρ.im|)) ∧
      ‖maassC1 (1 / 2) ρ‖ ≤ K * Real.exp (-(θ * |ρ.im|)) := by
  obtain ⟨K₁, h₁⟩ := norm_Gamma_le_exp_far ((x₁ + 1) / 2) ((x₂ + 1) / 2) hθ0 hθ
  obtain ⟨K₂, h₂⟩ := norm_Gamma_le_exp_far (1 - x₂ / 2) (1 - x₁ / 2) hθ0 hθ
  obtain ⟨K₃, h₃⟩ := norm_Gamma_le_exp_far (x₁ / 2) (x₂ / 2) hθ0 hθ
  obtain ⟨K₄, h₄⟩ := norm_Gamma_le_exp_far ((1 - x₂) / 2) ((1 - x₁) / 2) hθ0 hθ
  set A₀ := ‖I * (π : ℂ) ^ (-(1 / 2 : ℂ)) / π‖
  set A₁ := ‖(π : ℂ) ^ (1 - (1 / 2 : ℂ)) / π‖
  refine ⟨max (A₀ * |K₁| * |K₂|) (A₁ * |K₃| * |K₄|), fun ρ h1 h2 h3 ↦ ?_⟩
  have hi : ∀ w : ℂ, |w.im| = |ρ.im| / 2 → 1 / 2 ≤ |w.im| := fun w hw ↦ by rw [hw]; linarith
  have e1 : |((ρ + 1) / 2).im| = |ρ.im| / 2 := by simp [abs_div]
  have e2 : |(1 - ρ / 2).im| = |ρ.im| / 2 := by simp [abs_div]
  have e3 : |(ρ / 2).im| = |ρ.im| / 2 := by simp [abs_div]
  have e4 : |((1 - ρ) / 2).im| = |ρ.im| / 2 := by simp [abs_div]
  have g1 := h₁ _ (by simp; linarith) (by simp; linarith) (hi _ e1)
  have g2 := h₂ _ (by simp; linarith) (by simp; linarith) (hi _ e2)
  have g3 := h₃ _ (by simp; linarith) (by simp; linarith) (hi _ e3)
  have g4 := h₄ _ (by simp; linarith) (by simp; linarith) (hi _ e4)
  rw [e1] at g1; rw [e2] at g2; rw [e3] at g3; rw [e4] at g4
  have hsplit : Real.exp (-(θ * |ρ.im|)) =
      Real.exp (-(θ * (|ρ.im| / 2))) * Real.exp (-(θ * (|ρ.im| / 2))) := by
    rw [← Real.exp_add]; ring_nf
  have b : ∀ (A a b : ℝ) (x y : ℂ), ‖x‖ ≤ a * Real.exp (-(θ * (|ρ.im| / 2))) →
      ‖y‖ ≤ b * Real.exp (-(θ * (|ρ.im| / 2))) →
      A * ‖x‖ * ‖y‖ ≤ (A * |a| * |b|) * Real.exp (-(θ * |ρ.im|)) ∨ A < 0 := by
    intro A a b x y hx hy
    by_cases hA : A < 0
    · exact Or.inr hA
    left
    push_neg at hA
    rw [hsplit]
    calc A * ‖x‖ * ‖y‖ ≤ A * (|a| * Real.exp (-(θ * (|ρ.im| / 2)))) *
          (|b| * Real.exp (-(θ * (|ρ.im| / 2)))) := by
          gcongr
          · exact hx.trans (by gcongr; exact le_abs_self a)
          · exact hy.trans (by gcongr; exact le_abs_self b)
      _ = _ := by ring
  constructor
  · rw [maassC0_half, norm_mul, norm_mul]
    rcases b A₀ K₁ K₂ _ _ g1 g2 with h | h
    · exact h.trans (by gcongr; exact le_max_left _ _)
    · exact absurd h (not_lt.2 (norm_nonneg _))
  · rw [maassC1_half, norm_mul, norm_mul]
    rcases b A₁ K₃ K₄ _ _ g3 g4 with h | h
    · exact h.trans (by gcongr; exact le_max_right _ _)
    · exact absurd h (not_lt.2 (norm_nonneg _))

/-- **`G` decays like `e^{−θ|Im ρ|}`** for `|Im ρ| ≥ 1` in any vertical strip, every `θ < π`. -/
theorem norm_maassG_half_far (h : MaassFE D (1 / 2) W) (x₁ x₂ : ℝ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < π) :
    ∃ K : ℝ, ∀ k ρ, x₁ ≤ ρ.re → ρ.re ≤ x₂ → 1 ≤ |ρ.im| →
      ‖maassG D (1 / 2) k ρ‖ ≤ K * Real.exp (-(θ * |ρ.im|)) := by
  obtain ⟨Kc, hc⟩ := norm_maassC_half_le x₁ x₂ (θ := θ / 2) (by linarith) (by linarith)
  obtain ⟨KL, hL⟩ := maassL_decay_angle h (β := θ / 2) (by linarith) (by linarith)
    (|x₁| + |x₂|)
  refine ⟨2 * |Kc| * |KL|, fun k ρ h1 h2 h3 ↦ ?_⟩
  have hX : |ρ.re| ≤ |x₁| + |x₂| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x₁, le_abs_self x₂, abs_nonneg x₁,
      abs_nonneg x₂]
  obtain ⟨c0, c1⟩ := hc ρ h1 h2 h3
  obtain ⟨l0, l1⟩ := hL k ρ hX
  have hsplit : Real.exp (-(θ * |ρ.im|)) =
      Real.exp (-(θ / 2 * |ρ.im|)) * Real.exp (-(θ / 2 * |ρ.im|)) := by
    rw [← Real.exp_add]; ring_nf
  have c0' : ‖maassC0 (1 / 2) ρ‖ ≤ |Kc| * Real.exp (-(θ / 2 * |ρ.im|)) :=
    c0.trans (by gcongr; exact le_abs_self _)
  have c1' : ‖maassC1 (1 / 2) ρ‖ ≤ |Kc| * Real.exp (-(θ / 2 * |ρ.im|)) :=
    c1.trans (by gcongr; exact le_abs_self _)
  have l0' : ‖maassL0 D (1 / 2) k ρ‖ ≤ |KL| * Real.exp (-(θ / 2 * |ρ.im|)) :=
    l0.trans (by gcongr; exact le_abs_self _)
  have l1' : ‖maassL1 D (1 / 2) k ρ‖ ≤ |KL| * Real.exp (-(θ / 2 * |ρ.im|)) :=
    l1.trans (by gcongr; exact le_abs_self _)
  rw [maassG_half, hsplit]
  calc ‖maassC0 (1 / 2) ρ * maassL0 D (1 / 2) k ρ + maassC1 (1 / 2) ρ * maassL1 D (1 / 2) k ρ‖
      ≤ ‖maassC0 (1 / 2) ρ‖ * ‖maassL0 D (1 / 2) k ρ‖ +
        ‖maassC1 (1 / 2) ρ‖ * ‖maassL1 D (1 / 2) k ρ‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ (|Kc| * Real.exp (-(θ / 2 * |ρ.im|))) * (|KL| * Real.exp (-(θ / 2 * |ρ.im|))) +
        (|Kc| * Real.exp (-(θ / 2 * |ρ.im|))) * (|KL| * Real.exp (-(θ / 2 * |ρ.im|))) := by
        gcongr
    _ = _ := by ring

/-- A point that is not an integer avoids the poles of the four Gamma factors. -/
lemma not_neg_nat_of_not_int {ρ : ℂ} (hρ : ∀ n : ℤ, ρ ≠ n) :
    (∀ m : ℕ, (ρ + 1) / 2 ≠ -m) ∧ (∀ m : ℕ, 1 - ρ / 2 ≠ -m) ∧ (∀ m : ℕ, ρ / 2 ≠ -m) ∧
      (∀ m : ℕ, (1 - ρ) / 2 ≠ -m) := by
  refine ⟨fun m h ↦ hρ (-2 * m - 1) ?_, fun m h ↦ hρ (2 * m + 2) ?_, fun m h ↦ hρ (-2 * m) ?_,
    fun m h ↦ hρ (2 * m + 1) ?_⟩ <;> push_cast
  · linear_combination 2 * h
  · linear_combination -2 * h
  · linear_combination 2 * h
  · linear_combination -2 * h

/-- `G` is holomorphic at every non-integer point. -/
theorem differentiableAt_maassG_half (h : MaassFE D (1 / 2) W) (k : ι) {ρ : ℂ}
    (hρ : ∀ n : ℤ, ρ ≠ n) : DifferentiableAt ℂ (maassG D (1 / 2) k) ρ := by
  obtain ⟨g1, g2, g3, g4⟩ := not_neg_nat_of_not_int hρ
  have hL0 := ((maassL0_props h).1 k).differentiableAt (x := ρ)
  have hL1 := ((maassL1_props h).1 k).differentiableAt (x := ρ)
  have e : maassG D (1 / 2) k = fun ρ ↦
      I * (π : ℂ) ^ (-(1 / 2 : ℂ)) / π * Gamma ((ρ + 1) / 2) * Gamma (1 - ρ / 2) *
        maassL0 D (1 / 2) k ρ +
      (π : ℂ) ^ (1 - (1 / 2 : ℂ)) / π * Gamma (ρ / 2) * Gamma ((1 - ρ) / 2) *
        maassL1 D (1 / 2) k ρ := by
    funext ρ; rw [maassG_half, maassC0_half, maassC1_half]
  rw [e]
  have d1 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma ((ρ + 1) / 2)) ρ :=
    (differentiableAt_Gamma _ g1).comp ρ (by fun_prop)
  have d2 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma (1 - ρ / 2)) ρ :=
    (differentiableAt_Gamma _ g2).comp ρ (by fun_prop)
  have d3 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma (ρ / 2)) ρ :=
    (differentiableAt_Gamma _ g3).comp ρ (by fun_prop)
  have d4 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma ((1 - ρ) / 2)) ρ :=
    (differentiableAt_Gamma _ g4).comp ρ (by fun_prop)
  exact ((((differentiableAt_const _).mul d1).mul d2).mul hL0).add
    ((((differentiableAt_const _).mul d3).mul d4).mul hL1)

end G

/-! ### Residues of `G` at the non-positive integers -/

/-- Affine maps preserve punctured neighbourhoods. -/
lemma tendsto_affine_nhdsNE {a : ℂ} (ha : a ≠ 0) (b p : ℂ) :
    Tendsto (fun y ↦ a * y + b) (𝓝[≠] p) (𝓝[≠] (a * p + b)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((by fun_prop : Continuous fun y : ℂ ↦ a * y + b).tendsto p).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [mem_compl_iff, mem_singleton_iff] at hy ⊢
    intro h
    exact hy (mul_left_cancel₀ ha (add_right_cancel h))

lemma continuousAt_Gamma_comp {f : ℂ → ℂ} {p : ℂ} (hf : ContinuousAt f p)
    (h : ∀ n : ℕ, f p ≠ -n) : ContinuousAt (fun y ↦ Gamma (f y)) p :=
  ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _ h).continuousAt hf

lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ n : ℕ, z ≠ -n := fun n h ↦ by
  rw [h] at hz; simp at hz; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma half_odd_ne_neg_nat (a : ℤ) : ∀ n : ℕ, ((2 * a + 1 : ℤ) : ℂ) / 2 ≠ -n := fun n h ↦ by
  have := congrArg Complex.re h
  simp at this
  have h2 : (2 * a + 1 : ℝ) = -2 * n := by linarith
  have h3 : (2 * a + 1 : ℤ) = -2 * n := by exact_mod_cast h2
  omega

lemma pi_cpow_half : (π : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num

lemma sqrt_pi_mul_self : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
  rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

lemma sqrt_pi_ne_zero : ((√π : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'

lemma pi_cpow_c1 : (π : ℂ) ^ (1 - (1 / 2 : ℂ)) / π = 1 / ((√π : ℝ) : ℂ) := by
  rw [show (1 - (1 / 2 : ℂ)) = 1 / 2 by norm_num, pi_cpow_half, ← sqrt_pi_mul_self]
  have := sqrt_pi_ne_zero
  field_simp

lemma pi_cpow_c0 : (π : ℂ) ^ (-(1 / 2 : ℂ)) / π = 1 / ((π * √π : ℝ) : ℂ) := by
  rw [cpow_neg, pi_cpow_half]
  have := sqrt_pi_ne_zero
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

section Res

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {W : Matrix ι ι ℂ}

/-- The coefficients `R_{2m} = (2(−1)^m Γ(m + 1/2)/(√π m!))·L₁(−2m)` and
`R_{2m+1} = (2i(−1)^m Γ(m + 3/2)/(π^{3/2} m!))·L₀(−2m − 1)`. -/
def maassRes (D : ι → MaassCoeffs J) (k : ι) (j : ℕ) : ℂ :=
  if j % 2 = 0 then
    2 * (-1) ^ (j / 2) * Gamma ((j / 2 : ℕ) + 1 / 2) / (((√π : ℝ) : ℂ) * (j / 2).factorial) *
      maassL1 D (1 / 2) k (-(j : ℂ))
  else
    2 * I * (-1) ^ (j / 2) * Gamma ((j / 2 : ℕ) + 3 / 2) /
      (((π * √π : ℝ) : ℂ) * (j / 2).factorial) * maassL0 D (1 / 2) k (-(j : ℂ))

omit [Fintype ι] [Countable J] [DecidableEq ι] in
lemma maassRes_even (D : ι → MaassCoeffs J) (k : ι) (m : ℕ) :
    maassRes D k (2 * m) = 2 * (-1) ^ m * Gamma (m + 1 / 2) / (((√π : ℝ) : ℂ) * m.factorial) *
      maassL1 D (1 / 2) k (-((2 * m : ℕ) : ℂ)) := by
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  simp only [maassRes, h1, h2, if_true]

omit [Fintype ι] [Countable J] [DecidableEq ι] in
lemma maassRes_odd (D : ι → MaassCoeffs J) (k : ι) (m : ℕ) :
    maassRes D k (2 * m + 1) = 2 * I * (-1) ^ m * Gamma (m + 3 / 2) /
      (((π * √π : ℝ) : ℂ) * m.factorial) * maassL0 D (1 / 2) k (-((2 * m + 1 : ℕ) : ℂ)) := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp only [maassRes, h1, h2, one_ne_zero, if_false]

theorem tendsto_maassG_half_even (h : MaassFE D (1 / 2) W) (k : ι) (m : ℕ) :
    Tendsto (fun y ↦ (y - -((2 * m : ℕ) : ℂ)) * maassG D (1 / 2) k y)
      (𝓝[≠] (-((2 * m : ℕ) : ℂ))) (𝓝 (maassRes D k (2 * m))) := by
  set p : ℂ := -((2 * m : ℕ) : ℂ)
  have h1 := tendsto_affine_nhdsNE (a := (1 / 2 : ℂ)) (by norm_num) 0 p
  rw [show (1 / 2 : ℂ) * p + 0 = -(m : ℂ) by simp only [p]; push_cast; ring] at h1
  have hG := (tendsto_Gamma_residue m).comp h1
  have hL0 := ((maassL0_props h).1 k).continuous.continuousAt (x := p)
  have hL1 := ((maassL1_props h).1 k).continuous.continuousAt (x := p)
  have hc0 : ContinuousAt (fun y ↦ Gamma ((y + 1) / 2) * Gamma (1 - y / 2)) p := by
    refine (continuousAt_Gamma_comp (by fun_prop) ?_).mul
      (continuousAt_Gamma_comp (by fun_prop) (ne_neg_nat_of_re_pos ?_))
    · have e : (p + 1) / 2 = ((2 * (-(m : ℤ)) + 1 : ℤ) : ℂ) / 2 := by
        simp only [p]; push_cast; ring
      rw [e]; exact half_odd_ne_neg_nat _
    · simp only [p]; simp <;> nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc1 : ContinuousAt (fun y ↦ Gamma ((1 - y) / 2)) p :=
    continuousAt_Gamma_comp (by fun_prop) (ne_neg_nat_of_re_pos (by
      simp only [p]; simp <;> nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  have hz : Tendsto (fun y ↦ y - p) (𝓝[≠] p) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun y : ℂ ↦ y - p).tendsto p).mono_left
      (nhdsWithin_le_nhds (s := {p}ᶜ))
    simpa using this
  have hT := ((hz.mul ((hc0.mul hL0).tendsto.mono_left nhdsWithin_le_nhds)).const_mul
      (I * (π : ℂ) ^ (-(1 / 2 : ℂ)) / π)).add
    ((hG.const_mul 2).mul ((hc1.mul hL1).tendsto.mono_left nhdsWithin_le_nhds) |>.const_mul
      ((π : ℂ) ^ (1 - (1 / 2 : ℂ)) / π))
  refine (hT.congr fun y ↦ ?_).trans (le_of_eq ?_)
  · simp only [Function.comp, Pi.mul_apply, maassG_half, maassC0_half, maassC1_half, p]
    push_cast; ring
  · congr 1
    simp only [Pi.mul_apply]
    rw [maassRes_even, pi_cpow_c1]
    have e : (1 - p) / 2 = (m : ℂ) + 1 / 2 := by simp only [p]; push_cast; ring
    simp only [e, mul_zero, zero_mul, zero_add]
    have := sqrt_pi_ne_zero
    have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp
    rfl

theorem tendsto_maassG_half_odd (h : MaassFE D (1 / 2) W) (k : ι) (m : ℕ) :
    Tendsto (fun y ↦ (y - -((2 * m + 1 : ℕ) : ℂ)) * maassG D (1 / 2) k y)
      (𝓝[≠] (-((2 * m + 1 : ℕ) : ℂ))) (𝓝 (maassRes D k (2 * m + 1))) := by
  set p : ℂ := -((2 * m + 1 : ℕ) : ℂ)
  have h1 := tendsto_affine_nhdsNE (a := (1 / 2 : ℂ)) (by norm_num) (1 / 2) p
  rw [show (1 / 2 : ℂ) * p + 1 / 2 = -(m : ℂ) by simp only [p]; push_cast; ring] at h1
  have hG := (tendsto_Gamma_residue m).comp h1
  have hL0 := ((maassL0_props h).1 k).continuous.continuousAt (x := p)
  have hL1 := ((maassL1_props h).1 k).continuous.continuousAt (x := p)
  have hc1 : ContinuousAt (fun y ↦ Gamma (y / 2) * Gamma ((1 - y) / 2)) p := by
    refine (continuousAt_Gamma_comp (by fun_prop) ?_).mul
      (continuousAt_Gamma_comp (by fun_prop) (ne_neg_nat_of_re_pos ?_))
    · have e : p / 2 = ((2 * (-(m : ℤ) - 1) + 1 : ℤ) : ℂ) / 2 := by
        simp only [p]; push_cast; ring
      rw [e]; exact half_odd_ne_neg_nat _
    · simp only [p]; simp <;> nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hc0 : ContinuousAt (fun y ↦ Gamma (1 - y / 2)) p :=
    continuousAt_Gamma_comp (by fun_prop) (ne_neg_nat_of_re_pos (by
      simp only [p]; simp <;> nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  have hz : Tendsto (fun y ↦ y - p) (𝓝[≠] p) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun y : ℂ ↦ y - p).tendsto p).mono_left
      (nhdsWithin_le_nhds (s := {p}ᶜ))
    simpa using this
  have hT := ((hG.const_mul 2).mul ((hc0.mul hL0).tendsto.mono_left nhdsWithin_le_nhds)
      |>.const_mul (I * (π : ℂ) ^ (-(1 / 2 : ℂ)) / π)).add
    ((hz.mul ((hc1.mul hL1).tendsto.mono_left nhdsWithin_le_nhds)).const_mul
      ((π : ℂ) ^ (1 - (1 / 2 : ℂ)) / π))
  refine (hT.congr fun y ↦ ?_).trans (le_of_eq ?_)
  · simp only [Function.comp, Pi.mul_apply, maassG_half, maassC0_half, maassC1_half, p]
    push_cast; ring
  · congr 1
    simp only [Pi.mul_apply]
    rw [maassRes_odd, mul_div_assoc I, pi_cpow_c0]
    have e : 1 - p / 2 = (m : ℂ) + 3 / 2 := by simp only [p]; push_cast; ring
    simp only [e, mul_zero, zero_mul, add_zero]
    have := sqrt_pi_ne_zero
    have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    simp only [p]; push_cast; ring_nf

/-- **Residues of `G`**: `(y + j) G(y) → R_j` as `y → −j`. -/
theorem tendsto_maassG_half_res (h : MaassFE D (1 / 2) W) (k : ι) (j : ℕ) :
    Tendsto (fun y ↦ (y - -(j : ℂ)) * maassG D (1 / 2) k y) (𝓝[≠] (-(j : ℂ)))
      (𝓝 (maassRes D k j)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · exact tendsto_maassG_half_even h k m
  · exact tendsto_maassG_half_odd h k m

end Res

/-! ### Shifting the line of integration -/

section Expansion

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {W : Matrix ι ι ℂ}

/-- On a vertical line `Re ρ = c`, `c ∉ ℤ`, `G` is continuous and `O(e^{−θ|Im ρ|})`, `θ < π`. -/
theorem maassG_half_line (h : MaassFE D (1 / 2) W) {c : ℝ} (hc : ∀ n : ℤ, c ≠ n)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π) :
    (∀ k, Continuous fun τ : ℝ ↦ maassG D (1 / 2) k (c + τ * I)) ∧
    ∃ K : ℝ, ∀ k (τ : ℝ), ‖maassG D (1 / 2) k (c + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|)) := by
  have hnz : ∀ τ : ℝ, ∀ n : ℤ, (c : ℂ) + τ * I ≠ n := fun τ n he ↦ by
    have := congrArg Complex.re he; simp at this; exact hc n this
  have hcont : ∀ k, Continuous fun τ : ℝ ↦ maassG D (1 / 2) k (c + τ * I) := fun k ↦
    continuous_line fun τ ↦ differentiableAt_maassG_half h k (hnz τ)
  obtain ⟨K₁, hK₁⟩ := norm_maassG_half_far h c c hθ0 hθ
  choose B hB using fun k ↦ (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcont k).continuousOn
  refine ⟨hcont, max |K₁| ((∑ k, |B k|) * Real.exp θ), fun k τ ↦ ?_⟩
  rcases le_or_gt 1 |τ| with hτ | hτ
  · have := hK₁ k (c + τ * I) (by simp) (by simp) (by simpa using hτ)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at this
    exact this.trans (by gcongr; exact (le_abs_self _).trans (le_max_left _ _))
  · have hb : ‖maassG D (1 / 2) k (c + τ * I)‖ ≤ ∑ k, |B k| :=
      (hB k τ ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (B j))
          (Finset.mem_univ k)))
    have he : 1 ≤ Real.exp θ * Real.exp (-(θ * |τ|)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [abs_nonneg τ])
    have hS : 0 ≤ ∑ k, |B k| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    calc _ ≤ ∑ k, |B k| := hb
      _ ≤ (∑ k, |B k|) * (Real.exp θ * Real.exp (-(θ * |τ|))) := le_mul_of_one_le_right hS he
      _ = (∑ k, |B k|) * Real.exp θ * Real.exp (-(θ * |τ|)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

lemma not_int_of_mem_unit {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : ∀ n : ℤ, c ≠ n := fun n hn ↦ by
  rw [hn] at h0 h1
  have : (0 : ℤ) < n := by exact_mod_cast h0
  have : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- **The period function is the line integral on every sector** `|arg z| < θ < π`: if `Φ` is
holomorphic on `ℂ ∖ (−∞, 0]` and equals `Ψ⁺` above the axis, then
`Φ(z) = (1/2π) ∫ G(c + iτ) z^{−(c+iτ)} dτ` for every `0 < c < 1`. -/
theorem maass_period_eq_lineInt (h : MaassFE D (1 / 2) W) (hW : W * W = 1)
    {Φ : ι → ℂ → ℂ} (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (hΦ : ∀ k z, 0 < z.im → Φ k z = maassPsiPlus D (1 / 2) W k z)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {θ : ℝ} (hθ : θ < π) (k : ι) :
    EqOn (Φ k) (fun z ↦ 1 / (2 * π) * lineInt (maassG D (1 / 2) k) c z) (sectorSet (-θ) θ) := by
  set θ₁ := max θ (3 * π / 4)
  have hθ₁ : θ₁ < π := max_lt hθ (by linarith [Real.pi_pos])
  have hθ₁0 : 3 * π / 4 ≤ θ₁ := le_max_right _ _
  have hsub : sectorSet (-θ) θ ⊆ sectorSet (-θ₁) θ₁ := fun z hz ↦
    ⟨hz.1, by linarith [hz.2.1, le_max_left θ (3 * π / 4)],
      by linarith [hz.2.2, le_max_left θ (3 * π / 4)]⟩
  refine EqOn.mono hsub ?_
  obtain ⟨hcont, K, hK⟩ := maassG_half_line h (not_int_of_mem_unit hc0 hc1)
    (θ := (θ₁ + π) / 2) (by linarith [Real.pi_pos]) (by linarith)
  refine eqOn_of_seq (isOpen_sectorSet hθ₁.le) (isPreconnected_sectorSet (by linarith) hθ₁.le)
    ((hΦd k).mono (sectorSet_subset_slitPlane hθ₁.le))
    ((differentiableOn_lineInt hc0 (hcont k) (hK k) (by linarith) hθ₁.le).const_mul _)
    (z₀ := I) ⟨I_ne_zero, by rw [arg_I]; linarith [Real.pi_pos],
      by rw [arg_I]; linarith [Real.pi_pos]⟩ (v := I / 2) (div_ne_zero I_ne_zero two_ne_zero)
    fun n ↦ ?_
  rw [hΦ k _ (im_pos_of_mem_maassSector (mem_maassSector_seq n)),
    maassPsiPlus_eq_Gint h hW k hc0 (by norm_num; linarith) (mem_maassSector_seq n)]
  rfl

/-- A point of the closed strip `−j − 1/2 ≤ Re y ≤ −j + 1/2` other than `−j` is not an
integer. -/
lemma not_int_of_strip {j : ℕ} {y : ℂ} (h1 : -(j : ℝ) - 1 / 2 ≤ y.re) (h2 : y.re ≤ -(j : ℝ) + 1 / 2)
    (hne : y ≠ -(j : ℂ)) : ∀ n : ℤ, y ≠ n := fun n he ↦ by
  rw [he] at h1 h2
  simp only [intCast_re] at h1 h2
  have a1 : -(j : ℤ) - 1 < n := by
    have : (-(j : ℝ) - 1 : ℝ) < n := by linarith
    exact_mod_cast this
  have a2 : n < -(j : ℤ) + 1 := by
    have : (n : ℝ) < -(j : ℝ) + 1 := by linarith
    exact_mod_cast this
  have : n = -(j : ℤ) := by omega
  apply hne; rw [he, this]; push_cast; ring

/-- **One step of the shift**: moving the line from `Re ρ = 1/2 − j` to `1/2 − j − 1` past the
pole at `−j` changes the line integral by `2π R_j w^j`. -/
theorem lineInt_maassG_half_sub (h : MaassFE D (1 / 2) W) (k : ι) (j : ℕ) {w : ℂ} (hw : w ≠ 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π) (harg : |arg w| < θ) :
    lineInt (maassG D (1 / 2) k) (1 / 2 - j) w -
      lineInt (maassG D (1 / 2) k) (1 / 2 - j - 1) w = 2 * π * (maassRes D k j * w ^ j) := by
  set f : ℂ → ℂ := fun ρ ↦ maassG D (1 / 2) k ρ * w ^ (-ρ)
  set g : ℂ := ((1 / 2 - j : ℝ) : ℂ)
  have hp : g + ((0 : ℝ) : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * (-1) = -(j : ℂ) := by
    simp only [g]; push_cast; ring
  have hfd : ∀ y : ℂ, (∀ n : ℤ, y ≠ n) → DifferentiableAt ℂ f y := fun y hy ↦
    (differentiableAt_maassG_half h k hy).mul ((differentiableAt_id.neg).const_cpow (Or.inl hw))
  have hpt : ∀ r t : ℝ, g + r * I + t * (-1) = ((1 / 2 - j - t : ℝ) : ℂ) + r * I := by
    intro r t; simp only [g]; push_cast; ring
  obtain ⟨K, hK⟩ := norm_maassG_half_far h (1 / 2 - j - 1) (1 / 2 - j) hθ0 hθ
  have hK0 : 0 ≤ K := by
    have := hK k ((1 / 2 - j : ℝ) + I) (by simp) (by simp) (by simp)
    exact nonneg_of_mul_nonneg_left (this.trans' (norm_nonneg _)) (Real.exp_pos _)
  have key := integral_line_sub_strip_exp (f := f) (g := g) (e := I) (w := -1)
    (c := maassRes D k j * w ^ j) (T := 1) (rp := 0) (tp := 1 / 2) (R₀ := 1)
    (C := K * (‖w‖ ^ (-(1 / 2 - j - 1 : ℝ)) + ‖w‖ ^ (-(1 / 2 - j : ℝ))))
    (κ := θ - |arg w|) (by simp) (by norm_num) (by norm_num) (sub_pos.2 harg) ?_ ?_ ?_ ?_
  · obtain ⟨-, -, hkey⟩ := key
    have e2 : ∀ r : ℝ, g + ((1 : ℝ) : ℂ) * (-1) + r * I = ((1 / 2 - j - 1 : ℝ) : ℂ) + r * I := by
      intro r; simp only [g]; push_cast; ring
    simp_rw [e2, integral_mul_const] at hkey
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have : (lineInt (maassG D (1 / 2) k) (1 / 2 - j) w -
        lineInt (maassG D (1 / 2) k) (1 / 2 - j - 1) w) * I =
        2 * π * (maassRes D k j * w ^ j) * I := by
      rw [sub_mul]; simp only [lineInt, f, g] at hkey ⊢
      push_cast at hkey ⊢
      rw [hkey]; ring
    exact mul_right_cancel₀ hI this
  · intro r t ht hne
    rw [hpt] at hne ⊢
    rw [hp] at hne
    refine hfd _ (not_int_of_strip (j := j) ?_ ?_ hne) <;> simp <;> linarith [ht.1, ht.2]
  · rw [hp]
    have hball : ∀ᶠ y in 𝓝 (-(j : ℂ)), y ∈ Metric.ball (-(j : ℂ)) (1 / 2) :=
      Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
    refine hfd y (not_int_of_strip (j := j) ?_ ?_ hne)
    · have := (abs_re_le_norm (y - -(j : ℂ))).trans (le_of_lt (by
        rw [← dist_eq_norm]; exact hy))
      simp at this; linarith [abs_le.1 this]
    · have := (abs_re_le_norm (y - -(j : ℂ))).trans (le_of_lt (by
        rw [← dist_eq_norm]; exact hy))
      simp at this; linarith [abs_le.1 this]
  · rw [hp]
    have hc : ContinuousAt (fun y : ℂ ↦ w ^ (-y)) (-(j : ℂ)) :=
      ((differentiableAt_id.neg).const_cpow (Or.inl hw)).continuousAt
    have := (tendsto_maassG_half_res h k j).mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [neg_neg, cpow_natCast] at this
    refine this.congr fun y ↦ ?_
    simp only [f]; ring
  · intro r hr t ht
    rw [hpt]
    have hx : (1 / 2 - j - t : ℝ) ∈ Set.uIcc (1 / 2 - j - 1 : ℝ) (1 / 2 - j) := by
      rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith [ht.1, ht.2]
    have hGb := hK k (((1 / 2 - j - t : ℝ) : ℂ) + r * I) (by simp; linarith [ht.2])
      (by simp; linarith [ht.1]) (by simpa using hr)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hGb
    simp only [f]
    rw [norm_mul]
    calc ‖maassG D (1 / 2) k (((1 / 2 - j - t : ℝ) : ℂ) + r * I)‖ *
          ‖w ^ (-(((1 / 2 - j - t : ℝ) : ℂ) + r * I))‖
        ≤ (K * Real.exp (-(θ * |r|))) * ((‖w‖ ^ (-(1 / 2 - j - 1 : ℝ)) +
            ‖w‖ ^ (-(1 / 2 - j : ℝ))) * Real.exp (|arg w| * |r|)) := by
          refine mul_le_mul hGb ((norm_cpow_line_le hw _ r).trans ?_) (norm_nonneg _)
            (by positivity)
          gcongr
          exact rpow_neg_le_add (norm_pos_iff.2 hw) hx
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

/-- **The shifted representation**: `Φ(z) = Σ_{j<N} R_j z^j + (1/2π)∫_{Re ρ = 1/2 − N}`. -/
theorem lineInt_maassG_half_expand (h : MaassFE D (1 / 2) W) (k : ι) (N : ℕ) {w : ℂ}
    (hw : w ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π) (harg : |arg w| < θ) :
    1 / (2 * π) * lineInt (maassG D (1 / 2) k) (1 / 2) w =
      ∑ j ∈ Finset.range N, maassRes D k j * w ^ j +
        1 / (2 * π) * lineInt (maassG D (1 / 2) k) (1 / 2 - N) w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ]
    have := lineInt_maassG_half_sub h k N hw hθ0 hθ harg
    have e : (1 / 2 - ((N + 1 : ℕ) : ℝ)) = 1 / 2 - N - 1 := by push_cast; ring
    rw [e]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [show lineInt (maassG D (1 / 2) k) (1 / 2 - N) w = 2 * π * (maassRes D k N * w ^ N) +
      lineInt (maassG D (1 / 2) k) (1 / 2 - N - 1) w by linear_combination this]
    field_simp
    ring

lemma sector_params {δ : ℝ} (hδ : 0 < δ) :
    0 < max (π - δ / 2) (π / 2) ∧ max (π - δ / 2) (π / 2) < π ∧
      π - δ < max (π - δ / 2) (π / 2) :=
  ⟨lt_of_lt_of_le (by positivity) (le_max_right _ _),
    max_lt (by linarith) (by linarith [Real.pi_pos]),
    lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩

lemma mem_sectorSet_of_abs_arg {θ : ℝ} {z : ℂ} (hz : z ≠ 0) (h : |arg z| < θ) :
    z ∈ sectorSet (-θ) θ :=
  ⟨hz, by linarith [neg_abs_le (arg z)], by linarith [le_abs_self (arg z)]⟩

variable {Φ : ι → ℂ → ℂ}

/-- **Bound on sectors**: `Ψ(z) = O(|z|^{−C})` on `|arg z| ≤ π − δ` for every `0 < C < 1`. -/
theorem maass_period_bound_sector (h : MaassFE D (1 / 2) W) (hW : W * W = 1)
    (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (hΦ : ∀ k z, 0 < z.im → Φ k z = maassPsiPlus D (1 / 2) W k z) {δ : ℝ} (hδ : 0 < δ)
    {C : ℝ} (hC0 : 0 < C) (hC1 : C < 1) :
    ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖Φ k z‖ ≤ M * ‖z‖ ^ (-C) := by
  obtain ⟨hθ0, hθ, hδθ⟩ := sector_params hδ
  set θ := max (π - δ / 2) (π / 2)
  obtain ⟨-, K, hK⟩ := maassG_half_line h (not_int_of_mem_unit hC0 hC1)
    (θ := (θ + π) / 2) (by linarith) (by linarith)
  refine ⟨1 / (2 * π) * (|K| * (2 / ((θ + π) / 2 - θ))), fun k z hz harg ↦ ?_⟩
  have hargθ : |arg z| < θ := lt_of_le_of_lt harg hδθ
  rw [maass_period_eq_lineInt h hW hΦd hΦ hC0 hC1 hθ k (mem_sectorSet_of_abs_arg hz hargθ)]
  have hK' : ∀ τ : ℝ, _ ≤ |K| * Real.exp (-((θ + π) / 2 * |τ|)) := fun τ ↦
    (hK k τ).trans (by gcongr; exact le_abs_self K)
  have hb := norm_lineInt_le hz hK' (show |arg z| < (θ + π) / 2 by linarith)
  have hpos : 0 < (θ + π) / 2 - θ := by linarith
  have h2 : 2 / ((θ + π) / 2 - |arg z|) ≤ 2 / ((θ + π) / 2 - θ) := by
    gcongr
  rw [norm_mul]
  calc ‖(1 : ℂ) / (2 * π)‖ * ‖lineInt (maassG D (1 / 2) k) C z‖
      ≤ 1 / (2 * π) * (|K| * (2 / ((θ + π) / 2 - |arg z|)) * ‖z‖ ^ (-C)) := by
        gcongr
        simp [abs_of_pos Real.pi_pos]
    _ ≤ 1 / (2 * π) * (|K| * (2 / ((θ + π) / 2 - θ)) * ‖z‖ ^ (-C)) := by gcongr
    _ = _ := by ring

lemma not_int_half_sub (N : ℕ) : ∀ n : ℤ, (1 / 2 - N : ℝ) ≠ n := fun n hn ↦ by
  have h1 : (1 : ℝ) = 2 * (n + N) := by linarith
  have h2 : (1 : ℤ) = 2 * (n + N) := by exact_mod_cast h1
  omega

/-- **The asymptotic expansion of the period function at `0`**: for every `N` and `δ > 0`,
`Ψ(z) = Σ_{j<N} R_j z^j + O(|z|^N)` for `z → 0` in `|arg z| ≤ π − δ` (`R_j = maassRes`). -/
theorem maass_period_expansion (h : MaassFE D (1 / 2) W) (hW : W * W = 1)
    (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (hΦ : ∀ k z, 0 < z.im → Φ k z = maassPsiPlus D (1 / 2) W k z) {δ : ℝ} (hδ : 0 < δ)
    (N : ℕ) :
    ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Φ k z - ∑ j ∈ Finset.range N, maassRes D k j * z ^ j‖ ≤ M * ‖z‖ ^ N := by
  obtain ⟨hθ0, hθ, hδθ⟩ := sector_params hδ
  set θ := max (π - δ / 2) (π / 2)
  obtain ⟨-, K, hK⟩ := maassG_half_line h (not_int_half_sub (N + 1))
    (θ := (θ + π) / 2) (by linarith) (by linarith)
  refine ⟨∑ k, ‖maassRes D k N‖ + 1 / (2 * π) * (|K| * (2 / ((θ + π) / 2 - θ))),
    fun k z hz harg hz1 ↦ ?_⟩
  have hargθ : |arg z| < θ := lt_of_le_of_lt harg hδθ
  rw [maass_period_eq_lineInt h hW hΦd hΦ (c := 1 / 2) (by norm_num) (by norm_num) hθ k
    (mem_sectorSet_of_abs_arg hz hargθ)]
  simp only
  rw [lineInt_maassG_half_expand h k (N + 1) hz hθ0 hθ hargθ, Finset.sum_range_succ,
    add_assoc, add_sub_cancel_left]
  have hK' : ∀ τ : ℝ, _ ≤ |K| * Real.exp (-((θ + π) / 2 * |τ|)) := fun τ ↦
    (hK k τ).trans (by gcongr; exact le_abs_self K)
  have hb := norm_lineInt_le hz hK' (show |arg z| < (θ + π) / 2 by linarith)
  have hpos : 0 < (θ + π) / 2 - θ := by linarith
  have h2 : 2 / ((θ + π) / 2 - |arg z|) ≤ 2 / ((θ + π) / 2 - θ) := by
    gcongr
  have h3 : ‖z‖ ^ (-(1 / 2 - ((N + 1 : ℕ) : ℝ))) ≤ ‖z‖ ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hz) hz1 (by push_cast; linarith)
  have hR : ‖maassRes D k N‖ ≤ ∑ k, ‖maassRes D k N‖ :=
    Finset.single_le_sum (f := fun k ↦ ‖maassRes D k N‖) (fun j _ ↦ norm_nonneg _)
      (Finset.mem_univ k)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right hR (by positivity)) ?_
  calc ‖(1 : ℂ) / (2 * π)‖ * ‖lineInt (maassG D (1 / 2) k) (1 / 2 - ((N + 1 : ℕ) : ℝ)) z‖
      ≤ 1 / (2 * π) * (|K| * (2 / ((θ + π) / 2 - |arg z|)) *
          ‖z‖ ^ (-(1 / 2 - ((N + 1 : ℕ) : ℝ)))) := by
        gcongr
        simp [abs_of_pos Real.pi_pos]
    _ ≤ 1 / (2 * π) * (|K| * (2 / ((θ + π) / 2 - θ)) * ‖z‖ ^ N) := by gcongr
    _ = _ := by ring

omit [Fintype ι] [Countable J] [DecidableEq ι] in
lemma maassRes_zero (k : ι) : maassRes D k 0 = 2 * maassL1 D (1 / 2) k 0 := by
  have := maassRes_even D k 0
  simp only [mul_zero, CharP.cast_eq_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, neg_zero] at this
  rw [this, Complex.Gamma_one_half_eq, pi_cpow_half]
  have := sqrt_pi_ne_zero
  field_simp

/-- **The value at `0`**: `Ψ(z) = 2L₁(0) + O(|z|^c)` for `z → 0` in `|arg z| ≤ π − δ`,
every `c ≤ 1`. -/
theorem maass_period_at_zero (h : MaassFE D (1 / 2) W) (hW : W * W = 1)
    (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (hΦ : ∀ k z, 0 < z.im → Φ k z = maassPsiPlus D (1 / 2) W k z) {δ : ℝ} (hδ : 0 < δ)
    {c : ℝ} (hc1 : c ≤ 1) :
    ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Φ k z - 2 * maassL1 D (1 / 2) k 0‖ ≤ M * ‖z‖ ^ c := by
  obtain ⟨M, hM⟩ := maass_period_expansion h hW hΦd hΦ hδ 1
  refine ⟨|M|, fun k z hz harg hz1 ↦ ?_⟩
  have := hM k z hz harg hz1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, maassRes_zero] at this
  refine this.trans ?_
  have h3 : ‖z‖ ^ (1 : ℕ) ≤ ‖z‖ ^ c := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 hz) hz1 (by simpa using hc1)
  calc M * ‖z‖ ^ (1 : ℕ) ≤ |M| * ‖z‖ ^ (1 : ℕ) := by gcongr; exact le_abs_self M
    _ ≤ |M| * ‖z‖ ^ c := by gcongr

end Expansion

end QSeries.Analytic
