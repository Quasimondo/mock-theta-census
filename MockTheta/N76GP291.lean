module

public import MockTheta.N76GP291a
public import QSeries.Analytic.SectorStripPL
public import QSeries.Analytic.RaySectorExp
public import QSeries.Analytic.LineStripExp
public import QSeries.Analytic.LineStrip
import Mathlib.Tactic

/-!
# v227 Lemma P291: from `H` to `ℒ′`

Setting: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`, `e = e^{iφ}`; `𝔑 = n76_N τ`,
`H = {x + i·Re τ/2}`, `ℒ′ = {7π/6 + λe}` (in the variable `u`, `û = u + π/2`), `P` their crossing
point (`n76_gc_P`).

The quotient `n76_N` is undefined (`0` in Lean) at the zeros of `(z; Q)_∞`; part (a) of Lemma P289
(not formalised) says that they are removable to the left of `L₁`. It enters as the hypothesis:
`F` is holomorphic on `{A(û) < 2π}` (`A = n52_rot_A φ`) and `F = 𝔑` wherever `(z; Q)_∞ ≠ 0`.

* On `S_φ`, `F` is the product of Lemma P289 (b) (`n76_gc_G`) by the identity theorem
  (`n76_gc_FG`), so on the lower half of `ℒ′` Lemmas P289 (c) and P290 (d) give
  `‖F‖ ≤ K·e^{−0.1|λ|/ρ}` (`n76_gc_Lbound`).
* `‖F(u)‖ ≤ A·e^{B(1+‖u‖)²}` on `A(û) ≤ 5π/3` (`n76_gc_Fgrowth`): `n76_gc_growth` away from
  `𝖦`, the maximum principle on discs around the points of `𝖦` (whose spacing is at least
  `min(2π, 2ρ cos φ)`).
* Phragmén–Lindelöf (`QSeries.Analytic.sector_phragmen`, order `2 < π/φ`) for
  `F(u)·exp(κ(P − u)e^{−iφ/2})` on `Σ₂ = P − ℝ₊ − ℝ₊e` gives `‖F‖ ≤ C·e^{−κ(a+c)}` there
  (`n76_gc_S2`).
* The two sectors are crossed with `QSeries.Analytic.ray_rotate_of_sector_bound_exp`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-- The product of Lemma P289 (b): `e^{iu/2}(1 − z)^{−1/2}𝔅_φ(û)e^{Ψ(u)/τ}`, `τ = ρe^{iφ}`. -/
def n76_gc_G (ρ φ : ℝ) (u : ℂ) : ℂ :=
  cexp (I * u / 2) * n76_sq (u + π / 2) * n48_fB (ρ * cexp (φ * I)) φ (u + π / 2) *
    cexp (n69_f_Psi u / (ρ * cexp (φ * I)))

lemma n76_gc_A_xy {φ : ℝ} (hs : 0 < Real.sin φ) (x y : ℝ) :
    n52_rot_A φ ((x : ℂ) + y * cexp (φ * I)) = x := by
  rw [n52_rot_A, n76_gc_xy_re, n76_gc_xy_im]; field_simp; ring

lemma n76_gc_zQ_pos {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) {u : ℂ} (hu : 0 < u.im) :
    qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  have hQ : ‖cexp (-2 * τ)‖ < 1 := n76_norm_Q hτr
  refine qPochhammerInf_ne_zero _ hQ fun i h ↦ ?_
  have h1 := congrArg norm h
  rw [norm_mul, norm_pow, n76_gc_norm_z, norm_one] at h1
  have h2 : Real.exp (-u.im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h3 : ‖cexp (-2 * τ)‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hQ.le
  nlinarith [Real.exp_pos (-u.im), pow_nonneg (norm_nonneg (cexp (-2 * τ))) i]

/-! ### The lower half of `ℒ′` -/

lemma n76_gc_min_ge (l : ℝ) : |l| - 1 / 4 ≤ min (l ^ 2) |l| := by
  rcases le_total (l ^ 2) |l| with h | h
  · rw [min_eq_left h, ← sq_abs]; nlinarith [sq_nonneg (|l| - 1 / 2)]
  · rw [min_eq_right h]; linarith

/-- **`ℒ′`**: `‖G(7π/6 + λe)‖ ≤ K·e^{−0.1|λ|/ρ}` (Lemmas P289 (c), P290 (d)). -/
theorem n76_gc_Lbound {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℝ,
      ‖n76_gc_G ρ φ (7 * π / 6 + l * cexp (φ * I))‖ ≤ K * Real.exp (-(0.1 / ρ * |l|)) := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  set ℓ₀ := π / 3 * Real.sin φ
  have hℓ₀ : 0 < ℓ₀ := by positivity
  set Cl := n76_Cl ℓ₀
  set R₀ := (cexp (-(φ * I)) * n69_f_Psi (7 * π / 6)).re
  have hCl : 0 ≤ Cl := by
    have := (n76_P289c hρ hρ2 hφ0 hφ2 hℓ₀ le_rfl 0).2
    exact (norm_nonneg _).trans this
  refine ⟨Cl * (1 + Cl * ρ) * Real.exp ((R₀ + 0.025) / ρ), by positivity, fun l ↦ ?_⟩
  obtain ⟨hB, hA⟩ := n76_P289c hρ hρ2 hφ0 hφ2 hℓ₀ le_rfl l
  have hh := (n69_f_P290 hφ1 hφ2.le).2.2.2 l
  set w := 5 * π / 3 + l * cexp (φ * I)
  have e1 : (7 * π / 6 + l * cexp (φ * I) : ℂ) + π / 2 = w := by simp only [w]; ring
  have e2 : I * (7 * π / 6 + l * cexp (φ * I) : ℂ) / 2 = I * (w - π / 2) / 2 := by
    simp only [w]; ring
  rw [n76_gc_G, e1, e2]
  have hBn : ‖n48_fB (ρ * cexp (φ * I)) φ w‖ ≤ 1 + Cl * ρ := by
    have := norm_sub_norm_le (n48_fB (ρ * cexp (φ * I)) φ w) 1
    rw [norm_one] at this; linarith
  have hE : ‖cexp (n69_f_Psi (7 * π / 6 + l * cexp (φ * I)) / (ρ * cexp (φ * I)))‖ ≤
      Real.exp ((R₀ + 0.025) / ρ) * Real.exp (-(0.1 / ρ * |l|)) := by
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e3 : n69_f_Psi (7 * π / 6 + l * cexp (φ * I)) / (ρ * cexp (φ * I)) =
        ((1 / ρ : ℝ) : ℂ) * (cexp (-(φ * I)) * n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) := by
      rw [Complex.exp_neg]; push_cast; field_simp
    have e4 : (cexp (-(φ * I)) * n69_f_Psi (7 * π / 6 + l * cexp (φ * I))).re =
        R₀ - n69_f_h φ l := by
      rw [n69_f_h, mul_sub, sub_re]; ring
    rw [e3, re_ofReal_mul, e4]
    have := n76_gc_min_ge l
    have h5 : 0.1 * |l| - 0.025 ≤ n69_f_h φ l := by linarith
    rw [show 1 / ρ * (R₀ - n69_f_h φ l) = (R₀ - n69_f_h φ l) / ρ by ring,
      show (R₀ + 0.025) / ρ + -(0.1 / ρ * |l|) = (R₀ + 0.025 - 0.1 * |l|) / ρ by ring]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  calc ‖cexp (I * (w - π / 2) / 2) * n76_sq w * n48_fB (ρ * cexp (φ * I)) φ w *
        cexp (n69_f_Psi (7 * π / 6 + l * cexp (φ * I)) / (ρ * cexp (φ * I)))‖
      = ‖cexp (I * (w - π / 2) / 2) * n76_sq w‖ * ‖n48_fB (ρ * cexp (φ * I)) φ w‖ *
        ‖cexp (n69_f_Psi (7 * π / 6 + l * cexp (φ * I)) / (ρ * cexp (φ * I)))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ Cl * (1 + Cl * ρ) * (Real.exp ((R₀ + 0.025) / ρ) * Real.exp (-(0.1 / ρ * |l|))) := by
        gcongr
    _ = _ := by ring

/-! ### `F = G` on the strip -/

/-- The identity theorem: the continuation `F` is the product `G` of Lemma P289 (b) on `S_φ`. -/
theorem n76_gc_FG {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ2 : φ < π / 2) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π})
    (hFN : ∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 → F u = n76_N τ u) :
    ∀ u : ℂ, u + π / 2 ∈ n76_Sphi φ → F u = n76_gc_G ρ φ u := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have h289 := n76_P289b hρ hφ0 hφ2
  set S : Set ℂ := (fun u : ℂ ↦ u + π / 2) ⁻¹' n76_Sphi φ
  have hSo : IsOpen S := n76_S_open_convex.1.preimage (by fun_prop)
  have hSc : Convex ℝ S := n76_S_open_convex.2.translate_preimage_left _
  have hGd : DifferentiableOn ℂ (n76_gc_G ρ φ) S := fun u hu ↦ by
    have hu' : u + π / 2 ∈ n76_Sphi φ := hu
    have hnh := n76_S_open_convex.1.mem_nhds hu'
    have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ n76_sq (v + π / 2)) u :=
      (n76_sq_diff.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
    have h2 : DifferentiableAt ℂ (fun v : ℂ ↦ n48_fB (ρ * cexp (φ * I)) φ (v + π / 2)) u :=
      ((n76_B_diff hρ hs).differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u
        (by fun_prop)
    have h3 : DifferentiableAt ℂ n69_f_Psi u :=
      (h289.2.2.2.2.2.2.2.2 u hu').1.differentiableAt
    unfold n76_gc_G
    exact (((by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ cexp (I * v / 2)) u).mul h1).mul
      h2 |>.mul (h3.div_const _).cexp).differentiableWithinAt
  have hFd : DifferentiableOn ℂ F S := hF.mono fun u hu ↦ by
    have : u + π / 2 ∈ n76_Sphi φ := hu
    exact this.2
  set u₀ : ℂ := (7 * π / 6 : ℝ) + (1 : ℝ) * cexp (φ * I)
  have hu₀ : u₀ + π / 2 = ((5 * π / 3 : ℝ) : ℂ) + (1 : ℝ) * cexp (φ * I) := by
    simp only [u₀]; push_cast; ring
  have hu₀S : u₀ ∈ S := by
    change u₀ + π / 2 ∈ n76_Sphi φ
    rw [hu₀]
    refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs] <;> linarith
  have hu₀im : 0 < u₀.im := by
    simp only [u₀]; rw [n76_gc_xy_im]; linarith
  have hev : F =ᶠ[𝓝 u₀] n76_gc_G ρ φ := by
    have hU : S ∩ {u : ℂ | 0 < u.im} ∈ 𝓝 u₀ :=
      (hSo.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hu₀S, hu₀im⟩
    filter_upwards [hU] with u hu
    have hz := n76_gc_zQ_pos hρ hc hτ hu.2
    rw [hFN u hz]
    subst hτ
    exact h289.2.2.2.2.2.2.2.1 u hu.1 hz
  have := (hFd.analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq
    (hGd.analyticOnNhd hSo) hSc.isPreconnected hu₀S hev
  exact fun u hu ↦ this hu

/-! ### Growth of `F` -/

/-- The points of `𝖦 = {2πk − 2jτi}` are at least `min(2π, 2ρ cos φ)` apart. -/
lemma n76_gc_lattice {ρ φ : ℝ} {τ : ℂ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ)
    (hτ : τ = ρ * cexp (φ * I)) (k k' : ℤ) (j j' : ℕ) (hne : ¬(k' = k ∧ j' = j)) :
    min (2 * π) (2 * (ρ * Real.cos φ)) ≤
      ‖(2 * π * k - 2 * j * τ * I) - (2 * π * k' - 2 * j' * τ * I)‖ := by
  have hpi := Real.pi_pos
  by_cases hj : j' = j
  · subst hj
    have hk : k ≠ k' := fun h ↦ hne ⟨h.symm, rfl⟩
    have e : (2 * π * k - 2 * j' * τ * I) - (2 * π * k' - 2 * j' * τ * I) =
        ((2 * π * ((k - k' : ℤ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
    have := min_le_left (2 * π) (2 * (ρ * Real.cos φ))
    nlinarith
  · have him : ((2 * π * k - 2 * j * τ * I) - (2 * π * k' - 2 * j' * τ * I)).im =
        -(2 * ((j : ℝ) - j') * (ρ * Real.cos φ)) := by
      simp [n76_gc_tau_re hτ]; ring
    refine (min_le_right _ _).trans (le_trans ?_ (abs_im_le_norm _))
    rw [him, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ * Real.cos φ),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - j'| := by
      have : (j : ℤ) ≠ j' := fun h ↦ hj (by exact_mod_cast h.symm)
      have h2 := Int.one_le_abs (sub_ne_zero.2 this)
      have h3 : ((|(j : ℤ) - j'| : ℤ) : ℝ) = |(j : ℝ) - j'| := by push_cast; ring
      rw [← h3]; exact_mod_cast h2
    have : 0 < ρ * Real.cos φ := by positivity
    nlinarith

lemma n76_gc_A_add (φ : ℝ) (a b : ℂ) : n52_rot_A φ (a + b) = n52_rot_A φ a + n52_rot_A φ b := by
  simp only [n52_rot_A, add_re, add_im]; ring

lemma n76_gc_A_abs {φ : ℝ} (hs : 0 < Real.sin φ) (w : ℂ) :
    |n52_rot_A φ w| ≤ 2 * ‖w‖ / Real.sin φ := by
  rw [n52_rot_A]
  have h1 := abs_re_le_norm w
  have h2 := abs_im_le_norm w
  have hs1 := Real.sin_le_one φ
  have hc1 := Real.abs_cos_le_one φ
  have e : |w.im * Real.cos φ / Real.sin φ| ≤ ‖w‖ / Real.sin φ := by
    rw [abs_div, abs_mul, abs_of_pos hs]
    gcongr
    nlinarith [abs_nonneg w.im, abs_nonneg (Real.cos φ)]
  have e2 : ‖w‖ ≤ ‖w‖ / Real.sin φ := by
    rw [le_div_iff₀ hs]; nlinarith [norm_nonneg w]
  calc |w.re - w.im * Real.cos φ / Real.sin φ|
      ≤ |w.re| + |w.im * Real.cos φ / Real.sin φ| := abs_sub _ _
    _ ≤ ‖w‖ / Real.sin φ + ‖w‖ / Real.sin φ := by linarith
    _ = _ := by ring

/-- **Growth of `F`**: `‖F(u)‖ ≤ A·e^{B(1+‖u‖)²}` where `A(û) ≤ 5π/3`. -/
theorem n76_gc_Fgrowth {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hs : 0 < Real.sin φ)
    {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π})
    (hFN : ∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 → F u = n76_N τ u) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : ℂ, n52_rot_A φ (u + π / 2) ≤ 5 * π / 3 →
      ‖F u‖ ≤ A * Real.exp (B * (1 + ‖u‖) ^ 2) := by
  have hpi := Real.pi_pos
  set δ := min (1 / 2) (min (Real.sin φ / 20) (ρ * Real.cos φ / 2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ Real.sin φ / 20 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ρ * Real.cos φ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hs1 := Real.sin_le_one φ
  obtain ⟨A, B, hA, hB, hG⟩ := n76_gc_growth hρ hc hτ hδ
  refine ⟨A, 4 * B, hA, by positivity, fun u hu ↦ ?_⟩
  have hmono : ∀ v : ℂ, ‖v‖ ≤ ‖u‖ + 3 * δ →
      A * Real.exp (B * (1 + ‖v‖) ^ 2) ≤ A * Real.exp (4 * B * (1 + ‖u‖) ^ 2) := fun v hv ↦ by
    gcongr A * Real.exp ?_
    have h1 : 1 + ‖v‖ ≤ 2 * (1 + ‖u‖) := by nlinarith [norm_nonneg u]
    have h2 : (1 + ‖v‖) ^ 2 ≤ (2 * (1 + ‖u‖)) ^ 2 := by gcongr
    nlinarith
  by_cases hfar : ∀ k : ℤ, ∀ j : ℕ, δ ≤ ‖u + π / 2 - (2 * π * k - 2 * j * τ * I)‖
  · obtain ⟨hz, hb⟩ := hG u hfar
    rw [hFN u hz]
    exact hb.trans (hmono u (by linarith))
  push Not at hfar
  obtain ⟨k, j, hkj⟩ := hfar
  set g : ℂ := 2 * π * k - 2 * j * τ * I
  set c : ℂ := g - π / 2
  have huc : ‖u - c‖ < δ := by
    rw [show u - c = u + π / 2 - g by simp only [c]; ring]; exact hkj
  have hball : ∀ ζ ∈ Metric.closedBall c (2 * δ), n52_rot_A φ (ζ + π / 2) < 2 * π := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    have h1 : ‖ζ - u‖ ≤ 3 * δ := by
      calc ‖ζ - u‖ = ‖(ζ - c) - (u - c)‖ := by ring_nf
        _ ≤ ‖ζ - c‖ + ‖u - c‖ := norm_sub_le _ _
        _ ≤ 3 * δ := by linarith
    rw [show ζ + π / 2 = (u + π / 2) + (ζ - u) by ring, n76_gc_A_add]
    have h2 := n76_gc_A_abs hs (ζ - u)
    have h3 : 2 * ‖ζ - u‖ / Real.sin φ ≤ 6 / 20 := by
      rw [div_le_iff₀ hs]; nlinarith
    have := le_abs_self (n52_rot_A φ (ζ - u))
    have := Real.pi_gt_three
    linarith
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall c (2 * δ)) := hF.mono hball
  have h2δ : (2 * δ) ≠ 0 := by positivity
  have hfr : ∀ ζ ∈ frontier (Metric.ball c (2 * δ)),
      ‖F ζ‖ ≤ A * Real.exp (4 * B * (1 + ‖u‖) ^ 2) := by
    intro ζ hζ
    rw [frontier_ball c h2δ, mem_sphere_iff_norm] at hζ
    have hfar' : ∀ k' : ℤ, ∀ j' : ℕ, δ ≤ ‖ζ + π / 2 - (2 * π * k' - 2 * j' * τ * I)‖ := by
      intro k' j'
      by_cases hkj' : k' = k ∧ j' = j
      · obtain ⟨rfl, rfl⟩ := hkj'
        rw [show ζ + π / 2 - (2 * π * k' - 2 * j' * τ * I) = ζ - c by simp only [c, g]; ring, hζ]
        linarith
      · have hl := n76_gc_lattice hρ hc hτ k k' j j' hkj'
        have h3 : 3 * δ ≤ min (2 * π) (2 * (ρ * Real.cos φ)) :=
          le_min (by have := Real.pi_gt_three; have : δ ≤ 1 / 2 := min_le_left _ _; linarith)
            (by linarith)
        have e : ζ + π / 2 - (2 * π * k' - 2 * j' * τ * I) =
            ((2 * π * k - 2 * j * τ * I) - (2 * π * k' - 2 * j' * τ * I)) + (ζ - c) := by
          simp only [c, g]; ring
        rw [e]
        have := norm_sub_norm_le ((2 * π * k - 2 * j * τ * I) - (2 * π * k' - 2 * j' * τ * I))
          (-(ζ - c))
        rw [sub_neg_eq_add, norm_neg, hζ] at this
        linarith
    obtain ⟨hz, hb⟩ := hG ζ hfar'
    rw [hFN ζ hz]
    refine hb.trans (hmono ζ ?_)
    calc ‖ζ‖ = ‖u + ((ζ - c) - (u - c))‖ := by ring_nf
      _ ≤ ‖u‖ + (‖ζ - c‖ + ‖u - c‖) := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ ‖u‖ + 3 * δ := by linarith
  have hdc : DiffContOnCl ℂ F (Metric.ball c (2 * δ)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball c h2δ]; exact hdiff
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hfr ?_
  rw [closure_ball c h2δ, Metric.mem_closedBall, dist_eq_norm]; linarith

/-! ### Phragmén–Lindelöf on `Σ₂` -/

lemma n76_gc_fac_re (P : ℂ) (r θ φ : ℝ) :
    ((P - (P + r * cexp (θ * I))) * cexp (-(((φ / 2 : ℝ) : ℂ) * I))).re =
      -(r * Real.cos (θ - φ / 2)) := by
  rw [show (P - (P + r * cexp (θ * I))) * cexp (-(((φ / 2 : ℝ) : ℂ) * I)) =
      ((-r : ℝ) : ℂ) * cexp (((θ - φ / 2 : ℝ) : ℂ) * I) by
    rw [show ((θ - φ / 2 : ℝ) : ℂ) * I = θ * I + -(((φ / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_add]; push_cast; ring,
    re_ofReal_mul, exp_ofReal_mul_I_re]
  ring

lemma n76_gc_A_polar {ρ φ : ℝ} (hs : 0 < Real.sin φ) (r θ : ℝ) :
    n52_rot_A φ (n76_gc_P ρ φ + r * cexp (θ * I) + π / 2) =
      5 * π / 3 + r * (Real.sin (φ - θ) / Real.sin φ) := by
  have e : n76_gc_P ρ φ + r * cexp (θ * I) + π / 2 =
      ((5 * π / 3 : ℝ) : ℂ) + (n76_gc_lP ρ φ : ℂ) * cexp (φ * I) + r * cexp (θ * I) := by
    simp only [n76_gc_P]; push_cast; ring
  rw [e, n76_gc_A_add, n76_gc_A_xy hs, n52_rot_A]
  simp only [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rw [Real.sin_sub]; field_simp

lemma n76_gc_isOpen (φ : ℝ) : IsOpen {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π} :=
  isOpen_lt (by unfold n52_rot_A; fun_prop) continuous_const

/-- **`Σ₂`**: `‖F(P − a − ce)‖ ≤ C·e^{−κ(a+c)}` for `a, c ≥ 0` (Phragmén–Lindelöf). -/
theorem n76_gc_S2 {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) {τ : ℂ} (hτ : τ = ρ * cexp (φ * I)) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π})
    (hFN : ∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 → F u = n76_N τ u) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖F (n76_gc_P ρ φ + a * (-1) + c * (-cexp (φ * I)))‖ ≤ C * Real.exp (-(κ * (a + c))) := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  set P := n76_gc_P ρ φ
  set e := cexp (φ * I)
  set lP := n76_gc_lP ρ φ
  obtain ⟨CH, hCH⟩ := n76_gc_Hleft hρ hc hs hτ
  have hCH0 : 0 ≤ CH := by
    have := (norm_nonneg _).trans (hCH 0 le_rfl); simpa using this
  obtain ⟨KL, hKL0, hKL⟩ := n76_gc_Lbound hρ hρ2 hφ1 hφ2
  obtain ⟨A, B, hA, hB, hgr⟩ := n76_gc_Fgrowth hρ hc hs hτ hF hFN
  have hFG := n76_gc_FG hρ hφ0 hφ2 hτ hF hFN
  set κ := min 1 (0.1 / ρ)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ 0.1 / ρ := min_le_right _ _
  set Cb := max (max CH (KL * Real.exp (0.1 / ρ * lP))) 0
  set fac : ℂ → ℂ := fun u ↦ cexp (κ * ((P - u) * cexp (-(((φ / 2 : ℝ) : ℂ) * I))))
  set g : ℂ → ℂ := fun u ↦ F u * fac u
  have hfac : ∀ r θ : ℝ, ‖fac (P + r * cexp (θ * I))‖ =
      Real.exp (-(κ * (r * Real.cos (θ - φ / 2)))) := by
    intro r θ; simp only [fac]; rw [norm_exp, re_ofReal_mul, n76_gc_fac_re]; ring_nf
  have hAle : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc π (π + φ),
      n52_rot_A φ (P + r * cexp (θ * I) + π / 2) ≤ 5 * π / 3 := by
    intro r hr θ hθ
    rw [n76_gc_A_polar hs]
    have h1 : Real.sin (φ - θ) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.1]) (by linarith [hθ.2])
    have : r * (Real.sin (φ - θ) / Real.sin φ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr (div_nonpos_of_nonpos_of_nonneg h1 hs.le)
    linarith
  have hdiff : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc π (π + φ),
      DifferentiableAt ℂ g (P + r * cexp (θ * I)) := by
    intro r hr θ hθ
    have h1 : DifferentiableAt ℂ F (P + r * cexp (θ * I)) :=
      hF.differentiableAt ((n76_gc_isOpen φ).mem_nhds (lt_of_le_of_lt (hAle r hr θ hθ)
        (by linarith)))
    exact h1.mul (by simp only [fac]; fun_prop)
  have hgrow : ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc π (π + φ),
      ‖g (P + r * cexp (θ * I))‖ ≤ A * Real.exp (2 * B * (1 + ‖P‖) ^ 2 + κ) *
        Real.exp ((2 * B + κ) * r ^ (2 : ℝ)) := by
    intro r hr θ hθ
    rw [Real.rpow_two]
    simp only [g]
    rw [norm_mul, hfac]
    have hnu : ‖P + r * cexp (θ * I)‖ ≤ ‖P‖ + r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    have h1 := hgr _ (hAle r hr.le θ hθ)
    have h2 : (1 + ‖P + r * cexp (θ * I)‖) ^ 2 ≤ 2 * (1 + ‖P‖) ^ 2 + 2 * r ^ 2 := by
      have : 1 + ‖P + r * cexp (θ * I)‖ ≤ (1 + ‖P‖) + r := by linarith
      nlinarith [sq_nonneg (1 + ‖P‖ - r), norm_nonneg (P + r * cexp (θ * I))]
    have h3 : -(κ * (r * Real.cos (θ - φ / 2))) ≤ κ + κ * r ^ 2 := by
      have h4 : -(r * Real.cos (θ - φ / 2)) ≤ r := by
        nlinarith [Real.neg_one_le_cos (θ - φ / 2)]
      have h5 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
      calc -(κ * (r * Real.cos (θ - φ / 2))) = κ * (-(r * Real.cos (θ - φ / 2))) := by ring
        _ ≤ κ * (1 + r ^ 2) := mul_le_mul_of_nonneg_left (h4.trans h5) hκ.le
        _ = κ + κ * r ^ 2 := by ring
    calc ‖F (P + r * cexp (θ * I))‖ * Real.exp (-(κ * (r * Real.cos (θ - φ / 2))))
        ≤ A * Real.exp (B * (1 + ‖P + r * cexp (θ * I)‖) ^ 2) * Real.exp (κ + κ * r ^ 2) := by
          gcongr
      _ ≤ A * Real.exp (B * (2 * (1 + ‖P‖) ^ 2 + 2 * r ^ 2)) * Real.exp (κ + κ * r ^ 2) := by
          gcongr
      _ = A * Real.exp (B * (2 * (1 + ‖P‖) ^ 2 + 2 * r ^ 2) + (κ + κ * r ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = A * (Real.exp (2 * B * (1 + ‖P‖) ^ 2 + κ) * Real.exp ((2 * B + κ) * r ^ 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = _ := by ring
  have hbα : ∀ r : ℝ, 0 ≤ r → ‖g (P + r * cexp (π * I))‖ ≤ Cb := by
    intro r hr
    simp only [g]
    rw [norm_mul, hfac, Complex.exp_pi_mul_I]
    have him : 0 < (P + r * (-1)).im := by
      rw [show P + r * (-1) = ((7 * π / 6 - r : ℝ) : ℂ) + lP * e by
        simp only [P, n76_gc_P, lP, e]; push_cast; ring, n76_gc_xy_im, n76_gc_lP_sin hs]
      positivity
    rw [hFN _ (n76_gc_zQ_pos hρ hc hτ him)]
    have h1 := hCH r hr
    have h2 : -(κ * (r * Real.cos (π - φ / 2))) ≤ r := by
      rw [Real.cos_pi_sub]
      have hk : κ * Real.cos (φ / 2) ≤ 1 := by
        nlinarith [mul_nonneg hκ.le (sub_nonneg.2 (Real.cos_le_one (φ / 2)))]
      nlinarith [mul_le_mul_of_nonneg_left hk hr]
    calc ‖n76_N τ (P + r * (-1))‖ * Real.exp (-(κ * (r * Real.cos (π - φ / 2))))
        ≤ CH * Real.exp (-r) * Real.exp r := by gcongr
      _ = CH := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Cb := (le_max_left _ _).trans (le_max_left _ _)
  have hbβ : ∀ r : ℝ, 0 ≤ r → ‖g (P + r * cexp ((π + φ : ℝ) * I))‖ ≤ Cb := by
    intro r hr
    simp only [g]
    rw [norm_mul, hfac]
    have e1 : P + r * cexp ((π + φ : ℝ) * I) = 7 * π / 6 + ((lP - r : ℝ) : ℂ) * e := by
      rw [show ((π + φ : ℝ) : ℂ) * I = π * I + φ * I by push_cast; ring, Complex.exp_add,
        Complex.exp_pi_mul_I]
      simp only [P, n76_gc_P, lP, e]; push_cast; ring
    have hS : P + r * cexp ((π + φ : ℝ) * I) + π / 2 ∈ n76_Sphi φ := by
      rw [e1, show (7 * π / 6 : ℂ) + ((lP - r : ℝ) : ℂ) * e + π / 2 =
        ((5 * π / 3 : ℝ) : ℂ) + ((lP - r : ℝ) : ℂ) * e by push_cast; ring]
      refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs] <;> linarith
    rw [hFG _ hS, e1]
    have h1 := hKL (lP - r)
    have h2 : -(κ * (r * Real.cos (π + φ - φ / 2))) ≤ 0.1 / ρ * r := by
      rw [show π + φ - φ / 2 = φ / 2 + π by ring, Real.cos_add_pi]
      have := Real.cos_le_one (φ / 2)
      have : κ * r ≤ 0.1 / ρ * r := mul_le_mul_of_nonneg_right hκ2 hr
      nlinarith [mul_nonneg hκ.le hr]
    have h3 : -(0.1 / ρ * |lP - r|) + 0.1 / ρ * r ≤ 0.1 / ρ * lP := by
      have := neg_abs_le (lP - r)
      have : 0 ≤ 0.1 / ρ := by positivity
      nlinarith
    calc ‖n76_gc_G ρ φ (7 * π / 6 + ((lP - r : ℝ) : ℂ) * e)‖ *
          Real.exp (-(κ * (r * Real.cos (π + φ - φ / 2))))
        ≤ KL * Real.exp (-(0.1 / ρ * |lP - r|)) * Real.exp (0.1 / ρ * r) := by gcongr
      _ = KL * Real.exp (-(0.1 / ρ * |lP - r|) + 0.1 / ρ * r) := by rw [Real.exp_add]; ring
      _ ≤ KL * Real.exp (0.1 / ρ * lP) := by gcongr
      _ ≤ Cb := (le_max_right _ _).trans (le_max_left _ _)
  have hPL := sector_phragmen (f := g) (z₀ := P) (α := π) (β := π + φ) (c := 2)
    (by linarith) (by norm_num)
    (by rw [show π + φ - π = φ by ring, lt_div_iff₀ hφ0]; linarith) hdiff hgrow hbα
    hbβ
  refine ⟨Cb, κ / 4, by positivity, fun a c ha hc0 ↦ ?_⟩
  set x : ℂ := (a : ℂ) + c * e
  have hxre : x.re = a + c * Real.cos φ := n76_gc_xy_re φ a c
  have hxim : x.im = c * Real.sin φ := n76_gc_xy_im φ a c
  have hnx : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsc := Real.sin_sq_add_cos_sq φ
  have hψ0 : 0 ≤ Complex.arg x := Complex.arg_nonneg_iff.2 (by rw [hxim]; positivity)
  have hψφ : Complex.arg x ≤ φ := by
    by_cases hx0 : x = 0
    · rw [hx0, Complex.arg_zero]; exact hφ0.le
    rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [hxim]; positivity) hx0]
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : Real.cos φ ≤ x.re / ‖x‖ := by
      rw [le_div_iff₀ hxp]
      have hre0 : 0 ≤ x.re := by rw [hxre]; positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hre0 (by norm_num : 2 ≠ 0)).1 ?_
      rw [mul_pow, hnx, hxre, hxim]
      have key : (a + c * Real.cos φ) ^ 2 - Real.cos φ ^ 2 * ((a + c * Real.cos φ) ^ 2 +
          (c * Real.sin φ) ^ 2) = Real.sin φ ^ 2 * (a ^ 2 + 2 * a * c * Real.cos φ) := by
        linear_combination (-(a + c * Real.cos φ) ^ 2) * hsc
      have : 0 ≤ Real.sin φ ^ 2 * (a ^ 2 + 2 * a * c * Real.cos φ) := by positivity
      linarith
    calc Real.arccos (x.re / ‖x‖) ≤ Real.arccos (Real.cos φ) := Real.arccos_le_arccos h1
      _ = φ := Real.arccos_cos hφ0.le (by linarith)
  have hr : (a + c) / 2 ≤ ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 2 ≠ 0)).1 ?_
    rw [hnx, hxre, hxim]
    have e2 : (a + c * Real.cos φ) ^ 2 + (c * Real.sin φ) ^ 2 =
        a ^ 2 + 2 * a * c * Real.cos φ + c ^ 2 := by linear_combination c ^ 2 * hsc
    rw [e2]
    nlinarith [mul_nonneg (mul_nonneg ha hc0) hc.le, sq_nonneg (a - c)]
  set θ := π + Complex.arg x
  have hθ : θ ∈ Icc π (π + φ) := ⟨by simp only [θ]; linarith, by simp only [θ]; linarith⟩
  have hu : P + a * (-1) + c * (-e) = P + (‖x‖ : ℝ) * cexp (θ * I) := by
    have h1 : cexp ((θ : ℂ) * I) = -cexp ((Complex.arg x : ℂ) * I) := by
      simp only [θ]; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [h1, mul_neg ((‖x‖ : ℝ) : ℂ), Complex.norm_mul_exp_arg_mul_I]
    simp only [x]; ring
  rw [hu]
  have hg := hPL ‖x‖ (norm_nonneg _) θ hθ
  simp only [g] at hg
  rw [norm_mul, hfac] at hg
  have hcos : Real.cos (θ - φ / 2) ≤ -(1 / 2) := by
    rw [show θ - φ / 2 = (Complex.arg x - φ / 2) + π by simp only [θ]; ring, Real.cos_add_pi]
    have h1 : Real.cos (π / 3) ≤ Real.cos |Complex.arg x - φ / 2| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [Real.cos_abs, Real.cos_pi_div_three] at h1
    linarith
  have hpos := Real.exp_pos (-(κ * (‖x‖ * Real.cos (θ - φ / 2))))
  have hF1 : ‖F (P + (‖x‖ : ℝ) * cexp (θ * I))‖ ≤
      Cb * Real.exp (κ * (‖x‖ * Real.cos (θ - φ / 2))) := by
    rw [← le_div_iff₀ hpos] at hg
    rw [Real.exp_neg, div_inv_eq_mul] at hg
    exact hg
  have hCb : 0 ≤ Cb := le_max_right _ _
  refine hF1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCb)
  have : κ * (‖x‖ * Real.cos (θ - φ / 2)) ≤ κ * (‖x‖ * (-(1 / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)) hκ.le
  nlinarith

/-! ### The contour shift -/

/-- The zeros of `(z; Q)_∞` on `ℒ′` form a countable set. -/
lemma n76_gc_count {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) :
    {l : ℝ | qPochhammerInf (I * cexp (I * (7 * π / 6 + l * cexp (φ * I)))) (cexp (-2 * τ)) =
      0}.Countable := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  refine (Set.countable_range (fun p : ℤ × ℕ ↦
    ((2 * π * p.1 - 2 * p.2 * τ * I - 5 * π / 3) / cexp (φ * I)).re)).mono ?_
  intro l hl
  obtain ⟨i, hi⟩ := (qPochhammerInf_eq_zero_iff _ (n76_norm_Q hτr)).1 hl
  rw [n76_gc_zQn] at hi
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hi
  refine ⟨(n, i), ?_⟩
  have he : cexp (φ * I) ≠ 0 := Complex.exp_ne_zero _
  have h1 : (l : ℂ) = (2 * π * n - 2 * i * τ * I - 5 * π / 3) / cexp (φ * I) := by
    rw [eq_div_iff he]
    apply mul_left_cancel₀ I_ne_zero
    linear_combination hn
  simp only
  rw [← h1, ofReal_re]

/-- **Lemma P291** of v227 (from `H` to `ℒ′`), given part (a) of Lemma P289: for
`τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`, `𝔑` is integrable on `ℒ′` and
`∫_H 𝔑 du = ∫_{ℒ′} 𝔑 du`.

Scope: `𝔑 = n76_N τ` (the quotient, `0` in Lean at the zeros of `(z; Q)_∞`),
`∫_H = n76_intH τ`, `∫_{ℒ′} 𝔑 du = ∫_ℝ 𝔑(7π/6 + λe^{iφ})e^{iφ} dλ`. Part (a) of Lemma P289 (not
formalised) enters as the hypothesis that `𝔑` agrees, wherever `(z; Q)_∞ ≠ 0`, with a function
`F` holomorphic on `{A(û) < 2π}` (to the left of `L₁`); Lemmas P289 (b), (c) and P290 (d) are the
formalised ones. The proof follows the text: Phragmén–Lindelöf on `Σ₂` (here with the factor
`e^{κ(P−u)e^{−iφ/2}}`, which gives exponential decay on `Σ₂` directly), the bound (*) of the text
(`QSeries.Analytic.norm_qPochhammerInf_le_log`) on the left half of `H`, the maximum principle
on discs around `𝖦`; the radius of the discs is taken below a third of the spacing of `𝖦`.

[formalises: v227 Lemma P291 (given Lemma P289 (a))] -/
theorem n76_P291 {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {u : ℂ | n52_rot_A φ (u + π / 2) < 2 * π})
    (hFN : ∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      F u = n76_N (ρ * cexp (φ * I)) u) :
    Integrable (fun l : ℝ ↦ n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) *
      cexp (φ * I)) ∧
    n76_intH (ρ * cexp (φ * I)) (n76_N (ρ * cexp (φ * I))) =
      ∫ l : ℝ, n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  set P := n76_gc_P ρ φ
  set e := cexp (φ * I)
  set lP := n76_gc_lP ρ φ
  have hlP := n76_gc_lP_nonneg hρ hc hs
  obtain ⟨C1, hC1⟩ := n76_gc_S1 hρ hc hs hτ
  obtain ⟨CH, hCH⟩ := n76_gc_Hleft hρ hc hs hτ
  obtain ⟨C2, κ2, hκ2, hC2⟩ := n76_gc_S2 hρ hρ2 hφ1 hφ2 hτ hF hFN
  -- points of `Σ₁` lie in `Im u > 0`
  have hpt1 : ∀ a c : ℝ, 0 ≤ c →
      P + a * 1 + c * e = ((7 * π / 6 + a : ℝ) : ℂ) + ((lP + c : ℝ) : ℂ) * e ∧
      0 < (P + a * 1 + c * e).im := by
    intro a c hc0
    have e1 : P + a * 1 + c * e = ((7 * π / 6 + a : ℝ) : ℂ) + ((lP + c : ℝ) : ℂ) * e := by
      simp only [P, n76_gc_P, lP, e]; push_cast; ring
    refine ⟨e1, ?_⟩
    rw [e1, n76_gc_xy_im, add_mul, n76_gc_lP_sin hs]; positivity
  have hpt2 : ∀ a c : ℝ, P + a * (-1) + c * (-e) + π / 2 =
      ((5 * π / 3 - a : ℝ) : ℂ) + ((lP - c : ℝ) : ℂ) * e := by
    intro a c; simp only [P, n76_gc_P, lP, e]; push_cast; ring
  have hFdiff : ∀ u : ℂ, n52_rot_A φ (u + π / 2) < 2 * π → DifferentiableAt ℂ F u :=
    fun u hu ↦ hF.differentiableAt ((n76_gc_isOpen φ).mem_nhds hu)
  have hFNpos : ∀ u : ℂ, 0 < u.im → F u = n76_N τ u := fun u hu ↦
    hFN u (n76_gc_zQ_pos hρ hc hτ hu)
  -- crossing `Σ₁`
  have hd1 : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ (n76_N τ) (P + a * 1 + c * e) :=
    fun a _ c hc0 ↦ n76_gc_N_diff hρ hc hτ (hpt1 a c hc0).2
  obtain ⟨-, -, R1⟩ := ray_rotate_of_sector_bound_exp (f := n76_N τ) (g := P) (v := 1) (w := e)
    hd1 (C := C1) (R₀ := 0) one_pos fun a c ha hc0 _ ↦ by rw [one_mul]; exact hC1 a c ha hc0
  -- crossing `Σ₂`
  have hd2 : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ F (P + a * (-1) + c * (-e)) :=
    fun a ha c _ ↦ hFdiff _ (by rw [hpt2, n76_gc_A_xy hs]; linarith)
  obtain ⟨-, -, R2⟩ := ray_rotate_of_sector_bound_exp (f := F) (g := P) (v := -1) (w := -e)
    hd2 (C := C2) (R₀ := 0) hκ2 fun a c ha hc0 _ ↦ hC2 a c ha hc0
  -- integrability on `H`
  have hiH : Integrable (fun r : ℝ ↦ n76_N τ (P + r * 1) * 1) := by
    refine integrable_line_of_bound_exp (C := max C1 CH) (κ := 1) (R₀ := 0) one_pos
      (fun r ↦ ?_) fun r _ ↦ ?_
    · have := (hpt1 r 0 le_rfl).2
      simp only [ofReal_zero, zero_mul, add_zero] at this
      exact (n76_gc_N_diff hρ hc hτ this).continuousAt
    · rcases le_total 0 r with hr | hr
      · have := hC1 r 0 hr le_rfl
        simp only [ofReal_zero, zero_mul, add_zero] at this
        rw [abs_of_nonneg hr, one_mul]
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · have := hCH (-r) (by linarith)
        rw [show P + ((-r : ℝ) : ℂ) * (-1) = P + r * 1 by push_cast; ring] at this
        rw [abs_of_nonpos hr, one_mul]
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  -- integrability of `F` on `ℒ′`
  have hC10 : 0 ≤ C1 := by
    have h := (norm_nonneg _).trans (hC1 0 0 le_rfl le_rfl); simpa using h
  have hiL : Integrable (fun r : ℝ ↦ F (P + r * e) * e) := by
    refine integrable_line_of_bound_exp (C := max C1 C2) (κ := min 1 κ2) (R₀ := 0)
      (lt_min one_pos hκ2) (fun r ↦ ?_) fun r _ ↦ ?_
    · refine (hFdiff _ ?_).continuousAt
      rw [show P + r * e + π / 2 = ((5 * π / 3 : ℝ) : ℂ) + ((lP + r : ℝ) : ℂ) * e by
        simp only [P, n76_gc_P, lP, e]; push_cast; ring, n76_gc_A_xy hs]
      linarith
    · rcases le_total 0 r with hr | hr
      · have h1 := (hpt1 0 r hr).2
        simp only [ofReal_zero, zero_mul, add_zero] at h1
        rw [hFNpos _ h1]
        have := hC1 0 r le_rfl hr
        simp only [ofReal_zero, zero_mul, add_zero, zero_add] at this
        rw [abs_of_nonneg hr]
        refine this.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (hC10.trans (le_max_left _ _)))
        have := min_le_left 1 κ2; nlinarith
      · have := hC2 0 (-r) le_rfl (by linarith)
        rw [show P + ((0 : ℝ) : ℂ) * (-1) + ((-r : ℝ) : ℂ) * (-e) = P + r * e by
          push_cast; ring] at this
        rw [abs_of_nonpos hr]
        have hC20 : 0 ≤ C2 := by
          have h2 := (norm_nonneg _).trans this
          exact le_of_mul_le_mul_right (by simpa using h2) (Real.exp_pos _)
        refine this.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (hC20.trans (le_max_right _ _)))
        have := min_le_right 1 κ2; nlinarith
  -- the chain of equalities
  have hH : n76_intH τ (n76_N τ) = ∫ r : ℝ, n76_N τ (P + r * 1) * 1 := by
    have hP : I * (τ.re / 2 : ℝ) + (P.re : ℂ) * 1 = P := by
      apply Complex.ext
      · simp
      · simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, one_im, zero_mul,
          one_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero]
        rw [n76_gc_P_im hs, n76_gc_tau_re hτ]
    have := integral_line_base (n76_N τ) (I * (τ.re / 2 : ℝ)) 1 P.re
    rw [hP] at this
    rw [this, n76_intH]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only; push_cast; ring_nf
  have hL : ∫ r : ℝ, F (P + r * e) * e = ∫ l : ℝ, F (7 * π / 6 + l * e) * e := by
    have := integral_line_base F (7 * π / 6) e lP
    simpa only [P, n76_gc_P] using this
  have hae : (fun l : ℝ ↦ F (7 * π / 6 + l * e) * e) =ᵐ[volume]
      fun l : ℝ ↦ n76_N τ (7 * π / 6 + l * e) * e := by
    filter_upwards [(n76_gc_count hρ hc hτ).ae_notMem volume] with l hl
    rw [hFN _ hl]
  have hiL2 : Integrable (fun l : ℝ ↦ F (7 * π / 6 + l * e) * e) := by
    have := hiL.comp_sub_right lP
    refine this.congr (Eventually.of_forall fun l ↦ ?_)
    simp only [P, n76_gc_P, lP, e]; push_cast; ring_nf
  refine ⟨hiL2.congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← hL, hH, integral_line_eq_rays hiH, integral_line_eq_rays hiL,
    R1]
  have h1 : ∫ r in Ioi (0 : ℝ), n76_N τ (P + r * e) * e =
      ∫ r in Ioi (0 : ℝ), F (P + r * e) * e := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have := (hpt1 0 r (le_of_lt hr)).2
    simp only [ofReal_zero, zero_mul, add_zero] at this
    rw [hFNpos _ this]
  have h2 : ∫ r in Ioi (0 : ℝ), n76_N τ (P + r * (-1)) * (-1) =
      ∫ r in Ioi (0 : ℝ), F (P + r * (-1)) * (-1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have : 0 < (P + r * (-1)).im := by
      have := (hpt1 (-r) 0 le_rfl).2
      simp only [ofReal_zero, zero_mul, add_zero] at this
      convert this using 2; push_cast; ring
    rw [hFNpos _ this]
  rw [h1, h2, R2]

end MockTheta.N76
