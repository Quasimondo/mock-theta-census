module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Laplace-type sums with a decreasing exponent density

Let `a > 0`, `b ∈ ℝ`, `β > 0`, `0 < α ≤ β`, `m ∈ {0, 1}`, and let `g : (0, ∞) → (0, ∞)` be
decreasing and integrable with `g(s) ≤ C₀(1 + log(1/s))` for `s ≤ 1`. Put `G(ξ) = ∫₀^ξ g`,
`Φ(ξ) = −aξ² + G(βξ)/β` and

`T_n(ε) = exp(−aεn² − bεn + Σ_{k=0}^{n−1+m} g((α + kβ)ε))`.

Then `Φ` has a maximum `Φ* = Φ(ξ*)` on `ξ ≥ 0` (`laplaceSum_exists_max`), and for every `ε₀ > 0`
there are `c, C, κ > 0` with
`c·ε^κ·e^{Φ*/ε} ≤ T_{⌊ξ*/ε⌋}(ε) ≤ Σ_n T_n(ε) ≤ C·ε^{−κ}·e^{Φ*/ε}` for `0 < ε ≤ ε₀`
(`laplaceSum_bounds`). This is Lemma P34 of `addendum-v71.md`; the proof is the one of the text:
the sum `Σ_k g((α + kβ)ε)` is compared with `G` (`AntitoneOn.sum_le_integral`,
`AntitoneOn.integral_le_sum`), so `|log T_n − Φ(nε)/ε| ≤ |b|nε + O(1 + log(1/ε))`.
-/

@[expose] public section

open Set Filter MeasureTheory Finset intervalIntegral

noncomputable section

namespace QSeries.Analytic

/-- `G(ξ) = ∫₀^ξ g`. -/
def lapG (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, g s

/-- `Φ(ξ) = −aξ² + G(βξ)/β`. -/
def lapPhi (g : ℝ → ℝ) (a β x : ℝ) : ℝ := -a * x ^ 2 + lapG g (β * x) / β

/-- `T_n(ε) = exp(−aεn² − bεn + Σ_{k<n+m} g((α + kβ)ε))`. -/
def lapT (g : ℝ → ℝ) (a b α β : ℝ) (m : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-a * ε * n ^ 2 - b * ε * n + ∑ k ∈ range (n + m), g ((α + k * β) * ε))

section

variable {g : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < g s) (hanti : AntitoneOn g (Ioi 0))
  (hint : IntegrableOn g (Ioi 0))

include hint in
lemma lap_intervalIntegrable {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable g volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  exact hint.mono_set fun u hu ↦ lt_of_le_of_lt hx hu.1

include hpos hint in
lemma lapG_sub_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ lapG g y - lapG g x := by
  rw [lapG, lapG, intervalIntegral.integral_interval_sub_left
    (lap_intervalIntegrable hint le_rfl (hx.trans hxy)) (lap_intervalIntegrable hint le_rfl hx),
    intervalIntegral.integral_of_le hxy]
  exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ (hpos u (lt_of_le_of_lt hx hu.1)).le

include hpos hint in
lemma lapG_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : lapG g x ≤ lapG g y := by
  linarith [lapG_sub_nonneg hpos hint hx hxy]

include hpos hint in
lemma lapG_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lapG g x := by
  have := lapG_mono hpos hint le_rfl hx
  rwa [lapG, intervalIntegral.integral_same] at this

include hanti hint in
/-- `G(x + h) − G(x) ≤ G(h)`. -/
lemma lapG_add_sub_le {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    lapG g (x + h) - lapG g x ≤ lapG g h := by
  rw [lapG, lapG, lapG, intervalIntegral.integral_interval_sub_left
    (lap_intervalIntegrable hint le_rfl (by linarith)) (lap_intervalIntegrable hint le_rfl hx)]
  have e : ∫ s in x..x + h, g s = ∫ u in (0 : ℝ)..h, g (u + x) := by
    rw [intervalIntegral.integral_comp_add_right]; simp [add_comm]
  rw [e, intervalIntegral.integral_of_le hh, intervalIntegral.integral_of_le hh]
  have hi1 : IntegrableOn (fun u ↦ g (u + x)) (Ioc 0 h) := by
    have := (lap_intervalIntegrable hint hx (show x ≤ x + h by linarith)).comp_add_right x
    simp only [sub_self, add_sub_cancel_left] at this
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1 this
  have hi2 : IntegrableOn g (Ioc 0 h) := hint.mono_set fun u hu ↦ hu.1
  refine setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun u hu ↦ ?_
  exact hanti (mem_Ioi.2 hu.1) (mem_Ioi.2 (by linarith [hu.1])) (by linarith)

variable {α β ε : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hε : 0 < ε)

include hanti hα hαβ hε in
lemma lap_antitoneOn_comp (N : ℕ) :
    AntitoneOn (fun x : ℝ ↦ g (β * ε * x + α * ε)) (Icc 0 (0 + (N : ℝ))) := by
  intro x hx y hy hxy
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have h1 : 0 < β * ε * x + α * ε := by nlinarith [hx.1, mul_pos hβ hε, mul_pos hα hε]
  have h2 : 0 < β * ε * y + α * ε := by nlinarith [hy.1, mul_pos hβ hε, mul_pos hα hε]
  exact hanti h1 h2 (by nlinarith [mul_pos hβ hε])

include hint hα hαβ hε in
lemma lap_integral_comp (N : ℕ) :
    ∫ x in (0 : ℝ)..(0 + (N : ℝ)), g (β * ε * x + α * ε) =
      (β * ε)⁻¹ * (lapG g (α * ε + N * β * ε) - lapG g (α * ε)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  rw [intervalIntegral.integral_comp_mul_add g (mul_pos hβ hε).ne', smul_eq_mul, lapG, lapG,
    intervalIntegral.integral_interval_sub_left]
  · congr 2 <;> ring
  · exact lap_intervalIntegrable hint le_rfl (by positivity)
  · exact lap_intervalIntegrable hint le_rfl (by positivity)

include hpos hanti hint hα hαβ hε in
/-- The upper bound `Σ_{k<N} g((α + kβ)ε) ≤ g(αε) + G(Nβε)/(βε)`. -/
lemma lap_sum_le (N : ℕ) :
    ∑ k ∈ range N, g ((α + k * β) * ε) ≤ g (α * ε) + lapG g (N * β * ε) / (β * ε) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hβε : 0 < β * ε := mul_pos hβ hε
  rcases N with _ | M
  · simp only [range_zero, sum_empty, Nat.cast_zero, zero_mul, lapG,
      intervalIntegral.integral_same, zero_div, add_zero]
    exact (hpos _ (mul_pos hα hε)).le
  · rw [sum_range_succ']
    have hs := (lap_antitoneOn_comp hanti hα hαβ hε M).sum_le_integral
    rw [lap_integral_comp hint hα hαβ hε M] at hs
    have e : ∀ i ∈ range M, g ((α + ((i + 1 : ℕ) : ℝ) * β) * ε) =
        g (β * ε * (0 + ((i + 1 : ℕ) : ℝ)) + α * ε) := fun i _ ↦ by congr 1; ring
    rw [sum_congr rfl e]
    have hG1 : lapG g (α * ε + M * β * ε) - lapG g (α * ε) ≤ lapG g ((M + 1 : ℕ) * β * ε) := by
      have h1 := lapG_mono hpos hint (x := α * ε + M * β * ε) (y := (M + 1 : ℕ) * β * ε)
        (by positivity) (by push_cast; nlinarith)
      have h2 := lapG_nonneg hpos hint (x := α * ε) (by positivity)
      linarith
    have hG2 : (β * ε)⁻¹ * (lapG g (α * ε + M * β * ε) - lapG g (α * ε)) ≤
        lapG g ((M + 1 : ℕ) * β * ε) / (β * ε) := by
      rw [div_eq_inv_mul]; gcongr
    simp only [Nat.cast_zero, zero_mul, zero_add] at hs ⊢
    rw [add_zero]
    linarith

include hpos hanti hint hα hαβ hε in
/-- The lower bound `(G(Nβε) − G(βε))/(βε) ≤ Σ_{k<N} g((α + kβ)ε)`. -/
lemma lap_le_sum (N : ℕ) :
    (lapG g (N * β * ε) - lapG g (β * ε)) / (β * ε) ≤ ∑ k ∈ range N, g ((α + k * β) * ε) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hβε : 0 < β * ε := mul_pos hβ hε
  have hs := (lap_antitoneOn_comp hanti hα hαβ hε N).integral_le_sum
  rw [lap_integral_comp hint hα hαβ hε N] at hs
  have e : ∀ i ∈ range N, g (β * ε * (0 + (i : ℝ)) + α * ε) = g ((α + i * β) * ε) :=
    fun i _ ↦ by congr 1; ring
  rw [sum_congr rfl e] at hs
  have h1 := lapG_mono hpos hint (x := N * β * ε) (y := α * ε + N * β * ε) (by positivity)
    (by nlinarith [mul_pos hα hε])
  have h2 := lapG_mono hpos hint (x := α * ε) (y := β * ε) (by positivity)
    (by nlinarith)
  calc (lapG g (N * β * ε) - lapG g (β * ε)) / (β * ε)
      ≤ (β * ε)⁻¹ * (lapG g (α * ε + N * β * ε) - lapG g (α * ε)) := by
        rw [div_eq_inv_mul]; gcongr
    _ ≤ _ := hs

end

/-- `max 0 (log (1/(xε))) ≤ |log x| + max 0 (−log ε)`. -/
lemma lap_max_log_le {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    max 0 (Real.log (1 / (x * ε))) ≤ |Real.log x| + max 0 (-Real.log ε) := by
  rw [one_div, Real.log_inv, Real.log_mul hx.ne' hε.ne']
  refine max_le (by positivity) ?_
  have := neg_abs_le (Real.log x)
  have := le_max_right 0 (-Real.log ε)
  linarith

/-- `exp(κ·max 0 (−log ε)) ≤ max 1 (ε₀^κ)·ε^{−κ}` for `0 < ε ≤ ε₀`, `κ ≥ 0`. -/
lemma lap_exp_max_le {κ ε ε₀ : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hεε : ε ≤ ε₀) :
    Real.exp (κ * max 0 (-Real.log ε)) ≤ max 1 (ε₀ ^ κ) * ε ^ (-κ) := by
  rcases le_or_gt ε 1 with h1 | h1
  · have hl : 0 ≤ -Real.log ε := neg_nonneg.2 (Real.log_nonpos hε.le h1)
    rw [max_eq_right hl, Real.rpow_def_of_pos hε]
    calc Real.exp (κ * -Real.log ε) = 1 * Real.exp (Real.log ε * -κ) := by ring_nf
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hl : -Real.log ε ≤ 0 := neg_nonpos.2 (Real.log_nonneg h1.le)
    rw [max_eq_left hl, mul_zero, Real.exp_zero]
    have hε0 : 0 < ε₀ := hε.trans_le hεε
    calc (1 : ℝ) ≤ ε₀ ^ κ * ε ^ (-κ) := by
          rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact Real.rpow_le_rpow hε.le hεε hκ
      _ ≤ _ := by gcongr; exact le_max_right _ _

section

variable {g : ℝ → ℝ} {C₀ : ℝ} (hpos : ∀ s, 0 < s → 0 < g s) (hanti : AntitoneOn g (Ioi 0))
  (hint : IntegrableOn g (Ioi 0)) (hlog : ∀ s, 0 < s → s ≤ 1 → g s ≤ C₀ * (1 + Real.log (1 / s)))

include hpos hlog in
lemma lap_C0_pos : 0 < C₀ := by
  have := hlog 1 one_pos le_rfl
  rw [div_one, Real.log_one, add_zero, mul_one] at this
  exact (hpos 1 one_pos).trans_le this

include hpos hanti hlog in
/-- `g(s) ≤ C₀(1 + max 0 (log(1/s)))` for all `s > 0`. -/
lemma lap_g_le {s : ℝ} (hs : 0 < s) : g s ≤ C₀ * (1 + max 0 (Real.log (1 / s))) := by
  have hC := lap_C0_pos hpos hlog
  rcases le_or_gt s 1 with h1 | h1
  · exact (hlog s hs h1).trans (by gcongr; exact le_max_right _ _)
  · have h2 := hlog 1 one_pos le_rfl
    rw [div_one, Real.log_one, add_zero] at h2
    have h3 : g s ≤ g 1 := hanti (mem_Ioi.2 one_pos) (mem_Ioi.2 hs) h1.le
    have : C₀ * 1 ≤ C₀ * (1 + max 0 (Real.log (1 / s))) := by
      gcongr; linarith [le_max_left 0 (Real.log (1 / s))]
    linarith

include hpos hanti hint hlog in
/-- `G(h) ≤ C₀·h·(2 + max 0 (log(1/h)))` for `h > 0`. -/
lemma lapG_le {h : ℝ} (hh : 0 < h) : lapG g h ≤ C₀ * h * (2 + max 0 (Real.log (1 / h))) := by
  have hC := lap_C0_pos hpos hlog
  have key : ∀ y, 0 < y → y ≤ 1 → lapG g y ≤ C₀ * y * (2 - Real.log y) := by
    intro y hy hy1
    have hi : IntervalIntegrable (fun s ↦ C₀ * (1 + Real.log (1 / s))) volume 0 y := by
      have : (fun s : ℝ ↦ C₀ * (1 + Real.log (1 / s))) =
          fun s ↦ C₀ - C₀ * Real.log s := by
        ext s; rw [one_div, Real.log_inv]; ring
      rw [this]
      exact intervalIntegrable_const.sub (intervalIntegrable_log'.const_mul C₀)
    have hle : lapG g y ≤ ∫ s in (0 : ℝ)..y, C₀ * (1 + Real.log (1 / s)) := by
      rw [lapG, intervalIntegral.integral_of_le hy.le, intervalIntegral.integral_of_le hy.le]
      refine setIntegral_mono_on (hint.mono_set fun u hu ↦ hu.1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1 hi) measurableSet_Ioc
        fun u hu ↦ hlog u hu.1 (hu.2.trans hy1)
    have hval : ∫ s in (0 : ℝ)..y, C₀ * (1 + Real.log (1 / s)) = C₀ * y * (2 - Real.log y) := by
      have : (fun s : ℝ ↦ C₀ * (1 + Real.log (1 / s))) = fun s ↦ C₀ - C₀ * Real.log s := by
        ext s; rw [one_div, Real.log_inv]; ring
      rw [this, intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_log'.const_mul C₀), intervalIntegral.integral_const_mul,
        integral_log, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, Real.log_zero, mul_zero]
      ring
    linarith
  rcases le_or_gt h 1 with h1 | h1
  · have hk := key h hh h1
    have e : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
    have hm := le_max_right 0 (Real.log (1 / h))
    have : C₀ * h * (2 - Real.log h) ≤ C₀ * h * (2 + max 0 (Real.log (1 / h))) := by
      gcongr; linarith
    linarith
  · have hG1 := key 1 one_pos le_rfl
    rw [Real.log_one, sub_zero, mul_one] at hG1
    have hg1 : g 1 ≤ C₀ := by
      have := hlog 1 one_pos le_rfl
      rwa [div_one, Real.log_one, add_zero, mul_one] at this
    have hrest : lapG g h - lapG g 1 ≤ C₀ * (h - 1) := by
      rw [lapG, lapG, intervalIntegral.integral_interval_sub_left
        (lap_intervalIntegrable hint le_rfl hh.le) (lap_intervalIntegrable hint le_rfl zero_le_one)]
      have hb : ∫ s in (1 : ℝ)..h, g s ≤ ∫ s in (1 : ℝ)..h, C₀ := by
        refine intervalIntegral.integral_mono_on h1.le
          (lap_intervalIntegrable hint zero_le_one h1.le) intervalIntegrable_const fun u hu ↦ ?_
        exact (hanti (mem_Ioi.2 one_pos) (mem_Ioi.2 (by linarith [hu.1])) hu.1).trans hg1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hb
      linarith
    have : 0 ≤ C₀ * h * max 0 (Real.log (1 / h)) := by
      have := le_max_left 0 (Real.log (1 / h)); positivity
    have : C₀ * (1 + h) ≤ C₀ * h * 2 := by nlinarith
    have e : C₀ * h * (2 + max 0 (Real.log (1 / h))) =
        C₀ * h * 2 + C₀ * h * max 0 (Real.log (1 / h)) := by ring
    linarith

variable {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)

include hpos hanti hint hlog hα hαβ in
/-- The error term: `exp(g(αε) + 2G(βε)/(βε)) ≤ K·ε^{−3C₀}` for `0 < ε ≤ ε₀`. -/
lemma lap_err_le (ε₀ : ℝ) :
    ∃ K > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      Real.exp (g (α * ε) + 2 * (lapG g (β * ε) / (β * ε))) ≤ K * ε ^ (-(3 * C₀)) := by
  have hC := lap_C0_pos hpos hlog
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set A := C₀ * (1 + |Real.log α|) + 2 * (C₀ * (2 + |Real.log β|)) with hA
  refine ⟨Real.exp A * max 1 (ε₀ ^ (3 * C₀)), by positivity, fun ε hε hεε ↦ ?_⟩
  set L := max 0 (-Real.log ε) with hL
  have h1 : g (α * ε) ≤ C₀ * (1 + |Real.log α|) + C₀ * L := by
    have := lap_g_le hpos hanti hlog (mul_pos hα hε)
    have := lap_max_log_le hα hε
    nlinarith
  have h2 : lapG g (β * ε) / (β * ε) ≤ C₀ * (2 + |Real.log β|) + C₀ * L := by
    have hβε := mul_pos hβ hε
    rw [div_le_iff₀ hβε]
    have := lapG_le hpos hanti hint hlog hβε
    have := lap_max_log_le hβ hε
    have : C₀ * (β * ε) * (2 + max 0 (Real.log (1 / (β * ε)))) ≤
        C₀ * (β * ε) * (2 + (|Real.log β| + L)) := by gcongr
    nlinarith
  calc Real.exp (g (α * ε) + 2 * (lapG g (β * ε) / (β * ε)))
      ≤ Real.exp (A + 3 * C₀ * L) := Real.exp_le_exp.2 (by rw [hA]; linarith)
    _ = Real.exp A * Real.exp (3 * C₀ * L) := Real.exp_add _ _
    _ ≤ Real.exp A * (max 1 (ε₀ ^ (3 * C₀)) * ε ^ (-(3 * C₀))) := by
        gcongr; exact lap_exp_max_le (by positivity) hε hεε
    _ = _ := by ring

end

section

variable {g : ℝ → ℝ} {C₀ a b α β : ℝ} {m : ℕ} (hpos : ∀ s, 0 < s → 0 < g s)
  (hanti : AntitoneOn g (Ioi 0)) (hint : IntegrableOn g (Ioi 0))
  (hlog : ∀ s, 0 < s → s ≤ 1 → g s ≤ C₀ * (1 + Real.log (1 / s)))
  (ha : 0 < a) (hα : 0 < α) (hαβ : α ≤ β) (hm : m ≤ 1)

include hpos hint ha hα hαβ in
/-- **Existence of the maximum** of `Φ` on `ξ ≥ 0`. -/
theorem laplaceSum_exists_max : ∃ ξs, 0 ≤ ξs ∧ ∀ ξ, 0 ≤ ξ → lapPhi g a β ξ ≤ lapPhi g a β ξs := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set Ginf := ∫ s in Ioi (0 : ℝ), g s with hGinf
  have hGle : ∀ x, 0 ≤ x → lapG g x ≤ Ginf := fun x hx ↦ by
    rw [lapG, intervalIntegral.integral_of_le hx]
    exact setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u (hu : u ∈ Set.Ioi 0) ↦ (hpos u hu).le))
      (Eventually.of_forall fun u (hu : u ∈ Set.Ioc 0 x) ↦ (hu.1 : (0 : ℝ) < u))
  set X := 1 + Ginf / (a * β) with hX
  have hGinf0 : 0 ≤ Ginf := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ (hpos u hu).le
  have hX1 : 1 ≤ X := by rw [hX]; have : 0 ≤ Ginf / (a * β) := by positivity
                         linarith
  have hcont : ContinuousOn (lapPhi g a β) (Icc 0 X) := by
    have hGc : ContinuousOn (lapG g) (Icc 0 (β * X)) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := 0)
        (b := β * X) ((integrableOn_Icc_iff_integrableOn_Ioc).2
          (hint.mono_set fun u hu ↦ hu.1) |>.mono_set (by
            rw [Set.uIcc_of_le (by positivity)]))
      rwa [Set.uIcc_of_le (by positivity)] at this
    have hc2 : ContinuousOn (fun x : ℝ ↦ lapG g (β * x)) (Icc 0 X) :=
      hGc.comp (f := fun x : ℝ ↦ β * x) (by fun_prop) fun x hx ↦
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).add (hc2.div_const β)
  obtain ⟨ξs, hξs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) hcont
  refine ⟨ξs, hξs.1, fun ξ hξ ↦ ?_⟩
  rcases le_or_gt ξ X with h | h
  · exact hmax ⟨hξ, h⟩
  · have h0 : lapPhi g a β 0 ≤ lapPhi g a β ξs := hmax ⟨le_rfl, by linarith⟩
    have hP0 : lapPhi g a β 0 = 0 := by simp [lapPhi, lapG]
    have : lapPhi g a β ξ ≤ 0 := by
      rw [lapPhi]
      have h1 := hGle (β * ξ) (by positivity)
      have h2 : lapG g (β * ξ) / β ≤ Ginf / β := by gcongr
      have h3 : Ginf / β ≤ a * X := by
        rw [hX, div_le_iff₀ hβ]
        have : a * (1 + Ginf / (a * β)) * β = a * β + Ginf := by field_simp
        nlinarith [mul_pos ha hβ]
      have hξ1 : 1 ≤ ξ := by linarith
      have : X ≤ ξ ^ 2 := by nlinarith
      have : a * X ≤ a * ξ ^ 2 := mul_le_mul_of_nonneg_left this ha.le
      linarith
    linarith

include hpos hanti hint hα hαβ hm in
/-- `|log T_n − Φ(nε)/ε| ≤ |b|nε + error`. -/
lemma lap_logT_bounds {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    lapPhi g a β (n * ε) / ε - |b| * (n * ε) - lapG g (β * ε) / (β * ε) ≤
      -a * ε * n ^ 2 - b * ε * n + ∑ k ∈ range (n + m), g ((α + k * β) * ε) ∧
    -a * ε * n ^ 2 - b * ε * n + ∑ k ∈ range (n + m), g ((α + k * β) * ε) ≤
      lapPhi g a β (n * ε) / ε + |b| * (n * ε) + (g (α * ε) + lapG g (β * ε) / (β * ε)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hβε : 0 < β * ε := mul_pos hβ hε
  have hPhi : lapPhi g a β (n * ε) / ε = -a * ε * n ^ 2 + lapG g (n * β * ε) / (β * ε) := by
    rw [lapPhi, show β * (n * ε) = n * β * ε by ring]; field_simp
  have hb1 : -(|b| * (n * ε)) ≤ -b * ε * n := by
    have := le_abs_self b; have : 0 ≤ (n : ℝ) * ε := by positivity
    nlinarith
  have hb2 : -b * ε * n ≤ |b| * (n * ε) := by
    have := neg_abs_le b; have : 0 ≤ (n : ℝ) * ε := by positivity
    nlinarith
  constructor
  · have hL := lap_le_sum hpos hanti hint hα hαβ hε n
    have hmono : ∑ k ∈ range n, g ((α + k * β) * ε) ≤
        ∑ k ∈ range (n + m), g ((α + k * β) * ε) :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ ↦
        (hpos _ (by positivity)).le
    rw [hPhi]
    have : (lapG g (n * β * ε) - lapG g (β * ε)) / (β * ε) =
        lapG g (n * β * ε) / (β * ε) - lapG g (β * ε) / (β * ε) := sub_div _ _ _
    linarith
  · have hU := lap_sum_le hpos hanti hint hα hαβ hε (n + m)
    have hG : lapG g ((n + m : ℕ) * β * ε) ≤ lapG g (n * β * ε) + lapG g (β * ε) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with h | h
      · subst h
        simp only [add_zero]
        linarith [lapG_nonneg hpos hint hβε.le]
      · subst h
        have := lapG_add_sub_le hanti hint (x := n * β * ε) (h := β * ε) (by positivity)
          hβε.le
        rw [show ((n + 1 : ℕ) : ℝ) * β * ε = n * β * ε + β * ε by push_cast; ring]
        linarith
    have hG' : lapG g ((n + m : ℕ) * β * ε) / (β * ε) ≤
        lapG g (n * β * ε) / (β * ε) + lapG g (β * ε) / (β * ε) := by
      rw [← add_div]; gcongr
    rw [hPhi]
    linarith

/-- The tail estimate: for `nε ≥ ξ₁`, `Φ(nε)/ε + |b|nε ≤ −(aξ₁/4)n`. -/
lemma lap_tail_key {a b ε ε₀ ξ₁ P Gb n : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hεε : ε ≤ ε₀) (hn0 : 0 ≤ n) (hn : ξ₁ ≤ n * ε) (hξ₁0 : 0 ≤ ξ₁) (hξ₁b : 4 * |b| * ε₀ / a ≤ ξ₁)
    (hξ₁G : Gb ≤ a * ξ₁ ^ 2 / 2) (hP : P ≤ Gb - a * (n * ε) ^ 2) :
    P / ε + |b| * (n * ε) ≤ -(a * ξ₁ / 4) * n := by
  have hdiv : P / ε ≤ Gb / ε - a * ε * n ^ 2 := by
    have e : Gb / ε - a * ε * n ^ 2 = (Gb - a * (n * ε) ^ 2) / ε := by field_simp
    rw [e]; exact div_le_div_of_nonneg_right hP hε.le
  have hA : Gb / ε ≤ a * ε * n ^ 2 / 2 := by
    have h1 : ξ₁ ^ 2 ≤ (n * ε) ^ 2 := pow_le_pow_left₀ hξ₁0 hn 2
    have h2 : Gb ≤ a * (n * ε) ^ 2 / 2 := hξ₁G.trans (by gcongr)
    have e : a * ε * n ^ 2 / 2 = a * (n * ε) ^ 2 / 2 / ε := by field_simp
    rw [e]; exact div_le_div_of_nonneg_right h2 hε.le
  have hB : |b| * (n * ε) ≤ a * ε * n ^ 2 / 4 := by
    have h1 : 4 * |b| * ε₀ ≤ a * (n * ε) := by
      have := hξ₁b.trans hn
      rwa [div_le_iff₀ ha, mul_comm (n * ε)] at this
    have h2 : a * (n * ε) ≤ a * n * ε₀ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hεε (by positivity)
    have h3 : 4 * |b| ≤ a * n := le_of_mul_le_mul_right (by linarith) hε₀
    have h4 : 0 ≤ n * ε := by positivity
    have := mul_le_mul_of_nonneg_right h3 h4
    linarith [show a * n * (n * ε) = a * ε * n ^ 2 by ring]
  have hC : a * ξ₁ / 4 * n ≤ a * ε * n ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ a * n / 4 by positivity)
    linarith [show a * n / 4 * (n * ε) = a * ε * n ^ 2 / 4 by ring,
      show a * n / 4 * ξ₁ = a * ξ₁ / 4 * n by ring]
  linarith

include hpos hanti hint hlog ha hα hαβ hm in
/-- **Lemma P34 of v71**: for every maximiser `ξ*` of `Φ` on `ξ ≥ 0` and every `ε₀ > 0` there
are `c, C, κ > 0` with `c·ε^κ·e^{Φ*/ε} ≤ T_{⌊ξ*/ε⌋} ≤ Σ_n T_n ≤ C·ε^{−κ}·e^{Φ*/ε}` for
`0 < ε ≤ ε₀` (and the series converges). -/
theorem laplaceSum_bounds {ξs : ℝ} (hξs : 0 ≤ ξs)
    (hmax : ∀ ξ, 0 ≤ ξ → lapPhi g a β ξ ≤ lapPhi g a β ξs) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      Summable (lapT g a b α β m ε) ∧
      c * ε ^ κ * Real.exp (lapPhi g a β ξs / ε) ≤ lapT g a b α β m ε ⌊ξs / ε⌋₊ ∧
      lapT g a b α β m ε ⌊ξs / ε⌋₊ ≤ ∑' n, lapT g a b α β m ε n ∧
      ∑' n, lapT g a b α β m ε n ≤ C * ε ^ (-κ) * Real.exp (lapPhi g a β ξs / ε) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hC := lap_C0_pos hpos hlog
  obtain ⟨K, hK, hKb⟩ := lap_err_le hpos hanti hint hlog hα hαβ ε₀
  set Ps := lapPhi g a β ξs with hPs
  have hPs0 : 0 ≤ Ps := by
    have := hmax 0 le_rfl
    simp only [lapPhi, lapG, mul_zero, intervalIntegral.integral_same, zero_div, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    linarith
  set Ginf := ∫ s in Ioi (0 : ℝ), g s with hGinf
  have hGinf0 : 0 ≤ Ginf := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ (hpos u hu).le
  have hGle : ∀ x, 0 ≤ x → lapG g x ≤ Ginf := fun x hx ↦ by
    rw [lapG, intervalIntegral.integral_of_le hx]
    exact setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u (hu : u ∈ Set.Ioi 0) ↦ (hpos u hu).le))
      (Eventually.of_forall fun u (hu : u ∈ Set.Ioc 0 x) ↦ (hu.1 : (0 : ℝ) < u))
  set ξ₁ := 1 + 4 * |b| * ε₀ / a + 2 * Ginf / (a * β) with hξ₁
  have hξ₁1 : 1 ≤ ξ₁ := by
    have : 0 ≤ 4 * |b| * ε₀ / a := by positivity
    have : 0 ≤ 2 * Ginf / (a * β) := by positivity
    linarith
  have hξ₁b : 4 * |b| * ε₀ / a ≤ ξ₁ := by
    have : 0 ≤ 2 * Ginf / (a * β) := by positivity
    linarith
  have hξ₁G : Ginf / β ≤ a * ξ₁ ^ 2 / 2 := by
    have h1 : 2 * Ginf / (a * β) ≤ ξ₁ := by
      have : 0 ≤ 4 * |b| * ε₀ / a := by positivity
      linarith
    have h2 : ξ₁ ≤ ξ₁ ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hβ]
    nlinarith [mul_pos ha hβ]
  set r := Real.exp (-(a * ξ₁ / 4)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set C := K * Real.exp (|b| * ξ₁) * (ξ₁ + ε₀ + ε₀ / (1 - r)) with hCdef
  have hCpos : 0 < C := by
    have : 0 < 1 - r := by linarith
    positivity
  clear_value Ps Ginf ξ₁ r C
  refine ⟨Real.exp (-(|b| * ξs)) / (K * ε₀), by positivity, C, hCpos, 3 * C₀ + 1, by positivity,
    fun ε hε hεε ↦ ?_⟩
  have hβε : 0 < β * ε := mul_pos hβ hε
  have hKε := hKb ε hε hεε
  have hGβε0 : 0 ≤ lapG g (β * ε) / (β * ε) := div_nonneg (lapG_nonneg hpos hint hβε.le) hβε.le
  have hg0 : 0 < g (α * ε) := hpos _ (mul_pos hα hε)
  -- the bound for each term
  set E := g (α * ε) + lapG g (β * ε) / (β * ε) with hE
  have hEexp : Real.exp E ≤ K * ε ^ (-(3 * C₀)) :=
    (Real.exp_le_exp.2 (by rw [hE]; linarith)).trans hKε
  set w : ℕ → ℝ := fun n ↦ (if (n : ℝ) * ε < ξ₁ then 1 else 0) + r ^ n with hw
  have hTle : ∀ n, lapT g a b α β m ε n ≤
      Real.exp E * Real.exp (|b| * ξ₁) * Real.exp (Ps / ε) * w n := by
    intro n
    have hup := (lap_logT_bounds (a := a) (b := b) hpos hanti hint hα hαβ hm hε n).2
    rw [lapT]
    have hw0 : 0 ≤ (if (n : ℝ) * ε < ξ₁ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases hn : (n : ℝ) * ε < ξ₁
    · have h1 : lapPhi g a β (n * ε) ≤ Ps := hmax _ (by positivity)
      have h2 : lapPhi g a β (n * ε) / ε ≤ Ps / ε := div_le_div_of_nonneg_right h1 hε.le
      have h3 : |b| * (n * ε) ≤ |b| * ξ₁ := mul_le_mul_of_nonneg_left hn.le (abs_nonneg b)
      calc _ ≤ Real.exp (E + |b| * ξ₁ + Ps / ε) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp E * Real.exp (|b| * ξ₁) * Real.exp (Ps / ε) * 1 := by
            rw [Real.exp_add, Real.exp_add, mul_one]
        _ ≤ _ := by
            gcongr
            simp only [hw, hn, ite_true]
            linarith [pow_nonneg hr0.le n]
    · push Not at hn
      have hn0 : 0 ≤ (n : ℝ) := n.cast_nonneg
      have hPhi : lapPhi g a β (n * ε) ≤ Ginf / β - a * (n * ε) ^ 2 := by
        rw [lapPhi]
        have := hGle (β * (n * ε)) (by positivity)
        have : lapG g (β * (n * ε)) / β ≤ Ginf / β := by gcongr
        linarith
      have key := lap_tail_key ha hε hε₀ hεε hn0 hn (by linarith) hξ₁b hξ₁G hPhi
      have hE0 : 0 ≤ E := by rw [hE]; linarith
      calc _ ≤ Real.exp (E + -(a * ξ₁ / 4) * n) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp E * 1 * 1 * r ^ n := by
            rw [Real.exp_add, hr, ← Real.exp_nat_mul]; ring_nf
        _ ≤ _ := by
            have h1 : 1 ≤ Real.exp (|b| * ξ₁) := Real.one_le_exp (by positivity)
            have h2 : 1 ≤ Real.exp (Ps / ε) := Real.one_le_exp (by positivity)
            have h3 : r ^ n ≤ w n := by simp only [hw]; linarith
            gcongr
  -- the sum of `w`
  set N := ⌈ξ₁ / ε⌉₊ with hN
  have hwind : ∀ n : ℕ, ((n : ℝ) * ε < ξ₁ ↔ n ∈ range N) := by
    intro n
    rw [Finset.mem_range, hN, Nat.lt_ceil, lt_div_iff₀ hε]
  have hsum1 : HasSum (fun n : ℕ ↦ if (n : ℝ) * ε < ξ₁ then (1 : ℝ) else 0) N := by
    have h : HasSum (fun n : ℕ ↦ if (n : ℝ) * ε < ξ₁ then (1 : ℝ) else 0)
        (∑ n ∈ range N, if (n : ℝ) * ε < ξ₁ then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [ite_eq_right_iff.2 (fun h ↦ absurd ((hwind n).1 h) hn)]
    convert h using 1
    rw [sum_congr rfl fun n hn ↦ ite_eq_left_of_eq_true _ _ (eq_true ((hwind n).2 hn))]
    simp
  have hsumw : HasSum w (N + (1 - r)⁻¹) := hsum1.add (hasSum_geometric_of_lt_one hr0.le hr1)
  have hT0 : ∀ n, 0 ≤ lapT g a b α β m ε n := fun n ↦ (Real.exp_pos _).le
  have hsumm : Summable (lapT g a b α β m ε) :=
    Summable.of_nonneg_of_le hT0 hTle (hsumw.summable.mul_left _)
  have hNle : (N : ℝ) ≤ ξ₁ / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨hsumm, ?_, ?_, ?_⟩
  · -- the lower bound
    set ns := ⌊ξs / ε⌋₊ with hns
    have hns1 : (ns : ℝ) * ε ≤ ξs := by
      rw [← le_div_iff₀ hε]; exact Nat.floor_le (by positivity)
    have hns2 : ξs < (ns : ℝ) * ε + ε := by
      have := Nat.lt_floor_add_one (ξs / ε)
      rw [div_lt_iff₀ hε] at this; linarith
    have hlow := (lap_logT_bounds (a := a) (b := b) hpos hanti hint hα hαβ hm hε ns).1
    have hPhi : Ps - lapG g (β * ε) / β ≤ lapPhi g a β (ns * ε) := by
      rw [hPs, lapPhi, lapPhi]
      have h1 : lapG g (β * ξs) ≤ lapG g (β * (ns * ε) + β * ε) :=
        lapG_mono hpos hint (by positivity) (by nlinarith)
      have h2 := lapG_add_sub_le hanti hint (x := β * (ns * ε)) (h := β * ε) (by positivity)
        hβε.le
      have h3 : -a * ξs ^ 2 ≤ -a * (ns * ε) ^ 2 := by
        have : (ns * ε) ^ 2 ≤ ξs ^ 2 := pow_le_pow_left₀ (by positivity) hns1 2
        nlinarith
      have : lapG g (β * ξs) / β - lapG g (β * ε) / β ≤ lapG g (β * (ns * ε)) / β := by
        rw [← sub_div]; gcongr; linarith
      linarith
    have hb : |b| * (ns * ε) ≤ |b| * ξs := mul_le_mul_of_nonneg_left hns1 (abs_nonneg b)
    have hD : ε ^ (3 * C₀) / K ≤
        Real.exp (-(g (α * ε) + 2 * (lapG g (β * ε) / (β * ε)))) := by
      rw [Real.exp_neg, div_le_iff₀ hK]
      have h := hKε
      rw [Real.rpow_neg hε.le] at h
      have hp : 0 < ε ^ (3 * C₀) := by positivity
      have hex := Real.exp_pos (g (α * ε) + 2 * (lapG g (β * ε) / (β * ε)))
      rw [inv_mul_eq_div, le_div_iff₀ hex]
      calc ε ^ (3 * C₀) * Real.exp (g (α * ε) + 2 * (lapG g (β * ε) / (β * ε)))
          ≤ ε ^ (3 * C₀) * (K * (ε ^ (3 * C₀))⁻¹) := by gcongr
        _ = K := by field_simp
    have hstep : Ps / ε - |b| * ξs - 2 * (lapG g (β * ε) / (β * ε)) - g (α * ε) ≤
        -a * ε * ns ^ 2 - b * ε * ns + ∑ k ∈ range (ns + m), g ((α + k * β) * ε) := by
      have : (Ps - lapG g (β * ε) / β) / ε ≤ lapPhi g a β (ns * ε) / ε :=
        div_le_div_of_nonneg_right hPhi hε.le
      have e : (Ps - lapG g (β * ε) / β) / ε = Ps / ε - lapG g (β * ε) / (β * ε) := by
        field_simp
      linarith
    calc Real.exp (-(|b| * ξs)) / (K * ε₀) * ε ^ (3 * C₀ + 1) * Real.exp (Ps / ε)
        ≤ Real.exp (-(|b| * ξs)) * (ε ^ (3 * C₀) / K) * Real.exp (Ps / ε) := by
          have : ε ^ (3 * C₀ + 1) ≤ ε ^ (3 * C₀) * ε₀ := by
            rw [Real.rpow_add hε, Real.rpow_one]; gcongr
          have hp : 0 < Real.exp (-(|b| * ξs)) := Real.exp_pos _
          have : Real.exp (-(|b| * ξs)) / (K * ε₀) * ε ^ (3 * C₀ + 1) ≤
              Real.exp (-(|b| * ξs)) * (ε ^ (3 * C₀) / K) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            calc Real.exp (-(|b| * ξs)) * ε ^ (3 * C₀ + 1)
                ≤ Real.exp (-(|b| * ξs)) * (ε ^ (3 * C₀) * ε₀) := by gcongr
              _ = _ := by field_simp
          gcongr
      _ ≤ Real.exp (-(|b| * ξs)) *
            Real.exp (-(g (α * ε) + 2 * (lapG g (β * ε) / (β * ε)))) * Real.exp (Ps / ε) := by
          gcongr
      _ = Real.exp (Ps / ε - |b| * ξs - 2 * (lapG g (β * ε) / (β * ε)) - g (α * ε)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ lapT g a b α β m ε ns := by rw [lapT]; exact Real.exp_le_exp.2 hstep
  · exact hsumm.le_tsum _ fun j _ ↦ hT0 j
  · -- the upper bound
    have hts : ∑' n, lapT g a b α β m ε n ≤
        Real.exp E * Real.exp (|b| * ξ₁) * Real.exp (Ps / ε) * (N + (1 - r)⁻¹) := by
      rw [← hsumw.tsum_eq, ← tsum_mul_left]
      exact hsumm.tsum_le_tsum hTle (hsumw.summable.mul_left _)
    have h1r : 0 < 1 - r := by linarith
    have hNb : (N : ℝ) + (1 - r)⁻¹ ≤ (ξ₁ + ε₀ + ε₀ / (1 - r)) * ε ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      have : (ξ₁ + ε₀ + ε₀ / (1 - r)) * ε⁻¹ = ξ₁ / ε + ε₀ / ε + ε₀ / (1 - r) / ε := by ring
      rw [this]
      have h1 : 1 ≤ ε₀ / ε := by rw [le_div_iff₀ hε]; linarith
      have h2 : (1 - r)⁻¹ ≤ ε₀ / (1 - r) / ε := by
        rw [div_div, mul_comm, ← div_div, inv_eq_one_div]
        exact div_le_div_of_nonneg_right h1 h1r.le
      linarith
    refine hts.trans ?_
    calc Real.exp E * Real.exp (|b| * ξ₁) * Real.exp (Ps / ε) * (N + (1 - r)⁻¹)
        ≤ K * ε ^ (-(3 * C₀)) * Real.exp (|b| * ξ₁) * Real.exp (Ps / ε) *
            ((ξ₁ + ε₀ + ε₀ / (1 - r)) * ε ^ (-(1 : ℝ))) := by
          have : 0 ≤ (N : ℝ) + (1 - r)⁻¹ := by positivity
          gcongr
      _ = C * ε ^ (-(3 * C₀ + 1)) * Real.exp (Ps / ε) := by
          rw [hCdef, show -(3 * C₀ + 1) = -(3 * C₀) + -(1 : ℝ) by ring, Real.rpow_add hε]
          ring

end

end QSeries.Analytic
