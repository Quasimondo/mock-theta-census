module

public import MockTheta.N77PV274G
import Mathlib.Tactic

/-!
# v274 Lemma P370 (ii): holomorphy of the kernels and their `∂/∂τ̄`

* closure of good kernels (`n77_pp_Good`) under sums, scalar multiples and products;
  monomials `t^a (log t)^m` are good with rate `0`;
* `n77_pp_good_cusp`: `(τ, u) ↦ (g⁰)^∨(τ − 2iu)` is good with a rate `c_g > 0`
  (`n77_pp_hstrip`: `|g|` is bounded on horizontal strips);
* `n77_pp_Iop_good`, `n77_pp_Pop_good`: the operators `I_{g⁰,ℓ}` and `P_ℓ` (type (E)) preserve
  goodness, with `∂/∂τ̄` as in Lemma P370 (ii);
* `n77_pp_KE_good`, `n77_pp_Ker_good`; the antiderivatives `P_{β,m}` (`n77_pp_antider`);
* `n77_pp_lemmaP370ii` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

/-! ### Closure properties -/

lemma n77_pp_good_mono {c c' : ℝ} {K : ℂ → ℝ → ℂ} (h : c' ≤ c) (hK : n77_pp_Good c K) :
    n77_pp_Good c' K := by
  obtain ⟨h1, h2, A, hA, hb⟩ := hK
  refine ⟨h1, h2, A, hA, fun δ hδ ↦ ?_⟩
  obtain ⟨C, hC, hCb⟩ := hb δ hδ
  refine ⟨C, hC, fun τ u hτ hu ↦ (hCb τ u hτ hu).trans ?_⟩
  have hu0 : 0 < u := by linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 2 * u - τ.im)]))
    (mul_nonneg hC (add_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)))

lemma n77_pp_sum_le_of_le {u A B : ℝ} (hu : 0 < u) (hAB : |A| ≤ B) :
    u ^ A + u ^ (-A) ≤ 2 * (u ^ B + u ^ (-B)) := by
  have h1 := n77_pp_rpow_le_sum hu hAB
  have h2 := n77_pp_rpow_le_sum hu (x := -A) (A := B) (by rwa [abs_neg])
  linarith

lemma n77_pp_good_add {c : ℝ} {K₁ K₂ : ℂ → ℝ → ℂ} (h₁ : n77_pp_Good c K₁)
    (h₂ : n77_pp_Good c K₂) : n77_pp_Good c (K₁ + K₂) := by
  obtain ⟨c₁, d₁, A₁, hA₁, b₁⟩ := h₁
  obtain ⟨c₂, d₂, A₂, hA₂, b₂⟩ := h₂
  refine ⟨c₁.add c₂, fun t ↦ (d₁ t).add (d₂ t), max A₁ A₂, le_max_of_le_left hA₁, fun δ hδ ↦ ?_⟩
  obtain ⟨C₁, hC₁, k₁⟩ := b₁ δ hδ
  obtain ⟨C₂, hC₂, k₂⟩ := b₂ δ hδ
  refine ⟨2 * (C₁ + C₂), by positivity, fun τ u hτ hu ↦ ?_⟩
  have hu0 : 0 < u := by linarith
  have e1 := n77_pp_sum_le_of_le hu0 (A := A₁) (B := max A₁ A₂)
    (by rw [abs_of_nonneg hA₁]; exact le_max_left _ _)
  have e2 := n77_pp_sum_le_of_le hu0 (A := A₂) (B := max A₁ A₂)
    (by rw [abs_of_nonneg hA₂]; exact le_max_right _ _)
  have hE := Real.exp_pos (-(c * (2 * u - τ.im)))
  have hs1 : 0 ≤ u ^ A₁ + u ^ (-A₁) := add_nonneg (Real.rpow_nonneg hu0.le _)
    (Real.rpow_nonneg hu0.le _)
  have hs2 : 0 ≤ u ^ A₂ + u ^ (-A₂) := add_nonneg (Real.rpow_nonneg hu0.le _)
    (Real.rpow_nonneg hu0.le _)
  calc ‖(K₁ + K₂) τ u‖ ≤ ‖K₁ τ u‖ + ‖K₂ τ u‖ := norm_add_le _ _
    _ ≤ C₁ * (u ^ A₁ + u ^ (-A₁)) * Real.exp (-(c * (2 * u - τ.im))) +
        C₂ * (u ^ A₂ + u ^ (-A₂)) * Real.exp (-(c * (2 * u - τ.im))) :=
        add_le_add (k₁ τ u hτ hu) (k₂ τ u hτ hu)
    _ ≤ C₁ * (2 * (u ^ max A₁ A₂ + u ^ (-max A₁ A₂))) * Real.exp (-(c * (2 * u - τ.im))) +
        C₂ * (2 * (u ^ max A₁ A₂ + u ^ (-max A₁ A₂))) * Real.exp (-(c * (2 * u - τ.im))) := by
        gcongr
    _ = _ := by ring

lemma n77_pp_good_smul {c : ℝ} {K : ℂ → ℝ → ℂ} (a : ℂ) (hK : n77_pp_Good c K) :
    n77_pp_Good c (a • K) := by
  obtain ⟨c₁, d₁, A, hA, b⟩ := hK
  refine ⟨continuousOn_const.mul c₁, fun t ↦ (d₁ t).const_mul a, A, hA, fun δ hδ ↦ ?_⟩
  obtain ⟨C, hC, k⟩ := b δ hδ
  refine ⟨‖a‖ * C, by positivity, fun τ u hτ hu ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
  calc ‖a‖ * ‖K τ u‖ ≤ ‖a‖ * (C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - τ.im)))) :=
        mul_le_mul_of_nonneg_left (k τ u hτ hu) (norm_nonneg _)
    _ = _ := by ring

lemma n77_pp_good_zero (c : ℝ) : n77_pp_Good c 0 :=
  ⟨continuousOn_const, fun _ ↦ differentiableOn_const _, 0, le_rfl, fun _ _ ↦
    ⟨0, le_rfl, fun τ u _ _ ↦ by simp⟩⟩

lemma n77_pp_good_mul {c₁ c₂ : ℝ} {K₁ K₂ : ℂ → ℝ → ℂ} (h₁ : n77_pp_Good c₁ K₁)
    (h₂ : n77_pp_Good c₂ K₂) : n77_pp_Good (c₁ + c₂) (fun τ u ↦ K₁ τ u * K₂ τ u) := by
  obtain ⟨e₁, d₁, A₁, hA₁, b₁⟩ := h₁
  obtain ⟨e₂, d₂, A₂, hA₂, b₂⟩ := h₂
  refine ⟨e₁.mul e₂, fun t ↦ (d₁ t).mul (d₂ t), A₁ + A₂, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨C₁, hC₁, k₁⟩ := b₁ δ hδ
  obtain ⟨C₂, hC₂, k₂⟩ := b₂ δ hδ
  refine ⟨4 * (C₁ * C₂), by positivity, fun τ u hτ hu ↦ ?_⟩
  have hu0 : 0 < u := by linarith
  have hp : (u ^ A₁ + u ^ (-A₁)) * (u ^ A₂ + u ^ (-A₂)) ≤
      4 * (u ^ (A₁ + A₂) + u ^ (-(A₁ + A₂))) := by
    have r1 := n77_pp_rpow_le_sum hu0 (x := A₁ + A₂) (A := A₁ + A₂)
      (by rw [abs_of_nonneg (by positivity)])
    have r2 := n77_pp_rpow_le_sum hu0 (x := A₁ - A₂) (A := A₁ + A₂)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have r3 := n77_pp_rpow_le_sum hu0 (x := -A₁ + A₂) (A := A₁ + A₂)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have r4 := n77_pp_rpow_le_sum hu0 (x := -A₁ - A₂) (A := A₁ + A₂)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    have e : (u ^ A₁ + u ^ (-A₁)) * (u ^ A₂ + u ^ (-A₂)) =
        u ^ (A₁ + A₂) + u ^ (A₁ - A₂) + u ^ (-A₁ + A₂) + u ^ (-A₁ - A₂) := by
      rw [show A₁ - A₂ = A₁ + -A₂ by ring, show -A₁ - A₂ = -A₁ + -A₂ by ring]
      simp only [Real.rpow_add hu0]
      ring
    rw [e]; linarith
  have hs1 : 0 ≤ u ^ A₁ + u ^ (-A₁) := add_nonneg (Real.rpow_nonneg hu0.le _)
    (Real.rpow_nonneg hu0.le _)
  have hs2 : 0 ≤ u ^ A₂ + u ^ (-A₂) := add_nonneg (Real.rpow_nonneg hu0.le _)
    (Real.rpow_nonneg hu0.le _)
  rw [norm_mul]
  calc ‖K₁ τ u‖ * ‖K₂ τ u‖
      ≤ (C₁ * (u ^ A₁ + u ^ (-A₁)) * Real.exp (-(c₁ * (2 * u - τ.im)))) *
        (C₂ * (u ^ A₂ + u ^ (-A₂)) * Real.exp (-(c₂ * (2 * u - τ.im)))) :=
        mul_le_mul (k₁ τ u hτ hu) (k₂ τ u hτ hu) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((u ^ A₁ + u ^ (-A₁)) * (u ^ A₂ + u ^ (-A₂))) *
        Real.exp (-((c₁ + c₂) * (2 * u - τ.im))) := by
        rw [show -((c₁ + c₂) * (2 * u - τ.im)) =
          -(c₁ * (2 * u - τ.im)) + -(c₂ * (2 * u - τ.im)) by ring, Real.exp_add]; ring
    _ ≤ C₁ * C₂ * (4 * (u ^ (A₁ + A₂) + u ^ (-(A₁ + A₂)))) *
        Real.exp (-((c₁ + c₂) * (2 * u - τ.im))) := by gcongr
    _ = _ := by ring

/-- Monomials `t^a (log t)^m` are good with rate `0`. -/
lemma n77_pp_good_mono_fun (a : ℝ) (m : ℕ) : n77_pp_Good 0 (n77_pp_mono a m) := by
  refine ⟨?_, fun t ↦ differentiableOn_const _, |a| + m, by positivity, fun δ hδ ↦
    ⟨2 ^ m * 2, by positivity, fun τ u hτ hu ↦ ?_⟩⟩
  · intro p hp
    have hp2 : p.2 ≠ 0 := by have := hp.1; have := hp.2; linarith
    refine ContinuousAt.continuousWithinAt ?_
    simp only [n77_pp_mono]
    refine continuous_ofReal.continuousAt.comp ?_
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hp2)).mul
      ((Real.continuousAt_log hp2).pow m)).comp continuous_snd.continuousAt
  · have hu0 : 0 < u := by linarith
    simp only [n77_pp_mono, norm_real, Real.norm_eq_abs, zero_mul, neg_zero, Real.exp_zero,
      mul_one]
    have h1 := n77_pp_mono_le a m hu0
    have r1 := n77_pp_rpow_le_sum hu0 (x := a + m) (A := |a| + m)
      (abs_le.2 ⟨by linarith [neg_abs_le a, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)],
        by linarith [le_abs_self a]⟩)
    have r2 := n77_pp_rpow_le_sum hu0 (x := a - m) (A := |a| + m)
      (abs_le.2 ⟨by linarith [neg_abs_le a], by
        linarith [le_abs_self a, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]⟩)
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith

/-! ### Bounds for modular forms on strips -/

/-- `|g|` is bounded on every horizontal strip `δ ≤ Im w ≤ A` (`δ > 0`). -/
lemma n77_pp_hstrip {g : ℂ → ℂ} {r : ℝ} (hg : n77_pp_HolMF g r) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ w : ℂ, δ ≤ w.im → w.im ≤ A → ‖g w‖ ≤ M := by
  obtain ⟨hd, ⟨h, κ, hh, -, -, hper⟩, -⟩ := hg
  have hn1 : ∀ z : ℂ, 0 < z.im → ‖g (z + h)‖ = ‖g z‖ := fun z hz ↦ by
    rw [hper z hz, norm_mul, show 2 * π * I * κ = ((2 * π * κ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have hn : ∀ n : ℕ, ∀ z : ℂ, 0 < z.im → ‖g (z + n * h)‖ = ‖g z‖ := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have : z + ((n + 1 : ℕ) : ℂ) * h = (z + n * h) + h := by push_cast; ring
      rw [this, hn1 _ (by simpa using hz), ih z hz]
  have hz : ∀ n : ℤ, ∀ z : ℂ, 0 < z.im → ‖g (z + n * h)‖ = ‖g z‖ := by
    intro n z hz
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact_mod_cast hn m z hz
    · have := hn m (z - m * h) (by simpa using hz)
      rw [sub_add_cancel] at this
      push_cast
      rw [show z + -(m : ℂ) * h = z - m * h by ring, this]
  set K := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) '' (Icc 0 h ×ˢ Icc δ A)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKH : K ⊆ {τ : ℂ | 0 < τ.im} := by
    rintro _ ⟨p, hp, rfl⟩
    change 0 < ((p.1 : ℂ) + p.2 * I).im
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, zero_add]
    exact lt_of_lt_of_le hδ (mem_prod.1 hp).2.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hKH)
  refine ⟨M, fun w hw1 hw2 ↦ ?_⟩
  set n := ⌊w.re / h⌋
  have hfl := Int.floor_le (w.re / h)
  have hfl2 := Int.lt_floor_add_one (w.re / h)
  set w' := w - n * h
  have hw'K : w' ∈ K := by
    refine ⟨(w'.re, w'.im), ⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp⟩
    · simp only [w', sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
        sub_zero]
      rw [le_div_iff₀ hh] at hfl; linarith
    · simp only [w', sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
        sub_zero]
      rw [div_lt_iff₀ hh] at hfl2; linarith
    · simpa [w'] using hw1
    · simpa [w'] using hw2
  have hw' : 0 < w'.im := by simp only [w']; simpa using lt_of_lt_of_le hδ hw1
  have := hz n w' hw'
  rw [(show w' + n * h = w by simp [w'])] at this
  rw [this]
  exact hM w' hw'K

/-- `|g⁰(w)| ≤ C_δ e^{−c Im w}` for `Im w ≥ δ`. -/
lemma n77_pp_cusp0_bound {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0 g₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, δ ≤ w.im →
      ‖g₀ w‖ ≤ C * Real.exp (-(c * w.im)) := by
  obtain ⟨g, r, a₀, hgm, ha, hg₀⟩ := hg
  obtain ⟨C₁, c₁, A₀, hc₁, hdec⟩ := n77_pp_decay_of_tendsto hgm ha
  refine ⟨c₁, hc₁, fun δ hδ ↦ ?_⟩
  obtain ⟨M, hM⟩ := n77_pp_hstrip hgm (A := A₀) hδ
  refine ⟨|C₁| + (|M| + ‖a₀‖) * Real.exp (c₁ * |A₀|), by positivity, fun w hw ↦ ?_⟩
  rw [hg₀]
  have hE := Real.exp_pos (-(c₁ * w.im))
  rcases le_total A₀ w.im with h | h
  · have := hdec w h
    have h2 : 0 ≤ (|M| + ‖a₀‖) * Real.exp (c₁ * |A₀|) * Real.exp (-(c₁ * w.im)) := by
      positivity
    nlinarith [le_abs_self C₁]
  · have h1 : ‖g w - a₀‖ ≤ |M| + ‖a₀‖ := by
      have := hM w hw h
      linarith [norm_sub_le (g w) a₀, le_abs_self M]
    have h2 : 1 ≤ Real.exp (c₁ * |A₀|) * Real.exp (-(c₁ * w.im)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [le_abs_self A₀]
    have h3 : 0 ≤ |C₁| * Real.exp (-(c₁ * w.im)) := by positivity
    nlinarith [norm_nonneg a₀, abs_nonneg M]

/-- `(τ, u) ↦ (g⁰)^∨(τ − 2iu) = \overline{g⁰(\overline{τ − 2iu})}` is good with a rate `> 0`. -/
lemma n77_pp_good_cusp {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0 g₀) :
    ∃ c : ℝ, 0 < c ∧ n77_pp_Good c (fun τ u ↦ conj (g₀ (conj (τ - 2 * I * u)))) := by
  obtain ⟨c, hc, hb⟩ := n77_pp_cusp0_bound hg
  obtain ⟨g, r, a₀, hgm, ha, hg₀⟩ := hg
  have hg₀f : g₀ = fun z ↦ g z - a₀ := funext hg₀
  have hdiff : DifferentiableOn ℂ g₀ {τ : ℂ | 0 < τ.im} := by
    rw [hg₀f]; exact hgm.1.sub_const _
  have him : ∀ (τ : ℂ) (u : ℝ), (conj (τ - 2 * I * u)).im = 2 * u - τ.im := fun τ u ↦ by
    simp; ring
  refine ⟨c, hc, ?_, fun u ↦ ?_, 0, le_rfl, fun δ hδ ↦ ?_⟩
  · intro p hp
    have hp' : 0 < (conj (p.1 - 2 * I * p.2)).im := by rw [him]; linarith [hp.2]
    refine ContinuousAt.continuousWithinAt ?_
    refine continuous_conj.continuousAt.comp ?_
    refine ContinuousAt.comp (g := g₀) ?_ (by fun_prop)
    exact (hdiff.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds
      hp')).continuousAt
  · intro τ hτ
    have hw : 0 < (conj (τ - 2 * I * u)).im := by rw [him]; linarith [hτ.2]
    have h1 : DifferentiableAt ℂ g₀ (conj (τ - 2 * I * u)) :=
      hdiff.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hw)
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    have h3 : DifferentiableAt ℂ (fun τ : ℂ ↦ τ - 2 * I * u) τ := by fun_prop
    exact (h2.comp τ h3).differentiableWithinAt
  · obtain ⟨C, hC, hCb⟩ := hb δ hδ
    refine ⟨C, hC, fun τ u hτ hu ↦ ?_⟩
    have hu0 : 0 < u := by linarith
    rw [Complex.norm_conj]
    have := hCb (conj (τ - 2 * I * u)) (by rw [him]; linarith)
    rw [him] at this
    simp only [neg_zero, Real.rpow_zero]
    nlinarith [Real.exp_pos (-(c * (2 * u - τ.im)))]

/-! ### The operators `I_{g⁰,ℓ}` and `P_ℓ` -/

lemma n77_pp_conj_w (τ : ℂ) : conj (τ - 2 * I * (τ.im : ℂ)) = τ := by
  apply Complex.ext <;> simp; ring

/-- `I_{g⁰,ℓ}` maps good kernels (rate `c ≥ 0`) to good kernels of a rate `> 0`, and
`∂/∂τ̄ I_{g⁰,ℓ}[K](τ; y) = y^{−ℓ} \overline{g⁰(τ)} K(τ; y)`. -/
lemma n77_pp_Iop_good {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0 g₀) (ℓ : ℝ) {c : ℝ} {K : ℂ → ℝ → ℂ}
    (hc : 0 ≤ c) (hK : n77_pp_Good c K) :
    ∃ c' : ℝ, 0 < c' ∧ n77_pp_Good c' (n77_pp_Iop g₀ ℓ K) ∧ ∀ τ₀ : ℂ, 0 < τ₀.im →
      DifferentiableAt ℝ (fun τ ↦ n77_pp_Iop g₀ ℓ K τ τ.im) τ₀ ∧
      n77_pp_dbar (fun τ ↦ n77_pp_Iop g₀ ℓ K τ τ.im) τ₀ =
        ((τ₀.im ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ τ₀) * K τ₀ τ₀.im := by
  obtain ⟨cg, hcg, hG⟩ := n77_pp_good_cusp hg
  have hφ := n77_pp_good_mul (n77_pp_good_mul (n77_pp_good_mono_fun (-ℓ) 0) hG) hK
  have hpos : 0 < 0 + cg + c := by linarith
  obtain ⟨h1, h2⟩ := n77_pp_core hpos hφ
  have hI : n77_pp_Iop g₀ ℓ K = fun τ t ↦ 2 * I * ∫ u in Ioi t,
      n77_pp_mono (-ℓ) 0 τ u * conj (g₀ (conj (τ - 2 * I * u))) * K τ u := by
    funext τ t; simp only [n77_pp_Iop, n77_pp_mono, pow_zero, mul_one]
  refine ⟨_, hpos, hI ▸ h1, fun τ₀ h0 ↦ ?_⟩
  obtain ⟨d1, d2⟩ := h2 τ₀ h0
  rw [hI]
  refine ⟨d1, ?_⟩
  rw [d2, n77_pp_conj_w]
  simp [n77_pp_mono]

/-- `P_ℓ` maps good kernels of rate `c > 0` to good kernels of rate `c`, and
`∂/∂τ̄ P_ℓ[K](τ; y) = y^{−ℓ} K(τ; y)`. -/
lemma n77_pp_Pop_good (ℓ : ℝ) {c : ℝ} {K : ℂ → ℝ → ℂ} (hc : 0 < c) (hK : n77_pp_Good c K) :
    n77_pp_Good c (n77_pp_Pop ℓ K) ∧ ∀ τ₀ : ℂ, 0 < τ₀.im →
      DifferentiableAt ℝ (fun τ ↦ n77_pp_Pop ℓ K τ τ.im) τ₀ ∧
      n77_pp_dbar (fun τ ↦ n77_pp_Pop ℓ K τ τ.im) τ₀ = ((τ₀.im ^ (-ℓ) : ℝ) : ℂ) * K τ₀ τ₀.im := by
  have hφ := n77_pp_good_mul (n77_pp_good_mono_fun (-ℓ) 0) hK
  rw [zero_add] at hφ
  obtain ⟨h1, h2⟩ := n77_pp_core hc hφ
  have hP : n77_pp_Pop ℓ K = fun τ t ↦ 2 * I * ∫ u in Ioi t, n77_pp_mono (-ℓ) 0 τ u * K τ u := by
    funext τ t; simp only [n77_pp_Pop, n77_pp_mono, pow_zero, mul_one]
  refine ⟨hP ▸ h1, fun τ₀ h0 ↦ ?_⟩
  obtain ⟨d1, d2⟩ := h2 τ₀ h0
  rw [hP]
  refine ⟨d1, ?_⟩
  rw [d2]
  simp [n77_pp_mono]

lemma n77_pp_KE_good {K : ℂ → ℝ → ℂ} (hK : n77_pp_KE K) : ∃ c : ℝ, 0 < c ∧ n77_pp_Good c K := by
  induction hK with
  | @Imono g₀ ℓ a m hg =>
    obtain ⟨c', hc', h, -⟩ := n77_pp_Iop_good hg ℓ le_rfl (n77_pp_good_mono_fun a m)
    exact ⟨c', hc', h⟩
  | @IE g₀ ℓ K hg _ ih =>
    obtain ⟨c, hc, hK⟩ := ih
    obtain ⟨c', hc', h, -⟩ := n77_pp_Iop_good hg ℓ hc.le hK
    exact ⟨c', hc', h⟩
  | @PE ℓ K _ ih =>
    obtain ⟨c, hc, hK⟩ := ih
    exact ⟨c, hc, (n77_pp_Pop_good ℓ hc hK).1⟩

/-- The span of the type (E) kernels. -/
def n77_pp_SpanE : Submodule ℂ (ℂ → ℝ → ℂ) := Submodule.span ℂ {K | n77_pp_KE K}

/-- The span of the monomials `t^a (log t)^m`. -/
def n77_pp_SpanP : Submodule ℂ (ℂ → ℝ → ℂ) :=
  Submodule.span ℂ (range fun p : ℝ × ℕ ↦ n77_pp_mono p.1 p.2)

lemma n77_pp_spanE_good {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_SpanE) :
    ∃ c : ℝ, 0 < c ∧ n77_pp_Good c K := by
  induction hK using Submodule.span_induction with
  | mem K hK => exact n77_pp_KE_good hK
  | zero => exact ⟨1, one_pos, n77_pp_good_zero 1⟩
  | add K₁ K₂ _ _ h₁ h₂ =>
    obtain ⟨c₁, hc₁, k₁⟩ := h₁
    obtain ⟨c₂, hc₂, k₂⟩ := h₂
    exact ⟨min c₁ c₂, lt_min hc₁ hc₂, n77_pp_good_add (n77_pp_good_mono (min_le_left _ _) k₁)
      (n77_pp_good_mono (min_le_right _ _) k₂)⟩
  | smul a K _ h =>
    obtain ⟨c, hc, k⟩ := h
    exact ⟨c, hc, n77_pp_good_smul a k⟩

lemma n77_pp_spanP_good {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_SpanP) : n77_pp_Good 0 K := by
  induction hK using Submodule.span_induction with
  | mem K hK => obtain ⟨⟨a, m⟩, rfl⟩ := hK; exact n77_pp_good_mono_fun a m
  | zero => exact n77_pp_good_zero 0
  | add K₁ K₂ _ _ h₁ h₂ => exact n77_pp_good_add h₁ h₂
  | smul a K _ h => exact n77_pp_good_smul a h

lemma n77_pp_spanP_const {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_SpanP) (τ τ' : ℂ) (t : ℝ) :
    K τ t = K τ' t := by
  induction hK using Submodule.span_induction with
  | mem K hK => obtain ⟨⟨a, m⟩, rfl⟩ := hK; rfl
  | zero => rfl
  | add K₁ K₂ _ _ h₁ h₂ => simp [h₁, h₂]
  | smul a K _ h => simp [h]

lemma n77_pp_Ker_good {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_Ker) : n77_pp_Good 0 K := by
  induction hK using Submodule.span_induction with
  | mem K hK =>
    rcases hK with hK | ⟨⟨a, m⟩, rfl⟩
    · obtain ⟨c, hc, h⟩ := n77_pp_KE_good hK
      exact n77_pp_good_mono hc.le h
    · exact n77_pp_good_mono_fun a m
  | zero => exact n77_pp_good_zero 0
  | add K₁ K₂ _ _ h₁ h₂ => exact n77_pp_good_add h₁ h₂
  | smul a K _ h => exact n77_pp_good_smul a h

/-! ### The antiderivatives `P_{β,m}` -/

lemma n77_pp_hasDeriv_mono (a : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ n77_pp_mono a (n + 1) 0 s)
      (a * n77_pp_mono (a - 1) (n + 1) 0 t + (n + 1 : ℂ) * n77_pp_mono (a - 1) n 0 t) t := by
  have h1 := Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.ne')
  have h2 := (Real.hasDerivAt_log ht.ne').pow (n + 1)
  have h3 := (h1.mul h2).ofReal_comp
  convert h3 using 1
  · funext s; simp [n77_pp_mono]
  simp only [n77_pp_mono, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
  rw [Real.rpow_sub_one ht.ne']
  push_cast
  field_simp

lemma n77_pp_hasDeriv_mono0 (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ n77_pp_mono a 0 0 s) (a * n77_pp_mono (a - 1) 0 0 t) t := by
  have h3 := (Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.ne')).ofReal_comp
  convert h3 using 1
  · funext s; simp [n77_pp_mono]
  · simp [n77_pp_mono]

/-- For every `β`, `m` there is `R` in the span of the monomials with
`∂_t R(τ; t) = t^β (log t)^m` (`R = P_{β,m}`). -/
lemma n77_pp_antider (β : ℝ) (m : ℕ) : ∃ R ∈ n77_pp_SpanP, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s ↦ R 0 s) (n77_pp_mono β m 0 t) t := by
  have hmem : ∀ a n, n77_pp_mono a n ∈ n77_pp_SpanP := fun a n ↦
    Submodule.subset_span ⟨(a, n), rfl⟩
  by_cases hβ : β = -1
  · subst hβ
    refine ⟨((m + 1 : ℕ) : ℂ)⁻¹ • n77_pp_mono 0 (m + 1), Submodule.smul_mem _ _ (hmem 0 (m + 1)),
      fun t ht ↦ ?_⟩
    have := (n77_pp_hasDeriv_mono 0 m ht).const_mul (((m + 1 : ℕ) : ℂ)⁻¹)
    convert this using 1
    simp only [n77_pp_mono, zero_sub, Real.rpow_neg_one]
    push_cast
    field_simp
    ring
  · have hβ1 : (β + 1 : ℂ) ≠ 0 := by
      intro h; apply hβ; have := congrArg re h; simp at this; linarith
    induction m with
    | zero =>
      refine ⟨((β + 1 : ℝ) : ℂ)⁻¹ • n77_pp_mono (β + 1) 0,
        Submodule.smul_mem _ _ (hmem _ 0), fun t ht ↦ ?_⟩
      have := (n77_pp_hasDeriv_mono0 (β + 1) ht).const_mul (((β + 1 : ℝ) : ℂ)⁻¹)
      convert this using 1
      simp only [add_sub_cancel_right]
      push_cast
      field_simp
    | succ m ih =>
      obtain ⟨R, hR, hd⟩ := ih
      refine ⟨((β + 1 : ℝ) : ℂ)⁻¹ • (n77_pp_mono (β + 1) (m + 1) - ((m + 1 : ℕ) : ℂ) • R),
        Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem _ _) (Submodule.smul_mem _ _ hR)),
        fun t ht ↦ ?_⟩
      have := ((n77_pp_hasDeriv_mono (β + 1) m ht).sub
        ((hd t ht).const_mul ((m + 1 : ℕ) : ℂ))).const_mul (((β + 1 : ℝ) : ℂ)⁻¹)
      convert this using 1
      simp only [add_sub_cancel_right]
      push_cast
      field_simp
      ring

/-- `∂/∂τ̄ [−2i R(Im τ)] = R′(Im τ)`. -/
lemma n77_pp_dbar_P {R : ℂ → ℝ → ℂ} (hR : R ∈ n77_pp_SpanP) {q : ℝ → ℂ} {τ₀ : ℂ}
    (hd : HasDerivAt (fun s ↦ R 0 s) (q τ₀.im) τ₀.im) :
    DifferentiableAt ℝ (fun τ ↦ -2 * I * R τ τ.im) τ₀ ∧
      n77_pp_dbar (fun τ ↦ -2 * I * R τ τ.im) τ₀ = q τ₀.im := by
  have he : (fun τ : ℂ ↦ -2 * I * R τ τ.im) = fun τ ↦ (fun s ↦ -2 * I * R 0 s) τ.im := by
    funext τ; rw [n77_pp_spanP_const hR τ 0]
  have hF := n77_pp_hasFDeriv_im (hd.const_mul (-2 * I))
  rw [he]
  refine ⟨hF.differentiableAt, ?_⟩
  rw [n77_pp_dbar_of_hasFDerivAt hF]
  simp only [(n77_pp_im_apply _).1, (n77_pp_im_apply _).2]
  linear_combination (-q τ₀.im) * I_mul_I

/-- **Lemma P370 (ii)** (v274). For every kernel `K` and `t > 0`, `τ ↦ K(τ; t)` is holomorphic
on `U_t = {0 < Im τ < 2t}`; and, at `t = y = Im τ`,
`∂/∂τ̄ I_{g⁰,ℓ}[K](τ; y) = y^{−ℓ} \overline{g⁰(τ)} K(τ; y)`,
`∂/∂τ̄ P_ℓ[K](τ; y) = y^{−ℓ} K(τ; y)` (for `K` of type (E) the integral; for
`K = t^a (log t)^m` of type (P), `P_ℓ[K] = −2i P_{a−ℓ,m}(t)` with `P_{a−ℓ,m}` in the span of
the monomials).

Scope: the kernels are those of `n77_pp_Ker` (the span of the monomials and of the type (E)
kernels `n77_pp_KE`, which contains every `𝒦^d`); `∂/∂τ̄` is `n77_pp_dbar` (the functions are
real differentiable on `ℍ`); `g⁰ = g − g(∞)` with `g` as in `n77_pp_lemmaP370i`. For type (P)
the antiderivative is given by existence in the span (`n77_pp_antider`), not by the explicit
formula of the text.

[formalises: v274 Lemma P370 (ii)] -/
theorem n77_pp_lemmaP370ii :
    (∀ K ∈ n77_pp_Ker, ∀ t : ℝ, DifferentiableOn ℂ (fun τ ↦ K τ t) (n77_pp_U t)) ∧
    (∀ (g₀ : ℂ → ℂ) (ℓ : ℝ), n77_pp_Cusp0 g₀ → ∀ K ∈ n77_pp_Ker,
      (∀ t : ℝ, DifferentiableOn ℂ (fun τ ↦ n77_pp_Iop g₀ ℓ K τ t) (n77_pp_U t)) ∧
      ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ (fun τ ↦ n77_pp_Iop g₀ ℓ K τ τ.im) τ ∧
        n77_pp_dbar (fun τ ↦ n77_pp_Iop g₀ ℓ K τ τ.im) τ =
          ((τ.im ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ τ) * K τ τ.im) ∧
    (∀ (ℓ : ℝ) (K : ℂ → ℝ → ℂ), n77_pp_KE K →
      (∀ t : ℝ, DifferentiableOn ℂ (fun τ ↦ n77_pp_Pop ℓ K τ t) (n77_pp_U t)) ∧
      ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ (fun τ ↦ n77_pp_Pop ℓ K τ τ.im) τ ∧
        n77_pp_dbar (fun τ ↦ n77_pp_Pop ℓ K τ τ.im) τ = ((τ.im ^ (-ℓ) : ℝ) : ℂ) * K τ τ.im) ∧
    (∀ (ℓ a : ℝ) (m : ℕ), ∃ R ∈ n77_pp_SpanP, ∀ τ : ℂ, 0 < τ.im →
      DifferentiableAt ℝ (fun τ ↦ -2 * I * R τ τ.im) τ ∧
      n77_pp_dbar (fun τ ↦ -2 * I * R τ τ.im) τ =
        ((τ.im ^ (-ℓ) : ℝ) : ℂ) * n77_pp_mono a m τ τ.im) := by
  refine ⟨fun K hK ↦ (n77_pp_Ker_good hK).2.1, fun g₀ ℓ hg K hK ↦ ?_, fun ℓ K hK ↦ ?_,
    fun ℓ a m ↦ ?_⟩
  · obtain ⟨c', -, h, hd⟩ := n77_pp_Iop_good hg ℓ le_rfl (n77_pp_Ker_good hK)
    exact ⟨h.2.1, hd⟩
  · obtain ⟨c, hc, h⟩ := n77_pp_KE_good hK
    obtain ⟨h1, h2⟩ := n77_pp_Pop_good ℓ hc h
    exact ⟨h1.2.1, h2⟩
  · obtain ⟨R, hR, hd⟩ := n77_pp_antider (a - ℓ) m
    refine ⟨R, hR, fun τ hτ ↦ ?_⟩
    obtain ⟨d1, d2⟩ := n77_pp_dbar_P hR (q := fun s ↦ n77_pp_mono (a - ℓ) m 0 s) (hd τ.im hτ)
    refine ⟨d1, d2.trans ?_⟩
    simp only [n77_pp_mono]
    rw [sub_eq_add_neg, Real.rpow_add hτ]
    push_cast
    ring

end MockTheta.N77

end
