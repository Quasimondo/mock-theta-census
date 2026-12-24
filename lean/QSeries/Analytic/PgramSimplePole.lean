module

public import QSeries.Analytic.QuadCauchy
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

/-!
# Simple poles: local bounds and the residue theorem on parallelograms

* `tendsto_sub_mul_of_meromorphicOrderAt_ge`: if `f` is meromorphic at `y` with
  `meromorphicOrderAt f y ≥ −1` (at most a simple pole), then `(z − y)·f(z)` has a limit as
  `z → y`, `z ≠ y`.
* `exists_bound_on_compact_of_locally_bounded`: a function that is bounded above near every
  point of a compact set is bounded above on it.
* `pgramInt_eq_sum_residues_of_tendsto`: **the residue theorem on a parallelogram for simple
  poles.** If `f` is complex differentiable at every point of the closed parallelogram
  `y₀ + [0,S]e₁ + [0,T]e₂` (`Im(e₂/e₁) > 0`) except a finite set of interior points `p`, at each
  of which `(z − p)·f(z) → R(p)`, then the boundary integral of `f` is `2πi·Σ_p R(p)`. The proof
  is that of `pgramInt_div_eq_sum_residues`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval Real

/-- At a pole that is at most simple, `(z − y)·f(z)` has a limit. -/
theorem tendsto_sub_mul_of_meromorphicOrderAt_ge {f : ℂ → ℂ} {y : ℂ} (hf : MeromorphicAt f y)
    (ho : -1 ≤ meromorphicOrderAt f y) :
    ∃ L : ℂ, Tendsto (fun z ↦ (z - y) * f z) (𝓝[≠] y) (𝓝 L) := by
  by_cases htop : meromorphicOrderAt f y = ⊤
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with z hz
    simp [hz]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
  obtain ⟨g, hg, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
  have hn1 : -1 ≤ n := by
    rw [← hn] at ho
    exact WithTop.coe_le_coe.1 ho
  set p := (n + 1).toNat with hp
  have hpn : ((p : ℕ) : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨(y - y) ^ p * g y, ?_⟩
  have hc : ContinuousAt (fun z ↦ (z - y) ^ p * g z) y :=
    ((continuousAt_id.sub continuousAt_const).pow p).mul hg.continuousAt
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hfg, self_mem_nhdsWithin] with z hz hzy
  have hzy' : z - y ≠ 0 := sub_ne_zero.2 hzy
  rw [hz, smul_eq_mul, ← mul_assoc, ← zpow_one_add₀ hzy', add_comm, ← hpn, zpow_natCast]

/-- Locally bounded above on a compact set implies bounded above. -/
theorem exists_bound_on_compact_of_locally_bounded {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ∀ y ∈ K, ∃ C : ℝ, ∀ᶠ z in 𝓝 y, f z ≤ C) :
    ∃ C : ℝ, ∀ z ∈ K, f z ≤ C := by
  choose! C hC using hf
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun y ↦ {z | f z ≤ C y}) hC
  refine ⟨∑ y ∈ t, max 0 (C y), fun z hz ↦ ?_⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hz)
  calc f z ≤ C y := hzy
    _ ≤ max 0 (C y) := le_max_right _ _
    _ ≤ ∑ y ∈ t, max 0 (C y) :=
      Finset.single_le_sum (f := fun y ↦ max 0 (C y)) (fun _ _ ↦ le_max_left _ _) hy

/-- **The residue theorem on a parallelogram for simple poles.** -/
theorem pgramInt_eq_sum_residues_of_tendsto {f R : ℂ → ℂ} {y₀ e₁ e₂ : ℂ} {S T : ℝ}
    (he : 0 < (e₂ / e₁).im) (hS : 0 ≤ S) (hT : 0 ≤ T) (Z : Finset (ℝ × ℝ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 < S ∧ 0 < z.2 ∧ z.2 < T)
    (hd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s, t) ∉ Z →
      DifferentiableAt ℂ f (y₀ + s * e₁ + t * e₂))
    (hres : ∀ z ∈ Z, Tendsto (fun w ↦ (w - (y₀ + z.1 * e₁ + z.2 * e₂)) * f w)
      (𝓝[≠] (y₀ + z.1 * e₁ + z.2 * e₂)) (𝓝 (R (y₀ + z.1 * e₁ + z.2 * e₂)))) :
    pgramInt f y₀ e₁ e₂ S T = 2 * π * I * ∑ z ∈ Z, R (y₀ + z.1 * e₁ + z.2 * e₂) := by
  set pt : ℝ × ℝ → ℂ := fun z ↦ y₀ + z.1 * e₁ + z.2 * e₂ with hpt
  have he₁ : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he
  have hinj : Function.Injective pt := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [hpt] at h
    have h1 : ((s - s' : ℝ) : ℂ) + ((t - t' : ℝ) : ℂ) * (e₂ / e₁) = 0 := by
      have : ((s - s' : ℝ) : ℂ) * e₁ + ((t - t' : ℝ) : ℂ) * e₂ = 0 := by
        push_cast; linear_combination h
      field_simp; linear_combination this
    have h2 := congrArg Complex.im h1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero,
      zero_im] at h2
    have ht : t - t' = 0 := (mul_eq_zero.1 h2).resolve_right he.ne'
    have h3 := congrArg Complex.re h1
    simp only [add_re, ofReal_re, mul_re, ofReal_im, ht, zero_mul, sub_zero, add_zero,
      zero_re] at h3
    simp only [Prod.mk.injEq]; constructor <;> linarith
  set P : Finset ℂ := Z.image pt with hP
  set h : ℂ → ℂ := fun y ↦ f y - ∑ c ∈ P, R c * (y - c)⁻¹ with hh
  set h' : ℂ → ℂ := fun y ↦ if y ∈ P then limUnder (𝓝[≠] y) h else h y with hh'
  have hPc : IsClosed (P : Set ℂ) := P.finite_toSet.isClosed
  have hmemP : ∀ s t, pt (s, t) ∈ P → (s, t) ∈ Z := fun s t hm ↦ by
    obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hm
    rw [hinj hze] at hz; exact hz
  have hdP : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, pt (s, t) ∉ P → DifferentiableAt ℂ f (pt (s, t)) :=
    fun s hs t ht hnP ↦ hd s hs t ht fun hz ↦ hnP (Finset.mem_image_of_mem pt hz)
  have hdh : ∀ y, y ∉ P → DifferentiableAt ℂ f y → DifferentiableAt ℂ h y := fun y hy hfy ↦ by
    refine hfy.sub (DifferentiableAt.fun_sum fun c hc ↦ ?_)
    refine (differentiableAt_const _).mul ((differentiableAt_id.sub_const c).inv ?_)
    exact sub_ne_zero.2 fun e ↦ hy (by simp only [id] at e; rw [e]; exact hc)
  have hdiff : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, DifferentiableAt ℂ h' (y₀ + s * e₁ + t * e₂) := by
    intro s hs t ht
    by_cases hy : pt (s, t) ∈ P
    · change DifferentiableAt ℂ h' (pt (s, t))
      set y := pt (s, t) with hy_def
      have hzst := hmemP s t hy
      have hRy := hres _ hzst
      have hint := hZ _ hzst
      -- near `y`, `f` is differentiable off `y` and no other point of `P` is close
      have ev2 : ∀ᶠ z in 𝓝[≠] y, z ∉ P := by
        have hc : IsClosed ((P.erase y : Finset ℂ) : Set ℂ) := (P.erase y).finite_toSet.isClosed
        have := hc.isOpen_compl.mem_nhds (show y ∉ ((P.erase y : Finset ℂ) : Set ℂ) by simp)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hzy
        intro hzP; exact hz (Finset.mem_erase.2 ⟨hzy, hzP⟩)
      -- the open parallelogram is a neighbourhood of `y`
      have hopen : ∀ᶠ z in 𝓝 y, ∃ s' ∈ Icc 0 S, ∃ t' ∈ Icc 0 T, z = pt (s', t') := by
        set w := e₂ / e₁ with hw
        have hwim : w.im ≠ 0 := he.ne'
        set τ : ℂ → ℝ := fun z ↦ (e₁⁻¹ * (z - y₀)).im / w.im with hτ
        set σ : ℂ → ℝ := fun z ↦ (e₁⁻¹ * (z - y₀)).re - τ z * w.re with hσ
        have hcoord : ∀ z : ℂ, z = pt (σ z, τ z) := fun z ↦ by
          have hu : e₁⁻¹ * (z - y₀) = ((σ z : ℝ) : ℂ) + ((τ z : ℝ) : ℂ) * w := by
            apply Complex.ext
            · simp only [hσ, hτ, add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
              ring
            · simp only [hτ, add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero,
                zero_add]
              field_simp
          have hz : z = y₀ + e₁ * (e₁⁻¹ * (z - y₀)) := by field_simp; ring
          rw [hu] at hz
          conv_lhs => rw [hz]
          simp only [hpt]
          rw [hw]
          field_simp
          ring
        have hct : Continuous τ := by simp only [hτ]; fun_prop
        have hcs : Continuous σ := by simp only [hσ]; fun_prop
        have hys : σ y = s ∧ τ y = t := by
          have := hinj (hcoord y).symm
          simp only [Prod.mk.injEq] at this
          exact this
        have h1 := hcs.continuousAt.eventually (Ioo_mem_nhds (a := 0) (b := S)
          (by rw [hys.1]; exact hint.1) (by rw [hys.1]; exact hint.2.1))
        have h2 := hct.continuousAt.eventually (Ioo_mem_nhds (a := 0) (b := T)
          (by rw [hys.2]; exact hint.2.2.1) (by rw [hys.2]; exact hint.2.2.2))
        filter_upwards [h1, h2] with z hz1 hz2
        exact ⟨_, Ioo_subset_Icc_self hz1, _, Ioo_subset_Icc_self hz2, hcoord z⟩
      have ev1 : ∀ᶠ z in 𝓝[≠] y, DifferentiableAt ℂ f z := by
        filter_upwards [nhdsWithin_le_nhds hopen, ev2] with z hz hzP
        obtain ⟨s', hs', t', ht', rfl⟩ := hz
        exact hdP s' hs' t' ht' hzP
      obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ ball y ε, z ≠ y →
          DifferentiableAt ℂ f z ∧ z ∉ P := by
        have := ev1.and ev2
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
        obtain ⟨ε, hε, h⟩ := this
        exact ⟨ε, hε, fun z hz hzy ↦ h hz hzy⟩
      have hdon : DifferentiableOn ℂ h (ball y ε \ {y}) := fun z hz ↦
        (hdh z (hball z hz.1 hz.2).2 (hball z hz.1 hz.2).1).differentiableWithinAt
      have hsum : ∀ z, ∑ c ∈ P, R c * (z - c)⁻¹ =
          R y * (z - y)⁻¹ + ∑ c ∈ P.erase y, R c * (z - c)⁻¹ := fun z ↦
        (Finset.add_sum_erase P _ hy).symm
      have key : ∀ᶠ z in 𝓝[≠] y, (h z - h y) / (z - y)⁻¹ = ((z - y) * f z - R y) -
          (z - y) * ∑ c ∈ P.erase y, R c * (z - c)⁻¹ - h y * (z - y) := by
        filter_upwards [self_mem_nhdsWithin] with z hzy
        have hzy' : z - y ≠ 0 := sub_ne_zero.2 hzy
        have e : h z = f z - (R y * (z - y)⁻¹ + ∑ c ∈ P.erase y, R c * (z - c)⁻¹) := by
          simp only [hh, hsum]
        rw [e]
        field_simp
        ring
      have ho : (fun z ↦ h z - h y) =o[𝓝[≠] y] fun z ↦ (z - y)⁻¹ := by
        rw [Asymptotics.isLittleO_iff_tendsto (fun z hz ↦ by
          rw [inv_eq_zero, sub_eq_zero] at hz; rw [hz, sub_self])]
        refine Tendsto.congr' (EventuallyEq.symm key) ?_
        have t1 : Tendsto (fun z ↦ (z - y) * f z - R y) (𝓝[≠] y) (𝓝 0) := by
          rw [← sub_self (R y)]
          exact hRy.sub tendsto_const_nhds
        have t2 : Tendsto (fun z ↦ (z - y) * ∑ c ∈ P.erase y, R c * (z - c)⁻¹) (𝓝[≠] y)
            (𝓝 0) := by
          rw [show (0 : ℂ) = (y - y) * ∑ c ∈ P.erase y, R c * (y - c)⁻¹ by simp]
          refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
          refine (continuousAt_id.sub continuousAt_const).mul ?_
          refine tendsto_finsetSum _ fun c hc ↦ ?_
          have hyc : y - c ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hc).symm
          exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hyc)
        have t3 : Tendsto (fun z ↦ h y * (z - y)) (𝓝[≠] y) (𝓝 0) := by
          rw [show (0 : ℂ) = h y * (y - y) by simp]
          exact ((continuousAt_const.mul
            (continuousAt_id.sub continuousAt_const)).tendsto).mono_left nhdsWithin_le_nhds
        simpa using (t1.sub t2).sub t3
      have hup := Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds y hε)
        hdon ho
      have heq : h' =ᶠ[𝓝 y] Function.update h y (limUnder (𝓝[≠] y) h) := by
        filter_upwards [ball_mem_nhds y hε] with z hz
        by_cases hzy : z = y
        · rw [hzy]; simp [hh', hy]
        · simp [hh', hzy, (hball z hz hzy).2]
      exact (hup.differentiableAt (ball_mem_nhds y hε)).congr_of_eventuallyEq heq
    · have he' : h' =ᶠ[𝓝 (pt (s, t))] h := by
        filter_upwards [hPc.isOpen_compl.mem_nhds hy] with z hz
        simp [hh', show z ∉ P from hz]
      exact (hdh _ hy (hdP s hs t ht hy)).congr_of_eventuallyEq he'
  have h0 := pgramInt_eq_zero hS hT hdiff
  -- the boundary avoids `P`
  have hbd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s = 0 ∨ s = S ∨ t = 0 ∨ t = T) →
      ContinuousAt f (pt (s, t)) ∧
      (∀ c ∈ P, ContinuousAt (fun y ↦ (y - c)⁻¹) (pt (s, t))) ∧
      h' (pt (s, t)) = f (pt (s, t)) - ∑ c ∈ P, R c * (pt (s, t) - c)⁻¹ := by
    intro s hs t ht hb
    have hnP : pt (s, t) ∉ P := by
      intro hm
      obtain ⟨h1, h2, h3, h4⟩ := hZ _ (hmemP s t hm)
      rcases hb with hb | hb | hb | hb <;> simp only at h1 h2 h3 h4 <;> linarith
    refine ⟨(hdP s hs t ht hnP).continuousAt, fun c hc ↦ ?_, ?_⟩
    · exact (continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 fun e ↦ hnP (by simp only [id] at e; rw [e]; exact hc))
    · simp [hh', hnP, hh]
  have hS0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
  have hSS : S ∈ Icc 0 S := ⟨hS, le_rfl⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hm : ∀ {τ : ℝ} {L : ℝ}, 0 ≤ L → τ ∈ Icc (0 : ℝ) 1 → τ * L ∈ Icc 0 L := fun hL hτ ↦
    ⟨mul_nonneg hτ.1 hL, mul_le_of_le_one_left hL hτ.2⟩
  have s1 := segInt_eq_sub_sum (k := h') (f := f) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := R) (a := y₀) (c := y₀ + S * e₁) fun τ hτ ↦ by
      have e : y₀ + τ * (y₀ + S * e₁ - y₀) = pt (τ * S, 0) := by simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ (hm hS hτ) _ hT0 (Or.inr (Or.inr (Or.inl rfl)))
  have s2 := segInt_eq_sub_sum (k := h') (f := f) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := R) (a := y₀ + S * e₁) (c := y₀ + S * e₁ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + S * e₁ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + S * e₁)) = pt (S, τ * T) := by
        simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ hSS _ (hm hT hτ) (Or.inr (Or.inl rfl))
  have s3 := segInt_eq_sub_sum (k := h') (f := f) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := R) (a := y₀) (c := y₀ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + τ * (y₀ + T * e₂ - y₀) = pt (0, τ * T) := by simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ hS0 _ (hm hT hτ) (Or.inl rfl)
  have s4 := segInt_eq_sub_sum (k := h') (f := f) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := R) (a := y₀ + T * e₂) (c := y₀ + S * e₁ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + T * e₂ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + T * e₂)) = pt (τ * S, T) := by
        simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ (hm hS hτ) _ hTT (Or.inr (Or.inr (Or.inr rfl)))
  have hw : ∀ c ∈ P, pgramInt (fun y ↦ (y - c)⁻¹) y₀ e₁ e₂ S T = 2 * π * I := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨h1, h2, h3, h4⟩ := hZ z hz
    exact pgramInt_inv_sub he h1 h2 h3 h4
  have hsplit : pgramInt h' y₀ e₁ e₂ S T = pgramInt f y₀ e₁ e₂ S T -
      ∑ c ∈ P, R c * pgramInt (fun y ↦ (y - c)⁻¹) y₀ e₁ e₂ S T := by
    simp only [pgramInt, s1, s2, s3, s4, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [h0, Finset.sum_congr rfl fun c hc ↦ by rw [hw c hc], eq_comm, sub_eq_zero] at hsplit
  rw [hsplit, hP, Finset.sum_image fun a _ b _ e ↦ hinj e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [hpt]
  ring

end QSeries.Analytic
