module

public import QSeries.Modular.WeberHauptmodul
public import QSeries.Analytic.LocalDegree
import Mathlib.Tactic

/-!
# `𝔣₁⁸ − 𝔣₂⁸` has simple zeros, exactly on `Γ_θ·i`

* `eventually_smul_fixes`: near `u₀ ∈ ℍ`, an element of `SL(2, ℤ)` mapping a point to a point
  fixes `u₀` (proper discontinuity);
* `smul_eq_or_of_fixes_I`: an element fixing `γ·i` acts as `1` or as `γSγ⁻¹`;
* `weberF1_sub_weberF2_eq_zero_iff`: `𝔣₁⁸ − 𝔣₂⁸` vanishes at `u ∈ ℍ` iff `u ∈ Γ_θ·i`;
* `deriv_weberF1_sub_weberF2_ne_zero`: these zeros are simple.

The last statement: `𝔣²⁴ − 64 = 𝔣⁸(𝔣₁⁸ − 𝔣₂⁸)²`; a double zero of `𝔣₁⁸ − 𝔣₂⁸` would give a
zero of order `≥ 4` of `𝔣²⁴ − 64`, so three distinct points near `u₀` with the same value of
`𝔣²⁴` (`QSeries.Analytic.exists_three_points_of_order`); by the Hauptmodul property they are
`Γ_θ`-equivalent, but near `u₀` the only equivalences are `z ↦ z` and `z ↦ γSγ⁻¹z`.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Real QTheory MatrixGroups UpperHalfPlane

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic QSeries.AppellLerch

/-- Near `u₀`, an element of `SL(2, ℤ)` that maps a point to a point fixes `u₀`. -/
theorem eventually_smul_fixes (u₀ : ℍ) :
    ∀ᶠ p in 𝓝 (u₀, u₀), ∀ g : SL(2, ℤ), g • p.1 = p.2 → g • u₀ = u₀ := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds u₀
  have hF := finite_SL_smul_inter hKc hKc
  have hall : ∀ᶠ p in 𝓝 (u₀, u₀), ∀ g ∈ {g : SL(2, ℤ) | ((g • ·) '' K ∩ K).Nonempty},
      g • u₀ ≠ u₀ → g • p.1 ≠ p.2 := by
    refine hF.eventually_all.2 fun g _ ↦ ?_
    by_cases hg : g • u₀ = u₀
    · exact Eventually.of_forall fun _ h ↦ absurd hg h
    · have hc : ContinuousAt (fun p : ℍ × ℍ ↦ (g • p.1, p.2)) (u₀, u₀) :=
        (((continuous_SL_smul g).comp continuous_fst).prodMk continuous_snd).continuousAt
      have := hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds (show (g • u₀, u₀) ∉
        Set.diagonal ℍ from hg))
      exact this.mono fun p hp _ ↦ hp
  filter_upwards [hall, prod_mem_nhds hK hK] with p hp hpK g hgp
  by_contra hne
  exact hp g ⟨_, ⟨p.1, hpK.1, rfl⟩, by simp only; rw [hgp]; exact hpK.2⟩ hne hgp

/-- An element fixing `γ·i` acts as the identity or as `γSγ⁻¹`. -/
theorem smul_eq_or_of_fixes_I {γ g : SL(2, ℤ)}
    (hg : g • (γ • UpperHalfPlane.I) = γ • UpperHalfPlane.I)
    (z : ℍ) : g • z = z ∨ g • z = (γ * ModularGroup.S * γ⁻¹) • z := by
  have h : (γ⁻¹ * g * γ) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, mul_smul, hg, inv_smul_smul]
  have hm := ModularGroup.stabilizer_I.1 h
  have hg' : g = γ * (γ⁻¹ * g * γ) * γ⁻¹ := by group
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with e | e | e | e <;> rw [hg', e]
  · left; simp
  · left; rw [mul_neg, neg_mul, ModularGroup.SL_neg_smul]; simp
  · right; rfl
  · right; rw [mul_neg, neg_mul, ModularGroup.SL_neg_smul]

lemma differentiableAt_weberF {u : ℂ} (hu : 0 < u.im) : DifferentiableAt ℂ weberF u := by
  have h1 : ‖qOf u‖ < 1 := norm_qOf_lt_one hu
  have h := differentiableAt_qPochhammerInf_prod (a₀ := -qOf (u / 2)) h1
  have hq : DifferentiableAt ℂ (fun u : ℂ ↦ (-qOf (u / 2), qOf u)) u := by unfold qOf; fun_prop
  have := h.comp u hq
  unfold weberF
  exact (by unfold qOf; fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ qOf (-u / 48)) u).mul this

lemma differentiableAt_weberF1 {u : ℂ} (hu : 0 < u.im) : DifferentiableAt ℂ weberF1 u := by
  have h1 : ‖qOf u‖ < 1 := norm_qOf_lt_one hu
  have h := differentiableAt_qPochhammerInf_prod (a₀ := qOf (u / 2)) h1
  have hq : DifferentiableAt ℂ (fun u : ℂ ↦ (qOf (u / 2), qOf u)) u := by unfold qOf; fun_prop
  have := h.comp u hq
  unfold weberF1
  exact (by unfold qOf; fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ qOf (-u / 48)) u).mul this

lemma differentiableAt_weberF2 {u : ℂ} (hu : 0 < u.im) : DifferentiableAt ℂ weberF2 u := by
  have h1 : ‖qOf u‖ < 1 := norm_qOf_lt_one hu
  have h := differentiableAt_qPochhammerInf_prod (a₀ := -qOf u) h1
  have hq : DifferentiableAt ℂ (fun u : ℂ ↦ (-qOf u, qOf u)) u := by unfold qOf; fun_prop
  have := h.comp u hq
  unfold weberF2
  exact (by unfold qOf; fun_prop :
    DifferentiableAt ℂ (fun u : ℂ ↦ ((√2 : ℝ) : ℂ) * qOf (u / 24)) u).mul this

lemma analyticAt_of_upper {f : ℂ → ℂ} (hf : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ f u)
    {u : ℂ} (hu : 0 < u.im) : AnalyticAt ℂ f u :=
  DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.im})
    (fun z hz ↦ (hf z hz).differentiableWithinAt) (isOpen_upperHalfPlaneSet.mem_nhds hu)

/-- `𝔣²⁴ − 64 = 𝔣⁸·(𝔣₁⁸ − 𝔣₂⁸)²`. -/
lemma weberF_pow_sub_64 {u : ℂ} (hu : 0 < u.im) :
    weberF u ^ 24 - 64 = weberF u ^ 8 * (weberF1 u ^ 8 - weberF2 u ^ 8) ^ 2 := by
  rw [weberF1_sub_weberF2_sq hu]
  have := weberF_ne_zero hu
  field_simp

/-- `𝔣₁⁸ − 𝔣₂⁸` vanishes at `u ∈ ℍ` iff `u ∈ Γ_θ·i`. -/
theorem weberF1_sub_weberF2_eq_zero_iff (u : ℍ) :
    weberF1 u ^ 8 - weberF2 u ^ 8 = 0 ↔ ∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = u := by
  rw [← weberZ_fiber]
  have hI : weberZ ((UpperHalfPlane.I : ℍ) : ℂ) = 64⁻¹ := by
    rw [UpperHalfPlane.coe_I, weberZ, weberF_I_pow]
  have h := weberF_pow_sub_64 u.2
  have h8 : weberF u ^ 8 ≠ 0 := pow_ne_zero _ (weberF_ne_zero u.2)
  rw [hI, weberZ]
  constructor
  · intro hY
    rw [hY] at h
    congr 1
    linear_combination -h
  · intro hZ
    have hX : weberF u ^ 24 = 64 := (inv_inj.1 hZ).symm
    rw [hX, sub_self, eq_comm, mul_eq_zero] at h
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (h.resolve_left h8)

/-- **The zeros of `𝔣₁⁸ − 𝔣₂⁸` are simple.** -/
theorem deriv_weberF1_sub_weberF2_ne_zero {u₀ : ℍ}
    (h0 : weberF1 u₀ ^ 8 - weberF2 u₀ ^ 8 = 0) :
    deriv (fun u ↦ weberF1 u ^ 8 - weberF2 u ^ 8) u₀ ≠ 0 := by
  intro hd
  set Y : ℂ → ℂ := fun u ↦ weberF1 u ^ 8 - weberF2 u ^ 8
  set X : ℂ → ℂ := fun u ↦ weberF u ^ 24 - 64
  have hYa : ∀ {u : ℂ}, 0 < u.im → AnalyticAt ℂ Y u := fun hu ↦ analyticAt_of_upper
    (fun z hz ↦ ((differentiableAt_weberF1 hz).pow 8).sub ((differentiableAt_weberF2 hz).pow 8)) hu
  have hFa : ∀ {u : ℂ}, 0 < u.im → AnalyticAt ℂ (fun u ↦ weberF u ^ 8) u := fun hu ↦
    analyticAt_of_upper (fun z hz ↦ (differentiableAt_weberF hz).pow 8) hu
  have hXa : AnalyticAt ℂ X u₀ := analyticAt_of_upper
    (fun z hz ↦ ((differentiableAt_weberF hz).pow 24).sub_const _) u₀.2
  -- `Y` has a zero of order `≥ 2`, so `X` one of order `≥ 4`
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt Y u₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hYa u₀.2)]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using hd
  obtain ⟨g₁, hg₁, hY⟩ := (natCast_le_analyticOrderAt (hYa u₀.2)).1 h2
  have h4 : ((4 : ℕ) : ℕ∞) ≤ analyticOrderAt X u₀ := by
    refine (natCast_le_analyticOrderAt hXa).2 ⟨fun z ↦ weberF z ^ 8 * g₁ z ^ 2,
      (hFa u₀.2).mul (hg₁.pow 2), ?_⟩
    filter_upwards [hY, isOpen_upperHalfPlaneSet.mem_nhds u₀.2] with z hz hzu
    simp only [X, smul_eq_mul]
    rw [weberF_pow_sub_64 hzu]
    change weberF z ^ 8 * Y z ^ 2 = _
    rw [hz, smul_eq_mul]; ring
  -- `X` is not identically zero near `u₀`
  have htop : analyticOrderAt X u₀ ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    obtain ⟨a, b, hab⟩ := weberZ_nonconst
    have hXan : AnalyticOnNhd ℂ X {z : ℂ | 0 < z.im} := fun z hz ↦ analyticAt_of_upper
      (fun z hz ↦ ((differentiableAt_weberF hz).pow 24).sub_const _) hz
    have hc := hXan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_upperHalfPlaneSet u₀.2 ht
    apply hab
    have ha := hc a.2; have hb := hc b.2
    simp only [X, Pi.zero_apply, sub_eq_zero] at ha hb
    rw [weberZ, weberZ, ha, hb]
  set n := analyticOrderNatAt X u₀
  have hn : analyticOrderAt X u₀ = n := (Nat.cast_analyticOrderNatAt htop).symm
  have hn4 : 4 ≤ n := by
    have := h4; rw [hn] at this; exact_mod_cast this
  obtain ⟨g, hg, hg0, hXg⟩ := hXa.analyticOrderAt_eq_natCast.1 hn
  -- the point `u₀ = γ·i` and the local equivalences
  obtain ⟨γ, hγ, hγI⟩ := (weberF1_sub_weberF2_eq_zero_iff u₀).1 h0
  have hloc := eventually_smul_fixes u₀
  rw [nhds_prod_eq] at hloc
  obtain ⟨V', hV', W', hW', hVW⟩ := Filter.mem_prod_iff.1 hloc
  set V : Set ℂ := ((↑) : ℍ → ℂ) '' (V' ∩ W')
  have hV : V ∈ 𝓝 (u₀ : ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.image_mem_nhds.2 (inter_mem hV' hW')
  obtain ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, c, ⟨c', hc', rfl⟩, hab, hac, hbc, hXab, hXac⟩ :=
    exists_three_points_of_order (f := X) (by omega : 3 ≤ n) hg hg0
      (hXg.mono fun z hz ↦ by rw [hz, smul_eq_mul]) hV
  have key : ∀ x' y' : ℍ, x' ∈ V' ∩ W' → y' ∈ V' ∩ W' → X x' = X y' → x' ≠ y' →
      y' = (γ * ModularGroup.S * γ⁻¹) • x' := by
    intro x' y' hx hy hXxy hne
    have hZ : weberZ x' = weberZ y' := by
      simp only [X, sub_left_inj] at hXxy
      rw [weberZ, weberZ, hXxy]
    obtain ⟨g', -, hg'⟩ := (weberZ_fiber x' y').1 hZ
    have hfix := hVW (Set.mk_mem_prod hx.1 hy.2) g' hg'
    rw [← hγI] at hfix
    rcases smul_eq_or_of_fixes_I hfix x' with e | e
    · exact absurd (e.symm.trans hg') hne
    · exact hg'.symm.trans e
  have h1 := key a' b' ha' hb' hXab (fun e ↦ hab (by rw [e]))
  have h2 := key a' c' ha' hc' hXac (fun e ↦ hac (by rw [e]))
  exact hbc (by rw [h1, h2])

end QSeries.Modular
