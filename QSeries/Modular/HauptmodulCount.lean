module

public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# Fibres of an invariant function: a degree-one criterion

Let `G ⊆ SL(2, ℤ)` be a subgroup and `Z` holomorphic on the upper half-plane, `G`-invariant,
never `0`, and not constant. Assume

* (properness) for `0 < m ≤ M` the points with `m ≤ |Z| ≤ M` are `G`-equivalent to points of a
  fixed compact set, and
* (one sheet near `0`) for some `ε > 0`, two points `u`, `v` with `Z u = Z v` and `|Z u| < ε` are
  `G`-equivalent.

Then `Z` takes every value `c ≠ 0` (`surjective_of_proper`) and its fibres are exactly the
`G`-orbits (`fiber_eq_orbit_of_proper`). This is the statement that `Z` induces a bijection of
`G\ℍ` onto `ℂ ∖ {0}`, proved without contour integrals: the set `B` of values with two
inequivalent preimages is open (open mapping theorem and proper discontinuity), its complement
is open away from the countable set of critical values (inverse function theorem and
properness), and the complement of a countable set in `ℂ` is connected.
-/

@[expose] public section

open UpperHalfPlane Filter Topology Set
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `z ↦ g • z` is continuous on `ℍ` for `g ∈ SL(2, ℤ)`. -/
lemma continuous_SL_smul (g : SL(2, ℤ)) : Continuous fun z : ℍ ↦ g • z :=
  continuous_const_smul ((g : GL (Fin 2) ℝ))

/-- Finitely many `g ∈ SL(2, ℤ)` move a compact `K ⊆ ℍ` to meet a compact `L`. -/
lemma finite_SL_smul_inter {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {g : SL(2, ℤ) | ((g • ·) '' K ∩ L).Nonempty}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
  let f : SL(2, ℤ) → 𝒮ℒ := fun g ↦ ⟨Matrix.SpecialLinearGroup.mapGL ℝ g, g, rfl⟩
  have hf : Function.Injective f := fun g g' e ↦
    Matrix.SpecialLinearGroup.mapGL_injective (congrArg Subtype.val e)
  refine (h.preimage hf.injOn).subset fun g hg ↦ ?_
  exact hg

/-- The orbit relation of `G` is closed: limits of equivalent points are equivalent. -/
lemma exists_smul_eq_of_tendsto {G : Subgroup SL(2, ℤ)} {a b : ℕ → ℍ} {u v : ℍ}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (h : ∀ n, ∃ γ ∈ G, γ • a n = b n) : ∃ γ ∈ G, γ • u = v := by
  choose γ hγG hγ using h
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds u
  obtain ⟨L, hLc, hL⟩ := exists_compact_mem_nhds v
  have hF := finite_SL_smul_inter hKc hLc
  have hev : ∀ᶠ n in atTop, γ n ∈ {g : SL(2, ℤ) | ((g • ·) '' K ∩ L).Nonempty} := by
    filter_upwards [ha hK, hb hL] with n h1 h2
    exact ⟨_, ⟨a n, h1, rfl⟩, show γ n • a n ∈ L by rw [hγ]; exact h2⟩
  obtain ⟨g, -, hg⟩ :
      ∃ g ∈ {g : SL(2, ℤ) | ((g • ·) '' K ∩ L).Nonempty}, ∃ᶠ n in atTop, γ n = g := by
    by_contra hc
    push Not at hc
    have : ∀ᶠ n in atTop, γ n ∉ {g : SL(2, ℤ) | ((g • ·) '' K ∩ L).Nonempty} := by
      have := (hF.eventually_all (l := atTop) (p := fun g n ↦ γ n ≠ g)).2
        (fun g hg ↦ by simpa [not_frequently] using hc g hg)
      filter_upwards [this] with n hn hmem
      exact hn _ hmem rfl
    exact (hev.and this).exists.elim fun n hn ↦ hn.2 hn.1
  obtain ⟨n₀, hn₀⟩ := hg.exists
  refine ⟨g, hn₀ ▸ hγG n₀, ?_⟩
  have h1 : Tendsto (fun n ↦ g • a n) atTop (𝓝 (g • u)) :=
    ((continuous_SL_smul g).tendsto u).comp ha
  refine tendsto_nhds_unique_of_frequently_eq h1 hb ?_
  exact hg.mono fun n hn ↦ by rw [← hn, hγ]

/-- The complement of a countable set in `ℂ` is preconnected. -/
lemma isPreconnected_compl_of_countable {s : Set ℂ} (hs : s.Countable) : IsPreconnected sᶜ :=
  (hs.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num))
    |>.isConnected.isPreconnected

/-- A countable set in `ℂ` has empty interior. -/
lemma interior_eq_empty_of_countable {s : Set ℂ} (hs : s.Countable) : interior s = ∅ :=
  interior_eq_empty_iff_dense_compl.2 (hs.dense_compl ℝ)

/-- The upper half-plane in `ℂ` is preconnected. -/
lemma isPreconnected_upperHalfPlaneSet : IsPreconnected {z : ℂ | 0 < z.im} :=
  (convex_halfSpace_im_gt 0).isPreconnected

lemma isOpen_upperHalfPlaneSet : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The zeros in the upper half-plane of a holomorphic function that is not identically zero there
form a countable set. -/
lemma countable_zeros_upper {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.im})
    (hne : ∃ u : ℂ, 0 < u.im ∧ f u ≠ 0) : {z : ℂ | 0 < z.im ∧ f z = 0}.Countable := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_upperHalfPlaneSet with
    h | h
  · obtain ⟨u, hu, hfu⟩ := hne; exact absurd (h hu) hfu
  · set A : Set ℂ := {z : ℂ | 0 < z.im ∧ f z = 0}
    have hdisc : DiscreteTopology A := by
      rw [discreteTopology_subtype_iff]
      intro x hx
      have h' := (mem_codiscreteWithin.1 h) x hx.1
      rw [← disjoint_iff]
      refine h'.mono_right (principal_mono.2 fun y (hy : y ∈ A) ↦
        (⟨hy.1, fun hne ↦ hne hy.2⟩ : y ∈ {z : ℂ | 0 < z.im} \ {x | f x ≠ 0}))
    have : TopologicalSpace.SeparableSpace A := inferInstance
    exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 this)

section Generic

variable {Z : ℂ → ℂ}

/-- The zeros of `Z'` in `ℍ` form a countable set, if `Z` is holomorphic and not constant. -/
lemma countable_crit (hZ : AnalyticOnNhd ℂ Z {z : ℂ | 0 < z.im})
    (hnc : ∃ u v : ℍ, Z u ≠ Z v) : {u : ℍ | deriv Z u = 0}.Countable := by
  have hD : AnalyticOnNhd ℂ (deriv Z) {z : ℂ | 0 < z.im} := hZ.deriv
  rcases hD.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_upperHalfPlaneSet with
    h | h
  · exfalso
    obtain ⟨u, v, huv⟩ := hnc
    exact huv (isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
      isPreconnected_upperHalfPlaneSet hZ.differentiableOn h u.2 v.2)
  · set A : Set ℂ := {z : ℂ | 0 < z.im ∧ deriv Z z = 0}
    have hA : A.Countable := by
      have hdisc : DiscreteTopology A := by
        rw [discreteTopology_subtype_iff]
        intro x hx
        have h' := (mem_codiscreteWithin.1 h) x hx.1
        rw [← disjoint_iff]
        refine h'.mono_right (principal_mono.2 fun y (hy : y ∈ A) ↦
          (⟨hy.1, fun hne ↦ hne hy.2⟩ : y ∈ {z : ℂ | 0 < z.im} \ {x | deriv Z x ≠ 0}))
      have : TopologicalSpace.SeparableSpace A := inferInstance
      exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 this)
    refine (hA.preimage UpperHalfPlane.coe_injective).mono fun u (hu : deriv Z u = 0) ↦
      (⟨u.2, hu⟩ : (u : ℂ) ∈ A)

/-- Local open mapping for a nonconstant holomorphic `Z` on `ℍ`. -/
lemma nhds_le_map_of_nonconst (hZ : AnalyticOnNhd ℂ Z {z : ℂ | 0 < z.im})
    (hnc : ∃ u v : ℍ, Z u ≠ Z v) (u : ℍ) :
    𝓝 (Z u) ≤ map (fun z : ℍ ↦ Z z) (𝓝 u) := by
  rcases (hZ u u.2).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    obtain ⟨a, b, hab⟩ := hnc
    have he : Z =ᶠ[𝓝 (u : ℂ)] fun _ ↦ Z u := h
    have hc := hZ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_upperHalfPlaneSet u.2 he
    exact hab ((hc a.2).trans (hc b.2).symm)
  · rw [← isOpenEmbedding_coe.map_nhds_eq, map_map] at h
    exact h

/-- Local injectivity at a point with `Z' ≠ 0`. -/
lemma eventually_injective_of_deriv_ne_zero (hZ : AnalyticOnNhd ℂ Z {z : ℂ | 0 < z.im})
    {a : ℍ} (ha : deriv Z a ≠ 0) :
    ∀ᶠ p in 𝓝 (a, a), Z (p.1 : ℂ) = Z (p.2 : ℂ) → p.1 = p.2 := by
  have hs : HasStrictDerivAt Z (deriv Z a) a := (hZ a a.2).hasStrictDerivAt
  set e := (hs.hasStrictFDerivAt_equiv ha).toOpenPartialHomeomorph Z
  have hmem : (a : ℂ) ∈ e.source :=
    (hs.hasStrictFDerivAt_equiv ha).mem_toOpenPartialHomeomorph_source
  have hsrc : e.source ∈ 𝓝 (a : ℂ) := e.open_source.mem_nhds hmem
  have hc : Continuous fun p : ℍ × ℍ ↦ ((p.1 : ℂ), (p.2 : ℂ)) := by fun_prop
  have := hc.tendsto (a, a) (prod_mem_nhds hsrc hsrc)
  filter_upwards [this] with p hp heq
  have := e.injOn hp.1 hp.2 heq
  exact UpperHalfPlane.ext this

variable {G : Subgroup SL(2, ℤ)}

/-- Equivalence under `G`. -/
def GEquiv (G : Subgroup SL(2, ℤ)) (u v : ℍ) : Prop := ∃ γ ∈ G, γ • u = v

lemma GEquiv.symm {u v : ℍ} (h : GEquiv G u v) : GEquiv G v u := by
  obtain ⟨γ, hγ, rfl⟩ := h
  exact ⟨γ⁻¹, G.inv_mem hγ, inv_smul_smul γ u⟩

lemma GEquiv.trans {u v w : ℍ} (h : GEquiv G u v) (h' : GEquiv G v w) : GEquiv G u w := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := h'
  exact ⟨δ * γ, G.mul_mem hδ hγ, mul_smul δ γ u⟩

/-- Under the hypotheses of the degree-one criterion, limits of sequences in a fibre exist after
passing to representatives. -/
lemma exists_subseq_of_proper
    (hprop : ∀ m M : ℝ, 0 < m → ∃ C : Set ℍ, IsCompact C ∧
      ∀ u : ℍ, m ≤ ‖Z u‖ → ‖Z u‖ ≤ M → ∃ γ ∈ G, γ • u ∈ C)
    (hinv : ∀ γ ∈ G, ∀ u : ℍ, Z ((γ • u : ℍ) : ℂ) = Z u) {c : ℂ} (hc : c ≠ 0) {a : ℕ → ℍ}
    (ha : Tendsto (fun n ↦ Z (a n)) atTop (𝓝 c)) :
    ∃ a' : ℕ → ℍ, (∀ n, GEquiv G (a n) (a' n)) ∧ (∀ n, Z (a' n) = Z (a n)) ∧
      ∃ C : Set ℍ, IsCompact C ∧ ∀ᶠ n in atTop, a' n ∈ C := by
  obtain ⟨C, hC, hCp⟩ := hprop (‖c‖ / 2) (2 * ‖c‖) (by positivity)
  have hev : ∀ᶠ n in atTop, ‖c‖ / 2 ≤ ‖Z (a n)‖ ∧ ‖Z (a n)‖ ≤ 2 * ‖c‖ := by
    have hn := (continuous_norm.tendsto c).comp ha
    have h0 : 0 < ‖c‖ := norm_pos_iff.2 hc
    exact (hn.eventually (lt_mem_nhds (by linarith))).and
      (hn.eventually (gt_mem_nhds (by linarith))) |>.mono fun n h ↦ ⟨h.1.le, h.2.le⟩
  classical
  let a' : ℕ → ℍ := fun n ↦
    if h : ‖c‖ / 2 ≤ ‖Z (a n)‖ ∧ ‖Z (a n)‖ ≤ 2 * ‖c‖ then
      (Classical.choose (hCp (a n) h.1 h.2)) • a n else a n
  refine ⟨a', fun n ↦ ?_, fun n ↦ ?_, C, hC, ?_⟩
  · simp only [a']
    split_ifs with h
    · exact ⟨_, (Classical.choose_spec (hCp (a n) h.1 h.2)).1, rfl⟩
    · exact ⟨1, G.one_mem, one_smul _ _⟩
  · simp only [a']
    split_ifs with h
    · exact hinv _ (Classical.choose_spec (hCp (a n) h.1 h.2)).1 _
    · rfl
  · filter_upwards [hev] with n h
    simp only [a', h, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hCp (a n) h.1 h.2)).2

/-- **Surjectivity**: `Z` takes every value `c ≠ 0`. -/
theorem surjective_of_proper (hZ : AnalyticOnNhd ℂ Z {z : ℂ | 0 < z.im})
    (hZ0 : ∀ u : ℍ, Z u ≠ 0) (hinv : ∀ γ ∈ G, ∀ u : ℍ, Z ((γ • u : ℍ) : ℂ) = Z u)
    (hnc : ∃ u v : ℍ, Z u ≠ Z v)
    (hprop : ∀ m M : ℝ, 0 < m → ∃ C : Set ℍ, IsCompact C ∧
      ∀ u : ℍ, m ≤ ‖Z u‖ → ‖Z u‖ ≤ M → ∃ γ ∈ G, γ • u ∈ C) :
    ∀ c : ℂ, c ≠ 0 → ∃ u : ℍ, Z u = c := by
  have hcont : Continuous fun z : ℍ ↦ Z z :=
    hZ.continuousOn.comp_continuous continuous_coe fun z ↦ z.2
  set S : Set ℂ := range fun z : ℍ ↦ Z z
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, rfl⟩
    exact nhds_le_map_of_nonconst hZ hnc u (Filter.mem_map.2 (Filter.univ_mem' fun z ↦ ⟨z, rfl⟩))
  have hVo : IsOpen ({0}ᶜ ∩ Sᶜ : Set ℂ) := by
    rw [isOpen_iff_mem_nhds]
    intro c ⟨hc0, hcS⟩
    by_contra hn
    have hfr : ∃ᶠ c' in 𝓝 c, c' ∈ S := by
      rw [Filter.Frequently]
      intro h
      apply hn
      filter_upwards [h, isOpen_compl_singleton.mem_nhds hc0] with c' h1 h2 using ⟨h2, h1⟩
    obtain ⟨x, hx, hxS⟩ := frequently_iff_seq_forall.1 hfr
    choose a ha using hxS
    have ha' : Tendsto (fun n ↦ Z (a n)) atTop (𝓝 c) := by simpa [ha] using hx
    obtain ⟨a', -, ha'Z, C, hC, hev⟩ := exists_subseq_of_proper hprop hinv hc0 ha'
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨u, -, φ, hφ, hlim⟩ := hC.tendsto_subseq (x := fun n ↦ a' (n + N))
      (fun n ↦ hN _ (Nat.le_add_left N n))
    apply hcS
    refine ⟨u, tendsto_nhds_unique ((hcont.tendsto u).comp hlim) ?_⟩
    have : Tendsto (fun n ↦ Z (a (φ n + N))) atTop (𝓝 c) :=
      ha'.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, ha'Z]
  have hpc : IsPreconnected ({0}ᶜ : Set ℂ) :=
    isPreconnected_compl_of_countable (countable_singleton 0)
  have hsub : ({0}ᶜ : Set ℂ) ⊆ S ∪ ({0}ᶜ ∩ Sᶜ) := fun c hc ↦ by
    by_cases h : c ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hc, h⟩
  have hdis : Disjoint S ({0}ᶜ ∩ Sᶜ) :=
    Set.disjoint_left.2 fun c h1 h2 ↦ h2.2 h1
  obtain ⟨u₀⟩ : Nonempty ℍ := ⟨UpperHalfPlane.I⟩
  have hne : (({0}ᶜ : Set ℂ) ∩ S).Nonempty := ⟨Z u₀, hZ0 u₀, u₀, rfl⟩
  have := hpc.subset_left_of_subset_union hSo hVo hdis hsub hne
  intro c hc
  exact this hc

/-- **Fibres are orbits** (degree-one criterion): under the hypotheses above, `Z u = Z v` implies
that `u` and `v` are `G`-equivalent. -/
theorem fiber_eq_orbit_of_proper (hZ : AnalyticOnNhd ℂ Z {z : ℂ | 0 < z.im})
    (hinv : ∀ γ ∈ G, ∀ u : ℍ, Z ((γ • u : ℍ) : ℂ) = Z u)
    (hnc : ∃ u v : ℍ, Z u ≠ Z v)
    (hprop : ∀ m M : ℝ, 0 < m → ∃ C : Set ℍ, IsCompact C ∧
      ∀ u : ℍ, m ≤ ‖Z u‖ → ‖Z u‖ ≤ M → ∃ γ ∈ G, γ • u ∈ C)
    (hsmall : ∃ ε > 0, ∀ u v : ℍ, ‖Z u‖ < ε → Z u = Z v → ∃ γ ∈ G, γ • u = v) :
    ∀ u v : ℍ, Z u = Z v → ∃ γ ∈ G, γ • u = v := by
  have hcont : Continuous fun z : ℍ ↦ Z z :=
    hZ.continuousOn.comp_continuous continuous_coe fun z ↦ z.2
  set B : Set ℂ := {c | ∃ u v : ℍ, Z u = c ∧ Z v = c ∧ ¬ GEquiv G u v}
  set K : Set ℂ := ((fun z : ℍ ↦ Z z) '' {u : ℍ | deriv Z u = 0}) ∪ {0}
  have hK : K.Countable := ((countable_crit hZ hnc).image _).union (countable_singleton 0)
  -- `B` is open
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨u, v, hu, hv, huv⟩
    have hsep : ∀ᶠ p in 𝓝 (u, v), ¬ GEquiv G p.1 p.2 := by
      by_contra hn
      rw [not_eventually] at hn
      obtain ⟨x, hx, hxr⟩ := frequently_iff_seq_forall.1 (by simpa using hn)
      rw [nhds_prod_eq] at hx
      exact huv (exists_smul_eq_of_tendsto (tendsto_fst.comp hx) (tendsto_snd.comp hx) hxr)
    rw [nhds_prod_eq] at hsep
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hsep
    have h1 := nhds_le_map_of_nonconst hZ hnc u (image_mem_map hU)
    have h2 := nhds_le_map_of_nonconst hZ hnc v (image_mem_map hV)
    rw [hu] at h1
    rw [hv] at h2
    filter_upwards [h1, h2] with c' ⟨a, ha, hac⟩ ⟨b, hb, hbc⟩
    exact ⟨a, b, hac, hbc, hUV (mk_mem_prod ha hb)⟩
  -- away from `K`, the complement of `B` is open
  have hA : ∀ c, c ∉ K → c ∉ B → c ∈ interior Bᶜ := by
    intro c hcK hcB
    have hc0 : c ≠ 0 := fun h ↦ hcK (Or.inr h)
    rw [mem_interior_iff_mem_nhds]
    by_contra hn
    have hfr : ∃ᶠ c' in 𝓝 c, c' ∈ B := by
      rw [Filter.Frequently]; intro h; exact hn (h.mono fun _ h ↦ h)
    obtain ⟨x, hx, hxB⟩ := frequently_iff_seq_forall.1 hfr
    choose a b ha hb hab using hxB
    have ha' : Tendsto (fun n ↦ Z (a n)) atTop (𝓝 c) := by simpa [ha] using hx
    have hb' : Tendsto (fun n ↦ Z (b n)) atTop (𝓝 c) := by simpa [hb] using hx
    obtain ⟨a', haa, ha'Z, C, hC, hevC⟩ := exists_subseq_of_proper hprop hinv hc0 ha'
    obtain ⟨b', hbb, hb'Z, D, hD, hevD⟩ := exists_subseq_of_proper hprop hinv hc0 hb'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hevC.and hevD)
    have hCD : IsCompact (C ×ˢ D) := hC.prod hD
    obtain ⟨⟨p, q⟩, -, φ, hφ, hlim⟩ := hCD.tendsto_subseq
      (x := fun n ↦ (a' (n + N), b' (n + N))) (fun n ↦ mk_mem_prod
        (hN _ (Nat.le_add_left N n)).1 (hN _ (Nat.le_add_left N n)).2)
    set ψ : ℕ → ℕ := fun n ↦ φ n + N
    have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
    have hp : Tendsto (fun n ↦ a' (ψ n)) atTop (𝓝 p) := (continuous_fst.tendsto (p, q)).comp hlim
    have hq : Tendsto (fun n ↦ b' (ψ n)) atTop (𝓝 q) := (continuous_snd.tendsto (p, q)).comp hlim
    have hZp : Z p = c := tendsto_nhds_unique ((hcont.tendsto p).comp hp)
      ((ha'.comp hψ).congr fun n ↦ by simp [ha'Z])
    have hZq : Z q = c := tendsto_nhds_unique ((hcont.tendsto q).comp hq)
      ((hb'.comp hψ).congr fun n ↦ by simp [hb'Z])
    have hqp : GEquiv G q p := by
      by_contra h
      exact hcB ⟨q, p, hZq, hZp, h⟩
    obtain ⟨γ, hγ, hγq⟩ := hqp
    have hpd : deriv Z p ≠ 0 := fun h ↦ hcK (Or.inl ⟨p, h, hZp⟩)
    have hinj := eventually_injective_of_deriv_ne_zero hZ hpd
    have hγb : Tendsto (fun n ↦ γ • b' (ψ n)) atTop (𝓝 p) := by
      rw [← hγq]; exact ((continuous_SL_smul γ).tendsto q).comp hq
    obtain ⟨n, hn⟩ := (((hp.prodMk_nhds hγb).eventually hinj)).exists
    have heq : a' (ψ n) = γ • b' (ψ n) := by
      apply hn
      rw [hinv γ hγ, ha'Z, hb'Z, ha, hb]
    apply hab (ψ n)
    exact ((haa _).trans ⟨γ⁻¹, G.inv_mem hγ, by rw [heq, inv_smul_smul]⟩).trans (hbb _).symm
  -- a value outside `K ∪ B`
  have hD : ∃ c, c ∉ K ∧ c ∉ B := by
    obtain ⟨ε, hε, hsm⟩ := hsmall
    have hdense := hK.dense_compl ℝ
    obtain ⟨c, hcb, hcK⟩ := hdense.inter_open_nonempty (Metric.ball 0 ε) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hε⟩
    refine ⟨c, hcK, ?_⟩
    rintro ⟨u, v, hu, hv, huv⟩
    apply huv
    refine hsm u v ?_ (hu.trans hv.symm)
    rw [hu]; simpa using hcb
  -- connectedness
  have hpc := isPreconnected_compl_of_countable hK
  have hsub : Kᶜ ⊆ interior Bᶜ ∪ B := fun c hc ↦ by
    by_cases h : c ∈ B
    · exact Or.inr h
    · exact Or.inl (hA c hc h)
  have hdis : Disjoint (interior Bᶜ) B :=
    Set.disjoint_left.2 fun c h1 h2 ↦ interior_subset h1 h2
  obtain ⟨c₀, hc₀K, hc₀B⟩ := hD
  have hKB := hpc.subset_left_of_subset_union isOpen_interior hBo hdis hsub
    ⟨c₀, hc₀K, hA c₀ hc₀K hc₀B⟩
  have hBK : B ⊆ K := fun c hcB ↦ by
    by_contra hcK
    exact interior_subset (hKB hcK) hcB
  have hBe : B = ∅ := by
    have := interior_mono hBK
    rw [hBo.interior_eq, interior_eq_empty_of_countable hK] at this
    exact Set.subset_empty_iff.1 this
  intro u v huv
  by_contra h
  have : Z u ∈ B := ⟨u, v, rfl, huv.symm, fun h' ↦ h h'⟩
  rw [hBe] at this
  exact this

end Generic

end QSeries.Modular
