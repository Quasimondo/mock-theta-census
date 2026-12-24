module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-!
# Local meromorphy with a prescribed pole set, in several variables

For `X` a normed space over `ℂ`, `U ⊆ X` and sets `Z`, `E ⊆ X`, `LocMer U Z E f` says: near every
point of `U` there are holomorphic `g`, `H` with `g ≠ 0` off `Z` and `H = g·f` off `Z ∪ E`. So
`f` is (the restriction of) a meromorphic function on `U` whose poles lie in `Z`; `E` is a set
where the formula `f` need not be meaningful (removable singularities of the formula).

* `LocMer.of_diff`, `LocMer.const`, `LocMer.mono`, `LocMer.of_union`, `LocMer.congr`: basic facts;
* `LocMer.mul`, `LocMer.add`, `LocMer.sum`, `LocMer.prod`: algebra (pole sets and exceptional
  sets are united);
* `LocMer.comp`: pull-back along a holomorphic map;
* `LocMer.matrix_mul`, `LocMer.det`, `LocMer.adjugate`: matrices with `LocMer` entries;
* `LocMer.diffAt`: at a point of `U` off `Z`, `f` agrees off `E` with a function holomorphic near
  the point.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace QSeries.Analytic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- `f` is meromorphic on `U` with poles at most on `Z`, given by `f` off `Z ∪ E`: near every
point of `U` there are holomorphic `g`, `H` with `g ≠ 0` off `Z` and `H = g·f` off `Z ∪ E`. -/
def LocMer (U Z E : Set X) (f : X → ℂ) : Prop :=
  ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ g H : X → ℂ, DifferentiableOn ℂ g V ∧ DifferentiableOn ℂ H V ∧
    ∀ q ∈ V, q ∈ U → q ∉ Z → g q ≠ 0 ∧ (q ∉ E → H q = g q * f q)

namespace LocMer

variable {U Z E Z₁ E₁ Z₂ E₂ : Set X} {f f₁ f₂ : X → ℂ}

lemma of_local (h : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ H : X → ℂ, DifferentiableOn ℂ H V ∧
    ∀ q ∈ V, q ∈ U → q ∉ E → H q = f q) : LocMer U Z E f := by
  intro p hp
  obtain ⟨V, hV, H, hH, e⟩ := h p hp
  exact ⟨V, hV, fun _ ↦ 1, H, differentiableOn_const _, hH, fun q hq hU _ ↦
    ⟨one_ne_zero, fun hE ↦ by rw [one_mul]; exact e q hq hU hE⟩⟩

lemma of_diff (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : LocMer U Z E f :=
  of_local fun _ hp ↦ ⟨U, hU.mem_nhds hp, f, hf, fun _ _ _ _ ↦ rfl⟩

lemma const (c : ℂ) : LocMer U Z E fun _ ↦ c :=
  of_local fun _ _ ↦ ⟨univ, univ_mem, fun _ ↦ c, differentiableOn_const _, fun _ _ _ _ ↦ rfl⟩

lemma mono (hf : LocMer U Z E f) {Z' E' : Set X} (hZ : Z ⊆ Z') (hE : E ⊆ E') :
    LocMer U Z' E' f := by
  intro p hp
  obtain ⟨V, hV, g, H, hg, hH, e⟩ := hf p hp
  exact ⟨V, hV, g, H, hg, hH, fun q hq hU hZ' ↦ ⟨(e q hq hU fun h ↦ hZ' (hZ h)).1,
    fun hE' ↦ (e q hq hU fun h ↦ hZ' (hZ h)).2 fun h ↦ hE' (hE h)⟩⟩

/-- The exceptional set may drop the pole set. -/
lemma of_union (hf : LocMer U Z (E ∪ Z) f) : LocMer U Z E f := by
  intro p hp
  obtain ⟨V, hV, g, H, hg, hH, e⟩ := hf p hp
  exact ⟨V, hV, g, H, hg, hH, fun q hq hU hZ ↦ ⟨(e q hq hU hZ).1,
    fun hE ↦ (e q hq hU hZ).2 fun h ↦ h.elim hE hZ⟩⟩

lemma congr (hf : LocMer U Z E f₁) (h : ∀ q ∈ U, q ∉ Z → q ∉ E → f₁ q = f₂ q) :
    LocMer U Z E f₂ := by
  intro p hp
  obtain ⟨V, hV, g, H, hg, hH, e⟩ := hf p hp
  exact ⟨V, hV, g, H, hg, hH, fun q hq hU hZ ↦ ⟨(e q hq hU hZ).1,
    fun hE ↦ by rw [← h q hU hZ hE]; exact (e q hq hU hZ).2 hE⟩⟩

lemma mul (h₁ : LocMer U Z₁ E₁ f₁) (h₂ : LocMer U Z₂ E₂ f₂) :
    LocMer U (Z₁ ∪ Z₂) (E₁ ∪ E₂) fun q ↦ f₁ q * f₂ q := by
  intro p hp
  obtain ⟨V₁, hV₁, g₁, H₁, hg₁, hH₁, e₁⟩ := h₁ p hp
  obtain ⟨V₂, hV₂, g₂, H₂, hg₂, hH₂, e₂⟩ := h₂ p hp
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun q ↦ g₁ q * g₂ q, fun q ↦ H₁ q * H₂ q,
    (hg₁.mono inter_subset_left).mul (hg₂.mono inter_subset_right),
    (hH₁.mono inter_subset_left).mul (hH₂.mono inter_subset_right), fun q hq hU hZ ↦ ?_⟩
  have hZ₁ : q ∉ Z₁ := fun h ↦ hZ (Or.inl h)
  have hZ₂ : q ∉ Z₂ := fun h ↦ hZ (Or.inr h)
  refine ⟨mul_ne_zero (e₁ q hq.1 hU hZ₁).1 (e₂ q hq.2 hU hZ₂).1, fun hE ↦ ?_⟩
  beta_reduce
  rw [(e₁ q hq.1 hU hZ₁).2 fun h ↦ hE (Or.inl h), (e₂ q hq.2 hU hZ₂).2 fun h ↦ hE (Or.inr h)]
  ring

lemma add (h₁ : LocMer U Z₁ E₁ f₁) (h₂ : LocMer U Z₂ E₂ f₂) :
    LocMer U (Z₁ ∪ Z₂) (E₁ ∪ E₂) fun q ↦ f₁ q + f₂ q := by
  intro p hp
  obtain ⟨V₁, hV₁, g₁, H₁, hg₁, hH₁, e₁⟩ := h₁ p hp
  obtain ⟨V₂, hV₂, g₂, H₂, hg₂, hH₂, e₂⟩ := h₂ p hp
  refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun q ↦ g₁ q * g₂ q, fun q ↦ g₂ q * H₁ q + g₁ q * H₂ q,
    (hg₁.mono inter_subset_left).mul (hg₂.mono inter_subset_right),
    ((hg₂.mono inter_subset_right).mul (hH₁.mono inter_subset_left)).add
      ((hg₁.mono inter_subset_left).mul (hH₂.mono inter_subset_right)), fun q hq hU hZ ↦ ?_⟩
  have hZ₁ : q ∉ Z₁ := fun h ↦ hZ (Or.inl h)
  have hZ₂ : q ∉ Z₂ := fun h ↦ hZ (Or.inr h)
  refine ⟨mul_ne_zero (e₁ q hq.1 hU hZ₁).1 (e₂ q hq.2 hU hZ₂).1, fun hE ↦ ?_⟩
  beta_reduce
  rw [(e₁ q hq.1 hU hZ₁).2 fun h ↦ hE (Or.inl h), (e₂ q hq.2 hU hZ₂).2 fun h ↦ hE (Or.inr h)]
  ring

lemma mulS (h₁ : LocMer U Z E f₁) (h₂ : LocMer U Z E f₂) :
    LocMer U Z E fun q ↦ f₁ q * f₂ q := by
  simpa only [union_self] using h₁.mul h₂

lemma addS (h₁ : LocMer U Z E f₁) (h₂ : LocMer U Z E f₂) :
    LocMer U Z E fun q ↦ f₁ q + f₂ q := by
  simpa only [union_self] using h₁.add h₂

lemma sum {ι : Type*} (s : Finset ι) {F : ι → X → ℂ} (h : ∀ i ∈ s, LocMer U Z E (F i)) :
    LocMer U Z E fun q ↦ ∑ i ∈ s, F i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (U := U) (Z := Z) (E := E) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).addS
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma prod {ι : Type*} (s : Finset ι) {F : ι → X → ℂ} (h : ∀ i ∈ s, LocMer U Z E (F i)) :
    LocMer U Z E fun q ↦ ∏ i ∈ s, F i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (U := U) (Z := Z) (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mulS
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Pull-back along a holomorphic map. -/
lemma comp {U' : Set Y} {f : Y → ℂ} {Z E : Set Y} {φ : X → Y} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) (hmap : MapsTo φ U U') (hf : LocMer U' Z E f) :
    LocMer U (φ ⁻¹' Z) (φ ⁻¹' E) (f ∘ φ) := by
  intro p hp
  obtain ⟨V, hV, g, H, hg, hH, e⟩ := hf (φ p) (hmap hp)
  have hc : ContinuousAt φ p := (hφ.differentiableAt (hU.mem_nhds hp)).continuousAt
  refine ⟨U ∩ φ ⁻¹' V, inter_mem (hU.mem_nhds hp) (hc.preimage_mem_nhds hV), g ∘ φ, H ∘ φ,
    hg.comp (hφ.mono inter_subset_left) fun q hq ↦ hq.2,
    hH.comp (hφ.mono inter_subset_left) fun q hq ↦ hq.2, fun q hq hU hZ ↦ ?_⟩
  exact ⟨(e (φ q) hq.2 (hmap hU) hZ).1, fun hE ↦ (e (φ q) hq.2 (hmap hU) hZ).2 hE⟩

/-- At a point of `U` off `Z`, `f` agrees off `E` with a function holomorphic near the point. -/
lemma diffAt (hf : LocMer U Z E f) {p : X} (hp : p ∈ U) (hZ : p ∉ Z) :
    ∃ V ∈ 𝓝 p, ∃ F : X → ℂ, DifferentiableOn ℂ F V ∧ ∀ q ∈ V, q ∈ U → q ∉ Z → q ∉ E →
      F q = f q := by
  obtain ⟨V, hV, g, H, hg, hH, e⟩ := hf p hp
  have hg0 : g p ≠ 0 := (e p (mem_of_mem_nhds hV) hp hZ).1
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 hV
  have hgc : ContinuousAt g p := (hg.mono hW).continuousOn.continuousAt (hWo.mem_nhds hpW)
  have hne : ∀ᶠ q in 𝓝 p, g q ≠ 0 := hgc.eventually_ne hg0
  refine ⟨W ∩ {q | g q ≠ 0}, inter_mem (hWo.mem_nhds hpW) hne, fun q ↦ H q * (g q)⁻¹,
    (hH.mono (inter_subset_left.trans hW)).mul ((hg.mono (inter_subset_left.trans hW)).inv
      fun q (hq : q ∈ W ∩ {q | g q ≠ 0}) ↦ hq.2), fun q hq hU hZ hE ↦ ?_⟩
  beta_reduce
  rw [(e q (hW hq.1) hU hZ).2 hE, mul_comm, inv_mul_cancel_left₀ hq.2]

/-! ### Matrices -/

variable {n : Type*} [Fintype n]

lemma matrix_mul {A B : X → Matrix n n ℂ} (hA : ∀ i j, LocMer U Z E fun q ↦ A q i j)
    (hB : ∀ i j, LocMer U Z E fun q ↦ B q i j) (i j : n) :
    LocMer U Z E fun q ↦ (A q * B q) i j := by
  simp only [Matrix.mul_apply]
  exact sum _ fun k _ ↦ (hA i k).mulS (hB k j)

lemma det [DecidableEq n] {A : X → Matrix n n ℂ} (hA : ∀ i j, LocMer U Z E fun q ↦ A q i j) :
    LocMer U Z E fun q ↦ (A q).det := by
  simp only [Matrix.det_apply]
  refine sum _ fun σ _ ↦ ?_
  have hp := prod (U := U) (Z := Z) (E := E) Finset.univ fun i _ ↦ hA (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp only [h, one_smul]
  · exact hp
  · simpa [Units.smul_def] using (const (U := U) (Z := Z) (E := E) (-1)).mulS hp

lemma adjugate [DecidableEq n] {A : X → Matrix n n ℂ} (hA : ∀ i j, LocMer U Z E fun q ↦ A q i j)
    (i j : n) :
    LocMer U Z E fun q ↦ (A q).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine det fun k l ↦ ?_
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self]
    exact const _
  · simp only [Matrix.updateRow_ne hk]
    exact hA k l

end LocMer

end QSeries.Analytic
