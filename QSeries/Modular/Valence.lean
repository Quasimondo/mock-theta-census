module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.OrderAtInfty
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.Identities

/-!
# A valence (Sturm) bound for modular forms on `Γ(N)`

From Mathlib's level-one Sturm bound (`ModularForm.sturm_bound_levelOne`) and the norm map
(`ModularForm.norm`, product of the translates over the cosets of `Γ(N)` in `SL(2, ℤ)`):

* `two_mul_orderAtInfty_le`: for `N ≥ 3` and a modular form `f ≠ 0` of weight `k` on `Γ(N)`,
  `2N · ord_∞ f ≤ ⌊km/12⌋`, `m = [SL(2, ℤ) : Γ(N)]`; `ord_∞` is the order at `i∞` in
  `Q = e^{2πiτ}` (`orderAtInfty`). The `2N` cosets of `±Tʲ`, `0 ≤ j < N`, contribute the order
  of `f` each (`orderAtInfty_slash_pmT`, `pmT_mem_Gamma`), the others `≥ 0`.
* `card_SL2_ZMod_le`, `card_quot_Gamma_le`: `m ≤ |SL(2, ℤ/N)| ≤ N³`.
* `eq_zero_of_qExpansion_coeff`, `eq_zero_of_qExpansion_coeff'`: if the `q_N`-expansion of `f`
  vanishes below `B` and `km < 24B` (or `kN³ < 24B`), then `f = 0`.
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace QSeries.Modular

variable {N : ℕ} {k : ℤ}

/-- The translate `f ∣[k] g` (`g ∈ SL(2, ℤ)`) of a slash-invariant form on `Γ(N)` is again
slash-invariant on `Γ(N)` (`Γ(N)` is normal). -/
def slashSIF (f : SlashInvariantForm (Gamma N) k) (g : SL(2, ℤ)) :
    SlashInvariantForm (Gamma N) k where
  toFun := (⇑f) ∣[k] (mapGL ℝ g)
  slash_action_eq' γ hγ := by
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.1 hγ
    rw [← SlashAction.slash_mul]
    have e : mapGL ℝ g * mapGL ℝ γ' = mapGL ℝ (g * γ' * g⁻¹) * mapGL ℝ g := by
      simp only [map_mul, map_inv, inv_mul_cancel_right]
    rw [e, SlashAction.slash_mul, SlashInvariantForm.slash_action_eqn f _
      (Subgroup.mem_map_of_mem _ ((Gamma_normal N).conj_mem _ hγ' g))]

/-- Translates of a form on `Γ(N)` by `SL(2, ℤ)` have period `N`. -/
lemma slash_periodic (f : SlashInvariantForm (Gamma N) k) (g : SL(2, ℤ)) :
    Function.Periodic (((⇑f) ∣[k] (mapGL ℝ g)) ∘ ofComplex) N := by
  intro z
  by_cases hz : 0 < z.im
  · have h1 := SlashInvariantForm.vAdd_width_periodic N k 1 (slashSIF f g) (ofComplex z)
    simp only [Int.cast_one, mul_one] at h1
    have h2 : ofComplex (z + N) = ((N : ℝ) +ᵥ ofComplex z) := by
      have hz' : 0 < (z + N).im := by simpa using hz
      ext
      rw [ofComplex_apply_of_im_pos hz', coe_vadd, ofComplex_apply_of_im_pos hz]
      push_cast; ring
    simp only [Function.comp_apply, h2]
    exact h1
  · have h3 : ¬ 0 < (z + N).im := by simpa using hz
    simp [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.1 hz),
      ofComplex_apply_of_im_nonpos (not_lt.1 h3)]

/-- The `2N` translates `f ∣ (±Tʲ)⁻¹`, `0 ≤ j < N`, have the order of `f` at `i∞`. -/
lemma orderAtInfty_slash_pmT (f : ℍ → ℂ) (b : Bool) (j : ℤ) :
    orderAtInfty (f ∣[k] (mapGL ℝ ((if b then 1 else -1) * ModularGroup.T ^ j))⁻¹) =
      orderAtInfty f := by
  have he : ∀ (g : SL(2, ℤ)) (i l : Fin 2), (mapGL ℝ g) i l = ((g i l : ℤ) : ℝ) :=
    fun _ _ _ ↦ rfl
  have hT : orderAtInfty (f ∣[k] (mapGL ℝ (ModularGroup.T ^ (-j)))) = orderAtInfty f := by
    rw [orderAtInfty_slash_of_upperTriangular]
    · rw [he, he, ModularGroup.coe_T_zpow]; simp
    · rw [he, ModularGroup.coe_T_zpow]; simp
  have hneg : ∀ g : SL(2, ℤ), mapGL ℝ (-g) = -mapGL ℝ g := fun g ↦ by
    ext i l; simp [he]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, ← map_inv, inv_neg, ← zpow_neg]
    rw [hneg, orderAtInfty_slash_neg, hT]
  · simpa [← map_inv, ← zpow_neg] using hT

/-- The map `(j, ±) ↦ Γ(N)·(±Tʲ)` into the cosets is injective for `N ≥ 3`. -/
lemma pmT_mem_Gamma {N : ℕ} (hN : 3 ≤ N) {b b' : Bool} {j j' : ℕ} (hj : j < N) (hj' : j' < N)
    (h : ((if b then 1 else -1) * ModularGroup.T ^ (j : ℤ))⁻¹ *
      ((if b' then 1 else -1) * ModularGroup.T ^ (j' : ℤ)) ∈ Gamma N) : b = b' ∧ j = j' := by
  have key : ∀ (s : SL(2, ℤ)), (s = 1 ∨ s = -1) → ∀ n : ℤ,
      s * ModularGroup.T ^ n ∈ Gamma N → s = 1 ∧ (N : ℤ) ∣ n := by
    intro s hs n hn
    rw [Gamma_mem] at hn
    rcases hs with rfl | rfl
    · simp only [one_mul, ModularGroup.coe_T_zpow] at hn
      refine ⟨rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd n N).1 (by simpa using hn.2.1)⟩
    · exfalso
      have h1 := hn.1
      have h1' : ((-1 : ℤ) : ZMod N) = 1 := by
        simpa [ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_mul] using h1
      have h2 : ((2 : ℤ) : ZMod N) = 0 := by
        push_cast at h1' ⊢; linear_combination -h1'
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
      have := Int.le_of_dvd (by norm_num) h2
      omega
  have hT : ∀ n m : ℤ, (ModularGroup.T ^ n)⁻¹ * ModularGroup.T ^ m = ModularGroup.T ^ (m - n) := by
    intro n m; rw [← zpow_neg, ← zpow_add]; ring_nf
  have fin : ∀ s : SL(2, ℤ), s = 1 → (N : ℤ) ∣ (j' : ℤ) - j → j = j' := by
    intro _ _ hd
    obtain ⟨t, ht⟩ := hd
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · nlinarith
    · subst h0; omega
    · nlinarith
  cases b <;> cases b' <;>
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, inv_neg,
      mul_neg, neg_neg, hT] at h
  · have := key 1 (Or.inl rfl) _ (by simpa using h)
    exact ⟨rfl, fin 1 rfl this.2⟩
  · exact absurd (key (-1) (Or.inr rfl) _ (by simpa using h)).1 (by decide)
  · exact absurd (key (-1) (Or.inr rfl) _ (by simpa using h)).1 (by decide)
  · have := key 1 (Or.inl rfl) _ (by simpa using h)
    exact ⟨rfl, fin 1 rfl this.2⟩

/-- **Valence bound on `Γ(N)`** (Lemma P86 of v106): let `N ≥ 3`, `k ≥ 0` and `f ≠ 0` a modular
form of weight `k` on `Γ(N)`, and `m = [SL(2, ℤ) : Γ(N)]` (as the index of `Γ(N)` in `𝒮ℒ`). Then
`2N · ord_∞ f ≤ ⌊km/12⌋`, where `ord_∞ f` is the order at `i∞` in `Q = e^{2πiτ}`
(`orderAtInfty`). Proof: the norm `F = ∏ f ∣ δ` over the cosets is a level-one form of weight
`km` with `ord F ≤ ⌊km/12⌋` (Sturm), every factor has order `≥ 0`, and the `2N` factors at the
cosets of `±Tʲ` have the order of `f`. -/
theorem two_mul_orderAtInfty_le [NeZero N] (hN : 3 ≤ N) (f : ModularForm (Gamma N) k)
    (hf : f ≠ 0) :
    ((2 * N : ℕ) : EReal) * orderAtInfty f ≤
      (((k * Nat.card (𝒮ℒ ⧸ ((Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ))).toNat / 12 :
        ℕ) : EReal) := by
  classical
  let := Fintype.ofFinite (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  set F := ModularForm.norm 𝒮ℒ f
  have hF : F ≠ 0 := ModularForm.norm_ne_zero 𝒮ℒ (fun h ↦ hf (DFunLike.coe_injective h))
  have hS : (qExpansion 1 F).order ≤
      (((k * Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat / 12 :
        ℕ) : ℕ∞) := by
    by_contra h
    exact hF (sturm_bound_levelOne (not_le.1 h))
  have hO := orderAtInfty_eq_qExpansion_order one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)
    (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)
  -- the factors
  have hq : ∀ q : 𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ, ∃ g : SL(2, ℤ),
      SlashInvariantForm.quotientFunc f q = (⇑f) ∣[k] (mapGL ℝ g) := by
    intro q
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨g, hg⟩ := r.2
      refine ⟨g⁻¹, ?_⟩
      rw [SlashInvariantForm.quotientFunc_mk, map_inv, hg]
  have hper : ∀ q ∈ (Finset.univ : Finset (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)),
      Function.Periodic (SlashInvariantForm.quotientFunc f q ∘ ofComplex) (N : ℝ) := by
    intro q _; obtain ⟨g, hg⟩ := hq q; rw [hg]
    exact slash_periodic (f : SlashInvariantForm (Gamma N) k) g
  have hhol : ∀ q ∈ (Finset.univ : Finset (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)),
      MDiff (SlashInvariantForm.quotientFunc f q) := by
    intro q _; obtain ⟨g, hg⟩ := hq q; rw [hg]
    exact (ModularFormClass.holo f).slash k _
  have hbdd : ∀ q ∈ (Finset.univ : Finset (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)),
      IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    intro q _; obtain ⟨g, hg⟩ := hq q; rw [hg]
    exact ModularFormClass.bdd_at_infty_slash f g
  have hNpos : (0 : ℝ) < N := by have := NeZero.ne N; positivity
  have hprod := orderAtInfty_prod_of_holo (fun q _ ↦ hNpos) hper hhol hbdd
  have hFeq : (⇑F : ℍ → ℂ) = ∏ q ∈ (Finset.univ : Finset (𝒮ℒ ⧸
      (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)),
      SlashInvariantForm.quotientFunc f q := by
    rw [ModularForm.coe_norm]
  -- the `2N` cosets of `±Tʲ`
  let e : Fin N × Bool → 𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ := fun x ↦
    ⟦⟨mapGL ℝ ((if x.2 then 1 else -1) * ModularGroup.T ^ (x.1 : ℤ)),
      MonoidHom.mem_range.2 ⟨_, rfl⟩⟩⟧
  have he : Function.Injective e := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have h' := QuotientGroup.eq.1 h
    rw [Subgroup.mem_subgroupOf] at h'
    obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_map.1 h'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul] at hγe
    rw [mapGL_injective hγe] at hγ
    obtain ⟨h1, h2⟩ := pmT_mem_Gamma hN j.2 j'.2 hγ
    subst h1; simp [Fin.ext h2]
  have hval : ∀ x, orderAtInfty (SlashInvariantForm.quotientFunc f (e x)) = orderAtInfty f := by
    intro x
    simp only [e, SlashInvariantForm.quotientFunc_mk]
    exact orderAtInfty_slash_pmT _ x.2 x.1
  have hle : ∑ x : Fin N × Bool, orderAtInfty (SlashInvariantForm.quotientFunc f (e x)) ≤
      ∑ q : 𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ,
        orderAtInfty (SlashInvariantForm.quotientFunc f q) := by
    rw [← Finset.sum_image (f := fun q ↦ orderAtInfty (SlashInvariantForm.quotientFunc f q))
      (fun x _ y _ h ↦ he h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun q _ _ ↦ (hbdd q (Finset.mem_univ _)).orderAtInfty_nonneg
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, EReal.nsmul_eq_mul] at hle
  rw [← hprod, ← hFeq, hO] at hle
  calc ((2 * N : ℕ) : EReal) * orderAtInfty f = ((N * 2 : ℕ) : EReal) * orderAtInfty f := by
        rw [mul_comm 2 N]
    _ ≤ ((qExpansion 1 F).order : EReal) / ((1 : ℝ) : EReal) := hle
    _ ≤ _ := by
        rw [EReal.coe_one, div_one]
        exact_mod_cast hS

/-- `|SL(2, ℤ/N)| ≤ N³`: `g ↦ (a, b, c·d₀ − c₀·d)` is injective, where `(c₀, d₀)` is a fixed
completion of the first row `(a, b)`; then `(c, d) = (c₀ + a t, d₀ + b t)`. -/
lemma card_SL2_ZMod_le (N : ℕ) [NeZero N] : Nat.card SL(2, ZMod N) ≤ N ^ 3 := by
  classical
  let w : ZMod N × ZMod N → ZMod N × ZMod N := fun ab ↦
    if h : ∃ cd : ZMod N × ZMod N, ab.1 * cd.2 - ab.2 * cd.1 = 1 then h.choose else (0, 0)
  have hw : ∀ ab : ZMod N × ZMod N, (∃ cd : ZMod N × ZMod N, ab.1 * cd.2 - ab.2 * cd.1 = 1) →
      ab.1 * (w ab).2 - ab.2 * (w ab).1 = 1 := fun ab h ↦ by
    simp only [w, h]; exact h.choose_spec
  let φ : SL(2, ZMod N) → ZMod N × ZMod N × ZMod N := fun g ↦
    (g 0 0, g 0 1, g 1 0 * (w (g 0 0, g 0 1)).2 - (w (g 0 0, g 0 1)).1 * g 1 1)
  have hdet : ∀ g : SL(2, ZMod N), g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fun g ↦ by
    have := g.2; rwa [Matrix.det_fin_two] at this
  have hrec : ∀ g : SL(2, ZMod N),
      g 1 0 = (w (g 0 0, g 0 1)).1 + g 0 0 * (φ g).2.2 ∧
      g 1 1 = (w (g 0 0, g 0 1)).2 + g 0 1 * (φ g).2.2 := by
    intro g
    have h0 := hw (g 0 0, g 0 1) ⟨(g 1 0, g 1 1), hdet g⟩
    have h1 := hdet g
    simp only at h0
    constructor
    · simp only [φ]; linear_combination (-g 1 0) * h0 + (w (g 0 0, g 0 1)).1 * h1
    · simp only [φ]; linear_combination (-g 1 1) * h0 + (w (g 0 0, g 0 1)).2 * h1
  have hinj : Function.Injective φ := by
    intro g g' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨ha, hb, ht⟩ := h
    have hc := (hrec g).1; have hd := (hrec g).2
    have hc' := (hrec g').1; have hd' := (hrec g').2
    change (φ g).2.2 = (φ g').2.2 at ht
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [hc, hc', ha, hb, ht]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hd, hd', ha, hb, ht]
  calc Nat.card SL(2, ZMod N) ≤ Nat.card (ZMod N × ZMod N × ZMod N) :=
        Nat.card_le_card_of_injective φ hinj
    _ = N ^ 3 := by simp; ring

/-- `[SL(2, ℤ) : Γ(N)] ≤ N³`, for the index as used in `two_mul_orderAtInfty_le`. -/
lemma card_quot_Gamma_le (N : ℕ) [NeZero N] :
    Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) ≤ N ^ 3 := by
  have e : Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) =
      (Gamma N).index := by
    change ((Gamma N).map (mapGL ℝ)).relIndex 𝒮ℒ = _
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective,
      Subgroup.relIndex_top_right]
  rw [e, Gamma, Subgroup.index_ker]
  exact (Nat.card_mono (Set.toFinite _) (Set.subset_univ _)).trans
    ((Nat.card_univ (α := SL(2, ZMod N))).le.trans (card_SL2_ZMod_le N))

/-- **Sturm-type bound on `Γ(N)`**: a modular form `f` of weight `k` on `Γ(N)`, `N ≥ 3`, whose
`q`-expansion in `q_N = e^{2πiτ/N}` vanishes below `B`, with `⌊km⌋ < 24B` (`m` the index of
`Γ(N)` in `SL(2, ℤ)`), is zero. -/
theorem eq_zero_of_qExpansion_coeff [NeZero N] (hN : 3 ≤ N) (f : ModularForm (Gamma N) k)
    (B : ℕ)
    (hB : (k * Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat < 24 * B)
    (h : ∀ n < B, (qExpansion N f).coeff n = 0) : f = 0 := by
  by_contra hf
  have hle := two_mul_orderAtInfty_le hN f hf
  have hNs : (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _
  have hNpos : (0 : ℝ) < N := by have := NeZero.ne N; positivity
  have hO := orderAtInfty_eq_qExpansion_order hNpos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hNs)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)
  have hord := PowerSeries.nat_le_order _ B h
  rw [hO] at hle
  set m := (k * Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat
  generalize (qExpansion (N : ℝ) f).order = o at hle hord
  induction o using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, EReal.coe_ennreal_top] at hle
    have : (⊤ : EReal) / ((N : ℝ) : EReal) = ⊤ :=
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hNpos) (EReal.coe_ne_top _)
    rw [this, EReal.mul_top_of_pos (by
      exact_mod_cast (by have := NeZero.ne N; omega : 0 < 2 * N))] at hle
    exact absurd hle (by simp)
  | coe n =>
    have hn : B ≤ n := by exact_mod_cast hord
    have hc : ((n : ℕ∞) : EReal) = ((n : ℝ) : EReal) := by simp
    rw [hc] at hle
    have e1 : ((2 * N : ℕ) : EReal) * (((n : ℝ) : EReal) / ((N : ℝ) : EReal)) =
        ((2 * n : ℕ) : EReal) := by
      rw [show ((2 * N : ℕ) : EReal) = ((2 * N : ℝ) : EReal) by norm_cast,
        ← EReal.coe_div, ← EReal.coe_mul]
      rw [show ((2 * n : ℕ) : EReal) = ((2 * n : ℝ) : EReal) by norm_cast]
      congr 1
      field_simp
    rw [e1] at hle
    have : 2 * n ≤ m / 12 := by exact_mod_cast hle
    omega

/-- **Valence bound for `Γ(N)` with explicit index bound**: a modular form `f` of weight `k ≥ 0`
on `Γ(N)`, `N ≥ 3`, whose `q_N`-expansion vanishes below `B` with `k N³ < 24B`, is zero
(`[SL(2, ℤ) : Γ(N)] ≤ N³`). -/
theorem eq_zero_of_qExpansion_coeff' [NeZero N] (hN : 3 ≤ N) (hk : 0 ≤ k)
    (f : ModularForm (Gamma N) k) (B : ℕ) (hB : k.toNat * N ^ 3 < 24 * B)
    (h : ∀ n < B, (qExpansion N f).coeff n = 0) : f = 0 := by
  refine eq_zero_of_qExpansion_coeff hN f B ?_ h
  have := card_quot_Gamma_le N
  lift k to ℕ using hk
  have e : ((k : ℤ) * (Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℤ)).toNat
      = k * Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
    rw [← Nat.cast_mul, Int.toNat_natCast]
  rw [e]
  simp only [Int.toNat_natCast] at hB
  exact lt_of_le_of_lt (Nat.mul_le_mul_left k this) hB

end QSeries.Modular
