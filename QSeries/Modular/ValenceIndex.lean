module

public import QSeries.Modular.Valence
import Mathlib.Tactic

/-!
# The valence bound with the index in `PSL(2, ℤ)`, and the index of `Γ(N)`

* `neg_one_notMem_Gamma`, `index_Gamma_eq_two_mul`: for `N ≥ 3`, `−1 ∉ Γ(N)`, so
  `m = [SL(2, ℤ) : Γ(N)] = 2μ` with `μ = [SL(2, ℤ) : ±Γ(N)] = [PSL(2, ℤ) : Γ̄(N)]`
  (`μ` is the index of `Γ(N).adjoinNegOne`);
* `orderAtInfty_le_mu`: a modular form `f ≠ 0` of weight `k ≥ 0` on `Γ(N)` has
  `ord_∞ f ≤ kμ/(12N)` (v106, Lemma P86, in its exact form);
* `card_quot_Gamma_le_rows`: `m ≤ N · #{(a, b) mod N : gcd(a, b, N) = 1}` (the first row of a
  matrix of `SL(2, ℤ/N)` is unimodular, and the second row is fixed by it up to one parameter
  `t ∈ ℤ/N`).
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold

noncomputable section

namespace QSeries.Modular

/-- `−1 ∉ Γ(N)` for `N ≥ 3`. -/
lemma neg_one_notMem_Gamma {N : ℕ} (hN : 3 ≤ N) : (-1 : SL(2, ℤ)) ∉ Gamma N := by
  intro h
  rw [Gamma_mem] at h
  have h1' : ((-1 : ℤ) : ZMod N) = 1 := by
    simpa [Matrix.SpecialLinearGroup.coe_neg] using h.1
  have h2 : ((2 : ℤ) : ZMod N) = 0 := by
    push_cast at h1' ⊢; linear_combination -h1'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have := Int.le_of_dvd (by norm_num) h2
  omega

/-- **`m = 2μ`**: `[SL(2, ℤ) : Γ(N)] = 2 [SL(2, ℤ) : ±Γ(N)]` for `N ≥ 3`. -/
lemma index_Gamma_eq_two_mul {N : ℕ} (hN : 3 ≤ N) :
    (Gamma N).index = 2 * (Gamma N).adjoinNegOne.index := by
  rw [← Subgroup.relIndex_mul_index (Gamma N).le_adjoinNegOne,
    Subgroup.relIndex_adjoinNegOne_eq_two (neg_one_notMem_Gamma hN)]

/-- The index of `Γ(N)` in `𝒮ℒ` is its index in `SL(2, ℤ)`. -/
lemma card_quot_Gamma_eq_index (N : ℕ) :
    Nat.card (𝒮ℒ ⧸ ((Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) = (Gamma N).index := by
  change ((Gamma N).map (mapGL ℝ)).relIndex 𝒮ℒ = _
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective,
    Subgroup.relIndex_top_right]

/-- **Lemma P86 of v106, exact form**: for `N ≥ 3`, `k ≥ 0` and a modular form `f ≠ 0` of
weight `k` on `Γ(N)`, `ord_∞ f ≤ kμ/(12N)`, `μ = [PSL(2, ℤ) : Γ̄(N)]` (the index of `±Γ(N)` in
`SL(2, ℤ)`). -/
theorem orderAtInfty_le_mu {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℤ} (hk : 0 ≤ k)
    (f : ModularForm (Gamma N) k) (hf : f ≠ 0) :
    orderAtInfty f ≤
      (((k * (Gamma N).adjoinNegOne.index : ℤ) / (12 * N : ℝ) : ℝ) : EReal) := by
  have hle := two_mul_orderAtInfty_le hN f hf
  rw [card_quot_Gamma_eq_index, index_Gamma_eq_two_mul hN] at hle
  set μ := (Gamma N).adjoinNegOne.index
  lift k to ℕ using hk
  have e : ((k : ℤ) * ((2 * μ : ℕ) : ℤ)).toNat = 2 * k * μ := by
    rw [← Nat.cast_mul, Int.toNat_natCast]; ring
  rw [e] at hle
  have hN0 : (0 : ℝ) < N := by have := NeZero.ne N; positivity
  induction h : orderAtInfty f using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [h, EReal.mul_top_of_pos (by exact_mod_cast (by omega : 0 < 2 * N))] at hle
    exact absurd hle (by simp)
  | coe r =>
    rw [h, show ((2 * N : ℕ) : EReal) = ((2 * N : ℝ) : EReal) by norm_cast, ← EReal.coe_mul,
      show (((2 * k * μ / 12 : ℕ)) : EReal) = (((2 * k * μ / 12 : ℕ) : ℝ) : EReal) by norm_cast,
      EReal.coe_le_coe_iff] at hle
    have hle' : (2 * N : ℝ) * r ≤ ((2 * k * μ / 12 : ℕ) : ℝ) := hle
    have hdiv : ((2 * k * μ / 12 : ℕ) : ℝ) ≤ (2 * k * μ : ℕ) / 12 := Nat.cast_div_le
    refine EReal.coe_le_coe_iff.2 ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast at hdiv ⊢
    nlinarith

/-! ## The index of `Γ(N)` through unimodular rows -/

/-- `#{(a, b) ∈ [0, N)² : gcd(a, b, N) = 1}`. -/
def unimodRows (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p ↦ Nat.gcd (Nat.gcd p.1 p.2) N = 1

lemma gcd_rows_eq_one {N : ℕ} [NeZero N] (g : SL(2, ZMod N)) :
    Nat.gcd (Nat.gcd (g 0 0).val (g 0 1).val) N = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rwa [Matrix.det_fin_two] at this
  set d := Nat.gcd (Nat.gcd (g 0 0).val (g 0 1).val) N
  have h1 : (d : ℤ) ∣ ((g 0 0).val : ℤ) :=
    Int.natCast_dvd_natCast.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have h2 : (d : ℤ) ∣ ((g 0 1).val : ℤ) :=
    Int.natCast_dvd_natCast.2 ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have h3 : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
  have hz : (((g 0 0).val * (g 1 1).val - (g 0 1).val * (g 1 0).val : ℤ) : ZMod N) =
      ((1 : ℤ) : ZMod N) := by
    push_cast; simpa [ZMod.natCast_zmod_val] using hdet
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  have h4 : (d : ℤ) ∣ 1 := by
    have := dvd_add (dvd_sub (dvd_mul_of_dvd_left h1 ((g 1 1).val : ℤ))
      (dvd_mul_of_dvd_left h2 ((g 1 0).val : ℤ))) (h3.trans hz)
    simpa using this
  have := Int.eq_one_of_dvd_one (by positivity) h4
  exact_mod_cast this

/-- `|SL(2, ℤ/N)| ≤ N · #{unimodular rows mod N}`. -/
lemma card_SL2_ZMod_le_rows (N : ℕ) [NeZero N] :
    Nat.card SL(2, ZMod N) ≤ (unimodRows N).card * N := by
  classical
  let w : ZMod N × ZMod N → ZMod N × ZMod N := fun ab ↦
    if h : ∃ cd : ZMod N × ZMod N, ab.1 * cd.2 - ab.2 * cd.1 = 1 then h.choose else (0, 0)
  have hw : ∀ ab : ZMod N × ZMod N, (∃ cd : ZMod N × ZMod N, ab.1 * cd.2 - ab.2 * cd.1 = 1) →
      ab.1 * (w ab).2 - ab.2 * (w ab).1 = 1 := fun ab h ↦ by
    simp only [w, h]; exact h.choose_spec
  let t : SL(2, ZMod N) → ZMod N := fun g ↦
    g 1 0 * (w (g 0 0, g 0 1)).2 - (w (g 0 0, g 0 1)).1 * g 1 1
  have hdet : ∀ g : SL(2, ZMod N), g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fun g ↦ by
    have := g.2; rwa [Matrix.det_fin_two] at this
  have hrec : ∀ g : SL(2, ZMod N),
      g 1 0 = (w (g 0 0, g 0 1)).1 + g 0 0 * t g ∧
      g 1 1 = (w (g 0 0, g 0 1)).2 + g 0 1 * t g := by
    intro g
    have h0 := hw (g 0 0, g 0 1) ⟨(g 1 0, g 1 1), hdet g⟩
    have h1 := hdet g
    simp only at h0
    constructor
    · simp only [t]; linear_combination (-g 1 0) * h0 + (w (g 0 0, g 0 1)).1 * h1
    · simp only [t]; linear_combination (-g 1 1) * h0 + (w (g 0 0, g 0 1)).2 * h1
  let T : Finset ((ℕ × ℕ) × ℕ) := unimodRows N ×ˢ Finset.range N
  let ψ : SL(2, ZMod N) → T := fun g ↦ ⟨(((g 0 0).val, (g 0 1).val), (t g).val), by
    simp only [T, unimodRows, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, gcd_rows_eq_one g⟩, ZMod.val_lt _⟩⟩
  have hinj : Function.Injective ψ := by
    intro g g' h
    simp only [ψ, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ha, hb⟩, ht⟩ := h
    have ha' := ZMod.val_injective _ ha
    have hb' := ZMod.val_injective _ hb
    have ht' := ZMod.val_injective _ ht
    have hc := (hrec g).1; have hd := (hrec g).2
    have hc' := (hrec g').1; have hd' := (hrec g').2
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha'
    · exact hb'
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      rw [hc, hc', ha', hb', ht']
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hd, hd', ha', hb', ht']
  calc Nat.card SL(2, ZMod N) ≤ Nat.card T := Nat.card_le_card_of_injective ψ hinj
    _ = (unimodRows N).card * N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product, Finset.card_range]

/-- `[SL(2, ℤ) : Γ(N)] ≤ N · #{unimodular rows mod N}`. -/
lemma card_quot_Gamma_le_rows (N : ℕ) [NeZero N] :
    Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) ≤
      (unimodRows N).card * N := by
  rw [card_quot_Gamma_eq_index, Gamma, Subgroup.index_ker]
  exact (Nat.card_mono (Set.toFinite _) (Set.subset_univ _)).trans
    ((Nat.card_univ (α := SL(2, ZMod N))).le.trans (card_SL2_ZMod_le_rows N))

/-- The count of unimodular rows by a recursion (for kernel evaluation). -/
def unimodRow (N a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => unimodRow N a b + if Nat.gcd (Nat.gcd a b) N = 1 then 1 else 0

/-- `Σ_{a < n} unimodRow N a N`. -/
def unimodCount (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => unimodCount N a + unimodRow N a N

lemma unimodRow_eq (N a n : ℕ) :
    unimodRow N a n = ∑ b ∈ Finset.range n, if Nat.gcd (Nat.gcd a b) N = 1 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unimodRow, ih, Finset.sum_range_succ]

lemma unimodCount_eq (N : ℕ) : unimodCount N N = (unimodRows N).card := by
  have h : ∀ n, unimodCount N n = ∑ a ∈ Finset.range n, unimodRow N a N := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [unimodCount, ih, Finset.sum_range_succ]
  rw [h, unimodRows, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ ↦ unimodRow_eq N a N

end QSeries.Modular
