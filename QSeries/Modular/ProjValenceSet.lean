module

public import QSeries.Modular.ProjValence
import Mathlib.Tactic

/-!
# A valence bound for projectively invariant functions, with a set of decaying cosets

Generalisation of `eq_zero_of_projInvariant_index`: there, the `2N` cosets of `±Tʲ` in
`SL(2, ℤ)/Γ(N)` contribute the decay of `f` to the product of the translates. Here we allow any
finite set `S ⊆ SL(2, ℤ)` of matrices, pairwise incongruent modulo `Γ(N)`, on which `f` is
projectively invariant (`f ∣[k] s = C_s f`). Each coset `sΓ(N)` contributes
`O(e^{-2πB Im τ})` (`slash_set_isBigO`), so `ord_∞ F¹² ≥ 12 |S| B`, and
`k [SL(2, ℤ) : Γ(N)] < 12 |S| B` forces `f = 0` (`eq_zero_of_projInvariant_set`); with
`[SL(2, ℤ) : Γ(N)] ≤ N · #unimodRows N` the condition `k N #unimodRows N < 12 |S| B` suffices
(`eq_zero_of_projInvariant_set_rows`). Also `#unimodRows 40 = 1152` (`unimodRows_forty`).
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup Filter Asymptotics
open Function Topology
open scoped MatrixGroups ModularForm Manifold Real

noncomputable section

namespace QSeries.Modular

/-- The elementary form `f(sτ) = C (cτ + d)^k f(τ)` gives `f ∣[k] s = C • f`. -/
lemma slash_eq_smul_of {k : ℕ} {f : ℍ → ℂ} {s : SL(2, ℤ)} {C : ℂ}
    (hC : ∀ τ : ℍ, f (s • τ) = C * ((s 1 0 : ℂ) * τ + s 1 1) ^ k * f τ) :
    f ∣[(k : ℤ)] s = C • f := by
  refine funext fun τ ↦ ?_
  have hd : denom s τ = (s 1 0 : ℂ) * τ + s 1 1 := by simp [denom]
  have hne : (s 1 0 : ℂ) * τ + s 1 1 ≠ 0 := hd ▸ denom_ne_zero _ _
  rw [SL_slash_apply, hC, hd, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_natCast]
  field_simp

/-- If `f ∣[k] s = C • f` and `s⁻¹ g ∈ Γ(N)`, then `f ∣[k] g` decays like `f`. -/
lemma slash_set_isBigO {N k : ℕ} {f : ℍ → ℂ} (hP : ProjInv N k f) {B K Y : ℝ}
    (hdec : ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    {s : SL(2, ℤ)} {C : ℂ} (hs : f ∣[(k : ℤ)] s = C • f) (g : SL(2, ℤ))
    (hg : s⁻¹ * g ∈ Gamma N) :
    (f ∣[(k : ℤ)] g) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * B * τ.im)) := by
  obtain ⟨C', hC'⟩ := hP _ hg
  rw [show g = s * (s⁻¹ * g) by group, SlashAction.slash_mul, hs, SL_smul_slash, hC', smul_smul]
  refine IsBigO.of_bound (‖C * C'‖ * K) ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop Y)] with τ hτ
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdec τ hτ) (norm_nonneg _)

-- `hN` is kept for uniformity with `eq_zero_of_projInvariant_index`; it is not needed here
set_option linter.unusedVariables false in
/-- **Valence bound for projectively invariant functions, with a set of decaying cosets**: let
`N ≥ 3` and `f : ℍ → ℂ` holomorphic with `f(γτ) = C_γ (cτ + d)^k f(τ)` for all `γ ∈ Γ(N)`,
`‖f(τ)‖ ≤ K (1 + (Im τ)^{-A})` on `ℍ`, and `‖f(τ)‖ ≤ K' e^{-2πB Im τ}` for `Im τ ≥ Y`. Let `S` be
a finite set of matrices, pairwise incongruent modulo `Γ(N)`, with `f(sτ) = C_s (cτ + d)^k f(τ)`
for `s ∈ S`. If `k [SL(2, ℤ) : Γ(N)] < 12 |S| B`, then `f = 0`. -/
theorem eq_zero_of_projInvariant_set {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ} (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (S : Finset SL(2, ℤ))
    (hS : ∀ s ∈ S, ∃ C : ℂ, ∀ τ : ℍ, f (s • τ) = C * ((s 1 0 : ℂ) * τ + s 1 1) ^ k * f τ)
    (hSinj : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ Gamma N → s = t)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (hB : (k : ℝ) * (Gamma N).index < 12 * S.card * B) :
    ∀ τ, f τ = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨τ₀, hτ₀⟩ := hne
  have hf0 : f ≠ 0 := fun h ↦ hτ₀ (by simp [h])
  obtain ⟨K, A, hK⟩ := hgrowth
  have hK0 : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (hK τ₀)
    have h2 : 0 < 1 + τ₀.im⁻¹ ^ A := by have := τ₀.im_pos; positivity
    exact nonneg_of_mul_nonneg_left h1 h2
  have hP : ProjInv N k f := projInv_of hinv
  -- step 1: every translate is bounded at `i∞`
  have hbdd : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (f ∣[(k : ℤ)] g) := by
    intro g
    obtain ⟨C, hC⟩ := (hP.slash g).periodic
    have hφ0 : (f ∣[(k : ℤ)] g) (g⁻¹ • τ₀) ≠ 0 := by
      rw [SL_slash_apply, smul_inv_smul]
      exact mul_ne_zero hτ₀ (zpow_ne_zero _ (denom_ne_zero _ _))
    obtain ⟨K₂, hK₂⟩ := norm_slash_le_translate hK0 hK k N g (g⁻¹ • τ₀)
    have hC1 := norm_eq_one_of_growth hC hφ0 hK₂
    obtain ⟨K₁, hK₁⟩ := norm_slash_le_strip hK0 hK k N g
    exact isBoundedAtImInfty_of_periodic (hf.slash _ _) hC1 hC hK₁
  -- step 2: the product over the cosets, and its twelfth power
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma N)
  set m := Fintype.card (SL(2, ℤ) ⧸ Gamma N)
  set F := projNorm N k f
  have hF0 : F ≠ 0 := projNorm_ne_zero hf hf0
  have hG := pow_twelve_slash hF0 (projNorm_slash hP)
  have hFhol : MDiff F := MDifferentiable.prod fun q _ ↦ hf.slash _ _
  have hFbdd : IsBoundedAtImInfty F := by
    have := IsBigO.finsetProd (s := Finset.univ) (g := fun _ ↦ (1 : ℍ → ℝ))
      (f := fun q : SL(2, ℤ) ⧸ Gamma N ↦ f ∣[(k : ℤ)] q.out) (l := atImInfty)
      (fun q _ ↦ hbdd q.out)
    refine this.congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · simp [F, projNorm, Finset.prod_apply]
    · simp
  let M := levelOneOf (F ^ 12) _ hG (hFhol.pow 12) (by
    refine (hFbdd.pow 12).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · simp
    · simp)
  -- step 3: the cosets `sΓ(N)`, `s ∈ S`, give the decay of `F¹²`
  obtain ⟨Kd, Y, hdec⟩ := hdecay
  have := Gamma_normal N
  set T : Finset (SL(2, ℤ) ⧸ Gamma N) := S.image (QuotientGroup.mk : SL(2, ℤ) → SL(2, ℤ) ⧸ Gamma N)
  have hT : T.card = S.card :=
    Finset.card_image_of_injOn fun s hs t ht h ↦ hSinj s hs t ht (QuotientGroup.eq.1 h)
  set w : SL(2, ℤ) ⧸ Gamma N → ℍ → ℝ := fun q τ ↦
    if q ∈ T then Real.exp (-(2 * π * B * τ.im)) else 1
  have hw : ∀ q ∈ Finset.univ, (f ∣[(k : ℤ)] q.out) =O[atImInfty] w q := by
    intro q _
    by_cases hq : q ∈ T
    · simp only [w, hq, ↓reduceIte]
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨C, hC⟩ := hS s hs
      refine slash_set_isBigO hP hdec (slash_eq_smul_of hC) _ ?_
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    · simp only [w, hq, ↓reduceIte]
      exact hbdd q.out
  have hprod := IsBigO.finsetProd hw
  have hdecG : (⇑M) =O[atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * (12 * S.card * B))) := by
    refine (hprod.pow 12).congr (fun τ ↦ ?_) (fun τ ↦ ?_)
    · change _ = (F ^ 12) τ
      simp [F, projNorm, Finset.prod_apply]
    · simp only [w]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hT, ← pow_mul,
        ← Real.exp_nat_mul]
      congr 1; push_cast; ring
  have hord := le_orderAtInfty_of_isBigO hdecG
  have hO := orderAtInfty_eq_qExpansion_order one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex M one_mem_strictPeriods_SL)
    (ModularFormClass.holo M) (ModularFormClass.bdd_at_infty M)
  rw [hO, EReal.coe_one, div_one] at hord
  have hm : (m : ℝ) = (Gamma N).index := by
    simp [m, Subgroup.index, Nat.card_eq_fintype_card]
  have hSt : (((12 * ((k : ℤ) * m)).toNat / 12 : ℕ) : ℕ∞) < (qExpansion 1 M).order := by
    have e1 : (12 * ((k : ℤ) * m)).toNat / 12 = k * m := by
      rw [show (12 * ((k : ℤ) * m)) = ((12 * (k * m) : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]; omega
    rw [e1]
    generalize (qExpansion 1 M).order = o at hord
    induction o using ENat.recTopCoe with
    | top => exact ENat.natCast_lt_top _
    | coe n =>
      have h1 : ((12 * S.card * B : ℝ)) ≤ n := by
        have hc : ((n : ℕ∞) : EReal) = ((n : ℝ) : EReal) := by simp
        rw [hc] at hord; exact_mod_cast hord
      have h2 : ((k * m : ℕ) : ℝ) < n := by push_cast; rw [hm]; linarith
      exact_mod_cast h2
  have hM0 := sturm_bound_levelOne hSt
  apply hF0
  funext τ
  have h12 := congrArg (fun G : ModularForm 𝒮ℒ _ ↦ (G : ℍ → ℂ) τ) hM0
  change (F ^ 12) τ = 0 at h12
  simpa using h12

/-- **Valence bound with a set of decaying cosets, with the rows bound**: as
`eq_zero_of_projInvariant_set`, with `k N #unimodRows N < 12 |S| B` in place of
`k [SL(2, ℤ) : Γ(N)] < 12 |S| B` (`[SL(2, ℤ) : Γ(N)] ≤ N · #unimodRows N`,
`card_quot_Gamma_le_rows`). -/
theorem eq_zero_of_projInvariant_set_rows {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ} (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (S : Finset SL(2, ℤ))
    (hS : ∀ s ∈ S, ∃ C : ℂ, ∀ τ : ℍ, f (s • τ) = C * ((s 1 0 : ℂ) * τ + s 1 1) ^ k * f τ)
    (hSinj : ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ Gamma N → s = t)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (hB : (k : ℝ) * N * (unimodRows N).card < 12 * S.card * B) :
    ∀ τ, f τ = 0 := by
  refine eq_zero_of_projInvariant_set hN f hf hinv S hS hSinj hgrowth B hdecay ?_
  have h1 := card_quot_Gamma_le_rows N
  rw [card_quot_Gamma_eq_index] at h1
  have h2 : ((Gamma N).index : ℝ) ≤ (unimodRows N).card * N := by exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

/-- `#unimodRows 40 = 1152`. -/
lemma unimodRows_forty : (unimodRows 40).card = 1152 := by decide +kernel

end QSeries.Modular
