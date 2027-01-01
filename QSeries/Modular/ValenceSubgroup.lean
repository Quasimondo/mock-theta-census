module

public import QSeries.Modular.ProjValenceSet
import Mathlib.Tactic

/-!
# Valence bounds for projectively invariant functions on subgroups containing `Γ(N)`

`eq_zero_of_projInvariant_subgroup`: if `Γ(N) ≤ G` (`N ≥ 3`), `f` is projectively invariant of
weight `k` under every `γ ∈ G`, has polynomial growth and decays like `e^{-2πB Im τ}`, and
`k [SL(2, ℤ) : G] < 12 B`, then `f = 0`. Proof: a transversal of `Γ(N)` in `G` is a set of
`[G : Γ(N)]` matrices, pairwise incongruent modulo `Γ(N)`, on which `f` is projectively invariant,
so `eq_zero_of_projInvariant_set` applies (`[SL(2, ℤ) : Γ(N)] = [G : Γ(N)] [SL(2, ℤ) : G]`).

Index of `Γ₀(N)`: the matrices `(a, b; 0, a⁻¹) mod N` lift to `Γ₀(N)`, so
`[Γ₀(N) : Γ(N)] ≥ N φ(N)`, and with `[SL(2, ℤ) : Γ(N)] ≤ N · #unimodRows N` this gives
`[SL(2, ℤ) : Γ₀(N)] · φ(N) ≤ #unimodRows N` (`index_Gamma0_mul_totient_le`; equality holds,
`N ∏_{p ∣ N} (1 + 1/p)`, but only the bound is proved). Concrete values (kernel evaluation):
`[SL(2, ℤ) : Γ₀(N)] ≤ 144, 288, 576, 2880` for `N = 80, 160, 240, 1200`.
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Real

noncomputable section

namespace QSeries.Modular

/-- `Γ(N) ≤ Γ₀(N)`. -/
lemma Gamma_le_Gamma0 (N : ℕ) : Gamma N ≤ Gamma0 N := fun γ hγ ↦ by
  rw [Gamma_mem] at hγ
  rw [Gamma0_mem]
  exact hγ.2.2.1

/-- A transversal of `Γ(N)` in `G`: a finite set of `[G : Γ(N)]` elements of `G`, pairwise
incongruent modulo `Γ(N)`. -/
lemma exists_transversal_Gamma {N : ℕ} [NeZero N] {G : Subgroup SL(2, ℤ)} :
    ∃ S : Finset SL(2, ℤ), S.card = (Gamma N).relIndex G ∧ (∀ s ∈ S, s ∈ G) ∧
      ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ Gamma N → s = t := by
  classical
  let Q := G ⧸ (Gamma N).subgroupOf G
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  let r : Q → SL(2, ℤ) := fun q ↦ ((Quotient.out q : G) : SL(2, ℤ))
  have hr : Function.Injective r := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact congrArg _ (Subtype.ext h)
  refine ⟨Finset.univ.image r, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hr, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  · intro s hs
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
    exact (Quotient.out q).2
  · intro s hs t ht hst
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 ht
    have h : (Quotient.out q)⁻¹ * Quotient.out q' ∈ (Gamma N).subgroupOf G := by
      rw [Subgroup.mem_subgroupOf]; simpa [r] using hst
    have := (QuotientGroup.eq (s := (Gamma N).subgroupOf G)).2 h
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    rw [this]

/-- **Valence bound for projectively invariant functions on a subgroup containing `Γ(N)`**: let
`N ≥ 3`, `Γ(N) ≤ G ≤ SL(2, ℤ)`, and `f : ℍ → ℂ` holomorphic with `f(γτ) = C_γ (cτ + d)^k f(τ)` for
all `γ ∈ G`, `‖f(τ)‖ ≤ K (1 + (Im τ)^{-A})` on `ℍ`, and `‖f(τ)‖ ≤ K' e^{-2πB Im τ}` for
`Im τ ≥ Y`. If `k [SL(2, ℤ) : G] < 12 B`, then `f = 0`. -/
theorem eq_zero_of_projInvariant_subgroup {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ}
    (G : Subgroup SL(2, ℤ)) (hG : Gamma N ≤ G) (f : ℍ → ℂ)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ G → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (hB : (k : ℝ) * G.index < 12 * B) :
    ∀ τ, f τ = 0 := by
  obtain ⟨S, hcard, hSG, hSinj⟩ := exists_transversal_Gamma (N := N) (G := G)
  refine eq_zero_of_projInvariant_set hN f hf (fun γ hγ ↦ hinv γ (hG hγ)) S
    (fun s hs ↦ hinv s (hSG s hs)) hSinj hgrowth B hdecay ?_
  have hidx := Subgroup.relIndex_mul_index hG
  have hpos : 0 < (Gamma N).relIndex G := Nat.pos_of_ne_zero fun h0 ↦
    Subgroup.FiniteIndex.index_ne_zero (H := Gamma N) (by rw [← hidx, h0, zero_mul])
  rw [← hidx, ← hcard]
  rw [← hcard] at hpos
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hpos
  push_cast
  nlinarith [mul_lt_mul_of_pos_left hB hp]

/-- **Valence bound on `Γ₀(N)`**: `eq_zero_of_projInvariant_subgroup` for `G = Γ₀(N)`: if `N ≥ 3`,
`f` is projectively invariant of weight `k` under `Γ₀(N)`, has polynomial growth, decays like
`e^{-2πB Im τ}`, and `k [SL(2, ℤ) : Γ₀(N)] < 12 B`, then `f = 0`. -/
theorem eq_zero_of_projInvariant_Gamma0_index {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ}
    (f : ℍ → ℂ) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (hB : (k : ℝ) * (Gamma0 N).index < 12 * B) :
    ∀ τ, f τ = 0 :=
  eq_zero_of_projInvariant_subgroup hN (Gamma0 N) (Gamma_le_Gamma0 N) f hf hinv hgrowth B hdecay hB

/-- A lift of `(u, b; 0, u⁻¹) mod N` to `Γ₀(N)`: for `a` coprime to `N`, `a s + N t = 1`, and
`m = s (β + t)`, the matrix `(a, a m − t; N, N m + s)`. -/
def gamma0Lift (N a : ℕ) (ha : Nat.Coprime a N) (β : ℤ) : SL(2, ℤ) :=
  ⟨!![(a : ℤ), a * (Nat.gcdA a N * (β + Nat.gcdB a N)) - Nat.gcdB a N;
      (N : ℤ), N * (Nat.gcdA a N * (β + Nat.gcdB a N)) + Nat.gcdA a N], by
    rw [Matrix.det_fin_two_of]
    have h := Nat.gcd_eq_gcd_ab a N
    rw [Nat.Coprime.gcd_eq_one ha, Nat.cast_one] at h
    linear_combination -h⟩

lemma gamma0Lift_zero_zero (N a : ℕ) (ha : Nat.Coprime a N) (β : ℤ) :
    gamma0Lift N a ha β 0 0 = a := rfl

lemma gamma0Lift_zero_one (N a : ℕ) (ha : Nat.Coprime a N) (β : ℤ) :
    gamma0Lift N a ha β 0 1 =
    a * (Nat.gcdA a N * (β + Nat.gcdB a N)) - Nat.gcdB a N := rfl

lemma gamma0Lift_one_zero (N a : ℕ) (ha : Nat.Coprime a N) (β : ℤ) :
    gamma0Lift N a ha β 1 0 = N := rfl

lemma gamma0Lift_mem (N a : ℕ) (ha : Nat.Coprime a N) (β : ℤ) :
    gamma0Lift N a ha β ∈ Gamma0 N := by
  rw [Gamma0_mem, gamma0Lift_one_zero, Int.cast_natCast, ZMod.natCast_self]

lemma gamma0Lift_entries {N a : ℕ} (ha : Nat.Coprime a N) (β : ℤ) :
    ((gamma0Lift N a ha β 0 0 : ℤ) : ZMod N) = a ∧
      ((gamma0Lift N a ha β 0 1 : ℤ) : ZMod N) = β := by
  have h := Nat.gcd_eq_gcd_ab a N
  rw [Nat.Coprime.gcd_eq_one ha, Nat.cast_one] at h
  have h' := congrArg (fun z : ℤ ↦ (z : ZMod N)) h
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero] at h'
  refine ⟨by rw [gamma0Lift_zero_zero, Int.cast_natCast], ?_⟩
  rw [gamma0Lift_zero_one]
  push_cast
  linear_combination (↑β + ↑(Nat.gcdB a N)) * h'.symm

/-- `[Γ₀(N) : Γ(N)] ≥ N φ(N)`. -/
lemma totient_mul_le_relIndex_Gamma (N : ℕ) [NeZero N] :
    N.totient * N ≤ (Gamma N).relIndex (Gamma0 N) := by
  classical
  let Q := Gamma0 N ⧸ (Gamma N).subgroupOf (Gamma0 N)
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let φ : (ZMod N)ˣ × ZMod N → Q := fun x ↦
    QuotientGroup.mk ⟨gamma0Lift N (x.1 : ZMod N).val (ZMod.val_coe_unit_coprime x.1)
      (x.2.val : ℤ), gamma0Lift_mem _ _ _ _⟩
  have hφ : Function.Injective φ := by
    rintro ⟨u, b⟩ ⟨u', b'⟩ h
    have h1 := (QuotientGroup.eq (s := (Gamma N).subgroupOf (Gamma0 N))).1 h
    rw [Subgroup.mem_subgroupOf, Gamma_mem'] at h1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] at h1
    have h2 := inv_mul_eq_one.1 h1
    have e := gamma0Lift_entries (ZMod.val_coe_unit_coprime u) (b.val : ℤ)
    have e' := gamma0Lift_entries (ZMod.val_coe_unit_coprime u') (b'.val : ℤ)
    have h00 := congrArg (fun g : SL(2, ZMod N) ↦ g 0 0) h2
    have h01 := congrArg (fun g : SL(2, ZMod N) ↦ g 0 1) h2
    simp only [SL_reduction_mod_hom_val] at h00 h01
    rw [e.1, e'.1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h00
    rw [e.2, e'.2, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at h01
    rw [Units.ext h00, h01]
  have := Nat.card_le_card_of_injective φ hφ
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.card_zmod] at this

/-- **Index of `Γ₀(N)`, upper bound**: `[SL(2, ℤ) : Γ₀(N)] · φ(N) ≤ #unimodRows N`. -/
theorem index_Gamma0_mul_totient_le (N : ℕ) [NeZero N] :
    (Gamma0 N).index * N.totient ≤ (unimodRows N).card := by
  have h1 := card_quot_Gamma_le_rows N
  rw [card_quot_Gamma_eq_index, ← Subgroup.relIndex_mul_index (Gamma_le_Gamma0 N)] at h1
  have h2 := totient_mul_le_relIndex_Gamma N
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h3 : N.totient * N * (Gamma0 N).index ≤ (unimodRows N).card * N :=
    (Nat.mul_le_mul_right _ h2).trans h1
  have h4 : ((Gamma0 N).index * N.totient) * N ≤ (unimodRows N).card * N := by
    calc ((Gamma0 N).index * N.totient) * N = N.totient * N * (Gamma0 N).index := by ring
      _ ≤ _ := h3
  exact Nat.le_of_mul_le_mul_right h4 hN

/-- **Valence bound on `Γ₀(N)`, with an index bound**: as `eq_zero_of_projInvariant_Gamma0_index`,
with `[SL(2, ℤ) : Γ₀(N)] ≤ m` and `k m < 12 B` (e.g. `m = 144, 288, 576, 2880` for
`N = 80, 160, 240, 1200`: `index_Gamma0_eighty_le`, …). -/
theorem eq_zero_of_projInvariant_Gamma0 {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℕ}
    (f : ℍ → ℂ) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hinv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∃ C : ℂ, ∀ τ : ℍ,
      f (γ • τ) = C * ((γ 1 0 : ℂ) * τ + γ 1 1) ^ k * f τ)
    (hgrowth : ∃ (K : ℝ) (A : ℕ), ∀ τ : ℍ, ‖f τ‖ ≤ K * (1 + τ.im⁻¹ ^ A))
    (B : ℝ) (hdecay : ∃ K Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖f τ‖ ≤ K * Real.exp (-(2 * π * B * τ.im)))
    (m : ℕ) (hm : (Gamma0 N).index ≤ m) (hB : (k : ℝ) * m < 12 * B) :
    ∀ τ, f τ = 0 := by
  refine eq_zero_of_projInvariant_Gamma0_index hN f hf hinv hgrowth B hdecay ?_
  have hm' : ((Gamma0 N).index : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left hm' hk]

/-- From `#unimodRows N = r` and `φ(N) = t`, `[SL(2, ℤ) : Γ₀(N)] ≤ r / t`. -/
lemma index_Gamma0_le_of {N : ℕ} [NeZero N] {r t m : ℕ} (hr : unimodCount N N = r)
    (ht : N.totient = t) (hm : r ≤ m * t) (ht0 : 0 < t) : (Gamma0 N).index ≤ m := by
  have h := index_Gamma0_mul_totient_le N
  rw [← unimodCount_eq, hr, ht] at h
  exact Nat.le_of_mul_le_mul_right (h.trans hm) ht0

/-- `#unimodRows 80 = 4608` (kernel evaluation). -/
lemma unimodCount_eighty : unimodCount 80 80 = 4608 := by decide +kernel

/-- `#unimodRows 160 = 18432` (kernel evaluation). -/
lemma unimodCount_oneSixty : unimodCount 160 160 = 18432 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `#unimodRows 240 = 36864` (kernel evaluation). -/
lemma unimodCount_twoForty : unimodCount 240 240 = 36864 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `#unimodRows 1200 = 921600` (kernel evaluation). -/
lemma unimodCount_twelveHundred : unimodCount 1200 1200 = 921600 := by decide +kernel

/-- `φ(80) = 32`, `φ(160) = 64`, `φ(240) = 64`, `φ(1200) = 320`. -/
lemma totient_valence_levels : Nat.totient 80 = 32 ∧ Nat.totient 160 = 64 ∧
    Nat.totient 240 = 64 ∧ Nat.totient 1200 = 320 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `[SL(2, ℤ) : Γ₀(80)] ≤ 144`. -/
theorem index_Gamma0_eighty_le : (Gamma0 80).index ≤ 144 :=
  index_Gamma0_le_of unimodCount_eighty totient_valence_levels.1
    (by norm_num) (by norm_num)

/-- `[SL(2, ℤ) : Γ₀(160)] ≤ 288`. -/
theorem index_Gamma0_oneSixty_le : (Gamma0 160).index ≤ 288 :=
  index_Gamma0_le_of unimodCount_oneSixty totient_valence_levels.2.1
    (by norm_num) (by norm_num)

/-- `[SL(2, ℤ) : Γ₀(240)] ≤ 576`. -/
theorem index_Gamma0_twoForty_le : (Gamma0 240).index ≤ 576 :=
  index_Gamma0_le_of unimodCount_twoForty totient_valence_levels.2.2.1
    (by norm_num) (by norm_num)

/-- `[SL(2, ℤ) : Γ₀(1200)] ≤ 2880`. -/
theorem index_Gamma0_twelveHundred_le : (Gamma0 1200).index ≤ 2880 :=
  index_Gamma0_le_of unimodCount_twelveHundred totient_valence_levels.2.2.2
    (by norm_num) (by norm_num)

end QSeries.Modular
