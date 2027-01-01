module

public import MockTheta.N17Crit
public import MockTheta.Z2Reduce
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# v272 Theorem 303: the criterion of v261 with one prime above `ℓ`

`R_r = Res_T(A_r, B_r) ∈ ℤ[ρ]` (`Z2.zf_Rgen r` evaluated at `ρ`). For a prime `ℓ ∤ r`:

* `n77_pp_dvd_iff_modL`: `ℓ ∣ q(ρ)` in `ℤ[ρ] = Algebra.adjoin ℤ {ρ}` iff `Φ_r ∣ q` in `𝔽_ℓ[X]`
  (for every `q ∈ ℤ[X]`); so the condition does not depend on the choice of `ρ`;
* `n77_pp_modL_iff_hub`: `Φ_r ∤ q` in `𝔽_ℓ[X]` iff `q(x₀) ≠ 0` at one primitive `r`-th root
  of unity `x₀` of `\bar 𝔽_ℓ = AlgebraicClosure (ZMod ℓ)`;
* the forms (a), (b), (c) of the text and their equivalence (`n77_pp_equiv`);
* `n77_pp_noPair`: the conclusion of Theorem 303;
* `n77_pp_norm`: `ℓ ∣ R_r` in `ℤ[ρ]` gives `ℓ^{φ(r)} ∣ N_r`.
-/

@[expose] public section

open Finset Polynomial
open scoped Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z2 MockTheta.N1

/-! ### Divisibility by `ℓ` in `ℤ[ρ]` and in `𝔽_ℓ[X]` -/

/-- `ℓ ∣ q(ρ)` in `ℤ[ρ] = Algebra.adjoin ℤ {ρ}`. -/
def n77_pp_Dvd (ℓ : ℕ) (q : ℤ[X]) (ρ : ℂ) : Prop :=
  ∃ y ∈ Algebra.adjoin ℤ ({ρ} : Set ℂ), aeval ρ q = (ℓ : ℂ) * y

/-- `Φ_r ∣ q` in `𝔽_ℓ[X]`. -/
def n77_pp_ModL (r ℓ : ℕ) (q : ℤ[X]) : Prop :=
  cyclotomic r (ZMod ℓ) ∣ q.map (Int.castRingHom (ZMod ℓ))

/-- `Φ_r ∣ q` in `𝔽_ℓ[X]` iff `q = Φ_r s + ℓ t` in `ℤ[X]`. -/
lemma n77_pp_modL_iff {r ℓ : ℕ} {q : ℤ[X]} :
    n77_pp_ModL r ℓ q ↔ ∃ s t : ℤ[X], q = cyclotomic r ℤ * s + C (ℓ : ℤ) * t := by
  constructor
  · rintro ⟨sb, hsb⟩
    obtain ⟨s, rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod ℓ))
      (ZMod.intCast_surjective) sb
    have h0 : (q - cyclotomic r ℤ * s).map (Int.castRingHom (ZMod ℓ)) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, map_cyclotomic, hsb, sub_self]
    obtain ⟨t, ht⟩ := (C_dvd_iff_dvd_coeff (ℓ : ℤ) _).2 fun i ↦ by
      have := congrArg (fun p ↦ p.coeff i) h0
      simp only [coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    exact ⟨s, t, by rw [← ht]; ring⟩
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.map (Int.castRingHom (ZMod ℓ)), ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_cyclotomic, map_C]
    simp

lemma n77_pp_aeval_cyc {r : ℕ} (hr : 0 < r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) :
    aeval ρ (cyclotomic r ℤ) = 0 := by
  rw [cyclotomic_eq_minpoly hρ hr]; exact minpoly.aeval ℤ ρ

/-- `ℓ ∣ q(ρ)` in `ℤ[ρ]` iff `Φ_r ∣ q` modulo `ℓ`. -/
theorem n77_pp_dvd_iff_modL {r ℓ : ℕ} (hr : 0 < r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r)
    (q : ℤ[X]) : n77_pp_Dvd ℓ q ρ ↔ n77_pp_ModL r ℓ q := by
  rw [n77_pp_modL_iff]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨t, rfl⟩ := hy
    have h0 : aeval ρ (q - C (ℓ : ℤ) * t) = 0 := by
      simp only [map_sub, map_mul, eq_intCast, Int.cast_natCast]
      rw [e]; simp
    have hd := minpoly.isIntegrallyClosed_dvd (hρ.isIntegral hr) h0
    rw [← cyclotomic_eq_minpoly hρ hr] at hd
    obtain ⟨s, hs⟩ := hd
    exact ⟨s, t, by rw [← hs]; ring⟩
  · rintro ⟨s, t, rfl⟩
    refine ⟨aeval ρ t, Algebra.adjoin_singleton_eq_range_aeval ℤ ρ ▸ ⟨t, rfl⟩, ?_⟩
    simp [n77_pp_aeval_cyc hr hρ]

/-- The condition does not depend on the choice of `ρ`. -/
theorem n77_pp_dvd_indep {r ℓ : ℕ} (hr : 0 < r) {ρ ρ' : ℂ} (hρ : IsPrimitiveRoot ρ r)
    (hρ' : IsPrimitiveRoot ρ' r) (q : ℤ[X]) : n77_pp_Dvd ℓ q ρ ↔ n77_pp_Dvd ℓ q ρ' := by
  rw [n77_pp_dvd_iff_modL hr hρ, n77_pp_dvd_iff_modL hr hρ']

/-! ### The primitive roots of unity in `\bar 𝔽_ℓ` -/

/-- `\bar 𝔽_ℓ`. -/
abbrev n77_pp_Fb (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure (ZMod ℓ)

instance n77_pp_charP (ℓ : ℕ) [Fact ℓ.Prime] : CharP (n77_pp_Fb ℓ) ℓ :=
  charP_of_injective_algebraMap (algebraMap (ZMod ℓ) (n77_pp_Fb ℓ)).injective ℓ

lemma n77_pp_castFb (ℓ : ℕ) [Fact ℓ.Prime] :
    Int.castRingHom (n77_pp_Fb ℓ) =
      (algebraMap (ZMod ℓ) (n77_pp_Fb ℓ)).comp (Int.castRingHom (ZMod ℓ)) :=
  RingHom.ext_int _ _

/-- `Φ_r ∤ q` modulo `ℓ` iff `q(x₀) ≠ 0` at some primitive `r`-th root of unity `x₀ ∈ \bar 𝔽_ℓ`. -/
theorem n77_pp_modL_iff_hub {r ℓ : ℕ} [Fact ℓ.Prime] (hr : 0 < r) (hlr : ¬ ℓ ∣ r) (q : ℤ[X]) :
    ¬ n77_pp_ModL r ℓ q ↔ ∃ x0 : n77_pp_Fb ℓ, IsPrimitiveRoot x0 r ∧
      (q.map (Int.castRingHom (n77_pp_Fb ℓ))).eval x0 ≠ 0 := by
  set K := n77_pp_Fb ℓ
  set ι := algebraMap (ZMod ℓ) K
  have hmapK : q.map (Int.castRingHom K) = (q.map (Int.castRingHom (ZMod ℓ))).map ι := by
    rw [Polynomial.map_map, ← n77_pp_castFb]
  constructor
  · intro hM
    by_contra hall
    simp only [not_exists, not_and, ne_eq, not_not] at hall
    apply hM
    have hne : NeZero (r : K) := ⟨fun h0 ↦ hlr ((CharP.cast_eq_zero_iff K ℓ r).1 h0)⟩
    rw [n77_pp_ModL, ← map_dvd_map ι ι.injective (cyclotomic.monic r _), map_cyclotomic,
      ← hmapK]
    by_cases hq0 : q.map (Int.castRingHom K) = 0
    · rw [hq0]; exact dvd_zero _
    have hsplit : ((cyclotomic r K).roots.map fun a ↦ X - C a).prod = cyclotomic r K :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (cyclotomic.monic r K)
        IsAlgClosed.card_roots_eq_natDegree
    rw [← hsplit, Multiset.prod_X_sub_C_dvd_iff_le_roots hq0,
      Multiset.le_iff_subset (roots_cyclotomic_nodup)]
    intro μ hμ
    have hμr : (cyclotomic r K).IsRoot μ := (mem_roots (cyclotomic_ne_zero r K)).1 hμ
    rw [isRoot_cyclotomic_iff] at hμr
    exact (mem_roots hq0).2 (hall μ hμr)
  · rintro ⟨x0, hx0, hne⟩ ⟨s, hs⟩
    apply hne
    rw [hmapK, hs, Polynomial.map_mul, eval_mul, map_cyclotomic,
      (hx0.isRoot_cyclotomic hr).eq_zero, zero_mul]

/-! ### Resultants over a field -/

/-- `Res(f, Π(X − β)) = Π (−1)^m f(β)` over any commutative ring. -/
lemma n77_pp_res_prod {K : Type*} [CommRing K] [Nontrivial K] (f : K[X]) (m : ℕ)
    (hf : f.natDegree ≤ m) (s : Multiset K) :
    resultant f (s.map fun β ↦ X - C β).prod m (Multiset.card s) =
      (s.map fun β ↦ (-1) ^ m * f.eval β).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons, add_comm, ← ih]
    have e := resultant_mul_right f (X - C a) (s.map fun β ↦ X - C β).prod m hf
    rw [natDegree_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card] at e
    rw [e, resultant_X_sub_C_right _ _ _ hf]

/-- Over an algebraically closed field: `Res(A, B) ≠ 0` (degrees `(d, d)`, `B` monic of degree
`d`) iff `A`, `B` are coprime. -/
lemma n77_pp_res_ne_zero_iff {K : Type*} [Field K] [IsAlgClosed K] (d : ℕ) (x u : K) :
    resultant (zf_Apol d x) (zf_Bpol d u) d d ≠ 0 ↔ IsCoprime (zf_Apol d x) (zf_Bpol d u) := by
  set A := zf_Apol d x
  set B := zf_Bpol d u
  have hBm : B.Monic := zf_Bpol_monic d u
  have hBd : B.natDegree = d := zf_Bpol_natDegree d u
  have hcard : Multiset.card B.roots = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hBd]
  have hsplit : (B.roots.map fun β ↦ X - C β).prod = B :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hBm (by rw [hcard, hBd])
  have e := n77_pp_res_prod A d (zf_Apol_natDegree d x) B.roots
  rw [hsplit, hcard] at e
  rw [e, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K A B]
  simp only [coe_aeval_eq_eval]
  rw [ne_eq, Multiset.prod_eq_zero_iff]
  constructor
  · intro h a
    by_cases hb : B.eval a = 0
    · left
      intro ha
      apply h
      rw [Multiset.mem_map]
      exact ⟨a, (mem_roots hBm.ne_zero).2 hb, by rw [ha, mul_zero]⟩
    · exact Or.inr hb
  · intro h hm
    obtain ⟨β, hβ, e0⟩ := Multiset.mem_map.1 hm
    have hβ0 : B.eval β = 0 := (mem_roots hBm.ne_zero).1 hβ
    rcases h β with h1 | h1
    · exact h1 (by
        rcases mul_eq_zero.1 e0 with h2 | h2
        · exact absurd h2 (pow_ne_zero _ (by norm_num))
        · exact h2)
    · exact h1 hβ0

/-- `R_r(x)` for `x` in any commutative ring is `Res(A_r(x), B_r(x^{r−1}))`. -/
lemma n77_pp_Rgen_eval {K : Type*} [CommRing K] (r : ℕ) (x : K) :
    ((zf_Rgen r).map (Int.castRingHom K)).eval x = resultant (zf_Apol ((r - 1) / 2) x)
      (zf_Bpol ((r - 1) / 2) (x ^ (r - 1))) ((r - 1) / 2) ((r - 1) / 2) := by
  have := resultant_map_map (zf_Apol ((r - 1) / 2) (X : ℤ[X]))
    (zf_Bpol ((r - 1) / 2) ((X : ℤ[X]) ^ (r - 1))) ((r - 1) / 2) ((r - 1) / 2)
    (eval₂RingHom (Int.castRingHom K) x)
  rw [zf_Apol_map, zf_Bpol_map, coe_eval₂RingHom, eval₂_X, eval₂_X_pow] at this
  rw [eval_map, zf_Rgen]
  exact this.symm

lemma n77_pp_Apol_eval {K : Type*} [CommRing K] (r : ℕ) (x t : K) :
    (zf_Apol ((r - 1) / 2) x).eval t = n1_W r x t := by
  simp [zf_Apol, n1_W, eval_finsetSum, zf_cR, n1_c]

lemma n77_pp_Bpol_eval {K : Type*} [CommRing K] (r : ℕ) (u t : K) :
    (zf_Bpol ((r - 1) / 2) u).eval t = n1_B r u t := by
  simp [zf_Bpol, n1_B, eval_finsetSum, zf_cR, n1_c]

/-- A common zero `t` of `A_r(x; ·)` and `B_r(x^{r−1}; ·)` in any commutative ring gives
`R_r(x) = 0` (`R_r = U A_r + V B_r`, `r ≥ 3`). -/
lemma n77_pp_bezout {D : Type*} [CommRing D] {r : ℕ} (hd0 : 0 < (r - 1) / 2) (x t : D)
    (hA : n1_W r x t = 0) (hB : n1_B r (x ^ (r - 1)) t = 0) :
    (zf_Rgen r).eval₂ (Int.castRingHom D) x = 0 := by
  obtain ⟨U, V, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (zf_Apol ((r - 1) / 2) (X : ℤ[X]))
    (zf_Bpol ((r - 1) / 2) ((X : ℤ[X]) ^ (r - 1))) (zf_Apol_natDegree _ _)
    (zf_Bpol_natDegree _ _).le (Or.inl hd0.ne')
  set ev := eval₂RingHom (Int.castRingHom D) x
  have e2 := congrArg (fun F ↦ (F.map ev).eval t) e
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul, eval_C,
    zf_Apol_map, zf_Bpol_map, map_pow, n77_pp_Apol_eval, n77_pp_Bpol_eval] at e2
  rw [show ev X = x from eval₂_X _ _, hA, hB, zero_mul, zero_mul, add_zero] at e2
  rw [zf_Rgen]
  exact e2.symm

/-! ### The forms (a), (b), (c) -/

/-- `ℓ ∣ R_r` in `ℤ[ρ]`; the condition (a) of the text is its negation. -/
abbrev n77_pp_DvdR (r ℓ : ℕ) (ρ : ℂ) : Prop := n77_pp_Dvd ℓ (zf_Rgen r) ρ

/-- `R_r` as an element of `ℤ[ρ]`. -/
def n77_pp_Rel (r : ℕ) (ρ : ℂ) : Algebra.adjoin ℤ ({ρ} : Set ℂ) :=
  aeval (⟨ρ, Algebra.self_mem_adjoin_singleton ℤ ρ⟩ : Algebra.adjoin ℤ ({ρ} : Set ℂ)) (zf_Rgen r)

lemma n77_pp_Rel_coe (r : ℕ) (ρ : ℂ) : (n77_pp_Rel r ρ : ℂ) = aeval ρ (zf_Rgen r) := by
  rw [n77_pp_Rel, aeval_subalgebra_coe]

/-- (b): `R_r` lies outside at least one prime ideal of `ℤ[ρ]` above `ℓ`. -/
def n77_pp_CondB (r ℓ : ℕ) (ρ : ℂ) : Prop :=
  ∃ 𝔭 : Ideal (Algebra.adjoin ℤ ({ρ} : Set ℂ)), 𝔭.IsPrime ∧
    ((ℓ : ℕ) : Algebra.adjoin ℤ ({ρ} : Set ℂ)) ∈ 𝔭 ∧ n77_pp_Rel r ρ ∉ 𝔭

/-- (c): for one primitive `r`-th root of unity `x₀ ∈ \bar 𝔽_ℓ`, `A_r`, `B_r` formed with `x₀`
are coprime. -/
def n77_pp_CondC (r ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ x0 : n77_pp_Fb ℓ, IsPrimitiveRoot x0 r ∧
    IsCoprime (zf_Apol ((r - 1) / 2) x0) (zf_Bpol ((r - 1) / 2) x0⁻¹)

/-- The common form: `R_r(x₀) ≠ 0` at one primitive `r`-th root of unity `x₀ ∈ \bar 𝔽_ℓ`. -/
def n77_pp_Hub (r ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ x0 : n77_pp_Fb ℓ, IsPrimitiveRoot x0 r ∧
    ((zf_Rgen r).map (Int.castRingHom (n77_pp_Fb ℓ))).eval x0 ≠ 0

lemma n77_pp_a_iff_hub {r ℓ : ℕ} [Fact ℓ.Prime] (hr : 0 < r) (hlr : ¬ ℓ ∣ r) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ r) : ¬ n77_pp_DvdR r ℓ ρ ↔ n77_pp_Hub r ℓ := by
  rw [n77_pp_DvdR, n77_pp_dvd_iff_modL hr hρ, n77_pp_modL_iff_hub hr hlr, n77_pp_Hub]

lemma n77_pp_hub_iff_c {r ℓ : ℕ} [Fact ℓ.Prime] (hr : 0 < r) :
    n77_pp_Hub r ℓ ↔ n77_pp_CondC r ℓ := by
  refine exists_congr fun x0 ↦ and_congr_right fun hx0 ↦ ?_
  have hinv : x0 ^ (r - 1) = x0⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel hr, hx0.pow_eq_one])
  rw [n77_pp_Rgen_eval, hinv, n77_pp_res_ne_zero_iff]

lemma n77_pp_b_not_dvd {r ℓ : ℕ} {ρ : ℂ} (hb : n77_pp_CondB r ℓ ρ) : ¬ n77_pp_DvdR r ℓ ρ := by
  rintro ⟨y, hy, e⟩
  obtain ⟨𝔭, -, hℓ, hR⟩ := hb
  apply hR
  have : n77_pp_Rel r ρ = ((ℓ : ℕ) : Algebra.adjoin ℤ ({ρ} : Set ℂ)) * ⟨y, hy⟩ :=
    Subtype.ext (by rw [n77_pp_Rel_coe, e]; simp)
  rw [this]
  exact 𝔭.mul_mem_right _ hℓ

lemma n77_pp_hub_b {r ℓ : ℕ} [Fact ℓ.Prime] (hr : 0 < r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r)
    (hH : n77_pp_Hub r ℓ) : n77_pp_CondB r ℓ ρ := by
  obtain ⟨x0, hx0, hne⟩ := hH
  have hint := hρ.isIntegral hr
  let e := minpoly.equivAdjoin hint
  have hroot : (minpoly ℤ ρ).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0 = 0 := by
    rw [← cyclotomic_eq_minpoly hρ hr, eval₂_eq_eval_map, map_cyclotomic]
    exact (hx0.isRoot_cyclotomic hr).eq_zero
  let ψ0 : AdjoinRoot (minpoly ℤ ρ) →+* n77_pp_Fb ℓ :=
    AdjoinRoot.lift (Int.castRingHom (n77_pp_Fb ℓ)) x0 hroot
  let Ψ : Algebra.adjoin ℤ ({ρ} : Set ℂ) →ₐ[ℤ] n77_pp_Fb ℓ :=
    ψ0.toIntAlgHom.comp e.symm.toAlgHom
  have hΨρ : Ψ ⟨ρ, Algebra.self_mem_adjoin_singleton ℤ ρ⟩ = x0 := by
    have h1 : e (AdjoinRoot.root (minpoly ℤ ρ)) = ⟨ρ, Algebra.self_mem_adjoin_singleton ℤ ρ⟩ :=
      Subtype.ext (by rw [minpoly.coe_equivAdjoin]; exact AdjoinRoot.Minpoly.coe_toAdjoin_mk_X)
    have h2 : e.symm ⟨ρ, Algebra.self_mem_adjoin_singleton ℤ ρ⟩ =
        AdjoinRoot.root (minpoly ℤ ρ) := by rw [← h1, AlgEquiv.symm_apply_apply]
    change ψ0 (e.symm _) = x0
    rw [h2]
    exact AdjoinRoot.lift_root hroot
  refine ⟨RingHom.ker (Ψ : Algebra.adjoin ℤ ({ρ} : Set ℂ) →+* n77_pp_Fb ℓ),
    RingHom.ker_isPrime _, ?_, ?_⟩
  · rw [RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero (n77_pp_Fb ℓ) ℓ
  · rw [RingHom.mem_ker]
    change Ψ (n77_pp_Rel r ρ) ≠ 0
    rw [n77_pp_Rel, ← aeval_algHom_apply, hΨρ, aeval_def, eval₂_eq_eval_map]
    convert hne
    exact RingHom.ext_int _ _

/-- **The three forms** (a), (b), (c) of the condition of Theorem 303 are equivalent, for a prime
`ℓ ∤ r` and a primitive `r`-th root of unity `ρ ∈ ℂ`; (a) does not depend on `ρ`. -/
theorem n77_pp_equiv {r ℓ : ℕ} [Fact ℓ.Prime] (hr : 0 < r) (hlr : ¬ ℓ ∣ r) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ r) :
    (¬ n77_pp_DvdR r ℓ ρ ↔ n77_pp_CondB r ℓ ρ) ∧ (n77_pp_CondB r ℓ ρ ↔ n77_pp_CondC r ℓ) := by
  have h1 := n77_pp_a_iff_hub hr hlr hρ
  have h2 := n77_pp_hub_iff_c (ℓ := ℓ) hr
  have h3 : n77_pp_CondB r ℓ ρ ↔ n77_pp_Hub r ℓ :=
    ⟨fun hb ↦ h1.1 (n77_pp_b_not_dvd hb), n77_pp_hub_b hr hρ⟩
  exact ⟨h1.trans h3.symm, h3.trans h2⟩

/-! ### The theorem -/

/-- No pair of zeros `T` of `𝒲_{[h]}(·; p)` and `T′` of `𝒲_{[h]}(·; p⁻¹)` with `TT′ = 1`, if
`h = ℓ^a r` (`ℓ ∤ r`) and `R_r(x₀) ≠ 0` at one primitive `r`-th root of unity `x₀ ∈ \bar 𝔽_ℓ`. -/
theorem n77_pp_noPair_hub {h ℓ a r : ℕ} [hℓF : Fact ℓ.Prime] (hodd : Odd h) (h3 : 3 ≤ h)
    (hh : h = ℓ ^ a * r) (hlr : ¬ ℓ ∣ r) (hH : n77_pp_Hub r ℓ) {p : ℂ}
    (hp : IsPrimitiveRoot p h) {T T' : ℂ} (hT : zf_W h p T = 0) (hT' : zf_W h p⁻¹ T' = 0)
    (hTT : T * T' = 1) : False := by
  have hℓ := hℓF.out
  have hrodd : Odd r := (Nat.odd_mul.1 (hh ▸ hodd : Odd (ℓ ^ a * r))).2
  have hr0 : 0 < r := hrodd.pos
  obtain ⟨x0, hx0, hne⟩ := hH
  set S := integralClosure ℤ ℂ
  have hpi : IsIntegral ℤ p := hp.isIntegral (by omega)
  have hpi' : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hTi : IsIntegral ℤ T := by
    have := (zf_inv_int hpi' h3 hT').2
    rwa [← eq_inv_of_mul_eq_one_left hTT] at this
  have hT'i : IsIntegral ℤ T' := by
    have := (zf_inv_int hpi h3 hT).2
    rwa [← eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hTT)] at this
  have hp' : IsPrimitiveRoot p (r * ℓ ^ a) := by rwa [mul_comm, ← hh]
  have hk : (ℓ : n77_pp_Fb ℓ) = 0 := CharP.cast_eq_zero _ ℓ
  obtain ⟨D, _, _, f, -, hf⟩ :=
    QSeries.Cyclotomic.exists_reduction_of_primitiveRoot hℓ hr0 hp' hpi hx0 hk
  have hrh : r ≤ h := hh ▸ Nat.le_mul_of_pos_left r (pow_pos hℓ.pos a)
  let P : S := ⟨p, hpi⟩
  let Pi : S := ⟨p⁻¹, hpi'⟩
  let TT : S := ⟨T, hTi⟩
  let Ti : S := ⟨T', hT'i⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hp0 : p ≠ 0 := hp.ne_zero (by omega)
  have hPPi : P * Pi = 1 := hval (by simp [P, Pi, mul_inv_cancel₀ hp0])
  have hTTi : TT * Ti = 1 := hval (by simp [TT, Ti, hTT])
  have hWS : n1_W h P TT = 0 := hval (by
    rw [show S.val (n1_W h P TT) = n1_W h p T from n1_W_map S.val.toRingHom h P TT]; exact hT)
  have hWS' : n1_W h Pi Ti = 0 := hval (by
    rw [show S.val (n1_W h Pi Ti) = n1_W h p⁻¹ T' from n1_W_map S.val.toRingHom h Pi Ti]
    exact hT')
  have hΦ : n1_ev r (f P) = 0 := by
    refine hf _ ?_
    have := (hx0.isRoot_cyclotomic hr0).eq_zero
    rwa [← map_cyclotomic r (Int.castRingHom (n77_pp_Fb ℓ)), eval_map] at this
  have hx1 : f P * f Pi = 1 := by rw [← map_mul, hPPi, map_one]
  have hxr : f P ^ r = 1 := n1_pow_eq_one hΦ
  have hur : f Pi ^ r = 1 := by
    have : (f P * f Pi) ^ r = 1 := by rw [hx1, one_pow]
    rwa [mul_pow, hxr, one_mul] at this
  have hA : n1_W r (f P) (f TT) = 0 := by
    obtain ⟨y, hy⟩ := n1_W_sub_dvd P TT hrodd hrh
    have := congrArg f hy
    rw [map_sub, hWS, map_mul, map_sub, map_pow, map_one, hxr, sub_self, zero_mul, map_zero,
      zero_sub, n1_W_map] at this
    exact neg_eq_zero.1 this
  have hA' : n1_W r (f Pi) (f Ti) = 0 := by
    obtain ⟨y, hy⟩ := n1_W_sub_dvd Pi Ti hrodd hrh
    have := congrArg f hy
    rw [map_sub, hWS', map_mul, map_sub, map_pow, map_one, hur, sub_self, zero_mul, map_zero,
      zero_sub, n1_W_map] at this
    exact neg_eq_zero.1 this
  have hB : n1_B r (f Pi) (f TT) = 0 := by
    rw [n1_B_eq r (v := f Ti) (by rw [← map_mul, hTTi, map_one]), hA', mul_zero]
  -- `R_r(f p) = 0`
  have hR0 : (zf_Rgen r).eval₂ (Int.castRingHom D) (f P) = 0 := by
    rcases Nat.eq_zero_or_pos ((r - 1) / 2) with hd0 | hd0
    · exfalso
      have h1 : n1_W r (f P) (f TT) = 1 := by simp [n1_W, hd0, n1_c]
      exact one_ne_zero (h1.symm.trans hA)
    · have hinv : f P ^ (r - 1) = f Pi := by
        have : f P ^ (r - 1) * f P = f Pi * f P := by
          rw [← pow_succ, Nat.sub_add_cancel hr0, hxr, mul_comm, hx1]
        exact mul_right_cancel₀ (by
          intro h0; rw [h0, zero_mul] at hx1; exact zero_ne_one hx1) this
      exact n77_pp_bezout hd0 _ _ hA (hinv ▸ hB)
  -- `R_r(x₀)` is a unit of `𝔽_ℓ[x₀]`: `R_r(x₀)^{N−1} = 1` with `N = ℓ^{φ(r)}`
  set N := ℓ ^ φ r with hNdef
  have hN2 : 2 ≤ N := by
    have : 1 ≤ φ r := Nat.totient_pos.2 hr0
    calc 2 ≤ ℓ := hℓ.two_le
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ N := Nat.pow_le_pow_right hℓ.pos this
  have hNmod : N % r = 1 % r :=
    Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hlr)
  have hxN : x0 ^ N = x0 := by
    rw [pow_eq_pow_mod N hx0.pow_eq_one, hNmod, ← pow_eq_pow_mod 1 hx0.pow_eq_one, pow_one]
  set y := (zf_Rgen r).eval₂ (Int.castRingHom (n77_pp_Fb ℓ)) x0 with hy
  have hy0 : y ≠ 0 := by rw [hy, ← eval_map]; exact hne
  have hyN : y ^ N = y := by
    rw [hy, ← QSeries.Cyclotomic.eval₂_int_pow_prime_pow ℓ (φ r), ← hNdef, hxN]
  have hyN1 : y ^ (N - 1) = 1 := by
    have : y * y ^ (N - 1) = y * 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hyN, mul_one]
    exact mul_left_cancel₀ hy0 this
  have hq := hf (zf_Rgen r ^ (N - 1) - 1) (by
    rw [eval₂_sub, eval₂_pow, eval₂_one, ← hy, hyN1, sub_self])
  rw [eval₂_sub, eval₂_pow, eval₂_one, hR0, zero_pow (by omega), zero_sub, neg_eq_zero] at hq
  exact one_ne_zero hq

/-- **Theorem 303** (v272), the conclusion, with the condition in the form (a). -/
theorem n77_pp_noPair {h ℓ a r : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (hℓ : ℓ.Prime)
    (hh : h = ℓ ^ a * r) (hlr : ¬ ℓ ∣ r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r)
    (hR : ¬ n77_pp_DvdR r ℓ ρ) {p : ℂ} (hp : IsPrimitiveRoot p h) :
    (¬ ∃ T T' : ℂ, zf_W h p T = 0 ∧ zf_W h p⁻¹ T' = 0 ∧ T * T' = 1) ∧
    ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hrodd : Odd r := (Nat.odd_mul.1 (hh ▸ hodd : Odd (ℓ ^ a * r))).2
  have hH := (n77_pp_a_iff_hub hrodd.pos hlr hρ).1 hR
  refine ⟨fun ⟨T, T', hT, hT', hTT⟩ ↦ n77_pp_noPair_hub hodd h3 hh hlr hH hp hT hT' hTT,
    fun T hTn hT ↦ ?_⟩
  have hT0 : T ≠ 0 := fun e ↦ by rw [e, norm_zero] at hTn; exact zero_ne_one hTn
  exact n77_pp_noPair_hub hodd h3 hh hlr hH hp hT
    (zf_W_conj (hp.norm'_eq_one (by omega)) hTn hT) (mul_inv_cancel₀ hT0)

/-! ### The norm -/

/-- `Π_μ q(μ)` over the primitive `r`-th roots of unity `μ ∈ ℂ` is the integer `Res(Φ_r, q)`. -/
lemma n77_pp_prod_eq_res {r : ℕ} (hr : 0 < r) (q : ℤ[X]) :
    ((resultant (cyclotomic r ℤ) q : ℤ) : ℂ) = ∏ μ ∈ primitiveRoots r ℂ, aeval μ q := by
  have hζ := Complex.isPrimitiveRoot_exp r hr.ne'
  have e1 := resultant_map_map (cyclotomic r ℤ) q (cyclotomic r ℤ).natDegree
    q.natDegree (Int.castRingHom ℂ)
  have hdeg : (cyclotomic r ℤ).natDegree =
      (∏ μ ∈ primitiveRoots r ℂ, (X - C μ)).natDegree := by
    rw [← cyclotomic_eq_prod_X_sub_primitiveRoots hζ, natDegree_cyclotomic, natDegree_cyclotomic]
  rw [← eq_intCast (Int.castRingHom ℂ), ← e1, map_cyclotomic,
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ, hdeg,
    resultant_prod_left _ _ _ _ (by simp) natDegree_map_le]
  refine prod_congr rfl fun μ _ ↦ ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le, eval_map,
    aeval_def, algebraMap_int_eq]

/-- **The norm condition** (v272 §1): `ℓ ∣ R_r` in `ℤ[ρ]` gives `ℓ^{φ(r)} ∣ N_r`. -/
theorem n77_pp_norm {r ℓ : ℕ} (hr : 0 < r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r)
    (hd : n77_pp_DvdR r ℓ ρ) : (ℓ : ℤ) ^ φ r ∣ zf_N r := by
  obtain ⟨s, t, hst⟩ := n77_pp_modL_iff.1 ((n77_pp_dvd_iff_modL hr hρ _).1 hd)
  refine ⟨resultant (cyclotomic r ℤ) t, ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [zf_N_eq hr, Int.cast_mul, n77_pp_prod_eq_res hr, Int.cast_pow, Int.cast_natCast,
    ← (Complex.isPrimitiveRoot_exp r hr.ne').card_primitiveRoots, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun μ hμ ↦ ?_
  have hμ' := (mem_primitiveRoots hr).1 hμ
  rw [hst]
  simp [n77_pp_aeval_cyc hr hμ']

/-- The norm test: if `ℓ^{φ(r)} ∤ N_r`, then `ℓ ∤ R_r` in `ℤ[ρ]`; in particular this holds when
`N_r ≠ 0` and `ℓ^{φ(r)} > |N_r|`, and when `ℓ ∤ N_r` (the criterion of Theorem 293). -/
theorem n77_pp_norm_test {r ℓ : ℕ} (hr : 0 < r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) :
    (¬ (ℓ : ℤ) ^ φ r ∣ zf_N r → ¬ n77_pp_DvdR r ℓ ρ) ∧
    (zf_N r ≠ 0 → (zf_N r).natAbs < ℓ ^ φ r → ¬ n77_pp_DvdR r ℓ ρ) ∧
    (¬ (ℓ : ℤ) ∣ zf_N r → ¬ n77_pp_DvdR r ℓ ρ) := by
  have h1 : ¬ (ℓ : ℤ) ^ φ r ∣ zf_N r → ¬ n77_pp_DvdR r ℓ ρ := fun h hd ↦ h (n77_pp_norm hr hρ hd)
  refine ⟨h1, fun h0 hlt ↦ h1 fun hd ↦ ?_, fun h ↦ h1 fun hd ↦ h ?_⟩
  · have := Int.natAbs_dvd_natAbs.2 hd
    rw [Int.natAbs_pow, Int.natAbs_natCast] at this
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 h0) this) (not_le.2 hlt)
  · exact (dvd_pow_self _ (Nat.totient_pos.2 hr).ne').trans hd

/-! ### Theorem 303 whole -/

/-- **Theorem 303** (v272). Let `h ≥ 3` be odd, `ℓ` a prime, `h = ℓ^a r` with `a ≥ 1`, `ℓ ∤ r`, and
`ρ` a primitive `r`-th root of unity. If `ℓ ∤ R_r` in `ℤ[ρ]`, then for every primitive `h`-th root
of unity `p` there is no pair `T, T′` with `𝒲_{[h]}(T; p) = 0`, `𝒲_{[h]}(T′; p⁻¹) = 0`, `TT′ = 1`,
and `𝒲_{[h]}(T; p) ≠ 0` for `|T| = 1`. The condition does not depend on `ρ`, and it is
equivalent to (b) and to (c). If `ℓ ∣ R_r` in `ℤ[ρ]`, then `ℓ^{φ(r)} ∣ N_r`.

Scope: `𝒲_{[h]}(T; p)` is `Z2.zf_W h p T`, `A_r`, `B_r`, `R_r = Res_T(A_r, B_r)` (degrees
`(d, d)`, `d = (r − 1)/2`) and `N_r` are those of `Z2.theorem293` (`zf_Apol`, `zf_Bpol`,
`zf_Rgen`, `zf_N`); `ℤ[ρ]` is `Algebra.adjoin ℤ {ρ} ⊆ ℂ`, "`ℓ ∣ R_r` in `ℤ[ρ]`" is
`n77_pp_DvdR`, (b) is `n77_pp_CondB` (a prime ideal of `ℤ[ρ]` containing `ℓ` and not `R_r`),
(c) is `n77_pp_CondC` (`IsCoprime` in `\bar 𝔽_ℓ[T]`, `\bar 𝔽_ℓ = AlgebraicClosure (ZMod ℓ)`).
The proof does not go through Lemma P354: it reduces `p` at a prime of `ℤ̄` above the kernel of
`q ↦ q(x₀)` (`QSeries.Cyclotomic.exists_reduction_of_primitiveRoot`), with `x₀ ∈ \bar 𝔽_ℓ` a
primitive root at which `R_r(x₀) ≠ 0`; `a ≥ 1` is not used in the first conclusion.

[formalises: v272 Theorem 303] -/
theorem n77_pp_theorem303 {h ℓ a r : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (hℓ : ℓ.Prime)
    (_ha : 0 < a) (hh : h = ℓ ^ a * r) (hlr : ¬ ℓ ∣ r) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ r) :
    (¬ n77_pp_DvdR r ℓ ρ → ∀ p : ℂ, IsPrimitiveRoot p h →
      (¬ ∃ T T' : ℂ, zf_W h p T = 0 ∧ zf_W h p⁻¹ T' = 0 ∧ T * T' = 1) ∧
      ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0) ∧
    (∀ ρ' : ℂ, IsPrimitiveRoot ρ' r → (n77_pp_DvdR r ℓ ρ ↔ n77_pp_DvdR r ℓ ρ')) ∧
    ((¬ n77_pp_DvdR r ℓ ρ ↔ n77_pp_CondB r ℓ ρ) ∧
      (n77_pp_CondB r ℓ ρ ↔ @n77_pp_CondC r ℓ ⟨hℓ⟩)) ∧
    (n77_pp_DvdR r ℓ ρ → (ℓ : ℤ) ^ φ r ∣ zf_N r) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hr0 : 0 < r := (Nat.odd_mul.1 (hh ▸ hodd : Odd (ℓ ^ a * r))).2.pos
  exact ⟨fun hR p hp ↦ n77_pp_noPair hodd h3 hℓ hh hlr hρ hR hp,
    fun ρ' hρ' ↦ n77_pp_dvd_indep hr0 hρ hρ' _, n77_pp_equiv hr0 hlr hρ, n77_pp_norm hr0 hρ⟩

end MockTheta.N77

end
