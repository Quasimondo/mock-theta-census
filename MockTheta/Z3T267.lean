module

public import MockTheta.Z3Val
import Mathlib.Tactic

/-!
# v246 Theorem 267: `gcd(Q_m, Q*_m)` and Observation M97 for odd prime powers

For `m = 3^a` (`a ≥ 2`) and `m = 5^a` (`a ≥ 1`) the proof replaces the `π`-adic Newton polygons
of the addendum by a reduction of rescaled roots: with `ϖ^p = ζ − 1` in `ℤ̄` and
`u₀ = −1` (`p = 3`) or `u₀ = 1` (`p = 5`), Lemma P335 (lifted from `𝔽_p[π][t]` to `ℤ[π][t]` and
mapped by `π ↦ ϖ^p`, `t ↦ ϖ^{p−1}X`) gives `Q_m(u₀ + ϖ^{p−1}X; ζ) = ϖ^{(p−1)d} R(X)` with
`R ∈ ℤ̄[X]` monic and `R ≡ X^{(p−1)/2}(X + 1)^{p n}` modulo a prime `𝔓` above `p`. So the
residues of `(u − u₀)/ϖ^{p−1}` over the roots `u` of `Q_m` are `0` (simple for `p = 3`, double
for `p = 5`) and `−1`. A common root `u` of `Q_m`, `Q*_m` gives the roots `u`, `u⁻¹` whose
residues are negatives of each other; `1 ≢ −1` forces both to be `0`, which the multiplicity
of `0` forbids (for `p = 5` the two residue-`0` roots are `η^{±1}`). The cases `m = 3, 5^1`
and `p ≥ 7` are `zf_thm267_3`, `zf_thm267_5`, `zf_thm267_7`.
-/

@[expose] public section

open Polynomial Finset QSeries.WeightFiltration MockTheta.T3 MockTheta.Z2

noncomputable section

namespace MockTheta.Z3

local notation "𝒪" => integralClosure ℤ ℂ

/-- Lifting a weighted congruence from `𝔽_p[π][s]` to `ℤ[π][s]` and mapping it: if `f mod p`
has weight `≥ V` and `Φ` sends the monomials of weight `≥ V` and `p` into `J`, then `Φ f ∈ J`. -/
lemma z3_lift_wI {p : ℕ} {S : Type*} [CommRing S] (Φ : ℤ[X][X] →+* S) (J : Ideal S)
    {a b V : ℕ} (hΦ : ∀ i j : ℕ, V ≤ a * j + b * i → Φ (C (X ^ j) * X ^ i) ∈ J)
    (hp : (p : S) ∈ J) {f : ℤ[X][X]}
    (hf : f.map (mapRingHom (Int.castRingHom (ZMod p))) ∈ wI a b V) : Φ f ∈ J := by
  set ρ : ℤ[X][X] →+* (ZMod p)[X][X] := mapRingHom (mapRingHom (Int.castRingHom (ZMod p)))
  have hsurj : Function.Surjective ρ :=
    map_surjective _ (map_surjective _ (ZMod.intCast_surjective))
  have hmap : (wI a b V : Ideal (ZMod p)[X][X]) = Ideal.map ρ (wI a b V) := by
    rw [wI, wI, Ideal.map_span]
    congr 1
    ext g
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨C (X ^ j) * X ^ i, ⟨i, j, h, rfl⟩, by simp [ρ]⟩
    · rintro ⟨g, ⟨i, j, h, rfl⟩, rfl⟩
      exact ⟨i, j, h, by simp [ρ]⟩
  rw [hmap, ← coe_mapRingHom] at hf
  obtain ⟨g, hg, hgf⟩ := (Ideal.mem_map_iff_of_surjective ρ hsurj).1 hf
  have hk : C (C (p : ℤ)) ∣ f - g := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    apply z3_dvd_of_map_eq_zero
    have := congrArg (fun h : (ZMod p)[X][X] ↦ h.coeff n)
      (show ρ (f - g) = 0 by rw [map_sub, hgf, sub_self])
    simpa [ρ] using this
  obtain ⟨r, hr⟩ := hk
  rw [show f = g + C (C (p : ℤ)) * r by rw [← hr]; ring, map_add, map_mul]
  refine J.add_mem (map_mem Φ J hΦ hg) (J.mul_mem_right _ ?_)
  simpa using hp

open Classical in
/-- A complex number as an element of `ℤ̄` (`0` if it is not an algebraic integer). -/
def z3_g (x : ℂ) : 𝒪 := if h : IsIntegral ℤ x then ⟨x, h⟩ else 0

lemma z3_g_val {x : ℂ} (h : IsIntegral ℤ x) : (z3_g x : ℂ) = x := by simp [z3_g, h]

open Classical in
/-- The roots of `X^N (X + 1)^k` in a field: `0` with multiplicity `N`, and `−1`. -/
lemma z3_H_roots {K : Type*} [Field K] (N k : ℕ) :
    (X ^ N * (X + 1) ^ k : K[X]).roots.count 0 = N ∧
      ∀ z ∈ (X ^ N * (X + 1) ^ k : K[X]).roots, z = 0 ∨ z = -1 := by
  have hX1 : (X + 1 : K[X]) = X - C (-1) := by rw [C_neg, C_1, sub_neg_eq_add]
  have hne : (X ^ N * (X + 1) ^ k : K[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (by rw [hX1]; exact X_sub_C_ne_zero _))
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [count_roots, rootMultiplicity_mul hne, show (X : K[X]) ^ N = (X - C 0) ^ N by simp,
      rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero, add_zero]
    simp [IsRoot]
  · have := (mem_roots hne).1 hz
    simp only [IsRoot, eval_mul, eval_pow, eval_X, eval_add, eval_one, mul_eq_zero,
      pow_eq_zero_iff', ne_eq] at this
    rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr (by linear_combination h1)

/-- Rescaled roots. If `ϖ^{e·deg Q} R(X) = Q(ϖ^e X + u₀)` for a monic `Q ∈ ℂ[u]` and `R ∈ ℤ̄[X]`,
then every `(r − u₀)/ϖ^e` (`r` a root of `Q`) is an algebraic integer, and their reductions
modulo `𝔓` are the roots of the reduction of `R`, with multiplicity. -/
lemma z3_resid (𝔓 : Ideal 𝒪) [𝔓.IsPrime] {Q : ℂ[X]} (hQ : Q.Monic) {ϖ u0 : ℂ} (hϖ : ϖ ≠ 0) (e : ℕ)
    {R : 𝒪[X]}
    (hR : C (ϖ ^ e) ^ Q.natDegree * R.map (𝒪).val.toRingHom = Q.comp (C (ϖ ^ e) * X + C u0)) :
    (∀ r ∈ Q.roots, IsIntegral ℤ ((r - u0) / ϖ ^ e)) ∧
    (Q.roots.map fun r ↦ zf_psi 𝔓 (z3_g ((r - u0) / ϖ ^ e))) = (R.map (zf_psi 𝔓)).roots := by
  set c := ϖ ^ e with hcdef
  have hc : c ≠ 0 := pow_ne_zero _ hϖ
  set xr : ℂ → ℂ := fun r ↦ (r - u0) / c with hxr
  have hcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hsplit : (Q.roots.map fun r ↦ X - C r).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ hcard
  have hcomp : Q.comp (C c * X + C u0) =
      C c ^ Q.natDegree * (Q.roots.map fun r ↦ X - C (xr r)).prod := by
    conv_lhs => rw [← hsplit]
    rw [multiset_prod_comp, Multiset.map_map]
    have : ∀ r ∈ Q.roots, ((fun p ↦ p.comp (C c * X + C u0)) ∘ fun r ↦ X - C r) r =
        C c * (X - C (xr r)) := fun r _ ↦ by
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp, hxr, mul_sub, ← C_mul,
        mul_div_cancel₀ _ hc]
      rw [C_sub]; ring
    rw [Multiset.map_congr rfl this, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, hcard]
  have hRv : R.map (𝒪).val.toRingHom = (Q.roots.map fun r ↦ X - C (xr r)).prod := by
    refine mul_left_cancel₀ (pow_ne_zero Q.natDegree (C_ne_zero.2 hc)) ?_
    rw [hR, hcomp]
  have hRm : R.Monic := by
    have hm : (R.map (𝒪).val.toRingHom).Monic := by
      rw [hRv]; exact monic_multiset_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C _
    rw [Monic, leadingCoeff_map_of_injective Subtype.val_injective] at hm
    exact Subtype.val_injective (by simpa using hm)
  have hint : ∀ r ∈ Q.roots, IsIntegral ℤ (xr r) := fun r hr ↦ by
    refine zf_int_of_root hRm ?_
    rw [hRv, eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨X - C (xr r),
      Multiset.mem_map.2 ⟨r, hr, rfl⟩, by simp⟩)
  refine ⟨hint, ?_⟩
  have hR' : R = (Q.roots.map fun r ↦ X - C (z3_g (xr r))).prod := by
    apply Polynomial.map_injective (𝒪).val.toRingHom Subtype.val_injective
    rw [hRv, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r hr ↦ ?_
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    congr 2
    exact (z3_g_val (hint r hr)).symm
  rw [hR', Polynomial.map_multiset_prod, Multiset.map_map]
  have : ((Polynomial.map (zf_psi 𝔓)) ∘ fun r ↦ X - C (z3_g (xr r))) =
      fun r ↦ X - C (zf_psi 𝔓 (z3_g (xr r))) := by
    funext r; simp
  rw [this]
  have h2 := roots_multiset_prod_X_sub_C (Q.roots.map fun r ↦ zf_psi 𝔓 (z3_g (xr r)))
  rw [Multiset.map_map] at h2
  exact h2.symm

/-- The substitution `π ↦ ϖ^p`, `t ↦ ϖ^{p−1} X` from `ℤ[π][t]` to `ℤ̄[X]`. -/
def z3_sub (p : ℕ) (w : 𝒪) : ℤ[X][X] →+* 𝒪[X] :=
  eval₂RingHom (C.comp (eval₂RingHom (Int.castRingHom 𝒪) (w ^ p))) (C (w ^ (p - 1)) * X)

lemma z3_sub_mono (p : ℕ) (w : 𝒪) (i j : ℕ) :
    z3_sub p w (C (X ^ j) * X ^ i) = C (w ^ (p * j + (p - 1) * i)) * X ^ i := by
  simp only [z3_sub, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.coe_comp,
    Function.comp_apply, eval₂_X_pow, mul_pow, ← C_pow, ← pow_mul, pow_add, C_mul]
  ring

lemma z3_Q_natDegree {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : Odd m) {q : R}
    (hq : q ^ m = 1) :
    (zf_Q m q).natDegree = (m - 1) / 2 :=
  natDegree_eq_of_le_of_coeff_ne_zero (zf_Q_natDegree_le m q) (by
    rw [zf_Q_coeff, ite_eq_left_of_eq_true _ _ (eq_true le_rfl), zf_cQ_top_ring hq hm]
    exact one_ne_zero)

/-- From Lemma P335 to `ℤ̄`: if `Q_m(u₀ + t; 1 + π) ≡ M (mod p, wt ≥ W + 1)` in `ℤ[π][t]`, and
`ϖ^p = ζ − 1`, `ϖ^{W+1} ∣ p`, then `Q_m(ϖ^{p−1}X + u₀; ζ) = M(ϖ^p, ϖ^{p−1}X) + ϖ^{W+1} G`. -/
lemma z3_Rgen {p m W : ℕ} {ζ w : 𝒪} (hw : 1 + w ^ p = ζ) (u0 : ℤ) {Mz : ℤ[X][X]}
    (hf : ((zf_Q m (C (1 + X) : ℤ[X][X])).eval (X + C (C u0)) - Mz).map
      (mapRingHom (Int.castRingHom (ZMod p))) ∈ wI p (p - 1) (W + 1))
    (hp : w ^ (W + 1) ∣ (p : 𝒪)) :
    ∃ G : 𝒪[X], (zf_Q m ζ).comp (C (w ^ (p - 1)) * X + C (u0 : 𝒪)) =
      z3_sub p w Mz + C (w ^ (W + 1)) * G := by
  have h := z3_lift_wI (z3_sub p w) (Ideal.span {C (w ^ (W + 1))}) (fun i j hij ↦ by
    rw [z3_sub_mono, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (map_dvd C (pow_dvd_pow w (by omega))) _)
    (by rw [Ideal.mem_span_singleton, ← map_natCast C]; exact map_dvd C hp) hf
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨G, hG⟩ := h
  refine ⟨G, ?_⟩
  rw [map_sub, sub_eq_iff_eq_add'] at hG
  rw [← hG, z3_eval_hom, zf_Q_map]
  have h1 : z3_sub p w (C (1 + X)) = C ζ := by simp [z3_sub, ← hw]
  have h2 : z3_sub p w (X + C (C u0)) = C (w ^ (p - 1)) * X + C (u0 : 𝒪) := by
    rw [map_add, show (C (C u0) : ℤ[X][X]) = (u0 : ℤ[X][X]) by simp, map_intCast]
    simp [z3_sub]
  rw [h1, h2, ← zf_Q_map C, eval_map]
  rfl

lemma z3_test3 {a : ℕ} (ha : 2 ≤ a) (w : 𝒪) :
    z3_sub 3 w (X * (X ^ 3 + C X ^ 2) ^ ((3 ^ (a - 1) - 1) / 2)) =
      C (w ^ (3 ^ a - 1)) * (X * (X ^ 3 + 1) ^ ((3 ^ (a - 1) - 1) / 2)) := by
  set n := (3 ^ (a - 1) - 1) / 2
  have hn : 3 ^ a - 1 = 2 + 6 * n := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨k, hk⟩ : Odd (3 ^ b) := Odd.pow (by decide)
    simp only [n, Nat.add_sub_cancel, hk, pow_succ]; omega
  rw [hn]
  simp only [z3_sub, coe_eval₂RingHom, eval₂_mul, eval₂_X, eval₂_pow, eval₂_add, eval₂_C,
    RingHom.coe_comp, Function.comp_apply, pow_add, pow_mul, C_mul, C_pow, mul_pow]
  rw [show ((C w ^ 2) ^ 3 * X ^ 3 + (C w ^ 3) ^ 2 : 𝒪[X]) = C w ^ 6 * (X ^ 3 + 1) by ring,
    mul_pow]
  ring

/-- Reduction of `X^N M(X³ + 1)` style polynomials: in characteristic `p`, `X^p + 1 = (X + 1)^p`. -/
lemma z3_frobX {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    ((X : K[X]) ^ p + 1) ^ n = (X + 1) ^ (p * n) := by
  have h : ((X : K[X]) + 1) ^ p = X ^ p + 1 := by rw [add_pow_char, one_pow]
  rw [pow_mul, h]

/-- The rescaled polynomial for `p = 3`. -/
lemma z3_R3 {a : ℕ} (ha : 2 ≤ a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 ^ a)) (𝔓 : Ideal 𝒪)
    [𝔓.IsPrime] (h3P : zf_inP 𝔓 3) {ϖ : ℂ} (hϖi : IsIntegral ℤ ϖ) (hϖ : ϖ ^ 3 = ζ - 1)
    (hϖP : zf_inP 𝔓 ϖ) :
    ∃ R : 𝒪[X], C (ϖ ^ 2) ^ (zf_Q (3 ^ a) ζ).natDegree * R.map (𝒪).val.toRingHom =
      (zf_Q (3 ^ a) ζ).comp (C (ϖ ^ 2) * X + C (-1)) ∧
      R.map (zf_psi 𝔓) = X ^ 1 * (X + 1) ^ (3 * ((3 ^ (a - 1) - 1) / 2)) := by
  set m := 3 ^ a with hmdef
  have hm : Odd m := Odd.pow (by decide)
  set d := (m - 1) / 2 with hd
  set n := (3 ^ (a - 1) - 1) / 2 with hn
  have h2d : 2 * d + 1 = m := by obtain ⟨k, hk⟩ := hm; omega
  have hζi : IsIntegral ℤ ζ := zf_root_int (by omega) hζ.pow_eq_one
  set w : 𝒪 := ⟨ϖ, hϖi⟩ with hwdef
  set ζo : 𝒪 := ⟨ζ, hζi⟩ with hζodef
  have hw : 1 + w ^ 3 = ζo := Subtype.ext (by simp [w, ζo, hϖ])
  -- `ϖ^{3^a} ∣ 3`
  obtain ⟨c3, hc3, e3⟩ := z3_pi_pow_dvd (p := 3) (a - 1) (ζ := ζ)
    (by rw [Nat.sub_add_cancel (by omega)]; exact hζ)
  have hp : w ^ (2 * d + 1) ∣ ((3 : ℕ) : 𝒪) := by
    have hle : 2 * d + 1 ≤ 3 * (3 ^ (a - 1) * (3 - 1)) := by
      have : 3 ^ a = 3 * 3 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    refine ⟨w ^ (3 * (3 ^ (a - 1) * (3 - 1)) - (2 * d + 1)) * ⟨c3, hc3⟩, Subtype.ext ?_⟩
    simp only [Nat.cast_ofNat, MulMemClass.coe_mul, SubmonoidClass.coe_pow, w]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, hϖ]
    exact_mod_cast e3
  have hf := (lemmaP335_1 (a := a) (by omega)).2
  obtain ⟨G, hG⟩ := z3_Rgen (p := 3) (m := m) (W := 2 * d) hw (-1)
    (Mz := X * (X ^ 3 + C X ^ 2) ^ n) (by
      rw [h2d, Polynomial.map_sub, ← coe_mapRingHom, z3_eval_hom, zf_Q_map]
      have e1 : (mapRingHom (mapRingHom (Int.castRingHom (ZMod 3)))) (X + C (C (-1))) = X - 1 := by
        simp; ring
      have e2 : (mapRingHom (mapRingHom (Int.castRingHom (ZMod 3)))) (C (1 + X)) = C (1 + X) := by
        simp
      have e3 : (mapRingHom (mapRingHom (Int.castRingHom (ZMod 3))))
          (X * (X ^ 3 + C X ^ 2) ^ n) = X * (X ^ 3 + C X ^ 2) ^ n := by simp
      rw [e1, e2, e3]
      exact hf) hp
  set R : 𝒪[X] := X * (X ^ 3 + 1) ^ n + C w * G with hRdef
  have hR𝒪 : (zf_Q m ζo).comp (C (w ^ 2) * X + C ((-1 : ℤ) : 𝒪)) = C (w ^ (2 * d)) * R := by
    rw [hG, z3_test3 ha, show 3 ^ a - 1 = 2 * d by omega,
      show w ^ (2 * d + 1) = w ^ (2 * d) * w from pow_succ _ _, C_mul]
    ring
  refine ⟨R, ?_, ?_⟩
  · have hQdeg : (zf_Q m ζ).natDegree = d := z3_Q_natDegree hm hζ.pow_eq_one
    have := congrArg (Polynomial.map (𝒪).val.toRingHom) hR𝒪
    rw [Polynomial.map_comp, zf_vQ, Polynomial.map_mul, map_C] at this
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X] at this
    have hv1 : (𝒪).val.toRingHom (w ^ 2) = ϖ ^ 2 := by simp [w]
    have hv2 : (𝒪).val.toRingHom ((-1 : ℤ) : 𝒪) = -1 := by simp
    have hv3 : (𝒪).val.toRingHom (w ^ (2 * d)) = ϖ ^ (2 * d) := by simp [w]
    rw [hv1, hv2, hv3] at this
    rw [hQdeg, ← C_pow, ← pow_mul]
    exact this.symm
  · have hψw : zf_psi 𝔓 w = 0 := (zf_psi_eq_zero 𝔓).2 hϖP.2
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : CharP (FractionRing (𝒪 ⧸ 𝔓)) 3 := zf_psi_charP 𝔓 Nat.prime_three (by exact_mod_cast h3P)
    simp only [hRdef, Polynomial.map_add, Polynomial.map_mul, map_C, hψw, C_0, zero_mul, add_zero,
      Polynomial.map_pow, map_X, Polynomial.map_one]
    rw [z3_frobX 3 n, pow_one]

lemma z3_hom_aux {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {w : A} (x : A) (u : A)
    (k : ℕ) (hk : k ≠ 0) (h : f w = 0) : f (u + w ^ k * x) = f u := by
  rw [map_add, map_mul, map_pow, h, zero_pow hk, zero_mul, add_zero]

lemma z3_hom_inv {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {x y : A} {c : B}
    (h : x * y = 1) (hc : c * c = 1) (hx : f x = c) : f y = c := by
  have := congrArg f h
  rw [map_mul, hx, map_one] at this
  calc f y = c * (c * f y) := by rw [← mul_assoc, hc, one_mul]
    _ = c := by rw [this, mul_one]

open Classical in
/-- Counting step of Theorem 267 (`p = 3`): residues in `{0, −1}` with `0` simple, `res(α⁻¹) =
−res(α)` and `α ≠ α⁻¹` both roots is impossible. -/
lemma z3_count3 {K : Type*} [Field K] (h11 : (1 : K) ≠ -1) {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (res : ℂ → K) (k : ℕ) (hroots : Q.roots.map res = (X ^ 1 * (X + 1) ^ k : K[X]).roots)
    {α : ℂ} (h1 : Q.eval α = 0) (h3 : Q.eval α⁻¹ = 0) (hres' : res α⁻¹ = -res α)
    (hαα : α ≠ α⁻¹) : False := by
  obtain ⟨hcnt, hval⟩ := z3_H_roots (K := K) 1 k
  have hres01 : ∀ r ∈ Q.roots, res r = 0 ∨ res r = -1 := fun r hr ↦
    hval _ (hroots ▸ Multiset.mem_map_of_mem res hr)
  have hαr : α ∈ Q.roots := (mem_roots hQ0).2 h1
  have hαr' : α⁻¹ ∈ Q.roots := (mem_roots hQ0).2 h3
  have hr0 : res α = 0 := by
    rcases hres01 α hαr with h | h
    · exact h
    · exfalso
      rcases hres01 α⁻¹ hαr' with h' | h'
      · rw [hres', h, neg_neg] at h'; exact one_ne_zero h'
      · rw [hres', h, neg_neg] at h'
        exact h11 h'
  have hr0' : res α⁻¹ = 0 := by rw [hres', hr0, neg_zero]
  have hdvd := zf_quad_dvd hαα h1 h3
  have hle := roots.le_of_dvd hQ0 hdvd
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C] at hle
  have := Multiset.count_le_of_le 0 (Multiset.map_le_map (f := res) hle)
  rw [hroots, hcnt] at this
  simp [hr0, hr0'] at this

open Classical in
/-- **Theorem 267**, case `p = 3`, `a ≥ 2`: `Q_{3^a}` and `Q*_{3^a}` are coprime. -/
theorem z3_thm267_3 {a : ℕ} (ha : 2 ≤ a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (3 ^ a)) :
    IsCoprime (zf_Q (3 ^ a) ζ) (zf_Qs (3 ^ a) ζ) := by
  set m := 3 ^ a with hmdef
  have hm : Odd m := Odd.pow (by decide)
  obtain ⟨𝔓, h𝔓, h3P⟩ := zf_exists_P Nat.prime_three
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K 3 := zf_psi_charP 𝔓 Nat.prime_three h3P
  set ψ := zf_psi 𝔓 with hψ
  have h2K : (2 : K) ≠ 0 := by
    intro h; have := (CharP.cast_eq_zero_iff K 3 2).1 (by exact_mod_cast h); omega
  have h11 : (1 : K) ≠ -1 := fun h ↦ h2K (by
    rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1)
  have hζi : IsIntegral ℤ ζ := zf_root_int (pow_pos (by norm_num) _) hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 3) ha; simp only [m]; omega)
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (ζ - 1) (by norm_num : 0 < 3)
  have hϖi : IsIntegral ℤ ϖ :=
    IsIntegral.of_pow (by norm_num : 0 < 3) (by rw [hϖ]; exact hζi.sub isIntegral_one)
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; apply hζ1; linear_combination -hϖ
  have hπP : zf_inP 𝔓 (ζ - 1) :=
    zf_inP_congr (zf_inP_neg (zf_C1 Nat.prime_three h3P a hζ.pow_eq_one)) (by ring)
  have hϖP : zf_inP 𝔓 ϖ := zf_inP_of_pow hϖi (n := 3) (by rw [hϖ]; exact hπP)
  have hψw : ψ ⟨ϖ, hϖi⟩ = 0 := (zf_psi_eq_zero 𝔓).2 hϖP.2
  obtain ⟨R, hR, hRψ⟩ := z3_R3 ha hζ 𝔓 (by exact_mod_cast h3P) hϖi hϖ hϖP
  have hQm : (zf_Q m ζ).Monic := zf_Q_monic hζ.pow_eq_one hm
  obtain ⟨hint, hroots⟩ := z3_resid 𝔓 hQm hϖ0 2 hR
  rw [hRψ] at hroots
  set res : ℂ → K := fun r ↦ ψ (z3_g ((r - -1) / ϖ ^ 2)) with hres
  -- a common root
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro α
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [coe_aeval_eq_eval] at h1 h2
  have hα0 : α ≠ 0 := by rintro rfl; rw [zf_Q_eval_zero] at h1; exact one_ne_zero h1
  have h3 : (zf_Q m ζ).eval α⁻¹ = 0 := by
    rw [zf_Qs_eval m ζ hα0] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hα0)
  have hQ0 := hQm.ne_zero
  have hαr : α ∈ (zf_Q m ζ).roots := (mem_roots hQ0).2 h1
  have hαr' : α⁻¹ ∈ (zf_Q m ζ).roots := (mem_roots hQ0).2 h3
  have hQo : (zf_Q m (⟨ζ, hζi⟩ : 𝒪)).Monic :=
    zf_Q_monic (Subtype.ext (by simp [hζ.pow_eq_one])) hm
  have hαi : IsIntegral ℤ α := zf_int_of_root hQo (by rw [zf_vQ]; exact h1)
  have hαi' : IsIntegral ℤ α⁻¹ := zf_int_of_root hQo (by rw [zf_vQ]; exact h3)
  have hxi := hint α hαr
  have hxi' := hint α⁻¹ hαr'
  have hgα : z3_g α = -1 + ⟨ϖ, hϖi⟩ ^ 2 * z3_g ((α - -1) / ϖ ^ 2) := Subtype.ext (by
    simp only [z3_g_val hαi, AddMemClass.coe_add, NegMemClass.coe_neg, OneMemClass.coe_one,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow, z3_g_val hxi]
    field_simp; ring)
  have hgαα : z3_g α * z3_g α⁻¹ = 1 := Subtype.ext (by
    simp only [MulMemClass.coe_mul, z3_g_val hαi, z3_g_val hαi', OneMemClass.coe_one]
    exact mul_inv_cancel₀ hα0)
  have hgx' : z3_g ((α⁻¹ - -1) / ϖ ^ 2) = z3_g ((α - -1) / ϖ ^ 2) * z3_g α⁻¹ := Subtype.ext (by
    simp only [MulMemClass.coe_mul, z3_g_val hxi, z3_g_val hxi', z3_g_val hαi']
    field_simp; ring)
  have hψα : ψ (z3_g α) = -1 := by
    rw [hgα, z3_hom_aux ψ _ _ 2 two_ne_zero hψw, map_neg, map_one]
  have hψα' : ψ (z3_g α⁻¹) = -1 := z3_hom_inv ψ hgαα (by rw [neg_mul_neg, one_mul]) hψα
  have hres' : res α⁻¹ = -res α := by
    simp only [hres]
    rw [hgx', map_mul, hψα', mul_neg_one]
  by_cases hαα : α = α⁻¹
  · have hsq : (α - 1) * (α + 1) = 0 := by
      have := mul_inv_cancel₀ hα0
      rw [← hαα] at this; linear_combination this
    rcases mul_eq_zero.1 hsq with h | h
    · have hα1 : α = 1 := by linear_combination h
      have : z3_g α = 1 := Subtype.ext (by rw [z3_g_val hαi, hα1]; rfl)
      rw [this, map_one] at hψα
      exact h11 hψα
    · exact z3_Qm1_ne ha hζ (by rw [← show α = -1 by linear_combination h]; exact h1)
  · exact z3_count3 h11 hQ0 res _ hroots h1 h3 hres' hαα

lemma z3_test5 {a : ℕ} (ha : 1 ≤ a) (w : 𝒪) :
    z3_sub 5 w (X ^ 2 * (X ^ 5 + C X ^ 4) ^ ((5 ^ (a - 1) - 1) / 2)) =
      C (w ^ (2 * (5 ^ a - 1))) * (X ^ 2 * (X ^ 5 + 1) ^ ((5 ^ (a - 1) - 1) / 2)) := by
  set n := (5 ^ (a - 1) - 1) / 2
  have hn : 2 * (5 ^ a - 1) = 8 + 20 * n := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨k, hk⟩ : Odd (5 ^ b) := Odd.pow (by decide)
    simp only [n, Nat.add_sub_cancel, hk, pow_succ]; omega
  rw [hn]
  simp only [z3_sub, coe_eval₂RingHom, eval₂_mul, eval₂_X, eval₂_pow, eval₂_add, eval₂_C,
    RingHom.coe_comp, Function.comp_apply, pow_add, pow_mul, C_mul, C_pow, mul_pow]
  rw [show ((C w ^ 4) ^ 5 * X ^ 5 + (C w ^ 5) ^ 4 : 𝒪[X]) = C w ^ 20 * (X ^ 5 + 1) by ring,
    mul_pow]
  ring

/-- The rescaled polynomial for `p = 5`. -/
lemma z3_R5 {a : ℕ} (ha : 1 ≤ a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ a)) (𝔓 : Ideal 𝒪)
    [𝔓.IsPrime] (h5P : zf_inP 𝔓 5) {ϖ : ℂ} (hϖi : IsIntegral ℤ ϖ) (hϖ : ϖ ^ 5 = ζ - 1)
    (hϖP : zf_inP 𝔓 ϖ) :
    ∃ R : 𝒪[X], C (ϖ ^ 4) ^ (zf_Q (5 ^ a) ζ).natDegree * R.map (𝒪).val.toRingHom =
      (zf_Q (5 ^ a) ζ).comp (C (ϖ ^ 4) * X + C 1) ∧
      R.map (zf_psi 𝔓) = X ^ 2 * (X + 1) ^ (5 * ((5 ^ (a - 1) - 1) / 2)) := by
  set m := 5 ^ a with hmdef
  have hm : Odd m := Odd.pow (by decide)
  set d := (m - 1) / 2 with hd
  set n := (5 ^ (a - 1) - 1) / 2 with hn
  have h2d : 2 * d + 1 = m := by obtain ⟨k, hk⟩ := hm; omega
  have hζi : IsIntegral ℤ ζ := zf_root_int (by omega) hζ.pow_eq_one
  set w : 𝒪 := ⟨ϖ, hϖi⟩ with hwdef
  set ζo : 𝒪 := ⟨ζ, hζi⟩ with hζodef
  have hw : 1 + w ^ 5 = ζo := Subtype.ext (by simp [w, ζo, hϖ])
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨c5, hc5, e5⟩ := z3_pi_pow_dvd (p := 5) (a - 1) (ζ := ζ)
    (by rw [Nat.sub_add_cancel (by omega)]; exact hζ)
  have hp : w ^ (4 * d + 1) ∣ ((5 : ℕ) : 𝒪) := by
    have hle : 4 * d + 1 ≤ 5 * (5 ^ (a - 1) * (5 - 1)) := by
      have : 5 ^ a = 5 * 5 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    refine ⟨w ^ (5 * (5 ^ (a - 1) * (5 - 1)) - (4 * d + 1)) * ⟨c5, hc5⟩, Subtype.ext ?_⟩
    simp only [Nat.cast_ofNat, MulMemClass.coe_mul, SubmonoidClass.coe_pow, w]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, hϖ]
    exact_mod_cast e5
  have hf := (lemmaP335_2 (a := a) ha).2
  obtain ⟨G, hG⟩ := z3_Rgen (p := 5) (m := m) (W := 4 * d) hw 1
    (Mz := X ^ 2 * (X ^ 5 + C X ^ 4) ^ n) (by
      rw [show 4 * d + 1 = 2 * 5 ^ a - 1 by omega, Polynomial.map_sub, ← coe_mapRingHom,
        z3_eval_hom, zf_Q_map]
      have e1 : (mapRingHom (mapRingHom (Int.castRingHom (ZMod 5)))) (X + C (C 1)) =
          X + 1 := by simp
      have e2 : (mapRingHom (mapRingHom (Int.castRingHom (ZMod 5)))) (C (1 + X)) =
          C (1 + X) := by simp
      have e3 : (mapRingHom (mapRingHom (Int.castRingHom (ZMod 5))))
          (X ^ 2 * (X ^ 5 + C X ^ 4) ^ n) = X ^ 2 * (X ^ 5 + C X ^ 4) ^ n := by simp
      rw [e1, e2, e3]
      exact hf) hp
  set R : 𝒪[X] := X ^ 2 * (X ^ 5 + 1) ^ n + C w * G with hRdef
  have hR𝒪 : (zf_Q m ζo).comp (C (w ^ 4) * X + C ((1 : ℤ) : 𝒪)) = C (w ^ (4 * d)) * R := by
    rw [hG, z3_test5 ha, show 2 * (5 ^ a - 1) = 4 * d by omega,
      show w ^ (4 * d + 1) = w ^ (4 * d) * w from pow_succ _ _, C_mul]
    ring
  refine ⟨R, ?_, ?_⟩
  · have hQdeg : (zf_Q m ζ).natDegree = d := z3_Q_natDegree hm hζ.pow_eq_one
    have := congrArg (Polynomial.map (𝒪).val.toRingHom) hR𝒪
    rw [Polynomial.map_comp, zf_vQ, Polynomial.map_mul, map_C] at this
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X] at this
    have hv1 : (𝒪).val.toRingHom (w ^ 4) = ϖ ^ 4 := by simp [w]
    have hv2 : (𝒪).val.toRingHom ((1 : ℤ) : 𝒪) = 1 := by simp
    have hv3 : (𝒪).val.toRingHom (w ^ (4 * d)) = ϖ ^ (4 * d) := by simp [w]
    rw [hv1, hv2, hv3] at this
    rw [hQdeg, ← C_pow, ← pow_mul]
    exact this.symm
  · have hψw : zf_psi 𝔓 w = 0 := (zf_psi_eq_zero 𝔓).2 hϖP.2
    have : CharP (FractionRing (𝒪 ⧸ 𝔓)) 5 :=
      zf_psi_charP 𝔓 Nat.prime_five (by exact_mod_cast h5P)
    simp only [hRdef, Polynomial.map_add, Polynomial.map_mul, map_C, hψw, C_0, zero_mul,
      add_zero, Polynomial.map_pow, map_X, Polynomial.map_one]
    rw [z3_frobX 5 n]

open Classical in
/-- Counting step of Theorem 267 (`p = 5`). -/
lemma z3_count5 {K : Type*} [Field K] (h11 : (1 : K) ≠ -1) {Q : ℂ[X]} (hQ0 : Q ≠ 0)
    (res : ℂ → K) (k : ℕ) (hroots : Q.roots.map res = (X ^ 2 * (X + 1) ^ k : K[X]).roots)
    {β γ α : ℂ} (hdvd : (X - C β) * (X - C γ) * (X - C α) ∣ Q) (hβ : res β = 0)
    (hγ : res γ = 0) (h3 : Q.eval α⁻¹ = 0) (hres' : res α⁻¹ = -res α) : False := by
  obtain ⟨hcnt, hval⟩ := z3_H_roots (K := K) 2 k
  have hres01 : ∀ r ∈ Q.roots, res r = 0 ∨ res r = -1 := fun r hr ↦
    hval _ (hroots ▸ Multiset.mem_map_of_mem res hr)
  have hαr' : α⁻¹ ∈ Q.roots := (mem_roots hQ0).2 h3
  have hle := roots.le_of_dvd hQ0 hdvd
  rw [roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C] at hle
  have hαr : α ∈ Q.roots := Multiset.mem_of_le hle (by simp)
  have hr0 : res α = 0 := by
    rcases hres01 α hαr with h | h
    · exact h
    · exfalso
      rcases hres01 α⁻¹ hαr' with h' | h'
      · rw [hres', h, neg_neg] at h'; exact one_ne_zero h'
      · rw [hres', h, neg_neg] at h'
        exact h11 h'
  have := Multiset.count_le_of_le 0 (Multiset.map_le_map (f := res) hle)
  rw [hroots, hcnt] at this
  simp [hr0, hβ, hγ] at this

/-- `(ζ^k − 1)/ϖ^4 = ϖ · (1 + ζ + ⋯ + ζ^{k−1})` when `ϖ^5 = ζ − 1`. -/
lemma z3_eta_resid {ζ ϖ : ℂ} (hϖ : ϖ ^ 5 = ζ - 1) (hϖ0 : ϖ ≠ 0) (k : ℕ) :
    (ζ ^ k - 1) / ϖ ^ 4 = ϖ * ∑ i ∈ range k, ζ ^ i := by
  rw [div_eq_iff (pow_ne_zero _ hϖ0), ← geom_sum_mul, ← hϖ]; ring

open Classical in
/-- **Theorem 267**, case `p = 5`: `Q_{5^a} = (u − η)(u − η⁻¹) G`, `Q*_{5^a} = (u − η)(u − η⁻¹) G*`
with `G ⟂ G*`, where `η = ζ^{(5^a+1)/2}`. -/
theorem z3_thm267_5 {a : ℕ} (ha : 1 ≤ a) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ a)) :
    ∃ G Gs : ℂ[X],
      zf_Q (5 ^ a) ζ = (X - C (ζ ^ ((5 ^ a + 1) / 2))) * (X - C (ζ ^ ((5 ^ a + 1) / 2))⁻¹) * G ∧
      zf_Qs (5 ^ a) ζ = (X - C (ζ ^ ((5 ^ a + 1) / 2))) *
        (X - C (ζ ^ ((5 ^ a + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs := by
  set m := 5 ^ a with hmdef
  have hm : Odd m := Odd.pow (by decide)
  have h5m : 5 ∣ m := dvd_pow_self 5 (by omega)
  have hm0 : 0 < m := hm.pos
  have h0 : ζ ≠ 0 := hζ.ne_zero hm0.ne'
  set η := ζ ^ ((m + 1) / 2) with hηdef
  have hηinv : η⁻¹ = ζ ^ ((m - 1) / 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hηdef, ← pow_add, show (m + 1) / 2 + (m - 1) / 2 = m by obtain ⟨k, hk⟩ := hm; omega,
      hζ.pow_eq_one]
  obtain ⟨hne, hQ1, hQ2, hQs1, hQs2⟩ := zf_eta_roots hζ hm h5m
  rw [← hηinv] at hne hQ2 hQs2
  obtain ⟨G, hG⟩ := zf_quad_dvd hne hQ1 hQ2
  obtain ⟨Gs, hGs⟩ := zf_quad_dvd hne hQs1 hQs2
  refine ⟨G, Gs, hG, hGs, ?_⟩
  obtain ⟨𝔓, h𝔓, h5P⟩ := zf_exists_P Nat.prime_five
  set K := FractionRing (𝒪 ⧸ 𝔓)
  have : CharP K 5 := zf_psi_charP 𝔓 Nat.prime_five h5P
  set ψ := zf_psi 𝔓 with hψ
  have h11 : (1 : K) ≠ -1 := fun h ↦ by
    have h2 : (2 : K) = 0 := by rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1
    have := (CharP.cast_eq_zero_iff K 5 2).1 (by exact_mod_cast h2); omega
  have hζi : IsIntegral ℤ ζ := zf_root_int hm0 hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 5) ha; simp only [m]; omega)
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (ζ - 1) (by norm_num : 0 < 5)
  have hϖi : IsIntegral ℤ ϖ :=
    IsIntegral.of_pow (by norm_num : 0 < 5) (by rw [hϖ]; exact hζi.sub isIntegral_one)
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; apply hζ1; linear_combination -hϖ
  have hπP : zf_inP 𝔓 (ζ - 1) :=
    zf_inP_congr (zf_inP_neg (zf_C1 Nat.prime_five h5P a hζ.pow_eq_one)) (by ring)
  have hϖP : zf_inP 𝔓 ϖ := zf_inP_of_pow hϖi (n := 5) (by rw [hϖ]; exact hπP)
  have hψw : ψ ⟨ϖ, hϖi⟩ = 0 := (zf_psi_eq_zero 𝔓).2 hϖP.2
  obtain ⟨R, hR, hRψ⟩ := z3_R5 ha hζ 𝔓 (by exact_mod_cast h5P) hϖi hϖ hϖP
  have hQm : (zf_Q m ζ).Monic := zf_Q_monic hζ.pow_eq_one hm
  have hQ0 := hQm.ne_zero
  obtain ⟨hint, hroots⟩ := z3_resid 𝔓 hQm hϖ0 4 hR
  rw [hRψ] at hroots
  set res : ℂ → K := fun r ↦ ψ (z3_g ((r - 1) / ϖ ^ 4)) with hres
  -- the residues of `η^{±1}` vanish
  have hresk : ∀ k : ℕ, res (ζ ^ k) = 0 := fun k ↦ by
    have hS : IsIntegral ℤ (∑ i ∈ range k, ζ ^ i) :=
      IsIntegral.sum _ fun i _ ↦ hζi.pow i
    have : z3_g ((ζ ^ k - 1) / ϖ ^ 4) = ⟨ϖ, hϖi⟩ * ⟨_, hS⟩ := by
      rw [z3_eta_resid hϖ hϖ0 k]
      exact Subtype.ext (z3_g_val (hϖi.mul hS))
    simp only [hres]
    rw [this, map_mul, hψw, zero_mul]
  -- a common root of `G` and `G*`
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro α
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [coe_aeval_eq_eval] at h1 h2
  have hQα : (zf_Q m ζ).eval α = 0 := by rw [hG, eval_mul, h1, mul_zero]
  have hQsα : (zf_Qs m ζ).eval α = 0 := by rw [hGs, eval_mul, h2, mul_zero]
  have hα0 : α ≠ 0 := by rintro rfl; rw [zf_Q_eval_zero] at hQα; exact one_ne_zero hQα
  have h3 : (zf_Q m ζ).eval α⁻¹ = 0 := by
    rw [zf_Qs_eval m ζ hα0] at hQsα
    exact (mul_eq_zero.1 hQsα).resolve_left (pow_ne_zero _ hα0)
  have hαr : α ∈ (zf_Q m ζ).roots := (mem_roots hQ0).2 hQα
  have hαr' : α⁻¹ ∈ (zf_Q m ζ).roots := (mem_roots hQ0).2 h3
  have hQo : (zf_Q m (⟨ζ, hζi⟩ : 𝒪)).Monic :=
    zf_Q_monic (Subtype.ext (by simp [hζ.pow_eq_one])) hm
  have hαi : IsIntegral ℤ α := zf_int_of_root hQo (by rw [zf_vQ]; exact hQα)
  have hαi' : IsIntegral ℤ α⁻¹ := zf_int_of_root hQo (by rw [zf_vQ]; exact h3)
  have hxi := hint α hαr
  have hxi' := hint α⁻¹ hαr'
  have hgα : z3_g α = 1 + ⟨ϖ, hϖi⟩ ^ 4 * z3_g ((α - 1) / ϖ ^ 4) := Subtype.ext (by
    simp only [z3_g_val hαi, AddMemClass.coe_add, OneMemClass.coe_one,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow, z3_g_val hxi]
    field_simp; ring)
  have hgαα : z3_g α * z3_g α⁻¹ = 1 := Subtype.ext (by
    simp only [MulMemClass.coe_mul, z3_g_val hαi, z3_g_val hαi', OneMemClass.coe_one]
    exact mul_inv_cancel₀ hα0)
  have hgx' : z3_g ((α⁻¹ - 1) / ϖ ^ 4) = -(z3_g ((α - 1) / ϖ ^ 4) * z3_g α⁻¹) :=
    Subtype.ext (by
      simp only [NegMemClass.coe_neg, MulMemClass.coe_mul, z3_g_val hxi, z3_g_val hxi',
        z3_g_val hαi']
      field_simp; ring)
  have hψα : ψ (z3_g α) = 1 := by
    rw [hgα, z3_hom_aux ψ _ _ 4 four_ne_zero hψw, map_one]
  have hψα' : ψ (z3_g α⁻¹) = 1 := z3_hom_inv ψ hgαα (one_mul 1) hψα
  have hres' : res α⁻¹ = -res α := by
    simp only [hres]
    rw [hgx', map_neg, map_mul, hψα', mul_one]
  have hdvd : (X - C η) * (X - C η⁻¹) * (X - C α) ∣ zf_Q m ζ := by
    rw [hG]; exact mul_dvd_mul_left _ (dvd_iff_isRoot.2 h1)
  exact z3_count5 h11 hQ0 res _ hroots hdvd (hresk _) (by rw [hηinv]; exact hresk _) h3 hres'

/-- Observation M97 (a), (b) from a decomposition `Q = (u − η)(u − η⁻¹)G`, `Q* = (u − η)(u − η⁻¹)G*`
with `G ⟂ G*` (as in `zf_M97_5`). -/
lemma z3_M97_dec {m : ℕ} (hmodd : Odd m) (hm1 : 1 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hdec : ∃ G Gs : ℂ[X],
      zf_Q m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * G ∧
      zf_Qs m ζ = (X - C (ζ ^ ((m + 1) / 2))) * (X - C (ζ ^ ((m + 1) / 2))⁻¹) * Gs ∧
      IsCoprime G Gs) :
    (∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w →
      zf_Wc m ζ z y 0 = 0 → z = 1 ∨ z = ζ) ∧
    (∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ m)⁻¹ → y ^ m = w →
      zf_Wc m ζ (ζ ^ j) y 0 = 0 → j % m = 0 ∨ j % m = 1) := by
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hA : ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ m)⁻¹ → y ^ m = w →
      zf_Wc m ζ z y 0 = 0 → z = 1 ∨ z = ζ := by
    intro z w y hz hw hy hW
    have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz; exact zero_ne_one hz
    obtain ⟨hQ, hQs⟩ := (zf_P334_1 hζ hmodd).2.2.2 hz hw hy hW
    obtain ⟨G, Gs, hG, hGs, hc⟩ := hdec
    set η := ζ ^ ((m + 1) / 2)
    have hη0 : η ≠ 0 := pow_ne_zero _ h0
    rw [hG] at hQ
    rw [hGs] at hQs
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hQ hQs
    have hF : (η / z - η) * (η / z - η⁻¹) = 0 := by
      by_contra hF
      obtain ⟨u, v, huv⟩ := hc
      have e := congrArg (eval (η / z)) huv
      rw [eval_add, eval_mul, eval_mul, (mul_eq_zero.1 hQ).resolve_left hF,
        (mul_eq_zero.1 hQs).resolve_left hF, mul_zero, mul_zero, add_zero, eval_one] at e
      exact zero_ne_one e
    rcases mul_eq_zero.1 hF with h | h
    · left
      have : η / z = η := by linear_combination h
      have h' := (div_eq_iff hz0).1 this
      exact (mul_left_cancel₀ hη0 (by linear_combination -h') : z = 1)
    · right
      have hηη : η * η = ζ := by
        rw [← pow_add, show (m + 1) / 2 + (m + 1) / 2 = m + 1 by obtain ⟨d, hd⟩ := hmodd; omega,
          pow_succ, hζ.pow_eq_one, one_mul]
      have : η / z = η⁻¹ := by linear_combination h
      have h' := (div_eq_iff hz0).1 this
      have hi := mul_inv_cancel₀ hη0
      linear_combination (-η) * h' - z * hi + hηη
  refine ⟨hA, fun j w y hw hy hW ↦ ?_⟩
  have hn : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
  have hred : ζ ^ j = ζ ^ (j % m) := by
    conv_lhs => rw [← Nat.mod_add_div j m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rcases hA hn hw hy hW with h | h
  · left
    rw [hred, ← pow_zero ζ] at h
    exact hζ.pow_inj (Nat.mod_lt _ (by omega)) (by omega) h
  · right
    rw [hred] at h
    conv_rhs at h => rw [← pow_one ζ]
    exact hζ.pow_inj (Nat.mod_lt _ (by omega)) hm1 h

/-- Observation M97 when `Q_m ⟂ Q*_m`: `A(h/m; z)` has no zero on `|z| = 1`. -/
lemma z3_M97_cop {m : ℕ} (hmodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hc : IsCoprime (zf_Q m ζ) (zf_Qs m ζ)) {z w y : ℂ} (hz : ‖z‖ = 1)
    (hw : w ^ 2 + w = (z ^ m)⁻¹) (hy : y ^ m = w) : zf_Wc m ζ z y 0 ≠ 0 := by
  intro hW
  obtain ⟨hQ, hQs⟩ := (zf_P334_1 hζ hmodd).2.2.2 hz hw hy hW
  obtain ⟨u, v, huv⟩ := hc
  have e := congrArg (eval (ζ ^ ((m + 1) / 2) / z)) huv
  rw [eval_add, eval_mul, eval_mul, hQ, hQs, mul_zero, mul_zero, add_zero, eval_one] at e
  exact zero_ne_one e

/-- Observation M97 (a) for `m = 3`: no zero on `|z| = 1` with `|w| < 1`. -/
lemma z3_M97_m3 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {z w y : ℂ} (hz : ‖z‖ = 1)
    (hw : w ^ 2 + w = (z ^ 3)⁻¹) (hy : y ^ 3 = w) (hw1 : ‖w‖ < 1) : zf_Wc 3 ζ z y 0 ≠ 0 := by
  have hmodd : Odd 3 := ⟨1, rfl⟩
  intro hW
  have hz0 : z ≠ 0 := fun e ↦ by rw [e, norm_zero] at hz; exact zero_ne_one hz
  obtain ⟨hQ, -⟩ := (zf_P334_1 hζ hmodd).2.2.2 hz hw hy hW
  rw [(zf_thm267_3 hζ).1] at hQ
  set η := ζ ^ ((3 + 1) / 2)
  simp only [eval_add, eval_X, eval_one] at hQ
  have hzη : z = -η := by
    have : η / z = -1 := by linear_combination hQ
    have h' := (div_eq_iff hz0).1 this
    linear_combination h'
  have hηm : η ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hzη, hmodd.neg_pow, hηm, inv_neg, inv_one] at hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hw3, norm_one]
  have : ‖w‖ = 1 := by
    rcases (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).1 this with h; exact h
  linarith

/-- **Theorem 267** (v246). Let `m = p^a` be an odd prime power and `ζ` a primitive `m`-th root of
unity, `η = ζ^{(m+1)/2}`. Then `gcd(Q_m(u; ζ), Q*_m(u; ζ))` is `u + 1` for `m = 3` (indeed
`Q_3 = Q*_3 = u + 1`), `(u − η)(u − η⁻¹)` for `p = 5` (`Q_m = (u − η)(u − η⁻¹)G`,
`Q*_m = (u − η)(u − η⁻¹)G*` with `G ⟂ G*`), and `1` for `p ≥ 7` or `p = 3`, `a ≥ 2`.
Consequently Observation M97 (a) and (b) hold for every odd prime power `m`: a zero of
`A(h/m; z)` on `|z| = 1` with `|w| < 1` needs `p = 5` and `z ∈ {1, ζ}`, and `W_j = A(h/m; ζ^j)`
vanishes only for `p = 5` and `j ≡ 0, 1 (mod m)`.

Scope: over `ℂ`, with `A(h/m; z)` as `zf_Wc m ζ z y 0` and the cyclic data `w² + w = z^{−m}`,
`y^m = w` of Theorem 245; M97 only in the direction "zero ⇒ `p = 5`, `z ∈ {1, ζ}`" (the
converse and the residue classes of `h mod 5` are Corollary 99 (c)); M97 (b) for `j ∈ ℕ`, which
covers `j ∈ ℤ`. The gcd for `p = 5` is stated as the coprime-cofactor decomposition, and in
place of Newton polygons the proof reduces the rescaled roots `(u ∓ 1)/ϖ^{p−1}`, `ϖ^p = ζ − 1`,
modulo a prime of `ℤ̄` above `p` (Lemma P335 transferred to `ℤ̄`).
[formalises: v246 Theorem 267 (gcd, and M97 only in the direction zero ⇒ p = 5)] -/
theorem theorem267 :
    (∀ {ζ : ℂ}, IsPrimitiveRoot ζ 3 → zf_Q 3 ζ = X + 1 ∧ zf_Qs 3 ζ = X + 1) ∧
    (∀ {a : ℕ}, 1 ≤ a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (5 ^ a) → ∃ G Gs : ℂ[X],
      zf_Q (5 ^ a) ζ = (X - C (ζ ^ ((5 ^ a + 1) / 2))) * (X - C (ζ ^ ((5 ^ a + 1) / 2))⁻¹) * G ∧
      zf_Qs (5 ^ a) ζ = (X - C (ζ ^ ((5 ^ a + 1) / 2))) *
        (X - C (ζ ^ ((5 ^ a + 1) / 2))⁻¹) * Gs ∧ IsCoprime G Gs) ∧
    (∀ {p a : ℕ}, p.Prime → 7 ≤ p ∨ (p = 3 ∧ 2 ≤ a) → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a) →
      IsCoprime (zf_Q (p ^ a) ζ) (zf_Qs (p ^ a) ζ)) ∧
    (∀ {p a : ℕ}, p.Prime → p ≠ 2 → 1 ≤ a → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ (p ^ a) →
      (∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w → ‖w‖ < 1 →
        zf_Wc (p ^ a) ζ z y 0 = 0 → p = 5 ∧ (z = 1 ∨ z = ζ)) ∧
      (∀ (j : ℕ) {w y : ℂ}, w ^ 2 + w = ((ζ ^ j) ^ (p ^ a))⁻¹ → y ^ (p ^ a) = w →
        zf_Wc (p ^ a) ζ (ζ ^ j) y 0 = 0 → p = 5 ∧ (j % p ^ a = 0 ∨ j % p ^ a = 1))) := by
  have hcop : ∀ {p a : ℕ}, p.Prime → 7 ≤ p ∨ (p = 3 ∧ 2 ≤ a) → ∀ {ζ : ℂ},
      IsPrimitiveRoot ζ (p ^ a) → IsCoprime (zf_Q (p ^ a) ζ) (zf_Qs (p ^ a) ζ) := by
    intro p a hp h ζ hζ
    rcases h with h | ⟨rfl, ha⟩
    · exact zf_thm267_7 hp h hζ
    · exact z3_thm267_3 ha hζ
  refine ⟨fun hζ ↦ zf_thm267_3 hζ, fun ha _ hζ ↦ z3_thm267_5 ha hζ, hcop, ?_⟩
  intro p a hp hp2 ha ζ hζ
  have hmodd : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hm1 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.one_lt
  by_cases h5 : p = 5
  · subst h5
    have hd := z3_M97_dec hmodd hm1 hζ (z3_thm267_5 ha hζ)
    exact ⟨fun hz hw hy _ hW ↦ ⟨rfl, hd.1 hz hw hy hW⟩, fun j _ _ hw hy hW ↦
      ⟨rfl, hd.2 j hw hy hW⟩⟩
  have h5m : ¬ 5 ∣ p ^ a := fun h ↦
    h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).1 (Nat.prime_five.dvd_of_dvd_pow h)).symm
  refine ⟨fun {z w y} hz hw hy hw1 hW ↦ absurd hW ?_, fun j w y hw hy hW ↦
    absurd hW (((zf_thm268_1 hζ hmodd).1 h5m).2 (by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hw hy)⟩
  by_cases h3 : p = 3 ∧ a = 1
  · obtain ⟨rfl, rfl⟩ := h3
    rw [pow_one] at hζ hw hy ⊢
    exact z3_M97_m3 hζ hz hw hy hw1
  · refine z3_M97_cop hmodd hζ (hcop hp ?_ hζ) hz hw hy
    have : p ≠ 4 := by rintro rfl; norm_num at hp
    have : p ≠ 6 := by rintro rfl; norm_num at hp
    have := hp.two_le
    omega

end MockTheta.Z3
