module

public import MockTheta.T325c
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

/-!
# v241 Theorem 258 (a): the valuation of `S′_{m−1}(1; ζ)` at the primes above `5`

Let `m = 5^a r` (`a ≥ 1`, `r` odd, `5 ∤ r`), `K = ℚ(ζ_m)` and `ζ ∈ 𝓞 K` a primitive `m`-th
root of unity. Write `ζ = z ω` with `z` a primitive `r`-th and `ω` a primitive `5^a`-th root of
unity and `π = ω − 1`. Lemma P325 (c) over `R = 𝓞 K / (5)`, evaluated at `X = π`, gives
`S′_{m−1}(1; ζ) = π^{d−1}(−r S_{r−1}(1; z)) + π^d e + 5 f` and the same for `T′_m(1; ζ)` with
`r T_r(1; z)`, `d = 2·5^{a−1}`. At a prime `𝔭 ∣ 5`: `π^{4·5^{a−1}} ∣ 5` (from
`5 = Φ_{5^a}(1) = Π (1 − ω^j)`), `5 ∉ 𝔭^{4·5^{a−1}+1}` (the ramification index of `5` in
`ℚ(ζ_m)`, Mathlib), hence `π ∈ 𝔭 ∖ 𝔭²`; and `r S_{r−1}(1; z)`, `r T_r(1; z)` are units modulo `𝔭`
because `S_{r−1}(1; z) T_r(1; z) = 1` and `5 ∤ r`.
-/

@[expose] public section

open Polynomial NumberField

noncomputable section

namespace MockTheta.N6

open MockTheta.T3

/-! ## Roots of unity -/

section Roots

variable {S : Type*} [CommRing S] [IsDomain S]

/-- `(ω − 1)^{φ(5^{a+1})} ∣ 5` for a primitive `5^{a+1}`-th root of unity `ω`. -/
lemma n6_t258_pi_pow_dvd {ω : S} {a : ℕ} (hω : IsPrimitiveRoot ω (5 ^ (a + 1))) :
    (ω - 1) ^ (5 ^ a * 4) ∣ (5 : S) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 : eval 1 (cyclotomic (5 ^ (a + 1)) S) = ((5 : ℕ) : S) := eval_one_cyclotomic_prime_pow a
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hω, eval_prod] at h1
  simp only [eval_sub, eval_X, eval_C, Nat.cast_ofNat] at h1
  rw [← h1]
  have hc : 5 ^ a * 4 = (primitiveRoots (5 ^ (a + 1)) S).card := by
    rw [hω.card_primitiveRoots, Nat.totient_prime_pow_succ (by norm_num)]
  rw [hc, ← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun μ hμ ↦ ?_
  have hμ' := (mem_primitiveRoots (by positivity)).1 hμ
  have : NeZero (5 ^ (a + 1)) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hμ'.pow_eq_one
  have := sub_dvd_pow_sub_pow ω 1 i
  rw [one_pow] at this
  exact (dvd_neg.2 this).trans (by rw [neg_sub])

omit [IsDomain S] in
/-- A primitive `(A B)`-th root of unity, `gcd(A, B) = 1`, is a product of a primitive `B`-th and a
primitive `A`-th root of unity. -/
lemma n6_t258_split {ζ : S} {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hcop : A.Coprime B)
    (hζ : IsPrimitiveRoot ζ (A * B)) :
    ∃ z ω : S, IsPrimitiveRoot z B ∧ IsPrimitiveRoot ω A ∧ ζ = z * ω := by
  obtain ⟨c, hc0, hc1⟩ := Nat.chineseRemainder hcop 0 1
  obtain ⟨c', hc0', hc1'⟩ := Nat.chineseRemainder hcop 1 0
  obtain ⟨c₀, rfl⟩ := (Nat.modEq_zero_iff_dvd.1 hc0)
  obtain ⟨c₁, rfl⟩ := (Nat.modEq_zero_iff_dvd.1 hc1')
  have hAB := hζ.pow (by positivity) (rfl : A * B = A * B)
  have hBA := hζ.pow (by positivity) (mul_comm A B)
  have g0 : c₀.Coprime B := by
    have := hc1.gcd_eq
    rw [Nat.gcd_one_left] at this
    exact Nat.Coprime.coprime_mul_left this
  have g1 : c₁.Coprime A := by
    have := hc0'.gcd_eq
    rw [Nat.gcd_one_left] at this
    exact Nat.Coprime.coprime_mul_left this
  refine ⟨(ζ ^ A) ^ c₀, (ζ ^ B) ^ c₁, hAB.pow_of_coprime c₀ g0, hBA.pow_of_coprime c₁ g1, ?_⟩
  rw [← pow_mul, ← pow_mul, ← pow_add]
  have hm : A * c₀ + B * c₁ ≡ 1 [MOD A * B] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩
    · have h1 : A * c₀ ≡ 0 [MOD A] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_right A c₀)
      simpa using h1.add hc0'
    · have h2 : B * c₁ ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_right B c₁)
      simpa using hc1.add h2
  have hk : (A * c₀ + B * c₁) % orderOf ζ = 1 % orderOf ζ := hζ.eq_orderOf ▸ hm
  rw [← pow_mod_orderOf, hk, pow_mod_orderOf, pow_one]

end Roots

/-! ## Valuations in a Dedekind domain -/

section Dedekind

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- If `π ∈ 𝔭 ∖ 𝔭²`, `W ∉ 𝔭` and `5 ∈ 𝔭^E` with `d ≤ E`, then
`π^{d−1} W + π^d e + 5 f` lies in `𝔭^{d−1}` and not in `𝔭^d`. -/
lemma n6_t258_val_core {P : Ideal A} [hP : P.IsPrime] (hP0 : P ≠ ⊥) {π W e f c : A}
    {d E : ℕ} (hd : 1 ≤ d) (hdE : d ≤ E) (hπ : π ∈ P) (hπ2 : π ∉ P ^ 2) (hW : W ∉ P)
    (hc : c ∈ P ^ E) :
    π ^ (d - 1) * W + π ^ d * e + c * f ∈ P ^ (d - 1) ∧
      π ^ (d - 1) * W + π ^ d * e + c * f ∉ P ^ d := by
  have hcd : c * f ∈ P ^ d := Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hdE hc)
  have hpd : π ^ d * e ∈ P ^ d := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ d)
  refine ⟨?_, fun h ↦ ?_⟩
  · refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ _)) ?_)
      (Ideal.pow_le_pow_right (Nat.sub_le d 1) hcd)
    exact Ideal.pow_le_pow_right (Nat.sub_le d 1) hpd
  · have h1 : π ^ (d - 1) * W ∈ P ^ d := by
      have := Ideal.sub_mem _ (Ideal.sub_mem _ h hcd) hpd
      simpa using this
    have hpr : Prime P := Ideal.prime_of_isPrime hP0 hP
    have hv : emultiplicity P (Ideal.span {π}) = 1 := by
      have := (emultiplicity_eq_coe (a := P) (b := Ideal.span {π}) (n := 1)).2
        ⟨by rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hπ,
          by rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hπ2⟩
      simpa using this
    have hw : ¬ P ∣ Ideal.span {W} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hW
    have h2 : P ^ d ∣ Ideal.span {π} ^ (d - 1) * Ideal.span {W} := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact h1
    have h3 := hpr.pow_dvd_of_dvd_mul_right d hw h2
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_pow hpr, hv, mul_one] at h3
    norm_cast at h3
    omega

/-- `emultiplicity` from membership. -/
lemma n6_t258_emult {P : Ideal A} {x : A} {n : ℕ} (h1 : x ∈ P ^ n) (h2 : x ∉ P ^ (n + 1)) :
    emultiplicity P (Ideal.span {x}) = n :=
  (emultiplicity_eq_coe).2 ⟨by rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact h1,
    by rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact h2⟩

end Dedekind

/-! ## Primes above `5` in `ℚ(ζ_m)` -/

section Cyclo

variable {K : Type*} [Field K] [NumberField K]

lemma n6_t258_five_ne_zero : (5 : 𝓞 K) ≠ 0 := by
  simp

omit [NumberField K] in
lemma n6_t258_liesOver {P : Ideal (𝓞 K)} [hP : P.IsPrime] (hP5 : (5 : 𝓞 K) ∈ P) :
    P.LiesOver (Ideal.span {((5 : ℕ) : ℤ)}) := by
  rw [Ideal.liesOver_iff]
  have hpr : (Ideal.span {((5 : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 (Int.prime_iff_natAbs_prime.2 (by norm_num))
  have hmax := hpr.isMaximal (by simp)
  refine hmax.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change ((5 : ℕ) : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) P
  rw [Ideal.mem_comap]
  simp only [Nat.cast_ofNat, map_ofNat]
  exact hP5

/-- `5 ∉ 𝔭^{e+1}` with `e = 4·5^a` the ramification index of `5` in `ℚ(ζ_m)`, `m = 5^{a+1} r`. -/
lemma n6_t258_five_not_mem {m a r : ℕ} [IsCyclotomicExtension {m} ℚ K] (hm : m = 5 ^ (a + 1) * r)
    (h5 : ¬ 5 ∣ r) {P : Ideal (𝓞 K)} [P.IsPrime] (hP5 : (5 : 𝓞 K) ∈ P) :
    (5 : 𝓞 K) ∉ P ^ (5 ^ a * 4 + 1) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := n6_t258_liesOver hP5
  have he := IsCyclotomicExtension.Rat.ramificationIdx_eq m K P hm h5
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {((5 : ℕ) : ℤ)}) =
      Ideal.span {(5 : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  have hne : Ideal.span {(5 : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact n6_t258_five_ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ P (by rw [hmap]; exact hne),
    hmap] at he
  have hfin : FiniteMultiplicity P (Ideal.span {(5 : 𝓞 K)}) :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact Ideal.IsPrime.ne_top ‹_›) hne
  intro h
  refine hfin.not_pow_dvd_of_multiplicity_lt (m := 5 ^ a * 4 + 1) (by rw [he]; norm_num) ?_
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact h

end Cyclo

/-! ## Lemma P325 (c) in `𝓞 K` -/

section Expand

/-- `S_{r−1}(1; z) T_r(1; z) = 1` at a root `z` of `Φ_r`, `r` odd, `5 ∤ r`. -/
lemma n6_t258_ST {B : Type*} [CommRing B] {r : ℕ} {z : B} (hr : Odd r) (h5 : ¬ 5 ∣ r)
    (hz : (cyclotomic r B).IsRoot z) : t3_P z 1 0 1 r * t3_P z 1 1 0 (r + 1) = 1 := by
  obtain ⟨h1, h2, -, -⟩ := t3_at_z hr hz
  have h0 : t3_P z 1 0 1 (r + 1) * (1 - t3_P z 1 0 1 (r + 1)) = 0 := by
    obtain ⟨g1, g2⟩ := t3_ids_one hr hz
    rcases (by omega : r % 5 = 1 ∨ r % 5 = 4 ∨ r % 5 = 2 ∨ r % 5 = 3) with h | h | h | h
    · rw [g1 (Or.inl h)]; ring
    · rw [g1 (Or.inr h)]; ring
    · rw [g2 (Or.inl h)]; ring
    · rw [g2 (Or.inr h)]; ring
  linear_combination (-1 : B) * h2 + t3_P z 1 0 1 (r + 1) * h1 + h0

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- Lemma P325 (c) over `𝓞 K / (5)` at `X = π = ω − 1`, lifted to `𝓞 K`. -/
lemma n6_t258_expand {r a : ℕ} (hr : Odd r) (h5 : ¬ 5 ∣ r) {ζ z ω : 𝓞 K}
    (hz : IsPrimitiveRoot z r) (hω : ω ^ (5 ^ (a + 1)) = 1) (hζ : ζ = z * ω)
    {P : Ideal (𝓞 K)} [hP : P.IsPrime] (hP5 : (5 : 𝓞 K) ∈ P) :
    ∃ e₁ e₂ f₁ f₂ : 𝓞 K,
      t3_dP ζ 1 0 1 (5 ^ (a + 1) * r) = (ω - 1) ^ (2 * 5 ^ a - 1) * (-(r * t3_P z 1 0 1 r)) +
        (ω - 1) ^ (2 * 5 ^ a) * e₁ + 5 * f₁ ∧
      t3_dP ζ 1 1 0 (5 ^ (a + 1) * r + 1) =
        (ω - 1) ^ (2 * 5 ^ a - 1) * (r * t3_P z 1 1 0 (r + 1)) +
        (ω - 1) ^ (2 * 5 ^ a) * e₂ + 5 * f₂ ∧
      (ω - 1) ^ (5 ^ (a + 1)) ∈ Ideal.span {(5 : 𝓞 K)} := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hnu : ((5 : ℕ) : 𝓞 K) ∈ nonunits (𝓞 K) := fun hu ↦
    hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using hP5) hu)
  have : CharP (𝓞 K ⧸ Ideal.span {((5 : ℕ) : 𝓞 K)}) 5 := CharP.quotient (𝓞 K) 5 hnu
  set mk := Ideal.Quotient.mk (Ideal.span {((5 : ℕ) : 𝓞 K)}) with hmk
  have hzR : (cyclotomic r (𝓞 K ⧸ Ideal.span {((5 : ℕ) : 𝓞 K)})).IsRoot (mk z) := by
    have := (hz.isRoot_cyclotomic hr.pos).map mk
    rwa [map_cyclotomic] at this
  obtain ⟨-, E, hE⟩ := lemmaP325_c hr h5 hzR (a + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hE
  have hq : eval (mk ω - 1) (t3_q (mk z)) = mk ζ := by
    simp [t3_q, hζ]
  have hd : ∀ (a' b' : 𝓞 K) n, eval (mk ω - 1) (t3_dP (t3_q (mk z)) 1 (C (mk a')) (C (mk b')) n) =
      mk (t3_dP ζ 1 a' b' n) := by
    intro a' b' n
    have h1 := t3_dP_map (evalRingHom (mk ω - 1)) (t3_q (mk z)) 1 (C (mk a')) (C (mk b')) n
    have h2 := t3_dP_map mk ζ 1 a' b' n
    rw [coe_evalRingHom] at h1
    rw [h1, h2]
    simp [hq]
  have hp : ∀ (a' b' : 𝓞 K) n, t3_P (mk z) 1 (mk a') (mk b') n = mk (t3_P z 1 a' b' n) := by
    intro a' b' n
    rw [t3_P_map mk, map_one]
  have h10 := congrArg (eval (mk (ω - 1))) (congrFun (congrFun hE 1) 0)
  have h01 := congrArg (eval (mk (ω - 1))) (congrFun (congrFun hE 0) 1)
  simp only [t3_dN, t3_Kmat, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, map_sub, map_one] at h10 h01
  have e10 := hd 0 1 (5 ^ (a + 1) * r)
  have e01 := hd 1 0 (5 ^ (a + 1) * r + 1)
  simp only [map_zero, map_one] at e10 e01
  rw [e10] at h10
  rw [e01] at h01
  have p10 := hp 0 1 r
  have p01 := hp 1 0 (r + 1)
  simp only [map_zero, map_one] at p10 p01
  rw [p10] at h10
  rw [p01] at h01
  obtain ⟨e₁, he₁⟩ := Ideal.Quotient.mk_surjective (eval (mk ω - 1) (E 1 0))
  obtain ⟨e₂, he₂⟩ := Ideal.Quotient.mk_surjective (eval (mk ω - 1) (E 0 1))
  rw [← he₁] at h10
  rw [← he₂] at h01
  have k10 : mk (t3_dP ζ 1 0 1 (5 ^ (a + 1) * r) - ((ω - 1) ^ (2 * 5 ^ a - 1) *
      (-(r * t3_P z 1 0 1 r)) + (ω - 1) ^ (2 * 5 ^ a) * e₁)) = 0 := by
    rw [map_sub, h10]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_neg, map_natCast]; ring
  have k01 : mk (t3_dP ζ 1 1 0 (5 ^ (a + 1) * r + 1) - ((ω - 1) ^ (2 * 5 ^ a - 1) *
      (r * t3_P z 1 1 0 (r + 1)) + (ω - 1) ^ (2 * 5 ^ a) * e₂)) = 0 := by
    rw [map_sub, h01]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_natCast]; ring
  have kπ : mk ((ω - 1) ^ (5 ^ (a + 1))) = 0 := by
    rw [map_pow, map_sub, map_one, sub_pow_char_pow, ← map_pow, hω]; simp
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at k10 k01 kπ
  obtain ⟨f₁, hf₁⟩ := k10
  obtain ⟨f₂, hf₂⟩ := k01
  refine ⟨e₁, e₂, f₁, f₂, ?_, ?_, ?_⟩
  · simp only [Nat.cast_ofNat] at hf₁; linear_combination hf₁
  · simp only [Nat.cast_ofNat] at hf₂; linear_combination hf₂
  · rw [Ideal.mem_span_singleton]; simpa using kπ

end Expand

/-! ## The valuations -/

section Main

variable {K : Type*} [Field K] [NumberField K]

/-- With `m = 5^{a+1} r`: `S′_{m−1}(1; ζ)`, `T′_m(1; ζ)` lie in `𝔭^{2·5^a − 1}` and not in
`𝔭^{2·5^a}`. -/
lemma n6_t258_mem {m a r : ℕ} [IsCyclotomicExtension {m} ℚ K] (hm : m = 5 ^ (a + 1) * r)
    (hr : Odd r) (h5 : ¬ 5 ∣ r) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ m) {P : Ideal (𝓞 K)}
    [hP : P.IsPrime] (hP5 : (5 : 𝓞 K) ∈ P) :
    (t3_dP ζ 1 0 1 m ∈ P ^ (2 * 5 ^ a - 1) ∧ t3_dP ζ 1 0 1 m ∉ P ^ (2 * 5 ^ a)) ∧
    (t3_dP ζ 1 1 0 (m + 1) ∈ P ^ (2 * 5 ^ a - 1) ∧
      t3_dP ζ 1 1 0 (m + 1) ∉ P ^ (2 * 5 ^ a)) := by
  have hcop : (5 ^ (a + 1)).Coprime r :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5)
  obtain ⟨z, ω, hz, hω, hzω⟩ := n6_t258_split (by positivity) hr.pos hcop (hm ▸ hζ)
  obtain ⟨e₁, e₂, f₁, f₂, h1, h2, hπ5⟩ := n6_t258_expand hr h5 hz hω.pow_eq_one hzω hP5
  have hP0 : P ≠ ⊥ := fun h ↦ n6_t258_five_ne_zero (K := K) (by rw [h] at hP5; simp at hP5)
  have hI : Ideal.span {(5 : 𝓞 K)} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hP5
  have hπ : ω - 1 ∈ P := hP.mem_of_pow_mem _ (hI hπ5)
  obtain ⟨u, hu⟩ := n6_t258_pi_pow_dvd hω
  have h5E : (5 : 𝓞 K) ∈ P ^ (5 ^ a * 4) := by
    rw [hu]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ _)
  have ha1 := Nat.one_le_pow a 5 (by norm_num)
  have hπ2 : ω - 1 ∉ P ^ 2 := by
    intro h
    apply n6_t258_five_not_mem hm h5 hP5
    rw [hu]
    refine Ideal.mul_mem_right _ _ ?_
    have := Ideal.pow_mem_pow h (5 ^ a * 4)
    rw [← pow_mul] at this
    exact Ideal.pow_le_pow_right (by omega) this
  have hr5 : (r : 𝓞 K) ∉ P := by
    intro hr'
    have hc : IsCoprime (r : ℤ) 5 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.gcd r 5 = 1 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5).symm
      exact_mod_cast this
    obtain ⟨u, v, huv⟩ := hc
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have := congrArg (Int.cast : ℤ → 𝓞 K) huv
    push_cast at this
    rw [← this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr') (Ideal.mul_mem_left _ _ hP5)
  have hST := n6_t258_ST hr h5 (hz.isRoot_cyclotomic hr.pos)
  have hS : t3_P z 1 0 1 r ∉ P := fun h ↦
    hP.ne_top ((Ideal.eq_top_iff_one _).2 (hST ▸ Ideal.mul_mem_right _ _ h))
  have hT : t3_P z 1 1 0 (r + 1) ∉ P := fun h ↦
    hP.ne_top ((Ideal.eq_top_iff_one _).2 (hST ▸ Ideal.mul_mem_left _ _ h))
  have hW1 : -((r : 𝓞 K) * t3_P z 1 0 1 r) ∉ P := by
    rw [neg_mem_iff]; exact fun h ↦ (hP.mem_or_mem h).elim hr5 hS
  have hW2 : (r : 𝓞 K) * t3_P z 1 1 0 (r + 1) ∉ P := fun h ↦ (hP.mem_or_mem h).elim hr5 hT
  have hd : 1 ≤ 2 * 5 ^ a := by omega
  have hdE : 2 * 5 ^ a ≤ 5 ^ a * 4 := by omega
  rw [hm, h1, h2]
  exact ⟨n6_t258_val_core hP0 hd hdE hπ hπ2 hW1 h5E,
    n6_t258_val_core hP0 hd hdE hπ hπ2 hW2 h5E⟩

/-- Theorem 258 (a) in `𝓞 K`: `v_𝔭(S′_{m−1}(1; ζ)) = v_𝔭(T′_m(1; ζ)) = 2·5^{a−1} − 1`, as
`emultiplicity` of `𝔭` in the principal ideals, and both elements are non-zero. -/
theorem n6_t258_val {m a r : ℕ} [IsCyclotomicExtension {m} ℚ K] (hm : m = 5 ^ a * r)
    (ha : 1 ≤ a) (hr : Odd r) (h5 : ¬ 5 ∣ r) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ m)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP5 : (5 : 𝓞 K) ∈ P) :
    emultiplicity P (Ideal.span {t3_dP ζ 1 0 1 m}) = ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
    emultiplicity P (Ideal.span {t3_dP ζ 1 1 0 (m + 1)}) = ((2 * 5 ^ (a - 1) - 1 : ℕ) : ℕ∞) ∧
    t3_dP ζ 1 0 1 m ≠ 0 ∧ t3_dP ζ 1 1 0 (m + 1) ≠ 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := n6_t258_mem hm hr h5 hζ hP5
  have hb := Nat.one_le_pow b 5 (by norm_num)
  have e : 2 * 5 ^ b - 1 + 1 = 2 * 5 ^ b := by omega
  simp only [Nat.add_sub_cancel]
  refine ⟨n6_t258_emult h1 (by rwa [e]), n6_t258_emult h3 (by rwa [e]), fun h ↦ h2 ?_,
    fun h ↦ h4 ?_⟩ <;> rw [h] <;> exact Ideal.zero_mem _

end Main

end MockTheta.N6
