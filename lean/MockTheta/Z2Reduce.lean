module

public import MockTheta.Z2RogersInt
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# v261 Lemma P354 and Theorem 293: reduction modulo a prime above `ℓ`

`ℤ̄ = integralClosure ℤ ℂ`. For a prime ideal `𝔓` of `ℤ̄`, `zf_inP 𝔓 x` says that `x ∈ ℂ` is an
algebraic integer lying in `𝔓`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

noncomputable section

namespace MockTheta.Z2

/-- `x ∈ 𝔓` for a complex number `x` (which is then an algebraic integer). -/
def zf_inP (𝔓 : Ideal (integralClosure ℤ ℂ)) (x : ℂ) : Prop :=
  ∃ hx : x ∈ integralClosure ℤ ℂ, (⟨x, hx⟩ : integralClosure ℤ ℂ) ∈ 𝔓

section InP

variable {𝔓 : Ideal (integralClosure ℤ ℂ)}

lemma zf_inP_int {x : ℂ} (h : zf_inP 𝔓 x) : IsIntegral ℤ x := h.1

lemma zf_inP_zero : zf_inP 𝔓 0 := ⟨zero_mem _, 𝔓.zero_mem⟩

lemma zf_inP_add {x y : ℂ} (hx : zf_inP 𝔓 x) (hy : zf_inP 𝔓 y) : zf_inP 𝔓 (x + y) :=
  ⟨add_mem hx.1 hy.1, 𝔓.add_mem hx.2 hy.2⟩

lemma zf_inP_neg {x : ℂ} (hx : zf_inP 𝔓 x) : zf_inP 𝔓 (-x) :=
  ⟨neg_mem hx.1, 𝔓.neg_mem_iff.2 hx.2⟩

lemma zf_inP_sub {x y : ℂ} (hx : zf_inP 𝔓 x) (hy : zf_inP 𝔓 y) : zf_inP 𝔓 (x - y) := by
  rw [sub_eq_add_neg]; exact zf_inP_add hx (zf_inP_neg hy)

lemma zf_inP_mul_left {x y : ℂ} (hy : IsIntegral ℤ y) (hx : zf_inP 𝔓 x) : zf_inP 𝔓 (y * x) :=
  ⟨mul_mem hy hx.1, 𝔓.mul_mem_left ⟨y, hy⟩ hx.2⟩

lemma zf_inP_mul_right {x y : ℂ} (hy : IsIntegral ℤ y) (hx : zf_inP 𝔓 x) : zf_inP 𝔓 (x * y) := by
  rw [mul_comm]; exact zf_inP_mul_left hy hx

lemma zf_inP_congr {x y : ℂ} (hx : zf_inP 𝔓 x) (hxy : x = y) : zf_inP 𝔓 y := hxy ▸ hx

lemma zf_inP_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ} (hf : ∀ i ∈ s, zf_inP 𝔓 (f i)) :
    zf_inP 𝔓 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zf_inP_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact zf_inP_add (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

lemma zf_inP_prod {ι : Type*} (s : Multiset ι) (f : ι → ℂ) {a : ι} (ha : a ∈ s)
    (hfa : zf_inP 𝔓 (f a)) (hf : ∀ b ∈ s, IsIntegral ℤ (f b)) : zf_inP 𝔓 (s.map f).prod := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.map_cons, Multiset.prod_cons]
  refine zf_inP_mul_right ?_ hfa
  exact IsIntegral.multiset_prod fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    exact hf b (Multiset.mem_cons_of_mem hb)

lemma zf_inP_prod_fin {ι : Type*} (s : Finset ι) (f : ι → ℂ) {a : ι} (ha : a ∈ s)
    (hfa : zf_inP 𝔓 (f a)) (hf : ∀ b ∈ s, IsIntegral ℤ (f b)) : zf_inP 𝔓 (∏ b ∈ s, f b) :=
  zf_inP_prod s.val f ha hfa hf

variable [𝔓.IsPrime]

lemma zf_inP_one : ¬ zf_inP 𝔓 1 := fun h ↦
  (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 h.2)

lemma zf_inP_mul_iff {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (h : zf_inP 𝔓 (x * y)) : zf_inP 𝔓 x ∨ zf_inP 𝔓 y := by
  rcases (inferInstance : 𝔓.IsPrime).mem_or_mem (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h.2 with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hy, h⟩

lemma zf_inP_of_pow {x : ℂ} (hx : IsIntegral ℤ x) {n : ℕ} (h : zf_inP 𝔓 (x ^ n)) :
    zf_inP 𝔓 x :=
  ⟨hx, (inferInstance : 𝔓.IsPrime).mem_of_pow_mem (r := ⟨x, hx⟩) n h.2⟩

lemma zf_inP_prod_exists {ι : Type*} (s : Multiset ι) (f : ι → ℂ)
    (hf : ∀ b ∈ s, IsIntegral ℤ (f b)) (h : zf_inP 𝔓 (s.map f).prod) : ∃ b ∈ s, zf_inP 𝔓 (f b) := by
  induction s using Multiset.induction with
  | empty => exact absurd (by simpa using h) zf_inP_one
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    have hs : IsIntegral ℤ (s.map f).prod := IsIntegral.multiset_prod fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
      exact hf b (Multiset.mem_cons_of_mem hb)
    rcases zf_inP_mul_iff (hf a (Multiset.mem_cons_self a s)) hs h with h | h
    · exact ⟨a, Multiset.mem_cons_self a s, h⟩
    · obtain ⟨b, hb, h⟩ := ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)) h
      exact ⟨b, Multiset.mem_cons_of_mem hb, h⟩

/-- An integer prime to `ℓ` does not lie in `𝔓 ∋ ℓ`. -/
lemma zf_inP_int_not {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓP : zf_inP 𝔓 ℓ) {n : ℤ} (hn : ¬ (ℓ : ℤ) ∣ n) :
    ¬ zf_inP 𝔓 n := by
  intro h
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 hℓ).irreducible.coprime_iff_not_dvd).2 hn
  apply zf_inP_one (𝔓 := 𝔓)
  have e : (1 : ℂ) = (u : ℂ) * ℓ + (v : ℂ) * n := by exact_mod_cast huv.symm
  rw [e]
  exact zf_inP_add (zf_inP_mul_left isIntegral_algebraMap hℓP)
    (zf_inP_mul_left isIntegral_algebraMap h)

end InP

/-- There is a prime ideal of `ℤ̄` containing the prime `ℓ`. -/
lemma zf_exists_P {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ 𝔓 : Ideal (integralClosure ℤ ℂ), 𝔓.IsPrime ∧ zf_inP 𝔓 ℓ := by
  have hne : Ideal.span {((ℓ : ℕ) : integralClosure ℤ ℂ)} ≠ ⊤ := by
    intro htop
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 htop)
    have hu' : (u : ℂ) * ℓ = 1 := by
      have := congrArg (fun x : integralClosure ℤ ℂ ↦ (x : ℂ)) hu
      simpa using this
    have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
    apply zf_not_int hℓ.ne_zero (N := 1) (by simpa using hℓ.one_lt.ne')
    rw [Nat.cast_one, ← hu', mul_div_cancel_right₀ _ hℓ0]
    exact u.2
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨M, hM.isPrime, ⟨_, hle (Ideal.mem_span_singleton_self _)⟩⟩

section Reduce

variable {𝔓 : Ideal (integralClosure ℤ ℂ)} [𝔓.IsPrime]

lemma zf_root_int {ξ : ℂ} {N : ℕ} (hN : 0 < N) (hξ : ξ ^ N = 1) : IsIntegral ℤ ξ :=
  IsIntegral.of_pow hN (by rw [hξ]; exact isIntegral_one)

/-- (C1): `ξ^{ℓ^a} = 1` gives `1 − ξ ∈ 𝔓`. -/
lemma zf_C1 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓP : zf_inP 𝔓 ℓ) (a : ℕ) {ξ : ℂ} (hξ : ξ ^ ℓ ^ a = 1) :
    zf_inP 𝔓 (1 - ξ) := by
  have hξi := zf_root_int (pow_pos hℓ.pos a) hξ
  obtain ⟨r, hr, e⟩ := zf_frob hℓ a isIntegral_one hξi.neg
  rw [one_pow, neg_pow, hξ, mul_one, ← sub_eq_add_neg] at e
  refine zf_inP_of_pow (n := ℓ ^ a) (isIntegral_one.sub hξi) (zf_inP_congr ?_ e.symm)
  rcases Nat.even_or_odd (ℓ ^ a) with he | ho
  · rw [he.neg_one_pow]
    have h2 : ℓ = 2 := (Nat.Prime.even_iff hℓ).1 ((Nat.even_pow.1 he).1)
    have : (1 : ℂ) + 1 + ℓ * r = (1 + r) * ℓ := by rw [h2]; push_cast; ring
    rw [this]; exact zf_inP_mul_left (isIntegral_one.add hr) hℓP
  · rw [ho.neg_one_pow, add_neg_cancel, zero_add, mul_comm]
    exact zf_inP_mul_left hr hℓP

/-- (C2): for `ρ` primitive of order `r` with `ℓ ∤ r`, `1 − ρ^j ∈ 𝔓` forces `r ∣ j`. -/
lemma zf_C2 {ℓ r : ℕ} (hℓ : ℓ.Prime) (hℓP : zf_inP 𝔓 ℓ) (hr : ¬ ℓ ∣ r) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ r) {j : ℕ} (hj : zf_inP 𝔓 (1 - ρ ^ j)) : r ∣ j := by
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero ℓ)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  by_contra hd
  have hk : 0 < j % (n + 1) := Nat.pos_of_ne_zero fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
  have hk' : j % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
  have hpow : ρ ^ j = ρ ^ (j % (n + 1) - 1 + 1) := by
    rw [Nat.sub_add_cancel hk]
    conv_lhs => rw [← Nat.div_add_mod j (n + 1), pow_add, pow_mul, hρ.pow_eq_one, one_pow,
      one_mul]
  have hprod := hρ.prod_one_sub_pow_eq_order
  have hint : ∀ k ∈ range n, IsIntegral ℤ (1 - ρ ^ (k + 1)) := fun k _ ↦
    isIntegral_one.sub ((zf_root_int (Nat.succ_pos n) hρ.pow_eq_one).pow _)
  have := zf_inP_prod_fin (range n) (fun k ↦ 1 - ρ ^ (k + 1)) (a := j % (n + 1) - 1)
    (mem_range.2 (by omega)) (by rw [← hpow]; exact hj) hint
  rw [hprod] at this
  exact zf_inP_int_not hℓ hℓP (n := ((n + 1 : ℕ) : ℤ)) (by exact_mod_cast hr)
    (by exact_mod_cast this)

end Reduce

/-- `c_n(p)` over a commutative ring. -/
def zf_cR {R : Type*} [CommRing R] (p : R) (n : ℕ) : R :=
  (-1) ^ n * p ^ (n * (n + 1)) * (p; p ^ 2)_n

lemma zf_cR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R) (n : ℕ) :
    f (zf_cR p n) = zf_cR (f p) n := by
  simp [zf_cR, map_qPochhammer]

lemma zf_cR_eq (p : ℂ) (n : ℕ) : zf_cR p n = zf_c p n := rfl

section P354

variable {𝔓 : Ideal (integralClosure ℤ ℂ)} [𝔓.IsPrime]

omit [𝔓.IsPrime] in
/-- `p ≡ q (mod 𝔓)` gives `c_n(p) ≡ c_n(q)`. -/
lemma zf_c_congr {p q : ℂ} (hp : IsIntegral ℤ p) (hq : IsIntegral ℤ q) (h : zf_inP 𝔓 (p - q))
    (n : ℕ) : zf_inP 𝔓 (zf_c p n - zf_c q n) := by
  set P : integralClosure ℤ ℂ := ⟨p, hp⟩
  set Q : integralClosure ℤ ℂ := ⟨q, hq⟩
  have hPQ : Ideal.Quotient.mk 𝔓 P = Ideal.Quotient.mk 𝔓 Q := Ideal.Quotient.eq.2 h.2
  have hm : zf_cR P n - zf_cR Q n ∈ 𝔓 := by
    rw [← Ideal.Quotient.eq, zf_cR_map, zf_cR_map, hPQ]
  have hv : ((zf_cR P n - zf_cR Q n : integralClosure ℤ ℂ) : ℂ) = zf_c p n - zf_c q n := by
    have e := fun X : integralClosure ℤ ℂ ↦
      zf_cR_map (integralClosure ℤ ℂ).val.toRingHom X n
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at e
    push_cast
    rw [e, e]; rfl
  exact ⟨by rw [← hv]; exact (zf_cR P n - zf_cR Q n).2, by
    convert hm using 1; exact Subtype.ext hv.symm⟩

/-- **Lemma P354** (v261). `ℓ` prime, `h = ℓ^a r` odd, `ℓ ∤ r`, `p = p_r p_ℓ` with `p_r` of order
`r` and `p_ℓ^{ℓ^a} = 1`, `𝔓` a prime ideal of `ℤ̄` containing `ℓ`. Then
(i) `p ≡ p_r (mod 𝔓)`, and `p_r` has order exactly `r` modulo `𝔓`;
(ii) `c_n(p) ∈ 𝔓` for `n > (r − 1)/2`;
(iii) `c_n(p) ≡ c_n(p_r) (mod 𝔓)` for every `n`.
So `𝒲_{[h]}(T; p) ≡ 𝒲_{[r]}(T; p_r)` coefficient by coefficient; the same for `p⁻¹ = p_r⁻¹p_ℓ⁻¹`
(apply the lemma to it).

Scope: `c_n(p) = (−1)^n p^{n(n+1)} (p; p²)_n` (`zf_c`); "`x ∈ 𝔓`" for `x ∈ ℂ` is `zf_inP 𝔓 x`;
"order exactly `r` modulo `𝔓`" is: `1 − p_r^j ∈ 𝔓` only for `r ∣ j`. The hypotheses are weaker
than the addendum's: `p` need not be primitive, and `p_ℓ` need only satisfy `p_ℓ^{ℓ^a} = 1`;
(ii) and (iii) are stated for all `n`, not only `n ≤ (h − 1)/2`. Facts (C1) and (C2) are proved
(`zf_C1` through `(x + y)^{ℓ^a} ≡ x^{ℓ^a} + y^{ℓ^a}`, `zf_C2` through `Π_{j<r}(1 − ρ^j) = r`).

[formalises: v261 Lemma P354] -/
theorem lemmaP354 {ℓ a r h : ℕ} (hℓ : ℓ.Prime) (hodd : Odd h) (hh : h = ℓ ^ a * r)
    (hr : ¬ ℓ ∣ r) {p pr pl : ℂ} (hpr : IsPrimitiveRoot pr r) (hpl : pl ^ ℓ ^ a = 1)
    (hp : p = pr * pl) (hℓP : zf_inP 𝔓 ℓ) :
    (zf_inP 𝔓 (p - pr) ∧ ∀ j, zf_inP 𝔓 (1 - pr ^ j) → r ∣ j) ∧
    (∀ n, (r - 1) / 2 < n → zf_inP 𝔓 (zf_c p n)) ∧
    (∀ n, zf_inP 𝔓 (zf_c p n - zf_c pr n)) := by
  have hrodd : Odd r := (Nat.odd_mul.1 (hh ▸ hodd : Odd (ℓ ^ a * r))).2
  have hr0 := hrodd.pos
  have hpri := zf_root_int hr0 hpr.pow_eq_one
  have hpli := zf_root_int (pow_pos hℓ.pos a) hpl
  have hpi : IsIntegral ℤ p := hp ▸ hpri.mul hpli
  have h1 : zf_inP 𝔓 (p - pr) := by
    have e : p - pr = -pr * (1 - pl) := by rw [hp]; ring
    rw [e]; exact zf_inP_mul_left hpri.neg (zf_C1 hℓ hℓP a hpl)
  refine ⟨⟨h1, fun j hj ↦ zf_C2 hℓ hℓP hr hpr hj⟩, fun n hn ↦ ?_, zf_c_congr hpi hpri h1⟩
  -- the factor `1 − p^r = 1 − p_ℓ^r` of `(p; p²)_n`
  have hfac : zf_inP 𝔓 (1 - p * (p ^ 2) ^ ((r - 1) / 2)) := by
    have e : p * (p ^ 2) ^ ((r - 1) / 2) = pl ^ r := by
      rw [← pow_mul, ← pow_succ', show 2 * ((r - 1) / 2) + 1 = r by
        obtain ⟨k, hk⟩ := hrodd; omega, hp, mul_pow, hpr.pow_eq_one, one_mul]
    rw [e]
    exact zf_C1 hℓ hℓP a (by rw [← pow_mul, mul_comm, pow_mul, hpl, one_pow])
  rw [zf_c]
  refine zf_inP_mul_left ((isIntegral_one.neg.pow _).mul (hpi.pow _)) ?_
  exact zf_inP_prod_fin (range n) (fun i ↦ 1 - p * (p ^ 2) ^ i) (mem_range.2 hn) hfac
    fun i _ ↦ isIntegral_one.sub (hpi.mul ((hpi.pow 2).pow i))

end P354

end MockTheta.Z2
