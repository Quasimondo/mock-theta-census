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

section Resultant

variable {R : Type*} [CommRing R]

/-- `A(T) = Σ_{n≤d} c_n(ρ) Tⁿ`. -/
def zf_Apol (d : ℕ) (ρ : R) : R[X] := ∑ n ∈ range (d + 1), C (zf_cR ρ n) * X ^ n

/-- `B(T) = Σ_{n≤d} c_n(ρ′) T^{d−n}` (`ρ′ = ρ⁻¹`). -/
def zf_Bpol (d : ℕ) (ρ' : R) : R[X] := ∑ n ∈ range (d + 1), C (zf_cR ρ' n) * X ^ (d - n)

lemma zf_Apol_map {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (ρ : R) :
    (zf_Apol d ρ).map f = zf_Apol d (f ρ) := by
  rw [zf_Apol, zf_Apol, Polynomial.map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, zf_cR_map]

lemma zf_Bpol_map {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (ρ : R) :
    (zf_Bpol d ρ).map f = zf_Bpol d (f ρ) := by
  rw [zf_Bpol, zf_Bpol, Polynomial.map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, zf_cR_map]

lemma zf_Bpol_split (d : ℕ) (ρ : R) :
    zf_Bpol d ρ = X ^ d + ∑ n ∈ range d, C (zf_cR ρ (n + 1)) * X ^ (d - (n + 1)) := by
  rw [zf_Bpol, sum_range_succ']
  simp [zf_cR, add_comm]

lemma zf_Bpol_rest_deg (d : ℕ) (ρ : R) :
    (∑ n ∈ range d, C (zf_cR ρ (n + 1)) * X ^ (d - (n + 1))).degree < (d : WithBot ℕ) := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun n hn ↦ ?_
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  have := mem_range.1 hn
  exact_mod_cast (by omega : d - (n + 1) < d)

lemma zf_Bpol_monic [Nontrivial R] (d : ℕ) (ρ : R) : (zf_Bpol d ρ).Monic := by
  rw [zf_Bpol_split]; exact monic_X_pow_add (zf_Bpol_rest_deg d ρ)

lemma zf_Bpol_natDegree [Nontrivial R] (d : ℕ) (ρ : R) : (zf_Bpol d ρ).natDegree = d := by
  rw [zf_Bpol_split, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact zf_Bpol_rest_deg d ρ

lemma zf_Apol_natDegree (d : ℕ) (ρ : R) : (zf_Apol d ρ).natDegree ≤ d := by
  rw [zf_Apol]
  refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hn; omega)

/-- `R(Y) = Res_T(A(T; Y), B(T; Y^{r−1}))` in `ℤ[Y]`, degrees `(d, d)`, `d = (r − 1)/2`. -/
def zf_Rgen (r : ℕ) : ℤ[X] :=
  resultant (zf_Apol ((r - 1) / 2) (X : ℤ[X])) (zf_Bpol ((r - 1) / 2) ((X : ℤ[X]) ^ (r - 1)))
    ((r - 1) / 2) ((r - 1) / 2)

/-- `N_r = Res_Y(Φ_r(Y), R(Y)) = Norm_{ℚ(ρ)/ℚ} R_r`. -/
def zf_N (r : ℕ) : ℤ := resultant (cyclotomic r ℤ) (zf_Rgen r)

/-- `N₁ = 1`. -/
lemma zf_N_one : zf_N 1 = 1 := by
  have hA : zf_Apol 0 (X : ℤ[X]) = C 1 := by simp [zf_Apol, zf_cR]
  have hR : zf_Rgen 1 = 1 := by
    rw [zf_Rgen, show (1 - 1) / 2 = 0 by rfl, hA, resultant_C_zero_left, pow_zero]
  rw [zf_N, hR, ← C_1]
  conv_lhs => rw [natDegree_C]
  rw [resultant_C_zero_right, one_pow]

lemma zf_Rgen_eval (r : ℕ) (μ : ℂ) :
    aeval μ (zf_Rgen r) = resultant (zf_Apol ((r - 1) / 2) μ)
      (zf_Bpol ((r - 1) / 2) (μ ^ (r - 1))) ((r - 1) / 2) ((r - 1) / 2) := by
  have := resultant_map_map (zf_Apol ((r - 1) / 2) (X : ℤ[X]))
    (zf_Bpol ((r - 1) / 2) ((X : ℤ[X]) ^ (r - 1))) ((r - 1) / 2) ((r - 1) / 2)
    (eval₂RingHom (Int.castRingHom ℂ) μ)
  rw [zf_Apol_map, zf_Bpol_map, coe_eval₂RingHom, eval₂_X, eval₂_X_pow] at this
  rw [aeval_def, algebraMap_int_eq, zf_Rgen]
  exact this.symm

lemma zf_N_eq {r : ℕ} (hr : 0 < r) :
    ((zf_N r : ℤ) : ℂ) = ∏ μ ∈ primitiveRoots r ℂ, aeval μ (zf_Rgen r) := by
  have hζ := Complex.isPrimitiveRoot_exp r hr.ne'
  have e1 := resultant_map_map (cyclotomic r ℤ) (zf_Rgen r) (cyclotomic r ℤ).natDegree
    (zf_Rgen r).natDegree (Int.castRingHom ℂ)
  have hdeg : (cyclotomic r ℤ).natDegree =
      (∏ μ ∈ primitiveRoots r ℂ, (X - C μ)).natDegree := by
    rw [← cyclotomic_eq_prod_X_sub_primitiveRoots hζ, natDegree_cyclotomic, natDegree_cyclotomic]
  rw [zf_N, ← eq_intCast (Int.castRingHom ℂ), ← e1, map_cyclotomic,
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ, hdeg,
    resultant_prod_left _ _ _ _ (by simp) natDegree_map_le]
  refine prod_congr rfl fun μ _ ↦ ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le, eval_map,
    aeval_def, algebraMap_int_eq]

end Resultant

section Thm293

/-- `Res(f, Π(X − β)) = Π (−1)^m f(β)`. -/
lemma zf_res_prod (f : ℂ[X]) (m : ℕ) (hf : f.natDegree ≤ m) (s : Multiset ℂ) :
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

/-- `p = p_r p_ℓ` with `p_r` of order `r` and `p_ℓ^{ℓ^a} = 1`. -/
lemma zf_decomp {ℓ a r : ℕ} (hℓ : ℓ.Prime) (ha : 0 < a) (hr : ¬ ℓ ∣ r) (hr0 : 0 < r) {p : ℂ}
    (hp : IsPrimitiveRoot p (ℓ ^ a * r)) :
    ∃ pr pl : ℂ, IsPrimitiveRoot pr r ∧ pl ^ ℓ ^ a = 1 ∧ p = pr * pl := by
  set L := ℓ ^ a with hL
  have hL1 : 1 < L := Nat.one_lt_pow ha.ne' hℓ.one_lt
  have hcop : L.Coprime r := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hr)
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop hr0.ne'
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop.symm (by omega)
  have hpL : IsPrimitiveRoot (p ^ L) r := hp.pow (by positivity) rfl
  have hucop : u.Coprime r := by
    have : (L * u).Coprime r := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hu, ← Nat.gcd_rec, Nat.gcd_comm]
      simp
    exact Nat.Coprime.coprime_mul_left this
  refine ⟨(p ^ L) ^ u, (p ^ r) ^ v, hpL.pow_of_coprime u hucop, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, show r * (v * L) = L * r * v by ring, pow_mul, hp.pow_eq_one,
      one_pow]
  · have hmod : L * u + r * v ≡ 1 [MOD L * r] := by
      refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩
      · change (L * u + r * v) % L = 1 % L
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, hv]
      · change (L * u + r * v) % r = 1 % r
        rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, hu]
    have hk : ∀ k, p ^ k = p ^ (k % (L * r)) := fun k ↦ by
      conv_lhs => rw [← Nat.div_add_mod k (L * r), pow_add, pow_mul, hp.pow_eq_one, one_pow,
        one_mul]
    rw [← pow_mul, ← pow_mul, ← pow_add, hk, hmod, ← hk, pow_one]

lemma zf_W_int {h : ℕ} {q T : ℂ} (hq : IsIntegral ℤ q) (hT : IsIntegral ℤ T) :
    IsIntegral ℤ (zf_W h q T) :=
  IsIntegral.sum _ fun n _ ↦ (zf_c_int hq n).mul (hT.pow n)

lemma zf_Apol_eval (r : ℕ) (ρ T : ℂ) : (zf_Apol ((r - 1) / 2) ρ).eval T = zf_W r ρ T := by
  simp [zf_Apol, zf_W, eval_finsetSum, zf_cR_eq]

lemma zf_aeval_int (q : ℤ[X]) {μ : ℂ} (hμ : IsIntegral ℤ μ) : IsIntegral ℤ (aeval μ q) := by
  rw [aeval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ ↦ by
    rw [zsmul_eq_mul]; exact (isIntegral_algebraMap (x := q.coeff i)).mul (hμ.pow i)

variable {𝔓 : Ideal (integralClosure ℤ ℂ)} [𝔓.IsPrime]

omit [𝔓.IsPrime] in
/-- `𝒲_{[h]}(T; q) ≡ 𝒲_{[r]}(T; q_r)` from (ii), (iii) of Lemma P354. -/
lemma zf_red {h r : ℕ} (hle : (r - 1) / 2 ≤ (h - 1) / 2) {q qr T : ℂ} (hT : IsIntegral ℤ T)
    (h2 : ∀ n, (r - 1) / 2 < n → zf_inP 𝔓 (zf_c q n))
    (h3 : ∀ n, zf_inP 𝔓 (zf_c q n - zf_c qr n)) : zf_inP 𝔓 (zf_W h q T - zf_W r qr T) := by
  rw [zf_W, zf_W, ← sum_range_add_sum_Ico _ (by omega : (r - 1) / 2 + 1 ≤ (h - 1) / 2 + 1)]
  have e : ∑ n ∈ range ((r - 1) / 2 + 1), zf_c q n * T ^ n +
      ∑ n ∈ Ico ((r - 1) / 2 + 1) ((h - 1) / 2 + 1), zf_c q n * T ^ n -
      ∑ n ∈ range ((r - 1) / 2 + 1), zf_c qr n * T ^ n =
      ∑ n ∈ range ((r - 1) / 2 + 1), T ^ n * (zf_c q n - zf_c qr n) +
      ∑ n ∈ Ico ((r - 1) / 2 + 1) ((h - 1) / 2 + 1), T ^ n * zf_c q n := by
    rw [add_sub_right_comm, ← sum_sub_distrib]
    congr 1 <;> refine sum_congr rfl fun n _ ↦ by ring
  rw [e]
  exact zf_inP_add (zf_inP_sum _ fun n _ ↦ zf_inP_mul_left (hT.pow n) (h3 n))
    (zf_inP_sum _ fun n hn ↦ zf_inP_mul_left (hT.pow n) (h2 n (by
      have := (mem_Ico.1 hn).1; omega)))

/-- The pair `T, T′ = 1/T` of zeros of `𝒲_{[h]}(·; p)`, `𝒲_{[h]}(·; p⁻¹)` does not exist when
`ℓ ∤ N_r`. -/
lemma zf_thm293_pair {h ℓ a r : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (hℓ : ℓ.Prime) (ha : 0 < a)
    (hh : h = ℓ ^ a * r) (hr : ¬ ℓ ∣ r) (hN : ¬ (ℓ : ℤ) ∣ zf_N r) {p : ℂ}
    (hp : IsPrimitiveRoot p h) {T T' : ℂ} (hT : zf_W h p T = 0) (hT' : zf_W h p⁻¹ T' = 0)
    (hTT : T * T' = 1) : False := by
  have hrodd : Odd r := (Nat.odd_mul.1 (hh ▸ hodd : Odd (ℓ ^ a * r))).2
  have hr0 := hrodd.pos
  set d := (r - 1) / 2 with hd
  obtain ⟨pr, pl, hpr, hpl, hpe⟩ := zf_decomp hℓ ha hr hr0 (hh ▸ hp)
  obtain ⟨𝔓, h𝔓, hℓP⟩ := zf_exists_P hℓ
  have hpri : IsIntegral ℤ pr := zf_root_int hr0 hpr.pow_eq_one
  have hpri' : IsIntegral ℤ pr⁻¹ := zf_root_int hr0 hpr.inv.pow_eq_one
  have hpi : IsIntegral ℤ p⁻¹ := hp.inv.isIntegral (by omega)
  have hTe : T = T'⁻¹ := eq_inv_of_mul_eq_one_left hTT
  have hTi : IsIntegral ℤ T := hTe ▸ (zf_inv_int hpi h3 hT').2
  have hT'e : T' = T⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hTT)
  have hT'i : IsIntegral ℤ T' := hT'e ▸ (zf_inv_int (hp.isIntegral (by omega)) h3 hT).2
  have hle : d ≤ (h - 1) / 2 := by
    have : r ≤ h := hh ▸ Nat.le_mul_of_pos_left r (pow_pos hℓ.pos a)
    omega
  obtain ⟨-, P2, P3⟩ := lemmaP354 hℓ hodd hh hr hpr hpl hpe hℓP
  obtain ⟨-, Q2, Q3⟩ := lemmaP354 hℓ hodd hh hr hpr.inv (p := p⁻¹) (pl := pl⁻¹)
    (by rw [inv_pow, hpl, inv_one]) (by rw [hpe, mul_inv]) hℓP
  -- `A_r(T) ∈ 𝔓` and `B_r(T) ∈ 𝔓`
  have hA : zf_inP 𝔓 (zf_W r pr T) := by
    have := zf_inP_neg (zf_red hle hTi P2 P3)
    rwa [hT, zero_sub, neg_neg] at this
  have hW' : zf_inP 𝔓 (zf_W r pr⁻¹ T') := by
    have := zf_inP_neg (zf_red hle hT'i Q2 Q3)
    rwa [hT', zero_sub, neg_neg] at this
  set B := zf_Bpol d (pr ^ (r - 1)) with hBdef
  have hinv : pr ^ (r - 1) = pr⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← pow_succ, Nat.sub_add_cancel hr0, hpr.pow_eq_one])
  have hBT : B.eval T = T ^ d * zf_W r pr⁻¹ T' := by
    rw [hBdef, zf_Bpol, zf_W, eval_finsetSum, mul_sum, hinv]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn := mem_range.1 hn
    simp only [eval_mul, eval_C, eval_pow, eval_X, zf_cR_eq]
    have hpow : (T * T') ^ n = 1 := by rw [hTT, one_pow]
    rw [show d = d - n + n by omega, pow_add, Nat.add_sub_cancel]
    linear_combination (-(zf_c pr⁻¹ n * T ^ (d - n))) * hpow
  have hB : zf_inP 𝔓 (B.eval T) := hBT ▸ zf_inP_mul_left (hTi.pow d) hW'
  -- factor `B` over its roots, which are algebraic integers
  have hBm : B.Monic := zf_Bpol_monic d _
  have hBd : B.natDegree = d := zf_Bpol_natDegree d _
  have hcard : Multiset.card B.roots = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hBd]
  have hsplit : (B.roots.map fun β ↦ X - C β).prod = B :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hBm (by rw [hcard, hBd])
  have hroot : ∀ β ∈ B.roots, IsIntegral ℤ β := fun β hβ ↦ by
    have hd0 : d ≠ 0 := by
      rintro h0; rw [h0] at hcard; rw [Multiset.card_eq_zero.1 hcard] at hβ; simp at hβ
    have hev : B.eval β = 0 := (mem_roots hBm.ne_zero).1 hβ
    rw [hBdef, zf_Bpol_split, eval_add, eval_pow, eval_X, eval_finsetSum,
      ← sum_range_reflect] at hev
    refine zf_int_root hd0 (fun i ↦ zf_c pr⁻¹ (d - i)) (fun i ↦ zf_c_int hpri' _) ?_
    rw [← hev]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hi := mem_range.1 hi
    simp only [eval_mul, eval_C, eval_pow, eval_X, zf_cR_eq, hinv]
    rw [show d - 1 - i + 1 = d - i by omega, show d - (d - i) = i by omega]
  have hBprod : B.eval T = (B.roots.map fun β ↦ T - β).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  obtain ⟨β, hβ, hTβ⟩ := zf_inP_prod_exists B.roots (fun β ↦ T - β)
    (fun β hβ ↦ hTi.sub (hroot β hβ)) (hBprod ▸ hB)
  have hβi := hroot β hβ
  -- `A_r(β) ∈ 𝔓`
  have hAβ : zf_inP 𝔓 (zf_W r pr β) := by
    have hdiff : zf_inP 𝔓 (zf_W r pr T - zf_W r pr β) := by
      rw [zf_W, zf_W, ← sum_sub_distrib]
      refine zf_inP_sum _ fun n _ ↦ ?_
      rw [← mul_sub, ← Commute.geom_sum₂_mul (Commute.all T β)]
      exact zf_inP_mul_left (zf_c_int hpri n) (zf_inP_mul_left
        (IsIntegral.sum _ fun i _ ↦ (hTi.pow _).mul (hβi.pow _)) hTβ)
    have := zf_inP_sub hA hdiff
    rwa [sub_sub_cancel] at this
  -- `R_r ∈ 𝔓`, then `N_r ∈ 𝔓`
  have hR : zf_inP 𝔓 (aeval pr (zf_Rgen r)) := by
    rw [zf_Rgen_eval, ← hd, ← hBdef]
    have e := zf_res_prod (zf_Apol d pr) d (zf_Apol_natDegree d pr) B.roots
    rw [hsplit, hcard] at e
    rw [e]
    refine zf_inP_prod B.roots _ hβ ?_ fun b hb ↦ ?_
    · rw [hd, zf_Apol_eval]
      exact zf_inP_mul_left (isIntegral_one.neg.pow _) hAβ
    · rw [hd, zf_Apol_eval]
      exact (isIntegral_one.neg.pow _).mul (zf_W_int hpri (hroot b hb))
  have hNP : zf_inP 𝔓 ((zf_N r : ℤ) : ℂ) := by
    rw [zf_N_eq hr0]
    exact zf_inP_prod_fin _ (fun μ ↦ aeval μ (zf_Rgen r))
      ((mem_primitiveRoots hr0).2 hpr) hR fun μ hμ ↦ zf_aeval_int _
        (zf_root_int hr0 ((mem_primitiveRoots hr0).1 hμ).pow_eq_one)
  exact zf_inP_int_not hℓ hℓP hN hNP


/-- **Theorem 293** (v261). Let `h ≥ 3` be odd, `ℓ` a prime with `h = ℓ^a r`, `a ≥ 1`, `ℓ ∤ r`,
and `ℓ ∤ N_r`. Then for every primitive `h`-th root of unity `p` there is no pair `T, T′` with
`𝒲_{[h]}(T; p) = 0`, `𝒲_{[h]}(T′; p⁻¹) = 0` and `T T′ = 1`. In particular `𝒲_{[h]}(T; p) ≠ 0`
for `|T| = 1`.

Scope: `𝒲_{[h]}(T; p) = Σ_{n ≤ (h−1)/2} c_n(p) Tⁿ` is `zf_W h p T`. `d = (r − 1)/2`,
`A_r(T) = Σ_{n≤d} c_n(ρ) Tⁿ` (`zf_Apol`), `B_r(T) = T^d 𝒲_{[r]}(1/T; ρ⁻¹)` (`zf_Bpol`, monic
of degree `d`). `R_r = Res_T(A_r, B_r)` with the degrees `(d, d)`, formed once in `ℤ[Y]` with
`ρ = Y`, `ρ⁻¹ = Y^{r−1}` (`zf_Rgen`), and `N_r = Res_Y(Φ_r(Y), R_r(Y)) ∈ ℤ` (`zf_N`); `zf_N_eq`
shows `N_r = Π_μ R_r(μ)` over all primitive `r`-th roots `μ`, which is `Norm_{ℚ(ρ)/ℚ} R_r`;
`N₁ = 1` is `zf_N_one`.
`ℤ̄ = integralClosure ℤ ℂ`. The proof is the addendum's: `T` and `T′` are algebraic integers, a
prime `𝔓 ∋ ℓ` of `ℤ̄` exists, Lemma P354 (`lemmaP354`) reduces both equations to `A_r(T) ≡ 0`,
`B_r(T) ≡ 0`, `B_r = Π(X − β)` over algebraic integers `β`, `T ≡ β` for one of them, so
`A_r(β) ≡ 0`, `R_r = Π (−1)^d A_r(β) ∈ 𝔓` and `N_r ∈ 𝔓 ∩ ℤ = ℓℤ`.

[formalises: v261 Theorem 293] -/
theorem theorem293 {h ℓ a r : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (hℓ : ℓ.Prime) (ha : 0 < a)
    (hh : h = ℓ ^ a * r) (hr : ¬ ℓ ∣ r) (hN : ¬ (ℓ : ℤ) ∣ zf_N r) {p : ℂ}
    (hp : IsPrimitiveRoot p h) :
    (¬ ∃ T T' : ℂ, zf_W h p T = 0 ∧ zf_W h p⁻¹ T' = 0 ∧ T * T' = 1) ∧
    ∀ T : ℂ, ‖T‖ = 1 → zf_W h p T ≠ 0 := by
  refine ⟨fun ⟨T, T', hT, hT', hTT⟩ ↦ zf_thm293_pair hodd h3 hℓ ha hh hr hN hp hT hT' hTT,
    fun T hTn hT ↦ ?_⟩
  have hT0 : T ≠ 0 := fun e ↦ by rw [e, norm_zero] at hTn; exact zero_ne_one hTn
  exact zf_thm293_pair hodd h3 hℓ ha hh hr hN hp hT
    (zf_W_conj (hp.norm'_eq_one (by omega)) hTn hT) (mul_inv_cancel₀ hT0)

end Thm293

end MockTheta.Z2
