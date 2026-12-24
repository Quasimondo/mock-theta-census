module

public import MockTheta.N25LSum
public import MockTheta.N25T246
import Mathlib.Tactic

/-!
# The local factors of `S_χ(D)` and of the ideal count `r(D)` of `ℤ[√15]`

`docs/addendum-v235.md` §4, proof of Lemma P313 (d). For a prime `p ∤ 30` and `e ≥ 0`
(`n25_l_loc_χ`, `n25_l_loc_one`):

* `p ≡ 1, 11, 49, 59 (mod 60)` (split, principal): `r(p^e) = e + 1`, `S_χ(p^e) = (e + 1)χ(𝔭)^e`;
* `p ≡ ±7, ±17 (mod 60)` (split, not principal; `χ(𝔭̄) = −χ(𝔭)`): `r(p^e) = e + 1`,
  `S_χ(p^e) = 0` for odd `e` and `S_χ(p^{2k}) = χ(𝔭²)^k`;
* `χ₆₀(p) = −1` (inert): `r(p^e) = S_χ(p^e) = 0` for odd `e`, `r(p^{2k}) = 1`,
  `S_χ(p^{2k}) = χ₀(p)^k`.

So `S_χ(p^e) = n(p, e)·u` with `n(p, e) = e + 1` for principal split `p` and `n(p, e) = [e even]`
otherwise (`n25_lnloc`), `u` a fourth root of unity of `ℤ[i]`, and `r(p^e) = e + 1` (split) or
`[e even]` (inert) (`n25_lrloc`). With the Euler products (`n25_l_shape`):
`r(D) = NR(D) = ∏ r(p^e)`, `S_χ(D) = NS(D)·u`, `NS(D) = ∏ n(p, e)`. Writing `P(D) = ∏ (v_p(D) + 1)`
over the primes with odd exponent in `D` (`n25_lPO`):

* `n25_l_NR_zero`: an inert prime with odd exponent gives `r(D) = 0`;
* `n25_l_NR_shape`: otherwise `r(D) = P(D)·a` with `a` odd;
* `n25_l_NS_zero`: a prime `≡ ±7, ±17 (mod 60)` with odd exponent gives `S_χ(D) = 0`;
* `n25_l_NS_shape`: if all primes with odd exponent are `≡ 1, 11, 49, 59 (mod 60)`,
  `NS(D) = P(D)·b` with `b` odd.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N25

open QSeries.Arithmetic.SqrtFifteen Ideal Finset

/-- `n(p, e)`: `e + 1` if `p ≡ 1, 11, 49, 59 (mod 60)`, else `1` for even `e` and `0` for odd
`e` (the size of `S_χ(p^e)`). -/
def n25_lnloc (p e : ℕ) : ℕ :=
  if p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59 then e + 1 else if Even e then 1 else 0

/-- `r(p^e)`: `e + 1` if `χ₆₀(p) = 1`, else `1` for even `e` and `0` for odd `e`. -/
def n25_lrloc (p e : ℕ) : ℕ := if chi p = 1 then e + 1 else if Even e then 1 else 0

/-- `NS(D) = ∏_{p^e ‖ D} n(p, e)`. -/
def n25_lNS (D : ℕ) : ℕ := ∏ p ∈ D.primeFactors, n25_lnloc p (D.factorization p)

/-- `NR(D) = ∏_{p^e ‖ D} r(p^e)`. -/
def n25_lNR (D : ℕ) : ℕ := ∏ p ∈ D.primeFactors, n25_lrloc p (D.factorization p)

/-- `P(D) = ∏ (v_p(D) + 1)` over the primes `p` with odd exponent in `D`. -/
def n25_lPO (D : ℕ) : ℕ := ∏ p ∈ n25_kOddPrimes D, (D.factorization p + 1)

lemma n25_l_ne235 {p : ℕ} (hp30 : Nat.Coprime p 30) : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hp30

lemma n25_l_chi_pm {p : ℕ} (hp : p.Prime) (hp30 : Nat.Coprime p 30) :
    chi p = 1 ∨ chi p = -1 := by
  have := Fact.mk hp
  obtain ⟨h2, h3, h5⟩ := n25_l_ne235 hp30
  exact chi_eq_one_or h2 h3 h5

/-- The local factor of `S_χ`. -/
theorem n25_l_loc_χ {p : ℕ} (hp : p.Prime) (hp30 : Nat.Coprime p 30) (e : ℕ) :
    ∃ u : ℂ, n25_lIsU u ∧ n25_lSf n25_lχ (p ^ e) = (n25_lnloc p e : ℂ) * u := by
  have := Fact.mk hp
  obtain ⟨h2, h3, h5⟩ := n25_l_ne235 hp30
  rcases chi_eq_one_or h2 h3 h5 with hc | hc
  · obtain ⟨b, hb, hbb, -⟩ := exists_sq_of_chi hp hc
    have hPn : absNorm (primeAbove b hb) = p := absNorm_primeAbove b hb
    have hPc : Nat.Coprime (absNorm (primeAbove b hb)) 30 := by rw [hPn]; exact hp30
    have hconj := map_conj_primeAbove b hb
    have h60 := (chi_eq_one_iff p).1 hc
    by_cases hpr : p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59
    · obtain ⟨β, hβ⟩ := exists_eq_span (I := primeAbove b hb) (by rw [hPn]; omega)
      have heq : n25_lχ (primeAbove (-b) ((neg_mul_neg b b).trans hb)) =
          n25_lχ (primeAbove b hb) := by
        rw [← hconj]; exact (n25_lχ_conj hPc).1 ⟨β, hβ⟩
      have hu : n25_lIsU (n25_lχ (primeAbove b hb)) := by
        rw [hβ]; exact n25_lχ_isU_span (by rw [← hβ]; exact hPc)
      refine ⟨n25_lχ (primeAbove b hb) ^ e, n25_lIsU_pow hu e, ?_⟩
      rw [n25_l_Sf_pow_eq n25_l_mult_χ hp hp30 b hb hbb heq e, n25_lnloc, ite_eq_left hpr]
      push_cast
      ring
    · have hnp : ¬ ∃ β : ZSqrt15, primeAbove b hb = span {β} := fun ⟨β, hβ⟩ ↦
        ne_span_of_absNorm (I := primeAbove b hb) (by rw [hPn]; omega) β hβ
      have hneg : n25_lχ (primeAbove (-b) ((neg_mul_neg b b).trans hb)) =
          -n25_lχ (primeAbove b hb) := by
        rw [← hconj]; exact (n25_lχ_conj hPc).2 hnp
      have hloc := n25_l_Sf_pow_np n25_l_mult_χ hp hp30 b hb hbb hneg
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
      · obtain ⟨γ, hγ⟩ := exists_mul_eq_span hnp hnp
        have hsq : n25_lχ (primeAbove b hb) ^ 2 = n25_lχ (span {γ}) := by
          rw [← hγ, n25_lχ_mul hPc hPc, sq]
        have hu : n25_lIsU (n25_lχ (primeAbove b hb) ^ 2) := by
          rw [hsq]; exact n25_lχ_isU_span (by rw [← hγ]; exact n25_l_coprime_mul hPc hPc)
        refine ⟨(n25_lχ (primeAbove b hb) ^ 2) ^ k, n25_lIsU_pow hu k, ?_⟩
        rw [(hloc k).1, n25_lnloc, ite_eq_right hpr, ite_eq_left (even_two_mul k)]
        push_cast
        ring
      · refine ⟨1, n25_lIsU_one, ?_⟩
        rw [(hloc k).2, n25_lnloc, ite_eq_right hpr,
          ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
        push_cast
        ring
  · have hns : ∀ b : ZMod p, b * b ≠ 15 := fun b hb ↦ by
      have := (exists_sq_eq_fifteen_iff h2 h3 h5).1 ⟨b, hb⟩
      omega
    have hpr : ¬ (p % 60 = 1 ∨ p % 60 = 11 ∨ p % 60 = 49 ∨ p % 60 = 59) := by
      have := (chi_eq_neg_one_iff p).1 hc
      omega
    have hpc : Nat.Coprime (absNorm (span {(p : ZSqrt15)})) 30 := by
      rw [absNorm_span_natCast]; exact Nat.Coprime.pow_left 2 hp30
    have hloc := n25_l_Sf_pow_inert n25_l_mult_χ hp hp30 hns
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
    · refine ⟨n25_lχ (span {(p : ZSqrt15)}) ^ k, n25_lIsU_pow (n25_lχ_isU_span hpc) k, ?_⟩
      rw [(hloc k).1, n25_lnloc, ite_eq_right hpr, ite_eq_left (even_two_mul k)]
      push_cast
      ring
    · refine ⟨1, n25_lIsU_one, ?_⟩
      rw [(hloc k).2, n25_lnloc, ite_eq_right hpr,
        ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
      push_cast
      ring

/-- The local factor of the ideal count. -/
theorem n25_l_loc_one {p : ℕ} (hp : p.Prime) (hp30 : Nat.Coprime p 30) (e : ℕ) :
    n25_lSf (fun _ ↦ 1) (p ^ e) = (n25_lrloc p e : ℂ) := by
  have := Fact.mk hp
  obtain ⟨h2, h3, h5⟩ := n25_l_ne235 hp30
  rcases chi_eq_one_or h2 h3 h5 with hc | hc
  · obtain ⟨b, hb, hbb, -⟩ := exists_sq_of_chi hp hc
    rw [n25_l_Sf_pow_eq n25_l_mult_one hp hp30 b hb hbb rfl e, n25_lrloc, ite_eq_left hc]
    push_cast
    ring
  · have hns : ∀ b : ZMod p, b * b ≠ 15 := fun b hb ↦ by
      have := (exists_sq_eq_fifteen_iff h2 h3 h5).1 ⟨b, hb⟩
      omega
    have hc1 : chi p ≠ 1 := by rw [hc]; norm_num
    have hloc := n25_l_Sf_pow_inert n25_l_mult_one hp hp30 hns
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
    · rw [(hloc k).1, n25_lrloc, ite_eq_right hc1, ite_eq_left (even_two_mul k)]
      push_cast
      ring
    · rw [(hloc k).2, n25_lrloc, ite_eq_right hc1,
        ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
      push_cast
      ring

lemma n25_l_prod_isU (s : ℕ → ℂ) (n : ℕ → ℕ) (P : Finset ℕ)
    (h : ∀ p ∈ P, ∃ u : ℂ, n25_lIsU u ∧ s p = n p * u) :
    ∃ u : ℂ, n25_lIsU u ∧ ∏ p ∈ P, s p = ((∏ p ∈ P, n p : ℕ) : ℂ) * u := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, n25_lIsU_one, by simp⟩
  | insert a P ha ih =>
    obtain ⟨u, hu, hP⟩ := ih fun p hp ↦ h p (mem_insert_of_mem hp)
    obtain ⟨v, hv, ha'⟩ := h a (mem_insert_self a P)
    refine ⟨v * u, n25_lIsU_mul hv hu, ?_⟩
    rw [prod_insert ha, prod_insert ha, ha', hP]
    push_cast
    ring

lemma n25_l_coprime_of_mem {D p : ℕ} (hD : Nat.Coprime D 30) (hp : p ∈ D.primeFactors) :
    Nat.Coprime p 30 :=
  Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hD

/-- **The Euler products**: `r(D) = NR(D)` and `S_χ(D) = NS(D)·u` with `u` a fourth root of
unity of `ℤ[i]`, for `D` prime to `30`. -/
theorem n25_l_shape {D : ℕ} (hD : Nat.Coprime D 30) :
    rI D = n25_lNR D ∧ ∃ u : ℂ, n25_lIsU u ∧ n25_lSf n25_lχ D = (n25_lNS D : ℂ) * u := by
  constructor
  · have h := n25_l_Sf_prod n25_l_mult_one hD
    rw [n25_l_Sf_one_eq_rI] at h
    have h2 : ∏ p ∈ D.primeFactors, n25_lSf (fun _ ↦ 1) (p ^ D.factorization p) =
        ((n25_lNR D : ℕ) : ℂ) := by
      rw [n25_lNR, Nat.cast_prod]
      exact prod_congr rfl fun p hp ↦
        n25_l_loc_one (Nat.prime_of_mem_primeFactors hp) (n25_l_coprime_of_mem hD hp) _
    exact_mod_cast h.trans h2
  · rw [n25_l_Sf_prod n25_l_mult_χ hD, n25_lNS]
    exact n25_l_prod_isU _ _ _ fun p hp ↦
      n25_l_loc_χ (Nat.prime_of_mem_primeFactors hp) (n25_l_coprime_of_mem hD hp) _

lemma n25_l_odd_prod (P : Finset ℕ) (g : ℕ → ℕ) (h : ∀ p ∈ P, Odd (g p)) :
    Odd (∏ p ∈ P, g p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun p hp ↦ h p (mem_insert_of_mem hp))

lemma n25_l_mem_odd {D p : ℕ} (hp : p ∈ n25_kOddPrimes D) :
    p ∈ D.primeFactors ∧ Odd (D.factorization p) := by
  rw [n25_kOddPrimes, mem_filter] at hp
  exact hp

/-- An inert prime with odd exponent: `r(D) = 0`. -/
lemma n25_l_NR_zero {D : ℕ} (h : ∃ p ∈ n25_kOddPrimes D, chi p = -1) : n25_lNR D = 0 := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨hpD, ho⟩ := n25_l_mem_odd hp
  refine prod_eq_zero hpD ?_
  rw [n25_lrloc, ite_eq_right (by rw [hc]; norm_num), ite_eq_right (Nat.not_even_iff_odd.2 ho)]

/-- A prime `≡ ±7, ±17 (mod 60)` with odd exponent: `NS(D) = 0`. -/
lemma n25_l_NS_zero {D : ℕ} (h : ∃ p ∈ n25_kOddPrimes D, n25_kNP p) : n25_lNS D = 0 := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨hpD, ho⟩ := n25_l_mem_odd hp
  refine prod_eq_zero hpD ?_
  unfold n25_kNP at hc
  rw [n25_lnloc, ite_eq_right (by omega), ite_eq_right (Nat.not_even_iff_odd.2 ho)]

/-- No inert prime with odd exponent: `r(D) = P(D)·a` with `a` odd. -/
lemma n25_l_NR_shape {D : ℕ} (hD : Nat.Coprime D 30)
    (h : ∀ p ∈ n25_kOddPrimes D, chi p ≠ -1) : ∃ a : ℕ, Odd a ∧ n25_lNR D = n25_lPO D * a := by
  refine ⟨∏ p ∈ D.primeFactors.filter (fun p ↦ ¬ Odd (D.factorization p)),
    n25_lrloc p (D.factorization p), n25_l_odd_prod _ _ fun p hp ↦ ?_, ?_⟩
  · rw [mem_filter, Nat.not_odd_iff_even] at hp
    rw [n25_lrloc]
    split_ifs with h1 h2
    · exact hp.2.add_one
    · exact odd_one
    · exact absurd hp.2 h2
  · rw [n25_lNR, ← prod_filter_mul_prod_filter_not D.primeFactors
      (fun p ↦ Odd (D.factorization p))]
    congr 1
    refine prod_congr rfl fun p hp ↦ ?_
    have hc := n25_l_chi_pm (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1)
      (n25_l_coprime_of_mem hD (mem_filter.1 hp).1)
    have hc1 : chi p = 1 := hc.resolve_right (h p hp)
    rw [n25_lrloc, ite_eq_left hc1]

/-- All primes with odd exponent `≡ 1, 11, 49, 59 (mod 60)`: `NS(D) = P(D)·b` with `b` odd. -/
lemma n25_l_NS_shape {D : ℕ} (hD : Nat.Coprime D 30)
    (h : ∀ p ∈ n25_kOddPrimes D, chi p ≠ -1) (h' : ∀ p ∈ n25_kOddPrimes D, ¬ n25_kNP p) :
    ∃ b : ℕ, Odd b ∧ n25_lNS D = n25_lPO D * b := by
  refine ⟨∏ p ∈ D.primeFactors.filter (fun p ↦ ¬ Odd (D.factorization p)),
    n25_lnloc p (D.factorization p), n25_l_odd_prod _ _ fun p hp ↦ ?_, ?_⟩
  · rw [mem_filter, Nat.not_odd_iff_even] at hp
    rw [n25_lnloc]
    split_ifs with h1 h2
    · exact hp.2.add_one
    · exact odd_one
    · exact absurd hp.2 h2
  · rw [n25_lNS, ← prod_filter_mul_prod_filter_not D.primeFactors
      (fun p ↦ Odd (D.factorization p))]
    congr 1
    refine prod_congr rfl fun p hp ↦ ?_
    have hc := n25_l_chi_pm (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1)
      (n25_l_coprime_of_mem hD (mem_filter.1 hp).1)
    have hc1 : chi p = 1 := hc.resolve_right (h p hp)
    have h60 := (chi_eq_one_iff p).1 hc1
    have hnp := h' p hp
    unfold n25_kNP at hnp
    rw [n25_lnloc, ite_eq_left (by omega)]

end MockTheta.N25
