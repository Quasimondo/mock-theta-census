module

public import MockTheta.Theorem141c
import Mathlib.Tactic

/-!
# v145 Lemma P119 (b): the finitized characters are polynomials over `ℤ`, with a degree bound

`X_L(r, s) ∈ ℤ[Q]` for `1 ≤ r, s ≤ k`, and `deg X_L(r, s) ≤ (L² − (r − s)²)/4` for every `r` and
`1 ≤ s ≤ k`. Both are read off term by term from the window sum `Xq`.
-/

open Finset
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `ℤ[Q] → K((s))`, `Q ↦ s²`. -/
noncomputable def kf_φQ : Polynomial ℤ →+* K⸨X⸩ := Polynomial.eval₂RingHom (Int.castRingHom _) Qt

lemma kf_φQ_X : kf_φQ (K := K) Polynomial.X = Qt := by simp [kf_φQ]

/-- `f` is a polynomial in `Q` with integer coefficients. -/
def kf_IsPol (f : K⸨X⸩) : Prop := ∃ p : Polynomial ℤ, f = kf_φQ p

/-- `f = Q^{−N}·P(Q)` with `P ∈ ℤ[Q]` whose exponents `e` satisfy `4(e − N) ≤ D4`: a Laurent
polynomial in `Q` over `ℤ` of degree at most `D4/4`. -/
def kf_LB (D4 : ℤ) (f : K⸨X⸩) : Prop :=
  ∃ N : ℕ, ∃ P : Polynomial ℤ, f = Qt ^ (-(N : ℤ)) * kf_φQ P ∧
    ∀ e ∈ P.support, 4 * ((e : ℤ) - N) ≤ D4

lemma kf_mem_supp_X_pow_mul {M e : ℕ} {P : Polynomial ℤ} (h : e ∈ (Polynomial.X ^ M * P).support) :
    M ≤ e ∧ e - M ∈ P.support := by
  rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at h
  split_ifs at h with hM
  · exact ⟨hM, Polynomial.mem_support_iff.2 h⟩
  · exact absurd rfl h

lemma kf_LB_shift {D4 : ℤ} {f : K⸨X⸩} {N : ℕ} {P : Polynomial ℤ}
    (hP : f = Qt ^ (-(N : ℤ)) * kf_φQ P) (hb : ∀ e ∈ P.support, 4 * ((e : ℤ) - N) ≤ D4) (M : ℕ) :
    ∃ P' : Polynomial ℤ, f = Qt ^ (-((N + M : ℕ) : ℤ)) * kf_φQ P' ∧
      ∀ e ∈ P'.support, 4 * ((e : ℤ) - (N + M : ℕ)) ≤ D4 := by
  refine ⟨Polynomial.X ^ M * P, ?_, fun e he ↦ ?_⟩
  · rw [hP, map_mul, map_pow, kf_φQ_X, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ Qt_ne_zero]
    congr 2; push_cast; ring
  · obtain ⟨h1, h2⟩ := kf_mem_supp_X_pow_mul he
    have := hb _ h2
    push_cast [h1] at this ⊢
    linarith

lemma kf_LB_add {D4 : ℤ} {f g : K⸨X⸩} (hf : kf_LB D4 f) (hg : kf_LB D4 g) :
    kf_LB D4 (f + g) := by
  obtain ⟨N, P0, hP0, hb0⟩ := hf
  obtain ⟨M, R0, hR0, hc0⟩ := hg
  obtain ⟨P, hP, hbP⟩ := kf_LB_shift hP0 hb0 M
  obtain ⟨R, hR, hbR⟩ := kf_LB_shift hR0 hc0 N
  rw [add_comm M N] at hR hbR
  refine ⟨_, P + R, by rw [hP, hR, map_add, mul_add], fun e he ↦ ?_⟩
  rcases Finset.mem_union.1 (Polynomial.support_add he) with h | h
  · exact hbP e h
  · exact hbR e h

lemma kf_LB_neg {D4 : ℤ} {f : K⸨X⸩} (hf : kf_LB D4 f) : kf_LB D4 (-f) := by
  obtain ⟨N, P, hP, hb⟩ := hf
  exact ⟨N, -P, by rw [hP, map_neg, mul_neg], fun e he ↦ hb e (by simpa using he)⟩

lemma kf_LB_sub {D4 : ℤ} {f g : K⸨X⸩} (hf : kf_LB D4 f) (hg : kf_LB D4 g) :
    kf_LB D4 (f - g) := by
  rw [sub_eq_add_neg]; exact kf_LB_add hf (kf_LB_neg hg)

lemma kf_LB_zero (D4 : ℤ) : kf_LB D4 (0 : K⸨X⸩) := ⟨0, 0, by simp, by simp⟩

lemma kf_LB_mono {D4 D4' : ℤ} (h : D4 ≤ D4') {f : K⸨X⸩} (hf : kf_LB D4 f) : kf_LB D4' f := by
  obtain ⟨N, P, hP, hb⟩ := hf
  exact ⟨N, P, hP, fun e he ↦ (hb e he).trans h⟩

lemma kf_LB_Qt_mul {D4 : ℤ} {f : K⸨X⸩} (hf : kf_LB D4 f) (a : ℤ) :
    kf_LB (D4 + 4 * a) (Qt ^ a * f) := by
  obtain ⟨N, P, hP, hb⟩ := hf
  refine ⟨N + a.natAbs, Polynomial.X ^ (a + a.natAbs).toNat * P, ?_, fun e he ↦ ?_⟩
  · have ht : (((a + a.natAbs).toNat : ℕ) : ℤ) = a + a.natAbs := Int.toNat_of_nonneg (by omega)
    rw [hP, map_mul, map_pow, kf_φQ_X, ← zpow_natCast, ← mul_assoc, ← mul_assoc,
      ← zpow_add₀ Qt_ne_zero, ← zpow_add₀ Qt_ne_zero, ht]
    congr 2; push_cast; ring
  · obtain ⟨h1, h2⟩ := kf_mem_supp_X_pow_mul he
    have := hb _ h2
    have ht : (((a + a.natAbs).toNat : ℕ) : ℤ) = a + a.natAbs := Int.toNat_of_nonneg (by omega)
    rw [Nat.cast_sub h1, ht] at this
    push_cast at this ⊢
    linarith

lemma kf_LB_sum {ι : Type*} (s : Finset ι) (D4 : ℤ) (f : ι → K⸨X⸩)
    (h : ∀ i ∈ s, kf_LB D4 (f i)) : kf_LB D4 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kf_LB_zero D4
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact kf_LB_add (h a (mem_insert_self _ _)) (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- `[L; (L + t)/2]` at `Q`: a polynomial over `ℤ` of degree `(L² − t²)/4`. -/
lemma kf_LB_gbq (L : ℕ) (t : ℤ) :
    kf_LB ((L : ℤ) ^ 2 - t ^ 2) (gbq (Qt : K⸨X⸩) L t) ∧ kf_IsPol (gbq (Qt : K⸨X⸩) L t) := by
  have hm : gbq (Qt : K⸨X⸩) L t = kf_φQ (gbq Polynomial.X L t) := by
    rw [map_gbq, kf_φQ_X]
  refine ⟨⟨0, gbq Polynomial.X L t, by rw [hm]; simp, fun e he ↦ ?_⟩, ⟨_, hm⟩⟩
  rw [gbq] at he
  split_ifs at he with hc
  · have hd := Polynomial.le_natDegree_of_mem_supp e he
    rw [natDegree_qChoose] at hd
    obtain ⟨h1, h2⟩ := hc
    rw [abs_le] at h2
    set a := ((L + t) / 2).toNat with ha
    have ha' : 2 * (a : ℤ) = L + t := by rw [ha]; omega
    have hle : a ≤ L := by omega
    have : (e : ℤ) ≤ a * ((L : ℤ) - a) := by zify [hle] at hd; exact hd
    push_cast
    nlinarith
  · simp at he

lemma kf_IsPol_mul {f g : K⸨X⸩} (hf : kf_IsPol f) (hg : kf_IsPol g) : kf_IsPol (f * g) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact ⟨p * q, (map_mul _ _ _).symm⟩

lemma kf_IsPol_sub {f g : K⸨X⸩} (hf : kf_IsPol f) (hg : kf_IsPol g) : kf_IsPol (f - g) := by
  obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg; exact ⟨p - q, (map_sub _ _ _).symm⟩

lemma kf_IsPol_Qt (a : ℤ) (ha : 0 ≤ a) : kf_IsPol (Qt ^ a : K⸨X⸩) :=
  ⟨Polynomial.X ^ a.toNat, by rw [map_pow, kf_φQ_X, ← zpow_natCast, Int.toNat_of_nonneg ha]⟩

lemma kf_IsPol_sum {ι : Type*} (s : Finset ι) (f : ι → K⸨X⸩) (h : ∀ i ∈ s, kf_IsPol (f i)) :
    kf_IsPol (∑ i ∈ s, f i) :=
  by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨p, hp⟩ := h a (mem_insert_self _ _)
    obtain ⟨q, hq⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    exact ⟨p + q, by rw [sum_insert ha, hp, hq, map_add]⟩

lemma kf_ineq (k ρ j : ℤ) (h1 : 1 ≤ ρ) (h2 : ρ ≤ k) :
    ρ * j ≤ (k + 1) * j ^ 2 ∧ -(ρ * j) ≤ (k + 1) * j ^ 2 := by
  have hk : (0 : ℤ) ≤ k + 1 := by linarith
  have hq : 0 ≤ (k + 1) * j ^ 2 := by positivity
  rcases lt_trichotomy j 0 with h | rfl | h
  · have a : (k + 1) * (-j) ≤ (k + 1) * j ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hk
    have b : ρ * (-j) ≤ (k + 1) * (-j) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    constructor <;> nlinarith
  · simp
  · have a : (k + 1) * j ≤ (k + 1) * j ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hk
    have b : ρ * j ≤ (k + 1) * j := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    constructor <;> nlinarith

lemma kf_e_nonneg (k r ρ j : ℤ) (hk : 0 ≤ k) (hr1 : 1 ≤ r) (hr : r ≤ k) (h1 : 1 ≤ ρ)
    (h2 : ρ ≤ k) :
    0 ≤ j * (k * (k + 1) * j + (k + 1) * r - k * ρ) ∧ 0 ≤ (k * j + r) * ((k + 1) * j + ρ) := by
  rcases lt_trichotomy j 0 with h | rfl | h
  · have a1 : k * j + r ≤ 0 := by nlinarith
    have a2 : (k + 1) * j + ρ ≤ -1 := by nlinarith
    constructor
    · have : k * (k + 1) * j + (k + 1) * r - k * ρ ≤ 0 := by nlinarith
      nlinarith
    · nlinarith
  · constructor <;> nlinarith
  · have a1 : 0 ≤ k * j + r := by nlinarith
    have a2 : 0 ≤ (k + 1) * j + ρ := by nlinarith
    constructor
    · have c1 : k * (k + 1) * 1 ≤ k * (k + 1) * j :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have c2 : k * ρ ≤ k * k := mul_le_mul_of_nonneg_left h2 hk
      have : 0 ≤ k * (k + 1) * j + (k + 1) * r - k * ρ := by nlinarith
      nlinarith
    · nlinarith

/-- **Lemma P119 (b)** (v145): for `1 ≤ r ≤ k` and `1 ≤ s ≤ k`, `X_L(r, s) ∈ ℤ[Q]`; for every
integer `r` and `1 ≤ s ≤ k`, `deg X_L(r, s) ≤ (L² − (r − s)²)/4`.

Scope: in `K((s))`, `Q = s²` (`Qt`), `K` any field; `X_L(r, s)` is `Xq k L r s` (the window sum
over `|j| ≤ L + |r| + |s|`, the other terms vanish); "`∈ ℤ[Q]`" is: the image of a polynomial
over `ℤ` under `Q ↦ s²` (`kf_φQ`); the degree bound is stated for every `L` and every `k` as:
`X_L(r, s) = Q^{−N}·P(Q)` with `P ∈ ℤ[Q]` all of whose exponents `e` have
`4(e − N) ≤ L² − (r − s)²` (`kf_LB`).

[formalises: v145 Lemma P119 (b)] -/
theorem lemmaP119_b (k L : ℕ) :
    (∀ r ρ : ℤ, 1 ≤ r → r ≤ k → 1 ≤ ρ → ρ ≤ k → kf_IsPol (Xq (K := K) k L r ρ)) ∧
    ∀ r ρ : ℤ, 1 ≤ ρ → ρ ≤ k → kf_LB ((L : ℤ) ^ 2 - (r - ρ) ^ 2) (Xq (K := K) k L r ρ) := by
  refine ⟨fun r ρ hr1 hr h1 h2 ↦ ?_, fun r ρ h1 h2 ↦ ?_⟩
  · refine kf_IsPol_sum _ _ fun j _ ↦ ?_
    obtain ⟨e1, e2⟩ := kf_e_nonneg (k : ℤ) r ρ j (by positivity) hr1 hr h1 h2
    exact kf_IsPol_sub (kf_IsPol_mul (kf_IsPol_Qt _ e1) (kf_LB_gbq (K := K) L _).2)
      (kf_IsPol_mul (kf_IsPol_Qt _ e2) (kf_LB_gbq (K := K) L _).2)
  · refine kf_LB_sum _ _ _ fun j _ ↦ ?_
    obtain ⟨i1, i2⟩ := kf_ineq (k : ℤ) ρ j h1 h2
    rw [xT]
    refine kf_LB_sub (kf_LB_mono ?_ (kf_LB_Qt_mul (kf_LB_gbq (K := K) L _).1 _))
      (kf_LB_mono ?_ (kf_LB_Qt_mul (kf_LB_gbq (K := K) L _).1 _))
    · nlinarith
    · nlinarith

end MockTheta.V152
