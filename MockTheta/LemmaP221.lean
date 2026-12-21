module

public import MockTheta.Corollary63
import Mathlib.Tactic

/-!
# Lemmas P221 (v202) and P223 (v203): the weights `ψ̃_r` of the second family

`ψ̃₀ = 0`, `ψ̃₁ = 1`, `ψ̃_{r+1}(x) = (x/Q + 1/x)ψ̃_r(x) − (x/Q − Q/x)ψ̃_r(x/Q) − Q⁻¹ψ̃_{r−1}(x)`
(v202). Here `ψ̃_r` is defined by its closed form (Lemma P223 of v203),
`ψ̃_r = Σ_t (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}[r − 1 − t; t]_{Q²}x^{−(r−1−2t)}`, and the recurrence is
proved (`psiW_rec`), as in v203: the coefficients satisfy it by Pascal's rule and the absorption
identities of the Gaussian binomials. The value at `x = 1` (Lemma P221 (ii) of v202) is proved here
in another way than in v202: the coefficients `c_{r,t}` satisfy
`c_{r,t} = (1 + Q^{r−1})c_{r−1,t} − Q^{r−2}c_{r−2,t−1}` (`cψ_succ_succ`), so their sums satisfy the
recurrence `S_r = (1 + Q^{r−1})S_{r−1} − Q^{r−2}S_{r−2}` of `γ̃_r`.
-/

@[expose] public section

open Finset LaurentPolynomial

namespace MockTheta.V152

/-! ## Gaussian binomials -/

section Gauss

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial `[n; k]_B`, by Pascal's rule `[n+1; k+1] = [n; k] + B^{k+1}[n; k+1]`. -/
def gb (B : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gb B n k + B ^ (k + 1) * gb B n (k + 1)

lemma gb_zero_right (B : R) (n : ℕ) : gb B n 0 = 1 := by cases n <;> rfl

lemma gb_succ_succ (B : R) (n k : ℕ) :
    gb B (n + 1) (k + 1) = gb B n k + B ^ (k + 1) * gb B n (k + 1) := rfl

lemma gb_eq_zero (B : R) : ∀ n k : ℕ, n < k → gb B n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [gb_succ_succ, gb_eq_zero B n k (by omega), gb_eq_zero B n (k + 1) (by omega)]; ring

lemma gb_self (B : R) : ∀ n : ℕ, gb B n n = 1
  | 0 => rfl
  | n + 1 => by rw [gb_succ_succ, gb_self B n, gb_eq_zero B n (n + 1) (by omega)]; ring

/-- The other Pascal rule, `[n+1; k+1] = B^{n−k}[n; k] + [n; k+1]` for `k ≤ n`. -/
lemma gb_pascal' (B : R) (n : ℕ) : ∀ k ≤ n,
    gb B (n + 1) (k + 1) = B ^ (n - k) * gb B n k + gb B n (k + 1) := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [gb_succ_succ, gb_zero_right, gb_eq_zero]
  | succ n ih =>
    intro k hk
    rcases k with _ | j
    · have e1 := gb_succ_succ B (n + 1) 0
      have e2 := gb_succ_succ B n 0
      have h0 := ih 0 (by omega)
      simp only [gb_zero_right, Nat.sub_zero, zero_add, pow_one, mul_one] at e1 e2 h0 ⊢
      linear_combination e1 - e2 + B * h0
    · rcases Nat.lt_or_ge n (j + 1) with h | h
      · obtain rfl : j = n := by omega
        rw [gb_self, Nat.sub_self, gb_self, gb_eq_zero B (j + 1) (j + 1 + 1) (by omega)]
        ring
      · have e1 := gb_succ_succ B (n + 1) (j + 1)
        have e2 := gb_succ_succ B n j
        have e3 := gb_succ_succ B n (j + 1)
        have i1 := ih j (by omega)
        have i2 := ih (j + 1) h
        obtain ⟨e, rfl⟩ : ∃ e, n = j + 1 + e := ⟨n - (j + 1), by omega⟩
        rw [show j + 1 + e - j = e + 1 by omega] at i1
        rw [show j + 1 + e - (j + 1) = e by omega] at i2
        rw [show j + 1 + e + 1 - (j + 1) = e + 1 by omega]
        linear_combination e1 + i1 - B ^ (e + 1) * e2 - e3 + B ^ (j + 1 + 1) * i2

/-- Absorption: `(1 − B^{k+1})[n+1; k+1] = (1 − B^{n+1})[n; k]`. -/
lemma gb_absorb (B : R) (n k : ℕ) :
    (1 - B ^ (k + 1)) * gb B (n + 1) (k + 1) = (1 - B ^ (n + 1)) * gb B n k := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [gb_eq_zero B n k h, gb_eq_zero B (n + 1) (k + 1) (by omega)]; ring
  · have h2 := gb_pascal' B n k h
    have h1 := gb_succ_succ B n k
    obtain ⟨e, rfl⟩ : ∃ e, n = k + e := ⟨n - k, by omega⟩
    rw [show k + e - k = e by omega] at h2
    linear_combination (1 - B ^ (k + 1)) * h1 + 0 * h2 + B ^ (k + 1) * (h1 - h2)

/-- Absorption on the other side: `(1 − B^{m+1})[m+k+1; k] = (1 − B^{m+k+1})[m+k; k]`. -/
lemma gb_absorb' (B : R) (m k : ℕ) :
    (1 - B ^ (m + 1)) * gb B (m + k + 1) k = (1 - B ^ (m + k + 1)) * gb B (m + k) k := by
  rcases k with _ | j
  · simp [gb_zero_right]
  · have h1 := gb_succ_succ B (m + j + 1) j
    have h2 := gb_pascal' B (m + j + 1) j (by omega)
    rw [show m + (j + 1) + 1 = m + j + 1 + 1 by ring, show m + (j + 1) = m + j + 1 by ring]
    rw [show m + j + 1 - j = m + 1 by omega] at h2
    linear_combination h2 - B ^ (m + 1) * h1

/-- `(−Q; Q)_m`. -/
def Pm (Q : R) (m : ℕ) : R := ∏ i ∈ range m, (1 + Q ^ (i + 1))

lemma Pm_succ (Q : R) (m : ℕ) : Pm Q (m + 1) = Pm Q m * (1 + Q ^ (m + 1)) := prod_range_succ _ _

/-- The coefficient `c_{r,t} = (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}[r − 1 − t; t]_{Q²}` of
`x^{−(r−1−2t)}` in `ψ̃_r` (`0` for `r = 0`). -/
def cψ (Q : R) (r t : ℕ) : R :=
  if r = 0 then 0 else (-1) ^ t * Q ^ (t ^ 2) * Pm Q (r - 1 - 2 * t) * gb (Q ^ 2) (r - 1 - t) t

lemma cψ_spec (Q : R) (a t : ℕ) :
    cψ Q (a + 2 * t + 1) t = (-1) ^ t * Q ^ (t ^ 2) * Pm Q a * gb (Q ^ 2) (a + t) t := by
  simp only [cψ, show a + 2 * t + 1 ≠ 0 by omega, ↓reduceIte]
  rw [show a + 2 * t + 1 - 1 - 2 * t = a by omega, show a + 2 * t + 1 - 1 - t = a + t by omega]

lemma cψ_eq_zero (Q : R) (r t : ℕ) (h : r < 2 * t + 1) : cψ Q r t = 0 := by
  rw [cψ]
  split_ifs with h0
  · rfl
  · rw [gb_eq_zero _ _ _ (by omega), mul_zero]

lemma cψ_zero_right (Q : R) (r : ℕ) : cψ Q (r + 1) 0 = Pm Q r := by
  simpa [gb_zero_right] using cψ_spec Q r 0

/-- `c_{r+2,t+1} = (1 + Q^{r+1})c_{r+1,t+1} − Q^r·c_{r,t}`. -/
lemma cψ_succ_succ (Q : R) (r t : ℕ) :
    cψ Q (r + 2) (t + 1) = (1 + Q ^ (r + 1)) * cψ Q (r + 1) (t + 1) - Q ^ r * cψ Q r t := by
  rcases Nat.lt_or_ge r (2 * t + 1) with h | h
  · rw [cψ_eq_zero Q (r + 2) (t + 1) (by omega), cψ_eq_zero Q (r + 1) (t + 1) (by omega),
      cψ_eq_zero Q r t h]
    ring
  rcases Nat.eq_or_lt_of_le h with h | h
  · subst h
    rw [show 2 * t + 1 + 2 = 0 + 2 * (t + 1) + 1 by ring, cψ_spec,
      cψ_eq_zero Q (2 * t + 1 + 1) (t + 1) (by omega), show 2 * t + 1 = 0 + 2 * t + 1 by ring,
      cψ_spec]
    simp only [zero_add, gb_self]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 * t + 2 := ⟨r - 2 * t - 2, by omega⟩
  rw [show m + 2 * t + 2 + 2 = (m + 1) + 2 * (t + 1) + 1 by ring, cψ_spec,
    show m + 2 * t + 2 + 1 = m + 2 * (t + 1) + 1 by ring, cψ_spec,
    show m + 2 * t + 2 = (m + 1) + 2 * t + 1 by ring, cψ_spec, Pm_succ]
  have e1 := gb_succ_succ (Q ^ 2) (m + t + 1) t
  have e2 := gb_absorb (Q ^ 2) (m + t) t
  have e3 := gb_absorb' (Q ^ 2) m t
  rw [show m + 1 + (t + 1) = m + t + 1 + 1 by ring, show m + (t + 1) = m + t + 1 by ring,
    show m + 1 + t = m + t + 1 by ring]
  linear_combination (-1) ^ t * Q ^ (t ^ 2) * Pm Q m *
    (-(Q ^ (2 * t + 1) * (1 + Q ^ (m + 1))) * e1 + Q ^ (2 * t + 1) * (e2 - e3))

end Gauss

section GaussField

variable {R : Type*} [Field R]

/-- The recurrence of the weights on the coefficients (v203), times `Q`:
`Q·c_{r+2,t+1} = Q(1 + Q^{r−1−2t})c_{r+1,t+1} + (1 − Q^{r−2t})c_{r+1,t} − c_{r,t}`. -/
lemma cψ_rec (Q : R) (r t : ℕ) :
    Q * cψ Q (r + 2) (t + 1) = Q * (1 + Q ^ ((r : ℤ) - 1 - 2 * t)) * cψ Q (r + 1) (t + 1) +
      (1 - Q ^ ((r : ℤ) - 2 * t)) * cψ Q (r + 1) t - cψ Q r t := by
  rcases Nat.lt_or_ge r (2 * t) with h | h
  · rw [cψ_eq_zero Q (r + 2) (t + 1) (by omega), cψ_eq_zero Q (r + 1) (t + 1) (by omega),
      cψ_eq_zero Q (r + 1) t (by omega), cψ_eq_zero Q r t (by omega)]
    ring
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [← h, cψ_eq_zero Q (2 * t + 2) (t + 1) (by omega),
      cψ_eq_zero Q (2 * t + 1) (t + 1) (by omega), cψ_eq_zero Q (2 * t) t (by omega)]
    push_cast
    rw [sub_self, zpow_zero]
    ring
  rcases Nat.eq_or_lt_of_le (show 2 * t + 1 ≤ r by omega) with h' | h'
  · subst h'
    rw [show 2 * t + 1 + 2 = 0 + 2 * (t + 1) + 1 by ring, cψ_spec,
      cψ_eq_zero Q (2 * t + 1 + 1) (t + 1) (by omega),
      show 2 * t + 1 + 1 = 1 + 2 * t + 1 by ring, cψ_spec,
      show 2 * t + 1 = 0 + 2 * t + 1 by ring, cψ_spec]
    push_cast
    rw [show (0 : ℤ) + 2 * t + 1 - 2 * t = 1 by ring, zpow_one]
    have e := gb_absorb' (Q ^ 2) 0 t
    simp only [zero_add, gb_self, Pm, range_one, prod_singleton, range_zero, prod_empty] at e ⊢
    rw [show 1 + t = t + 1 by ring]
    linear_combination -((-1) ^ t * Q ^ (t ^ 2)) * e
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 * t + 2 := ⟨r - 2 * t - 2, by omega⟩
  rw [show ((m + 2 * t + 2 : ℕ) : ℤ) - 1 - 2 * t = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show ((m + 2 * t + 2 : ℕ) : ℤ) - 2 * t = ((m + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zpow_natCast]
  rw [show m + 2 * t + 2 + 2 = (m + 1) + 2 * (t + 1) + 1 by ring, cψ_spec,
    show m + 2 * t + 2 + 1 = m + 2 * (t + 1) + 1 by ring, cψ_spec,
    show m + 2 * (t + 1) + 1 = (m + 2) + 2 * t + 1 by ring, cψ_spec,
    show m + 2 * t + 2 = (m + 1) + 2 * t + 1 by ring, cψ_spec]
  simp only [Pm_succ]
  have e1 := gb_succ_succ (Q ^ 2) (m + t + 1) t
  have e2 := gb_absorb (Q ^ 2) (m + t) t
  have e3 := gb_absorb' (Q ^ 2) m t
  have e4 := gb_absorb' (Q ^ 2) (m + 1) t
  rw [show m + 1 + (t + 1) = m + t + 1 + 1 by ring, show m + (t + 1) = m + t + 1 by ring,
    show m + 2 + t = m + t + 1 + 1 by ring, show m + 1 + t = m + t + 1 by ring]
  rw [show m + 1 + t + 1 = m + t + 1 + 1 by ring, show m + 1 + t = m + t + 1 by ring] at e4
  linear_combination (-1) ^ t * Q ^ (t ^ 2) * Pm Q m * (1 + Q ^ (m + 1)) *
    (-(Q ^ (2 * t + 2)) * e1 - e4 + (Q ^ 2) ^ (t + 1) * (e2 - e3))

end GaussField

/-! ## `ψ̃_r` in `R[x, x⁻¹]` -/

section Weights

variable {R : Type*} [Field R]

/-- `ψ̃_r = Σ_t c_{r,t}·x^{2t+1−r}` (the closed form of Lemma P223 of v203). -/
noncomputable def psiW (Q : R) (r : ℕ) : LaurentPolynomial R :=
  ∑ t ∈ range r, C (cψ Q r t) * T (2 * (t : ℤ) + 1 - r)

lemma coeff_CT_mul (a : R) (k n : ℤ) (F : LaurentPolynomial R) :
    (C a * T k * F).coeff n = a * F.coeff (n - k) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

lemma coeff_CT (a : R) (k n : ℤ) [Decidable (k = n)] :
    (C a * T k : LaurentPolynomial R).coeff n = if k = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma coeff_sb (c : Rˣ) (F : LaurentPolynomial R) (n : ℤ) :
    (sb c F).coeff n = ((c ^ n : Rˣ) : R) * F.coeff n := by
  classical
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | C_mul_T k a =>
    rw [sb_CT, coeff_CT, coeff_CT]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]

lemma cψ_ge (Q : R) (r t : ℕ) (h : r ≤ t) : cψ Q r t = 0 := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; simp [cψ]
  · exact cψ_eq_zero Q r t (by omega)

lemma coeff_psiW (Q : R) (r t : ℕ) : (psiW Q r).coeff (2 * (t : ℤ) + 1 - r) = cψ Q r t := by
  classical
  rw [psiW, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_CT]
  rcases Nat.lt_or_ge t r with h | h
  · rw [sum_eq_single t (fun b _ hb ↦ by rw [ite_eq_right (by omega)])
      (fun h' ↦ absurd (mem_range.2 h) h'), ite_eq_left rfl]
  · rw [cψ_ge Q r t h]
    exact sum_eq_zero fun b hb ↦ by rw [ite_eq_right (by have := mem_range.1 hb; omega)]

lemma coeff_psiW_of (Q : R) (r : ℕ) (n : ℤ) (h : ∀ t : ℕ, n ≠ 2 * (t : ℤ) + 1 - r) :
    (psiW Q r).coeff n = 0 := by
  classical
  rw [psiW, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_CT]
  exact sum_eq_zero fun b _ ↦ by rw [ite_eq_right (fun e ↦ h b e.symm)]

lemma psiW_zero (Q : R) : psiW Q 0 = 0 := by simp [psiW]

lemma psiW_one (Q : R) : psiW Q 1 = 1 := by
  simp [psiW, cψ_zero_right Q 0, Pm]

/-- `ψ̃_r(1) = Σ_t c_{r,t}`. -/
lemma evU_psiW (Q : R) (r : ℕ) : evU 1 (psiW Q r) = ∑ t ∈ range r, cψ Q r t := by
  rw [psiW, map_sum]
  exact sum_congr rfl fun t _ ↦ by rw [evU_CT, one_zpow, Units.val_one, mul_one]

lemma val_inv_sq_zpow (s : Rˣ) (m : ℤ) :
    ((((s ^ 2)⁻¹ : Rˣ) ^ m : Rˣ) : R) = ((s : R) ^ 2) ^ (-m) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_zpow',
    zpow_neg]

/-- **The recurrence of the weights** (v202): `ψ̃_{r+2}(x) = (x/Q + 1/x)ψ̃_{r+1}(x)
− (x/Q − Q/x)ψ̃_{r+1}(x/Q) − Q⁻¹ψ̃_r(x)`, `Q = s²`. -/
lemma psiW_rec (s : Rˣ) (r : ℕ) :
    psiW ((s : R) ^ 2) (r + 2) =
      (T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * psiW ((s : R) ^ 2) (r + 1) -
      (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 - C ((s : R) ^ 2) * T (-1)) *
        sb (s ^ 2)⁻¹ (psiW ((s : R) ^ 2) (r + 1)) -
      C (((s ^ 2)⁻¹ : Rˣ) : R) * psiW ((s : R) ^ 2) r := by
  set Q : R := (s : R) ^ 2 with hQdef
  have hQ : Q ≠ 0 := pow_ne_zero 2 s.ne_zero
  have hQi : (((s ^ 2)⁻¹ : Rˣ) : R) = Q⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have hR : (T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * psiW Q (r + 1) -
      (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 - C Q * T (-1)) * sb (s ^ 2)⁻¹ (psiW Q (r + 1)) -
      C (((s ^ 2)⁻¹ : Rˣ) : R) * psiW Q r =
      C 1 * T (-1) * psiW Q (r + 1) + C Q⁻¹ * T 1 * psiW Q (r + 1) -
        C Q⁻¹ * T 1 * sb (s ^ 2)⁻¹ (psiW Q (r + 1)) +
        C Q * T (-1) * sb (s ^ 2)⁻¹ (psiW Q (r + 1)) - C Q⁻¹ * T 0 * psiW Q r := by
    rw [hQi, map_one, T_zero]; ring
  rw [hR]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_CT_mul, coeff_sb, val_inv_sq_zpow, ← hQdef, sub_zero,
    sub_neg_eq_add]
  by_cases hn : ∃ t : ℕ, n = 2 * (t : ℤ) + 1 - ((r + 2 : ℕ) : ℤ)
  · obtain ⟨t, rfl⟩ := hn
    have h1 : 2 * (t : ℤ) + 1 - ((r + 2 : ℕ) : ℤ) + 1 = 2 * (t : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [coeff_psiW, h1, coeff_psiW]
    rcases t with _ | t
    · rw [coeff_psiW_of Q (r + 1) (2 * ((0 : ℕ) : ℤ) + 1 - ((r + 2 : ℕ) : ℤ) - 1)
        (fun t ↦ by push_cast; omega),
        coeff_psiW_of Q r (2 * ((0 : ℕ) : ℤ) + 1 - ((r + 2 : ℕ) : ℤ))
        (fun t ↦ by push_cast; omega), cψ_zero_right, cψ_zero_right, Pm_succ,
        show -(2 * ((0 : ℕ) : ℤ) + 1 - ((r + 1 : ℕ) : ℤ)) = ((r : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
      ring
    · have h2 : 2 * ((t + 1 : ℕ) : ℤ) + 1 - ((r + 2 : ℕ) : ℤ) - 1 =
          2 * (t : ℤ) + 1 - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      have h3 : 2 * ((t + 1 : ℕ) : ℤ) + 1 - ((r + 2 : ℕ) : ℤ) = 2 * (t : ℤ) + 1 - (r : ℤ) := by
        push_cast; ring
      rw [h2, h3, coeff_psiW, coeff_psiW]
      have hrec := cψ_rec Q r t
      set E := Q ^ ((r : ℤ) - 1 - 2 * t) with hE
      have e1 : Q ^ (-(2 * (t : ℤ) + 1 - ((r + 1 : ℕ) : ℤ))) = E * Q := by
        rw [hE, ← zpow_add_one₀ hQ]; congr 1; push_cast; ring
      have e2 : Q ^ ((r : ℤ) - 2 * t) = E * Q := by
        rw [hE, ← zpow_add_one₀ hQ]; congr 1; ring
      have e3 : Q ^ (-(2 * ((t + 1 : ℕ) : ℤ) + 1 - ((r + 1 : ℕ) : ℤ))) = E * Q⁻¹ := by
        rw [hE, ← zpow_sub_one₀ hQ]; congr 1; push_cast; ring
      rw [e1, e3]
      rw [e2] at hrec
      have hQQ : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ
      linear_combination Q⁻¹ * hrec - (cψ Q (r + 2) (t + 1) - cψ Q (r + 1) (t + 1)) * hQQ
  · push Not at hn
    rw [coeff_psiW_of Q (r + 2) n hn,
      coeff_psiW_of Q (r + 1) (n + 1) (fun t h ↦ hn t (by push_cast at h ⊢; omega)),
      coeff_psiW_of Q (r + 1) (n - 1) (fun t h ↦ hn (t + 1) (by push_cast at h ⊢; omega)),
      coeff_psiW_of Q r n (fun t h ↦ hn (t + 1) (by push_cast at h ⊢; omega))]
    ring

/-- `γ̃_n = Σ_{b<n} s^{b(2n−1−b)}` in `R` (`= Σ_b Q^{b(2n−1−b)/2}`). -/
def γtR (s : R) (n : ℕ) : R := ∑ b ∈ range n, s ^ (b * (2 * n - 1 - b))

lemma γtR_succ (s : R) (n : ℕ) : γtR s (n + 1) = 1 + (s ^ 2) ^ n * γtR s n := by
  rw [γtR, sum_range_succ', γtR, mul_sum]
  simp only [zero_mul, pow_zero, add_comm (1 : R)]
  congr 1
  refine sum_congr rfl fun b hb ↦ ?_
  rw [mem_range] at hb
  rw [← pow_mul, ← pow_add]; congr 1
  obtain ⟨e, rfl⟩ : ∃ e, n = b + 1 + e := ⟨n - b - 1, by omega⟩
  rw [show 2 * (b + 1 + e + 1) - 1 - (b + 1) = b + 2 * e + 2 by omega,
    show 2 * (b + 1 + e) - 1 - b = b + 2 * e + 1 by omega]
  ring

lemma sum_cψ_ext (Q : R) (r N : ℕ) (h : r ≤ N) :
    ∑ t ∈ range N, cψ Q r t = ∑ t ∈ range r, cψ Q r t := by
  obtain ⟨d, rfl⟩ : ∃ d, N = r + d := ⟨N - r, by omega⟩
  rw [sum_range_add, add_eq_left]
  exact sum_eq_zero fun t _ ↦ cψ_ge Q r _ (by omega)

/-- **Corollary 66** of v203 in `R`: `Σ_t (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}[r − 1 − t; t]_{Q²} = γ̃_r`,
`Q = s²`. -/
lemma sum_cψ (s : R) (r : ℕ) : ∑ t ∈ range r, cψ (s ^ 2) r t = γtR s r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => simp [γtR]
    | 1, _ => simp [cψ_zero_right, Pm, γtR]
    | r + 2, ih =>
      have h1 := ih (r + 1) (by omega)
      have h0 := ih r (by omega)
      have g1 := γtR_succ s (r + 1)
      have g0 := γtR_succ s r
      rw [sum_range_succ', cψ_zero_right, Pm_succ]
      simp_rw [cψ_succ_succ]
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_cψ_ext _ r (r + 1) (by omega), h0,
        show ∑ t ∈ range (r + 1), cψ (s ^ 2) (r + 1) (t + 1) =
          ∑ t ∈ range (r + 2), cψ (s ^ 2) (r + 1) t - cψ (s ^ 2) (r + 1) 0 by
          rw [sum_range_succ' _ (r + 1)]; ring,
        sum_cψ_ext _ (r + 1) (r + 2) (by omega), h1, cψ_zero_right]
      rw [← pow_mul] at g1 g0 ⊢
      linear_combination g0 - g1

end Weights

/-! ## The lattice relation of the second family as an operator (v202 §1, §2) -/

section Ops2

variable {R : Type*} [Field R] (s : Rˣ)

/-- The lattice relation `(R₂)` of the second family, `v_{−e−2} = (Q² + Q^{e+2})·v_{−e} − Q^{e+2}`
for every integer `e`, `Q = s²`. -/
def IsSol2 (v : ℤ → R) : Prop :=
  ∀ e : ℤ, v (-e - 2) = (((s : R) ^ 2) ^ 2 + ((s : R) ^ 2) ^ (e + 2)) * v (-e) -
    ((s : R) ^ 2) ^ (e + 2)

/-- `m ↦ (x/Q + 1/x)·m(x) − (x/Q − Q/x)·m(x/Q)`, so that `𝒵̃ = s·opW` and
`ψ̃_{r+1} = opW ψ̃_r − Q⁻¹ψ̃_{r−1}`. -/
noncomputable def opW (m : LaurentPolynomial R) : LaurentPolynomial R :=
  (T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * m -
    (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 - C ((s : R) ^ 2) * T (-1)) * sb (s ^ 2)⁻¹ m

lemma psiW_rec' (r : ℕ) : psiW ((s : R) ^ 2) (r + 2) =
    opW s (psiW ((s : R) ^ 2) (r + 1)) - C (((s ^ 2)⁻¹ : Rˣ) : R) * psiW ((s : R) ^ 2) r := by
  rw [psiW_rec, opW]

lemma val_sq_zpow (m : ℤ) : (((s ^ 2 : Rˣ) ^ m : Rˣ) : R) = ((s : R) ^ 2) ^ m := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]

lemma evU_sb' (c d : Rˣ) (F : LaurentPolynomial R) : evU c (sb d F) = evU (c * d) F := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [sb_CT, evU_CT, evU_CT, mul_zpow, Units.val_mul]; ring

/-- `(E)` of v202 §1: `Λ_v[ηG] = Λ_v[(x²/Q² − 1)·G] + G(Q)` for every solution `v`. -/
lemma Lam_eta {v : ℤ → R} (hv : IsSol2 s v) (G : LaurentPolynomial R) :
    Lam v (sb (s ^ 2) G) =
      Lam v ((C ((((s ^ 2)⁻¹ : Rˣ) : R) ^ 2) * T 2 - 1) * G) + evU (s ^ 2) G := by
  induction G using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, map_add, hp, hq, map_add]; ring
  | C_mul_T n a =>
    have hQ : (s : R) ^ 2 ≠ 0 := pow_ne_zero 2 s.ne_zero
    rw [sb_CT, Lam_CT, evU_CT, sub_mul, one_mul,
      show C ((((s ^ 2)⁻¹ : Rˣ) : R) ^ 2) * T 2 * (C a * T n) =
        C ((((s ^ 2)⁻¹ : Rˣ) : R) ^ 2 * a) * T (n + 2) by
          rw [map_mul, T_add]; ring,
      map_sub, Lam_CT, Lam_CT, val_sq_zpow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      show -(n + 2) = -n - 2 by ring, hv n, zpow_add₀ hQ]
    field_simp
    ring

/-- **Lemma P220** (v202): `Λ_v[m·𝐙F] = Λ_v[(𝒵̃m)·F] − s·m(1)·F(Q)` for every solution `v` of
`(R₂)` and all Laurent polynomials `m`, `F`.

Scope: over any field `R` with `s` a unit, `Q = s²`; `𝒵̃m = s·opW m`, `𝐙` is `Zop`, `m(1)` and
`F(Q)` are `evU 1`, `evU (s²)`. The proof is the one of v202, through `(E)` (`Lam_eta`).

[formalises: v202 Lemma P220] -/
theorem lemmaP220 {v : ℤ → R} (hv : IsSol2 s v) (m F : LaurentPolynomial R) :
    Lam v (m * Zop s F) =
      Lam v (C (s : R) * opW s m * F) - (s : R) * evU 1 m * evU (s ^ 2) F := by
  set Qi : R := (((s ^ 2)⁻¹ : Rˣ) : R) with hQi
  set g := sb (s ^ 2)⁻¹ m * (C ((s : R) ^ 2) * T (-1)) * F with hg
  have hss : sb (s ^ 2) (sb (s ^ 2)⁻¹ m) = m := by rw [sb_sb, mul_inv_cancel, sb_one]
  have hT : sb (s ^ 2) (C ((s : R) ^ 2) * T (-1) : LaurentPolynomial R) = T (-1) := by
    rw [sb_CT, val_sq_zpow, zpow_neg_one, mul_inv_cancel₀ (pow_ne_zero 2 s.ne_zero), map_one,
      one_mul]
  have hηg : sb (s ^ 2) g = m * T (-1) * sb (s ^ 2) F := by
    rw [hg, map_mul, map_mul, hss, hT]
  have hE := Lam_eta s hv g
  rw [hηg] at hE
  have hqq : (C (Qi ^ 2) * T 2 - 1) * (C ((s : R) ^ 2) * T (-1)) =
      (C Qi * T 1 - C ((s : R) ^ 2) * T (-1) : LaurentPolynomial R) := by
    have h1 : Qi ^ 2 * (s : R) ^ 2 = Qi := by
      rw [hQi, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
    rw [sub_mul, one_mul, show C (Qi ^ 2) * T 2 * (C ((s : R) ^ 2) * T (-1)) =
      C (Qi ^ 2 * (s : R) ^ 2) * (T 2 * T (-1) : LaurentPolynomial R) by rw [map_mul]; ring, h1,
      ← T_add]
    norm_num
  have hev : evU (s ^ 2) g = evU 1 m * evU (s ^ 2) F := by
    rw [hg, map_mul, map_mul, evU_sb', mul_inv_cancel, evU_CT, zpow_neg_one,
      ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one]
  have hZ : m * Zop s F = C (s : R) * (C Qi * T 1 * m * F + T (-1) * m * F -
      m * T (-1) * sb (s ^ 2) F) := by
    rw [Zop]; ring
  have hO : C (s : R) * opW s m * F = C (s : R) * (C Qi * T 1 * m * F + T (-1) * m * F -
      (C Qi * T 1 - C ((s : R) ^ 2) * T (-1)) * sb (s ^ 2)⁻¹ m * F) := by
    rw [opW]; ring
  rw [hZ, hO, Lam_C_mul, Lam_C_mul, map_sub, map_sub, hE, hev,
    show (C (Qi ^ 2) * T 2 - 1) * g =
      (C Qi * T 1 - C ((s : R) ^ 2) * T (-1)) * sb (s ^ 2)⁻¹ m * F by rw [hg, ← hqq]; ring]
  ring

end Ops2

section Three2

variable {R : Type*} [Field R] (s : Rˣ)

/-- `P̃_r·p = Σ_{m=1}^{r−1} g_m·𝒰_{r−m}·p` for a sequence `g` (`g = γ̃` in v202). -/
noncomputable def PopG (g : ℕ → R) (r : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ m ∈ range r, Polynomial.C (g m) * calU s (r - m) p

lemma PopG_rec (g : ℕ → R) (r : ℕ) (p : Polynomial R) :
    PopG s g (r + 2) p = PopG s g (r + 1) (Polynomial.C ((s⁻¹ : Rˣ) : R) * zeta s p) -
      Polynomial.C (((s ^ 2)⁻¹ : Rˣ) : R) * PopG s g r p + Polynomial.C (g (r + 1)) * p := by
  have hr : PopG s g r p = ∑ m ∈ range (r + 1), Polynomial.C (g m) * calU s (r - m) p := by
    rw [PopG, sum_range_succ, Nat.sub_self]; simp [calU]
  rw [PopG, sum_range_succ, show r + 2 - (r + 1) = 1 by omega, calU_one, PopG, hr, mul_sum,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have := mem_range.1 hm
  rw [show r + 2 - m = (r - m) + 2 by omega, show r + 1 - m = (r - m) + 1 by omega, calU_rec]
  ring

/-- **Lemma P222** (v202). For every solution `v` of the lattice relation `(R₂)`, every `r ≥ 0` and
every `f` in `Sym`: `Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P̃_r·f))(x = Q)`.

Scope: over any field `R` with `s` a unit, `Q = s²`; `v : ℤ → R` with `(R₂)` for every integer
(`IsSol2`); `ψ̃_r` is `psiW`, `Sym` is written in the basis `H_κ` as in `LemmaP139.lean` (`tau`,
`zeta`, `calU`), `P̃_r` is `PopG` with `γ̃` (`γtR`). The proof is the one of v202: the recurrence
of the weights (`psiW_rec'`), Lemma P220 (`lemmaP220`), `τ(ζf) = 𝐙τf` (`tau_zeta`) and
`ψ̃_r(1) = γ̃_r` (`evU_psiW`, `sum_cψ`).

[formalises: v202 Lemma P222] -/
theorem lemmaP222 {v : ℤ → R} (hv : IsSol2 s v) (r : ℕ) (p : Polynomial R) :
    Lam v (psiW ((s : R) ^ 2) r * tau s p) =
      Lam v (tau s (calU s r p)) + evU (s ^ 2) (tau s (PopG s (γtR (s : R)) r p)) := by
  have hγ : ∀ n, evU 1 (psiW ((s : R) ^ 2) n) = γtR (s : R) n := fun n ↦ by
    rw [evU_psiW, sum_cψ]
  have hsC : (C (s : R) * C ((s⁻¹ : Rˣ) : R) : LaurentPolynomial R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have key : ∀ r, (∀ p, Lam v (psiW ((s : R) ^ 2) r * tau s p) =
      Lam v (tau s (calU s r p)) + evU (s ^ 2) (tau s (PopG s (γtR (s : R)) r p))) ∧
      (∀ p, Lam v (psiW ((s : R) ^ 2) (r + 1) * tau s p) =
      Lam v (tau s (calU s (r + 1) p)) +
        evU (s ^ 2) (tau s (PopG s (γtR (s : R)) (r + 1) p))) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun p ↦ by simp [psiW_zero, calU, PopG], fun p ↦ ?_⟩
      simp [psiW_one, calU_one, PopG, γtR]
    | succ r ih =>
      refine ⟨ih.2, fun p ↦ ?_⟩
      have hP := lemmaP220 s hv (psiW ((s : R) ^ 2) (r + 1)) (tau s p)
      have hz : C ((s⁻¹ : Rˣ) : R) * Zop s (tau s p) =
          tau s (Polynomial.C ((s⁻¹ : Rˣ) : R) * zeta s p) := by
        rw [map_mul, tau_C, tau_zeta]
      have h1 : Lam v (opW s (psiW ((s : R) ^ 2) (r + 1)) * tau s p) =
          Lam v (psiW ((s : R) ^ 2) (r + 1) *
            tau s (Polynomial.C ((s⁻¹ : Rˣ) : R) * zeta s p)) +
          γtR (s : R) (r + 1) * evU (s ^ 2) (tau s p) := by
        rw [← hz]
        have e1 : opW s (psiW ((s : R) ^ 2) (r + 1)) * tau s p = C ((s⁻¹ : Rˣ) : R) *
            (C (s : R) * opW s (psiW ((s : R) ^ 2) (r + 1)) * tau s p) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (C _) (C _), hsC, one_mul]
        have e2 : psiW ((s : R) ^ 2) (r + 1) * (C ((s⁻¹ : Rˣ) : R) * Zop s (tau s p)) =
            C ((s⁻¹ : Rˣ) : R) * (psiW ((s : R) ^ 2) (r + 1) * Zop s (tau s p)) := by ring
        rw [e1, e2, Lam_C_mul, Lam_C_mul, hP, hγ]
        have : ((s⁻¹ : Rˣ) : R) * (s : R) = 1 := Units.inv_mul s
        linear_combination (γtR (s : R) (r + 1) * evU (s ^ 2) (tau s p)) * this
      rw [show r + 1 + 1 = r + 2 from rfl, psiW_rec', sub_mul, map_sub, h1, mul_assoc, Lam_C_mul,
        ih.2, ih.1, calU_rec, PopG_rec]
      simp only [map_sub, map_add, map_mul, tau_C, Lam_C_mul]
      simp only [show ∀ a : R, evU (s ^ 2) (C a) = a from fun a ↦ by simp [evU]]
      ring
  exact (key r).1 p

end Three2

/-! ## The statements of v202 and v203 -/

section Statements

variable {R : Type*} [Field R]

/-- **Lemma P223** (v203): the closed form `ψ̃_r = Σ_t (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}
[r − 1 − t; t]_{Q²}·x^{−(r−1−2t)}` satisfies the definition of the weights in v202: `ψ̃₀ = 0`,
`ψ̃₁ = 1` and `ψ̃_{r+2}(x) = (x/Q + 1/x)ψ̃_{r+1}(x) − (x/Q − Q/x)ψ̃_{r+1}(x/Q) − Q⁻¹ψ̃_r(x)`; so
it is `ψ̃_r` for every `r`.

Scope: over any field `R` with `s` a unit, `Q = s²`, in `R[x, x⁻¹]`; the closed form is `psiW`
(the Gaussian binomials `gb` by Pascal's rule, `(−Q; Q)_m` as `Pm`), `F ↦ F(x/Q)` is
`sb (s²)⁻¹`. The proof compares coefficients, as in v203 (`cψ_rec`).

[formalises: v203 Lemma P223] -/
theorem lemmaP223 (s : Rˣ) :
    psiW ((s : R) ^ 2) 0 = 0 ∧ psiW ((s : R) ^ 2) 1 = 1 ∧ ∀ r : ℕ,
      psiW ((s : R) ^ 2) (r + 2) =
        (T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * psiW ((s : R) ^ 2) (r + 1) -
        (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 - C ((s : R) ^ 2) * T (-1)) *
          sb (s ^ 2)⁻¹ (psiW ((s : R) ^ 2) (r + 1)) -
        C (((s ^ 2)⁻¹ : Rˣ) : R) * psiW ((s : R) ^ 2) r :=
  ⟨psiW_zero _, psiW_one _, psiW_rec s⟩

/-- **Corollary 66** (v203): `Σ_t (−1)ᵗ·Q^{t²}·(−Q; Q)_{r−1−2t}·[r − 1 − t; t]_{Q²} = γ̃_r
= Σ_{b=0}^{r−1} Q^{b(2r−1−b)/2}`.

Scope: in any field `R`, `Q = s²` for any `s ∈ R` (`Q^{b(2r−1−b)/2} = s^{b(2r−1−b)}`), every
`r ≥ 0`; the sum over `t < r` (the terms with `2t ≥ r` vanish). The proof is not the one of v203
(Lemma P223 at `x = 1` with Lemma P221 (ii)): the coefficients satisfy
`c_{r,t} = (1 + Q^{r−1})c_{r−1,t} − Q^{r−2}c_{r−2,t−1}` (`cψ_succ_succ`, Pascal's rule and
absorption), so the sums satisfy the recurrence of `γ̃_r`.

[formalises: v203 Corollary 66] -/
theorem corollary66 (s : R) (r : ℕ) :
    ∑ t ∈ range r, (-1) ^ t * (s ^ 2) ^ (t ^ 2) * Pm (s ^ 2) (r - 1 - 2 * t) *
      gb ((s ^ 2) ^ 2) (r - 1 - t) t = ∑ b ∈ range r, s ^ (b * (2 * r - 1 - b)) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  rw [← γtR, ← sum_cψ s r]
  exact sum_congr rfl fun t _ ↦ by simp only [cψ, show r ≠ 0 by omega, ↓reduceIte]

/-- **Lemma P221** (v202). (i) `ψ̃_r` contains only the powers `x^{−i}` with `0 ≤ i ≤ r − 1`,
`i ≡ r − 1 mod 2`. (ii) `ψ̃_r(1) = γ̃_r` for every `r`.

Scope: over any field `R` with `s` a unit, `Q = s²`; `ψ̃_r` is `psiW` (`lemmaP223`), `γ̃_r` is
`γtR s r`. The coefficients are in `R` (v202 says `ℤ[Q, Q⁻¹]`; the closed form shows they are
in `ℤ[Q]`). Part (ii) is proved through Corollary 66 (`sum_cψ`), not by the generating function
of v202.

[formalises: v202 Lemma P221] -/
theorem lemmaP221 (s : Rˣ) (r : ℕ) :
    (∀ n : ℤ, (psiW ((s : R) ^ 2) r).coeff n ≠ 0 →
      ∃ i : ℕ, i + 1 ≤ r ∧ n = -(i : ℤ) ∧ Even (r - 1 - i)) ∧
    evU 1 (psiW ((s : R) ^ 2) r) = γtR (s : R) r := by
  refine ⟨fun n hn ↦ ?_, by rw [evU_psiW, sum_cψ]⟩
  by_cases h : ∃ t : ℕ, n = 2 * (t : ℤ) + 1 - r
  · obtain ⟨t, rfl⟩ := h
    rw [coeff_psiW] at hn
    have ht : 2 * t + 1 ≤ r := by
      by_contra h'
      exact hn (cψ_eq_zero _ r t (by omega))
    exact ⟨r - 1 - 2 * t, by omega, by omega,
      ⟨t, by omega⟩⟩
  · push Not at h
    exact absurd (coeff_psiW_of _ r n h) hn

end Statements

end MockTheta.V152
