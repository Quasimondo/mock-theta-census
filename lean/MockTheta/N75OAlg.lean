module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic

/-!
# v175 Theorem 172 from the relations (R1), (R2), abstractly

The proof of Theorem 172 of v175 uses only (R1), the symmetry `𝔉(d, e) = 𝔉(e, d)`, the relation
`Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}Φ(e + 4)`, `𝔉(−2, 2) = 2Φ(2)` and the recurrence of the
polynomials `T_s` (Lemma P169 (a)). Here it is done in any commutative ring `R` with a unit `u`
(playing `q`), with `G i j = 𝔉(2i, 2j)`, `P k = Φ(2k)` and `τ s k = T_s(k; 1/q)`. Applied with
`R = ℂ` it gives the identities at one `q`; applied with `R` a ring of functions of `t` it gives
the closed form (b) with coefficients that are Laurent polynomials in `q` uniformly in `t`, which
is what the limits of Theorem 173 need.
-/

@[expose] public section

namespace MockTheta.N75

variable {R : Type*} [CommRing R]

/-- `q^z` for a unit `q = u`. -/
def n75_o_Q (u : Rˣ) (z : ℤ) : R := ((u ^ z : Rˣ) : R)

lemma n75_o_Q_add (u : Rˣ) (a b : ℤ) : n75_o_Q u (a + b) = n75_o_Q u a * n75_o_Q u b := by
  simp [n75_o_Q, zpow_add]

lemma n75_o_Q_zero (u : Rˣ) : n75_o_Q u 0 = 1 := by simp [n75_o_Q]

lemma n75_o_Q_nat (u : Rˣ) (n : ℕ) : n75_o_Q u n = (u : R) ^ n := by
  simp [n75_o_Q]

lemma n75_o_Q_neg_mul (u : Rˣ) (a : ℤ) : n75_o_Q u a * n75_o_Q u (-a) = 1 := by
  rw [← n75_o_Q_add, add_neg_cancel, n75_o_Q_zero]

/-- The Laurent polynomials in `u` with integer coefficients. -/
def n75_o_Lq (u : Rˣ) : Subring R := Subring.closure {(u : R), ((u⁻¹ : Rˣ) : R)}

lemma n75_o_Q_mem (u : Rˣ) (z : ℤ) : n75_o_Q u z ∈ n75_o_Lq u := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [n75_o_Q, zpow_natCast, Units.val_pow_eq_pow_val]
    exact pow_mem (Subring.subset_closure (by simp)) n
  · rw [n75_o_Q, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem (Subring.subset_closure (by simp)) n

/-- `x ∈ 𝒮`: `x = A + B·P 0 + C·P 1` with `A, B, C` Laurent polynomials in `u`. -/
def n75_o_inS (u : Rˣ) (P : ℤ → R) (x : R) : Prop :=
  ∃ A ∈ n75_o_Lq u, ∃ B ∈ n75_o_Lq u, ∃ C ∈ n75_o_Lq u, x = A + B * P 0 + C * P 1

section S

variable {u : Rˣ} {P : ℤ → R}

lemma n75_o_inS_add {x y : R} (hx : n75_o_inS u P x) (hy : n75_o_inS u P y) :
    n75_o_inS u P (x + y) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := hx
  obtain ⟨A', hA', B', hB', C', hC', rfl⟩ := hy
  exact ⟨A + A', add_mem hA hA', B + B', add_mem hB hB', C + C', add_mem hC hC', by ring⟩

lemma n75_o_inS_mul {c x : R} (hc : c ∈ n75_o_Lq u) (hx : n75_o_inS u P x) :
    n75_o_inS u P (c * x) := by
  obtain ⟨A, hA, B, hB, C, hC, rfl⟩ := hx
  exact ⟨c * A, mul_mem hc hA, c * B, mul_mem hc hB, c * C, mul_mem hc hC, by ring⟩

lemma n75_o_inS_neg {x : R} (hx : n75_o_inS u P x) : n75_o_inS u P (-x) := by
  have := n75_o_inS_mul (neg_mem (one_mem _)) hx
  rwa [neg_one_mul] at this

lemma n75_o_inS_sub {x y : R} (hx : n75_o_inS u P x) (hy : n75_o_inS u P y) :
    n75_o_inS u P (x - y) := by
  rw [sub_eq_add_neg]; exact n75_o_inS_add hx (n75_o_inS_neg hy)

lemma n75_o_inS_int (n : ℤ) : n75_o_inS u P (n : R) :=
  ⟨n, intCast_mem _ n, 0, zero_mem _, 0, zero_mem _, by ring⟩

lemma n75_o_inS_two_mul {x : R} (hx : n75_o_inS u P x) : n75_o_inS u P (2 * x) := by
  rw [two_mul]; exact n75_o_inS_add hx hx

/-- Every `P k` is in `𝒮`, from `P k + P (k + 1) = 2 + q^{1+k}P (k + 2)`. -/
lemma n75_o_inS_P (hP : ∀ k : ℤ, P k + P (k + 1) = 2 + n75_o_Q u (1 + k) * P (k + 2)) (t : ℤ) :
    n75_o_inS u P (P t) := by
  have h0 : n75_o_inS u P (P 0) := ⟨0, zero_mem _, 1, one_mem _, 0, zero_mem _, by ring⟩
  have h1 : n75_o_inS u P (P 1) := ⟨0, zero_mem _, 0, zero_mem _, 1, one_mem _, by ring⟩
  have h2 : n75_o_inS u P (2 : R) := by exact_mod_cast n75_o_inS_int (u := u) (P := P) 2
  suffices H : ∀ t : ℤ, n75_o_inS u P (P t) ∧ n75_o_inS u P (P (t + 1)) from (H t).1
  intro t
  induction t using Int.induction_on with
  | zero => simpa using ⟨h0, h1⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have e : P ((i : ℤ) + 1 + 1) = n75_o_Q u (-(1 + i)) * (P i + P (i + 1) - 2) := by
      rw [hP i, add_sub_cancel_left, ← mul_assoc, mul_comm (n75_o_Q u _), n75_o_Q_neg_mul,
        one_mul, add_assoc]; norm_num
    rw [e]
    exact n75_o_inS_mul (n75_o_Q_mem _ _) (n75_o_inS_sub (n75_o_inS_add ih.1 ih.2) h2)
  | pred i ih =>
    refine ⟨?_, by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1⟩
    have e := hP (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -i by ring, show 1 + (-(i : ℤ) - 1) = -i by ring,
      show -(i : ℤ) - 1 + 2 = -i + 1 by ring] at e
    have : P (-(i : ℤ) - 1) = 2 + n75_o_Q u (-i) * P (-i + 1) - P (-i) := by
      linear_combination e
    rw [this]
    exact n75_o_inS_sub (n75_o_inS_add h2 (n75_o_inS_mul (n75_o_Q_mem _ _) ih.2)) ih.1

end S

/-- The hypotheses: (R1), the symmetry, the relation of `Φ`, and the
recurrence of `τ s k = T_s(k; 1/q)` (Lemma P169 (a) with `p = 1/q`). -/
structure n75_o_Rel (u : Rˣ) (G : ℤ → ℤ → R) (P : ℤ → R) (τ : ℕ → ℤ → R) : Prop where
  R1 : ∀ i j : ℤ, G i j + G (i + 1) j = 2 * P j + n75_o_Q u (1 + i) * G (i + 2) (j - 1)
  symm : ∀ i j : ℤ, G i j = G j i
  RP : ∀ k : ℤ, P k + P (k + 1) = 2 + n75_o_Q u (1 + k) * P (k + 2)
  τ00 : τ 0 0 = 1
  τ01 : τ 0 1 = 0
  τ0 : ∀ k : ℤ, τ 0 (k + 2) = -n75_o_Q u (-(k + 1)) * τ 0 k
  τs : ∀ (s : ℕ) (k : ℤ), τ (s + 1) k = τ s (k - 1) - n75_o_Q u (-(k - 1)) * τ s (k - 2)

namespace n75_o_Rel

variable {u : Rˣ} {G : ℤ → ℤ → R} {P : ℤ → R} {τ : ℕ → ℤ → R}

/-- Theorem 172 (a): `𝔉(−2k, 2k) + q^{1+k}𝔉(−2k − 4, 2k + 4) = 2Φ(−2k) + 2q^{1+k}Φ(2k + 4)`. -/
lemma a (h : n75_o_Rel u G P τ) (k : ℤ) :
    G (-k) k + n75_o_Q u (1 + k) * G (-k - 2) (k + 2) =
      2 * P (-k) + 2 * n75_o_Q u (1 + k) * P (k + 2) := by
  have h1 := h.R1 (-k - 2) (k + 2)
  have h2 := h.R1 k (-k)
  rw [show -k - 2 + 1 = -k - 1 by ring, show -k - 2 + 2 = -k by ring,
    show k + 2 - 1 = k + 1 by ring, show 1 + (-k - 2) = -(1 + k) by ring] at h1
  rw [show -k - 1 = -(k + 1) by ring, h.symm k (-k), h.symm (k + 1) (-k),
    h.symm (k + 2) (-(k + 1))] at h2
  have hp := n75_o_Q_neg_mul u (1 + k)
  rw [show -(k + 1) = -k - 1 by ring] at h2
  linear_combination n75_o_Q u (1 + k) * h1 + h2 + G (-k) (k + 1) * hp

/-- `𝔉(−2, 2) = 2Φ(2)` ((R1) at `(−2, 2)` with the symmetry). -/
lemma Z1 (h : n75_o_Rel u G P τ) : G (-1) 1 = 2 * P 1 := by
  have e := h.R1 (-1) 1
  norm_num at e
  rw [n75_o_Q_zero, one_mul, h.symm 1 0] at e
  linear_combination e

/-- Theorem 172 (c), first identity. -/
lemma c1 (h : n75_o_Rel u G P τ) (i : ℤ) :
    G i (i + 2) = (n75_o_Q u (1 + i) - 1) * G (i + 1) (i + 2) + 2 * P (i + 2) := by
  have e := h.R1 i (i + 2)
  rw [show i + 2 - 1 = i + 1 by ring, h.symm (i + 2) (i + 1)] at e
  linear_combination e

/-- Theorem 172 (c), second identity. -/
lemma c2 (h : n75_o_Rel u G P τ) :
    G 1 1 = (u : R) ^ 2 * ((u : R) ^ 3 - 1) * ((u : R) ^ 2 - 1) * G 2 3 -
      (1 + (u : R) ^ 3) * G 1 2 + 2 * P 1 + 2 * (u : R) ^ 3 * P 2 + 2 * (u : R) ^ 5 * P 3 := by
  have r1 := h.R1 1 1
  have r2 := h.R1 0 3
  have r3 := h.R1 1 2
  have c := h.c1 1
  norm_num at r1 r2 r3 c
  rw [h.symm 2 1, h.symm 3 0] at r1
  rw [h.symm 3 1] at r3
  have q1 : n75_o_Q u 1 = (u : R) := by simpa using n75_o_Q_nat u 1
  have q2 : n75_o_Q u 2 = (u : R) ^ 2 := by simpa using n75_o_Q_nat u 2
  rw [q2] at r1 r3 c
  rw [q1] at r2
  linear_combination r1 + (u : R) ^ 2 * r2 + (u : R) ^ 3 * r3 +
    (u : R) ^ 2 * ((u : R) ^ 3 - 1) * c

/-- Theorem 172 (b) for `s = 0`. -/
lemma b0 (h : n75_o_Rel u G P τ) (k : ℤ) : n75_o_inS u P (G (-k) k - τ 0 k * G 0 0) := by
  have hstep : ∀ k : ℤ, n75_o_inS u P (G (-k) k + n75_o_Q u (1 + k) * G (-(k + 2)) (k + 2)) :=
    fun k ↦ by
      rw [show -(k + 2) = -k - 2 by ring, h.a]
      refine n75_o_inS_add (n75_o_inS_two_mul (n75_o_inS_P h.RP _)) ?_
      rw [mul_assoc]
      exact n75_o_inS_two_mul (n75_o_inS_mul (n75_o_Q_mem _ _) (n75_o_inS_P h.RP _))
  let D : ℤ → R := fun k ↦ G (-k) k - τ 0 k * G 0 0
  have up : ∀ k, n75_o_inS u P (D k) → n75_o_inS u P (D (k + 2)) := fun k hk ↦ by
    have e : D (k + 2) = n75_o_Q u (-(1 + k)) *
        ((G (-k) k + n75_o_Q u (1 + k) * G (-(k + 2)) (k + 2)) - D k) := by
      simp only [D, h.τ0, show -(k + 1) = -(1 + k) by ring]
      have := n75_o_Q_neg_mul u (1 + k)
      linear_combination (-(G (-(k + 2)) (k + 2))) * this
    rw [e]
    exact n75_o_inS_mul (n75_o_Q_mem _ _) (n75_o_inS_sub (hstep k) hk)
  have down : ∀ k, n75_o_inS u P (D (k + 2)) → n75_o_inS u P (D k) := fun k hk ↦ by
    have e : D k = (G (-k) k + n75_o_Q u (1 + k) * G (-(k + 2)) (k + 2)) -
        n75_o_Q u (1 + k) * D (k + 2) := by
      simp only [D, h.τ0, show -(k + 1) = -(1 + k) by ring]
      have := n75_o_Q_neg_mul u (1 + k)
      linear_combination (τ 0 k * G 0 0) * this
    rw [e]
    exact n75_o_inS_sub (hstep k) (n75_o_inS_mul (n75_o_Q_mem _ _) hk)
  have d0 : n75_o_inS u P (D 0) := by
    have : D 0 = 0 := by simp [D, h.τ00]
    rw [this]; exact_mod_cast n75_o_inS_int (u := u) (P := P) 0
  have d1 : n75_o_inS u P (D 1) := by
    simp only [D, h.τ01, zero_mul, sub_zero, h.Z1]
    exact n75_o_inS_two_mul (n75_o_inS_P h.RP 1)
  suffices H : ∀ k : ℤ, n75_o_inS u P (D k) ∧ n75_o_inS u P (D (k + 1)) from (H k).1
  intro k
  induction k using Int.induction_on with
  | zero => exact ⟨d0, by simpa using d1⟩
  | succ i ih => exact ⟨ih.2, by rw [show (i : ℤ) + 1 + 1 = i + 2 by ring]; exact up _ ih.1⟩
  | pred i ih =>
    refine ⟨down _ (by rw [show -(i : ℤ) - 1 + 2 = -i + 1 by ring]; exact ih.2), ?_⟩
    rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1

/-- Theorem 172 (b): for `s = −(i + j) ≥ 0`, `𝔉(2i, 2j) − (−1)^s T_s(−i; 1/q)𝔉(0, 0) ∈ 𝒮`. -/
lemma b (h : n75_o_Rel u G P τ) (s : ℕ) :
    ∀ i j : ℤ, -(i + j) = s → n75_o_inS u P (G i j - (-1) ^ s * τ s (-i) * G 0 0) := by
  induction s with
  | zero =>
    intro i j hij
    obtain rfl : j = -i := by omega
    have := h.b0 (-i)
    simpa using this
  | succ s ih =>
    intro i j hij
    have h1 := ih (i + 1) j (by push_cast at hij ⊢; omega)
    have h2 := ih (i + 2) (j - 1) (by push_cast at hij ⊢; omega)
    have e := h.R1 i j
    have hT := h.τs s (-i)
    rw [show -(-i - 1) = 1 + i by ring, show -i - 1 = -(i + 1) by ring,
      show -i - 2 = -(i + 2) by ring] at hT
    have key : G i j - (-1) ^ (s + 1) * τ (s + 1) (-i) * G 0 0 =
        2 * P j + n75_o_Q u (1 + i) * (G (i + 2) (j - 1) - (-1) ^ s * τ s (-(i + 2)) * G 0 0) -
        (G (i + 1) j - (-1) ^ s * τ s (-(i + 1)) * G 0 0) := by
      rw [hT, pow_succ]
      linear_combination e
    rw [key]
    refine n75_o_inS_sub (n75_o_inS_add ?_ (n75_o_inS_mul (n75_o_Q_mem _ _) h2)) h1
    exact n75_o_inS_two_mul (n75_o_inS_P h.RP j)

end n75_o_Rel

end MockTheta.N75
