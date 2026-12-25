module

public import MockTheta.BlrRadialCone
public import MockTheta.BlrP207
import Mathlib.Tactic

/-!
# v197 Corollary 58 (a), (b)

(a) `A′₀ = 𝔖₀`, `A′₋₁ = 𝔖₁ − 1` (`bld_Ap_eq_Sf`), and with the three-term relation
(Lemma P207 (ii), `blb_P207_ii`) every `A′_j`, `j ∈ ℤ`, is `a_j(Q)𝔖₀ + b_j(Q)𝔖₁ + c_j(Q)` with
polynomials `a_j, b_j, c_j ∈ ℤ[Q]`; by Lemma P207 (iv) (`blb_P207_iv`) the lattice value
`u_j = Ĝ(−Q^j) = ½Q^{−j}A′_j` is then `𝔞_j𝔖₀ + 𝔟_j𝔖₁ + 𝔠_j`, `𝔞_j = ½Q^{−j}a_j(Q)` etc.
(b) `P₁ = −½𝔖₀`, `P₃ = ½ − ½𝔖₁` (`corollary58_b`).

The triples `(a_j, b_j, c_j)` come from the relation run upwards for `j ≥ 0`,
`A′_{n+2} = Q^{n+2}(A′_n − A′_{n+1} + 2)`, and downwards for `j ≤ −1`,
`A′_{−n−3} = Q^{n+1}A′_{−n−1} + A′_{−n−2} − 2`; neither direction divides by a power of `Q`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology
open MockTheta.ZS

variable {K : Type*} [Field K]

/-- Triples `(a, b, c)` of polynomials in `Q` with integer coefficients. -/
abbrev bld_tri := Polynomial ℤ × Polynomial ℤ × Polynomial ℤ

/-- The constant triple `(0, 0, 2)`. -/
noncomputable def bld_tri2 : bld_tri := (0, 0, 2)

/-- `(a_n, b_n, c_n)` for `j = n ≥ 0`. -/
noncomputable def bld_up : ℕ → bld_tri
  | 0 => (1, 0, 0)
  | 1 => (Polynomial.X : Polynomial ℤ) • ((0, 1, -1) - (1, 0, 0) + bld_tri2)
  | n + 2 => (Polynomial.X : Polynomial ℤ) ^ (n + 2) • (bld_up n - bld_up (n + 1) + bld_tri2)

/-- `(a_j, b_j, c_j)` for `j = −1 − n ≤ −1`. -/
noncomputable def bld_dn : ℕ → bld_tri
  | 0 => (0, 1, -1)
  | 1 => (1, 0, 0) + (0, 1, -1) - bld_tri2
  | n + 2 => (Polynomial.X : Polynomial ℤ) ^ (n + 1) • bld_dn n + bld_dn (n + 1) - bld_tri2

/-- `(a_j, b_j, c_j)` for `j ∈ ℤ`. -/
noncomputable def bld_abc : ℤ → bld_tri
  | Int.ofNat n => bld_up n
  | Int.negSucc n => bld_dn n

/-- A polynomial in `Q` evaluated at `Q = s²` in `K[[s]]`. -/
noncomputable def bld_evQ (p : Polynomial ℤ) : K⟦X⟧ :=
  p.eval₂ (Int.castRingHom K⟦X⟧) (X ^ 2)

/-- `a(Q)𝔖₀ + b(Q)𝔖₁ + c(Q)`. -/
noncomputable def bld_evT (t : bld_tri) : K⟦X⟧ :=
  bld_evQ t.1 * bld_Sf K 0 + bld_evQ t.2.1 * bld_Sf K 1 + bld_evQ t.2.2

lemma bld_evT_add (t u : bld_tri) : (bld_evT (t + u) : K⟦X⟧) = bld_evT t + bld_evT u := by
  simp only [bld_evT, bld_evQ, Prod.fst_add, Prod.snd_add, Polynomial.eval₂_add]; ring

lemma bld_evT_sub (t u : bld_tri) : (bld_evT (t - u) : K⟦X⟧) = bld_evT t - bld_evT u := by
  simp only [bld_evT, bld_evQ, Prod.fst_sub, Prod.snd_sub, Polynomial.eval₂_sub]; ring

lemma bld_evT_X_pow_smul (k : ℕ) (t : bld_tri) :
    (bld_evT ((Polynomial.X : Polynomial ℤ) ^ k • t) : K⟦X⟧) = X ^ (2 * k) * bld_evT t := by
  simp only [bld_evT, bld_evQ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, ← pow_mul, mul_comm 2 k]; ring

lemma bld_evT_two : (bld_evT bld_tri2 : K⟦X⟧) = 2 := by
  simp [bld_evT, bld_evQ, bld_tri2]

lemma bld_evT_base : (bld_evT ((1, 0, 0) : bld_tri) : K⟦X⟧) = Ap 0 ∧
    (bld_evT ((0, 1, -1) : bld_tri) : K⟦X⟧) = Ap (-1) := by
  obtain ⟨e0, e1⟩ := bld_Ap_eq_Sf (K := K)
  simp [bld_evT, bld_evQ, e0, e1, sub_eq_add_neg]

lemma bld_Ap_up (n : ℕ) : (Ap (n : ℤ) : K⟦X⟧) = bld_evT (bld_up n) ∧
    (Ap ((n + 1 : ℕ) : ℤ) : K⟦X⟧) = bld_evT (bld_up (n + 1)) := by
  obtain ⟨b0, b1⟩ := bld_evT_base (K := K)
  induction n with
  | zero =>
    refine ⟨by simpa [bld_up] using b0.symm, ?_⟩
    have h := blb_P207_ii (K := K) 0
    norm_num at h
    rw [bld_up, ← pow_one (Polynomial.X : Polynomial ℤ), bld_evT_X_pow_smul 1, bld_evT_add,
      bld_evT_sub, b0, b1, bld_evT_two]
    simpa using h
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := blb_P207_ii (K := K) ((n : ℤ) + 1)
    rw [show (-((n : ℤ) + 1 + 1)).toNat = 0 by omega,
      show ((n : ℤ) + 1 + 1).toNat = n + 2 by omega] at h
    rw [show (n + 1 + 1 : ℕ) = n + 2 from rfl, bld_up, bld_evT_X_pow_smul, bld_evT_add, bld_evT_sub,
      bld_evT_two, ← ih.1, ← ih.2]
    simp only [mul_zero, pow_zero, one_mul] at h
    convert h using 3 <;> push_cast <;> ring_nf

lemma bld_Ap_dn (n : ℕ) : (Ap (Int.negSucc n) : K⟦X⟧) = bld_evT (bld_dn n) ∧
    (Ap (Int.negSucc (n + 1)) : K⟦X⟧) = bld_evT (bld_dn (n + 1)) := by
  obtain ⟨b0, b1⟩ := bld_evT_base (K := K)
  induction n with
  | zero =>
    refine ⟨by simpa [bld_dn] using b1.symm, ?_⟩
    have h := blb_P207_ii (K := K) (-1)
    norm_num at h
    rw [bld_dn, bld_evT_sub, bld_evT_add, b0, b1, bld_evT_two]
    rw [show Int.negSucc (0 + 1) = -2 by rfl]
    linear_combination -h
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := blb_P207_ii (K := K) (-((n : ℤ) + 2))
    rw [show (-(-((n : ℤ) + 2) + 1)).toNat = n + 1 by omega,
      show (-((n : ℤ) + 2) + 1).toNat = 0 by omega] at h
    rw [show (n + 1 + 1 : ℕ) = n + 2 from rfl, bld_dn, bld_evT_sub, bld_evT_add,
      bld_evT_X_pow_smul, bld_evT_two, ← ih.1, ← ih.2]
    rw [show -((n : ℤ) + 2) + 1 = Int.negSucc n by omega,
      show -((n : ℤ) + 2) - 1 = Int.negSucc (n + 2) by omega,
      show -((n : ℤ) + 2) = Int.negSucc (n + 1) by omega] at h
    simp only [mul_zero, pow_zero, one_mul] at h
    linear_combination -h

/-- Every `A′_j` is `a_j(Q)𝔖₀ + b_j(Q)𝔖₁ + c_j(Q)`. -/
lemma bld_Ap_abc (j : ℤ) : (Ap j : K⟦X⟧) = bld_evT (bld_abc j) := by
  rcases j with n | n
  · exact (bld_Ap_up n).1
  · exact (bld_Ap_dn n).1

/-- **Corollary 58 (a)** (v197): `A′₀ = 𝔖₀` and `A′₋₁ = 𝔖₁ − 1`; so every lattice value `u_j`,
`j ∈ ℤ`, is `𝔞_j𝔖₀ + 𝔟_j𝔖₁ + 𝔠_j` with Laurent polynomials `𝔞_j, 𝔟_j, 𝔠_j` in `Q` given by the
three-term relation.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `A′_j` is `Ap j`, `𝔖_c` is `bld_Sf K c`
(`𝔖₀ = Σ Q^{n+1}(Q)_n h_n`, `𝔖₁ = Σ Q^{n+1}(Q)_n h_{n+1}`), `u_j` is `Ĝ(−Q^j)` of Theorem 94 (b)
of v92 through `blb_Ghat j = Q^{j+c_j}u_j` (`c_j = j²` for `j < 0`, else `0`; Lemma P207 (iv)).
The Laurent polynomials are explicit: `(a_j, b_j, c_j) = bld_abc j ∈ ℤ[Q]³` (from the three-term
relation, `bld_up`, `bld_dn`) and `𝔞_j = ½Q^{−j}a_j(Q)`, `𝔟_j = ½Q^{−j}b_j(Q)`,
`𝔠_j = ½Q^{−j}c_j(Q)`; the statement for `u_j` is multiplied by `Q^{j+c_j}` so that no negative
power occurs. Moreover `A′_j = a_j(Q)𝔖₀ + b_j(Q)𝔖₁ + c_j(Q)` itself. Nothing omitted. -/
theorem corollary58_a : ((Ap 0 : K⟦X⟧) = bld_Sf K 0 ∧ (Ap (-1) : K⟦X⟧) = bld_Sf K 1 - 1) ∧
    ∀ j : ℤ, (Ap j : K⟦X⟧) = bld_evT (bld_abc j) ∧
      blb_Ghat (K := K) j = (2⁻¹ : K) • (X ^ (2 * blb_c j) * bld_evT (bld_abc j)) := by
  refine ⟨bld_Ap_eq_Sf, fun j ↦ ⟨bld_Ap_abc j, ?_⟩⟩
  rw [blb_P207_iv, bld_Ap_abc]

/-- **Corollary 58** (v197), parts (a) and (b): `A′₀ = 𝔖₀`, `A′₋₁ = 𝔖₁ − 1` and every lattice
value `u_j` is `𝔞_j𝔖₀ + 𝔟_j𝔖₁ + 𝔠_j` with Laurent polynomials in `Q` from the three-term
relation; `P₁ = −½𝔖₀`, `P₃ = ½ − ½𝔖₁`.

Scope: in `K[[s]]` (`K` a field with `2 ≠ 0`, needed for (b) only; (a) holds for every field,
`corollary58_a`), `Q = s²`; (a) as in `corollary58_a` (`𝔞_j = ½Q^{−j}a_j(Q)` etc. with
`(a_j, b_j, c_j) = bld_abc j ∈ ℤ[Q]³`, the `u_j` statement multiplied by `Q^{j+c_j}`), (b) as in
`corollary58_b` (`P₁ = Nminus 3 1`, `P₃ = Nminus 1 1`, given Theorem 103 `theorem103`, as in
v197). Part (c) and the whole corollary are `V152.corollary58_c`, `V152.corollary58_whole` in
`K197C58.lean` (they need Corollary 27 of v151).

[formalises: v197 Corollary 58 (a)]
[formalises: v197 Corollary 58 (b)] -/
theorem corollary58 (h2 : (2 : K) ≠ 0) :
    (((Ap 0 : K⟦X⟧) = bld_Sf K 0 ∧ (Ap (-1) : K⟦X⟧) = bld_Sf K 1 - 1) ∧
      ∀ j : ℤ, (Ap j : K⟦X⟧) = bld_evT (bld_abc j) ∧
        blb_Ghat (K := K) j = (2⁻¹ : K) • (X ^ (2 * blb_c j) * bld_evT (bld_abc j))) ∧
    2 * (Nminus 3 1 : K⟦X⟧) = -bld_Sf K 0 ∧ 2 * (Nminus 1 1 : K⟦X⟧) = 1 - bld_Sf K 1 :=
  ⟨corollary58_a, corollary58_b h2⟩

end MockTheta.BlrRadial
