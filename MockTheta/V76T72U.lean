module

public import MockTheta.Theorem72
public import QSeries.Identities.JacobiTheta
import Mathlib.Tactic

/-!
# Theorem 72 (v76): `Υ_i` on all of `ℤ`

`β_n` on `ℤ`: `β_n = Σ_{m=0}^{n} q^{−m(m+1)/2}` for `n ≥ 0`, `β₋₁ = 0`, `β_{−n−2} = −β_n`; it is the
sequence with `β_n − β_{n−1} = q^{−n(n+1)/2}` for all `n` (`betaZ_sub`). For `i ∈ ℤ`,
`Υ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}·β_{j+i−1}/(q;q)_j` (`UpsZ`; for `i ≥ 0` the `Υ_i` of v73,
`UpsZ_nat`). Here: the recurrence `L(Υ)_i = 0` for every `i ∈ ℤ` (Theorem 72 (b)).
-/

@[expose] public section

open Finset Filter WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.V76

open Theorem31 PropN V73 QSeries.Identities

variable {K : Type*} [Field K] {Q : K⸨X⸩} {d : ℤ}

/-- `β_n` on `ℤ`. -/
noncomputable def betaZ (Q : K⸨X⸩) (n : ℤ) : K⸨X⸩ :=
  if -1 ≤ n then wS Q 1 (n + 1).toNat else -wS Q 1 (-n - 1).toNat

lemma choose_two_succ_eq_zTri (m : ℕ) : (((m + 1).choose 2 : ℕ) : ℤ) = zTri m := by
  have h1 := zTri_mul_two (m : ℤ)
  have h2 : (((m + 1).choose 2 : ℕ) : ℤ) * 2 = (m + 1) * m := by
    have := choose_two_cast (m + 1); push_cast at this; linarith
  nlinarith

lemma wS_one_succ (Q : K⸨X⸩) (m : ℕ) : wS Q 1 (m + 1) = wS Q 1 m + Q ^ (-zTri m) := by
  rw [wS_succ, one_pow, one_mul, choose_two_succ_eq_zTri]

/-- `β_n − β_{n−1} = q^{−n(n+1)/2}` for every `n ∈ ℤ`. -/
lemma betaZ_sub (Q : K⸨X⸩) (n : ℤ) : betaZ Q n - betaZ Q (n - 1) = Q ^ (-zTri n) := by
  rcases le_or_gt 0 n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    simp only [betaZ, show (-1 : ℤ) ≤ m by omega, show (-1 : ℤ) ≤ m - 1 by omega, ↓reduceIte,
      show ((m : ℤ) + 1).toNat = m + 1 by omega, show ((m : ℤ) - 1 + 1).toNat = m by omega,
      wS_one_succ]
    ring
  · rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | h'
    · simp [betaZ, wS, zTri]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      subst hm
      simp only [betaZ, show ¬((-1 : ℤ) ≤ -(m : ℤ) - 1 - 1) by omega,
        show ((-1 : ℤ) ≤ -(m : ℤ) - 1) ↔ m = 0 by omega, ↓reduceIte,
        show (-(-(m : ℤ) - 1 - 1) - 1).toNat = m + 1 by omega, wS_one_succ,
        zTri_neg_sub_one]
      split_ifs with hm0
      · subst hm0; simp [wS]
      · rw [show (-(-(m : ℤ) - 1) - 1).toNat = m by omega]; ring

lemma betaZ_nat (Q : K⸨X⸩) (n : ℕ) : betaZ Q ((n : ℤ) - 1) = wS Q 1 n := by
  simp only [betaZ, show (-1 : ℤ) ≤ n - 1 by omega, ↓reduceIte,
    show ((n : ℤ) - 1 + 1).toNat = n by omega]

section

variable (hB : IsBase Q d)
include hB

lemma v_betaZ (n : ℤ) : Valued.v (betaZ Q n) ≤ exp (d * zTri n) := by
  have hz : ∀ m : ℕ, Valued.v (wS Q 1 m) ≤ exp (d * zTri ((m : ℤ) - 1)) := fun m ↦ by
    refine (v_wS hB (Or.inl rfl) m).trans (exp_le_exp.mpr ?_)
    have h1 := choose_two_cast m
    have h2 := zTri_mul_two ((m : ℤ) - 1)
    nlinarith [hB.1]
  unfold betaZ
  split_ifs with h
  · refine (hz _).trans (exp_le_exp.mpr ?_)
    rw [show (((n + 1).toNat : ℕ) : ℤ) - 1 = n by omega]
  · rw [Valuation.map_neg]
    refine (hz _).trans (exp_le_exp.mpr ?_)
    have h1 := zTri_mul_two (((-n - 1).toNat : ℕ) - 1 : ℤ)
    have h2 := zTri_mul_two n
    rw [show (((-n - 1).toNat : ℕ) : ℤ) = -n - 1 by omega] at h1 ⊢
    nlinarith [hB.1]

end

/-- `Υ_i = Σ_{j≥0} (−1)ʲQ^{j²+ij}·β_{j+i−1}/(Q;Q)_j` for `i ∈ ℤ`. -/
noncomputable def UpsZ (Q : K⸨X⸩) (i : ℤ) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + i * j) * betaZ Q (j + i - 1) / (Q; Q)_j

section

variable (hB : IsBase Q d)
include hB

lemma hasSum_UpsZ (i : ℤ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + i * j) * betaZ Q (j + i - 1) / (Q; Q)_j)
      (UpsZ Q i) := by
  refine (hB.summable (i ^ 2 + 4) fun j ↦ ?_).hasSum
  rw [map_div₀, map_mul, map_mul, V61.v_sign_pow, one_mul, hB.v_zpow, hB.v_poch, div_one]
  refine (mul_le_mul_right (v_betaZ hB _) _).trans ?_
  rw [← exp_add, exp_le_exp]
  have h1 := zTri_mul_two ((j : ℤ) + i - 1)
  have hd := hB.1
  have : (j : ℤ) - (i ^ 2 + 4) ≤ (j : ℤ) ^ 2 + i * j - zTri ((j : ℤ) + i - 1) := by
    nlinarith [sq_nonneg ((j : ℤ) - 2), sq_nonneg (i - 1)]
  nlinarith

/-- `Σ_j (−1)ʲQ^{j(j+1)/2}/(Q;Q)_j = (Q;Q)∞` (Euler). -/
lemma hasSum_euler_Q :
    HasSum (fun j : ℕ ↦ (-1) ^ j * Q ^ zTri j / (Q; Q)_j) ((Q; Q)_∞) := by
  convert hasSum_qPochhammerInf Q hB.isTopNil using 1
  funext j
  rw [qPochhammerInfInner, bInv_eq_inv (hB.poch_ne_zero j)]
  have e : (Q : K⸨X⸩) ^ zTri j = Q ^ j * Q ^ j.choose 2 := by
    rw [← pow_add, ← zpow_natCast]
    congr 1
    have h1 := zTri_mul_two (j : ℤ)
    have h2 := choose_two_cast j
    push_cast
    nlinarith
  rw [e, neg_pow Q j]
  ring

/-- **Theorem 72 (b)** for `Υ`: `Υ_i − Υ_{i+1} + Q^{i+1}Υ_{i+2} = 0` for every `i ∈ ℤ`. -/
lemma L_UpsZ (i : ℤ) : UpsZ Q i - UpsZ Q (i + 1) + Q ^ (i + 1) * UpsZ Q (i + 2) = 0 := by
  have hne := hB.ne_zero
  have hE := hasSum_euler_Q hB
  have h0 := hasSum_UpsZ hB i
  have h1 := hasSum_UpsZ hB (i + 1)
  have h2 := hasSum_UpsZ hB (i + 2)
  -- the first piece
  have hF : HasSum (fun j : ℕ ↦ (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + i * j) * (1 - Q ^ j) *
      betaZ Q (j + i - 1) / (Q; Q)_j)
      (-(Q ^ (i + 1) * UpsZ Q (i + 2)) + Q ^ (-zTri i) * (Q; Q)_∞) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, CharP.cast_eq_zero, pow_zero, sub_self, mul_zero,
      zero_mul, zero_div, sub_zero]
    convert (h2.mul_left (Q ^ (i + 1))).neg.add (hE.mul_left (Q ^ (-zTri i))) using 1
    funext m
    have hb := betaZ_sub Q ((m : ℤ) + i + 1)
    rw [show (m : ℤ) + i + 1 - 1 = m + i by ring] at hb
    have e1 : Q ^ ((((m + 1 : ℕ) : ℤ)) ^ 2 + i * ((m + 1 : ℕ) : ℤ)) =
        Q ^ (i + 1) * Q ^ ((m : ℤ) ^ 2 + (i + 2) * m) := by
      rw [← zpow_add₀ hne]; congr 1; push_cast; ring
    have e2 : Q ^ (i + 1) * Q ^ ((m : ℤ) ^ 2 + (i + 2) * m) * Q ^ (-zTri ((m : ℤ) + i + 1)) =
        Q ^ (-zTri i) * Q ^ zTri (m : ℤ) := by
      rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
      congr 1
      have h1 := zTri_mul_two ((m : ℤ) + i + 1)
      have h2 := zTri_mul_two (m : ℤ)
      have h3 := zTri_mul_two i
      nlinarith
    have hb' : betaZ Q ((((m + 1 : ℕ) : ℤ)) + i - 1) = betaZ Q ((m : ℤ) + i) := by
      congr 1; push_cast; ring
    have hb'' : betaZ Q ((m : ℤ) + (i + 2) - 1) = betaZ Q ((m : ℤ) + i + 1) := by
      congr 1; ring
    rw [e1, hb', hb'', qPochhammer_succ', pow_succ (-1 : K⸨X⸩)]
    have h3 := hB.poch_ne_zero m
    have h4 : (1 : K⸨X⸩) - Q * Q ^ m ≠ 0 := by
      have := hB.poch_ne_zero (m + 1)
      rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    have e2' : Q ^ (-zTri i) * ((-1) ^ m * Q ^ zTri (m : ℤ) / (Q; Q)_m) =
        (-1) ^ m * (Q ^ (i + 1) * Q ^ ((m : ℤ) ^ 2 + (i + 2) * m) *
          Q ^ (-zTri ((m : ℤ) + i + 1))) / (Q; Q)_m := by rw [e2]; ring
    rw [e2']
    have hb2 : betaZ Q ((m : ℤ) + i) = betaZ Q ((m : ℤ) + i + 1) - Q ^ (-zTri ((m : ℤ) + i + 1)) :=
      by linear_combination -hb
    rw [hb2, pow_succ' Q m]
    field_simp
    ring
  -- the difference `A_i − A_{i+1}`
  have hD := hF.sub (hE.mul_left (Q ^ (-zTri i)))
  have := (h0.sub h1).unique (hD.congr_fun fun j ↦ by
    have hb := betaZ_sub Q ((j : ℤ) + i)
    rw [show (j : ℤ) + i - 1 = j + i - 1 by ring] at hb
    have e : Q ^ ((j : ℤ) ^ 2 + (i + 1) * j) * Q ^ (-zTri ((j : ℤ) + i)) =
        Q ^ (-zTri i) * Q ^ zTri (j : ℤ) := by
      rw [← zpow_add₀ hne, ← zpow_add₀ hne]
      congr 1
      have h1 := zTri_mul_two ((j : ℤ) + i)
      have h2 := zTri_mul_two (j : ℤ)
      have h3 := zTri_mul_two i
      nlinarith
    have ej : Q ^ ((j : ℤ) ^ 2 + (i + 1) * j) = Q ^ ((j : ℤ) ^ 2 + i * j) * Q ^ j := by
      rw [← zpow_natCast, ← zpow_add₀ hne]; congr 1; ring
    have hb2 : betaZ Q ((j : ℤ) + (i + 1) - 1) =
        betaZ Q ((j : ℤ) + i - 1) + Q ^ (-zTri ((j : ℤ) + i)) :=
      by rw [show (j : ℤ) + (i + 1) - 1 = j + i by ring]; linear_combination hb
    have e' : Q ^ (-zTri i) * ((-1) ^ j * Q ^ zTri (j : ℤ) / (Q; Q)_j) =
        (-1) ^ j * (Q ^ ((j : ℤ) ^ 2 + (i + 1) * j) * Q ^ (-zTri ((j : ℤ) + i))) / (Q; Q)_j := by
      rw [e]; ring
    rw [hb2, e']
    have := hB.poch_ne_zero j
    rw [ej]
    field_simp
    ring)
  linear_combination this

omit hB in
/-- For `i ≥ 0`, `Υ_i` is the `Υ_i` of v73 (`MockTheta.V73.UpsV`). -/
lemma UpsZ_nat (i : ℕ) : UpsZ Q i = UpsV Q i := by
  rw [UpsZ, UpsV, NN]
  refine tsum_congr fun j ↦ ?_
  rw [NNt, show ((j : ℤ) + i - 1) = ((j + i : ℕ) : ℤ) - 1 by push_cast; ring, betaZ_nat,
    show (j : ℤ) ^ 2 + (i : ℤ) * j = ((j ^ 2 + i * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- **Theorem 72 (b)** (v76): `L(Υ)_i = Υ_i − Υ_{i+1} + q^{i+1}Υ_{i+2} = 0` for every `i ∈ ℤ`,
and the same for `ν`.

Scope: Laurent series over a field `K` (`X`-adic topology) in a base `Q` with `v(Q) = exp(−d)`,
`d > 0` (`IsBase`; `q = Q`); `Υ_i` is `UpsZ` with `β_n` on `ℤ` as `betaZ`, `ν_i` is `nuZ`; the
analytic statement for complex `|q| < 1` is the same identity of convergent series and is not
stated separately.
[formalises: v76 Theorem 72 (b)] -/
theorem theorem72_b (i : ℤ) :
    UpsZ Q i - UpsZ Q (i + 1) + Q ^ (i + 1) * UpsZ Q (i + 2) = 0 ∧
      nuZ Q i - nuZ Q (i + 1) + Q ^ (i + 1) * nuZ Q (i + 2) = 0 :=
  ⟨L_UpsZ hB i, L_nuZ hB i⟩

end

end MockTheta.V76
