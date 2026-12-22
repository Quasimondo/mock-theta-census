module

import Mathlib.Tactic
public import RogersRamanujan.NumberTheory.QTheory.Basic

/-!
# Bailey pairs of v132–v134: Lemma P107, the pair I(3), Rogers' pair of modulus 14

`B_n(γ) = Σ_{j=0}^{n} γ_j·[2n; n−j]_Q` (`bp_B`). Lemma P107 (v132): the map `L` (`bp_L`),
`(Lγ)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1}` with `T_n = Σ_{k≤n} Q^{−k²}γ_k`, satisfies
`B_n(Lγ) = Qⁿ·B_n(γ)`. Theorem 128 (v133): the Bailey pair I(3), `B_n(α) = (−r; Q)_n` with
`Q = r²`, proved by the recurrence method of v133 §2: Lemma P107 turns multiplication by `Qⁿ`
into `L`, relation (2) turns the shift `n → n − 1` into `α ↦ α − L(κα) + L²α`, and the explicit
sequences `Lα`, `L²α` (v132 §3 Steps 1, 2) give the identity `(E_n)`. Theorem 127 (i) (v132)
follows, and Theorem 129 (i), (ii) (v134) by the same method for the pair `η`.

The explicit sequences are written with `s_m = (−1)^{⌊m/2⌋}` (`bp_s`) and monomials
`r^{(am²+bm+c)/2}` (`bp_P`), resp. `Q^{(am²+2bm+c)/4}` (`bp_R`); the identities between them are
checked by splitting `n` into `2j` and `2j + 1` (tactics `bp_crunch`, `bp_crunchQ`).
-/

open Finset

@[expose] public section

namespace MockTheta.Bailey13

section
variable {R : Type*} [CommRing R]

lemma bp_qChoose_rel (q : R) (N k : ℕ) :
    qChoose q N k * (1 - q ^ (N - k)) = qChoose q N (k + 1) * (1 - q ^ (k + 1)) := by
  have h1 := qChoose_succ_succ (q := q) (n := N) (k := k)
  have h2 := qChoose_succ_succ' (q := q) (n := N) (k := k)
  linear_combination h2 - h1

lemma bp_absorb (q : R) {N k : ℕ} (h : k ≤ N) :
    qChoose q (N + 1) (k + 1) * (1 - q ^ (k + 1)) = qChoose q N k * (1 - q ^ (N + 1)) := by
  have h1 := qChoose_succ_succ (q := q) (n := N) (k := k)
  have rel := bp_qChoose_rel q N k
  have hp : q ^ (k + 1) * q ^ (N - k) = q ^ (N + 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination (1 - q ^ (k + 1)) * h1 - q ^ (k + 1) * rel - qChoose q N k * hp

lemma bp_shift2 (q : R) {N k : ℕ} (h : k ≤ N) :
    qChoose q (N + 2) (k + 1) * ((1 - q ^ (k + 1)) * (1 - q ^ (N + 1 - k))) =
      qChoose q N k * ((1 - q ^ (N + 1)) * (1 - q ^ (N + 2))) := by
  have A2 := bp_absorb q (N := N + 1) (k := k) (by omega)
  have A1 := bp_absorb q h
  have rel := bp_qChoose_rel q (N + 1) k
  linear_combination (1 - q ^ (N + 1 - k)) * A2 + (1 - q ^ (N + 2)) * (rel + A1)

end

variable {K : Type*} [Field K]

/-- `B_n(γ) = Σ_{j=0}^{n} γ_j·[2n; n−j]_Q`. -/
def bp_B (Q : K) (γ : ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ range (n + 1), γ j * qChoose Q (2 * n) (n - j)

lemma bp_rel2 (Q : K) (γ : ℕ → K) (m : ℕ) :
    (1 - Q ^ (2 * m + 1)) * (1 - Q ^ (2 * m + 2)) * bp_B Q γ m =
      ∑ j ∈ range (m + 2), γ j * ((1 - Q ^ (m + 1 - j)) * (1 - Q ^ (m + 1 + j))) *
        qChoose Q (2 * (m + 1)) (m + 1 - j) := by
  rw [sum_range_succ, show m + 1 - (m + 1) = 0 by omega, pow_zero, sub_self, zero_mul,
    mul_zero, zero_mul, add_zero, bp_B, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ m := by simp at hj; omega
  have := bp_shift2 Q (N := 2 * m) (k := m - j) (by omega)
  rw [show m - j + 1 = m + 1 - j by omega, show 2 * m + 1 - (m - j) = m + 1 + j by omega,
    show 2 * m + 2 = 2 * (m + 1) by ring] at this
  rw [show 2 * m + 2 = 2 * (m + 1) by ring]
  linear_combination -(γ j) * this

/-- `bp_S Q γ m = Σ_{k<m} Q^{−k²}γ_k`, so `T_n = bp_S Q γ (n + 1)` and `T_{n−1} = bp_S Q γ n`. -/
def bp_S (Q : K) (γ : ℕ → K) (m : ℕ) : K := ∑ k ∈ range m, Q ^ (-((k : ℤ) ^ 2)) * γ k

/-- The map `L` of Lemma P107: `(Lγ)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1}` (`T_{−1} = 0`). -/
def bp_L (Q : K) (γ : ℕ → K) (n : ℕ) : K :=
  Q ^ ((n : ℤ) ^ 2 + n) * bp_S Q γ (n + 1) - Q ^ ((n : ℤ) ^ 2 - n) * bp_S Q γ n

lemma bp_key (Q : K) (hQ : Q ≠ 0) (n : ℕ) : ∀ d k, k + d = n →
    ∑ j ∈ Ico k (n + 1), qChoose Q (2 * n) (n - j) * Q ^ ((j : ℤ) ^ 2 + j)
      - ∑ j ∈ Ico (k + 1) (n + 1), qChoose Q (2 * n) (n - j) * Q ^ ((j : ℤ) ^ 2 - j)
      = Q ^ ((n : ℤ) + (k : ℤ) ^ 2) * qChoose Q (2 * n) (n - k)
  | 0, k, h => by
    subst h
    simp only [add_zero, Nat.Ico_succ_singleton, sum_singleton, Ico_self, sum_empty, sub_zero,
      Nat.sub_self, qChoose_zero]
    ring_nf
  | d + 1, k, h => by
    have ih := bp_key Q hQ n d (k + 1) (by omega)
    rw [sum_eq_sum_Ico_succ_bot (by omega : k < n + 1)
        (fun j ↦ qChoose Q (2 * n) (n - j) * Q ^ ((j : ℤ) ^ 2 + j)),
      sum_eq_sum_Ico_succ_bot (by omega : k + 1 < n + 1)
        (fun j ↦ qChoose Q (2 * n) (n - j) * Q ^ ((j : ℤ) ^ 2 - j))]
    have rel := bp_qChoose_rel Q (2 * n) (n - (k + 1))
    rw [show n - (k + 1) + 1 = n - k by omega, show 2 * n - (n - (k + 1)) = n + k + 1 by omega]
      at rel
    have hA : Q ^ ((k : ℤ) ^ 2 + k) * Q ^ (n + k + 1) = Q ^ ((n : ℤ) + ((k + 1 : ℕ) : ℤ) ^ 2) := by
      rw [← zpow_natCast, ← zpow_add₀ hQ]; congr 1; push_cast; ring
    have hB : Q ^ ((k : ℤ) ^ 2 + k) * Q ^ (n - k) = Q ^ ((n : ℤ) + (k : ℤ) ^ 2) := by
      rw [← zpow_natCast, ← zpow_add₀ hQ]; congr 1; push_cast [show k ≤ n by omega]; ring
    have hC : Q ^ (((k + 1 : ℕ) : ℤ) ^ 2 - ((k + 1 : ℕ) : ℤ)) = Q ^ ((k : ℤ) ^ 2 + k) := by
      congr 1; push_cast; ring
    rw [hC]
    linear_combination ih - Q ^ ((k : ℤ) ^ 2 + k) * rel
      - qChoose Q (2 * n) (n - (k + 1)) * hA + qChoose Q (2 * n) (n - k) * hB

theorem bp_P107 (Q : K) (hQ : Q ≠ 0) (γ : ℕ → K) (n : ℕ) :
    bp_B Q (bp_L Q γ) n = Q ^ n * bp_B Q γ n := by
  set c : ℕ → K := fun j ↦ qChoose Q (2 * n) (n - j) with hc
  set t : ℕ → K := fun k ↦ Q ^ (-((k : ℤ) ^ 2)) * γ k with ht
  have e1 : bp_B Q (bp_L Q γ) n =
      ∑ j ∈ Ico 0 (n + 1), ∑ k ∈ Ico 0 (j + 1), t k * (c j * Q ^ ((j : ℤ) ^ 2 + j)) -
      ∑ j ∈ Ico 0 (n + 1), ∑ k ∈ Ico 0 j, t k * (c j * Q ^ ((j : ℤ) ^ 2 - j)) := by
    simp only [bp_B, bp_L, bp_S, ← range_eq_Ico, ← sum_sub_distrib, ← sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hc, ht, sum_mul, mul_sum, sub_mul]
    congr 1 <;> refine sum_congr rfl fun k _ ↦ ?_ <;> ring
  rw [e1, ← sum_Ico_Ico_comm, ← sum_Ico_Ico_comm', ← sum_sub_distrib, bp_B, mul_sum, range_eq_Ico]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← mul_sum, ← mul_sum, ← mul_sub]
  have := bp_key Q hQ n (n - k) k (by simp at hk; omega)
  simp only [hc] at this ⊢
  rw [this, ht]
  have h2 : Q ^ (-((k : ℤ) ^ 2)) * Q ^ ((n : ℤ) + (k : ℤ) ^ 2) = Q ^ n := by
    rw [← zpow_add₀ hQ, ← zpow_natCast]; congr 1; ring
  linear_combination (γ k * qChoose Q (2 * n) (n - k)) * h2

/-- `s_m = (−1)^{⌊m/2⌋}`. -/
def bp_s (m : ℤ) : K := (-1) ^ (m / 2)

/-- `r^{(am²+bm+c)/2}` (integer division; exact for the exponents used here). -/
def bp_P (r : K) (a b c m : ℤ) : K := r ^ ((a * m ^ 2 + b * m + c) / 2)

lemma bp_s_eval (j c : ℤ) : (bp_s (2 * j + c) : K) = (-1) ^ j * bp_s c := by
  rw [bp_s, bp_s, show 2 * j + c = c + j * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero,
    zpow_add₀ (by norm_num), mul_comm]

lemma bp_P_eval {r : K} (hr : r ≠ 0) (a b c ρ j : ℤ) : bp_P r a b c (2 * j + ρ) =
    (r ^ (j ^ 2)) ^ (2 * a) * (r ^ j) ^ (2 * a * ρ + b) * r ^ ((a * ρ ^ 2 + b * ρ + c) / 2) := by
  rw [bp_P, show a * (2 * j + ρ) ^ 2 + b * (2 * j + ρ) + c =
      (a * ρ ^ 2 + b * ρ + c) + (2 * a * j ^ 2 + (2 * a * ρ + b) * j) * 2 by ring,
    Int.add_mul_ediv_right _ _ two_ne_zero, zpow_add₀ hr, zpow_add₀ hr, ← zpow_mul, ← zpow_mul]
  ring_nf

lemma bp_P_eval0 {r : K} (hr : r ≠ 0) (a b c j : ℤ) : bp_P r a b c (2 * j) =
    (r ^ (j ^ 2)) ^ (2 * a) * (r ^ j) ^ b * r ^ (c / 2) := by
  simpa using bp_P_eval hr a b c 0 j

lemma bp_s_eval0 (j : ℤ) : (bp_s (2 * j) : K) = (-1) ^ j := by
  simp [bp_s]

lemma bp_s_num : (bp_s 0 : K) = 1 ∧ (bp_s 1 : K) = 1 ∧ (bp_s (-1) : K) = -1 ∧
    (bp_s 2 : K) = -1 ∧ (bp_s 3 : K) = -1 ∧ (bp_s (-2) : K) = -1 ∧ (bp_s (-3) : K) = 1 := by
  norm_num [bp_s]

lemma bp_Qz (r : K) (z : ℤ) : (r ^ 2) ^ z = r ^ (2 * z) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

lemma bp_Qneg (r : K) (m : ℤ) : (r ^ 2) ^ (-m ^ 2) = bp_P r (-4) 0 0 m := by
  rw [bp_Qz r, bp_P]; congr 1; omega

lemma bp_Qp (r : K) (m : ℤ) : (r ^ 2) ^ (m ^ 2 + m) = bp_P r 4 4 0 m := by
  rw [bp_Qz r, bp_P]; congr 1; omega

lemma bp_Qm (r : K) (m : ℤ) : (r ^ 2) ^ (m ^ 2 - m) = bp_P r 4 (-4) 0 m := by
  rw [bp_Qz r, bp_P]; congr 1; omega

/-- `α` of Theorem 128: `α₀ = 1`, `α_n = s_n r^{n(3n−1)/2} − s_{n−1} r^{n(3n+1)/2}`. -/
def bp_α (r : K) (n : ℕ) : K :=
  if n = 0 then 1 else bp_s n * bp_P r 3 (-1) 0 n - bp_s ((n : ℤ) - 1) * bp_P r 3 1 0 n

lemma bp_Qlin (r : K) (m : ℤ) : (r ^ 2) ^ m = bp_P r 0 4 0 m := by
  rw [bp_Qz r, bp_P]; congr 1; omega

lemma bp_Qlin' (r : K) (m : ℤ) : (r ^ 2) ^ (-m) = bp_P r 0 (-4) 0 m := by
  rw [bp_Qz r, bp_P]; congr 1; omega

/-- Split-free check of an identity between the explicit sequences, after `n = 2j + ρ`. -/
macro "bp_crunch" hr:term : tactic => `(tactic| (
  push_cast
  simp only [sub_eq_add_neg, add_assoc, bp_s_eval, bp_s_eval0, bp_P_eval $hr, bp_P_eval0 $hr]
  norm_num [bp_s_num]
  try field_simp
  try ring))

/-- `α′` of Theorem 127 (i): `α′₀ = 1`, `α′_n = s_n r^{3n(n+1)/2} − s_{n−1} r^{3n(n−1)/2}`. -/
def bp_α₁ (r : K) (n : ℕ) : K :=
  if n = 0 then 1 else bp_s n * bp_P r 3 3 0 n - bp_s ((n : ℤ) - 1) * bp_P r 3 (-3) 0 n

/-- `u_m = s_m(r^{a(m)} − r^{c(m)}) − s_{m+1}r^{b(m)}`, `a(m) = (3m² + 7m + 4)/2`,
`b(m) = (3m² + 9m + 8)/2`, `c(m) = (3m² + 11m + 10)/2` (Theorem 127 (i)). -/
def bp_u (r : K) (m : ℤ) : K :=
  bp_s m * (bp_P r 3 7 4 m - bp_P r 3 11 10 m) - bp_s (m + 1) * bp_P r 3 9 8 m

/-- `α″` of Theorem 127 (i): `α″₀ = 1`, `α″_n = u_{n−2} − u_{n−1}`. -/
def bp_α₂ (r : K) (n : ℕ) : K :=
  if n = 0 then 1 else bp_u r ((n : ℤ) - 2) - bp_u r ((n : ℤ) - 1)

lemma bp_T_α {r : K} (hr : r ≠ 0) (n : ℕ) :
    bp_S (r ^ 2) (bp_α r) (n + 1) = bp_s n * bp_P r (-1) (-1) 0 n := by
  induction n with
  | zero => simp [bp_S, bp_α, bp_s, bp_P]
  | succ n ih =>
    rw [bp_S, Finset.sum_range_succ, ← bp_S, ih, bp_α,
      bp_Qneg r]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

lemma bp_L_α {r : K} (hr : r ≠ 0) (n : ℕ) : bp_L (r ^ 2) (bp_α r) n = bp_α₁ r n := by
  rcases n with _ | n
  · simp [bp_L, bp_S, bp_α, bp_α₁]
  rw [bp_L, bp_T_α hr, bp_T_α hr, bp_α₁, bp_Qp r, bp_Qm r]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

lemma bp_T_α₁ {r : K} (hr : r ≠ 0) (n : ℕ) :
    bp_S (r ^ 2) (bp_α₁ r) (n + 1) = -(bp_s ((n : ℤ) - 1) * bp_P r (-1) (-3) 0 n +
      bp_s ((n : ℤ) - 2) * bp_P r (-1) (-3) 0 ((n : ℤ) - 1) +
      bp_s ((n : ℤ) - 3) * bp_P r (-1) (-3) 0 ((n : ℤ) - 2)) := by
  induction n with
  | zero => norm_num [bp_S, bp_α₁, bp_s, bp_P]
  | succ n ih =>
    rw [bp_S, Finset.sum_range_succ, ← bp_S, ih, bp_α₁,
      bp_Qneg r]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

lemma bp_L_α₁ {r : K} (hr : r ≠ 0) (n : ℕ) : bp_L (r ^ 2) (bp_α₁ r) n = bp_α₂ r n := by
  rcases n with _ | n
  · simp [bp_L, bp_S, bp_α₁, bp_α₂]
  rw [bp_L, bp_T_α₁ hr, bp_T_α₁ hr, bp_α₂, bp_Qp r, bp_Qm r,
    bp_u, bp_u]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

lemma bp_E {r : K} (hr : r ≠ 0) (n : ℕ) :
    ((r ^ 2) ^ (n : ℤ) + (r ^ 2) ^ (-(n : ℤ)) - r⁻¹) * bp_α r n =
      2 * bp_α₁ r n - r⁻¹ * bp_α₂ r n := by
  rcases n with _ | n
  · simp [bp_α, bp_α₁, bp_α₂]; ring
  rw [bp_α, bp_α₁, bp_α₂, bp_Qlin r, bp_Qlin' r, bp_u, bp_u]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

/-- The recurrence step of v133 §2: if `Lγ = γ₁`, `Lγ₁ = γ₂` and
`(Qⁿ + Q⁻ⁿ − l)·γₙ = μ·γ₁ₙ − ν·γ₂ₙ` for all `n`, then `(1 − Q^{2m+1})(1 − Q^{2m+2})·B_m(γ)` is
`B_{m+1}(γ)` times an explicit polynomial in `Q^{m+1}`. -/
lemma bp_recur {Q : K} (hQ : Q ≠ 0) {γ γ₁ γ₂ : ℕ → K} (h1 : ∀ n, bp_L Q γ n = γ₁ n)
    (h2 : ∀ n, bp_L Q γ₁ n = γ₂ n) (l μ ν : K)
    (hE : ∀ n : ℕ, (Q ^ (n : ℤ) + Q ^ (-(n : ℤ)) - l) * γ n = μ * γ₁ n - ν * γ₂ n) (m : ℕ) :
    (1 - Q ^ (2 * m + 1)) * (1 - Q ^ (2 * m + 2)) * bp_B Q γ m =
      (1 + Q ^ (2 * (m + 1)) - l * Q ^ (m + 1) - μ * Q ^ (2 * (m + 1)) +
        ν * Q ^ (3 * (m + 1))) * bp_B Q γ (m + 1) := by
  set b := bp_B Q γ (m + 1) with hbdef
  have hb1 : bp_B Q γ₁ (m + 1) = Q ^ (m + 1) * b := by
    rw [← funext h1]; exact bp_P107 Q hQ _ _
  have hb2 : bp_B Q γ₂ (m + 1) = Q ^ (m + 1) * bp_B Q γ₁ (m + 1) := by
    rw [← funext h2]; exact bp_P107 Q hQ _ _
  have hk : ∑ j ∈ range (m + 2), γ j * (Q ^ (j : ℤ) + Q ^ (-(j : ℤ)) - l) *
        qChoose Q (2 * (m + 1)) (m + 1 - j) =
      μ * bp_B Q γ₁ (m + 1) - ν * bp_B Q γ₂ (m + 1) := by
    simp only [bp_B, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    linear_combination (qChoose Q (2 * (m + 1)) (m + 1 - j)) * hE j
  have h3 := bp_rel2 Q γ m
  have hterm : ∀ j ∈ range (m + 2), γ j * ((1 - Q ^ (m + 1 - j)) * (1 - Q ^ (m + 1 + j))) *
      qChoose Q (2 * (m + 1)) (m + 1 - j) =
      (1 + Q ^ (2 * (m + 1)) - l * Q ^ (m + 1)) * (γ j * qChoose Q (2 * (m + 1)) (m + 1 - j)) -
      Q ^ (m + 1) * (γ j * (Q ^ (j : ℤ) + Q ^ (-(j : ℤ)) - l) *
        qChoose Q (2 * (m + 1)) (m + 1 - j)) := by
    intro j hj
    have hj : j ≤ m + 1 := by simp at hj; omega
    have hab : Q ^ (j : ℤ) * Q ^ (-(j : ℤ)) = 1 := by rw [← zpow_add₀ hQ]; simp
    have ha : Q ^ (m + 1 + j) = Q ^ (m + 1) * Q ^ (j : ℤ) := by rw [zpow_natCast, pow_add]
    have hb : Q ^ (m + 1 - j) = Q ^ (m + 1) * Q ^ (-(j : ℤ)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hQ]; congr 1; push_cast [hj]; ring
    have hc : Q ^ (2 * (m + 1)) = Q ^ (m + 1) * Q ^ (m + 1) := by rw [← pow_add]; ring_nf
    rw [ha, hb, hc]
    linear_combination (γ j * qChoose Q (2 * (m + 1)) (m + 1 - j) * Q ^ (m + 1) *
      Q ^ (m + 1)) * hab
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← mul_sum, hk, hb2, hb1] at h3
  change _ = _ * b - _ at h3
  rw [h3]; ring

/-- `r` is non-zero and not a root of unity. -/
def bp_Gen (r : K) : Prop := r ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → r ^ j ≠ 1

theorem bp_thm128_field {r : K} (hr : bp_Gen r) (n : ℕ) :
    bp_B (r ^ 2) (bp_α r) n = qPochhammer (-r) (r ^ 2) n := by
  have hr0 := hr.1
  have hQ : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  induction n with
  | zero => simp [bp_B, bp_α, qPochhammer]
  | succ m ih =>
    have h3 := bp_recur hQ (bp_L_α hr0) (bp_L_α₁ hr0) r⁻¹ 2 r⁻¹ (bp_E hr0) m
    rw [ih] at h3
    rw [qPochhammer_succ']
    set b := bp_B (r ^ 2) (bp_α r) (m + 1)
    have e : r⁻¹ * (r ^ 2) ^ (m + 1) = r ^ (2 * m + 1) := by
      field_simp; ring
    have key : (1 - r ^ (2 * m + 1)) * (1 - r ^ (4 * m + 4)) *
        (b - qPochhammer (-r) (r ^ 2) m * (1 + r ^ (2 * m + 1))) = 0 := by
      linear_combination -h3 - b * ((r ^ 2) ^ (2 * m + 2) - 1) * e
    have hx : 1 - r ^ (2 * m + 1) ≠ 0 := sub_ne_zero.mpr (hr.2 _ (by omega)).symm
    have hy : 1 - r ^ (4 * m + 4) ≠ 0 := sub_ne_zero.mpr (hr.2 _ (by omega)).symm
    have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hx hy)
    linear_combination this

/-- The sequence `α` of Theorem 128 in a commutative ring:
`α₀ = 1`, `αₙ = s_n r^{n(3n−1)/2} − s_{n−1} r^{n(3n+1)/2}` with `s_m = (−1)^{⌊m/2⌋}`. -/
def bp_αR {R : Type*} [CommRing R] (r : R) (n : ℕ) : R :=
  if n = 0 then 1 else
    (-1) ^ (n / 2) * r ^ (n * (3 * n - 1) / 2) - (-1) ^ ((n - 1) / 2) * r ^ (n * (3 * n + 1) / 2)

lemma bp_α_eq (r : K) (n : ℕ) : bp_α r n = bp_αR r n := by
  rcases n with _ | n
  · simp [bp_α, bp_αR]
  have e1 : ((n + 1 : ℕ) : ℤ) / 2 = (((n + 1) / 2 : ℕ) : ℤ) := by push_cast; rfl
  have e2 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  have e3 : (3 * ((n + 1 : ℕ) : ℤ) ^ 2 + -1 * ((n + 1 : ℕ) : ℤ) + 0) / 2 =
      (((n + 1) * (3 * (n + 1) - 1) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; congr 1; ring
  have e4 : (3 * ((n + 1 : ℕ) : ℤ) ^ 2 + 1 * ((n + 1 : ℕ) : ℤ) + 0) / 2 =
      (((n + 1) * (3 * (n + 1) + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]; push_cast; congr 1; ring
  simp only [bp_α, bp_αR, Nat.add_one_ne_zero, ↓reduceIte, bp_s, bp_P, e1, e2, e3, e4,
    zpow_natCast, Nat.add_sub_cancel]
  rw [show (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

lemma bp_map_αR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (n : ℕ) :
    f (bp_αR r n) = bp_αR (f r) n := by
  unfold bp_αR; split_ifs <;> simp

theorem bp_thm128 {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    ∑ j ∈ range (n + 1), bp_αR r j * qChoose (r ^ 2) (2 * n) (n - j) =
      qPochhammer (-r) (r ^ 2) n := by
  -- the identity in `ℤ[X]`, through its field of fractions
  have hZ : ∑ j ∈ range (n + 1), bp_αR (Polynomial.X : Polynomial ℤ) j *
      qChoose (Polynomial.X ^ 2) (2 * n) (n - j) =
        qPochhammer (-Polynomial.X) (Polynomial.X ^ 2) n := by
    set F := FractionRing (Polynomial ℤ)
    set ι := algebraMap (Polynomial ℤ) F
    have hι : Function.Injective ι := IsFractionRing.injective _ _
    apply hι
    have hG : bp_Gen (ι Polynomial.X) := by
      refine ⟨?_, fun j hj h ↦ ?_⟩
      · rw [← map_zero ι]; exact hι.ne Polynomial.X_ne_zero
      · rw [← map_pow, ← map_one ι] at h
        have := congrArg Polynomial.natDegree (hι h)
        simp at this; omega
    have := bp_thm128_field hG n
    simp only [bp_B, bp_α_eq] at this
    simp only [map_sum, map_mul, bp_map_αR, map_qChoose, map_pow, map_qPochhammer, map_neg]
    exact this
  have := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) r) hZ
  simp only [map_sum, map_mul, bp_map_αR, map_qChoose, map_pow, map_qPochhammer, map_neg,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at this
  exact this

/-! ### The pair of Theorem 129 (v134) -/

/-- `Q^{(a m² + 2b m + c)/4}`. -/
def bp_R (Q : K) (a b c m : ℤ) : K := Q ^ ((a * m ^ 2 + 2 * b * m + c) / 4)

lemma bp_R_eval {Q : K} (hQ : Q ≠ 0) (a b c ρ j : ℤ) : bp_R Q a b c (2 * j + ρ) =
    (Q ^ (j ^ 2)) ^ a * (Q ^ j) ^ (a * ρ + b) * Q ^ ((a * ρ ^ 2 + 2 * b * ρ + c) / 4) := by
  rw [bp_R, show a * (2 * j + ρ) ^ 2 + 2 * b * (2 * j + ρ) + c =
      (a * ρ ^ 2 + 2 * b * ρ + c) + (a * j ^ 2 + (a * ρ + b) * j) * 4 by ring,
    Int.add_mul_ediv_right _ _ (by norm_num), zpow_add₀ hQ, zpow_add₀ hQ, ← zpow_mul, ← zpow_mul]
  ring_nf

lemma bp_R_eval0 {Q : K} (hQ : Q ≠ 0) (a b c j : ℤ) : bp_R Q a b c (2 * j) =
    (Q ^ (j ^ 2)) ^ a * (Q ^ j) ^ b * Q ^ (c / 4) := by
  simpa using bp_R_eval hQ a b c 0 j

/-- `1` for even `m`, `0` for odd `m`. -/
def bp_ev (m : ℤ) : K := if m % 2 = 0 then 1 else 0

/-- `0` for even `m`, `1` for odd `m`. -/
def bp_od (m : ℤ) : K := if m % 2 = 0 then 0 else 1

lemma bp_ev_eval (j c : ℤ) : (bp_ev (2 * j + c) : K) = bp_ev c := by
  simp only [bp_ev, Int.add_mul_emod_self_left, show 2 * j + c = c + 2 * j by ring,
    Int.add_mul_emod_self_left]

lemma bp_od_eval (j c : ℤ) : (bp_od (2 * j + c) : K) = bp_od c := by
  simp only [bp_od, show 2 * j + c = c + 2 * j by ring, Int.add_mul_emod_self_left]

lemma bp_ev_eval0 (j : ℤ) : (bp_ev (2 * j) : K) = 1 := by simp [bp_ev]

lemma bp_od_eval0 (j : ℤ) : (bp_od (2 * j) : K) = 0 := by simp [bp_od]

lemma bp_Rp (Q : K) (m : ℤ) : Q ^ (m ^ 2 + m) = bp_R Q 4 2 0 m := by
  rw [bp_R]; congr 1; omega

lemma bp_Rm (Q : K) (m : ℤ) : Q ^ (m ^ 2 - m) = bp_R Q 4 (-2) 0 m := by
  rw [bp_R]; congr 1; omega

lemma bp_Rneg (Q : K) (m : ℤ) : Q ^ (-m ^ 2) = bp_R Q (-4) 0 0 m := by
  rw [bp_R]; congr 1; omega

lemma bp_Rlin (Q : K) (m : ℤ) : Q ^ m = bp_R Q 0 2 0 m := by
  rw [bp_R]; congr 1; omega

lemma bp_Rlin' (Q : K) (m : ℤ) : Q ^ (-m) = bp_R Q 0 (-2) 0 m := by
  rw [bp_R]; congr 1; omega

/-- `bp_crunch` for the monomials `bp_R`. -/
macro "bp_crunchQ" hQ:term : tactic => `(tactic| (
  push_cast
  simp only [sub_eq_add_neg, add_assoc, bp_s_eval, bp_s_eval0, bp_R_eval $hQ,
    bp_R_eval0 $hQ, bp_ev_eval, bp_od_eval, bp_ev_eval0, bp_od_eval0]
  norm_num [bp_s_num, bp_ev, bp_od]
  try field_simp
  try ring))

/-- The sequence `η` of v134: `η₀ = 1`, `η_{2j} = (−1)ʲ(Q^{j(3j−1)} + Q^{j(3j+1)})`, `η_{2j+1} = 0`
(`bp_η_spec`). -/
def bp_η (Q : K) (n : ℕ) : K :=
  if n = 0 then 1 else bp_ev n * bp_s n * (bp_R Q 3 (-1) 0 n + bp_R Q 3 1 0 n)

/-- The closed form of `η′ = Lη` (Theorem 129 (i)), for all `n` at once. -/
def bp_η₁ (Q : K) (n : ℕ) : K :=
  if n = 0 then 1 else bp_s n * (bp_ev n * (bp_R Q 3 (-1) 0 n + bp_R Q 3 1 0 n) +
    bp_od n * (bp_R Q 3 2 1 n - bp_R Q 3 (-2) 1 n))

/-- The closed form of `η″ = L²η` (Theorem 129 (i)), for all `n` at once. -/
def bp_η₂ (Q : K) (n : ℕ) : K :=
  if n = 0 then 1 else bp_s n * (bp_ev n * (1 + 2 * Q - Q * bp_R Q 0 2 0 n -
    Q * bp_R Q 0 (-2) 0 n) * (bp_R Q 3 (-1) 0 n + bp_R Q 3 1 0 n) +
    bp_od n * (1 + Q) * (bp_R Q 3 2 1 n - bp_R Q 3 (-2) 1 n))

lemma bp_T_η {Q : K} (hQ : Q ≠ 0) (n : ℕ) :
    bp_S Q (bp_η Q) (n + 1) =
      bp_s n * (bp_ev n * bp_R Q (-1) (-1) 0 n + bp_od n * bp_R Q (-1) 0 1 n) := by
  induction n with
  | zero => norm_num [bp_S, bp_η, bp_s, bp_R, bp_ev, bp_od]
  | succ n ih =>
    rw [bp_S, Finset.sum_range_succ, ← bp_S, ih, bp_η, bp_Rneg Q]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_L_η {Q : K} (hQ : Q ≠ 0) (n : ℕ) : bp_L Q (bp_η Q) n = bp_η₁ Q n := by
  rcases n with _ | n
  · simp [bp_L, bp_S, bp_η, bp_η₁]
  rw [bp_L, bp_T_η hQ, bp_T_η hQ, bp_η₁, bp_Rp Q, bp_Rm Q]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_T_η₁ {Q : K} (hQ : Q ≠ 0) (n : ℕ) :
    bp_S Q (bp_η₁ Q) (n + 1) = bp_s n * (bp_ev n * (bp_R Q (-1) (-1) 0 n +
      bp_R Q (-1) (-1) 4 n - bp_R Q (-1) 1 4 n) - bp_od n * (bp_R Q (-1) (-2) 1 n -
      bp_R Q (-1) 0 1 n - bp_R Q (-1) 0 5 n)) := by
  induction n with
  | zero => norm_num [bp_S, bp_η₁, bp_s, bp_R, bp_ev, bp_od]
  | succ n ih =>
    rw [bp_S, Finset.sum_range_succ, ← bp_S, ih, bp_η₁, bp_Rneg Q]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_L_η₁ {Q : K} (hQ : Q ≠ 0) (n : ℕ) : bp_L Q (bp_η₁ Q) n = bp_η₂ Q n := by
  rcases n with _ | n
  · simp [bp_L, bp_S, bp_η₁, bp_η₂]
  rw [bp_L, bp_T_η₁ hQ, bp_T_η₁ hQ, bp_η₂, bp_Rp Q, bp_Rm Q]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

lemma bp_Eη {Q : K} (hQ : Q ≠ 0) (n : ℕ) :
    (Q ^ (n : ℤ) + Q ^ (-(n : ℤ)) - 1) * bp_η Q n =
      (1 + Q⁻¹) * bp_η₁ Q n - Q⁻¹ * bp_η₂ Q n := by
  rcases n with _ | n
  · simp [bp_η, bp_η₁, bp_η₂]
  rw [bp_η, bp_η₁, bp_η₂, bp_Rlin Q, bp_Rlin' Q]
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunchQ hQ

theorem bp_thm129_field {Q : K} (hQ : bp_Gen Q) (n : ℕ) :
    bp_B Q (bp_η Q) n = qPochhammer (-Q) Q n := by
  have hQ0 := hQ.1
  induction n with
  | zero => simp [bp_B, bp_η, qPochhammer]
  | succ m ih =>
    have h3 := bp_recur hQ0 (bp_L_η hQ0) (bp_L_η₁ hQ0) 1 (1 + Q⁻¹) Q⁻¹ (bp_Eη hQ0) m
    rw [ih] at h3
    rw [qPochhammer_succ']
    set b := bp_B Q (bp_η Q) (m + 1)
    have e : Q⁻¹ * Q = 1 := inv_mul_cancel₀ hQ0
    have key : (1 - Q ^ (m + 1)) * (1 - Q ^ (2 * m + 1)) *
        (b - qPochhammer (-Q) Q m * (1 + Q ^ (m + 1))) = 0 := by
      linear_combination -h3 + b * (Q ^ (2 * m + 1) - Q ^ (3 * m + 2)) * e
    have hx : 1 - Q ^ (m + 1) ≠ 0 := sub_ne_zero.mpr (hQ.2 _ (by omega)).symm
    have hy : 1 - Q ^ (2 * m + 1) ≠ 0 := sub_ne_zero.mpr (hQ.2 _ (by omega)).symm
    have := (mul_eq_zero.mp key).resolve_left (mul_ne_zero hx hy)
    linear_combination this

/-! ### The statements of the addenda -/

lemma bp_L_zero (Q : K) (γ : ℕ → K) : bp_L Q γ 0 = γ 0 := by simp [bp_L, bp_S]

/-- **Lemma P107** (v132): let `T_n = Σ_{k=0}^{n} Q^{−k²}α_k`, `α′₀ = α₀` and
`α′_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1}` for `n ≥ 1`; then `B_n(α′) = Qⁿ·B_n(α)` for every `n ≥ 0`.

Scope: over a field `K` with `Q ≠ 0` (the addendum: a commutative ring containing `ℤ[Q, Q⁻¹]`);
`α′ = bp_L Q α`, whose value at `0` is `α₀` (the first conjunct).

[formalises: v132 Lemma P107] -/
theorem lemmaP107 (Q : K) (hQ : Q ≠ 0) (α : ℕ → K) :
    bp_L Q α 0 = α 0 ∧ ∀ n, bp_B Q (bp_L Q α) n = Q ^ n * bp_B Q α n :=
  ⟨bp_L_zero Q α, bp_P107 Q hQ α⟩

/-- **Theorem 128** (v133), the Bailey pair I(3): let `α₀ = 1` and
`α_n = s_n r^{n(3n−1)/2} − s_{n−1} r^{n(3n+1)/2}` for `n ≥ 1`, `s_m = (−1)^{⌊m/2⌋}`. Then
`B_n(α) = Σ_{j=0}^{n} α_j·[2n; n−j]_Q = (−r; Q)_n` for every `n ≥ 0`, `Q = r²`.

Scope: in every commutative ring `R` and for every `r ∈ R` (it is a polynomial identity in `r`);
the proof (v133 §2) runs over a field in which `r` is not zero and not a root of unity
(`bp_thm128_field`) and is transferred through `ℤ[X]` and its field of fractions.

[formalises: v133 Theorem 128] -/
theorem theorem128 {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    ∑ j ∈ range (n + 1), bp_αR r j * qChoose (r ^ 2) (2 * n) (n - j) =
      qPochhammer (-r) (r ^ 2) n :=
  bp_thm128 r n

/-- **Theorem 127 (i)** (v132): with `α′_n = s_n r^{3n(n+1)/2} − s_{n−1} r^{3n(n−1)/2}`,
`α″_n = u_{n−2} − u_{n−1}` (`n ≥ 1`), `α′₀ = α″₀ = 1` and `u_m` as in the statement (`bp_α₁`,
`bp_α₂`, `bp_u`): `B_n(α′) = Qⁿ(−r; Q)_n` and `B_n(α″) = Q^{2n}(−r; Q)_n` for all `n`, `Q = r²`.

Scope: over a field `K` in which `r` is not zero and not a root of unity (both are polynomial
identities in `r`); the proof is the addendum's, `α′ = Lα` and `α″ = L²α` (`bp_L_α`, `bp_L_α₁`),
Lemma P107 and Theorem 128; parts (ii)–(iv), the infinite sums, are in `Bailey13Series`.

[formalises: v132 Theorem 127 (i)] -/
theorem theorem127_i {r : K} (hr : bp_Gen r) (n : ℕ) :
    bp_B (r ^ 2) (bp_α₁ r) n = (r ^ 2) ^ n * qPochhammer (-r) (r ^ 2) n ∧
    bp_B (r ^ 2) (bp_α₂ r) n = (r ^ 2) ^ (2 * n) * qPochhammer (-r) (r ^ 2) n := by
  have h1 : bp_α₁ r = bp_L (r ^ 2) (bp_α r) := funext fun n ↦ (bp_L_α hr.1 n).symm
  have h2 : bp_α₂ r = bp_L (r ^ 2) (bp_α₁ r) := funext fun n ↦ (bp_L_α₁ hr.1 n).symm
  have hQ : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1
  refine ⟨?_, ?_⟩
  · rw [h1, bp_P107 _ hQ, bp_thm128_field hr]
  · rw [h2, bp_P107 _ hQ, h1, bp_P107 _ hQ, bp_thm128_field hr]; ring

lemma bp_zsq (Q : K) (j : ℕ) : Q ^ ((j : ℤ) ^ 2) = Q ^ (j ^ 2) := by
  rw [← zpow_natCast]; push_cast; rfl

/-- The sequence `η` of v134 as written there. -/
lemma bp_η_spec {Q : K} (hQ : Q ≠ 0) : bp_η Q 0 = 1 ∧
    (∀ j : ℕ, 1 ≤ j →
      bp_η Q (2 * j) = (-1) ^ j * Q ^ ((j : ℤ) * (3 * j - 1)) * (1 + Q ^ (2 * j))) ∧
    ∀ j : ℕ, bp_η Q (2 * j + 1) = 0 := by
  refine ⟨by simp [bp_η], fun j hj ↦ ?_, fun j ↦ ?_⟩
  · simp only [bp_η, show 2 * j ≠ 0 by omega, ↓reduceIte]
    push_cast
    rw [bp_ev_eval0, bp_s_eval0, bp_R_eval0 hQ, bp_R_eval0 hQ,
      show (j : ℤ) * (3 * j - 1) = j ^ 2 * 3 + j * (-1) by ring, zpow_add₀ hQ, zpow_mul,
      zpow_mul]
    norm_num
    field_simp
    ring
  · simp only [bp_η, Nat.add_one_ne_zero, ↓reduceIte]
    push_cast
    rw [bp_ev_eval]
    norm_num [bp_ev]

/-- **Theorem 129 (i)** (v134): with `η′ = Lη` and `η″ = L²η`: `η′₀ = η″₀ = 1`,
`η′_{2j} = η_{2j}` (`j ≥ 1`), `η′_{2j+1} = (−1)ʲ(Q^{3j²+5j+2} − Q^{3j²+j})`,
`η″_{2j} = (1 + 2Q − Q^{2j+1} − Q^{1−2j})·η_{2j}` (`j ≥ 1`), `η″_{2j+1} = (1 + Q)·η′_{2j+1}`.

Scope: over a field `K` with `Q ≠ 0`; `L = bp_L Q` is the map of Lemma P107, `η = bp_η Q`
(`bp_η_spec`).

[formalises: v134 Theorem 129 (i)] -/
theorem theorem129_i {Q : K} (hQ : Q ≠ 0) (j : ℕ) :
    bp_L Q (bp_η Q) 0 = 1 ∧ bp_L Q (bp_L Q (bp_η Q)) 0 = 1 ∧
    (1 ≤ j → bp_L Q (bp_η Q) (2 * j) = bp_η Q (2 * j)) ∧
    bp_L Q (bp_η Q) (2 * j + 1) = (-1) ^ j * (Q ^ (3 * j ^ 2 + 5 * j + 2) - Q ^ (3 * j ^ 2 + j)) ∧
    (1 ≤ j → bp_L Q (bp_L Q (bp_η Q)) (2 * j) =
      (1 + 2 * Q - Q ^ (2 * j + 1) - Q ^ (1 - 2 * (j : ℤ))) * bp_η Q (2 * j)) ∧
    bp_L Q (bp_L Q (bp_η Q)) (2 * j + 1) = (1 + Q) * bp_L Q (bp_η Q) (2 * j + 1) := by
  have hf : bp_L Q (bp_η Q) = bp_η₁ Q := funext (bp_L_η hQ)
  rw [hf]
  refine ⟨by simp [bp_η₁], by rw [bp_L_η₁ hQ]; simp [bp_η₂], fun hj ↦ ?_, ?_, fun hj ↦ ?_, ?_⟩
  · simp only [bp_η₁, bp_η, show 2 * j ≠ 0 by omega, ↓reduceIte]
    push_cast
    rw [bp_ev_eval0, bp_od_eval0]
    ring
  · simp only [bp_η₁, Nat.add_one_ne_zero, ↓reduceIte]
    push_cast
    simp only [bp_ev_eval, bp_od_eval, bp_s_eval, bp_R_eval hQ]
    norm_num [bp_ev, bp_od, bp_s_num, bp_zsq]
    ring
  · rw [bp_L_η₁ hQ]
    simp only [bp_η₂, bp_η, show 2 * j ≠ 0 by omega, ↓reduceIte]
    push_cast
    rw [bp_ev_eval0, bp_od_eval0, bp_R_eval0 hQ, bp_R_eval0 hQ, zpow_sub₀ hQ, zpow_mul]
    norm_num
    field_simp
    ring
  · rw [bp_L_η₁ hQ]
    simp only [bp_η₂, bp_η₁, Nat.add_one_ne_zero, ↓reduceIte]
    push_cast
    simp only [bp_ev_eval, bp_od_eval]
    norm_num [bp_ev, bp_od]
    ring

/-- **Theorem 129 (ii)** (v134): `B_n(η) = (−Q; Q)_n`, `B_n(η′) = Qⁿ(−Q; Q)_n` and
`B_n(η″) = Q^{2n}(−Q; Q)_n` for all `n ≥ 0`.

Scope: over a field `K` in which `Q` is not zero and not a root of unity (polynomial identities in
`Q`); `η′ = Lη`, `η″ = L²η` with `L = bp_L Q`.

[formalises: v134 Theorem 129 (ii)] -/
theorem theorem129_ii {Q : K} (hQ : bp_Gen Q) (n : ℕ) :
    bp_B Q (bp_η Q) n = qPochhammer (-Q) Q n ∧
    bp_B Q (bp_L Q (bp_η Q)) n = Q ^ n * qPochhammer (-Q) Q n ∧
    bp_B Q (bp_L Q (bp_L Q (bp_η Q))) n = Q ^ (2 * n) * qPochhammer (-Q) Q n := by
  refine ⟨bp_thm129_field hQ n, ?_, ?_⟩
  · rw [bp_P107 _ hQ.1, bp_thm129_field hQ]
  · rw [bp_P107 _ hQ.1, bp_P107 _ hQ.1, bp_thm129_field hQ]; ring

/-! ### The theta sums of v132 §3 Step 4, termwise -/

lemma bp_s_neg (m : ℤ) : (bp_s (-m) : K) = -bp_s (m - 1) := by
  rw [bp_s, bp_s, show (-m) / 2 = (m - 1) / 2 * (-1) + (-1) by omega, zpow_add₀ (by norm_num),
    zpow_mul]
  norm_num [← inv_zpow]

lemma bp_P_neg (r : K) (a b c m : ℤ) : bp_P r a b c (-m) = bp_P r a (-b) c m := by
  rw [bp_P, bp_P]; congr 2; ring

lemma bp_Qsq (r : K) (j : ℕ) : (r ^ 2) ^ (j ^ 2) = bp_P r 4 0 0 j := by
  rw [bp_P, ← zpow_natCast, bp_Qz]; congr 1; push_cast; omega

/-- `Q^{n²}α_n = f(n) + f(−n)` for `n ≥ 1`, `f(n) = s_n r^{n(7n−1)/2}` (v132 §3 Step 4, `c = 0`). -/
lemma bp_θ_α {r : K} (hr : r ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (r ^ 2) ^ (n ^ 2) * bp_α r n =
      bp_s n * bp_P r 7 (-1) 0 n + bp_s (-(n : ℤ)) * bp_P r 7 (-1) 0 (-(n : ℤ)) := by
  rw [bp_s_neg, bp_P_neg, bp_Qsq, bp_α]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

/-- `Q^{n²}α′_n = f(n) + f(−n)` for `n ≥ 1`, `f(n) = s_n r^{n(7n+3)/2}` (`c = 1`). -/
lemma bp_θ_α₁ {r : K} (hr : r ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (r ^ 2) ^ (n ^ 2) * bp_α₁ r n =
      bp_s n * bp_P r 7 3 0 n + bp_s (-(n : ℤ)) * bp_P r 7 3 0 (-(n : ℤ)) := by
  rw [bp_s_neg, bp_P_neg, bp_Qsq, bp_α₁]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

/-- The summand of `A − B + C`: `s_n(r^{(7n²−n)/2} − r^{(7n²−5n+2)/2} + r^{(7n²+3n+2)/2})`. -/
def bp_h (r : K) (m : ℤ) : K :=
  bp_s m * (bp_P r 7 (-1) 0 m - bp_P r 7 (-5) 2 m + bp_P r 7 3 2 m)

/-- `Q^{n²}α″_n = h(n) + h(−n)` for `n ≥ 1` (`c = 2`). -/
lemma bp_θ_α₂ {r : K} (hr : r ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (r ^ 2) ^ (n ^ 2) * bp_α₂ r n = bp_h r n + bp_h r (-(n : ℤ)) := by
  rw [bp_h, bp_h, bp_s_neg, bp_P_neg, bp_P_neg, bp_P_neg, bp_Qsq, bp_α₂, bp_u,
    bp_u]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> bp_crunch hr

end MockTheta.Bailey13
