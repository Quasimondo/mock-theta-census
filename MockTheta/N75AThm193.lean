module

public import MockTheta.N75AThm200
import Mathlib.Tactic

/-!
# v187 Theorem 193: the radial limits of `f_e` at the roots of odd order

`f_e = Σ_{m,n≥0} (−1)^m q^{(m²+m)/2 − mn + (3n²+en)/2}/((−q)_m(−q)_n)`, `e = 2k − 1`
(`n75_fe`), and `f°(ζ) = (4/3)·Σ_{0≤r,s<N} (−1)^r ζ^{E(r,s)}/((−ζ)_r(−ζ)_s)` (`n75_fo`, the
finite sum of Lemma P155 of v159 with `g₁g₂ = (2/3)·2`). The algebra of the text:
`f°(ζ) = 2·Σ_{m<N} a_m V_e^{(m)} − 2Ψ°V_e° = Σ_{−N≤m<0} a_m V_e^{(m)} + 4Ψ°V_e°`
(`n75_fo_eq`), through `A_N(z) = Σ_{r<N} a_r z^r`, `A_N(z) = 2 + z^N − (1 + zζ)A_N(zζ)` and
`α_n = A_N(ζ^{−n}) = 3(−1)^n ζ^{−n(n−1)/2}(−ζ)_{n−1}ρ_n`. That `f_e(ζe^{−t}) → f°(ζ)` is
Theorem 156 of v165 (not formalised), taken as a hypothesis.
-/

@[expose] public section

open Filter Topology Finset Complex

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.RK

/-- The exponent `E(m, n) = (m² + m)/2 − mn + (3n² + en)/2`, `e = 2k − 1`. -/
def n75_psE (k : ℤ) (m n : ℕ) : ℤ :=
  ((m : ℤ) ^ 2 + m) / 2 - m * n + (3 * (n : ℤ) ^ 2 + (2 * k - 1) * n) / 2

/-- The terms of `f_e`. -/
def n75_fterm (k : ℤ) (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  (-1) ^ p.1 * q ^ (n75_psE k p.1 p.2) / (qPochhammer (-q) q p.1 * qPochhammer (-q) q p.2)

/-- `f_e(q) = Σ_{m,n≥0} (−1)^m q^{E(m,n)}/((−q)_m(−q)_n)`. -/
def n75_fe (k : ℤ) (q : ℂ) : ℂ := ∑' p : ℕ × ℕ, n75_fterm k q p

/-- `f°(ζ) = (4/3)·Σ_{0≤r,s<N} (−1)^r ζ^{E(r,s)}/((−ζ)_r(−ζ)_s)`. -/
def n75_fo (k : ℤ) (ζ : ℂ) (N : ℕ) : ℂ :=
  4 / 3 * ∑ s ∈ range N, ∑ r ∈ range N, n75_fterm k ζ (r, s)

/-- `A_N(z) = Σ_{r<N} a_r z^r`. -/
def n75_A (ζ : ℂ) (N : ℕ) (z : ℂ) : ℂ := ∑ r ∈ range N, n75_aZ ζ r * z ^ r

lemma n75_tri_cast (r : ℕ) : ((r * (r + 1) / 2 : ℕ) : ℤ) = ((r : ℤ) ^ 2 + r) / 2 := by
  rw [Int.natCast_div]
  push_cast
  congr 1
  ring

/-- The Abel summation `2·Σ_{n<L} c_{n+1}·Σ_{m≤n} a_m = V^{(L)}·Σ_{m<L} a_m −
Σ_{m<L} a_m V^{(m)}`, `V^{(m)} = 1 + 2·Σ_{r<m} c_{r+1}`. -/
lemma n75_abel (a c : ℕ → ℂ) (L : ℕ) :
    2 * ∑ n ∈ range L, c (n + 1) * ∑ m ∈ range (n + 1), a m =
      (1 + 2 * ∑ r ∈ range L, c (r + 1)) * ∑ m ∈ range L, a m -
        ∑ m ∈ range L, a m * (1 + 2 * ∑ r ∈ range m, c (r + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ (fun n ↦ c (n + 1) * ∑ m ∈ range (n + 1), a m) L,
      sum_range_succ (fun r ↦ c (r + 1)) L, sum_range_succ (fun m ↦ a m) L,
      sum_range_succ (fun m ↦ a m * (1 + 2 * ∑ r ∈ range m, c (r + 1))) L]
    linear_combination ih

/-- `α_n = A_N(ζ^{−n})`. -/
def n75_alpha (ζ : ℂ) (N n : ℕ) : ℂ := n75_A ζ N (ζ ^ n)⁻¹

lemma n75_alpha_zero (ζ : ℂ) (N : ℕ) : n75_alpha ζ N 0 = ∑ m ∈ range N, n75_aZ ζ m := by
  simp [n75_alpha, n75_A]

lemma n75_U_split (k : ℤ) (j : ℕ) :
    (3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((j + 1 : ℕ) : ℤ)) / 2 =
      ((j : ℤ) ^ 2 + j) / 2 + ((((j + 1 : ℕ) : ℤ)) ^ 2 + k * ((j + 1 : ℕ) : ℤ)) := by
  rw [show 3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((j + 1 : ℕ) : ℤ) =
      ((j : ℤ) ^ 2 + j) + ((((j + 1 : ℕ) : ℤ)) ^ 2 + k * ((j + 1 : ℕ) : ℤ)) * 2 by
    push_cast; ring, Int.add_mul_ediv_right _ _ two_ne_zero]

lemma n75_term_zero (ζ : ℂ) (N : ℕ) (k : ℤ) :
    ζ ^ ((3 * ((0 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((0 : ℕ) : ℤ)) / 2) / qPochhammer (-ζ) ζ 0 *
      n75_alpha ζ N 0 = ∑ m ∈ range N, n75_aZ ζ m := by
  simp [n75_alpha_zero, qPochhammer]

variable {N : ℕ} {ζ : ℂ} (hN : Odd N) (hζ : IsPrimitiveRoot ζ N)
include hN hζ

lemma n75_aP (r : ℕ) :
    n75_aZ ζ r * qPochhammer (-ζ) ζ r = (-1) ^ r * ζ ^ (r * (r + 1) / 2) := by
  rw [n75_aZ_nat, div_mul_cancel₀ _ (n75_poch_zeta_ne hN hζ r)]

lemma n75_a_rec_nat (r : ℕ) :
    n75_aZ ζ (r + 1 : ℕ) * (1 + ζ ^ (r + 1)) = -n75_aZ ζ r * ζ ^ (r + 1) := by
  have h := n75_aZ_rec_zeta hN hζ ((r + 1 : ℕ) : ℤ)
  rw [zpow_natCast, show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring] at h
  exact h

lemma n75_a_last : n75_aZ ζ (N - 1 : ℕ) = 1 := by
  have h := n75_am_reflect hN hζ (i := 0) hN.pos
  simp only [Nat.sub_zero, pow_zero, one_mul] at h
  rw [← n75_am_eq_aZ, h]
  simp [qPochhammer]

/-- `A_N(z) = 2 + z^N − (1 + zζ)·A_N(zζ)`. -/
lemma n75_A_eq (z : ℂ) : n75_A ζ N z = 2 + z ^ N - (1 + z * ζ) * n75_A ζ N (z * ζ) := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hN.pos; omega⟩
  have hlast := n75_a_last hN hζ
  rw [hn, Nat.add_sub_cancel] at hlast
  have h4 : ζ ^ (n + 1) = 1 := by rw [← hn]; exact hζ.pow_eq_one
  set X := ∑ r ∈ range n, n75_aZ ζ r * (z * ζ) ^ r
  have h1 : n75_A ζ N z + n75_A ζ N (z * ζ) =
      2 + ∑ r ∈ range n, (-n75_aZ ζ r * ζ ^ (r + 1)) * z ^ (r + 1) := by
    rw [n75_A, n75_A, ← sum_add_distrib, hn, sum_range_succ']
    simp only [pow_zero, mul_one]
    rw [add_comm]
    congr 1
    · norm_num [n75_aZ_zero]
    · refine sum_congr rfl fun r _ ↦ ?_
      rw [← n75_a_rec_nat hN hζ r]
      push_cast
      ring
  have h2 : n75_A ζ N (z * ζ) = X + (z * ζ) ^ n := by
    rw [n75_A, hn, sum_range_succ, hlast, one_mul]
  have h3 : ∑ r ∈ range n, (-n75_aZ ζ r * ζ ^ (r + 1)) * z ^ (r + 1) = -(z * ζ) * X := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ ↦ by ring
  rw [hn] at h1 h2 ⊢
  linear_combination h1 + h3 + z * ζ * h2 + z ^ (n + 1) * h4

/-- `ζ^n·α_{n+1} = 3ζ^n − (ζ^n + 1)·α_n`. -/
lemma n75_alpha_rec (n : ℕ) :
    ζ ^ n * n75_alpha ζ N (n + 1) = 3 * ζ ^ n - (ζ ^ n + 1) * n75_alpha ζ N n := by
  have hz := rk_zeta_ne hζ hN
  have h := n75_A_eq hN hζ (ζ ^ (n + 1))⁻¹
  have e1 : (ζ ^ (n + 1))⁻¹ * ζ = (ζ ^ n)⁻¹ := by
    rw [pow_succ]; field_simp
  have e2 : ((ζ ^ (n + 1))⁻¹) ^ N = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
  rw [e1, e2] at h
  unfold n75_alpha
  rw [h]
  have : ζ ^ n ≠ 0 := pow_ne_zero _ hz
  field_simp
  ring

/-- `ζ^{n(n+1)/2}·α_{n+1} = 3(−1)^{n+1}(−ζ)_n·(Ψ° − Σ_{m≤n} a_m)`,
`Ψ° = (2/3)·Σ_{m<N} a_m`. -/
lemma n75_alpha_closed (n : ℕ) :
    ζ ^ (n * (n + 1) / 2) * n75_alpha ζ N (n + 1) = 3 * (-1) ^ (n + 1) * qPochhammer (-ζ) ζ n *
      (2 / 3 * ∑ m ∈ range N, n75_aZ ζ m - ∑ m ∈ range (n + 1), n75_aZ ζ m) := by
  induction n with
  | zero =>
    have h := n75_alpha_rec hN hζ 0
    rw [n75_alpha_zero] at h
    simp only [pow_zero, one_mul, zero_add] at h ⊢
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, one_mul, sum_range_one, Nat.cast_zero,
      n75_aZ_zero, qPochhammer, prod_range_zero, mul_one]
    linear_combination h
  | succ n ih =>
    have E1 := n75_alpha_rec hN hζ (n + 1)
    have E3 := n75_aP hN hζ (n + 1)
    have hPs : qPochhammer (-ζ) ζ (n + 1) = qPochhammer (-ζ) ζ n * (1 + ζ ^ (n + 1)) := by
      rw [n75_poch_eq, n75_poch_eq, prod_range_succ]
    rw [hPs, n75_tri_succ, pow_add] at E3
    rw [n75_tri_succ, pow_add, hPs, sum_range_succ _ (n + 1)]
    have E4 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ζ ^ (n * (n + 1) / 2) * E1 - (ζ ^ (n + 1) + 1) * ih +
      3 * (-1) ^ (n + 2) * E3 - 3 * ζ ^ (n * (n + 1) / 2) * ζ ^ (n + 1) * E4

/-- The inner sum over `r` of `f°` at fixed `s` is `ζ^{(3s²+es)/2}/(−ζ)_s·α_s`. -/
lemma n75_inner (k : ℤ) (s : ℕ) :
    ∑ r ∈ range N, n75_fterm k ζ (r, s) =
      ζ ^ ((3 * (s : ℤ) ^ 2 + (2 * k - 1) * s) / 2) / qPochhammer (-ζ) ζ s *
        n75_alpha ζ N s := by
  have hz := rk_zeta_ne hζ hN
  rw [n75_alpha, n75_A, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have hPr := n75_poch_zeta_ne hN hζ r
  have hPs := n75_poch_zeta_ne hN hζ s
  rw [n75_fterm, n75_psE, n75_aZ_nat, zpow_add₀ hz, zpow_sub₀ hz, ← n75_tri_cast, zpow_natCast,
    ← zpow_natCast (ζ ^ s)⁻¹ r, inv_zpow, ← zpow_natCast ζ s, ← zpow_mul]
  simp only
  rw [show (s : ℤ) * r = r * s by ring]
  have : ζ ^ ((r : ℤ) * s) ≠ 0 := zpow_ne_zero _ hz
  field_simp

/-- The term `s = j + 1`: `ζ^{U(s)}/(−ζ)_s·α_s = 3c_s(Ψ° − Σ_{m<s} a_m)`. -/
lemma n75_term_succ (k : ℤ) (j : ℕ) :
    ζ ^ ((3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * k - 1) * ((j + 1 : ℕ) : ℤ)) / 2) /
        qPochhammer (-ζ) ζ (j + 1) * n75_alpha ζ N (j + 1) =
      3 * rk_cz ζ k ((j : ℤ) + 1) *
        (2 / 3 * ∑ m ∈ range N, n75_aZ ζ m - ∑ m ∈ range (j + 1), n75_aZ ζ m) := by
  have hz := rk_zeta_ne hζ hN
  have hC := n75_alpha_closed hN hζ j
  have hPs : qPochhammer (-ζ) ζ (j + 1) = qPochhammer (-ζ) ζ j * (1 + ζ ^ (j + 1)) := by
    rw [n75_poch_eq, n75_poch_eq, prod_range_succ]
  have hPj := n75_poch_zeta_ne hN hζ j
  have h1 : 1 + ζ ^ (j + 1) ≠ 0 := by
    have := rk_one_add_zeta_ne hζ hN two_ne_zero ((j + 1 : ℕ) : ℤ)
    rwa [zpow_natCast] at this
  rw [n75_U_split, zpow_add₀ hz, ← n75_tri_cast, zpow_natCast, hPs, rk_cz,
    show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  have hT : ζ ^ (j * (j + 1) / 2) ≠ 0 := pow_ne_zero _ hz
  set B := ζ ^ ((((j + 1 : ℕ) : ℤ)) ^ 2 + k * ((j + 1 : ℕ) : ℤ))
  field_simp
  linear_combination B * hC

/-- `c_N = −1/2`. -/
lemma n75_cN (k : ℤ) : rk_cz ζ k N = -1 / 2 := by
  rw [rk_cz]
  simp only [zpow_natCast]
  rw [hζ.pow_eq_one, hN.neg_one_pow,
    show (N : ℤ) ^ 2 + k * N = N * (N + k) by ring, zpow_mul, zpow_natCast, hζ.pow_eq_one,
    one_zpow]
  norm_num

/-- **The algebra of Theorem 193**: `f°(ζ) = 2·Σ_{m<N} a_m V_e^{(m)} − 2Ψ°V_e°`, with
`Ψ° = (2/3)·Σ_{m<N} a_m(ζ)`. -/
lemma n75_fo_first (k : ℤ) :
    n75_fo k ζ N = 2 * ∑ m ∈ range N, n75_aZ ζ m * n75_VZ ζ k m -
      2 * (2 / 3 * ∑ m ∈ range N, n75_aZ ζ m) * rk_Vo ζ N k := by
  have hcN : rk_cz ζ k N = -1 / 2 := n75_cN hN hζ k
  have hlast0 := n75_a_last hN hζ
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hN.pos; omega⟩
  subst hn
  rw [Nat.add_sub_cancel] at hlast0
  set c : ℕ → ℂ := fun r ↦ rk_cz ζ k r with hc
  have hfo : n75_fo k ζ (n + 1) = 4 / 3 * (∑ m ∈ range (n + 1), n75_aZ ζ m +
      ∑ j ∈ range n, 3 * c (j + 1) *
        (2 / 3 * ∑ m ∈ range (n + 1), n75_aZ ζ m - ∑ m ∈ range (j + 1), n75_aZ ζ m)) := by
    rw [n75_fo]
    simp_rw [n75_inner hN hζ k]
    rw [sum_range_succ', n75_term_zero, add_comm]
    congr 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [n75_term_succ hN hζ k j]
    simp only [c]
    push_cast
    ring
  have habel := n75_abel (fun m ↦ n75_aZ ζ m) c n
  have hV : ∀ m : ℕ, n75_VZ ζ k m = 1 + 2 * ∑ r ∈ range m, c (r + 1) := fun m ↦ by
    rw [n75_VZ_nat]; simp [c]
  have hVo : rk_Vo ζ (n + 1) k = 1 + ∑ r ∈ range n, c (r + 1) + c (n + 1) := by
    rw [rk_Vo, sum_range_succ]; simp [c]; ring
  have hcN' : c (n + 1) = -1 / 2 := by simpa [c] using hcN
  have hsplit : ∑ j ∈ range n, 3 * c (j + 1) *
      (2 / 3 * ∑ m ∈ range (n + 1), n75_aZ ζ m - ∑ m ∈ range (j + 1), n75_aZ ζ m) =
      3 * (2 / 3 * ∑ m ∈ range (n + 1), n75_aZ ζ m) * ∑ j ∈ range n, c (j + 1) -
        3 * ∑ j ∈ range n, c (j + 1) * ∑ m ∈ range (j + 1), n75_aZ ζ m := by
    have e : ∀ j ∈ range n, 3 * c (j + 1) *
        (2 / 3 * ∑ m ∈ range (n + 1), n75_aZ ζ m - ∑ m ∈ range (j + 1), n75_aZ ζ m) =
        3 * (2 / 3 * ∑ m ∈ range (n + 1), n75_aZ ζ m) * c (j + 1) -
          3 * (c (j + 1) * ∑ m ∈ range (j + 1), n75_aZ ζ m) := fun j _ ↦ by ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hSV : ∑ m ∈ range (n + 1), n75_aZ ζ m * n75_VZ ζ k m =
      ∑ m ∈ range n, n75_aZ ζ m * (1 + 2 * ∑ r ∈ range m, c (r + 1)) +
        (1 + 2 * ∑ r ∈ range n, c (r + 1)) := by
    rw [sum_range_succ, hlast0, one_mul]
    simp_rw [hV]
  have hS : ∑ m ∈ range (n + 1), n75_aZ ζ m = ∑ m ∈ range n, n75_aZ ζ m + 1 := by
    rw [sum_range_succ, hlast0]
  rw [hfo, hsplit, hSV, hVo, hcN', hS]
  linear_combination (-2 : ℂ) * habel

/-- `Σ_{−N≤m<0} a_m V_e^{(m)} = 2·Σ_{m<N} a_m V_e^{(m)} − 6Ψ°V_e°` (Lemma P183 (b)), and the term
with `m = −1 − i` is `2(−1)^i(−ζ)_i(V_{−e}^{(i)} − 1)` (Lemma P183 (a)). -/
lemma n75_neg_sum (k : ℤ) :
    ∑ i ∈ range N, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) =
      2 * ∑ m ∈ range N, n75_aZ ζ m * n75_VZ ζ k m -
        6 * (2 / 3 * ∑ m ∈ range N, n75_aZ ζ m) * rk_Vo ζ N k ∧
    ∀ i : ℕ, n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) =
      2 * (-1) ^ i * qPochhammer (-ζ) ζ i * (n75_VZ ζ (1 - k) i - 1) := by
  have hz := rk_zeta_ne hζ hN
  have hq1 := rk_one_add_zeta_ne hζ hN (two_ne_zero (α := ℂ))
  refine ⟨?_, fun i ↦ ?_⟩
  · have hrefl := sum_range_reflect
      (fun j : ℕ ↦ n75_aZ ζ ((j : ℤ) - N) * n75_VZ ζ k ((j : ℤ) - N)) N
    have e : ∀ i ∈ range N, n75_aZ ζ (((N - 1 - i : ℕ) : ℤ) - N) *
        n75_VZ ζ k (((N - 1 - i : ℕ) : ℤ) - N) = n75_aZ ζ (-1 - i) * n75_VZ ζ k (-1 - i) := by
      intro i hi
      rw [show (((N - 1 - i : ℕ) : ℤ) - N) = -1 - i by
        have := mem_range.1 hi; omega]
    rw [sum_congr rfl e] at hrefl
    have key : ∀ j : ℕ, n75_aZ ζ ((j : ℤ) - N) * n75_VZ ζ k ((j : ℤ) - N) =
        2 * (n75_aZ ζ j * n75_VZ ζ k j) - 4 * rk_Vo ζ N k * n75_aZ ζ j := by
      intro j
      have ha := rk_P183b_a hζ hN two_ne_zero (n75_aZ_zero ζ) (n75_aZ_rec_zeta hN hζ)
        ((j : ℤ) - N)
      have hV := rk_P183b_V hζ hN (n75_VZ_zero ζ k) (n75_VZ_rec ζ k) ((j : ℤ) - N)
      rw [sub_add_cancel] at ha hV
      have ha' : n75_aZ ζ ((j : ℤ) - N) = -2 * n75_aZ ζ j := by linear_combination ha
      have hV' : n75_VZ ζ k ((j : ℤ) - N) = 2 * rk_Vo ζ N k - n75_VZ ζ k j := by
        linear_combination hV
      rw [ha', hV']
      ring
    rw [hrefl, sum_congr rfl fun j _ ↦ key j, sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  · have hW := rk_P183a_V hz hq1 k (n75_VZ_zero ζ k) (n75_VZ_rec ζ k) (n75_VZ_zero ζ (1 - k))
      (n75_VZ_rec ζ (1 - k)) i
    rw [n75_aZ_neg, hW]
    ring

end MockTheta.N75
