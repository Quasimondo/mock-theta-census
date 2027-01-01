module

public import MockTheta.N77AJ2Base
public import QSeries.AppellLerch.JThetaProdSq
import Mathlib.Tactic

/-!
# Reduction of `j(s qᵐ; q^N)` and the theta lemmas in monomial form

For `q ∈ ℂ`, `0 < |q| < 1`, with `J(N, s, m) = j(s qᵐ; q^N)` (`n77_aj2_J`):

* `n77_aj7_red`, `n77_aj7_redP`, `n77_aj7_redN`: `J(N, s, Nk + r) = (−1)ᵏsᵏq^{−(N k(k−1)/2 + rk)}
  J(N, s, r)` for `s² = 1`;
* `n77_aj7_prodSq`: `jTheta_mul_jTheta_sq` for monomial arguments;
* `n77_aj7_dis2`: the `2`-dissection
  `j(s qᵐ; q^N) = j(−q^{N+2m}; q^{4N}) − s qᵐ j(−q^{3N+2m}; q^{4N})`;
* `n77_aj7_quint`: the quintuple product identity with `p = q^N`, `z = q^{−c}`.

These are the tools of the proofs of the mock theta conjectures in `MockTheta.N77AJ7*`.
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {q : ℂ}

/-- `J(N, s, Nk + r) = (−1)ᵏsᵏq^{−(N k(k−1)/2 + rk)} J(N, s, r)` for `s² = 1`. -/
lemma n77_aj7_red (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ^ 2 = 1)
    (k r : ℤ) {m : ℤ} (hm : m = N * k + r) :
    n77_aj2_J q N s m =
      (-1) ^ k * s ^ k * q ^ (-((N : ℤ) * zChoose2 k + r * k)) * n77_aj2_J q N s r := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hz : s * q ^ r ≠ 0 := mul_ne_zero hs0 (zpow_ne_zero r hq0)
  have hQ0 : q ^ N ≠ 0 := pow_ne_zero N hq0
  have e : s * q ^ m = (q ^ N) ^ k * (s * q ^ r) := by
    rw [hm, zpow_add₀ hq0, zpow_mul, zpow_natCast]; ring
  have hsk : s ^ (-k) = s ^ k := by
    rw [zpow_neg, ← inv_zpow, n77_aj2_inv hs]
  rw [n77_aj2_J, n77_aj2_J, e, jTheta_zpow_mul hQ0 (n77_aj2_norm_pow hq hN) hz k, mul_zpow, hsk,
    ← zpow_natCast q N, ← zpow_mul, ← zpow_mul]
  rw [show (-((N : ℤ) * zChoose2 k + r * k)) = N * -zChoose2 k + r * -k by ring, zpow_add₀ hq0]
  ring

/-- `J(N, 1, 0) = j(1; q^N) = 0`. -/
@[simp] lemma n77_aj7_J0 {N : ℕ} (hq : ‖q‖ < 1) (hN : 0 < N) : n77_aj2_J q N 1 0 = 0 := by
  rw [n77_aj2_J, zpow_zero, mul_one, jTheta_one (n77_aj2_norm_pow hq hN)]

/-- `n77_aj7_red` with a nonnegative exponent `e` and the sign `c`. -/
lemma n77_aj7_redP (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ^ 2 = 1)
    (k r : ℤ) {m : ℤ} (hm : m = N * k + r) (c : ℂ) (hc : c = (-1) ^ k * s ^ k) (e : ℕ)
    (he : (e : ℤ) = -((N : ℤ) * zChoose2 k + r * k)) :
    n77_aj2_J q N s m = c * q ^ e * n77_aj2_J q N s r := by
  rw [n77_aj7_red hq0 hq hN hs k r hm, hc, ← he, zpow_natCast]

/-- `n77_aj7_red` with a negative exponent `−e` and the sign `c`. -/
lemma n77_aj7_redN (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ^ 2 = 1)
    (k r : ℤ) {m : ℤ} (hm : m = N * k + r) (c : ℂ) (hc : c = (-1) ^ k * s ^ k) (e : ℕ)
    (he : -(e : ℤ) = -((N : ℤ) * zChoose2 k + r * k)) :
    n77_aj2_J q N s m = c * n77_aj2_J q N s r / q ^ e := by
  rw [n77_aj7_red hq0 hq hN hs k r hm, hc, ← he, zpow_neg, zpow_natCast]
  ring

/-- Monomial identities in `q = exp τ`, `−1 = exp π'`, `s = exp σ` (with `exp(2σ) = 1`). -/
macro "aj7_mono " hΔ:term:max c:term:max : tactic => `(tactic| (
  try simp only [← zpow_natCast]
  ht_simp
  try rw [neg_inj]
  refine ht_exp_eq_of $hΔ $c ?_
  push_cast [ht_zc2_cast]
  ring))

lemma n77_aj7_sq_exp {s : ℂ} (hs : s ^ 2 = 1) : ∃ σ : ℂ, s = exp σ ∧ exp (2 * σ) = 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  obtain ⟨σ, rfl⟩ := ht_exists_exp hs0
  refine ⟨σ, rfl, ?_⟩
  calc exp (2 * σ) = exp σ ^ 2 := by rw [← exp_nat_mul]; norm_num
    _ = 1 := hs

/-- `jTheta_mul_jTheta_sq` for `x = s qᵃ`, `y = t qᵇ` and nome `Q = q^N`. -/
lemma n77_aj7_prodSq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s t : ℂ}
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (a b : ℤ) :
    n77_aj2_J q N s a * n77_aj2_J q (2 * N) t b =
      n77_aj2_J q (3 * N) (-(s * t)) (a + b) * n77_aj2_J q (6 * N) t (3 * N + b - 2 * a) -
        s * q ^ a * n77_aj2_J q (3 * N) (-(s * t)) (N + a + b) *
          n77_aj2_J q (6 * N) t (N + b - 2 * a) +
        q ^ N * q ^ (2 * a) * n77_aj2_J q (3 * N) (-(s * t)) (2 * N + a + b) *
          n77_aj2_J q (6 * N) t (b - 2 * a - N) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hQ0 : q ^ N ≠ 0 := pow_ne_zero N hq0
  have h := jTheta_mul_jTheta_sq hQ0 (n77_aj2_norm_pow hq hN) (mul_ne_zero hs0 (zpow_ne_zero a hq0))
    (mul_ne_zero ht0 (zpow_ne_zero b hq0))
  simp only [n77_aj2_J, ← pow_mul] at h ⊢
  rw [mul_comm 2 N, mul_comm 3 N, mul_comm 6 N, h]
  obtain ⟨σ, rfl, hσ⟩ := n77_aj7_sq_exp hs
  obtain ⟨θ, rfl, -⟩ := n77_aj7_sq_exp ht
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  have e1 : -(exp σ * exp τ ^ a * (exp θ * exp τ ^ b)) = -(exp σ * exp θ) * exp τ ^ (a + b) := by
    aj7_mono hσ 0
  have e2 : exp τ ^ (N * 3) * (exp θ * exp τ ^ b) / (exp σ * exp τ ^ a) ^ 2 =
      exp θ * exp τ ^ (3 * N + b - 2 * a : ℤ) := by aj7_mono hσ (-1)
  have e3 : -(exp τ ^ N * (exp σ * exp τ ^ a) * (exp θ * exp τ ^ b)) =
      -(exp σ * exp θ) * exp τ ^ (N + a + b : ℤ) := by aj7_mono hσ 0
  have e4 : exp τ ^ N * (exp θ * exp τ ^ b) / (exp σ * exp τ ^ a) ^ 2 =
      exp θ * exp τ ^ (N + b - 2 * a : ℤ) := by aj7_mono hσ (-1)
  have e5 : -(exp τ ^ (N * 2) * (exp σ * exp τ ^ a) * (exp θ * exp τ ^ b)) =
      -(exp σ * exp θ) * exp τ ^ (2 * N + a + b : ℤ) := by aj7_mono hσ 0
  have e6 : exp θ * exp τ ^ b / (exp τ ^ N * (exp σ * exp τ ^ a) ^ 2) =
      exp θ * exp τ ^ (b - 2 * a - N : ℤ) := by aj7_mono hσ (-1)
  have e7 : exp τ ^ N * (exp σ * exp τ ^ a) ^ 2 = exp τ ^ N * exp τ ^ (2 * a) := by
    aj7_mono hσ 1
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- The `2`-dissection: `J(N, s, m) = J(4N, −1, N + 2m) − s qᵐ J(4N, −1, 3N + 2m)` (`s² = 1`). -/
lemma n77_aj7_dis2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : s ^ 2 = 1)
    (m : ℤ) :
    n77_aj2_J q N s m =
      n77_aj2_J q (4 * N) (-1) (N + 2 * m) -
        s * q ^ m * n77_aj2_J q (4 * N) (-1) (3 * N + 2 * m) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hQ0 : q ^ N ≠ 0 := pow_ne_zero N hq0
  have h := jTheta_dissect hQ0 (n77_aj2_norm_pow hq hN) (mul_ne_zero hs0 (zpow_ne_zero m hq0))
    (m := 2) (by norm_num)
  have c2 : zChoose2 2 = 1 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  have c0 : zChoose2 0 = 0 := by decide
  rw [show (2 : ℤ).toNat = 2 from rfl] at h
  simp only [sum_range_succ, sum_range_zero, zero_add, jDissectTerm,
    Nat.cast_zero, Nat.cast_one, c0, c1, c2] at h
  simp only [n77_aj2_J, h]
  have e4 : (q ^ N) ^ (2 : ℤ) ^ 2 = q ^ (4 * N) := by
    rw [show ((2 : ℤ) ^ 2) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, ← pow_mul, mul_comm]
  rw [e4]
  obtain ⟨σ, rfl, hσ⟩ := n77_aj7_sq_exp hs
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  have e1 : (-1) ^ (0 : ℤ) * (exp τ ^ N) ^ (0 : ℤ) * (exp σ * exp τ ^ m) ^ (0 : ℤ) = (1 : ℂ) := by
    simp
  have e2 : (-1) ^ ((2 : ℤ) + 1) * (exp τ ^ N) ^ ((1 : ℤ) + 0 * 2) * (exp σ * exp τ ^ m) ^ (2 : ℤ) =
      -1 * exp τ ^ (N + 2 * m : ℤ) := by
    rw [show ((-1 : ℂ)) ^ ((2 : ℤ) + 1) = -1 by norm_num, neg_one_mul, neg_one_mul, neg_mul,
      neg_inj]
    aj7_mono hσ 1
  have e3 : (-1) ^ (1 : ℤ) * (exp τ ^ N) ^ (0 : ℤ) * (exp σ * exp τ ^ m) ^ (1 : ℤ) =
      -(exp σ * exp τ ^ m) := by simp
  have e5 : (-1) ^ ((2 : ℤ) + 1) * (exp τ ^ N) ^ ((1 : ℤ) + 1 * 2) * (exp σ * exp τ ^ m) ^ (2 : ℤ) =
      -1 * exp τ ^ (3 * N + 2 * m : ℤ) := by
    rw [show ((-1 : ℂ)) ^ ((2 : ℤ) + 1) = -1 by norm_num, neg_one_mul, neg_one_mul, neg_mul,
      neg_inj]
    aj7_mono hσ 1
  rw [e1, e2, e3, e5]
  ring

/-- The quintuple product with `p = q^N`, `z = q^{−c}`:
`J(3N, −1, 2N − 3c) − q^c J(3N, −1, 2N + 3c) =
(p; p)(q^{N−c}; p)(q^c; p)(q^{N−2c}; p²)(q^{N+2c}; p²)`. -/
lemma n77_aj7_quint (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) (c : ℤ) :
    n77_aj2_J q (3 * N) (-1) (2 * N - 3 * c) - q ^ c * n77_aj2_J q (3 * N) (-1) (2 * N + 3 * c) =
      (q ^ N; q ^ N)_∞ * (q ^ ((N : ℤ) - c); q ^ N)_∞ * (q ^ c; q ^ N)_∞ *
        (q ^ ((N : ℤ) - 2 * c); q ^ (2 * N))_∞ * (q ^ ((N : ℤ) + 2 * c); q ^ (2 * N))_∞ := by
  have hQ0 : q ^ N ≠ 0 := pow_ne_zero N hq0
  have h := jTheta_quintuple hQ0 (n77_aj2_norm_pow hq hN) (zpow_ne_zero (-c) hq0)
  simp only [n77_aj2_J, ← pow_mul, mul_comm N 3, mul_comm N 2] at h ⊢
  obtain ⟨τ, rfl⟩ := ht_exists_exp hq0
  obtain ⟨π', hπ⟩ := ht_exists_exp (show (-1 : ℂ) ≠ 0 by norm_num)
  have h2 : exp (2 * π') = 1 := by rw [two_mul, exp_add, ← hπ]; norm_num
  have e1 : -(exp τ ^ (2 * N) * (exp τ ^ (-c)) ^ 3) = -1 * exp τ ^ (2 * N - 3 * c : ℤ) := by
    rw [neg_one_mul]; aj7_mono h2 0
  have e2 : -(exp τ ^ (2 * N) / (exp τ ^ (-c)) ^ 3) = -1 * exp τ ^ (2 * N + 3 * c : ℤ) := by
    rw [neg_one_mul]; aj7_mono h2 0
  have e3 : exp τ ^ (-c) * exp τ ^ N = exp τ ^ ((N : ℤ) - c) := by aj7_mono h2 0
  have e4 : (exp τ ^ (-c))⁻¹ = exp τ ^ c := by aj7_mono h2 0
  have e5 : (exp τ ^ (-c)) ^ 2 * exp τ ^ N = exp τ ^ ((N : ℤ) - 2 * c) := by aj7_mono h2 0
  have e6 : exp τ ^ N / (exp τ ^ (-c)) ^ 2 = exp τ ^ ((N : ℤ) + 2 * c) := by aj7_mono h2 0
  rw [e1, e2, e3, e4, e5, e6, div_eq_mul_inv _ (exp τ ^ (-c)), e4] at h
  rw [← h]
  ring

end MockTheta.N77
