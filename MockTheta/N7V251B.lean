module

public import MockTheta.N7V251A
public import MockTheta.N8Lattice
import Mathlib.Tactic

/-!
# v251 Lemma P341 (the `x`-family of (2)) and Theorem 276 (2), with the whole results

* `n7_lemmaP341_x`: as `t → 0⁺`, uniformly on `‖x‖ ≤ 1`,
  `Σ_n (Q)_n Q^{n+1}(−xQ)_n → Σ_{i<m} (ζ)_i ζ^{−i(i+1)/2} xⁱ = Σ_{n<m} (ζ)_n ζ^{n+1}(−xζ)_n`
  at `Q = ζe^{−t}`, with the cases `x = 1` (`−½σ*`) and `x = −1` (`U(−1; q)`). The double sum of
  v196 Theorem 206 (a) for `‖Q‖ < 1`, `‖x‖ ≤ 1` is `n7_theorem206a` (from the rows of v250
  Theorem 275 (1) and the finite `q`-binomial theorem).
* `n7_theorem276_2`: `v_κ(x; ζe^{−t}) → v_κ^{(m)}(x; ζ)` uniformly on `‖x‖ ≤ r`, `r < 1`, by
  induction on `κ` with `v_{κ+1}(x) = Q v_κ(Qx) + Qx v_κ(x)`; the induction carries the moving
  points `Q^k x` (`n7_v_bound`), for which the case `κ = 0` is `n7_core` with the factors
  `Q^{ki}`.
* `n7_lemmaP341`, `n7_theorem276`: the whole statements.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace MockTheta.N7

open MockTheta.BlrRadial MockTheta.BlrRoots MockTheta.T2 MockTheta.N6 MockTheta.N8

variable {m : ℕ} {ζ : ℂ}

lemma n7_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : 0 ≤ b) :
    a * b ≤ 1 :=
  calc a * b ≤ 1 * 1 := mul_le_mul ha hb hb0 zero_le_one
    _ = 1 := mul_one 1

/-! ### The `x`-family of Lemma P341 (2) -/

lemma n7_norm_gauss_w {Q x : ℂ} (hQ : ‖Q‖ ≤ 1) (hx : ‖x‖ ≤ 1) (i : ℕ) :
    ‖x ^ i * Q ^ ((i + 1).choose 2)‖ ≤ 1 := by
  rw [norm_mul, norm_pow, norm_pow]
  exact n7_mul_le_one (pow_le_one₀ (norm_nonneg _) hx)
    (pow_le_one₀ (norm_nonneg _) hQ) (by positivity)

/-- For `‖Q‖ < 1`, `‖x‖ ≤ 1`: `Σ_n (Q)_n Q^{n+1}(−xQ)_n = Σ_i xⁱ Q^{i(i+1)/2} ρ_i`, absolutely
convergent. -/
lemma n7_xsum_eq {Q x : ℂ} (hQ : ‖Q‖ < 1) (hx : ‖x‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖(Q; Q)_n * Q ^ (n + 1) * (-(x * Q); Q)_n‖) ∧
    ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * (-(x * Q); Q)_n =
      ∑' i : ℕ, (x ^ i * Q ^ ((i + 1).choose 2)) * bld_row 0 Q i := by
  have h := n7_single_eq hQ (w := fun i ↦ x ^ i * Q ^ ((i + 1).choose 2))
    (n7_norm_gauss_w hQ.le hx)
  have e : ∀ n : ℕ, (-(x * Q); Q)_n =
      ∑ i ∈ range (n + 1), (x ^ i * Q ^ ((i + 1).choose 2)) * qChoose Q n i := fun n ↦ by
    rw [n6_qbinom]; exact sum_congr rfl fun i _ ↦ by ring
  simp_rw [e]
  exact h

/-- **v196 Theorem 206 (a) for the functions**: for `‖Q‖ < 1`, `‖x‖ ≤ 1`,
`Σ_n (Q)_n Q^{n+1}(−xQ)_n = Σ_{a,b≥1} x^{a−1} Q^{a(a−1)/2+ab}(Q^{a+b})_∞` (`a = i + 1`,
`b = j + 1`), both sides absolutely convergent. -/
theorem n7_theorem206a {Q x : ℂ} (hQ : ‖Q‖ < 1) (hx : ‖x‖ ≤ 1) :
    ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * (-(x * Q); Q)_n =
      ∑' p : ℕ × ℕ, x ^ p.1 * Q ^ ((p.1 + 1).choose 2 + (p.1 + 1) * (p.2 + 1)) *
        bld_pinf Q (p.1 + p.2 + 2) := by
  have hs := n7_summable_wg hQ (w := fun i ↦ x ^ i * Q ^ ((i + 1).choose 2))
    (n7_norm_gauss_w hQ.le hx)
  rw [(n7_xsum_eq hQ hx).2, show (fun p : ℕ × ℕ ↦ x ^ p.1 *
      Q ^ ((p.1 + 1).choose 2 + (p.1 + 1) * (p.2 + 1)) * bld_pinf Q (p.1 + p.2 + 2)) =
    fun p : ℕ × ℕ ↦ (x ^ p.1 * Q ^ ((p.1 + 1).choose 2)) * bld_g 0 Q p.1 p.2 from
      funext fun p ↦ by rw [bld_g, pow_add]; ring, hs.tsum_prod]
  exact tsum_congr fun i ↦ by rw [bld_row_eq_tsum, ← tsum_mul_left]

lemma n7_P341_x_bound (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
        ‖∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
            (-(x * bld_Q ζ t); bld_Q ζ t)_n -
          ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * x ^ i‖ ≤ E t := by
  have hs : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ‖x‖ ≤ 1 := fun x hx ↦ by simpa using hx
  obtain ⟨Fv, hFv, hV⟩ := n7_cols_gauss hm hζ
  obtain ⟨E, hE, hb⟩ := n7_core hm hζ hs (fun t i ↦ bld_Q ζ t ^ ((i + 1).choose 2))
    (fun i ↦ ζ ^ ((i + 1).choose 2))
    (fun t ht i ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bld_norm_Q_lt hm hζ ht).le)
    (fun i ↦ (bld_tendsto_Q (ζ := ζ)).pow _)
    ⟨Fv, hFv, by
      filter_upwards [hV] with t hVt x hx
      refine hVt _ fun i ↦ ?_
      rw [norm_mul, norm_pow, norm_pow, bld_norm_Q hm hζ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hs x hx))⟩
  refine ⟨E, hE, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with t hbt ht x hx
  have hQ := bld_norm_Q_lt hm hζ ht
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have e : ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * x ^ i =
      ∑ i ∈ range m, x ^ i * (ζ ^ ((i + 1).choose 2) * bld_lam 0 ζ i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    have h2 : (i + 1) * (i + 0) = (i + 1).choose 2 + (i + 1).choose 2 := by
      rw [add_zero, mul_comm, ← two_mul, blc_two_choose]
    rw [bld_lam, h2, pow_add, bld_poch_root_eq, inv_pow]
    field_simp
  rw [(n7_xsum_eq hQ (hs x hx)).2, e]
  exact hbt x hx

/-- **Lemma P341 (2), the `x`-family** (v251): uniformly for `|x| ≤ 1`,
`lim_{t→0⁺} Σ_{n≥0} (Q)_n Q^{n+1}(−xQ)_n = Σ_{i<m} (ζ)_i ζ^{−i(i+1)/2} xⁱ
= Σ_{n<m} (ζ)_n ζ^{n+1}(−xζ)_n` at `Q = ζe^{−t}`, giving the factor-1 radial limits of `−½σ*`
(`x = 1`) and of `U(−1; q) = Σ_n q^{n+1}(q)_n²` (`x = −1`).

Scope: `ζ` a primitive `m`-th root of unity, `0 < m`; `Q = ζe^{−t}` is `bld_Q ζ t`, `t → 0⁺` is
`𝓝[>] 0`; "uniformly for `|x| ≤ 1`" is `TendstoUniformlyOn` on `Metric.closedBall 0 1`; the
series converges absolutely for `‖Q‖ < 1`, `‖x‖ ≤ 1` (first clause); `(−xQ)_n` is
`(−(x·Q); Q)_n`, `ζ^{−i(i+1)/2}` is `ζ⁻¹ ^ C(i+1, 2)`. The two consequences: `−½σ*(Q)` with `σ*`
the infinite sum `n6_sigsA`, and `U(−1; Q)` written out as `Σ_n Q^{n+1}(Q)_n²`, with limit
`Σ_{i<m} (ζ⁻¹; ζ⁻¹)_i` (the value at `x = −1`). The proof uses the double sum of v196
Theorem 206 (a) in the analytic form `n7_theorem206a`, split as in v250 Theorem 275 (rows
`a ≤ m`, columns `b ≤ m < a`, interior); the tail estimate differs from the text's (which
splits at `a + b ≤ S₀(t)` with Lemma P339): the interior is bounded as in `bld_interior` and the
columns with the Gaussian factor `|Q|^{a(a−1)/2}` (`n7_cols_gauss`).
[formalises: v251 Lemma P341 (2, the x-family)] -/
theorem n7_lemmaP341_x (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    (∀ Q x : ℂ, ‖Q‖ < 1 → ‖x‖ ≤ 1 →
      Summable fun n : ℕ ↦ ‖(Q; Q)_n * Q ^ (n + 1) * (-(x * Q); Q)_n‖) ∧
    TendstoUniformlyOn
      (fun t x ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
        (-(x * bld_Q ζ t); bld_Q ζ t)_n)
      (fun x ↦ ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * x ^ i) (𝓝[>] 0)
      (Metric.closedBall 0 1) ∧
    (∀ x : ℂ, ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * x ^ i =
      ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * (-(x * ζ); ζ)_n) ∧
    Tendsto (fun t ↦ -(1 / 2) * n6_sigsA (bld_Q ζ t)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2))) ∧
    Tendsto (fun t ↦ ∑' n : ℕ, bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n ^ 2) (𝓝[>] 0)
      (𝓝 (∑ i ∈ range m, (ζ⁻¹; ζ⁻¹)_i)) := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  have huni := n7_tendstoUniformlyOn (n7_P341_x_bound hm hζ)
  refine ⟨fun Q x hQ hx ↦ (n7_xsum_eq hQ hx).1, huni, fun x ↦ ?_, ?_, ?_⟩
  · rw [n6_P341_x hq x m, blc_poch_root hm hζ.pow_eq_one le_rfl, zero_mul, sub_zero]
  · have h1 := huni.tendsto_at (show (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp)
    simp only [one_mul, one_pow, mul_one] at h1
    refine h1.congr fun t ↦ ?_
    rw [n6_sigsA, ← mul_assoc, show -(1 / 2 : ℂ) * -2 = 1 by norm_num, one_mul]
    exact tsum_congr fun n ↦ by rw [n6_poch_sq]; ring
  · have h1 := huni.tendsto_at (show (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 by simp)
    simp only [neg_one_mul, neg_neg] at h1
    have e : ∑ i ∈ range m, (ζ⁻¹; ζ⁻¹)_i =
        ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * (-1) ^ i :=
      sum_congr rfl fun i _ ↦ by rw [← n6_poch_inv_alt hq]; ring
    rw [e]
    exact h1.congr fun t ↦ tsum_congr fun n ↦ by ring

/-- **Lemma P341 (2)** (v251), all of it: the finite-product bound, the `O_m(t)` statement for
bounded sequences, the radial limits of Cohen's `σ`, `σ*` (`n6_lemmaP341_2`) and the uniform
limit of the `x`-family with its two consequences (`n7_lemmaP341_x`).

Scope: as in the two parts. `ζ` a primitive `m`-th root of unity in `ℂ`, `0 < m`,
`Q = ζe^{−t}` (`bld_Q ζ t`), `0 < t ≤ 1/m` as `0 < t`, `m·t ≤ 1`; `c_m` is `bld_cm m`; the
product `Π_{s=1}^{⌊n/m⌋}` over `s + 1`, `s < n / m`; "`O_m(t)`" as a bound `C·t` on
`0 < t ≤ 1/m`; `σ`, `σ*` are `n6_sigA`, `n6_sigsA` and their terminating values the truncations
`n6_sigM ζ m`, `n6_sigsM ζ m`; "uniformly for `|x| ≤ 1`" is `TendstoUniformlyOn` on the closed
unit disc; `t → 0⁺` is `𝓝[>] 0`.
[formalises: v251 Lemma P341 (2)] -/
theorem n7_lemmaP341_2 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ((∀ t : ℝ, 0 < t → m * t ≤ 1 → ∀ n : ℕ,
      ‖(bld_Q ζ t; bld_Q ζ t)_n‖ ≤ 2 ^ (m - 1) * Real.exp (2 * m / bld_cm m) *
        ∏ s ∈ range (n / m), (1 - Real.exp (-(m ^ 2 * (s + 1) * t)))) ∧
    (∀ (a : ℕ → ℂ) (A : ℝ), (∀ n, ‖a n‖ ≤ A) → ∃ C, ∀ t : ℝ, 0 < t → m * t ≤ 1 →
      Summable (fun n ↦ a n * bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n) ∧
      ‖∑' n, a n * bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n -
        ∑ n ∈ range m, a n * ζ ^ (n + 1) * (ζ; ζ)_n‖ ≤ C * t) ∧
    (Tendsto (fun t ↦ n6_sigA (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_sigM ζ m)) ∧
      n6_sigM ζ m = -n6_sigsM ζ⁻¹ m) ∧
    (Tendsto (fun t ↦ n6_sigsA (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_sigsM ζ m)) ∧
      n6_sigsM ζ m = -n6_sigM ζ⁻¹ m)) ∧
    ((∀ Q x : ℂ, ‖Q‖ < 1 → ‖x‖ ≤ 1 →
      Summable fun n : ℕ ↦ ‖(Q; Q)_n * Q ^ (n + 1) * (-(x * Q); Q)_n‖) ∧
    TendstoUniformlyOn
      (fun t x ↦ ∑' n : ℕ, (bld_Q ζ t; bld_Q ζ t)_n * bld_Q ζ t ^ (n + 1) *
        (-(x * bld_Q ζ t); bld_Q ζ t)_n)
      (fun x ↦ ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * x ^ i) (𝓝[>] 0)
      (Metric.closedBall 0 1) ∧
    (∀ x : ℂ, ∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2) * x ^ i =
      ∑ n ∈ range m, (ζ; ζ)_n * ζ ^ (n + 1) * (-(x * ζ); ζ)_n) ∧
    Tendsto (fun t ↦ -(1 / 2) * n6_sigsA (bld_Q ζ t)) (𝓝[>] 0)
      (𝓝 (∑ i ∈ range m, (ζ; ζ)_i * ζ⁻¹ ^ ((i + 1).choose 2))) ∧
    Tendsto (fun t ↦ ∑' n : ℕ, bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n ^ 2) (𝓝[>] 0)
      (𝓝 (∑ i ∈ range m, (ζ⁻¹; ζ⁻¹)_i))) :=
  ⟨n6_lemmaP341_2 hm hζ, n7_lemmaP341_x hm hζ⟩

/-- **Lemma P341** (v251), both parts: (1) the master `q`-binomial Habiro congruence with the
`x`-identity, the Kontsevich–Zagier and Cohen congruences (`n6_lemmaP341_1`); (2) the uniform
finite-product bound and the factor-1 radial limits (`n7_lemmaP341_2`).

Scope: the statements are those of `n6_lemmaP341_1` (any commutative ring with `q·qi = 1`, the
congruences as exact identities with explicit quotients) and `n7_lemmaP341_2` (`ζ ∈ ℂ` a
primitive `m`-th root of unity, `0 < m`), quantified over all their arguments; see their
docstrings for the conventions.
[formalises: v251 Lemma P341] -/
theorem n7_lemmaP341 : type_of% @n6_lemmaP341_1 ∧ type_of% @n7_lemmaP341_2 :=
  ⟨@n6_lemmaP341_1, @n7_lemmaP341_2⟩

/-! ### Theorem 276 (2) -/

/-- `v_κ(x; Q) = Q^κ Σ_{l≥0} (Q)_l Q^{l+1} H_{κ+l}(x; Q)` (v251 §1). -/
noncomputable def n7_vA (κ : ℕ) (x Q : ℂ) : ℂ :=
  Q ^ κ * ∑' l : ℕ, (Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) x

/-- At `x = 1` this is `n8_v`. -/
lemma n7_vA_one (κ : ℕ) (Q : ℂ) : n7_vA κ 1 Q = n8_v κ Q := rfl

lemma n7_summable_v {Q : ℂ} (hQ : ‖Q‖ < 1) (κ : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Summable fun l : ℕ ↦ ‖(Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) x‖ := by
  set K := Real.exp (1 / (1 - ‖Q‖)) ^ 2 / (‖bld_pinf Q 1‖ / Real.exp (1 / (1 - ‖Q‖))) ^ 2
    with hK
  have hb : ∀ l : ℕ, ‖(Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) x‖ ≤
      K * ‖Q‖ * ((l : ℝ) ^ 1 * ‖Q‖ ^ l) + K * (κ + 1) * ‖Q‖ * ‖Q‖ ^ l := fun l ↦ by
    have e : (Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) x =
        Q ^ (l + 1) * ∑ i ∈ range (κ + l + 1), (Q; Q)_l * qChoose Q (l + κ) i * x ^ i := by
      rw [blc_H, add_comm κ l]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [e, norm_mul, norm_pow]
    have h1 : ‖∑ i ∈ range (κ + l + 1), (Q; Q)_l * qChoose Q (l + κ) i * x ^ i‖ ≤
        (κ + l + 1) * K := by
      refine (norm_sum_le _ _).trans ?_
      have := sum_le_card_nsmul (range (κ + l + 1))
        (fun i ↦ ‖(Q; Q)_l * qChoose Q (l + κ) i * x ^ i‖) K fun i _ ↦ by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
            (bld_norm_poch_choose_le hQ κ l i)
      simpa only [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using this
    calc ‖Q‖ ^ (l + 1) * ‖∑ i ∈ range (κ + l + 1), (Q; Q)_l * qChoose Q (l + κ) i * x ^ i‖
        ≤ ‖Q‖ ^ (l + 1) * ((κ + l + 1) * K) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hg := summable_geometric_of_lt_one (norm_nonneg Q) hQ
  have hp : Summable fun l : ℕ ↦ (l : ℝ) ^ 1 * ‖Q‖ ^ l :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [norm_norm])
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
    ((hp.mul_left _).add (hg.mul_left _))

/-- `v_{κ+1}(x; Q) = Q·v_κ(Qx; Q) + Qx·v_κ(x; Q)` for `‖Q‖ < 1`, `‖x‖ ≤ 1`. -/
lemma n7_vA_succ {Q : ℂ} (hQ : ‖Q‖ < 1) (κ : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    n7_vA (κ + 1) x Q = Q * n7_vA κ (Q * x) Q + Q * x * n7_vA κ x Q := by
  have hQx : ‖Q * x‖ ≤ 1 := by
    rw [norm_mul]; exact n7_mul_le_one hQ.le hx (norm_nonneg _)
  have h1 := (n7_summable_v hQ κ hQx).of_norm
  have h2 := ((n7_summable_v hQ κ hx).of_norm).mul_left x
  have e : ∀ l : ℕ, (Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + 1 + l) x =
      (Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) (Q * x) +
        x * ((Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) x) := fun l ↦ by
    rw [show κ + 1 + l = κ + l + 1 by ring, rk_H_succ]; ring
  rw [n7_vA, n7_vA, n7_vA, tsum_congr e, h1.tsum_add h2, tsum_mul_left, pow_succ]
  ring

lemma n7_vA_zero {Q : ℂ} (hQ : ‖Q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    n7_vA 0 x Q = ∑' i : ℕ, x ^ i * bld_row 0 Q i := by
  have h : n7_vA 0 x Q = bld_G1 x Q := by
    simp only [n7_vA, bld_G1, pow_zero, one_mul, zero_add]
  rw [h, bld_G1_eq_T hQ hx, ← (bld_T_rows hQ hx 0).tsum_eq]
  simp only [add_zero]

/-- The estimate of the induction step. -/
lemma n7_step_bound {Q ζ x V1 L1 V2 L2 P Pζ : ℂ} {E1 E2 B : ℝ} (hQ : ‖Q‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (h1 : ‖V1 - L1‖ ≤ E1) (h2 : ‖V2 - L2‖ ≤ E2) (hL1 : ‖L1‖ ≤ B)
    (hL2 : ‖L2‖ ≤ B) :
    ‖(Q * V1 + P * x * V2) - (ζ * L1 + Pζ * x * L2)‖ ≤
      E1 + ‖Q - ζ‖ * B + E2 + ‖P - Pζ‖ * B := by
  have e : (Q * V1 + P * x * V2) - (ζ * L1 + Pζ * x * L2) =
      Q * (V1 - L1) + (Q - ζ) * L1 + P * x * (V2 - L2) + (P - Pζ) * x * L2 := by ring
  rw [e]
  have a1 : ‖Q * (V1 - L1)‖ ≤ E1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hQ).trans h1
  have a2 : ‖(Q - ζ) * L1‖ ≤ ‖Q - ζ‖ * B := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hL1 (norm_nonneg _)
  have a3 : ‖P * x * (V2 - L2)‖ ≤ E2 := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (n7_mul_le_one hP hx (norm_nonneg _))).trans h2
  have a4 : ‖(P - Pζ) * x * L2‖ ≤ ‖P - Pζ‖ * B := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hL2) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) a3)) a4)

/-- The induction for Theorem 276 (2), at the moving points `Q^k x`: for `‖x‖ ≤ r < 1`,
`‖v_κ(Q^k x; Q) − v_κ^{(m)}(ζ^k x; ζ)‖ ≤ E(t) → 0` at `Q = ζe^{−t}`. -/
lemma n7_v_bound (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (κ : ℕ) : ∀ k : ℕ, ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ x ∈ Metric.closedBall (0 : ℂ) r,
        ‖n7_vA κ (bld_Q ζ t ^ k * x) (bld_Q ζ t) - rk_v340 ζ κ m (ζ ^ k * x)‖ ≤ E t := by
  have hs : ∀ x ∈ Metric.closedBall (0 : ℂ) r, ‖x‖ ≤ r := fun x hx ↦ by simpa using hx
  have hs1 : ∀ x ∈ Metric.closedBall (0 : ℂ) r, ‖x‖ ≤ 1 := fun x hx ↦ (hs x hx).trans hr.le
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  induction κ with
  | zero =>
    intro k
    obtain ⟨Fv, hFv, hV⟩ := n7_cols_geom hm hζ hr0 hr
    obtain ⟨E, hE, hb⟩ := n7_core hm hζ hs1 (fun t i ↦ bld_Q ζ t ^ (k * i))
      (fun i ↦ ζ ^ (k * i))
      (fun t ht i ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (bld_norm_Q_lt hm hζ ht).le)
      (fun i ↦ (bld_tendsto_Q (ζ := ζ)).pow _)
      ⟨Fv, hFv, by
        filter_upwards [hV, self_mem_nhdsWithin] with t hVt ht x hx
        refine hVt _ fun i ↦ ?_
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖x‖ ^ (i + m) * ‖bld_Q ζ t‖ ^ (k * (i + m)) ≤ r ^ (i + m) * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hs x hx) _)
                (pow_le_one₀ (norm_nonneg _) (bld_norm_Q_lt hm hζ ht).le) (by positivity)
                (by positivity)
          _ ≤ r ^ i := by rw [mul_one]; exact pow_le_pow_of_le_one hr0 hr.le (by omega)⟩
    refine ⟨E, hE, ?_⟩
    filter_upwards [hb, self_mem_nhdsWithin] with t hbt ht x hx
    have hQ := bld_norm_Q_lt hm hζ ht
    have hy : ‖bld_Q ζ t ^ k * x‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact n7_mul_le_one (pow_le_one₀ (norm_nonneg _) hQ.le) (hs1 x hx)
        (norm_nonneg _)
    have e1 : n7_vA 0 (bld_Q ζ t ^ k * x) (bld_Q ζ t) =
        ∑' i : ℕ, (x ^ i * bld_Q ζ t ^ (k * i)) * bld_row 0 (bld_Q ζ t) i := by
      rw [n7_vA_zero hQ hy]
      exact tsum_congr fun i ↦ by rw [mul_pow, ← pow_mul]; ring
    have e2 : rk_v340 ζ 0 m (ζ ^ k * x) =
        ∑ i ∈ range m, x ^ i * (ζ ^ (k * i) * bld_lam 0 ζ i) := by
      have h := (bld_term_sums hm hζ (ζ ^ k * x)).1
      simp only [rk_v340, pow_zero, one_mul, zero_add]
      rw [← h]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [bld_lam, bld_poch_root_eq, inv_pow, mul_pow, ← pow_mul, add_zero, mul_comm (i + 1) i]
      ring
    rw [e1, e2]
    exact hbt x hx
  | succ κ ih =>
    intro k
    obtain ⟨E1, hE1, hb1⟩ := ih (k + 1)
    obtain ⟨E2, hE2, hb2⟩ := ih k
    have hcont : Continuous fun y : ℂ ↦ rk_v340 ζ κ m y := by
      unfold rk_v340 blc_H; fun_prop
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hcont.continuousOn
    have hQt := bld_tendsto_Q (ζ := ζ)
    refine ⟨fun t ↦ E1 t + ‖bld_Q ζ t - ζ‖ * B + E2 t +
      ‖bld_Q ζ t ^ (k + 1) - ζ ^ (k + 1)‖ * B, ?_, ?_⟩
    · have h1 : Tendsto (fun t ↦ ‖bld_Q ζ t - ζ‖ * B) (𝓝[>] 0) (𝓝 0) := by
        have := ((hQt.sub (tendsto_const_nhds (x := ζ))).norm).mul_const B
        simpa using this
      have h2 : Tendsto (fun t ↦ ‖bld_Q ζ t ^ (k + 1) - ζ ^ (k + 1)‖ * B) (𝓝[>] 0) (𝓝 0) := by
        have := (((hQt.pow (k + 1)).sub (tendsto_const_nhds (x := ζ ^ (k + 1)))).norm).mul_const B
        simpa using this
      simpa using ((hE1.add h1).add hE2).add h2
    · filter_upwards [hb1, hb2, self_mem_nhdsWithin] with t h1 h2 ht x hx
      have hQ := bld_norm_Q_lt hm hζ ht
      have hx1 := hs1 x hx
      have hy : ‖bld_Q ζ t ^ k * x‖ ≤ 1 := by
        rw [norm_mul, norm_pow]
        exact n7_mul_le_one (pow_le_one₀ (norm_nonneg _) hQ.le) hx1
          (norm_nonneg _)
      have hyζ : ∀ j : ℕ, ζ ^ j * x ∈ Metric.closedBall (0 : ℂ) 1 := fun j ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, norm_pow, hζ1, one_pow, one_mul]; exact hx1
      have e1 : n7_vA (κ + 1) (bld_Q ζ t ^ k * x) (bld_Q ζ t) =
          bld_Q ζ t * n7_vA κ (bld_Q ζ t ^ (k + 1) * x) (bld_Q ζ t) +
            bld_Q ζ t ^ (k + 1) * x * n7_vA κ (bld_Q ζ t ^ k * x) (bld_Q ζ t) := by
        rw [n7_vA_succ hQ κ hy, ← mul_assoc (bld_Q ζ t) (bld_Q ζ t ^ k) x, ← pow_succ']
      have e2 : rk_v340 ζ (κ + 1) m (ζ ^ k * x) =
          ζ * rk_v340 ζ κ m (ζ ^ (k + 1) * x) + ζ ^ (k + 1) * x * rk_v340 ζ κ m (ζ ^ k * x) := by
        rw [rk_v340_succ, ← mul_assoc ζ (ζ ^ k) x, ← pow_succ']
      rw [e1, e2]
      exact n7_step_bound hQ.le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hQ.le) hx1
        (h1 x hx) (h2 x hx) (hB _ (hyζ (k + 1))) (hB _ (hyζ k))

/-- **Theorem 276 (2)** (v251): for a primitive `m`-th root of unity `ζ`, every `κ ≥ 0` and
every `r < 1`, uniformly on `|x| ≤ r`,
`lim_{t→0⁺} v_κ(x; ζe^{−t}) = v_κ^{(m)}(x; ζ) = π_κ(x; ζ) + x^κ Σ_{n<m} (ζ)_n ζ^{−n(n+1)−κn} xⁿ`.

Scope: `ζ ∈ ℂ`, `0 < m`; `v_κ(x; Q) = Q^κ Σ_{l≥0} (Q)_l Q^{l+1} H_{κ+l}(x; Q)` is `n7_vA κ x Q`
(the series converges absolutely for `‖Q‖ < 1`, `‖x‖ ≤ 1`, first clause), `v_κ^{(m)}(x; ζ)` is
`rk_v340 ζ κ m x`, `π_κ(x; ζ)` is `rk_π340 ζ κ x` of Lemma P340, `ζ^{−k}` is `ζ⁻¹ ^ k`;
`Q = ζe^{−t}` is `bld_Q ζ t`, `t → 0⁺` is `𝓝[>] 0`; "uniformly on `|x| ≤ r`" is
`TendstoUniformlyOn` on `Metric.closedBall 0 r`, for every real `r < 1` (the text's
`0 < r < 1`). The proof is the text's induction with `v_{κ+1}(x) = Q v_κ(Qx) + Qx v_κ(x)`;
instead of the uniform continuity of `v_κ^{(m)}` it carries the points `Q^k x` through the
induction, and the case `κ = 0` (v250 Theorem 275 (2), uniformly) is `n7_core`.
[formalises: v251 Theorem 276 (2)] -/
theorem n7_theorem276_2 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (κ : ℕ) :
    (∀ Q x : ℂ, ‖Q‖ < 1 → ‖x‖ ≤ 1 →
      Summable fun l : ℕ ↦ ‖(Q; Q)_l * Q ^ (l + 1) * blc_H Q (κ + l) x‖) ∧
    (∀ r : ℝ, r < 1 → TendstoUniformlyOn (fun t x ↦ n7_vA κ x (bld_Q ζ t))
      (fun x ↦ rk_v340 ζ κ m x) (𝓝[>] 0) (Metric.closedBall 0 r)) ∧
    ∀ x : ℂ, rk_v340 ζ κ m x = rk_π340 ζ κ x +
      x ^ κ * ∑ n ∈ range m, (ζ; ζ)_n * ζ⁻¹ ^ (n * (n + 1) + κ * n) * x ^ n := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  refine ⟨fun Q x hQ hx ↦ n7_summable_v hQ κ hx, fun r hr ↦ ?_, fun x ↦ ?_⟩
  · rcases lt_or_ge r 0 with h | h
    · rw [Metric.closedBall_eq_empty.2 h]; exact tendstoUniformlyOn_empty
    · obtain ⟨E, hE, hb⟩ := n7_v_bound hm hζ h hr κ 0
      exact n7_tendstoUniformlyOn ⟨E, hE, by simpa only [pow_zero, one_mul] using hb⟩
  · obtain ⟨c, hc⟩ := lemmaP340_1 hq κ m x
    rw [hc, blc_poch_root hm hζ.pow_eq_one le_rfl, zero_mul, add_zero]
    rfl

/-- **Theorem 276** (v251), all three parts: (1) the Habiro congruences
`2u_{−κ}^{(M)} ≡ 𝒢_κ^{(M)} (mod (q)_M)` and the terminating values (`n6_theorem276_1`); (2) the
radial limits of `v_κ(x; ·)`, uniformly on `|x| ≤ r < 1`, without a factor 2
(`n7_theorem276_2`); (3) the radial limits `u_{−κ}(ζe^{−t}) → 𝒢(−ζ^{−κ}; ζ^{−1})
= 2u_{−κ}^{term}(ζ)` (`MockTheta.N8.n8_theorem276_3`).

Scope: the statements are those of the three parts, quantified over all their arguments: (1) in
every commutative ring with `q·qi = 1` and, for the terminating values, in every field at a
primitive `m`-th root of unity; (2), (3) at every primitive `m`-th root of unity `ζ ∈ ℂ`,
`0 < m`, and every `κ`. In (3), `u_{−κ}(Q)` is `n8_u κ Q`, the lattice value of v149/v154 summed
as a power series on `‖Q‖ < 1`; it equals `½(v_κ(1; Q) − π_κ(Q))` there
(`MockTheta.N8.n8_two_u_eq`, the analytic form of v154 Corollary 29, with `v_κ(1; Q)`
`= n7_vA κ 1 Q`, `n7_vA_one`). See the docstrings of the parts for the conventions.
[formalises: v251 Theorem 276] -/
theorem n7_theorem276 :
    type_of% @n6_theorem276_1 ∧ type_of% @n7_theorem276_2 ∧ type_of% @n8_theorem276_3 :=
  ⟨@n6_theorem276_1, @n7_theorem276_2, @n8_theorem276_3⟩

end MockTheta.N7
