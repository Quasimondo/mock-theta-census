module

public import MockTheta.N6C101
public import QSeries.Analytic.OddRootRadial
import Mathlib.Tactic

/-!
# v236 Lemma P314: the convergent partner `f₁(z; q)` at roots of unity of odd order

`m` odd, `gcd(h, m) = 1`, `ζ = e(h/m)`, `f₁(z; q) = Σ_n z^{−n} q^{n²+n}/(−q; q)_n` (`n9_f1z`),
`F_{[m]}(z; ζ) = Σ_{n<m} zⁿ ζ^{n(n+1)/2}(−ζ; ζ)_n` (`n9_Fm`).

(a) For `|z| > 2^{−1/m}` the series `f₁(z; ζ)` converges absolutely with `m`-block ratio
`1/(2z^m)` and `(1/(2z))·f₁(z; ζ) = F_{[m]}(z; ζ)/(2z^m − 1)` (`n9_p314_a`): `(−ζ; ζ)_{n+m} =
2(−ζ; ζ)_n`, the reversal `(−ζ; ζ)_{m−1−n}(−ζ; ζ)_n = ζ^{n(n+1)/2}` and
`QSeries.Analytic.tsum_of_block_ratio`.

(b) For `|z| ≥ 1`, `f₁(z; ζe^{−t}) = f₁(z; ζ) + O(t)`, the same for the moving parameter `z = q`
(`f₁(q; q) = f₀(q)`), and the radial limits `f₁(rζ) → f₁(ζ) = 2(ψ₁)_{[m]}(ζ)`,
`f₀(rζ) → f₀(ζ) = 2(ψ₀)_{[m]}(ζ)` (`n9_p314_b`), from the block domination with rate
`QSeries.Analytic.oddRoot_radial` (in the form `n9_radial`, also used for Theorem 248 (b)).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N9

open MockTheta.N6 QSeries.Analytic

/-! ### Pochhammer symbols at roots of unity of odd order -/

/-- `(−x; η)_m = 1 + x^m` for a primitive `m`-th root of unity `η`, `m` odd. -/
lemma n9_poch_neg_m {η : ℂ} {m : ℕ} (hη : IsPrimitiveRoot η m) (hm : Odd m) (x : ℂ) :
    (-x; η)_m = 1 + x ^ m := by
  rw [← prod_one_add_mul_pow hη hm x]
  unfold qPochhammer
  exact prod_congr rfl fun l _ ↦ by ring

lemma n9_poch_ne_zero {x η : ℂ} {m : ℕ} (hm : Odd m) (hx : x ^ m = 1) (hη : η ^ m = 1)
    (n : ℕ) : (-x; η)_n ≠ 0 := by
  unfold qPochhammer
  refine prod_ne_zero_iff.2 fun i _ h ↦ ?_
  have h1 : x * η ^ i = -1 := by linear_combination h
  have h2 : (x * η ^ i) ^ m = 1 := by
    rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hη, one_pow]
  rw [h1, hm.neg_one_pow] at h2
  norm_num at h2

/-- `(−x; η)_{n+m} = 2(−x; η)_n` for `x^m = 1`. -/
lemma n9_poch_add_m {η : ℂ} {m : ℕ} (hη : IsPrimitiveRoot η m) (hm : Odd m) {x : ℂ}
    (hx : x ^ m = 1) (n : ℕ) : (-x; η)_(n + m) = 2 * (-x; η)_n := by
  rw [qPochhammer_add', show -x * η ^ n = -(x * η ^ n) by ring, n9_poch_neg_m hη hm, mul_pow,
    hx, ← pow_mul, mul_comm n m, pow_mul, hη.pow_eq_one, one_pow]
  ring

lemma n9_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

lemma n9_tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 := n9_tri n
  have h2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := n9_tri (n + 1)
  have h3 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

/-- `ζ^{i(i+1)/2} = ζ^{j(j+1)/2}` for `i + j + 1 = m`, `m` odd, `ζ^m = 1`. -/
lemma n9_tri_reflect {ζ : ℂ} {m : ℕ} (hm : Odd m) (hζ : ζ ^ m = 1) {i j : ℕ}
    (hij : i + j + 1 = m) : ζ ^ (i * (i + 1) / 2) = ζ ^ (j * (j + 1) / 2) := by
  wlog hle : i ≤ j generalizing i j
  · exact (this (by omega) (by omega)).symm
  obtain ⟨c, hc⟩ := hm
  obtain ⟨d, hd⟩ : ∃ d, j = i + 2 * d := ⟨(j - i) / 2, by omega⟩
  have key : j * (j + 1) / 2 = i * (i + 1) / 2 + d * m := by
    have h1 := n9_tri i
    have h2 := n9_tri j
    have h3 : j * (j + 1) = i * (i + 1) + 2 * (d * m) := by
      subst hd; rw [← hij]; ring
    omega
  rw [key, pow_add, pow_mul', hζ, one_pow, mul_one]

/-- The reversal `(−ζ; ζ)_{m−1−n}(−ζ; ζ)_n = ζ^{n(n+1)/2}` for `n < m`. -/
lemma n9_poch_reflect {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) :
    ∀ n, n < m → (-ζ; ζ)_(m - 1 - n) * (-ζ; ζ)_n = ζ ^ (n * (n + 1) / 2) := by
  have hζm := hζ.pow_eq_one
  intro n
  induction n with
  | zero =>
    intro h0
    have h1 := n9_poch_neg_m hζ hm ζ
    have h2 : (-ζ; ζ)_m = (-ζ; ζ)_(m - 1) * (1 - -ζ * ζ ^ (m - 1)) := by
      conv_lhs => rw [show m = m - 1 + 1 by omega]
      exact qPochhammer_succ'
    have h3 : -ζ * ζ ^ (m - 1) = -1 := by
      rw [neg_mul, ← pow_succ', Nat.sub_add_cancel h0, hζm]
    rw [h2, h3, hζm] at h1
    rw [Nat.sub_zero, qPochhammer_zero, mul_one, Nat.zero_mul, Nat.zero_div, pow_zero]
    linear_combination h1 / 2
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, m - 1 - n = k + 1 := ⟨m - 2 - n, by omega⟩
    have hk' : m - 1 - (n + 1) = k := by omega
    rw [hk, qPochhammer_succ'] at ih'
    rw [hk', qPochhammer_succ', n9_tri_succ, pow_add]
    have hprod : ζ ^ k * ζ * ζ ^ (n + 1) = 1 := by
      rw [← pow_succ, ← pow_add, show k + 1 + (n + 1) = m by omega, hζm]
    linear_combination ζ ^ (n + 1) * ih' - ((-ζ; ζ)_k * (-ζ; ζ)_n) * hprod

/-! ### The functions -/

/-- `f₁(z; q) = Σ_n z^{−n} q^{n²+n}/(−q; q)_n`. -/
def n9_f1z (z q : ℂ) : ℂ := ∑' n : ℕ, z⁻¹ ^ n * q ^ (n ^ 2 + n) / (-q; q)_n

/-- The truncation `F_{[m]}(z; ζ) = Σ_{n<m} zⁿ ζ^{n(n+1)/2}(−ζ; ζ)_n`. -/
def n9_Fm (m : ℕ) (z ζ : ℂ) : ℂ := ∑ n ∈ range m, z ^ n * ζ ^ (n * (n + 1) / 2) * (-ζ; ζ)_n

lemma n9_f1z_one (q : ℂ) : n9_f1z 1 q = n6_c101_f1 q := by
  simp [n9_f1z, n6_c101_f1]

lemma n9_f1z_self {q : ℂ} (hq : q ≠ 0) : n9_f1z q q = n6_c101_f0 q := by
  unfold n9_f1z n6_c101_f0
  refine tsum_congr fun n ↦ ?_
  rw [pow_add, inv_pow, ← mul_assoc, mul_comm _ (q ^ n ^ 2), mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n hq), mul_one]

lemma n9_Fm_one (m : ℕ) (ζ : ℂ) : n9_Fm m 1 ζ = n6_c101_psi1m m ζ := by
  simp [n9_Fm, n6_c101_psi1m]

lemma n9_Fm_self (m : ℕ) (ζ : ℂ) : ζ * n9_Fm m ζ ζ = n6_c101_psi0m m ζ := by
  unfold n9_Fm n6_c101_psi0m
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [n9_tri_succ, pow_add, pow_succ]
  ring

/-! ### Lemma P314 (a) -/

/-- The terms of `f₁(z; ζ)` repeat with ratio `1/(2z^m)` per block of `m` terms. -/
lemma n9_p314_ratio {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (z : ℂ) (n : ℕ) :
    z⁻¹ ^ (n + m) * ζ ^ ((n + m) ^ 2 + (n + m)) / (-ζ; ζ)_(n + m) =
      1 / (2 * z ^ m) * (z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n) := by
  rw [n9_poch_add_m hζ hm hζ.pow_eq_one, pow_add,
    show (n + m) ^ 2 + (n + m) = (n ^ 2 + n) + m * (2 * n + m + 1) by ring, pow_add, pow_mul,
    hζ.pow_eq_one, one_pow, inv_pow, inv_pow]
  ring

/-- `z^{m−1}·Σ_{n<m} z^{−n}ζ^{n²+n}/(−ζ; ζ)_n = F_{[m]}(z; ζ)`. -/
lemma n9_p314_reverse {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) {z : ℂ}
    (hz : z ≠ 0) :
    z ^ (m - 1) * ∑ n ∈ range m, z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n = n9_Fm m z ζ := by
  have hζm := hζ.pow_eq_one
  rw [n9_Fm, mul_sum,
    ← sum_range_reflect (fun n ↦ z ^ n * ζ ^ (n * (n + 1) / 2) * (-ζ; ζ)_n)]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' := mem_range.1 hn
  have hG : (-ζ; ζ)_n ≠ 0 := n9_poch_ne_zero hm hζm hζm n
  have h1 := n9_poch_reflect hζ hm n hn'
  have h2 : ζ ^ ((m - 1 - n) * (m - 1 - n + 1) / 2) = ζ ^ (n * (n + 1) / 2) :=
    n9_tri_reflect hm hζm (by omega)
  have h3 : z ^ (m - 1) = z ^ (m - 1 - n) * z ^ n := by
    rw [← pow_add]; congr 1; omega
  have h4 : ζ ^ (n ^ 2 + n) = ζ ^ (n * (n + 1) / 2) * ζ ^ (n * (n + 1) / 2) := by
    rw [← pow_add]; congr 1
    have := n9_tri n
    nlinarith
  have h5 : (-ζ; ζ)_(m - 1 - n) = ζ ^ (n * (n + 1) / 2) / (-ζ; ζ)_n := by
    rw [eq_div_iff hG]; exact h1
  rw [h2, h3, h4, h5, inv_pow]
  field_simp

lemma n9_two_rpow_lt {m : ℕ} (hm0 : 0 < m) {x : ℝ} (hx : (2 : ℝ) ^ (-(1 / (m : ℝ))) < x) :
    1 < 2 * x ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (m : ℝ))) := Real.rpow_nonneg (by norm_num) _
  have h1 := pow_lt_pow_left₀ hx h0 hm0.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, one_div,
    inv_mul_cancel₀ hm'.ne', Real.rpow_neg_one] at h1
  linarith

/-- **Lemma P314 (a)** (v236): for odd `m`, `gcd(h, m) = 1`, `ζ = e(h/m)` and `z ∈ ℂ` with
`|z| > 2^{−1/m}`, the series `f₁(z; ζ) = Σ_n z^{−n}ζ^{n²+n}/(−ζ; ζ)_n` converges absolutely, its
terms repeat with ratio `1/(2z^m)` per block of `m` terms, and
`(1/(2z))·f₁(z; ζ) = F_{[m]}(z; ζ)/(2z^m − 1)`.

Scope: `f₁(z; ζ)` is the `tsum` `n9_f1z z ζ`, `F_{[m]}(z; ζ)` is `n9_Fm m z ζ`, `(−ζ; ζ)_n` is
`qPochhammer (−ζ) ζ n`; absolute convergence is stated as summability of the norms.

[formalises: v236 Lemma P314 (a)] -/
theorem n9_p314_a {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) {z : ℂ} (hz : (2 : ℝ) ^ (-(1 / (m : ℝ))) < ‖z‖) :
    Summable (fun n : ℕ ↦ ‖z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n‖) ∧
    (∀ n : ℕ, z⁻¹ ^ (n + m) * ζ ^ ((n + m) ^ 2 + (n + m)) / (-ζ; ζ)_(n + m) =
      1 / (2 * z ^ m) * (z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n)) ∧
    1 / (2 * z) * n9_f1z z ζ = n9_Fm m z ζ / (2 * z ^ m - 1) := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hz1 := n9_two_rpow_lt hm0 hz
  have hz0 : z ≠ 0 := by
    rw [← norm_pos_iff]
    exact lt_of_le_of_lt (Real.rpow_nonneg (by norm_num) _) hz
  have hc : ‖1 / (2 * z ^ m)‖ < 1 := by
    rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_ofNat,
      div_lt_one (by linarith)]
    exact hz1
  have hratio := n9_p314_ratio hprim hm z
  refine ⟨summable_norm_of_block_ratio
    (f := fun n ↦ z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n) hm0 hc hratio, hratio, ?_⟩
  have hsum := tsum_of_block_ratio
    (f := fun n ↦ z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n) hm0 hc hratio
  have hrev := n9_p314_reverse hprim hm hz0
  have hzm : z ^ m = z ^ (m - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hm0]
  have hne : 2 * (z ^ (m - 1) * z) - 1 ≠ 0 := by
    intro h0
    have : 2 * z ^ m = 1 := by rw [hzm]; linear_combination h0
    have hn := congrArg norm this
    rw [norm_mul, norm_pow, Complex.norm_ofNat, norm_one] at hn
    linarith
  have hzp : z ^ (m - 1) ≠ 0 := pow_ne_zero _ hz0
  rw [n9_f1z, hsum, ← hrev, hzm]
  field_simp

/-! ### Radial continuity with rate -/

/-- `QSeries.Analytic.oddRoot_radial` for `G(q) = Σ_n d_n q^{e_n}/P(q, n + s)` with
`P(ρζ, n) = Π_{j<n}(1 + (ρζ)^{aj+b})`: `‖G(ρζ) − G(ζ)‖ ≤ C(1 − ρ)` for `ρ₀ ≤ ρ ≤ 1`. -/
theorem n9_radial {ζ : ℂ} {m a : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (ha : a.Coprime m)
    (ha2 : a ≤ 2) (b s : ℕ) (Pq : ℂ → ℕ → ℂ)
    (hP : ∀ (ρ : ℝ) (n : ℕ), Pq ((ρ : ℂ) * ζ) n = oddRootProd ζ a b ρ n) {d : ℕ → ℂ}
    (hd : ∀ n, ‖d n‖ ≤ 1) {e : ℕ → ℕ} (he : ∀ n, n ^ 2 ≤ e n) {E : ℕ}
    (heE : ∀ n, e n ≤ E * (n + 1) ^ 2) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ‖(fun q : ℂ ↦ ∑' n, d n * q ^ e n / Pq q (n + s)) ((ρ : ℂ) * ζ) -
        ∑' n, d n * ζ ^ e n / Pq ζ (n + s)‖ ≤ C * (1 - ρ) := by
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.pos.ne'
  obtain ⟨C, ρ₀, h0, h1, hb⟩ := oddRoot_radial hζ hm ha ha2 b s
    (d := fun n ↦ d n * ζ ^ e n)
    (fun n ↦ by rw [norm_mul, norm_pow, hζn, one_pow, mul_one]; exact hd n) he heE
  refine ⟨C, ρ₀, h0, h1, fun ρ hρ hρ1 ↦ ?_⟩
  have hP1 : ∀ n, Pq ζ n = oddRootProd ζ a b 1 n := fun n ↦ by
    have := hP 1 n
    rwa [ofReal_one, one_mul] at this
  have e1 : ∑' n, d n * ((ρ : ℂ) * ζ) ^ e n / Pq ((ρ : ℂ) * ζ) (n + s) =
      ∑' n, d n * ζ ^ e n * (ρ : ℂ) ^ e n / oddRootProd ζ a b ρ (n + s) :=
    tsum_congr fun n ↦ by rw [hP, mul_pow]; ring
  have e2 : ∑' n, d n * ζ ^ e n / Pq ζ (n + s) =
      ∑' n, d n * ζ ^ e n * ((1 : ℝ) : ℂ) ^ e n / oddRootProd ζ a b 1 (n + s) :=
    tsum_congr fun n ↦ by rw [hP1, ofReal_one, one_pow, mul_one]
  change ‖∑' n, d n * ((ρ : ℂ) * ζ) ^ e n / Pq ((ρ : ℂ) * ζ) (n + s) - _‖ ≤ _
  rw [e1, e2]
  exact (hb ρ hρ hρ1).2

/-- From `‖G(ρζ) − L‖ ≤ C(1 − ρ)` to `q = ζe^{−t}` and to the radial limit. -/
lemma n9_rho_to_t {ζ : ℂ} {G : ℂ → ℂ} {L : ℂ}
    (h : ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ‖G ((ρ : ℂ) * ζ) - L‖ ≤ C * (1 - ρ)) :
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖G (ζ * (Real.exp (-t) : ℂ)) - L‖ ≤ C * t) ∧
    Tendsto (fun r : ℝ ↦ G ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 L) := by
  obtain ⟨C, ρ₀, h0, h1, hb⟩ := h
  have hb' : ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 → ‖G ((ρ : ℂ) * ζ) - L‖ ≤ |C| * (1 - ρ) :=
    fun ρ hρ hρ1 ↦ (hb ρ hρ hρ1).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  constructor
  · refine ⟨|C|, -Real.log ρ₀, neg_pos.2 (Real.log_neg h0 h1), fun t ht ht0 ↦ ?_⟩
    have hρ : ρ₀ ≤ Real.exp (-t) := by
      rw [← Real.exp_log h0]; exact Real.exp_le_exp.2 (by linarith)
    have hρ1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [mul_comm ζ]
    refine (hb' _ hρ hρ1).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    linarith [Real.add_one_le_exp (-t)]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun r : ℝ ↦ |C| * (1 - r)) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous fun r : ℝ ↦ |C| * (1 - r) := by fun_prop
      have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ)) (hc.tendsto 1)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT h1] with r hr
    exact hb' r hr.1.le hr.2.le

/-- `(−q; q)_n` at `q = ρζ` is `Π_{j<n}(1 + (ρζ)^{j+1})`. -/
lemma n9_poch11 (ζ : ℂ) (ρ : ℝ) (n : ℕ) :
    (-((ρ : ℂ) * ζ); (ρ : ℂ) * ζ)_n = oddRootProd ζ 1 1 ρ n := by
  unfold qPochhammer oddRootProd oddRootFac
  exact prod_congr rfl fun j _ ↦ by ring

/-- `‖f₁(z; ρζ) − f₁(z; ζ)‖ ≤ C(1 − ρ)` for `|z| ≥ 1`. -/
lemma n9_f1z_rho {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ‖n9_f1z z ((ρ : ℂ) * ζ) - n9_f1z z ζ‖ ≤ C * (1 - ρ) :=
  n9_radial hζ hm (Nat.coprime_one_left m) one_le_two 1 0 (fun q n ↦ (-q; q)_n)
    (n9_poch11 ζ) (d := fun n ↦ z⁻¹ ^ n) (e := fun n ↦ n ^ 2 + n) (E := 2)
    (fun n ↦ by
      rw [norm_pow, norm_inv]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz))
    (fun n ↦ Nat.le_add_right _ _) (fun n ↦ by nlinarith)

/-- `‖f₀(ρζ) − f₀(ζ)‖ ≤ C(1 − ρ)`. -/
lemma n9_f0_rho {ζ : ℂ} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      ‖n6_c101_f0 ((ρ : ℂ) * ζ) - n6_c101_f0 ζ‖ ≤ C * (1 - ρ) := by
  have h := n9_radial hζ hm (Nat.coprime_one_left m) one_le_two 1 0 (fun q n ↦ (-q; q)_n)
    (n9_poch11 ζ) (d := fun _ ↦ 1) (e := fun n ↦ n ^ 2) (E := 1)
    (fun n ↦ by simp) (fun n ↦ le_rfl)
    (fun n ↦ by rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_succ n) 2)
  simpa only [one_mul, add_zero, n6_c101_f0] using h

/-! ### The values at the root -/

lemma n9_two_rpow_lt_one {m : ℕ} (hm0 : 0 < m) : (2 : ℝ) ^ (-(1 / (m : ℝ))) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by
    have : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [neg_lt_zero]; positivity)

/-- `f₁(ζ) = 2(ψ₁)_{[m]}(ζ)`. -/
lemma n9_f1_root {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) : n6_c101_f1 ζ = 2 * n6_c101_psi1m m ζ := by
  have h1 := (n9_p314_a hm hh hζ (z := 1) (by
    rw [norm_one]; exact n9_two_rpow_lt_one hm.pos)).2.2
  rw [n9_f1z_one, n9_Fm_one, one_pow] at h1
  linear_combination 2 * h1

/-- `f₀(ζ) = 2(ψ₀)_{[m]}(ζ)`. -/
lemma n9_f0_root {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) : n6_c101_f0 ζ = 2 * n6_c101_psi0m m ζ := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hm0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hm0.ne'
  have h1 := (n9_p314_a hm hh hζ (z := ζ) (by
    rw [hζn]; exact n9_two_rpow_lt_one hm0)).2.2
  rw [n9_f1z_self hζ0, hprim.pow_eq_one, show (2 : ℂ) * 1 - 1 = 1 by norm_num, div_one] at h1
  rw [← n9_Fm_self, ← h1]
  field_simp

/-! ### Lemma P314 (b) -/

/-- **Lemma P314 (b)** (v236): for odd `m`, `gcd(h, m) = 1`, `ζ = e(h/m)`: for every `z ∈ ℂ`
with `|z| ≥ 1`, `f₁(z; ζe^{−t}) = f₁(z; ζ) + O(t)` as `t → 0⁺`; the same for the moving
parameter `z = q = ζe^{−t}`, where `f₁(q; q) = f₀(q)`; and at every primitive root of odd order
`lim_{r→1⁻} f₁(rζ) = f₁(ζ) = 2(ψ₁)_{[m]}(ζ)`, `lim_{r→1⁻} f₀(rζ) = f₀(ζ) = 2(ψ₀)_{[m]}(ζ)`.

Scope: `O(t)` is read as: there are `C`, `t₀ > 0` (depending on `m`, `h`, `z`) with
`‖f₁(z; ζe^{−t}) − f₁(z; ζ)‖ ≤ Ct` for `0 < t ≤ t₀`. `f₁(z; q)` is the `tsum` `n9_f1z z q`;
`f₀`, `f₁`, `(ψ₀)_{[m]}`, `(ψ₁)_{[m]}` are `n6_c101_f0`, `n6_c101_f1`, `n6_c101_psi0m`,
`n6_c101_psi1m` of `MockTheta/N6C101.lean`, with `f₁(q) = f₁(1; q)` and `f₀(q) = f₁(q; q)`
(`q ≠ 0`) included in the statement. The proof replaces the split at `⌊t^{−1/3}⌋` of the text by
the mean value inequality for each term, with the same block domination
(`QSeries.Analytic.oddRoot_radial`).

[formalises: v236 Lemma P314 (b)] -/
theorem n9_p314_b {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n9_f1z z (ζ * (Real.exp (-t) : ℂ)) - n9_f1z z ζ‖ ≤ C * t) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n9_f1z (ζ * (Real.exp (-t) : ℂ)) (ζ * (Real.exp (-t) : ℂ)) - n9_f1z ζ ζ‖ ≤ C * t) ∧
    (∀ q : ℂ, n9_f1z 1 q = n6_c101_f1 q) ∧ (∀ q : ℂ, q ≠ 0 → n9_f1z q q = n6_c101_f0 q) ∧
    (Tendsto (fun r : ℝ ↦ n6_c101_f1 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f1 ζ)) ∧
      n6_c101_f1 ζ = 2 * n6_c101_psi1m m ζ) ∧
    (Tendsto (fun r : ℝ ↦ n6_c101_f0 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f0 ζ)) ∧
      n6_c101_f0 ζ = 2 * n6_c101_psi0m m ζ) := by
  have hm0 := hm.pos
  have hprim : IsPrimitiveRoot ζ m :=
    hζ ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm0.ne' hh
  have hζ0 : ζ ≠ 0 := hprim.ne_zero hm0.ne'
  have h0 := n9_rho_to_t (G := n6_c101_f0) (n9_f0_rho hprim hm)
  have h1 := n9_rho_to_t (G := n9_f1z 1) (n9_f1z_rho hprim hm (z := 1) (by simp))
  refine ⟨fun z hz ↦ (n9_rho_to_t (G := n9_f1z z) (n9_f1z_rho hprim hm hz)).1, ?_,
    n9_f1z_one, fun q hq ↦ n9_f1z_self hq, ⟨?_, n9_f1_root hm hh hζ⟩,
    ⟨h0.2, n9_f0_root hm hh hζ⟩⟩
  · obtain ⟨C, t₀, ht₀, hb⟩ := h0.1
    refine ⟨C, t₀, ht₀, fun t ht ht0 ↦ ?_⟩
    rw [n9_f1z_self (mul_ne_zero hζ0 (ofReal_ne_zero.2 (Real.exp_pos _).ne')),
      n9_f1z_self hζ0]
    exact hb t ht ht0
  · simpa only [n9_f1z_one] using h1.2

/-- **Lemma P314** (v236), (a) and (b): the statements of `n9_p314_a` (for every `z` with
`|z| > 2^{−1/m}`) and `n9_p314_b`.

Scope: as in `n9_p314_a` and `n9_p314_b`; no hypotheses beyond those of the lemma (`m` odd,
`gcd(h, m) = 1`, `ζ = e(h/m)`).

[formalises: v236 Lemma P314] -/
theorem n9_p314 {m h : ℕ} (hm : Odd m) (hh : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    (∀ z : ℂ, (2 : ℝ) ^ (-(1 / (m : ℝ))) < ‖z‖ →
      Summable (fun n : ℕ ↦ ‖z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n‖) ∧
      (∀ n : ℕ, z⁻¹ ^ (n + m) * ζ ^ ((n + m) ^ 2 + (n + m)) / (-ζ; ζ)_(n + m) =
        1 / (2 * z ^ m) * (z⁻¹ ^ n * ζ ^ (n ^ 2 + n) / (-ζ; ζ)_n)) ∧
      1 / (2 * z) * n9_f1z z ζ = n9_Fm m z ζ / (2 * z ^ m - 1)) ∧
    ((∀ z : ℂ, 1 ≤ ‖z‖ → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n9_f1z z (ζ * (Real.exp (-t) : ℂ)) - n9_f1z z ζ‖ ≤ C * t) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n9_f1z (ζ * (Real.exp (-t) : ℂ)) (ζ * (Real.exp (-t) : ℂ)) - n9_f1z ζ ζ‖ ≤ C * t) ∧
    (∀ q : ℂ, n9_f1z 1 q = n6_c101_f1 q) ∧ (∀ q : ℂ, q ≠ 0 → n9_f1z q q = n6_c101_f0 q) ∧
    (Tendsto (fun r : ℝ ↦ n6_c101_f1 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f1 ζ)) ∧
      n6_c101_f1 ζ = 2 * n6_c101_psi1m m ζ) ∧
    (Tendsto (fun r : ℝ ↦ n6_c101_f0 (r * ζ)) (𝓝[<] 1) (𝓝 (n6_c101_f0 ζ)) ∧
      n6_c101_f0 ζ = 2 * n6_c101_psi0m m ζ)) :=
  ⟨fun _ hz ↦ n9_p314_a hm hh hζ hz, n9_p314_b hm hh hζ⟩

end MockTheta.N9

end
