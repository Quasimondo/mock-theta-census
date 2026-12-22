module

public import MockTheta.R162
import Mathlib.Tactic

/-!
# v163: the classes B = (1, 1, 2; +, +) and A = (1, −1, 2; −, +)

`σ = Φ_{1,+}(1) = Σ q^{m(m+1)/2}/(−q)_m`, `π = Φ_{1,−}(1)`, `Q_j = Σ_{k<j} (−1)^k (q; q)_k`;
Lemma P158 (i), (ii), Theorem 154 and Theorem 155 (except the value of `C₀`).
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-- `(q; q)_n`. -/
noncomputable abbrev rk_qq (n : ℕ) : K⸨X⸩ := (pp; pp)_n

lemma rk_v_qq (n : ℕ) : Valued.v (rk_qq (K := K) n) = 1 := v_qPoch v_pp_lt_one v_pp_lt_one.le n

lemma rk_qq_ne (n : ℕ) : rk_qq (K := K) n ≠ 0 := qPoch_ne_zero' v_pp_lt_one v_pp_lt_one.le n

lemma rk_qq_succ (n : ℕ) : rk_qq (K := K) (n + 1) = rk_qq n * (1 - pp ^ (n + 1)) := by
  rw [rk_qq, rk_qq, qPochhammer_succ']; ring

/-- `σ = Φ_{1,+}(1)`. -/
noncomputable abbrev rk_σ : K⸨X⸩ := rk_Φ 1 1 1

/-- `π = Φ_{1,−}(1)`. -/
noncomputable abbrev rk_π : K⸨X⸩ := rk_Φ 1 (-1) 1

/-- `Q_j = Σ_{k<j} (−1)^k (q; q)_k`. -/
noncomputable def rk_Q (j : ℕ) : K⸨X⸩ := ∑ k ∈ range j, (-1) ^ k * rk_qq k

/-- The relation of Lemma P156 for `Φ_{1,s}`. -/
lemma rk_Φ1_rel (s : K) (k : ℤ) :
    rk_Φ 1 s (2 * k + 1) + rk_Φ 1 s (2 * k + 3) =
      2 + HahnSeries.C s * (pp : K⸨X⸩) ^ (k + 1) * rk_Φ 1 s (2 * k + 3) := by
  have h := rk_RΦ (K := K) (c := 1) one_pos s (e := 2 * k + 1) ⟨k, by ring⟩
  rwa [show (1 + (2 * k + 1)) / 2 = k + 1 by omega, show 2 * k + 1 + 2 * 1 = 2 * k + 3 by ring,
    show 2 * k + 1 + 2 = 2 * k + 3 by ring] at h

/-- Lemma P158 (i): `σ_{k+1} = Φ_{1,+}(2k + 1) = (−1)^k (σ − 2Q_k)/(q; q)_k`. -/
lemma rk_P158_i (k : ℕ) :
    rk_Φ 1 1 (2 * k + 1) = (-1) ^ k * (rk_σ - 2 * rk_Q k) / rk_qq (K := K) k := by
  induction k with
  | zero => simp [rk_Q, rk_qq, qPochhammer_zero]
  | succ k ih =>
    have h := rk_Φ1_rel (K := K) 1 k
    rw [map_one, one_mul, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast] at h
    have hq := rk_qq_ne (K := K) k
    have ih' : rk_Φ 1 1 (2 * k + 1) * rk_qq (K := K) k = (-1) ^ k * (rk_σ - 2 * rk_Q k) := by
      rw [ih]; field_simp
    have hsq : ((-1 : K⸨X⸩) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [eq_div_iff (rk_qq_ne _), rk_qq_succ, rk_Q, sum_range_succ, ← rk_Q]
    push_cast
    rw [show 2 * ((k : ℤ) + 1) + 1 = 2 * k + 3 by ring]
    linear_combination rk_qq k * h - ih' - 2 * rk_qq k * hsq

/-- Lemma P158 (ii): `π_k = Φ_{1,−}(2k − 1)` satisfies `π_{k−1} = 2 − (1 + q^{k−1})π_k`, `k ∈ ℤ`. -/
lemma rk_P158_ii (k : ℤ) :
    rk_Φ 1 (-1) (2 * (k - 1) - 1) = 2 - (1 + (pp : K⸨X⸩) ^ (k - 1)) * rk_Φ 1 (-1) (2 * k - 1) := by
  have h := rk_Φ1_rel (K := K) (-1) (k - 2)
  rw [map_neg, map_one, show k - 2 + 1 = k - 1 by ring, show 2 * (k - 2) + 1 = 2 * (k - 1) - 1 by
    ring, show 2 * (k - 2) + 3 = 2 * k - 1 by ring] at h
  linear_combination h

/-- **Lemma P158** (v163), (i) and (ii): (i) `σ_r := Φ_{1,+}(2r − 1) =
(−1)^{r−1}(σ − 2Q_{r−1})/(q; q)_{r−1}` for `r ≥ 1`; (ii) `π_k := Φ_{1,−}(2k − 1)`, `k ∈ ℤ`,
satisfies `π_{k−1} = 2 − (1 + q^{k−1})·π_k`.

Scope: in `K((q))`, `K` any field; `Φ_{c,s}(e) = rk_Φ c s e` (v161), `r = k + 1` in (i);
`q^{k−1}` a `zpow`. Part (iii) (Rogers' false theta series for `π`, classical, from memory)
is not formalised, nor the remark on `σ = 1 + Σ (−1)^n q^{n+1}(q)_n`.

[formalises: v163 Lemma P158 (i and ii, not iii)] -/
theorem lemmaP158 :
    (∀ k : ℕ, rk_Φ 1 1 (2 * k + 1) = (-1) ^ k * (rk_σ - 2 * rk_Q k) / rk_qq (K := K) k) ∧
    ∀ k : ℤ, rk_Φ 1 (-1) (2 * (k - 1) - 1) =
      2 - (1 + (pp : K⸨X⸩) ^ (k - 1)) * rk_Φ 1 (-1) (2 * k - 1) :=
  ⟨rk_P158_i, rk_P158_ii⟩

/-! ## Summing over `m` first in the classes `(1, b, 2; s₁, +)` -/

lemma rk_t12 (b : ℤ) (s₁ : K) (d e' : ℤ) (m n : ℕ) :
    rk_t 1 b 2 s₁ 1 d (2 * e') (m, n) =
      (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) / rk_p n * rk_φ 1 s₁ (d + 2 * b * n) m := by
  have hE : rk_E 1 b 2 d (2 * e') m n = (1 * (m : ℤ) ^ 2 + (d + 2 * b * n) * m) / 2 +
      ((n : ℤ) ^ 2 + e' * n) := by
    rw [rk_E, show 1 * (m : ℤ) ^ 2 + 2 * b * m * n + 2 * n ^ 2 + d * m + 2 * e' * n =
      (1 * (m : ℤ) ^ 2 + (d + 2 * b * n) * m) + ((n : ℤ) ^ 2 + e' * n) * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  simp only [rk_t, rk_φ, map_one, one_pow, mul_one, hE, zpow_add₀ pp_ne_zero, rk_p]
  ring

/-- `𝔉(d, 2e') = Σ_n q^{n²+e'n}/(−q)_n·Φ_{1,s₁}(d + 2bn)` in the class `(1, b, 2; s₁, +)`. -/
lemma rk_F12 {b : ℤ} (hb : b ^ 2 < 2) (s₁ : K) {d : ℤ} (hd : Even (d - 1)) (e' : ℤ) :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) / rk_p n *
      rk_Φ 1 s₁ (d + 2 * b * n)) (rk_F 1 b 2 s₁ 1 d (2 * e')) := by
  have hS := rk_summable (K := K) (a := 1) (b := b) (c := 2) one_pos (by linarith) s₁ 1
    (d := d) (e := 2 * e') hd ⟨e' - 1, by ring⟩
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS.hasSum).prod_fiberwise
    (g := fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) / rk_p n *
      rk_Φ 1 s₁ (d + 2 * b * n)) fun n ↦ ?_
  · have hφ := rk_summable_φ (K := K) (a := 1) (b := 0) one_pos one_pos s₁
      (e := d + 2 * b * n) (c := 1) ?_
    · convert hφ.hasSum.mul_left ((pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) / rk_p n) using 1
      · funext m
        simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
        exact rk_t12 b s₁ d e' m n
      · rfl
    · rw [show d + 2 * b * n - 1 = (d - 1) + 2 * (b * n) by ring]
      exact hd.add (even_two_mul _)

/-- Theorem 154, first formula: for `d = 2k + 1` and `e = 2e'`,
`𝔉_B(d, e) = Σ_n (−1)^{k+n} q^{n²+e'n}(σ − 2Q_{k+n})/((−q)_n (q)_{k+n})`. -/
lemma rk_T154_1 (k : ℕ) (e' : ℤ) :
    HasSum (fun n : ℕ ↦ (-1) ^ (k + n) * (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) *
      (rk_σ - 2 * rk_Q (k + n)) / (rk_p n * rk_qq (k + n)))
      (rk_F 1 1 2 1 1 (2 * k + 1) (2 * e')) := by
  convert rk_F12 (K := K) (b := 1) (by norm_num) 1 (d := 2 * k + 1) ⟨k, by ring⟩ e' using 1
  funext n
  rw [show (2 * k + 1 : ℤ) + 2 * 1 * n = 2 * ((k + n : ℕ) : ℤ) + 1 by push_cast; ring,
    rk_P158_i]
  have h1 := rk_poch_ne (K := K) n
  have h2 := rk_qq_ne (K := K) (k + n)
  rw [← rk_p] at h1
  field_simp

lemma rk_pq (n : ℕ) : rk_p (K := K) n * rk_qq n = ((pp : K⸨X⸩) ^ 2; pp ^ 2)_n := by
  induction n with
  | zero => simp [rk_p, rk_qq, qPochhammer_zero]
  | succ n ih =>
    rw [rk_p_succ, rk_qq_succ, qPochhammer_succ', ← ih]; ring

lemma rk_tn2 : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 2) := by
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  rw [← pow_mul, ← zpow_natCast, rk_v_pp_zpow]
  exact exp_le_exp.2 (by push_cast; omega)

/-- Euler: `Σ_n (−1)^n q^{n²+e'n}/(q²; q²)_n = (q^{1+e'}; q²)_∞`. -/
lemma rk_euler (e' : ℕ) : HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + e' * n) /
    (rk_p n * rk_qq n)) ((pp ^ (1 + e'); pp ^ 2)_∞) := by
  convert hasSum_qPochhammerInf (R := K⸨X⸩) (pp ^ (1 + e')) rk_tn2 using 1
  funext n
  have h1 := rk_poch_ne (K := K) n
  have h2 := rk_qq_ne (K := K) n
  rw [← rk_p] at h1
  rw [qPochhammerInfInner, bInv_eq_inv (by rw [← rk_pq]; exact mul_ne_zero h1 h2), ← rk_pq,
    neg_pow (pp ^ (1 + e') : K⸨X⸩), ← pow_mul, ← pow_mul]
  have hc : n ^ 2 + e' * n = (1 + e') * n + 2 * n.choose 2 := by
    rw [Nat.choose_two_right]
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rcases j with _ | j
      · simp
      · rw [show 2 * (j + 1) * (2 * (j + 1) - 1) = 2 * ((j + 1) * (2 * j + 1)) by
          rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring, Nat.mul_div_cancel_left _ two_pos]
        ring
    · rw [show (2 * j + 1) * (2 * j + 1 - 1) = 2 * ((2 * j + 1) * j) by
          rw [show 2 * j + 1 - 1 = 2 * j by omega]; ring, Nat.mul_div_cancel_left _ two_pos]
      ring
  rw [hc, pow_add]
  field_simp

lemma rk_v_Q (j : ℕ) : Valued.v (rk_Q (K := K) j) ≤ 1 := by
  rw [rk_Q]
  refine Valuation.map_sum_le _ fun k _ ↦ ?_
  rw [map_mul, rk_v_neg_one_pow, rk_v_qq, one_mul]

/-- Theorem 154, second formula: `𝔉_B(1, 2e') = (q^{1+e'}; q²)_∞·σ −
2·Σ_{n≥1} (−1)^n q^{n²+e'n}·Q_n/(q²; q²)_n` (here `n + 1` for `n`). -/
lemma rk_T154_2 (e' : ℕ) :
    rk_F 1 1 2 1 1 1 (2 * (e' : ℤ)) = ((pp : K⸨X⸩) ^ (1 + e'); pp ^ 2)_∞ * rk_σ -
      2 * ∑' n : ℕ, (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1) ^ 2 + e' * (n + 1)) * rk_Q (n + 1) /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(n + 1) := by
  have h := rk_T154_1 (K := K) 0 e'
  simp only [zero_add, Nat.cast_zero, mul_zero] at h
  have hG : Summable fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + e' * n) * rk_Q n /
      (rk_p n * rk_qq n) :=
    LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
      rw [div_eq_mul_inv, map_mul, map_mul, map_mul, rk_v_neg_one_pow, one_mul, map_inv₀,
        map_mul, rk_p, rk_v_poch, rk_v_qq, mul_one, inv_one, mul_one, ← zpow_natCast,
        rk_v_pp_zpow]
      calc _ ≤ exp (-(((n ^ 2 + e' * n : ℕ)) : ℤ)) * 1 := by gcongr; exact rk_v_Q n
        _ ≤ _ := by rw [mul_one]; exact exp_le_exp.2 (by push_cast; nlinarith)
  have h2 := ((rk_euler (K := K) e').mul_right rk_σ).sub (hG.hasSum.mul_left 2)
  rw [h.unique (h2.congr_fun fun n ↦ ?_), hG.tsum_eq_zero_add]
  · simp only [rk_Q, range_zero, sum_empty, mul_zero, zero_div, zero_add]
    congr 2
    refine tsum_congr fun n ↦ ?_
    rw [← rk_pq, ← rk_Q]
  · have h1 := rk_poch_ne (K := K) n
    have h2 := rk_qq_ne (K := K) n
    rw [← rk_p] at h1
    rw [show ((n : ℤ) ^ 2 + (e' : ℤ) * n) = ((n ^ 2 + e' * n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    field_simp

/-- **Theorem 154** (v163), class B `= (1, 1, 2; +, +)`: for `d = 2r − 1` (`r = k + 1`) and
`e = 2e'`, `𝔉_B(d, e) = Σ_{n≥0} (−1)^{r+n−1} q^{n²+en/2}(σ − 2Q_{r+n−1})/((−q)_n (q)_{r+n−1})`,
and for `d = 1`, `𝔉_B(1, e) = (q^{1+e/2}; q²)_∞·σ − 2·Σ_{n≥1} (−1)^n q^{n²+en/2}Q_n/(q²; q²)_n`.

Scope: in `K((q))`, `K` any field; `𝔉_B(d, e) = rk_F 1 1 2 1 1 d e` (v161); `e' ∈ ℤ` in the first
formula, `e' ∈ ℕ` in the second (the census has `e = 0, 2, 4`); the sum over `n ≥ 1` is indexed
from `0`. The identification of the products for `e = 0, 2, 4` as eta quotients
(`(q; q²)_∞`, `(q²; q²)_∞`, `(q; q²)_∞/(1 − q)`) and the census names are not formalised.

[formalises: v163 Theorem 154] -/
theorem theorem154 :
    (∀ (k : ℕ) (e' : ℤ), HasSum (fun n : ℕ ↦ (-1) ^ (k + n) * (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) *
      (rk_σ - 2 * rk_Q (k + n)) / (rk_p n * rk_qq (k + n)))
      (rk_F 1 1 2 1 1 (2 * k + 1) (2 * e'))) ∧
    ∀ e' : ℕ, rk_F 1 1 2 1 1 1 (2 * (e' : ℤ)) = ((pp : K⸨X⸩) ^ (1 + e'); pp ^ 2)_∞ * rk_σ -
      2 * ∑' n : ℕ, (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1) ^ 2 + e' * (n + 1)) * rk_Q (n + 1) /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(n + 1) :=
  ⟨rk_T154_1, rk_T154_2⟩

/-! ## Class A `= (1, −1, 2; −, +)` -/

/-- `ρ̃_n`: `ρ̃₀ = 0`, `ρ̃_{n+1} = 2q^{n(n+1)/2} − (1 + q^n)·ρ̃_n`. -/
noncomputable def rk_ρ : ℕ → K⸨X⸩
  | 0 => 0
  | n + 1 => 2 * pp ^ ((n + 1).choose 2) - (1 + pp ^ n) * rk_ρ n

lemma rk_v_ρ (n : ℕ) : Valued.v (rk_ρ (K := K) n) ≤ 1 := by
  induction n with
  | zero => simp [rk_ρ]
  | succ n ih =>
    have h2 : Valued.v (2 : K⸨X⸩) ≤ 1 := by
      rw [show (2 : K⸨X⸩) = HahnSeries.C 2 by rw [map_ofNat]]; exact rk_v_C _
    have hp : ∀ k : ℕ, Valued.v ((pp : K⸨X⸩) ^ k) ≤ 1 := fun k ↦ by
      rw [← zpow_natCast, rk_v_pp_zpow, ← exp_zero]; exact exp_le_exp.2 (by omega)
    rw [rk_ρ, sub_eq_add_neg]
    refine rk_v_add_le ?_ ?_
    · rw [map_mul]; exact mul_le_one' h2 (hp _)
    · rw [Valuation.map_neg, map_mul]
      exact mul_le_one' (rk_v_add_le (by simp) (hp _)) ih

/-- `q^{n(n−1)/2}·π_{1−n}`, with `π_{1−n} = Φ_{1,−}(1 − 2n)`, is `α̃_n·π + ρ̃_n`, where
`α̃_{n+1} = (−1)^{n+1}·2·(−q)_n`. -/
lemma rk_πshift (n : ℕ) : (pp : K⸨X⸩) ^ ((n + 1).choose 2) * rk_Φ 1 (-1) (1 - 2 * (n + 1 : ℕ)) =
    (-1) ^ (n + 1) * 2 * rk_p n * rk_π + rk_ρ (n + 1) := by
  induction n with
  | zero =>
    have h := rk_P158_ii (K := K) 1
    norm_num at h
    simp only [Nat.choose_two_right, rk_ρ, rk_p, qPochhammer_zero]
    norm_num
    rw [h]; ring
  | succ n ih =>
    have h := rk_P158_ii (K := K) (-(n : ℤ))
    rw [show 2 * (-(n : ℤ) - 1) - 1 = 1 - 2 * ((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      show 2 * -(n : ℤ) - 1 = 1 - 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast] at h
    have hc : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    have hpn : (pp : K⸨X⸩) ^ (n + 1) ≠ 0 := pow_ne_zero _ pp_ne_zero
    have hx : (pp : K⸨X⸩) ^ (n + 1) * ((pp : K⸨X⸩) ^ (n + 1))⁻¹ = 1 := mul_inv_cancel₀ hpn
    rw [h, rk_ρ, rk_p_succ, hc, pow_add]
    linear_combination (-(1 + (pp : K⸨X⸩) ^ (n + 1))) * ih +
      (-((pp : K⸨X⸩) ^ (n + 1).choose 2 * rk_Φ 1 (-1) (1 - 2 * ((n + 1 : ℕ) : ℤ)))) * hx

lemma rk_two_choose (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]; ring

/-- The exponent `n(n + 1 + e)/2` of Theorem 155, at `n + 1` and `e = 2e'`. -/
lemma rk_E155 (n e' : ℕ) :
    (n + 1) * (n + 2 + 2 * e') / 2 = (n + 1 + 1).choose 2 + e' * (n + 1) := by
  refine Nat.div_eq_of_eq_mul_left two_pos ?_
  have := rk_two_choose (n + 1)
  linear_combination -this

lemma rk_v_one_add (n : ℕ) : Valued.v (1 + (pp : K⸨X⸩) ^ (n + 1)) = 1 := by
  have h := congrArg Valued.v (rk_p_succ (K := K) n)
  rwa [map_mul, rk_p, rk_p, rk_v_poch, rk_v_poch, one_mul, eq_comm] at h

/-- `C_e = 1 + 2·Σ_{n≥1} (−1)^n q^{n(n+1+e)/2}/(1 + q^n)` (`e = 2e'`, `n + 1` for `n`). -/
noncomputable def rk_Ce (e' : ℕ) : K⸨X⸩ :=
  1 + 2 * ∑' n : ℕ, (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1) * (n + 2 + 2 * e') / 2) /
    (1 + pp ^ (n + 1))

/-- **Theorem 155** (v163), class A `= (1, −1, 2; −, +)`, without the value of `C₀`:
`𝔉_A(1, e) = C_e·π + Σ_{n≥1} q^{n(n+1+e)/2}·ρ̃_n/(−q)_n` with
`C_e = 1 + 2·Σ_{n≥1} (−1)^n q^{n(n+1+e)/2}/(1 + q^n)` and the polynomials `ρ̃_n`
(`ρ̃₀ = 0`, `ρ̃_n = 2q^{n(n−1)/2} − (1 + q^{n−1})·ρ̃_{n−1}`).

Scope: in `K((q))`, `K` any field; `𝔉_A(1, e) = rk_F 1 (-1) 2 (-1) 1 1 e` (v161) for `e = 2e'`,
`e' ∈ ℕ`; `π = rk_π`, `C_e = rk_Ce e'`, `ρ̃_n = rk_ρ n`, with `q^{n(n−1)/2}` as
`q^{C(n, 2)}`; sums over `n ≥ 1` indexed from `0`. The value `C₀ = (1 + θ₄²)/2` (classical,
from memory) and the census names are not formalised.

[formalises: v163 Theorem 155 (except the value of C₀)] -/
theorem theorem155 (e' : ℕ) : rk_F 1 (-1) 2 (-1) 1 1 (2 * (e' : ℤ)) = rk_Ce e' * rk_π +
    ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) * (n + 2 + 2 * e') / 2) * rk_ρ (n + 1) / rk_p (n + 1) := by
  have h := rk_F12 (K := K) (b := -1) (by norm_num) (-1) (d := 1) (by norm_num) e'
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, Nat.cast_zero, rk_p, qPochhammer_zero] at h
  norm_num at h
  have s1 : Summable fun n : ℕ ↦ (-1) ^ (n + 1) * (pp : K⸨X⸩) ^ ((n + 1) * (n + 2 + 2 * e') / 2) /
      (1 + pp ^ (n + 1)) :=
    LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
      rw [map_div₀, map_mul, rk_v_neg_one_pow, rk_v_one_add, one_mul, div_one, ← zpow_natCast,
        rk_v_pp_zpow, rk_E155]
      have := rk_two_choose (n + 1)
      exact exp_le_exp.2 (by push_cast; nlinarith)
  have s2 : Summable fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) * (n + 2 + 2 * e') / 2) *
      rk_ρ (n + 1) / rk_p (n + 1) :=
    LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
      rw [map_div₀, map_mul, rk_p, rk_v_poch, div_one, ← zpow_natCast, rk_v_pp_zpow, rk_E155]
      calc _ ≤ exp (-(((n + 1 + 1).choose 2 + e' * (n + 1) : ℕ) : ℤ)) * 1 := by
            gcongr; exact rk_v_ρ _
        _ ≤ _ := by
          rw [mul_one]; refine exp_le_exp.2 ?_
          have := rk_two_choose (n + 1); push_cast; nlinarith
  have h2 := ((s1.hasSum.mul_left 2).mul_right rk_π).add s2.hasSum
  have key := h.unique (h2.congr_fun fun n ↦ ?_)
  · rw [rk_Ce]; linear_combination key
  · have hπ := rk_πshift (K := K) n
    have hp := rk_poch_ne (K := K) n
    have hx := rk_one_add_ne (K := K) n
    rw [← rk_p] at hp
    rw [show ((n : ℤ) + 1) ^ 2 + (e' : ℤ) * ((n : ℤ) + 1) =
      (((n + 1).choose 2 + ((n + 1 + 1).choose 2 + e' * (n + 1)) : ℕ) : ℤ) by
        have := rk_two_choose n; have := rk_two_choose (n + 1); push_cast at *; nlinarith,
      zpow_natCast, pow_add, show (1 : ℤ) + -(2 * ((n : ℤ) + 1)) =
        1 - 2 * ((n + 1 : ℕ) : ℤ) by push_cast; ring, ← rk_p, rk_p_succ, rk_E155]
    rw [show ∀ a b c : K⸨X⸩, a * b / c * rk_Φ 1 (-1) (1 - 2 * ((n + 1 : ℕ) : ℤ)) =
      b / c * (a * rk_Φ 1 (-1) (1 - 2 * ((n + 1 : ℕ) : ℤ))) from fun a b c ↦ by ring, hπ]
    field_simp

end MockTheta.RK
