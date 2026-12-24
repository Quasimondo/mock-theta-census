module

public import MockTheta.R186
import Mathlib.Tactic

/-!
# v185 Lemma P181 (b): the decomposition `d437 = E − U·V₀`
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-- `(−q^{1−n}; q)_{n+t} = (−q^{1−n}; q)_n·(−q; q)_t`. -/
lemma rk_poch_split (n t : ℕ) :
    (-((pp : K⸨X⸩) ^ (-(n : ℤ)) * pp); pp)_(t + n) =
      (-((pp : K⸨X⸩) ^ (-(n : ℤ)) * pp); pp)_n * (-pp; pp)_t := by
  rw [qPochhammer_add]
  congr 1
  rw [neg_mul, mul_assoc, ← zpow_natCast (pp : K⸨X⸩) n, ← zpow_one_add₀ pp_ne_zero,
    ← zpow_add₀ pp_ne_zero, show -(n : ℤ) + (1 + n) = 1 by ring, zpow_one]

lemma rk_Rt_split (n t : ℕ) : rk_Rt ((pp : K⸨X⸩) ^ (-(n : ℤ))) (t + n) =
    (-1) ^ n * pp ^ n * (-((pp : K⸨X⸩) ^ (-(n : ℤ)) * pp); pp)_n * rk_Rt 1 t := by
  rw [rk_Rt, rk_Rt, rk_poch_split, one_mul]
  ring

lemma rk_summable_Rt_zpow (n : ℕ) : Summable (rk_Rt ((pp : K⸨X⸩) ^ (-(n : ℤ)))) := by
  refine (summable_nat_add_iff n).1 ?_
  simp_rw [rk_Rt_split]
  exact (rk_summable_Rt (K := K) (z := 1) (by simp)).mul_left _

/-- Lemma P181 (a) at `z = q^{−n}`. -/
lemma rk_P181_neg (n : ℕ) : rk_FF ((pp : K⸨X⸩) ^ (-(n : ℤ))) = rk_RR (pp ^ (-(n : ℤ))) := by
  induction n with
  | zero => simpa using rk_P181 (K := K) (z := 1) (by simp)
  | succ n ih =>
    have hw : (pp : K⸨X⸩) ^ (-((n + 1 : ℕ) : ℤ)) * pp = pp ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ pp_ne_zero]; congr 1; push_cast; ring
    have e1 := rk_FF_eq' (rk_summable_Ft_zpow (K := K) (-((n + 1 : ℕ) : ℤ)))
      (by rw [hw]; exact rk_summable_Ft_zpow _)
    have e2 := rk_RR_eq' (rk_summable_Rt_zpow (K := K) (n + 1))
    rw [hw, ih] at e1
    rw [hw] at e2
    linear_combination e1 - e2

lemma rk_G_top (j : ℕ) : ∏ i ∈ range (j + 1), (1 + (pp : K⸨X⸩) ^ ((i : ℤ) - j)) =
    2 * ((pp : K⸨X⸩) ^ (j + 1).choose 2)⁻¹ * rk_p j := by
  induction j with
  | zero => simp [rk_p, qPochhammer_zero]; norm_num
  | succ j ih =>
    rw [prod_range_succ']
    have : ∏ i ∈ range (j + 1), (1 + (pp : K⸨X⸩) ^ (((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))) =
        ∏ i ∈ range (j + 1), (1 + (pp : K⸨X⸩) ^ ((i : ℤ) - j)) :=
      prod_congr rfl fun i _ ↦ by push_cast; ring_nf
    rw [this, ih, rk_p_succ, show (j + 1 + 1).choose 2 = (j + 1).choose 2 + (j + 1) by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring, pow_add]
    have hx : (pp : K⸨X⸩) ^ (j + 1) ≠ 0 := pow_ne_zero _ pp_ne_zero
    have hy : (pp : K⸨X⸩) ^ (j + 1).choose 2 ≠ 0 := pow_ne_zero _ pp_ne_zero
    rw [show ((0 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) by simp, zpow_neg,
      zpow_natCast]
    field_simp
    ring

lemma rk_poch_top (n : ℕ) : (-((pp : K⸨X⸩) ^ (-(n : ℤ)) * pp); pp)_n =
    ∏ i ∈ range n, (1 + (pp : K⸨X⸩) ^ ((i : ℤ) + 1 - n)) := by
  rw [qPochhammer]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add, ← zpow_natCast (pp : K⸨X⸩) i, mul_assoc,
    ← zpow_one_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
  ring_nf

/-- `U = Σ_{j≥0} (−1)^j q^{j+1}(−q; q)_j`. -/
noncomputable def rk_Uf : K⸨X⸩ := ∑' t, rk_Rt 1 t

/-- `V₀ = 1 + 2Σ_{n≥1} (−1)^n q^{n²}/(1 + q^n)`. -/
noncomputable def rk_V0 : K⸨X⸩ := 1 + ∑' j, rk_c 0 j

/-- The coefficient of `U`: `1` for `n = 0`, `2(−1)^n q^{n²}/(1 + q^n)` for `n ≥ 1`. -/
noncomputable def rk_cU : ℕ → K⸨X⸩
  | 0 => 1
  | j + 1 => rk_c 0 j

/-- The `n`-th term of `E`. -/
noncomputable def rk_En (n : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((3 * (n : ℤ) ^ 2 + (2 * 0 - 1) * n) / 2) / rk_p n *
    (1 - ∑ j ∈ range n, (pp : K⸨X⸩) ^ (-(n : ℤ)) * rk_Rt (pp ^ (-(n : ℤ))) j)

lemma rk_P181b_term (n : ℕ) :
    (pp : K⸨X⸩) ^ ((3 * (n : ℤ) ^ 2 + (2 * 0 - 1) * n) / 2) / rk_p n *
      rk_FF (pp ^ (-(n : ℤ))) = rk_En n - rk_cU n * rk_Uf := by
  rw [rk_P181_neg, rk_RR, ← (rk_summable_Rt_zpow (K := K) n).sum_add_tsum_nat_add n]
  simp_rw [rk_Rt_split]
  rw [tsum_mul_left, ← rk_Uf, rk_En]
  have hZ : (pp : K⸨X⸩) ^ (-(n : ℤ)) * pp ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]; simp
  have hc : (pp : K⸨X⸩) ^ ((3 * (n : ℤ) ^ 2 + (2 * 0 - 1) * n) / 2) / rk_p n * (-1) ^ n *
      (-((pp : K⸨X⸩) ^ (-(n : ℤ)) * pp); pp)_n = rk_cU n := by
    rcases n with _ | j
    · simp [rk_cU, rk_p, qPochhammer_zero]
    · rw [rk_poch_top, rk_cU, rk_c]
      have hG := rk_G_top (K := K) j
      rw [show ∏ i ∈ range (j + 1), (1 + (pp : K⸨X⸩) ^ ((i : ℤ) + 1 - ((j + 1 : ℕ) : ℤ))) =
        ∏ i ∈ range (j + 1), (1 + (pp : K⸨X⸩) ^ ((i : ℤ) - j)) from
          prod_congr rfl fun i _ ↦ by push_cast; ring_nf, hG]
      have h2 := rk_two_choose j
      have hC : (2 : ℤ) * (((j + 1).choose 2 : ℕ) : ℤ) = ((j + 1) * j : ℕ) := by
        exact_mod_cast h2
      push_cast at hC
      have hE : (3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * 0 - 1) * ((j + 1 : ℕ) : ℤ)) / 2 =
          (((j : ℤ) + 1) ^ 2 + 0 * ((j : ℤ) + 1)) + (((j + 1).choose 2 : ℕ) : ℤ) := by
        rw [show 3 * ((j + 1 : ℕ) : ℤ) ^ 2 + (2 * 0 - 1) * ((j + 1 : ℕ) : ℤ) =
          2 * ((((j : ℤ) + 1) ^ 2 + 0 * ((j : ℤ) + 1)) + (((j + 1).choose 2 : ℕ) : ℤ)) by
            push_cast; linarith]
        exact Int.mul_ediv_cancel_left _ two_ne_zero
      rw [hE, zpow_add₀ pp_ne_zero, zpow_natCast, rk_p_succ]
      have hp := rk_poch_ne (K := K) j
      rw [← rk_p] at hp
      have h1 := rk_one_add_ne (K := K) j
      have hy : (pp : K⸨X⸩) ^ (j + 1).choose 2 ≠ 0 := pow_ne_zero _ pp_ne_zero
      field_simp
  rw [← hc, mul_add, mul_sum]
  have : (pp : K⸨X⸩) ^ (-(n : ℤ)) * ((-1) ^ n * pp ^ n * (-(pp ^ (-(n : ℤ)) * pp); pp)_n * rk_Uf)
      = (-1) ^ n * (-(pp ^ (-(n : ℤ)) * pp); pp)_n * rk_Uf := by
    linear_combination ((-1) ^ n * (-(pp ^ (-(n : ℤ)) * pp); pp)_n * rk_Uf) * hZ
  rw [this]
  ring

lemma rk_hasSum_cU : HasSum (rk_cU (K := K)) rk_V0 := by
  have hs : Summable (rk_c (K := K) 0) :=
    LaurentSeries.summable_of_valuation_le 0 fun j ↦ (rk_v_c 0 j).trans (exp_le_exp.2 (by
      nlinarith))
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp only [range_one, sum_singleton, rk_V0, rk_cU, add_sub_cancel_left]
  exact hs.hasSum

/-- Lemma P181 (b): `d437 = E − U·V₀`, as `HasSum E (d437 + U·V₀)`. -/
lemma rk_P181b : HasSum (rk_En (K := K)) (rk_F 1 (-1) 3 (-1 : K) 1 1 (-1) + rk_Uf * rk_V0) := by
  have H := rk_F1c (K := K) (b := -1) (c := 3) (by norm_num) (-1 : K) (d := 1) (e := -1)
    (by simp) (by decide)
  have H' : HasSum (fun n : ℕ ↦ rk_En (K := K) n - rk_cU n * rk_Uf)
      (rk_F 1 (-1) 3 (-1 : K) 1 1 (-1)) := by
    refine H.congr_fun fun n ↦ ?_
    rw [← rk_P181b_term, ← rk_Φ_eq_FF]
    norm_num
  convert H'.add (rk_hasSum_cU.mul_right rk_Uf) using 1
  · funext n; ring
  · ring

/-! ### Lemma P181 (a) for every `z ∈ K((q))` -/

lemma rk_v_bound (z : K⸨X⸩) : ∃ k : ℕ, Valued.v z ≤ exp (k : ℤ) := by
  rcases eq_or_ne (Valued.v z) 0 with h | h
  · exact ⟨0, by rw [h]; exact zero_le⟩
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h
  refine ⟨(Multiplicative.toAdd a).toNat, ?_⟩
  rw [← ha, show (a : WithZero (Multiplicative ℤ)) = exp (Multiplicative.toAdd a) from rfl]
  exact exp_le_exp.2 (by omega)

lemma rk_v_z_pp {z : K⸨X⸩} {k : ℕ} (hk : Valued.v z ≤ exp (k : ℤ)) :
    Valued.v (z * (pp : K⸨X⸩) ^ k) ≤ 1 := by
  rw [map_mul, ← zpow_natCast, rk_v_pp_zpow]
  calc _ ≤ exp (k : ℤ) * exp (-(k : ℤ)) := by gcongr
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

lemma rk_summable_Ft_all (z : K⸨X⸩) : Summable (rk_Ft z) := by
  obtain ⟨k, hk⟩ := rk_v_bound z
  refine rk_summable_nat (fun m ↦ (((m + 1).choose 2 : ℕ) : ℤ) - k * m) ((k : ℤ) ^ 2 + 1)
    (fun m ↦ ?_) fun m ↦ ?_
  · rw [rk_Ft, map_div₀, map_mul, rk_p, rk_v_poch, div_one, ← zpow_natCast (pp : K⸨X⸩),
      rk_v_pp_zpow, map_pow, Valuation.map_neg]
    calc _ ≤ exp (k : ℤ) ^ m * exp (-(((m + 1).choose 2 : ℕ) : ℤ)) := by gcongr
      _ = _ := by rw [← exp_nsmul, ← exp_add]; congr 1; simp only [nsmul_eq_mul]; ring
  · have := rk_two_choose m
    have h2 : (2 : ℤ) * (((m + 1).choose 2 : ℕ) : ℤ) = ((m + 1) * m : ℕ) := by exact_mod_cast this
    push_cast at h2
    nlinarith [sq_nonneg ((m : ℤ) - k - 1)]

lemma rk_summable_Rt_all (z : K⸨X⸩) : Summable (rk_Rt z) := by
  obtain ⟨k, hk⟩ := rk_v_bound z
  obtain ⟨c, hc⟩ := rk_v_bound ((-(z * pp); (pp : K⸨X⸩))_k)
  refine (summable_nat_add_iff k).1 (rk_summable_nat (fun j ↦ (j : ℤ) + k + 1 - c) c
    (fun j ↦ ?_) fun j ↦ by omega)
  rw [rk_Rt, qPochhammer_add, map_mul, map_mul, map_mul, rk_v_neg_one_pow, one_mul,
    ← zpow_natCast (pp : K⸨X⸩), rk_v_pp_zpow]
  have h1 : Valued.v ((-(z * pp) * pp ^ k; (pp : K⸨X⸩))_j) ≤ 1 := by
    rw [show -(z * pp) * pp ^ k = -(z * pp ^ k * pp) by ring]
    exact rk_v_poch_le (by simpa using rk_v_le_one_pp (rk_v_z_pp hk) 1) j
  calc _ ≤ exp (-(((j + k + 1 : ℕ) : ℤ))) * (exp (c : ℤ) * 1) := by gcongr
    _ = _ := by rw [mul_one, ← exp_add]; congr 1; push_cast; ring

/-- Lemma P181 (a) for every `z ∈ K((q))`. -/
lemma rk_P181_all (z : K⸨X⸩) : rk_FF z = rk_RR z := by
  obtain ⟨k, hk⟩ := rk_v_bound z
  suffices H : ∀ t : ℕ, t ≤ k → rk_FF (z * (pp : K⸨X⸩) ^ (k - t)) = rk_RR (z * pp ^ (k - t)) by
    simpa using H k le_rfl
  intro t
  induction t with
  | zero => intro _; simpa using rk_P181 (rk_v_z_pp hk)
  | succ t ih =>
    intro ht
    have hw : z * (pp : K⸨X⸩) ^ (k - (t + 1)) * pp = z * pp ^ (k - t) := by
      rw [mul_assoc, ← pow_succ, show k - (t + 1) + 1 = k - t by omega]
    have e1 := rk_FF_eq' (rk_summable_Ft_all (z * (pp : K⸨X⸩) ^ (k - (t + 1))))
      (rk_summable_Ft_all _)
    have e2 := rk_RR_eq' (rk_summable_Rt_all (z * (pp : K⸨X⸩) ^ (k - (t + 1))))
    rw [hw, ih (by omega)] at e1
    rw [hw] at e2
    linear_combination e1 - e2

/-- **Lemma P181** (v185), whole: (a) `Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q; q)_m =
1 − z·Σ_{j≥0} (−1)^j q^{j+1}(−zq; q)_j`; (b) `d437 = E(q) − U(q)·V₀(q)` with
`U = Σ_{j≥0} (−1)^j q^{j+1}(−q; q)_j`, `V₀ = 1 + 2Σ_{n≥1} (−1)^n q^{n²}/(1 + q^n)` and
`E = Σ_{n≥0} (q^{(3n²−n)/2}/(−q; q)_n)·(1 − Σ_{j<n} (−1)^j q^{j+1−n}(−q^{1−n}; q)_j)`.

Scope: in `K((q))`, `K` any field. (a) holds for every `z ∈ K((q))`; `z` plays the role of the
independent variable, both series converge for every such `z`, and no denominator vanishes
(the text has `|q| < 1` and all complex `z`; a constant `z ∈ K` is the case `v(z) ≤ 1`). In (b),
`d437 = rk_F 1 (−1) 3 (−1) 1 1 (−1)` (the class `(1, −1, 3; −, +)`, `d = 1`, `e = −1`), the
series `E` converges, and `q^{j+1−n}` is written `q^{−n}·q^{j+1}`.

[formalises: v185 Lemma P181] -/
theorem lemmaP181_whole :
    (∀ z : K⸨X⸩,
      ∑' m : ℕ, (-z) ^ m * (pp : K⸨X⸩) ^ (m + 1).choose 2 / rk_p m =
        1 - z * ∑' j : ℕ, (-1) ^ j * (pp : K⸨X⸩) ^ (j + 1) * (-(z * pp); pp)_j) ∧
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((3 * (n : ℤ) ^ 2 - n) / 2) / rk_p n *
        (1 - ∑ j ∈ range n, (pp : K⸨X⸩) ^ (-(n : ℤ)) *
          ((-1) ^ j * (pp : K⸨X⸩) ^ (j + 1) * (-((pp : K⸨X⸩) ^ (-(n : ℤ)) * pp); pp)_j)))
      (rk_F 1 (-1) 3 (-1 : K) 1 1 (-1) +
        (∑' j : ℕ, (-1) ^ j * (pp : K⸨X⸩) ^ (j + 1) * (-pp; pp)_j) *
        (1 + ∑' j : ℕ, 2 * (-1) ^ (j + 1) * (pp : K⸨X⸩) ^ (((j : ℤ) + 1) ^ 2) /
          (1 + pp ^ (j + 1)))) := by
  refine ⟨fun z ↦ rk_P181_all z, ?_⟩
  · have h := rk_P181b (K := K)
    simp only [rk_Uf, rk_V0, rk_Rt, rk_c, one_mul, zero_mul, add_zero] at h
    refine h.congr_fun fun n ↦ ?_
    rw [rk_En]
    congr 4
    ring

end MockTheta.RK
