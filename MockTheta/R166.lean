module

public import MockTheta.R163
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# v166: the series in `(−q; q)_{j−1}` and the class `(1, −1, 2)`

Lemma P159 (ii): `π = 1 − Σ_{n≥0} (−1)^n q^{n+1}(−q)_n` and, for `k ≤ 0`,
`π_k = 2·Σ_{j≥1} (−1)^{j−1}(−q)_{j−1} q^{j(1−k)}`; Theorem 157.
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

lemma rk_v_φ (c : ℤ) (s : K) (e : ℤ) (n : ℕ) :
    Valued.v (rk_φ c s e n) ≤ exp (-((c * n ^ 2 + e * n) / 2)) := by
  rw [rk_φ, map_div₀, map_mul, map_pow, rk_v_poch, div_one, rk_v_pp_zpow]
  calc _ ≤ 1 * exp (-((c * n ^ 2 + e * n) / 2)) := by
        gcongr; exact pow_le_one₀ zero_le (rk_v_C _)
    _ = _ := one_mul _

/-- `π_k = Φ_{1,−}(2k − 1)`. -/
noncomputable abbrev rk_πk (k : ℤ) : K⸨X⸩ := rk_Φ 1 (-1) (2 * k - 1)

lemma rk_summable_π (k : ℤ) : Summable (rk_φ (K := K) 1 (-1) (2 * k - 1)) :=
  rk_summable_φ (K := K) (a := 1) (b := 0) one_pos one_pos (-1) ⟨k - 1, by ring⟩

/-- `v(π_{N+1} − 1) ≤ e^{−(N+1)}`. -/
lemma rk_v_π_sub (N : ℕ) : Valued.v (rk_πk (K := K) (N + 1) - 1) ≤ exp (-((N : ℤ) + 1)) := by
  have hs := rk_summable_π (K := K) (N + 1)
  rw [rk_πk, rk_Φ, hs.tsum_eq_zero_add]
  have h0 : rk_φ (K := K) 1 (-1) (2 * ((N : ℤ) + 1) - 1) 0 = 1 := by
    simp [rk_φ, qPochhammer_zero]
  rw [h0, add_sub_cancel_left]
  refine LaurentSeries.valuation_le_of_hasSum
    ((summable_nat_add_iff 1).2 hs).hasSum _ fun n ↦ (rk_v_φ _ _ _ _).trans (exp_le_exp.2 ?_)
  have : 2 * ((N : ℤ) + 1) ≤ 1 * ((n + 1 : ℕ) : ℤ) ^ 2 + (2 * ((N : ℤ) + 1) - 1) * (n + 1 : ℕ) := by
    push_cast; nlinarith
  have := Int.le_ediv_of_mul_le (a := (N : ℤ) + 1) two_pos (by linarith :
    ((N : ℤ) + 1) * 2 ≤ 1 * ((n + 1 : ℕ) : ℤ) ^ 2 + (2 * ((N : ℤ) + 1) - 1) * (n + 1 : ℕ))
  linarith

/-- The finite form: `π = 2Σ_{n<N} (−1)^n(−q)_n + (−1)^N(−q)_N·π_{N+1}`. -/
lemma rk_π_finite (N : ℕ) : (rk_π : K⸨X⸩) =
    2 * ∑ n ∈ range N, (-1) ^ n * rk_p n + (-1) ^ N * rk_p N * rk_πk (N + 1) := by
  induction N with
  | zero => simp [rk_p, qPochhammer_zero, rk_πk]
  | succ N ih =>
    have h := rk_P158_ii (K := K) ((N : ℤ) + 2)
    rw [show (N : ℤ) + 2 - 1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      show 2 * (((N + 1 : ℕ) : ℤ)) - 1 = 2 * ((N : ℤ) + 1) - 1 by push_cast; ring] at h
    rw [ih, sum_range_succ, rk_p_succ, rk_πk, rk_πk, h]
    push_cast
    rw [show 2 * ((N : ℤ) + 1 + 1) - 1 = 2 * ((N : ℤ) + 2) - 1 by ring]
    ring

lemma rk_S_finite (N : ℕ) : (1 : K⸨X⸩) - ∑ n ∈ range N, (-1) ^ n * pp ^ (n + 1) * rk_p n =
    2 * ∑ n ∈ range N, (-1) ^ n * rk_p n + (-1) ^ N * rk_p N := by
  induction N with
  | zero => simp [rk_p, qPochhammer_zero]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, rk_p_succ]
    linear_combination ih

/-- Lemma P159 (ii), first part: `π = 1 − Σ_{n≥0} (−1)^n q^{n+1}(−q)_n`. -/
lemma rk_P159_ii_a : HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n + 1) * rk_p n)
    (1 - rk_π) := by
  have hs : Summable fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n + 1) * rk_p n :=
    LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
      rw [map_mul, map_mul, rk_v_neg_one_pow, one_mul, rk_p, rk_v_poch, mul_one,
        ← zpow_natCast, rk_v_pp_zpow]
      exact exp_le_exp.2 (by push_cast; omega)
  have h1 := hs.hasSum.tendsto_sum_nat
  have hd : Tendsto (fun N : ℕ ↦ (1 : K⸨X⸩) - ∑ n ∈ range N, (-1) ^ n * pp ^ (n + 1) * rk_p n)
      atTop (𝓝 rk_π) := by
    have hrem : Tendsto (fun N : ℕ ↦ ((-1) ^ N * rk_p N * (rk_πk (N + 1) - 1) : K⸨X⸩)) atTop
        (𝓝 0) := by
      rw [← Nat.cofinite_eq_atTop]
      refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop D.toNat] with N hN
      rw [map_mul, map_mul, rk_v_neg_one_pow, one_mul, rk_p, rk_v_poch, one_mul]
      exact (rk_v_π_sub N).trans (exp_le_exp.2 (by omega))
    have := (tendsto_const_nhds (x := (rk_π : K⸨X⸩))).sub hrem
    rw [sub_zero] at this
    refine this.congr fun N ↦ ?_
    rw [rk_S_finite, rk_π_finite N]; ring
  have := tendsto_nhds_unique hd (h1.const_sub 1)
  rw [this, sub_sub_cancel]
  exact hs.hasSum

/-- `Λ_{−m} = Σ_{j≥0} (−1)^j (−q)_j q^{(j+1)(m+1)}` (half the right side of P159 (ii)). -/
noncomputable def rk_Λ (m : ℕ) : K⸨X⸩ := ∑' j : ℕ, (-1) ^ j * rk_p j * pp ^ ((j + 1) * (m + 1))

lemma rk_summable_Λ (m : ℕ) :
    Summable fun j : ℕ ↦ ((-1) ^ j * rk_p j * pp ^ ((j + 1) * (m + 1)) : K⸨X⸩) :=
  LaurentSeries.summable_of_valuation_le 0 fun j ↦ by
    rw [map_mul, map_mul, rk_v_neg_one_pow, one_mul, rk_p, rk_v_poch, one_mul, ← zpow_natCast,
      rk_v_pp_zpow]
    exact exp_le_exp.2 (by push_cast; nlinarith)

lemma rk_Λ_zero : rk_Λ (K := K) 0 = 1 - rk_π := by
  rw [rk_Λ, ← rk_P159_ii_a.tsum_eq]
  exact tsum_congr fun j ↦ by simp only [zero_add, mul_one]; ring

lemma rk_Λ_succ (m : ℕ) :
    rk_Λ (K := K) (m + 1) + (1 + ((pp : K⸨X⸩) ^ (m + 1))⁻¹) * rk_Λ m = 1 := by
  obtain ⟨y, hy'⟩ : ∃ y : K⸨X⸩, y = pp ^ (m + 1) := ⟨_, rfl⟩
  rw [← hy']
  have hy : y ≠ 0 := hy' ▸ pow_ne_zero _ pp_ne_zero
  have ha : Summable fun j : ℕ ↦ ((-1) ^ j * rk_p j * y ^ j : K⸨X⸩) :=
    LaurentSeries.summable_of_valuation_le 0 fun j ↦ by
      rw [map_mul, map_mul, rk_v_neg_one_pow, one_mul, rk_p, rk_v_poch, one_mul, hy', ← pow_mul,
        ← zpow_natCast, rk_v_pp_zpow]
      exact exp_le_exp.2 (by push_cast; nlinarith)
  have e1 : ∀ j : ℕ, ((-1) ^ j * rk_p j * pp ^ ((j + 1) * (m + 1)) : K⸨X⸩) =
      (-1) ^ j * rk_p j * y ^ j * y := fun j ↦ by
    rw [hy', show (j + 1) * (m + 1) = (m + 1) * j + (m + 1) by ring, pow_add, pow_mul]; ring
  have e2 : ∀ j : ℕ, ((-1) ^ j * rk_p j * pp ^ ((j + 1) * (m + 1 + 1)) : K⸨X⸩) =
      (-1) ^ j * rk_p j * y ^ (j + 1) * pp ^ (j + 1) := fun j ↦ by
    rw [hy', show (j + 1) * (m + 1 + 1) = (m + 1) * (j + 1) + (j + 1) by ring, pow_add, pow_mul]
    ring
  have hL1 : rk_Λ (K := K) m = (∑' j : ℕ, (-1) ^ j * rk_p j * y ^ j) * y := by
    rw [rk_Λ, ← tsum_mul_right]; exact tsum_congr e1
  have hs1 := (summable_nat_add_iff 1).2 ha
  have hL2 : rk_Λ (K := K) (m + 1) =
      -(∑' j : ℕ, (-1) ^ (j + 1) * rk_p (j + 1) * y ^ (j + 1) +
        (∑' j : ℕ, (-1) ^ j * rk_p j * y ^ j) * y) := by
    rw [← tsum_mul_right, ← hs1.tsum_add (ha.mul_right y), ← tsum_neg, rk_Λ]
    refine tsum_congr fun j ↦ ?_
    rw [e2, rk_p_succ]; ring
  rw [hL2, hL1, ha.tsum_eq_zero_add]
  generalize ∑' j : ℕ, (-1) ^ (j + 1) * rk_p (j + 1) * y ^ (j + 1) = A
  simp only [pow_zero, rk_p, qPochhammer_zero, mul_one]
  field_simp
  ring

/-- Lemma P159 (ii), second part: `π_{−m} = 2·Σ_{j≥1} (−1)^{j−1}(−q)_{j−1} q^{j(1+m)}`. -/
lemma rk_P159_ii_b (m : ℕ) : rk_πk (K := K) (-(m : ℤ)) = 2 * rk_Λ m := by
  induction m with
  | zero =>
    have h := rk_P158_ii (K := K) 1
    norm_num at h
    rw [Nat.cast_zero, neg_zero, rk_Λ_zero, rk_πk]
    norm_num
    rw [h]; ring
  | succ m ih =>
    have h := rk_P158_ii (K := K) (-(m : ℤ))
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast] at h
    have hl := rk_Λ_succ (K := K) m
    rw [rk_πk] at ih ⊢
    rw [h, ih]
    linear_combination (-2) * hl

/-! ## Theorem 157 -/

/-- `Φ^{≥K}(e)`: `Φ(e) = Φ_{2,+}(e)` without its terms `n < K`. -/
noncomputable def rk_Φge (K' : ℕ) (e : ℤ) : K⸨X⸩ := ∑' n : ℕ, rk_φ 2 1 e (n + K')

lemma rk_φ2 (e' : ℤ) (n : ℕ) :
    rk_φ (K := K) 2 1 (2 * e') n = (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) / rk_p n := by
  rw [rk_φ, map_one, one_pow, one_mul, show 2 * (n : ℤ) ^ 2 + 2 * e' * n =
    2 * ((n : ℤ) ^ 2 + e' * n) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma rk_T157_term {k₀ : ℤ} {c K' : ℕ} (hK : (K' : ℤ) = k₀ + c) (e' : ℤ) (n j : ℕ) :
    rk_φ (K := K) 2 1 (2 * e') (n + K') * pp ^ (((j : ℤ) + 1) * ((n : ℤ) + c + 1)) =
      pp ^ (((j : ℤ) + 1) * (1 - k₀)) * rk_φ 2 1 (2 * e' + 2 * ((j : ℤ) + 1)) (n + K') := by
  rw [rk_φ2, show 2 * e' + 2 * ((j : ℤ) + 1) = 2 * (e' + j + 1) by ring, rk_φ2]
  rw [div_mul_eq_mul_div, mul_div_assoc', ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
  congr 2; push_cast; rw [hK]; ring

/-- The double family of the proof of Theorem 157. -/
noncomputable def rk_g157 (e' : ℤ) (c K' : ℕ) (p : ℕ × ℕ) : K⸨X⸩ :=
  2 * rk_φ 2 1 (2 * e') (p.1 + K') *
    ((-1) ^ p.2 * rk_p p.2 * pp ^ (((p.2 : ℤ) + 1) * ((p.1 : ℤ) + c + 1)))

lemma rk_summable_g157 (e' : ℤ) (c K' : ℕ) : Summable (rk_g157 (K := K) e' c K') := by
  refine rk_summable_prod (fun p ↦ ((p.1 + K' : ℕ) : ℤ) ^ 2 + e' * (p.1 + K' : ℕ) +
    ((p.2 : ℤ) + 1) * ((p.1 : ℤ) + c + 1)) (e' ^ 2) (fun p ↦ ?_) fun p ↦ ?_
  · have h2 : Valued.v (2 : K⸨X⸩) ≤ 1 := by
      rw [show (2 : K⸨X⸩) = HahnSeries.C 2 by rw [map_ofNat]]; exact rk_v_C _
    rw [rk_g157, rk_φ2, map_mul, map_mul, map_mul, map_mul, map_div₀, rk_v_neg_one_pow, rk_p,
      rk_v_poch, rk_v_poch, rk_v_pp_zpow, rk_v_pp_zpow, div_one, one_mul]
    generalize ((p.1 + K' : ℕ) : ℤ) ^ 2 + e' * (p.1 + K' : ℕ) = A
    generalize ((p.2 : ℤ) + 1) * ((p.1 : ℤ) + c + 1) = B
    rw [neg_add, exp_add]
    rw [one_mul (exp (-B))]
    calc _ ≤ 1 * exp (-A) * exp (-B) := by gcongr
      _ = _ := by rw [one_mul]
  · have h1 : (0 : ℤ) ≤ c := by positivity
    have h3 : (p.1 : ℤ) + p.2 + 1 ≤ ((p.2 : ℤ) + 1) * ((p.1 : ℤ) + c + 1) := by
      nlinarith [Int.natCast_nonneg p.1, Int.natCast_nonneg p.2]
    nlinarith [sq_nonneg (2 * ((p.1 + K' : ℕ) : ℤ) + e')]

lemma rk_summable_Φge (K' : ℕ) (e' j : ℤ) :
    Summable fun n : ℕ ↦ rk_φ (K := K) 2 1 (2 * e' + 2 * (j + 1)) (n + K') :=
  (summable_nat_add_iff K').2 (rk_summable_φ (K := K) (a := 1) (b := 0) one_pos (by norm_num) 1
    (c := 2) ⟨e' + j, by ring⟩)

/-- Theorem 157 for `d = 2k₀ − 1`, `e = 2e'`. -/
lemma rk_T157 (k₀ e' : ℤ) : rk_F 1 (-1) 2 (-1) 1 (2 * k₀ - 1) (2 * e') =
    ∑ n ∈ range k₀.toNat, rk_φ (K := K) 2 1 (2 * e') n * rk_πk (k₀ - n) +
      2 * ∑' j : ℕ, (-1) ^ j * rk_p j * pp ^ (((j : ℤ) + 1) * (1 - k₀)) *
        rk_Φge k₀.toNat (2 * e' + 2 * ((j : ℤ) + 1)) := by
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, K' = k₀.toNat := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (K' : ℤ) = k₀ + c := ⟨(k₀.toNat - k₀).toNat, by omega⟩
  rw [← hK']
  have h := rk_F12 (K := K) (b := -1) (by norm_num) (-1) (d := 2 * k₀ - 1) ⟨k₀ - 1, by ring⟩ e'
  have ef : ∀ n : ℕ, (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e' * n) / rk_p n *
      rk_Φ 1 (-1) (2 * k₀ - 1 + 2 * -1 * n) = rk_φ 2 1 (2 * e') n * rk_πk (k₀ - n) := fun n ↦ by
    rw [rk_φ2, rk_πk, show 2 * (k₀ - n) - 1 = 2 * k₀ - 1 + 2 * -1 * (n : ℤ) by ring]
  have hG := (rk_summable_g157 (K := K) e' c K').hasSum
  have h1 := hG.prod_fiberwise fun n ↦ by
    have := (rk_summable_Λ (K := K) (n + c)).hasSum.mul_left
      (2 * rk_φ (K := K) 2 1 (2 * e') (n + K'))
    convert this using 1
    · funext j
      simp only [rk_g157]
      rw [show (((j : ℤ) + 1) * ((n : ℤ) + c + 1)) = (((j + 1) * (n + c + 1) : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast]
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hG).prod_fiberwise fun j ↦ by
    have := (rk_summable_Φge (K := K) K' e' j).hasSum.mul_left
      (2 * ((-1) ^ j * rk_p j * pp ^ (((j : ℤ) + 1) * (1 - k₀))))
    convert this using 1
    · funext n
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, rk_g157]
      rw [show ∀ a b x y : K⸨X⸩, 2 * a * (x * b * y) = 2 * (x * b) * (a * y) from
        fun a b x y ↦ by ring, rk_T157_term hc]
      ring
  have h3 := (hasSum_nat_add_iff' K').mpr h
  have h4 := h3.unique (h1.congr_fun fun n ↦ by
    rw [ef, show k₀ - ((n + K' : ℕ) : ℤ) = -((n + c : ℕ) : ℤ) by push_cast; omega,
      rk_P159_ii_b, rk_Λ]
    ring)
  rw [← h2.tsum_eq] at h4
  rw [show rk_F 1 (-1) 2 (-1 : K) 1 (2 * k₀ - 1) (2 * e') = _ from (sub_eq_iff_eq_add.1 h4),
    add_comm, ← tsum_mul_left]
  congr 1
  · exact sum_congr rfl fun n _ ↦ ef n
  · exact tsum_congr fun j ↦ by rw [rk_Φge]; ring

/-! ## Lemma P159 (i) and (iii) -/

/-- `P^{(J)}(z) = −2·Σ_{j=1}^{J} (−q; q)_{j−1} q^j z^{−j}`, in any field. -/
noncomputable def rk_PJ {F : Type*} [Field F] (q : F) (J : ℕ) (z : F) : F :=
  -2 * ∑ j ∈ range J, (-q; q)_j * q ^ (j + 1) * z⁻¹ ^ (j + 1)

lemma rk_PJ_succ {F : Type*} [Field F] (q : F) (J : ℕ) (w : F) :
    rk_PJ q (J + 1) w = rk_PJ q J w - 2 * (-q; q)_J * q ^ (J + 1) * w⁻¹ ^ (J + 1) := by
  rw [rk_PJ, rk_PJ, sum_range_succ]; ring

/-- Lemma P159 (i) for `P^{(J)}`: `P(z) + (1 − z)P(zq) = 2 − 2(−q; q)_J z^{−J}`. -/
lemma rk_P159_i_P {F : Type*} [Field F] {q : F} (hq : q ≠ 0) (J : ℕ) {z : F} (hz : z ≠ 0) :
    rk_PJ q J z + (1 - z) * rk_PJ q J (z * q) = 2 - 2 * (-q; q)_J * z⁻¹ ^ J := by
  induction J with
  | zero => simp [rk_PJ, qPochhammer_zero]
  | succ J ih =>
    have hA : q ^ (J + 1) * (z * q)⁻¹ ^ (J + 1) - z⁻¹ ^ (J + 1) = 0 := by
      have : q ^ (J + 1) * q⁻¹ ^ (J + 1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
      rw [mul_inv, mul_pow]; linear_combination z⁻¹ ^ (J + 1) * this
    have hB : z⁻¹ ^ (J + 1) * z - z⁻¹ ^ J = 0 := by
      rw [pow_succ]; field_simp; ring
    rw [rk_PJ_succ, rk_PJ_succ, qPochhammer_succ']
    linear_combination ih + (-2 * (1 - z) * (-q; q)_J) * hA + 2 * (-q; q)_J * hB

/-- `G(z) = Σ_{m≥0} z^m q^{m(m−1)/2}/(−q)_m`. -/
noncomputable def rk_Gz (z : K⸨X⸩) : K⸨X⸩ := ∑' m : ℕ, z ^ m * pp ^ m.choose 2 / rk_p m

lemma rk_summable_Gz {z : K⸨X⸩} (hz : Valued.v z ≤ 1) :
    Summable fun m : ℕ ↦ z ^ m * (pp : K⸨X⸩) ^ m.choose 2 / rk_p m := by
  refine LaurentSeries.summable_of_valuation_le 1 fun m ↦ ?_
  rw [map_div₀, map_mul, rk_p, rk_v_poch, div_one, map_pow, ← zpow_natCast (pp : K⸨X⸩),
    rk_v_pp_zpow]
  calc _ ≤ 1 * exp (-((m.choose 2 : ℕ) : ℤ)) := by gcongr; exact pow_le_one₀ zero_le hz
    _ ≤ _ := by
      rw [one_mul]; refine exp_le_exp.2 ?_
      rcases m with _ | m
      · simp
      · have := rk_two_choose m; push_cast; nlinarith

lemma rk_P159_i_G {z : K⸨X⸩} (hz : Valued.v z ≤ 1) :
    rk_Gz z + (1 - z) * rk_Gz (z * pp) = 2 := by
  have hzq : Valued.v (z * pp) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hz v_pp_lt_one.le
  have s1 := rk_summable_Gz hz
  have s2 := rk_summable_Gz hzq
  have key : rk_Gz z + rk_Gz (z * pp) = 2 + z * rk_Gz (z * pp) := by
    rw [rk_Gz, rk_Gz, ← s1.tsum_add s2, (s1.add s2).tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · simp [rk_p, qPochhammer_zero]; norm_num
    · refine tsum_congr fun m ↦ ?_
      have h1 := rk_one_add_ne (K := K) m
      have h2 := rk_poch_ne (K := K) m
      rw [← rk_p] at h2
      rw [rk_p_succ, Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_pow, mul_pow]
      field_simp
      ring
  linear_combination key

/-- **Lemma P159 (iii)** at a root of unity `ζ` of order `2M`, for every `r ∈ ℤ`:
`1 + Σ_{i<2M} (−1)^i ζ^{r+i}(ζ^r; ζ)_i = −2·Σ_{j=1}^{M} (−ζ; ζ)_{j−1} ζ^{j(1−r)}`. -/
lemma rk_P159_iii {M : ℕ} (hM : 0 < M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (r : ℤ) :
    1 + ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * (ζ ^ r; ζ)_i =
      -2 * ∑ j ∈ range M, (-ζ; ζ)_j * ζ ^ (((j : ℤ) + 1) * (1 - r)) := by
  have hz0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let A : ℂ → ℂ := fun w ↦ 1 + ∑ i ∈ range (2 * M), (-1) ^ i * (w * ζ ^ i) * (w; ζ)_i
  let B : ℂ → ℂ := fun w ↦ -2 * ∑ j ∈ range M, (-ζ; ζ)_j * ζ ^ (j + 1) * w⁻¹ ^ (j + 1)
  -- the two recurrences at the powers of `ζ`
  have hζM : ζ ^ M = -1 := by
    have h := hζ.pow_eq_one
    have hne : ζ ^ M ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hM.ne' (by omega)
    have : (ζ ^ M - 1) * (ζ ^ M + 1) = 0 := by
      rw [show (ζ ^ M - 1) * (ζ ^ M + 1) = ζ ^ (2 * M) - 1 by ring, h, sub_self]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hne
    · linear_combination h1
  have hmod : ∀ k : ℕ, ζ ^ k = ζ ^ (k % (2 * M)) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k (2 * M), pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  have hpoch0 : ∀ k : ℕ, (ζ ^ k; ζ)_(2 * M) = 0 := fun k ↦ by
    rw [qPochhammer, hmod k]
    have hlt := Nat.mod_lt k (show 0 < 2 * M by omega)
    rcases Nat.eq_zero_or_pos (k % (2 * M)) with h | h
    · exact prod_eq_zero (i := 0) (mem_range.2 (by omega)) (by rw [h]; simp)
    · refine prod_eq_zero (i := 2 * M - k % (2 * M)) (mem_range.2 (by omega)) ?_
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, hζ.pow_eq_one, sub_self]
  have recA : ∀ k : ℕ, (1 - ζ ^ k) * A (ζ ^ k * ζ) + A (ζ ^ k) = 2 := fun k ↦ by
    simp only [A]
    have hstep : ∀ i : ℕ, (1 - ζ ^ k) * ((ζ ^ k * ζ); ζ)_i = (ζ ^ k; ζ)_(i + 1) := fun i ↦ by
      rw [qPochhammer, qPochhammer, prod_range_succ']
      simp only [pow_zero, mul_one]
      rw [mul_comm]; congr 1
      exact prod_congr rfl fun x _ ↦ by ring
    have : ∀ i : ℕ, (1 - ζ ^ k) * ((-1) ^ i * (ζ ^ k * ζ * ζ ^ i) * (ζ ^ k * ζ; ζ)_i) =
        -((-1) ^ (i + 1) * (ζ ^ k * ζ ^ (i + 1)) * (ζ ^ k; ζ)_(i + 1)) := fun i ↦ by
      rw [← hstep]; ring
    rw [mul_add, mul_sum, sum_congr rfl fun i _ ↦ this i, sum_neg_distrib]
    have hs := sum_range_succ' (fun i ↦ (-1) ^ i * (ζ ^ k * ζ ^ i) * (ζ ^ k; ζ)_i) (2 * M)
    rw [sum_range_succ, hpoch0 k] at hs
    simp only [pow_zero, mul_one, qPochhammer_zero, mul_zero, add_zero] at hs
    linear_combination hs
  have hnegζ : (-ζ; ζ)_M = 0 := by
    rw [qPochhammer]
    refine prod_eq_zero (i := M - 1) (mem_range.2 (by omega)) ?_
    rw [neg_mul, ← pow_succ', Nat.sub_add_cancel hM, hζM]; ring
  have recB : ∀ k : ℕ, (1 - ζ ^ k) * B (ζ ^ k * ζ) + B (ζ ^ k) = 2 := fun k ↦ by
    have h := rk_P159_i_P hz0 M (pow_ne_zero k hz0)
    rw [hnegζ] at h
    simp only [B]
    rw [← rk_PJ, ← rk_PJ]
    linear_combination h
  let d : ℕ → ℂ := fun k ↦ A (ζ ^ k) - B (ζ ^ k)
  have hd : ∀ k, d k = -(1 - ζ ^ k) * d (k + 1) := fun k ↦ by
    simp only [d]; rw [pow_succ]; linear_combination recA k - recB k
  have hd0 : d 0 = 0 := by rw [hd 0]; simp
  have hdM : d (2 * M) = 0 := by simp only [d] at hd0 ⊢; rw [hζ.pow_eq_one]; simpa using hd0
  have hall : ∀ i ≤ 2 * M, d (2 * M - i) = 0 := fun i ↦ by
    induction i with
    | zero => simpa using hdM
    | succ i ih =>
      intro hi
      rw [hd, show 2 * M - (i + 1) + 1 = 2 * M - i by omega, ih (by omega), mul_zero]
  -- reduce `r` modulo `2M`
  obtain ⟨k, hk, hr⟩ : ∃ k : ℕ, k < 2 * M ∧ ζ ^ r = ζ ^ k := by
    have h2M : (0 : ℤ) < (2 * M : ℕ) := by omega
    have h1 := Int.emod_nonneg r h2M.ne'
    have h2 := Int.emod_lt_of_pos r h2M
    refine ⟨(r % (2 * M : ℕ)).toNat, by omega, ?_⟩
    have hrr : r = r % (2 * M : ℕ) + (2 * M : ℕ) * (r / (2 * M : ℕ)) := by
      rw [Int.emod_def]; ring
    rw [← zpow_natCast ζ, Int.toNat_of_nonneg h1]
    conv_lhs => rw [hrr, zpow_add₀ hz0, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
  have hdk : A (ζ ^ k) = B (ζ ^ k) := sub_eq_zero.1 (by
    have := hall (2 * M - k) (by omega); rwa [show 2 * M - (2 * M - k) = k by omega] at this)
  have eL : 1 + ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * (ζ ^ r; ζ)_i = A (ζ ^ k) := by
    simp only [A]; rw [← hr]
    congr 1; refine sum_congr rfl fun i _ ↦ ?_
    rw [zpow_add₀ hz0, zpow_natCast]
  have eR : -2 * ∑ j ∈ range M, (-ζ; ζ)_j * ζ ^ (((j : ℤ) + 1) * (1 - r)) = B (ζ ^ k) := by
    simp only [B]; rw [← hr]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm ((j : ℤ) + 1), zpow_mul, zpow_sub₀ hz0, zpow_one, show (j : ℤ) + 1 =
      ((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, div_eq_mul_inv, mul_pow]; ring
  rw [eL, eR, hdk]

lemma rk_φ_zero (c : ℤ) (s : K) (e : ℤ) : rk_φ c s e 0 = 1 := by
  simp [rk_φ, qPochhammer_zero]

lemma rk_Φge_one (e' j : ℤ) : rk_Φge (K := K) 1 (2 * e' + 2 * (j + 1)) =
    rk_Φ 2 1 (2 * e' + 2 * (j + 1)) - 1 := by
  rw [rk_Φge, rk_Φ, (rk_summable_φ (K := K) (a := 1) (b := 0) one_pos (by norm_num) 1
    (c := 2) ⟨e' + j, by ring⟩).tsum_eq_zero_add, rk_φ_zero]
  ring

/-- Theorem 157 for `d = −1`: `𝔉_A(−1, e) = 2·Σ_{j≥1} (−1)^{j−1} q^j (−q)_{j−1} Φ(e + 2j)`. -/
lemma rk_T157_m1 (e' : ℤ) : rk_F 1 (-1) 2 (-1 : K) 1 (-1) (2 * e') =
    2 * ∑' j : ℕ, (-1) ^ j * rk_p j * pp ^ (j + 1) * rk_Φ 2 1 (2 * e' + 2 * ((j : ℤ) + 1)) := by
  have h := rk_T157 (K := K) 0 e'
  rw [show (2 : ℤ) * 0 - 1 = -1 by norm_num, show (0 : ℤ).toNat = 0 from rfl, sum_range_zero,
    zero_add] at h
  rw [h]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [rk_Φge, rk_Φ, sub_zero, mul_one, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  simp only [add_zero]

/-- Theorem 157 for `d = 1`: `𝔉_A(1, e) = π + 2·Σ_{j≥1} (−1)^{j−1}(−q)_{j−1}(Φ(e + 2j) − 1)`. -/
lemma rk_T157_1 (e' : ℤ) : rk_F 1 (-1) 2 (-1 : K) 1 1 (2 * e') =
    rk_π + 2 * ∑' j : ℕ, (-1) ^ j * rk_p j * (rk_Φ 2 1 (2 * e' + 2 * ((j : ℤ) + 1)) - 1) := by
  have h := rk_T157 (K := K) 1 e'
  rw [show (2 : ℤ) * 1 - 1 = 1 by norm_num, show (1 : ℤ).toNat = 1 from rfl, sum_range_one,
    rk_φ_zero, one_mul, Nat.cast_zero, sub_zero] at h
  have e : rk_πk (K := K) 1 = rk_π := by rw [rk_πk]; norm_num
  rw [h, e]
  refine congrArg (rk_π + 2 * ·) (tsum_congr fun j ↦ ?_)
  rw [rk_Φge_one, sub_self, mul_zero, zpow_zero, mul_one]

/-- **Lemma P159** (v166): (i) `P^{(J)}(z) = −2·Σ_{j=1}^{J} (−q)_{j−1} q^j z^{−j}` satisfies
`P^{(J)}(z) + (1 − z)·P^{(J)}(zq) = 2 − 2(−q)_J z^{−J}`, and `G(z) = Σ z^m q^{m(m−1)/2}/(−q)_m`
satisfies `G(z) + (1 − z)·G(zq) = 2`; (ii) `π = 1 − Σ_{n≥0} (−1)^n q^{n+1}(−q)_n`, and for
`k ≤ 0`, `π_k = 2·Σ_{j≥1} (−1)^{j−1}(−q)_{j−1} q^{j(1−k)}`; (iii) at a root of unity `ζ` of
order `2M`, `1 + Σ_i (−1)^i ζ^{r+i}(ζ^r; ζ)_i = −2·Σ_{j=1}^{M} (−ζ; ζ)_{j−1} ζ^{j(1−r)}` for every
integer `r`.

Scope: (i) for `P` in any field with `q ≠ 0`, `z ≠ 0` (here stated for `q = pp` in `K((q))`);
for `G` in `K((q))` with `v(z) ≤ 1` (so that `G(z)`, `G(zq)` converge); (ii) in `K((q))`, with
`k = −m`, `m ∈ ℕ`, and the sum over `j ≥ 1` indexed from `0`; (iii) in `ℂ` for a primitive
`2M`-th root of unity, `M ≥ 1`, with the terminating sum taken over `i < 2M` (the terms
`i ≥ 2M` vanish). The remarks (the bilateral sum, the literature) are not formalised.

[formalises: v166 Lemma P159] -/
theorem lemmaP159 :
    (∀ (J : ℕ) (z : K⸨X⸩), z ≠ 0 →
      rk_PJ pp J z + (1 - z) * rk_PJ pp J (z * pp) = 2 - 2 * (-pp; pp)_J * z⁻¹ ^ J) ∧
    (∀ z : K⸨X⸩, Valued.v z ≤ 1 → rk_Gz z + (1 - z) * rk_Gz (z * pp) = 2) ∧
    HasSum (fun n : ℕ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n + 1) * rk_p n) (1 - rk_π) ∧
    (∀ m : ℕ, rk_πk (K := K) (-(m : ℤ)) =
      2 * ∑' j : ℕ, (-1) ^ j * rk_p j * pp ^ ((j + 1) * (m + 1))) ∧
    ∀ (M : ℕ), 0 < M → ∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ∀ r : ℤ,
      1 + ∑ i ∈ range (2 * M), (-1) ^ i * ζ ^ (r + i) * (ζ ^ r; ζ)_i =
        -2 * ∑ j ∈ range M, (-ζ; ζ)_j * ζ ^ (((j : ℤ) + 1) * (1 - r)) :=
  ⟨fun J _ hz ↦ rk_P159_i_P pp_ne_zero J hz, fun _ hz ↦ rk_P159_i_G hz, rk_P159_ii_a,
    rk_P159_ii_b, fun _ hM _ hζ r ↦ rk_P159_iii hM hζ r⟩

/-- **Theorem 157** (v166): for odd `d = 2k₀ − 1` and even `e`,
`𝔉_A(d, e) = Σ_{0≤n<k₀} T_n(e)·π_{k₀−n} +
2·Σ_{j≥1} (−1)^{j−1}(−q)_{j−1} q^{j(1−k₀)}·Φ^{≥k₀}(e + 2j)`;
for `d = −1`, `𝔉_A(−1, e) = 2·Σ_j (−1)^{j−1} q^j (−q)_{j−1} Φ(e + 2j)`, and for `d = 1`,
`𝔉_A(1, e) = π + 2·Σ_j (−1)^{j−1}(−q)_{j−1}(Φ(e + 2j) − 1)`.

Scope: in `K((q))`, `K` any field, for every `k₀ ∈ ℤ` and `e = 2e'`, `e' ∈ ℤ`;
`𝔉_A = rk_F 1 (-1) 2 (-1) 1`, `T_n(e) = rk_φ 2 1 e n`, `π_k = rk_πk k`, `Φ = rk_Φ 2 1`,
`Φ^{≥k₀} = rk_Φge k₀.toNat`; the sum over `j ≥ 1` is indexed from `0`. Convergence for complex
`|q| < 1` is not formalised (here the series converge in `K((q))`).

[formalises: v166 Theorem 157] -/
theorem theorem157 :
    (∀ k₀ e' : ℤ, rk_F 1 (-1) 2 (-1 : K) 1 (2 * k₀ - 1) (2 * e') =
      ∑ n ∈ range k₀.toNat, rk_φ (K := K) 2 1 (2 * e') n * rk_πk (k₀ - n) +
        2 * ∑' j : ℕ, (-1) ^ j * rk_p j * pp ^ (((j : ℤ) + 1) * (1 - k₀)) *
          rk_Φge k₀.toNat (2 * e' + 2 * ((j : ℤ) + 1))) ∧
    (∀ e' : ℤ, rk_F 1 (-1) 2 (-1 : K) 1 (-1) (2 * e') =
      2 * ∑' j : ℕ, (-1) ^ j * rk_p j * pp ^ (j + 1) * rk_Φ 2 1 (2 * e' + 2 * ((j : ℤ) + 1))) ∧
    ∀ e' : ℤ, rk_F 1 (-1) 2 (-1 : K) 1 1 (2 * e') =
      rk_π + 2 * ∑' j : ℕ, (-1) ^ j * rk_p j * (rk_Φ 2 1 (2 * e' + 2 * ((j : ℤ) + 1)) - 1) :=
  ⟨rk_T157, rk_T157_m1, rk_T157_1⟩

end MockTheta.RK
