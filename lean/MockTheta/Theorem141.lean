module

public import MockTheta.Rule
public import MockTheta.ForMathlib.ValuedNonarchimedean
import Mathlib.Tactic

/-!
# Theorem 141 (a) of v145: the rules are summable

The terms of `rule(B_α)` and `rule(A_α)` (`ruleBt`, `ruleAt` of `MockTheta.Rule`) form summable
families in `K((s))`, for every weight. The proof is that of v145: each term is a finite sum over
`j` of terms of order (in `Q`) at least

  `E = Σ_{i≤k−2} (n_i² − n_i + χ_in_i) + m²/2 − m + (p − m)²/2 + p/2 + χ_{k−1}m`,

`p = c − j`, plus a bound for the weight; the identity `2E = …` (`expo_eq`) rests on summation by
parts (`sbp`), and `E ≥ m²/2 − m` with `m = n_{k−1} ≥ n_i`. The lattice values enter only through
`ord u_j ≥ 0` (family of `B_α`) and `ord Q^{j−1}u_{j−1} ≥ 0` (family of `A_α`, Lemma P119 (a)).
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## Valuations of the factors -/

lemma v_sL : Valued.v (sL : K⸨X⸩) = exp (-1) := by
  simpa [sL] using LaurentSeries.valuation_X_pow K 1

lemma v_sL_zpow (n : ℤ) : Valued.v ((sL : K⸨X⸩) ^ n) = exp (-n) := by
  rw [map_zpow₀, v_sL, ← exp_zsmul]; simp

lemma v_Q_zpow (n : ℤ) : Valued.v (((sL : K⸨X⸩) ^ 2) ^ n) = exp (-(2 * n)) := by
  rw [← zpow_natCast, ← zpow_mul, v_sL_zpow]; norm_num

lemma v_qi_zpow (n : ℤ) : Valued.v ((qi : K⸨X⸩) ^ n) = exp (2 * n) := by
  rw [qi, inv_zpow', v_Q_zpow]; ring_nf

lemma v_qi_pow (n : ℕ) : Valued.v ((qi : K⸨X⸩) ^ n) = exp (2 * (n : ℤ)) := by
  rw [← zpow_natCast, v_qi_zpow]

/-- `[n; k]_q` at `q = 1/Q` has order at least `−k(n − k)` in `Q`. -/
lemma v_qChoose_qi : ∀ n k : ℕ,
    Valued.v (qChoose (qi (K := K)) n k) ≤ exp (2 * ((k * (n - k) : ℕ) : ℤ))
  | _, 0 => by simp [qChoose_zero]
  | 0, k + 1 => by simp [qChoose]
  | n + 1, k + 1 => by
    rw [qChoose_succ_succ]
    refine Valuation.map_add_le _ ((v_qChoose_qi n k).trans (exp_le_exp.2 ?_)) ?_
    · have : k * (n - k) ≤ (k + 1) * (n + 1 - (k + 1)) := by
        rw [Nat.add_sub_add_right]; exact Nat.mul_le_mul_right _ (Nat.le_succ k)
      omega
    · rcases lt_or_ge n (k + 1) with h | h
      · rw [qChoose_eq_zero_of_lt h, mul_zero, map_zero]; exact zero_le
      · rw [map_mul, v_qi_pow]
        calc _ ≤ exp (2 * ((k + 1 : ℕ) : ℤ)) * exp (2 * (((k + 1) * (n - (k + 1)) : ℕ) : ℤ)) := by
              gcongr; exact v_qChoose_qi n (k + 1)
          _ = _ := by
              rw [← exp_add]; congr 1
              obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
              simp only [show k + 1 + a + 1 - (k + 1) = a + 1 by omega,
                show k + 1 + a - (k + 1) = a by omega]
              push_cast; ring

/-- `[a + c; a]_q` at `q = 1/Q` has order at least `−ac` in `Q` (it is `0` unless `c ≥ 0`). -/
lemma v_gaussQi (a : ℕ) (c : ℤ) :
    Valued.v (gaussQi (K := K) ((a : ℤ) + c) a) ≤ exp (2 * (a * c)) := by
  unfold gaussQi
  split_ifs with h
  · rcases lt_or_ge c 0 with hc | hc
    · rw [qChoose_eq_zero_of_lt (by omega), map_zero]; exact zero_le
    · refine (v_qChoose_qi _ _).trans (exp_le_exp.2 ?_)
      obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
      simp only [show ((a : ℤ) + c').toNat = a + c' by omega, Nat.add_sub_cancel_left]
      push_cast; rfl
  · rw [map_zero]; exact zero_le

/-- `(q; q)_c` at `q = 1/Q` has order `−c(c + 1)/2` in `Q`. -/
lemma v_poch_qi (c : ℕ) : Valued.v ((qi (K := K); qi)_c) = exp ((c : ℤ) * (c + 1)) := by
  induction c with
  | zero => simp [qPochhammer]
  | succ c ih =>
    have h1 : Valued.v ((1 : K⸨X⸩)) < Valued.v (qi (K := K) * qi ^ c) := by
      rw [← pow_succ', v_qi_pow, map_one, ← exp_zero, exp_lt_exp]; omega
    simp only [qPochhammer, prod_range_succ, map_mul] at ih ⊢
    rw [ih, Valuation.map_sub_eq_of_lt_right _ h1, ← pow_succ', v_qi_pow, ← exp_add]
    congr 1; push_cast; ring

/-! ## The polynomial in `x` -/

/-- `Π_{t<c}(1 − q^{t+1−m}x)` at `q = 1/Q`. -/
noncomputable def prodP (c m : ℕ) : LaurentPolynomial K⸨X⸩ :=
  ∏ t ∈ range c, (1 - LaurentPolynomial.C (qi ^ ((t : ℤ) + 1 - m)) * LaurentPolynomial.T 1)

lemma coeff_C_mul' (a : K⸨X⸩) (F : LaurentPolynomial K⸨X⸩) (j : ℤ) :
    (LaurentPolynomial.C a * F).coeff j = a * F.coeff j := by
  rw [show LaurentPolynomial.C a = AddMonoidAlgebra.single 0 a by
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_zero, mul_one]]
  rw [AddMonoidAlgebra.coeff_single_mul_apply]; simp

/-- The coefficient of `xʲ` in `Π_{t<c}(1 − q^{t+1−m}x)` has order at least `j(m − c) + j(j−1)/2`
in `Q`, and vanishes unless `0 ≤ j ≤ c`. -/
lemma v_coeff_prodP (m c : ℕ) (j : ℤ) : Valued.v ((prodP (K := K) c m).coeff j) ≤
    if 0 ≤ j ∧ j ≤ c then exp (-(2 * j * (m - c) + j * (j - 1))) else 0 := by
  induction c generalizing j with
  | zero =>
    rw [prodP, prod_range_zero]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [show (1 : LaurentPolynomial K⸨X⸩) = AddMonoidAlgebra.single 0 1 from rfl,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hj, map_zero]
      exact zero_le
  | succ c ih =>
    rw [prodP, prod_range_succ, ← prodP, mul_sub, mul_one, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      AddMonoidAlgebra.coeff_mul_single_apply]
    refine Valuation.map_sub_le _ ((ih j).trans ?_) ?_
    · split_ifs with h1 h2 h2
      · exact exp_le_exp.2 (by push_cast; nlinarith)
      · omega
      · exact zero_le
      · exact le_rfl
    · rw [map_mul, v_qi_zpow]
      refine (mul_le_mul' (ih _) le_rfl).trans ?_
      split_ifs with h1 h2 h2
      · rw [← exp_add]; exact le_of_eq (by congr 1; push_cast; ring)
      · omega
      · simp
      · simp

/-! ## The exponent -/

lemma nN_succ (e : ℕ → ℕ) (i : ℕ) : nN e (i + 1) = nN e i + e (i + 1) := by
  simp [nN, sum_range_succ]

lemma cN_zero (ℓ b : ℕ) (e : ℕ → ℕ) : cN ℓ b e 0 = 2 * nN e 0 + chiR ℓ 0 - b := by
  simp [cN]

lemma cN_succ (ℓ b : ℕ) (e : ℕ → ℕ) (i : ℕ) :
    cN ℓ b e (i + 1) = cN ℓ b e i + 2 * nN e (i + 1) + chiR ℓ (i + 1) - b := by
  simp only [cN, sum_range_succ (n := i + 1)]; push_cast; ring

lemma chiR_nonneg (ℓ i : ℕ) : 0 ≤ chiR ℓ i := by unfold chiR; split_ifs <;> norm_num

/-- Summation by parts: `Σ_{i<N} (n_{i+1} − n_i)c_i = n_N·c_N − Σ_{i≤N} n_i(c_i − c_{i−1})`. -/
lemma sbp (ℓ b : ℕ) (e : ℕ → ℕ) : ∀ N : ℕ,
    ∑ i ∈ range N, (e (i + 1) : ℤ) * cN ℓ b e i = nN e N * cN ℓ b e N -
      ∑ i ∈ range (N + 1), (nN e i : ℤ) * (2 * nN e i + chiR ℓ i - b)
  | 0 => by simp [cN_zero]
  | N + 1 => by
    rw [sum_range_succ, sbp ℓ b e N, sum_range_succ (n := N + 1), cN_succ, nN_succ]
    push_cast; ring

/-- The exponent of a term (twice its order in `Q`, at `q = 1/Q`), for `b ∈ {0, 1}`: the factors
`q^{n_i² + (1−b)n_i}`, the Gaussian binomials, `1/(q; q)_c` and the coefficient of `xʲ`. -/
def expo (ℓ b K' : ℕ) (e : ℕ → ℕ) (j : ℤ) : ℤ :=
  2 * (∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ)) +
    2 * ∑ i ∈ range K', (e (i + 1) : ℤ) * cN ℓ b e i - cN ℓ b e K' * (cN ℓ b e K' + 1) -
    (2 * j * (nN e K' - cN ℓ b e K') + j * (j - 1))

/-- The value of the exponent (Theorem 141 (a) of v145): with `m = n_{k−1}` and `p = c − j`,
`−expo = 2E = 2Σ_{i≤k−2}(n_i² − n_i + χ_in_i) + m² − 2m + (p − m)² + p + 2χ_{k−1}m`. -/
lemma expo_eq (ℓ b K' : ℕ) (hb : b ≤ 1) (e : ℕ → ℕ) (j : ℤ) :
    expo ℓ b K' e j = -(2 * ∑ i ∈ range K', ((nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i) +
      ((nN e K' : ℤ) ^ 2 - 2 * nN e K') + (cN ℓ b e K' - j - nN e K') ^ 2 +
      (cN ℓ b e K' - j) + 2 * chiR ℓ K' * nN e K') := by
  have hS : ∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ) -
      ∑ i ∈ range (K' + 1), (nN e i : ℤ) * (2 * nN e i + chiR ℓ i - b) =
      -(∑ i ∈ range K', ((nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i) +
        ((nN e K' : ℤ) ^ 2 - nN e K' + chiR ℓ K' * nN e K')) := by
    rw [← sum_range_succ (fun i ↦ (nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i),
      ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast [Nat.cast_sub hb]; ring
  rw [expo, sbp]
  linear_combination 2 * hS

lemma expo_le (ℓ b K' : ℕ) (hb : b ≤ 1) (e : ℕ → ℕ) (j : ℤ) (hj : j ≤ cN ℓ b e K') :
    expo ℓ b K' e j ≤ -((nN e K' : ℤ) ^ 2 - 2 * nN e K') := by
  rw [expo_eq ℓ b K' hb]
  have h1 : 0 ≤ ∑ i ∈ range K', ((nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i) := by
    refine sum_nonneg fun i _ ↦ ?_
    have := chiR_nonneg ℓ i
    rcases Nat.eq_zero_or_pos (nN e i) with h | h
    · simp [h]
    · have : (1 : ℤ) ≤ nN e i := by exact_mod_cast h
      nlinarith
  have := chiR_nonneg ℓ K'
  nlinarith [sq_nonneg (cN ℓ b e K' - j - nN e K')]

/-- `E ≥ 0` (Theorem 141 (a) of v145). -/
lemma expo_nonpos (ℓ b K' : ℕ) (hb : b ≤ 1) (e : ℕ → ℕ) (j : ℤ) (hj : j ≤ cN ℓ b e K') :
    expo ℓ b K' e j ≤ 0 := by
  rw [expo_eq ℓ b K' hb]
  have h1 : 0 ≤ ∑ i ∈ range K', ((nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i) := by
    refine sum_nonneg fun i _ ↦ ?_
    have := chiR_nonneg ℓ i
    rcases Nat.eq_zero_or_pos (nN e i) with h | h
    · simp [h]
    · have : (1 : ℤ) ≤ nN e i := by exact_mod_cast h
      nlinarith
  have := chiR_nonneg ℓ K'
  have hm : (0 : ℤ) ≤ nN e K' := by positivity
  have hmm : (0 : ℤ) ≤ nN e K' * (nN e K' - 1) := by
    rcases Nat.eq_zero_or_pos (nN e K') with h | h
    · simp [h]
    · have : (1 : ℤ) ≤ nN e K' := by exact_mod_cast h
      nlinarith
  rcases eq_or_lt_of_le hj with h | h
  · rw [h, sub_self]; nlinarith
  · nlinarith [sq_nonneg (cN ℓ b e K' - j - nN e K'), sq_nonneg ((nN e K' : ℤ) - 1)]

/-! ## The lattice values -/

lemma v_coe_le_one (f : K⟦X⟧) : Valued.v (𝓛 f : K⸨X⸩) ≤ 1 :=
  (LaurentSeries.val_le_one_iff_eq_coe K (𝓛 f)).2 ⟨f, rfl⟩

/-- `ord u_{−κ} ≥ κ` (Lemma P119 (a) of v145), in `s`. -/
lemma v_uZ_neg (κ : ℕ) : Valued.v (uZ (K := K) (-(κ : ℤ))) ≤ exp (-(2 * (κ : ℤ))) := by
  obtain ⟨g, hg⟩ := dvd_uK (K := K) κ
  rw [uZ_neg, hg, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_mul, map_pow, v_sL]
  calc _ ≤ exp (-1) ^ (2 * κ) * 1 := mul_le_mul' le_rfl (v_coe_le_one g)
    _ = _ := by rw [mul_one, ← exp_nsmul]; congr 1; ring

lemma v_Q_zpow_le_one {n : ℤ} (hn : 0 ≤ n) : Valued.v (((sL : K⸨X⸩) ^ 2) ^ n) ≤ 1 := by
  rw [v_Q_zpow, ← exp_zero, exp_le_exp]; omega

lemma v_Qu_le (n : ℤ) (hn : 0 ≤ n) {u : K⸨X⸩} (hu : Valued.v u ≤ 1) :
    Valued.v (((sL : K⸨X⸩) ^ 2) ^ n * u) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' (v_Q_zpow_le_one hn) hu

lemma uZ_rec (j : ℤ) : uZ (K := K) j = 1 - ((sL : K⸨X⸩) ^ 2) ^ (j - 1) * uZ (j - 1) +
    ((sL : K⸨X⸩) ^ 2) ^ (j - 2) * uZ (j - 2) := by
  have := isSol_uZ (K := K) j
  rw [sU_val] at this
  linear_combination this

lemma v_uZ_le_one_aux : ∀ n : ℕ,
    Valued.v (uZ (K := K) ((n : ℤ) + 1)) ≤ 1 ∧ Valued.v (uZ (K := K) ((n : ℤ) + 2)) ≤ 1
  | 0 => by
    have h0 : Valued.v (uZ (K := K) 0) ≤ 1 := by simpa using v_uZ_neg (K := K) 0
    have h1 : Valued.v (((sL : K⸨X⸩) ^ 2) ^ (-1 : ℤ) * uZ (K := K) (-1)) ≤ 1 := by
      rw [map_mul, v_Q_zpow]
      calc _ ≤ exp (-(2 * (-1 : ℤ))) * exp (-(2 * ((1 : ℕ) : ℤ))) := by
            gcongr; simpa using v_uZ_neg (K := K) 1
        _ = 1 := by rw [← exp_add, ← exp_zero]; norm_num
    have hu1 : Valued.v (uZ (K := K) 1) ≤ 1 := by
      rw [uZ_rec, show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num]
      exact Valuation.map_add_le _ (Valuation.map_sub_le _ (by simp) (v_Qu_le 0 le_rfl h0)) h1
    refine ⟨by simpa using hu1, ?_⟩
    rw [show ((0 : ℕ) : ℤ) + 2 = 2 by norm_num, uZ_rec, show (2 : ℤ) - 1 = 1 by norm_num,
      show (2 : ℤ) - 2 = 0 by norm_num]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (by simp) (v_Qu_le 1 (by norm_num) hu1))
      (v_Qu_le 0 le_rfl h0)
  | n + 1 => by
    obtain ⟨h1, h2⟩ := v_uZ_le_one_aux n
    refine ⟨by convert h2 using 3; push_cast; ring, ?_⟩
    rw [uZ_rec]
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (by simp) (v_Qu_le _ (by omega) ?_))
      (v_Qu_le _ (by omega) ?_)
    · convert h2 using 3; push_cast; ring
    · convert h1 using 3; push_cast; ring

/-- Every `u_j` is a power series in `s` (in `Q`). -/
lemma v_uZ_le_one (j : ℤ) : Valued.v (uZ (K := K) j) ≤ 1 := by
  rcases le_or_gt j 0 with h | h
  · obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, j = -κ := ⟨(-j).toNat, by omega⟩
    exact (v_uZ_neg κ).trans (by rw [← exp_zero, exp_le_exp]; omega)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j - 1).toNat, by omega⟩
    exact (v_uZ_le_one_aux n).1

/-- Every `Q^{j−1}u_{j−1}` is a power series in `s` (Lemma P119 (a) for `j ≤ 0`). -/
lemma v_uRA_le_one (j : ℤ) : Valued.v (uRA (K := K) j) ≤ 1 := by
  rw [uRA]
  rcases le_or_gt (j - 1) 0 with h | h
  · obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, j - 1 = -κ := ⟨(-(j - 1)).toNat, by omega⟩
    rw [hκ, map_mul, v_Q_zpow]
    calc _ ≤ exp (-(2 * -(κ : ℤ))) * exp (-(2 * (κ : ℤ))) := by gcongr; exact v_uZ_neg κ
      _ = 1 := by rw [← exp_add, ← exp_zero]; congr 1; ring
  · exact v_Qu_le _ h.le (v_uZ_le_one _)

/-! ## The terms -/

lemma v_Lam_le {u : ℤ → K⸨X⸩} (hu : ∀ i, Valued.v (u i) ≤ 1) (F : LaurentPolynomial K⸨X⸩)
    {γ : ℤᵐ⁰} (hF : ∀ j, Valued.v (F.coeff j) ≤ γ) : Valued.v (Lam u F) ≤ γ := by
  rw [Lam, LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Valuation.map_sum_le _ fun e _ ↦ ?_
  rw [smul_eq_mul, map_mul]
  simpa using mul_le_mul' (hF e) (hu (-e))

lemma v_coeff_mul_le (F G : LaurentPolynomial K⸨X⸩) {γ δ : ℤᵐ⁰}
    (hF : ∀ j, Valued.v (F.coeff j) ≤ γ) (hG : ∀ j, Valued.v (G.coeff j) ≤ δ) (j : ℤ) :
    Valued.v ((F * G).coeff j) ≤ γ * δ := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Valuation.map_sum_le _ fun a _ ↦ ?_
  rw [Finsupp.sum]
  refine Valuation.map_sum_le _ fun b _ ↦ ?_
  split_ifs
  · rw [map_mul]; exact mul_le_mul' (hF a) (hG b)
  · rw [map_zero]; exact zero_le

lemma exists_v_coeff_le (W : LaurentPolynomial K⸨X⸩) :
    ∃ δ : ℤ, ∀ a, Valued.v (W.coeff a) ≤ exp δ := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, W.coeff.support.sup (fun a ↦ Valued.v (W.coeff a)) ≤ exp δ := by
    by_cases h : W.coeff.support.sup (fun a ↦ Valued.v (W.coeff a)) = 0
    · exact ⟨0, h ▸ zero_le⟩
    · exact ⟨log _, (exp_log h).ge⟩
  refine ⟨δ, fun a ↦ ?_⟩
  by_cases ha : a ∈ W.coeff.support
  · exact (Finset.le_sup (f := fun a ↦ Valued.v (W.coeff a)) ha).trans hδ
  · rw [Finsupp.notMem_support_iff.1 ha, map_zero]; exact zero_le

lemma v_prod_gauss (ℓ b : ℕ) (e : ℕ → ℕ) (s : Finset ℕ) :
    Valued.v (∏ i ∈ s, gaussQi (K := K) ((e (i + 1) : ℤ) + cN ℓ b e i) (e (i + 1))) ≤
      exp (2 * ∑ i ∈ s, (e (i + 1) : ℤ) * cN ℓ b e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, map_mul, mul_add, exp_add]
    exact mul_le_mul' (v_gaussQi _ _) ih

lemma v_constH (ℓ b K' : ℕ) (e : ℕ → ℕ) : Valued.v (constH (K := K) ℓ b K' e) ≤
    exp (2 * (∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ)) +
      2 * ∑ i ∈ range K', (e (i + 1) : ℤ) * cN ℓ b e i) := by
  rw [constH, map_mul, prod_pow_eq_pow_sum, v_qi_pow, exp_add]
  exact mul_le_mul' (le_of_eq (by push_cast; rfl)) (v_prod_gauss ℓ b e _)

/-- The coefficient of `xʲ` of the polynomial of a tuple times its constant factors has order at
least `−expo/2 = E` in `Q`. -/
lemma v_coeff_hN_expo (ℓ b K' : ℕ) (e : ℕ → ℕ) (j : ℤ) :
    Valued.v ((LaurentPolynomial.C (constH (K := K) ℓ b K' e) *
      nPoly (cN ℓ b e K') (nN e K')).coeff j) ≤
      if 0 ≤ j ∧ j ≤ cN ℓ b e K' then exp (expo ℓ b K' e j) else 0 := by
  rw [coeff_C_mul', map_mul, nPoly]
  split_ifs with hc hj hj
  · rw [coeff_C_mul', map_mul, map_inv₀, v_poch_qi, Int.toNat_of_nonneg hc, ← exp_neg]
    have hP := v_coeff_prodP (K := K) (nN e K') (cN ℓ b e K').toNat j
    simp only [Int.toNat_of_nonneg hc, hj, and_self, ↓reduceIte] at hP
    calc _ ≤ exp (2 * (∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ)) +
          2 * ∑ i ∈ range K', (e (i + 1) : ℤ) * cN ℓ b e i) *
          (exp (-(cN ℓ b e K' * (cN ℓ b e K' + 1))) *
            exp (-(2 * j * ((nN e K' : ℤ) - cN ℓ b e K') + j * (j - 1)))) :=
          mul_le_mul' (v_constH ℓ b K' e) (mul_le_mul' le_rfl hP)
      _ = _ := by rw [← exp_add, ← exp_add, expo]; congr 1; ring
  · rw [coeff_C_mul', map_mul]
    have hP := v_coeff_prodP (K := K) (nN e K') (cN ℓ b e K').toNat j
    simp only [Int.toNat_of_nonneg hc, hj, ↓reduceIte, le_zero_iff] at hP
    unfold prodP at hP
    rw [hP, mul_zero, mul_zero]
  · omega
  · simp

lemma v_coeff_hN (ℓ b K' : ℕ) (hb : b ≤ 1) (e : ℕ → ℕ) (j : ℤ) :
    Valued.v ((LaurentPolynomial.C (constH (K := K) ℓ b K' e) *
      nPoly (cN ℓ b e K') (nN e K')).coeff j) ≤ exp (-((nN e K' : ℤ) ^ 2 - 2 * nN e K')) := by
  refine (v_coeff_hN_expo ℓ b K' e j).trans ?_
  split_ifs with hj
  · exact exp_le_exp.2 (expo_le ℓ b K' hb e j hj.2)
  · exact zero_le

/-- The bound for a term of the rules: `ord ≥ m² − 2m − const` in `s`. -/
lemma v_term_le (ℓ b K' : ℕ) (hb : b ≤ 1) {u : ℤ → K⸨X⸩} (hu : ∀ i, Valued.v (u i) ≤ 1)
    (W : LaurentPolynomial K⸨X⸩) {δ : ℤᵐ⁰} (hW : ∀ a, Valued.v (W.coeff a) ≤ δ) (e : ℕ → ℕ) :
    Valued.v (constH ℓ b K' e * Lam u (W * nPoly (cN ℓ b e K') (nN e K'))) ≤
      δ * exp (-((nN e K' : ℤ) ^ 2 - 2 * nN e K')) := by
  rw [← Lam_C_mul, mul_left_comm]
  exact v_Lam_le hu _ (v_coeff_mul_le _ _ hW (v_coeff_hN ℓ b K' hb e))

lemma le_nN {K' : ℕ} (d : Fin (K' + 1) → ℕ) (i : Fin (K' + 1)) : d i ≤ nN (extD d) K' := by
  have : extD d i = d i := by simp only [extD, i.isLt, ↓reduceDIte]
  rw [← this, nN]
  exact single_le_sum (f := extD d) (fun _ _ ↦ Nat.zero_le _) (mem_range.2 i.2)

lemma summable_term (ℓ b K' : ℕ) (hb : b ≤ 1) {u : ℤ → K⸨X⸩} (hu : ∀ i, Valued.v (u i) ≤ 1)
    (W : LaurentPolynomial K⸨X⸩) :
    Summable fun d : Fin (K' + 1) → ℕ ↦ constH (K := K) ℓ b K' (extD d) *
      Lam u (W * nPoly (cN ℓ b (extD d) K') (nN (extD d) K')) := by
  obtain ⟨δ, hδ⟩ := exists_v_coeff_le W
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_)
  set M := (D + δ).toNat + 3 with hM
  have hfin : {d : Fin (K' + 1) → ℕ | nN (extD d) K' < M}.Finite :=
    (Set.Finite.pi (t := fun _ ↦ Set.Iio M) fun _ ↦ Set.finite_Iio M).subset
      fun d hd i _ ↦ (le_nN d i).trans_lt hd
  filter_upwards [hfin.compl_mem_cofinite] with d hd
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hd
  refine (v_term_le ℓ b K' hb hu W hδ (extD d)).trans ?_
  rw [← exp_add, exp_le_exp]
  have h1 : (M : ℤ) ≤ nN (extD d) K' := by exact_mod_cast hd
  have h2 : D + δ + 3 ≤ (M : ℤ) := by omega
  nlinarith

/-- The terms of `rule(B_α)` are summable, for every weight `W`. -/
lemma summable_ruleBt (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    Summable (ruleBt (K := K) (K' := K') ℓ W) :=
  summable_term ℓ 0 K' (by norm_num) v_uZ_le_one W

/-- The terms of `rule(A_α)` are summable, for every weight `W`. -/
lemma summable_ruleAt (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    Summable (ruleAt (K := K) (K' := K') ℓ W) :=
  summable_term ℓ 1 K' le_rfl v_uRA_le_one (-LaurentPolynomial.T (-1) * W)

/-- **Theorem 141 (a)** (v145): the exponent of a term and the summability of the rules.

For `k = K + 2`, a tuple (`e`, `n_i = nN e (i − 1)`, `m = n_{k−1}`, `c = c_{k−1}`) and the
coefficient of `xʲ` of its polynomial (`p = c − j` is the `j` of the text): (i) `−expo = 2E` with
`E = Σ_{i≤k−2}(n_i² − n_i + χ_in_i) + m²/2 − m + (p − m)²/2 + p/2 + χ_{k−1}m`; (ii) `E ≥ 0`;
(iii) the coefficient times the constant factors of the tuple has order at least `E` in `Q`
(`2E` in `s`); (iv) the terms of `rule(B_α)` and of `rule(A_α)` (`ruleBt`, `ruleAt`) are summable
families, for every weight.

Scope: in `K((s))`, `Q = s²`, over any field `K`, for every `ℓ` and every Laurent polynomial
weight `W` (so for `F₁`, `F₃` and all `A_α`, `B_α`), `b ∈ {0, 1}` for the two families. The rules
are those of `MockTheta.Rule` (the tuple sum of v101 §1 with the polynomial `[n − m + c; n − m]_q`
in `x = qⁿ` and the values `u_j`, `Q^{j−1}u_{j−1}`); the text's factorisation of a term as `Q^E`
times an element of `ℚ[[Q]]` (via `[c; j]/(Q)_c = 1/((Q)_j(Q)_{c−j})`) is replaced by the bound
of (iii), which is what the summability uses; the formula for `e₀` on its own is not stated (it is
the part of `expo` without the coefficient of `xʲ`).

[formalises: v145 Theorem 141 (a)] -/
theorem theorem141_a (K' ℓ : ℕ) (W : LaurentPolynomial K⸨X⸩) :
    (∀ b ≤ 1, ∀ (e : ℕ → ℕ) (j : ℤ), expo ℓ b K' e j =
      -(2 * ∑ i ∈ range K', ((nN e i : ℤ) ^ 2 - nN e i + chiR ℓ i * nN e i) +
        ((nN e K' : ℤ) ^ 2 - 2 * nN e K') + (cN ℓ b e K' - j - nN e K') ^ 2 +
        (cN ℓ b e K' - j) + 2 * chiR ℓ K' * nN e K')) ∧
    (∀ b ≤ 1, ∀ (e : ℕ → ℕ) (j : ℤ), j ≤ cN ℓ b e K' → expo ℓ b K' e j ≤ 0) ∧
    (∀ b : ℕ, ∀ (e : ℕ → ℕ) (j : ℤ),
      Valued.v ((LaurentPolynomial.C (constH (K := K) ℓ b K' e) *
        nPoly (cN ℓ b e K') (nN e K')).coeff j) ≤
        if 0 ≤ j ∧ j ≤ cN ℓ b e K' then exp (expo ℓ b K' e j) else 0) ∧
    Summable (ruleBt (K := K) (K' := K') ℓ W) ∧ Summable (ruleAt (K := K) (K' := K') ℓ W) :=
  ⟨fun b hb e j ↦ expo_eq ℓ b K' hb e j, fun b hb e j hj ↦ expo_nonpos ℓ b K' hb e j hj,
    fun b e j ↦ v_coeff_hN_expo ℓ b K' e j, summable_ruleBt K' ℓ W, summable_ruleAt K' ℓ W⟩

/-! ## Theorem 141 (b): the sums `𝔑_{r,ρ}[w]` -/

lemma Qt_inv : (Qt : K⸨X⸩)⁻¹ = qi := by rw [Qt_eq, qi, zpow_ofNat]

/-- One monomial of `X̃_κ(r, ρ)` times the prefactor, given the bound of its exponent. -/
lemma v_mono (κ : ℕ) (D A t : ℤ)
    (h : ∀ a : ℤ, (κ : ℤ) + t = 2 * a → 0 ≤ a → a ≤ κ → -D + 2 * A + 2 * (a * (κ - a)) ≤ κ) :
    Valued.v ((sL : K⸨X⸩) ^ D * ((Qt : K⸨X⸩)⁻¹ ^ A * gbq (Qt : K⸨X⸩)⁻¹ κ t)) ≤ exp (κ : ℤ) := by
  rw [Qt_inv, gbq]
  split_ifs with hc
  · obtain ⟨hp, ht⟩ := hc
    rw [abs_le] at ht
    have ha : (κ : ℤ) + t = 2 * (((κ : ℤ) + t) / 2) := by omega
    have ha0 : 0 ≤ ((κ : ℤ) + t) / 2 := by omega
    have haκ : ((κ : ℤ) + t) / 2 ≤ κ := by omega
    have h1 : ((((κ : ℤ) + t) / 2).toNat : ℤ) = ((κ : ℤ) + t) / 2 := Int.toNat_of_nonneg ha0
    have h2 : (((κ : ℤ) + t) / 2).toNat ≤ κ := by omega
    rw [map_mul, map_mul, v_sL_zpow, v_qi_zpow]
    calc _ ≤ exp (-D) * (exp (2 * A) * exp (2 * (((((κ : ℤ) + t) / 2).toNat *
          (κ - (((κ : ℤ) + t) / 2).toNat) : ℕ) : ℤ))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (v_qChoose_qi _ _))
      _ = exp (-D + 2 * A + 2 * ((((κ : ℤ) + t) / 2) * (κ - ((κ : ℤ) + t) / 2))) := by
          rw [← exp_add, ← exp_add]; congr 1
          push_cast [Nat.cast_sub h2, h1]; ring
      _ ≤ _ := exp_le_exp.2 (h _ ha ha0 haκ)
  · rw [mul_zero, mul_zero, map_zero]; exact zero_le

/-- Lemma P119 (b) of v145 in the form used: `Q^{(κ² − 2κ − (ρ − r)²)/4}·X̃_κ(r, ρ)` has order at
least `−κ/2` in `Q`, for every `r` and `0 ≤ ρ ≤ k + 1`. -/
lemma v_sL_Xt (k κ : ℕ) (r ρ : ℤ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ k + 1) :
    Valued.v ((sL : K⸨X⸩) ^ (((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2) * Xt k κ r ρ) ≤
      exp (κ : ℤ) := by
  rw [Xt, mul_sum]
  refine Valuation.map_sum_le _ fun j _ ↦ ?_
  rw [mul_sub]
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hj1 : 0 ≤ j * (((k : ℤ) + 1) * j - ρ) := by
    rcases lt_trichotomy j 0 with h | rfl | h
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by nlinarith)
    · simp
    · exact mul_nonneg h.le (by nlinarith)
  have hj2 : 0 ≤ j * (((k : ℤ) + 1) * j + ρ) := by
    rcases lt_trichotomy j 0 with h | rfl | h
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by nlinarith)
    · simp
    · exact mul_nonneg h.le (by nlinarith)
  refine Valuation.map_sub_le _ (v_mono _ _ _ _ fun a ha _ _ ↦ ?_)
    (v_mono _ _ _ _ fun a ha _ _ ↦ ?_)
  · have hk : (κ : ℤ) = 2 * a - (ρ - r - 2 * (k + 1) * j) := by linarith
    rw [hk, show (2 * a - (ρ - r - 2 * (k + 1) * j)) ^ 2 - 2 * (2 * a - (ρ - r - 2 * (k + 1) * j)) -
      (ρ - r) ^ 2 = 2 * (2 * (a - ρ + r + (k + 1) * j) * (a + (k + 1) * j) -
        (2 * a - (ρ - r - 2 * (k + 1) * j))) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    nlinarith [hj1]
  · have hk : (κ : ℤ) = 2 * a - (-ρ - r - 2 * (k + 1) * j) := by linarith
    rw [hk, show (2 * a - (-ρ - r - 2 * (k + 1) * j)) ^ 2 -
      2 * (2 * a - (-ρ - r - 2 * (k + 1) * j)) - (ρ - r) ^ 2 =
      2 * (2 * (a + r + (k + 1) * j) * (a + ρ + (k + 1) * j) -
        (2 * a - (-ρ - r - 2 * (k + 1) * j))) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    nlinarith [hj2]

/-- `ord u_j ≥ −j` in `Q`, for every `j` (Lemma P119 (a)). -/
lemma v_uZ_le (j : ℤ) : Valued.v (uZ (K := K) j) ≤ exp (2 * j) := by
  rcases le_or_gt j 0 with h | h
  · obtain ⟨κ, rfl⟩ : ∃ κ : ℕ, j = -κ := ⟨(-j).toNat, by omega⟩
    exact (v_uZ_neg κ).trans (le_of_eq (by congr 1; ring))
  · exact (v_uZ_le_one j).trans (by rw [← exp_zero, exp_le_exp]; omega)

lemma v_Lam_le' {u : ℤ → K⸨X⸩} (F : LaurentPolynomial K⸨X⸩) {γ : ℤᵐ⁰}
    (hF : ∀ j, Valued.v (F.coeff j) * Valued.v (u (-j)) ≤ γ) : Valued.v (Lam u F) ≤ γ := by
  rw [Lam, LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Valuation.map_sum_le _ fun e _ ↦ ?_
  rw [smul_eq_mul, map_mul]
  exact hF e

lemma exists_v_coeff_le' (W : LaurentPolynomial K⸨X⸩) :
    ∃ δ : ℤ, ∀ e, Valued.v (W.coeff e) * exp (-(2 * e)) ≤ exp δ := by
  classical
  set f : ℤ → ℤᵐ⁰ := fun e ↦ Valued.v (W.coeff e) * exp (-(2 * e))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, W.coeff.support.sup f ≤ exp δ := by
    by_cases h : W.coeff.support.sup f = 0
    · exact ⟨0, h ▸ zero_le⟩
    · exact ⟨log _, (exp_log h).ge⟩
  refine ⟨δ, fun e ↦ ?_⟩
  by_cases he : e ∈ W.coeff.support
  · exact (Finset.le_sup (f := f) he).trans hδ
  · rw [Finsupp.notMem_support_iff.1 he, map_zero, zero_mul]; exact zero_le

/-- `Λ_u[w(x)·xᵏ] = Σ_i w_i u_{−κ−i}` has order at least `κ − const` in `Q`. -/
lemma v_Lam_T (W : LaurentPolynomial K⸨X⸩) {δ : ℤ}
    (hW : ∀ e, Valued.v (W.coeff e) * exp (-(2 * e)) ≤ exp δ) (κ : ℕ) :
    Valued.v (Lam uZ (W * LaurentPolynomial.T κ)) ≤ exp (δ - 2 * κ) := by
  refine v_Lam_le' _ fun j ↦ ?_
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  calc _ ≤ Valued.v (W.coeff (j + -(κ : ℤ))) * exp (-(2 * (j + -(κ : ℤ)))) *
        exp (-(2 * (κ : ℤ))) := by
        rw [mul_assoc, ← exp_add]
        exact mul_le_mul' le_rfl ((v_uZ_le _).trans (le_of_eq (by congr 1; ring)))
    _ ≤ exp δ * exp (-(2 * (κ : ℤ))) := mul_le_mul' (hW _) le_rfl
    _ = _ := by rw [← exp_add]; congr 1

/-- The term `κ` of `𝔑_{r,ρ}[w]`: the term of `𝔑_{r,ρ}` with `u_{−κ}` replaced by
`Λ_u[w(x)·xᵏ] = Σ_i w_i u_{−κ−i}` (v144): `𝔑_{r,ρ} = 𝔑_{r,ρ}[1]` (`frakT_eq_frakNwt`),
`𝔐_ρ[w] = 𝔑_{1,ρ}[w]` (`frakMt_eq_frakNwt`), and `𝔐³_ρ[w] = Q^{−(k+1)/2}𝔑_{k+1,ρ}[w]`
(Lemma P118 of v144). -/
noncomputable def frakNwt (k : ℕ) (r ρ : ℤ) (W : LaurentPolynomial K⸨X⸩) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ *
    Lam uZ (W * LaurentPolynomial.T κ) * 𝓛 (Pinv κ)

lemma frakT_eq_frakNwt (k : ℕ) (r ρ : ℤ) (κ : ℕ) :
    frakT (K := K) k r ρ κ = frakNwt k r ρ 1 κ := by
  rw [frakT, frakNwt, one_mul, ← one_mul (LaurentPolynomial.T (κ : ℤ)),
    ← map_one LaurentPolynomial.C, Lam_CT, one_mul, uZ_neg]

lemma frakMt_eq_frakNwt (k r : ℕ) (ρ : ℤ) (κ : ℕ) :
    frakMt (K := K) k r ρ κ =
      frakNwt k 1 ρ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) κ := rfl

/-- The order bound of Theorem 141 (b): the term `κ` of `𝔑_{r,ρ}[w]` has order at least
`κ/2 − const` in `Q` (`κ − 2·const` in `s`). -/
lemma v_frakNwt (k : ℕ) (r ρ : ℤ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ k + 1) (W : LaurentPolynomial K⸨X⸩)
    {δ : ℤ} (hW : ∀ e, Valued.v (W.coeff e) * exp (-(2 * e)) ≤ exp δ) (κ : ℕ) :
    Valued.v (frakNwt (K := K) k r ρ W κ) ≤ exp (-(κ : ℤ) + δ) := by
  rw [frakNwt, map_mul, map_mul]
  calc _ ≤ exp (κ : ℤ) * exp (δ - 2 * κ) * 1 :=
        mul_le_mul' (mul_le_mul' (v_sL_Xt k κ r ρ h0 h1) (v_Lam_T W hW κ)) (v_coe_le_one _)
    _ = _ := by rw [mul_one, ← exp_add]; congr 1; ring

lemma summable_frakNwt (k : ℕ) (r ρ : ℤ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ k + 1)
    (W : LaurentPolynomial K⸨X⸩) : Summable (frakNwt (K := K) k r ρ W) := by
  obtain ⟨δ, hδ⟩ := exists_v_coeff_le' W
  exact LaurentSeries.summable_of_valuation_le δ (v_frakNwt k r ρ h0 h1 W hδ)

/-- **Theorem 141 (b)** (v145): the term `κ` of `𝔑_{r,ρ}` has order at least `κ/2` in `Q`, and
the sums `𝔑_{r,ρ}`, `𝔐_ρ[w]` and `𝔑_{r,ρ}[w]` (so `𝔐³_ρ[w] = Q^{−(k+1)/2}𝔑_{k+1,ρ}[w]`)
converge, for every Laurent polynomial `w`.

Scope: in `K((s))`, `Q = s²`, over any field `K`; for every integer `r` and `0 ≤ ρ ≤ k + 1` (the
text has `1 ≤ r ≤ k + 1`, `1 ≤ ρ ≤ k`); the order of the term `κ` of `𝔑_{r,ρ}[w]` is bounded
below by `κ/2` minus a constant of `w` (`v_frakNwt`). `𝔐³_ρ[w]` is covered in the form
`Q^{−(k+1)/2}𝔑_{k+1,ρ}[w]` of Lemma P118 of v144; that lemma (the identification with the form
`frakM3` of Theorem 148, whose convergence is `summable_frakM3t` there) is not formalised.

[formalises: v145 Theorem 141 (b)] -/
theorem theorem141_b (k : ℕ) (r ρ : ℤ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ k + 1) :
    (∀ κ : ℕ, Valued.v (frakT (K := K) k r ρ κ) ≤ exp (-(κ : ℤ))) ∧
    Summable (frakT (K := K) k r ρ) ∧
    (∀ r' : ℕ, Summable (frakMt (K := K) k r' ρ)) ∧
    (∀ W : LaurentPolynomial K⸨X⸩, Summable (frakNwt (K := K) k r ρ W)) := by
  refine ⟨fun κ ↦ ?_, ?_, fun r' ↦ ?_, summable_frakNwt k r ρ h0 h1⟩
  · have hW : ∀ e, Valued.v ((1 : LaurentPolynomial K⸨X⸩).coeff e) * exp (-(2 * e)) ≤ exp 0 := by
      intro e
      rcases eq_or_ne e 0 with rfl | he
      · simp
      · rw [show (1 : LaurentPolynomial K⸨X⸩) = AddMonoidAlgebra.single 0 1 from rfl,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne he, map_zero, zero_mul]
        exact zero_le
    simpa [frakT_eq_frakNwt] using v_frakNwt k r ρ h0 h1 1 hW κ
  · simpa only [funext (frakT_eq_frakNwt (K := K) k r ρ)] using summable_frakNwt k r ρ h0 h1 1
  · have := summable_frakNwt (K := K) k 1 ρ h0 h1 (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r')
    exact this

end MockTheta.V152
