module

public import MockTheta.N76ALao
public import MockTheta.N76ASym
import Mathlib.Tactic

/-!
# v248 Theorem 271 (3): the printed values of `β₂` and `β₃`, and Theorem 271

Notation of `N68ERat`, `N76ASym`: `W = e^{2πi/3}`, `u = W/(1 + W)` (`= e^{iπ/3}`, a root of
`u² − u + 1`), `c_k = c_k^{int}(W; 0) = n63_g_cint N (Log W) k` (independent of `N > k`),
`β_k = n68_d_beta N k` (`β(t) = e^{−t/24}Σ_k c_k t^k`). By `n68_e_cint_eq`, `c_k` is Lemma P337's
`c_k` with `A₂ = −(1 + u)`, `A_j = −P_{j−2}(u)/j!` and `B_{m,l} = (X(1 − X)d/dX)^l A_{4,m}(u)/l!`;
with the explicit Eulerian polynomials `P₂, …, P₆`, the amplitude polynomials
`A_{4,1} = X/24`, `A_{4,2} = X²/1152`, `A_{4,3} = X³/82944 − 7P₂/5760` and the formulas
`n76_a_lao2`, `n76_a_lao3` this is a computation in `ℚ(u) = ℚ(√−3)`.

* `n76_a_cint23`: `c₂ = −277/7776 + 13u/324`, `c₃ = −299759/12597120 − 60383u/3149280`;
* `n76_a_beta23`: `β₂ = −565/31104 + 25i√3/1296`, `β₃ = −24391/746496 − 262187i√3/25194240`;
* `n76_a_t271_three_full` (tagged): v248 Theorem 271 (3);
* `n76_a_t271` (tagged): v248 Theorem 271.
-/

@[expose] public section

open Complex Polynomial QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N76

open MockTheta.N51 MockTheta.N63 MockTheta.N68

lemma n76_a_P2 : eul_P 2 = X - 3 * X ^ 2 + 2 * X ^ 3 := by
  rw [eul_P_succ, eul_P_one]; simp [derivative_mul]; ring

lemma n76_a_P3 : eul_P 3 = X - 7 * X ^ 2 + 12 * X ^ 3 - 6 * X ^ 4 := by
  rw [eul_P_succ, n76_a_P2]; simp [derivative_mul]; ring

lemma n76_a_P4 : eul_P 4 = X - 15 * X ^ 2 + 50 * X ^ 3 - 60 * X ^ 4 + 24 * X ^ 5 := by
  rw [eul_P_succ, n76_a_P3]; simp [derivative_mul]; ring

lemma n76_a_P5 :
    eul_P 5 = X - 31 * X ^ 2 + 180 * X ^ 3 - 390 * X ^ 4 + 360 * X ^ 5 - 120 * X ^ 6 := by
  rw [eul_P_succ, n76_a_P4]; simp [derivative_mul]; ring

lemma n76_a_P6 : eul_P 6 =
    X - 63 * X ^ 2 + 602 * X ^ 3 - 2100 * X ^ 4 + 3360 * X ^ 5 - 2520 * X ^ 6 + 720 * X ^ 7 := by
  rw [eul_P_succ, n76_a_P5]; simp [derivative_mul]; ring

/-- The amplitude polynomials as sums of `lao_wsum`. -/
lemma n76_a_ampP_eq (N m : ℕ) :
    n68_e_ampP N m = ∑ p ∈ Finset.range N,
      lao_wsum N p (fun j ↦ 2 * j + 1) n68_e_cP m * C ((p ! : ℚ)⁻¹) := by
  unfold n68_e_ampP lao_wsum
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [show n63_g_deg g = ∑ i, (2 * (g i : ℕ) + 1) from rfl]
  split_ifs <;> simp

lemma n76_a_bq1 : n68_e_bq 1 = -(1 / 24) := by
  have h := n68_e_bq_eq 1
  rw [n63_b_coef_one] at h
  have h2 : ((n68_e_bq 1 : ℚ) : ℂ) = ((-(1 / 24) : ℚ) : ℂ) := by rw [← h]; push_cast; ring
  exact_mod_cast h2

lemma n76_a_bq2 : n68_e_bq 2 = 7 / 5760 := by
  simp [n68_e_bq, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one,
    bernoulli'_three, bernoulli'_four, Nat.factorial, Nat.choose]
  norm_num

lemma n76_a_amp0 : n68_e_ampP 4 0 = 1 := by
  rw [n76_a_ampP_eq]
  simp [lao_wsum_succ, lao_wsum_zero, Finset.sum_range_succ]

lemma n76_a_amp1 : n68_e_ampP 4 1 = C (1 / 24) * X := by
  rw [n76_a_ampP_eq]
  simp [lao_wsum_succ, lao_wsum_zero, Finset.sum_range_succ, n68_e_cP, n76_a_bq1, eul_P_zero]

lemma n76_a_amp2 : n68_e_ampP 4 2 = C (1 / 1152) * X ^ 2 := by
  rw [n76_a_ampP_eq]
  simp [lao_wsum_succ, lao_wsum_zero, Finset.sum_range_succ, n68_e_cP, n76_a_bq1, eul_P_zero]
  apply Polynomial.funext; intro r; simp; ring

lemma n76_a_amp3 :
    n68_e_ampP 4 3 = C (1 / 82944) * X ^ 3 - C (7 / 5760) * (eul_P 2).map (algebraMap ℤ ℚ) := by
  rw [n76_a_ampP_eq]
  simp [lao_wsum_succ, lao_wsum_zero, Finset.sum_range_succ, n68_e_cP, n76_a_bq1, n76_a_bq2,
    eul_P_zero]
  apply Polynomial.funext; intro r; simp [Nat.factorial]; ring

lemma n76_a_op_C (a : ℚ) (Q : ℚ[X]) (l : ℕ) : eul_op^[l] (C a * Q) = C a * eul_op^[l] Q := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [eul_op]; ring

lemma n76_a_op_map (Q : ℤ[X]) (l : ℕ) :
    eul_op^[l] (Q.map (algebraMap ℤ ℚ)) = (eul_op^[l] Q).map (algebraMap ℤ ℚ) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [eul_op, derivative_map]

lemma n76_a_op_one (l : ℕ) : eul_op^[l + 1] (1 : ℚ[X]) = 0 := by
  induction l with
  | zero => simp [eul_op]
  | succ l ih => rw [Function.iterate_succ_apply', ih]; simp [eul_op]

lemma n76_a_opX2 : eul_op (X ^ 2 : ℚ[X]) = 2 * X ^ 2 - 2 * X ^ 3 := by
  simp [eul_op]; ring

lemma n76_a_opX2b : eul_op (2 * X ^ 2 - 2 * X ^ 3 : ℚ[X]) = 4 * X ^ 2 - 10 * X ^ 3 + 6 * X ^ 4 := by
  simp [eul_op, derivative_mul, map_ofNat]; ring

/-- `W = e^{2πi/3}` and `u = W/(1 + W) = ½ + (√3/2)i`. -/
lemma n76_a_u_eq : cexp (2 * π * I / 3) / (1 + cexp (2 * π * I / 3)) =
    1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : 1 + cexp (2 * π * I / 3) ≠ 0 := n68_e_one_add_ne n68_d_W0_hyp.1
  rw [div_eq_iff h1, n51_gm_half_W_eq]
  push_cast
  ring_nf
  rw [I_sq, h3]
  ring

/-- **`c₂` and `c₃` at `W = e^{2πi/3}`** (`N = 4`), in terms of `u = W/(1 + W)`. -/
lemma n76_a_cint23 :
    n63_g_cint 4 (Complex.log (cexp (2 * π * I / 3))) 2 =
      -277 / 7776 + 13 / 324 * (cexp (2 * π * I / 3) / (1 + cexp (2 * π * I / 3))) ∧
    n63_g_cint 4 (Complex.log (cexp (2 * π * I / 3))) 3 =
      -299759 / 12597120 -
        60383 / 3149280 * (cexp (2 * π * I / 3) / (1 + cexp (2 * π * I / 3))) := by
  obtain ⟨hW0, -⟩ := n68_d_W0_hyp
  rw [n68_e_cint_eq 4 hW0, n68_e_cint_eq 4 hW0]
  set u := cexp (2 * π * I / 3) / (1 + cexp (2 * π * I / 3)) with hudef
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu : u ^ 2 - u + 1 = 0 := by
    rw [hudef, n76_a_u_eq]; push_cast; ring_nf; rw [I_sq, h3]; ring
  have h1u : -(1 + u) ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  clear_value u
  set Av : ℕ → ℂ := fun j ↦ -aeval u (eul_P (j - 2)) / (j ! : ℂ) with hAv
  set Bv : ℕ → ℕ → ℂ := fun m l ↦ aeval u (eul_op^[l] (n68_e_ampP 4 m)) / (l ! : ℂ) with hBv
  rw [n76_a_lao2, n76_a_lao3]
  have hal : -1 / -(1 + u) = (2 - u) / 3 := by
    rw [div_eq_div_iff h1u (by norm_num)]; linear_combination (-1) * hu
  have hB1 : ∀ l, Bv 1 l = 1 / 24 * aeval u (eul_P l) / (l ! : ℂ) := fun l ↦ by
    simp only [hBv, n76_a_amp1, n76_a_op_C]
    rw [show (X : ℚ[X]) = (eul_P 0).map (algebraMap ℤ ℚ) by simp [eul_P_zero], n76_a_op_map,
      eul_op_iterate_P, zero_add, map_mul, aeval_C, aeval_map_algebraMap, eq_ratCast]
    push_cast; ring
  have hB2 : ∀ l, Bv 2 l = 1 / 1152 * aeval u (eul_op^[l] (X ^ 2 : ℚ[X])) / (l ! : ℂ) :=
    fun l ↦ by
      simp only [hBv, n76_a_amp2, n76_a_op_C, map_mul, aeval_C, eq_ratCast]; push_cast; ring
  have hz : ∀ l, Bv 0 (l + 1) = 0 := fun l ↦ by
    simp only [hBv, n76_a_amp0, n76_a_op_one, map_zero, zero_div]
  have hPv0 : aeval u (eul_P 0) = u := by
    simp [eul_P_zero]
  have hPv1 : aeval u (eul_P 1) = u - u ^ 2 := by
    simp [eul_P_one]; ring
  have hPv2 : aeval u (eul_P 2) = u - 3 * u ^ 2 + 2 * u ^ 3 := by
    simp [n76_a_P2, map_ofNat]
  have hPv3 : aeval u (eul_P 3) = u - 7 * u ^ 2 + 12 * u ^ 3 - 6 * u ^ 4 := by
    simp [n76_a_P3, map_ofNat]
  have hPv4 : aeval u (eul_P 4) = u - 15 * u ^ 2 + 50 * u ^ 3 - 60 * u ^ 4 + 24 * u ^ 5 := by
    simp [n76_a_P4, map_ofNat]
  have hPv5 : aeval u (eul_P 5) =
      u - 31 * u ^ 2 + 180 * u ^ 3 - 390 * u ^ 4 + 360 * u ^ 5 - 120 * u ^ 6 := by
    simp [n76_a_P5, map_ofNat]
  have hPv6 : aeval u (eul_P 6) = u - 63 * u ^ 2 + 602 * u ^ 3 - 2100 * u ^ 4 + 3360 * u ^ 5 -
      2520 * u ^ 6 + 720 * u ^ 7 := by
    simp [n76_a_P6, map_ofNat]
  have hA3 : Av 3 = (-1/6 + 0 * u) := by
    simp only [hAv, Nat.reduceSub]
    rw [hPv1, show ((((3 : ℕ) ! : ℕ) : ℂ)) = 6 by norm_num [Nat.factorial]]
    linear_combination (1/6) * hu
  have hA4 : Av 4 = (-1/24 + 1/12 * u) := by
    simp only [hAv, Nat.reduceSub]
    rw [hPv2, show ((((4 : ℕ) ! : ℕ) : ℂ)) = 24 by norm_num [Nat.factorial]]
    linear_combination (1/24 - u/12) * hu
  have hA5 : Av 5 = (1/24 + 0 * u) := by
    simp only [hAv, Nat.reduceSub]
    rw [hPv3, show ((((5 : ℕ) ! : ℕ) : ℂ)) = 120 by norm_num [Nat.factorial]]
    linear_combination (u^2/20 - u/20 - 1/24) * hu
  have hA6 : Av 6 = (11/720 + -11/360 * u) := by
    simp only [hAv, Nat.reduceSub]
    rw [hPv4, show ((((6 : ℕ) ! : ℕ) : ℂ)) = 720 by norm_num [Nat.factorial]]
    linear_combination (-u^3/30 + u^2/20 + u/72 - 11/720) * hu
  have hA7 : Av 7 = (-13/720 + 0 * u) := by
    simp only [hAv, Nat.reduceSub]
    rw [hPv5, show ((((7 : ℕ) ! : ℕ) : ℂ)) = 5040 by norm_num [Nat.factorial]]
    linear_combination (u^4/42 - u^3/21 + u^2/168 + u/56 + 13/720) * hu
  have hA8 : Av 8 = (-43/5760 + 43/2880 * u) := by
    simp only [hAv, Nat.reduceSub]
    rw [hPv6, show ((((8 : ℕ) ! : ℕ) : ℂ)) = 40320 by norm_num [Nat.factorial]]
    linear_combination (-u^5/56 + 5*u^4/112 - u^3/48 - 3*u^2/224 - 151*u/20160 + 43/5760) * hu
  have hB00 : Bv 0 0 = 1 := by
    simp only [hBv, n76_a_amp0, Function.iterate_zero_apply, map_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
  have hB01 : Bv 0 1 = 0 := hz 0
  have hB02 : Bv 0 2 = 0 := hz 1
  have hB03 : Bv 0 3 = 0 := hz 2
  have hB04 : Bv 0 4 = 0 := hz 3
  have hB05 : Bv 0 5 = 0 := hz 4
  have hB06 : Bv 0 6 = 0 := hz 5
  have hB10 : Bv 1 0 = (0 + 1/24 * u) := by
    rw [hB1, hPv0, show (((0 : ℕ) ! : ℕ) : ℂ) = 1 by norm_num [Nat.factorial]]
    linear_combination (0) * hu
  have hB11 : Bv 1 1 = (1/24 + 0 * u) := by
    rw [hB1, hPv1, show (((1 : ℕ) ! : ℕ) : ℂ) = 1 by norm_num [Nat.factorial]]
    linear_combination (-1/24) * hu
  have hB12 : Bv 1 2 = (1/48 + -1/24 * u) := by
    rw [hB1, hPv2, show (((2 : ℕ) ! : ℕ) : ℂ) = 2 by norm_num [Nat.factorial]]
    linear_combination (u/24 - 1/48) * hu
  have hB13 : Bv 1 3 = (-5/144 + 0 * u) := by
    rw [hB1, hPv3, show (((3 : ℕ) ! : ℕ) : ℂ) = 6 by norm_num [Nat.factorial]]
    linear_combination (-u^2/24 + u/24 + 5/144) * hu
  have hB14 : Bv 1 4 = (-11/576 + 11/288 * u) := by
    rw [hB1, hPv4, show (((4 : ℕ) ! : ℕ) : ℂ) = 24 by norm_num [Nat.factorial]]
    linear_combination (u^3/24 - u^2/16 - 5*u/288 + 11/576) * hu
  have hit : ∀ Q : ℚ[X], eul_op^[1] Q = eul_op Q ∧ eul_op^[2] Q = eul_op (eul_op Q) :=
    fun Q ↦ ⟨rfl, rfl⟩
  have hB20 : Bv 2 0 = (-1/1152 + 1/1152 * u) := by
    rw [hB2 0, show (((0 : ℕ) ! : ℕ) : ℂ) = 1 by norm_num [Nat.factorial]]
    simp only [Function.iterate_zero_apply, map_pow, aeval_X]
    linear_combination (1/1152) * hu
  have hB21 : Bv 2 1 = (0 + 1/576 * u) := by
    rw [hB2 1, show (((1 : ℕ) ! : ℕ) : ℂ) = 1 by norm_num [Nat.factorial]]
    simp only [hit, n76_a_opX2, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination (-u/576) * hu
  have hB22 : Bv 2 2 = (1/384 + -1/1152 * u) := by
    rw [hB2 2, show (((2 : ℕ) ! : ℕ) : ℂ) = 2 by norm_num [Nat.factorial]]
    simp only [hit, n76_a_opX2, n76_a_opX2b, map_sub, map_add, map_mul, map_pow, aeval_X,
      map_ofNat]
    linear_combination (u^2/384 - u/576 - 1/384) * hu
  have hB30 : Bv 3 0 = (-509/414720 + 7/2880 * u) := by
    simp only [hBv, Function.iterate_zero_apply, n76_a_amp3, Nat.factorial_zero, Nat.cast_one,
      div_one, map_sub, map_mul, aeval_C, aeval_X, map_pow, aeval_map_algebraMap, eq_ratCast, hPv2]
    push_cast
    linear_combination (509/414720 - 1003*u/414720) * hu
  rw [hA3, hA4, hA5, hA6, hA7, hA8, hB00, hB01, hB02, hB03, hB04, hB05, hB06, hB10, hB11, hB12,
    hB13, hB14, hB20, hB21, hB22, hB30, hal]
  constructor
  -- c2 = (-277/7776 + 13/324 * u)
  · linear_combination
      (385*u^4/839808 + 1435*u^3/839808 - 5549*u^2/279936 + 11035*u/209952 - 51581/839808) * hu
  -- c3 = (-299759/12597120 + -60383/3149280 * u)
  · linear_combination (-1353275*u^7/1632586752 + 5135515*u^6/408146688 - 14806561*u^5/181398528 +
      248527531*u^4/816293376 - 18460789*u^3/25509168 + 202486757*u^2/181398528 -
      1718679707*u/1632586752 + 805491505/1632586752) * hu

/-- `β_k = n68_d_beta N k` does not depend on `N > k`. -/
lemma n76_a_beta_indep {N N' k : ℕ} (hk : k < N) (hk' : k < N') :
    n68_d_beta N k = n68_d_beta N' k := by
  obtain ⟨hW0, hW2⟩ := n68_d_W0_hyp
  unfold n68_d_beta
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(n68_c_indep (N := N) (N' := N') (k := k - i) (by omega) (by omega) hW0 hW2).1]

/-- **The printed values** `β₂ = −565/31104 + 25i√3/1296`,
`β₃ = −24391/746496 − 262187i√3/25194240`. -/
lemma n76_a_beta23 {N : ℕ} :
    (3 ≤ N → n68_d_beta N 2 = -565 / 31104 + ((25 * Real.sqrt 3 / 1296 : ℝ) : ℂ) * I) ∧
    (4 ≤ N →
      n68_d_beta N 3 = -24391 / 746496 - ((262187 * Real.sqrt 3 / 25194240 : ℝ) : ℂ) * I) := by
  obtain ⟨c2, c3⟩ := n76_a_cint23
  rw [n76_a_u_eq] at c2 c3
  have hc0 := n63_g_cint_zero (N := 4) (by norm_num) (Complex.log (cexp (2 * π * I / 3)))
  have hb1 := (n76_a_beta01 (N := 4) (by norm_num)).2
  have hc1 : n63_g_cint 4 (Complex.log (cexp (2 * π * I / 3))) 1 =
      1 / 12 + ((Real.sqrt 3 / 54 : ℝ) : ℂ) * I := by
    rw [n68_d_beta, Finset.sum_range_succ, Finset.sum_range_one] at hb1
    simp only [Nat.sub_zero, Nat.sub_self, hc0, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, pow_one, Nat.factorial_one, mul_one] at hb1
    linear_combination hb1
  constructor
  · intro hN
    rw [n76_a_beta_indep (N' := 4) (by omega) (by norm_num), n68_d_beta]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, c2, hc1, hc0]
    norm_num [Nat.factorial]
    ring
  · intro hN
    rw [n76_a_beta_indep (N' := 4) (by omega) (by norm_num), n68_d_beta]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, c3, c2, hc1, hc0]
    norm_num [Nat.factorial]
    ring

/-- **v248 Theorem 271 (3)**, with the printed coefficients. The series
`β(t) = e^{−t/24}Σ_k c_k^{int}(e^{2πi/3}; 0)t^k` has coefficients `β_k = n68_d_beta N k`,
independent of `N > k`, with `β₀ = 1`, `β₁ = 1/24 + i√3/54`, `β₂ = −565/31104 + 25i√3/1296`,
`β₃ = −24391/746496 − 262187i√3/25194240`, and for every `N ≥ 1` the expansions of
`𝓑₄, 𝓑₃` (`0 < arg x ≤ 11°`) and `𝓑₂, 𝓑₁` (`0 < arg x ≤ 60°`) with coefficients `β_k`,
`(−1)^k conj(β_k)`, `conj(β_k)`, `(−1)^kβ_k` of `n76_a_t271_three` hold.

Scope: as in `n76_a_t271_three`: `𝓑_j = n24_B_j` are defined for `Im x > 0`, so the sectors are
`0 < arg x` instead of the text's `0 ≤ arg x`; `O(|t|^N)` is written `C·|x|^N` relative to the
prefactor. The values of `β₂`, `β₃` are computed in `ℚ(√−3)` from Lemma P337's `c₂`, `c₃`
(`n76_a_cint23`).
[formalises: v248 Theorem 271 (3)] -/
theorem n76_a_t271_three_full {N : ℕ} (hN : 1 ≤ N) :
    type_of% (n76_a_t271_three hN) ∧
    (∀ N' k : ℕ, k < N → k < N' → n68_d_beta N k = n68_d_beta N' k) ∧
    (3 ≤ N → n68_d_beta N 2 = -565 / 31104 + ((25 * Real.sqrt 3 / 1296 : ℝ) : ℂ) * I) ∧
    (4 ≤ N →
      n68_d_beta N 3 = -24391 / 746496 - ((262187 * Real.sqrt 3 / 25194240 : ℝ) : ℂ) * I) :=
  ⟨n76_a_t271_three hN, fun _ _ hk hk' ↦ n76_a_beta_indep hk hk', n76_a_beta23.1,
    n76_a_beta23.2⟩

/-- **v248 Theorem 271**: parts (1) (`n68_t271_one`), (2) (`n63_g_thm271_two`) and (3)
(`n76_a_t271_three_full`).

Scope: as in the parts: (1) for `I = n29_FI δ` (`0 < δ < π/3`) on the sectors `0 ≤ arg x` of the
text, constants not locally uniform in `a`; (2) for `W ∉ (−∞, 0]`, `W ≠ −½`, `N ≥ 2`; (3) for
`𝓑_j` on `0 < arg x` (they are defined for `Im x > 0` only).
[formalises: v248 Theorem 271] -/
theorem n76_a_t271 {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) {N : ℕ} (hN : 1 ≤ N) :
    type_of% (n68_t271_one ha0 ha1 hδ hδ2 hN) ∧
    (∀ (h2 : 2 ≤ N) (W : ℂ) (hW0 : 0 < W.re ∨ W.im ≠ 0) (hW2 : 2 * W + 1 ≠ 0),
      type_of% (n63_g_thm271_two h2 hW0 hW2)) ∧
    type_of% (n76_a_t271_three_full hN) :=
  ⟨n68_t271_one ha0 ha1 hδ hδ2 hN, fun h2 _ hW0 hW2 ↦ n63_g_thm271_two h2 hW0 hW2,
    n76_a_t271_three_full hN⟩

end MockTheta.N76
