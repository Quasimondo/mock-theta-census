module

public import MockTheta.N77AK2Maass
public import MockTheta.BlrRadialBridge
public import MockTheta.N6V251B
public import QSeries.Analytic.FormalToAnalytic
import Mathlib.Tactic

/-!
# Cohen's `f` on `ℍ ∪ ℍ₋` as `q^{1/24}σ(q)` and `−q^{1/24}σ*(q⁻¹)`

`T(n)` (`N75.n75_q_T`) is defined from the coefficients of the formal series `σ(X)`, `σ*(X)` in
`ℚ⟦X⟧`. The formal series are coefficientwise sums of the polynomials
`(−1)^n X^{n+1}(X; X)_n` and `−2X^{n+1}(X²; X²)_n`, with the majorants `X^{n+1}∏_{j<n}(1 + X^{j+1})`
and `2X^{n+1}∏_{j<n}(1 + X^{2j+2})`, so `Σ_k [X^k]σ·Q^k = σ(Q)` and `Σ_k [X^k]σ*·Q^k = σ*(Q)` for
`‖Q‖ < 1` (`n77_ak3_hasSum_sigma`, `n77_ak3_hasSum_sigmaStar`, with `σ = n6_sigA`,
`σ* = n6_sigsA`). Hence `f(z) = e^{πiz/12}σ(e^{2πiz})` on `ℍ` and
`f(z) = −e^{πiz/12}σ*(e^{−2πiz})` on `ℍ₋` (`n77_ak3_f_upper`, `n77_ak3_f_lower`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology Complex
open scoped QTheory PowerSeries.DiscreteTopology Real

noncomputable section

namespace MockTheta.N77

open MockTheta.ZS MockTheta.BlrRadial MockTheta.N6 QSeries.Analytic

/-! ### The polynomial terms and their majorants -/

/-- The terms `(−1)^n X^{n+1}(X; X)_n` of `σ − 1`. -/
def n77_ak3_ps (n : ℕ) : Polynomial ℤ :=
  Polynomial.C ((-1) ^ n) * Polynomial.X ^ (n + 1) *
    ((Polynomial.X : Polynomial ℤ); Polynomial.X)_n

/-- The terms `−2X^{n+1}(X²; X²)_n` of `σ*`. -/
def n77_ak3_pt (n : ℕ) : Polynomial ℤ :=
  Polynomial.C (-2) * Polynomial.X ^ (n + 1) *
    ((Polynomial.X : Polynomial ℤ) ^ 2; Polynomial.X ^ 2)_n

/-- `∏_{j<n}(1 + X^{2j+2})`. -/
def n77_ak3_Pp2 (n : ℕ) : Polynomial ℤ := ∏ j ∈ range n, (1 + Polynomial.X ^ (2 * (j + 1)))

lemma n77_ak3_nonneg_Pp2 (n : ℕ) : bld_Nonneg (n77_ak3_Pp2 n) := by
  induction n with
  | zero => rw [n77_ak3_Pp2, prod_range_zero]; exact bld_Nonneg_one
  | succ n ih =>
    rw [n77_ak3_Pp2, prod_range_succ]
    exact ih.mul (bld_Nonneg_one.add (bld_Nonneg_X_pow _))

lemma n77_ak3_maj_poch2 (n : ℕ) :
    bld_Maj (((Polynomial.X : Polynomial ℤ) ^ 2; Polynomial.X ^ 2)_n) (n77_ak3_Pp2 n) := by
  induction n with
  | zero => rw [qPochhammer_zero, n77_ak3_Pp2, prod_range_zero]; exact bld_Nonneg_one.maj
  | succ n ih =>
    rw [qPochhammer_succ', n77_ak3_Pp2, prod_range_succ, ← pow_succ', ← pow_mul]
    exact ih.mul (bld_Maj_one_sub _) (n77_ak3_nonneg_Pp2 n)

lemma n77_ak3_maj_C_mul {c : ℤ} {p P : Polynomial ℤ} (h : bld_Maj p P) :
    bld_Maj (Polynomial.C c * p) (Polynomial.C |c| * P) := fun k ↦ by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg c)

lemma n77_ak3_maj_ps (n : ℕ) : bld_Maj (n77_ak3_ps n)
    (Polynomial.C 1 * Polynomial.X ^ (n + 1) * bld_Ppoch n) := by
  have h := n77_ak3_maj_C_mul (c := (-1) ^ n)
    (((bld_Nonneg_X_pow (n + 1)).maj).mul (bld_Maj_poch n) (bld_Nonneg_X_pow _))
  rw [abs_pow, abs_neg, abs_one, one_pow] at h
  unfold n77_ak3_ps; rw [mul_assoc, mul_assoc]; exact h

lemma n77_ak3_maj_pt (n : ℕ) : bld_Maj (n77_ak3_pt n)
    (Polynomial.C 2 * Polynomial.X ^ (n + 1) * n77_ak3_Pp2 n) := by
  have h := n77_ak3_maj_C_mul (c := -2)
    (((bld_Nonneg_X_pow (n + 1)).maj).mul (n77_ak3_maj_poch2 n) (bld_Nonneg_X_pow _))
  rw [show |(-2 : ℤ)| = 2 by norm_num] at h
  unfold n77_ak3_pt; rw [mul_assoc, mul_assoc]; exact h

lemma n77_ak3_coeff_zero_of_lt {c : ℤ} {n k : ℕ} (g : Polynomial ℤ) (hk : k < n + 1) :
    (Polynomial.C c * Polynomial.X ^ (n + 1) * g).coeff k = 0 := by
  rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (n + 1)),
    Polynomial.coeff_mul_X_pow', if_neg (by omega), mul_zero]

/-! ### The formal series as coefficientwise sums -/

lemma n77_ak3_ps_coe (n : ℕ) :
    (((n77_ak3_ps n).map (Int.castRingHom ℚ) : Polynomial ℚ) : ℚ⟦X⟧) =
      (-1) ^ n * X ^ (n + 1) * (X; X)_n := by
  change (Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))) (n77_ak3_ps n) = _
  simp only [n77_ak3_ps, map_mul, map_pow, map_qPochhammer]
  simp

lemma n77_ak3_pt_coe (n : ℕ) :
    (((n77_ak3_pt n).map (Int.castRingHom ℚ) : Polynomial ℚ) : ℚ⟦X⟧) =
      -2 * (X ^ (n + 1) * (X ^ 2; X ^ 2)_n) := by
  change (Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))) (n77_ak3_pt n) = _
  simp only [n77_ak3_pt, map_mul, map_pow, map_qPochhammer]
  simp only [mul_assoc]
  simp
  left
  first
  | exact map_ofNat Polynomial.coeToPowerSeries.ringHom 2
  | exact map_ofNat (PowerSeries.C (R := ℚ)) 2
  | norm_cast

lemma n77_ak3_coeff_tsum {f : ℕ → ℚ⟦X⟧} (hf : ∀ n, (X : ℚ⟦X⟧) ^ (n + 1) ∣ f n) (k : ℕ) :
    coeff k (∑' n, f n) = ∑ n ∈ range k, coeff k (f n) := by
  have hs : Summable f := summable_of_dvd fun n ↦ (pow_dvd_pow _ (Nat.le_succ n)).trans (hf n)
  have h1 := hs.hasSum.map (coeff k) (n77_ak2_continuous_coeff k)
  have h2 : HasSum (fun n ↦ coeff k (f n)) (∑ n ∈ range k, coeff k (f n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      obtain ⟨g, hg⟩ := hf n
      rw [hg, coeff_X_pow_mul', if_neg (by simp at hn; omega)]
  exact h1.unique h2

/-- `[X^k]σ = [k = 0] + Σ_{n<k}[X^k]p_n`. -/
lemma n77_ak3_coeff_sigmaQ (k : ℕ) :
    coeff k (sigmaQ (X : ℚ⟦X⟧)) =
      (if k = 0 then 1 else 0) + ∑ n ∈ range k, (((n77_ak3_ps n).coeff k : ℤ) : ℚ) := by
  rw [sigmaQ, map_add, coeff_one, n77_ak3_coeff_tsum (fun n ↦ ⟨(-1) ^ n * (X; X)_n, by ring⟩)]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← n77_ak3_ps_coe, Polynomial.coeff_coe, Polynomial.coeff_map]; simp

/-- `[X^k]σ* = Σ_{n<k}[X^k]p*_n`. -/
lemma n77_ak3_coeff_sigmaStar (k : ℕ) :
    coeff k (sigmaStar (X : ℚ⟦X⟧)) = ∑ n ∈ range k, (((n77_ak3_pt n).coeff k : ℤ) : ℚ) := by
  have e : sigmaStar (X : ℚ⟦X⟧) = ∑' n : ℕ, -2 * (X ^ (n + 1) * (X ^ 2; X ^ 2)_n) := by
    rw [sigmaStar, Summable.tsum_mul_left]
    exact summable_of_dvd fun n ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ n)) _
  rw [e, n77_ak3_coeff_tsum (fun n ↦ ⟨-2 * (X ^ 2; X ^ 2)_n, by ring⟩)]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← n77_ak3_pt_coe, Polynomial.coeff_coe, Polynomial.coeff_map]; simp

/-! ### Evaluation at `‖Q‖ < 1` -/

lemma n77_ak3_eval_ps (n : ℕ) (Q : ℂ) :
    ((n77_ak3_ps n).map (Int.castRingHom ℂ)).eval Q = (-1) ^ n * Q ^ (n + 1) * (Q; Q)_n := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  simp only [n77_ak3_ps, map_mul, map_pow, map_qPochhammer]
  simp [Polynomial.eval₂_pow, Polynomial.eval₂_neg]

lemma n77_ak3_eval_pt (n : ℕ) (Q : ℂ) :
    ((n77_ak3_pt n).map (Int.castRingHom ℂ)).eval Q = -2 * (Q ^ (n + 1) * (Q ^ 2; Q ^ 2)_n) := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  simp only [n77_ak3_pt, map_mul, map_pow, map_qPochhammer]
  simp; ring

lemma n77_ak3_eval_Pp2_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) :
    (n77_ak3_Pp2 n).eval₂ (Int.castRingHom ℝ) r ≤ Real.exp (1 / (1 - r)) := by
  rw [← Polynomial.coe_eval₂RingHom, n77_ak3_Pp2, map_prod]
  simp only [map_add, map_one, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  refine le_trans ?_ (bld_prod_le hr0 hr n)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  have := pow_le_pow_of_le_one hr0 hr.le (show j + 1 ≤ 2 * (j + 1) by omega)
  linarith

lemma n77_ak3_eval_Ppoch_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) :
    (bld_Ppoch n).eval₂ (Int.castRingHom ℝ) r ≤ Real.exp (1 / (1 - r)) := by
  rw [← Polynomial.coe_eval₂RingHom, bld_Ppoch, map_prod]
  simp only [map_add, map_one, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  exact bld_prod_le hr0 hr n

/-- A summable majorant family from an integer majorant `C c·X^{n+1}·P_n`, `P_n(r) ≤ E`. -/
lemma n77_ak3_summable {p P : ℕ → Polynomial ℤ} {c : ℤ} (hc : 0 ≤ c)
    (hm : ∀ n, bld_Maj (p n) (Polynomial.C c * Polynomial.X ^ (n + 1) * P n))
    (hP : ∀ n, bld_Nonneg (P n)) {Q : ℂ} (hQ : ‖Q‖ < 1)
    (hE : ∀ n, (P n).eval₂ (Int.castRingHom ℝ) ‖Q‖ ≤ Real.exp (1 / (1 - ‖Q‖))) :
    Summable fun x : ℕ × ℕ ↦ ‖((p x.1).map (Int.castRingHom ℂ)).coeff x.2‖ * ‖Q‖ ^ x.2 := by
  have hr0 : 0 ≤ ‖Q‖ := norm_nonneg _
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hev : ∀ n, ((Polynomial.C c * Polynomial.X ^ (n + 1) * P n).map
      (Int.castRingHom ℝ)).eval ‖Q‖ = c * ‖Q‖ ^ (n + 1) * (P n).eval₂ (Int.castRingHom ℝ) ‖Q‖ :=
    fun n ↦ by
      rw [Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      simp
  have hPn : ∀ n, 0 ≤ (P n).eval₂ (Int.castRingHom ℝ) ‖Q‖ := fun n ↦ by
    rw [Polynomial.eval₂_eq_sum_range]
    exact sum_nonneg fun k _ ↦ mul_nonneg (by simpa using hP n k) (pow_nonneg hr0 _)
  have hmaj : ∀ n k, ‖((p n).map (Int.castRingHom ℂ)).coeff k‖ ≤
      ((Polynomial.C c * Polynomial.X ^ (n + 1) * P n).map (Int.castRingHom ℝ)).coeff k := by
    intro n k
    rw [Polynomial.coeff_map, Polynomial.coeff_map, eq_intCast, eq_intCast, Complex.norm_intCast,
      ← Int.cast_abs]
    exact Int.cast_le.2 (hm n k)
  refine summable_norm_coeff_mul_pow_of_le hmaj ?_ le_rfl
  have hg := (summable_geometric_of_lt_one hr0 hQ).mul_left (c * Real.exp (1 / (1 - ‖Q‖)) * ‖Q‖)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hg
  · rw [hev]; have := hPn n; positivity
  · rw [hev]
    calc (c : ℝ) * ‖Q‖ ^ (n + 1) * (P n).eval₂ (Int.castRingHom ℝ) ‖Q‖
        ≤ c * ‖Q‖ ^ (n + 1) * Real.exp (1 / (1 - ‖Q‖)) := by gcongr; exact hE n
      _ = _ := by ring

/-- **`Σ_k [X^k]σ·Q^k = σ(Q)`** for `‖Q‖ < 1`. -/
theorem n77_ak3_hasSum_sigma {Q : ℂ} (hQ : ‖Q‖ < 1) :
    HasSum (fun k ↦ ((coeff k (sigmaQ (X : ℚ⟦X⟧)) : ℚ) : ℂ) * Q ^ k) (n6_sigA Q) := by
  set f : PowerSeries ℂ := PowerSeries.mk fun k ↦
    ∑ n ∈ range k, ((n77_ak3_ps n).map (Int.castRingHom ℂ)).coeff k
  have hf : ∀ k, HasSum (fun n ↦ ((n77_ak3_ps n).map (Int.castRingHom ℂ)).coeff k)
      (PowerSeries.coeff k f) := fun k ↦ by
    rw [PowerSeries.coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Polynomial.coeff_map, n77_ak3_ps, n77_ak3_coeff_zero_of_lt _ (by simp at hn; omega)]
      simp
  have hs := n77_ak3_summable (c := 1) zero_le_one n77_ak3_maj_ps bld_Nonneg_Ppoch hQ
    (fun n ↦ n77_ak3_eval_Ppoch_le (norm_nonneg _) hQ n)
  obtain ⟨h1, h2, -⟩ := hasSum_coeff_mul_pow hf hs
  simp_rw [n77_ak3_eval_ps] at h1 h2
  have h0 : HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * Q ^ k) 1 := by
    have := hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    refine this.congr_fun fun k ↦ ?_
    split_ifs with h <;> simp [h]
  rw [n6_sigA]
  refine (h0.add h1).congr_fun fun k ↦ ?_
  rw [n77_ak3_coeff_sigmaQ, PowerSeries.coeff_mk]
  simp only [Polynomial.coeff_map, eq_intCast]
  split_ifs <;> push_cast <;> ring

/-- **`Σ_k [X^k]σ*·Q^k = σ*(Q)`** for `‖Q‖ < 1`. -/
theorem n77_ak3_hasSum_sigmaStar {Q : ℂ} (hQ : ‖Q‖ < 1) :
    HasSum (fun k ↦ ((coeff k (sigmaStar (X : ℚ⟦X⟧)) : ℚ) : ℂ) * Q ^ k) (n6_sigsA Q) := by
  set f : PowerSeries ℂ := PowerSeries.mk fun k ↦
    ∑ n ∈ range k, ((n77_ak3_pt n).map (Int.castRingHom ℂ)).coeff k
  have hf : ∀ k, HasSum (fun n ↦ ((n77_ak3_pt n).map (Int.castRingHom ℂ)).coeff k)
      (PowerSeries.coeff k f) := fun k ↦ by
    rw [PowerSeries.coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Polynomial.coeff_map, n77_ak3_pt, n77_ak3_coeff_zero_of_lt _ (by simp at hn; omega)]
      simp
  have hs := n77_ak3_summable (c := 2) (by norm_num) n77_ak3_maj_pt n77_ak3_nonneg_Pp2 hQ
    (fun n ↦ n77_ak3_eval_Pp2_le (norm_nonneg _) hQ n)
  obtain ⟨h1, h2, -⟩ := hasSum_coeff_mul_pow hf hs
  simp_rw [n77_ak3_eval_pt] at h1 h2
  rw [n6_sigsA, ← tsum_mul_left, ← h2.tsum_eq]
  refine h1.congr_fun fun k ↦ ?_
  rw [n77_ak3_coeff_sigmaStar, PowerSeries.coeff_mk]
  push_cast
  simp only [Polynomial.coeff_map, eq_intCast]

/-! ### Cohen's `f` -/

lemma n77_ak3_T_pos (m : ℕ) :
    n77_ak2_T (24 * m + 1) = ((coeff m (sigmaQ (X : ℚ⟦X⟧)) : ℚ) : ℂ) := by
  rw [n77_ak2_T, N75.n75_q_T, if_pos (by omega), if_pos (by omega)]
  congr 3
  omega

lemma n77_ak3_T_neg {m : ℕ} (hm : 0 < m) :
    n77_ak2_T (1 - 24 * m) = ((coeff m (sigmaStar (X : ℚ⟦X⟧)) : ℚ) : ℂ) := by
  rw [n77_ak2_T, N75.n75_q_T, if_pos (by omega), if_neg (by omega)]
  congr 3
  omega

lemma n77_ak3_exp_pos (m : ℕ) (z : ℂ) :
    cexp (π * I * ((24 * m + 1 : ℤ) : ℂ) * z / 12) =
      cexp (π * I * z / 12) * cexp (2 * π * I * z) ^ m := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n77_ak3_exp_neg (m : ℕ) (z : ℂ) :
    cexp (π * I * ((1 - 24 * m : ℤ) : ℂ) * z / 12) =
      cexp (π * I * z / 12) * cexp (-(2 * π * I * z)) ^ m := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n77_ak3_norm_q {z : ℂ} (hz : 0 < z.im) : ‖cexp (2 * π * I * z)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  nlinarith [Real.pi_pos]

lemma n77_ak3_norm_qinv {z : ℂ} (hz : z.im < 0) : ‖cexp (-(2 * π * I * z))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  nlinarith [Real.pi_pos]

/-- **`f(z) = e^{πiz/12}σ(e^{2πiz})` on `ℍ`.** -/
theorem n77_ak3_f_upper {z : ℂ} (hz : 0 < z.im) :
    n77_ak2_f z = cexp (π * I * z / 12) * n6_sigA (cexp (2 * π * I * z)) := by
  rw [n77_ak2_f, if_pos hz]
  set g : ℤ → ℂ := fun n ↦ if 0 < n then n77_ak2_T n * cexp (π * I * n * z / 12) else 0
  have hinj : Function.Injective (fun m : ℕ ↦ (24 * m + 1 : ℤ)) := fun a b h ↦ by
    simp only at h; omega
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ ↦ (24 * m + 1 : ℤ)) := by
    intro n hn
    by_cases hpos : 0 < n
    swap
    · simp [g, hpos] at hn
    simp only [Function.mem_support, g, if_pos hpos] at hn
    have hT : N75.n75_q_T n ≠ 0 := fun h0 ↦ hn (by rw [n77_ak2_T, h0]; simp)
    have h24 : n % 24 = 1 := by
      by_contra h; exact hT (by rw [N75.n75_q_T, if_neg h])
    exact ⟨((n - 1) / 24).toNat, by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  have e : ∀ m : ℕ, g (24 * m + 1) = cexp (π * I * z / 12) *
      (((coeff m (sigmaQ (X : ℚ⟦X⟧)) : ℚ) : ℂ) * cexp (2 * π * I * z) ^ m) := fun m ↦ by
    simp only [g, if_pos (by omega : (0 : ℤ) < 24 * m + 1)]
    rw [n77_ak3_T_pos, show (((24 * m + 1 : ℤ)) : ℂ) = ((24 * m + 1 : ℤ) : ℂ) from rfl,
      n77_ak3_exp_pos]
    ring
  simp_rw [e]
  rw [tsum_mul_left, (n77_ak3_hasSum_sigma (n77_ak3_norm_q hz)).tsum_eq]

/-- **`f(z) = −e^{πiz/12}σ*(e^{−2πiz})` on `ℍ₋`.** -/
theorem n77_ak3_f_lower {z : ℂ} (hz : z.im < 0) :
    n77_ak2_f z = -(cexp (π * I * z / 12) * n6_sigsA (cexp (-(2 * π * I * z)))) := by
  rw [n77_ak2_f, if_neg (not_lt.2 hz.le)]
  congr 1
  set g : ℤ → ℂ := fun n ↦ if n < 0 then n77_ak2_T n * cexp (π * I * n * z / 12) else 0
  have hinj : Function.Injective (fun m : ℕ ↦ (1 - 24 * m : ℤ)) := fun a b h ↦ by
    simp only at h; omega
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ ↦ (1 - 24 * m : ℤ)) := by
    intro n hn
    by_cases hneg : n < 0
    swap
    · simp [g, hneg] at hn
    simp only [Function.mem_support, g, if_pos hneg] at hn
    have hT : N75.n75_q_T n ≠ 0 := fun h0 ↦ hn (by rw [n77_ak2_T, h0]; simp)
    have h24 : n % 24 = 1 := by
      by_contra h; exact hT (by rw [N75.n75_q_T, if_neg h])
    exact ⟨((1 - n) / 24).toNat, by simp only; omega⟩
  rw [← hinj.tsum_eq hsupp]
  have e : ∀ m : ℕ, g (1 - 24 * m) = cexp (π * I * z / 12) *
      (((coeff m (sigmaStar (X : ℚ⟦X⟧)) : ℚ) : ℂ) * cexp (-(2 * π * I * z)) ^ m) := fun m ↦ by
    simp only [g]
    split_ifs with h
    · rw [n77_ak3_T_neg (by omega), n77_ak3_exp_neg]; ring
    · have hm : m = 0 := by omega
      subst hm
      rw [n77_ak3_coeff_sigmaStar]; simp
  simp_rw [e]
  rw [tsum_mul_left, (n77_ak3_hasSum_sigmaStar (n77_ak3_norm_qinv hz)).tsum_eq]

end MockTheta.N77
