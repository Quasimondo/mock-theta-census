module

public import MockTheta.BlrRadialSingle
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic

/-!
# BLR `k = 1` paper, radial limits: formal `G₁(1)`, `G₃(1)` and their analytic values

The formal series `G₁(1; X) = Σ_n (X)_n X^{n+1} h_n(X)` and `G₃(1; X) = Σ_n (X)_n X^{n+1}
h_{n+1}(X)` in `ℤ⟦X⟧` (sums of polynomials, coefficientwise; `ℤ` discrete) have coefficients
`c_k` with `Σ_k c_k Q^k = G₁(1; Q)`, resp. `G₃(1; Q)`, absolutely convergent for `‖Q‖ < 1`.
The absolute convergence of the double family `(n, k) ↦ |[Q^k] p_n| ‖Q‖^k` comes from the
coefficient majorant `p_n ≼ ∏_{j<n} (1 + X^{j+1}) · X^{n+1} · h_{n+c}(X)`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset
open scoped QTheory PowerSeries.WithPiTopology
open MockTheta.BlrRoots

/-! ### Coefficient majorants in `ℤ[X]` -/

/-- `p ≼ P`: `|[X^k] p| ≤ [X^k] P` for every `k`. -/
def bld_Maj (p P : Polynomial ℤ) : Prop := ∀ k, |p.coeff k| ≤ P.coeff k

/-- `P` has nonnegative coefficients. -/
def bld_Nonneg (P : Polynomial ℤ) : Prop := ∀ k, 0 ≤ P.coeff k

lemma bld_Nonneg.mul {P P' : Polynomial ℤ} (h : bld_Nonneg P) (h' : bld_Nonneg P') :
    bld_Nonneg (P * P') := fun k ↦ by
  rw [Polynomial.coeff_mul]; exact sum_nonneg fun x _ ↦ mul_nonneg (h _) (h' _)

lemma bld_Nonneg.add {P P' : Polynomial ℤ} (h : bld_Nonneg P) (h' : bld_Nonneg P') :
    bld_Nonneg (P + P') := fun k ↦ by rw [Polynomial.coeff_add]; exact add_nonneg (h k) (h' k)

lemma bld_Nonneg.maj {P : Polynomial ℤ} (h : bld_Nonneg P) : bld_Maj P P := fun k ↦ by
  rw [abs_of_nonneg (h k)]

lemma bld_Maj.mul {p q P P' : Polynomial ℤ} (h : bld_Maj p P) (h' : bld_Maj q P')
    (hP : bld_Nonneg P) : bld_Maj (p * q) (P * P') := fun k ↦ by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (h _) (h' _) (abs_nonneg _) (hP _)

lemma bld_Nonneg_X_pow (n : ℕ) : bld_Nonneg (Polynomial.X ^ n : Polynomial ℤ) := fun k ↦ by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

lemma bld_Nonneg_one : bld_Nonneg (1 : Polynomial ℤ) := fun k ↦ by
  rw [Polynomial.coeff_one]; split_ifs <;> norm_num

lemma bld_Nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, bld_Nonneg (f i)) : bld_Nonneg (∑ i ∈ s, f i) := fun k ↦ by
  rw [Polynomial.finsetSum_coeff]; exact sum_nonneg fun i hi ↦ h i hi k

lemma bld_Nonneg_qChoose (n i : ℕ) :
    bld_Nonneg (qChoose (Polynomial.X : Polynomial ℤ) n i) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rw [qChoose_zero]; exact bld_Nonneg_one
    | succ i => rw [qChoose_zero_succ]; intro k; simp
  | succ n ih =>
    cases i with
    | zero => rw [qChoose_zero]; exact bld_Nonneg_one
    | succ i =>
      rw [qChoose_succ_succ]
      exact (ih i).add ((bld_Nonneg_X_pow _).mul (ih (i + 1)))

lemma bld_Maj_one_sub (j : ℕ) :
    bld_Maj (1 - Polynomial.X ^ j : Polynomial ℤ) (1 + Polynomial.X ^ j) := fun k ↦ by
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

/-- `∏_{j<n} (1 + X^{j+1})`. -/
noncomputable def bld_Ppoch (n : ℕ) : Polynomial ℤ := ∏ j ∈ range n, (1 + Polynomial.X ^ (j + 1))

lemma bld_Nonneg_Ppoch (n : ℕ) : bld_Nonneg (bld_Ppoch n) := by
  induction n with
  | zero => rw [bld_Ppoch, prod_range_zero]; exact bld_Nonneg_one
  | succ n ih =>
    rw [bld_Ppoch, prod_range_succ]
    exact ih.mul (bld_Nonneg_one.add (bld_Nonneg_X_pow _))

lemma bld_Maj_poch (n : ℕ) :
    bld_Maj (((Polynomial.X : Polynomial ℤ); Polynomial.X)_n) (bld_Ppoch n) := by
  induction n with
  | zero => rw [qPochhammer_zero, bld_Ppoch, prod_range_zero]; exact bld_Nonneg_one.maj
  | succ n ih =>
    rw [qPochhammer_succ', bld_Ppoch, prod_range_succ, ← pow_succ']
    exact ih.mul (bld_Maj_one_sub _) (bld_Nonneg_Ppoch n)

/-- The polynomial terms `p_n = (X)_n X^{n+1} h_{n+c}(X)` of `G₁(1)` (`c = 0`), `G₃(1)`
(`c = 1`). -/
noncomputable def bld_p (c n : ℕ) : Polynomial ℤ :=
  ((Polynomial.X : Polynomial ℤ); Polynomial.X)_n * Polynomial.X ^ (n + 1) *
    blc_h Polynomial.X (n + c)

/-- The majorant `∏_{j<n} (1 + X^{j+1}) · X^{n+1} · h_{n+c}(X)`. -/
noncomputable def bld_P (c n : ℕ) : Polynomial ℤ :=
  bld_Ppoch n * Polynomial.X ^ (n + 1) * blc_h Polynomial.X (n + c)

lemma bld_Nonneg_h (N : ℕ) : bld_Nonneg (blc_h (Polynomial.X : Polynomial ℤ) N) := by
  rw [blc_h, blc_H]
  exact bld_Nonneg_sum _ _ fun i _ ↦ by rw [one_pow, mul_one]; exact bld_Nonneg_qChoose N i

lemma bld_Nonneg_P (c n : ℕ) : bld_Nonneg (bld_P c n) :=
  ((bld_Nonneg_Ppoch n).mul (bld_Nonneg_X_pow _)).mul (bld_Nonneg_h _)

lemma bld_Maj_p (c n : ℕ) : bld_Maj (bld_p c n) (bld_P c n) :=
  ((bld_Maj_poch n).mul (bld_Nonneg_X_pow _).maj (bld_Nonneg_Ppoch n)).mul (bld_Nonneg_h _).maj
    ((bld_Nonneg_Ppoch n).mul (bld_Nonneg_X_pow _))

lemma bld_coeff_p_eq_zero (c : ℕ) {n k : ℕ} (hk : k < n + 1) : (bld_p c n).coeff k = 0 := by
  rw [bld_p, mul_comm _ (Polynomial.X ^ (n + 1)), mul_assoc, Polynomial.coeff_X_pow_mul']
  simp only [show ¬ n + 1 ≤ k by omega, ↓reduceIte]

lemma bld_map_blc_H {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) (n : ℕ)
    (x : R) : f (blc_H q n x) = blc_H (f q) n (f x) := by
  simp [blc_H, map_sum, map_qChoose]

/-! ### Evaluations and bounds -/

lemma bld_eval_p (c n : ℕ) (Q : ℂ) :
    (bld_p c n).eval₂ (Int.castRingHom ℂ) Q = (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) 1 := by
  rw [← Polynomial.coe_eval₂RingHom, bld_p, map_mul, map_mul, map_pow, map_qPochhammer, blc_h,
    bld_map_blc_H]
  simp

lemma bld_eval_P (c n : ℕ) (r : ℝ) :
    (bld_P c n).eval₂ (Int.castRingHom ℝ) r =
      (∏ j ∈ range n, (1 + r ^ (j + 1))) * r ^ (n + 1) * blc_H r (n + c) 1 := by
  rw [← Polynomial.coe_eval₂RingHom, bld_P, bld_Ppoch, map_mul, map_mul, map_pow, map_prod, blc_h,
    bld_map_blc_H]
  simp

variable {Q : ℂ}

/-- `‖[N; i]_Q‖ ≤ E/L²`, `E = exp(1/(1 − ‖Q‖))`, `L = ‖(Q)_∞‖/E`. -/
lemma bld_norm_qChoose_le (hQ : ‖Q‖ < 1) (N i : ℕ) :
    ‖qChoose Q N i‖ ≤
      Real.exp (1 / (1 - ‖Q‖)) / (‖bld_pinf Q 1‖ / Real.exp (1 / (1 - ‖Q‖))) ^ 2 := by
  set E := Real.exp (1 / (1 - ‖Q‖))
  set L := ‖bld_pinf Q 1‖ / E
  have hL : 0 < L := div_pos (norm_pos_iff.mpr (bld_pinf_ne_zero hQ le_rfl)) (Real.exp_pos _)
  rcases lt_or_ge N i with h | h
  · rw [qChoose_eq_zero_of_lt h, norm_zero]; positivity
  have e := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) h
  have hi := bld_norm_poch_ge hQ i
  have hni := bld_norm_poch_ge hQ (N - i)
  rw [le_div_iff₀ (by positivity)]
  calc ‖qChoose Q N i‖ * L ^ 2 ≤ ‖qChoose Q N i‖ * (‖(Q; Q)_i‖ * ‖(Q; Q)_(N - i)‖) := by
        rw [sq]; gcongr
    _ = ‖(Q; Q)_N‖ := by rw [← e, norm_mul, norm_mul]; ring
    _ ≤ E := bld_norm_poch_le hQ _

lemma bld_prod_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) :
    ∏ j ∈ range n, (1 + r ^ (j + 1)) ≤ Real.exp (1 / (1 - r)) := by
  have hg := summable_geometric_of_lt_one hr0 hr
  calc ∏ j ∈ range n, (1 + r ^ (j + 1)) ≤ ∏ j ∈ range n, Real.exp (r ^ j) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
        calc 1 + r ^ (j + 1) ≤ r ^ j + 1 := by
              rw [pow_succ, add_comm]; gcongr; exact mul_le_of_le_one_right (by positivity) hr.le
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (∑ j ∈ range n, r ^ j) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        gcongr
        refine (hg.sum_le_tsum _ fun _ _ ↦ by positivity).trans ?_
        rw [tsum_geometric_of_lt_one hr0 hr, one_div]

/-- The majorant at `r = ‖Q‖`: `P_n(r) ≤ E · (n + 2) · E/L² · r^{n+1}` for `c ≤ 1`. -/
lemma bld_eval_P_le (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) (n : ℕ) :
    (bld_P c n).eval₂ (Int.castRingHom ℝ) ‖Q‖ ≤ Real.exp (1 / (1 - ‖Q‖)) *
      ((n + 2) * (Real.exp (1 / (1 - ‖(‖Q‖ : ℂ)‖)) /
        (‖bld_pinf (‖Q‖ : ℂ) 1‖ / Real.exp (1 / (1 - ‖(‖Q‖ : ℂ)‖))) ^ 2)) * ‖Q‖ ^ (n + 1) := by
  set r := ‖Q‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrC : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hQ
  set B := Real.exp (1 / (1 - ‖(r : ℂ)‖)) /
    (‖bld_pinf (r : ℂ) 1‖ / Real.exp (1 / (1 - ‖(r : ℂ)‖))) ^ 2
  have hq : ∀ N i, qChoose r N i ≤ B := fun N i ↦ by
    have h1 := bld_norm_qChoose_le hrC N i
    have e : (qChoose (r : ℂ) N i) = ((qChoose r N i : ℝ) : ℂ) := by
      exact (map_qChoose (f := Complex.ofRealHom)).symm
    rw [e, Complex.norm_real] at h1
    exact (le_abs_self _).trans h1
  have hh : blc_H r (n + c) 1 ≤ (n + 2) * B := by
    rw [blc_H]
    calc ∑ i ∈ range (n + c + 1), qChoose r (n + c) i * 1 ^ i ≤ ∑ i ∈ range (n + c + 1), B :=
          sum_le_sum fun i _ ↦ by rw [one_pow, mul_one]; exact hq _ _
      _ = (n + c + 1) * B := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (n + 2) * B := by
          refine mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans (bld_norm_qChoose_le hrC 0 0))
          have : (c : ℝ) ≤ 1 := by exact_mod_cast hc
          linarith
  have hh0 : 0 ≤ blc_H r (n + c) 1 := by
    rw [blc_H]
    refine sum_nonneg fun i _ ↦ ?_
    rw [one_pow, mul_one]
    have := bld_Nonneg_qChoose (n + c) i
    have e : qChoose r (n + c) i = (qChoose (Polynomial.X : Polynomial ℤ) (n + c) i).eval₂
        (Int.castRingHom ℝ) r := by
      rw [← Polynomial.coe_eval₂RingHom, map_qChoose]; simp
    rw [e, Polynomial.eval₂_eq_sum_range]
    exact sum_nonneg fun k _ ↦ mul_nonneg (by simpa using this k) (pow_nonneg hr0 _)
  rw [bld_eval_P]
  calc (∏ j ∈ range n, (1 + r ^ (j + 1))) * r ^ (n + 1) * blc_H r (n + c) 1
      = (∏ j ∈ range n, (1 + r ^ (j + 1))) * blc_H r (n + c) 1 * r ^ (n + 1) := by ring
    _ ≤ Real.exp (1 / (1 - r)) * ((n + 2) * B) * r ^ (n + 1) := by
        gcongr
        · exact bld_prod_le hr0 hQ n

lemma bld_coeff_p_eq_zero_of_P (c n : ℕ) {k : ℕ} (hk : (bld_P c n).natDegree < k) :
    (bld_p c n).coeff k = 0 := by
  have h := bld_Maj_p c n k
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk] at h
  exact abs_nonpos_iff.mp h

/-- Absolute convergence of the double family `(n, k) ↦ [X^k] p_n · Q^k`. -/
lemma bld_summable_coeff (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ ‖(((bld_p c p.1).coeff p.2 : ℤ) : ℂ) * Q ^ p.2‖ := by
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hfin : ∀ n, ∀ k ∉ range ((bld_P c n).natDegree + 1),
      ‖(((bld_p c n).coeff k : ℤ) : ℂ) * Q ^ k‖ = 0 := fun n k hk ↦ by
    rw [bld_coeff_p_eq_zero_of_P c n (by simp at hk; omega)]; simp
  refine ⟨fun n ↦ summable_of_ne_finset_zero (hfin n), ?_⟩
  set C := Real.exp (1 / (1 - r)) * (Real.exp (1 / (1 - ‖(r : ℂ)‖)) /
    (‖bld_pinf (r : ℂ) 1‖ / Real.exp (1 / (1 - ‖(r : ℂ)‖))) ^ 2)
  have hC : 0 ≤ C := by positivity
  have hg : Summable fun n : ℕ ↦ C * ((n + 2) * r ^ (n + 1)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    have h2 := summable_geometric_of_lt_one hr0 hQ
    refine ((h1.add (h2.mul_left 2)).mul_left (C * r)).congr fun n ↦ ?_
    simp only [pow_succ]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg
  rw [tsum_eq_sum (hfin n)]
  calc ∑ k ∈ range ((bld_P c n).natDegree + 1), ‖(((bld_p c n).coeff k : ℤ) : ℂ) * Q ^ k‖
      ≤ ∑ k ∈ range ((bld_P c n).natDegree + 1), ((bld_P c n).coeff k : ℝ) * r ^ k := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        gcongr
        exact_mod_cast bld_Maj_p c n k
    _ = (bld_P c n).eval₂ (Int.castRingHom ℝ) r := by
        rw [Polynomial.eval₂_eq_sum_range]; simp
    _ ≤ _ := (bld_eval_P_le hQ hc n).trans_eq (by ring)

/-- The formal series `G₁(1; X)` (`c = 0`), `G₃(1; X)` (`c = 1`) in `ℤ⟦X⟧`, by coefficients:
`[X^k] = Σ_{n ≤ k} [X^k] p_n`. -/
noncomputable def bld_Gf (c : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ ∑ n ∈ range (k + 1), (bld_p c n).coeff k

/-- `bld_Gf c = Σ_n p_n` in `ℤ⟦X⟧` (coefficientwise, `ℤ` discrete). -/
lemma bld_hasSum_Gf (c : ℕ) :
    HasSum (fun n ↦ ((bld_p c n : Polynomial ℤ) : PowerSeries ℤ)) (bld_Gf c) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [bld_Gf, PowerSeries.coeff_mk]
  simp only [Polynomial.coeff_coe]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦
    bld_coeff_p_eq_zero c (by simp at hn; omega)

/-- The bridge: `Σ_k c_k Q^k = Σ_n (Q)_n Q^{n+1} h_{n+c}(Q)`, `c_k` the coefficients of
`bld_Gf c`. -/
lemma bld_bridge (hQ : ‖Q‖ < 1) {c : ℕ} (hc : c ≤ 1) :
    HasSum (fun k ↦ ((PowerSeries.coeff k (bld_Gf c) : ℤ) : ℂ) * Q ^ k)
      (∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) 1) := by
  set f : ℕ × ℕ → ℂ := fun p ↦ (((bld_p c p.1).coeff p.2 : ℤ) : ℂ) * Q ^ p.2 with hf
  have hs : Summable f := (bld_summable_coeff hQ hc).of_norm
  have hn : ∀ n, HasSum (fun k ↦ f (n, k)) ((Q; Q)_n * Q ^ (n + 1) * blc_H Q (n + c) 1) := by
    intro n
    rw [← bld_eval_p, Polynomial.eval₂_eq_sum_range]
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).congr_fun fun k ↦ ?_
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]; simp
    · rfl
  have hk : ∀ k, HasSum (fun n ↦ f (n, k))
      (((PowerSeries.coeff k (bld_Gf c) : ℤ) : ℂ) * Q ^ k) := by
    intro k
    rw [bld_Gf, PowerSeries.coeff_mk, Int.cast_sum, sum_mul]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [hf]; rw [bld_coeff_p_eq_zero c (by simp at hn; omega)]; simp
  have h1 := hs.hasSum.prod_fiberwise hn
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise fun k ↦ hk k
  rw [h1.tsum_eq.symm] at h2
  exact h2

end MockTheta.BlrRadial
