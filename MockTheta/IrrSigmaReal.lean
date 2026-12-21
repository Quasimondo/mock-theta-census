module

public import MockTheta.IrrDegree2
public import MockTheta.IrrEuler
import Mathlib.Tactic

/-!
# v239, Theorem 252, the construction at each `M`: `δ = 2`, `Q = x²`, `x = 1/b`

For `|x| ≤ 1/2`, `Q = x²`, `ξ = G(x; x²) = Σ (x²; x²)_n xⁿ` and `z_k = x^{2k+1}`:
(2.1) of v239 at `δ = 2`, `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)`; `|V_k| ≤ 4` (as
`(|x|; |x|²)_k ≥ (|x|; |x|)_{2k} ≥ 1/4`), so `|B_{M,k}| ≤ 1024(M+1)`; and the bounds of
`IrrReal` at base `Q`. With `g_{M,k}` of `IrrDegree2` (`|log |g(x)|| ≤ 4M(1 + log M)`):
the integers `q_M`, `p_M` and the sizes of `q_M` and `𝓛_M = q_M ξ − p_M`, for `k = ⌊3M/2⌋`,
`M ≥ 3`, `|b| ≥ 2`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V239

section real

variable {x : ℝ} (hx : |x| ≤ 1 / 2)
include hx

lemma absx2_le : |x ^ 2| ≤ 1 / 2 := by
  rw [abs_pow]; nlinarith [abs_nonneg x]

/-- (2.1) of v239 at `δ = 2`, `a = 0`. -/
theorem B2_xi_sub_A2 (M k : ℕ) :
    B2 (x ^ 2) x M k * Gs (x ^ 2) x - A2 (x ^ 2) x M k =
      W2 (x ^ 2) x k * (QM (x ^ 2) M (x * (x ^ 2) ^ k) * Gs (x ^ 2) (x * (x ^ 2) ^ k) -
        PM (x ^ 2) M (x * (x ^ 2) ^ k)) := by
  set g : ℕ → ℝ := fun i ↦ Gs (x ^ 2) (x * (x ^ 2) ^ i)
  have hz : ∀ i, |x * (x ^ 2) ^ i| < 1 := fun i ↦ by
    rw [abs_mul, abs_pow, abs_pow]
    have : (|x| ^ 2) ^ i ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [abs_nonneg x])
    nlinarith [abs_nonneg x, pow_nonneg (pow_nonneg (abs_nonneg x) 2) i]
  have hg : ∀ i, (1 - x * (x ^ 2) ^ i) * g i = 1 - x * (x ^ 2) ^ (i + 1) * g (i + 1) := by
    intro i
    have h := Gs_func (absx2_le hx) (hz i)
    rw [show x ^ 2 * (x * (x ^ 2) ^ i) = x * (x ^ 2) ^ (i + 1) by ring] at h
    simp only [g]
    linear_combination h
  have hit := iterate2 (x ^ 2) x g hg k
  simp only [g, pow_zero, mul_one] at hit
  rw [B2, A2]
  linear_combination (-(QM (x ^ 2) M (x * (x ^ 2) ^ k))) * hit

omit hx in
lemma oddProd_ge {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (k : ℕ) :
    1 / 4 ≤ ∏ i ∈ range k, (1 - y ^ (2 * i + 1)) := by
  have hq := qc_ge hy0 hy (2 * k)
  refine hq.trans ?_
  induction k with
  | zero => simp [qc, poch]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, qc_succ, qc_succ, prod_range_succ]
    have h1 : 0 ≤ 1 - y ^ (2 * k + 1) := sub_nonneg.2 (pow_le_one₀ hy0 (by linarith))
    have h2 : 0 ≤ 1 - y ^ (2 * k + 1 + 1) := sub_nonneg.2 (pow_le_one₀ hy0 (by linarith))
    have h3 : 1 - y ^ (2 * k + 1 + 1) ≤ 1 := by linarith [pow_nonneg hy0 (2 * k + 1 + 1)]
    have h4 : 0 ≤ qc y (2 * k) := le_trans (by norm_num) (qc_ge hy0 hy (2 * k))
    have ih' := ih (qc_ge hy0 hy (2 * k))
    calc qc y (2 * k) * (1 - y ^ (2 * k + 1)) * (1 - y ^ (2 * k + 1 + 1))
        ≤ qc y (2 * k) * (1 - y ^ (2 * k + 1)) * 1 := by gcongr
      _ ≤ (∏ i ∈ range k, (1 - y ^ (2 * i + 1))) * (1 - y ^ (2 * k + 1)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right ih' h1

lemma abs_V2_le (k : ℕ) : |V2 (x ^ 2) x k| ≤ 4 := by
  set y := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have key : ∀ k, |∏ i ∈ range k, (1 - x * (x ^ 2) ^ i)| *
      ∏ i ∈ range k, (1 - y ^ (2 * i + 1)) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, prod_range_succ, abs_mul]
      have ha : y ^ (2 * k + 1) ≤ 1 := pow_le_one₀ hy0 (by linarith)
      have ha0 : 0 ≤ y ^ (2 * k + 1) := pow_nonneg hy0 _
      have hf : |1 - x * (x ^ 2) ^ k| ≤ 1 + y ^ (2 * k + 1) := by
        have e : |x * (x ^ 2) ^ k| = y ^ (2 * k + 1) := by
          rw [abs_mul, abs_pow, abs_pow, ← pow_mul, ← pow_succ']
        have := abs_sub (1 : ℝ) (x * (x ^ 2) ^ k)
        rw [abs_one, e] at this
        linarith
      have hP0 : 0 ≤ ∏ i ∈ range k, (1 - y ^ (2 * i + 1)) :=
        prod_nonneg fun i _ ↦ sub_nonneg.2 (pow_le_one₀ hy0 (by linarith))
      have hf' : |1 - x * (x ^ 2) ^ k| * (1 - y ^ (2 * k + 1)) ≤ 1 := by
        have := abs_nonneg (1 - x * (x ^ 2) ^ k)
        nlinarith
      calc |∏ i ∈ range k, (1 - x * (x ^ 2) ^ i)| * |1 - x * (x ^ 2) ^ k| *
            ((∏ i ∈ range k, (1 - y ^ (2 * i + 1))) * (1 - y ^ (2 * k + 1)))
          = (|∏ i ∈ range k, (1 - x * (x ^ 2) ^ i)| * ∏ i ∈ range k, (1 - y ^ (2 * i + 1))) *
            (|1 - x * (x ^ 2) ^ k| * (1 - y ^ (2 * k + 1))) := by ring
        _ ≤ 1 * 1 := mul_le_mul ih hf' (by positivity) (by norm_num)
        _ = 1 := one_mul 1
  have h1 := key k
  have h2 := oddProd_ge hy0 hx k
  rw [V2_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  nlinarith [abs_nonneg (∏ i ∈ range k, (1 - x * (x ^ 2) ^ i))]

lemma abs_B2_le (M k : ℕ) : |B2 (x ^ 2) x M k| ≤ 1024 * (M + 1) := by
  rw [B2, abs_mul]
  have h1 := abs_QM_le (absx2_le hx) M (z := x * (x ^ 2) ^ k) (by
    rw [abs_mul, abs_pow, abs_pow]
    have : (|x| ^ 2) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [abs_nonneg x])
    nlinarith [abs_nonneg x, pow_nonneg (pow_nonneg (abs_nonneg x) 2) k])
  calc |QM (x ^ 2) M (x * (x ^ 2) ^ k)| * |V2 (x ^ 2) x k| ≤ 256 * (M + 1) * 4 :=
        mul_le_mul h1 (abs_V2_le hx k) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end real

/-- `|log |g_{M,k}(x)|| ≤ 4M (1 + log M)` at `δ = 2`. -/
theorem abs_log_gM2_le {x : ℝ} (hx : |x| ≤ 1 / 2) (M k : ℕ) :
    (gM2 M k).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((gM2 M k).eval₂ (Int.castRingHom ℝ) x))| ≤ 4 * M * (1 + log M) := by
  have e : (gM2 M k).eval₂ (Int.castRingHom ℝ) x =
      ∏ d ∈ (Icc 1 M).filter Odd, ((cyclotomic d ℝ).eval x) ^ nd2 M k d := by
    rw [eval₂_eq_eval_map, gM2, Polynomial.map_prod, eval_prod]
    simp [Polynomial.map_pow, map_cyclotomic]
  have hpos : ∀ d ∈ (Icc 1 M).filter Odd, 0 < d := fun d hd ↦
    (mem_Icc.1 (mem_filter.1 hd).1).1
  have hne : ∀ d ∈ (Icc 1 M).filter Odd, (cyclotomic d ℝ).eval x ≠ 0 := fun d hd ↦
    eval_cyc_ne_zero hx (hpos d hd)
  refine ⟨by rw [e]; exact prod_ne_zero_iff.2 fun d hd ↦ pow_ne_zero _ (hne d hd), ?_⟩
  rw [e, abs_prod, log_prod fun d hd ↦ by
    rw [abs_pow]; exact pow_ne_zero _ (abs_ne_zero.2 (hne d hd))]
  simp_rw [abs_pow, Real.log_pow]
  calc |∑ d ∈ (Icc 1 M).filter Odd, ((nd2 M k d : ℕ) : ℝ) * log (abs ((cyclotomic d ℝ).eval x))|
      ≤ ∑ d ∈ (Icc 1 M).filter Odd, ((nd2 M k d : ℕ) : ℝ) * 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
        rw [abs_mul, Nat.abs_cast]
        gcongr
        exact abs_log_cyc_le hx (hpos d hd)
    _ ≤ ∑ d ∈ Icc 1 M, 2 * (M : ℝ) * (d : ℝ)⁻¹ * 2 := by
        refine (sum_le_sum fun d hd ↦ ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ ↦ by positivity)
        gcongr
        calc ((nd2 M k d : ℕ) : ℝ) ≤ ((2 * (M / d) : ℕ) : ℝ) := by
              exact_mod_cast min_le_right _ _
          _ ≤ 2 * (M : ℝ) * (d : ℝ)⁻¹ := by
              push_cast; rw [mul_assoc, ← div_eq_mul_inv]; gcongr; exact Nat.cast_div_le
    _ = 4 * M * (harmonic M : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * M * (1 + log M) := by
        gcongr; exact harmonic_le_one_add_log M

/-! ### The construction at each `M` -/

/-- `D − deg g_{M,k}` at `δ = 2`. -/
noncomputable def Dp2 (M : ℕ) : ℕ := D2 M (kM M) - (gM2 M (kM M)).natDegree

/-- `E_2(M,k)` of v239 (3.2). -/
def E2 (M k : ℕ) : ℕ := 2 * (M * (M + 1)) + (2 * k + 1) * (2 * M + 1) + 2 * (k + 1).choose 2 + k

lemma E2_eq (M k : ℕ) : E2 M k = D2 M k + (2 * k + 1) * (M + 1) := by
  unfold E2 D2; ring

/-- `c_M = 4M(1 + log M)`. -/
noncomputable def cM2 (M : ℕ) : ℝ := 4 * (M : ℝ) * (1 + log M)

/-- The per-`M` construction and bounds at `δ = 2` (`M ≥ 3`). -/
theorem perM2 {b : ℤ} (hb : 2 ≤ |b|) {M : ℕ} (hM : 3 ≤ M) : ∃ q p : ℤ,
    (q : ℝ) * Gs ((b : ℝ)⁻¹ ^ 2) (b : ℝ)⁻¹ - p ≠ 0 ∧
    |(q : ℝ)| ≤ 1024 * (M + 1) * exp (Dp2 M * log |(b : ℝ)| + cM2 M) ∧
    |(q : ℝ) * Gs ((b : ℝ)⁻¹ ^ 2) (b : ℝ)⁻¹ - p| ≤
      32 * exp (((Dp2 M : ℝ) - E2 M (kM M)) * log |(b : ℝ)| + cM2 M) ∧
    exp (((Dp2 M : ℝ) - E2 M (kM M)) * log |(b : ℝ)| - cM2 M) / 24 ≤
      |(q : ℝ) * Gs ((b : ℝ)⁻¹ ^ 2) (b : ℝ)⁻¹ - p| := by
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  have hx : |x| ≤ 1 / 2 := xb_le hb
  have hy0 : 0 < |x| := by rw [hxdef, abs_inv]; exact inv_pos.2 (absb_pos hb)
  set k := kM M with hkdef
  obtain ⟨h2k, h3k⟩ := kM_bounds M
  have hk4 : 4 ≤ k := by omega
  obtain ⟨⟨cA, hcA⟩, ⟨cB, hcB⟩⟩ := gM2_dvd M k
  have hdeg : ∀ c P : ℤ[X], P = gM2 M k * c → P.natDegree ≤ D2 M k →
      c.natDegree ≤ Dp2 M := by
    intro c P hP hPD
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [hP, (gM2_monic M k).natDegree_mul' hc] at hPD
      unfold Dp2; rw [← hkdef]; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  set ev : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
  have hevX : ev X = x := by simp [ev]
  have hevX2 : ev (X ^ 2) = x ^ 2 := by rw [map_pow, hevX]
  obtain ⟨hgv0, hgvlog⟩ := abs_log_gM2_le hx M k
  set gv := (gM2 M k).eval₂ (Int.castRingHom ℝ) x
  have hgv : ev (gM2 M k) = gv := rfl
  have hB : ev cB = B2 (x ^ 2) x M k / gv := by
    have := congrArg ev hcB
    rw [map_B2, hevX2, hevX, map_mul, hgv] at this
    rw [this]; field_simp
  have hA : ev cA = A2 (x ^ 2) x M k / gv := by
    have := congrArg ev hcA
    rw [map_A2, hevX2, hevX, map_mul, hgv] at this
    rw [this]; field_simp
  refine ⟨revInt cB (Dp2 M) b, revInt cA (Dp2 M) b, ?_⟩
  have hq : (revInt cB (Dp2 M) b : ℝ) = (b : ℝ) ^ Dp2 M * (B2 (x ^ 2) x M k / gv) := by
    rw [revInt_cast (hdeg cB _ hcB (natDegree_B2_le M k)) hb0]
    rw [← hB]; rfl
  have hp : (revInt cA (Dp2 M) b : ℝ) = (b : ℝ) ^ Dp2 M * (A2 (x ^ 2) x M k / gv) := by
    rw [revInt_cast (hdeg cA _ hcA (natDegree_A2_le M k)) hb0]
    rw [← hA]; rfl
  -- the remainder
  set z := x * (x ^ 2) ^ k
  have hzabs : |z| = |x| ^ (2 * k + 1) := by
    simp only [z, abs_mul, abs_pow]; ring
  have hz : |z| ≤ 1 / 18 := by
    rw [hzabs]
    calc |x| ^ (2 * k + 1) ≤ |x| ^ 5 := pow_le_pow_of_le_one hy0.le (by linarith) (by omega)
      _ ≤ (1 / 2) ^ 5 := by gcongr
      _ ≤ 1 / 18 := by norm_num
  have hQ := absx2_le hx
  set R := QM (x ^ 2) M z * Gs (x ^ 2) z - PM (x ^ 2) M z
  obtain ⟨hR1, hR2⟩ := R_bounds hQ M hz
  obtain ⟨hT1, hT2⟩ := Tr_zero_bounds hQ M z
  have hWx : |W2 (x ^ 2) x k| * (|x ^ 2| ^ (M * (M + 1)) * |z| ^ (2 * M + 1)) =
      |x| ^ E2 M k := by
    rw [W2_eq, abs_mul, abs_pow, abs_pow, abs_pow, hzabs, E2]
    ring
  have hW0 : 0 < |W2 (x ^ 2) x k| := by rw [W2_eq, abs_mul, abs_pow, abs_pow]; positivity
  have hbase : 0 ≤ |x ^ 2| ^ (M * (M + 1)) * |z| ^ (2 * M + 1) := by positivity
  have hWR1 : |x| ^ E2 M k / 24 ≤ |W2 (x ^ 2) x k * R| := by
    rw [abs_mul, ← hWx]; nlinarith
  have hWR2 : |W2 (x ^ 2) x k * R| ≤ 32 * |x| ^ E2 M k := by
    rw [abs_mul, ← hWx]; nlinarith
  have hL : (revInt cB (Dp2 M) b : ℝ) * Gs (x ^ 2) x - revInt cA (Dp2 M) b =
      (b : ℝ) ^ Dp2 M * (W2 (x ^ 2) x k * R) / gv := by
    rw [hq, hp, ← B2_xi_sub_A2 hx M k]; field_simp
  -- `|g(1/b)|` between `e^{−c}` and `e^{c}`
  have hgabs : 0 < |gv| := abs_pos.2 hgv0
  have hc : cM2 M = 4 * M * (1 + log M) := rfl
  have hgl : exp (-cM2 M) ≤ |gv| := by
    rw [← Real.exp_log hgabs, Real.exp_le_exp, hc]; linarith [neg_abs_le (log |gv|)]
  have hgu : |gv| ≤ exp (cM2 M) := by
    rw [← Real.exp_log hgabs, Real.exp_le_exp, hc]; exact (le_abs_self _).trans hgvlog
  have hgi : 1 / |gv| ≤ exp (cM2 M) := by
    have := one_div_le_one_div_of_le (Real.exp_pos _) hgl
    rwa [one_div (exp _), Real.exp_neg, inv_inv] at this
  have hbD := pow_b_eq hb (Dp2 M)
  have hxE := pow_x_eq hb (E2 M k)
  have hEpos : 0 < |(b : ℝ)| ^ Dp2 M := pow_pos (absb_pos hb) _
  have hWRpos : 0 < |W2 (x ^ 2) x k * R| := lt_of_lt_of_le (by positivity) hWR1
  have hLabs : |(revInt cB (Dp2 M) b : ℝ) * Gs (x ^ 2) x - revInt cA (Dp2 M) b| =
      |(b : ℝ)| ^ Dp2 M * |W2 (x ^ 2) x k * R| / |gv| := by
    rw [hL, abs_div, abs_mul, abs_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg abs h0
    rw [hLabs, abs_zero] at this
    have : 0 < |(b : ℝ)| ^ Dp2 M * |W2 (x ^ 2) x k * R| / |gv| := by positivity
    linarith
  · rw [hq, abs_mul, abs_div, abs_pow]
    have h1 := abs_B2_le hx M k
    calc |(b : ℝ)| ^ Dp2 M * (|B2 (x ^ 2) x M k| / |gv|) =
          |(b : ℝ)| ^ Dp2 M * |B2 (x ^ 2) x M k| * (1 / |gv|) := by ring
      _ ≤ |(b : ℝ)| ^ Dp2 M * (1024 * (M + 1)) * exp (cM2 M) := by gcongr
      _ = 1024 * (M + 1) * exp (Dp2 M * log |(b : ℝ)| + cM2 M) := by
          rw [hbD, Real.exp_add]; ring
  · rw [hLabs]
    calc |(b : ℝ)| ^ Dp2 M * |W2 (x ^ 2) x k * R| / |gv| =
          |(b : ℝ)| ^ Dp2 M * |W2 (x ^ 2) x k * R| * (1 / |gv|) := by ring
      _ ≤ |(b : ℝ)| ^ Dp2 M * (32 * |x| ^ E2 M k) * exp (cM2 M) := by gcongr
      _ = 32 * exp (((Dp2 M : ℝ) - E2 M k) * log |(b : ℝ)| + cM2 M) := by
          rw [hbD, hxE]
          have : ((Dp2 M : ℝ) - E2 M k) * log |(b : ℝ)| + cM2 M =
              Dp2 M * log |(b : ℝ)| + -(E2 M k * log |(b : ℝ)|) + cM2 M := by ring
          rw [this, Real.exp_add, Real.exp_add]; ring
  · rw [hLabs, le_div_iff₀ hgabs]
    calc exp (((Dp2 M : ℝ) - E2 M k) * log |(b : ℝ)| - cM2 M) / 24 * |gv|
        ≤ exp (((Dp2 M : ℝ) - E2 M k) * log |(b : ℝ)| - cM2 M) / 24 * exp (cM2 M) := by
          gcongr
      _ = |(b : ℝ)| ^ Dp2 M * (|x| ^ E2 M k / 24) := by
          rw [hbD, hxE, mul_div_assoc', ← Real.exp_add]
          rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
      _ ≤ |(b : ℝ)| ^ Dp2 M * |W2 (x ^ 2) x k * R| := by gcongr

end MockTheta.V239
