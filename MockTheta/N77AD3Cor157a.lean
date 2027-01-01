module

public import MockTheta.N77AD2Cor157a
import Mathlib.Tactic

/-!
# v288 Corollary 157 (1): `𝒞₂(e^{+t}) → 3`

Outside the unit disc, with `b = e^{−t} < 1` and `q = 1/b`, the `n`-th term of `𝒞₂(q)` is
`∏_{k<n} b·r(b^{k+1})`, `r(x) = (1 + x)/(1 + x + x²)` (`n77_ad3_termOut_eq`). It tends to
`(2/3)ⁿ` as `b → 1⁻`, and it is at most `(6/7)^{⌊√n⌋}` (`n77_ad3_U_bound`: if `b^{⌊√n⌋} ≥ 1/2`
the first `⌊√n⌋` factors are `≤ 6/7`, otherwise the product is `≤ bⁿ ≤ (1/2)^{⌊√n⌋}`), which is
summable. No geometric majorant uniform in `b` exists here (the factors tend to `b`), hence the
square-root exponent. Tannery's theorem gives `𝒞₂(e^{+t}) → Σ(2/3)ⁿ = 3`.
-/

@[expose] public section

open Finset Filter Topology Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- The `n`-th term of `𝒞₂(1/b)` for real `0 < b < 1`, as a product. -/
def n77_ad3_U (b : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, b * n77_ad2_r (b ^ (k + 1))

lemma n77_ad3_termOut_eq {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    ((b : ℂ))⁻¹ ^ n.choose 2 * (((b : ℂ))⁻¹ ^ 2; ((b : ℂ))⁻¹ ^ 2)_n /
      (((b : ℂ))⁻¹ ^ 3; ((b : ℂ))⁻¹ ^ 3)_n = (n77_ad3_U b n : ℂ) := by
  have hreal : ((b : ℂ))⁻¹ ^ n.choose 2 * (((b : ℂ))⁻¹ ^ 2; ((b : ℂ))⁻¹ ^ 2)_n /
      (((b : ℂ))⁻¹ ^ 3; ((b : ℂ))⁻¹ ^ 3)_n =
        ((b⁻¹ ^ n.choose 2 * (b⁻¹ ^ 2; b⁻¹ ^ 2)_n / (b⁻¹ ^ 3; b⁻¹ ^ 3)_n : ℝ) : ℂ) := by
    simp [qPochhammer]
  rw [hreal]
  congr 1
  clear hreal
  induction n with
  | zero => simp [qPochhammer, n77_ad3_U]
  | succ n ih =>
    have hx0 : 0 < b ^ (n + 1) := pow_pos hb0 _
    have hx1 : b ^ (n + 1) < 1 := pow_lt_one₀ hb0.le hb1 (by omega)
    have hD : ∀ m : ℕ, (b⁻¹ ^ 3; b⁻¹ ^ 3)_m ≠ 0 := by
      intro m
      unfold qPochhammer
      refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      have : 1 < b⁻¹ ^ 3 * (b⁻¹ ^ 3) ^ k := by
        rw [← pow_mul, ← pow_add]
        exact one_lt_pow₀ ((one_lt_inv₀ hb0).2 hb1) (by omega)
      linarith
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [n77_ad3_U, Finset.prod_range_succ, ← n77_ad3_U, ← ih, hc]
    unfold qPochhammer
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hb : b ≠ 0 := hb0.ne'
    have e2 : b⁻¹ ^ 2 * (b⁻¹ ^ 2) ^ n = ((b ^ (n + 1))⁻¹) ^ 2 := by
      field_simp; ring_nf; rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one]
    have e3 : b⁻¹ ^ 3 * (b⁻¹ ^ 3) ^ n = ((b ^ (n + 1))⁻¹) ^ 3 := by
      field_simp; ring_nf; rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one]
    have ebn : b⁻¹ ^ n = b * (b ^ (n + 1))⁻¹ := by
      rw [pow_succ, mul_inv, inv_pow]; field_simp
    rw [e2, e3, pow_add, ebn]
    have hD' := hD n
    unfold qPochhammer at hD'
    have h4 : 1 + b ^ (n + 1) + (b ^ (n + 1)) ^ 2 ≠ 0 := by positivity
    have h5 : 1 - b ^ (n + 1) ≠ 0 := by linarith
    rw [n77_ad2_r]
    generalize b ^ (n + 1) = x at h4 h5 hx0 ⊢
    generalize ∏ i ∈ range n, (1 - b⁻¹ ^ 3 * (b⁻¹ ^ 3) ^ i) = P3 at hD' ⊢
    generalize ∏ i ∈ range n, (1 - b⁻¹ ^ 2 * (b⁻¹ ^ 2) ^ i) = P2
    have hx : x ≠ 0 := hx0.ne'
    have h6 : 1 - (x⁻¹) ^ 3 ≠ 0 := by
      rw [inv_pow, sub_ne_zero, ne_comm, inv_ne_one]
      intro h; apply h5; nlinarith [sq_nonneg x, sq_nonneg (x - 1), pow_pos hx0 3]
    field_simp
    have h7 : x ^ 3 - 1 ≠ 0 := by
      intro h
      have : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact h5 (by linarith)
      · exact h4 (by linarith)
    rw [div_eq_iff h7]
    ring

lemma n77_ad3_factor_bounds {b : ℝ} (hb0 : 0 < b) (_hb1 : b < 1) (k : ℕ) :
    0 ≤ b * n77_ad2_r (b ^ (k + 1)) ∧ b * n77_ad2_r (b ^ (k + 1)) ≤ b := by
  have hx0 : 0 ≤ b ^ (k + 1) := (pow_pos hb0 _).le
  exact ⟨mul_nonneg hb0.le (n77_ad2_r_nonneg hx0),
    by simpa using mul_le_mul_of_nonneg_left (n77_ad2_r_le_one hx0) hb0.le⟩

lemma n77_ad3_U_nonneg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) : 0 ≤ n77_ad3_U b n :=
  Finset.prod_nonneg fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).1

lemma n77_ad3_U_bound {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (n : ℕ) :
    n77_ad3_U b n ≤ (6 / 7) ^ Nat.sqrt n := by
  set m := Nat.sqrt n
  have hmn : m ≤ n := Nat.sqrt_le_self n
  have hm2 : m * m ≤ n := Nat.sqrt_le n
  rcases le_or_gt (1 / 2) (b ^ m) with h | h
  · rw [n77_ad3_U, ← Finset.prod_range_mul_prod_Ico _ hmn]
    have h1 : ∏ k ∈ range m, b * n77_ad2_r (b ^ (k + 1)) ≤ ∏ k ∈ range m, (6 / 7 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).1) fun k hk ↦ ?_
      have hk' : k + 1 ≤ m := Finset.mem_range.1 hk
      have hge : 1 / 2 ≤ b ^ (k + 1) :=
        h.trans (pow_le_pow_of_le_one hb0.le hb1.le hk')
      calc b * n77_ad2_r (b ^ (k + 1)) ≤ 1 * (6 / 7) :=
            mul_le_mul hb1.le (n77_ad2_r_le hge) (n77_ad2_r_nonneg (pow_pos hb0 _).le)
              zero_le_one
        _ = 6 / 7 := one_mul _
    have h2 : ∏ k ∈ Ico m n, b * n77_ad2_r (b ^ (k + 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).1)
        fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).2.trans hb1.le
    rw [Finset.prod_const, Finset.card_range] at h1
    calc _ ≤ (6 / 7 : ℝ) ^ m * 1 :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).1)
            (by positivity)
      _ = _ := mul_one _
  · have h1 : n77_ad3_U b n ≤ b ^ n := by
      rw [n77_ad3_U]
      calc _ ≤ ∏ k ∈ range n, b :=
            Finset.prod_le_prod₀ (fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).1)
              fun k _ ↦ (n77_ad3_factor_bounds hb0 hb1 k).2
        _ = b ^ n := by rw [Finset.prod_const, Finset.card_range]
    calc n77_ad3_U b n ≤ b ^ n := h1
      _ ≤ b ^ (m * m) := pow_le_pow_of_le_one hb0.le hb1.le hm2
      _ = (b ^ m) ^ m := pow_mul _ _ _
      _ ≤ (1 / 2) ^ m := pow_le_pow_left₀ (pow_pos hb0 _).le h.le m
      _ ≤ (6 / 7) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m

lemma n77_ad3_summable_sqrt : Summable fun n : ℕ ↦ (6 / 7 : ℝ) ^ Nat.sqrt n := by
  have ht : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 4 * (6 / 7 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_pos (by norm_num)]; norm_num)
      ).comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  have hb : ∀ m : ℕ, ((m : ℝ) + 1) ^ 4 * (6 / 7 : ℝ) ^ m ≤ 7 / 6 * C := by
    intro m
    have := hC ⟨m, rfl⟩
    push_cast at this
    have e : ((m : ℝ) + 1) ^ 4 * (6 / 7 : ℝ) ^ (m + 1) =
        ((m : ℝ) + 1) ^ 4 * (6 / 7 : ℝ) ^ m * (6 / 7) := by ring
    rw [e] at this
    linarith
  have hs : Summable (fun n : ℕ ↦ 7 / 6 * C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine hs.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  set m := Nat.sqrt n
  have hlt : n + 1 ≤ (m + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hlt' : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 4 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
    nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ))]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ hpos]
  calc (6 / 7 : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (6 / 7 : ℝ) ^ m * ((m : ℝ) + 1) ^ 4 :=
        mul_le_mul_of_nonneg_left hlt' (by positivity)
    _ ≤ 7 / 6 * C := by rw [mul_comm]; exact hb m

lemma n77_ad3_U_tendsto (n : ℕ) :
    Tendsto (fun b : ℝ ↦ n77_ad3_U b n) (𝓝[<] 1) (𝓝 ((2 / 3) ^ n)) := by
  have hc : Tendsto (fun b : ℝ ↦ n77_ad3_U b n) (𝓝 1) (𝓝 (n77_ad3_U 1 n)) := by
    unfold n77_ad3_U
    refine tendsto_finsetProd _ fun k _ ↦ ?_
    have hr : ContinuousAt (fun b : ℝ ↦ b * n77_ad2_r (b ^ (k + 1))) 1 := by
      unfold n77_ad2_r
      refine continuousAt_id.mul ?_
      exact (continuousAt_const.add (continuousAt_id.pow _)).div
        ((continuousAt_const.add (continuousAt_id.pow _)).add ((continuousAt_id.pow _).pow 2))
        (by norm_num)
    exact hr.tendsto
  have h1 : n77_ad3_U 1 n = (2 / 3) ^ n := by
    simp [n77_ad3_U, n77_ad2_r]; norm_num [div_pow]
  rw [← h1]
  exact hc.mono_left nhdsWithin_le_nhds

/-- `𝒞₂(1/b) → 3` as `b → 1⁻`. -/
theorem n77_ad3_C2_tendsto_out_one :
    Tendsto (fun b : ℝ ↦ n77_ad1_C2 ((b : ℂ))⁻¹) (𝓝[<] 1) (𝓝 3) := by
  have hev : ∀ᶠ b : ℝ in 𝓝[<] 1, 0 < b ∧ b < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with b hb using hb
  have hg : ∑' n : ℕ, (((2 / 3 : ℝ) ^ n : ℝ) : ℂ) = 3 := by
    rw [← ofReal_tsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← hg]
  have hT := tendsto_tsum_of_dominated_convergence (f := fun b n ↦ (n77_ad3_U b n : ℂ))
    (g := fun n ↦ (((2 / 3 : ℝ) ^ n : ℝ) : ℂ)) (bound := fun n ↦ (6 / 7 : ℝ) ^ Nat.sqrt n)
    n77_ad3_summable_sqrt
    (fun n ↦ (continuous_ofReal.tendsto _).comp (n77_ad3_U_tendsto n))
    (hev.mono fun b hb n ↦ by
      rw [norm_real, Real.norm_of_nonneg (n77_ad3_U_nonneg hb.1 hb.2 n)]
      exact n77_ad3_U_bound hb.1 hb.2 n)
  refine hT.congr' (hev.mono fun b hb ↦ ?_)
  simp only [n77_ad1_C2]
  exact tsum_congr fun n ↦ (n77_ad3_termOut_eq hb.1 hb.2 n).symm

/-- **v288 Corollary 157 (1)**, the outside radial limit: `𝒞₂(e^{+t}) → 3` as `t → 0⁺`
(`e^{+t}` written as `(e^{−t})⁻¹`; `𝒞₂` is its defining series, which converges for `|q| > 1`).

Scope: of (1), only the limit of `𝒞₂(e^{+t})`; the domination is `(6/7)^{⌊√n⌋}` instead of
the text's `(2/3)ⁿ` (which fails: the factors exceed `2/3`).
[formalises: v288 Corollary 157 (1, radial limit of C2 outside)] -/
theorem n77_ad3_cor157_C2_out :
    Tendsto (fun t : ℝ ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (𝓝[>] 0) (𝓝 3) := by
  refine n77_ad3_C2_tendsto_out_one.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := ((Real.continuous_exp.comp continuous_neg).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Function.comp_def, neg_zero, Real.exp_zero] at this
    exact this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < t := ht; linarith)

end MockTheta.N77
