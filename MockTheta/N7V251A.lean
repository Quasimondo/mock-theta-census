module

public import MockTheta.N6V251B
public import QSeries.Analytic.UniformBound
import Mathlib.Tactic

/-!
# v251: weighted double sums at `Q = ζe^{−t}`, uniformly in the weights

For `‖Q‖ < 1` and weights `w : ℕ → ℂ` with `‖w i‖ ≤ 1`,
`Σ_n (Q)_n Q^{n+1} Σ_{i≤n} w_i [n; i] = Σ_i w_i ρ_i`, `ρ_i = Σ_{b≥1} Q^{(i+1)b}(Q^{i+1+b})_∞`
(the rows `bld_row 0 Q i` of v250 Theorem 275 (1)), and
`Σ_i w_i ρ_i = Σ_{i<m} w_i ρ_i + (columns b ≤ m < a) + (interior a, b > m)` (`n7_split`).
At `Q = ζe^{−t}`, `ζ` a primitive `m`-th root of unity:

* the interior is `≤ F(t) → 0` for all weights of norm `≤ 1` (`n7_interior`, the estimate of
  v250 Theorem 275, Step 2);
* the columns are `≤ F(t) → 0` for all weights with `‖w_{i+m}‖ ≤ rⁱ`, `r < 1` (`n7_cols_geom`),
  and for all weights with `‖w_{i+m}‖ ≤ e^{−t·C(i+m+1, 2)}` (`n7_cols_gauss`);
* hence `Σ_i xⁱ a_i(t) ρ_i(ζe^{−t}) → Σ_{i<m} xⁱ α_i λ_i` with an error bound independent of
  `x` (`n7_core`).

These are the uniform versions of the limits of v250 Theorem 275 (2) needed for v251
Theorem 276 (2) and for the `x`-family of v251 Lemma P341 (2).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace MockTheta.N7

open MockTheta.BlrRadial MockTheta.BlrRoots MockTheta.T2 MockTheta.N6

variable {m : ℕ} {ζ : ℂ}

/-! ### Weighted sums for `‖Q‖ < 1` -/

lemma n7_summable_wg {Q : ℂ} (hQ : ‖Q‖ < 1) {w : ℕ → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ w p.1 * bld_g 0 Q p.1 p.2 := by
  have hg := summable_geometric_of_lt_one (norm_nonneg Q) hQ
  refine Summable.of_norm_bounded
    ((hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity).mul_left
      (Real.exp (1 / (1 - ‖Q‖)))) fun p ↦ ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (bld_norm_g_le hQ _ _)

/-- The three parts of `Σ_i w_i ρ_i`: rows `a ≤ m`, columns `b ≤ m < a`, interior `a, b > m`. -/
lemma n7_split {Q : ℂ} (hQ : ‖Q‖ < 1) {w : ℕ → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) (m : ℕ) :
    ∑' i : ℕ, w i * bld_row 0 Q i = ∑ i ∈ range m, w i * bld_row 0 Q i +
      ∑' i : ℕ, w (i + m) * ∑ j ∈ range m, bld_g 0 Q (i + m) j +
        ∑' p : ℕ × ℕ, w (p.1 + m) * bld_g 0 Q (p.1 + m) (p.2 + m) := by
  set f : ℕ → ℕ → ℂ := fun i j ↦ w i * bld_g 0 Q i j with hf
  have hS : Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := n7_summable_wg hQ hw
  have hinj : Function.Injective fun p : ℕ × ℕ ↦ (p.1 + m, p.2 + m) := by
    intro p q h; simp only [Prod.mk.injEq] at h; ext <;> omega
  have hS' : Summable fun p : ℕ × ℕ ↦ f (p.1 + m) (p.2 + m) :=
    (hS.comp_injective hinj).congr fun p ↦ rfl
  have hG : Summable fun i : ℕ ↦ ∑' j, f i j := hS.prod
  have hG' : Summable fun i : ℕ ↦ ∑' j, f (i + m) j := (summable_nat_add_iff m).mpr hG
  have hB : Summable fun i : ℕ ↦ ∑' j, f (i + m) (j + m) := hS'.prod
  have e3 : ∀ i, ∑' j, f i j = w i * bld_row 0 Q i := fun i ↦ by
    simp only [hf]; rw [tsum_mul_left]; rfl
  have e4 : ∀ i, ∑' j, f (i + m) j = w (i + m) * ∑ j ∈ range m, bld_g 0 Q (i + m) j +
      ∑' j, f (i + m) (j + m) := fun i ↦ by
    have hs : Summable fun j ↦ f (i + m) j := (bld_summable_row hQ 0 (i + m)).mul_left _
    rw [← hs.sum_add_tsum_nat_add m]
    simp only [hf, mul_sum]
  have hA : Summable fun i : ℕ ↦ w (i + m) * ∑ j ∈ range m, bld_g 0 Q (i + m) j :=
    (hG'.sub hB).congr fun i ↦ by rw [e4]; ring
  calc ∑' i : ℕ, w i * bld_row 0 Q i = ∑' i, ∑' j, f i j := (tsum_congr e3).symm
    _ = ∑ i ∈ range m, ∑' j, f i j + ∑' i, ∑' j, f (i + m) j :=
        (hG.sum_add_tsum_nat_add m).symm
    _ = ∑ i ∈ range m, w i * bld_row 0 Q i + (∑' i : ℕ, w (i + m) *
          ∑ j ∈ range m, bld_g 0 Q (i + m) j + ∑' i, ∑' j, f (i + m) (j + m)) := by
        rw [sum_congr rfl fun i _ ↦ e3 i, tsum_congr e4, hA.tsum_add hB]
    _ = _ := by rw [← hS'.tsum_prod, add_assoc]

/-- The terms `(Q)_n Q^{n+1} [n; i] w_i`. -/
noncomputable def n7_term (w : ℕ → ℂ) (Q : ℂ) (n i : ℕ) : ℂ :=
  (Q; Q)_n * Q ^ (n + 1) * qChoose Q n i * w i

lemma n7_summable_term {Q : ℂ} (hQ : ‖Q‖ < 1) {w : ℕ → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Summable fun p : ℕ × ℕ ↦ ‖n7_term w Q p.1 p.2‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (bld_summable_term_norm hQ (c := 0) zero_le_one (x := 1) (by simp))
  rw [n7_term, bld_term, norm_mul, one_pow, mul_one, add_zero]
  exact mul_le_of_le_one_right (norm_nonneg _) (hw _)

/-- **Single sum = weighted row sum**: for `‖Q‖ < 1` and `‖w_i‖ ≤ 1`,
`Σ_n (Q)_n Q^{n+1} Σ_{i≤n} w_i [n; i] = Σ_i w_i ρ_i` (absolutely convergent). -/
lemma n7_single_eq {Q : ℂ} (hQ : ‖Q‖ < 1) {w : ℕ → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Summable (fun n : ℕ ↦
      ‖(Q; Q)_n * Q ^ (n + 1) * ∑ i ∈ range (n + 1), w i * qChoose Q n i‖) ∧
    ∑' n : ℕ, (Q; Q)_n * Q ^ (n + 1) * ∑ i ∈ range (n + 1), w i * qChoose Q n i =
      ∑' i : ℕ, w i * bld_row 0 Q i := by
  have hs := n7_summable_term hQ hw
  have e : ∀ n : ℕ, (Q; Q)_n * Q ^ (n + 1) * ∑ i ∈ range (n + 1), w i * qChoose Q n i =
      ∑' i : ℕ, n7_term w Q n i := fun n ↦ by
    rw [tsum_eq_sum (s := range (n + 1)) fun i hi ↦ by
      rw [n7_term, qChoose_eq_zero_of_lt (by simp at hi; omega)]; ring, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [n7_term]; ring
  constructor
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs.prod
    rw [e]
    exact norm_tsum_le_tsum_norm (hs.prod_factor n)
  · simp_rw [e]
    rw [← Summable.tsum_comm' (f := fun n i ↦ n7_term w Q n i) hs.of_norm]
    · refine tsum_congr fun i ↦ ?_
      rw [← bld_S_eq_row hQ, bld_S, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [n7_term, add_zero]; ring
    · exact fun n ↦ hs.of_norm.prod_factor n
    · exact fun i ↦ hs.of_norm.prod_symm.prod_factor i

/-! ### The interior `a, b > m` -/

/-- **The interior tends to `0`**, uniformly in the weights of norm `≤ 1` (v250 Theorem 275,
Step 2). -/
lemma n7_interior (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[>] 0) (𝓝 0) ∧ ∀ t : ℝ, 0 < t → t < 1 →
      ∀ w : ℕ → ℂ, (∀ i, ‖w i‖ ≤ 1) →
        ‖∑' p : ℕ × ℕ, w (p.1 + m) * bld_g 0 (bld_Q ζ t) (p.1 + m) (p.2 + m)‖ ≤ F t := by
  obtain ⟨K, hK⟩ := bld_pinf_split hm hζ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set c1 : ℝ := 4 * 2 ^ K * ((((m : ℝ) + 1 / 2) / m * m ^ 2) ^ (((m : ℝ) + 1 / 2) / m) *
        Real.exp (((m : ℝ) + 1 / 2) ^ 2 + ((m : ℝ) + 1 / 2) * (0 : ℕ)))
  have hρ : 0 < ((m : ℝ) + 1 / 2) / m - 1 := by
    rw [div_sub_one hm'.ne']; exact div_pos (by linarith) hm'
  refine ⟨fun t ↦ c1 * (t ^ (((m : ℝ) + 1 / 2) / m - 1) * (1 + Real.log 5 - Real.log t)) +
    2 ^ (K + 1) * ((1 / t) ^ (K + 2) * Real.exp (-((1 / 2) ^ m / m ^ 2 / t))), ?_, ?_⟩
  · have := ((bld_tendsto_rpow_log hρ (1 + Real.log 5)).const_mul c1).add
      ((bld_tendsto_pow_exp (K + 2) (show (0 : ℝ) < (1 / 2) ^ m / m ^ 2 by positivity)).const_mul
        (2 ^ (K + 1)))
    simpa using this
  · intro t ht ht1 w hw
    obtain ⟨hs4, hS4⟩ := bld_Dsum (show 0 < t / 4 by positivity)
    obtain ⟨hs1, hS1⟩ := bld_Dsum ht
    have hsum := (hs4.mul_left (bld_M1 K m 0 t)).add (hs1.mul_left (bld_eps K m t))
    refine (tsum_of_norm_bounded hsum.hasSum fun p ↦ ?_).trans ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans
        (bld_term_bound hm hζ hK ht 0 p.1 p.2)
    · rw [hs4.mul_left _ |>.tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left]
      have hM0 : 0 ≤ bld_M1 K m 0 t := by unfold bld_M1; positivity
      have he0 : 0 ≤ bld_eps K m t := by unfold bld_eps; positivity
      have a1 := mul_le_mul_of_nonneg_left hS4 hM0
      have a2 := mul_le_mul_of_nonneg_left hS1 he0
      have b1 := bld_M1_le hm K 0 ht ht1
      have b2 := bld_eps_le (m := m) K ht ht1
      exact add_le_add (a1.trans b1) (a2.trans b2)

/-! ### The columns `b ≤ m < a` -/

/-- The column sums `Σ_{j<m} ‖Q^{(i+m+1)(j+1)}(Q^{i+m+j+2})_∞‖`. -/
noncomputable def n7_col (m : ℕ) (Q : ℂ) (i : ℕ) : ℝ := ∑ j ∈ range m, ‖bld_g 0 Q (i + m) j‖

lemma n7_col_nonneg (m : ℕ) (Q : ℂ) (i : ℕ) : 0 ≤ n7_col m Q i :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

lemma n7_norm_cols_le {Q : ℂ} {w : ℕ → ℂ} {ω : ℕ → ℝ} (hw : ∀ i, ‖w i‖ ≤ ω i)
    (hs : Summable fun i ↦ ω i * n7_col m Q i) :
    ‖∑' i : ℕ, w i * ∑ j ∈ range m, bld_g 0 Q (i + m) j‖ ≤ ∑' i, ω i * n7_col m Q i :=
  tsum_of_norm_bounded hs.hasSum fun i ↦ by
    rw [norm_mul]
    exact mul_le_mul (hw i) (norm_sum_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hw i))

/-- The columns with geometric weights `‖w_i‖ ≤ rⁱ`, `r < 1`, tend to `0` uniformly. -/
lemma n7_cols_geom (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w : ℕ → ℂ,
      (∀ i, ‖w i‖ ≤ r ^ i) →
        ‖∑' i : ℕ, w i * ∑ j ∈ range m, bld_g 0 (bld_Q ζ t) (i + m) j‖ ≤ F t := by
  obtain ⟨K, hK⟩ := bld_pinf_split hm hζ
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, n7_col m (bld_Q ζ t) i ≤ m * (2 ^ K + 1) := by
    filter_upwards [self_mem_nhdsWithin, (bld_tendsto_eps hm K).eventually (Iic_mem_nhds one_pos)]
      with t ht he i
    have ht' : (0 : ℝ) < t := ht
    have hQ1 := bld_norm_Q_lt hm hζ ht'
    have hg : ∀ j, ‖bld_g 0 (bld_Q ζ t) (i + m) j‖ ≤ 2 ^ K + 1 := fun j ↦ by
      rw [bld_g, norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ1.le)).trans ?_
      refine (hK t ht' _ (by omega)).trans (add_le_add ?_ he)
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have := sum_le_card_nsmul (range m) _ _ fun j _ ↦ hg j
    simpa only [n7_col, card_range, nsmul_eq_mul] using this
  have hsum := (summable_geometric_of_lt_one hr0 hr).mul_right ((m : ℝ) * (2 ^ K + 1))
  refine ⟨fun t ↦ ∑' i, r ^ i * n7_col m (bld_Q ζ t) i, ?_, ?_⟩
  · have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun t i ↦ r ^ i * n7_col m (bld_Q ζ t) i) (g := fun _ : ℕ ↦ (0 : ℝ))
      (bound := fun i : ℕ ↦ r ^ i * (m * (2 ^ K + 1))) hsum (fun i ↦ ?_) ?_
    · simpa using h
    · have h0 : Tendsto (fun t ↦ n7_col m (bld_Q ζ t) i) (𝓝[>] 0) (𝓝 0) := by
        have := tendsto_finsetSum (range m) fun j _ ↦ (bld_tendsto_g hm hζ 0 (i + m) j).norm
        simpa [n7_col] using this
      simpa using h0.const_mul (r ^ i)
    · filter_upwards [hev] with t ht i
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (n7_col_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_left (ht i) (pow_nonneg hr0 _)
  · filter_upwards [hev] with t ht w hw
    exact n7_norm_cols_le hw (Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (pow_nonneg hr0 _) (n7_col_nonneg _ _ _))
      (fun i ↦ mul_le_mul_of_nonneg_left (ht i) (pow_nonneg hr0 _)) hsum)

/-- One term of a column with a Gaussian weight. -/
lemma n7_gauss_term (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {K : ℕ}
    (hK : ∀ t : ℝ, 0 < t → ∀ n : ℕ, 1 ≤ n →
      ‖bld_pinf (bld_Q ζ t) n‖ ≤ 2 ^ K * Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t))) +
        (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))))
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (i : ℕ) {j : ℕ} (hj : j < m) :
    Real.exp (-t) ^ ((i + m + 1).choose 2) * ‖bld_g 0 (bld_Q ζ t) (i + m) j‖ ≤
      (2 ^ (K + 1) * m ^ 4 * Real.exp (2 * m * (2 * m + 1)) * t ^ 2 + bld_eps K m t) *
        Real.exp (-(t / 2)) ^ i := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ1 := bld_norm_Q_lt hm hζ ht
  set n := i + m + j + 2 + 0 with hn
  set z := Real.exp (-(m * n * t)) / (m ^ 2 * t) with hz
  have hz0 : 0 < z := by positivity
  set C : ℝ := (((i + m + 1).choose 2 : ℕ) : ℝ) with hC
  have hCe : C = ((i : ℝ) + m + 1) * ((i : ℝ) + m) / 2 := by
    rw [hC, Nat.cast_choose_two]; push_cast; ring
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hg : ‖bld_g 0 (bld_Q ζ t) (i + m) j‖ ≤ 2 ^ K * Real.exp (-z) + bld_eps K m t := by
    rw [bld_g, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ1.le)).trans
      (hK t ht n (by omega))
  have hω : Real.exp (-t) ^ ((i + m + 1).choose 2) = Real.exp (-(t * C)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hρ : Real.exp (-(t / 2)) ^ i = Real.exp (-(t / 2 * i)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have heps0 : 0 ≤ bld_eps K m t := by unfold bld_eps; positivity
  -- the `ε` part
  have h1 : Real.exp (-(t * C)) ≤ Real.exp (-(t / 2 * i)) := by
    refine Real.exp_le_exp.mpr ?_
    have : (i : ℝ) / 2 ≤ C := by rw [hCe]; nlinarith
    nlinarith
  -- the main part
  have hn' : (n : ℝ) ≤ i + 2 * m + 1 := by
    have : n ≤ i + 2 * m + 1 := by omega
    exact_mod_cast this
  have hzb : Real.exp (-z) ≤ 2 * m ^ 4 * t ^ 2 * Real.exp (2 * (m * n * t)) := by
    have hE : Real.exp (-(m * n * t)) ^ 2 * Real.exp (2 * (m * n * t)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add,
        show ((2 : ℕ) : ℝ) * -(m * n * t) + 2 * (m * n * t) = 0 by push_cast; ring, Real.exp_zero]
    refine (QSeries.Analytic.exp_neg_le_two_div_sq hz0).trans_eq ?_
    rw [hz, div_pow, div_div_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (-(2 * (m : ℝ) ^ 4 * t ^ 2)) * hE
  have hA : (m : ℝ) * n * t ≤ m * (i + 2 * m + 1) * t := by gcongr
  have hB : 2 * (m : ℝ) * i + i / 2 ≤ C := by rw [hCe]; nlinarith [sq_nonneg ((i : ℝ) - m)]
  have hD : t * (2 * (m : ℝ) * (2 * m + 1)) ≤ 2 * m * (2 * m + 1) :=
    mul_le_of_le_one_left (by positivity) ht1.le
  have h2 : -(t * C) + 2 * (m * n * t) ≤ 2 * m * (2 * m + 1) + -(t / 2 * i) := by
    nlinarith [mul_le_mul_of_nonneg_left hB ht.le]
  calc Real.exp (-t) ^ ((i + m + 1).choose 2) * ‖bld_g 0 (bld_Q ζ t) (i + m) j‖
      ≤ Real.exp (-t) ^ ((i + m + 1).choose 2) * (2 ^ K * Real.exp (-z) + bld_eps K m t) := by
        gcongr
    _ ≤ Real.exp (-(t * C)) * (2 ^ K * (2 * m ^ 4 * t ^ 2 * Real.exp (2 * (m * n * t)))) +
          Real.exp (-(t / 2 * i)) * bld_eps K m t := by
        rw [hω, mul_add]; gcongr
    _ = 2 ^ (K + 1) * m ^ 4 * t ^ 2 * Real.exp (-(t * C) + 2 * (m * n * t)) +
          bld_eps K m t * Real.exp (-(t / 2 * i)) := by
        rw [Real.exp_add]; ring
    _ ≤ 2 ^ (K + 1) * m ^ 4 * t ^ 2 * Real.exp (2 * m * (2 * m + 1) + -(t / 2 * i)) +
          bld_eps K m t * Real.exp (-(t / 2 * i)) := by
        gcongr
    _ = _ := by rw [Real.exp_add, hρ]; ring

/-- The columns with Gaussian weights `‖w_i‖ ≤ e^{−t·C(i+m+1, 2)}` tend to `0` uniformly. -/
lemma n7_cols_gauss (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w : ℕ → ℂ,
      (∀ i, ‖w i‖ ≤ Real.exp (-t) ^ ((i + m + 1).choose 2)) →
        ‖∑' i : ℕ, w i * ∑ j ∈ range m, bld_g 0 (bld_Q ζ t) (i + m) j‖ ≤ F t := by
  obtain ⟨K, hK⟩ := bld_pinf_split hm hζ
  set c0 : ℝ := 2 ^ (K + 1) * m ^ 4 * Real.exp (2 * m * (2 * m + 1)) with hc0
  refine ⟨fun t ↦ m * (c0 * (t ^ 2 + 2 * t) + 2 * bld_eps (K + 1) m t), ?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ ↦ c0 * (t ^ 2 + 2 * t)) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun t : ℝ ↦ c0 * (t ^ 2 + 2 * t)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have := (h1.add ((bld_tendsto_eps hm (K + 1)).const_mul 2)).const_mul (m : ℝ)
    simpa using this
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht w hw
    obtain ⟨ht0, ht1⟩ := ht
    have heps0 : 0 ≤ bld_eps K m t := by unfold bld_eps; positivity
    set B : ℝ := m * (c0 * t ^ 2 + bld_eps K m t) with hB
    have hB0 : 0 ≤ B := by positivity
    have hρ0 : 0 ≤ Real.exp (-(t / 2)) := (Real.exp_pos _).le
    have hρ1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hle : ∀ i, Real.exp (-t) ^ ((i + m + 1).choose 2) * n7_col m (bld_Q ζ t) i ≤
        B * Real.exp (-(t / 2)) ^ i := fun i ↦ by
      rw [n7_col, mul_sum]
      have := sum_le_card_nsmul (range m) _ _ fun j hj ↦
        n7_gauss_term hm hζ hK ht0 ht1 i (mem_range.1 hj)
      rw [card_range, nsmul_eq_mul] at this
      rw [hB, mul_assoc]; exact this
    have hgeo := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left B
    have hsum : Summable fun i ↦
        Real.exp (-t) ^ ((i + m + 1).choose 2) * n7_col m (bld_Q ζ t) i :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (by positivity) (n7_col_nonneg _ _ _)) hle
        hgeo.summable
    refine (n7_norm_cols_le hw hsum).trans ((hsum.tsum_le_tsum hle hgeo.summable).trans ?_)
    rw [hgeo.tsum_eq]
    have hinv : (1 - Real.exp (-(t / 2)))⁻¹ ≤ 1 + 2 / t := by
      have := bld_inv_one_sub_exp_le (show 0 < t / 2 by positivity)
      rwa [one_div, one_div_div] at this
    have he : bld_eps (K + 1) m t = (1 + 1 / t) * bld_eps K m t := by
      unfold bld_eps; rw [pow_succ]; ring
    have h3 : bld_eps K m t * (1 + 2 / t) ≤ 2 * ((1 + 1 / t) * bld_eps K m t) := by
      have h4 : 1 + 2 / t ≤ 2 * (1 + 1 / t) := by
        have : 0 < 1 / t := by positivity
        rw [show 2 / t = 2 * (1 / t) by ring]; linarith
      have := mul_le_mul_of_nonneg_left h4 heps0
      linarith
    calc B * (1 - Real.exp (-(t / 2)))⁻¹ ≤ B * (1 + 2 / t) := by gcongr
      _ = m * (c0 * (t ^ 2 + 2 * t) + bld_eps K m t * (1 + 2 / t)) := by
          rw [hB]; field_simp
      _ ≤ m * (c0 * (t ^ 2 + 2 * t) + 2 * bld_eps (K + 1) m t) := by
          rw [he]; gcongr

/-! ### The limit, with an error bound independent of `x` -/

/-- **The core estimate.** For `x` in a set `s` inside the closed unit disc and factors `a_i(t)`
of norm `≤ 1` with `a_i(t) → α_i`, if the columns are uniformly small then
`Σ_i xⁱ a_i(t) ρ_i(ζe^{−t}) → Σ_{i<m} xⁱ α_i λ_i` with an error `≤ E(t) → 0` for all `x ∈ s`
(`λ_i = ζ^{−i(i+1)}(ζ)_i`, `bld_lam 0 ζ i`). -/
lemma n7_core (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {s : Set ℂ} (hs : ∀ x ∈ s, ‖x‖ ≤ 1)
    (a : ℝ → ℕ → ℂ) (α : ℕ → ℂ) (ha : ∀ t : ℝ, 0 < t → ∀ i, ‖a t i‖ ≤ 1)
    (hlim : ∀ i, Tendsto (fun t ↦ a t i) (𝓝[>] 0) (𝓝 (α i)))
    (hcol : ∃ Fv : ℝ → ℝ, Tendsto Fv (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ s,
      ‖∑' i : ℕ, (x ^ (i + m) * a t (i + m)) *
        ∑ j ∈ range m, bld_g 0 (bld_Q ζ t) (i + m) j‖ ≤ Fv t) :
    ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ s,
      ‖∑' i : ℕ, (x ^ i * a t i) * bld_row 0 (bld_Q ζ t) i -
        ∑ i ∈ range m, x ^ i * (α i * bld_lam 0 ζ i)‖ ≤ E t := by
  obtain ⟨FI, hFI, hI⟩ := n7_interior hm hζ
  obtain ⟨Fv, hFv, hV⟩ := hcol
  refine ⟨fun t ↦ ∑ i ∈ range m, ‖a t i * bld_row 0 (bld_Q ζ t) i - α i * bld_lam 0 ζ i‖ +
    Fv t + FI t, ?_, ?_⟩
  · have h1 : Tendsto (fun t ↦ ∑ i ∈ range m,
        ‖a t i * bld_row 0 (bld_Q ζ t) i - α i * bld_lam 0 ζ i‖) (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_finsetSum (range m) fun i _ ↦
        ((((hlim i).mul (bld_tendsto_row hm hζ 0 i)).sub
          (tendsto_const_nhds (x := α i * bld_lam 0 ζ i))).norm)
      simpa using this
    simpa using (h1.add hFv).add hFI
  · filter_upwards [hV, Ioo_mem_nhdsGT one_pos] with t hVt ht x hx
    have hQ := bld_norm_Q_lt hm hζ ht.1
    have hw : ∀ i, ‖x ^ i * a t i‖ ≤ 1 := fun i ↦ by
      rw [norm_mul, norm_pow]
      calc ‖x‖ ^ i * ‖a t i‖ ≤ 1 * 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg _) (hs x hx)) (ha t ht.1 i) (norm_nonneg _)
              zero_le_one
        _ = 1 := mul_one 1
    have e : ∑ i ∈ range m, x ^ i * a t i * bld_row 0 (bld_Q ζ t) i -
        ∑ i ∈ range m, x ^ i * (α i * bld_lam 0 ζ i) =
        ∑ i ∈ range m, x ^ i * (a t i * bld_row 0 (bld_Q ζ t) i - α i * bld_lam 0 ζ i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
    rw [n7_split hQ hw m, add_assoc, add_sub_right_comm, e, ← add_assoc]
    refine norm_add₃_le.trans (add_le_add (add_le_add ?_ (hVt x hx))
      (hI t ht.1 ht.2 (fun i ↦ x ^ i * a t i) hw))
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hs x hx))

/-- From an error bound `E(t) → 0` valid on `s` to uniform convergence on `s`
(`QSeries.Analytic.tendstoUniformlyOn_of_norm_sub_le`). -/
lemma n7_tendstoUniformlyOn {F : ℝ → ℂ → ℂ} {L : ℂ → ℂ} {s : Set ℂ}
    (h : ∃ E : ℝ → ℝ, Tendsto E (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ s,
      ‖F t x - L x‖ ≤ E t) : TendstoUniformlyOn F L (𝓝[>] 0) s := by
  obtain ⟨E, hE, hb⟩ := h
  exact QSeries.Analytic.tendstoUniformlyOn_of_norm_sub_le hE hb

end MockTheta.N7
