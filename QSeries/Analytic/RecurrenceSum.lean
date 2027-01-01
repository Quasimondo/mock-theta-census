module

public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.EulerSwap
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Alternating sums of solutions of a second-order `q`-recurrence

Let `‖p‖ < 1` and let `(b_j)_{j ≥ 0}` be an absolutely summable sequence.

* If `b_{j+2} = −p·b_{j+1} + s·p^{2j+3}·b_j`, then (`tsum_alt_of_rec_down`)

  `Σ_j (−1)ʲ b_j = b₀·Σ_k sᵏ p^{2k²+k}/(p; p²)_k − b₁·Σ_k sᵏ p^{2k²+3k}/(p; p²)_{k+1}`.

* If `b_{m+2} = t·p^{2m+1}·(b_m + p·b_{m+1})`, then (`tsum_alt_of_rec_up`)

  `Σ_m (−1)ᵐ b_m = b₀·Σ_k (−t)ᵏ p^{k(k−1)} (p; p²)_k (1 + t·p^{2k})
    − b₁·Σ_k (−t)ᵏ p^{k²+k} (p; p²)_k`.

Both follow by iterating the functional equation of the generating function
`S(z) = Σ_j (−1)ʲ b_j zʲ` along `z = 1, p², p⁴, …`. The two recurrences are the two directions of
the three-term relation of the state integrals of Faddeev's quantum dilogarithm; the series on
the right are then fifth-order mock theta functions of the dual nome.
-/

@[expose] public section

open Filter Topology Finset
open scoped QTheory

namespace QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- `(p; p²)_∞ ≠ 0` for `‖p‖ < 1`. -/
lemma qPochhammerInf_self_sq_ne_zero {p : 𝕜} (hp : ‖p‖ < 1) : (p; p ^ 2)_∞ ≠ 0 := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  refine qPochhammerInf_ne_zero p hp2 fun i h ↦ ?_
  have h1 : ‖p * (p ^ 2) ^ i‖ = 1 := by rw [h, norm_one]
  rw [← pow_mul, ← pow_succ', norm_pow] at h1
  have := pow_lt_one₀ h0 hp (by omega : 2 * i + 1 ≠ 0)
  linarith

omit [CompleteSpace 𝕜] in
/-- `(p; p²)_k ≠ 0` for `‖p‖ < 1`. -/
lemma qPochhammer_self_sq_ne_zero {p : 𝕜} (hp : ‖p‖ < 1) (k : ℕ) : (p; p ^ 2)_k ≠ 0 := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  rw [qPochhammer]
  refine Finset.prod_ne_zero_iff.2 fun i _ h ↦ ?_
  have h1 : ‖p * (p ^ 2) ^ i‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [← pow_mul, ← pow_succ', norm_pow] at h1
  have := pow_lt_one₀ h0 hp (by omega : 2 * i + 1 ≠ 0)
  linarith

/-- The inverses `1/(p; p²)_k` are bounded for `‖p‖ < 1`. -/
lemma exists_norm_inv_qPochhammer_self_sq_le {p : 𝕜} (hp : ‖p‖ < 1) :
    ∃ C : ℝ, ∀ k : ℕ, ‖((p; p ^ 2)_k)⁻¹‖ ≤ C := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  have ht := (tendsto_qPochhammer_qPochhammerInf p hp2).inv₀ (qPochhammerInf_self_sq_ne_zero hp)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  exact ⟨C, fun k ↦ hC _ ⟨k, rfl⟩⟩

omit [CompleteSpace 𝕜] in
/-- `Σ_k ‖sᵏ p^{e_k} c_k‖ < ∞` for `‖p‖ < 1`, exponents `e_k ≥ k(k−1)/2` and bounded `c_k`. -/
lemma summable_norm_pow_mul_pow_mul {p : 𝕜} (hp : ‖p‖ < 1) (s : 𝕜) {e : ℕ → ℕ}
    (he : ∀ k, k.choose 2 ≤ e k) {c : ℕ → 𝕜} {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) :
    Summable fun k : ℕ ↦ ‖s ^ k * p ^ e k * c k‖ := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_pow_choose_two_mul_pow_of_nonneg h0 hp ‖s‖).mul_right C)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_comm (‖s‖ ^ k)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 hp.le (he k))
    (pow_nonneg (norm_nonneg s) k)) (hc k) (norm_nonneg _) (by positivity)

private lemma choose_two_le_sq (k : ℕ) : k.choose 2 ≤ k * k := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- **Downward alternating sum.** If `‖p‖ < 1`, `Σ‖b_j‖ < ∞` and
`b_{j+2} = −p·b_{j+1} + s·p^{2j+3}·b_j`, then
`Σ_j (−1)ʲ b_j = b₀·Σ_k sᵏ p^{2k²+k}/(p; p²)_k − b₁·Σ_k sᵏ p^{2k²+3k}/(p; p²)_{k+1}`. -/
theorem tsum_alt_of_rec_down {p s : 𝕜} (hp : ‖p‖ < 1) {b : ℕ → 𝕜}
    (hb : Summable fun j ↦ ‖b j‖)
    (hrec : ∀ j, b (j + 2) = -(p * b (j + 1)) + s * p ^ (2 * j + 3) * b j) :
    ∑' j, (-1) ^ j * b j = b 0 * ∑' k, s ^ k * p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_k -
      b 1 * ∑' k, s ^ k * p ^ (2 * k ^ 2 + 3 * k) / (p; p ^ 2)_(k + 1) := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  obtain ⟨C, hC⟩ := exists_norm_inv_qPochhammer_self_sq_le hp
  set f : ℕ → ℕ → 𝕜 := fun k j ↦ (-1) ^ j * b j * (p ^ (2 * k)) ^ j with hf
  set S : ℕ → 𝕜 := fun k ↦ ∑' j, f k j with hS
  have hfn : ∀ k j, ‖f k j‖ ≤ ‖b j‖ := fun k j ↦ by
    simp only [hf, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 hp.le))
  have hfs : ∀ k, Summable (f k) := fun k ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfn k) hb)
  have hSb : ∀ k, ‖S k‖ ≤ ∑' j, ‖b j‖ := fun k ↦ tsum_of_norm_bounded hb.hasSum (hfn k)
  -- the functional equation along `z = p^{2k}`
  have hstep : ∀ k, (1 - p ^ (2 * k + 1)) * S k =
      b 0 * (1 - p ^ (2 * k + 1)) - b 1 * p ^ (2 * k) + s * p ^ (4 * k + 3) * S (k + 1) := by
    intro k
    have e2 := (hfs k).sum_add_tsum_nat_add 2
    have e1 := (hfs k).sum_add_tsum_nat_add 1
    have s1 := (summable_nat_add_iff 1).2 (hfs k)
    have key : ∀ j, f k (j + 2) =
        p ^ (2 * k + 1) * f k (j + 1) + s * p ^ (4 * k + 3) * f (k + 1) j := by
      intro j
      simp only [hf, hrec j]
      ring
    have e3 : ∑' j, f k (j + 2) =
        p ^ (2 * k + 1) * ∑' j, f k (j + 1) + s * p ^ (4 * k + 3) * S (k + 1) := by
      rw [tsum_congr key, (s1.mul_left _).tsum_add ((hfs (k + 1)).mul_left _), tsum_mul_left,
        tsum_mul_left]
    rw [e3] at e2
    simp only [sum_range_succ, range_one, sum_singleton] at e1 e2
    have f0 : f k 0 = b 0 := by simp [hf]
    have f1 : f k 1 = -(b 1 * p ^ (2 * k)) := by simp [hf]
    rw [f0] at e1
    rw [f0, f1] at e2
    have e1' : ∑' j, f k (j + 1) = S k - b 0 := by rw [hS]; linear_combination e1
    rw [e1'] at e2
    linear_combination -e2
  set A : ℕ → 𝕜 := fun k ↦ s ^ k * p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_k with hA
  set B : ℕ → 𝕜 := fun k ↦ s ^ k * p ^ (2 * k ^ 2 + 3 * k) / (p; p ^ 2)_(k + 1) with hB
  have hne : ∀ k : ℕ, 1 - p ^ (2 * k + 1) ≠ 0 := fun k h ↦ by
    have h1 : ‖p ^ (2 * k + 1)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_pow] at h1
    have := pow_lt_one₀ h0 hp (by omega : 2 * k + 1 ≠ 0)
    linarith
  have hpoch : ∀ k : ℕ, (p; p ^ 2)_(k + 1) = (p; p ^ 2)_k * (1 - p ^ (2 * k + 1)) := fun k ↦ by
    rw [qPochhammer_succ', ← pow_mul, ← pow_succ']
  have hind : ∀ K, S 0 = b 0 * ∑ k ∈ range K, A k - b 1 * ∑ k ∈ range K, B k + A K * S K := by
    intro K
    induction K with
    | zero => simp [hA]
    | succ K ih =>
      have hk := hstep K
      have hq := qPochhammer_self_sq_ne_zero hp K
      have hSK : S K = b 0 - b 1 * p ^ (2 * K) / (1 - p ^ (2 * K + 1)) +
          s * p ^ (4 * K + 3) / (1 - p ^ (2 * K + 1)) * S (K + 1) := by
        field_simp [hne K]
        linear_combination hk
      rw [ih, sum_range_succ, sum_range_succ, hSK]
      simp only [hA, hB, hpoch K]
      have := hne K
      field_simp
      ring
  have hAs : Summable fun k ↦ ‖A k‖ := by
    have := summable_norm_pow_mul_pow_mul hp s (e := fun k ↦ 2 * k ^ 2 + k)
      (fun k ↦ (choose_two_le_sq k).trans (by nlinarith)) hC
    simpa only [hA, div_eq_mul_inv] using this
  have hBs : Summable fun k ↦ ‖B k‖ := by
    have := summable_norm_pow_mul_pow_mul hp s (e := fun k ↦ 2 * k ^ 2 + 3 * k)
      (fun k ↦ (choose_two_le_sq k).trans (by nlinarith)) (fun k ↦ hC (k + 1))
    simpa only [hB, div_eq_mul_inv] using this
  have hlim0 : Tendsto (fun K ↦ A K * S K) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun K ↦ ‖A K‖ * ∑' j, ‖b j‖) (fun K ↦ ?_) ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hSb K) (norm_nonneg _)
    · simpa using hAs.tendsto_atTop_zero.mul_const (∑' j, ‖b j‖)
  have hlim : Tendsto (fun K ↦ b 0 * ∑ k ∈ range K, A k - b 1 * ∑ k ∈ range K, B k + A K * S K)
      atTop (𝓝 (b 0 * ∑' k, A k - b 1 * ∑' k, B k + 0)) :=
    (((Summable.of_norm hAs).hasSum.tendsto_sum_nat.const_mul _).sub
      ((Summable.of_norm hBs).hasSum.tendsto_sum_nat.const_mul _)).add hlim0
  have hS0 : S 0 = ∑' j, (-1) ^ j * b j := by simp [hS, hf]
  rw [← hS0]
  have := tendsto_nhds_unique (tendsto_const_nhds (x := S 0) (f := (atTop : Filter ℕ)))
    (hlim.congr fun K ↦ (hind K).symm)
  rw [this, add_zero]

/-- **Upward alternating sum.** If `‖p‖ < 1`, `Σ‖b_m‖ < ∞` and
`b_{m+2} = t·p^{2m+1}·(b_m + p·b_{m+1})`, then
`Σ_m (−1)ᵐ b_m = b₀·Σ_k (−t)ᵏ p^{k(k−1)} (p; p²)_k (1 + t·p^{2k})
− b₁·Σ_k (−t)ᵏ p^{k²+k} (p; p²)_k`. -/
theorem tsum_alt_of_rec_up {p t : 𝕜} (hp : ‖p‖ < 1) {b : ℕ → 𝕜}
    (hb : Summable fun j ↦ ‖b j‖)
    (hrec : ∀ m, b (m + 2) = t * p ^ (2 * m + 1) * (b m + p * b (m + 1))) :
    ∑' m, (-1) ^ m * b m =
      b 0 * ∑' k, (-t) ^ k * p ^ (k * (k - 1)) * (p; p ^ 2)_k * (1 + t * p ^ (2 * k)) -
      b 1 * ∑' k, (-t) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  set C : ℝ := Real.exp (‖p‖ / (1 - ‖p ^ 2‖)) with hCdef
  have hC : ∀ k : ℕ, ‖(p; p ^ 2)_k‖ ≤ C := fun k ↦ norm_qPochhammer_le p hp2 k
  set f : ℕ → ℕ → 𝕜 := fun k j ↦ (-1) ^ j * b j * (p ^ (2 * k)) ^ j with hf
  set S : ℕ → 𝕜 := fun k ↦ ∑' j, f k j with hS
  have hfn : ∀ k j, ‖f k j‖ ≤ ‖b j‖ := fun k j ↦ by
    simp only [hf, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 hp.le))
  have hfs : ∀ k, Summable (f k) := fun k ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfn k) hb)
  have hSb : ∀ k, ‖S k‖ ≤ ∑' j, ‖b j‖ := fun k ↦ tsum_of_norm_bounded hb.hasSum (hfn k)
  have hstep : ∀ k, S k = b 0 * (1 + t * p ^ (2 * k)) - b 1 * p ^ (2 * k) -
      t * p ^ (2 * k) * (1 - p ^ (2 * k + 1)) * S (k + 1) := by
    intro k
    have e2 := (hfs k).sum_add_tsum_nat_add 2
    have e1 := (hfs (k + 1)).sum_add_tsum_nat_add 1
    have s1 := (summable_nat_add_iff 1).2 (hfs (k + 1))
    have key : ∀ j, f k (j + 2) =
        t * p ^ (4 * k + 1) * f (k + 1) j - t * p ^ (2 * k) * f (k + 1) (j + 1) := by
      intro j
      simp only [hf, hrec j]
      ring
    have e3 : ∑' j, f k (j + 2) =
        t * p ^ (4 * k + 1) * S (k + 1) - t * p ^ (2 * k) * ∑' j, f (k + 1) (j + 1) := by
      rw [tsum_congr key, ((hfs (k + 1)).mul_left _).tsum_sub (s1.mul_left _), tsum_mul_left,
        tsum_mul_left]
    rw [e3] at e2
    simp only [sum_range_succ, range_one, sum_singleton] at e1 e2
    have f0 : f k 0 = b 0 := by simp [hf]
    have f0' : f (k + 1) 0 = b 0 := by simp [hf]
    have f1 : f k 1 = -(b 1 * p ^ (2 * k)) := by simp [hf]
    rw [f0'] at e1
    rw [f0, f1] at e2
    have e1' : ∑' j, f (k + 1) (j + 1) = S (k + 1) - b 0 := by rw [hS]; linear_combination e1
    rw [e1'] at e2
    rw [hS] at e2 ⊢
    linear_combination -e2
  set E : ℕ → 𝕜 := fun k ↦ (-t) ^ k * p ^ (k * (k - 1)) * (p; p ^ 2)_k with hE
  have hpoch : ∀ k : ℕ, (p; p ^ 2)_(k + 1) = (p; p ^ 2)_k * (1 - p ^ (2 * k + 1)) := fun k ↦ by
    rw [qPochhammer_succ', ← pow_mul, ← pow_succ']
  have hEsucc : ∀ k, E (k + 1) = E k * (-(t * p ^ (2 * k) * (1 - p ^ (2 * k + 1)))) := by
    intro k
    have hexp : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [hE]
    rw [hpoch k, hexp, pow_add, pow_succ]
    ring
  have hind : ∀ K, S 0 = b 0 * ∑ k ∈ range K, E k * (1 + t * p ^ (2 * k)) -
      b 1 * ∑ k ∈ range K, E k * p ^ (2 * k) + E K * S K := by
    intro K
    induction K with
    | zero => simp [hE, qPochhammer_zero]
    | succ K ih =>
      rw [ih, sum_range_succ, sum_range_succ, hEsucc K, hstep K]
      ring
  have hEs : Summable fun k ↦ ‖E k‖ :=
    summable_norm_pow_mul_pow_mul hp (-t) (e := fun k ↦ k * (k - 1))
      (fun k ↦ by rw [Nat.choose_two_right]; exact Nat.div_le_self _ _) hC
  have hE1 : Summable fun k ↦ E k * (1 + t * p ^ (2 * k)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hEs.mul_right (1 + ‖t‖)))
    rw [norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 hp.le)
  have hE2 : Summable fun k ↦ E k * p ^ (2 * k) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hEs)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 hp.le)
  have hlim0 : Tendsto (fun K ↦ E K * S K) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun K ↦ ‖E K‖ * ∑' j, ‖b j‖) (fun K ↦ ?_) ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hSb K) (norm_nonneg _)
    · simpa using hEs.tendsto_atTop_zero.mul_const (∑' j, ‖b j‖)
  have hlim := ((hE1.hasSum.tendsto_sum_nat.const_mul (b 0)).sub
    (hE2.hasSum.tendsto_sum_nat.const_mul (b 1))).add hlim0
  have hS0 : S 0 = ∑' j, (-1) ^ j * b j := by simp [hS, hf]
  rw [← hS0]
  have := tendsto_nhds_unique (tendsto_const_nhds (x := S 0) (f := (atTop : Filter ℕ)))
    (hlim.congr fun K ↦ (hind K).symm)
  rw [this, add_zero]
  congr 2
  refine tsum_congr fun k ↦ ?_
  simp only [hE]
  have hexp : k ^ 2 + k = k * (k - 1) + 2 * k := by
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [hexp, pow_add]
  ring

end QSeries.Analytic
