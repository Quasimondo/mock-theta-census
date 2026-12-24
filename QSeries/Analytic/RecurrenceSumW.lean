module

public import QSeries.Analytic.RecurrenceSum
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Weighted alternating sums of solutions of a second-order `q`-recurrence

Let `‖p‖ < 1`, `‖w‖ ≤ 1` and let `(b_m)_{m ≥ 0}` be absolutely summable with
`b_{m+2} = t·p^{2m+1}·(b_m + p·b_{m+1})`. Then (`tsum_alt_w_of_rec_up`)

  `Σ_m (−w)ᵐ b_m = b₀·Σ_k E_k·(1 + t·w·p^{2k}) − b₁·w·Σ_k E_k·p^{2k}`,
  `E_k = (−t·w)ᵏ·p^{k(k−1)}·(w·p; p²)_k`.

For `w = 1` this is `tsum_alt_of_rec_up`. The proof iterates the functional equation of
`S(z) = Σ_m (−1)ᵐ b_m zᵐ` along `z = w, wp², wp⁴, …`.
-/

@[expose] public section

open Filter Topology Finset
open scoped QTheory

namespace QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- **Weighted upward alternating sum.** If `‖p‖ < 1`, `‖w‖ ≤ 1`, `Σ‖b_m‖ < ∞` and
`b_{m+2} = t·p^{2m+1}·(b_m + p·b_{m+1})`, then
`Σ_m (−1)ᵐwᵐ b_m = b₀·Σ_k E_k(1 + t·w·p^{2k}) − b₁·w·Σ_k E_k·p^{2k}` with
`E_k = (−tw)ᵏ p^{k(k−1)} (wp; p²)_k`, and both series converge absolutely. -/
theorem tsum_alt_w_of_rec_up {p t w : 𝕜} (hp : ‖p‖ < 1) (hw : ‖w‖ ≤ 1) {b : ℕ → 𝕜}
    (hb : Summable fun j ↦ ‖b j‖)
    (hrec : ∀ m, b (m + 2) = t * p ^ (2 * m + 1) * (b m + p * b (m + 1))) :
    Summable (fun k : ℕ ↦ ‖(-(t * w)) ^ k * p ^ (k * (k - 1)) * (w * p; p ^ 2)_k‖) ∧
    ∑' m, (-1) ^ m * w ^ m * b m =
      b 0 * ∑' k, (-(t * w)) ^ k * p ^ (k * (k - 1)) * (w * p; p ^ 2)_k *
          (1 + t * w * p ^ (2 * k)) -
      b 1 * w * ∑' k, (-(t * w)) ^ k * p ^ (k * (k - 1)) * (w * p; p ^ 2)_k * p ^ (2 * k) := by
  have h0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  set C : ℝ := Real.exp (‖w * p‖ / (1 - ‖p ^ 2‖)) with hCdef
  have hC : ∀ k : ℕ, ‖(w * p; p ^ 2)_k‖ ≤ C := fun k ↦ norm_qPochhammer_le (w * p) hp2 k
  have hz : ∀ k : ℕ, ‖w * p ^ (2 * k)‖ ≤ 1 := fun k ↦ by
    rw [norm_mul, norm_pow]
    calc ‖w‖ * ‖p‖ ^ (2 * k) ≤ 1 * 1 :=
          mul_le_mul hw (pow_le_one₀ h0 hp.le) (pow_nonneg h0 _) zero_le_one
      _ = 1 := one_mul 1
  set f : ℕ → ℕ → 𝕜 := fun k j ↦ (-1) ^ j * b j * (w * p ^ (2 * k)) ^ j with hf
  set S : ℕ → 𝕜 := fun k ↦ ∑' j, f k j with hS
  have hfn : ∀ k j, ‖f k j‖ ≤ ‖b j‖ := fun k j ↦ by
    simp only [hf, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hz' := hz k
    rw [norm_mul, norm_pow] at hz'
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (mul_nonneg hw0 (pow_nonneg h0 _)) hz')
  have hfs : ∀ k, Summable (f k) := fun k ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfn k) hb)
  have hSb : ∀ k, ‖S k‖ ≤ ∑' j, ‖b j‖ := fun k ↦ tsum_of_norm_bounded hb.hasSum (hfn k)
  have hstep : ∀ k, S k = b 0 * (1 + t * (w * p ^ (2 * k))) - b 1 * (w * p ^ (2 * k)) -
      t * (w * p ^ (2 * k)) * (1 - p * (w * p ^ (2 * k))) * S (k + 1) := by
    intro k
    have e2 := (hfs k).sum_add_tsum_nat_add 2
    have e1 := (hfs (k + 1)).sum_add_tsum_nat_add 1
    have s1 := (summable_nat_add_iff 1).2 (hfs (k + 1))
    have key : ∀ j, f k (j + 2) = t * p * (w * p ^ (2 * k)) ^ 2 * f (k + 1) j -
        t * (w * p ^ (2 * k)) * f (k + 1) (j + 1) := by
      intro j
      simp only [hf, hrec j]
      ring
    have e3 : ∑' j, f k (j + 2) = t * p * (w * p ^ (2 * k)) ^ 2 * S (k + 1) -
        t * (w * p ^ (2 * k)) * ∑' j, f (k + 1) (j + 1) := by
      rw [tsum_congr key, ((hfs (k + 1)).mul_left _).tsum_sub (s1.mul_left _), tsum_mul_left,
        tsum_mul_left]
    rw [e3] at e2
    simp only [sum_range_succ, range_one, sum_singleton] at e1 e2
    have f0 : f k 0 = b 0 := by simp [hf]
    have f0' : f (k + 1) 0 = b 0 := by simp [hf]
    have f1 : f k 1 = -(b 1 * (w * p ^ (2 * k))) := by simp [hf]
    rw [f0'] at e1
    rw [f0, f1] at e2
    have e1' : ∑' j, f (k + 1) (j + 1) = S (k + 1) - b 0 := by rw [hS]; linear_combination e1
    rw [e1'] at e2
    rw [hS] at e2 ⊢
    linear_combination -e2
  set E : ℕ → 𝕜 := fun k ↦ (-(t * w)) ^ k * p ^ (k * (k - 1)) * (w * p; p ^ 2)_k with hE
  have hpoch : ∀ k : ℕ, (w * p; p ^ 2)_(k + 1) = (w * p; p ^ 2)_k * (1 - w * p * p ^ (2 * k)) :=
    fun k ↦ by rw [qPochhammer_succ', ← pow_mul]
  have hEsucc : ∀ k, E (k + 1) =
      E k * (-(t * (w * p ^ (2 * k)) * (1 - p * (w * p ^ (2 * k))))) := by
    intro k
    have hexp : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [hE]
    rw [hpoch k, hexp, pow_add, pow_succ]
    ring
  have hind : ∀ K, S 0 = b 0 * ∑ k ∈ range K, E k * (1 + t * w * p ^ (2 * k)) -
      b 1 * w * ∑ k ∈ range K, E k * p ^ (2 * k) + E K * S K := by
    intro K
    induction K with
    | zero => simp [hE, qPochhammer_zero]
    | succ K ih =>
      rw [ih, sum_range_succ, sum_range_succ, hEsucc K, hstep K]
      ring
  have hEs : Summable fun k ↦ ‖E k‖ :=
    summable_norm_pow_mul_pow_mul hp (-(t * w)) (e := fun k ↦ k * (k - 1))
      (fun k ↦ by rw [Nat.choose_two_right]; exact Nat.div_le_self _ _) hC
  have hp2k : ∀ k : ℕ, ‖p ^ (2 * k)‖ ≤ 1 := fun k ↦ by
    rw [norm_pow]; exact pow_le_one₀ h0 hp.le
  have hE1 : Summable fun k ↦ E k * (1 + t * w * p ^ (2 * k)) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hEs.mul_right (1 + ‖t‖ * ‖w‖)))
    rw [norm_mul]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have h1 := hp2k k
    have h2 := mul_nonneg (norm_nonneg t) hw0
    have h3 := norm_nonneg (p ^ (2 * k))
    nlinarith
  have hE2 : Summable fun k ↦ E k * p ^ (2 * k) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hEs)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hp2k k)
  have hlim0 : Tendsto (fun K ↦ E K * S K) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun K ↦ ‖E K‖ * ∑' j, ‖b j‖) (fun K ↦ ?_) ?_
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hSb K) (norm_nonneg _)
    · simpa using hEs.tendsto_atTop_zero.mul_const (∑' j, ‖b j‖)
  have hlim := ((hE1.hasSum.tendsto_sum_nat.const_mul (b 0)).sub
    (hE2.hasSum.tendsto_sum_nat.const_mul (b 1 * w))).add hlim0
  have hS0 : S 0 = ∑' j, (-1) ^ j * w ^ j * b j := by
    simp only [hS, hf, mul_zero, pow_zero, mul_one]
    exact tsum_congr fun j ↦ by ring
  refine ⟨hEs, ?_⟩
  rw [← hS0]
  have := tendsto_nhds_unique (tendsto_const_nhds (x := S 0) (f := (atTop : Filter ℕ)))
    (hlim.congr fun K ↦ (hind K).symm)
  rw [this, add_zero]

end QSeries.Analytic
