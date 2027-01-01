module

public import QSeries.Analytic.DiscTsumHolo
public import MockTheta.N73AObsF1
import Mathlib.Tactic

/-!
# The series of Theorem 342 and Corollary 161 of v292 as holomorphic functions on the disc

Notation of v292 §0: `G(q) = Σ q^{j²}/(q; q)_j`, `H(q) = Σ q^{j²+j}/(q; q)_j`,
`L(q) = Σ_{k≥0} q^{2k²+2k}/((q²; q²)_k(1 − q^{2k+1}))`, `A`, `B` the false theta functions
(`N73.n73a_falseA`, `N73.n73a_falseB`), and the cone sums `T₀`, `T₁` in the form
`U₀ = Q^{1/2}T₀ = Σ_{j>m≥0} Q^{(j²+2jm+j−m²−m)/2}/(Q; Q)_j`, `U₁ = Q^{1/2}T₁` (with `+m` in the
exponent), which are power series in `Q` with integer exponents.

* `n77_al2_D`: `𝔡(q) = [−U₀H + GH + GU₁]/(−q; q)_∞ − G·A(q²) + q·H·B(q²)` (v292 §4);
* `n77_al2_K`: `𝔎(q) = L(q) − ½[H(q²)A(q) + G(q²)B(q)]` (v292 §4);
* `n77_al2_D_diff`, `n77_al2_K_diff`: both are holomorphic on the unit disc.
-/

@[expose] public section

open Complex Set Filter Topology Metric Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.N26 MockTheta.N73

/-- `G(q) = Σ q^{j²}/(q; q)_j`. -/
def n77_al2_G (q : ℂ) : ℂ := ∑' j : ℕ, q ^ (j ^ 2) / (q; q)_j

/-- `H(q) = Σ q^{j²+j}/(q; q)_j`. -/
def n77_al2_H (q : ℂ) : ℂ := ∑' j : ℕ, q ^ (j ^ 2 + j) / (q; q)_j

/-- `L(q) = Σ q^{2k²+2k}/((q²; q²)_k(1 − q^{2k+1}))`, the left side of Theorem 342. -/
def n77_al2_L (q : ℂ) : ℂ :=
  ∑' k : ℕ, q ^ (2 * k ^ 2 + 2 * k) / ((q ^ 2; q ^ 2)_k * (1 - q ^ (2 * k + 1)))

/-- `U₀ = Σ_{j>m≥0} q^{(j²+2jm+j−m²−m)/2}/(q; q)_j` (`= Q^{1/2}T₀`). -/
def n77_al2_U0 (q : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j, q ^ ((j ^ 2 + 2 * j * m + j - m ^ 2 - m) / 2) / (q; q)_j

/-- `U₁ = Σ_{j>m≥0} q^{(j²+2jm+j−m²−m)/2+m}/(q; q)_j` (`= Q^{1/2}T₁`). -/
def n77_al2_U1 (q : ℂ) : ℂ :=
  ∑' j : ℕ, ∑ m ∈ range j, q ^ ((j ^ 2 + 2 * j * m + j - m ^ 2 - m) / 2 + m) / (q; q)_j

/-- `𝔡(q) = [−U₀H + GH + GU₁]/(−q; q)_∞ − G·A(q²) + q·H·B(q²)`. -/
def n77_al2_D (q : ℂ) : ℂ :=
  (-(n77_al2_U0 q * n77_al2_H q) + n77_al2_G q * n77_al2_H q + n77_al2_G q * n77_al2_U1 q) /
      (-q; q)_∞ - n77_al2_G q * n73a_falseA (q ^ 2) + q * n77_al2_H q * n73a_falseB (q ^ 2)

/-- `𝔎(q) = L(q) − ½[H(q²)A(q) + G(q²)B(q)]`. -/
def n77_al2_K (q : ℂ) : ℂ :=
  n77_al2_L q - (n77_al2_H (q ^ 2) * n73a_falseA q + n77_al2_G (q ^ 2) * n73a_falseB q) / 2

/-! ### Holomorphy -/

lemma n77_al2_poch_diff (j : ℕ) : Differentiable ℂ fun q : ℂ ↦ (q; q)_j := by
  simp only [qPochhammer]; fun_prop

lemma n77_al2_term_diff (n j : ℕ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ q ^ n / (q; q)_j) (ball 0 1) := fun q hq ↦
  ((differentiableAt_pow n).div (n77_al2_poch_diff j q)
    (qPochhammer_self_ne_zero (mem_ball_zero_iff.1 hq) j)).differentiableWithinAt

lemma n77_al2_choose_le_sq (j : ℕ) : j.choose 2 ≤ j ^ 2 := by
  rw [Nat.choose_two_right]
  refine (Nat.div_le_self _ _).trans ?_
  rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma n77_al2_choose_le_cone {j m : ℕ} (hm : m < j) :
    j.choose 2 ≤ (j ^ 2 + 2 * j * m + j - m ^ 2 - m) / 2 := by
  rw [Nat.choose_two_right, Nat.sub_sub]
  refine Nat.div_le_div_right (Nat.le_sub_of_add_le ?_)
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- A bound `‖f_j(q)‖ ≤ ρ^{C(j,2)}·Rʲ/c` with summable majorant. -/
lemma n77_al2_summable_maj {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (R c : ℝ) :
    Summable fun j : ℕ ↦ ρ ^ j.choose 2 * R ^ j / c :=
  (summable_pow_choose_two_mul_pow_of_nonneg hρ0 hρ R).div_const c

lemma n77_al2_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {a b : ℕ} (h : a ≤ b) :
    ρ ^ b ≤ ρ ^ a := pow_le_pow_of_le_one hρ0 hρ.le h

/-- Series `Σ_j q^{e_j}/(q; q)_j` with `e_j ≥ C(j, 2)` are holomorphic on the disc. -/
lemma n77_al2_diff_simple (e : ℕ → ℕ) (he : ∀ j, j.choose 2 ≤ e j) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' j : ℕ, q ^ e j / (q; q)_j) (ball 0 1) := by
  refine differentiableOn_tsum_unitDisc (fun j ↦ n77_al2_term_diff _ _) fun ρ hρ0 hρ ↦ ?_
  refine ⟨_, n77_al2_summable_maj hρ0 hρ 1 (qPochhammerInf ‖ρ‖ ‖ρ‖), fun j q hq ↦ ?_⟩
  have hP := qPochhammerInf_disc_real_pos hρ0 hρ
  refine (norm_pow_div_qPochhammer_disc_le hρ0 hρ hq _ _).trans ?_
  rw [one_pow, mul_one]
  exact div_le_div_of_nonneg_right (n77_al2_pow_le hρ0 hρ (he j)) hP.le

/-- Cone series `Σ_j Σ_{m<j} q^{e_{jm}}/(q; q)_j` with `e_{jm} ≥ C(j, 2)` are holomorphic. -/
lemma n77_al2_diff_cone (e : ℕ → ℕ → ℕ) (he : ∀ j m, m < j → j.choose 2 ≤ e j m) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' j : ℕ, ∑ m ∈ range j, q ^ e j m / (q; q)_j)
      (ball 0 1) := by
  refine differentiableOn_tsum_unitDisc (fun j ↦ ?_) fun ρ hρ0 hρ ↦ ?_
  · exact DifferentiableOn.fun_sum fun m _ ↦ n77_al2_term_diff _ _
  refine ⟨_, n77_al2_summable_maj hρ0 hρ 2 (qPochhammerInf ‖ρ‖ ‖ρ‖), fun j q hq ↦ ?_⟩
  have hP := qPochhammerInf_disc_real_pos hρ0 hρ
  calc ‖∑ m ∈ range j, q ^ e j m / (q; q)_j‖
      ≤ ∑ m ∈ range j, ρ ^ j.choose 2 / qPochhammerInf ‖ρ‖ ‖ρ‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm ↦ ?_)
        refine (norm_pow_div_qPochhammer_disc_le hρ0 hρ hq _ _).trans ?_
        exact div_le_div_of_nonneg_right
          (n77_al2_pow_le hρ0 hρ (he j m (mem_range.1 hm))) hP.le
    _ = j * (ρ ^ j.choose 2 / qPochhammerInf ‖ρ‖ ‖ρ‖) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 ^ j * (ρ ^ j.choose 2 / qPochhammerInf ‖ρ‖ ‖ρ‖) := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self).le
    _ = ρ ^ j.choose 2 * 2 ^ j / qPochhammerInf ‖ρ‖ ‖ρ‖ := by ring

lemma n77_al2_G_diff : DifferentiableOn ℂ n77_al2_G (ball 0 1) :=
  n77_al2_diff_simple (fun j ↦ j ^ 2) n77_al2_choose_le_sq

lemma n77_al2_H_diff : DifferentiableOn ℂ n77_al2_H (ball 0 1) :=
  n77_al2_diff_simple (fun j ↦ j ^ 2 + j) fun j ↦ (n77_al2_choose_le_sq j).trans (by omega)

lemma n77_al2_U0_diff : DifferentiableOn ℂ n77_al2_U0 (ball 0 1) :=
  n77_al2_diff_cone _ fun _ _ hm ↦ n77_al2_choose_le_cone hm

lemma n77_al2_U1_diff : DifferentiableOn ℂ n77_al2_U1 (ball 0 1) :=
  n77_al2_diff_cone _ fun _ _ hm ↦ (n77_al2_choose_le_cone hm).trans (by omega)

lemma n77_al2_one_sub_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) : 1 - q ^ n ≠ 0 := by
  intro h
  have h1 : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hn
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

lemma n77_al2_L_diff : DifferentiableOn ℂ n77_al2_L (ball 0 1) := by
  refine differentiableOn_tsum_unitDisc (fun k q hq ↦ ?_) fun ρ hρ0 hρ ↦ ?_
  · have hq1 := mem_ball_zero_iff.1 hq
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq1 two_ne_zero
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_pow _).div ?_ (mul_ne_zero (qPochhammer_self_ne_zero hq2 k)
      (n77_al2_one_sub_ne hq1 _ (by omega)))
    have hp : DifferentiableAt ℂ (fun q : ℂ ↦ (q ^ 2; q ^ 2)_k * (1 - q ^ (2 * k + 1))) q := by
      simp only [qPochhammer]; fun_prop
    exact hp
  have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0 hρ two_ne_zero
  have hP := qPochhammerInf_disc_real_pos (sq_nonneg ρ) hρ2
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨_, n77_al2_summable_maj hρ0 hρ 1 (qPochhammerInf ‖ρ ^ 2‖ ‖ρ ^ 2‖ * (1 - ρ)),
    fun k q hq ↦ ?_⟩
  have hq2 : ‖q ^ 2‖ ≤ ρ ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hl := qPochhammerInf_le_norm_qPochhammer_of_norm_le (sq_nonneg ρ) hρ2 hq2 k
  have hd : 1 - ρ ≤ ‖1 - q ^ (2 * k + 1)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (q ^ (2 * k + 1))
    rw [norm_one, norm_pow] at h
    have : ‖q‖ ^ (2 * k + 1) ≤ ρ := by
      calc ‖q‖ ^ (2 * k + 1) ≤ ‖q‖ ^ 1 :=
            pow_le_pow_of_le_one (norm_nonneg _) (hq.trans hρ.le) (by omega)
        _ ≤ ρ := by rw [pow_one]; exact hq
    linarith
  rw [norm_div, norm_mul, norm_pow, one_pow, mul_one]
  have hnum : ‖q‖ ^ (2 * k ^ 2 + 2 * k) ≤ ρ ^ k.choose 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hq _).trans
      (n77_al2_pow_le hρ0 hρ ((n77_al2_choose_le_sq k).trans (by nlinarith)))
  exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul hl hd h1ρ.le (norm_nonneg _))

/-- False theta series `Σ_n c_n q^{e_n}` with `|c_n| ≤ 1`, `n ≤ e_n + 120` are holomorphic. -/
lemma n77_al2_diff_false (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (e : ℕ → ℕ)
    (he : ∀ n, n - 120 ≤ e n) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, c n * q ^ e n) (ball 0 1) := by
  refine differentiableOn_tsum_unitDisc (fun n ↦ (by fun_prop : Differentiable ℂ
    fun q : ℂ ↦ c n * q ^ e n).differentiableOn) fun ρ hρ0 hρ ↦ ?_
  refine ⟨fun n ↦ ρ ^ (n - 120), ?_, fun n q hq ↦ ?_⟩
  · refine (summable_nat_add_iff 120).1 ?_
    simp only [Nat.add_sub_cancel]
    exact summable_geometric_of_lt_one hρ0 hρ
  · rw [norm_mul, norm_pow]
    calc ‖c n‖ * ‖q‖ ^ e n ≤ 1 * ρ ^ e n :=
          mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg _) hq _) (by positivity) zero_le_one
      _ ≤ ρ ^ (n - 120) := by rw [one_mul]; exact n77_al2_pow_le hρ0 hρ (he n)

lemma n77_al2_exp_false (n d : ℕ) (hd : d ≤ 121 * 121 - 121 * 120) :
    n - 120 ≤ (n ^ 2 - d) / 120 := by
  rcases le_or_gt n 120 with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  · refine (Nat.sub_le _ _).trans ((Nat.le_div_iff_mul_le (by norm_num)).2
      (Nat.le_sub_of_add_le ?_))
    nlinarith

lemma n77_al2_A_diff : DifferentiableOn ℂ n73a_falseA (ball 0 1) := by
  have h := n77_al2_diff_false (fun n : ℕ ↦ (n26_p4_chiA n : ℂ))
    (fun n ↦ by unfold n26_p4_chiA; split_ifs <;> simp)
    (fun n ↦ (n ^ 2 - 1) / 120) fun n ↦ n77_al2_exp_false n 1 (by norm_num)
  exact h.congr fun q _ ↦ rfl

lemma n77_al2_B_diff : DifferentiableOn ℂ n73a_falseB (ball 0 1) := by
  have h := n77_al2_diff_false (fun n : ℕ ↦ (n26_p4_chiB n : ℂ))
    (fun n ↦ by unfold n26_p4_chiB; split_ifs <;> simp)
    (fun n ↦ (n ^ 2 - 49) / 120) fun n ↦ n77_al2_exp_false n 49 (by norm_num)
  exact h.congr fun q _ ↦ rfl

lemma n77_al2_sq_mapsTo : MapsTo (fun q : ℂ ↦ q ^ 2) (ball 0 1) (ball 0 1) := fun q hq ↦ by
  rw [mem_ball_zero_iff] at hq ⊢
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero

lemma n77_al2_comp_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    DifferentiableOn ℂ (fun q ↦ f (q ^ 2)) (ball 0 1) :=
  hf.comp (differentiable_pow 2).differentiableOn n77_al2_sq_mapsTo

/-- `𝔡` is holomorphic on the unit disc. -/
theorem n77_al2_D_diff : DifferentiableOn ℂ n77_al2_D (ball 0 1) := by
  have hN := differentiableOn_qPochhammerInf_neg
  have hne : ∀ q ∈ ball (0 : ℂ) 1, (-q; q)_∞ ≠ 0 := fun q hq ↦
    qPochhammerInf_neg_ne_zero (mem_ball_zero_iff.1 hq)
  unfold n77_al2_D
  refine ((((((n77_al2_U0_diff.mul n77_al2_H_diff).neg.add
    (n77_al2_G_diff.mul n77_al2_H_diff)).add (n77_al2_G_diff.mul n77_al2_U1_diff)).div hN
    hne).sub (n77_al2_G_diff.mul (n77_al2_comp_sq n77_al2_A_diff))).add
    ((differentiableOn_id.mul n77_al2_H_diff).mul (n77_al2_comp_sq n77_al2_B_diff)))

/-- `𝔎` is holomorphic on the unit disc. -/
theorem n77_al2_K_diff : DifferentiableOn ℂ n77_al2_K (ball 0 1) := by
  unfold n77_al2_K
  exact n77_al2_L_diff.sub ((((n77_al2_comp_sq n77_al2_H_diff).mul n77_al2_A_diff).add
    ((n77_al2_comp_sq n77_al2_G_diff).mul n77_al2_B_diff)).div_const 2)

end MockTheta.N77
