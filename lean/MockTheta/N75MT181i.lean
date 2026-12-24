module

public import MockTheta.N75MT181h
public import MockTheta.N69CP174
import Mathlib.Tactic

/-!
# v178 Theorem 181: reindexing

* `|c_j(g)| ≤ C_j·t^{J₁}·e^{|b|j·gt}` for `j > NJ₁` (`n75_m_c_le`);
* `Σ_{r<N} (−1)^J Σ_{m<J} (−1)^m g_r(m − J) = Σ_{j=1}^{NJ} c_j(g)` (`n75_m_neg_sum`);
* `I_g = Σ_{r<N} Σ_{k≥0} (−1)^k g_r(k)` (`n75_m_I_eq`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- The constant `C_j = 2e^{|E₀(j)|}·2^{j−1}(j−1)^{⌊(j−1+M)/N⌋}`. -/
def n75_m_Cj (M : ℕ) (α δ : ℤ) (j : ℕ) : ℝ :=
  2 * Real.exp |((n75_E0 α δ j : ℤ) : ℝ)| *
    (2 ^ (j - 1) * ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M)))

lemma n75_m_Cj_nonneg (M : ℕ) (α δ : ℤ) (j : ℕ) : 0 ≤ n75_m_Cj M α δ j := by
  unfold n75_m_Cj; positivity

/-- `|c_j(g)| ≤ C_j·t^{J₁}·e^{|b|j·gt}` for `j > NJ₁`. -/
lemma n75_m_c_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {σ : ℂ} (hσ : ‖σ‖ = 1)
    {J₁ j : ℕ} (hj : 2 * M * J₁ < j) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g : ℕ) :
    ‖n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j‖ ≤
      n75_m_Cj M α δ j * t ^ J₁ * Real.exp (|(b : ℝ)| * j * (g * t)) := by
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hb := (n69_c_lemmaP174 hζ hM).2.1.1 t ht (j - 1)
  have hexp : J₁ ≤ (j - 1 + M) / (2 * M) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : 2 * M * J₁ = J₁ * (2 * M) := by ring
    omega
  have htJ : t ^ ((j - 1 + M) / (2 * M)) ≤ t ^ J₁ := pow_le_pow_of_le_one ht.le ht1 hexp
  unfold n75_c
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hσ, one_pow, mul_one, n75_norm_zpow hζ1]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have hq : Real.exp (-(((n75_E0 α δ j - b * j * g : ℤ) : ℝ) * t)) ≤
      Real.exp |((n75_E0 α δ j : ℤ) : ℝ)| * Real.exp (|(b : ℝ)| * j * (g * t)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    have h1 : -((n75_E0 α δ j : ℝ) * t) ≤ |(n75_E0 α δ j : ℝ)| := by
      have := neg_abs_le (n75_E0 α δ j : ℝ)
      have := abs_nonneg (n75_E0 α δ j : ℝ)
      nlinarith
    have h3 : (b : ℝ) * j * g * t ≤ |(b : ℝ)| * j * (g * t) := by
      have : (0 : ℝ) ≤ j * (g * t) := by positivity
      have := le_abs_self (b : ℝ)
      nlinarith
    linarith
  calc 2 * Real.exp (-(((n75_E0 α δ j - b * j * g : ℤ) : ℝ) * t)) *
        ‖qPochhammer (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ))) (j - 1)‖
      ≤ 2 * (Real.exp |((n75_E0 α δ j : ℤ) : ℝ)| * Real.exp (|(b : ℝ)| * j * (g * t))) *
        (2 ^ (j - 1) * ((j - 1 : ℕ) : ℝ) ^ ((j - 1 + M) / (2 * M)) * t ^ J₁) := by
        gcongr
        exact hb.trans (by gcongr)
    _ = _ := by unfold n75_m_Cj; ring

/-- `Σ_{i<NJ} f(i) = Σ_{m<J} Σ_{r<N} f(Nm + r)`. -/
lemma n75_m_sum_range_mul (f : ℕ → ℂ) (N J : ℕ) :
    ∑ i ∈ Finset.range (N * J), f i = ∑ m ∈ Finset.range J, ∑ r ∈ Finset.range N, f (N * m + r)
    := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_add]

/-- The terms at negative indices. -/
lemma n75_m_neg_sum (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : Odd α) (hδ : Odd δ)
    {σ : ℂ} (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) (g J : ℕ) :
    ∑ r ∈ Finset.range (2 * M), (-1) ^ J * ∑ m ∈ Finset.range J,
        (-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J) =
      ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j := by
  set c := fun j ↦ n75_c α δ b σ (ζ * cexp (-(t : ℂ))) g j with hc
  -- each term is a `c_j`
  have hterm : ∀ r ∈ Finset.range (2 * M), ∀ m ∈ Finset.range J,
      (-1) ^ J * ((-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J)) =
        c (2 * M * (J - m) - r) := by
    intro r hr m hm
    rw [Finset.mem_range] at hr hm
    have hpos : 0 < 2 * M * (J - m) - r := by
      have : 2 * M ≤ 2 * M * (J - m) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hk : 2 * (M : ℤ) * ((m : ℤ) - J) + r = -((2 * M * (J - m) - r : ℕ) : ℤ) := by
      have h1 : r ≤ 2 * M * (J - m) := by
        have : 2 * M ≤ 2 * M * (J - m) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hm.le]
      push_cast; ring
    have h := n75_m_G_neg (b := b) hζ hM hα hδ hσ ht g r hpos hk
    rw [hc]
    simp only
    rw [← h]
    have e : (((m : ℤ) - J : ℤ) : ℂ) = (m : ℂ) - J := by push_cast; ring
    rw [e]
    have hz : ((-1 : ℂ) ^ ((m : ℤ) - J)) = (-1) ^ J * (-1) ^ m := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
      have h1 : ((-1 : ℂ) ^ J) * (-1) ^ J = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [div_eq_iff (pow_ne_zero _ (by norm_num))]
      linear_combination (-(-1 : ℂ) ^ m) * h1
    rw [hz]; try ring
  have step1 : ∑ r ∈ Finset.range (2 * M), (-1) ^ J * ∑ m ∈ Finset.range J,
        (-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J) =
      ∑ r ∈ Finset.range (2 * M), ∑ m ∈ Finset.range J, c (2 * M * (J - m) - r) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ hterm r hr m hm
  -- reindex
  rw [step1, Finset.sum_comm]
  have h1 : ∀ m ∈ Finset.range J, ∑ r ∈ Finset.range (2 * M), c (2 * M * (J - m) - r) =
      ∑ r ∈ Finset.range (2 * M), c (2 * M * (J - 1 - m) + r + 1) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← Finset.sum_range_reflect (fun r ↦ c (2 * M * (J - 1 - m) + r + 1))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    congr 1
    have e : J - m = (J - 1 - m) + 1 := by omega
    rw [e, Nat.mul_succ]
    omega
  rw [Finset.sum_congr rfl h1]
  have hrefl := Finset.sum_range_reflect (fun m ↦ ∑ r ∈ Finset.range (2 * M),
    c (2 * M * m + r + 1)) J
  rw [hrefl]
  rw [← n75_m_sum_range_mul (fun i ↦ c (i + 1)) (2 * M) J]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' c 0 (2 * M * J) 1]
  rfl

end MockTheta.N75
