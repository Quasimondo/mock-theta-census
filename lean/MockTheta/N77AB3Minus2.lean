module

public import MockTheta.N77AB3Minus
import Mathlib.Tactic

/-!
# The sector at `q = −1` for `g(n)` (v285 Theorem 329)

With `t = t_n`, `J = J(n)`, `Λ = √224`, `S_J(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j`
(`n77_ab3_sector_minus`):

  `|(t/2π)∫_{−Λ}^{Λ} g_i(τ)e^{nτ}dσ − (2/√3)^{1/2}Σ_{j<J} β_j𝔅_j(A₁, n)| ≤ Ct^{−k}e^{0.1265/t}`.

The model `S_J(τ)e^{nτ}` is used on `|σ| ≤ 8`; the pointwise bounds are Lemma P267 (b) of v217
(`σ ≤ 0`: `|g_i| ≤ Ct^{−2}e^{0.035/t}`; `σ ≥ 8`: one term), `n77_ab3_Rm_mid` (`0 ≤ σ ≤ 8`) and
`|S_J| ≤ (2/√3)^{1/2}K(1 + e)t^{−2}` for `σ ≤ 0`. The model integral is
`Σ_{j<J} β_j𝔅_j(A₁, n)` up to the arc of radius `√65·t` (`n77_ab3_seg_sum`), where
`Re(A₁/τ) + nt ≤ V/(2√65t) + V/(16t) ≤ 0.1265/t`.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V210 MockTheta.Z7 MockTheta.N71

/-- The four pointwise bounds of the sector at `q = −1`, with one constant. -/
lemma n77_ab3_minus_pts : ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → n71_f_t n ≤ ε₀ →
    (∀ σ, -√224 ≤ σ → σ ≤ 0 → ‖gc I (n71_tau (n71_f_t n) σ) * cexp (n * n71_tau (n71_f_t n) σ)‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n)) ∧
    (∀ σ, 8 ≤ σ → σ ≤ √224 → ‖gc I (n71_tau (n71_f_t n) σ) * cexp (n * n71_tau (n71_f_t n) σ)‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n)) ∧
    (∀ σ, -8 ≤ σ → σ ≤ 0 → ‖((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n),
        V190.bP j * bI V211.A1 n j (n71_tau (n71_f_t n) σ)‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n)) ∧
    (∀ σ, 0 ≤ σ → σ ≤ 8 → ‖gc I (n71_tau (n71_f_t n) σ) * cexp (n * n71_tau (n71_f_t n) σ) -
        ((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n),
          V190.bP j * bI V211.A1 n j (n71_tau (n71_f_t n) σ)‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (0.1265 / n71_f_t n)) := by
  obtain ⟨C₁, k₁, ε₁, hε₁, hC₁⟩ := n77_ab3_Rm_mid
  obtain ⟨C₂, hC₂⟩ := n71_a2_P267b2_224
  obtain ⟨C₃, hC₃⟩ := n71_a_P267b1_224 1
  obtain ⟨K, hK⟩ := n71_z_P271a
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  set s := √(2 / √3)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set CC := |C₁| + |C₂| + s * (K + |C₃|) + s * (K * (1 + Real.exp 1))
  refine ⟨CC, k₁ + 2, min ε₁ (1 / 75), by positivity, fun n hn htn ↦ ?_⟩
  set t := n71_f_t n
  set J := n71_f_J n
  have ht := n71_f_t_pos hn
  have ht1 : t ≤ ε₁ := htn.trans (min_le_left _ _)
  have ht75 : t ≤ 1 / 75 := htn.trans (min_le_right _ _)
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hnt : (n : ℝ) * t = Vcl / (16 * t) := n71_f_nt hn
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have hX0 : 0 ≤ Real.exp (0.1265 / t) := (Real.exp_pos _).le
  have hEn : ∀ σ : ℝ, ‖cexp (n * n71_tau t σ)‖ = Real.exp (Vcl / (16 * t)) := fun σ ↦ by
    rw [Complex.norm_exp, ← hnt]; congr 1; simp [n71_tau]
  have hpow : ∀ m, m ≤ k₁ + 2 → (1 / t) ^ m ≤ (1 / t) ^ (k₁ + 2) := fun m hm ↦
    pow_le_pow_right₀ h1t hm
  have hE16 : Real.exp (Vcl / (16 * t)) ≤ Real.exp (0.1265 / t) := by
    refine Real.exp_le_exp.2 ?_
    rw [show Vcl / (16 * t) = Vcl / 16 / t by ring]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hCC : ∀ x : ℝ, x ∈ ({|C₁|, |C₂|, s * (K + |C₃|), s * (K * (1 + Real.exp 1))} : Set ℝ) →
      x ≤ CC := by
    intro x hx
    have h1 : 0 ≤ s * (K + |C₃|) := by positivity
    have h2 : 0 ≤ s * (K * (1 + Real.exp 1)) := by positivity
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [CC] <;>
      linarith [abs_nonneg C₁, abs_nonneg C₂]
  have hbI : ∀ σ : ℝ, ∑ j ∈ Finset.range J, V190.bP j * bI V211.A1 n j (n71_tau t σ) =
      cexp (V211.A1 / n71_tau t σ) * cexp (n * n71_tau t σ) *
        ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j := fun σ ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [bI, Complex.exp_add]; push_cast; ring
  refine ⟨fun σ h1 h2 ↦ ?_, fun σ h1 h2 ↦ ?_, fun σ h1 h2 ↦ ?_, fun σ h1 h2 ↦ ?_⟩
  · -- `σ ≤ 0`
    have hg := hC₂ t σ ht (by linarith) h1 h2
    rw [norm_mul, hEn]
    have e1 : Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t)) ≤ Real.exp (0.1265 / t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      rw [show 0.035 / t + Vcl / (16 * t) = (0.035 + Vcl / 16) / t by rw [add_div]; ring]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    calc ‖gc I (n71_tau t σ)‖ * Real.exp (Vcl / (16 * t))
        ≤ |C₂| * (1 / t) ^ 2 * Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t)) := by
          gcongr
          refine hg.trans ?_
          rw [div_eq_mul_one_div C₂, ← one_div_pow]
          gcongr; exact le_abs_self _
      _ = |C₂| * (1 / t) ^ 2 * (Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t))) := by ring
      _ ≤ CC * (1 / t) ^ (k₁ + 2) * Real.exp (0.1265 / t) := by
          gcongr
          · exact hCC _ (by simp)
          · omega
  · -- `σ ≥ 8`
    obtain ⟨ε, hε, hg⟩ := hC₃ t σ ht ht75 (by linarith) h2
    have hτ : ‖n71_tau t σ‖ ≤ 15 * t := by
      rw [n71_f_norm_tau ht]
      have : √(1 + σ ^ 2) ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg 224]) h2
        rw [Real.sq_sqrt (by norm_num)] at this; nlinarith⟩
      nlinarith
    have hεb : ‖ε‖ ≤ |C₃| := by
      refine hε.trans ?_
      rw [pow_one]
      calc C₃ * ‖n71_tau t σ‖ ≤ |C₃| * ‖n71_tau t σ‖ := by gcongr; exact le_abs_self _
        _ ≤ |C₃| * 1 := by gcongr; linarith
        _ = |C₃| := mul_one _
    have hb0 : ‖V190.bP 0‖ ≤ K := by simpa using hK 0
    have ha := n71_f_a_le_dec (σ₁ := 8) (α := 8 / (2 * (1 + 8 ^ 2))) (by norm_num) h1 le_rfl
    have hE3 := n71_f_E3
    rw [hg, Finset.sum_range_one, pow_zero, mul_one, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hs0, hEn]
    have hA : ‖cexp (I * Vcl / (2 * n71_tau t σ))‖ ≤
        Real.exp (Vcl * (8 / (2 * (1 + 8 ^ 2))) / t) := by
      rw [show I * (Vcl : ℂ) / (2 * n71_tau t σ) = V211.A1 / n71_tau t σ by
        rw [V211.A1]; ring, n71_f_norm_expA ht]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right ha ht.le)
    have e1 : Real.exp (Vcl * (8 / (2 * (1 + 8 ^ 2))) / t) * Real.exp (Vcl / (16 * t)) ≤
        Real.exp (0.1265 / t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      rw [show Vcl * (8 / (2 * (1 + 8 ^ 2))) / t + Vcl / (16 * t) =
        (Vcl / 16 + Vcl * 8 / (2 * (1 + 8 ^ 2))) / t by ring]
      exact div_le_div_of_nonneg_right hE3 ht.le
    have hsum : ‖V190.bP 0 + ε‖ ≤ K + |C₃| := (norm_add_le _ _).trans (by linarith)
    calc ‖cexp (I * Vcl / (2 * n71_tau t σ))‖ * (s * ‖V190.bP 0 + ε‖) *
          Real.exp (Vcl / (16 * t))
        ≤ Real.exp (Vcl * (8 / (2 * (1 + 8 ^ 2))) / t) * (s * (K + |C₃|)) *
            Real.exp (Vcl / (16 * t)) := by gcongr
      _ = s * (K + |C₃|) * (Real.exp (Vcl * (8 / (2 * (1 + 8 ^ 2))) / t) *
            Real.exp (Vcl / (16 * t))) := by ring
      _ ≤ CC * (1 / t) ^ (k₁ + 2) * Real.exp (0.1265 / t) := by
          have h1' : 1 ≤ (1 / t) ^ (k₁ + 2) := one_le_pow₀ h1t
          have := hCC (s * (K + |C₃|)) (by simp)
          have h0 : 0 ≤ s * (K + |C₃|) := by positivity
          calc s * (K + |C₃|) * (Real.exp (Vcl * (8 / (2 * (1 + 8 ^ 2))) / t) *
                Real.exp (Vcl / (16 * t)))
              ≤ CC * 1 * Real.exp (0.1265 / t) := by
                rw [mul_one]; exact mul_le_mul this e1 (by positivity) (h0.trans this)
            _ ≤ _ := by gcongr
  · -- the model for `−8 ≤ σ ≤ 0`
    have hτn : ‖n71_tau t σ‖ ≤ √65 * t := by
      rw [n71_f_norm_tau ht, mul_comm]; gcongr; nlinarith
    have hP := n71_f_sum_le_t hK hn (by linarith) hτn
    rw [hbI, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, hEn,
      n71_f_norm_expA ht]
    have hA : Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith) (by positivity)) ht.le
    calc s * (Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t)) *
          ‖∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j‖)
        ≤ s * (1 * Real.exp (0.1265 / t) * (K * (1 + Real.exp 1) * (1 / t) ^ 2)) := by
          gcongr
      _ = s * (K * (1 + Real.exp 1)) * (1 / t) ^ 2 * Real.exp (0.1265 / t) := by ring
      _ ≤ CC * (1 / t) ^ (k₁ + 2) * Real.exp (0.1265 / t) := by
          gcongr
          · exact hCC _ (by simp)
          · omega
  · -- `0 ≤ σ ≤ 8`
    have h := hC₁ n hn ht1 σ h1 h2
    have e : gc I (n71_tau t σ) * cexp (n * n71_tau t σ) -
        ((s : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.bP j * bI V211.A1 n j (n71_tau t σ) =
        (gc I (n71_tau t σ) - ((s : ℝ) : ℂ) * cexp (V211.A1 / n71_tau t σ) *
          ∑ j ∈ Finset.range J, V190.bP j * n71_tau t σ ^ j) * cexp (n * n71_tau t σ) := by
      rw [hbI]; ring
    rw [e, norm_mul, hEn, ← hnt]
    refine h.trans ?_
    gcongr
    · exact (le_abs_self _).trans (hCC _ (by simp))
    · omega

end MockTheta.N77
