module

public import MockTheta.N75MT181k
public import MockTheta.N75ET184
import Mathlib.Tactic

/-!
# v179 Theorem 183 (a) and the one-variable part of Theorem 184

From Theorem 181 of v178 at `b = 0`, `g = 0`: if `W(α) < 0` then `I = −Σ_{j=1}^{NJ} c_j + O(t^J)`
(`n75_m_thm183a`, the hypothesis `n75_H183a`), and hence the radial limit and the expansion of
`I` (`n75_m_thm184_one`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ : ℤ}

/-- `e^{−a/t} ≤ C·t^n` for `a > 0`, `0 < t`. -/
lemma n75_m_exp_neg_div_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → Real.exp (-(a / t)) ≤ C * t ^ n := by
  refine ⟨n.factorial / a ^ n, by positivity, fun t ht ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := a / t) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : n.factorial / a ^ n * t ^ n * (a / t) ^ n / n.factorial = 1 := by
    rw [div_pow]; field_simp
  calc (1 : ℝ) = n.factorial / a ^ n * t ^ n * ((a / t) ^ n / n.factorial) := by
        rw [← e]; ring
    _ ≤ n.factorial / a ^ n * t ^ n * Real.exp (a / t) := by gcongr

lemma n75_m_W_zero (α : ℤ) (V : ℝ) : n75_W α 0 V + n75_κ0 α = n75_Walpha α := by
  unfold n75_W n75_Walpha
  congr 3
  funext U
  simp

/-- **Theorem 183 (a) of v179** (one variable): if `W(α) < 0`, then for every `J ≥ 0`
`I = −Σ_{j=1}^{NJ} c_j + O(t^J)`, `I = Σ_h σ^h q^{(αh²+δh)/2}/(−q)_h`,
`c_j = 2σ^j q^{((α−1)j²−(δ−1)j)/2}(−q)_{j−1}`.

Scope: `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `0 < t ≤ 1`; `α ≥ 1`
odd, `δ` odd, `σ = ±1` (stated as `σ² = 1`) as in the notation of v178; `W(α)` is `n75_Walpha`;
the statement is the hypothesis `n75_H183a` of Theorem 184. The bounds on `c_j` of the theorem
are `n75_thm183_bounds`; part (b) (two variables) is not formalised.
[formalises: v179 Theorem 183 (a)] -/
theorem n75_m_thm183a (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α) (hα : Odd α)
    (hδ : Odd δ) {σ : ℂ} (hσ : σ ^ 2 = 1) (hW : n75_Walpha α < 0) : n75_H183a M ζ α δ σ := by
  intro J
  obtain ⟨C, C₁, p, hC⟩ := n75_m_thm181 (b := 0) hζ hM hα1 hα hδ hσ (J + 1) (by omega)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set a : ℝ := -n75_Walpha α / (2 * M : ℝ) ^ 2 with ha
  have ha0 : 0 < a := by rw [ha]; apply div_pos (by linarith) (by positivity)
  obtain ⟨Ce, hCe0, hCe⟩ := n75_m_exp_neg_div_le ha0 (J + p)
  set Cx : ℝ := ∑ j ∈ Ioc (2 * M * J) (2 * M * (J + 1)), n75_m_Cj M α δ j with hCx
  have hCx0 : 0 ≤ Cx := Finset.sum_nonneg fun j _ ↦ n75_m_Cj_nonneg M α δ j
  refine ⟨|C| + |C| * Ce + Cx, fun t ht ht1 ↦ ?_⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  have h1 := hC t ht ht1 0
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, Real.exp_zero, mul_one,
    Nat.add_sub_cancel] at h1
  rw [n75_m_W_zero] at h1
  have hexp : Real.exp (n75_Walpha α / ((2 * M : ℝ) ^ 2 * t)) ≤ Ce * t ^ (J + p) := by
    have e : n75_Walpha α / ((2 * M : ℝ) ^ 2 * t) = -(a / t) := by
      rw [ha]; field_simp
    rw [e]; exact hCe t ht
  have htp : C / t ^ p * Real.exp (n75_Walpha α / ((2 * M : ℝ) ^ 2 * t)) ≤ |C| * Ce * t ^ J := by
    calc C / t ^ p * Real.exp (n75_Walpha α / ((2 * M : ℝ) ^ 2 * t))
        ≤ |C| / t ^ p * (Ce * t ^ (J + p)) := by
          gcongr
          · exact le_abs_self C
      _ = _ := by rw [pow_add]; field_simp
  have hsplit : ∑ j ∈ Icc 1 (2 * M * (J + 1)), n75_c α δ 0 σ q 0 j =
      ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j +
        ∑ j ∈ Ioc (2 * M * J) (2 * M * (J + 1)), n75_c α δ 0 σ q 0 j := by
    have e : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n ↦ by ext x; simp; omega
    rw [e, e, Finset.sum_Ioc_consecutive _ (Nat.zero_le _)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hextra : ‖∑ j ∈ Ioc (2 * M * J) (2 * M * (J + 1)), n75_c α δ 0 σ q 0 j‖ ≤ Cx * t ^ J := by
    refine (norm_sum_le _ _).trans ?_
    rw [hCx, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ioc] at hj
    have h := n75_m_c_le (α := α) (δ := δ) (b := 0) hζ hM (n75_m_norm_sigma hσ) hj.1 ht ht1 0
    simpa using h
  have e : n75_I α δ 0 σ q 0 + ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ 0 σ q 0 j =
      (n75_I α δ 0 σ q 0 + ∑ j ∈ Icc 1 (2 * M * (J + 1)), n75_c α δ 0 σ q 0 j) -
        ∑ j ∈ Ioc (2 * M * J) (2 * M * (J + 1)), n75_c α δ 0 σ q 0 j := by
    rw [hsplit]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have hCJ : C * t ^ J ≤ |C| * t ^ J := by gcongr; exact le_abs_self C
  have : 0 ≤ t ^ J := by positivity
  nlinarith

/-- **v179 Theorem 184, one variable**: if `W(α) < 0`, then
`I(ζe^{−t}) → −2·Σ_{j=1}^{M} σ^j ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}`, and `I(ζe^{−t})` has an
asymptotic expansion `Σ_n a_n t^n` to all orders.

Scope: as in `n75_m_thm183a` (`α ≥ 1` odd, `δ` odd, `σ = ±1`), with Theorem 183 (a) proved.
Not formalised: the two-variable statements of Theorem 184 (they need Theorem 183 (b); see
`n75_thm184`), and that `a_n` is the coefficient of the formal series `−Σ c_j` (the expansion
is shown to exist).
[formalises: v179 Theorem 184 (one variable)] -/
theorem n75_m_thm184_one (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α)
    (hα : Odd α) (hδ : Odd δ) {σ : ℂ} (hσ : σ ^ 2 = 1) (hW : n75_Walpha α < 0) :
    Tendsto (fun t : ℝ ↦ n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0) (𝓝[>] 0)
      (𝓝 (-2 * ∑ j ∈ Icc 1 M, σ ^ j * ζ ^ n75_E0 α δ j * qPochhammer (-ζ) ζ (j - 1))) ∧
    (∃ A : ℕ → ℂ, ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - ∑ k ∈ range J, A k * (t : ℂ) ^ k‖ ≤
        C * t ^ J) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h183a := n75_m_thm183a hζ hM hα1 hα hδ hσ hW
  have happ1 : ∀ J : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖n75_I α δ 0 σ (ζ * cexp (-(t : ℂ))) 0 - n75_P1 α δ σ ζ (2 * M * J) t‖ ≤ C * t ^ J := by
    intro J
    obtain ⟨C, hC⟩ := h183a J
    exact ⟨C, fun t ht ht1 ↦ by
      rw [n75_P1_eq α δ σ hζ0, sub_neg_eq_add]; exact hC t ht ht1⟩
  refine ⟨?_, expansion_of_entire_approx (fun J ↦ n75_P1_diff _ _ _ _ _) happ1⟩
  rw [← n75_P1_zero hζ hM]
  exact n75_lim_of_approx (P := fun J ↦ n75_P1 α δ σ ζ (2 * M * J))
    (fun J ↦ n75_P1_diff _ _ _ _ _) happ1

end MockTheta.N75
