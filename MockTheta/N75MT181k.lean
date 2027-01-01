module

public import MockTheta.N75MT181j
import Mathlib.Tactic

/-!
# v178 Theorem 181: the alternating sum

`I_g + Σ_{j=1}^{NJ} c_j(g) = O(e^{C₁v}t^{J−1}) + O(t^{−p}e^{C₁v}e^{(W(V)+αΘ₀²/2−πΘ₀)/(N²t)})`
(`n75_m_thm181`), i.e. the hypothesis `n75_H181` of Theorems 184, 185 and 190.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N69 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

/-- **Theorem 181 of v178** (the alternating sum): for `J ≥ 1`, `g ≥ 0`, `v = gt`, `V = Nv`,
`I_g + Σ_{j=1}^{NJ} c_j(g) = R_g` with
`|R_g| ≤ C·e^{C₁v}·t^{J−1} + (C/t^p)·e^{C₁v}·exp((W(V) + αΘ₀²/2 − πΘ₀)/(N²t))`.

Scope: `ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`, `0 < t ≤ 1`;
`α ≥ 1` odd, `δ` odd, `σ = ±1` (stated as `σ² = 1`), `b` any integer; `I_g` (`n75_I`), `c_j(g)`
(`n75_c`), `W` (`n75_W`) and `αΘ₀²/2 − πΘ₀` (`n75_κ0`) as in the text; the statement is the
hypothesis `n75_H181` of Theorems 184, 185 and 190. The proof follows the text: the entire
functions `g_r(k)` (`n75_m_G`), the contour identity for `(−1)^k g_r(k)` on
`[−J − ½, K + ½] × [−Θ₀/(N²t), Θ₀/(N²t)]` (`n75_m_contour`), Lemma P172 (b), (c) and our weaker
form of (d) (`n75_m_P172d`, with `t^J/t^p` for `t^{J−1}`); the lost power of `t` is recovered by
running the contour with `J + p` in place of `J` and bounding `c_j(g)` for `NJ < j ≤ N(J + p)`
by `C·t^J·e^{C₁v}` as in Theorem 183 of v179. Not formalised: nothing.
[formalises: v178 Theorem 181] -/
theorem n75_m_thm181 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα1 : 1 ≤ α) (hα : Odd α)
    (hδ : Odd δ) {σ : ℂ} (hσ : σ ^ 2 = 1) : n75_H181 M ζ α δ b σ := by
  intro J₁ hJ₁
  obtain ⟨p', hP⟩ := n75_m_perr (δ := δ) (b := b) hζ hM hα1 hσ
  obtain ⟨C, c₁, p, hC, hB⟩ := hP (J₁ + p') (by omega)
  set J := J₁ + p' with hJ
  set Cx : ℝ := ∑ j ∈ Ioc (2 * M * J₁) (2 * M * J), n75_m_Cj M α δ j with hCx
  have hCx0 : 0 ≤ Cx := Finset.sum_nonneg fun j _ ↦ n75_m_Cj_nonneg M α δ j
  have hσ1 := n75_m_norm_sigma hσ
  refine ⟨2 * M * C + Cx, |c₁| + |(b : ℝ)| * (2 * M * J), p, fun t ht ht1 g ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hv : 0 ≤ (g : ℝ) * t := by positivity
  set q := ζ * cexp (-(t : ℂ)) with hq
  set W' := (n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t) with hW'
  set C₁ := |c₁| + |(b : ℝ)| * (2 * M * J) with hC₁
  set G := fun r ↦ n75_m_G M ζ α δ b σ t g r with hG
  set Neg := fun r : ℕ ↦ ∑ m ∈ Finset.range J, (-1) ^ m * G r ((m : ℂ) - J) with hNeg
  set T := fun r : ℕ ↦ ∑' k : ℕ, (-1) ^ k * G r k with hT
  have hI := n75_m_I_eq (b := b) hζ hM hα1 hα hδ hσ ht ht1 g
  have hNs := n75_m_neg_sum (b := b) hζ hM hα hδ hσ ht g J
  -- split the finite sum
  have hsplit : ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ b σ q g j =
      ∑ j ∈ Icc 1 (2 * M * J₁), n75_c α δ b σ q g j +
        ∑ j ∈ Ioc (2 * M * J₁) (2 * M * J), n75_c α δ b σ q g j := by
    have e : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n ↦ by ext x; simp; omega
    rw [e, e, Finset.sum_Ioc_consecutive _ (Nat.zero_le _)]
    exact Nat.mul_le_mul_left _ (by omega)
  -- the main part
  have hmain : n75_I α δ b σ q g + ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ b σ q g j =
      ∑ r ∈ Finset.range (2 * M), (-1) ^ J * (Neg r + (-1) ^ J * T r) := by
    rw [hI, ← hNs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : ((-1 : ℂ) ^ J) * (-1) ^ J = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [hNeg, hT, hG]
    linear_combination (-(∑' k : ℕ, (-1) ^ k * n75_m_G M ζ α δ b σ t g r k)) * h1
  have hBt : ∀ r ∈ Finset.range (2 * M), ‖(-1) ^ J * (Neg r + (-1) ^ J * T r)‖ ≤
      C * Real.exp (c₁ * (g * t)) * (t ^ (J₁ - 1) + 1 / t ^ p * Real.exp W') := by
    intro r hr
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h := hB t ht ht1 g r (Finset.mem_range.1 hr)
    have e : t ^ J / t ^ (p' + 1) = t ^ (J₁ - 1) := by
      rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
    rw [e] at h
    exact h
  have hmainle : ‖n75_I α δ b σ q g + ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ b σ q g j‖ ≤
      2 * M * (C * Real.exp (c₁ * (g * t)) * (t ^ (J₁ - 1) + 1 / t ^ p * Real.exp W')) := by
    rw [hmain]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hBt).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  -- the extra terms
  have hextra : ‖∑ j ∈ Ioc (2 * M * J₁) (2 * M * J), n75_c α δ b σ q g j‖ ≤
      Cx * t ^ (J₁ - 1) * Real.exp (|(b : ℝ)| * (2 * M * J) * (g * t)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [hCx, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ioc] at hj
    have h := n75_m_c_le (α := α) (δ := δ) (b := b) hζ hM hσ1 hj.1 ht ht1 g
    refine h.trans ?_
    have h1 : t ^ J₁ ≤ t ^ (J₁ - 1) := pow_le_pow_of_le_one ht.le ht1 (by omega)
    have h2 : Real.exp (|(b : ℝ)| * j * (g * t)) ≤
        Real.exp (|(b : ℝ)| * (2 * M * J) * (g * t)) := by
      gcongr
      exact_mod_cast hj.2
    have := n75_m_Cj_nonneg M α δ j
    gcongr
  -- combine
  have e1 : Real.exp (c₁ * (g * t)) ≤ Real.exp (C₁ * (g * t)) := by
    gcongr
    have : 0 ≤ |(b : ℝ)| * (2 * M * J) := by positivity
    linarith [le_abs_self c₁]
  have e2 : Real.exp (|(b : ℝ)| * (2 * M * J) * (g * t)) ≤ Real.exp (C₁ * (g * t)) := by
    gcongr
    linarith [abs_nonneg c₁]
  have hsum : n75_I α δ b σ q g + ∑ j ∈ Icc 1 (2 * M * J₁), n75_c α δ b σ q g j =
      (n75_I α δ b σ q g + ∑ j ∈ Icc 1 (2 * M * J), n75_c α δ b σ q g j) -
        ∑ j ∈ Ioc (2 * M * J₁) (2 * M * J), n75_c α δ b σ q g j := by
    rw [hsplit]; ring
  rw [hsum]
  refine (norm_sub_le _ _).trans ?_
  have ht1' : 0 ≤ t ^ (J₁ - 1) := by positivity
  have htp : 0 ≤ 1 / t ^ p * Real.exp W' := by positivity
  have htp1 : 1 ≤ 1 / t ^ p := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ ht.le ht1
  have hW0 : 0 ≤ Real.exp W' := (Real.exp_pos _).le
  have hE1 : 0 ≤ Real.exp (C₁ * (g * t)) := (Real.exp_pos _).le
  have hMC : 0 ≤ 2 * (M : ℝ) * C := by positivity
  calc _ ≤ 2 * M * (C * Real.exp (c₁ * (g * t)) * (t ^ (J₁ - 1) + 1 / t ^ p * Real.exp W')) +
        Cx * t ^ (J₁ - 1) * Real.exp (|(b : ℝ)| * (2 * M * J) * (g * t)) :=
        add_le_add hmainle hextra
    _ ≤ 2 * M * (C * Real.exp (C₁ * (g * t)) * (t ^ (J₁ - 1) + 1 / t ^ p * Real.exp W')) +
        Cx * t ^ (J₁ - 1) * Real.exp (C₁ * (g * t)) := by gcongr
    _ ≤ (2 * M * C + Cx) * Real.exp (C₁ * (g * t)) * t ^ (J₁ - 1) +
        (2 * M * C + Cx) / t ^ p * Real.exp (C₁ * (g * t)) * Real.exp W' := by
        have : 0 ≤ Cx * (1 / t ^ p * Real.exp W') * Real.exp (C₁ * (g * t)) := by positivity
        rw [div_eq_mul_one_div (2 * M * C + Cx)]
        nlinarith

end MockTheta.N75
