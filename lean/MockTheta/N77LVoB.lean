module

public import MockTheta.N77LVoA
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The size of `V_{±1}°` at `e(−1/N)`, `N` odd

From `V_{−1}° = 1/2 − Σ_{j<M} a_j cot(πu_j/N)` (`n77_ll_Vo_eq`): the partial sums of
`a_j = (−1)^j e(−u_j²/N)` are `O(N^{1/2})` (summation by parts against `1/(e(θ_j) − 1)`,
`θ_j = 1/2 − (2j + 2)/N`, away from `j ≈ N/4`), they are `(−1)^j`-sums up to `O(J²/N)` for
`j < J`, and `Σ_{j<M} (−1)^j cot(πu_j/N) = N/2 + O(1)` (Leibniz). Together
`V_{−1}° = −N/2 + O(N^{3/4})` and `V_1° = 1 − V_{−1}° = N/2 + O(N^{3/4})`.
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75 QSeries.Analytic

/-- `θ_j = 1/2 − (2j + 2)/N`, the phase step of `a_j`. -/
def n77_ll_th (M j : ℕ) : ℝ := 1 / 2 - (2 * j + 2) / (2 * M + 1 : ℕ)

lemma n77_ll_ga_norm (M j : ℕ) : ‖n77_ll_ga M j‖ = 1 := by
  rw [n77_ll_ga, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show -(2 * Real.pi * I * (n77_ll_u j : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)) =
      ((-(2 * Real.pi * n77_ll_u j ^ 2 / (2 * M + 1 : ℕ)) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n77_ll_ga_succ (M j : ℕ) :
    n77_ll_ga M (j + 1) = n77_ll_ga M j * cexp (2 * Real.pi * I * (n77_ll_th M j : ℂ)) := by
  have hN : ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  have key : 2 * Real.pi * I * (n77_ll_th M j : ℂ) =
      Real.pi * I + -(2 * Real.pi * I * (2 * j + 2) / ((2 * M + 1 : ℕ) : ℂ)) := by
    unfold n77_ll_th; push_cast; ring
  rw [key, Complex.exp_add, Complex.exp_pi_mul_I, n77_ll_ga, n77_ll_ga, pow_succ]
  have : cexp (-(2 * Real.pi * I * (n77_ll_u (j + 1) : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ))) =
      cexp (-(2 * Real.pi * I * (n77_ll_u j : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ))) *
      cexp (-(2 * Real.pi * I * (2 * j + 2) / ((2 * M + 1 : ℕ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    unfold n77_ll_u; push_cast; ring
  rw [this]; ring

lemma n77_ll_th_bounds (M j : ℕ) (hj : j < M) :
    -(1 / 2) < n77_ll_th M j ∧ n77_ll_th M j < 1 / 2 := by
  have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  unfold n77_ll_th
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  constructor
  · have : (2 * (j : ℝ) + 2) / (2 * M + 1 : ℕ) < 1 := by
      rw [div_lt_one hN]; push_cast; linarith
    linarith
  · have : 0 < (2 * (j : ℝ) + 2) / (2 * M + 1 : ℕ) := by positivity
    linarith

lemma n77_ll_th_succ (M j : ℕ) : n77_ll_th M (j + 1) ≤ n77_ll_th M j := by
  unfold n77_ll_th; push_cast
  gcongr; linarith

/-- On `δ ≤ θ < 1/2`: `sin(πθ) > 0` and `0 < cot(πθ) ≤ 1/(πδ)`; on `−1/2 < θ ≤ −δ`:
`sin(πθ) < 0` and `−1/(πδ) ≤ cot(πθ) < 0`. -/
lemma n77_ll_pos_side {θ δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ < 1 / 2) :
    0 < Real.sin (Real.pi * θ) ∧ |Real.cot (Real.pi * θ)| ≤ 1 / (Real.pi * δ) := by
  have hp := Real.pi_pos
  have hy0 : 0 < Real.pi * θ := by nlinarith
  have hy1 : Real.pi * θ < Real.pi / 2 := by nlinarith
  obtain ⟨hc0, hc1⟩ := cot_pos_le_inv hy0 hy1
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith), ?_⟩
  rw [abs_of_pos hc0]
  refine hc1.trans ?_
  gcongr

lemma n77_ll_neg_side {θ δ : ℝ} (hδ : 0 < δ) (h1 : θ ≤ -δ) (h2 : -(1 / 2) < θ) :
    Real.sin (Real.pi * θ) < 0 ∧ |Real.cot (Real.pi * θ)| ≤ 1 / (Real.pi * δ) := by
  obtain ⟨hs, hc⟩ := n77_ll_pos_side hδ (le_neg.2 h1) (neg_lt.1 h2)
  rw [mul_neg, Real.sin_neg, neg_pos] at hs
  refine ⟨hs, ?_⟩
  rwa [mul_neg, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg, abs_neg,
    ← Real.cot_eq_cos_div_sin] at hc

/-- A block of the partial sums of `a_j` on which `θ_j` keeps its sign and `|θ_j| ≥ δ`. -/
lemma n77_ll_ga_block (M A n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hAn : A + n ≤ M)
    (hsign : (∀ j < n, δ ≤ n77_ll_th M (A + j)) ∨ (∀ j < n, n77_ll_th M (A + j) ≤ -δ)) :
    ‖∑ j ∈ range n, n77_ll_ga M (A + j)‖ ≤ 1 + 3 / (Real.pi * δ) := by
  have hp := Real.pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [range_zero, sum_empty, norm_zero]; positivity
  have hb : ∀ j < n, -(1 / 2) < n77_ll_th M (A + j) ∧ n77_ll_th M (A + j) < 1 / 2 :=
    fun j hj ↦ n77_ll_th_bounds M (A + j) (by omega)
  -- sign of `sin`, size of `cot`
  have hside : ∀ j < n, (0 < Real.sin (Real.pi * n77_ll_th M (A + j)) ∨
      Real.sin (Real.pi * n77_ll_th M (A + j)) < 0) ∧
      |Real.cot (Real.pi * n77_ll_th M (A + j))| ≤ 1 / (Real.pi * δ) := by
    intro j hj
    rcases hsign with h | h
    · obtain ⟨a, b⟩ := n77_ll_pos_side hδ (h j hj) (hb j hj).2
      exact ⟨Or.inl a, b⟩
    · obtain ⟨a, b⟩ := n77_ll_neg_side hδ (h j hj) (hb j hj).1
      exact ⟨Or.inr a, b⟩
  have hs : ∀ j < n, Real.sin (Real.pi * n77_ll_th M (A + j)) ≠ 0 := by
    intro j hj
    rcases (hside j hj).1 with h | h
    · exact h.ne'
    · exact h.ne
  have hmono : ∀ i < n - 1, Real.cot (Real.pi * n77_ll_th M (A + i)) ≤
      Real.cot (Real.pi * n77_ll_th M (A + (i + 1))) := by
    intro i hi
    apply cot_le_cot_of_le
    · have := n77_ll_th_succ M (A + i)
      rw [show A + (i + 1) = A + i + 1 by ring]
      nlinarith
    · rw [show A + (i + 1) = A + i + 1 by ring, ← mul_sub]
      unfold n77_ll_th
      have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
      have hN3 : (3 : ℝ) ≤ (2 * M + 1 : ℕ) := by
        have : 1 ≤ M := by omega
        exact_mod_cast (by omega : 3 ≤ 2 * M + 1)
      rw [show 1 / 2 - (2 * ((A + i : ℕ) : ℝ) + 2) / ((2 * M + 1 : ℕ) : ℝ) -
          (1 / 2 - (2 * ((A + i + 1 : ℕ) : ℝ) + 2) / ((2 * M + 1 : ℕ) : ℝ)) =
          2 / ((2 * M + 1 : ℕ) : ℝ) by push_cast; ring]
      rw [mul_lt_iff_lt_one_right hp, div_lt_one hN]
      linarith
    · rcases hsign with h | h
      · exact mul_pos ((n77_ll_pos_side hδ (h (i + 1) (by omega)) (hb _ (by omega)).2).1)
          ((n77_ll_pos_side hδ (h i (by omega)) (hb _ (by omega)).2).1)
      · exact mul_pos_of_neg_of_neg
          ((n77_ll_neg_side hδ (h (i + 1) (by omega)) (hb _ (by omega)).1).1)
          ((n77_ll_neg_side hδ (h i (by omega)) (hb _ (by omega)).1).1)
  have hkl := norm_sum_le_kusminLandau (fun j ↦ n77_ll_ga M (A + j)) (fun j ↦ n77_ll_th M (A + j)) n
    (fun j ↦ n77_ll_ga_norm M _) hs (fun j ↦ by
      rw [show A + (j + 1) = A + j + 1 by ring, n77_ll_ga_succ])
  rw [sum_abs_sub_of_monotone (fun i ↦ Real.cot (Real.pi * n77_ll_th M (A + i))) (n - 1)
    hmono] at hkl
  have h1 := (hside (n - 1) (by omega)).2
  have h0 := (hside 0 hn).2
  have : Real.cot (Real.pi * n77_ll_th M (A + (n - 1))) -
      Real.cot (Real.pi * n77_ll_th M (A + 0)) ≤ 2 / (Real.pi * δ) := by
    have := abs_le.1 h1; have := abs_le.1 h0
    rw [show 2 / (Real.pi * δ) = 1 / (Real.pi * δ) + 1 / (Real.pi * δ) by ring]
    linarith
  have e : 3 / (Real.pi * δ) = 1 / (Real.pi * δ) + 2 / (Real.pi * δ) := by ring
  linarith

/-- The partial sums of `a_j` are `O(N^{1/2})`: `|Σ_{j<J} a_j| ≤ 20√N` for `J ≤ M`. -/
lemma n77_ll_S_le (M J : ℕ) (hM : 1 ≤ M) (hJ : J ≤ M) :
    ‖∑ j ∈ range J, n77_ll_ga M j‖ ≤ 20 * Real.sqrt (2 * M + 1 : ℕ) := by
  set N := 2 * M + 1 with hNdef
  set K := Nat.sqrt N with hK
  have hK2 : K ^ 2 ≤ N := Nat.sqrt_le' N
  have hK3 : N < (K + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hK1 : 1 ≤ K := Nat.sqrt_pos.2 (by omega)
  have hKN : K ≤ N := by nlinarith
  set A := (N - K) / 4 with hA
  set B := (N + K) / 4 with hB
  have hNr : (0 : ℝ) < N := by positivity
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set δ : ℝ := K / (2 * N) with hδ
  have hδ0 : 0 < δ := by positivity
  have hp := Real.pi_gt_three
  -- `3/(πδ) ≤ 8K`
  have hδK : 3 / (Real.pi * δ) ≤ 8 * K := by
    have h4 : (N : ℝ) ≤ 4 * K ^ 2 := by
      have : N ≤ 4 * K ^ 2 := by nlinarith
      exact_mod_cast this
    rw [hδ, div_le_iff₀ (by positivity)]
    rw [show 8 * K * (Real.pi * (K / (2 * N))) = 4 * Real.pi * K ^ 2 / N by field_simp; ring,
      le_div_iff₀ hNr]
    nlinarith
  have hKs : (K : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) hNr.le]; exact_mod_cast hK2
  set J1 := min J A
  set J2 := min J B
  have h12 : J1 ≤ J2 := by omega
  have h2J : J2 ≤ J := by omega
  rw [sum_range_split _ (show J1 ≤ J by omega),
    sum_range_split _ (show J2 - J1 ≤ J - J1 by omega)]
  -- first block
  have b1 : ‖∑ j ∈ range J1, n77_ll_ga M j‖ ≤ 1 + 8 * K := by
    have := n77_ll_ga_block M 0 J1 hδ0 (by omega) (Or.inl fun j hj ↦ by
      have hn : 4 * j + 4 + K ≤ N := by omega
      have hr : 4 * (j : ℝ) + 4 + K ≤ N := by exact_mod_cast hn
      rw [zero_add, n77_ll_th, hδ, ← hNdef]
      rw [show (1 : ℝ) / 2 - (2 * j + 2) / N = (N - 4 * j - 4) / (2 * N) by field_simp; ring]
      gcongr
      linarith)
    simp only [zero_add] at this
    linarith
  -- middle block
  have b2 : ‖∑ i ∈ range (J2 - J1), n77_ll_ga M (J1 + i)‖ ≤ K / 2 + 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [n77_ll_ga_norm, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : 4 * (J2 - J1) ≤ 2 * K + 4 := by omega
    have : 4 * ((J2 - J1 : ℕ) : ℝ) ≤ 2 * K + 4 := by exact_mod_cast this
    linarith
  -- last block
  have b3 : ‖∑ i ∈ range (J - J1 - (J2 - J1)), n77_ll_ga M (J1 + (J2 - J1 + i))‖ ≤
      1 + 8 * K := by
    have e : ∀ i, J1 + (J2 - J1 + i) = J2 + i := by omega
    simp only [e]
    have := n77_ll_ga_block M J2 (J - J1 - (J2 - J1)) hδ0 (by omega) (Or.inr fun j hj ↦ by
      have hn : N + K ≤ 4 * (J2 + j) + 4 := by omega
      have hr : (N : ℝ) + K ≤ 4 * ((J2 + j : ℕ) : ℝ) + 4 := by exact_mod_cast hn
      rw [n77_ll_th, hδ, ← hNdef]
      rw [show (1 : ℝ) / 2 - (2 * ((J2 + j : ℕ) : ℝ) + 2) / N =
        -((4 * ((J2 + j : ℕ) : ℝ) + 4 - N) / (2 * N)) by field_simp; ring]
      rw [neg_le_neg_iff]
      gcongr
      linarith)
    linarith
  calc _ ≤ ‖∑ j ∈ range J1, n77_ll_ga M j‖ + ‖∑ i ∈ range (J2 - J1), n77_ll_ga M (J1 + i)‖ +
        ‖∑ i ∈ range (J - J1 - (J2 - J1)), n77_ll_ga M (J1 + (J2 - J1 + i))‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [add_assoc]
        gcongr
        exact norm_add_le _ _
    _ ≤ (1 + 8 * K) + (K / 2 + 1) + (1 + 8 * K) := by linarith
    _ ≤ 20 * Real.sqrt N := by
        have : (1 : ℝ) ≤ Real.sqrt N := by linarith
        linarith

lemma n77_ll_exp_im_sub_one (t : ℝ) : ‖cexp ((t : ℂ) * I) - 1‖ ≤ |t| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
  rwa [mul_comm, Real.norm_eq_abs] at this

lemma n77_ll_sum_two (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℝ) + 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Up to `j < J`, the sums of `a_j` and of `(−1)^j` differ by at most `4πJ²/N`. -/
lemma n77_ll_D_le (M J : ℕ) :
    ‖∑ j ∈ range J, (n77_ll_ga M j - (-1) ^ j)‖ ≤ 4 * Real.pi * J ^ 2 / (2 * M + 1 : ℕ) := by
  have hp := Real.pi_pos
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  set g : ℕ → ℂ :=
    fun j ↦ cexp ((((-(2 * Real.pi * n77_ll_u j ^ 2 / (2 * M + 1 : ℕ))) : ℝ) : ℂ) * I)
    with hg
  have hga : ∀ j, n77_ll_ga M j - (-1) ^ j = (-1) ^ j * (g j - 1) := by
    intro j
    rw [n77_ll_ga, hg]
    simp only
    rw [show -(2 * Real.pi * I * (n77_ll_u j : ℂ) ^ 2 / ((2 * M + 1 : ℕ) : ℂ)) =
      ((-(2 * Real.pi * n77_ll_u j ^ 2 / (2 * M + 1 : ℕ)) : ℝ) : ℂ) * I by push_cast; ring]
    ring
  rw [sum_congr rfl fun j _ ↦ hga j]
  refine (norm_alt_sum_le (fun j ↦ g j - 1) J).trans ?_
  have hu : ∀ j, 0 ≤ n77_ll_u j := fun j ↦ by unfold n77_ll_u; positivity
  have h1 : ‖g (J - 1) - 1‖ ≤ 2 * Real.pi * J ^ 2 / (2 * M + 1 : ℕ) := by
    refine (n77_ll_exp_im_sub_one _).trans ?_
    rw [abs_neg, abs_of_nonneg (by have := hu (J - 1); positivity)]
    have hle : n77_ll_u (J - 1) ≤ J := by
      unfold n77_ll_u
      have : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
      rw [this]; linarith
    have := pow_le_pow_left₀ (hu _) hle 2
    gcongr
  have h2 : ∀ i, ‖(g (i + 1) - 1) - (g i - 1)‖ ≤
      2 * Real.pi * (2 * i + 2) / (2 * M + 1 : ℕ) := by
    intro i
    rw [sub_sub_sub_cancel_right]
    have : g (i + 1) =
        g i * cexp ((((-(2 * Real.pi * (2 * i + 2) / (2 * M + 1 : ℕ))) : ℝ) : ℂ) * I) := by
      rw [hg]; simp only; rw [← Complex.exp_add]; congr 1; unfold n77_ll_u; push_cast; ring
    rw [this, show g i * cexp ((((-(2 * Real.pi * (2 * i + 2) / (2 * M + 1 : ℕ))) : ℝ) : ℂ) * I) -
      g i = g i * (cexp ((((-(2 * Real.pi * (2 * i + 2) / (2 * M + 1 : ℕ))) : ℝ) : ℂ) * I) - 1) by
      ring, norm_mul, hg]
    simp only
    rw [Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (n77_ll_exp_im_sub_one _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have h3 : ∑ i ∈ range (J - 1), ‖(g (i + 1) - 1) - (g i - 1)‖ ≤
      2 * Real.pi * J ^ 2 / (2 * M + 1 : ℕ) := by
    refine (sum_le_sum fun i _ ↦ h2 i).trans ?_
    rw [← sum_div, ← mul_sum, n77_ll_sum_two]
    gcongr
    have : ((J - 1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
    rw [this]; nlinarith
  have e : 4 * Real.pi * (J : ℝ) ^ 2 / (2 * M + 1 : ℕ) =
      2 * Real.pi * J ^ 2 / (2 * M + 1 : ℕ) + 2 * Real.pi * J ^ 2 / (2 * M + 1 : ℕ) := by ring
  linarith

lemma n77_ll_y_bounds (M j : ℕ) (hj : j < M) :
    0 < Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ)) ∧
      Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ)) < Real.pi / 2 := by
  have hp := Real.pi_pos
  have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  refine ⟨by unfold n77_ll_u; positivity, ?_⟩
  rw [show Real.pi / 2 = Real.pi * (1 / 2) by ring]
  apply mul_lt_mul_of_pos_left _ hp
  rw [div_lt_iff₀ hN]; unfold n77_ll_u; push_cast; linarith

lemma n77_ll_u_pos (j : ℕ) : 0 < n77_ll_u j := by unfold n77_ll_u; positivity

lemma n77_ll_w_pos_le (M j : ℕ) (hj : j < M) :
    0 < n77_ll_w M j ∧ n77_ll_w M j ≤ (2 * M + 1 : ℕ) / (Real.pi * n77_ll_u j) := by
  obtain ⟨h0, h1⟩ := n77_ll_y_bounds M j hj
  obtain ⟨c0, c1⟩ := cot_pos_le_inv h0 h1
  refine ⟨c0, c1.trans (le_of_eq ?_)⟩
  have := n77_ll_u_pos j
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  field_simp

lemma n77_ll_y_succ (M j : ℕ) : Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ)) ≤
    Real.pi * (n77_ll_u (j + 1) / (2 * M + 1 : ℕ)) := by
  have hp := Real.pi_pos
  gcongr; unfold n77_ll_u; push_cast; linarith

lemma n77_ll_w_anti (M j : ℕ) (hj : j + 1 < M) : n77_ll_w M (j + 1) ≤ n77_ll_w M j := by
  obtain ⟨a0, a1⟩ := n77_ll_y_bounds M j (by omega)
  obtain ⟨b0, b1⟩ := n77_ll_y_bounds M (j + 1) hj
  apply cot_le_cot_of_le (n77_ll_y_succ M j) (by linarith)
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi a0 (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi b0 (by linarith))

/-- `h_j = cot(πu_j/N) − N/(πu_j)`. -/
def n77_ll_h (M j : ℕ) : ℝ := n77_ll_w M j - (2 * M + 1 : ℕ) / (Real.pi * n77_ll_u j)

lemma n77_ll_h_eq (M j : ℕ) : n77_ll_h M j =
    (fun y ↦ Real.cot y - 1 / y) (Real.pi * (n77_ll_u j / (2 * M + 1 : ℕ))) := by
  have := n77_ll_u_pos j
  have hp := Real.pi_pos
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  simp only [n77_ll_h, n77_ll_w]
  congr 1
  field_simp

lemma n77_ll_h_props (M j : ℕ) (hj : j < M) :
    -(2 / Real.pi) ≤ n77_ll_h M j ∧ n77_ll_h M j ≤ 0 := by
  have hp := Real.pi_pos
  obtain ⟨a0, a1⟩ := n77_ll_y_bounds M j hj
  constructor
  · have := cot_sub_inv_antitoneOn ⟨a0, by linarith⟩ ⟨by linarith, by linarith⟩ a1.le
    rw [n77_ll_h_eq]
    refine le_trans (le_of_eq ?_) this
    simp only
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]
    field_simp
    ring
  · rw [n77_ll_h_eq]
    have := (cot_pos_le_inv a0 a1).2
    simp only
    linarith

lemma n77_ll_h_anti (M j : ℕ) (hj : j + 1 < M) : n77_ll_h M (j + 1) ≤ n77_ll_h M j := by
  have hp := Real.pi_pos
  obtain ⟨a0, a1⟩ := n77_ll_y_bounds M j (by omega)
  obtain ⟨b0, b1⟩ := n77_ll_y_bounds M (j + 1) hj
  rw [n77_ll_h_eq, n77_ll_h_eq]
  exact cot_sub_inv_antitoneOn ⟨a0, by linarith⟩ ⟨b0, by linarith⟩ (n77_ll_y_succ M j)

/-- `Σ_{j<M} (−1)^j cot(πu_j/N) = N/2 + O(1)`. -/
lemma n77_ll_main (M : ℕ) (hM : 1 ≤ M) :
    |∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_w M j - (2 * M + 1 : ℕ) / 2| ≤ 3 := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  have hsplit : ∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_w M j =
      2 * (2 * M + 1 : ℕ) / Real.pi * ∑ j ∈ range M, (-1 : ℝ) ^ j / (2 * j + 1) +
        ∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_h M j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [n77_ll_h, n77_ll_u]
    field_simp
    ring
  -- the Leibniz part
  have hL := leibniz_sub_pi_div_four_le M
  have h1 : |2 * (2 * M + 1 : ℕ) / Real.pi * ∑ j ∈ range M, (-1 : ℝ) ^ j / (2 * j + 1) -
      (2 * M + 1 : ℕ) / 2| ≤ 2 / Real.pi := by
    rw [show 2 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi * ∑ j ∈ range M, (-1 : ℝ) ^ j / (2 * j + 1) -
      (2 * M + 1 : ℕ) / 2 = 2 * (2 * M + 1 : ℕ) / Real.pi *
        (∑ j ∈ range M, (-1 : ℝ) ^ j / (2 * j + 1) - Real.pi / 4) by field_simp; ring,
      abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 * ((2 * M + 1 : ℕ) : ℝ) / Real.pi * (1 / (2 * M + 1)) := by gcongr
      _ = 2 / Real.pi := by push_cast; field_simp
  -- the alternating part
  have h2 : |∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_h M j| ≤ 4 / Real.pi := by
    have := norm_alt_sum_le (fun j ↦ (n77_ll_h M j : ℂ)) M
    rw [show ∑ j ∈ range M, (-1 : ℂ) ^ j * (n77_ll_h M j : ℂ) =
      ((∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_h M j : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs] at this
    simp only [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    rw [sum_abs_sub_of_antitone (n77_ll_h M) (M - 1)
      (fun i hi ↦ n77_ll_h_anti M i (by omega))] at this
    obtain ⟨a, b⟩ := n77_ll_h_props M (M - 1) (by omega)
    obtain ⟨c, d⟩ := n77_ll_h_props M 0 (by omega)
    rw [abs_of_nonpos b] at this
    rw [show 4 / Real.pi = 2 / Real.pi + 2 / Real.pi by ring]
    linarith
  rw [hsplit, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  have : 6 / Real.pi ≤ 3 := by rw [div_le_iff₀ hp]; linarith
  have e : 6 / Real.pi = 2 / Real.pi + 4 / Real.pi := by ring
  linarith

lemma n77_ll_parts_sq (w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (w i - w (i + 1)) * ((i : ℝ) + 1) ^ 2 =
      ∑ i ∈ range n, (2 * (i : ℝ) + 1) * w i - (n : ℝ) ^ 2 * w n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring

/-- The error of `V_{−1}° ≈ −N/2` for a cut `J₀`. -/
theorem n77_ll_Vo_bound (M J0 : ℕ) (h1 : 1 ≤ J0) (h2 : J0 + 1 ≤ M) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      4 + 8 * J0 + (20 * Real.sqrt (2 * M + 1 : ℕ) + 1) * (2 * M + 1 : ℕ) / (Real.pi * J0) := by
  have hp := Real.pi_pos
  have hN : (0 : ℝ) < (2 * M + 1 : ℕ) := by positivity
  set Nr : ℝ := ((2 * M + 1 : ℕ) : ℝ) with hNr
  set Smax : ℝ := 20 * Real.sqrt (2 * M + 1 : ℕ) + 1 with hSmax
  set f : ℕ → ℂ := fun j ↦ n77_ll_ga M j - (-1) ^ j with hf
  set E : ℂ := ∑ j ∈ range M, f j * (n77_ll_w M j : ℂ) with hE
  set R : ℝ := ∑ j ∈ range M, (-1 : ℝ) ^ j * n77_ll_w M j with hR
  have hsum : ∑ j ∈ range M, n77_ll_ga M j * (n77_ll_w M j : ℂ) = (R : ℂ) + E := by
    rw [hE, hR, hf]; push_cast
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [n77_ll_Vo_eq, hsum]
  have hmain := n77_ll_main M (by omega)
  rw [← hR] at hmain
  -- bounds for the partial sums `D_k` of `f`
  have hDS : ∀ k ≤ M, ‖∑ j ∈ range k, f j‖ ≤ Smax := by
    intro k hk
    rw [hf, sum_sub_distrib]
    refine (norm_sub_le _ _).trans ?_
    have := n77_ll_S_le M k (by omega) hk
    have := norm_sum_neg_one_pow_le_complex k
    linarith
  have hDs : ∀ k, ‖∑ j ∈ range k, f j‖ ≤ 4 * Real.pi * k ^ 2 / Nr := fun k ↦ n77_ll_D_le M k
  have hwp : ∀ j < M, 0 < n77_ll_w M j := fun j hj ↦ (n77_ll_w_pos_le M j hj).1
  have hwa : ∀ i < M - 1, |n77_ll_w M (i + 1) - n77_ll_w M i| =
      n77_ll_w M i - n77_ll_w M (i + 1) := by
    intro i hi
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (n77_ll_w_anti M i (by omega)))]
  -- the error term `E`
  have hEb : ‖E‖ ≤ 8 * J0 + Smax * Nr / (Real.pi * J0) := by
    refine (norm_sum_mul_ofReal_le f (n77_ll_w M) M).trans ?_
    rw [sum_range_split _ (show J0 ≤ M - 1 by omega)]
    -- part a
    have ha : ∑ i ∈ range J0, |n77_ll_w M (i + 1) - n77_ll_w M i| *
        ‖∑ j ∈ range (i + 1), f j‖ ≤ 8 * J0 := by
      calc _ ≤ ∑ i ∈ range J0, (n77_ll_w M i - n77_ll_w M (i + 1)) *
            (4 * Real.pi / Nr * ((i : ℝ) + 1) ^ 2) := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [hwa i (by have := mem_range.1 hi; omega)]
            refine mul_le_mul_of_nonneg_left ((hDs _).trans (le_of_eq ?_)) ?_
            · push_cast; ring
            · exact sub_nonneg.2 (n77_ll_w_anti M i (by have := mem_range.1 hi; omega))
        _ = 4 * Real.pi / Nr * ∑ i ∈ range J0, (n77_ll_w M i - n77_ll_w M (i + 1)) *
            ((i : ℝ) + 1) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
        _ ≤ 4 * Real.pi / Nr * ∑ i ∈ range J0, (2 * Nr / Real.pi) := by
            rw [n77_ll_parts_sq]
            gcongr
            have : 0 ≤ (J0 : ℝ) ^ 2 * n77_ll_w M J0 := by
              have := hwp J0 (by omega); positivity
            refine (sub_le_self _ this).trans (sum_le_sum fun i hi ↦ ?_)
            have hi' := mem_range.1 hi
            have hw := (n77_ll_w_pos_le M i (by omega)).2
            have hu := n77_ll_u_pos i
            calc (2 * (i : ℝ) + 1) * n77_ll_w M i ≤
                (2 * (i : ℝ) + 1) * (Nr / (Real.pi * n77_ll_u i)) :=
                  by gcongr
              _ = 2 * Nr / Real.pi := by
                  unfold n77_ll_u at hu ⊢; field_simp
        _ = 8 * J0 := by
            rw [sum_const, card_range, nsmul_eq_mul]; field_simp; ring
    -- part b and the boundary term
    have hb : ∑ i ∈ range (M - 1 - J0), |n77_ll_w M (J0 + i + 1) - n77_ll_w M (J0 + i)| *
        ‖∑ j ∈ range (J0 + i + 1), f j‖ ≤ Smax * (n77_ll_w M J0 - n77_ll_w M (M - 1)) := by
      calc _ ≤ ∑ i ∈ range (M - 1 - J0), |n77_ll_w M (J0 + i + 1) - n77_ll_w M (J0 + i)| *
            Smax := by
            refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hDS _ ?_) (abs_nonneg _)
            have := mem_range.1 hi; omega
        _ = Smax * (n77_ll_w M J0 - n77_ll_w M (M - 1)) := by
            rw [← sum_mul, mul_comm]
            congr 1
            have := sum_abs_sub_of_antitone (fun i ↦ n77_ll_w M (J0 + i)) (M - 1 - J0)
              (fun i hi ↦ by
                rw [show J0 + (i + 1) = J0 + i + 1 by ring]
                exact n77_ll_w_anti M _ (by omega))
            simp only [show ∀ i, J0 + (i + 1) = J0 + i + 1 from fun i ↦ by ring] at this
            rw [this, add_zero, show J0 + (M - 1 - J0) = M - 1 by omega]
    have hbd : |n77_ll_w M (M - 1)| * ‖∑ j ∈ range M, f j‖ ≤ Smax * n77_ll_w M (M - 1) := by
      rw [abs_of_pos (hwp _ (by omega)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hDS M le_rfl) (hwp _ (by omega)).le
    have hwJ : n77_ll_w M J0 ≤ Nr / (Real.pi * J0) := by
      refine (n77_ll_w_pos_le M J0 (by omega)).2.trans ?_
      gcongr
      unfold n77_ll_u; linarith
    have hS0 : 0 ≤ Smax := by positivity
    have := mul_le_mul_of_nonneg_left hwJ hS0
    rw [mul_div_assoc] 
    linarith
  -- assemble
  have e : (1 / 2 : ℂ) - ((R : ℂ) + E) + ((2 * M + 1 : ℕ) : ℂ) / 2 =
      ((1 / 2 - (R - Nr / 2) : ℝ) : ℂ) - E := by rw [hNr]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have : |1 / 2 - (R - Nr / 2)| ≤ 1 / 2 + 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  rw [mul_div_assoc] at hEb ⊢
  linarith

/-- `V_{−1}°(e(−1/N)) = −N/2 + O(N^{3/4})`: for `N = 2M + 1 ≥ 257`,
`|V_{−1}° + N/2| ≤ 27·√(N√N)`. -/
theorem n77_ll_Vo_size (M : ℕ) (hM : 128 ≤ M) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      27 * Real.sqrt ((2 * M + 1 : ℕ) * Real.sqrt (2 * M + 1 : ℕ)) := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  set Nr : ℝ := ((2 * M + 1 : ℕ) : ℝ) with hNr
  have hN257 : (257 : ℝ) ≤ Nr := by
    rw [hNr]; exact_mod_cast (by omega : 257 ≤ 2 * M + 1)
  have hMr : (M : ℝ) = (Nr - 1) / 2 := by rw [hNr]; push_cast; ring
  set s := Real.sqrt Nr with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : s * s = Nr := Real.mul_self_sqrt (by linarith)
  have hs16 : 16 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  set x := Real.sqrt (Nr * s) with hx
  have hx0 : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hxx : x * x = Nr * s := Real.mul_self_sqrt (by positivity)
  have hx1 : 1 ≤ x := by
    rw [hx, Real.one_le_sqrt]; nlinarith
  have hx4 : x ≤ Nr / 4 := by
    rw [hx, Real.sqrt_le_left (by positivity)]
    nlinarith
  set J0 := ⌈x⌉₊ with hJ0
  have hJ1 : 1 ≤ J0 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx0).ne'
  have hJx : x ≤ J0 := Nat.le_ceil x
  have hJx1 : (J0 : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hJM : J0 + 1 ≤ M := by
    have : (J0 : ℝ) + 1 < M := by rw [hMr]; linarith
    exact_mod_cast this.le
  refine (n77_ll_Vo_bound M J0 hJ1 hJM).trans ?_
  rw [← hNr, ← hs]
  have hJ0r : (0 : ℝ) < J0 := by linarith
  have h1 : (20 * s + 1) * Nr / (Real.pi * J0) ≤ 7 * x := by
    rw [div_le_iff₀ (by positivity)]
    have : (20 * s + 1) * Nr ≤ 21 * (x * x) := by rw [hxx]; nlinarith
    have : 21 * (x * x) ≤ 7 * x * (Real.pi * J0) := by
      have : 21 * x ≤ 7 * (Real.pi * J0) := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * (J0 : ℝ) ≤ 8 * x + 8 := by linarith
  linarith

/-- `V_1°(e(−1/N)) = N/2 + O(N^{3/4})`, from `V_1° = 1 − V_{−1}°` (Lemma P183 (b)). -/
theorem n77_ll_Vo1_size (M : ℕ) (hM : 128 ≤ M) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 - ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      28 * Real.sqrt ((2 * M + 1 : ℕ) * Real.sqrt (2 * M + 1 : ℕ)) := by
  have hodd : Odd (2 * M + 1) := ⟨M, rfl⟩
  have hprim : IsPrimitiveRoot (n77_ll_zeta (2 * M + 1)) (2 * M + 1) := by
    rw [n77_ll_zeta, Complex.exp_neg]
    exact (Complex.isPrimitiveRoot_exp (2 * M + 1) (by omega)).inv
  have hsum := rk_P183b_sum hprim hodd (two_ne_zero) (k := 0)
    (n75_VZ_zero (n77_ll_zeta (2 * M + 1)) 0) (n75_VZ_rec (n77_ll_zeta (2 * M + 1)) 0)
    (n75_VZ_zero (n77_ll_zeta (2 * M + 1)) 1)
    (fun m ↦ by simpa using n75_VZ_rec (n77_ll_zeta (2 * M + 1)) 1 m)
  rw [sub_zero] at hsum
  have h := n77_ll_Vo_size M hM
  have hx : 1 ≤ Real.sqrt ((2 * M + 1 : ℕ) * Real.sqrt (2 * M + 1 : ℕ)) := by
    rw [Real.one_le_sqrt]
    have : (1 : ℝ) ≤ (2 * M + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * M + 1)
    have : (1 : ℝ) ≤ Real.sqrt (2 * M + 1 : ℕ) := by rw [Real.one_le_sqrt]; exact this
    nlinarith
  rw [show rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 - ((2 * M + 1 : ℕ) : ℂ) / 2 =
    1 - (rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2) by
    rw [← hsum]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith

end MockTheta.N77
