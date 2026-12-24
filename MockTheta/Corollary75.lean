module

public import MockTheta.Corollary76
public import MockTheta.Corollary73Final
public import MockTheta.Theorem197
public import MockTheta.Theorem198
import Mathlib.Tactic

/-!
# v213 Corollary 75: the series of the note

With `α_j = 2^j·a_j(½, ¼; (√5 − 1)/2)` and `β_j = 2^j·a_j(½, ¼; e^{−2πi/3})`, the coefficients of
the note `docs/odd-even-partitions-note-v4.md`, Corollary 75 (Theorem 226 at the two points) gives
`a_j = α_j` and `b_j = β_j`. Here the statements cited by the corollary are restated with `α_j`,
`β_j`: Theorems 197 and 198 of v190, Theorem 221 and Corollary 73 of v210, and Corollary 50 of v190
(proved here from Lemma P192 at `σ = 0`).
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.V213

open MockTheta.V210

/-! ### The coefficients of the note -/

/-- `α_j = 2^j·a_j(½, ¼; (√5 − 1)/2)`. -/
def alphaN (j : ℕ) : ℂ := 2 ^ j * aS (1 / 2) (1 / 4) (((√5 - 1) / 2 : ℝ) : ℂ) j

/-- `β_j = 2^j·a_j(½, ¼; e^{−2πi/3})`. -/
def betaN (j : ℕ) : ℂ := 2 ^ j * aS (1 / 2) (1 / 4) (cexp (-(2 * π / 3 * I))) j

/-- `M_J(n) = (2/√5)^{1/2}Σ_{j<J} α_jB_j(A₀, n)`, the series `M` of the note. -/
def MJnote (J : ℕ) (n : ℝ) : ℂ :=
  ((√(2 / √5) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, alphaN j * Bj A0 n j

/-- **Corollary 75 (a)**: Lemma P193 (ii) of v190 for every `j`, `a_j = α_j` and `b_j = β_j`.

[formalises: v213 Corollary 75 (a)]

Scope: `a_j`, `b_j` are the coefficients of Lemma P192 of v190 (`V190.aP`, `V190.bP`); `α_j`,
`β_j` are taken in the form of v213's notation paragraph, through the recipe (S) (`alphaN`,
`betaN`), not as the output of `psi_star/v45/formal.py`. -/
theorem corollary75_a : V190.aP = alphaN ∧ V190.bP = betaN :=
  ⟨funext fun j ↦ (corollary75 j).1, funext fun j ↦ (corollary75 j).2⟩

lemma MJn_eq_note (J : ℕ) (n : ℝ) : MJn J n = MJnote J n := by
  rw [MJn, MJnote, corollary75_a.1]

/-! ### (b) The theorems with the series of the note -/

/-- **Corollary 75 (b)**: Theorems 197, 198 of v190 and Theorem 221, Corollary 73 of v210 with the
series `M` and `W` of the note (the coefficients `α_j`, `β_j`).

[formalises: v213 Corollary 75 (b, for Theorems 197, 198, 221 and Corollary 73)]

Scope: the six statements of `theorem197`, `theorem198`, `theorem221` (with Lemmas P240, P241 (b)
proved, `hyp240_uL`, `hyp241b_uL`) and `corollary73_a_final` to `corollary73_c_final`, with
`M_J = MJnote` and `W_J = WJ betaN`. Theorems 222 to 225 of v211 and v212, also cited by the
corollary, are restated in the other parts; the whole is `Z4.corollary75_whole` (`Z4C75.lean`). -/
theorem corollary75_b :
    (∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (WJ betaN J n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n))) ∧
    (∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖Mstar Vcl n - MJnote J n‖ ≤
        C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (π * √((n : ℝ) / 5))) ∧
    (∀ V : ℝ, 0 < V → ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖Mstar V n - MJnote (Jn V n) n‖ ≤
        C * (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp ((√V / 2 + A0 / √V) * √(n : ℝ))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n - (-1) ^ n * Wstar Vcl n‖ ≤
        C * Real.exp (0.994 * √(n : ℝ))) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n - (-1) ^ n * (WJ betaN J n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - MJnote (Jn Vcl n) n - (-1) ^ n * (W0 n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))) := by
  simp only [← MJn_eq_note, ← corollary75_a.2]
  exact ⟨theorem197, theorem198, fun V hV ↦ theorem221 hyp240_uL hyp241b_uL hV,
    corollary73_a_final, corollary73_b_final, corollary73_c_final⟩

/-! ### (c) Corollary 50 of v190 -/

/-- **Corollary 50** of v190: for every `J`, as `t → 0+`,
`Σ_n (−1)ⁿOE(n)e^{−nt} = (2/√3)^{1/2}·Re[(1 + i)e^{iV/(2t)}Σ_{j<J} b_jt^j] + O(t^J)` and
`Σ_n OE(n)e^{−nt} = (2/√5)^{1/2}e^{π²/(20t)}(Σ_{j<J} a_jt^j + O(t^J))`.

[formalises: v190 Corollary 50]

Scope: `OE` the coefficients of `𝒪(q)` (`V189.OE`), `V = Cl₂(π/3)` (`Vcl`), `a_j`, `b_j` of
Lemma P192 (`V190.aP`, `V190.bP`); the sums converge (`HasSum`), the `O` holds for
`0 < t ≤ 1/20`. -/
theorem corollary50 (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 20 →
    (∃ ε : ℝ, |ε| ≤ C * t ^ J ∧
      HasSum (fun n : ℕ ↦ (-1) ^ n * (V189.OE n : ℝ) * Real.exp (-(n * t)))
        (√(2 / √3) * ((1 + I) * cexp (I * Vcl / (2 * t)) *
          ∑ j ∈ Finset.range J, V190.bP j * (t : ℂ) ^ j).re + ε)) ∧
    (∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
      HasSum (fun n : ℕ ↦ (V189.OE n : ℂ) * cexp (-(n * t)))
        (((√(2 / √5) : ℝ) : ℂ) * cexp (π ^ 2 / (20 * t)) *
          (∑ j ∈ Finset.range J, V190.aP j * (t : ℂ) ^ j + ε))) := by
  obtain ⟨Ca, hCa⟩ := V190.lemmaP192_a J
  obtain ⟨Cb, hCb⟩ := V190.lemmaP192_b J
  set s3 : ℝ := √(2 / √3)
  refine ⟨2 * s3 * |Ca| + |Cb|, fun t ht ht1 ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨ε, hε, he⟩ := hCa t 0 ht ht1 le_rfl (by positivity)
    simp only [ofReal_zero, zero_mul, add_zero, mul_one] at he
    set E := cexp (I * Vcl / (2 * t))
    set S := ∑ j ∈ Finset.range J, V190.bP j * (t : ℂ) ^ j
    have hE : ‖E‖ = 1 := by
      simp only [E]
      rw [show I * (Vcl : ℂ) / (2 * t) = ((Vcl / (2 * t) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    refine ⟨s3 * ((1 + I) * E * ε).re, ?_, ?_⟩
    · have h1 : ‖1 + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
      have hs3 : 0 ≤ s3 := Real.sqrt_nonneg _
      rw [abs_mul, abs_of_nonneg hs3]
      calc s3 * |((1 + I) * E * ε).re| ≤ s3 * ‖(1 + I) * E * ε‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hs3
        _ ≤ s3 * (2 * 1 * (|Ca| * t ^ J)) := by
            rw [norm_mul, norm_mul, hE]
            gcongr
            exact hε.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        _ ≤ (2 * s3 * |Ca| + |Cb|) * t ^ J := by nlinarith [abs_nonneg Cb, pow_pos ht J]
    · have hτ : 0 < ((t : ℂ) - π * I).re := by simpa using ht
      have hs := isOE_OE _ hτ
      rw [V189.gc_sub_pi_I (by simpa using ht)] at hs
      have hconj : V189.gc (-I) t = starRingEnd ℂ (V189.gc I t) := by
        rw [← V189.gc_conj, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, he] at hs
      rw [← Complex.hasSum_ofReal]
      convert hs using 1
      · funext n
        rw [show -(n : ℂ) * ((t : ℂ) - π * I) = ((-(n * t) : ℝ) : ℂ) + n * (π * I) by
          push_cast; ring, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        push_cast; ring
      · apply Complex.ext <;>
          simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  · obtain ⟨ε, hε, he⟩ := hCb t 0 ht (by linarith) (by simp)
    simp only [ofReal_zero, zero_mul, add_zero, mul_one] at he
    have h0 : 0 ≤ 2 * s3 * |Ca| := by positivity
    refine ⟨ε, hε.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cb])
      (by positivity)), ?_⟩
    have hs := isOE_OE (t : ℂ) (by simpa using ht)
    rw [he] at hs
    convert hs using 1
    · funext n; push_cast; ring_nf
    · ring

/-- **Corollary 75 (c)**: Corollary 50 of v190 with the coefficients `α_j`, `β_j` of the note, so
the formal expansions of v45 at `q = 1` and `q = −1` are asymptotic expansions to every order.

[formalises: v213 Corollary 75 (c)]

Scope: `corollary50` with `a_j = α_j`, `b_j = β_j` (`corollary75_a`); the formal expansions of v45
are represented by their coefficients `α_j`, `β_j` in the form of v213's notation paragraph. -/
theorem corollary75_c (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 20 →
    (∃ ε : ℝ, |ε| ≤ C * t ^ J ∧
      HasSum (fun n : ℕ ↦ (-1) ^ n * (V189.OE n : ℝ) * Real.exp (-(n * t)))
        (√(2 / √3) * ((1 + I) * cexp (I * Vcl / (2 * t)) *
          ∑ j ∈ Finset.range J, betaN j * (t : ℂ) ^ j).re + ε)) ∧
    (∃ ε : ℂ, ‖ε‖ ≤ C * t ^ J ∧
      HasSum (fun n : ℕ ↦ (V189.OE n : ℂ) * cexp (-(n * t)))
        (((√(2 / √5) : ℝ) : ℂ) * cexp (π ^ 2 / (20 * t)) *
          (∑ j ∈ Finset.range J, alphaN j * (t : ℂ) ^ j + ε))) := by
  simpa only [corollary75_a.1, corollary75_a.2] using corollary50 J

end MockTheta.V213
