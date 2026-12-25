module

public import MockTheta.N75JP172
public import MockTheta.N74BT171
import Mathlib.Tactic

/-!
# v180 Theorem 187, part 1: the decomposition and the tail with a sign on `n`

For `F₁ = (−q)_m`, `F₂ = 1/(−q)_n`, `c = 2`, `s₂ = −1`, `e = 2l`: the term `(m, n)` is
`s₁^m q^{(am²+dm)/2}(−q)_m·(−1)^n T_n(e + 2bm)`, so `f = Σ_m A_m·Φ⁻(e + 2bm)`; the bounds by
absolute values (Lemma P167 of v174) do not see the sign, as in Theorem 171.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic MockTheta.N74

variable {M : ℕ} {ζ : ℂ} {s₁ : ℂ} {a b d : ℤ}

lemma n75_j_term187 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {a d : ℤ}
    (b : ℤ) (had : Even (a - d)) (s₁ : ℂ) (t : ℝ) (l m n : ℕ) :
    n74_b_term ζ t s₁ (-1) a b 2 d (2 * l) (-1) 1 (m, n) =
      n74_b_A171 ζ t s₁ a d m * ((-1) ^ n * n74_a_T ζ t (l + b * m) n) := by
  have hq : ζ * cexp (-t) ≠ 0 := mul_ne_zero (hζ.ne_zero (by omega)) (Complex.exp_ne_zero _)
  unfold n74_b_term n74_b_F n74_b_A171 n74_a_T
  rw [n74_b_kfE171 b had, zpow_add₀ hq]
  simp only [neg_neg, zpow_one, zpow_neg]
  push_cast
  ring

/-- The tail `m ≥ m₀ = 6N`: `Σ_{m≥m₀, n} |term| ≤ C·t²·e^{π²/(15N²t)}`. -/
lemma n75_j_tail187 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {s₁ : ℂ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) {a b : ℤ} (d e : ℤ) (ha : 1 ≤ a) (hb : -1 ≤ b) (hb2 : b ^ 2 < a * 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun p ↦ ‖n74_b_term ζ t s₁ (-1) a b 2 d e (-1) 1 p‖) ∧
      ∑' p : ℕ × ℕ, {p : ℕ × ℕ | 6 * (2 * M) ≤ p.1}.indicator
        (fun p ↦ ‖n74_b_term ζ t s₁ (-1) a b 2 d e (-1) 1 p‖) p ≤
        C * t ^ 2 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) := by
  set N := 2 * M
  have hN : 0 < N := by omega
  have hev : Even N := ⟨M, by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hmono, hD0, hDpos, hle, -, -⟩ := n55c_lemmaP168
  obtain ⟨C, hC, hP⟩ := n74_b_P167 hN hζ hs₁ (Or.inr rfl) d e (by omega) two_pos hb2
    (Or.inr rfl) (Or.inl rfl) one_pos
  refine ⟨C * (6 * (N : ℝ) ^ 2) ^ 6, by positivity, fun t ht ht1 ↦ ?_⟩
  set x₀ := (N : ℝ) * ((6 * N : ℕ) * t)
  have hx₀ : 0 < x₀ := by positivity
  set S : Set (ℝ × ℝ) := {x | x₀ ≤ x.1}
  set Mt := π ^ 2 / 15 - x₀ * Real.log (1 / x₀)
  have hS : ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → (U, V) ∈ S → n74_b_H N a b 2 (-1) 1 U V ≤ Mt := by
    intro U V hU hV hUV
    have hUV' : x₀ ≤ U := hUV
    rw [n74_b_H171 hev]
    have h1 := hle a b U V (by exact_mod_cast ha) (by exact_mod_cast hb) hU hV
    have h2 : n55c_D x₀ ≤ n55c_D U := hmono.monotoneOn (Set.mem_Ici.2 hx₀.le)
      (Set.mem_Ici.2 hU) hUV'
    have h3 := (hDpos x₀ hx₀).2
    simp only [Mt]; linarith
  obtain ⟨hs, hbound⟩ := hP S Mt hS t ht ht1
  refine ⟨hs, le_trans (le_of_eq ?_) (hbound.trans ?_)⟩
  · refine tsum_congr fun p ↦ ?_
    by_cases hp : 6 * N ≤ p.1
    · rw [Set.indicator_of_mem (show p ∈ {p : ℕ × ℕ | 6 * N ≤ p.1} from hp),
        Set.indicator_of_mem]
      show x₀ ≤ (N : ℝ) * (p.1 * t)
      have : ((6 * N : ℕ) : ℝ) ≤ p.1 := by exact_mod_cast hp
      simp only [x₀]; gcongr
    · rw [Set.indicator_of_notMem (show p ∉ {p : ℕ × ℕ | 6 * N ≤ p.1} from hp),
        Set.indicator_of_notMem]
      show ¬ x₀ ≤ (N : ℝ) * (p.1 * t)
      have : (p.1 : ℝ) < ((6 * N : ℕ) : ℝ) := by exact_mod_cast not_le.1 hp
      simp only [x₀, not_le]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right this ht) hNr
  · have hmax : max Mt (-1) = Mt := max_eq_left (by
      have := n74_b_xlog_le hx₀
      have : 0 ≤ π ^ 2 / 15 := by positivity
      simp only [Mt]; linarith)
    rw [hmax]
    have hx₀e : x₀ = 6 * (N : ℝ) ^ 2 * t := by simp only [x₀]; push_cast; ring
    have hexp : Real.exp (Mt / ((N : ℝ) ^ 2 * t)) =
        Real.exp (π ^ 2 / (15 * (N : ℝ) ^ 2) / t) * x₀ ^ 6 := by
      have e1 : Mt / ((N : ℝ) ^ 2 * t) =
          π ^ 2 / (15 * (N : ℝ) ^ 2) / t + 6 * Real.log x₀ := by
        simp only [Mt]
        rw [one_div, Real.log_inv, hx₀e]
        field_simp
        ring
      rw [e1, Real.exp_add, ← Real.log_rpow hx₀, Real.exp_log (by positivity)]
      norm_cast
    rw [hexp, hx₀e]
    have : C / t ^ 4 * (Real.exp (π ^ 2 / (15 * (N : ℝ) ^ 2) / t) * (6 * (N : ℝ) ^ 2 * t) ^ 6) =
        C * (6 * (N : ℝ) ^ 2) ^ 6 * t ^ 2 * Real.exp (π ^ 2 / (15 * (N : ℝ) ^ 2) / t) := by
      field_simp
    rw [this]

/-- The decomposition by `m` and the bound of the part `m ≥ 6N` by the double sum. -/
lemma n75_j_decomp187 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (ha : 1 ≤ a) (hb : -1 ≤ b) (hb2 : b ^ 2 < a * 2) (had : Even (a - d)) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun m : ℕ ↦ n74_b_A171 ζ t s₁ a d m * n75_j_PhiS ζ t (-1) (l + b * m)) ∧
      n74_b_f ζ t s₁ (-1) a b 2 d (2 * l) (-1) 1 =
        ∑' m : ℕ, n74_b_A171 ζ t s₁ a d m * n75_j_PhiS ζ t (-1) (l + b * m) ∧
      ‖∑' i : ℕ, n74_b_A171 ζ t s₁ a d (i + 6 * (2 * M)) *
        n75_j_PhiS ζ t (-1) (l + b * ((i + 6 * (2 * M) : ℕ) : ℤ))‖ ≤
        C * t ^ 2 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) := by
  obtain ⟨C, hC, hT⟩ := n75_j_tail187 hζ hM hs₁ d (2 * l) ha hb hb2
  refine ⟨C, hC, fun t ht ht1 ↦ ?_⟩
  obtain ⟨hs, htail⟩ := hT t ht ht1
  set T : ℕ × ℕ → ℂ := n74_b_term ζ t s₁ (-1) a b 2 d (2 * l) (-1) 1
  have hTe : ∀ m n : ℕ, T (m, n) =
      n74_b_A171 ζ t s₁ a d m * ((-1) ^ n * n74_a_T ζ t (l + b * m) n) :=
    fun m n ↦ n75_j_term187 hζ hM b had s₁ t l m n
  set A : ℕ → ℝ := fun m ↦ ∑' n : ℕ, ‖T (m, n)‖
  have hA : Summable A := hs.prod
  set g : ℕ → ℂ := fun m ↦ n74_b_A171 ζ t s₁ a d m * n75_j_PhiS ζ t (-1) (l + b * m)
  have hgT : ∀ m, ∑' n : ℕ, T (m, n) = g m := by
    intro m; simp only [hTe, g, n75_j_PhiS]; rw [tsum_mul_left]
  have hgA : ∀ m, ‖g m‖ ≤ A m := by
    intro m; rw [← hgT]; exact norm_tsum_le_tsum_norm (hs.prod_factor m)
  have hg : Summable g := Summable.of_norm_bounded hA hgA
  have hf : n74_b_f ζ t s₁ (-1) a b 2 d (2 * l) (-1) 1 = ∑' m, g m := by
    rw [n74_b_f, hs.of_norm.tsum_prod]
    exact tsum_congr hgT
  refine ⟨hg, hf, ?_⟩
  set m₀ := 6 * (2 * M)
  have hA0 : ∀ m, 0 ≤ A m := fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _
  set I : ℕ → ℝ := {m : ℕ | m₀ ≤ m}.indicator A
  have hI : Summable I := Summable.of_nonneg_of_le
    (fun m ↦ Set.indicator_nonneg (fun m _ ↦ hA0 m) m)
    (fun m ↦ Set.indicator_le_self' (fun m _ ↦ hA0 m) m) hA
  have h1 : ∑' i : ℕ, A (i + m₀) = ∑' m, I m := by
    rw [← hI.sum_add_tsum_nat_add m₀]
    have : ∑ i ∈ range m₀, I i = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      exact Set.indicator_of_notMem (by simpa using (mem_range.1 hi)) _
    rw [this, zero_add]
    refine tsum_congr fun i ↦ ?_
    exact (Set.indicator_of_mem (show i + m₀ ∈ {m : ℕ | m₀ ≤ m} by simp) A).symm
  have h2 : ∑' m, I m = ∑' p : ℕ × ℕ, {p : ℕ × ℕ | m₀ ≤ p.1}.indicator (fun p ↦ ‖T p‖) p := by
    have hJ : Summable (fun p : ℕ × ℕ ↦ {p : ℕ × ℕ | m₀ ≤ p.1}.indicator (fun p ↦ ‖T p‖) p) :=
      Summable.of_nonneg_of_le (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p)
        (fun p ↦ Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) p) hs
    rw [hJ.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m₀ ≤ m
    · show {m : ℕ | m₀ ≤ m}.indicator A m = _
      rw [Set.indicator_of_mem (show m ∈ {m : ℕ | m₀ ≤ m} from hm)]
      exact tsum_congr fun n ↦ (Set.indicator_of_mem (show (m, n) ∈ {p : ℕ × ℕ | m₀ ≤ p.1}
        from hm) (fun p ↦ ‖T p‖)).symm
    · show {m : ℕ | m₀ ≤ m}.indicator A m = _
      rw [Set.indicator_of_notMem (show m ∉ {m : ℕ | m₀ ≤ m} from hm)]
      exact (tsum_congr fun n ↦ Set.indicator_of_notMem (show (m, n) ∉ {p : ℕ × ℕ | m₀ ≤ p.1}
        from hm) _).trans tsum_zero |>.symm
  have hAs : Summable (fun i ↦ A (i + m₀)) := (summable_nat_add_iff m₀).2 hA
  have h3 : ‖∑' i : ℕ, g (i + m₀)‖ ≤ ∑' i : ℕ, A (i + m₀) :=
    (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ hgA (i + m₀)) hAs)).trans
      ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hgA (i + m₀)) hAs).tsum_le_tsum
        (fun i ↦ hgA (i + m₀)) hAs)
  have h4 : ‖∑' i : ℕ, g (i + m₀)‖ ≤
      C * t ^ 2 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) := by
    rw [h1, h2] at h3; exact h3.trans htail
  exact h4

end MockTheta.N75
