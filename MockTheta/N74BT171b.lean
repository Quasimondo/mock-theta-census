module

public import MockTheta.N74BT171a
import Mathlib.Tactic

/-!
# v174 Theorem 171, part 2: `f = Σ_m A_m·Φ(e + 2bm)` and the limit of `f/E`
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

variable {M : ℕ} {ζ : ℂ} {s₁ : ℂ} {a b d : ℤ}

/-- The decomposition by `m` and the bound of the part `m ≥ 6N` by the double sum. -/
lemma n74_b_decomp171 (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (ha : 1 ≤ a) (hb : -1 ≤ b) (hb2 : b ^ 2 < a * 2) (had : Even (a - d)) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun m : ℕ ↦ n74_b_A171 ζ t s₁ a d m * n74_a_Phi ζ t (l + b * m)) ∧
      n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 =
        ∑' m : ℕ, n74_b_A171 ζ t s₁ a d m * n74_a_Phi ζ t (l + b * m) ∧
      ‖∑' i : ℕ, n74_b_A171 ζ t s₁ a d (i + 6 * (2 * M)) *
        n74_a_Phi ζ t (l + b * ((i + 6 * (2 * M) : ℕ) : ℤ))‖ ≤
        C * t ^ 2 * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) := by
  obtain ⟨C, hC, hT⟩ := n74_b_tail171 hζ hM hs₁ d (2 * l) ha hb hb2
  refine ⟨C, hC, fun t ht ht1 ↦ ?_⟩
  obtain ⟨hs, htail⟩ := hT t ht ht1
  set T : ℕ × ℕ → ℂ := n74_b_term ζ t s₁ 1 a b 2 d (2 * l) (-1) 1
  have hTe : ∀ m n : ℕ, T (m, n) = n74_b_A171 ζ t s₁ a d m * n74_a_T ζ t (l + b * m) n :=
    fun m n ↦ n74_b_term171 hζ hM b had s₁ t l m n
  set A : ℕ → ℝ := fun m ↦ ∑' n : ℕ, ‖T (m, n)‖
  have hA : Summable A := hs.prod
  set g : ℕ → ℂ := fun m ↦ n74_b_A171 ζ t s₁ a d m * n74_a_Phi ζ t (l + b * m)
  have hgT : ∀ m, ∑' n : ℕ, T (m, n) = g m := by
    intro m; simp only [hTe, g, n74_a_Phi]; rw [tsum_mul_left]
  have hgA : ∀ m, ‖g m‖ ≤ A m := by
    intro m; rw [← hgT]; exact norm_tsum_le_tsum_norm (hs.prod_factor m)
  have hg : Summable g := Summable.of_norm_bounded hA hgA
  have hf : n74_b_f ζ t s₁ 1 a b 2 d (2 * l) (-1) 1 = ∑' m, g m := by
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

lemma n74_b_A171_tendsto (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (s₁ : ℂ) (a d : ℤ)
    (m : ℕ) : Tendsto (fun t ↦ n74_b_A171 ζ t s₁ a d m) (𝓝[>] 0) (𝓝 (n74_b_A171z ζ s₁ a d m)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hq : Continuous (fun t : ℝ ↦ ζ * cexp (-t)) := by fun_prop
  have hc : ContinuousAt (fun t : ℝ ↦ n74_b_A171 ζ t s₁ a d m) 0 := by
    unfold n74_b_A171 qPochhammer
    refine ((continuousAt_const.mul ((hq.continuousAt).zpow₀ _ (Or.inl ?_))).mul ?_)
    · simp [hζ0]
    · exact (continuous_finsetProd _ fun i _ ↦ by fun_prop).continuousAt
  have h0 : n74_b_A171 ζ 0 s₁ a d m = n74_b_A171z ζ s₁ a d m := by
    simp [n74_b_A171, n74_b_A171z]
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

lemma n74_b_A171z_zero (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (s₁ : ℂ) (a d : ℤ)
    {m : ℕ} (hm : M ≤ m) : n74_b_A171z ζ s₁ a d m = 0 := by
  have hζM : ζ ^ M = -1 := by
    have h2 : IsPrimitiveRoot (ζ ^ M) 2 := hζ.pow (by omega) (by ring)
    exact h2.eq_neg_one_of_two_right
  unfold n74_b_A171z qPochhammer
  rw [prod_eq_zero (i := M - 1) (mem_range.2 (by omega))]
  · ring
  · rw [neg_mul, sub_neg_eq_add, ← pow_succ', Nat.sub_add_cancel hM, hζM]; ring

end MockTheta.N74
