module

public import MockTheta.N74BT169d
import Mathlib.Tactic

/-!
# v174 Theorem 169, part 5: the decomposition `f = Σ_n β_n·Φ(t, −bnt)`
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `t^{−4}e^{−γ/t} ≤ 5040t³/γ⁷`. -/
lemma n74_b_decay {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    1 / t ^ 4 * Real.exp (-(γ / t)) ≤ 5040 * t ^ 3 / γ ^ 7 := by
  have h := Real.pow_div_factorial_le_exp (γ / t) (by positivity) 7
  rw [Real.exp_neg]
  have hpos : 0 < (γ / t) ^ 7 / (Nat.factorial 7) := by positivity
  have h2 : (Real.exp (γ / t))⁻¹ ≤ ((γ / t) ^ 7 / (Nat.factorial 7))⁻¹ :=
    inv_anti₀ hpos h
  have hf : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hf] at h2
  calc 1 / t ^ 4 * (Real.exp (γ / t))⁻¹ ≤ 1 / t ^ 4 * ((γ / t) ^ 7 / 5040)⁻¹ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 5040 * t ^ 3 / γ ^ 7 := by field_simp

variable {a b c d e : ℤ} {s₁ : ℂ}

/-- The decomposition of `f` by `n`, and the sums over `m` of the moduli. -/
lemma n74_b_decomp (hs₁ : s₁ = 1 ∨ s₁ = -1) (ha : 0 < a) (hc : 0 < c) (hb : b ^ 2 < a * c)
    (had : Even (a - d)) (hce : Even (c - e)) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun n : ℕ ↦ ∑' m : ℕ, ‖n74_b_term 1 t s₁ 1 a b c d e 1 (-1) (m, n)‖) ∧
    (∀ n : ℕ, Summable (fun m : ℕ ↦ s₁ ^ m * ((n74_b_J a d t (-(b * n * t)) m : ℝ) : ℂ))) ∧
    n74_b_f 1 t s₁ 1 a b c d e 1 (-1) =
      ∑' n : ℕ, (n74_b_beta c e t n : ℂ) * n74_b_Phi s₁ a d t (-(b * n * t)) ∧
    (∀ n : ℕ, ‖(n74_b_beta c e t n : ℂ) * n74_b_Phi s₁ a d t (-(b * n * t))‖ ≤
      ∑' m : ℕ, ‖n74_b_term 1 t s₁ 1 a b c d e 1 (-1) (m, n)‖) ∧
    (∀ n : ℕ, n74_b_beta c e t n ≤ ∑' m : ℕ, ‖n74_b_term 1 t s₁ 1 a b c d e 1 (-1) (m, n)‖) ∧
    (∀ ε v : ℝ, ∑' p : ℕ × ℕ, {p : ℕ × ℕ | (((1 : ℕ) : ℝ) * (p.1 * t), ((1 : ℕ) : ℝ) * (p.2 * t)) ∈
        {x : ℝ × ℝ | ε < |x.2 - v|}}.indicator
        (fun p ↦ ‖n74_b_term 1 t s₁ 1 a b c d e 1 (-1) p‖) p =
      ∑' n : ℕ, {n : ℕ | |n * t - v| ≤ ε}ᶜ.indicator
        (fun n ↦ ∑' m : ℕ, ‖n74_b_term 1 t s₁ 1 a b c d e 1 (-1) (m, n)‖) n) := by
  have hζ : IsPrimitiveRoot (1 : ℂ) 1 := IsPrimitiveRoot.one
  obtain ⟨C, -, hP⟩ := n74_b_P167 one_pos hζ hs₁ (Or.inl rfl) d e ha hc hb (Or.inl rfl)
    (Or.inr rfl) one_pos
  have hS := (hP ∅ 0 (fun _ _ _ _ h ↦ absurd h (Set.notMem_empty _)) t ht ht1).1
  set T : ℕ × ℕ → ℂ := n74_b_term 1 t s₁ 1 a b c d e 1 (-1)
  set g : ℕ × ℕ → ℂ := fun p ↦ T (p.2, p.1)
  have hgn : Summable (fun p ↦ ‖g p‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hS
  have hg : Summable g := hgn.of_norm
  have hTe : ∀ m n : ℕ, T (m, n) = (n74_b_beta c e t n : ℂ) *
      (s₁ ^ m * ((n74_b_J a d t (-(b * n * t)) m : ℝ) : ℂ)) := by
    intro m n
    simp only [T]; rw [n74_b_term169 had hce]; push_cast; ring
  have hβ0 := n74_b_beta_pos c e t
  have hfib : ∀ n : ℕ,
      Summable (fun m : ℕ ↦ s₁ ^ m * ((n74_b_J a d t (-(b * n * t)) m : ℝ) : ℂ)) := by
    intro n
    have h := hg.prod_factor n
    have hne : (n74_b_beta c e t n : ℂ) ≠ 0 := by exact_mod_cast (hβ0 n).ne'
    have : (fun m : ℕ ↦ s₁ ^ m * ((n74_b_J a d t (-(b * n * t)) m : ℝ) : ℂ)) =
        fun m ↦ (n74_b_beta c e t n : ℂ)⁻¹ * g (n, m) := by
      funext m; simp only [g, hTe]; field_simp
    rw [this]; exact h.mul_left _
  have hsumn : ∀ n : ℕ, ∑' m : ℕ, g (n, m) =
      (n74_b_beta c e t n : ℂ) * n74_b_Phi s₁ a d t (-(b * n * t)) := by
    intro n
    simp only [g, hTe, n74_b_Phi]; rw [tsum_mul_left]
  have hf : n74_b_f 1 t s₁ 1 a b c d e 1 (-1) = ∑' p, g p := by
    rw [n74_b_f]; exact ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p ↦ T p)).symm
  refine ⟨hgn.prod, hfib, ?_, fun n ↦ ?_, fun n ↦ ?_, fun ε v ↦ ?_⟩
  · rw [hf, hg.tsum_prod]
    exact tsum_congr hsumn
  · rw [← hsumn]; exact norm_tsum_le_tsum_norm (hgn.prod_factor n)
  · refine le_trans (le_of_eq ?_) ((hgn.prod_factor n).le_tsum 0 fun _ _ ↦ norm_nonneg _)
    simp only [g, hTe, pow_zero, one_mul, norm_mul]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hβ0 n).le,
      Real.norm_of_nonneg (n74_b_J_pos a d t _ 0).le]
    simp [n74_b_J, n74_b_P]
  · set I : ℕ × ℕ → ℝ := {p : ℕ × ℕ | (((1 : ℕ) : ℝ) * (p.1 * t), ((1 : ℕ) : ℝ) * (p.2 * t)) ∈
        {x : ℝ × ℝ | ε < |x.2 - v|}}.indicator (fun p ↦ ‖T p‖)
    have hI0 : ∀ p, 0 ≤ I p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) p
    have hIs : Summable I := Summable.of_nonneg_of_le hI0
      (fun p ↦ Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) p) hS
    have hIs' : Summable (fun p : ℕ × ℕ ↦ I (p.2, p.1)) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.2 hIs
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq I]
    change ∑' p : ℕ × ℕ, I (p.2, p.1) = _
    rw [hIs'.tsum_prod]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : |(n : ℝ) * t - v| ≤ ε
    · rw [Set.indicator_of_notMem (by simpa using hn)]
      refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, I]
      rw [Set.indicator_of_notMem]
      simpa using hn
    · rw [Set.indicator_of_mem (by simpa using hn)]
      refine tsum_congr fun m ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, I]
      rw [Set.indicator_of_mem]
      simpa using hn

end MockTheta.N74
