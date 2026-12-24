module

public import MockTheta.N75HT188a
import Mathlib.Tactic

/-!
# v181 Theorem 188, part 2: the blocks and the window (case `b ≥ 0`)

`f = Σ_k β_{Nk}·W_k` with `W_k = Σ_{j<N} R_j(kN²t, t)·I_{Nk+j}` (`n75_h_f188_blocks`); for `b ≥ 0`
the `I_n` are bounded uniformly, and `W_k → Ω⁺(ζ)` uniformly in the window `|kN²t − v_c| ≤ ε₀`
(`n75_h_W_approx`). The window argument (`n75_h_main188`) is that of Theorem 180 of v177
(`N75.n75_d_main180`), without the part `Σ β_n T_n`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `W_k = Σ_j R_j(kN²t, t)·I_{Nk+j}`. -/
def n75_h_W188 (N : ℕ) [NeZero N] (ζ : ℂ) (s : ℂ) (a b c d e : ℤ) (t : ℝ) (k : ℕ) : ℂ :=
  ∑ j : ZMod N, n75_d_R180 N ζ c e j.val (k * (N ^ 2 * t)) t *
    n75_h_I188 ζ a b d s t (j.val + N * k)

section Blocks

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  {s : ℂ} (ha : 0 < a) (had : Even (a + d)) (hce : Even (c + e)) (hc : 0 < c)
  (hs : s = 1 ∨ s = -1) (hb : 0 ≤ b) {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
include hN hζ ha had hce hc hs hb hvc0 hvc

/-- The bounds of `β_n`, `I_n`, `W_k`, and the block decomposition of `f`. -/
lemma n75_h_f188_blocks : ∃ A CI : ℝ, 0 < A ∧ 0 < CI ∧ ∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
    (∀ n : ℕ, ‖n75_h_I188 ζ a b d s t n‖ ≤ CI) ∧
    (∀ k : ℕ, ‖n75_h_W188 N ζ s a b c d e t k‖ ≤ n75_d_Rs N c e * CI) ∧
    (∀ n : ℕ, ‖n75_d_beta180 ζ c e t n‖ ≤
      A * Real.exp (n75_d_k c vc / (N ^ 2 * t)) * Real.exp (-t) ^ n) ∧
    Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n) ∧
    Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k)) ∧
    Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k) ∧
    n75_h_f188 ζ s a b c d e t =
      ∑' k, n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k := by
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hI⟩ := n75_h_I_bd hN hζ ha had hs hb
  obtain ⟨A, hA, hs2⟩ := n75_d_beta180_sum hN hζ hc hce hvc0 hvc 0
  have hCI : 0 < C / (1 - ϑ) := div_pos hC (by linarith)
  refine ⟨A, C / (1 - ϑ), hA, hCI, fun t ht ht1 ↦ ?_⟩
  have htt : t ≤ 1 := by
    have : (1 : ℝ) ≤ N ^ 2 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
      nlinarith
    nlinarith
  obtain ⟨hg, -⟩ := n75_d_geom ht htt
  set E := Real.exp (n75_d_k c vc / (N ^ 2 * t)) with hE
  have hIb : ∀ n : ℕ, ‖n75_h_I188 ζ a b d s t n‖ ≤ C / (1 - ϑ) := fun n ↦ (hI t ht htt n).2.2
  have hb' : ∀ n : ℕ, ‖n75_d_beta180 ζ c e t n‖ ≤ A * E * Real.exp (-t) ^ n := by
    intro n
    have h := hs2 t ht htt n
    simpa using h
  have hbI : ∀ n : ℕ, ‖n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n‖ ≤
      C / (1 - ϑ) * (A * E) * Real.exp (-t) ^ n := by
    intro n
    rw [norm_mul]
    calc _ ≤ (A * E * Real.exp (-t) ^ n) * (C / (1 - ϑ)) :=
          mul_le_mul (hb' n) (hIb n) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsI : Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_h_I188 ζ a b d s t n) :=
    Summable.of_norm_bounded (hg.mul_left _) hbI
  have hsβ : Summable (fun n ↦ n75_d_beta180 ζ c e t n) :=
    Summable.of_norm_bounded (hg.mul_left _) hb'
  have hinj : Function.Injective (fun k : ℕ ↦ N * k) := fun x y h ↦
    Nat.eq_of_mul_eq_mul_left hN.pos h
  have hWb : ∀ k : ℕ, ‖n75_h_W188 N ζ s a b c d e t k‖ ≤ n75_d_Rs N c e * (C / (1 - ϑ)) := by
    intro k
    rw [n75_h_W188, n75_d_Rs, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (n75_d_R180_bd hN.pos hζ hc.le j.val (by positivity) ht.le htt) (hIb _)
      (norm_nonneg _) (by positivity)
  have hblock : ∀ k : ℕ, ∑ j : ZMod N, n75_d_beta180 ζ c e t (j.val + N * k) *
      n75_h_I188 ζ a b d s t (j.val + N * k) =
      n75_d_beta180 ζ c e t (N * k) * n75_h_W188 N ζ s a b c d e t k := by
    intro k
    rw [n75_h_W188, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm j.val, n75_d_beta180_block hN hζ hce t k j.val]
    ring
  have hres : ∀ j : ZMod N, Summable (fun k : ℕ ↦ n75_d_beta180 ζ c e t (j.val + N * k) *
      n75_h_I188 ζ a b d s t (j.val + N * k)) := fun j ↦
    hsI.comp_injective (i := fun k : ℕ ↦ j.val + N * k) fun x y h ↦
      Nat.eq_of_mul_eq_mul_left hN.pos (Nat.add_left_cancel h)
  have hsW : Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k) *
      n75_h_W188 N ζ s a b c d e t k) := by
    refine (summable_sum (s := Finset.univ) fun j _ ↦ hres j).congr fun k ↦ ?_
    exact hblock k
  refine ⟨hIb, hWb, hb', hsI, hsβ.comp_injective hinj, hsW, ?_⟩
  rw [n75_h_f188, Nat.sumByResidueClasses hsI N, ← Summable.tsum_finsetSum fun j _ ↦ hres j]
  exact tsum_congr hblock

omit hvc hce in
/-- `W_k → Ω⁺(ζ)` uniformly in the window. -/
lemma n75_h_W_approx {η : ℝ} (hη : 0 < η) : ∃ ε₀ t₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ k : ℕ, |k * (N ^ 2 * t) - vc| ≤ ε₀ →
      ‖n75_h_W188 N ζ s a b c d e t k - n75_h_Omega188 N ζ s a b c d e vc‖ ≤ η := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  have hv : Real.exp (-(b * vc)) < 2 := by
    have : Real.exp (-(b * vc)) ≤ 1 := Real.exp_le_one_iff.2 (by
      rw [neg_nonpos]; exact mul_nonneg (by exact_mod_cast hb) hvc0.le)
    linarith
  obtain ⟨δ, hδ, hG⟩ := Metric.continuousAt_iff.1
    (n75_h_G188_cont (N := N) ζ hs a b c d e hv) (η / 2) (by positivity)
  set Rs := n75_d_Rs N c e with hRs
  have hRs0 : 0 ≤ Rs := n75_d_Rs_nonneg N c e
  obtain ⟨t₁, ht₁, hL⟩ := n75_h_IJ hN hζ ha had hs hb (ε := η / (2 * (Rs + 1))) (by positivity)
  refine ⟨min (δ / 2) (1 / 2), min t₁ (min (δ / 2) (1 / (2 * N ^ 2))), by positivity,
    min_le_right _ _, by positivity, fun t ht ht₀ k hk ↦ ?_⟩
  have htt₁ : t ≤ t₁ := ht₀.trans (min_le_left _ _)
  have htδ : t ≤ δ / 2 := ht₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htN : t ≤ 1 / (2 * N ^ 2) := ht₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hNt : (N : ℝ) ^ 2 * t ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at htN; linarith
  have htt : t ≤ 1 := by nlinarith
  set u : ℝ := k * (N ^ 2 * t) with hu
  have hu0 : 0 ≤ u := by positivity
  have hku : |u - vc| ≤ δ / 2 := hk.trans (min_le_left _ _)
  have hG1 : ‖n75_h_G188 N ζ s a b c d e u t - n75_h_Omega188 N ζ s a b c d e vc‖ ≤ η / 2 := by
    have h := hG (x := (u, t)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_pos ht]
      exact max_lt (by linarith) (by linarith))
    rw [dist_eq_norm, n75_h_G188_vc hN.pos] at h
    exact h.le
  have hW1 : ‖n75_h_W188 N ζ s a b c d e t k - n75_h_G188 N ζ s a b c d e u t‖ ≤ η / 2 := by
    rw [n75_h_W188, n75_h_G188, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : ZMod N, ‖n75_d_R180 N ζ c e j.val u t * n75_h_I188 ζ a b d s t (j.val + N * k) -
          n75_d_R180 N ζ c e j.val u t * n75_h_J N ζ a b d s j.val (u / N + j.val * t)‖ ≤
        ∑ j : ZMod N, Real.exp |(n75_d_E1 c e j.val : ℝ)| * 2 ^ j.val * (η / (2 * (Rs + 1))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← mul_sub, norm_mul]
          have hn : (((j.val + N * k : ℕ) : ℝ) * t) = u / N + j.val * t := by
            rw [hu]; push_cast; field_simp; ring
          have h := hL t ht htt₁ (j.val + N * k)
          rw [hn, n75_h_J_period hN.pos hζ] at h
          exact mul_le_mul (n75_d_R180_bd hN.pos hζ hc.le j.val hu0 ht.le htt) h (norm_nonneg _)
            (by positivity)
      _ = Rs * (η / (2 * (Rs + 1))) := by rw [hRs, n75_d_Rs, Finset.sum_mul]
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  calc _ ≤ ‖n75_h_W188 N ζ s a b c d e t k - n75_h_G188 N ζ s a b c d e u t‖ +
        ‖n75_h_G188 N ζ s a b c d e u t - n75_h_Omega188 N ζ s a b c d e vc‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add hW1 hG1
    _ = η := by ring

end Blocks

end MockTheta.N75
