module

public import MockTheta.N75DT180d
import Mathlib.Tactic

/-!
# v177 Theorem 180, part 5: the window argument

`W_k → Ω⁻` uniformly in the window `|kN²t − v_c| ≤ ε₀` (`n75_d_W_approx`); the window argument
(`n75_d_main180`): `|f − Ω⁻E_β| ≤ 4η|E_β|` and `|E_β| ≥ (c₂/4)e^{k_c(v_c)/τ}` for small `t`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `Σ_j e^{|E₂(j)|}2^j`, the bound for `Σ_j |R_j|`. -/
def n75_d_Rs (N : ℕ) [NeZero N] (c e : ℤ) : ℝ :=
  ∑ j : ZMod N, Real.exp |(n75_d_E1 c e j.val : ℝ)| * 2 ^ j.val

lemma n75_d_Rs_nonneg (N : ℕ) [NeZero N] (c e : ℤ) : 0 ≤ n75_d_Rs N c e :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

section Main

variable {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {a b c d e : ℤ}
  (ha : 1 ≤ a) (had : Even (a + d)) (hce : Even (c + e)) (hD : 0 < a * c - b ^ 2)
  {vc : ℝ} (hvc0 : 0 < vc) (hvc : c * vc = n60c_h vc)
include hN hζ ha had hce hD hvc0 hvc

omit hvc in
/-- `W_k → Ω⁻(ζ)` uniformly in the window. -/
lemma n75_d_W_approx {η : ℝ} (hη : 0 < η) : ∃ ε₀ t₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < t₀ ∧
    ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ k : ℕ, |k * (N ^ 2 * t) - vc| ≤ ε₀ →
      ‖n75_d_W180 N ζ a b c d e t k - n75_d_Omega N ζ a b c d e vc‖ ≤ η := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.pos
  obtain ⟨δ, hδ, hG⟩ := Metric.continuousAt_iff.1
    ((n75_d_G180_cont N ζ a b c d e).continuousAt (x := (vc, 0))) (η / 2) (by positivity)
  set Rs := n75_d_Rs N c e with hRs
  have hRs0 : 0 ≤ Rs := n75_d_Rs_nonneg N c e
  obtain ⟨-, -, -, -, -, hlim⟩ := n75_d_thm178 (b := b) hN hζ ha had
  obtain ⟨t₁, ht₁, hL⟩ := hlim (vc + 1) (by linarith) (η / (2 * (Rs + 1))) (by positivity)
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
  have hku2 : u ≤ vc + 1 / 2 := by
    have := hk.trans (min_le_right _ _); linarith [le_abs_self (u - vc)]
  -- `G` is close to `Ω`
  have hG1 : ‖n75_d_G180 N ζ a b c d e u t - n75_d_Omega N ζ a b c d e vc‖ ≤ η / 2 := by
    have h := hG (x := (u, t)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      rw [abs_of_pos ht]
      exact max_lt (by linarith) (by linarith))
    rw [dist_eq_norm, n75_d_G180_vc hN.pos] at h
    exact h.le
  -- `W` is close to `G`
  have hW1 : ‖n75_d_W180 N ζ a b c d e t k - n75_d_G180 N ζ a b c d e u t‖ ≤ η / 2 := by
    rw [n75_d_W180, n75_d_G180, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : ZMod N, ‖n75_d_R180 N ζ c e j.val u t * n75_d_L178 N ζ a b d t (j.val + N * k) -
          n75_d_R180 N ζ c e j.val u t * (n75_d_A178 N ζ a b d j.val (u / N + j.val * t) /
            (1 + 2 * (Real.exp (-(b * N * (u / N + j.val * t))) : ℂ)))‖ ≤
        ∑ j : ZMod N, Real.exp |(n75_d_E1 c e j.val : ℝ)| * 2 ^ j.val * (η / (2 * (Rs + 1))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← mul_sub, norm_mul]
          have hn : (((j.val + N * k : ℕ) : ℝ) * t) = u / N + j.val * t := by
            rw [hu]; push_cast; field_simp; ring
          have hjN : (j.val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt j).le
          have hnv : (((j.val + N * k : ℕ) : ℝ) * t) ≤ vc + 1 := by
            rw [hn]
            have h1 : u / N ≤ u := div_le_self hu0 hN1
            have h2 : (j.val : ℝ) * t ≤ N ^ 2 * t := by
              have : (j.val : ℝ) ≤ N ^ 2 := hjN.trans (by nlinarith)
              exact mul_le_mul_of_nonneg_right this ht.le
            linarith
          have h := hL t ht htt₁ (j.val + N * k) hnv
          rw [n75_d_A178_period hN hζ, hn] at h
          exact mul_le_mul (n75_d_R180_bd hN.pos hζ hc.le j.val hu0 ht.le htt) h (norm_nonneg _)
            (by positivity)
      _ = Rs * (η / (2 * (Rs + 1))) := by rw [hRs, n75_d_Rs, Finset.sum_mul]
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  calc _ ≤ ‖n75_d_W180 N ζ a b c d e t k - n75_d_G180 N ζ a b c d e u t‖ +
        ‖n75_d_G180 N ζ a b c d e u t - n75_d_Omega N ζ a b c d e vc‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η / 2 + η / 2 := add_le_add hW1 hG1
    _ = η := by ring

end Main

end MockTheta.N75
