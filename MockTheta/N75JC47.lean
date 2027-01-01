module

public import MockTheta.N75JT189
public import MockTheta.N75DC41
import Mathlib.Tactic

/-!
# v181 Corollary 47, the analytic part: the hypotheses of Theorems 188 and 189

* For the 19 census forms (`N75.n75_d_forms`): `b ∈ {−1, 1, 2}`, and for `b = −1`,
  `(a − ½)c ≥ 1` and `v_c ≤ v₁ = log φ < log 2`; so the hypothesis of Theorem 188
  (`N74.n74_b_hyp169`) holds (`n75_j_cor47`).
* For the form `(2, −1, 2)` of the six functions with two factors `(−q)`: the maximiser of
  `H_odd` is `(log φ, log φ)`, interior, and Theorem 189 gives `f/E_τ → Ξ⁺(ζ)` and, where
  `Ξ⁺(ζ) ≠ 0`, `N²t·log|f| → π²/30` (the exponent `1/120`).
-/

@[expose] public section

open Finset Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.N55 MockTheta.N74

/-- `v_c ≤ v₁ = log φ` for `c ≥ 1`. -/
lemma n75_j_vc_le {c : ℤ} (hc : 0 < c) : n74_b_vc c ≤ Real.log Real.goldenRatio := by
  obtain ⟨h0, h1⟩ := n74_b_vc_spec hc
  rw [n55c_g_one] at h1
  by_contra h
  push Not at h
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 : Real.log (1 + Real.exp (-n74_b_vc c)) <
      Real.log (1 + Real.exp (-Real.log Real.goldenRatio)) := by
    refine Real.log_lt_log (by positivity) ?_
    linarith [Real.exp_lt_exp.2 (show -n74_b_vc c < -Real.log Real.goldenRatio by linarith)]
  rw [n75_j_log_gold] at h2
  nlinarith

lemma n75_j_log_gold_lt : Real.log Real.goldenRatio < Real.log 2 :=
  Real.log_lt_log Real.goldenRatio_pos Real.goldenRatio_lt_two

/-- The hypothesis of Theorem 188 for `b ∈ {−1, 1, 2}` with `(a − ½)c ≥ 1` when `b = −1`. -/
lemma n75_j_hyp188 {a b c : ℤ} (hc : 0 < c) (hb : b = -1 ∨ b = 1 ∨ b = 2)
    (hab : b = -1 → (1 : ℝ) ≤ ((a : ℝ) - 1 / 2) * c) : n74_b_hyp169 a b c := by
  rcases hb with rfl | rfl | rfl
  · refine Or.inr ⟨by norm_num, by simpa using hab rfl, ?_⟩
    have := n75_j_vc_le hc
    have := n75_j_log_gold_lt
    simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul]
    linarith
  · exact Or.inl (by norm_num)
  · exact Or.inl (by norm_num)

/-- **Corollary 47** of v181, the analytic part: the hypothesis of Theorem 188 holds for the 19
census forms, and Theorem 189 applies to the form `(2, −1, 2)` with `μ = π²/30`.

Scope: the 19 forms are `n75_d_forms` (the table of v176, which the text says are the forms of
Theorem 169 of v174 and of Theorem 188); the hypothesis of Theorem 188 is `N74.n74_b_hyp169` with
`v_c = N74.n74_b_vc c` (the form of `n75_h_thm188_all`); for `(2, −1, 2)` the setting of
`n75_j_thm189`. Not formalised: the census classes and counts (222, 6, 228, 422, 916), which are
data of the census, and the combination with Theorems 156, 179, 180 and Corollary 46.
[formalises: v181 Corollary 47 (the hypotheses of Theorems 188 and 189)] -/
theorem n75_j_cor47 :
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → 0 < a ∧ 0 < c ∧ b ^ 2 < a * c ∧
      n74_b_hyp169 a b c) ∧
    (0 < (n75_j_pstar 2 (-1) 2).1 ∧ 0 < (n75_j_pstar 2 (-1) 2).2 ∧
      n75_j_H 2 (-1) 2 (n75_j_pstar 2 (-1) 2).1 (n75_j_pstar 2 (-1) 2).2 = π ^ 2 / 30 ∧
      ∀ {N : ℕ}, Odd N → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ N → ∀ d e : ℤ, Even d → Even e →
        Tendsto (fun t ↦ n75_j_f ζ t 2 (-1) 2 d e / n75_j_Et N ζ t 2 (-1) 2 d e) (𝓝[>] 0)
          (𝓝 (n75_j_Xi N ζ 2 (-1) 2 d e)) ∧
        (n75_j_Xi N ζ 2 (-1) 2 d e ≠ 0 →
          Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_j_f ζ t 2 (-1) 2 d e‖) (𝓝[>] 0)
            (𝓝 (π ^ 2 / 30)))) := by
  have hb : (-1 : ℤ) ^ 2 < 2 * 2 := by norm_num
  obtain ⟨hU, hV⟩ := n75_j_pstar_pos (a := 2) (b := -1) (c := 2) (by norm_num) (by norm_num) hb
    (by norm_num)
  obtain ⟨hp, hv⟩ := n75_j_gold
  have hμ : n75_j_H 2 (-1) 2 (n75_j_pstar 2 (-1) 2).1 (n75_j_pstar 2 (-1) 2).2 = π ^ 2 / 30 := by
    rw [hp]; exact hv
  refine ⟨fun a b c h ↦ ?_, hU, hV, hμ, fun {N} hN {ζ} hζ d e hd he ↦ ?_⟩
  · simp only [n75_d_forms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact ⟨by norm_num, by norm_num, by norm_num,
      n75_j_hyp188 (by norm_num) (by norm_num) (fun _ ↦ by norm_num)⟩
  · have had : Even (2 + d) := even_two.add hd
    have hce : Even (2 + e) := even_two.add he
    obtain ⟨-, -, hT, -, -⟩ := n75_j_thm189 hN hζ (by norm_num) (by norm_num) hb had hce
    obtain ⟨-, -, -, hlim, hlog⟩ := hT hU hV
    exact ⟨hlim, fun hΞ ↦ by rw [← hμ]; exact hlog hΞ⟩

end MockTheta.N75
