module

public import MockTheta.N75JC47
public import MockTheta.N75HT188n
public import MockTheta.N75SCor
public import MockTheta.N77HC42
import Mathlib.Tactic

/-!
# v181 Corollary 47, the analytic part

* Theorem 188 applies to the census functions with a factor `1/(−q)` (with a sign `s = ±1`) and
  a factor `(−q)` without a sign, for the 19 forms (`N75.n75_d_forms`) and all linear terms of
  the right parity: `f/E_β → Ω⁺(ζ)`, the bounds for `|E_β|`, and `N²t·log|f| → k_c(v_c)` where
  `Ω⁺(ζ) ≠ 0`, at every root of unity of odd order (`n77_hh_thm188_forms`).
* Theorem 189 applies to the form `(2, −1, 2)` with two factors `(−q)` (`N75.n75_j_cor47`).
* With Theorems 156, 179, 180 (`n77_hh_cor42`) and Corollary 46 of v180 (`N75.n75_s_cor46`):
  `n77_hh_cor47`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75

/-- Any `v_c > 0` with `c·v_c = log(1 + e^{−v_c})`, `c ≥ 1`, is at most `v₁ = log φ`. -/
lemma n77_hh_vc_le {c : ℤ} (hc : 0 < c) {vc : ℝ} (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc))) : vc ≤ Real.log Real.goldenRatio := by
  by_contra h
  push Not at h
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2 : Real.log (1 + Real.exp (-vc)) <
      Real.log (1 + Real.exp (-Real.log Real.goldenRatio)) := by
    refine Real.log_lt_log (by positivity) ?_
    linarith [Real.exp_lt_exp.2 (show -vc < -Real.log Real.goldenRatio by linarith)]
  rw [n75_j_log_gold] at h2
  nlinarith

/-- The hypothesis of Theorem 188 for the 19 census forms, for every admissible `v_c`. -/
lemma n77_hh_hyp188 {a b c : ℤ} (h : (a, b, c) ∈ n75_d_forms) {vc : ℝ} (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc))) :
    0 < a ∧ 0 < a * c - b ^ 2 ∧ (0 ≤ b ∨ (b < 0 ∧ (b : ℝ) ^ 2 ≤ ((a : ℝ) - 1 / 2) * c ∧
      |(b : ℝ)| * vc < Real.log 2)) := by
  have hl := n75_j_log_gold_lt
  simp only [n75_d_forms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  first
  | (refine ⟨by norm_num, by norm_num, Or.inl ?_⟩; norm_num; done)
  | (have hv := n77_hh_vc_le (by norm_num) hvc0 hvc
     refine ⟨by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num, ?_⟩⟩
     simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one, one_mul]
     linarith)

/-- Theorem 188 for the 19 census forms: for all `d`, `e` with `a + d`, `c + e` even and
`s = ±1` there is `v_c > 0` with `c·v_c = log(1 + e^{−v_c})` such that at every primitive root
`ζ` of odd order `N`: `c₁e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)e^{k_c(v_c)/(N²t)}` for small `t`,
`f/E_β → Ω⁺(ζ)`, and `N²t·log|f| → k_c(v_c)` where `Ω⁺(ζ) ≠ 0`. -/
theorem n77_hh_thm188_forms : ∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
    Even (a + d) → Even (c + e) → ∀ s : ℂ, (s = 1 ∨ s = -1) →
    ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
    ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
      (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c₁ * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
        ‖n75_d_Eb N ζ c e t‖ ≤ C / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t))) ∧
      Tendsto (fun t ↦ n75_h_f188 ζ s a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
        (𝓝 (n75_h_Omega188 N ζ s a b c d e vc)) ∧
      (n75_h_Omega188 N ζ s a b c d e vc ≠ 0 →
        Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_h_f188 ζ s a b c d e t‖) (𝓝[>] 0)
          (𝓝 (n75_d_k c vc))) := by
  intro a b c h d e had hce s hs
  have hc : 0 < c := by
    simp only [n75_d_forms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨vc, hvc0, hvc⟩ := n75_d_vc_exists (c := (c : ℝ)) (by exact_mod_cast hc)
  obtain ⟨ha, hD, hyp⟩ := n77_hh_hyp188 h hvc0 hvc
  refine ⟨vc, hvc0, hvc, fun N _ hN ζ hζ ↦ ?_⟩
  obtain ⟨-, hE, hlim, hlog⟩ := n75_h_thm188_all hN hζ ha had hce hD hs hvc0 hvc hyp
  exact ⟨hE, hlim, hlog⟩

/-- **v181 Corollary 47, the analytic part.** (a) Theorem 188 applies to the census functions
with a factor `1/(−q)` with a sign `s = ±1` and a factor `(−q)` without a sign, for the 19 forms
`(a, b, c)` (`n77_hh_thm188_forms`). (b) Theorem 189 applies to the six functions
`(2, −1, 2; +, +)` with two factors `(−q)`: `(U*, V*)` is interior, `μ = π²/30`,
`f/E_τ → Ξ⁺(ζ)`, and `N²t·log|f| → π²/30` where `Ξ⁺(ζ) ≠ 0`. (c) With Theorems 156, 179 and
180 (Corollary 42, `n77_hh_cor42`) every sign-twist function of the census has a proved leading
behaviour at every root of odd order, and (d) with Corollary 46 of v180 (`n75_s_cor46`) at
every root of even order.

Scope: the functions of Theorem 188 are `n75_h_f188` (`s` the sign on the variable with
`1/(−q)`, `E_β = n75_d_Eb`, `Ω⁺ = n75_h_Omega188`) with the forms `n75_d_forms`, which the text
says are those of Theorem 169 of v174; Theorem 189 in the setting of `n75_j_thm189`; (c) and (d)
are the statements of `n77_hh_cor42` and `n75_s_cor46`, quoted by `type_of%`. Not formalised:
the census classes and counts (222, 194, 28, 6, 228, 422, 494, 916) and which census function
falls under which theorem (census data).
[formalises: v181 Corollary 47 (the analytic part)] -/
theorem n77_hh_cor47 :
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
      Even (a + d) → Even (c + e) → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
          c₁ * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
          ‖n75_d_Eb N ζ c e t‖ ≤ C / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t))) ∧
        Tendsto (fun t ↦ n75_h_f188 ζ s a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
          (𝓝 (n75_h_Omega188 N ζ s a b c d e vc)) ∧
        (n75_h_Omega188 N ζ s a b c d e vc ≠ 0 →
          Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_h_f188 ζ s a b c d e t‖) (𝓝[>] 0)
            (𝓝 (n75_d_k c vc)))) ∧
    (0 < (n75_j_pstar 2 (-1) 2).1 ∧ 0 < (n75_j_pstar 2 (-1) 2).2 ∧
      n75_j_H 2 (-1) 2 (n75_j_pstar 2 (-1) 2).1 (n75_j_pstar 2 (-1) 2).2 = π ^ 2 / 30 ∧
      ∀ {N : ℕ}, Odd N → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ N → ∀ d e : ℤ, Even d → Even e →
        Tendsto (fun t ↦ n75_j_f ζ t 2 (-1) 2 d e / n75_j_Et N ζ t 2 (-1) 2 d e) (𝓝[>] 0)
          (𝓝 (n75_j_Xi N ζ 2 (-1) 2 d e)) ∧
        (n75_j_Xi N ζ 2 (-1) 2 d e ≠ 0 →
          Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_j_f ζ t 2 (-1) 2 d e‖) (𝓝[>] 0)
            (𝓝 (π ^ 2 / 30)))) ∧
    type_of% @n77_hh_cor42 ∧ type_of% @n75_s_cor46 :=
  ⟨n77_hh_thm188_forms, n75_j_cor47.2, n77_hh_cor42, @n75_s_cor46⟩

end MockTheta.N77
