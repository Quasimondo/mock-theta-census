module

public import MockTheta.N77TCensusCounts
public import MockTheta.N77HC41
public import MockTheta.N77HC42
import Mathlib.Tactic

/-!
# v176 Corollary 41 and v177 Corollary 42 with the census table

The analytic parts (`N77.n77_hh_cor41`, `N77.n77_hh_cor42`) together with the census counts
(`n77_tt_counts41`, `n77_tt_counts42`, by `decide +kernel` over the census table
`n77_tt_census`) and the statements for each census function of the families: the parameters of
every census function of the family satisfy the hypotheses (the 19 forms, `a ≡ d`, `c ≡ e`,
positive definite), checked over the table.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75 MockTheta.K159

lemma n77_tt_forms19_eq : n77_tt_forms19 = n75_d_forms := rfl

lemma n77_tt_all_forms : n77_tt_census.all (fun x ↦
    !(n77_tt_f176 x || n77_tt_f177 x || n77_tt_f169 x) ||
      n77_tt_forms19.contains (n77_tt_form x)) = true := by
  decide +kernel

lemma n77_tt_all_parpd : n77_tt_census.all (fun x ↦ n77_tt_par x && n77_tt_pd x) = true := by
  decide +kernel

lemma n77_tt_all_sign : n77_tt_census.all (fun x ↦
    (x.s₁ == 1 || x.s₁ == -1) && (x.s₂ == 1 || x.s₂ == -1)) = true := by
  decide +kernel

/-- The form of a census function of the families of Theorems 176, 177, 169 is one of the 19. -/
lemma n77_tt_mem_forms {x : n77_tt_Cen} (hx : x ∈ n77_tt_census)
    (h : (n77_tt_f176 x || n77_tt_f177 x || n77_tt_f169 x) = true) :
    (x.a, x.b, x.c) ∈ n75_d_forms := by
  have h1 := List.all_eq_true.1 n77_tt_all_forms x hx
  rw [h] at h1
  simpa [n77_tt_form, n77_tt_forms19_eq] using h1

lemma n77_tt_parpd {x : n77_tt_Cen} (hx : x ∈ n77_tt_census) :
    Even (x.a - x.d) ∧ Even (x.c - x.e) ∧ Even (x.a + x.d) ∧ Even (x.c + x.e) ∧ 0 < x.a ∧
      0 < x.c ∧ x.b ^ 2 < x.a * x.c := by
  have h1 := List.all_eq_true.1 n77_tt_all_parpd x hx
  simp only [n77_tt_par, n77_tt_pd, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h1
  refine ⟨?_, ?_, ?_, ?_, h3, h4, h5⟩ <;> rw [Int.even_iff] <;> omega

lemma n77_tt_sign {x : n77_tt_Cen} (hx : x ∈ n77_tt_census) :
    ((x.s₁ : ℂ) = 1 ∨ (x.s₁ : ℂ) = -1) ∧ ((x.s₂ : ℂ) = 1 ∨ (x.s₂ : ℂ) = -1) := by
  have h1 := List.all_eq_true.1 n77_tt_all_sign x hx
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  obtain ⟨h1 | h1, h2 | h2⟩ := h1 <;> simp [h1, h2]

lemma n77_tt_f177_s2 {x : n77_tt_Cen} (h : n77_tt_f177 x = true) : x.s₂ = 1 := by
  simp only [n77_tt_f177, n77_tt_pat, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

lemma n77_tt_f169_s2 {x : n77_tt_Cen} (h : n77_tt_f169 x = true) : x.s₂ = 1 := by
  simp only [n77_tt_f169, n77_tt_pat, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-- **v176 Corollary 41, with the census table.** (A) the analytic part `n77_hh_cor41`;
(B) the census counts `n77_tt_counts41`: 916 = 300 + 228 + 194 + 194 (228 = 194 + 28 + 6), the
same 19 forms in the families of Theorems 176, 177, 169, the 166 functions of Theorem 176 with
`c = 2, 3` are exactly its functions of the class "neither", 361 = 181 + 166 + 14; (C) for every
census function of the family `((−q), (−q); −, +)`: `f/ψ → 1/(1 + 2e^{−bv_c})` and
`t·log|f| → k_c(v_c)` (Theorem 176); of `((−q), 1/(−q); −, +)`: `f → 2/3` (Theorem 177); with
two factors `1/(−q)`: bounded on the radius with the limit `f°(1)` (Lemma P155); of
`(1/(−q), (−q); −, +)`: `t·log|f| → k_c(v_c) = max H_odd`, `κ(1) = κ_term` (Theorem 169).

Scope: the census is the table `n77_tt_census` (data from the census files, with the classes of
the census report); the counts and the hypotheses for each function are checked over it by
`decide +kernel`; the functions are those of `n75_d_f176`, `n75_d_f177`, `n74_a_ft`, `n74_b_f`
with the parameters of the table. Not formalised: the agreement with the measured exponents,
that the 361 exponents are not rational, and the value `1/240` for the 14 functions of
Theorem 168 (only their count and class).
[formalises: v176 Corollary 41 (given the census table, except irrationality and 1/240)] -/
theorem n77_tt_cor41 :
    type_of% n77_hh_cor41 ∧ type_of% n77_tt_counts41 ∧
    (∀ x ∈ n77_tt_census, n77_tt_f176 x = true →
      ∃ vc : ℝ, 0 < vc ∧ x.c * vc = Real.log (1 + Real.exp (-vc)) ∧
        Tendsto (fun t ↦ n75_d_f176 x.a x.b x.c x.d x.e t / (n75_d_psi x.c x.e t : ℂ))
          (𝓝[>] 0) (𝓝 (1 / (1 + 2 * (Real.exp (-(x.b * vc)) : ℂ)))) ∧
        Tendsto (fun t ↦ t * Real.log ‖n75_d_f176 x.a x.b x.c x.d x.e t‖) (𝓝[>] 0)
          (𝓝 (n75_d_k x.c vc))) ∧
    (∀ x ∈ n77_tt_census, n77_tt_f177 x = true →
      Tendsto (fun t ↦ n75_d_f177 x.a x.b x.c x.d x.e x.s₂ t) (𝓝[>] 0) (𝓝 (2 / 3))) ∧
    (∀ x ∈ n77_tt_census, n77_tt_inv2 x = true →
      (∃ ρ₀ B : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        ‖∑' p, n74_a_ft (ρ * 1) x.s₁ x.s₂ x.a x.b x.c x.d x.e p‖ ≤ B) ∧
      Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * 1) x.s₁ x.s₂ x.a x.b x.c x.d x.e p) (𝓝[<] 1)
        (𝓝 (kf_fcirc 1 1 x.s₁ x.s₂ x.a x.b x.c x.d x.e))) ∧
    (∀ x ∈ n77_tt_census, n77_tt_f169 x = true →
      Tendsto (fun t ↦ t * Real.log ‖n74_b_f 1 t x.s₁ 1 x.a x.b x.c x.d x.e 1 (-1)‖) (𝓝[>] 0)
        (𝓝 (n74_b_kc x.c (n74_b_vc x.c))) ∧
      n74_b_Hmax 1 x.a x.b x.c 1 (-1) = n74_b_kc x.c (n74_b_vc x.c)) := by
  obtain ⟨-, hlim, hinv, h169, -⟩ := n77_hh_cor41
  refine ⟨n77_hh_cor41, n77_tt_counts41, fun x hx h ↦ ?_, fun x hx h ↦ ?_,
    fun x hx _ ↦ ?_, fun x hx h ↦ ?_⟩
  · have hf := n77_tt_mem_forms hx (by simp [h])
    exact (hlim _ _ _ hf x.d x.e).2
  · have hf := n77_tt_mem_forms hx (by simp [h])
    have := (hlim _ _ _ hf x.d x.e).1
    rwa [n77_tt_f177_s2 h, Int.cast_one]
  · obtain ⟨h1, h2, -, -, h5, -, h7⟩ := n77_tt_parpd hx
    obtain ⟨s1, s2⟩ := n77_tt_sign hx
    exact hinv _ _ s1 s2 _ _ _ _ _ h1 h2 h5 h7
  · have hf := n77_tt_mem_forms hx (by simp [h])
    obtain ⟨h1, h2, -, -, -, -, -⟩ := n77_tt_parpd hx
    obtain ⟨s1, -⟩ := n77_tt_sign hx
    obtain ⟨-, hl, hm⟩ := h169 _ _ _ hf x.d x.e h1 h2 _ s1
    exact ⟨hl, hm⟩

/-- **v177 Corollary 42, with the census table.** (A) the analytic parts `n77_hh_cor42`;
(B) the census counts `n77_tt_counts42`: the 194 functions of the family of Theorem 179 have
1,115 cells at roots of odd order (orders 1 to 13), all with the measured exponent `0`, and
494 = 300 + 194 functions are bounded at the roots of odd order; (C) at every primitive root
`ζ` of odd order `N`, every census function of the family `((−q), 1/(−q); −, +)` has the radial
limit `f°(ζ)` (Theorem 179), every census function with two factors `1/(−q)` is bounded on the
radius with the limit `f°(ζ)` (Theorem 156, Observation M39), and every census function of the
family `((−q), (−q); −, +)` satisfies `f/E_β → Ω⁻(ζ)` and, where `Ω⁻(ζ) ≠ 0`,
`t·log|f| → k_c(v_c)/N²` (Theorem 180).

Scope: as in `n77_hh_cor42` for the functions; the census is the table `n77_tt_census`, the counts
and the hypotheses for each function checked over it by `decide +kernel`. Not formalised: the
identification of `k_c(v_c)/(4π²)` with the census exponent (numerical).
[formalises: v177 Corollary 42 (given the census table)] -/
theorem n77_tt_cor42 :
    type_of% n77_hh_cor42 ∧ type_of% n77_tt_counts42 ∧
    (∀ x ∈ n77_tt_census, n77_tt_f177 x = true →
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        Tendsto (fun t ↦ n75_d_f179 ζ x.a x.b x.c x.d x.e x.s₂ t) (𝓝[>] 0)
          (𝓝 (n75_d_fcirc179 N ζ x.a x.b x.c x.d x.e x.s₂))) ∧
    (∀ x ∈ n77_tt_census, n77_tt_inv2 x = true →
      ∀ (N : ℕ) (ζ : ℂ), Odd N → IsPrimitiveRoot ζ N →
      (∃ ρ₀ B : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        ‖∑' p, n74_a_ft (ρ * ζ) x.s₁ x.s₂ x.a x.b x.c x.d x.e p‖ ≤ B) ∧
      Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * ζ) x.s₁ x.s₂ x.a x.b x.c x.d x.e p) (𝓝[<] 1)
        (𝓝 (kf_fcirc N ζ x.s₁ x.s₂ x.a x.b x.c x.d x.e))) ∧
    (∀ x ∈ n77_tt_census, n77_tt_f176 x = true →
      ∃ vc : ℝ, 0 < vc ∧ x.c * vc = Real.log (1 + Real.exp (-vc)) ∧
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        Tendsto (fun t ↦ n75_d_f180 ζ x.a x.b x.c x.d x.e t / n75_d_Eb N ζ x.c x.e t) (𝓝[>] 0)
          (𝓝 (n75_d_Omega N ζ x.a x.b x.c x.d x.e vc)) ∧
        (n75_d_Omega N ζ x.a x.b x.c x.d x.e vc ≠ 0 →
          Tendsto (fun t ↦ t * Real.log ‖n75_d_f180 ζ x.a x.b x.c x.d x.e t‖) (𝓝[>] 0)
            (𝓝 (n75_d_k x.c vc / N ^ 2)))) := by
  obtain ⟨h1, h2, h3⟩ := n77_hh_cor42
  refine ⟨n77_hh_cor42, n77_tt_counts42, fun x hx h ↦ ?_, fun x hx _ N ζ hN hζ ↦ ?_,
    fun x hx h ↦ ?_⟩
  · have hf := n77_tt_mem_forms hx (by simp [h])
    obtain ⟨-, -, ha, hc, -, -, -⟩ := n77_tt_parpd hx
    obtain ⟨-, s2⟩ := n77_tt_sign hx
    exact h1 _ _ _ hf _ _ ha hc _ s2
  · obtain ⟨ha, hc, -, -, h5, -, h7⟩ := n77_tt_parpd hx
    obtain ⟨s1, s2⟩ := n77_tt_sign hx
    exact h2 N ζ hN hζ _ _ s1 s2 _ _ _ _ _ ha hc h5 h7
  · have hf := n77_tt_mem_forms hx (by simp [h])
    obtain ⟨-, -, ha, hc, -, -, -⟩ := n77_tt_parpd hx
    exact h3 _ _ _ hf _ _ ha hc

end MockTheta.N77
