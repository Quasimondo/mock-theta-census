module

public import MockTheta.N77AL1
public import MockTheta.N75B1C87
import Mathlib.Tactic

/-!
# v220 Corollary 86 and v221 Corollary 87 without the hypothesis (L1)

`N75.n75_b1_C86a`, `n75_b1_C86b`, `n75_b1_C86`, `n75_b1_C87a`, `n75_b1_C87b`, `n75_b1_C87` take
Ramanujan's identity (L1) of v192 as the hypothesis `n75_b1_L1`; it is proved in
`MockTheta/N77AL1.lean` (`n77_a_L1`), so here they hold outright.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.V189 MockTheta.N52 MockTheta.N69 MockTheta.N48 MockTheta.V215
  MockTheta.V221 MockTheta.V216 MockTheta.N44 MockTheta.N75

/-- **Corollary 86 (a)** of v220: there is `C` such that for `q = ±i·e^{−τ}`, `τ = t(1 + iσ)`,
`0 < t ≤ ½`, `|σ| ≤ 30`: `|v₁(−q) − θ₄(q)𝒪(q)| = 2|P(q)| ≤ C·t^{−C}·e^{0.0075/t}`.

Scope: `t₀ = ½`; (L1) is `n77_a_L1`; this supersedes `N75.n75_b1_C86a`.
[formalises: v220 Corollary 86 (a)] -/
theorem n77_a_C86a : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
    ∀ ζ : ℂ, (ζ = I ∨ ζ = -I) →
      ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I))))) -
          th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
        2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ∧
      2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.0075 / t) :=
  n75_b1_C86a n77_a_L1

/-- **Corollary 86 (b)** of v220: there is `C` such that for `q = −e^{−τ}`, `0 < t ≤ ½`,
`|σ| ≤ 30`: `|2P(q) + θ₄(q)𝒪(q)| = |v₁(e^{−τ})| ≤ C·t^{−C}·e^{0.03/t}`.

Scope: `t₀ = ½`; (L1) is `n77_a_L1`; this supersedes `N75.n75_b1_C86b`.
[formalises: v220 Corollary 86 (b)] -/
theorem n77_a_C86b : ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
    ‖2 * n75_b1_P (-cexp (-(t * (1 + σ * I)))) +
        th4 (-cexp (-(t * (1 + σ * I)))) * oeF (-cexp (-(t * (1 + σ * I))))‖ =
      ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ∧
    ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.03 / t) :=
  n75_b1_C86b n77_a_L1

/-- **Corollary 86** of v220, both parts (`n77_a_C86a`, `n77_a_C86b`).

Scope: `t₀ = ½`; (L1) is `n77_a_L1`; this supersedes `N75.n75_b1_C86`.
[formalises: v220 Corollary 86] -/
theorem n77_a_C86 :
    (∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
      ∀ ζ : ℂ, (ζ = I ∨ ζ = -I) →
        ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I))))) -
            th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
          2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ∧
        2 * ‖n75_b1_P (ζ * cexp (-(t * (1 + σ * I))))‖ ≤
          C * t ^ (-C) * Real.exp (0.0075 / t)) ∧
    (∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 30 →
      ‖2 * n75_b1_P (-cexp (-(t * (1 + σ * I)))) +
          th4 (-cexp (-(t * (1 + σ * I)))) * oeF (-cexp (-(t * (1 + σ * I))))‖ =
        ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ∧
      ‖n75_b1_v1 (cexp (-(t * (1 + σ * I))))‖ ≤ C * t ^ (-C) * Real.exp (0.03 / t)) :=
  n75_b1_C86 n77_a_L1

/-- **Corollary 87 (a)** of v221: there is `C` such that for every primitive sixth root of unity
`ζ` (`ζ² − ζ + 1 = 0`), `q = ζe^{−τ}`, `0 < t ≤ ½`, `|σ| ≤ √15`:
`|2P(q) + θ₄(q)·𝒪(q)| = |v₁(−q)| ≤ C·t^{−C}·e^{0.0023/t}`.

Scope: `t₀ = ½`; (L1) is `n77_a_L1`; this supersedes `N75.n75_b1_C87a`.
[formalises: v221 Corollary 87 (a)] -/
theorem n77_a_C87a : ∃ C : ℝ, ∀ ζ : ℂ, ζ ^ 2 - ζ + 1 = 0 →
    ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ √15 →
      ‖2 * n75_b1_P (ζ * cexp (-(t * (1 + σ * I)))) +
          th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
        ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ∧
      ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ≤ C * t ^ (-C) * Real.exp (0.0023 / t) :=
  n75_b1_C87a n77_a_L1

lemma n77_a_P_conj (z : ℂ) : n75_b1_P ((starRingEnd ℂ) z) = (starRingEnd ℂ) (n75_b1_P z) := by
  rw [n75_b1_P, n75_b1_P, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  simp [map_prod]

lemma n77_a_tau_conj (t σ : ℝ) : (starRingEnd ℂ) (n44_tau t (-σ)) = n44_tau t σ := by
  simp [n44_tau, Complex.conj_ofReal]

lemma n77_a_sqrt_conj {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    (starRingEnd ℂ) ((π / n44_tau t (-σ)) ^ (1 / 2 : ℂ)) = (π / n44_tau t σ) ^ (1 / 2 : ℂ) := by
  have hre : 0 < (π / n44_tau t σ).re := by
    have hn : 0 < Complex.normSq (n44_tau t σ) := Complex.normSq_pos.2 (by
      intro h; have := congrArg Complex.re h; simp [n44_tau] at this; linarith)
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have : (n44_tau t σ).re = t := by simp [n44_tau]
    rw [this]; positivity
  have harg : (π / n44_tau t σ).arg ≠ π := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.1 h).1; linarith
  have h := Complex.cpow_conj (π / n44_tau t σ) (1 / 2 : ℂ) harg
  have h2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have h3 : (starRingEnd ℂ) (π / n44_tau t σ) = π / n44_tau t (-σ) := by
    rw [map_div₀, Complex.conj_ofReal, ← n77_a_tau_conj t σ, Complex.conj_conj]
  rw [h2, h3] at h
  rw [h]

/-- Conjugation turns the expansion at `ζ = e^{iπ/3}` and `−σ` into one at `ζ̄` and `σ`. -/
lemma n77_a_conj_step {t σ : ℝ} (ht : 0 < t) {J : ℕ} {d : ℕ → ℂ} {w ε E : ℂ}
    (h : -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t (-σ))) =
      (π / n44_tau t (-σ)) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (w / (18 * n44_tau t (-σ))) *
        (∑ j ∈ range J, d j * n44_tau t (-σ) ^ j + ε)) + E) :
    -2 * n75_b1_P ((starRingEnd ℂ) n44_z6 * cexp (-n44_tau t σ)) =
      (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (I / √3) *
        (cexp ((starRingEnd ℂ) w / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, (starRingEnd ℂ) (d j) * n44_tau t σ ^ j + (starRingEnd ℂ) ε)) +
        (starRingEnd ℂ) E := by
  have e := congrArg (starRingEnd ℂ) h
  have hl : (starRingEnd ℂ) n44_z6 * cexp (-n44_tau t σ) =
      (starRingEnd ℂ) (n44_z6 * cexp (-n44_tau t (-σ))) := by
    rw [map_mul, ← Complex.exp_conj, map_neg, n77_a_tau_conj]
  rw [hl, n77_a_P_conj]
  have hr := e
  simp only [map_mul, map_add, map_neg, map_sum, map_pow, map_div₀, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat, ← Complex.exp_conj, n77_a_tau_conj, n77_a_sqrt_conj ht,
    neg_neg] at hr
  rw [← hr]

/-- **Corollary 87 (b)** of v221 at both primitive sixth roots `ζ = e^{±iπ/3}`: for every `J ≥ 1`
there are `t₀`, `C` such that for `0 < t ≤ t₀`, `τ = t(1 + iσ)`:

* at `ζ = e^{iπ/3}`: for `0 ≤ σ ≤ λ`,
  `−2P(ζe^{−τ}) = (π/τ)^{1/2}·(−i/√3)·e^{iV/(18τ)}·(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈` with
  `|ε| ≤ C|τ|^J`, `|𝔈| ≤ C·t^{−C}·e^{V/(72t)}`, and for `−λ ≤ σ ≤ 0` the same with
  `e^{−iV/(18τ)}` and `d⁻_j`;
* at `ζ̄ = e^{−iπ/3}` the conjugate expansions: for `0 ≤ σ ≤ λ`,
  `−2P(ζ̄e^{−τ}) = (π/τ)^{1/2}·(i/√3)·e^{iV/(18τ)}·(Σ_{j<J} d̄⁻_jτ^j + ε) + 𝔈`, and for
  `−λ ≤ σ ≤ 0` the same with `e^{−iV/(18τ)}` and `d̄⁺_j`.

Scope: `λ = √15`, `d^±_j`, `V` as in `N48.n48_T229`; the expansion at `ζ̄` is stated with the
conjugate coefficients (`P`, `θ₄`, `𝒪` have real coefficients); (L1) is `n77_a_L1`; this
supersedes `N75.n75_b1_C87b`.
[formalises: v221 Corollary 87 (b)] -/
theorem n77_a_C87b : ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧
    ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      ((0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * n44_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * n44_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))) ∧
      ((0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ,
        -2 * n75_b1_P ((starRingEnd ℂ) n44_z6 * cexp (-n44_tau t σ)) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (I / √3) * (cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, (starRingEnd ℂ) (n44_d6m n48_ccm263 n48_bm263 j) *
            n44_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ,
        -2 * n75_b1_P ((starRingEnd ℂ) n44_z6 * cexp (-n44_tau t σ)) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (I / √3) *
          (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, (starRingEnd ℂ) (n44_d6p n48_ccp263 n48_bp263 j) *
            n44_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))) := by
  intro J hJ
  obtain ⟨t₀, C, ht₀, h⟩ := n75_b1_C87b n77_a_L1 J hJ
  have hn : ∀ t σ : ℝ, ‖n44_tau t (-σ)‖ = ‖n44_tau t σ‖ := fun t σ ↦ by
    rw [← n77_a_tau_conj t σ, Complex.norm_conj]
  refine ⟨t₀, C, ht₀, fun t σ ht htt ↦ ⟨h t σ ht htt, fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩⟩
  · obtain ⟨ε, E, he, hε, hE⟩ := (h t (-σ) ht htt).2 (by linarith) (by linarith)
    refine ⟨(starRingEnd ℂ) ε, (starRingEnd ℂ) E, ?_, by rwa [Complex.norm_conj, ← hn],
      by rwa [Complex.norm_conj]⟩
    have := n77_a_conj_step ht he
    rwa [show (starRingEnd ℂ) (-(I * (Vcl : ℂ))) = I * Vcl by
      simp [Complex.conj_ofReal]] at this
  · obtain ⟨ε, E, he, hε, hE⟩ := (h t (-σ) ht htt).1 (by linarith) (by linarith)
    refine ⟨(starRingEnd ℂ) ε, (starRingEnd ℂ) E, ?_, by rwa [Complex.norm_conj, ← hn],
      by rwa [Complex.norm_conj]⟩
    have := n77_a_conj_step ht he
    rwa [show (starRingEnd ℂ) (I * (Vcl : ℂ)) = -(I * Vcl) by
      simp [Complex.conj_ofReal]] at this

/-- **Corollary 87** of v221, both parts (`n77_a_C87a`, `n77_a_C87b`), at both primitive sixth
roots for (b).

Scope: as in `n77_a_C87b`; (L1) is `n77_a_L1`; this supersedes `N75.n75_b1_C87`.
[formalises: v221 Corollary 87] -/
theorem n77_a_C87 :
    (∃ C : ℝ, ∀ ζ : ℂ, ζ ^ 2 - ζ + 1 = 0 →
      ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ √15 →
        ‖2 * n75_b1_P (ζ * cexp (-(t * (1 + σ * I)))) +
            th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
          ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ∧
        ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ≤ C * t ^ (-C) * Real.exp (0.0023 / t)) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧
      ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
        ((0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (I * Vcl / (18 * n44_tau t σ)) *
            (∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * n44_tau t σ ^ j + ε)) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
        (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
            (∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * n44_tau t σ ^ j + ε)) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))) ∧
        ((0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ,
          -2 * n75_b1_P ((starRingEnd ℂ) n44_z6 * cexp (-n44_tau t σ)) =
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (I / √3) * (cexp (I * Vcl / (18 * n44_tau t σ)) *
            (∑ j ∈ range J, (starRingEnd ℂ) (n44_d6m n48_ccm263 n48_bm263 j) *
              n44_tau t σ ^ j + ε)) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
        (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ,
          -2 * n75_b1_P ((starRingEnd ℂ) n44_z6 * cexp (-n44_tau t σ)) =
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (I / √3) *
            (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
            (∑ j ∈ range J, (starRingEnd ℂ) (n44_d6p n48_ccp263 n48_bp263 j) *
              n44_tau t σ ^ j + ε)) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))))) :=
  ⟨n77_a_C87a, n77_a_C87b⟩

end MockTheta.N77
