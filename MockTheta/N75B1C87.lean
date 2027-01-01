module

public import MockTheta.N75B1C86
public import MockTheta.N75B1P279
public import MockTheta.N48T229
import Mathlib.Tactic

/-!
# v221 Corollary 87: `P` at the sixth roots of unity

Given (L1) (`n75_b1_L1`): (a) for `q = ζe^{−τ}`, `ζ` a primitive sixth root of unity, `|σ| ≤ √15`:
`|2P(q) + θ₄(q)𝒪(q)| = |v₁(−q)| ≤ C·t^{−C}·e^{0.0023/t}` (Lemma P279 (a) at `−ζ`, a primitive
third root); (b) at `ζ = e^{iπ/3}` the expansion of `−2P(ζe^{−τ})` from Theorem 229 of v216
(`N48.n48_T229`), Lemma P280 (`V221.lemmaP280`) and (a).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V189 MockTheta.N52 MockTheta.N69 MockTheta.N48 MockTheta.V215
  MockTheta.V221 MockTheta.V216 MockTheta.N44

/-- `e^{iπ/3}` is a root of `ζ² − ζ + 1`. -/
lemma n75_b1_z6_root : n44_z6 ^ 2 - n44_z6 + 1 = 0 := by
  rw [n44_z6, zeta6_eq]; linear_combination (om ^ 2 - om + 1) * om_sq_add

/-- **Corollary 87 (a)** of v221: given (L1), there is `C` such that for every primitive sixth
root of unity `ζ` (`ζ² − ζ + 1 = 0`), `q = ζe^{−τ}`, `0 < t ≤ ½`, `|σ| ≤ √15`:
`|2P(q) + θ₄(q)·𝒪(q)| = |v₁(−q)| ≤ C·t^{−C}·e^{0.0023/t}`.

Scope: (L1) of v192 is the hypothesis `n75_b1_L1`; `t₀ = ½`; the proof is that of the text
(Lemma P279 (a) at the primitive third root `−ζ`).
[formalises: v221 Corollary 87 (a, given L1)] -/
theorem n75_b1_C87a (hL1 : n75_b1_L1) : ∃ C : ℝ, ∀ ζ : ℂ, ζ ^ 2 - ζ + 1 = 0 →
    ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ √15 →
      ‖2 * n75_b1_P (ζ * cexp (-(t * (1 + σ * I)))) +
          th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
        ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ∧
      ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ≤ C * t ^ (-C) * Real.exp (0.0023 / t) := by
  obtain ⟨C, hC⟩ := n75_b1_P279a
  refine ⟨|C|, fun ζ hζ t σ ht ht2 hσ ↦ ⟨?_, ?_⟩⟩
  · have h6 : ζ ^ 6 = 1 := by linear_combination (ζ ^ 3 - 1) * (ζ + 1) * hζ
    have hn : ‖ζ‖ = 1 := n75_b1_norm_root (isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, h6⟩)
    have h := hL1 _ (n75_b1_norm_lt hn ht σ)
    rw [h]; congr 1; ring
  · have h15 : √15 ≤ 70 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hξ : (-ζ) ^ 2 + -ζ + 1 = 0 := by linear_combination hζ
    have := (hC t σ ht ht2 (hσ.trans h15)).2 (-ζ) hξ
    rw [neg_mul_eq_neg_mul]
    rw [show (0.02 : ℝ) / (9 * t) = 0.02 / 9 / t by rw [div_div]] at this
    exact n75_b1_fin_mono ht (by linarith) (by norm_num) this

/-- `‖(π/τ)^{1/2}‖ ≤ 2·t^{−1/2}` for `τ = t(1 + iσ)`, `t > 0`. -/
lemma n75_b1_norm_sqrt (t σ : ℝ) (ht : 0 < t) :
    ‖(π / n44_tau t σ) ^ (1 / 2 : ℂ)‖ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  have h := Complex.norm_cpow_le (π / n44_tau t σ) (1 / 2)
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have him : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hre, him, mul_zero, Real.exp_zero, div_one] at h
  have hτ : t ≤ ‖n44_tau t σ‖ := by
    rw [n44_tau, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have : 1 ≤ ‖(1 : ℂ) + σ * I‖ := by
      have := Complex.abs_re_le_norm ((1 : ℂ) + σ * I)
      simpa using this
    nlinarith
  have hτ0 : 0 < ‖n44_tau t σ‖ := ht.trans_le hτ
  have hn : ‖(π : ℂ) / n44_tau t σ‖ = π / ‖n44_tau t σ‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hn] at h
  refine h.trans ?_
  have h1 : π / ‖n44_tau t σ‖ ≤ 4 * t⁻¹ := by
    rw [div_le_iff₀ hτ0]
    have := Real.pi_lt_d2
    have : 4 * t⁻¹ * t = 4 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ 4 * t⁻¹)]
  calc (π / ‖n44_tau t σ‖) ^ (1 / 2 : ℝ) ≤ (4 * t⁻¹) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = 2 * t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow ht.le,
          ← Real.rpow_neg ht.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul
          (by norm_num)]
        norm_num

/-- The core of Corollary 87 (b): with `𝒪(q) = A + E₀`, `|E₀| ≤ C₁t^{−C₁}e^{V/(72t)}`, the rest
`−2P(q) − (π/τ)^{1/2}·â₀·A` is at most `D·t^{−D}·e^{V/(72t)}`. -/
lemma n75_b1_C87_core (hL1 : n75_b1_L1) {C₁ : ℝ} :
    ∃ t₀ D : ℝ, 0 < t₀ ∧ C₁ ≤ D ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 → ∀ A E₀ : ℂ,
      oeF (n44_z6 * cexp (-n44_tau t σ)) = A + E₀ →
      ‖E₀‖ ≤ C₁ * t ^ (-C₁) * Real.exp (Vcl / (72 * t)) →
      ‖-2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) -
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * A‖ ≤
        D * t ^ (-D) * Real.exp (Vcl / (72 * t)) := by
  obtain ⟨t₂, C₂, ht₂, hC80⟩ := n48_C80
  obtain ⟨C₃, hC₃⟩ := n75_b1_C87a hL1
  obtain ⟨-, ha0, ha1, heta, -⟩ := lemmaP280
  set M := max (max |C₁| |C₂|) |C₃| + 1
  have hM1 : |C₁| ≤ M := by linarith [le_max_left |C₁| |C₂|, le_max_left (max |C₁| |C₂|) |C₃|]
  have hM2 : |C₂| ≤ M := by linarith [le_max_right |C₁| |C₂|, le_max_left (max |C₁| |C₂|) |C₃|]
  have hM3 : |C₃| ≤ M := by linarith [le_max_right (max |C₁| |C₂|) |C₃|]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM1
  refine ⟨min (min t₂ (1 / 30)) (1 / 2), 9 * M + 1, by positivity,
    (le_abs_self _).trans (by linarith), fun t σ ht htt hσ A E₀ hO hE₀ ↦ ?_⟩
  have ht2 : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht30 : t ≤ 1 / 30 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : t ≤ 1 := by linarith
  have hVl := V210.Vcl_le'
  have hVg := V210.Vcl_ge
  set τ := n44_tau t σ with hτ
  set q := n44_z6 * cexp (-τ) with hq
  set X := Real.exp (Vcl / (72 * t)) with hX
  set R := (π / τ) ^ (1 / 2 : ℂ) with hR
  set S := ∑' j : ℤ, ahat j * cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2) with hS
  -- the decomposition
  have hre : 0 < τ.re := by simp [hτ, n44_tau, ht]
  have hθ : th4 q = R * S := lemmaP280.1 τ hre
  have hn6 : ‖n44_z6‖ = 1 := by
    rw [n44_z6, Complex.norm_exp]; simp
  have hql : ‖q‖ < 1 := n75_b1_norm_lt hn6 ht σ
  have hL := hL1 q hql
  have hdec : -2 * n75_b1_P q - R * (-I / √3) * A =
      R * ((-I / √3) * E₀ + (S - ahat 0) * oeF q) - n75_b1_v1 (-q) := by
    rw [ha0]
    linear_combination -hL + oeF q * hθ + R * (-I / √3) * hO
  -- the bounds
  have hRn : ‖R‖ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := n75_b1_norm_sqrt t σ ht
  have hI3 : ‖(-I / √3 : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hη : ‖S - ahat 0‖ ≤ 3 * Real.exp (-π ^ 2 / (144 * t)) := heta t σ ht ht30 hσ
  have hOn : ‖oeF q‖ ≤ C₂ * t ^ (-C₂) * Real.exp (Vcl / (36 * t)) := (hC80 t σ ht ht2 hσ).2.2.1
  have hvn : ‖n75_b1_v1 (-q)‖ ≤ |C₃| * t ^ (-|C₃|) * Real.exp (0.0023 / t) := by
    have := (hC₃ n44_z6 n75_b1_z6_root t σ ht (by linarith) hσ).2
    exact n75_b1_fin_mono ht ht1 le_rfl this
  -- powers
  have hp : ∀ C, |C| ≤ M → |C| * t ^ (-|C|) ≤ M * t ^ (-M) := fun C hC ↦
    n75_b1_rpow_le ht ht1 (abs_nonneg _) hC hC
  have hpa : ∀ C : ℝ, C * t ^ (-C) ≤ M * t ^ (-M) ∨ |C| > M := fun C ↦ by
    rcases le_or_gt |C| M with h | h
    · exact Or.inl ((N44.n44_rpow_abs ht ht1).trans (hp C h))
    · exact Or.inr h
  have hP1 : C₁ * t ^ (-C₁) ≤ M * t ^ (-M) := (hpa C₁).resolve_right (not_lt.2 hM1)
  have hP2 : C₂ * t ^ (-C₂) ≤ M * t ^ (-M) := (hpa C₂).resolve_right (not_lt.2 hM2)
  have hP3 : |C₃| * t ^ (-|C₃|) ≤ M * t ^ (-M) := hp C₃ hM3
  have hX1 : Real.exp (-π ^ 2 / (144 * t)) * Real.exp (Vcl / (36 * t)) ≤ X := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have := Real.pi_gt_three
    have h9 : 9 ≤ π ^ 2 := by nlinarith
    nlinarith [mul_pos ht ht]
  have hX2 : Real.exp (0.0023 / t) ≤ X :=
    Real.exp_le_exp.2 (by rw [div_le_div_iff₀ ht (by positivity)]; nlinarith)
  have hMt : 0 ≤ M * t ^ (-M) := by positivity
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hT : 0 ≤ t ^ (-(1 / 2 : ℝ)) := by positivity
  -- assemble
  have hin : ‖(-I / √3) * E₀ + (S - ahat 0) * oeF q‖ ≤ 4 * (M * t ^ (-M) * X) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖(-I / √3 : ℂ)‖ * ‖E₀‖ ≤ M * t ^ (-M) * X := by
      calc ‖(-I / √3 : ℂ)‖ * ‖E₀‖ ≤ 1 * (C₁ * t ^ (-C₁) * X) :=
            mul_le_mul hI3 hE₀ (norm_nonneg _) zero_le_one
        _ ≤ M * t ^ (-M) * X := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hP1 hX0
    have h2 : ‖S - ahat 0‖ * ‖oeF q‖ ≤ 3 * (M * t ^ (-M) * X) := by
      calc ‖S - ahat 0‖ * ‖oeF q‖ ≤ (3 * Real.exp (-π ^ 2 / (144 * t))) *
            (C₂ * t ^ (-C₂) * Real.exp (Vcl / (36 * t))) :=
            mul_le_mul hη hOn (norm_nonneg _) (by positivity)
        _ = 3 * (C₂ * t ^ (-C₂)) * (Real.exp (-π ^ 2 / (144 * t)) *
            Real.exp (Vcl / (36 * t))) := by ring
        _ ≤ 3 * (M * t ^ (-M)) * X := by
            refine mul_le_mul (by linarith) hX1 (by positivity) (by positivity)
        _ = _ := by ring
    linarith
  rw [hdec]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hA : ‖R‖ * ‖(-I / √3) * E₀ + (S - ahat 0) * oeF q‖ ≤
      8 * (t ^ (-(1 / 2 : ℝ)) * (M * t ^ (-M))) * X := by
    calc ‖R‖ * ‖(-I / √3) * E₀ + (S - ahat 0) * oeF q‖
        ≤ (2 * t ^ (-(1 / 2 : ℝ))) * (4 * (M * t ^ (-M) * X)) :=
          mul_le_mul hRn hin (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hB : ‖n75_b1_v1 (-q)‖ ≤ M * t ^ (-M) * X :=
    hvn.trans (mul_le_mul (hP3) hX2 (Real.exp_pos _).le hMt)
  have hpow : t ^ (-(1 / 2 : ℝ)) * t ^ (-M) = t ^ (-(M + 1 / 2)) := by
    rw [← Real.rpow_add ht]; ring_nf
  have hmono : t ^ (-M) ≤ t ^ (-(M + 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hfin : 9 * M * t ^ (-(M + 1 / 2)) ≤ (9 * M + 1) * t ^ (-(9 * M + 1)) :=
    n75_b1_rpow_le ht ht1 (by positivity) (by linarith) (by linarith)
  have hB' : M * t ^ (-M) * X ≤ M * t ^ (-(M + 1 / 2)) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hM0) hX0
  calc ‖R‖ * ‖(-I / √3) * E₀ + (S - ahat 0) * oeF q‖ + ‖n75_b1_v1 (-q)‖
      ≤ 8 * (t ^ (-(1 / 2 : ℝ)) * (M * t ^ (-M))) * X + M * t ^ (-(M + 1 / 2)) * X := by
        linarith
    _ = 9 * M * t ^ (-(M + 1 / 2)) * X := by
        rw [show t ^ (-(1 / 2 : ℝ)) * (M * t ^ (-M)) = M * (t ^ (-(1 / 2 : ℝ)) * t ^ (-M)) by
          ring, hpow]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfin hX0

/-- **Corollary 87 (b)** of v221: given (L1), with `ζ = e^{iπ/3}`, for every `J ≥ 1` there are
`t₀`, `C` such that for `0 < t ≤ t₀`, `τ = t(1 + iσ)`: for `0 ≤ σ ≤ λ`,
`−2P(ζe^{−τ}) = (π/τ)^{1/2}·(−i/√3)·e^{iV/(18τ)}·(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈` with `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{V/(72t)}`, and for `−λ ≤ σ ≤ 0` the same with `e^{−iV/(18τ)}` and `d⁻_j`.

Scope: (L1) is the hypothesis `n75_b1_L1`; `λ = √15`, `d^±_j`, `V` as in `N48.n48_T229`; only
`ζ = e^{iπ/3}` (the text's `ζ`; `ζ̄` follows by conjugation, (d) of Theorem 229, not stated
here). The proof is that of the text (Theorem 229, Lemma P280, (a)).
[formalises: v221 Corollary 87 (b, given L1)] -/
theorem n75_b1_C87b (hL1 : n75_b1_L1) : ∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧
    ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * n44_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
        (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * n44_tau t σ ^ j + ε)) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) := by
  intro J hJ
  obtain ⟨t₁, C₁, ht₁, hT⟩ := n48_T229.1 J hJ
  obtain ⟨t₂, D, ht₂, hCD, hcore⟩ := n75_b1_C87_core hL1 (C₁ := C₁)
  refine ⟨min t₁ t₂, D, lt_min ht₁ ht₂, fun t σ ht htt ↦ ⟨fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩⟩
  · obtain ⟨ε, E₀, hO, hε, hE₀⟩ := (hT t σ ht (htt.trans (min_le_left _ _))).1 h0 h1
    have hσ : |σ| ≤ √15 := abs_le.2 ⟨by linarith [Real.sqrt_nonneg 15], h1⟩
    refine ⟨ε, _, (add_sub_cancel _ _).symm, hε.trans (mul_le_mul_of_nonneg_right hCD
      (by positivity)), hcore t σ ht (htt.trans (min_le_right _ _)) hσ _ E₀ hO hE₀⟩
  · obtain ⟨ε, E₀, hO, hε, hE₀⟩ := (hT t σ ht (htt.trans (min_le_left _ _))).2 h0 h1
    have hσ : |σ| ≤ √15 := abs_le.2 ⟨h0, by linarith [Real.sqrt_nonneg 15]⟩
    refine ⟨ε, _, (add_sub_cancel _ _).symm, hε.trans (mul_le_mul_of_nonneg_right hCD
      (by positivity)), hcore t σ ht (htt.trans (min_le_right _ _)) hσ _ E₀ hO hE₀⟩

/-- **Corollary 87** of v221, both parts, given (L1) (see `n75_b1_C87a`, `n75_b1_C87b`).

Scope: (L1) of v192 is the hypothesis `n75_b1_L1`; (b) at `ζ = e^{iπ/3}` only, see `n75_b1_C87b`.
[formalises: v221 Corollary 87 (given L1)] -/
theorem n75_b1_C87 (hL1 : n75_b1_L1) :
    (∃ C : ℝ, ∀ ζ : ℂ, ζ ^ 2 - ζ + 1 = 0 →
      ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ √15 →
        ‖2 * n75_b1_P (ζ * cexp (-(t * (1 + σ * I)))) +
            th4 (ζ * cexp (-(t * (1 + σ * I)))) * oeF (ζ * cexp (-(t * (1 + σ * I))))‖ =
          ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ∧
        ‖n75_b1_v1 (-(ζ * cexp (-(t * (1 + σ * I)))))‖ ≤
          C * t ^ (-C) * Real.exp (0.0023 / t)) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧
      ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
        (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) * (cexp (I * Vcl / (18 * n44_tau t σ)) *
            (∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * n44_tau t σ ^ j + ε)) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
        (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) =
          (π / n44_tau t σ) ^ (1 / 2 : ℂ) * (-I / √3) *
            (cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
              (∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * n44_tau t σ ^ j + ε)) + E ∧
          ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))) :=
  ⟨n75_b1_C87a hL1, n75_b1_C87b hL1⟩

end MockTheta.N75
