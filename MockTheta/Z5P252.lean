module

public import MockTheta.Z5P252f
import Mathlib.Tactic

/-!
# v213 Lemma P252 for general `A`, `B`

`F_s(q) = Σ_m s^m·q^{Am²/2 + Bm}/(q; q)_m` (`Fs`). Part (a), the bound of the terms, is
`termA_le` (`MockTheta/Z5P252a.lean`); part (b), the asymptotic expansion of `F_s(e^{−h})` to every
order by the recipe (S), is `lemmaP252_gen` (`MockTheta/Z5P252f.lean`) in the parameters
`(A, B, X)`. Here: the constant `K = X^B(X + A(1 − X))^{−1/2}`, the saddle `X ∈ (0, 1)` with
`1 − X = sX^A` for every `s > 0`, `A ≥ 0` (`s < 1` if `A = 0`), and the lemma in the variable `s`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.Z5

open MockTheta.V190 MockTheta.V213 MockTheta.Z5.P252

/-! ### The constant -/

lemma P252.Kq_eq (P : Prm) :
    Kq P = ((P.X ^ P.B * (P.X + P.A * (1 - P.X)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
  have hX0 := P.hX0
  have hX1 := P.hX1
  have hA := P.hA
  have h1X : 0 < 1 - P.X := by linarith
  have hg : gA P 0 = ((-P.B * mu P - Real.log (1 - P.X) / 2 : ℝ) : ℂ) := by
    rw [gA, x0c, neg_zero, Complex.exp_zero, mul_one, add_zero,
      show (1 : ℂ) - (P.X : ℂ) = ((1 - P.X : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h1X.le]
    push_cast; ring
  have hS : 0 < P.X + P.A * (1 - P.X) := by nlinarith
  have hD : (1 - P.X) * Dr P = P.X + P.A * (1 - P.X) := by
    rw [Dr]; field_simp; ring
  have hsq1 : √(1 - P.X) = Real.exp (Real.log (1 - P.X) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1X]; ring_nf
  have hXB : P.X ^ P.B = Real.exp (-P.B * mu P) := by
    rw [Real.rpow_def_of_pos hX0, mu]; ring_nf
  have hneg : (P.X + P.A * (1 - P.X)) ^ (-(1 / 2) : ℝ) = (√(P.X + P.A * (1 - P.X)))⁻¹ := by
    rw [Real.rpow_neg hS.le, Real.sqrt_eq_rpow]
  rw [Kq, hg, ← ofReal_exp, ← ofReal_div]
  congr 1
  rw [hXB, hneg, ← hD, Real.sqrt_mul h1X.le, hsq1, sub_eq_add_neg, Real.exp_add,
    Real.exp_neg]
  field_simp

/-! ### The saddle -/

lemma P252.rpow_mono {A : ℝ} (hA : 0 ≤ A) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ A ≤ y ^ A := Real.rpow_le_rpow hx hxy hA

/-- For `s > 0`, `A ≥ 0` (`s < 1` if `A = 0`) the equation `1 − X = sX^A` has exactly one root
in `(0, 1)`. -/
lemma P252.exists_unique_X {A s : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (hs1 : A = 0 → s < 1) :
    ∃! X : ℝ, 0 < X ∧ X < 1 ∧ 1 - X = s * X ^ A := by
  set f : ℝ → ℝ := fun X ↦ 1 - X - s * X ^ A
  have hf : ContinuousOn f (Icc 0 1) := by
    rcases eq_or_lt_of_le hA with h0 | hpos
    · simp only [f, ← h0, Real.rpow_zero]; fun_prop
    · exact (continuousOn_const.sub continuousOn_id).sub
        (continuousOn_const.mul (Real.continuous_rpow_const hpos.le).continuousOn)
  have hf0 : 0 < f 0 := by
    rcases eq_or_lt_of_le hA with h0 | hpos
    · simp only [f, ← h0, Real.rpow_zero]; linarith [hs1 h0.symm]
    · simp only [f, Real.zero_rpow hpos.ne']; norm_num
  have hf1 : f 1 < 0 := by simp only [f, Real.one_rpow]; linarith
  obtain ⟨X, hX, hfX⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨hf1.le, hf0.le⟩)
  have hX0 : X ≠ 0 := by rintro rfl; linarith
  have hX1 : X ≠ 1 := by rintro rfl; linarith
  refine ⟨X, ⟨lt_of_le_of_ne hX.1 (Ne.symm hX0), lt_of_le_of_ne hX.2 hX1, by
    simp only [f] at hfX; linarith⟩, fun Y ⟨hY0, hY1, hY⟩ ↦ ?_⟩
  simp only [f] at hfX
  rcases lt_trichotomy Y X with h | h | h
  · have := P252.rpow_mono hA hY0.le h.le
    nlinarith
  · exact h
  · have := P252.rpow_mono hA hX.1 h.le
    nlinarith

/-! ### Lemma P252 -/

/-- **Lemma P252 (b)** for general `A`, `B`, in the variable `s`. -/
theorem lemmaP252_b {A B s X : ℝ} (hA : 0 ≤ A) (hX0 : 0 < X) (hX1 : X < 1)
    (hXs : 1 - X = s * X ^ A) (J : ℕ) :
    ∃ h₀ > 0, ∃ C, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ ε : ℂ, ‖ε‖ ≤ C * h ^ J ∧
      (Fs A B s h : ℂ) = cexp ((PsiA A s (-Real.log X) / h : ℝ) : ℂ) *
        (((X ^ B * (X + A * (1 - X)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range J, aS A B ((X : ℂ) / (1 - X)) j * (h : ℂ) ^ j + ε)) := by
  set P : Prm := ⟨A, B, X, hA, hX0, hX1⟩
  have hs : sP P = s := by
    have h1 := one_sub_X_eq P
    have hXA : 0 < X ^ A := Real.rpow_pos_of_pos hX0 A
    change 1 - X = sP P * X ^ A at h1
    exact mul_right_cancel₀ hXA.ne' (h1.symm.trans hXs)
  obtain ⟨C, hC⟩ := lemmaP252_gen (P := P) J
  refine ⟨hq0 P, hq0_pos, C, fun h hh hh0 ↦ ?_⟩
  obtain ⟨ε, hε, he⟩ := hC h hh hh0
  refine ⟨ε, hε, ?_⟩
  rw [← hs, he, P252.Kq_eq]
  rfl

/-- **Lemma P252** (v213): (a) for every real `A`, `B`, `s > 0`, `h > 0` and `m ≥ 0`,
`s^m·Q^{Am²/2 + Bm}/(Q; Q)_m ≤ exp(Ψ(hm)/h − B·hm)`, `Q = e^{−h}`; (b) for `s > 0`, `A ≥ 0`
(`s < 1` if `A = 0`) and real `B` the equation `1 − X = sX^A` has exactly one root `X ∈ (0, 1)`,
and with `μ* = −log X`, `y = X/(1 − X)`, for every `J`, as `h → 0+`,
`F_s(e^{−h}) = e^{Ψ(μ*)/h}·X^B(X + A(1 − X))^{−1/2}·(Σ_{j<J} a_j(A, B; y)h^j + O(h^J))`.

[formalises: v213 Lemma P252]

Scope: `F_s(e^{−h})` is the real series `Fs` (`Σ_m s^m e^{−h(Am²/2 + Bm)}/Π_{1≤j≤m}(1 − e^{−hj})`),
`Ψ` is `PsiA` with the real dilogarithm `Li₂(x) = Σ xⁿ/n²`; `a_j(A, B; y)` is the recipe (S)
(`aS`, `MockTheta/RecipeS.lean`); `O(h^J)` is an explicit `|ε| ≤ Ch^J` for `0 < h ≤ h₀`. The
inputs Lemma P190 (Laplace) and Lemma P191 (the expansion of `log 1/(x; Q)_∞`) of v190 are the
formalised `laplace_bound_J` and `lemmaP191`; Poisson's summation formula and the transformation
of `η` are Mathlib's. -/
theorem lemmaP252 :
    (∀ (A B s h : ℝ), 0 < s → 0 < h → ∀ m : ℕ,
      termA A B s h m ≤ Real.exp (PsiA A s (h * m) / h - B * (h * m))) ∧
    (∀ (A B s : ℝ), 0 ≤ A → 0 < s → (A = 0 → s < 1) →
      (∃! X : ℝ, 0 < X ∧ X < 1 ∧ 1 - X = s * X ^ A) ∧
      ∀ X : ℝ, 0 < X → X < 1 → 1 - X = s * X ^ A → ∀ J : ℕ,
        ∃ h₀ > 0, ∃ C, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ ε : ℂ, ‖ε‖ ≤ C * h ^ J ∧
          (Fs A B s h : ℂ) = cexp ((PsiA A s (-Real.log X) / h : ℝ) : ℂ) *
            (((X ^ B * (X + A * (1 - X)) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) *
              (∑ j ∈ Finset.range J, aS A B ((X : ℂ) / (1 - X)) j * (h : ℂ) ^ j + ε))) :=
  ⟨fun _ _ _ _ hs hh m ↦ termA_le hs hh m, fun _ _ _ hA hs hs1 ↦
    ⟨P252.exists_unique_X hA hs hs1, fun _ hX0 hX1 hXs J ↦ lemmaP252_b hA hX0 hX1 hXs J⟩⟩

end MockTheta.Z5
