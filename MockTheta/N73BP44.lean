module

public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# Lemma P44 of v75: the other halves `ǔ`, `v̌` in the exact formula for `F̌`

Notation of v12, v18, v75 (`MockTheta.N21Z`): `Im x > 0`, `b = √x`, `q = e^{2πix}`,
`p = e^{−πi/x}`, `z = e^{2πia}`, `T = p·e^{2πia/x}`, `F̌(v) = Σ q^{n²+n}vⁿ/(−q; q)ₙ`
(`N21.n21_Fc`), `I`, `J`, `P` as in Theorem Z of v18 (`n21_I x δ`, `n21_J x δ`, `n21_P x`), and
the other halves of the pair `u`, `v` (v75)

  `ǔ(r) = Σ_{k≥0} (−1)ᵏr^{2k²+3k+1}/(−r; r²)_{k+1}`,
  `v̌(r) = Σ_{k≥0} (−1)ᵏr^{2k²+k−1}/(−r; r²)_{k+1}`

(`n73b_uc`, `n73b_vc`; `v̌` is written as `r⁻¹·Σ (−1)ᵏr^{2k²+k}/(−r; r²)_{k+1}`).

* `n73b_uc_neg`, `n73b_vc_neg`: `ǔ(−p) = −F_a(p)`, `v̌(−p) = −F_b(p)/p` (termwise);
* `n73b_lemmaP44`: **Lemma P44**, from (Z↓) of Theorem Z (v18) and (B2), (B3) of Theorem B (v12);
* `n73b_lemmaP44_half`: the two cases `a = ½`, `a = ½ + x`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N21

/-- `ǔ(r) = Σ_{k≥0} (−1)ᵏr^{2k²+3k+1}/(−r; r²)_{k+1}` (v75). -/
def n73b_uc (r : ℂ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * r ^ (2 * k ^ 2 + 3 * k + 1) / (-r; r ^ 2)_(k + 1)

/-- `v̌(r) = Σ_{k≥0} (−1)ᵏr^{2k²+k−1}/(−r; r²)_{k+1}` (v75), written with the factor `r⁻¹`. -/
def n73b_vc (r : ℂ) : ℂ :=
  r⁻¹ * ∑' k : ℕ, (-1) ^ k * r ^ (2 * k ^ 2 + k) / (-r; r ^ 2)_(k + 1)

lemma n73b_neg_one_pow_sq (k : ℕ) : ((-1 : ℂ)) ^ (2 * k ^ 2) = 1 := by
  rw [pow_mul]; simp

/-- `ǔ(−p) = −F_a(p)`. -/
theorem n73b_uc_neg (p : ℂ) : n73b_uc (-p) = -n21_Fa p := by
  rw [n73b_uc, n21_Fa, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [neg_neg, neg_sq, neg_pow p]
  have e : ((-1 : ℂ)) ^ (2 * k ^ 2 + 3 * k + 1) = -((-1) ^ k) := by
    rw [show 2 * k ^ 2 + 3 * k + 1 = 2 * k ^ 2 + 2 * k + k + 1 by ring, pow_succ, pow_add,
      pow_add, n73b_neg_one_pow_sq, pow_mul]
    simp
  rw [e]
  have : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination (-(p ^ (2 * k ^ 2 + 3 * k + 1) / (p; p ^ 2)_(k + 1))) * this

/-- `v̌(−p) = −F_b(p)/p`. -/
theorem n73b_vc_neg (p : ℂ) : n73b_vc (-p) = -(n21_Fb p / p) := by
  rw [n73b_vc, n21_Fb, ← tsum_div_const, inv_neg, neg_mul, ← tsum_mul_left, neg_inj]
  refine tsum_congr fun k ↦ ?_
  rw [neg_neg, neg_sq, neg_pow p]
  have e : ((-1 : ℂ)) ^ (2 * k ^ 2 + k) = (-1) ^ k := by
    rw [pow_add, n73b_neg_one_pow_sq, one_mul]
  rw [e]
  have : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination (p⁻¹ * p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_(k + 1)) * this

variable {x : ℂ} {δ : ℝ}

/-- **Lemma P44** of v75. For `Im x > 0` and `a` with `T = p·e^{2πia/x} = 1`, `z = e^{2πia}`:
`−F̌(1/z)/(2z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·ǔ(−p) + p·I(a/b)·v̌(−p)]`.

Scope: `F̌(1/z) = n21_Fc (qOf x) (e^{−2πia})`; `I`, `J`, `P` are `n21_I x δ`, `n21_J x δ`,
`n21_P x` for any `0 < δ < π/2 − arg b` (as in `n21_thmZ`); `ǔ`, `v̌` are `n73b_uc`, `n73b_vc`.
The inputs Theorem Z of v18 and (B3) of v12 are used in their Lean forms (`n21_thmZ`,
`n21_thmB`), without hypotheses.
[formalises: v75 Lemma P44] -/
theorem n73b_lemmaP44 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) {a : ℂ}
    (hT : n21_p x * cexp (2 * π * I * a / x) = 1) :
    -n21_Fc (qOf x) (cexp (-(2 * π * I * a))) / (2 * cexp (2 * π * I * a)) =
      I * n21_P x * cexp (-(π * I * a)) *
        (n21_J x δ (a / z9_b x) - n21_I x δ ((a - 1) / z9_b x) * n73b_uc (-n21_p x) +
          n21_p x * n21_I x δ (a / z9_b x) * n73b_vc (-n21_p x)) := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hp0 : n21_p x ≠ 0 := n21_p_ne x
  have hZd := (n21_thmZ hx hδ hδ' a).2.1
  obtain ⟨-, ⟨-, hB2⟩, -, hB3⟩ := n21_thmB hx hδ hδ' (a / z9_b x)
  have ht : n21_p x * cexp (2 * π * I * (a / z9_b x) / z9_b x) =
      n21_p x * cexp (2 * π * I * a / x) := by
    congr 2
    rw [show 2 * π * I * (a / z9_b x) / z9_b x = 2 * π * I * a / (z9_b x * z9_b x) by ring,
      ← sq, hb2]
  rw [ht, hT] at hB2
  have hB3' := (hB3 (ht.trans hT)).2
  rw [hT] at hZd
  have key : n21_I x δ (a / z9_b x) * n21_G0 (n21_p x) 1 -
      n21_I x δ (a / z9_b x + 1 / z9_b x) * n21_G1 (n21_p x) 1 =
      n21_I x δ (a / z9_b x) * n21_Fb (n21_p x) -
        n21_I x δ (a / z9_b x - 1 / z9_b x) * n21_Fa (n21_p x) := hB2.symm.trans hB3'
  rw [add_div] at hZd
  rw [sub_div, n73b_uc_neg, n73b_vc_neg, hZd]
  have he : cexp (2 * π * I * a) = cexp (π * I * a) * cexp (π * I * a) := by
    rw [← Complex.exp_add]; ring_nf
  have he' : cexp (-(π * I * a)) * cexp (π * I * a) = 1 := by
    rw [← Complex.exp_add]; simp
  have hE : cexp (π * I * a) ≠ 0 := Complex.exp_ne_zero _
  rw [he, Complex.exp_neg]
  field_simp
  rw [show (a + 1) / z9_b x = a / z9_b x + 1 / z9_b x by ring,
    show (a - 1) / z9_b x = a / z9_b x - 1 / z9_b x by ring]
  linear_combination (-n21_P x) * key

/-- Lemma P44 at `a = ½` and `a = ½ + x` (where `T = 1`). -/
theorem n73b_lemmaP44_half (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    ∀ a ∈ ({1 / 2, 1 / 2 + x} : Set ℂ),
      -n21_Fc (qOf x) (cexp (-(2 * π * I * a))) / (2 * cexp (2 * π * I * a)) =
        I * n21_P x * cexp (-(π * I * a)) *
          (n21_J x δ (a / z9_b x) - n21_I x δ ((a - 1) / z9_b x) * n73b_uc (-n21_p x) +
            n21_p x * n21_I x δ (a / z9_b x) * n73b_vc (-n21_p x)) := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  intro a ha
  refine n73b_lemmaP44 hx hδ hδ' ?_
  have ht : n21_p x * cexp (2 * π * I * a / x) =
      n21_p x * cexp (2 * π * I * (a / z9_b x) / z9_b x) := by
    congr 2
    rw [show 2 * π * I * (a / z9_b x) / z9_b x = 2 * π * I * a / (z9_b x * z9_b x) by ring,
      ← sq, hb2]
  rw [ht, n21_T_eq_one_iff hx]
  rcases ha with rfl | rfl
  · exact ⟨0, by push_cast; ring⟩
  · refine ⟨1, ?_⟩
    rw [show (1 / 2 + x : ℂ) = 1 / 2 + z9_b x * z9_b x by rw [← sq, hb2]]
    push_cast
    field_simp

end MockTheta.N73

end
