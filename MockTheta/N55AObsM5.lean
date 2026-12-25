module

public import MockTheta.N23T92
import Mathlib.Tactic

/-!
# v86 Observation M5: `x → x + 1` permutes the three solutions

Notation of `MockTheta.N23T92`: `s = Q^{1/4}`, `r = s²`, `Q = s⁴`, `z = −ζ²`, `Ĝ_d = n22_Ghat s d`.
The three solutions of v86 are the means of `Ĝ_d` over `C₁ = {i, −i}`, `C₂ = {−1}`,
`C₃ = {iQ^{1/4}, −iQ^{−1/4}}`. Under `x → x + 1`, `Q` is unchanged and `Q^{1/4}` becomes
`−iQ^{1/4}`, i.e. `s ↦ −is`; then `Ĝ^{(1)} ↔ Ĝ^{(2)}` and `Ĝ^{(3)}` is unchanged.

Proof as in the Corollary of v89 §4: by Theorem 92 of v90, `Ĝ_d = 𝒰_μ + τ(d)·R_μ`, `μ = d²r`, and
`τ(1/d) = −τ(d)`, `τ(−1) = 0`. For `C₁` both directions give `μ = −r`, for `C₂` `μ = r`, for `C₃`
`μ = −Q` and `−1`, which are the same spiral (`𝒰_{Qμ} = 𝒰_μ`, `R_{Qμ} = R_μ`). So the means are
`𝒰_{−r}`, `𝒰_r`, `𝒰_{−1}`, and `s ↦ −is` changes `r` to `−r` and fixes `Q`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N55

open MockTheta.N20 MockTheta.N22 MockTheta.N23 QSeries.AppellLerch

/-- `Ĝ^{(1)}`: the mean of `Ĝ_d` over `C₁ = {i, −i}`, as a function of `ζ` (`z = −ζ²`). -/
def n55_G1 (s ζ : ℂ) : ℂ := (n22_Ghat s I ζ + n22_Ghat s (-I) ζ) / 2

/-- `Ĝ^{(2)} = Ĝ_{−1}` (`C₂ = {−1}`). -/
def n55_G2 (s ζ : ℂ) : ℂ := n22_Ghat s (-1) ζ

/-- `Ĝ^{(3)}`: the mean of `Ĝ_d` over `C₃ = {iQ^{1/4}, −iQ^{−1/4}}`, `Q^{1/4} = s`. -/
def n55_G3 (s ζ : ℂ) : ℂ := (n22_Ghat s (I * s) ζ + n22_Ghat s (-I / s) ζ) / 2

lemma n55_ne_zpow {s x B : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {m n : ℤ} (hx : ‖x‖ = ‖s‖ ^ m)
    (hB : ‖B‖ = ‖s‖ ^ n) (h : ∀ k : ℤ, m ≠ n * k) : ∀ k : ℤ, x ≠ B ^ k := by
  intro k hk
  have h1 : ‖s‖ ^ m = ‖s‖ ^ (n * k) := by
    rw [← hx, hk, norm_zpow, hB, ← zpow_mul]
  have hp : 0 < ‖s‖ := norm_pos_iff.2 hs0
  exact h k (zpow_right_injective₀ hp hs.ne h1)

lemma n55_unit_ne_zpow {s x B : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hx : ‖x‖ = 1) (hx1 : x ≠ 1)
    {n : ℤ} (hn : n ≠ 0) (hB : ‖B‖ = ‖s‖ ^ n) : ∀ k : ℤ, x ≠ B ^ k := by
  intro k hk
  have hp : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have h1 : ‖s‖ ^ (0 : ℤ) = ‖s‖ ^ (n * k) := by
    rw [zpow_zero, ← hx, hk, norm_zpow, hB, ← zpow_mul]
  have h0 : n * k = 0 := (zpow_right_injective₀ hp hs.ne h1).symm
  have hk0 : k = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hn
    · exact h
  rw [hk0, zpow_zero] at hk
  exact hx1 hk

/-- Theorem 92 in the form used here. -/
lemma n55_G_eq {s d ζ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0) :
    n22_Ghat s d ζ = n20_U (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) +
      n23_tau s d * n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) :=
  (n23_theorem92 hs0 hs hd0 hd hμ hζ hθ).1

lemma n55_norm_I_mul (s : ℂ) : ‖I * s‖ = ‖s‖ := by simp
lemma n55_neg_I_pow_four (s : ℂ) : (-I * s) ^ 4 = s ^ 4 := by
  rw [mul_pow, show (-I) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]; ring
lemma n55_neg_I_sq (s : ℂ) : (-I * s) ^ 2 = -s ^ 2 := by
  rw [mul_pow, neg_sq, I_sq]; ring

/-- The mean over `C₁` is `𝒰_{−r}`. -/
lemma n55_G1_eq {s ζ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (-s ^ 2 * -ζ ^ 2) ≠ 0) :
    n55_G1 s ζ = n20_U (s ^ 4) (-s ^ 2) (-ζ ^ 2) := by
  have hr : ‖s ^ 2‖ = ‖s‖ ^ (2 : ℤ) := by simp
  have hQ : ‖s ^ 4‖ = ‖s‖ ^ (4 : ℤ) := by simp
  have hm : ‖-s ^ 2‖ = ‖s‖ ^ (2 : ℤ) := by simp
  have hnd : ∀ k : ℤ, (2 : ℤ) ≠ 4 * k := fun k h ↦ by omega
  have hI : I ^ 2 * s ^ 2 = -s ^ 2 := by rw [I_sq]; ring
  have hI' : (-I) ^ 2 * s ^ 2 = -s ^ 2 := by rw [neg_sq, I_sq]; ring
  have hdI : ∀ k : ℤ, I ≠ (s ^ 2) ^ k :=
    n55_unit_ne_zpow hs0 hs (by simp) (fun h ↦ by simpa using congrArg Complex.im h)
      (by norm_num) hr
  have hdI' : ∀ k : ℤ, -I ≠ (s ^ 2) ^ k :=
    n55_unit_ne_zpow hs0 hs (by simp) (fun h ↦ by simpa using congrArg Complex.im h)
      (by norm_num) hr
  have hμ : ∀ k : ℤ, -s ^ 2 ≠ (s ^ 4) ^ k := n55_ne_zpow hs0 hs hm hQ hnd
  have e1 := n55_G_eq hs0 hs I_ne_zero hdI (by rw [hI]; exact hμ) hζ (by rw [hI]; exact hθ)
  have e2 := n55_G_eq hs0 hs (neg_ne_zero.2 I_ne_zero) hdI' (by rw [hI']; exact hμ) hζ
    (by rw [hI']; exact hθ)
  rw [hI] at e1
  rw [hI'] at e2
  have ht := ((n23_obsM7_tau hs0 hs).1 I I_ne_zero hdI (by rw [hI]; exact hμ)).2
  rw [Complex.inv_I] at ht
  rw [n55_G1, e1, e2, ht]
  ring

/-- `Ĝ^{(2)} = 𝒰_r`. -/
lemma n55_G2_eq {s ζ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (s ^ 2 * -ζ ^ 2) ≠ 0) :
    n55_G2 s ζ = n20_U (s ^ 4) (s ^ 2) (-ζ ^ 2) := by
  have hr : ‖s ^ 2‖ = ‖s‖ ^ (2 : ℤ) := by simp
  have hQ : ‖s ^ 4‖ = ‖s‖ ^ (4 : ℤ) := by simp
  have hnd : ∀ k : ℤ, (2 : ℤ) ≠ 4 * k := fun k h ↦ by omega
  have h1 : (-1 : ℂ) ^ 2 * s ^ 2 = s ^ 2 := by ring
  have hd : ∀ k : ℤ, (-1 : ℂ) ≠ (s ^ 2) ^ k :=
    n55_unit_ne_zpow hs0 hs (by simp) (by norm_num) (by norm_num) hr
  have hμ : ∀ k : ℤ, s ^ 2 ≠ (s ^ 4) ^ k := n55_ne_zpow hs0 hs hr hQ hnd
  have e := n55_G_eq hs0 hs (by norm_num) hd (by rw [h1]; exact hμ) hζ (by rw [h1]; exact hθ)
  rw [h1, (n23_obsM7_tau hs0 hs).2.1] at e
  rw [n55_G2, e]
  ring

/-- The mean over `C₃` is `𝒰_{−1}`. -/
lemma n55_G3_eq {s ζ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (-1 * -ζ ^ 2) ≠ 0) :
    n55_G3 s ζ = n20_U (s ^ 4) (-1) (-ζ ^ 2) := by
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQn : ‖s ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (by norm_num)
  have hr : ‖s ^ 2‖ = ‖s‖ ^ (2 : ℤ) := by simp
  have hQ : ‖s ^ 4‖ = ‖s‖ ^ (4 : ℤ) := by simp
  have hz0 : -ζ ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hζ)
  have hd1 : (I * s) ^ 2 * s ^ 2 = s ^ 4 * (-1) := by rw [mul_pow, I_sq]; ring
  have hd2 : (-I / s) ^ 2 * s ^ 2 = -1 := by
    rw [div_pow, neg_sq, I_sq]; field_simp
  have hm1 : ∀ k : ℤ, (-1 : ℂ) ≠ (s ^ 4) ^ k :=
    n55_unit_ne_zpow hs0 hs (by simp) (by norm_num) (by norm_num) hQ
  have hmQ : ∀ k : ℤ, s ^ 4 * (-1) ≠ (s ^ 4) ^ k := by
    intro k hk
    have := hm1 (k - 1)
    apply this
    rw [zpow_sub₀ hs4, zpow_one, ← hk]; field_simp
  have hθQ : n20_theta (s ^ 4) (s ^ 4 * (-1) * -ζ ^ 2) ≠ 0 := by
    rw [n20_theta, show -(s ^ 4 * (-1) * -ζ ^ 2) = s ^ 4 * -(-1 * -ζ ^ 2) by ring,
      jTheta_mul_q hs4 hQn (by simpa using hz0)]
    rw [n20_theta] at hθ
    exact neg_ne_zero.2 (div_ne_zero hθ (by simpa using hz0))
  have hdA : I * s ≠ 0 := mul_ne_zero I_ne_zero hs0
  have hdA' : ∀ k : ℤ, I * s ≠ (s ^ 2) ^ k :=
    n55_ne_zpow hs0 hs (m := 1) (by simp) hr (fun k h ↦ by omega)
  have hinv : (I * s)⁻¹ = -I / s := by
    rw [mul_inv, Complex.inv_I]; ring
  have hdB : -I / s ≠ 0 := by rw [← hinv]; exact inv_ne_zero hdA
  have hdB' : ∀ k : ℤ, -I / s ≠ (s ^ 2) ^ k :=
    n55_ne_zpow hs0 hs (m := -1) (by simp) hr (fun k h ↦ by omega)
  have e1 := n55_G_eq hs0 hs hdA hdA' (by rw [hd1]; exact hmQ) hζ (by rw [hd1]; exact hθQ)
  have e2 := n55_G_eq hs0 hs hdB hdB' (by rw [hd2]; exact hm1) hζ (by rw [hd2]; exact hθ)
  rw [hd1, n23_U_mul hs4 hQn (by norm_num) hm1 hz0 hθ, n23_R_mul hs4] at e1
  rw [hd2] at e2
  have ht := ((n23_obsM7_tau hs0 hs).1 (I * s) hdA hdA' (by rw [hd1]; exact hmQ)).2
  rw [hinv] at ht
  rw [n55_G3, e1, e2, ht]
  ring

/-- **Observation M5** of v86.

[formalises: v86 Observation M5]

Scope: `Q = s⁴`, `Q^{1/4} = s` with `0 < |s| < 1` (the text: `Q = e^{−2πi/x}`-type nome with
the powers `Q^{1/4}` from `log Q`); `x → x + 1` is `s ↦ −is`. `Ĝ^{(k)}` are `n55_G1`, `n55_G2`,
`n55_G3` as functions of `ζ`, `z = −ζ²`. "All `z`" is `ζ ≠ 0` off the poles of the six functions
involved, `θ₁(μz) ≠ 0` for `μ = Q^{1/2}, −Q^{1/2}, −1` (`n20_theta Q (μz) ≠ 0`, which is
`z ∉ −μ⁻¹Q^ℤ`), where the Lean functions have junk values. -/
theorem n55_obsM5 {s ζ : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (hζ : ζ ≠ 0)
    (h1 : n20_theta (s ^ 4) (s ^ 2 * -ζ ^ 2) ≠ 0) (h2 : n20_theta (s ^ 4) (-s ^ 2 * -ζ ^ 2) ≠ 0)
    (h3 : n20_theta (s ^ 4) (-1 * -ζ ^ 2) ≠ 0) :
    n55_G1 (-I * s) ζ = n55_G2 s ζ ∧ n55_G2 (-I * s) ζ = n55_G1 s ζ ∧
      n55_G3 (-I * s) ζ = n55_G3 s ζ := by
  have hs0' : -I * s ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hs0
  have hs' : ‖-I * s‖ < 1 := by simpa using hs
  have h4 := n55_neg_I_pow_four s
  have h2' := n55_neg_I_sq s
  refine ⟨?_, ?_, ?_⟩
  · rw [n55_G1_eq hs0' hs' hζ (by rw [h4, h2', neg_neg]; exact h1), h4, h2', neg_neg,
      n55_G2_eq hs0 hs hζ h1]
  · rw [n55_G2_eq hs0' hs' hζ (by rw [h4, h2']; exact h2), h4, h2', n55_G1_eq hs0 hs hζ h2]
  · rw [n55_G3_eq hs0' hs' hζ (by rw [h4]; exact h3), h4, n55_G3_eq hs0 hs hζ h3]

end MockTheta.N55
