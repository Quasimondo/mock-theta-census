module

public import MockTheta.N77AI2Corr
public import MockTheta.N77AI2Hol
public import QSeries.Modular.ThetaEichlerUp
public import QSeries.Modular.ThetaTransform
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# The upper-half-plane S-law of `V^{(11)}` and Theorem 333 (2) for order 11 without hypothesis

Notation of `MockTheta.N77AI1T333`, `MockTheta.N77AI2Phi`, `MockTheta.N77AI2Corr`. With Zagier's
`V^{(11)} = (M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3})` (`n77_ai1_V11`), the Eichler
`R(τ) = k₁₁∫_{−τ̄}^{i∞}h^{(11)}(w)(w + τ)^{−1/2}dw` (`eichlerQ`) and `V̂ = V^{(11)} − R`:

* `n77_ai2_R_eq`: `R(τ)_i = Σ_{n≥0}χ_{i+1}^{(11)}(n)(1 − E(n√(v/66)))q^{−n²/264}` (termwise,
  `QSeries.Modular.integral_theta_vert_up`);
* `n77_ai2_Vhat_eq`: `V̂ = −Φ/(4η³)` with the completed weight-2 vector `Φ` of `N77AI2Phi`
  (Zagier's double sum is the holomorphic part, the correction of `c₁` is `4η³R`, that of `c₂`
  vanishes);
* `n77_ai2_eta_S`: `η(−1/τ)³ = (−iτ)(−iτ)^{1/2}η(τ)³`;
* `n77_ai2_Vhat_law`: `V̂(τ) = c(τ)ρ₁₁V̂(−1/τ)` on `ℍ` (from `Φ(−1/τ) = τ²M^{(11)}Φ(τ)`);
* `n77_ai2_V11_law`: **the upper-half-plane S-law**
  `V^{(11)}(τ) = c(τ)ρ₁₁V^{(11)}(−1/τ) + N^{(11)}(τ)`,
  the hypothesis of v287 Theorem 333 (2) for `p = 11` (with `eichler_above`);
* `n77_ai2_theorem333_two_eleven`: the order-11 part of Theorem 333 (2) without that hypothesis.
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset MeasureTheory Set
  ComplexConjugate Matrix
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### The Eichler integral as an erfc series -/

lemma n77_ai2_sqrt_arg {v : ℝ} (hv : 0 < v) (n : ℕ) :
    (n : ℝ) / √((12 * 11 : ℕ) : ℝ) * √(2 * v) = √v * n / √66 := by
  have e1 : √((12 * 11 : ℕ) : ℝ) = √2 * √66 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have e2 : √(2 * v) = √2 * √v := Real.sqrt_mul (by norm_num) v
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h66 : 0 < √66 := Real.sqrt_pos.2 (by norm_num)
  rw [e1, e2]
  field_simp

/-- **The Eichler integral above the axis**: `k₁₁∫_{−τ̄}^{i∞}h^{(11)}(w)(w + τ)^{−1/2}dw = R(τ)`. -/
theorem n77_ai2_R_eq {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj τ) τ = n77_ai2_R τ := by
  have hint := integrableOn_vert (n77_ac2_hyp n77_ac2_prime11 (by norm_num)) (a := -conj τ)
    (u := τ) (by simpa using hτ) (by simp; linarith)
  ext i
  unfold eichlerQ
  rw [Pi.smul_apply, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul, n77_ac2_hP, oddCharTheta]
  have := integral_theta_vert_up (M := 12 * 11) (by norm_num)
    (a := fun n : ℕ ↦ n77_ac2_chiC 11 (i + 1) n) (fun n ↦ n77_ac2_chiC_norm 11 _ n)
    (n77_ac2_chiC_zero 11 _) hτ
  rw [this, ← mul_assoc, n77_ac2_kP_mul 11 (by norm_num), one_mul]
  simp only [n77_ai2_R]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n77_ai2_B1, n77_ac2_chiC_zero]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have heps : n77_ai2_eps τ.im (n : ℕ) =
      1 - erfE ((n : ℝ) / √((12 * 11 : ℕ) : ℝ) * √(2 * τ.im)) := by
    rw [n77_ai2_sqrt_arg hτ, n77_ai2_eps]
    push_cast
    rw [Real.sign_of_neg (by linarith), show √τ.im * -(n : ℝ) / √66 = -(√τ.im * n / √66) by ring,
      erfE_neg]
    ring
  have he : n77_ai2_e2 τ (n : ℕ) = cexp (-(π * I * (n : ℂ) ^ 2 * τ / ((12 * 11 : ℕ) : ℂ))) := by
    rw [n77_ai2_e2]; congr 1; push_cast; ring
  rw [n77_ai2_B1, heps, he]

/-! ### `η³` under `S` -/

/-- `η(−1/τ)³ = (−iτ)(−iτ)^{1/2}η(τ)³` on `ℍ`. -/
theorem n77_ai2_eta_S {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) ^ 3 = (-I * τ) * (-I * τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ ^ 3 := by
  set t : UpperHalfPlane := ⟨τ, hτ⟩
  have h := thetaD_transform thetaLaw_S t
  have h1 : dnm ModularGroup.S t = τ := by simp [dnm, t]
  have h2 : ((ModularGroup.S • t : UpperHalfPlane) : ℂ) = -1 / τ := by
    rw [coe_smul_eq, h1]; simp [t]
  rw [h1, h2, thetaD_eq_eta_cube (im_neg_one_div_pos hτ)] at h
  have ht : ((t : UpperHalfPlane) : ℂ) = τ := rfl
  simp only [ht] at h
  rw [thetaD_eq_eta_cube hτ] at h
  have hπ : (-2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simpa using this
  have := mul_left_cancel₀ hπ (h.trans (by ring : _ = (-2 * π : ℂ) *
    (τ * (-I * (-I * τ) ^ (1 / 2 : ℂ)) * ModularForm.eta τ ^ 3)))
  rw [this]
  ring_nf

/-! ### The completed vector -/

/-- `V̂ = V^{(11)} − R`. -/
def n77_ai2_Vhat (τ : ℂ) : Fin ((11 - 1) / 2) → ℂ := n77_ai1_V11 τ - n77_ai2_R τ

lemma n77_ai2_V11_apply (τ : ℂ) (i : Fin ((11 - 1) / 2)) :
    n77_ai1_V11 τ i = n77_ai1_M11 (n77_ai2_jOf i) τ := by
  fin_cases i <;> rfl

lemma n77_ai2_eta_ne {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ^ 3 ≠ 0 :=
  pow_ne_zero _ (ModularForm.eta_ne_zero hτ)

/-- **`V̂ = −Φ/(4η³)`**. -/
theorem n77_ai2_Vhat_eq {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((11 - 1) / 2)) :
    n77_ai2_Vhat τ i = -n77_ai2_Phi τ i / (4 * ModularForm.eta τ ^ 3) := by
  have hη := n77_ai2_eta_ne hτ
  obtain ⟨-, -, -, hP⟩ := n77_ai2_Phi_tsum hτ i
  have hH := n77_ai2_hol_eq hτ i
  rw [hP, n77_ai2_corr1 hτ i, n77_ai2_corr2_zero τ i]
  simp only [n77_ai2_Vhat, Pi.sub_apply, n77_ai2_V11_apply, n77_ai1_M11]
  rw [hH]
  have hη1 : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  field_simp
  ring

/-- `(−i·(−1/τ))^{1/2} = c(τ) = e^{πi/4}τ^{−1/2}` on `ℍ`. -/
lemma n77_ai2_sqrt_eq_eichlerC {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * (-1 / τ)) ^ (1 / 2 : ℂ) = eichlerC τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have hsl : τ ∈ slitPlane := mem_slitPlane_of_im_ne hτ.ne'
  set z := Complex.sqrt τ with hz
  have hz0 : z ≠ 0 := by
    intro h; have := QSeries.Analytic.re_sqrt_pos hsl; rw [← hz, h, zero_re] at this
    exact lt_irrefl _ this
  have hzr : 0 < z.re := QSeries.Analytic.re_sqrt_pos hsl
  have hzi : 0 < z.im := QSeries.Analytic.im_sqrt_pos hτ
  have hz2 : z ^ 2 = τ := by rw [hz, ← cpow_half_eq, ← cpow_nat_mul]; norm_num
  rw [cpow_half_eq, eichlerC, cpow_neg_half_eq, ← hz]
  refine QSeries.Analytic.sqrt_eq_of_sq_of_re_pos ?_ ?_
  · rw [mul_pow, exp_pi_quarter_sq, inv_pow, hz2]; field_simp
  · have he : cexp (π * I / 4) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
      rw [show (π * I / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
    rw [he]
    simp only [mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, inv_re, inv_im, add_im]
    have h2 : 0 < √2 / 2 := by positivity
    have : 0 < √2 / 2 * (z.re / Complex.normSq z) + √2 / 2 * (z.im / Complex.normSq z) := by
      positivity
    convert this using 1
    ring

/-- `V̂(−1/τ) = (−iτ)^{1/2}·ρ₁₁V̂(τ)` on `ℍ`. -/
theorem n77_ai2_Vhat_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ai2_Vhat (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) • (n77_ac2_rhoP 11).mulVec (n77_ai2_Vhat τ) := by
  have hτ' := im_neg_one_div_pos hτ
  have hη := n77_ai2_eta_ne hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  set s := (-I * τ) ^ (1 / 2 : ℂ) with hs
  have hs2 : s ^ 2 = -I * τ := by
    rw [hs, one_div, show (2 : ℕ) = ((2 : ℕ) : ℕ) from rfl]
    exact cpow_nat_inv_pow _ two_ne_zero
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs2; simp at hs2; exact hτ0 (by simpa using hs2)
  funext i
  rw [n77_ai2_Vhat_eq hτ', n77_ai2_eta_S hτ, n77_ai2_Phi_S hτ]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, n77_ac2_rhoP, Matrix.neg_apply,
    n77_ai2_Vhat_eq hτ]
  set S := ∑ k, n77_ac2_MpMat 11 i k * n77_ai2_Phi τ k with hS
  have e2 : ∑ k, -n77_ac2_MpMat 11 i k * (-n77_ai2_Phi τ k / (4 * ModularForm.eta τ ^ 3)) =
      S / (4 * ModularForm.eta τ ^ 3) := by
    rw [hS, sum_div]; exact sum_congr rfl fun k _ ↦ by ring
  simp only [e2, ← hs]
  have hη1 : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  field_simp
  linear_combination (-S * I) * hs2 + (S * τ) * I_sq

/-- **`V̂(τ) = c(τ)ρ₁₁V̂(−1/τ)`** on `ℍ`. -/
theorem n77_ai2_Vhat_law {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ai2_Vhat τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai2_Vhat (-1 / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have h := n77_ai2_Vhat_S (im_neg_one_div_pos hτ)
  rw [show -1 / (-1 / τ) = τ by field_simp, n77_ai2_sqrt_eq_eichlerC hτ] at h
  exact h

/-! ### The S-law of `V^{(11)}` -/

/-- **The upper-half-plane S-law of `V^{(11)}`** (the hypothesis of v287 Theorem 333 (2) for
`p = 11`): `V^{(11)}(τ) = c(τ)ρ₁₁V^{(11)}(−1/τ) + N^{(11)}(τ)` for `Im τ > 0`, with Zagier's
`V^{(11)} = (M_{11,5}, M_{11,1}, M_{11,4}, M_{11,2}, M_{11,3})` and `η` Mathlib's
`ModularForm.eta`. -/
theorem n77_ai2_V11_law : ∀ τ : ℂ, 0 < τ.im → n77_ai1_V11 τ =
    eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ)) +
      eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ := by
  intro τ hτ
  have hτ' := im_neg_one_div_pos hτ
  have hA := eichler_above (n77_ac2_hyp n77_ac2_prime11 (by norm_num)) (n77_ac2_kP 11) hτ
  rw [n77_ai2_R_eq hτ, n77_ai2_R_eq hτ'] at hA
  have e1 : n77_ai1_V11 τ = n77_ai2_Vhat τ + n77_ai2_R τ := by simp [n77_ai2_Vhat]
  have e2 : n77_ai1_V11 (-1 / τ) = n77_ai2_Vhat (-1 / τ) + n77_ai2_R (-1 / τ) := by
    simp [n77_ai2_Vhat]
  rw [e1, e2, n77_ai2_Vhat_law hτ, hA, eichlerP_of_im_nonneg _ hτ.le, mulVec_add, smul_add]
  abel

/-- The order-11 part of v287 Theorem 333 (2) without hypothesis: the S-law of `V^{(11)}` above
the axis holds; `V^{(11)} − k₁₁∫_{−τ̄}^{i∞}` satisfies the homogeneous law above the axis; the
function equal to `V^{(11)}` above and to `G^{(11)} = Ψ^{(11)}` below satisfies the law on `ℂ ∖ ℝ`;
below the axis `G^{(11)}` solves the continued law and is its only solution; and
`G^{(11)} = (Q^{Δ(11,j)}Φ_j^{(11)}(Q))_j`. -/
theorem n77_ai2_theorem333_two_eleven :
    (∀ τ : ℂ, 0 < τ.im → n77_ai1_V11 τ =
      eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      n77_ai1_V11 τ - eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj τ) τ =
        eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_V11 (-1 / τ) -
          eichlerQ (n77_ac2_hP 11) (n77_ac2_kP 11) (-conj (-1 / τ)) (-1 / τ))) ∧
    (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 11 n77_ai1_V11 τ =
      eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ai1_W 11 n77_ai1_V11 (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 11 τ =
      eichlerC τ • (n77_ac2_rhoP 11).mulVec (n77_ac2_PsiP 11 (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) ∧
    (∀ H : ℂ → Fin ((11 - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 11).mulVec (H (-1 / τ)) +
        eichlerP (n77_ac2_hP 11) (n77_ac2_kP 11) τ) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 11 τ) ∧
    (∀ τ : ℂ, ∀ i : Fin ((11 - 1) / 2), n77_ac2_PsiP 11 τ i =
      cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - 11 : ℤ) : ℂ) ^ 2 / 264) *
        n77_ac2_PhiP 11 ((i : ℕ) + 1) (cexp (-2 * π * I * τ))) := by
  have T := n77_ai1_theorem333_two
  have g11 := n77_ai1_two_gen n77_ac2_prime11 (by norm_num) n77_ai1_V11 n77_ai2_V11_law
  exact ⟨n77_ai2_V11_law, g11.1, g11.2.1, T.2.2.2.2.2.1, T.2.2.2.2.2.2.1,
    T.2.2.2.2.2.2.2.1⟩

end MockTheta.N77
