module

public import MockTheta.N77AI3Corr
public import MockTheta.N77AI3Hol
public import MockTheta.N77AI3PhiS
public import MockTheta.N77AI2Law11
public import QSeries.Modular.ThetaEichlerUp
public import QSeries.Modular.ThetaSign
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# The upper-half-plane S-law of `V^{(7)}` and Theorem 333 (2) for order 7 without hypothesis

Notation of `MockTheta.N77AI1T333`, `MockTheta.N77AI3Phi`, `MockTheta.N77AI3Corr`. With
`V^{(7)} = (−q^{−1/168}𝓕₀, −q^{−25/168}𝓕₁, −q^{−121/168}·q𝓕₂)` (`n77_ai1_V7`), the Eichler
`R(τ) = k₇∫_{−τ̄}^{i∞}h^{(7)}(w)(w + τ)^{−1/2}dw` (`eichlerQ`) and `V̂ = V^{(7)} − R`:

* `n77_ai3_R_eq`: `R(τ)_i = Σ_{n≥0}χ_{i+1}^{(7)}(n)(1 − E(n√(v/42)))q^{−n²/168}`;
* `n77_ai3_Vhat_eq`: `V̂ = −Φ/(4η)` with the completed weight-1 vector `Φ` of `N77AI3Phi`
  (the Hecke double sums of `N77AI3Hecke` give the holomorphic part `−4ηV^{(7)}`, the
  corrections of `c₁`, `c₂` are `±2ηR`);
* `n77_ai3_Vhat_law`: `V̂(τ) = c(τ)ρ₇V̂(−1/τ)` on `ℍ` (from `Φ(−1/τ) = iτM^{(7)}Φ(τ)` and
  `η(−1/τ) = (−iτ)^{1/2}η(τ)`);
* `n77_ai3_V7_law`: **the upper-half-plane S-law**
  `V^{(7)}(τ) = c(τ)ρ₇V^{(7)}(−1/τ) + N^{(7)}(τ)`,
  the hypothesis of v287 Theorem 333 (2) for `p = 7` (with `eichler_above`);
* `n77_ai3_theorem333_two_seven`: the order-7 part of Theorem 333 (2) without that hypothesis.
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Indefinite QSeries.IndefTwo Finset MeasureTheory Set
  ComplexConjugate Matrix
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### The Eichler integral as an erfc series -/

lemma n77_ai3_sqrt_arg {v : ℝ} (hv : 0 < v) (n : ℕ) :
    (n : ℝ) / √((12 * 7 : ℕ) : ℝ) * √(2 * v) = √v * n / √42 := by
  have e1 : √((12 * 7 : ℕ) : ℝ) = √2 * √42 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have e2 : √(2 * v) = √2 * √v := Real.sqrt_mul (by norm_num) v
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h42 : 0 < √42 := Real.sqrt_pos.2 (by norm_num)
  rw [e1, e2]
  field_simp

/-- **The Eichler integral above the axis**: `k₇∫_{−τ̄}^{i∞}h^{(7)}(w)(w + τ)^{−1/2}dw = R(τ)`. -/
theorem n77_ai3_R_eq {τ : ℂ} (hτ : 0 < τ.im) :
    eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj τ) τ = n77_ai3_R τ := by
  have hint := integrableOn_vert (n77_ac2_hyp n77_ac2_prime7 (by norm_num)) (a := -conj τ)
    (u := τ) (by simpa using hτ) (by simp; linarith)
  ext i
  unfold eichlerQ
  rw [Pi.smul_apply, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul, n77_ac2_hP, oddCharTheta]
  have := integral_theta_vert_up (M := 12 * 7) (by norm_num)
    (a := fun n : ℕ ↦ n77_ac2_chiC 7 (i + 1) n) (fun n ↦ n77_ac2_chiC_norm 7 _ n)
    (n77_ac2_chiC_zero 7 _) hτ
  rw [this, ← mul_assoc, n77_ac2_kP_mul 7 (by norm_num), one_mul]
  simp only [n77_ai3_R]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n77_ai3_B1, n77_ac2_chiC_zero]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have heps : n77_ai3_eps τ.im (n : ℕ) =
      1 - erfE ((n : ℝ) / √((12 * 7 : ℕ) : ℝ) * √(2 * τ.im)) := by
    rw [n77_ai3_sqrt_arg hτ, n77_ai3_eps]
    push_cast
    rw [Real.sign_of_neg (by linarith), show √τ.im * -(n : ℝ) / √42 = -(√τ.im * n / √42) by ring,
      erfE_neg]
    ring
  have he : n77_ai3_e2 τ (n : ℕ) = cexp (-(π * I * (n : ℂ) ^ 2 * τ / ((12 * 7 : ℕ) : ℂ))) := by
    rw [n77_ai3_e2]; congr 1; push_cast; ring
  rw [n77_ai3_B1, heps, he]

/-! ### The completed vector -/

/-- `V̂ = V^{(7)} − R`. -/
def n77_ai3_Vhat (τ : ℂ) : Fin ((7 - 1) / 2) → ℂ := n77_ai1_V7 τ - n77_ai3_R τ

/-- **`V̂ = −Φ/(4η)`**. -/
theorem n77_ai3_Vhat_eq {τ : ℂ} (hτ : 0 < τ.im) (i : Fin ((7 - 1) / 2)) :
    n77_ai3_Vhat τ i = -n77_ai3_Phi τ i / (4 * ModularForm.eta τ) := by
  have hη : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  obtain ⟨-, -, -, hP⟩ := n77_ai3_Phi_tsum hτ i
  rw [hP, n77_ai3_corr1 hτ i, n77_ai3_corr2 hτ i, n77_ai3_hol_eq hτ i]
  simp only [n77_ai3_Vhat, Pi.sub_apply]
  field_simp
  ring

/-- `V̂(−1/τ) = (−iτ)^{1/2}·ρ₇V̂(τ)` on `ℍ`. -/
theorem n77_ai3_Vhat_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ai3_Vhat (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) • (n77_ac2_rhoP 7).mulVec (n77_ai3_Vhat τ) := by
  have hτ' := im_neg_one_div_pos hτ
  have hη : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  set s := (-I * τ) ^ (1 / 2 : ℂ) with hs
  have hs2 : s ^ 2 = -I * τ := by
    rw [hs, one_div, show (2 : ℕ) = ((2 : ℕ) : ℕ) from rfl]
    exact cpow_nat_inv_pow _ two_ne_zero
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs2
    exact hτ0 (by linear_combination (-I) * hs2 + τ * I_sq)
  funext i
  rw [n77_ai3_Vhat_eq hτ', eta_neg_inv hτ, n77_ai3_Phi_S hτ]
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, n77_ac2_rhoP, Matrix.neg_apply,
    n77_ai3_Vhat_eq hτ]
  set S := ∑ k, n77_ac2_MpMat 7 i k * n77_ai3_Phi τ k with hS
  have e2 : ∑ k, -n77_ac2_MpMat 7 i k * (-n77_ai3_Phi τ k / (4 * ModularForm.eta τ)) =
      S / (4 * ModularForm.eta τ) := by
    rw [hS, sum_div]; exact sum_congr rfl fun k _ ↦ by ring
  simp only [e2, ← hs]
  field_simp
  linear_combination (-S) * hs2

/-- **`V̂(τ) = c(τ)ρ₇V̂(−1/τ)`** on `ℍ`. -/
theorem n77_ai3_Vhat_law {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ai3_Vhat τ = eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai3_Vhat (-1 / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_im] at hτ; exact lt_irrefl _ hτ
  have h := n77_ai3_Vhat_S (im_neg_one_div_pos hτ)
  rw [show -1 / (-1 / τ) = τ by field_simp, n77_ai2_sqrt_eq_eichlerC hτ] at h
  exact h

/-! ### The S-law of `V^{(7)}` -/

/-- **The upper-half-plane S-law of `V^{(7)}`** (the hypothesis of v287 Theorem 333 (2) for
`p = 7`): `V^{(7)}(τ) = c(τ)ρ₇V^{(7)}(−1/τ) + N^{(7)}(τ)` for `Im τ > 0`, with
`V^{(7)} = (−q^{−1/168}𝓕₀, −q^{−25/168}𝓕₁, −q^{−121/168}·q𝓕₂)`. -/
theorem n77_ai3_V7_law : ∀ τ : ℂ, 0 < τ.im → n77_ai1_V7 τ =
    eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ)) +
      eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ := by
  intro τ hτ
  have hτ' := im_neg_one_div_pos hτ
  have hA := eichler_above (n77_ac2_hyp n77_ac2_prime7 (by norm_num)) (n77_ac2_kP 7) hτ
  rw [n77_ai3_R_eq hτ, n77_ai3_R_eq hτ'] at hA
  have e1 : n77_ai1_V7 τ = n77_ai3_Vhat τ + n77_ai3_R τ := by simp [n77_ai3_Vhat]
  have e2 : n77_ai1_V7 (-1 / τ) = n77_ai3_Vhat (-1 / τ) + n77_ai3_R (-1 / τ) := by
    simp [n77_ai3_Vhat]
  rw [e1, e2, n77_ai3_Vhat_law hτ, hA, eichlerP_of_im_nonneg _ hτ.le, mulVec_add, smul_add]
  abel

/-- The order-7 part of v287 Theorem 333 (2) without hypothesis: the S-law of `V^{(7)}` above
the axis holds; `V^{(7)} − k₇∫_{−τ̄}^{i∞}` satisfies the homogeneous law above the axis; the
function equal to `V^{(7)}` above and to `G^{(7)} = Ψ^{(7)}` below satisfies the law on `ℂ ∖ ℝ`;
below the axis `G^{(7)}` solves the continued law and is its only solution; and
`G^{(7)} = (Q^{1/168}Φ₁^{(7)}(Q), Q^{25/168}Φ₂^{(7)}(Q), Q^{121/168}Φ₃^{(7)}(Q))`. -/
theorem n77_ai3_theorem333_two_seven :
    (∀ τ : ℂ, 0 < τ.im → n77_ai1_V7 τ =
      eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
      n77_ai1_V7 τ - eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj τ) τ =
        eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_V7 (-1 / τ) -
          eichlerQ (n77_ac2_hP 7) (n77_ac2_kP 7) (-conj (-1 / τ)) (-1 / τ))) ∧
    (∀ τ : ℂ, τ.im ≠ 0 → n77_ai1_W 7 n77_ai1_V7 τ =
      eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ai1_W 7 n77_ai1_V7 (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP 7 τ =
      eichlerC τ • (n77_ac2_rhoP 7).mulVec (n77_ac2_PsiP 7 (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) ∧
    (∀ H : ℂ → Fin ((7 - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP 7).mulVec (H (-1 / τ)) +
        eichlerP (n77_ac2_hP 7) (n77_ac2_kP 7) τ) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP 7 τ) ∧
    (∀ τ : ℂ,
      n77_ac2_PsiP 7 τ ⟨0, by norm_num⟩ =
        cexp (-2 * π * I * τ * 1 / 168) * n77_ac2_Phi71 (cexp (-2 * π * I * τ)) ∧
      n77_ac2_PsiP 7 τ ⟨1, by norm_num⟩ =
        cexp (-2 * π * I * τ * 25 / 168) * n77_ac2_Phi72 (cexp (-2 * π * I * τ)) ∧
      n77_ac2_PsiP 7 τ ⟨2, by norm_num⟩ =
        cexp (-2 * π * I * τ * 121 / 168) * n77_ac2_Phi73 (cexp (-2 * π * I * τ))) := by
  have T := n77_ai1_theorem333_two
  have g7 := n77_ai1_two_gen n77_ac2_prime7 (by norm_num) n77_ai1_V7 n77_ai3_V7_law
  exact ⟨n77_ai3_V7_law, g7.1, g7.2.1, T.2.1, T.2.2.1, T.2.2.2.1⟩

end MockTheta.N77
